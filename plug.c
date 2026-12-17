/* ─────────────────────────────────────────────────────────────────────────────
 *   plug - serial port picker and terminal for Linux
 *
 *   Finds every serial port on the box, lets you pick one in a
 *   TUI, then drops you into a live terminal session on it.
 *   No dependencies: plain C + termios + ANSI escapes (truecolor / 256 fallback).
 *
 *   build:  cc -O2 -Wall -Wextra -o plug plug.c
 *   run:    plug                      pick a port from the list
 *           plug --demo               fake ports + simulated device (no hw)
 *           plug --list               plain listing for scripts
 *           plug /dev/ttyACM0 -b 9600 plug straight in
 *
 *   in a session:  Ctrl-A then a command key (Ctrl-A ? for help), Ctrl-] exits
 * ───────────────────────────────────────────────────────────────────────────── */
#define _GNU_SOURCE
#include <ctype.h>
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <getopt.h>
#include <grp.h>
#include <limits.h>
#include <poll.h>
#include <pwd.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/file.h>
#include <sys/ioctl.h>
#include <sys/prctl.h>
#include <sys/stat.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <termios.h>
#include <time.h>
#include <unistd.h>

#define VERSION   "1.0"
#define MAX_PORTS 128

/* ═══ palette ═══════════════════════════════════════════════════════════════ */
typedef struct { unsigned char r, g, b; } rgb_t;
#define RGB(x) ((rgb_t){ (unsigned char)(((x) >> 16) & 255), \
                         (unsigned char)(((x) >> 8) & 255),  \
                         (unsigned char)((x) & 255) })

#define C_BG      RGB(0x0b0b1a)   /* void                       */
#define C_PANEL   RGB(0x10102a)   /* panel interior             */
#define C_BAR     RGB(0x1a0b2e)   /* top / bottom bars          */
#define C_SEL     RGB(0x2b0f45)   /* selected row               */
#define C_CHIP    RGB(0x2d1b4e)   /* key chips                  */
#define C_BORDER  RGB(0x3d2f6e)
#define C_SHADOW  RGB(0x4a2370)   /* logo drop shadow           */
#define C_MAG     RGB(0xff2a6d)   /* hot magenta                */
#define C_PINK    RGB(0xff6ec7)
#define C_PURP    RGB(0xb026ff)
#define C_CYAN    RGB(0x05d9e8)   /* cyan                       */
#define C_ICE     RGB(0xd1f7ff)
#define C_TEXT    RGB(0xc8d3f5)
#define C_DIM     RGB(0x7a7ab0)
#define C_DIMMER  RGB(0x45457a)
#define C_YEL     RGB(0xf9f002)
#define C_GREEN   RGB(0x39ff88)
#define C_RED     RGB(0xff3860)
#define C_ORANGE  RGB(0xff9f1c)
#define C_WHITE   RGB(0xffffff)

/* ═══ globals ═══════════════════════════════════════════════════════════════ */
static int W = 80, H = 24;
static int g_truecolor = 1;
static volatile sig_atomic_t g_winch = 0, g_quit = 0;
static struct termios g_orig;
static volatile sig_atomic_t g_raw = 0;
static pid_t g_sim = 0;
static char g_host[64] = "localhost";

/* ═══ tiny string builder (one write per frame = no flicker) ══════════════════ */
typedef struct { char *d; size_t n, cap; } sb_t;
static sb_t F;

static void sb_grow(sb_t *b, size_t add) {
    if (b->n + add + 1 <= b->cap) return;
    size_t nc = b->cap ? b->cap * 2 : 16384;
    while (nc < b->n + add + 1) nc *= 2;
    char *nd = realloc(b->d, nc);
    if (!nd) { perror("realloc"); exit(1); }
    b->d = nd; b->cap = nc;
}
static void sb_putn(sb_t *b, const char *s, size_t n) { sb_grow(b, n); memcpy(b->d + b->n, s, n); b->n += n; b->d[b->n] = 0; }
static void sb_puts(sb_t *b, const char *s) { sb_putn(b, s, strlen(s)); }
static void sb_putc(sb_t *b, char c) { sb_putn(b, &c, 1); }
static void sb_printf(sb_t *b, const char *fmt, ...) {
    char tmp[1024]; va_list ap;
    va_start(ap, fmt); int k = vsnprintf(tmp, sizeof tmp, fmt, ap); va_end(ap);
    if (k < 0) return;
    if ((size_t)k < sizeof tmp) { sb_putn(b, tmp, (size_t)k); return; }
    char *big = malloc((size_t)k + 1); if (!big) return;
    va_start(ap, fmt); vsnprintf(big, (size_t)k + 1, fmt, ap); va_end(ap);
    sb_putn(b, big, (size_t)k); free(big);
}

/* ═══ misc helpers ══════════════════════════════════════════════════════════ */
static double now(void) { struct timespec ts; clock_gettime(CLOCK_MONOTONIC, &ts); return (double)ts.tv_sec + ts.tv_nsec / 1e9; }
static double frac(double x) { return x - (double)(long long)x; }
static double tri(double x) { double f = frac(x); return f < 0.5 ? f * 2 : 2 - f * 2; }

static void scopy(char *d, size_t n, const char *s) {
    if (!n) return;
    size_t k = strlen(s); if (k >= n) k = n - 1;
    memcpy(d, s, k); d[k] = 0;
}

static int write_all(int fd, const void *buf, size_t n) {
    const char *p = buf;
    while (n) {
        ssize_t k = write(fd, p, n);
        if (k > 0) { p += k; n -= (size_t)k; continue; }
        if (k < 0 && errno == EINTR) continue;
        if (k < 0 && errno == EAGAIN) {
            struct pollfd q = { fd, POLLOUT, 0 };
            if (poll(&q, 1, 1000) <= 0) return -1;
            continue;
        }
        return -1;
    }
    return 0;
}

static const char *human(unsigned long v) {
    static char buf[4][24]; static int i = 0; i = (i + 1) & 3;
    if (v < 1024) snprintf(buf[i], sizeof buf[i], "%luB", v);
    else if (v < 1024UL * 1024) snprintf(buf[i], sizeof buf[i], "%.1fK", v / 1024.0);
    else snprintf(buf[i], sizeof buf[i], "%.2fM", v / (1024.0 * 1024.0));
    return buf[i];
}

/* ═══ color ═════════════════════════════════════════════════════════════════ */
static int c256(rgb_t c) {
    static const int lv[6] = { 0, 95, 135, 175, 215, 255 };
    int v[3] = { c.r, c.g, c.b }, ix[3];
    for (int i = 0; i < 3; i++) { int x = v[i]; ix[i] = x < 48 ? 0 : x < 115 ? 1 : (x - 35) / 40; if (ix[i] > 5) ix[i] = 5; }
    int dr = v[0] - lv[ix[0]], dg = v[1] - lv[ix[1]], db = v[2] - lv[ix[2]];
    int dc = dr * dr + dg * dg + db * db;
    int avg = (v[0] + v[1] + v[2]) / 3;
    int gi = avg < 8 ? 0 : (avg - 8) / 10; if (gi > 23) gi = 23;
    int gv = 8 + gi * 10;
    int dgr = (v[0] - gv) * (v[0] - gv) + (v[1] - gv) * (v[1] - gv) + (v[2] - gv) * (v[2] - gv);
    return dgr < dc ? 232 + gi : 16 + 36 * ix[0] + 6 * ix[1] + ix[2];
}
static void color_params(sb_t *b, int which, rgb_t c) {
    if (g_truecolor) sb_printf(b, "%d;2;%d;%d;%d", which, c.r, c.g, c.b);
    else sb_printf(b, "%d;5;%d", which, c256(c));
}
static void fgc(sb_t *b, rgb_t c) { sb_puts(b, "\x1b["); color_params(b, 38, c); sb_putc(b, 'm'); }
static void bgc(sb_t *b, rgb_t c) { sb_puts(b, "\x1b["); color_params(b, 48, c); sb_putc(b, 'm'); }
static void bold(sb_t *b, int on) { sb_puts(b, on ? "\x1b[1m" : "\x1b[22m"); }
static rgb_t mix(rgb_t a, rgb_t c, double t) {
    if (t < 0) t = 0;
    if (t > 1) t = 1;
    return (rgb_t){ (unsigned char)(a.r + (c.r - a.r) * t + 0.5),
                    (unsigned char)(a.g + (c.g - a.g) * t + 0.5),
                    (unsigned char)(a.b + (c.b - a.b) * t + 0.5) };
}
static rgb_t grad(double t) {          /* magenta → violet → cyan */
    if (t < 0.5) return mix(C_MAG, C_PURP, t * 2);
    return mix(C_PURP, C_CYAN, (t - 0.5) * 2);
}

/* ═══ utf-8 aware drawing ═══════════════════════════════════════════════════ */
static int u8len(unsigned char c) { return c < 0x80 ? 1 : (c >> 5) == 6 ? 2 : (c >> 4) == 14 ? 3 : (c >> 3) == 30 ? 4 : 1; }
static unsigned u8dec(const unsigned char *s, int l) {
    if (l == 1) return s[0];
    if (l == 2) return ((s[0] & 0x1fu) << 6) | (s[1] & 0x3fu);
    if (l == 3) return ((s[0] & 0x0fu) << 12) | ((s[1] & 0x3fu) << 6) | (s[2] & 0x3fu);
    return ((s[0] & 7u) << 18) | ((s[1] & 0x3fu) << 12) | ((s[2] & 0x3fu) << 6) | (s[3] & 0x3fu);
}
static int strcols(const char *s) { int n = 0; for (; *s; s++) if (((unsigned char)*s & 0xC0) != 0x80) n++; return n; }

static int puts_clip(sb_t *b, const char *s, int max) {
    int cols = 0; const unsigned char *p = (const unsigned char *)s;
    while (*p && cols < max) {
        int l = u8len(*p);
        for (int i = 1; i < l; i++) if ((p[i] & 0xC0) != 0x80) { l = 1; break; }
        if (*p < 0x20 || *p == 0x7f) sb_putc(b, '?');
        else sb_putn(b, (const char *)p, (size_t)l);
        p += l; cols++;
    }
    return cols;
}
static int puts_ellip(sb_t *b, const char *s, int max) {
    if (max <= 0) return 0;
    if (strcols(s) <= max) return puts_clip(b, s, max);
    int n = puts_clip(b, s, max - 1); sb_puts(b, "…"); return n + 1;
}
static void at(sb_t *b, int r, int c) { sb_printf(b, "\x1b[%d;%dH", r, c); }
static void pad(sb_t *b, int n) { while (n-- > 0) sb_putc(b, ' '); }
static void rep(sb_t *b, const char *s, int n) { while (n-- > 0) sb_puts(b, s); }

/* formatted, clipped segment that eats from a remaining-width budget */
static void segp(sb_t *b, int *rem, rgb_t c, const char *fmt, ...) {
    if (*rem <= 0) return;
    char tmp[512]; va_list ap;
    va_start(ap, fmt); vsnprintf(tmp, sizeof tmp, fmt, ap); va_end(ap);
    fgc(b, c); *rem -= puts_clip(b, tmp, *rem);
}

/* key chip:  ▐ q ▌ quit */
static void keychip(sb_t *b, int *rem, rgb_t barbg, const char *k, const char *label) {
    int need = strcols(k) + 2 + strcols(label) + 2;
    if (*rem < need) { *rem = 0; return; }
    bgc(b, C_CHIP); fgc(b, C_CYAN); bold(b, 1);
    sb_putc(b, ' '); sb_puts(b, k); sb_putc(b, ' '); bold(b, 0);
    bgc(b, barbg); fgc(b, C_DIM); sb_putc(b, ' '); sb_puts(b, label); sb_putc(b, ' ');
    *rem -= need;
}

/* rounded box with an inset title and optional right badge */
static void box(sb_t *b, int top, int left, int h, int w, const char *title,
                rgb_t accent, rgb_t panel, const char *badge) {
    at(b, top, left); bgc(b, panel);
    fgc(b, accent); sb_puts(b, "╭"); fgc(b, C_BORDER); sb_puts(b, "─");
    int used = 2, blen = badge ? strcols(badge) + 4 : 0;
    if (title) {
        sb_puts(b, "┤"); fgc(b, accent); bold(b, 1); sb_putc(b, ' ');
        int n = puts_clip(b, title, w - 8 - blen);
        sb_putc(b, ' '); bold(b, 0); fgc(b, C_BORDER); sb_puts(b, "├");
        used += n + 4;
    }
    for (; used < w - 1 - blen; used++) sb_puts(b, "─");
    if (badge) {
        sb_puts(b, "┤"); fgc(b, C_YEL); sb_putc(b, ' '); sb_puts(b, badge); sb_putc(b, ' ');
        fgc(b, C_BORDER); sb_puts(b, "├");
    }
    fgc(b, accent); sb_puts(b, "╮");
    for (int r = 1; r < h - 1; r++) {
        at(b, top + r, left); fgc(b, C_BORDER); sb_puts(b, "│");
        pad(b, w - 2); sb_puts(b, "│");
    }
    at(b, top + h - 1, left);
    fgc(b, accent); sb_puts(b, "╰"); fgc(b, C_BORDER); rep(b, "─", w - 2); fgc(b, accent); sb_puts(b, "╯");
}

/* ═══ terminal state ════════════════════════════════════════════════════════ */
static void get_size(void) {
    struct winsize ws;
    if (ioctl(STDOUT_FILENO, TIOCGWINSZ, &ws) == 0 && ws.ws_col && ws.ws_row) { W = ws.ws_col; H = ws.ws_row; }
}
static void term_raw(void) {
    tcgetattr(STDIN_FILENO, &g_orig);
    struct termios t = g_orig;
    t.c_iflag &= ~(tcflag_t)(BRKINT | ICRNL | INPCK | ISTRIP | IXON | IXOFF);
    t.c_lflag &= ~(tcflag_t)(ECHO | ICANON | IEXTEN | ISIG);
    t.c_cflag |= CS8;
    t.c_cc[VMIN] = 1; t.c_cc[VTIME] = 0;
    tcsetattr(STDIN_FILENO, TCSAFLUSH, &t);
    g_raw = 1;
}
static void term_restore(void) {           /* async-signal-safe */
    if (!g_raw) return;
    static const char s[] = "\x1b[r\x1b[0m\x1b]112\x07\x1b[?7h\x1b[?25h\x1b[?1049l";
    ssize_t k = write(STDOUT_FILENO, s, sizeof s - 1); (void)k;
    tcsetattr(STDIN_FILENO, TCSAFLUSH, &g_orig);
    g_raw = 0;
}
static void cleanup(void) {
    if (g_sim > 0) { kill(g_sim, SIGTERM); waitpid(g_sim, NULL, 0); g_sim = 0; }
    term_restore();
}
static void on_winch(int s) { (void)s; g_winch = 1; }
static void on_term(int s) { (void)s; g_quit = 1; }
static void on_fatal(int s) { term_restore(); signal(s, SIG_DFL); raise(s); }

/* ═══ key input ═════════════════════════════════════════════════════════════ */
enum { K_NONE = 0, K_UP = 1000, K_DOWN, K_LEFT, K_RIGHT, K_HOME, K_END, K_PGUP, K_PGDN, K_ESC, K_ENTER };

static int read_key(void) {
    unsigned char c;
    if (read(STDIN_FILENO, &c, 1) != 1) return K_NONE;
    if (c == 27) {
        struct pollfd p = { STDIN_FILENO, POLLIN, 0 };
        unsigned char s0;
        if (poll(&p, 1, 30) <= 0 || read(STDIN_FILENO, &s0, 1) != 1) return K_ESC;
        if (s0 != '[' && s0 != 'O') return K_NONE;   /* alt+key: ignore */
        char seq[16]; int n = 0;
        while (n < 15) {
            if (poll(&p, 1, 30) <= 0) break;
            unsigned char ch; if (read(STDIN_FILENO, &ch, 1) != 1) break;
            seq[n++] = (char)ch;
            if (ch >= 0x40 && ch <= 0x7e) break;
        }
        seq[n] = 0;
        if (!n) return K_ESC;
        switch (seq[n - 1]) {
        case 'A': return K_UP;   case 'B': return K_DOWN;
        case 'C': return K_RIGHT; case 'D': return K_LEFT;
        case 'H': return K_HOME; case 'F': return K_END;
        case '~': switch (atoi(seq)) {
                  case 1: case 7: return K_HOME; case 4: case 8: return K_END;
                  case 5: return K_PGUP; case 6: return K_PGDN; } break;
        }
        return K_NONE;
    }
    if (c == '\r' || c == '\n') return K_ENTER;
    return c;
}

/* ═══ serial settings tables ════════════════════════════════════════════════ */
static const struct { int v; speed_t s; } BAUDS[] = {
    { 300, B300 }, { 600, B600 }, { 1200, B1200 }, { 2400, B2400 }, { 4800, B4800 },
    { 9600, B9600 }, { 19200, B19200 }, { 38400, B38400 }, { 57600, B57600 },
    { 115200, B115200 }, { 230400, B230400 }, { 460800, B460800 }, { 500000, B500000 },
    { 576000, B576000 }, { 921600, B921600 }, { 1000000, B1000000 }, { 1152000, B1152000 },
    { 1500000, B1500000 }, { 2000000, B2000000 }, { 2500000, B2500000 },
    { 3000000, B3000000 }, { 3500000, B3500000 }, { 4000000, B4000000 },
};
#define NBAUDS ((int)(sizeof BAUDS / sizeof BAUDS[0]))
static const struct { const char *name; int bits; char par; int stop; } FRAMES[] = {
    { "8N1", 8, 'N', 1 }, { "8E1", 8, 'E', 1 }, { "8O1", 8, 'O', 1 },
    { "7E1", 7, 'E', 1 }, { "7O1", 7, 'O', 1 }, { "8N2", 8, 'N', 2 },
};
#define NFRAMES ((int)(sizeof FRAMES / sizeof FRAMES[0]))
static const char *FLOWS[] = { "none", "rts/cts", "xon/xoff" };
static const char *EOLS[] = { "CR", "LF", "CRLF" };

/* ═══ ports ═════════════════════════════════════════════════════════════════ */
enum { PK_ACM, PK_USB, PK_BT, PK_OTHER, PK_UART, PK_GHOST };
enum { M_INFO, M_OK, M_WARN, M_ERR };

typedef struct {
    char name[48], dev[80], kind[16], chip[8];
    int  kclass, ghost, access_ok, uart_type, demo_id;
    char driver[48], subsys[32];
    char vid[8], pid[8], manufacturer[96], product[128], serial[96];
    char usbpath[48], speed[16], iface[8];
    char byid[200];
    char owner[32], group[32];
    mode_t mode;
    char desc[160];
} port_t;

typedef struct {
    port_t ports[MAX_PORTS];
    int n, sel, scroll, show_all, demo;
    int baud_idx, frame_idx, flow_idx, eol;
    char msg[400]; int msg_kind; double msg_t;
    double t0;
} app_t;
static app_t APP;

static void set_msg(app_t *a, int kind, const char *fmt, ...) {
    va_list ap; va_start(ap, fmt); vsnprintf(a->msg, sizeof a->msg, fmt, ap); va_end(ap);
    a->msg_kind = kind; a->msg_t = now();
}

static const struct { const char *vid, *name; } VENDORS[] = {
    { "0403", "FTDI" }, { "10c4", "Silicon Labs" }, { "1a86", "QinHeng (WCH)" },
    { "067b", "Prolific" }, { "2341", "Arduino" }, { "2a03", "Arduino" },
    { "1b4f", "SparkFun" }, { "239a", "Adafruit" }, { "2e8a", "Raspberry Pi" },
    { "303a", "Espressif" }, { "2886", "Seeed Studio" }, { "0483", "STMicroelectronics" },
    { "1366", "SEGGER" }, { "1915", "Nordic Semiconductor" }, { "16c0", "Van Ooijen / Teensy" },
    { "1fc9", "NXP" }, { "0d28", "Arm mbed" }, { "04d8", "Microchip" }, { "03eb", "Atmel" },
    { "1209", "pid.codes" }, { "0451", "Texas Instruments" }, { "2fe3", "Zephyr Project" },
    { "f055", "MicroPython" }, { "cafe", "TinyUSB" }, { "1d50", "OpenMoko / OSHW" },
    { NULL, NULL },
};
static const char *vendor_name(const char *vid) {
    if (!vid[0]) return NULL;
    for (int i = 0; VENDORS[i].vid; i++) if (!strcasecmp(VENDORS[i].vid, vid)) return VENDORS[i].name;
    return NULL;
}
static const char *uart_name(int t) {
    switch (t) { case 1: return "8250"; case 2: return "16450"; case 3: return "16550";
                 case 4: return "16550A"; case 8: return "16750"; case 10: return "16C950"; }
    return NULL;
}

static int read_attr(const char *path, char *buf, size_t n) {
    buf[0] = 0;
    FILE *f = fopen(path, "re"); if (!f) return -1;
    if (!fgets(buf, (int)n, f)) buf[0] = 0;
    fclose(f);
    size_t l = strlen(buf);
    while (l && isspace((unsigned char)buf[l - 1])) buf[--l] = 0;
    for (char *c = buf; *c; c++) if ((unsigned char)*c < 0x20) *c = ' ';
    return buf[0] ? 0 : -1;
}
static void link_base(const char *path, char *out, size_t n) {
    char t[PATH_MAX]; out[0] = 0;
    ssize_t k = readlink(path, t, sizeof t - 1);
    if (k <= 0) return;
    t[k] = 0;
    const char *s = strrchr(t, '/');
    scopy(out, n, s ? s + 1 : t);
}

/* walk up sysfs from the tty's device until we hit the USB device node */
static void usb_info(port_t *p) {
    char path[PATH_MAX], real[PATH_MAX], attr[PATH_MAX + 32];
    snprintf(path, sizeof path, "/sys/class/tty/%s/device", p->name);
    if (!realpath(path, real)) return;
    for (int depth = 0; depth < 7; depth++) {
        if (!p->iface[0]) {
            snprintf(attr, sizeof attr, "%s/bInterfaceNumber", real);
            char ib[16]; if (read_attr(attr, ib, sizeof ib) == 0) scopy(p->iface, sizeof p->iface, ib);
        }
        snprintf(attr, sizeof attr, "%s/idVendor", real);
        if (read_attr(attr, p->vid, sizeof p->vid) == 0) {
#define RA(f, dst) do { snprintf(attr, sizeof attr, "%s/" f, real); read_attr(attr, dst, sizeof dst); } while (0)
            RA("idProduct", p->pid); RA("manufacturer", p->manufacturer);
            RA("product", p->product); RA("serial", p->serial); RA("speed", p->speed);
#undef RA
            const char *bs = strrchr(real, '/');
            scopy(p->usbpath, sizeof p->usbpath, bs ? bs + 1 : real);
            return;
        }
        char *sl = strrchr(real, '/');
        if (!sl || sl == real) return;
        *sl = 0;
    }
}

static void classify(port_t *p) {
    const char *n = p->name;
#define K(kn, ch, cl) do { scopy(p->kind, sizeof p->kind, kn); scopy(p->chip, sizeof p->chip, ch); p->kclass = cl; } while (0)
    if (p->ghost)                         K("UNUSED", "----", PK_GHOST);
    else if (!strncmp(n, "ttyUSB", 6))    K("USB-SERIAL", "USB", PK_USB);
    else if (!strncmp(n, "ttyACM", 6))    K("USB-CDC/ACM", "ACM", PK_ACM);
    else if (!strncmp(n, "rfcomm", 6))    K("BLUETOOTH", "BT", PK_BT);
    else if (!strncmp(n, "ttyGS", 5))     K("USB-GADGET", "GDGT", PK_OTHER);
    else if (p->vid[0])                   K("USB", "USB", PK_USB);
    else if (!strncmp(n, "ttyS", 4) || !strncmp(n, "ttyAMA", 6) || !strncmp(n, "ttyTHS", 6) ||
             !strncmp(n, "ttymxc", 6) || !strncmp(n, "ttySAC", 6) || !strncmp(n, "ttyO", 4) ||
             !strncmp(n, "ttyMSM", 6) || !strncmp(n, "ttyHS", 5) || !strncmp(n, "ttyLP", 5))
                                          K("UART", "UART", PK_UART);
    else                                  K("SERIAL", "TTY", PK_OTHER);
#undef K
    const char *vn = vendor_name(p->vid), *un = uart_name(p->uart_type);
    if (p->ghost) scopy(p->desc, sizeof p->desc, "unused ttyS slot, no hardware");
    else if (p->product[0]) scopy(p->desc, sizeof p->desc, p->product);
    else if (vn) snprintf(p->desc, sizeof p->desc, "%s device", vn);
    else if (p->kclass == PK_UART) snprintf(p->desc, sizeof p->desc, "on-board %s UART", un ? un : p->driver[0] ? p->driver : "serial");
    else scopy(p->desc, sizeof p->desc, p->driver[0] ? p->driver : "serial device");
}

static void node_info(port_t *p) {
    struct stat st;
    if (stat(p->dev, &st) == 0) {
        p->mode = st.st_mode;
        struct passwd *pw = getpwuid(st.st_uid); struct group *gr = getgrgid(st.st_gid);
        if (pw) scopy(p->owner, sizeof p->owner, pw->pw_name); else snprintf(p->owner, sizeof p->owner, "%u", (unsigned)st.st_uid);
        if (gr) scopy(p->group, sizeof p->group, gr->gr_name); else snprintf(p->group, sizeof p->group, "%u", (unsigned)st.st_gid);
    }
    p->access_ok = access(p->dev, R_OK | W_OK) == 0;
}

static int port_cmp(const void *x, const void *y) {
    const port_t *a = x, *b = y;
    if (a->kclass != b->kclass) return a->kclass - b->kclass;
    return strverscmp(a->name, b->name);
}

static int scan_ports(port_t *out, int max, int show_all) {
    int n = 0;
    DIR *d = opendir("/sys/class/tty");
    if (!d) return 0;
    struct dirent *e;
    while ((e = readdir(d)) && n < max) {
        if (e->d_name[0] == '.') continue;
        char p[PATH_MAX]; struct stat st;
        snprintf(p, sizeof p, "/sys/class/tty/%s/device", e->d_name);
        if (stat(p, &st) != 0) continue;              /* virtual tty: skip */
        port_t *pt = &out[n]; memset(pt, 0, sizeof *pt);
        scopy(pt->name, sizeof pt->name, e->d_name);
        snprintf(pt->dev, sizeof pt->dev, "/dev/%s", e->d_name);
        if (stat(pt->dev, &st) != 0) continue;
        char tb[16];
        snprintf(p, sizeof p, "/sys/class/tty/%s/type", e->d_name);
        if (read_attr(p, tb, sizeof tb) == 0) {
            pt->uart_type = atoi(tb);
            if (pt->uart_type == 0 && !strncmp(pt->name, "ttyS", 4)) pt->ghost = 1;
        }
        if (pt->ghost && !show_all) continue;
        /* kernels ≥6.5 wedge a "serial-base" bus in between: climb past it */
        char dpath[PATH_MAX], lk[PATH_MAX + 16];
        snprintf(p, sizeof p, "/sys/class/tty/%s/device", e->d_name);
        if (realpath(p, dpath)) {
            for (int up = 0; up < 4; up++) {
                snprintf(lk, sizeof lk, "%s/subsystem", dpath);
                link_base(lk, pt->subsys, sizeof pt->subsys);
                if (strcmp(pt->subsys, "serial-base")) break;
                char *sl = strrchr(dpath, '/'); if (!sl || sl == dpath) break; *sl = 0;
            }
            snprintf(lk, sizeof lk, "%s/driver", dpath);
            link_base(lk, pt->driver, sizeof pt->driver);
        }
        usb_info(pt);
        node_info(pt);
        classify(pt);
        n++;
    }
    closedir(d);
    /* friendly persistent names */
    if ((d = opendir("/dev/serial/by-id"))) {
        while ((e = readdir(d))) {
            if (e->d_name[0] == '.') continue;
            char lp[PATH_MAX], rp[PATH_MAX];
            snprintf(lp, sizeof lp, "/dev/serial/by-id/%s", e->d_name);
            if (!realpath(lp, rp)) continue;
            for (int i = 0; i < n; i++) if (!strcmp(rp, out[i].dev)) scopy(out[i].byid, sizeof out[i].byid, e->d_name);
        }
        closedir(d);
    }
    qsort(out, (size_t)n, sizeof *out, port_cmp);
    return n;
}

/* ═══ demo mode: fake ports ═════════════════════════════════════════════════ */
static void demo_add(port_t *o, int *n, int id, const char *name, const char *drv,
                     const char *vid, const char *pid, const char *man, const char *prod,
                     const char *ser, const char *upath, const char *spd, int ok, int utype) {
    port_t *p = &o[(*n)++]; memset(p, 0, sizeof *p);
    p->demo_id = id;
    scopy(p->name, sizeof p->name, name);
    snprintf(p->dev, sizeof p->dev, "/dev/%s", name);
    scopy(p->driver, sizeof p->driver, drv);
    scopy(p->vid, sizeof p->vid, vid); scopy(p->pid, sizeof p->pid, pid);
    scopy(p->manufacturer, sizeof p->manufacturer, man); scopy(p->product, sizeof p->product, prod);
    scopy(p->serial, sizeof p->serial, ser); scopy(p->usbpath, sizeof p->usbpath, upath);
    scopy(p->speed, sizeof p->speed, spd);
    if (vid[0]) { scopy(p->iface, sizeof p->iface, "00"); scopy(p->subsys, sizeof p->subsys, "usb"); }
    p->uart_type = utype;
    scopy(p->owner, sizeof p->owner, "root"); scopy(p->group, sizeof p->group, "uucp");
    p->mode = S_IFCHR | 0660; p->access_ok = ok;
    if (vid[0]) {
        char b[200]; snprintf(b, sizeof b, "usb-%s_%s_%s-if00", man[0] ? man : "Generic", prod, ser);
        for (char *c = b; *c; c++) if (*c == ' ') *c = '_';
        scopy(p->byid, sizeof p->byid, b);
    }
    classify(p);
}
static int demo_ports(port_t *o, double t) {
    int n = 0;
    demo_add(o, &n, 0, "ttyACM0", "cdc_acm", "2e8a", "0005", "MicroPython", "Board in FS mode", "E6614C311B5C8A2B", "3-1", "12", 1, 0);
    demo_add(o, &n, 1, "ttyACM1", "cdc_acm", "303a", "1001", "Espressif", "USB JTAG/serial debug unit", "64:E8:33:8A:1F:30", "3-2", "12", 1, 0);
    demo_add(o, &n, 2, "ttyUSB0", "cp210x", "10c4", "ea60", "Silicon Labs", "CP2102 USB to UART Bridge Controller", "0001", "1-4", "12", 1, 0);
    demo_add(o, &n, 3, "ttyUSB1", "ch341", "1a86", "7523", "", "USB Serial", "", "1-5.2", "12", 0, 0);
    if (frac(t / 24.0) > 0.4)   /* hot-plugs in and out to show off the live scanner */
        demo_add(o, &n, 5, "ttyUSB2", "ftdi_sio", "0403", "6001", "FTDI", "FT232R USB UART", "A50285BI", "1-6", "12", 1, 0);
    demo_add(o, &n, 4, "ttyS0", "serial", "", "", "", "", "", "", "", 1, 4);
    qsort(o, (size_t)n, sizeof *o, port_cmp);
    return n;
}

static void rescan(app_t *a, int quiet) {
    static port_t tmp[MAX_PORTS];
    int n = a->demo ? demo_ports(tmp, now() - a->t0) : scan_ports(tmp, MAX_PORTS, a->show_all);
    char selname[48] = "";
    if (a->n > 0 && a->sel < a->n) scopy(selname, sizeof selname, a->ports[a->sel].name);
    int newcount = 0, newidx = -1;
    if (!quiet) {
        for (int i = 0; i < n; i++) {
            int found = 0;
            for (int j = 0; j < a->n; j++) if (!strcmp(tmp[i].name, a->ports[j].name)) { found = 1; break; }
            if (!found) {
                newcount++; newidx = i;
                set_msg(a, M_OK, "Connected: %s (%s)", tmp[i].dev, tmp[i].desc);
            }
        }
        for (int j = 0; j < a->n; j++) {
            int found = 0;
            for (int i = 0; i < n; i++) if (!strcmp(tmp[i].name, a->ports[j].name)) { found = 1; break; }
            if (!found && !newcount) set_msg(a, M_WARN, "Disconnected: %s", a->ports[j].dev);
        }
    }
    memcpy(a->ports, tmp, sizeof(port_t) * (size_t)n);
    a->n = n;
    a->sel = 0;
    if (newcount == 1) a->sel = newidx;   /* plug something in → it's already highlighted */
    else for (int i = 0; i < n; i++) if (!strcmp(a->ports[i].name, selname)) { a->sel = i; break; }
    if (a->sel >= n) a->sel = n ? n - 1 : 0;
}

/* ═══ serial i/o ════════════════════════════════════════════════════════════ */
static int port_config(int fd, const app_t *a) {
    struct termios t;
    if (tcgetattr(fd, &t) < 0) return -1;
    cfmakeraw(&t);
    t.c_cflag |= CLOCAL | CREAD;
    t.c_cflag &= ~(tcflag_t)CSIZE;
    t.c_cflag |= FRAMES[a->frame_idx].bits == 7 ? CS7 : CS8;
    switch (FRAMES[a->frame_idx].par) {
    case 'N': t.c_cflag &= ~(tcflag_t)(PARENB | PARODD); break;
    case 'E': t.c_cflag |= PARENB; t.c_cflag &= ~(tcflag_t)PARODD; break;
    default:  t.c_cflag |= PARENB | PARODD; break;
    }
    if (FRAMES[a->frame_idx].stop == 2) t.c_cflag |= CSTOPB; else t.c_cflag &= ~(tcflag_t)CSTOPB;
    t.c_cflag &= ~(tcflag_t)CRTSCTS;
    t.c_iflag &= ~(tcflag_t)(IXON | IXOFF | IXANY);
    if (a->flow_idx == 1) t.c_cflag |= CRTSCTS;
    else if (a->flow_idx == 2) t.c_iflag |= IXON | IXOFF;
    t.c_cc[VMIN] = 0; t.c_cc[VTIME] = 0;
    cfsetispeed(&t, BAUDS[a->baud_idx].s);
    cfsetospeed(&t, BAUDS[a->baud_idx].s);
    return tcsetattr(fd, TCSANOW, &t);
}

static int port_open(const char *path, const char *shown, const app_t *a, char *err, size_t en) {
    int fd = open(path, O_RDWR | O_NOCTTY | O_NONBLOCK | O_CLOEXEC);
    if (fd < 0) {
        int e = errno;
        if (e == EACCES || e == EPERM) {
            char grp[64] = "dialout"; struct stat st;
            if (stat(path, &st) == 0) { struct group *g = getgrgid(st.st_gid); if (g) scopy(grp, sizeof grp, g->gr_name); }
            snprintf(err, en, "Permission denied: %s. Fix: sudo usermod -aG %s $USER, then log out and back in", shown, grp);
        } else if (e == EBUSY) snprintf(err, en, "%s is busy (in use by another process)", shown);
        else if (e == ENOENT || e == ENODEV || e == ENXIO) snprintf(err, en, "%s is not available (unplugged?)", shown);
        else snprintf(err, en, "Could not open %s: %s", shown, strerror(e));
        return -1;
    }
    if (flock(fd, LOCK_EX | LOCK_NB) < 0) {
        snprintf(err, en, "%s is already open in another program (screen, minicom, an IDE?)", shown);
        close(fd); return -1;
    }
    if (port_config(fd, a) < 0) {
        snprintf(err, en, "%s does not support %d %s: %s", shown,
                 BAUDS[a->baud_idx].v, FRAMES[a->frame_idx].name, strerror(errno));
        close(fd); return -1;
    }
    tcflush(fd, TCIOFLUSH);
    return fd;
}

/* ═══ demo mode: simulated device on a pty ══════════════════════════════════ */
typedef struct { const char *prompt, *chip, *board; } simdev_t;
static const simdev_t SIMS[] = {
    { "pico",    "RP2350",   "pico-class dev board" },
    { "esp32c3", "ESP32-C3", "risc-v wifi module" },
    { "node",    "CP2102",   "sensor node" },
    { "nano",    "CH340",    "clone nano" },
    { "uart",    "16550A",   "on-board console" },
    { "ftdi",    "FT232R",   "ftdi breakout" },
};

static void sim_w(int m, const char *fmt, ...) {
    char buf[2048]; va_list ap;
    va_start(ap, fmt); int k = vsnprintf(buf, sizeof buf, fmt, ap); va_end(ap);
    if (k > 0) write_all(m, buf, (size_t)(k < (int)sizeof buf ? k : (int)sizeof buf - 1));
}
static void sim_prompt(int m, const simdev_t *d) { sim_w(m, "\x1b[35m%s\x1b[0m:\x1b[36m~\x1b[0m$ ", d->prompt); }
static void sim_boot(int m, const simdev_t *d) {
    static const char *steps[] = { "clock tree locked @ 150 MHz", "flash mounted (littlefs, 1.8 MiB free)",
                                   "usb cdc link up", "rng seeded from ring oscillator",
                                   "sensor bus scanned: 2 devices", "shell ready" };
    sim_w(m, "\r\n\x1b[1;35m DEMO-OS\x1b[0m \x1b[2mv3.1.4 // %s // %s\x1b[0m\r\n\r\n", d->board, d->chip);
    for (size_t i = 0; i < sizeof steps / sizeof *steps; i++) {
        usleep(90000);
        sim_w(m, " \x1b[32m[  OK  ]\x1b[0m %s\r\n", steps[i]);
    }
    sim_w(m, "\r\n\x1b[2m(simulated device) type 'help' for commands\x1b[0m\r\n");
}
static void sim_run(int m, int id) {
    const simdev_t *d = &SIMS[id % (int)(sizeof SIMS / sizeof *SIMS)];
    double t0 = now(), last_hb = now();
    unsigned seed = (unsigned)getpid();
    usleep(350000);
    sim_boot(m, d); sim_prompt(m, d);
    char line[128]; int ln = 0, led = 0; unsigned char lastc = 0;
    for (;;) {
        struct pollfd p = { m, POLLIN, 0 };
        int r = poll(&p, 1, 250);
        if (r > 0) {
            unsigned char buf[256];
            ssize_t n = read(m, buf, sizeof buf);
            if (n <= 0) { if (n < 0 && (errno == EIO || errno == EAGAIN || errno == EINTR)) { usleep(100000); continue; } break; }
            for (ssize_t i = 0; i < n; i++) {
                unsigned char c = buf[i];
                if (c == '\n' && lastc == '\r') { lastc = c; continue; }
                lastc = c;
                if (c == '\r' || c == '\n') {
                    line[ln] = 0; sim_w(m, "\r\n");
                    char *cmd = line; while (*cmd == ' ') cmd++;
                    if (!*cmd) {}
                    else if (!strcmp(cmd, "help"))
                        sim_w(m, "  \x1b[36mhelp status uname led on|off colors bytes clear reboot ping\x1b[0m\r\n");
                    else if (!strcmp(cmd, "status"))
                        sim_w(m, "  uptime \x1b[33m%.1fs\x1b[0m  heap \x1b[33m%uKB\x1b[0m free  led %s\r\n",
                              now() - t0, 140 + rand_r(&seed) % 20, led ? "\x1b[32mON\x1b[0m" : "\x1b[2moff\x1b[0m");
                    else if (!strcmp(cmd, "uname")) sim_w(m, "  DEMO-OS 3.1.4 %s #1 PREEMPT (%s)\r\n", d->chip, d->board);
                    else if (!strcmp(cmd, "led on")) { led = 1; sim_w(m, "  led \x1b[1;32m●\x1b[0m on\r\n"); }
                    else if (!strcmp(cmd, "led off")) { led = 0; sim_w(m, "  led \x1b[2m○\x1b[0m off\r\n"); }
                    else if (!strcmp(cmd, "ping")) sim_w(m, "  pong\r\n");
                    else if (!strcmp(cmd, "clear")) sim_w(m, "\x1b[2J\x1b[H");
                    else if (!strcmp(cmd, "reboot")) { sim_w(m, "  \x1b[33mrebooting…\x1b[0m\r\n"); usleep(400000); sim_boot(m, d); }
                    else if (!strcmp(cmd, "bytes")) { unsigned char all[256]; for (int k = 0; k < 256; k++) all[k] = (unsigned char)k; write_all(m, all, 256); sim_w(m, "\r\n"); }
                    else if (!strcmp(cmd, "colors")) {
                        sim_w(m, "  "); for (int k = 0; k < 8; k++) sim_w(m, "\x1b[4%dm   ", k);
                        sim_w(m, "\x1b[0m\r\n  "); for (int k = 0; k < 8; k++) sim_w(m, "\x1b[10%dm   ", k);
                        sim_w(m, "\x1b[0m\r\n  ");
                        for (int k = 0; k < 24; k++) { int r2 = 255 - k * 10, g2 = 40 + k * 6, b2 = 109 + k * 5; sim_w(m, "\x1b[38;2;%d;%d;%dm█", r2, g2, b2); }
                        sim_w(m, "\x1b[0m\r\n");
                    } else sim_w(m, "  \x1b[31merr\x1b[0m: unknown command '%s' \x1b[2m— try 'help'\x1b[0m\r\n", cmd);
                    ln = 0; sim_prompt(m, d);
                } else if (c == 0x7f || c == 0x08) {
                    if (ln > 0) { ln--; sim_w(m, "\b \b"); }
                } else if (c == 0x03) {
                    sim_w(m, "^C\r\n"); ln = 0; sim_prompt(m, d);
                } else if (c >= 0x20 && c < 0x7f && ln < (int)sizeof line - 1) {
                    line[ln++] = (char)c; write_all(m, &c, 1);
                }
            }
        }
        if (ln == 0 && now() - last_hb > 6.0) {
            last_hb = now();
            sim_w(m, "\r\x1b[K\x1b[2m[%9.3f]\x1b[0m \x1b[36msensor\x1b[0m temp=%.1f°C hum=%u%% rssi=-%udBm\r\n",
                  now() - t0, 21.0 + (rand_r(&seed) % 60) / 10.0, 38 + rand_r(&seed) % 9, 55 + rand_r(&seed) % 20);
            sim_prompt(m, d);
        }
    }
}
static pid_t sim_spawn(int id, char *path, size_t n) {
    int m = posix_openpt(O_RDWR | O_NOCTTY);
    if (m < 0) return -1;
    if (grantpt(m) < 0 || unlockpt(m) < 0) { close(m); return -1; }
    const char *sn = ptsname(m);
    if (!sn) { close(m); return -1; }
    scopy(path, n, sn);
    pid_t pid = fork();
    if (pid < 0) { close(m); return -1; }
    if (pid == 0) {
        int sigs[] = { SIGTERM, SIGHUP, SIGINT, SIGQUIT, SIGWINCH, SIGSEGV, SIGABRT, SIGBUS };
        for (size_t i = 0; i < sizeof sigs / sizeof *sigs; i++) signal(sigs[i], SIG_DFL);
        signal(SIGPIPE, SIG_IGN);
        prctl(PR_SET_PDEATHSIG, SIGTERM);
        g_raw = 0;
        int nul = open("/dev/null", O_RDWR);
        if (nul >= 0) { dup2(nul, 0); dup2(nul, 1); dup2(nul, 2); if (nul > 2) close(nul); }
        int s = open(path, O_RDWR | O_NOCTTY);   /* hold the slave open so the master never sees a hangup */
        if (s >= 0) { struct termios t; if (tcgetattr(s, &t) == 0) { cfmakeraw(&t); tcsetattr(s, TCSANOW, &t); } }
        sim_run(m, id);
        _exit(0);
    }
    close(m);
    return pid;
}
static void sim_kill(pid_t pid) {
    if (pid <= 0) return;
    kill(pid, SIGTERM); waitpid(pid, NULL, 0);
    if (g_sim == pid) g_sim = 0;
}

/* ═══ menu screen ═══════════════════════════════════════════════════════════ */
static const char *LP[6] = { "██████╗ ", "██╔══██╗", "██████╔╝", "██╔═══╝ ", "██║     ", "╚═╝     " };
static const char *LL[6] = { "██╗     ", "██║     ", "██║     ", "██║     ", "███████╗", "╚══════╝" };
static const char *LU[6] = { "██╗   ██╗", "██║   ██║", "██║   ██║", "██║   ██║", "╚██████╔╝", " ╚═════╝ " };
static const char *LG[6] = { " ██████╗ ", "██╔════╝ ", "██║  ███╗", "██║   ██║", "╚██████╔╝", " ╚═════╝ " };
#define LOGO_W 34
#define LOGO_N 4

static void draw_logo(sb_t *b, int y, double t) {
    const char **L[LOGO_N] = { LP, LL, LU, LG };
    int x0 = (W - LOGO_W) / 2 + 1;
    double sweep = frac(t / 6.0) * (LOGO_W + 50) - 25;
    int glitch_row = frac(t / 7.3) < 0.025 ? (int)(t * 13) % 6 : -1;   /* rare 1-frame glitch */
    for (int r = 0; r < 6; r++) {
        at(b, y + r, x0 + (r == glitch_row ? 2 : 0)); bgc(b, C_BG);
        int c = 0;
        for (int k = 0; k < LOGO_N; k++) {
            const unsigned char *s = (const unsigned char *)L[k][r];
            while (*s) {
                int l = u8len(*s); unsigned cp = u8dec(s, l);
                if (cp == 0x2588) {
                    rgb_t col = r == glitch_row ? C_CYAN : grad((double)c / (LOGO_W - 1));
                    double dd = c - (sweep - r * 2.0); if (dd < 0) dd = -dd;
                    if (dd < 5) col = mix(col, C_WHITE, (1 - dd / 5) * 0.6);
                    fgc(b, col);
                } else if (cp != ' ') fgc(b, C_SHADOW);
                sb_putn(b, (const char *)s, (size_t)l);
                s += l; c++;
            }
        }
    }
}
static void draw_tagline(sb_t *b, int y, double t) {
    const char *tag = "serial port terminal";
    const char *ver = "  v" VERSION;
    int len = 2 + strcols(tag) + 1 + strcols(ver);
    at(b, y, (W - len) / 2 + 1); bgc(b, C_BG);
    fgc(b, C_MAG); bold(b, 1); sb_puts(b, "▶ "); bold(b, 0);
    fgc(b, C_ICE); sb_puts(b, tag);
    fgc(b, C_CYAN); sb_puts(b, frac(t) < 0.5 ? "█" : " ");
    fgc(b, C_DIMMER); sb_puts(b, ver);
}
static void draw_compact_title(sb_t *b, int y) {
    const char *s = "▓▒░ P L U G ░▒▓";
    int n = strcols(s), x = (W - n) / 2 + 1, i = 0;
    at(b, y, x); bgc(b, C_BG); bold(b, 1);
    for (const unsigned char *p = (const unsigned char *)s; *p; i++) {
        int l = u8len(*p); fgc(b, grad((double)i / (n - 1)));
        sb_putn(b, (const char *)p, (size_t)l); p += l;
    }
    bold(b, 0);
}

static void draw_topbar(sb_t *b, double t) {
    (void)t;
    at(b, 1, 1); bgc(b, C_BAR); pad(b, W);
    at(b, 1, 1); bgc(b, C_BAR);
    char clk[16]; time_t tt = time(NULL); struct tm tm; localtime_r(&tt, &tm);
    strftime(clk, sizeof clk, "%H:%M:%S", &tm);
    char right[128]; snprintf(right, sizeof right, "⟨ %s ⟩  %s ", g_host, clk);
    int rl = strcols(right), rem = W - rl - 2;
    fgc(b, C_MAG); sb_puts(b, " ▓"); fgc(b, C_PURP); sb_puts(b, "▒"); fgc(b, C_CYAN); sb_puts(b, "░ "); rem -= 5;
    bold(b, 1); segp(b, &rem, C_ICE, "PLUG"); bold(b, 0);
    segp(b, &rem, C_DIMMER, " // ");
    segp(b, &rem, C_DIM, "serial port terminal");
    if (W > 60) { at(b, 1, W - rl + 1); fgc(b, C_DIM); puts_clip(b, right, rl - 9); fgc(b, C_CYAN); sb_puts(b, clk); sb_putc(b, ' '); }
    at(b, 2, 1); bgc(b, C_BG);
    for (int i = 0; i < W; i++) { fgc(b, mix(grad((double)i / (W - 1)), C_BG, 0.25)); sb_puts(b, "─"); }
}

static void chip_colors(int kclass, rgb_t *fg, rgb_t *bgr) {
    switch (kclass) {
    case PK_ACM:   *fg = C_GREEN;  *bgr = RGB(0x0b3324); break;
    case PK_USB:   *fg = C_CYAN;   *bgr = RGB(0x06323a); break;
    case PK_UART:  *fg = C_ORANGE; *bgr = RGB(0x3a2606); break;
    case PK_BT:    *fg = RGB(0xc77dff); *bgr = RGB(0x2a0f45); break;
    case PK_GHOST: *fg = C_DIMMER; *bgr = RGB(0x16162e); break;
    default:       *fg = C_ICE;    *bgr = RGB(0x22224a); break;
    }
}

static void draw_list(sb_t *b, app_t *a, int top, int left, int h, int w, double t) {
    char badge[24]; snprintf(badge, sizeof badge, "%d PORT%s", a->n, a->n == 1 ? "" : "S");
    box(b, top, left, h, w, "PORTS", C_MAG, C_PANEL, w >= 30 ? badge : NULL);
    int inner = h - 2, iw = w - 2, x = left + 1;
    if (a->n == 0) {
        static const char *spin[] = { "⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏" };
        char sig[] = "NO SERIAL PORTS FOUND";
        if (frac(t * 1.7) < 0.12) { int gi = (int)(t * 31) % (int)(sizeof sig - 1); if (sig[gi] != ' ') sig[gi] = '#'; }
        int cy = top + h / 2 - 1;
        at(b, cy, x + (iw - 21) / 2); bgc(b, C_PANEL); fgc(b, C_MAG); bold(b, 1);
        sb_puts(b, "╳ "); sb_puts(b, sig); sb_puts(b, " ╳"); bold(b, 0);
        const char *l2 = "watching for devices";
        at(b, cy + 2, x + (iw - (int)strlen(l2) - 2) / 2); fgc(b, C_CYAN);
        sb_puts(b, spin[(int)(t * 10) % 10]); sb_putc(b, ' '); fgc(b, C_DIM); sb_puts(b, l2);
        const char *l3 = a->show_all ? "list refreshes automatically" : "press [a] to include unused ttyS slots";
        at(b, cy + 3, x + (iw - strcols(l3)) / 2); fgc(b, C_DIMMER); puts_clip(b, l3, iw);
        return;
    }
    if (a->sel < a->scroll) a->scroll = a->sel;
    if (a->sel >= a->scroll + inner) a->scroll = a->sel - inner + 1;
    if (a->scroll > a->n - inner) a->scroll = a->n - inner;
    if (a->scroll < 0) a->scroll = 0;
    for (int i = 0; i < inner && a->scroll + i < a->n; i++) {
        int idx = a->scroll + i, sel = idx == a->sel;
        port_t *p = &a->ports[idx];
        rgb_t rbg = sel ? C_SEL : C_PANEL;
        at(b, top + 1 + i, x); bgc(b, rbg);
        int used = 0;
        if (sel) {
            fgc(b, mix(C_MAG, C_PINK, tri(t * 0.8))); sb_puts(b, "▌");
            fgc(b, C_CYAN); bold(b, 1); sb_puts(b, "▸ "); bold(b, 0);
        } else {
            fgc(b, C_DIMMER); if (idx < 9) sb_printf(b, " %d ", idx + 1); else sb_puts(b, "   ");
        }
        used = 3;
        fgc(b, p->ghost ? C_DIMMER : sel ? C_CYAN : C_TEXT); if (sel) bold(b, 1);
        int nn = puts_clip(b, p->name, 9); bold(b, 0); pad(b, 10 - nn); used += 10;
        if (iw - used > 12) {
            rgb_t cf, cb; chip_colors(p->kclass, &cf, &cb);
            bgc(b, cb); fgc(b, cf); bold(b, 1); sb_printf(b, " %-4s ", p->chip); bold(b, 0);
            bgc(b, rbg); sb_putc(b, ' '); used += 7;
        }
        int dw = iw - used - 2;
        fgc(b, p->ghost ? C_DIMMER : sel ? C_ICE : C_DIM);
        int dn = puts_ellip(b, p->desc, dw); pad(b, dw - dn);
        if (!p->access_ok && !p->ghost) { fgc(b, C_RED); sb_puts(b, "⊘ "); } else sb_puts(b, "  ");
    }
    if (a->n > inner) {  /* scrollbar on the right rail */
        int thumb = inner * inner / a->n; if (thumb < 1) thumb = 1;
        int pos = (a->n - inner) ? a->scroll * (inner - thumb) / (a->n - inner) : 0;
        for (int r = 0; r < inner; r++) {
            at(b, top + 1 + r, left + w - 1); bgc(b, C_PANEL);
            if (r >= pos && r < pos + thumb) { fgc(b, C_MAG); sb_puts(b, "┃"); } else { fgc(b, C_BORDER); sb_puts(b, "│"); }
        }
    }
}

static int dline(sb_t *b, int *row, int maxrow, int x, int w, const char *label, rgb_t vc, const char *val) {
    if (*row > maxrow) return 0;
    at(b, *row, x); bgc(b, C_PANEL);
    fgc(b, C_DIM); int n = puts_clip(b, label, 9); pad(b, 10 - n);
    if (!val || !*val) { fgc(b, C_DIMMER); val = "—"; } else fgc(b, vc);
    puts_ellip(b, val, w - 10);
    (*row)++;
    return 1;
}
static void draw_details(sb_t *b, app_t *a, int top, int left, int h, int w) {
    box(b, top, left, h, w, "DETAILS", C_CYAN, C_PANEL, a->n ? a->ports[a->sel].chip : NULL);
    int x = left + 2, iw = w - 4, row = top + 1, maxrow = top + h - 2;
    if (a->n == 0) {
        const char *s = "— no port selected —";
        at(b, top + h / 2, left + (w - strcols(s)) / 2); bgc(b, C_PANEL); fgc(b, C_DIMMER); sb_puts(b, s);
        return;
    }
    port_t *p = &a->ports[a->sel];
    /* header: device + status chip */
    const char *st; rgb_t sc;
    if (p->ghost) { st = "◌ UNUSED"; sc = C_DIMMER; }
    else if (p->access_ok) { st = "● READY"; sc = C_GREEN; }
    else { st = "⊘ LOCKED"; sc = C_RED; }
    at(b, row, x); bgc(b, C_PANEL); fgc(b, C_MAG); sb_puts(b, "◆ ");
    fgc(b, C_CYAN); bold(b, 1); int dn = puts_ellip(b, p->dev, iw - 2 - strcols(st) - 1); bold(b, 0);
    pad(b, iw - 2 - dn - strcols(st)); fgc(b, sc); bold(b, 1); sb_puts(b, st); bold(b, 0);
    row++;
    if (row <= maxrow) { at(b, row, x); fgc(b, C_DIMMER); rep(b, "┄", iw); row++; }

    char tmp[256];
    dline(b, &row, maxrow, x, iw, "TYPE", C_ICE, p->kind);
    dline(b, &row, maxrow, x, iw, "DRIVER", C_ICE, p->driver);
    if (p->vid[0]) {
        snprintf(tmp, sizeof tmp, "%s:%s", p->vid, p->pid);
        dline(b, &row, maxrow, x, iw, "VID:PID", C_YEL, tmp);
        const char *vn = vendor_name(p->vid);
        dline(b, &row, maxrow, x, iw, "VENDOR", C_TEXT, p->manufacturer[0] ? p->manufacturer : vn);
        dline(b, &row, maxrow, x, iw, "PRODUCT", C_TEXT, p->product);
        dline(b, &row, maxrow, x, iw, "SERIAL", C_TEXT, p->serial);
        snprintf(tmp, sizeof tmp, "port %s%s%s%s%s", p->usbpath,
                 p->speed[0] ? " · " : "", p->speed, p->speed[0] ? " Mbps" : "",
                 p->iface[0] ? " · if" : "");
        if (p->iface[0]) { size_t l = strlen(tmp); snprintf(tmp + l, sizeof tmp - l, "%s", p->iface); }
        dline(b, &row, maxrow, x, iw, "USB", C_TEXT, tmp);
    } else {
        const char *un = uart_name(p->uart_type);
        if (un) snprintf(tmp, sizeof tmp, "%s", un); else if (p->uart_type) snprintf(tmp, sizeof tmp, "type %d", p->uart_type); else tmp[0] = 0;
        dline(b, &row, maxrow, x, iw, "CHIP", C_TEXT, tmp);
        dline(b, &row, maxrow, x, iw, "BUS", C_TEXT, p->subsys);
    }
    dline(b, &row, maxrow, x, iw, "BY-ID", C_DIM, p->byid);
    char perm[11] = "----------";
    if (S_ISCHR(p->mode)) perm[0] = 'c';
    const char *rwx = "rwxrwxrwx";
    for (int i = 0; i < 9; i++) if (p->mode & (1u << (8 - i))) perm[i + 1] = rwx[i];
    snprintf(tmp, sizeof tmp, "%s  %s:%s", perm, p->owner, p->group);
    dline(b, &row, maxrow, x, iw, "NODE", C_TEXT, tmp);
    if (p->ghost) dline(b, &row, maxrow, x, iw, "ACCESS", C_DIMMER, "n/a, no hardware on this slot");
    else dline(b, &row, maxrow, x, iw, "ACCESS", p->access_ok ? C_GREEN : C_RED,
               p->access_ok ? "GRANTED · read/write" : "DENIED · not in the device's group");
    if (!p->access_ok && !p->ghost && row + 1 <= maxrow) {
        row++;
        at(b, row++, x); bgc(b, C_PANEL); fgc(b, C_YEL);
        snprintf(tmp, sizeof tmp, "› sudo usermod -aG %s $USER", p->group[0] ? p->group : "uucp");
        puts_ellip(b, tmp, iw);
        if (row <= maxrow) { at(b, row++, x); fgc(b, C_DIM); puts_ellip(b, "› then log out & back in", iw); }
    }
}

static void draw_settings(sb_t *b, app_t *a, int row, double t) {
    at(b, row, 1); bgc(b, C_BAR); pad(b, W); at(b, row, 1); bgc(b, C_BAR);
    static const char *spin[] = { "⠋", "⠙", "⠹", "⠸", "⠼", "⠴", "⠦", "⠧", "⠇", "⠏" };
    char right[64];
    snprintf(right, sizeof right, "%s %s%s ", spin[(int)(t * 10) % 10],
             a->demo ? "DEMO MODE" : "AUTO-REFRESH", a->show_all ? " · ALL" : "");
    int rl = strcols(right), rem = W - (W >= 84 ? rl + 1 : 0);
    segp(b, &rem, C_DIM, " BAUD ");
    segp(b, &rem, C_MAG, "◀ "); bold(b, 1); segp(b, &rem, C_YEL, "%7d", BAUDS[a->baud_idx].v); bold(b, 0);
    segp(b, &rem, C_MAG, " ▶");
    segp(b, &rem, C_DIMMER, "  ┃  "); segp(b, &rem, C_DIM, "FRAME "); bold(b, 1);
    segp(b, &rem, C_ICE, "%s", FRAMES[a->frame_idx].name); bold(b, 0); segp(b, &rem, C_DIMMER, " [m]");
    segp(b, &rem, C_DIMMER, "  ┃  "); segp(b, &rem, C_DIM, "FLOW "); bold(b, 1);
    segp(b, &rem, C_ICE, "%s", FLOWS[a->flow_idx]); bold(b, 0); segp(b, &rem, C_DIMMER, " [f]");
    segp(b, &rem, C_DIMMER, "  ┃  "); segp(b, &rem, C_DIM, "ENTER→"); bold(b, 1);
    segp(b, &rem, C_ICE, "%s", EOLS[a->eol]); bold(b, 0); segp(b, &rem, C_DIMMER, " [e]");
    if (W >= 84) { at(b, row, W - rl + 1); fgc(b, a->demo ? C_YEL : C_CYAN); sb_puts(b, right); }
}

static void draw_message(sb_t *b, app_t *a, int row, double t) {
    at(b, row, 1); bgc(b, C_BG); pad(b, W); at(b, row, 2);
    double age = t - a->msg_t;
    if (a->msg[0] && age < 7.0) {
        rgb_t c; const char *ic;
        switch (a->msg_kind) {
        case M_OK: c = C_GREEN; ic = "◆"; break;
        case M_WARN: c = C_ORANGE; ic = "▲"; break;
        case M_ERR: c = C_RED; ic = "✖"; break;
        default: c = C_CYAN; ic = "◆"; break;
        }
        if (age > 5.5) c = mix(c, C_BG, (age - 5.5) / 1.5);
        fgc(b, c); bold(b, 1); sb_puts(b, ic); sb_putc(b, ' '); bold(b, 0);
        puts_ellip(b, a->msg, W - 4);
    } else {
        fgc(b, C_DIMMER); sb_puts(b, "» ");
        puts_ellip(b, a->n ? "select a port and press Enter to connect · Ctrl-A ? in a session for commands"
                           : "plug in a device and it will appear here", W - 4);
    }
}

static void draw_keys(sb_t *b, int row) {
    at(b, row, 1); bgc(b, C_BAR); pad(b, W); at(b, row, 2); bgc(b, C_BAR);
    int rem = W - 2;
    keychip(b, &rem, C_BAR, "↑↓", "select"); keychip(b, &rem, C_BAR, "⏎", "connect");
    keychip(b, &rem, C_BAR, "←→", "baud");   keychip(b, &rem, C_BAR, "m", "frame");
    keychip(b, &rem, C_BAR, "f", "flow");    keychip(b, &rem, C_BAR, "e", "enter-key");
    keychip(b, &rem, C_BAR, "r", "rescan");  keychip(b, &rem, C_BAR, "a", "all");
    keychip(b, &rem, C_BAR, "q", "quit");
}

static void draw_menu(app_t *a) {
    sb_t *b = &F; b->n = 0;
    double t = now();
    sb_puts(b, "\x1b[?2026h\x1b[?25l\x1b[0m");
    for (int r = 1; r <= H; r++) { at(b, r, 1); bgc(b, C_BG); pad(b, W); }
    if (W < 60 || H < 16) {
        const char *m1 = "▓ TERMINAL TOO SMALL ▓"; char m2[64];
        snprintf(m2, sizeof m2, "need 60×16 · have %d×%d", W, H);
        at(b, H / 2, (W - strcols(m1)) / 2 + 1); fgc(b, C_MAG); bold(b, 1); puts_clip(b, m1, W); bold(b, 0);
        at(b, H / 2 + 1, (W - strcols(m2)) / 2 + 1); fgc(b, C_DIM); puts_clip(b, m2, W);
    } else {
        draw_topbar(b, t);
        int y = 4;
        if (H >= 28 && W >= 64) { draw_logo(b, y, t); y += 7; draw_tagline(b, y, t); y += 2; }
        else { draw_compact_title(b, 3); y = 5; }
        int ptop = y, pbot = H - 3, ph = pbot - ptop + 1;
        int show_detail = W >= 76;
        int lw = show_detail ? (W >= 110 ? 52 : W * 47 / 100) : W - 2;
        draw_list(b, a, ptop, 2, ph, lw, t);
        if (show_detail) { int dx = 2 + lw + 1; draw_details(b, a, ptop, dx, ph, W - dx); }
        draw_settings(b, a, H - 2, t);
        draw_message(b, a, H - 1, t);
        draw_keys(b, H);
    }
    sb_puts(b, "\x1b[?2026l");
    write_all(STDOUT_FILENO, b->d, b->n);
}

static void plug_anim(const char *dev) {
    int bw = W - 4 < 52 ? W - 4 : 52, bh = 5, top = (H - bh) / 2, left = (W - bw) / 2 + 1;
    int pw = bw - 10;
    for (int i = 0; i <= 12; i++) {
        sb_t *b = &F; b->n = 0;
        sb_puts(b, "\x1b[?2026h");
        box(b, top, left, bh, bw, "CONNECTING", C_CYAN, C_PANEL, NULL);
        at(b, top + 1, left + 2); bgc(b, C_PANEL); fgc(b, C_DIM); sb_puts(b, "opening ");
        fgc(b, C_CYAN); bold(b, 1); puts_ellip(b, dev, bw - 25); bold(b, 0);
        at(b, top + 3, left + 2);
        int filled = i * pw / 12;
        for (int j = 0; j < pw; j++) {
            if (j < filled) { fgc(b, grad((double)j / pw)); sb_puts(b, "▰"); }
            else { fgc(b, C_DIMMER); sb_puts(b, "▱"); }
        }
        fgc(b, C_YEL); sb_printf(b, " %3d%%", i * 100 / 12);
        sb_puts(b, "\x1b[?2026l");
        write_all(STDOUT_FILENO, b->d, b->n);
        usleep(22000);
    }
}

/* ═══ session ═══════════════════════════════════════════════════════════════ */
enum { S_GND, S_ESC, S_CSI, S_STR, S_STR_ESC };
typedef struct {
    int fd; const char *shown; app_t *a;
    int echo, hex, cmd, lost, dtr, rts;
    unsigned long rx, tx;
    int hexcol, atbol;
    int st; char csi[96]; int csin;
    double started, last_bar;
} sess_t;

static void base_style(sb_t *b) { sb_puts(b, "\x1b[0m"); fgc(b, C_TEXT); bgc(b, C_BG); }

static void clear_area(sb_t *b) {
    base_style(b); sb_puts(b, "\x1b[?7l");
    for (int r = 2; r <= H - 1; r++) { at(b, r, 1); pad(b, W); }
    sb_puts(b, "\x1b[?7h"); at(b, 2, 1);
}

static void sess_bars(sess_t *s) {
    sb_t *b = &F; b->n = 0; app_t *a = s->a; double t = now();
    sb_puts(b, "\x1b[?2026h\0337\x1b[?7l\x1b[0m");
    /* ── top bar ── */
    at(b, 1, 1); bgc(b, C_BAR); pad(b, W);
    int up = (int)(t - s->started);
    char right[64];
    snprintf(right, sizeof right, " %s  %02d:%02d:%02d ", s->lost ? "✖ LOST" : "● LIVE", up / 3600, up / 60 % 60, up % 60);
    int rl = strcols(right), rem = W - rl - 1;
    at(b, 1, 1); bgc(b, C_BAR); bold(b, 1);
    segp(b, &rem, C_MAG, " ▓"); segp(b, &rem, C_PURP, "▒"); segp(b, &rem, C_CYAN, "░");
    segp(b, &rem, C_ICE, " CONNECTED "); bold(b, 0);
    segp(b, &rem, C_DIMMER, "⟫ "); segp(b, &rem, C_CYAN, "%s", s->shown);
    segp(b, &rem, C_DIMMER, " ⟫ "); bold(b, 1); segp(b, &rem, C_YEL, "%d", BAUDS[a->baud_idx].v); bold(b, 0);
    segp(b, &rem, C_ICE, " %s", FRAMES[a->frame_idx].name);
    segp(b, &rem, C_DIMMER, " ⟫ "); segp(b, &rem, C_DIM, "flow "); segp(b, &rem, C_ICE, "%s", FLOWS[a->flow_idx]);
    segp(b, &rem, C_DIMMER, " ⟫ "); segp(b, &rem, C_GREEN, "▼"); segp(b, &rem, C_TEXT, "%s ", human(s->rx));
    segp(b, &rem, C_MAG, "▲"); segp(b, &rem, C_TEXT, "%s", human(s->tx));
    segp(b, &rem, C_DIMMER, " ⟫ "); segp(b, &rem, C_DIM, "⏎ "); segp(b, &rem, C_ICE, "%s", EOLS[a->eol]);
    if (s->echo) { segp(b, &rem, C_DIMMER, " ⟫ "); segp(b, &rem, C_YEL, "ECHO"); }
    if (s->hex)  { segp(b, &rem, C_DIMMER, " ⟫ "); segp(b, &rem, C_PINK, "HEX"); }
    if (W > 40) {
        at(b, 1, W - rl + 1); bgc(b, C_BAR); bold(b, 1);
        fgc(b, s->lost ? C_RED : mix(C_GREEN, C_BAR, tri(t * 0.7) * 0.55));
        sb_puts(b, right); bold(b, 0);
    }
    /* ── footer ── */
    at(b, H, 1);
    if (s->lost) {
        rgb_t lb = RGB(0x3a0614);
        bgc(b, lb); pad(b, W); at(b, H, 1); bgc(b, lb);
        rem = W;
        bold(b, 1); segp(b, &rem, C_RED, " ✖ DISCONNECTED "); bold(b, 0);
        segp(b, &rem, C_TEXT, "the device went away · press any key to return");
    } else if (s->cmd) {
        bgc(b, C_SEL); pad(b, W); at(b, H, 1); bgc(b, C_SEL);
        rem = W;
        bold(b, 1); segp(b, &rem, C_MAG, " ^A ▸ "); bold(b, 0);
        static const char *items[][2] = { { "q", "unplug" }, { "c", "clear" }, { "e", "echo" }, { "h", "hex" },
                                          { "l", "eol" }, { "b/B", "baud" }, { "d", "dtr" }, { "r", "rts" },
                                          { "k", "break" }, { "a", "send ^A" }, { "?", "help" } };
        for (size_t i = 0; i < sizeof items / sizeof *items; i++) {
            bold(b, 1); segp(b, &rem, C_CYAN, "%s", items[i][0]); bold(b, 0);
            segp(b, &rem, C_TEXT, " %s  ", items[i][1]);
        }
    } else {
        bgc(b, C_BAR); pad(b, W); at(b, H, 2); bgc(b, C_BAR);
        rem = W - 2;
        keychip(b, &rem, C_BAR, "^A q", "unplug"); keychip(b, &rem, C_BAR, "^A ?", "help");
        keychip(b, &rem, C_BAR, "^A c", "clear");  keychip(b, &rem, C_BAR, "^A h", "hex");
        keychip(b, &rem, C_BAR, "^A e", "echo");   keychip(b, &rem, C_BAR, "^A b", "baud");
        keychip(b, &rem, C_BAR, "^]", "exit");
    }
    sb_puts(b, "\x1b[?7h\0338\x1b[?2026l");
    write_all(STDOUT_FILENO, b->d, b->n);
    s->last_bar = t;
}

static void sess_note(sess_t *s, rgb_t col, const char *fmt, ...) {
    char msg[300]; va_list ap; va_start(ap, fmt); vsnprintf(msg, sizeof msg, fmt, ap); va_end(ap);
    sb_t *b = &F; b->n = 0;
    if (!s->atbol || s->hexcol) sb_puts(b, "\r\n");
    sb_puts(b, "\x1b[0m"); bgc(b, C_BG);
    fgc(b, C_DIMMER); sb_puts(b, "┄┄ "); fgc(b, col); sb_puts(b, msg); fgc(b, C_DIMMER); sb_puts(b, " ┄┄");
    base_style(b); sb_puts(b, "\r\n");
    s->atbol = 1; s->hexcol = 0;
    write_all(STDOUT_FILENO, b->d, b->n);
}

/* rewrite SGR so "reset/default" lands on our theme instead of the terminal's */
static void sgr_rewrite(sb_t *b, const char *params) {
    char tmp[96]; scopy(tmp, sizeof tmp, params);
    char *tok[40]; int nt = 0; char *p = tmp;
    tok[nt++] = p;
    while (*p) { if (*p == ';') { *p = 0; if (nt < 40) tok[nt++] = p + 1; } p++; }
    sb_puts(b, "\x1b["); int first = 1;
    for (int i = 0; i < nt; i++) {
        const char *tk = tok[i];
        if (!first) sb_putc(b, ';');
        first = 0;
        if (!*tk || !strcmp(tk, "0") || !strcmp(tk, "00")) {
            sb_puts(b, "0;"); color_params(b, 38, C_TEXT); sb_putc(b, ';'); color_params(b, 48, C_BG);
        } else if (!strcmp(tk, "39")) color_params(b, 38, C_TEXT);
        else if (!strcmp(tk, "49")) color_params(b, 48, C_BG);
        else if ((!strcmp(tk, "38") || !strcmp(tk, "48") || !strcmp(tk, "58")) && i + 1 < nt) {
            sb_puts(b, tk);
            int extra = !strcmp(tok[i + 1], "5") ? 2 : !strcmp(tok[i + 1], "2") ? 4 : 0;
            for (int k = 0; k < extra && i + 1 < nt; k++) { i++; sb_putc(b, ';'); sb_puts(b, tok[i]); }
        } else sb_puts(b, tk);
    }
    sb_putc(b, 'm');
}

/* device bytes → screen, through a small VT filter that keeps our chrome intact */
static void filt_byte(sess_t *s, sb_t *b, unsigned char c) {
    switch (s->st) {
    case S_GND:
        if (c == 0x1b) { s->st = S_ESC; return; }
        if (c == '\n') { sb_putc(b, '\n'); s->atbol = 1; return; }
        if (c == '\r') { sb_putc(b, '\r'); s->atbol = 1; return; }
        if (c == '\t' || c == '\b') { sb_putc(b, (char)c); return; }
        if (c < 0x20 || c == 0x7f) return;
        sb_putc(b, (char)c); s->atbol = 0;
        return;
    case S_ESC:
        if (c == '[') { s->st = S_CSI; s->csin = 0; return; }
        if (c == ']' || c == 'P' || c == 'X' || c == '^' || c == '_') { s->st = S_STR; return; }
        if (c >= 0x20 && c <= 0x2f) return;        /* intermediate: eat the final byte next */
        s->st = S_GND; return;
    case S_CSI:
        if (c >= 0x40 && c <= 0x7e) {
            s->st = S_GND; s->csi[s->csin] = 0;
            char lead = s->csin ? s->csi[0] : 0;
            if (lead == '?' || lead == '>' || lead == '<' || lead == '=') return;   /* private modes */
            for (int i = 0; i < s->csin; i++) if (s->csi[i] >= 0x20 && s->csi[i] <= 0x2f) return;
            switch (c) {
            case 'm': sgr_rewrite(b, s->csi); break;
            case 'K': case 'A': case 'B': case 'C': case 'D': case 'G': case 'E': case 'F':
            case 'X': case 'P': case '@':
                sb_puts(b, "\x1b["); sb_putn(b, s->csi, (size_t)s->csin); sb_putc(b, (char)c); break;
            case 'J': { int pj = atoi(s->csi); if (pj == 2 || pj == 3) { clear_area(b); s->atbol = 1; } break; }
            default: break;    /* cursor addressing, scroll regions etc: dropped */
            }
            return;
        }
        if (s->csin < (int)sizeof s->csi - 1) s->csi[s->csin++] = (char)c; else s->st = S_GND;
        return;
    case S_STR:
        if (c == 0x07) s->st = S_GND; else if (c == 0x1b) s->st = S_STR_ESC;
        return;
    case S_STR_ESC:
        s->st = c == '\\' ? S_GND : S_STR;
        return;
    }
}

static void hex_byte(sess_t *s, sb_t *b, unsigned char c) {
    rgb_t col = (c == 0x0a || c == 0x0d) ? C_YEL : (c >= 0x20 && c < 0x7f) ? C_CYAN : c == 0 ? C_DIMMER : C_MAG;
    fgc(b, col); sb_printf(b, "%02X ", c);
    s->hexcol++; s->atbol = 0;
    if (s->hexcol >= 16 || c == 0x0a) { sb_puts(b, "\r\n"); s->hexcol = 0; s->atbol = 1; }
}

static void sess_show_rx(sess_t *s, const unsigned char *d, ssize_t n) {
    sb_t *b = &F; b->n = 0;
    for (ssize_t i = 0; i < n; i++) { if (s->hex) hex_byte(s, b, d[i]); else filt_byte(s, b, d[i]); }
    if (s->hex) fgc(b, C_TEXT);
    write_all(STDOUT_FILENO, b->d, b->n);
}

static int port_write(int fd, const unsigned char *d, size_t n) {
    size_t o = 0;
    while (o < n) {
        ssize_t k = write(fd, d + o, n - o);
        if (k > 0) { o += (size_t)k; continue; }
        if (k < 0 && (errno == EAGAIN || errno == EINTR)) {
            struct pollfd p = { fd, POLLOUT, 0 };
            if (poll(&p, 1, 500) <= 0) return -1;
            continue;
        }
        return -1;
    }
    return 0;
}

static void sess_help(sess_t *s) {
    static const char *lines[][2] = {
        { "^A q / ^A x", "unplug, back to the port list" }, { "^]", "unplug immediately" },
        { "^A c", "clear the screen" }, { "^A e", "toggle local echo" }, { "^A h", "toggle hex view" },
        { "^A l", "cycle what Enter sends: CR · LF · CRLF" }, { "^A b / ^A B", "next / previous baud rate (live)" },
        { "^A d / ^A r", "toggle DTR / RTS lines (e.g. reset an ESP32)" }, { "^A k", "send a BREAK" },
        { "^A a", "send a literal Ctrl-A" },
    };
    sb_t *b = &F; b->n = 0;
    if (!s->atbol || s->hexcol) sb_puts(b, "\r\n");
    for (size_t i = 0; i < sizeof lines / sizeof *lines; i++) {
        sb_puts(b, "\x1b[0m"); bgc(b, C_BG);
        fgc(b, C_DIMMER); sb_puts(b, "  ┃ "); fgc(b, C_CYAN); bold(b, 1); sb_printf(b, "%-12s", lines[i][0]);
        bold(b, 0); fgc(b, C_TEXT); sb_puts(b, lines[i][1]); sb_puts(b, "\r\n");
    }
    base_style(b);
    s->atbol = 1; s->hexcol = 0;
    write_all(STDOUT_FILENO, b->d, b->n);
}

static void toggle_line(sess_t *s, int bit, int *state, const char *name) {
    int fl = bit;
    if (ioctl(s->fd, *state ? TIOCMBIC : TIOCMBIS, &fl) < 0) { sess_note(s, C_ORANGE, "%s control not supported on this port", name); return; }
    *state = !*state;
    sess_note(s, *state ? C_GREEN : C_ORANGE, "%s %s", name, *state ? "asserted" : "released");
}

/* returns 1 to leave the session */
static int sess_input(sess_t *s, const unsigned char *in, ssize_t n) {
    unsigned char out[1024]; size_t on = 0;
    sb_t echo = { 0 };
    app_t *a = s->a;
    for (ssize_t i = 0; i < n; i++) {
        unsigned char c = in[i];
        if (s->cmd) {
            s->cmd = 0;
            if (on) { port_write(s->fd, out, on); s->tx += on; on = 0; }
            switch (c) {
            case 'q': case 'x': case 'Q': case 'X': case 0x11: free(echo.d); return 1;
            case 'c': { sb_t *b = &F; b->n = 0; clear_area(b); write_all(STDOUT_FILENO, b->d, b->n); s->atbol = 1; s->hexcol = 0; break; }
            case 'e': s->echo = !s->echo; sess_note(s, C_YEL, "local echo %s", s->echo ? "ON" : "off"); break;
            case 'h':
                if (s->hex && s->hexcol) write_all(STDOUT_FILENO, "\r\n", 2);
                s->hexcol = 0; s->hex = !s->hex;
                sess_note(s, C_PINK, "hex view %s", s->hex ? "ON" : "off"); break;
            case 'l': a->eol = (a->eol + 1) % 3; sess_note(s, C_ICE, "Enter now sends %s", EOLS[a->eol]); break;
            case 'b': case 'B':
                a->baud_idx = (a->baud_idx + (c == 'b' ? 1 : NBAUDS - 1)) % NBAUDS;
                if (port_config(s->fd, a) < 0) sess_note(s, C_RED, "baud %d rejected: %s", BAUDS[a->baud_idx].v, strerror(errno));
                else sess_note(s, C_YEL, "baud set to %d", BAUDS[a->baud_idx].v);
                break;
            case 'd': toggle_line(s, TIOCM_DTR, &s->dtr, "DTR"); break;
            case 'r': toggle_line(s, TIOCM_RTS, &s->rts, "RTS"); break;
            case 'k': tcsendbreak(s->fd, 0); sess_note(s, C_ORANGE, "BREAK sent"); break;
            case 'a': case 0x01: out[on++] = 0x01; break;
            case '?': sess_help(s); break;
            default: sess_note(s, C_DIM, "unknown command — ^A ? for help"); break;
            }
            sess_bars(s);
            continue;
        }
        if (c == 0x01) { s->cmd = 1; sess_bars(s); continue; }
        if (c == 0x1d) { free(echo.d); return 1; }
        if (on > sizeof out - 4) { port_write(s->fd, out, on); s->tx += on; on = 0; }
        if (c == '\r') {
            if (a->eol == 0) out[on++] = '\r';
            else if (a->eol == 1) out[on++] = '\n';
            else { out[on++] = '\r'; out[on++] = '\n'; }
        } else out[on++] = c;
        if (s->echo) {
            if (!echo.n) fgc(&echo, C_YEL);
            if (c == '\r') { sb_puts(&echo, "\r\n"); s->atbol = 1; }
            else if (c >= 0x20 && c != 0x7f) { sb_putc(&echo, (char)c); s->atbol = 0; }
        }
    }
    if (on) { if (port_write(s->fd, out, on) == 0) s->tx += on; }
    if (echo.n) { fgc(&echo, C_TEXT); write_all(STDOUT_FILENO, echo.d, echo.n); }
    free(echo.d);
    return 0;
}

static void enter_menu_screen(void) {
    const char *s = "\x1b[r\x1b[0m\x1b]112\x07\x1b[?25l\x1b[?7l\x1b[2J";
    write_all(STDOUT_FILENO, s, strlen(s));
}

static void session_run(app_t *a, const char *path, const char *shown, pid_t sim) {
    char err[400];
    int fd = port_open(path, shown, a, err, sizeof err);
    if (fd < 0) { set_msg(a, M_ERR, "%s", err); sim_kill(sim); return; }
    sess_t S; memset(&S, 0, sizeof S);
    sess_t *s = &S;
    s->fd = fd; s->shown = shown; s->a = a; s->atbol = 1; s->dtr = 1; s->rts = 1;
    s->started = now();
    int ml; if (ioctl(fd, TIOCMGET, &ml) == 0) { s->dtr = !!(ml & TIOCM_DTR); s->rts = !!(ml & TIOCM_RTS); }

    /* paint the session chrome */
    sb_t *b = &F; b->n = 0;
    sb_puts(b, "\x1b[0m\x1b[?7l"); bgc(b, C_BG);
    for (int r = 1; r <= H; r++) { at(b, r, 1); pad(b, W); }
    sb_printf(b, "\x1b[?7h\x1b[2;%dr", H - 1);
    sb_puts(b, "\x1b]12;#05d9e8\x07\x1b[?25h");
    at(b, 2, 1); base_style(b);
    write_all(STDOUT_FILENO, b->d, b->n);
    sess_bars(s);
    char ts[32]; time_t tt = time(NULL); struct tm tm; localtime_r(&tt, &tm); strftime(ts, sizeof ts, "%H:%M:%S", &tm);
    sess_note(s, C_CYAN, "connected to %s at %d %s · %s", shown, BAUDS[a->baud_idx].v, FRAMES[a->frame_idx].name, ts);

    unsigned long last_rx = 0, last_tx = 0;
    for (;;) {
        if (g_quit) break;
        if (g_winch) {
            g_winch = 0; get_size();
            b->n = 0; sb_printf(b, "\x1b[2;%dr", H - 1); at(b, H - 1, 1);
            write_all(STDOUT_FILENO, b->d, b->n);
            sess_bars(s);
        }
        struct pollfd p[2] = { { STDIN_FILENO, POLLIN, 0 }, { fd, POLLIN, 0 } };
        int np = s->lost ? 1 : 2;
        int r = poll(p, (nfds_t)np, 200);
        if (r < 0 && errno != EINTR) break;
        if (r > 0 && np == 2 && p[1].revents) {
            int died = 0;
            if (p[1].revents & POLLIN) {
                unsigned char buf[8192];
                ssize_t n = read(fd, buf, sizeof buf);
                if (n > 0) { s->rx += (unsigned long)n; sess_show_rx(s, buf, n); }
                else if (n == 0 || (errno != EAGAIN && errno != EINTR)) died = 1;
            } else if (p[1].revents & (POLLHUP | POLLERR | POLLNVAL)) died = 1;
            if (died) {
                s->lost = 1;
                sess_note(s, C_RED, "disconnected: %s is no longer available", shown);
                sess_bars(s);
            }
        }
        if (r > 0 && (p[0].revents & POLLIN)) {
            unsigned char in[512];
            ssize_t n = read(STDIN_FILENO, in, sizeof in);
            if (n > 0) {
                if (s->lost) break;
                if (sess_input(s, in, n)) break;
            }
        }
        double t = now();
        if ((s->rx != last_rx || s->tx != last_tx) ? t - s->last_bar > 0.1 : t - s->last_bar > 0.5) {
            last_rx = s->rx; last_tx = s->tx;
            sess_bars(s);
        }
    }
    close(fd);
    sim_kill(sim);
    enter_menu_screen();
    set_msg(a, M_INFO, "Closed %s · received %s, sent %s · %ds", shown, human(s->rx), human(s->tx), (int)(now() - s->started));
}

/* ═══ menu loop ═════════════════════════════════════════════════════════════ */
static void do_connect(app_t *a) {
    if (a->n == 0) { set_msg(a, M_WARN, "No ports found. Plug in a device and it will appear here"); return; }
    port_t p = a->ports[a->sel];
    if (p.ghost) { set_msg(a, M_WARN, "%s is an unused UART slot with no hardware", p.dev); return; }
    if (a->demo) {
        if (!p.access_ok) {
            set_msg(a, M_ERR, "Permission denied: %s. Fix: sudo usermod -aG %s $USER, then log out and back in", p.dev, p.group);
            return;
        }
        char path[128];
        plug_anim(p.dev);
        pid_t pid = sim_spawn(p.demo_id, path, sizeof path);
        if (pid < 0) { set_msg(a, M_ERR, "Demo device failed: could not create a pty: %s", strerror(errno)); return; }
        g_sim = pid;
        session_run(a, path, p.dev, pid);
    } else {
        plug_anim(p.dev);
        session_run(a, p.dev, p.dev, 0);
    }
    rescan(a, 1);
}

static void menu_loop(app_t *a) {
    rescan(a, 1);
    if (!a->demo) set_msg(a, M_INFO, "Found %d port%s", a->n, a->n == 1 ? "" : "s");
    else set_msg(a, M_INFO, "Demo mode: fake ports and a simulated device, no real hardware is used");
    double last_scan = now();
    while (!g_quit) {
        if (g_winch) { g_winch = 0; get_size(); }
        draw_menu(a);
        struct pollfd p = { STDIN_FILENO, POLLIN, 0 };
        int r = poll(&p, 1, 120);
        if (r > 0 && (p.revents & POLLIN)) {
            int k = read_key();
            switch (k) {
            case K_UP: case 'k': if (a->sel > 0) a->sel--; break;
            case K_DOWN: case 'j': if (a->sel < a->n - 1) a->sel++; break;
            case K_HOME: case 'g': a->sel = 0; break;
            case K_END: case 'G': a->sel = a->n ? a->n - 1 : 0; break;
            case K_PGUP: a->sel -= 8; if (a->sel < 0) a->sel = 0; break;
            case K_PGDN: a->sel += 8; if (a->sel >= a->n) a->sel = a->n ? a->n - 1 : 0; break;
            case K_LEFT: case 'h': case '-': if (a->baud_idx > 0) a->baud_idx--; break;
            case K_RIGHT: case 'l': case '+': case '=': if (a->baud_idx < NBAUDS - 1) a->baud_idx++; break;
            case 'm': a->frame_idx = (a->frame_idx + 1) % NFRAMES; break;
            case 'f': a->flow_idx = (a->flow_idx + 1) % 3; break;
            case 'e': a->eol = (a->eol + 1) % 3; break;
            case 'a': a->show_all = !a->show_all; rescan(a, 1);
                      set_msg(a, M_INFO, a->show_all ? "Showing unused ttyS slots" : "Hiding unused ttyS slots"); break;
            case 'r': rescan(a, 1); set_msg(a, M_OK, "Rescanned: %d port%s", a->n, a->n == 1 ? "" : "s"); break;
            case K_ENTER: case ' ': do_connect(a); last_scan = now(); break;
            case 'q': case 'Q': case K_ESC: case 3: return;
            default:
                if (k >= '1' && k <= '9' && k - '1' < a->n) a->sel = k - '1';
                break;
            }
        }
        if (now() - last_scan > 1.0) { rescan(a, 0); last_scan = now(); }
    }
}

/* ═══ cli ═══════════════════════════════════════════════════════════════════ */
static void list_ports(int show_all) {
    static port_t ps[MAX_PORTS];
    int n = scan_ports(ps, MAX_PORTS, show_all), col = isatty(STDOUT_FILENO);
    if (!n) { printf("no serial ports found%s\n", show_all ? "" : " (try --all)"); return; }
    for (int i = 0; i < n; i++) {
        port_t *p = &ps[i];
        char vp[16] = "";
        if (p->vid[0]) snprintf(vp, sizeof vp, "%s:%s", p->vid, p->pid);
        if (col) printf("\x1b[1;36m%-14s\x1b[0m \x1b[35m%-11s\x1b[0m %-10s \x1b[33m%-9s\x1b[0m %s%s\x1b[0m\n",
                        p->dev, p->kind, p->driver, vp, p->access_ok ? "" : "\x1b[31m[no access] ", p->desc);
        else printf("%-14s %-11s %-10s %-9s %s%s\n", p->dev, p->kind, p->driver, vp, p->access_ok ? "" : "[no access] ", p->desc);
    }
}

static void usage(void) {
    printf("plug " VERSION " - serial port picker and terminal\n\n"
           "usage: plug [options] [device]\n\n"
           "  -b, --baud N        baud rate (default 115200)\n"
           "  -m, --frame F       8N1 8E1 8O1 7E1 7O1 8N2 (default 8N1)\n"
           "  -f, --flow F        none | rtscts | xonxoff\n"
           "  -l, --list          print ports and exit\n"
           "  -a, --all           include unused ttyS slots\n"
           "      --demo          fake ports + simulated device, no hardware needed\n"
           "      --256           force 256-color mode\n"
           "      --truecolor     force 24-bit color\n"
           "  -h, --help          this\n\n"
           "  device              plug straight into e.g. /dev/ttyUSB0 (or just ttyUSB0)\n\n"
           "in a session: Ctrl-A ? for commands, Ctrl-] to unplug\n");
}

int main(int argc, char **argv) {
    app_t *a = &APP;
    memset(a, 0, sizeof *a);
    a->t0 = now();
    for (int i = 0; i < NBAUDS; i++) if (BAUDS[i].v == 115200) a->baud_idx = i;
    int list = 0, force256 = 0, forcetc = 0;
    static struct option opts[] = {
        { "baud", required_argument, 0, 'b' }, { "frame", required_argument, 0, 'm' },
        { "flow", required_argument, 0, 'f' }, { "list", no_argument, 0, 'l' },
        { "all", no_argument, 0, 'a' }, { "demo", no_argument, 0, 'D' },
        { "256", no_argument, 0, '2' }, { "truecolor", no_argument, 0, 'T' },
        { "help", no_argument, 0, 'h' }, { "version", no_argument, 0, 'V' }, { 0, 0, 0, 0 },
    };
    int o;
    while ((o = getopt_long(argc, argv, "b:m:f:lahV", opts, NULL)) != -1) {
        switch (o) {
        case 'b': {
            int v = atoi(optarg), found = -1;
            for (int i = 0; i < NBAUDS; i++) if (BAUDS[i].v == v) found = i;
            if (found < 0) { fprintf(stderr, "plug: unsupported baud rate %s\n", optarg); return 2; }
            a->baud_idx = found; break;
        }
        case 'm': {
            int found = -1;
            for (int i = 0; i < NFRAMES; i++) if (!strcasecmp(FRAMES[i].name, optarg)) found = i;
            if (found < 0) { fprintf(stderr, "plug: unknown frame '%s' (try 8N1)\n", optarg); return 2; }
            a->frame_idx = found; break;
        }
        case 'f':
            if (!strcasecmp(optarg, "none")) a->flow_idx = 0;
            else if (!strncasecmp(optarg, "rts", 3) || !strcasecmp(optarg, "hw")) a->flow_idx = 1;
            else if (!strncasecmp(optarg, "xon", 3) || !strcasecmp(optarg, "sw")) a->flow_idx = 2;
            else { fprintf(stderr, "plug: unknown flow '%s'\n", optarg); return 2; }
            break;
        case 'l': list = 1; break;
        case 'a': a->show_all = 1; break;
        case 'D': a->demo = 1; break;
        case '2': force256 = 1; break;
        case 'T': forcetc = 1; break;
        case 'V': printf("plug " VERSION "\n"); return 0;
        case 'h': usage(); return 0;
        default: usage(); return 2;
        }
    }
    const char *ct = getenv("COLORTERM");
    g_truecolor = ct && (strstr(ct, "truecolor") || strstr(ct, "24bit"));
    if (force256) g_truecolor = 0;
    if (forcetc) g_truecolor = 1;

    if (list) { list_ports(a->show_all); return 0; }
    if (!isatty(STDIN_FILENO) || !isatty(STDOUT_FILENO)) { fprintf(stderr, "plug: needs an interactive terminal (use --list for scripts)\n"); return 1; }

    char direct[PATH_MAX] = "";
    if (optind < argc) {
        if (argv[optind][0] == '/') scopy(direct, sizeof direct, argv[optind]);
        else snprintf(direct, sizeof direct, "/dev/%s", argv[optind]);
    }
    gethostname(g_host, sizeof g_host - 1);

    struct sigaction sa; memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_winch; sigaction(SIGWINCH, &sa, NULL);
    sa.sa_handler = on_term; sigaction(SIGTERM, &sa, NULL); sigaction(SIGHUP, &sa, NULL); sigaction(SIGINT, &sa, NULL);
    sa.sa_handler = on_fatal; sigaction(SIGSEGV, &sa, NULL); sigaction(SIGABRT, &sa, NULL); sigaction(SIGBUS, &sa, NULL);
    signal(SIGPIPE, SIG_IGN);

    term_raw();
    atexit(cleanup);
    const char *enter = "\x1b[?1049h\x1b[?25l\x1b[?7l\x1b[H\x1b[2J";
    write_all(STDOUT_FILENO, enter, strlen(enter));
    get_size();

    if (direct[0]) {
        plug_anim(direct);
        session_run(a, direct, direct, 0);
        cleanup();
        if (a->msg_kind == M_ERR) { fprintf(stderr, "plug: %s\n", a->msg); return 1; }
        printf("plug: %s\n", a->msg);
        return 0;
    }
    menu_loop(a);
    cleanup();
    printf("plug: closed\n");
    return 0;
}
