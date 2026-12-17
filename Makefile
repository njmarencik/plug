CC      ?= cc
CFLAGS  ?= -O2 -Wall -Wextra
PREFIX  ?= /usr/local

plug: plug.c
	$(CC) $(CFLAGS) -o $@ $< $(LDFLAGS)

install: plug
	install -Dm755 plug $(DESTDIR)$(PREFIX)/bin/plug

uninstall:
	rm -f $(DESTDIR)$(PREFIX)/bin/plug

clean:
	rm -f plug

.PHONY: install uninstall clean
