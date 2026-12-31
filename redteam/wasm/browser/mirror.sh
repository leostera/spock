#!/bin/sh
# A local copy of the deployed playground with another spock_wasm package, so a build can be tried
# on the real page before it ships: the page's HTML, CSS, fonts and modules (what it and its
# Worker import, followed one level) from BASE, and PKG (wasm-bindgen --target web output with
# js/spock.js, as crates/spock_wasm/build.sh makes it) as /try/pkg.
# usage: mirror.sh PKG DIR [BASE=https://spocklang.dev] [COMMIT]
#        node mirror_server.mjs DIR 8772; node try_sweep.mjs --url http://127.0.0.1:8772/try ...
set -eu
PKG=$1; DIR=$2; BASE=${3:-https://spocklang.dev}; COMMIT=${4:-local}
rm -rf "$DIR" && mkdir -p "$DIR/try/pkg"
fetch() { mkdir -p "$DIR/$(dirname "$1")"; curl -sfL "$BASE/$1" -o "$DIR/$1" || echo "mirror.sh: no $BASE/$1" >&2; }
curl -sfL "$BASE/try" -o "$DIR/try/index.html"
for p in $(grep -o '\(href\|src\)="/[^"]*"' "$DIR/try/index.html" | sed 's/.*="\/\(.*\)"/\1/' | sort -u); do
  case "$p" in ""|try|try/) ;; *) fetch "$p" ;; esac
done
fetch try/worker.js
for js in "$DIR/try/play.js" "$DIR/try/worker.js"; do
  [ -f "$js" ] || continue
  for m in $(grep -o "from '\./[^']*'" "$js" | sed "s/from '\.\/\(.*\)'/\1/" | grep -v '^pkg/' | sort -u); do fetch "try/$m"; done
done
cp "$PKG"/* "$DIR/try/pkg/"
printf '{ "version": "mirror", "commit": "%s" }\n' "$COMMIT" > "$DIR/try/pkg/build.json"
ls -R "$DIR" | head -40
