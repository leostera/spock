#!/bin/sh
# Builds spock's wasm module (crates/spock_wasm/build.sh, RFD0011) into public/try/pkg for the
# playground, with build.json saying which spock it is. `bun run deploy` runs it first, so the
# site always ships the wasm of the commit it is deployed from.
set -eu
site="$(cd "$(dirname "$0")/.." && pwd)"
repo="$(cd "$site/../.." && pwd)"

# build.sh reads the module from the repository's own target/.
unset CARGO_TARGET_DIR
# The wasm32 target is rustup's; a cargo from elsewhere first on the PATH may not have it.
if command -v rustup >/dev/null 2>&1; then
  PATH="$(dirname "$(rustup which cargo)"):$PATH"
fi
PATH="$PATH:$HOME/.cargo/bin"
export PATH

sh "$repo/crates/spock_wasm/build.sh"

out="$site/public/try/pkg"
rm -rf "$out"
mkdir -p "$out"
# The page's script imports spock.js, which imports spock_wasm.js; the raw bindings' types and
# package.json aren't needed.
cp "$repo/crates/spock_wasm/pkg/spock.js" "$repo/crates/spock_wasm/pkg/spock_wasm.js" \
  "$repo/crates/spock_wasm/pkg/spock_wasm_bg.wasm" "$out/"
version="$(sed -n 's/^version = "\(.*\)"$/\1/p' "$repo/Cargo.toml" | head -1)"
commit="$(git -C "$repo" rev-parse --short HEAD)"
dirty=""
git -C "$repo" diff --quiet HEAD -- crates || dirty="+"
printf '{ "version": "%s", "commit": "%s%s" }\n' "$version" "$commit" "$dirty" > "$out/build.json"
echo "wasm.sh: spock $version ($commit$dirty), $(wc -c < "$out/spock_wasm_bg.wasm" | tr -d ' ') bytes of wasm in $out"
