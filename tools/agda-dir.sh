#!/bin/sh
# Make DIR a writable AGDA_DIR for by-vampire:
#
#   tools/agda-dir.sh DIR
#   export AGDA_DIR=DIR
#
# It links the libraries and defaults files of Agda's current AGDA_DIR
# (e.g. the read-only one of Agda from Nix) into DIR, and writes DIR/executables
# from tools/executables with the paths of this machine.  Rerun it when the
# current libraries change (e.g. after rebuilding a Nix environment); an
# existing DIR/executables is kept.
#
# The paths: VAMPIRE (default: vampire on the PATH) and ISING (default:
# ~/src/isinglass/ising), tools/ising-term.py of this repository.
set -e

if [ $# -ne 1 ]; then
  echo "usage: [VAMPIRE=path] [ISING=path] $0 DIR" >&2
  exit 2
fi
mkdir -p "$1"
dir=$(cd "$1" && pwd)
tools=$(cd "$(dirname "$0")" && pwd)

# Agda's AGDA_DIR without ours, e.g. the one its Nix wrapper sets by default
src=$(env -u AGDA_DIR agda --print-agda-app-dir)
if [ "$src" = "$dir" ]; then
  echo "$dir is already Agda's default AGDA_DIR" >&2
  exit 1
fi

for f in libraries defaults; do
  if [ -e "$src/$f" ]; then
    ln -sfn "$(readlink -f "$src/$f")" "$dir/$f"
    echo "linked $dir/$f -> $(readlink "$dir/$f")"
  fi
done

if [ -e "$dir/executables" ]; then
  echo "kept $dir/executables"
else
  vampire=${VAMPIRE:-$(command -v vampire || echo /path/to/vampire)}
  ising=${ISING:-~/src/isinglass/ising}
  sed -e "s#^/usr/local/bin/vampire\$#$vampire#" \
      -e "s#^~/src/isinglass/ising\$#$ising#" \
      -e "s#^/path/to/2025-agda-vampire/tools/#$tools/#" \
      "$tools/executables" > "$dir/executables"
  echo "wrote $dir/executables:"
  grep -v '^--' "$dir/executables" | grep . | sed 's/^/  /'
fi

echo "now: export AGDA_DIR=$dir"
