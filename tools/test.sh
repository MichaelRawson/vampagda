#!/bin/sh
# Check every file in tests/ (golden tests of Smt and Problem) and in
# examples/, from scratch: a file passes if Agda accepts it or, for a file with a line
#
#   -- expect-error: TEXT
#
# if Agda rejects it with TEXT in the message.
#
#   tools/test.sh [--no-provers]
#
# --no-provers skips the files with --allow-exec, which need Vampire and
# isinglass in Agda's executables file (see tools/executables).
cd "$(dirname "$0")/.." || exit 2
provers=yes
case $1 in
  --no-provers) provers=no ;;
  '') ;;
  *) echo "usage: $0 [--no-provers]" >&2; exit 2 ;;
esac

log=$(mktemp)
trap 'rm -f "$log"' EXIT
failed=0

# check FILE in its directory, after removing its interface so that its
# macros run again
check() {
  dir=$(dirname "$1") file=$(basename "$1")
  name=${file%.agda}
  if [ $provers = no ] && grep -q 'OPTIONS.*--allow-exec' "$1"; then
    printf '%-28s skipped\n' "$1"
    return
  fi
  find "$dir/_build" -name "$name.agdai" -delete 2>/dev/null
  expected=$(sed -n 's/^-- expect-error: //p' "$1")
  start=$(date +%s)
  (cd "$dir" && agda "$file") > "$log" 2>&1
  code=$?
  time=$(( $(date +%s) - start ))s
  if [ -z "$expected" ] && [ $code -eq 0 ]; then
    result=ok
  elif [ -n "$expected" ] && [ $code -ne 0 ] && grep -qF -- "$expected" "$log"; then
    result="ok (fails as expected)"
  else
    result=FAILED
    failed=$((failed + 1))
  fi
  printf '%-28s %-24s %s\n' "$1" "$result" "$time"
  if [ "$result" = FAILED ]; then
    [ -n "$expected" ] && echo "  expected an error with: $expected"
    sed 's/^/  | /' "$log" | tail -20
  fi
}

for f in tests/*.agda; do check "$f"; done
for f in examples/*.agda; do check "$f"; done

# examples/All.agda imports the examples that are expected to check, but
# perhaps not the slow ones: those it leaves out are only noted
for f in examples/*.agda; do
  name=$(basename "$f" .agda)
  [ "$name" = All ] && continue
  grep -q '^-- expect-error: ' "$f" && continue
  grep -q "^import $name\$" examples/All.agda || echo "(examples/All.agda does not import $name)"
done

if [ $failed -ne 0 ]; then
  echo "$failed failed"
  exit 1
fi
echo "all passed"
