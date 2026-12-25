#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")/.."
test "$1" = --local-only
shasum -a 256 -c SHA256SUMS
test "$(cat *.log|wc -l|tr -d ' ')" = 12
! grep -vF 'depends on axioms: [propext, Classical.choice, Quot.sound]' *.log || exit 1
! grep -nE 'sorry|admit|native_decide|^axiom |/Users/|/home/|CHECK|TODO' *.lean ShortPeriods.typ || exit 1
for t in spz_short spz_relative spz_absolute spz_reduction OMA.solution;do grep -F "$t'" *.log >/dev/null;done
test "$(shasum -a 256 ShortPeriods.pdf|cut -d' ' -f1)" = c944c95b433e5c6185db0c2f9c4f7dcee78f60ab68612fb915745d02c7e29d5c
test "$(shasum -a 256 SpectrumOriginal.lean|cut -d' ' -f1)" = 42ffa3f6fbdc699c293c8a8e0382ce8ecbdcd1f24a4fca6be404bd98b88af227
test "$(shasum -a 256 Repeated.lean|cut -d' ' -f1)" = 5b66255f482d412fc86187ec1dcf40c583c05cec8c101ad23034f755ad9d3049
node --experimental-strip-types scripts/check.ts
if test -e ShortPeriods-Sources.zip;then
unzip -tq ShortPeriods-Sources.zip
while read -r digest file; do test "$(unzip -p ShortPeriods-Sources.zip "$file"|shasum -a 256|cut -d' ' -f1)" = "$digest"; done < SHA256SUMS
fi
echo PASS
