#!/usr/bin/env bash
# usage: finalize.sh LEAN_DOI PAPER_DOI YYYY-MM-DD OUTDIR      fills in the DOIs, builds the files for GitHub and Zenodo (the repository itself is not changed)
set -euo pipefail
L=$1; P=$2; D=$3; O=$4; H=$(cd "$(dirname "$0")" && pwd); R=/home/claude/lean-theorem25
[[ $L =~ ^10\.5281/zenodo\.[0-9]+$ && $P =~ ^10\.5281/zenodo\.[0-9]+$ && $L != "$P" ]] || { echo "DOI?"; exit 1; }
[ ! -e "$O" ] || { echo "exists: $O"; exit 1; }
DT=$(LC_ALL=C date -d "$D" '+%-d %B %Y'); W=$(mktemp -d); mkdir -p "$O/github" "$O/zenodo_lean" "$O/zenodo_paper"
fill() { { grep -rlE '@(LEANDOI|PAPERDOI|DATE|DATETEX)@' "$1" || true; } | while read -r f; do sed -i "s|@LEANDOI@|$L|g;s|@PAPERDOI@|$P|g;s|@DATETEX@|$DT|g;s|@DATE@|$D|g" "$f"; done; }
# Lean
N=enzyme-loading-lean-1.1.0; git -C $R archive --prefix=$N/ lean-graphs | tar x -C "$W"; fill "$W/$N"
python3 -c "import json,sys;json.load(open(sys.argv[1]))" "$W/$N/.zenodo.json"
(cd "$W" && zip -qrX $N.zip $N); cp "$W/$N.zip" $R/main.export.xz $R/graphs.export.xz "$O/zenodo_lean/"
# paper
M=enzyme-sharing-graph-source-1.0; mkdir "$W/$M"; cp -r "$H/paper/." "$W/$M/"; fill "$W/$M"
(cd "$W/$M" && latexmk -pdf -interaction=nonstopmode -halt-on-error enzyme_sharing_graph.tex > "$W/tex.log" 2>&1 && ! grep -E "undefined|Overfull" enzyme_sharing_graph.log && cp enzyme_sharing_graph.pdf "$O/zenodo_paper/Kaneko2026_enzyme_sharing_graph.pdf" && latexmk -C > /dev/null)
(cd "$W" && zip -qrX $M.zip $M && cp $M.zip "$O/zenodo_paper/")
cp "$H/forms/PUBLISH_JA.md" "$O/"; cp "$H/forms/RELEASE_NOTES.md" "$O/github/"; fill "$O"
! grep -rlE '@(LEANDOI|PAPERDOI|DATE|DATETEX)@' "$W/$N" "$W/$M" "$O" || { echo "placeholder left"; exit 1; }
(cd "$O" && sha256sum zenodo_*/* > SHA256SUMS && md5sum zenodo_*/* > MD5SUMS); echo "OK $W"
