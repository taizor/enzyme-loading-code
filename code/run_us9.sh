cd /home/claude/atlas/atlas
SKIPW="d g m g m g m g m" PART=$1/2 timeout 7100 python3 -u unsafe_superset.py 9 > unsafe_superset9_$1.log 2>&1
