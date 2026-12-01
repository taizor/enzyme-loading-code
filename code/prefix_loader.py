"""Use the leading part of another script as a library.

Several proof scripts reuse the definitions at the top of another script, whose later part runs a computation that
is not wanted.  prefix_src(path, end, start=None) returns the source of `path` from `start` (or from the top) up to
the marker `end`, after checking that each marker occurs exactly once, and prints the SHA-256 of that part to
stderr, so the log records exactly which code was reused.  The caller executes it as before (exec), so the
computation is unchanged; a renamed or duplicated marker now stops the run instead of silently changing what is
loaded.
"""
import hashlib, sys


def prefix_src(path, end, start=None):
    src = open(path).read()
    for m in [end] + ([start] if start is not None else []):
        c = src.count(m)
        if c != 1:
            sys.exit(f'prefix_src: marker {m!r} occurs {c} times in {path}')
    i = src.index(start) if start is not None else 0
    j = src.index(end)
    if j <= i:
        sys.exit(f'prefix_src: in {path} the end marker {end!r} comes before the start marker')
    part = src[i:j]
    print(f'[prefix_src] {path} [{start!r} .. {end!r}) sha256 {hashlib.sha256(part.encode()).hexdigest()[:16]}',
          file=sys.stderr, flush=True)
    return part
