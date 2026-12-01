"""Run a verifier under an audit hook that records every file it opens (python3 -I lib/audit_run.py LOG verifier.py ARGS).

The list of opened files is written to LOG (JSON) after the run, so verify.py can check that a verifier reads only
the files declared for it in VERIFIERS.json and nothing under code/.
"""
import json, os, runpy, sys

log, script = sys.argv[1], sys.argv[2]
opened = set()


def hook(event, args):
    if event == 'open' and args and isinstance(args[0], (str, bytes)):
        p = args[0].decode() if isinstance(args[0], bytes) else args[0]
        mode = args[1] if len(args) > 1 and isinstance(args[1], str) else 'r'
        flags = args[2] if len(args) > 2 and isinstance(args[2], int) else 0
        writing = any(c in mode for c in 'wax+') or (flags & (os.O_WRONLY | os.O_RDWR))
        opened.add(('w:' if writing else '') + os.path.realpath(p))


sys.addaudithook(hook)
sys.argv = [script] + sys.argv[3:]
code = 0
try:
    runpy.run_path(script, run_name='__main__')
except SystemExit as e:
    code = e.code if isinstance(e.code, int) else (0 if e.code is None else 1)
finally:
    json.dump(sorted(opened), open(log, 'w'))
sys.exit(code)
