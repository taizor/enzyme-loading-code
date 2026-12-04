"""Run a verifier with a probe on the damaged lines (v2.12, negative-test soundness). Usage (from lib/dmg.py):
    python3 -I -B dmgrun.py <hit file> <damaged file> <first line> <last line> <verifier> [args...]
sys.monitoring reports the first execution of any of the damaged lines (in the main process or in a forked worker) by
creating <hit file>; every other location is disabled after its first event, so the probe costs almost nothing."""
import os, runpy, sys

hit, target, lo, hi, script = sys.argv[1], os.path.realpath(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
M = sys.monitoring
TOOL = M.DEBUGGER_ID


def on_line(code, line):
    if lo <= line <= hi and os.path.realpath(code.co_filename) == target:
        open(hit, 'w').close()
    return M.DISABLE


M.use_tool_id(TOOL, 'damage-probe')
M.register_callback(TOOL, M.events.LINE, on_line)
M.set_events(TOOL, M.events.LINE)
sys.argv = [script] + sys.argv[6:]
runpy.run_path(script, run_name='__main__')
