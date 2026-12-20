"""Phase 18: from the triangle search (b2_all.json) and the hull (hull2.json): coneN.json (class -> triangle) and
base.json (hull vertices + classes without a triangle)."""
import json
a = json.load(open('b2_all.json')); h = json.load(open('hull2.json'))
json.dump({'cone': {k: v for k, v in a['res'].items() if v != 'vertex'}}, open('coneN.json', 'w'))
json.dump({'base': sorted(h['hullNF'] + a['fail'])}, open('base.json', 'w'))
print(len(a['res']), a['fail'])
