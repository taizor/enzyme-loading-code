"""Extract the candidate proof dependencies between numbered results from the LaTeX sources (v2.26, Priority A).

    python3 review/deps/extract.py MANUSCRIPT.tex SUPPLEMENT.tex   -> review/deps/EDGES.tsv

A result's region is its statement and its proof (from its label to the next result label or section). Every reference in the
region to another numbered result (hyperref or "Theorem/Lemma/Proposition/Corollary N") is a candidate edge, with a snippet.
This over-approximates (comparisons, remarks and figures are included): edges are logical dependencies unless
review/deps/OVERRIDES.tsv classifies them as context with a reason (fail-closed)."""
import hashlib, os, re, sys, collections

NAME = r'(?:Theorems?|Lemmas?|Propositions?|Corollar(?:y|ies))'


def regions(tex):
    pos = [(m.start(), m.group(1), m.group(2)) for m in re.finditer(r'\\label\{(st|pf):([^}]*)\}', tex)]
    secs = [m.start() for m in re.finditer(r'\\(?:sub)*section\*?\{', tex)]
    out = collections.defaultdict(list)
    for i, (p, kind, lab) in enumerate(pos):
        end = pos[i + 1][0] if i + 1 < len(pos) else len(tex)
        nxt = [s for s in secs if s > p]
        if nxt:
            end = min(end, nxt[0])
        out[lab].append(tex[p:end])
    return out, {l for _, k, l in pos if k == 'st'}


def num(l):
    m = re.fullmatch(r'(S?)(\d+)([a-z]?)', l)
    return (m.group(1), int(m.group(2))) if m else None


RANGE = re.compile(r'\\hyperref\[st:(S?\d+)\]\{[^}]*\}\s*(?:--|–)\s*\\hyperref\[st:(S?\d+)\]|\b(S\d+)\s*(?:--|–)\s*(S\d+)\b')


def refs(txt):
    r = []
    # ranges of results "A--B" (both hyperrefs, or both S-numbers): every result between A and B
    for m in RANGE.finditer(txt):
        g = [x for x in m.groups() if x]
        a, b = num(g[0]), num(g[1])
        if a and b and a[0] == b[0] and a[1] < b[1] <= a[1] + 60:
            r += [(f'{a[0]}{k}', m.start()) for k in range(a[1], b[1] + 1)]
    for m in re.finditer(r'hyperref\[st:([^\]]+)\]', txt):
        r.append((m.group(1), m.start()))
    for m in re.finditer(NAME + r'\s*(?:~|\\ )?\s*(S?\d+[a-z]?)', txt):
        r.append((m.group(1), m.start()))
    return r


def main(man, sup, out):
    edges = {}
    labels = set()
    srcs = []
    global ALL
    ALL = set()
    for f in (man, sup):
        ALL |= set(re.findall(r'\\label\{st:([^}]*)\}', open(f).read()))
    for f in (man, sup):
        tex = open(f).read()
        srcs.append((os.path.basename(f), hashlib.sha256(tex.encode()).hexdigest()))
        R, labs = regions(tex)
        labels |= labs
        for lab, parts in R.items():
            for txt in parts:
                for tgt, p in refs(txt):
                    if tgt != lab and (lab, tgt) not in edges:
                        s = re.sub(r'\s+', ' ', txt[max(0, p - 120):p + 60]).replace('\t', ' ')
                        edges[(lab, tgt)] = re.sub(r'\\(allowbreak|leavevmode|phantomsection)\{?\}?', '', s)
    with open(out, 'w') as fh:
        fh.write('# sources: ' + ', '.join(f'{n} sha256 {h}' for n, h in srcs) + '\n')
        fh.write('source\ttarget\tsnippet\n')
        for (a, b), s in sorted(edges.items(), key=lambda kv: (kv[0][0], kv[0][1])):
            fh.write(f'{a}\t{b}\t{s}\n')
    with open(os.path.join(os.path.dirname(out), 'RESULTS.tsv'), 'w') as fh:
        fh.write('label\n' + '\n'.join(sorted(labels, key=lambda x: (x[0] == 'S', len(x), x))) + '\n')
    print(len(edges), 'candidate edges,', len(labels), 'results')


if __name__ == '__main__':
    main(sys.argv[1], sys.argv[2], os.path.join(os.path.dirname(os.path.abspath(__file__)), 'EDGES.tsv'))
