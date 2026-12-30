"""Condition (*) of Craciun-Feinberg / Banaji-Craciun for the SR graph (all steps reversible, undirected; all stoichiometric coefficients 1, so all cycles are s-cycles):
no two e-cycles have an S-to-R intersection (every component of the intersection has odd length, compatible orientation)."""
import networkx as nx, itertools
def sr(subs):
    G=nx.Graph()
    for t,(n,k,p) in enumerate(subs):
        for i in range(1,n+1):
            for e in(k,p):
                C=('C',t,i,e); a=('S',t,i-1); b=('S',t,i); E=('E',e)
                for r,l,rr in((('R',t,i,e,1),(E,a),(C,)),(('R',t,i,e,2),(C,),(E,b))):
                    for s in l: G.add_edge(s,r,sign=1)
                    for s in rr: G.add_edge(s,r,sign=-1)
    return G
def cycles(G): return [c for c in nx.simple_cycles(G) if len(c)>2]
def E(c): return [(c[i],c[(i+1)%len(c)]) for i in range(len(c))]
def par(G,c):
    s=1
    for a,b in E(c): s*=G[a][b]['sign']
    return s*(-1)**(len(c)//2)
def StoR(c,d):
    for d2 in(d,d[::-1]):
        o1=E(c); o2=set(E(d2)); u2={frozenset(x) for x in o2}
        com=[x for x in o1 if frozenset(x) in u2]
        if not com or any(x not in o2 for x in com) or len(com)==len(o1): continue
        H=nx.Graph(com)
        # isolated common vertices are components of length 0 (even)
        if (set(c)&set(d))-set(H.nodes): continue
        if all(H.subgraph(k).number_of_edges()%2==1 for k in nx.connected_components(H)): return True
    return False
def test(name,subs):
    G=sr(subs); cs=cycles(G); e=[c for c in cs if par(G,c)>0]
    bad=sum(StoR(a,b) for a,b in itertools.combinations(e,2))
    print(name,'cycles',len(cs),'e-cycles',len(e),'S-to-R pairs of e-cycles',bad,'=> condition (*)', 'holds' if bad==0 else 'fails')
test('one cycle, one site',[(1,'a','b')])
test('path of 2',[(1,'a','b'),(1,'c','b')]); test('path of 3',[(1,'a','b'),(1,'c','b'),(1,'c','d')]); test('star of 4',[(1,'a','p%d'%i) for i in range(4)])
test('pair',[(1,'a','b')]*2); test('one substrate, two sites',[(2,'a','b')])
test('square',[(1,'a','b'),(1,'c','b'),(1,'c','d'),(1,'a','d')])
