"""Phase 13: the dead-word chain inequalities at m = 0 (EL.FF.ineq0F): the vertex inequalities of converter/vx0_search.py
with the X / uT letters at the stop on 1, the dead first points at the stop on 0, and Q_0, Q_{L-2} appended."""
import sys, os, json, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import vx0_search as V0, vx_search as VS, leandata, ff_dead as FD
REPO=os.environ.get('ELREPO',os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
def region0():
    f=V0.region0(); one=f['one']
    f['Pi_']=one; f['S0_']=0*one; f['S1_']=0*one
    f['QX']=FD.qx(f,False); return f
def inequalities0(Ls, up, key):
    par,g1,g2,big=key
    sg=(1 if g1 else -1, 1 if g2 else -1)
    NONC=sorted(set(Ls[i] for i in FD.XL))
    f=region0(); one,b,c,z=f['one'],f['b'],f['c'],f['z']
    sf,s1,s2=(VS.kpoly(p,b,c,z-1,one) for p in up)
    absd=(-sg[0]*s1,-sg[1]*s2)
    Mx,mn=(absd[1],absd[0]) if big else (absd[0],absd[1])
    pcs=[('abs1',absd[0]),('abs2',absd[1]),('big',Mx-mn)]
    Pn=absd[0] if sg[0]<0 else absd[1]
    out=[]
    for it in VS.stop_items(NONC,f['a'],sg,absd,None,None,None,one):
        l=it[0]
        if len(it)==2: out.append((('L2',l,None),sf-it[1],f['G']+pcs+f['QX']))
        else:
            _,gabs,lin,fs=it
            for k,hv in VS.h0_items(f['n0'],fs,absd,one): out.append((('L2',l,k),sf-(lin+gabs*hv),f['G']+pcs+f['QX']))
    for k,term in FD.h0_dead(f['n0'],(-sg[0],-sg[1]),absd,one,FD.DEADPTS):
        out.append((('0',k),sf-((f['a']+1)*term+f['a']*Pn),f['G']+pcs+f['QX']))
    return out
if __name__=='__main__':
    out=sys.argv[1]; R_=leandata.Repo(REPO); Ls=VS.letters(REPO)
    uOf=leandata.chunked(REPO+'/EnzymeLoadingLean/TailData.lean','uOf',30)
    ff=[(q,leandata.gd(uOf,q,0)-1) for q in range(2907) if leandata.gd(uOf,q,0) and R_.modes[leandata.gd(uOf,q,0)-1]==4]
    res={}
    for q,u in ff:
        rec={}
        for g1 in (True,False):
            key=(True,g1,not g1,not g1); certs=[]
            for name,F,G in inequalities0(Ls,R_.upart(u),key):
                r=VS.certify(F,G,5); certs.append(dict(name=repr(name),reg='U0',**r))
            rec[repr(key)]=certs
            print(u,key,len(certs),'bad',sum(1 for x in certs if x['cert'] is None),[x['name'] for x in certs if x['cert'] is None][:3],flush=True)
        res[str(u)]=rec
    json.dump(res,open(out,'w'))
