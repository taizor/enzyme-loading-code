"""Phase 13: the dead-word chain inequalities of a first-family U part for m >= 1 (EL.FF.ineqF).
The vertex inequalities of converter/vx_search.py with the stop letters restricted to the X / uT letters (maps 27..30,
32..34), the stop on 0 restricted to the three dead first points, and the forms Q_0, Q_{L-2} of Theorem 25 appended to the
constraints (after the piece constraints, as EL.FF.qxOf).  Usage (stand-alone check): python3 -I ff_dead.py <out.json> [u ...]"""
import sys, os, json, time
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import vx_search as V, leandata
REPO=os.environ.get('ELREPO',os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
XL=[27,28,29,30,32,33,34]; DEADPTS=[0,1,2]
def h0_dead(n0, sv, absd, one, allowed):
    pts=V.H0LIN; keep=[]
    for k in allowed:
        p=pts[k]; dom=False
        for j in allowed:
            if j==k: continue
            q=pts[j]
            ge=all(sv[i]*(q[i][0]-p[i][0]+q[i][1]-p[i][1])>=0 and sv[i]*(q[i][1]-p[i][1])>=0 for i in (0,1))
            le=all(sv[i]*(p[i][0]-q[i][0]+p[i][1]-q[i][1])>=0 and sv[i]*(p[i][1]-q[i][1])>=0 for i in (0,1))
            if ge and (j<k or not le): dom=True; break
        if not dom: keep.append(k)
    return [(k,(pts[k][0][0]+pts[k][0][1]*n0)*sv[0]*absd[0]+(pts[k][1][0]+pts[k][1][1]*n0)*sv[1]*absd[1]) for k in keep]
def qx(f, todd):
    a,b,n0,z=f['a'],f['b'],f['n0'],f['z']
    Pi=f['Pi_'] ; Pp=(n0+1)*Pi
    S0,S1=f['S0_'],f['S1_']
    Spar,Soth=(S0,S1) if todd else (S1,S0)
    c=f['c']
    d2=S0+(0 if todd else 1)
    bL2=a*((Pp-d2)*(b+1)*(c+2)+2*d2*(b+1)*(c+1))+b*(c+1)
    b0=n0*Pi*(a+1)*(b+1)*(c+2)+(a+1)*(b+1)*((c+1)*Spar+Soth)+a*(b+1)+b*(c+1)
    d0=(2*n0+1)*Pi*(a+1)*(b+1)-1
    dL2=(2*a*Pp+1)*(b+1)-1
    return [('Q0',z*z-b0*(z+1)+d0),('QL2',z*z-bL2*(z+1)+dL2)]
_rU,_rD=V.region_U,V.region_D
def region_U(todd):
    f=_rU(todd); f['Pi_']=f['Pi']; f['S0_']=f['S0']; f['S1_']=f['S1']; f['QX']=qx(f,todd); return f
def region_D(todd,tauodd,sl=None):
    f=_rD(todd,tauodd,sl)
    one=f['one']; nu=f['nu']; Lam=f['Lam']
    # recompute Pi,S0,S1 as in region_D
    A,B,C,N0,R0v,R1v,Vv,E1v,E2v,Z=V.CD.gens()
    R0,R1=R0v,R1v
    if sl=='tau1': R0,R1=0*one,0*one
    if sl=='tau3': R0,R1=2+R0v,1+R1v
    E1,E2=f['E1'],f['E2']
    Eodd,Eeven=(E1,E2) if todd else (E2,E1)
    f['S0_']=R0*(nu+1)*Lam+(nu*Lam if tauodd else 0)+Eodd
    f['S1_']=R1*(nu+1)*Lam+(0 if tauodd else nu*Lam)+Eeven
    f['Pi_']=(1+R0+R1)*(nu+1)*Lam
    f['QX']=qx(f,todd); return f
def inequalities(Ls, up, key):
    par,g1,g2,big=key; todd=not par
    sg=(1 if g1 else -1, 1 if g2 else -1)
    NONC=sorted(set(Ls[i] for i in XL))
    def setup(f):
        one,b,c,z=f['one'],f['b'],f['c'],f['z']
        sf,s1,s2=(V.kpoly(p,b,c,z-1,one) for p in up)
        absd=(-sg[0]*s1,-sg[1]*s2)
        Mx,mn=(absd[1],absd[0]) if big else (absd[0],absd[1])
        pcs=[('abs1',absd[0]),('abs2',absd[1]),('big',Mx-mn)]
        Pn=absd[0] if sg[0]<0 else absd[1]; Pq=absd[0] if sg[0]>0 else absd[1]
        return sf,absd,pcs,Pn,Pq,Mx,mn
    def stop_bound(it,Mx,mn,X,Z,prev_even):
        if len(it)==2: return it[1]
        l,gabs,lin,fs=it; bi=1 if big else 0
        larger=(fs[bi]>0) if prev_even else (fs[bi]<0)
        return lin+gabs*V.piece(Mx,mn,X,Z,larger)
    out=[]
    if todd:
        f=region_U(True); sf,absd,pcs,Pn,Pq,Mx,mn=setup(f)
        for it in V.stop_items(NONC,f['a'],sg,absd,None,None,None,f['one']):
            Cv=stop_bound(it,Mx,mn,f['Xp'],2*f['Pp']-1-f['Xp'],False)
            out.append((('L2',it[0]),sf-Cv,f['G']+pcs+[('S0-1',f['S0']-1)]+f['QX'],'U'))
    else:
        f=region_D(False,True,'tau1'); sf,absd,pcs,Pn,Pq,Mx,mn=setup(f)
        for it in V.stop_items(NONC,f['a'],sg,absd,None,None,None,f['one']):
            Cv=stop_bound(it,Mx,mn,f['Xp'],2*f['Pp']-1-f['Xp'],True)
            out.append((('L2',it[0]),sf-Cv,f['G']+pcs+f['QX'],'D1'))
    f=region_U(todd); sf,absd,pcs,Pn,Pq,Mx,mn=setup(f)
    s0=1 if todd else -1
    Lam0=1+f['S0']+f['S1']
    for k,term in h0_dead(f['n0'],(s0*sg[0],s0*sg[1]),absd,f['one'],DEADPTS):
        Cv=(f['a']+1)*(Lam0*term+f['Spar']*Pq+f['Soth']*Pn)+f['a']*Pn
        out.append((('0',k),sf-Cv,f['G']+pcs+[('S0-1',f['S0']-1)]+f['QX'],'U'))
    for tauodd in (False,True):
        slices=[None] if (todd,tauodd)!=(False,True) else ['tau1','tau3']
        for sl in slices:
            f=region_D(todd,tauodd,sl); sf,absd,pcs,Pn,Pq,Mx,mn=setup(f)
            st=-1 if tauodd==todd else 1
            se=(st*sg[0],st*sg[1])
            Zm1=2*f['Pim1']-1-f['Xm1']
            for it in V.stop_items(NONC,f['nu'],se,absd,None,None,None,f['one']):
                l=it[0]
                if sl=='tau1':
                    if len(it)==2: terms=[(None,it[1])]
                    else:
                        _,gabs,lin,fs=it
                        terms=[(k,lin+gabs*hv) for k,hv in V.h0_items(f['n0'],fs,absd,f['one'])]
                else: terms=[(None,stop_bound(it,Mx,mn,f['Xm1'],Zm1,tauodd))]
                for k,term in terms:
                    Cv=(f['a']+1)*(f['Lam']*term+f['E1']*Pq+f['E2']*Pn)+f['a']*Pn
                    out.append((('tau',tauodd,sl,l,k),sf-Cv,f['G']+pcs+f['QX'],'D'+(sl or 'g')))
    return out
if __name__=='__main__':
    out=sys.argv[1]; R_=leandata.Repo(REPO); Ls=V.letters(REPO)
    uOf=leandata.chunked(REPO+'/EnzymeLoadingLean/TailData.lean','uOf',30)
    ff=[(q,leandata.gd(uOf,q,0)-1) for q in range(2907) if leandata.gd(uOf,q,0) and R_.modes[leandata.gd(uOf,q,0)-1]==4]
    sel=[int(x) for x in sys.argv[2:]] if len(sys.argv)>2 else [u for q,u in ff]
    res=json.load(open(out)) if os.path.exists(out) else {}
    for q,u in ff:
        if u not in sel: continue
        up=R_.upart(u); rec={}
        s1neg = None
        for key in [(p,g1,not g1,not g1) for p in (False,True) for g1 in (True,False)]:
            t0=time.time(); certs=[]
            for name,F,G,reg in inequalities(Ls,up,key):
                r=V.certify(F,G,7 if reg=='U' else 10)
                certs.append(dict(name=repr(name),reg=reg,**r))
            rec[repr(key)]=certs
            print(u,key,len(certs),'bad',sum(1 for x in certs if x['cert'] is None),[x['name'] for x in certs if x['cert'] is None][:5],round(time.time()-t0,1),flush=True)
        res[str(u)]=rec; json.dump(res,open(out,'w'))
