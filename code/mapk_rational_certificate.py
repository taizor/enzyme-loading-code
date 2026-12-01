# Exact rational certificate of the three steady states of the bistable MAPK switch (Section 5, Table 8).
#
# This script was written by an AI system (ChatGPT, OpenAI) in an audit of an earlier draft and supplied to the author; it is
# archived here unchanged apart from this header. It builds the stoichiometric matrix from the conversions
# in counterexample_mapk_sharedP.json, reads every decimal of the file as an exact rational, and certifies:
#   - a unique steady state in a box of radius 1e-9 around each computed state (Krawczyk test, exact),
#     with the three boxes disjoint and positive;
#   - for each state a rational symmetric H with -(M^T H + H M) positive definite on the whole box
#     (diagonal dominance, exact), and the inertia of H by exact LDL: 0, 0 and 1 negative eigenvalues,
#     so Off and On are locally exponentially stable and the saddle has exactly one eigenvalue in the
#     right half plane (Lyapunov inertia theorem);
#   - every loading at the saddle is < 1 (upper bounds over the box).
# Floating point (root finding, ODE integration, Lyapunov solve) only produces candidates.
# Usage: python3 mapk_rational_certificate.py counterexample_mapk_sharedP.json
import json, numpy as np, sympy as s
from scipy.integrate import solve_ivp
from scipy.optimize import root
from scipy.linalg import solve_continuous_lyapunov
import sys
p=sys.argv[1] if len(sys.argv)>1 else 'counterexample_mapk_sharedP.json'
# JSON decimal literals are interpreted as exact rationals, not as the ideal exponential family.
# Numerical integration and Lyapunov solve only generate candidates; all acceptance tests below use exact rationals.
d=json.load(open(p),parse_float=str); names=d['species']; N=len(names); idx={v:i for i,v in enumerate(names)}; xref=s.Matrix([s.Rational(v) for v in d['x']]); kp=list(map(s.Rational,d['kplus'])); km=list(map(s.Rational,d['kminus'])); pairs=[]; cols=[]
for e,a,b in d['conversions']:
 c=f'{e}:{a}'; assert c in idx,c
 for ra,pa in [([e,a],[c]),([c],[e,b])]:
  ra=list(map(idx.get,ra)); pa=list(map(idx.get,pa)); pairs.append((ra,pa)); cols.append([pa.count(i)-ra.count(i) for i in range(N)])
S=s.Matrix(cols).T; rows=list(S.T.rref()[1]); B=s.Matrix.hstack(*S.columnspace()); B=B*B[rows,:].inv(); r=len(rows); A=S[rows,:]; print('rank',r,flush=True)
Bn=np.array(B,float); An=np.array(A,float); xn=np.array(xref,float).ravel(); zn=xn[rows]; kpn=np.array(kp,float); kmn=np.array(km,float)
def fn(z):
 x=xn+Bn@(z-zn); return An@np.array([kpn[q]*np.prod(x[ra])-kmn[q]*np.prod(x[pa]) for q,(ra,pa) in enumerate(pairs)])
def jac(z):
 x=xn+Bn@(z-zn); G=np.zeros((len(pairs),N));
 for q,(ra,pa) in enumerate(pairs):
  for inds,k in [(ra,kpn[q]),(pa,-kmn[q])]:
   for j,i in enumerate(inds):G[q,i]+=k*np.prod(x[inds[:j]+inds[j+1:]])
 return An@G@Bn
j=jac(zn); ev,v=np.linalg.eig(j); ix=np.argmax(ev.real); print('saddle residual',np.max(abs(fn(zn))), 'eig',sorted(ev.real)[-3:],flush=True); v=v[:,ix].real; roots=[root(fn,zn,jac=jac,tol=1e-11).x]
for sign in [-1,1]:
 sol=solve_ivp(lambda t,z:fn(z),(0,400),zn+sign*0.001*v,method='BDF',jac=lambda t,z:jac(z),rtol=1e-10,atol=1e-12); z=root(fn,sol.y[:,-1],jac=jac,tol=1e-11).x; roots.append(z);print('int',sign,sol.success,np.max(abs(fn(z))), min(xn+Bn@(z-zn)), sorted(np.linalg.eigvals(jac(z)).real)[-3:],flush=True)
# exact rational box centered at rounded computed roots. polynomial degree <=2, derivative affine, so exact componentwise variation bound.
absM=lambda M:M.applyfunc(abs)
roundM=lambda M:s.Matrix(M.shape[0],M.shape[1],[s.Rational(format(float(v),'.16g')) for v in np.array(M).ravel()])
# Hessian matrices via stoich factors; derivative difference bounds directly in reduced coords
H=[s.zeros(r,r) for _ in range(r)]
for q,(ra,pa) in enumerate(pairs):
 for ids,k in [(ra,kp[q]),(pa,-km[q])]:
  if len(ids)==2:
   a,b=ids; h=k*(B[a,:].T*B[b,:]+B[b,:].T*B[a,:]);
   for i in range(r):
    if A[i,q]:H[i]+=A[i,q]*h
ones=s.ones(r,1); rad=s.Rational(1,10**9); E=s.Matrix.vstack(*[(absM(h)*ones*rad).T for h in H]); I=s.eye(r)
boxes=[]; inertias=[]; CERT=[]
for z in roots:
 z0=roundM(z.reshape(-1,1)); assert all(max(absM(z0-prev))>2*rad for prev in boxes); boxes.append(z0); x=xref+B*(z0-xref[rows,:]); F=A*s.Matrix([kp[q]*s.prod(x[i] for i in ra)-km[q]*s.prod(x[i] for i in pa) for q,(ra,pa) in enumerate(pairs)])
 G=s.zeros(len(pairs),N)
 for q,(ra,pa) in enumerate(pairs):
  for ids,k in [(ra,kp[q]),(pa,-km[q])]:
   for j,i in enumerate(ids):G[q,i]+=k*s.prod(x[t] for t in ids[:j]+ids[j+1:])
 J=A*G*B; Jn=np.array(J,float); R=roundM(np.linalg.inv(Jn)); C=absM(I-R*J)+absM(R)*E; err=absM(R*F)+C*ones*rad; contraction=max(C*ones); ratio=max(err)/rad; assert ratio<1 and contraction<1; xrad=absM(B)*ones*rad; assert min(x-xrad)>0
 P=roundM(solve_continuous_lyapunov(Jn.T,-np.eye(r))); P=(P+P.T)/2; Q=-(J.T*P+P*J); Qerr=E.T*absM(P)+absM(P)*E; margin=min(Q[i,i]-Qerr[i,i]-sum(abs(Q[i,j])+Qerr[i,j] for j in range(r) if j!=i) for i in range(r)); assert margin>0
 # exact inertia via scalar LDL elimination
 T=P.copy(); piv=[]
 for i in range(r):
  a=T[i,i]; assert a!=0; piv.append(a); vv=T[i+1:,i]; T[i+1:,i+1:]=T[i+1:,i+1:]-vv*vv.T/a
 neg=sum(int(bool(v<0)) for v in piv); assert neg in (0,1); inertias.append(neg); CERT.append((z0,R,P,neg)); enz=sorted(set(e for e,a,b in d['conversions'])); loading={e:(sum((x[idx[f'{ee}:{a}']]+xrad[idx[f'{ee}:{a}']] for ee,a,b in d['conversions'] if ee==e),s.S.Zero)/(x[idx[e]]-xrad[idx[e]])) for e in enz}; assert neg==0 or max(loading.values())<1; print('CERT', 'ratio',float(ratio),'contraction',float(contraction),'Qmargin',float(margin),'RHP',neg,'loading upper (approx)',{e:float(v) for e,v in loading.items()}, 'min x',float(min(x-xrad)),flush=True)

assert sorted(inertias)==[0,0,1]
import os
if os.environ.get('CERT_OUT'):        # the certificate data, for the independent verifier review/verifiers/verify_mapk.py
 json.dump({'model': os.path.basename(p), 'rows': [names[i] for i in rows], 'radius': str(rad),
            'states': [{'z0': [str(v) for v in z0_], 'R': [[str(v) for v in R_.row(i)] for i in range(r)],
                        'H': [[str(v) for v in P_.row(i)] for i in range(r)], 'negative_eigenvalues_of_H': ng}
                       for z0_, R_, P_, ng in CERT]}, open(os.environ['CERT_OUT'], 'w'), indent=0)
 print('certificate written to', os.environ['CERT_OUT'])
print("PASS: three distinct positive equilibria, two Hurwitz and one index-one saddle; saddle loadings < 1.")
