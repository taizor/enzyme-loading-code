python3 -u casc_decoupled_newton.py P,P,P,Q casc_T4_PPPQ.pkl casc_T4_PPPQ_hullV_scan4_6.pkl "0:f;1:f,b;2:f1,f0,f,b" 40 > casc_T4_PPPQ_newton.log 2>&1
python3 -u casc_decoupled_newton.py P,P,Q,R casc_T4_PPQR.pkl casc_T4_PPQR_hullV_scan4_6.pkl "0:f,r;1:f0,r0" 100 > casc_T4_PPQR_newton.log 2>&1
python3 -u casc_decoupled_newton.py P,Q,P,R casc_T4_PQPR.pkl casc_T4_PQPR_hullV_scan4_6.pkl "0:f,r;1:b,f0;2:f1,f0,f,b" 80 > casc_T4_PQPR_newton.log 2>&1
