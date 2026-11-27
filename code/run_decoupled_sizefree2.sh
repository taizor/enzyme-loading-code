run() { python3 -u casc_decoupled_sizefree2.py $1 casc_T4_$2.pkl $3 "$4" $5 > casc_T4_$2_sizefree2.log 2>&1; }
run P,P,Q,Q PPQQ casc_T4_PPQQ_hullV_scan4_7.pkl "0:f,r;1:f0,r0;2:f,r;3:f0,r0" 16
run P,P,P,Q PPPQ casc_T4_PPPQ_hullV_scan4_6.pkl "0:f;1:f,b;2:f1,f0,f,b" 40
run P,P,Q,R PPQR casc_T4_PPQR_hullV_scan4_6.pkl "0:f,r;1:f0,r0" 100
run P,Q,P,R PQPR casc_T4_PQPR_hullV_scan4_6.pkl "0:f,r;1:b,f0;2:f1,f0,f,b" 80
run Q,P,P,R QPPR casc_T4_QPPR_hullV_scan4_6.pkl "1:f,r;2:f0,r0" 100
run Q,P,P,P QPPP casc_T4_QPPP_hullV_scan4_6.pkl "1:f;2:f,b;3:f1,f0" 40
run Q,P,R,P QPRP casc_T4_QPRP_hullV_scan4_6.pkl "1:f,r;2:b,f0;3:f1,f0" 40
run Q,R,P,P QRPP casc_T4_QRPP_hullV_scan4_6.pkl "2:f,r;3:f0,r0" 100
