import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit132421 (h : RowsOK allRows) : hits 132421 [1195598633,1471828839,2420492883,2848205663,3092536508,3365456189] :=
  quick_ok h (v := 125273) (errs := [(1970268533,98718),(732912609,713839),(2397326258,56804),(2743077489,36858),(2574895769,39464),(669357579,72584),(1091641098,99942),(3056113683,147054),(2901174063,42474),(902948223,1080258),(633478538,338803),(234215123,92634),(1425356118,45247),(334862133,442626),(3208523204,55327),(1007024079,34879)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit264263 (h : RowsOK allRows) : hits 264263 [320047739,2791005168] :=
  quick_ok h (v := 105714) (errs := [(2302118618,39967),(75604464,37627),(2050902884,53599),(2829851829,128515),(2523306749,149719),(1414029054,71036),(1374555488,41468),(1601028879,29167),(1638191583,180583),(1814455004,467864),(1651933259,70806)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit399557 (h : RowsOK allRows) : hits 399557 [1370560224,2095106603,3220408653] :=
  quick_ok h (v := 239987) (errs := [(3095447793,240187),(1170781724,98095),(1741248639,139136),(829959603,35168),(1447574244,602503),(3223855128,104)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit534629 (h : RowsOK allRows) : hits 534629 [686919548,1395903539] :=
  quick_ok h (v := 524499) (errs := [(3328587374,261966),(696476933,136074),(447874448,90896),(2469907263,57128)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit695809 (h : RowsOK allRows) : hits 695809 [667541159,2139177194] :=
  quick_ok h (v := 31535) (errs := [(2951967608,161755),(298762389,29959),(615355484,100160),(126287259,63008)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit979567 (h : RowsOK allRows) : hits 979567 [592892564,2806713984,3224514974] :=
  quick_ok h (v := 957614) (errs := [(2957093183,40674),(3291599649,425706)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1446919 (h : RowsOK allRows) : hits 1446919 [1691896404] :=
  quick_ok h (v := 546919) (errs := [(2280211659,1163659),(3341384064,348342)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2103977 (h : RowsOK allRows) : hits 2103977 [830911058,3281055239] :=
  quick_ok h (v := 1051428) (errs := [(673112783,407635),(1713592374,41299),(2230055763,154556),(2597262714,388759)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2774771 (h : RowsOK allRows) : hits 2774771 [2549108198] :=
  quick_ok h (v := 1664955) (errs := [(665038689,32623)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4027151 (h : RowsOK allRows) : hits 4027151 [494176883] :=
  quick_ok h (v := 3180819) (errs := [(2427209363,571963),(132461658,627367)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5388407 (h : RowsOK allRows) : hits 5388407 [1142931363] :=
  quick_ok h (v := 3360263) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit7551083 (h : RowsOK allRows) : hits 7551083 [2855535309] :=
  quick_ok h (v := 6815085) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
