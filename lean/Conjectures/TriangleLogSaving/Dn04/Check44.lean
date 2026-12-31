import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit185681 (h : RowsOK allRows) : hits 185681 [649969674,2730577794] :=
  quick_ok h (v := 123101) (errs := [(118484069,26779),(3171079709,1408038),(2834068694,26648),(3012627233,346136),(2902147038,351402),(680607039,93776),(2477123229,34494),(2436087728,728144),(1422893094,110887),(1479035339,59803),(3327051749,165918),(712039643,228236),(919021443,264126)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit193939 (h : RowsOK allRows) : hits 193939 [1570295528] :=
  quick_ok h (v := 144605) (errs := [(927387743,103387),(547028484,140839),(1193770169,1220322),(317255649,122864),(2686369593,1250274),(3073277898,118124),(2113324728,609486),(2706584129,215780),(1765114463,136362),(169862009,555042),(408556038,95322),(2033615799,114)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit365377 (h : RowsOK allRows) : hits 365377 [365890394] :=
  quick_ok h (v := 126866) (errs := [(1379819879,976747),(84566724,80646),(161279274,40998),(2949836538,49076),(1542420954,519440),(831746069,226),(2293262379,363162),(1787937678,166963),(883646223,1125968),(2319561213,778243)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit476639 (h : RowsOK allRows) : hits 476639 [14766869,2855535309] :=
  quick_ok h (v := 357138) (errs := [(2150586228,253255),(2115451349,35166),(2268622584,41300),(359036634,1373287)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit660409 (h : RowsOK allRows) : hits 660409 [2560311843] :=
  quick_ok h (v := 139449) (errs := [(1695661343,115856),(2795242328,30018),(154091618,296779),(652040004,141619)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1687729 (h : RowsOK allRows) : hits 1687729 [1841247608] :=
  quick_ok h (v := 698640) (errs := [(3189743079,139),(509565714,70987),(136641318,41180),(977002934,65454),(3344950434,87763)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1580707 (h : RowsOK allRows) : hits 1580707 [853663494,1044418559,3146758869] :=
  quick_ok h (v := 89326) (errs := [(2347176368,553508),(557560803,857023),(1300748334,37267)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2235731 (h : RowsOK allRows) : hits 2235731 [270334929] :=
  quick_ok h (v := 1386183) (errs := [(2891891433,48536),(1564823178,128406)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3031019 (h : RowsOK allRows) : hits 3031019 [3149072813] :=
  quick_ok h (v := 651119) (errs := [(1891199928,618739),(2618644488,69582)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4255879 (h : RowsOK allRows) : hits 4255879 [2695674893] :=
  quick_ok h (v := 2590800) (errs := [(3182064599,26539),(2799035489,130640)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5796863 (h : RowsOK allRows) : hits 5796863 [962004528] :=
  quick_ok h (v := 4554292) (errs := [(3106843838,147667),(1089535514,597308),(1280831993,81548)]) (by decide) (by decide) (by decide +kernel)

end JD4
end
