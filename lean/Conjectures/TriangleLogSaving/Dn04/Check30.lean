import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit126023 (h : RowsOK allRows) : hits 126023 [1180431228,2791005168,2988125103] :=
  quick_ok h (v := 93722) (errs := [(895135119,152036),(2236125899,586039),(2679368753,33164),(1814685024,33007),(2294580608,54174),(3391756809,62598),(3284385213,1155176),(908367534,87727),(42589524,135246),(1089316599,512922),(594318218,51080),(2573237424,29166),(2779139043,246102),(1639261008,484674),(3253509578,28338)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit264791 (h : RowsOK allRows) : hits 264791 [205508763,1318408823,1875512574,2785897058] :=
  quick_ok h (v := 164703) (errs := [(2518722939,54176),(2452492163,937975),(3097026483,37867),(1184176299,58460),(487511178,139002),(3188379378,165307),(789869474,50216),(3169297913,1059774),(3219872994,66786),(40792248,34446),(2856331464,40398)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit439949 (h : RowsOK allRows) : hits 439949 [925863059,2504148698] :=
  quick_ok h (v := 224604) (errs := [(352358139,28735),(2093739078,336739),(3363620468,42476),(2860067439,180655),(326903894,45247)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit567323 (h : RowsOK allRows) : hits 567323 [1868126414] :=
  quick_ok h (v := 59755) (errs := [(695469773,89898),(15816819,43854),(2295320633,465703),(506001134,344335)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit743089 (h : RowsOK allRows) : hits 743089 [311008194,413233013,1200164264,3181771814] :=
  quick_ok h (v := 398170) (errs := [(2688892994,602419)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1073909 (h : RowsOK allRows) : hits 1073909 [1084649864] :=
  quick_ok h (v := 280046) (errs := [(3351275519,149540),(1686038904,69114)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1681957 (h : RowsOK allRows) : hits 1681957 [2608279109] :=
  quick_ok h (v := 1578732) (errs := [(1742158794,28075)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2329879 (h : RowsOK allRows) : hits 2329879 [2123532023,2447385204] :=
  quick_ok h (v := 184730) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3149009 (h : RowsOK allRows) : hits 3149009 [1357814574] :=
  quick_ok h (v := 1422035) (errs := [(227320343,114414),(2395324668,58748)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4430663 (h : RowsOK allRows) : hits 4430663 [554411834] :=
  quick_ok h (v := 2020282) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5953637 (h : RowsOK allRows) : hits 5953637 [50069994] :=
  quick_ok h (v := 4783330) (errs := [(1582201584,51379)]) (by decide) (by decide) (by decide +kernel)

end JD4
end
