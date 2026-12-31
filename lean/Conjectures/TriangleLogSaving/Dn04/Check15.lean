import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit83299 (h : RowsOK allRows) : hits 83299 [174820499,639740658,934119324,1230635324,1513823484,1672203323,1744673453,1958335388,1958697024,2536458888,2889173273] :=
  quick_ok h (v := 31070) (errs := [(2412731433,318607),(306128163,81139),(2195765978,336595),(2993213724,278683),(144387924,748014),(1198981704,188),(2450632478,235196),(2537180139,59300),(454705139,66499),(1831221114,33162),(1979105279,247),(1796763768,964123),(2742124119,964182),(1470564884,103),(667172448,37218),(2147036063,45498),(685971603,125526),(1358915784,298003),(2008314788,62215),(3125325938,112758),(1399787153,350707),(1256874509,54402),(2355643178,128298)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit322727 (h : RowsOK allRows) : hits 322727 [2988125103] :=
  quick_ok h (v := 26190) (errs := [(2538889119,317420),(2332989293,39919),(2155573229,40256),(3245422308,233502),(477392829,36222),(1278401243,38203),(122309343,186738),(2785775274,375762),(1934140614,39175)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit469613 (h : RowsOK allRows) : hits 469613 [3146758869] :=
  quick_ok h (v := 129687) (errs := [(702423204,40975),(3101491773,48488),(490158128,57128),(2390681939,44216),(2272339463,46338)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit770873 (h : RowsOK allRows) : hits 770873 [244320039,662904078] :=
  quick_ok h (v := 608715) (errs := [(1513302819,28555),(2079894474,323),(3015860118,33883),(2436808673,77898),(2721134988,105415),(585297549,56514)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit879583 (h : RowsOK allRows) : hits 879583 [1253711624,2041055798] :=
  quick_ok h (v := 210684) (errs := [(668788929,374899)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1239191 (h : RowsOK allRows) : hits 1239191 [80915489] :=
  quick_ok h (v := 1082755) (errs := [(2994552603,77839)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1920271 (h : RowsOK allRows) : hits 1920271 [244320039] :=
  quick_ok h (v := 358668) (errs := [(962929128,85184),(1118471079,54823),(137640333,1067719)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2540099 (h : RowsOK allRows) : hits 2540099 [2055158954] :=
  quick_ok h (v := 801954) (errs := [(2928181484,57774)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3668893 (h : RowsOK allRows) : hits 3668893 [1933483113] :=
  quick_ok h (v := 1611845) (errs := [(2662256769,31938),(3021808283,226194)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5012543 (h : RowsOK allRows) : hits 5012543 [2180095488] :=
  quick_ok h (v := 788353) (errs := [(940875878,36176)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit6864587 (h : RowsOK allRows) : hits 6864587 [2672754933] :=
  quick_ok h (v := 6084406) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
