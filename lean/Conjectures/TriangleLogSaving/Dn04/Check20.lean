import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit106861 (h : RowsOK allRows) : hits 106861 [49884359,891414734,1195186893,1370686319,1840537304,2004034634] :=
  quick_ok h (v := 95755) (errs := [(1960418514,790),(2633001648,487398),(937117578,89108),(163050158,41143),(200558369,47300),(357840929,72296),(2511517523,696607),(2942898548,28556),(2629402038,379075),(1055305844,280124),(1700245643,74622),(1950801024,43459),(110547743,176840),(828760524,101623),(936690134,266288),(827922468,43698),(11076984,29706),(94231674,1080426),(2461827158,90968),(1781032559,561139),(2859350078,37806),(2288374923,29600),(1737219549,49638)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit305021 (h : RowsOK allRows) : hits 305021 [2848205663] :=
  quick_ok h (v := 241833) (errs := [(460285604,43124),(3179458469,64628),(178051829,900366),(2212720599,133376),(1186146234,1086944),(2183743604,677406),(2738398103,405606),(2930561333,1010780),(955729058,48054),(1318704048,132078),(225508784,826748),(2107399004,158323),(1105494369,280124)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit382021 (h : RowsOK allRows) : hits 382021 [163118309] :=
  quick_ok h (v := 381245) (errs := [(2445772518,116744),(2621884199,489284),(3337712819,35142)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit597409 (h : RowsOK allRows) : hits 597409 [473024508,1802259533,3349562388] :=
  quick_ok h (v := 155390) (errs := [(1732070748,1211084),(530681249,39320),(2425065188,45043),(765157509,235435)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit748717 (h : RowsOK allRows) : hits 748717 [2491760114] :=
  quick_ok h (v := 69237) (errs := [(3235966148,300306),(774933369,246342),(3369995823,317419)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1102571 (h : RowsOK allRows) : hits 1102571 [3025823294] :=
  quick_ok h (v := 745291) (errs := [(2525710959,77540),(455730293,151136),(875809844,119959)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1708543 (h : RowsOK allRows) : hits 1708543 [1582063049,2066937399] :=
  quick_ok h (v := 559444) (errs := [(2926334528,112279),(1337389538,34844),(2151007868,50659),(2785229183,98180)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2400469 (h : RowsOK allRows) : hits 2400469 [3385566674] :=
  quick_ok h (v := 1749073) (errs := [(1051007393,380083),(1000597544,891103),(1797759609,154400)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3293233 (h : RowsOK allRows) : hits 3293233 [959842914] :=
  quick_ok h (v := 1348109) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4671703 (h : RowsOK allRows) : hits 4671703 [311008194] :=
  quick_ok h (v := 2201752) (errs := [(211208468,105055)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit6171089 (h : RowsOK allRows) : hits 6171089 [3112977438] :=
  quick_ok h (v := 2151764) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
