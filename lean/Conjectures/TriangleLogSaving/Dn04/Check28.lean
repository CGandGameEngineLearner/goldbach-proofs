import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit121013 (h : RowsOK allRows) : hits 121013 [709386018,1558450058,1631215703,1775221173,1854326843,2438903814,3124600304] :=
  quick_ok h (v := 10570) (errs := [(1998332313,137168),(1353333023,76327),(293259143,236384),(1568288943,569706),(2146052354,44888),(169462844,381702),(2952314624,347659),(1480396673,830982),(1593385983,43986),(1408551783,371),(1580474424,263202),(2768822084,102318),(463524434,629095),(2196030723,350215),(2335595544,36044),(2023224159,709556),(2800806348,91795),(1296904133,130038),(1870747779,40759),(1663526174,51439),(2440792673,292604),(2829486429,253687)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit269701 (h : RowsOK allRows) : hits 269701 [179446824,1656059799,2506067478] :=
  quick_ok h (v := 216614) (errs := [(1340509629,76926),(1830016944,151136),(468746124,44108),(2375891768,31388),(211541243,60235),(474499718,527587),(3354906398,1169035)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit421009 (h : RowsOK allRows) : hits 421009 [1961125868] :=
  quick_ok h (v := 327372) (errs := [(515814108,1033314),(2337074768,33438),(2252451959,386396),(3145845194,30356),(3256582698,52280),(1886198403,37807)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit542071 (h : RowsOK allRows) : hits 542071 [1978440728] :=
  quick_ok h (v := 469488) (errs := [(1913392208,342356),(3210209769,193784),(2915497758,33415),(1344033929,54259)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit724331 (h : RowsOK allRows) : hits 724331 [1964363699] :=
  quick_ok h (v := 520732) (errs := [(2788507344,47299),(1860954,822702)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1055269 (h : RowsOK allRows) : hits 1055269 [785827604,1394013798] :=
  quick_ok h (v := 959722) (errs := [(866028048,47958),(73872279,451939)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1598999 (h : RowsOK allRows) : hits 1598999 [2865726183] :=
  quick_ok h (v := 353079) (errs := [(962917373,664374)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2288843 (h : RowsOK allRows) : hits 2288843 [1513823484] :=
  quick_ok h (v := 696104) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit3126269 (h : RowsOK allRows) : hits 3126269 [284201234] :=
  quick_ok h (v := 3017063) (errs := [(283206768,121388)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4373053 (h : RowsOK allRows) : hits 4373053 [1606160238] :=
  quick_ok h (v := 1820722) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5887711 (h : RowsOK allRows) : hits 5887711 [2923576838] :=
  quick_ok h (v := 3681829) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
