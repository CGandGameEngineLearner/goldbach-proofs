import Conjectures.TriangleLogSaving.Dn04.Fast

open Finset DN03 JDN
open scoped Classical
noncomputable section
namespace JD4

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit147341 (h : RowsOK allRows) : hits 147341 [112554549,1425175154,1478070573,2495058519,2737287123,3104715213] :=
  quick_ok h (v := 38658) (errs := [(1576575089,26742),(1934278673,87763),(1914387638,831966),(2368894259,26455),(588506343,808099),(659377364,127160),(2273310314,1039782),(954648728,221540),(1834783134,490496),(3004711038,487038)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit242059 (h : RowsOK allRows) : hits 242059 [2858457809,2940424739] :=
  quick_ok h (v := 117370) (errs := [(3191364428,160280),(1021472058,100219),(2883707439,214388),(2690135733,46544),(2708290158,509214),(750199413,148760),(962001038,37218),(3346448753,32587),(677173089,38839),(2789470994,164454)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit357083 (h : RowsOK allRows) : hits 357083 [1028377359,1602566823] :=
  quick_ok h (v := 110383) (errs := [(1972147728,1271586),(2857618673,114728),(1911348723,74982)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit520357 (h : RowsOK allRows) : hits 520357 [1434510623] :=
  quick_ok h (v := 442676) (errs := [(2971124844,49422),(1071429293,117464),(1830109799,48535),(172772754,27942),(3098612309,129678)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit698849 (h : RowsOK allRows) : hits 698849 [1642786044,2367020348,3068664744] :=
  quick_ok h (v := 475464) (errs := [(2933314778,60475)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1001639 (h : RowsOK allRows) : hits 1001639 [652645434] :=
  quick_ok h (v := 778530) (errs := [(728769998,91915),(436212368,41142),(599637609,153654)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit1470281 (h : RowsOK allRows) : hits 1470281 [930437013] :=
  quick_ok h (v := 284411) (errs := [(1732462289,73363),(2599928079,1176198),(518010183,105476),(290116628,32828)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2135641 (h : RowsOK allRows) : hits 2135641 [1899359903] :=
  quick_ok h (v := 887468) (errs := [(2139969984,82014)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit2801087 (h : RowsOK allRows) : hits 2801087 [980956613,1854326843] :=
  quick_ok h (v := 2463147) (errs := [(2549565333,520627),(700278999,338803),(835869003,543175)]) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit4070861 (h : RowsOK allRows) : hits 4070861 [3375330663] :=
  quick_ok h (v := 1852967) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit5507297 (h : RowsOK allRows) : hits 5507297 [2202094244] :=
  quick_ok h (v := 1552790) (errs := []) (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 100000000 in
set_option maxRecDepth 64000 in
theorem hit7625551 (h : RowsOK allRows) : hits 7625551 [2948016729] :=
  quick_ok h (v := 3877274) (errs := []) (by decide) (by decide) (by decide +kernel)

end JD4
end
