import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3000 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x20c0920020541493161430981de4420,(branchAt 318 (branchAt 151 (branchAt 101 (branchAt 31 (leaf [129033472615,14223705987]) (leaf [177241401680,11119294909,129347717690])) (branchAt 147 (leaf [19194282126,78780086074,195804411166]) (leaf [8340977808,52973054886,66266975285]))) (branchAt 276 (branchAt 183 (leaf [24085308653,13704768497,25837634890]) (leaf [238913976329,15790642172,47471012268,258316586634])) (branchAt 294 (leaf [94638388636,10297836372]) (leaf [14327861570,54857423915,28064218])))) (branchAt 556 (branchAt 422 (branchAt 369 (leaf [29965103790,11986868370,79698919880]) (leaf [17485635331,48779774194,131254207514])) (branchAt 437 (leaf [9108601007,14154341959]) (leaf [8161707443,16970072917,27720132]))) (branchAt 1123 (branchAt 612 (leaf [51085391887,371993452155,25878349539,97723962825]) (leaf [247586314963,9542569243])) (branchAt 1792 (leaf [138375971929,55870166050,17948419882]) (leaf [137338504532,21339214476,135019779158])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4001000000400000,(leaf [10973991802,12332881140,159820383856])),
  nil,
  nil,
  (0x1000,(leaf [19536765080]))]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03000 : Verified 3000 3025 :=
  of_run (data := cuts3000) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3025 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x400000010000000000,(leaf [60490984563,82356836879])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x51c000300a68a20a97682514c8e129c,(branchAt 369 (branchAt 87 (branchAt 26 (branchAt 17 (leaf [9090138867,159298107017,27970412401,137008050070]) (leaf [9203254760,87028308060,13563368520,34778197558])) (branchAt 47 (leaf [8504609825,43296271506,83800759435,10464471933]) (leaf [192253367297,61409408794,278999458120,27898574154]))) (branchAt 272 (branchAt 157 (leaf [9596785933,21515393359,334691602941,7183925973]) (leaf [7154991684,9285094582,242641302255,17130405402])) (branchAt 336 (leaf [13072485038,174351131526,49651059951,52355957691]) (leaf [65351000235,140933648670,10732297358,9674771869])))) (branchAt 671 (branchAt 540 (branchAt 398 (branchAt 388 (leaf [55822888432,9247290699,30738483390]) (leaf [17819243893,24991283038,75801323064])) (leaf [7098784458,9218997950,50412043031])) (branchAt 569 (leaf [84432933665,12965518915,242288804337]) (leaf [7797058700,46301115349,7444687683,81426162777]))) (branchAt 1138 (branchAt 825 (leaf [103977416174,16762569652,28498922089,20131684856]) (leaf [31132020587,13082124468,27520775305,323108887664])) (branchAt 1638 (leaf [34315226142,31127934,137501951003,7444377306]) (branchAt 1828 (leaf [153476028051,25998559964]) (leaf [8618089465,34211842063,177880087607]))))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03025 : Verified 3025 3050 :=
  of_run (data := cuts3025) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3050 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x200000000000000000800020000,(leaf [23384159862,58839819661,37383396])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03050 : Verified 3050 3075 :=
  of_run (data := cuts3050) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3075 : List Cut := [
  (0x10000000100000000,(leaf [13705105141,8869523605])),
  nil,
  nil,
  nil,
  nil,
  (0x400000000000000103008900201,(branchAt 909 (leaf [8938796333,83684448,12928049673,344600689061]) (branchAt 1568 (leaf [217998030434,9133822264]) (leaf [28159189994,67069212455,116711683276])))),
  nil,
  nil,
  nil,
  nil,
  (0x1000000000000000000000,(leaf [35605139534])),
  nil,
  nil,
  nil,
  nil,
  (0x1002000000808800100048000080401a,(branchAt 300 (branchAt 150 (leaf [247614425131,8759484164,10637424338]) (leaf [14440561914,173218274245,12295231439])) (branchAt 441 (leaf [268914680569,8656192422,14299590149]) (leaf [7812825008,15617034764,23613942399,268178084437])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03075 : Verified 3075 3100 :=
  of_run (data := cuts3075) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3100 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x800,(leaf [26366253262])),
  nil,
  nil,
  nil,
  nil,
  (0x80000000000000000000,(leaf [13412452778])),
  nil,
  nil,
  nil,
  nil,
  (0x800000000000010408,(leaf [59078807679,62494980086,9199982261,50704828166])),
  nil,
  nil,
  nil,
  nil,
  (0x18081900004848044a2dd176182bae54,(branchAt 316 (branchAt 48 (branchAt 36 (branchAt 19 (leaf [140298253,8661881389,14815186277,67314570617]) (leaf [118448223998,7051625893,9935996728,21046981203])) (leaf [28536575149,108828581982,52538583646,9521221411])) (branchAt 161 (branchAt 78 (leaf [67813544,8939070558,9954995530]) (leaf [8652467319,17410721387,84216634])) (branchAt 263 (leaf [12675833419,11729546498,27916029]) (leaf [17857014288,20326220938,95091352608,7945076545])))) (branchAt 556 (branchAt 402 (branchAt 377 (leaf [102697302855,13673309867,58512116092]) (leaf [31079885,8766229618,27115244179])) (branchAt 517 (leaf [351505510901,8306732622,10332613236,17920371088]) (leaf [49178887288,58547373587]))) (branchAt 651 (branchAt 616 (leaf [17410432376,49675966379,11719797948]) (leaf [7088976132,115994756,68352476199])) (branchAt 904 (leaf [24846886639,75172288,206679050]) (leaf [8662075627,11842098857,237900735012,21176182318])))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03100 : Verified 3100 3125 :=
  of_run (data := cuts3100) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3125 : List Cut := [
  nil,
  (0x4000004800000,(leaf [79507071015,177880087607,52812243766])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000000000000000000000000000000,(leaf [162459629494])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03125 : Verified 3125 3150 :=
  of_run (data := cuts3125) (by decide +kernel) (by decide +kernel)

theorem Region020 : Verified 3000 3150 :=
  (join (join band03000 (join band03025 band03050)) (join band03075 (join band03100 band03125)))

end LP09
