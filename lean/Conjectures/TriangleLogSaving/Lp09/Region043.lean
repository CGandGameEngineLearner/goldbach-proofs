import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts6450 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x3062880000000078580a41424004,(branchAt 307 (branchAt 108 (branchAt 91 (leaf [9228560139,181419523599,11870746470,85783070697]) (leaf [30578092727,12383575007,15145186482])) (branchAt 173 (leaf [273375057267,36473617112,84955156558]) (leaf [78245456670,35391284707,31342995161,20103413398]))) (branchAt 922 (branchAt 525 (leaf [9511656639,7293786520,210249764318]) (leaf [7048557814,51453384502,359017544370,14365647596])) (branchAt 1160 (leaf [8275435280,64247116769,14805851068]) (leaf [13390201973,15079607136,7645818197,20499660934]))))),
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
  (0x8,(leaf [190217882971])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band06450 : Verified 6450 6475 :=
  of_run (data := cuts6450) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts6475 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2400a8000486a9036052d42b98c5163,(branchAt 357 (branchAt 105 (branchAt 60 (branchAt 24 (leaf [90985822839,9190584462,17290821864]) (leaf [10926886787,8693307142,7316116711])) (branchAt 83 (branchAt 78 (leaf [29159943393,325760926421]) (leaf [58940547,14224080284,16259372213])) (leaf [11939994225,173910082768]))) (branchAt 128 (branchAt 118 (leaf [33362096113,64219040285,85396101759]) (leaf [105471982093,33711547447,145793942243])) (branchAt 177 (leaf [28942455007,8523879467,208620705460]) (leaf [32642339715,212838548155,14598416665,7532723075])))) (branchAt 668 (branchAt 424 (branchAt 395 (leaf [32135758889,18404680756,29068843938]) (leaf [18036430076,9577563576,39176038527])) (branchAt 550 (leaf [13034589463,8133481483,76395909372]) (leaf [10826680409,245708530191,7797215009,234645143]))) (branchAt 1073 (branchAt 920 (leaf [19052834617,15947823619,42484680378]) (leaf [11940319174,278046604197,7598678819,10807176055])) (branchAt 1310 (leaf [8464169465,10590238010,110810319446]) (leaf [91920386398,47924342503,11496797642,22811820097])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x200000000000000000,(leaf [38030716696])),
  nil,
  (0x44010800,(leaf [286577693314,18093064372,79101031243,31849294888])),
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
private theorem band06475 : Verified 6475 6500 :=
  of_run (data := cuts6475) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts6500 : List Cut := [
  nil,
  (0x1000080000000010000000000040,(leaf [8001202852,15620697208,8473098252,18070645668])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x488424200088828bcee4ed67a4266e40,(branchAt 407 (branchAt 137 (branchAt 55 (branchAt 47 (leaf [203889223882,7089507761,163142757817,23072910359]) (leaf [9156315789,202454954768,85880397286,66899351423])) (branchAt 119 (branchAt 106 (leaf [8126995863,82923297344]) (leaf [8916993651,15318775130,22037853054,58229392628])) (leaf [78233121560,13780129143]))) (branchAt 180 (branchAt 156 (leaf [8891740184,9108921745,101555203485,141984638107]) (leaf [13748806259,13163413766,24459703575,16441807053])) (branchAt 337 (leaf [39798591532,10524214815,13242487532,11870521442]) (branchAt 380 (leaf [21716549862,10543323330]) (leaf [80875377341,8133891008,20131406463]))))) (branchAt 871 (branchAt 666 (branchAt 517 (leaf [65945920287,15947315884,68125630181,10807789794]) (leaf [50424862314,7155049789,18168369597,60702148140])) (branchAt 783 (leaf [24063273155,12031566172,288758029300,7067515679]) (branchAt 795 (leaf [30216349671,131188149510]) (leaf [32399705548,11314029461,9542881105])))) (branchAt 1188 (branchAt 1117 (leaf [106185977508,61985084017,8306767659,15318606825]) (branchAt 1157 (leaf [14695645801,16517366192]) (leaf [22346427381,16762380594,92879571426]))) (branchAt 1462 (leaf [55668723877,8917230379,310756011862,103090664229]) (leaf [31390349,149911909144,7303459619,21109936989])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x8000000000000,(leaf [296656513007])),
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band06500 : Verified 6500 6525 :=
  of_run (data := cuts6500) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts6525 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x200000040000000011010000000,(branchAt 421 (leaf [10345308942,27508179490]) (leaf [109271630625,98365668892,22109829412]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x8000000020001000000002000000000,(leaf [7485522366,51359269820,17998967486,68720058788])),
  nil,
  nil,
  nil,
  nil,
  (0x800042100000000081040a00008,(branchAt 402 (branchAt 163 (leaf [17489292733,8844682232]) (leaf [28275385652,27398314561,38741660575])) (branchAt 615 (leaf [106783672975,43334698053]) (leaf [8341061994,7240280414,48779769757])))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band06525 : Verified 6525 6550 :=
  of_run (data := cuts6525) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts6550 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2020200000800000000,(leaf [7010450305,25667582234,19801520843,12373864944])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x40c80000200000000a68040009200,(branchAt 553 (branchAt 139 (leaf [48572300776,172303193937,191413570517,9643713659]) (leaf [130647655,10983619774,322092810949,19250630527])) (branchAt 1185 (leaf [8765984803,131556137347,10568553929,194181244845]) (leaf [65061583,75923921188,22402892747,184052146159])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2000000080804000,(leaf [18335438540,48902182889,10540135652,59947163409])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band06550 : Verified 6550 6575 :=
  of_run (data := cuts6550) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts6575 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x40,(leaf [288656807660])),
  nil,
  nil,
  nil,
  nil,
  (0x400000010000081000,(leaf [41890152144,20036747378,141971436084,22896820573])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2000000000100000880010400,(branchAt 310 (leaf [10392249662,92316382716,17202581129]) (leaf [8683787340,9322694157,6954362683,29754297521]))),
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
private theorem band06575 : Verified 6575 6600 :=
  of_run (data := cuts6575) (by decide +kernel) (by decide +kernel)

theorem Region043 : Verified 6450 6600 :=
  (join (join band06450 (join band06475 band06500)) (join band06525 (join band06550 band06575)))

end LP09
