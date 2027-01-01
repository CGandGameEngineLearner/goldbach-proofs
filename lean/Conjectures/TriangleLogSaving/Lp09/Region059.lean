import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8850 : List Cut := [
  (0x10000002000002000080000,(leaf [91860364782,8505099064,46059414,19392278899])),
  nil,
  nil,
  nil,
  nil,
  (0x2000000080200200020240020,(branchAt 299 (branchAt 259 (leaf [25847227188,9156224210,10568426908]) (leaf [16843933729,99070153139])) (branchAt 565 (leaf [28889134126,16844278686]) (leaf [60557033261,216383889886,69069400569])))),
  nil,
  nil,
  nil,
  nil,
  (0x2000,(leaf [59190348])),
  nil,
  nil,
  nil,
  nil,
  (0x10000000000800000420000,(leaf [10474316607,37058969121,19310581582,98299858491])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000200000000000a002200018040,(branchAt 269 (leaf [22346060347,31320441569,14890967484,8231071734]) (branchAt 430 (leaf [33466537793,9124620161]) (leaf [18829370949,12021600158,11719744392])))),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08850 : Verified 8850 8875 :=
  of_run (data := cuts8850) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8875 : List Cut := [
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
  (0x1000000000000000000,(leaf [46526912520])),
  nil,
  nil,
  nil,
  nil,
  (0x800000000003004,(leaf [28161841,10194447622,50620098777,17259685227])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08875 : Verified 8875 8900 :=
  of_run (data := cuts8875) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8900 : List Cut := [
  nil,
  (0x10010040080010000000000,(branchAt 596 (leaf [272517835,19838994871]) (leaf [181777639942,106582703175,218359682450]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10,(leaf [12295490955])),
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
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08900 : Verified 8900 8925 :=
  of_run (data := cuts8900) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8925 : List Cut := [
  (0x15001001802100a00044028080913011,(branchAt 147 (branchAt 80 (branchAt 50 (leaf [20547027183,9850886416,12332896532]) (leaf [87226437083,29489995065,110869749495])) (branchAt 120 (leaf [100957793491,7315519622,32022342227]) (leaf [15742840723,7787945161,10741238712,23387331871]))) (branchAt 520 (branchAt 325 (leaf [21109455771,208730450935,193366511610]) (leaf [8275124598,15145576136,122012220769,22887440571])) (branchAt 630 (leaf [64762599,9926718407,15145211567]) (leaf [13902821728,14475647845,7240545569,182988874501]))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x80,(leaf [10879726503])),
  nil,
  nil,
  (0x10,(leaf [13389927803])),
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
  (0x1000060002204000100,(branchAt 389 (leaf [206059487873,12314547035,7532933025]) (leaf [7152016963,24063295208,89513373680,34293636917]))),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08925 : Verified 8925 8950 :=
  of_run (data := cuts8925) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8950 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2050488c063c5c601441c2812f5d981,(branchAt 403 (branchAt 170 (branchAt 81 (branchAt 56 (leaf [234389885875,7944634758,107661103064]) (leaf [13695501694,17306373967,96893812251,119586763649])) (branchAt 106 (leaf [21562580355,12949550149,45646612990]) (leaf [23094555243,173523195170,68257685968,30792333192]))) (branchAt 332 (branchAt 181 (leaf [7268544600,14789984603,18731908601]) (leaf [40817977372,72903865459,9825767585,10002557663])) (branchAt 366 (leaf [30292056117,7853752334,16564198477]) (leaf [51226711485,28624727883,12477557903,128064480041])))) (branchAt 903 (branchAt 656 (branchAt 446 (leaf [174633532301,28498815011,9203236876]) (leaf [120133848847,33466442730,117985806223,12069018046])) (branchAt 785 (leaf [52444451660,59229938807,9316678658]) (leaf [347695791030,18659529643,12468798844,33689232957]))) (branchAt 1408 (branchAt 1024 (leaf [276309823958,8520825768,70003856966]) (leaf [18886000583,19524567335,50186054998,101863555933])) (branchAt 1610 (leaf [9030168624,58217147046,40354998474]) (leaf [32296300705,11987386179,307906088737,9955358621])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x24000,(leaf [10181508701,36665510233])),
  nil,
  nil,
  nil,
  nil,
  (0x40000,(leaf [16608496653])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08950 : Verified 8950 8975 :=
  of_run (data := cuts8950) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts8975 : List Cut := [
  nil,
  (0x4080020480001080000066420900000,(branchAt 546 (branchAt 321 (leaf [97466282680,335754659631,17344530486]) (leaf [198956723589,74401840314,111348306685,80168053799])) (branchAt 623 (leaf [37499352,33378488720,69169109,216456873]) (leaf [16655410030,11832839702,7598958623,61985078531])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1000,(leaf [28936174204])),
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
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band08975 : Verified 8975 9000 :=
  of_run (data := cuts8975) (by decide +kernel) (by decide +kernel)

theorem Region059 : Verified 8850 9000 :=
  (join (join band08850 (join band08875 band08900)) (join band08925 (join band08950 band08975)))

end LP09
