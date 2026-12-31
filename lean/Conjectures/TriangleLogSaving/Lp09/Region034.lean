import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts5100 : List Cut := [
  (0x200000000010000000,(leaf [16941877447,7315573355])),
  nil,
  nil,
  nil,
  nil,
  (0x400000000080104100400100000,(branchAt 528 (leaf [27102645974,7881742230,194574632259]) (leaf [106696560,89151829614,42314960395,61107390431]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1884050b38414c5f904d7885bfadfc50,(branchAt 427 (branchAt 171 (branchAt 64 (branchAt 19 (branchAt 12 (leaf [14705444061,12644832212,62730614360,256048457464]) (leaf [220725075379])) (branchAt 31 (leaf [244292589027,10005414544,17967249482]) (leaf [228174426273,73231137047]))) (branchAt 93 (branchAt 70 (leaf [17234471920,222141003964]) (leaf [101948381324,9275783991,19231780857])) (branchAt 119 (leaf [97484915855,7878565133,14695337765]) (leaf [49735031,37153327,116598175511])))) (branchAt 345 (branchAt 299 (branchAt 277 (leaf [8473621310,14959655267,20074629568]) (leaf [67739080151,29433280965,48839311193])) (branchAt 321 (leaf [109403795631,40487562082]) (leaf [7711897512,14928057503,58464947475]))) (branchAt 368 (branchAt 346 (leaf [15431489864,22745794332]) (leaf [155259017630,8844593684,84228854353])) (branchAt 405 (leaf [9785482204,188254645679,35769086057,203260032610]) (leaf [37870328324,54284466971]))))) (branchAt 659 (branchAt 542 (branchAt 451 (branchAt 432 (leaf [34369254373,94871124833]) (leaf [18093358915,12836550394,46868637])) (branchAt 537 (leaf [17079888215,66656977058,25526494612]) (leaf [317676600704,17637086194,36303314208]))) (branchAt 650 (branchAt 594 (leaf [110275390080,45923752]) (leaf [249209627737,160301805274,34190005161])) (branchAt 654 (leaf [24460039228,15947860694,34221354193]) (leaf [21175502196,12176262073])))) (branchAt 1140 (branchAt 836 (branchAt 780 (leaf [13987757303,61834131876]) (leaf [34567253042,10033684772,17712566812])) (branchAt 908 (leaf [97485020635,56464343834,8939251324]) (leaf [9246979791,42912992101,17947954701]))) (branchAt 1623 (branchAt 1462 (leaf [10590758959,7548701654]) (leaf [208309230132,7756499845,9908197530])) (branchAt 1901 (leaf [76250899888,136189729586,46372897507]) (leaf [54168326278,12484018085,7221232302]))))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1000000000000000,(leaf [24988438401])),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band05100 : Verified 5100 5125 :=
  of_run (data := cuts5100) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts5125 : List Cut := [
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
  nil,
  nil,
  (0x504006a10202b6088d3020a090880601,(branchAt 654 (branchAt 299 (branchAt 101 (leaf [19678319411,13308015170,16403879291,93967998119]) (branchAt 137 (leaf [289220148462,9042504898]) (leaf [162897104,187782673209,150024660973]))) (branchAt 380 (leaf [8939203830,8614777771,125233074457,11958822444]) (branchAt 587 (leaf [197141555271,65745895]) (leaf [25460128841,114264303674,18168421308])))) (branchAt 917 (branchAt 829 (leaf [23170193639,136903814340,24538302473,114918531079]) (branchAt 880 (leaf [90834822158,10505449656]) (leaf [74958305310,15648707487,19131347666]))) (branchAt 1121 (branchAt 1068 (leaf [12351722374,194408198074]) (leaf [8193660284,383783619857,7925974318])) (branchAt 1347 (leaf [7151853637,11181947759]) (leaf [12110081854,8939163809,7957193815])))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band05125 : Verified 5125 5150 :=
  of_run (data := cuts5125) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts5150 : List Cut := [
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
  (0x4020000000000000004000000004,(branchAt 891 (leaf [6906853109,9143625064]) (leaf [8096200626,9562166933,33277484837]))),
  nil,
  nil,
  nil,
  (0x1000000000000000000000000000000,(leaf [73819651590])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band05150 : Verified 5150 5175 :=
  of_run (data := cuts5150) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts5175 : List Cut := [
  (0x5000010202000002000000400810000,(branchAt 374 (leaf [25152149363,21688270624,22038091617,7986116200]) (branchAt 855 (leaf [181913438224,9580684364]) (leaf [35945402359,43692598980,88349508448])))),
  nil,
  nil,
  nil,
  nil,
  (0x2000000000000000400000000000040,(leaf [719629371,66609602737,19348430975])),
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
  (0x10004000003100820100142441801081,(branchAt 338 (branchAt 124 (branchAt 34 (leaf [58971425022,28546643352]) (leaf [21874179837,44901087517,14201419323])) (branchAt 169 (leaf [58913469,26469868991]) (leaf [106921753780,58229095021,15978744911]))) (branchAt 774 (branchAt 618 (leaf [33538897306,98891039175]) (leaf [88456447095,9184284631,8778739082])) (branchAt 847 (leaf [10335705325,90080185946]) (leaf [155750304100,10002182943,124506815574]))))),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band05175 : Verified 5175 5200 :=
  of_run (data := cuts5175) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts5200 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2000021000010180004100200408,(branchAt 437 (branchAt 165 (leaf [118841551631,7900975700]) (leaf [7208738660,9693991947,14994505468])) (branchAt 1198 (leaf [16400358751,131745242478,15167528941]) (leaf [51233109356,116330967371,114154401410])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10000000000001000040000000000,(leaf [13437524819,98306241682,18580328219])),
  nil,
  nil,
  nil,
  nil,
  (0x100000,(leaf [36029622705])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band05200 : Verified 5200 5225 :=
  of_run (data := cuts5200) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts5225 : List Cut := [
  nil,
  (0x4416008a4000020651640400701e6010,(branchAt 400 (branchAt 310 (branchAt 169 (leaf [10002573470,40804890340,81275084736,44196208103]) (leaf [151714037888,30893100,14503437433,23676806250])) (branchAt 368 (leaf [10181416458,13072669138,49263842743,42494267271]) (leaf [69365008020,8001211994,265469886747,7067450926]))) (branchAt 1030 (branchAt 865 (branchAt 653 (leaf [113295543282,30484270744]) (leaf [10700321303,9200104839,243009434019])) (leaf [60645485683,8624173715,292315388326])) (branchAt 1129 (leaf [30358060049,9199753628,35184001329,10681790742]) (branchAt 1288 (leaf [70966418744,21820908040]) (leaf [19911528713,15582635412,127428869551])))))),
  nil,
  nil,
  (0x10000000000,(leaf [15635931473])),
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
  (0x2000000000000,(leaf [165067732440])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band05225 : Verified 5225 5250 :=
  of_run (data := cuts5225) (by decide +kernel) (by decide +kernel)

theorem Region034 : Verified 5100 5250 :=
  (join (join band05100 (join band05125 band05150)) (join band05175 (join band05200 band05225)))

end LP09
