import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1500 : List Cut := [
  (0x12001048001018140044c084044201,(branchAt 348 (branchAt 116 (branchAt 58 (leaf [10144034467,11833232113]) (leaf [16865838199,8274892396,135264903461])) (branchAt 268 (leaf [26121105039,30924640264]) (leaf [23157546269,31745149986,11383407788]))) (branchAt 539 (branchAt 390 (leaf [9250220534,19744163914]) (leaf [19045836479,14261273497,7485268394])) (branchAt 1309 (leaf [13987562071,20905638241]) (leaf [159619635251,30957636,7107837832]))))),
  nil,
  nil,
  nil,
  nil,
  (0x10000000000000000000,(leaf [6994655539])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x80000000000000000,(leaf [12392900517])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10800000100000404232430c4988308,(branchAt 661 (branchAt 277 (branchAt 88 (leaf [11666404299,56776201537,28125039425]) (leaf [10700214828,19130885861,12600328901])) (branchAt 418 (leaf [226607564706,21770176398,30021600649]) (leaf [18385834464,18523942728,20855308562]))) (branchAt 1082 (branchAt 908 (leaf [107642097039,145595865852,11959201491]) (leaf [37719455472,135444321501,214996922565])) (branchAt 1582 (leaf [19911508782,33994750512,170890240578]) (leaf [113008629,81130532511,8221785480]))))),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band01500 : Verified 1500 1525 :=
  of_run (data := cuts1500) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1525 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0xc2410400004c004a9041560150c3044,(branchAt 393 (branchAt 63 (branchAt 56 (branchAt 42 (leaf [39732203069,75197611965,14355553997,9945295209]) (leaf [8162157703,16882117451,59472186054,189204556577])) (leaf [19518226301,10804749005])) (branchAt 188 (branchAt 133 (leaf [24095352908,209139378312]) (leaf [8794266031,125531956548,70459924244])) (branchAt 291 (leaf [10495910170,29757195154]) (leaf [117472594181,24327929809,68762859])))) (branchAt 840 (branchAt 545 (branchAt 437 (leaf [7926390736,22745375395]) (leaf [119920168750,98063384875,15101450938])) (branchAt 616 (leaf [236249064227,26036323846]) (leaf [11492983297,12295644609,7174231505]))) (branchAt 1171 (branchAt 885 (leaf [60472003817,32871463790]) (leaf [11779867236,73750753892,202854517036])) (branchAt 1568 (leaf [160666655615,50345940994,18073958127]) (leaf [40694843851,137076883988,16891701461])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000000000001000004010080004200,(branchAt 666 (leaf [39304869159,18470696752,58446107964]) (leaf [200180026464,23195550611,137300019196,9250674934]))),
  nil,
  nil,
  nil,
  nil,
  (0x100000000000000400013100000,(branchAt 659 (leaf [35702517785,68705330,15853250860]) (leaf [32135566393,9911003828,105600813628]))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band01525 : Verified 1525 1550 :=
  of_run (data := cuts1525) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1550 : List Cut := [
  nil,
  (0x800200000000c80a0008800100002,(branchAt 274 (branchAt 66 (leaf [55178327981,51349935823]) (leaf [34000822050,8331857882,20905339919])) (branchAt 321 (leaf [86707304328,7089633244,12597249050]) (leaf [18825761646,10256927132,14050747141])))),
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
  (0x10000000000000000000000004000000,(leaf [215299020201,28140156577])),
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
private theorem band01550 : Verified 1550 1575 :=
  of_run (data := cuts1550) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1575 : List Cut := [
  (0x16052d6a380ccd487e67dcc708ad5fd6,(branchAt 345 (branchAt 93 (branchAt 53 (branchAt 19 (branchAt 11 (leaf [29124860590,75300535,28795136374]) (leaf [8237473968,49572143775,81746798916])) (branchAt 42 (leaf [8954600819,16516810229,82621046309,224248055759]) (leaf [9785323768,118473560043]))) (branchAt 78 (branchAt 60 (leaf [57037469877,15872092148,298044106873]) (leaf [102659827644,261327198633,80894349731])) (branchAt 92 (leaf [15995119065,266995461790,9615048901,28672392854]) (leaf [7991796606,159320541086])))) (branchAt 171 (branchAt 128 (branchAt 121 (leaf [19555468516,10870276388,11040067758]) (leaf [106642178418,41534654160,59060059485])) (branchAt 133 (leaf [88569737505,11719580344]) (leaf [13163670131,7900644515,167795415088]))) (branchAt 265 (branchAt 185 (leaf [16535653418,87245738390,49195134610]) (leaf [7151891433,10794950009,363757961999])) (branchAt 311 (leaf [42560805761,124903306368,48250787223]) (leaf [181120632264,7428938283,27291123602]))))) (branchAt 853 (branchAt 575 (branchAt 388 (branchAt 360 (leaf [17130675056,37581766]) (leaf [16404072543,20703780682,16309716067])) (branchAt 393 (leaf [16772014278,9316260612,85172431303]) (leaf [91105724418,215799246062,33136154285]))) (branchAt 771 (branchAt 645 (leaf [15544768925,10929919215,11342551560]) (leaf [24328088865,126196263019,135991548318])) (branchAt 829 (leaf [191705959102,7155371964,58764047660]) (leaf [9945832260,74376101000,83206635957])))) (branchAt 1435 (branchAt 1113 (branchAt 912 (leaf [26366233527,32076162573,14371946280]) (leaf [38099839490,80661809106,327601364032])) (branchAt 1145 (leaf [30257797679,7737034074,74706473826]) (leaf [373289551720,27521125244,29851490558]))) (branchAt 1890 (branchAt 1557 (leaf [7765903061,37417447735,51349818917]) (leaf [38336161982,19782629259,57851899170])) (branchAt 2649 (leaf [35731482266,12996881097,15636059157]) (leaf [17929242898,129354282022,14664372196]))))))),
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
  (0x1000200000804260206f040200,(branchAt 534 (branchAt 164 (leaf [112763711120,32626458472,363877404606,16986085321]) (leaf [9190449095,82074000277,20009033461,14154264630])) (branchAt 811 (leaf [9454549866,39232489008,94181891615,31972298509]) (branchAt 1062 (leaf [33764834335,8624757123]) (leaf [9627843594,89727252702,52658581431]))))),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band01575 : Verified 1575 1600 :=
  of_run (data := cuts1575) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1600 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x6082820039c05625c2004604242cb6d,(branchAt 337 (branchAt 149 (branchAt 72 (branchAt 14 (leaf [148539825829,42214520495,297820422776]) (leaf [242865061089,147804075097,10001897154])) (branchAt 122 (leaf [26894926455,10927136979,11005554592]) (leaf [42343148263,167829900575,30842413238]))) (branchAt 265 (branchAt 185 (leaf [33050785154,292630249155,15400479999]) (leaf [9202924923,7302998671,15978808351])) (branchAt 307 (leaf [11761024704,31824095436,16268529758]) (leaf [106563391743,111426429081,7551620457,8939307639])))) (branchAt 831 (branchAt 590 (branchAt 387 (leaf [18073822003,8605168033,17117943942]) (leaf [25262107186,14365624813,8105294289])) (branchAt 657 (leaf [9954879355,8023608436,16891620319]) (leaf [85597293158,121977588389,10870727395]))) (branchAt 1462 (branchAt 1041 (leaf [39147614395,16734352618,214996967764]) (leaf [10495839113,8174588167,148684430632])) (branchAt 1837 (leaf [10637950580,16865849993,12676032025]) (leaf [12352429323,22292840267,17306918222,32465530876])))))),
  nil,
  nil,
  nil,
  nil,
  (0x10000000000000000000800,(leaf [248093085633,275186825895])),
  nil,
  nil,
  nil,
  nil,
  (0x1000000,(leaf [24095008413])),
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
private theorem band01600 : Verified 1600 1625 :=
  of_run (data := cuts1600) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1625 : List Cut := [
  nil,
  (0x400000000004000000000000000,(leaf [44233747395,65236813])),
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
  (0x100000000000000000000000000,(leaf [119193273403])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band01625 : Verified 1625 1650 :=
  of_run (data := cuts1625) (by decide +kernel) (by decide +kernel)

theorem Region010 : Verified 1500 1650 :=
  (join (join band01500 (join band01525 band01550)) (join band01575 (join band01600 band01625)))

end LP09
