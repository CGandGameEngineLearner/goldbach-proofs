import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts12000 : List Cut := [
  (0x4404240b0130634091f877111c289,(branchAt 381 (branchAt 130 (branchAt 60 (branchAt 48 (leaf [117086196959,50515864391,23312120489]) (leaf [81951090865,13987755792,30673005096,177040045428])) (branchAt 84 (leaf [17819560564,161056631966,150795754557]) (leaf [27394783465,8680844012,16079841660,19744622807]))) (branchAt 257 (branchAt 157 (leaf [8020728312,15475850351,303441745159,10005111137]) (leaf [14560046591,78680055823,114635188344,182259357185])) (branchAt 284 (leaf [298132228242,7108449067,107208673146]) (leaf [11530737126,36218927922,188308151717,29905235374])))) (branchAt 801 (branchAt 569 (branchAt 422 (leaf [35297359825,37023783166,176690830814]) (leaf [15016760173,14814845711,10731968961,31774007564])) (branchAt 651 (leaf [18165317102,10700322680,30257394856,7646325453]) (leaf [7598549712,16111464075,311774788521,33000631172]))) (branchAt 1183 (branchAt 859 (leaf [9199761087,21704695759,164086446700]) (leaf [11052824999,7944887377,8561547431,8221481981])) (branchAt 1557 (leaf [13672979729,17268859564,152599506,29228699357]) (leaf [10634848277,11345621374,41997216865,8882013138])))))),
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
  (0x20000,(leaf [234692191332])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x9028000014000a8800400140840000,(branchAt 567 (branchAt 173 (leaf [23676758610,45532845507,103112427236,365032041443]) (branchAt 338 (leaf [15985451329,364088195631]) (leaf [12097068944,128875851577,33670469951]))) (branchAt 827 (branchAt 592 (leaf [118268697425,10175016761]) (leaf [11011677620,7532626851,52444471746])) (branchAt 1132 (leaf [12251498396,11031086543]) (leaf [7114078737,11040519524,9936384958]))))),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band12000 : Verified 12000 12025 :=
  of_run (data := cuts12000) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts12025 : List Cut := [
  nil,
  (0x201000000,(leaf [16126695996,55715989112])),
  nil,
  nil,
  nil,
  (0x400000002000000000000000,(leaf [9448672257,31490575494])),
  nil,
  nil,
  nil,
  nil,
  (0x800000000000020002008000000,(leaf [14110224286,132471871493,8372832729,11260307480])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x480808142d252368734deff81f9cfcf7,(branchAt 401 (branchAt 147 (branchAt 70 (branchAt 51 (branchAt 13 (leaf [59216863029,10870161383]) (leaf [8520513682,102319960352,69636072158])) (branchAt 57 (leaf [20102797283,28889326348,10543578706]) (leaf [7183377876,21830431974,10870425120]))) (branchAt 128 (branchAt 93 (leaf [12729775405,72882100714,37579708]) (leaf [60472297851,7712452120,143616839005])) (branchAt 137 (leaf [232468195833,124550826748,375752619962]) (leaf [14220633042,37712589374,288930685281])))) (branchAt 299 (branchAt 172 (branchAt 155 (leaf [107582631623,31538117133,43646012916]) (leaf [12147704376,113644320028])) (branchAt 290 (leaf [320262403469,15686883887,12836699798,70479017988]) (leaf [14299391913,11911942851]))) (branchAt 345 (branchAt 316 (leaf [318975540987,60557489186,26460384340]) (leaf [36381962378,10945676643,60321241136])) (branchAt 387 (leaf [16268461420,8898060297,11012230961]) (leaf [11392343601,21355047411,31131858334]))))) (branchAt 823 (branchAt 545 (branchAt 427 (branchAt 407 (leaf [84344640,10099568928]) (leaf [11559143809,34105060334,131770233181])) (branchAt 533 (leaf [31046848982,190563814227,75987249794]) (leaf [9250751946,14833971882,30955550623]))) (branchAt 663 (branchAt 593 (leaf [170745533109,16816163959,10785587364]) (leaf [31327420,23906111379,25318540390])) (branchAt 769 (leaf [15551089488,103883247352,74411942]) (leaf [150559532637,98305606621,57830147587])))) (branchAt 915 (branchAt 860 (branchAt 834 (leaf [17375732034,42560488949]) (leaf [7209057354,24742729117,15431504935])) (branchAt 891 (leaf [12676128790,93967750363,31735861915]) (leaf [12110061465,97488026047,44385353257]))) (branchAt 1442 (branchAt 1193 (leaf [11477600190,48949132958,225909074157]) (leaf [14371940467,32019480594,31736121772])) (branchAt 1798 (leaf [36269119356,39521668253,50412267571]) (leaf [104024624035,20855133043,11172725971]))))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band12025 : Verified 12025 12050 :=
  of_run (data := cuts12025) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts12050 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  (0x20000,(leaf [23566410799])),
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
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band12050 : Verified 12050 12075 :=
  of_run (data := cuts12050) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts12075 : List Cut := [
  (0x100090d0020c810840c1488834,(branchAt 567 (branchAt 157 (branchAt 131 (leaf [36803493341,53111504345,16155412898]) (leaf [33255236761,43186581597,41770830720,49563185660])) (branchAt 259 (leaf [27804734,10257221801,30702135]) (leaf [17536080131,162888090161,33170793568,179619550582]))) (branchAt 781 (branchAt 595 (leaf [287552925577,14645126131,15507130201]) (leaf [91586870809,26781264900,212523958009,56021041142])) (branchAt 862 (leaf [7944605468,19414482608,51761598484]) (leaf [7334824903,61588765023,311381938823,70610858405]))))),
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
  (0x2000000040000,(leaf [12351976060,205572233408])),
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
private theorem band12075 : Verified 12075 12100 :=
  of_run (data := cuts12075) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts12100 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000100000000000002000,(leaf [7293653070,199737114400,99532867357])),
  nil,
  nil,
  nil,
  nil,
  (0x104000000000000000400000,(leaf [7108474028,254897201559,17806689107])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x800000000000001000018000000008,(branchAt 384 (leaf [25218294919,9184163105]) (leaf [14975239314,20725999073,27592041]))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band12100 : Verified 12100 12125 :=
  of_run (data := cuts12100) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts12125 : List Cut := [
  nil,
  (0x10020000000000000400180000,(branchAt 1431 (leaf [60651947667,45366196944]) (leaf [122445934635,19194266863,20131294163]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x100000000001000000000,(leaf [37591887,68418555315])),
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
private theorem band12125 : Verified 12125 12150 :=
  of_run (data := cuts12125) (by decide +kernel) (by decide +kernel)

theorem Region080 : Verified 12000 12150 :=
  (join (join band12000 (join band12025 band12050)) (join band12075 (join band12100 band12125)))

end LP09
