import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1200 : List Cut := [
  (0x10000800010066418200680822300010,(branchAt 401 (branchAt 297 (branchAt 156 (leaf [61089028441,214666632307]) (leaf [134384517542,50110168465,34070095086])) (branchAt 327 (leaf [9769535107,16621101065]) (leaf [7183682510,21641184860,90419720488]))) (branchAt 1093 (branchAt 554 (leaf [75684815684,21751763022]) (leaf [10181456156,21518578566,33056978379])) (branchAt 1358 (leaf [15362358046,81469767725,40497137643]) (leaf [7532987768,24736634657,8230898242]))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x8000020000000000000,(leaf [20619258158,160468670951])),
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
private theorem band01200 : Verified 1200 1225 :=
  of_run (data := cuts1200) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1225 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x13080002824000062070211e1a852006,(branchAt 378 (branchAt 256 (branchAt 89 (branchAt 86 (leaf [193020719234,9023522686,9542831152,20807947799]) (leaf [16985776523])) (branchAt 140 (leaf [15145289211,21594595120]) (leaf [30653734642,208636015309,283048011838]))) (branchAt 320 (branchAt 308 (leaf [10345080171,14601197171,25585897622,59169651144]) (leaf [8765944517,15834154338,49792352012])) (leaf [24460056736,57106601590,13626195787]))) (branchAt 814 (branchAt 446 (branchAt 408 (leaf [114264276193,37571410395]) (leaf [119180779677,102395453210,81180628222])) (branchAt 660 (leaf [76279512905,14261206894]) (leaf [198182569689,132100263009,8274958913]))) (branchAt 1159 (branchAt 883 (leaf [24988463385,27350596731]) (leaf [240555416463,31569543571,13035012838])) (branchAt 1288 (leaf [54055055125,31246681]) (leaf [9542905222,7359750268,37109229785])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000000000000000000000000000000,(leaf [30565522306])),
  nil,
  nil,
  (0x20000000000,(leaf [17485835418])),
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
private theorem band01225 : Verified 1225 1250 :=
  of_run (data := cuts1225) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1250 : List Cut := [
  nil,
  (0x20000000000000000,(leaf [34853641999])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000001010080080140200801211000,(branchAt 321 (branchAt 143 (leaf [7067515355,37580914321,87793011090,132603517106]) (leaf [89768430275,90230860390,12201009864,70704991888])) (branchAt 435 (leaf [12175608075,235534883987,11118896447,93175618672]) (leaf [215424573154,9954688779,97787079758,23613611936])))),
  nil,
  nil,
  nil,
  nil,
  (0x8000000000004008,(leaf [47496343711,34513743910,14975973851])),
  (0x10000000000000000000400000,(leaf [10662723469,30735991964])),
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
private theorem band01250 : Verified 1250 1275 :=
  of_run (data := cuts1250) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1275 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1000000000000000000010000000,(leaf [88767773193,24547988933])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x800080c4000148000010002000,(branchAt 308 (branchAt 56 (leaf [358596007774,36133988646]) (leaf [241449075805,50147826979,66417777960])) (branchAt 409 (leaf [45319378939,15620186509]) (leaf [21895886967,52850143274,119256318807])))),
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
private theorem band01275 : Verified 1275 1300 :=
  of_run (data := cuts1275) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1300 : List Cut := [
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
  (0x2000000000000004500000200414040,(branchAt 121 (leaf [9231884107,60113290191,16252458030,10495851585]) (branchAt 387 (leaf [18278609013,23510205880]) (leaf [8684466646,28848628374,24063801649])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10080000000400020002110c0100104,(branchAt 666 (branchAt 111 (leaf [18561420841,13081643131,53337756995]) (leaf [91495079949,10439396730,64523948064])) (branchAt 840 (leaf [8020340702,13742390294,24610899899]) (leaf [42937657220,97125929147,167379617205])))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band01300 : Verified 1300 1325 :=
  of_run (data := cuts1300) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1325 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4120400c00000200000121002004,(branchAt 267 (branchAt 104 (leaf [9977319028,134160602793,7428703242]) (leaf [7523221325,9200229449,18759955415])) (branchAt 540 (leaf [10785190267,7570280461,33633109632]) (leaf [19687826147,14695749069,10473774826,13497454886])))),
  nil,
  (0x80,(leaf [10879907389])),
  nil,
  nil,
  (0x200000000050e901040591024410d,(branchAt 320 (branchAt 155 (branchAt 67 (leaf [173051649870,32635523707]) (leaf [25460298675,38190997045,18665525610])) (branchAt 257 (leaf [11861376794,70280584487,17989233690]) (leaf [43186418583,33711847324,89859581569]))) (branchAt 621 (branchAt 416 (leaf [95619798701,9967406843]) (leaf [19121394139,10996276584,141650597830])) (branchAt 794 (leaf [14843586162,11304481554,33654972923]) (leaf [49046748390,28215791607,25828014915]))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x801000000000000000000000000400,(leaf [62142808256,40298434909,11072011118])),
  nil,
  nil,
  (0x80000000,(leaf [84762073])),
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band01325 : Verified 1325 1350 :=
  of_run (data := cuts1325) (by decide +kernel) (by decide +kernel)

theorem Region008 : Verified 1200 1350 :=
  (join (join band01200 (join band01225 band01250)) (join band01275 (join band01300 band01325)))

end LP09
