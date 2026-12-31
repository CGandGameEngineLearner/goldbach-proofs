import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3300 : List Cut := [
  (0x208000220400040120000401a000000,(branchAt 409 (branchAt 314 (leaf [41393097970,15636520208,43155206250]) (leaf [166914355088,222178602996,97787079758])) (branchAt 605 (leaf [23906562912,9674866310,14173209787]) (leaf [28244054543,35699958893,125997719701])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x200002000000000000000800000,(leaf [8303684914,60113879182,220574078457])),
  nil,
  nil,
  nil,
  nil,
  (0x120000000000,(leaf [18854088033,7737345258])),
  nil,
  nil,
  nil,
  (0x1001000000205000800400000000,(branchAt 362 (leaf [16494646053,158760595724,10175501768]) (leaf [23141606797,8520865327,162462881494,23799099163]))),
  nil,
  nil,
  nil,
  nil,
  (0x4000000000140000000,(leaf [31868480050,10927357093,93125248749])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03300 : Verified 3300 3325 :=
  of_run (data := cuts3300) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3325 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1000000000000020800000000000,(leaf [9945360553,36495799535,89230793576])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x40000000000000000000000004000000,(leaf [82020760712,11918163441])),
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
private theorem band03325 : Verified 3325 3350 :=
  of_run (data := cuts3325) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3350 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x80000000,(leaf [37124680041])),
  nil,
  nil,
  nil,
  nil,
  (0x4288212410125201304834604020,(branchAt 593 (branchAt 395 (branchAt 175 (branchAt 110 (leaf [17636712020,106547995123]) (leaf [77798624479,24242585655,35466797654])) (leaf [8888782889,141867759113,51113399883,86521720375])) (branchAt 449 (leaf [8105670729,146636886539,17060977859]) (leaf [9747471773,56313984942,23403042100,15148679539]))) (branchAt 1171 (branchAt 867 (leaf [267958028664,10410808082,118387962878,39373866576]) (leaf [52630079103,32097800859,147278470113,10945738823])) (branchAt 1373 (leaf [293573716284,69010051,10015096356,7900785608]) (leaf [32321164015,17061001354,25737179664,7787899771]))))),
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
private theorem band03350 : Verified 3350 3375 :=
  of_run (data := cuts3350) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3375 : List Cut := [
  nil,
  (0x40000000,(leaf [66694252937])),
  nil,
  nil,
  nil,
  nil,
  (0x2002000000,(leaf [28521439216,24648752466])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x900008c0030400c100026f028200700,(branchAt 518 (branchAt 136 (branchAt 66 (leaf [10543341791,15573493194,21717002709]) (leaf [10927402487,51878171560,31107270783])) (branchAt 377 (leaf [64835155026,89768109878,7350317365]) (leaf [30763765983,36636944038,65636918]))) (branchAt 847 (branchAt 771 (leaf [256247013847,269650345100,88815483689]) (leaf [45158772775,7797369737,29379919342])) (branchAt 1424 (leaf [37344559332,55190927746,7296582031]) (leaf [145051207576,143576225849,61519473856,261343053221]))))),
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
private theorem band03375 : Verified 3375 3400 :=
  of_run (data := cuts3375) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3400 : List Cut := [
  (0x800000000,(leaf [190224034494])),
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
  (0x14c99a58ac30098813c6d7ddb6cfdc22,(branchAt 349 (branchAt 149 (branchAt 44 (branchAt 28 (branchAt 16 (leaf [49924548450,9124900707,13569554596]) (leaf [8161929797,13280292714,22629373682])) (branchAt 38 (leaf [10747390453,13242575540,33123351290]) (leaf [96666271,11729069197,12091332090,64326162959]))) (branchAt 118 (branchAt 95 (leaf [180214449909,25529186356]) (leaf [261563281617,18659624766,30782662558])) (branchAt 146 (leaf [15947956112,142475158131,10665673886,19930373324]) (leaf [51289991494,109218843278])))) (branchAt 264 (branchAt 169 (branchAt 158 (leaf [12147403279,102033409478,69031841095]) (leaf [9756935070,13138300451,42485356295])) (branchAt 181 (leaf [18036064867,9190715271,19930222445]) (leaf [28501889076,10143869207,77892990554]))) (branchAt 326 (branchAt 290 (leaf [37794769305,270254410777,84332962997]) (leaf [49650811343,14695412427,7019783710])) (branchAt 345 (leaf [11833063019,65670840,50836688112]) (leaf [60003586154,7397653107,8237812299]))))) (branchAt 779 (branchAt 415 (branchAt 362 (branchAt 359 (leaf [59040875498,252415504175]) (leaf [44970410982,86622611269,147769537897])) (branchAt 376 (leaf [7853879498,9863740879,13591547546]) (leaf [43988598833,59094130721,12153645054]))) (branchAt 564 (branchAt 437 (leaf [15852906951,28803902495,38439806084]) (leaf [18117894743,47452267466,36803739527])) (branchAt 653 (leaf [83545971377,356469187152,122874361651]) (leaf [15145532437,9674788071,68382713])))) (branchAt 1200 (branchAt 847 (branchAt 798 (leaf [60928243228,43554870896,54054831215]) (leaf [9750523153,30408292844,60651375673])) (branchAt 914 (leaf [272242374868,9967716970,46304964]) (leaf [11795043682,59216826498,188865370778]))) (branchAt 1422 (branchAt 1354 (leaf [95332914543,354991057299,23619982334]) (leaf [73231565143,69531899299,46221326])) (branchAt 2116 (leaf [81696147354,8523824565,8614925558]) (leaf [105811715597,154853226446,8410187743]))))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x200000200040800040,(branchAt 299 (leaf [8520635621,187119000987]) (leaf [64785262966,14928408437,17394493692]))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03400 : Verified 3400 3425 :=
  of_run (data := cuts3400) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3425 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x110000000000,(leaf [87484651110,16564285155])),
  nil,
  nil,
  nil,
  nil,
  (0x100000000000100000000180081,(branchAt 635 (leaf [99533025132,112729177995,13260816755]) (leaf [7208787609,27678281346,10351580802]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x100000000000000000000,(leaf [25516649495])),
  nil,
  nil,
  (0x280000000000000,(leaf [19052484086,174350821811])),
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03425 : Verified 3425 3450 :=
  of_run (data := cuts3425) (by decide +kernel) (by decide +kernel)

theorem Region022 : Verified 3300 3450 :=
  (join (join band03300 (join band03325 band03350)) (join band03375 (join band03400 band03425)))

end LP09
