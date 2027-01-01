import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14400 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x400000000000000000000020000000,(leaf [206380858041,193803740390])),
  nil,
  nil,
  nil,
  (0x100000000000000000000,(leaf [234069469192])),
  nil,
  nil,
  nil,
  nil,
  (0x80100001000000100022000800,(branchAt 533 (leaf [154466671013,55319207121,60645226887]) (leaf [127863311577,276247372361,30012184278,121618574648]))),
  nil,
  nil,
  nil,
  nil,
  (0x1000000000000000000000000,(leaf [115415783622])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band14400 : Verified 14400 14425 :=
  of_run (data := cuts14400) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14425 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x800080020810000000000,(branchAt 83 (leaf [23094793320,10681627790]) (leaf [237183761719,13899477738,250823656359]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x8000000000000000000000000,(leaf [64297322981])),
  nil,
  nil,
  (0x40000000000000000,(leaf [35872743027])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x400000004000000,(leaf [177908295946,10257174910])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band14425 : Verified 14425 14450 :=
  of_run (data := cuts14425) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14450 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x100010000000000,(leaf [136970107425,14597822947])),
  nil,
  nil,
  nil,
  nil,
  (0x2400100008040000220000290001000,(branchAt 180 (branchAt 31 (leaf [15239881661,153522625019,15979259730]) (leaf [10964767284,26756443706,28961822603])) (branchAt 849 (leaf [9935864266,13176336975,143915531700]) (leaf [142302063087,27606966,7816191268,21166564474])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x840000000000040000003080080040,(branchAt 400 (leaf [55272499017,37351357331,17083303928,7759035526]) (leaf [92174851097,11776136669,45894690860,183618339693]))),
  nil,
  nil,
  (0x400000,(leaf [37360878378])),
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band14450 : Verified 14450 14475 :=
  of_run (data := cuts14450) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14475 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x200000000000,(leaf [9417028417])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0xf4a93a908091233be250da361d6088a,(branchAt 440 (branchAt 122 (branchAt 64 (branchAt 37 (leaf [12949501772,7787910511,143085644757,8294431117]) (branchAt 50 (leaf [57404863331,22066315909]) (leaf [9646444047,153475740,179846090417]))) (branchAt 96 (leaf [41742321924,40496839166,33954039994,154752564132]) (branchAt 105 (leaf [18005046779,53526612887]) (leaf [227000720804,122694959128,22270912120])))) (branchAt 257 (branchAt 157 (branchAt 145 (leaf [32632284111,104905502747]) (leaf [42117129553,78724039924,92832127087])) (leaf [36709342337,45319214764,44853808759,54294332498])) (branchAt 369 (branchAt 277 (leaf [13044287643,16563936614]) (leaf [42402884037,61815194881,318012768330])) (branchAt 403 (leaf [74820194733,6956900198,13871503784]) (leaf [23025692793,8938808560]))))) (branchAt 1096 (branchAt 795 (branchAt 556 (branchAt 445 (leaf [10634589609,168330115321]) (leaf [19628135750,20593879531,13846274661])) (branchAt 665 (leaf [40865168051,12109626241]) (leaf [31736356130,35835183604,175360856366]))) (branchAt 861 (leaf [26048465361,80960624917,7221698769,48178446685]) (branchAt 890 (leaf [165507873140,19328957563]) (leaf [10014856513,22148175796,82904240070])))) (branchAt 1343 (branchAt 1131 (leaf [17485616984,136177119733,74870860,82357340730]) (branchAt 1172 (leaf [13317551465,48528230388]) (leaf [91246908276,17696983330,326034527765]))) (branchAt 1644 (branchAt 1393 (leaf [119115013101,126400465241]) (leaf [284787553434,14645547141,138020474276])) (branchAt 1929 (leaf [10826466858,88142064903]) (leaf [106651262720,9694205714,189264511731]))))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x800000000000000,(leaf [15608226064]))]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band14475 : Verified 14475 14500 :=
  of_run (data := cuts14475) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14500 : List Cut := [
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
  (0x184800000018020100800800,(branchAt 600 (branchAt 422 (leaf [10024314595,8605623143]) (leaf [30612745497,84695324,33937961990])) (branchAt 848 (leaf [29490258304,13635359453]) (leaf [91212344694,8388290926,52724441196])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2f1110919348d50bbd6d3b5d5f583370,(branchAt 390 (branchAt 151 (branchAt 74 (branchAt 51 (branchAt 26 (leaf [22566598306,100658923498,28511889424]) (leaf [54498292699,20326581735,151918658393])) (branchAt 67 (leaf [143182530146,23714705573,28942896555,128866899161]) (leaf [7689743181,184609216750]))) (branchAt 121 (branchAt 100 (leaf [50278547,57914533987,357875479085]) (leaf [9454690399,9108483886,10473991991,172038605875])) (branchAt 131 (leaf [73045699711,33925500569,11776778340]) (leaf [31446979559,41985143949,7472988739])))) (branchAt 326 (branchAt 278 (branchAt 175 (leaf [8303673482,34683645713,26756618045]) (leaf [333914589293,10193917116,45712461060])) (branchAt 308 (leaf [45997763,10946273695,238979580924]) (leaf [11012036793,521935206,30720094061]))) (branchAt 370 (branchAt 346 (leaf [220464330586,269458458102,213593666210]) (leaf [16721149075,20197449009,84055743885])) (branchAt 386 (leaf [20499488229,37344660945,9033388520]) (leaf [8237563642,7360068152,20147451621,290711506583]))))) (branchAt 671 (branchAt 444 (branchAt 421 (branchAt 413 (leaf [19517687178,172953734709,10303837666,25998149210]) (leaf [290062922268,121332882790])) (branchAt 431 (leaf [7485272265,17947954701,18451713764]) (leaf [277105792905,10807259111,141758233493]))) (branchAt 597 (branchAt 532 (leaf [18335271433,162082678126,201661629809]) (leaf [43636636094,52236484371,18240650462])) (branchAt 654 (leaf [107283968318,23025242855,26158647319,104581348707]) (leaf [14597862015,34070104173])))) (branchAt 1169 (branchAt 909 (branchAt 857 (leaf [7721496349,382679449979,10747984420,159131691445]) (leaf [81897472961,92977065090])) (branchAt 1124 (leaf [47074854,145775265097,21688381752]) (leaf [8954356331,91822555102,19348247348,105623155959]))) (branchAt 1435 (branchAt 1346 (leaf [9785130625,6862959037,111087212014]) (leaf [7444780592,12666592385,32698861439])) (branchAt 1861 (leaf [59120964,13874275777,62935461230]) (leaf [15790518440,57163340204,117860131667]))))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band14500 : Verified 14500 14525 :=
  of_run (data := cuts14500) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14525 : List Cut := [
  (0x8,(leaf [14881001064])),
  nil,
  nil,
  nil,
  nil,
  (0x200000000000000000000000000,(leaf [104402549781])),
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
  (0x1100000000001000000101080004800,(branchAt 158 (leaf [78364927222,37618636438,31849093129,31050821]) (leaf [11335830591,6994531050,39201176233,9284622791]))),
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
private theorem band14525 : Verified 14525 14550 :=
  of_run (data := cuts14525) (by decide +kernel) (by decide +kernel)

theorem Region096 : Verified 14400 14550 :=
  (join (join band14400 (join band14425 band14450)) (join band14475 (join band14500 band14525)))

end LP09
