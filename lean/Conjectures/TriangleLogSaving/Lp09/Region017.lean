import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts2550 : List Cut := [
  (0x28400020000802e1400822000753089,(branchAt 528 (branchAt 121 (branchAt 21 (leaf [9936504202,93379527421,132751594273]) (leaf [53979552392,223773035256,45772620703])) (branchAt 388 (leaf [7230590040,8491939294,9190866958]) (leaf [21883817080,16969685980,91822819137,65555716]))) (branchAt 831 (branchAt 780 (branchAt 635 (leaf [96147632616,8095617359]) (leaf [14695420131,25101663277,43912843726])) (leaf [34435359381,8388263575,74250642904])) (branchAt 1190 (leaf [307622364088,7000969520,322329020262]) (leaf [19470560671,184345067469,58416242]))))),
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
  (0x30000000000000000000000000000000,(leaf [132405438388,157140856454])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x800000000000000000000000000080,(leaf [54322229161,10665946831])),
  nil,
  nil,
  (0x80400080000002010080000000000,(branchAt 360 (leaf [165746980307,186184993505,69139489]) (leaf [11200542042,132481122675,11011954830])))]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band02550 : Verified 2550 2575 :=
  of_run (data := cuts2550) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts2575 : List Cut := [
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
  (0x2b285de112413c19d36eaec67fcf3b7f,(branchAt 408 (branchAt 161 (branchAt 86 (branchAt 19 (branchAt 11 (leaf [10543518664,225679588083,36737787825]) (leaf [74833846,19505191083,13081891633])) (branchAt 51 (leaf [49122673045,167725660175,97488081729]) (leaf [91340995630,251550292814,14658131859,84820200882]))) (branchAt 108 (branchAt 102 (leaf [8227783846,20726288285,24327577591]) (leaf [40232601397,23846237274,191970215594])) (branchAt 128 (leaf [10929853563,188632107259,9495501117,122656786745]) (leaf [24016799839,65096786010,8020603623])))) (branchAt 311 (branchAt 262 (branchAt 172 (leaf [131254310498,14223686359,10666303400]) (leaf [7067176210,20524917887,67958867349])) (branchAt 267 (leaf [45404476781,66172328104,8193087032]) (leaf [10181826001,258222158336,238064647124,35671417266]))) (branchAt 377 (branchAt 350 (leaf [16762576547,10002148491,121049211050]) (leaf [94194249128,314851658084,17554865025])) (branchAt 383 (leaf [18070811759,68154182587,68257708156]) (leaf [15686321616,13279748818,104911767961,7854012488]))))) (branchAt 894 (branchAt 584 (branchAt 441 (branchAt 431 (leaf [14317908165,123229821535,31453173128]) (leaf [15252244481,12836286146,86509185443])) (branchAt 536 (leaf [16495287981,20373915832,57489857974]) (leaf [35614412185,26161766094,29744825211,260229198050]))) (branchAt 792 (branchAt 611 (leaf [36209080318,9143213138,9756817027]) (leaf [49047275684,123779903254,26114272065])) (branchAt 866 (leaf [14371279854,20593868347,52868989235]) (leaf [79660985043,30009205639,10929961110,224540615381])))) (branchAt 1156 (branchAt 1025 (branchAt 912 (leaf [14220323951,88777868767,33123057890,50440273765]) (leaf [356179897318,281623028790])) (branchAt 1078 (leaf [378036319228,261644515916,256995621071]) (leaf [24444456590,62664738010,153261840121,7775390507]))) (branchAt 1474 (branchAt 1298 (leaf [34963790365,9967822039,287342154904,117211926312]) (leaf [293240469175,12115801198,42913116491,72145794803])) (branchAt 1811 (leaf [10464904834,36737959428,7315452973]) (leaf [12767487791,81743396135,35577182603]))))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band02575 : Verified 2575 2600 :=
  of_run (data := cuts2575) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts2600 : List Cut := [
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
  (0x11000004002,(leaf [24000679071,36181309308,10958849559,16259261268])),
  nil,
  nil,
  nil,
  (0x4000000000,(leaf [15079712790])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band02600 : Verified 2600 2625 :=
  of_run (data := cuts2600) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts2625 : List Cut := [
  (0x10188000000000010606a218089a1280,(branchAt 304 (branchAt 111 (branchAt 45 (leaf [27341156870,58625662816]) (leaf [11077874783,8618047709,69232897682])) (branchAt 147 (leaf [11247829328,35973595894,87754920305]) (leaf [11011906454,119523563317,7661733247]))) (branchAt 408 (branchAt 318 (leaf [36737710681,57521233154]) (leaf [136762819097,9977094233,16733725834])) (branchAt 925 (leaf [12109894885,10732046591,20505529302]) (leaf [26614970002,50629009239,57830128724]))))),
  nil,
  nil,
  nil,
  nil,
  (0x4000000000060000000000000,(leaf [9694184380,7067187445,76345545920])),
  nil,
  nil,
  nil,
  nil,
  (0x40000000000000,(leaf [7570593015])),
  nil,
  nil,
  nil,
  (0x100000000,(leaf [8372573136])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x40100000,(leaf [27508511594,14409149477])),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band02625 : Verified 2625 2650 :=
  of_run (data := cuts2625) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts2650 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10480000004000100000081020100,(branchAt 285 (leaf [7862843321,19251027898,7312416678,31342772313]) (branchAt 614 (leaf [33576043254,31641388949]) (leaf [43768753254,108715345331,98545201952])))),
  nil,
  nil,
  nil,
  nil,
  (0x20000000000000000020000000000,(leaf [13852763750,93502632517])),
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
private theorem band02650 : Verified 2650 2675 :=
  of_run (data := cuts2650) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts2675 : List Cut := [
  nil,
  (0x402040000000000,(leaf [139153002017,9250215162,147108491065])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0xc0000000004000000000040200002,(branchAt 919 (leaf [146794170591,63212234689,125588761199]) (leaf [86314338395,14440888640,34900959712]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x44482108c30029106280d802406000,(branchAt 340 (branchAt 96 (branchAt 60 (leaf [30140869047,8699645432,54803740060]) (leaf [9889155161,12090964159,79309198864,16205930763])) (branchAt 140 (leaf [7438738676,13411864127,62227836690]) (leaf [53888630219,18366389525,307890264546,291610565066]))) (branchAt 853 (branchAt 609 (leaf [9511439640,225764386329,78836702801]) (leaf [9992551484,14657555611,34645925443,84115239835])) (branchAt 1419 (leaf [8306377005,9090032932,24837308562,254463143758]) (leaf [12194700166,15440987683,75213209175,138218976761]))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band02675 : Verified 2675 2700 :=
  of_run (data := cuts2675) (by decide +kernel) (by decide +kernel)

theorem Region017 : Verified 2550 2700 :=
  (join (join band02550 (join band02575 band02600)) (join band02625 (join band02650 band02675)))

end LP09
