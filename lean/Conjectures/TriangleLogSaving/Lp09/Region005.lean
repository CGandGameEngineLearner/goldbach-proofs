import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts750 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x8000000000000000000000000,(leaf [15834658744])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2000004000014000000000000000002,(branchAt 121 (leaf [227541709257,374714405144]) (leaf [46621353265,25765386592,30248414739]))),
  nil,
  nil,
  nil,
  nil,
  (0x4800000000000c000000108,(branchAt 293 (leaf [8684510260,110527026940,8504738971]) (leaf [41355759839,81209200375,91652515263]))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band00750 : Verified 750 775 :=
  of_run (data := cuts750) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts775 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x100006004001246808001ed5010,(branchAt 266 (branchAt 57 (branchAt 47 (leaf [24547778242,22100969216,99998683007]) (leaf [13918685738,15834670800,20967990900])) (branchAt 148 (leaf [110162191203,9851053783,28521431030]) (leaf [6906724913,52812331129,56502300567]))) (branchAt 594 (branchAt 435 (leaf [11776108863,20036838111,8174436437]) (leaf [13946724084,14078857400,17696619236])) (branchAt 1101 (leaf [90812841004,37637410374,50553971793]) (leaf [32878242034,11345428072,46621454486,11986865697]))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x28000000000,(leaf [40299027872,8741134357])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10000000000002000,(leaf [92794330686,21826967703])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band00775 : Verified 775 800 :=
  of_run (data := cuts775) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts800 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x500000000000000000000,(leaf [45927172,8133852637])),
  nil,
  nil,
  nil,
  nil,
  (0x400800304102082304048480bb0021,(branchAt 311 (branchAt 132 (branchAt 57 (leaf [34321888656,102232113349,192520147517,28895373378]) (branchAt 86 (leaf [33453964927,52680477638]) (leaf [41440405995,89491303059,35142974254]))) (branchAt 275 (leaf [51214289415,41966138293,7114406820,159424544148]) (branchAt 288 (leaf [65766564730,12021692329]) (leaf [10505745360,82294451496,15950639515])))) (branchAt 652 (branchAt 431 (leaf [68504588,159113169048,9873503757,8193743990]) (branchAt 565 (leaf [293470156990,26564164278]) (leaf [84895631,22481583316,337164162581]))) (branchAt 1032 (leaf [11657025576,121332899154,150119524179,367567497626]) (branchAt 1651 (leaf [35142935807,31285962658]) (leaf [22496707793,75792338144,55895086755])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x80000020000402,(leaf [30708375,24755964909,14909632384,24510492284])),
  nil,
  nil,
  (0x80000000000,(leaf [114814752314])),
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band00800 : Verified 800 825 :=
  of_run (data := cuts800) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts825 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x80000000000000000,(leaf [33387613940])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1013098a096124154a5a41fb35efda,(branchAt 350 (branchAt 140 (branchAt 83 (branchAt 25 (leaf [13427756039,152805798874,38099701281,7551786041]) (branchAt 30 (leaf [87802526372,90388197596]) (leaf [11247921005,64870182837,7844258616]))) (branchAt 104 (leaf [56860716887,185278732989,26190408660,12723161023]) (branchAt 108 (leaf [13437704696,7473233490]) (leaf [73357086809,211224819614,254777314779])))) (branchAt 181 (branchAt 148 (leaf [8410823945,80431679754,56917660414,329142511070]) (branchAt 159 (leaf [105726351360,21704685530]) (leaf [41380679481,14890727117,33189336796]))) (branchAt 303 (leaf [131915110247,233430961221,366991788668,39269800559]) (branchAt 320 (leaf [138347938065,79953851826]) (leaf [11855025771,20065203035,11354878509]))))) (branchAt 897 (branchAt 524 (branchAt 413 (leaf [36266169139,7010846222,8749934409,7926219014]) (branchAt 441 (leaf [209617520642,51903060107]) (leaf [8983010917,140282292087,7268889048]))) (branchAt 580 (leaf [181287469757,50666792038,42629665795,24582581981]) (branchAt 789 (leaf [30493664157,366070045885]) (leaf [37779152733,7797336321,18809981848])))) (branchAt 1347 (branchAt 917 (leaf [8901283388,18769320363,8916654126,30802025994]) (branchAt 1024 (leaf [10804091182,43526055996]) (leaf [56983343580,79425618206,280758525355]))) (branchAt 1412 (leaf [12062360182,33136135014,13890587389,38864473500]) (branchAt 1628 (leaf [14402889888,36240585717]) (leaf [70372155252,146038856894,12729188601]))))))),
  nil,
  nil,
  nil,
  nil,
  (0x40200,(leaf [24264950319,18168447179])),
  nil,
  nil,
  nil,
  (0x20000000,(leaf [12031154103]))]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band00825 : Verified 825 850 :=
  of_run (data := cuts825) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts850 : List Cut := [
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
  (0x4100000000000,(leaf [31377745251,302903884826])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4310904000434040a0243b4a721047ee,(branchAt 536 (branchAt 136 (branchAt 80 (branchAt 44 (leaf [27587181260,28644176367,107752752963]) (leaf [12502844667,8939315342,23387229650])) (branchAt 108 (leaf [28294608351,12374106375,40012640676,74819836632]) (leaf [10665890569,46621798497,68487330731]))) (branchAt 387 (branchAt 257 (leaf [121767090065,15441429470,25557837486]) (leaf [11870748307,47505350560,128363271505,28577838133])) (branchAt 416 (leaf [60821468534,10804547165,11313640901]) (leaf [281595163853,182110971083,208720840094,79053845208])))) (branchAt 909 (branchAt 619 (branchAt 553 (leaf [120759846272,27341654576,54426181662]) (leaf [61595558785,314609011252,15135730746,19782517448])) (branchAt 812 (leaf [18989495639,14201417579,136331604390]) (leaf [21024511235,316855700235,91586680047]))) (branchAt 1340 (branchAt 1142 (leaf [12484208320,56244731721,17158974243]) (leaf [10596432361,232486796480,135576761558,100932408089])) (branchAt 1605 (leaf [183816108239,19131085457,8870002386]) (leaf [29480216659,45288027125,88239647270,12399527752])))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band00850 : Verified 850 875 :=
  of_run (data := cuts850) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts875 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1004000020480000,(branchAt 527 (leaf [24510346154,29159715932]) (leaf [27498738958,10930472214,57376833464]))),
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
  (0x30402800c0000000882068008008020,(branchAt 368 (branchAt 142 (leaf [65747983560,13308718613,51594972962,16865825856]) (branchAt 269 (leaf [8561664203,267297450572]) (leaf [28908124681,57738922357,14937633406]))) (branchAt 622 (leaf [10863927693,17306589386,19666191272,9284812226]) (branchAt 1075 (leaf [112008679,13525505978]) (leaf [45693579,118447681007,103556151075]))))),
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
private theorem band00875 : Verified 875 900 :=
  of_run (data := cuts875) (by decide +kernel) (by decide +kernel)

theorem Region005 : Verified 750 900 :=
  (join (join band00750 (join band00775 band00800)) (join band00825 (join band00850 band00875)))

end LP09
