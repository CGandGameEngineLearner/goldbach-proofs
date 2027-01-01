import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4200 : List Cut := [
  (0x240e76d026e2868de667ff7253a69a14,(branchAt 595 (branchAt 185 (branchAt 81 (branchAt 48 (branchAt 37 (leaf [116032473941,9694207429,86738847074]) (leaf [15636434833,22132310346,110791118836])) (branchAt 54 (leaf [49373933835,8778329985,98654950059]) (leaf [9967410800,18272116539,17857107148]))) (branchAt 113 (branchAt 93 (leaf [235211542691,129386055916,13591277155]) (leaf [61670769224,9483328823,128876038968])) (branchAt 170 (branchAt 165 (leaf [21584983533,12455519102]) (leaf [54813120085,188141854545,261714139261,304140043487])) (leaf [37089856895])))) (branchAt 360 (branchAt 302 (branchAt 294 (leaf [23934914660,97403155297,108573907933]) (leaf [11078054048,9945287496,13748759412])) (branchAt 320 (leaf [24158069715,106151122636,74706940019]) (leaf [35737465490,7925802113,97419972,18696906948]))) (branchAt 438 (branchAt 398 (leaf [112427466254,8237485014,17092715874]) (leaf [8558391790,13814516590,298990906705])) (branchAt 569 (leaf [8162077246,24179716828,8274922953]) (leaf [20037244491,18004756169,69554025682,25507877476]))))) (branchAt 1063 (branchAt 803 (branchAt 663 (branchAt 639 (leaf [8127291994,23689220671,14789678006,133317716938]) (leaf [23359001514,32626196210,20103413398,29037066923])) (branchAt 799 (leaf [84814002146,7992357585,53252804324]) (leaf [8222023021,9543254969,38335880127]))) (branchAt 891 (branchAt 849 (leaf [68619340513,7812458553,20716770552]) (leaf [8561416059,106186275839,42173514346])) (branchAt 917 (leaf [76704216485,9674692623,59711136]) (leaf [23497026778,177040263018,29886018379])))) (branchAt 1439 (branchAt 1291 (branchAt 1160 (leaf [8624713305,22896652859,45410560933]) (leaf [92813449915,6934824870,57342507789])) (branchAt 1380 (leaf [30980777484,8699569481,13006102582,19980788674]) (leaf [24547959949,74401518375,233742346488]))) (branchAt 1597 (branchAt 1568 (leaf [7721813993,12097470229,97271108194]) (leaf [24186136797,33956764237,149569082575])) (branchAt 1914 (leaf [20405072378,9646972235,21896464746]) (leaf [50411954947,17221710913,8388203942,303681722]))))))),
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
  (0x10440000008004000004241410040000,(branchAt 595 (branchAt 124 (leaf [30219748560,15504413683,15287359407]) (leaf [50033284,13572792973,35872780257])) (branchAt 836 (leaf [51412485305,11071581253,175722606211]) (leaf [10109243287,48820131147,10392627727])))),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band04200 : Verified 4200 4225 :=
  of_run (data := cuts4200) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4225 : List Cut := [
  (0x800000000000000000000000,(leaf [29943298505])),
  nil,
  nil,
  nil,
  nil,
  (0x500108000004000824000040100000,(branchAt 567 (branchAt 328 (leaf [61595309241,57404863331,188101081857]) (leaf [35731046105,12304928581,8938773477])) (branchAt 1196 (leaf [14601277350,12484433633,20826346629,28888920951]) (leaf [35061245231,27958574])))),
  nil,
  nil,
  nil,
  nil,
  (0x8000000000000100101040200c,(branchAt 302 (branchAt 149 (leaf [24242601245,26199214159]) (leaf [8684005022,19911102864,29999237718])) (branchAt 384 (leaf [339067232713,7066894507]) (leaf [9200243297,267668499061,33972920276])))),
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
private theorem band04225 : Verified 4225 4250 :=
  of_run (data := cuts4225) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4250 : List Cut := [
  nil,
  (0x40000004100006008a00041c200800,(branchAt 408 (branchAt 65 (leaf [34598374788,97733609719,9693908553]) (leaf [354034605463,11855401434,27810536200,103194420472])) (branchAt 852 (leaf [103914528396,7268300455,9190371752,11531114934]) (leaf [23642204898,25941615046,52764954062,39147107303])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x8000000000000002000103000000100,(branchAt 389 (leaf [82964509488,69758393814,273328293269]) (leaf [15742983798,16061114160,46170493]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x400000000,(leaf [42230525964])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band04250 : Verified 4250 4275 :=
  of_run (data := cuts4250) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4275 : List Cut := [
  (0x400000020010080000280000000000,(branchAt 343 (leaf [16771927236,351656611219,6957165524]) (leaf [7152336966,12305170027,13050673140]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x40000000000000400000000000000,(leaf [12373801787,31424314947])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x80000,(leaf [172303201962])),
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
private theorem band04275 : Verified 4275 4300 :=
  of_run (data := cuts4275) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4300 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x8020000860004c51140008b0085261,(branchAt 363 (branchAt 119 (branchAt 31 (leaf [13044454855,9907628464,18892388149]) (leaf [23016056919,12723468020,46521087,144652224045])) (branchAt 316 (leaf [21468762052,24290120119,75845516240]) (leaf [278574953206,9643872345,20546630958,6878496771]))) (branchAt 894 (branchAt 520 (leaf [12383478822,9495441970,181384616571]) (leaf [89202166177,61510568909,17061048818,54139846126])) (branchAt 1178 (leaf [11335656027,28229849,12757528090]) (leaf [36382143599,163954237468,165951368140,216383930979]))))),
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
private theorem band04300 : Verified 4300 4325 :=
  of_run (data := cuts4300) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4325 : List Cut := [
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
  (0x40460023703065ad17253eecaac0ee5c,(branchAt 326 (branchAt 92 (branchAt 45 (branchAt 14 (branchAt 9 (leaf [40657052266,41550661731]) (leaf [21754717270,273425688091,44995475841])) (branchAt 29 (leaf [12666750863,61277248643]) (leaf [9250470076,94533985198,124418572641]))) (branchAt 66 (branchAt 56 (leaf [23525789939,8482585656,8684512615]) (leaf [28464499606,31002247,7721479517,106044078325])) (leaf [9615071610,78056925683,13946928398]))) (branchAt 175 (branchAt 133 (branchAt 130 (leaf [7303431443,8520569102]) (leaf [37061521350,58493396763,10732315230])) (branchAt 171 (leaf [7532727098,178965388566,16183516901]) (leaf [33331202439,63070911244,129734613681]))) (branchAt 297 (branchAt 285 (leaf [11040463755,6985103853]) (leaf [6878790349,26473285136,15950440227])) (branchAt 302 (leaf [12956384318,69034925839]) (leaf [11729309715,143717679823,18942698444]))))) (branchAt 602 (branchAt 539 (branchAt 404 (branchAt 339 (leaf [10946298723,20008674547,51595277216]) (leaf [33645757518,227906787018])) (branchAt 447 (leaf [15432048385,54322202530,172038421881]) (leaf [47800936196,22811402795,121986831159]))) (branchAt 575 (branchAt 545 (leaf [12069153748,17479266368]) (leaf [47405230356,9615484396,104396003283])) (leaf [278008809779,65406536,14503689156,26120569991]))) (branchAt 833 (branchAt 799 (branchAt 679 (leaf [12201133606,52453558655]) (leaf [255548559676,18042614802,28464467943])) (branchAt 815 (leaf [28379817310,12383866836]) (leaf [21688238329,28265979210,17306873289]))) (branchAt 1129 (branchAt 858 (leaf [281390272619,51453271603]) (leaf [236195630227,28785247248,21411810527])) (branchAt 1354 (leaf [190019818692,69289390890,46536764415]) (leaf [51812104989,37785537279,133657821558]))))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x200000000400,(leaf [46443474,223597241512])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band04325 : Verified 4325 4350 :=
  of_run (data := cuts4325) (by decide +kernel) (by decide +kernel)

theorem Region028 : Verified 4200 4350 :=
  (join (join band04200 (join band04225 band04250)) (join band04275 (join band04300 band04325)))

end LP09
