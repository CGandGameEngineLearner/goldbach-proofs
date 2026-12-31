import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts10200 : List Cut := [
  nil,
  (0x8000000000000,(leaf [43437788252])),
  nil,
  nil,
  nil,
  nil,
  (0x5000004000000000400200000000000,(branchAt 680 (leaf [23204818254,267391862213]) (leaf [28829687225,8492360963,14299319093]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x400040000000080,(leaf [65294971227,19470804855,33170759808])),
  nil,
  nil,
  nil,
  nil,
  (0x800000000004000420000080000000,(branchAt 539 (leaf [16205551825,26630604235,51412787736]) (leaf [19250421792,23752288521,42186178677]))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band10200 : Verified 10200 10225 :=
  of_run (data := cuts10200) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts10225 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10000004020000000200000000000008,(branchAt 384 (leaf [120133952319,180343643202]) (leaf [104487020659,59208036299,36492318542]))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10000000000000000000000300000,(leaf [9042676550,27479614254,319998001328])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1000000000000000000000000,(leaf [10099681355])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band10225 : Verified 10225 10250 :=
  of_run (data := cuts10225) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts10250 : List Cut := [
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
  (0x2000000000000000000100008000000,(leaf [28716266266,272519272679,20009071043])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1040020080000000008010000000000,(branchAt 1107 (leaf [17448215351,35143034445,297166572602]) (leaf [10439709321,34246281778,9615588690]))),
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
private theorem band10250 : Verified 10250 10275 :=
  of_run (data := cuts10250) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts10275 : List Cut := [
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
  (0x1000000000009000,(leaf [38445928205,7359967868,64854347375])),
  nil,
  nil,
  nil,
  nil,
  (0x414008030001008481801d841818440,(branchAt 346 (branchAt 163 (branchAt 133 (leaf [16843902088,333332693296,10023959912]) (leaf [49923734,22789409928,128508092820])) (branchAt 294 (leaf [8193317409,7897958475,35766088943]) (leaf [9483395955,17061381467,88227081508,19253881002]))) (branchAt 786 (branchAt 396 (leaf [322919997595,69393891969,17259447781]) (leaf [219359359,52519806996,266810166297,117803207073])) (branchAt 1159 (leaf [10143400206,9841853616,27600039,23751932856]) (leaf [229652476455,354496829308,58956031080]))))),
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
private theorem band10275 : Verified 10275 10300 :=
  of_run (data := cuts10275) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts10300 : List Cut := [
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
  (0x2000000000000000000000000000,(leaf [42563757488])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x200dc0a14000c50834820a0400100910,(branchAt 587 (branchAt 265 (branchAt 115 (leaf [36665306161,29379806815,49000083216]) (leaf [40050030382,15333880505,9992840121,67175490109])) (branchAt 328 (leaf [64005290526,13733093987,45830611,16441537070]) (leaf [140304540591,218944812736,13006633247,171934785888]))) (branchAt 1117 (branchAt 829 (leaf [8410525987,9511278127,12147271340,8552312760]) (leaf [31531569553,34104505699,55291222805,208815413488])) (branchAt 1838 (leaf [47495904829,7315722839,9133817594,21421192470]) (leaf [225943850911,192677595535,59192308418,8303746708]))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band10300 : Verified 10300 10325 :=
  of_run (data := cuts10300) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts10325 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10000000000000000,(leaf [10983353492])),
  nil,
  nil,
  nil,
  nil,
  (0x200000,(leaf [7208436587])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x406002000080004080c325207ce01040,(branchAt 371 (branchAt 155 (branchAt 45 (leaf [115830524319,101791397668,60245749368]) (leaf [12846043860,7268759186,317173457148])) (branchAt 302 (leaf [27741745,52422659083,13852314132]) (leaf [9561830781,16252851537,151720500515,9926813110]))) (branchAt 613 (branchAt 538 (leaf [261563310225,23544254060,91841799832,11345679956]) (leaf [109724714480,147099608845,7294023112,7598839226])) (branchAt 1042 (leaf [93323331977,18278647766,23119663654]) (leaf [30292431880,15309295975,58984013029]))))),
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
private theorem band10325 : Verified 10325 10350 :=
  of_run (data := cuts10325) (by decide +kernel) (by decide +kernel)

theorem Region068 : Verified 10200 10350 :=
  (join (join band10200 (join band10225 band10250)) (join band10275 (join band10300 band10325)))

end LP09
