import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14850 : List Cut := [
  (0x4800801001001c09301000b0419,(branchAt 360 (branchAt 257 (branchAt 168 (leaf [127985978377,10209741515]) (leaf [114154191961,330007869712,18782225623])) (branchAt 294 (leaf [7957198887,26224942339]) (leaf [34221175852,18571421718,46691132]))) (branchAt 645 (branchAt 527 (leaf [13258359979,187260670849]) (leaf [69554196430,38144054859,292488678435])) (branchAt 1096 (leaf [20288682823,17391707703,6985265914]) (leaf [84257088307,25997981721,24444477378]))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x800000,(leaf [41777403279])),
  nil,
  nil,
  (0x4000,(leaf [59749120962])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000000000000010800100004000000,(branchAt 440 (leaf [30484039465,155400621874]) (leaf [27605959340,249612012797,206899412796]))),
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
private theorem band14850 : Verified 14850 14875 :=
  of_run (data := cuts14850) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14875 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x120080001100000250880910,(branchAt 333 (branchAt 131 (leaf [242311160826,37869872783,37643953]) (leaf [20647670698,13940622995,62539026600])) (branchAt 564 (leaf [27860444701,13258210994,39342693159]) (leaf [14805840276,34368672061,153900245620,252606690664])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x40000000000000000000000000,(leaf [10174938235])),
  nil,
  nil,
  (0x1000,(leaf [9756541618])),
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
private theorem band14875 : Verified 14875 14900 :=
  of_run (data := cuts14875) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14900 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1000000040000000000000000,(leaf [18234862330,100658608113])),
  nil,
  nil,
  nil,
  nil,
  (0x48021064000c90d113a8125560080,(branchAt 398 (branchAt 145 (branchAt 45 (leaf [12600584262,21676055799,244641882055,55621902211]) (branchAt 90 (leaf [118756661891,291456725830]) (leaf [92883074428,9448585614,7155220652]))) (branchAt 278 (leaf [33189332172,14843285456,43626861888,51657715562]) (branchAt 293 (leaf [12175992632,26441581634]) (leaf [15145321317,19678572189,14534865446])))) (branchAt 622 (branchAt 556 (branchAt 437 (leaf [25388037652,12374114616]) (leaf [9955275122,37760408630,8939203363])) (branchAt 597 (leaf [38615699975,10496352941]) (leaf [21185608994,10760680249,13389926840]))) (branchAt 1075 (leaf [13987793259,31047072778,12314070565,28058904500]) (leaf [324024438532,177996435954,20420865579,132025225699]))))),
  nil,
  nil,
  nil,
  nil,
  (0x1000000000010000000000008,(leaf [39071898634,58779783,234751530043])),
  (0x10000000000000000000000,(leaf [71309002675])),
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
private theorem band14900 : Verified 14900 14925 :=
  of_run (data := cuts14900) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14925 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x200000,(leaf [237296726130])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10000000100048024014810082000,(branchAt 366 (branchAt 80 (leaf [27243586227,7231020722,27039282456]) (leaf [146183890320,14592066889,36426102804,58075042237])) (branchAt 548 (leaf [17570841344,96829442,116513089556]) (leaf [19052185999,7098634835,10543561155])))),
  nil,
  nil,
  nil,
  nil,
  (0x8000000400000000000000000,(leaf [53507883665,33453897209])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band14925 : Verified 14925 14950 :=
  of_run (data := cuts14925) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14950 : List Cut := [
  (0x4000000400000100000000000004,(branchAt 183 (leaf [19556067164,192979976509]) (leaf [189007031135,20165821148,235563167400]))),
  nil,
  nil,
  nil,
  nil,
  (0x10000000000000,(leaf [69044637])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0xc84240030c24100346301c203400,(branchAt 356 (branchAt 176 (branchAt 153 (leaf [30220163296,11392638527,10143675824]) (leaf [28156392,64741064688,178248178615,297883346589])) (branchAt 296 (leaf [263167322481,22528343689,153589261766]) (leaf [22666732132,24610990980,50289650133,27970916770]))) (branchAt 798 (branchAt 394 (leaf [179616374201,8983177744,14815245796,36448688796]) (leaf [59004989,216651296638,89910023534])) (branchAt 1155 (leaf [58154078794,15120216975,228237364431]) (leaf [8750404285,168150791301,46046702,66861018109]))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2004000000800,(leaf [115541156243,57871013161,215619497719])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band14950 : Verified 14950 14975 :=
  of_run (data := cuts14950) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts14975 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2000000800,(leaf [12965539734,60362401427])),
  nil,
  nil,
  nil,
  nil,
  (0x1060880000111010008400d86540041,(branchAt 300 (branchAt 113 (branchAt 80 (leaf [60132885065,41969342259,51359056479]) (leaf [7316000929,17205934124,110889056151])) (branchAt 145 (leaf [13191946405,11134483599,21213391704]) (leaf [26441449614,7268865404,96210596880,19782542903]))) (branchAt 445 (branchAt 374 (leaf [106934352884,373022094245,316408546893]) (leaf [30483810230,65307073185,7646092791])) (branchAt 657 (leaf [15790052779,15145463425,92675108020]) (leaf [88076083717,15466086756,21770595810,14202009658]))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x20008200,(leaf [17580335001,78377816366,7473027152])),
  nil,
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band14975 : Verified 14975 15000 :=
  of_run (data := cuts14975) (by decide +kernel) (by decide +kernel)

theorem Region099 : Verified 14850 15000 :=
  (join (join band14850 (join band14875 band14900)) (join band14925 (join band14950 band14975)))

end LP09
