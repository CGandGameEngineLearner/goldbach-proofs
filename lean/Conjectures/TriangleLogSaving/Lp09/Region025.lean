import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3750 : List Cut := [
  (0x4808020000a0030440a06410e0080,(branchAt 314 (branchAt 60 (branchAt 43 (leaf [27275129655,247699789421]) (leaf [14233112459,12201125327,40496672014])) (branchAt 144 (leaf [21896434113,70610858405,10760287264]) (leaf [12204241628,18658932957,21883608986]))) (branchAt 542 (branchAt 388 (leaf [45551894402,86833819019,100353714170]) (leaf [27511542271,28709711021,46716069])) (branchAt 1109 (leaf [17753229073,12864559680,163501432811]) (leaf [16447982444,24327954784,14591609928]))))),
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
  (0x200000000000000000000000,(leaf [51510443202])),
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
private theorem band03750 : Verified 3750 3775 :=
  of_run (data := cuts3750) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3775 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x29000225c040e04dac30120508328020,(branchAt 440 (branchAt 185 (branchAt 98 (branchAt 78 (leaf [16268579689,19770028087]) (leaf [15135880982,37861099787,7797356115])) (branchAt 125 (leaf [129637083603,17904518169]) (leaf [208007033213,26784673086,250263823882]))) (branchAt 295 (leaf [26907595283,209242906169,30075187212,18542561312]) (branchAt 321 (leaf [8844481535,7155635167]) (leaf [113641608116,10524450966,264479030823])))) (branchAt 909 (branchAt 823 (branchAt 603 (leaf [81583260455,55454847988]) (leaf [19911038873,45186860382,132468618372])) (branchAt 867 (leaf [165564696120,35671153400]) (leaf [10496205398,10439180685,149360948738]))) (branchAt 1647 (branchAt 1102 (leaf [126004358698,167153200669]) (leaf [26728148844,32211128843,99041836818])) (branchAt 1822 (leaf [111669280814,14409717888]) (leaf [22666587854,305691517073,161075614075])))))),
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
  (0x180000,(leaf [9155749750,101089641886])),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03775 : Verified 3775 3800 :=
  of_run (data := cuts3775) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3800 : List Cut := [
  nil,
  (0x80000000000000100040000000,(leaf [70069958869,7737114958,285316657696])),
  nil,
  nil,
  nil,
  (0x4000000000000000,(leaf [79208257521])),
  nil,
  nil,
  nil,
  nil,
  (0x84000000003820000001050240,(branchAt 352 (branchAt 145 (leaf [9316763179,20618760441,229014333916]) (leaf [11040213818,8023926503,60031674137])) (branchAt 651 (leaf [14513382366,31452588152,157354314661]) (leaf [25261787041,15145847618,30760593])))),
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
private theorem band03800 : Verified 3800 3825 :=
  of_run (data := cuts3800) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3825 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x400000080031000c2025760830b148c0,(branchAt 315 (branchAt 133 (branchAt 29 (leaf [24799936057,10996638109,17857444377,24978857885]) (branchAt 48 (leaf [9505485577,17127276662]) (leaf [15145823447,67203896233,7152385851]))) (branchAt 275 (branchAt 147 (leaf [31651040459,7670960939,17740424963]) (leaf [48952632444,7098511466])) (branchAt 300 (leaf [172287381150,144390502245]) (leaf [24809149664,93851815474,143529164021])))) (branchAt 670 (branchAt 422 (leaf [17061270001,17800283436,87834192785,8133952296]) (leaf [47669145185,9977380733,51893562563,75193965714])) (branchAt 847 (leaf [28051086,93974458069,7737084405,41069793839]) (branchAt 1420 (leaf [13153918654,42044780386]) (leaf [76081686424,10880176211,15608010050])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x9012020000000400086801084008100,(branchAt 366 (branchAt 177 (leaf [41214503340,153450574790,27291396891,11005918271]) (leaf [41682672750,7523133268,346909758546,10024528155])) (branchAt 661 (leaf [36879327763,38125286794,43563770942,9628121815]) (branchAt 1125 (leaf [263786909570,22018617190]) (leaf [10880089126,129523941641,39861531837]))))),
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
private theorem band03825 : Verified 3825 3850 :=
  of_run (data := cuts3825) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3850 : List Cut := [
  (0x1040000000000000,(leaf [29008547328,163941562668])),
  nil,
  nil,
  nil,
  nil,
  (0x100280001000010444011400000,(branchAt 409 (branchAt 179 (leaf [119901301779,306962183614,82747290255]) (leaf [13006077902,9448653449,38124723613])) (branchAt 814 (leaf [9511449483,22100928785,14248582571]) (leaf [245148743758,47593714022,9747697030])))),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x40000410001500043000041012190040,(branchAt 147 (branchAt 80 (leaf [118268697425,156212699080,96616216,252645171456]) (leaf [15431912419,80755947914,181947426870,31556430809])) (branchAt 387 (leaf [262053955961,9785010261,63916748246,7821876589]) (branchAt 654 (leaf [31364580,250398417808]) (leaf [7925748925,8482937576,223584760681]))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x100000000000000000000000000000,(leaf [250351486017])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band03850 : Verified 3850 3875 :=
  of_run (data := cuts3850) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts3875 : List Cut := [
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
  (0x1869e4214c7955411f1fbcec2bc7fd5,(branchAt 340 (branchAt 119 (branchAt 66 (branchAt 35 (branchAt 9 (leaf [34287283408,141560064800,12081283974,7151895014]) (leaf [74272937927,146869902178,7098454400,8948632747])) (branchAt 39 (leaf [45026535600,62816179454,278660033503]) (leaf [11119181681,18952145629,80818888132]))) (branchAt 80 (branchAt 74 (branchAt 72 (leaf [8133409335,29565582524]) (leaf [7444455309,25714761605,47357391749])) (leaf [19317089476])) (branchAt 102 (leaf [7926264032,59189568,93485421,7992130783]) (leaf [13428111842,28116069,7759257133])))) (branchAt 181 (branchAt 166 (branchAt 157 (leaf [105962761088,207257910164,26158998678,77751816438]) (leaf [30386714299,96862345028])) (branchAt 171 (leaf [54441570303,58037809167,9203503367,28169018421]) (leaf [49662469,9285279475,14176849636]))) (branchAt 294 (branchAt 262 (leaf [45912751,18071200290,157083643656]) (leaf [65011789040,284448404220,351225635189,22789380950])) (branchAt 302 (leaf [13937231572,59000169547,8020342235,192992255482]) (leaf [14402920727,90812633070,49147502265]))))) (branchAt 805 (branchAt 553 (branchAt 395 (branchAt 387 (leaf [67710798701,55885509537,49282557056]) (leaf [65953555,26256115433,174199425830])) (branchAt 449 (leaf [54322617291,32418658868,48018070909]) (leaf [17712508535,34268704409,10210141578,49242063676]))) (branchAt 628 (branchAt 594 (leaf [8231228432,148929850551,11776772934]) (leaf [18429911456,27291175250,17117826273,225909415361])) (branchAt 642 (leaf [13317490657,21075118737,37869931873]) (leaf [224871258381,38399066050,66703714954,280956582289])))) (branchAt 1565 (branchAt 1166 (branchAt 922 (leaf [8020159879,100806535200,25875220829]) (leaf [310459219,31136999,65376624,132345905743])) (branchAt 1282 (leaf [103562177541,11408082443,30999974745]) (leaf [14601576850,47584188103,13279784640,11078110018]))) (branchAt 1886 (branchAt 1838 (leaf [287231902600,21317245464,13427619602,86056823846]) (leaf [146183638414,14201784576,15875371768,120910913308])) (branchAt 2333 (leaf [18885751609,10870107592,9108838840]) (leaf [36957973651,49185071955,152739812]))))))),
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
private theorem band03875 : Verified 3875 3900 :=
  of_run (data := cuts3875) (by decide +kernel) (by decide +kernel)

theorem Region025 : Verified 3750 3900 :=
  (join (join band03750 (join band03775 band03800)) (join band03825 (join band03850 band03875)))

end LP09
