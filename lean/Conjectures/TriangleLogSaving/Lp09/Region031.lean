import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4650 : List Cut := [
  (0x802002c400000400430044364162304,(branchAt 550 (branchAt 284 (branchAt 144 (leaf [64803768167,8571199575,323571155470]) (leaf [72145806198,23865611384,25463499537])) (branchAt 377 (leaf [145284163236,160962669802,114876363]) (leaf [15167483818,11861286435,163369098128,52425775428]))) (branchAt 1054 (branchAt 664 (leaf [242996660555,18782047162,14393453634]) (leaf [12741781822,303945430536,29943015672,133726641679])) (branchAt 1169 (leaf [25564472111,22865210324,10410857823]) (leaf [47505245937,33249239320,26205915652,26190208437]))))),
  nil,
  nil,
  nil,
  nil,
  (0x8020000000000000,(leaf [14806057825,18593128710])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x2000001,(leaf [91382262744,296584237580])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x108000000000000400800d0000,(branchAt 143 (leaf [27559599,13742846491,8133718689]) (leaf [8992710894,33126100984,8133400073,47062071683]))),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band04650 : Verified 4650 4675 :=
  of_run (data := cuts4650) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4675 : List Cut := [
  nil,
  (0x4010000000000,(leaf [13012673216,11691821225])),
  nil,
  nil,
  nil,
  (0x40104000800100,(branchAt 679 (leaf [49659128,28407580686]) (leaf [30021336904,34623824168,15607653723]))),
  nil,
  nil,
  nil,
  nil,
  (0x200000000000000000000000,(leaf [10099705286])),
  nil,
  nil,
  nil,
  nil,
  (0x100000000000000000000000000000,(leaf [52875504185])),
  nil,
  nil,
  nil,
  nil,
  (0x2200145400408060224a2101,(branchAt 322 (branchAt 37 (branchAt 13 (leaf [14299097791,12069254994]) (leaf [12314266636,7152523883,31085095156])) (branchAt 149 (leaf [42749166506,63586760952]) (leaf [64806924471,20420553596,58277915]))) (branchAt 660 (branchAt 419 (leaf [14327534471,98277267879]) (leaf [10747862403,7869459450,55951902834])) (branchAt 1090 (leaf [204628235240,94304616125]) (leaf [32003610825,48225974472,114349090288]))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band04675 : Verified 4675 4700 :=
  of_run (data := cuts4675) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4700 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  (0x80000000000000000,(leaf [10540131212])),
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
  (0x400000000100000000000000,(leaf [18367072586,71536091225])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band04700 : Verified 4700 4725 :=
  of_run (data := cuts4700) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4725 : List Cut := [
  (0x21080001110082844000090080002022,(branchAt 325 (branchAt 92 (leaf [11656764055,169462504978,285407445919,21499636602]) (branchAt 125 (leaf [8552029944,18769251268]) (leaf [174457566330,36473615786,23142179941]))) (branchAt 570 (leaf [18986053671,160281173,18470447210,238300533803]) (branchAt 894 (leaf [57688312179,27445087766]) (leaf [33264852560,13648425029,30843924]))))),
  nil,
  nil,
  nil,
  nil,
  (0x10000000,(leaf [10034023384])),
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
  (0x2000,(leaf [8967485946])),
  nil,
  nil,
  nil,
  nil,
  (0x2000000000000000,(leaf [16891649006])),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band04725 : Verified 4725 4750 :=
  of_run (data := cuts4725) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4750 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x800200000080002000170000008,(branchAt 303 (branchAt 107 (leaf [9643911583,66625427750]) (leaf [25689958581,26114923287,9407373686])) (branchAt 665 (leaf [80526082096,18092972385]) (leaf [375683426441,16752628766,19646712355])))),
  nil,
  nil,
  nil,
  nil,
  (0x40000082800000000,(leaf [21185128985,80922924101,28624967723,230203435629])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x10000000000000,(leaf [8350969107])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band04750 : Verified 4750 4775 :=
  of_run (data := cuts4750) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts4775 : List Cut := [
  nil,
  (0x1c4000840002820b4d3427972983d00,(branchAt 444 (branchAt 264 (branchAt 147 (branchAt 118 (leaf [18712570788,15526353264]) (leaf [28801381973,84194897,10297757597])) (branchAt 176 (leaf [42636009530,144400387923]) (leaf [40248201319,59712767,74319701201]))) (branchAt 314 (branchAt 291 (leaf [251247899984,23481497308]) (leaf [12478160891,91756512413,198381277663])) (branchAt 394 (leaf [7105293709,25526605097]) (leaf [342958601468,23421828693,308972372234])))) (branchAt 790 (branchAt 622 (branchAt 531 (leaf [19735178908,9417305376]) (leaf [13874520016,157394999870,88645200712])) (branchAt 671 (leaf [45916380,13194767024]) (leaf [11313652789,21915339816,9448880175]))) (branchAt 1115 (branchAt 919 (leaf [158345625425,254132786824]) (leaf [135158117058,28800912006,10568105405])) (branchAt 1562 (leaf [35983003534,52142374768]) (leaf [247149246410,35576664053,118794050604])))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x8002008000008000400204450a88104,(branchAt 329 (branchAt 165 (leaf [17753058980,103301694075,36615022211,38804469417]) (branchAt 273 (leaf [26403739622,13682501561]) (leaf [144029164229,13072410090,15790159326]))) (branchAt 1393 (branchAt 389 (leaf [14909660514,122748502580]) (leaf [24799543156,10930401863,20065210185])) (branchAt 1569 (leaf [60717858653,115689320498]) (leaf [20704211640,19536612897,25101375762]))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x1000000000000000000000000000000,(leaf [37678839])),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band04775 : Verified 4775 4800 :=
  of_run (data := cuts4775) (by decide +kernel) (by decide +kernel)

theorem Region031 : Verified 4650 4800 :=
  (join (join band04650 (join band04675 band04700)) (join band04725 (join band04750 band04775)))

end LP09
