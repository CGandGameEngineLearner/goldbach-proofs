import Conjectures.TriangleLogSaving.Lp09.Scan

namespace LP09

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1950 : List Cut := [
  (0x4000002080003000000040,(branchAt 309 (leaf [8699799037,9200320287,9841753303]) (leaf [33378488720,76336343949,9108512115]))),
  nil,
  nil,
  nil,
  nil,
  (0x80000000000000000000000000000,(leaf [19392024114])),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x800400000000000200000000000,(leaf [112228948546,58292220706,9936495655])),
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x40000000000000004002002000000,(leaf [59538068104,45819675375,8303837268,10958587598])),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band01950 : Verified 1950 1975 :=
  of_run (data := cuts1950) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts1975 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x400000000000100400,(leaf [11855137585,19744449511,162368992466])),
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
  (0xc4e090210c634c0100084a00389,(branchAt 446 (branchAt 261 (branchAt 66 (leaf [10741509008,13072248184,53303433183,137894733098]) (branchAt 97 (leaf [6985805261,121483691262]) (leaf [64671508123,11807908653,103090949088]))) (branchAt 330 (leaf [300780449476,96257587,37160327,184995666938]) (branchAt 345 (leaf [105053569575,28379490050]) (leaf [110819417106,15853489744,12846031421])))) (branchAt 861 (branchAt 589 (leaf [15607875761,62730826274,11766909933,42277596576]) (branchAt 783 (leaf [131590537689,7316009515]) (leaf [114358241746,6862476409,14371383335]))) (branchAt 1087 (leaf [12666739779,206003403016,50915899024,17573905672]) (branchAt 1376 (leaf [322565183792,7523688353]) (leaf [34702301828,57093410293,131977726])))))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band01975 : Verified 1975 2000 :=
  of_run (data := cuts1975) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts2000 : List Cut := [
  (0x10000008000000000000,(leaf [7548707449,9580711022])),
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
  (0x1000000000000000000000000001,(leaf [12600748487,13874370417])),
  nil,
  nil,
  nil,
  nil,
  (0x420003c0000001083040200001040,(branchAt 599 (branchAt 109 (leaf [12091313415,7671383489,8939241933]) (leaf [8561556066,356519894920,49770534368,17853579435])) (branchAt 852 (leaf [7231065921,141972081207,99611744217,80265239742]) (leaf [7473398264,221888767626,45941819,17281358752])))),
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
private theorem band02000 : Verified 2000 2025 :=
  of_run (data := cuts2000) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts2025 : List Cut := [
  (0x614844aa09504114bc657de7996abe1d,(branchAt 296 (branchAt 106 (branchAt 60 (branchAt 28 (leaf [8388098065,94156884309,349347523413,30964997690]) (branchAt 53 (leaf [88711675948,55983675751]) (leaf [26860198807,190337417988,22245108109]))) (branchAt 72 (branchAt 66 (leaf [21232630054,30735493603,33466269495,41535294990]) (leaf [33689396601])) (branchAt 84 (leaf [7359440999,44900704160]) (leaf [238759927549,8681338781,21292195410])))) (branchAt 159 (branchAt 130 (branchAt 118 (leaf [7985617550,24567298261,352873744353]) (leaf [260373676088,29851698321])) (branchAt 149 (leaf [9580413627,23298979888,30546679054]) (leaf [7209146811,70790030880]))) (branchAt 171 (branchAt 165 (leaf [7712157892,222886278243]) (leaf [10973939278,27931546,58229095021])) (branchAt 256 (leaf [12965448186,58446706124]) (leaf [22811430962,11779306668,362093948810]))))) (branchAt 657 (branchAt 440 (branchAt 396 (leaf [32069594429,34566980943,8954328151,28404673128]) (branchAt 414 (leaf [6863144470,19414026408,65892165524]) (leaf [9955383126,136350683751]))) (branchAt 545 (branchAt 536 (leaf [16683565643,13248655633]) (leaf [30248030158,483477578,14233214992])) (branchAt 633 (leaf [261440521143,17712393535]) (leaf [77915675999,46452410,7869641763])))) (branchAt 1104 (branchAt 861 (branchAt 771 (leaf [52576794925,14248714130]) (leaf [8146397297,28908306735,39505894306])) (branchAt 923 (leaf [23245814054,82187015012]) (leaf [67307929105,182608100500,61626550591]))) (branchAt 1373 (branchAt 1188 (leaf [41676886779,11053140773,95871378681]) (leaf [13682607342,163944449938])) (branchAt 1548 (leaf [55983373595,183787604910]) (leaf [23676647848,24179672688,197409279686]))))))),
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x4000000000000000000000000,(leaf [28452160811])),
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
  (0xc5174d86020642b44ef741cd0f54c43,(branchAt 382 (branchAt 173 (branchAt 51 (branchAt 22 (branchAt 16 (leaf [23226749367,98267854503,9247314971]) (leaf [13195065593,17344180825,182230918723])) (leaf [196971879752,13902898827,11408693535,7152034502])) (branchAt 100 (branchAt 53 (leaf [27026892326,28215637725]) (leaf [13749047923,197248634916,12846023074])) (branchAt 109 (leaf [13601234295,60210890988]) (leaf [8350548726,16683536605,70720867811])))) (branchAt 290 (branchAt 185 (branchAt 177 (leaf [18885847044,101354485853]) (leaf [141399649994,6863123560,44979387416])) (leaf [221398232422,309069815272,25123675027,12865125508])) (branchAt 347 (leaf [23828027462,6985355620,13072220972,35671140191]) (branchAt 366 (leaf [368284708944,21411689755]) (leaf [10322822906,24196117629,64014578480]))))) (branchAt 839 (branchAt 553 (branchAt 430 (leaf [7551905558,21537272928,72593040668,58162981532]) (branchAt 450 (leaf [27331957154,50302129830]) (leaf [85597396263,24006786712,259889215424]))) (branchAt 670 (branchAt 602 (leaf [11940239048,74866837484]) (leaf [220832416114,267433038425,40568909538])) (branchAt 780 (leaf [243273846645,31908833649]) (leaf [14485229826,54954961326,15994901217])))) (branchAt 1298 (branchAt 889 (branchAt 884 (leaf [10665993210,6863150673]) (leaf [24878196350,78123032138,308670501140])) (branchAt 1149 (leaf [81347013259,15459971172]) (leaf [39710662003,37085225,14232897207]))) (branchAt 1588 (branchAt 1408 (leaf [39936786564,7066978425]) (leaf [11719552587,45649330215,13308388459])) (branchAt 1845 (leaf [20354712116,9416737661]) (leaf [14261300098,22632229812,10474115811]))))))),
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band02025 : Verified 2025 2050 :=
  of_run (data := cuts2025) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts2050 : List Cut := [
  nil,
  nil,
  nil,
  nil,
  nil,
  (0x800000,(leaf [7756341520])),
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
  (0x2060002000100800008001100202042,(branchAt 159 (branchAt 113 (leaf [10524084121,10061780724,11657097492]) (leaf [16136640289,33050672504,208752808635])) (branchAt 605 (leaf [7775129759,15325038109,59294149]) (leaf [30219748560,52554589077,82294527533,27068155523])))),
  nil,
  nil,
  nil,
  nil]

set_option maxHeartbeats 50000000 in
set_option maxRecDepth 16000 in
private theorem band02050 : Verified 2050 2075 :=
  of_run (data := cuts2050) (by decide +kernel) (by decide +kernel)

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 12000 in
private noncomputable def cuts2075 : List Cut := [
  nil,
  (0x20000000004008000000000000000,(leaf [134101205380,26441890186,93154603])),
  nil,
  nil,
  (0x800000000000000000000001000,(leaf [65087296838,13242667118])),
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
  (0x200000000040000008000000,(leaf [24047904348,11823921605,8042273881])),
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
private theorem band02075 : Verified 2075 2100 :=
  of_run (data := cuts2075) (by decide +kernel) (by decide +kernel)

theorem Region013 : Verified 1950 2100 :=
  (join (join band01950 (join band01975 band02000)) (join band02025 (join band02050 band02075)))

end LP09
