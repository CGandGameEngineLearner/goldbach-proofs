import Mathlib
import Conjectures.Erdos.P99.Part001
import Conjectures.Erdos.P99.Part043
import Conjectures.Erdos.P99.Part049
import Conjectures.Erdos.P99.Part052
import Conjectures.Erdos.P99.Part055
import Conjectures.Erdos.P99.Part058

/-!
Port of HAClinton/erdos99-lean (v1.2.0, commit 9b6fb00edb36e2997ea757fab97ef02ad00e53ec)
Copyright 2026 Hunter Clinton. Licensed under the Apache License, Version 2.0.
Includes files from factory-ahmet-demirbas/erdos99-reduction (commit 6ac62e9, Apache-2.0),
which adapts Naveen18888/Erdos-99-Partial (commit d2bab08, Apache-2.0) and a lemma by
sanchan in lefttosolve2/open-math-agents (Apache-2.0).
Statement matches google-deepmind/formal-conjectures ErdosProblems/99 (commit 9097e2f,
Apache-2.0) and the frozen Goldbach task L-erdos-p99.
Adaptations: bundled and split for file-size and file-count limits, comments stripped,
inline FC99 defs, scoped limit options, instance fields exposed directly, root-prefixed
declarations placed at root scope, add-prefixed continuation lines joined, module-local
helper names disambiguated. Mathematical content unchanged.
-/

section -- E99Hoop.Slim.S04.FB5A
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05 E99Hoop.Slim.S04.FB_
namespace E99Hoop.Slim.S04
noncomputable section
def low5A15 : StepConst5 := ⟨50130.000, 17830.000, 7678.000, 4082.000, 2631.000, 3583.000, 124.300, 9.668, 0.793, 0.256⟩
end
namespace FB_.A15N5
def kc41 : Key := ⟨4, [
  61009634, 61158622, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 162966836, 166054942, 162966836,
  166054942, 164876697],
  384511294570496, 328905446834241305313280⟩
def kc32 : Key := ⟨3, [
  221318476, 221858944, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1564110747, 1593749541, 1564110747,
  1593749541, 1582441068],
  103754797940736, 141634100997941937307648⟩
def kc23 : Key := ⟨2, [
  802854642, 804815242, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15011903659, 15296368624,
  15011903659, 15296368624, 15187833022],
  5907970785280, 75299609308882389696512⟩
def kc14 : Key := ⟨1, [
  2912434552, 2919546822, 2912434552, 26463694125, 26275920605, 26463694125, 46931957668, 47382772331, 46931957668, 145768633427, 144080111914,
  146810328207, 144080111914, 146810328207, 145768633427],
  2544105422848, 48533383657929830301696⟩
def kc05 : Key := ⟨0, [
  10565144149, 10590944610, 10565144149, 166276297145, 165096481305, 166276297145, 340500625909, 343771375362, 340500625909, 1399047149226,
  1382841185342, 1409045048484, 1382841185342, 1409045048484, 1399047149226],
  1352570765312, 66094684016101323440128⟩
def kc30 : Key := ⟨3, [
  16818187, 16859258, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 16979738, 17301492, 16979738, 17301492, 17178729],
  2346482401280, 2292930288362097265868⟩
def kc20 : Key := ⟨2, [
  16818187, 16859258, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 16979738, 17301492, 16979738, 17301492, 17178729],
  4875878400, 178343121704623945023⟩
def kc10 : Key := ⟨1, [
  16818187, 16859258, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 16979738, 17301492, 16979738, 17301492, 17178729],
  260675994, 14628268050451674431⟩
def kc00 : Key := ⟨0, [
  16818187, 16859258, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 16979738, 17301492, 16979738, 17301492, 17178729],
  20275266, 4722366482869645213⟩
def keys : List Key := [kc41, kc32, kc23, kc14, kc05, kc30, kc20, kc10, kc00]
def n0 : List (ℤ × ℕ) := [
  (-950, 13567), (12617, 13584), (26201, 13871), (40072, 14323), (54395, 14323), (67321, 12926), (79494, 12173), (91070, 11828), (102898, 11836),
  (114734, 12576), (127310, 13729), (141039, 14724), (155763, 14724), (168652, 12889), (180761, 12109), (192179, 11724), (203903, 11891),
  (215794, 12522), (228316, 13892), (242208, 15960), (258168, 15960), (273246, 15078), (288128, 15096), (303224, 15096), (317890, 14666),
  (331289, 13399), (343760, 12471), (356215, 12790), (369005, 13755), (382760, 15659), (398419, 17770), (416189, 18410), (434599, 18410),
  (450426, 15827), (465302, 15094), (480396, 15094), (495490, 15407), (510897, 16514), (527411, 17691), (545102, 17691), (562078, 16976),
  (578230, 16152), (593291, 15061), (607714, 14758), (622472, 15377), (637849, 16969), (654818, 17146), (671964, 17146), (688191, 16227),
  (702568, 14377), (715992, 13424), (729240, 13436)]
def n1 : List (ℤ × ℕ) := [
  (742676, 13689), (756365, 14391), (770756, 15792), (786548, 16787), (803335, 16787), (819206, 16255), (835461, 16255), (851005, 15544),
  (865845, 14840), (879035, 13190), (890727, 11692), (901439, 10712), (911849, 10428), (922277, 10901), (933178, 11918), (945096, 11918),
  (956771, 11675), (965986, 9215), (973362, 7376), (979231, 5869), (983897, 4666), (987789, 3892), (991222, 3433), (994369, 3147), (997437, 3139),
  (1000576, 3376), (1003952, 3864), (1007816, 4616), (1012432, 5664), (1018096, 7060), (1025156, 8875), (1034031, 11204), (1045235, 11204),
  (1054575, 9340), (1062803, 8228), (1070151, 7348), (1076881, 6730), (1083500, 6682), (1090182, 6803), (1096985, 7808), (1104793, 9136),
  (1113929, 10986), (1124915, 13220), (1138135, 13220), (1150268, 12133), (1161609, 11341), (1172647, 11112), (1183759, 11607), (1195366, 12719),
  (1208085, 14102), (1222187, 14311), (1236498, 14409)]
def n2 : List (ℤ × ℕ) := [
  (1250907, 15703), (1266610, 17159), (1283769, 17792), (1301561, 18404), (1319965, 18404), (1337029, 17064), (1353159, 16617), (1369776, 16802),
  (1386578, 18519), (1405097, 20730), (1425827, 20730), (1444942, 19115), (1462067, 17125), (1478694, 16833), (1495527, 17109), (1512636, 18488),
  (1531124, 18488), (1549085, 17961), (1566998, 17913), (1583912, 16914), (1600592, 16753), (1617345, 16893), (1634238, 17648), (1651886, 17648),
  (1668620, 16734), (1685188, 16806), (1701994, 16855), (1718849, 17633), (1736482, 18275), (1754757, 18793), (1773550, 18793), (1790904, 17354),
  (1807537, 16766), (1824303, 17171), (1841474, 18523), (1859997, 20430), (1880427, 20430), (1899772, 19345), (1917014, 17242), (1933377, 16459),
  (1949836, 16823), (1966659, 17939), (1984598, 18053), (2002651, 18053), (2019840, 17189), (2036163, 16323), (2050788, 14625), (2064767, 14105),
  (2078872, 14105), (2091887, 13015), (2103755, 11868), (2114812, 11057)]
def n3 : List (ℤ × ℕ) := [
  (2125699, 10997), (2136696, 11552), (2148248, 12869), (2161117, 12869), (2173224, 12107), (2183209, 9985), (2191485, 8276), (2198625, 7140),
  (2205162, 6537), (2211424, 6382), (2217806, 6553), (2224359, 7126), (2231485, 8060), (2239545, 9350), (2248895, 11020), (2259915, 11020),
  (2268645, 8730), (2275532, 6887), (2280971, 5439), (2285290, 4319), (2288857, 3567), (2291743, 2886), (2294300, 2557), (2296645, 2345),
  (2298923, 2320), (2301243, 2489), (2303732, 2854), (2306586, 3430), (2310016, 4254), (2314270, 5377), (2319647, 6861), (2326508, 8730),
  (2335238, 11032), (2346270, 11855), (2358125, 11855), (2368802, 10677), (2378810, 10290), (2389100, 10308), (2399408, 11084), (2410492, 12418),
  (2422910, 14067), (2436977, 15347), (2452324, 15793), (2468117, 16127), (2484244, 16433), (2500677, 16433), (2517045, 16368), (2531671, 14626),
  (2545149, 13478), (2558127, 12978), (2571064, 13298), (2584362, 13861)]
def n4 : List (ℤ × ℕ) := [
  (2598223, 15450), (2613673, 16752), (2630425, 16764), (2647189, 16764), (2663214, 16025), (2677935, 14721), (2692351, 14725), (2707076, 15686),
  (2722762, 16676), (2739438, 17366), (2756804, 17366), (2773993, 17189), (2789554, 15561), (2804514, 14960), (2819364, 14908), (2834272, 15344),
  (2849616, 16965), (2866581, 18286), (2884867, 18286), (2901403, 16536), (2916047, 14644), (2929272, 13225), (2941821, 12721), (2954542, 13068),
  (2967610, 14143), (2981753, 15397), (2997150, 15397), (3012217, 15111), (3027328, 15607), (3042935, 15607), (3057636, 14701), (3070577, 12941),
  (3082729, 12152), (3094282, 11853), (3106135, 11875), (3118010, 12546), (3130556, 13960), (3144516, 14468), (3158984, 14468), (3171955, 12971),
  (3184101, 12146), (3195662, 11799), (3207461, 11980), (3219441, 12675), (3232116, 13887), (3246003, 14095), (3260098, 14095), (3273449, 13353),
  (3286802, 13353), (3299959, 13157)]
set_option maxRecDepth 100000 in
theorem ok0 : allN FB_.A15.ft keys n0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok1 : allN FB_.A15.ft keys n1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2 : allN FB_.A15.ft keys n2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok3 : allN FB_.A15.ft keys n3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok4 : allN FB_.A15.ft keys n4 = true := by decide +kernel
def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2 ++ (n3 ++ (n4))))
theorem ok : ∀ n ∈ nodes, nodeOK W15b198.tableA keys n = true := by
  rw [← FB_.A15.ft_eq]
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn
  · exact allN_ok FB_.A15.ft_ok ok0 n hn
  · exact allN_ok FB_.A15.ft_ok ok1 n hn
  · exact allN_ok FB_.A15.ft_ok ok2 n hn
  · exact allN_ok FB_.A15.ft_ok ok3 n hn
  · exact allN_ok FB_.A15.ft_ok ok4 n hn
set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem low : FiveLow ((W15b198.tableA.map IntWave.toCoef).map changed) low5A15 := by
  refine fiveLow_of_check spans_nodes FB_.A15.rows ok 183349273 49474143 1118890 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    FB_.A15.bounds.k40 ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
  all_goals norm_num [kc41, kc32, kc23, kc14, kc05, kc30, kc20, kc10, kc00, low5A15, constA15]
end FB_.A15N5
theorem fiveLow_A15N32 : FiveLow ((W15b198.tableA.map IntWave.toCoef).map (chg s32)) const5A15N32 := by
  refine FiveLow.chg s32 (1039 / 1000) (by norm_num) (rat_s32 fun w hw => ?_) (C₀ := low5A15) ?_ ?_
  · have h : ∀ r ∈ W15b198.tableA, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5 := by decide
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
    exact h r hr
  · exact FB_.A15N5.low
  · norm_num [Scale5, low5A15, const5A15N32]
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.FB5R
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds E99Hoop.Slim.S05 E99Hoop.Slim.S04.FB_
namespace E99Hoop.Slim.S04
noncomputable section
def low5R15 : StepConst5 := ⟨51740.000, 15920.000, 6491.000, 2963.000, 1931.000, 2729.000, 151.100, 11.640, 0.884, 0.252⟩
end
namespace FB_.R15N5
def kc41 : Key := ⟨4, [
  61009634, 61158622, 61009634, 61009634, 106686837, 105929839, 106686837, 122891244, 124071701, 122891244, 164876697, 166054942, 162966836, 166054942,
  162966836, 164876697],
  332719051505664, 293672165653456061726720⟩
def kc32 : Key := ⟨3, [
  221318476, 221858944, 221318476, 221318476, 670333179, 665576820, 670333179, 891600251, 900164702, 891600251, 1582441068, 1593749541, 1564110747,
  1593749541, 1564110747, 1582441068],
  85834917216256, 119737815782448699539456⟩
def kc23 : Key := ⟨2, [
  802854642, 804815242, 802854642, 802854642, 4211827656, 4181942572, 4211827656, 6468735982, 6530872768, 6468735982, 15187833022, 15296368624,
  15011903659, 15296368624, 15011903659, 15187833022],
  5275092254720, 54657702690401401438208⟩
def kc14 : Key := ⟨1, [
  2912434552, 2919546822, 2912434552, 2912434552, 26463694125, 26275920605, 26463694125, 46931957668, 47382772331, 46931957668, 145768633427,
  146810328207, 144080111914, 146810328207, 144080111914, 145768633427],
  2150792953856, 35620662806333144170496⟩
def kc05 : Key := ⟨0, [
  10565144149, 10590944610, 10565144149, 10565144149, 166276297145, 165096481305, 166276297145, 340500625909, 343771375362, 340500625909,
  1399047149226, 1409045048484, 1382841185342, 1409045048484, 1382841185342, 1399047149226],
  981790097408, 50341164577153366360064⟩
def kc30 : Key := ⟨3, [
  16818187, 16859258, 16818187, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 17301492, 16979738, 17301492, 16979738,
  17178729],
  2169507938304, 2787303029537513249177⟩
def kc20 : Key := ⟨2, [
  16818187, 16859258, 16818187, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 17301492, 16979738, 17301492, 16979738,
  17178729],
  5364514816, 214720101017979180810⟩
def kc10 : Key := ⟨1, [
  16818187, 16859258, 16818187, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 17301492, 16979738, 17301492, 16979738,
  17178729],
  316879668, 16306921761159243628⟩
def kc00 : Key := ⟨0, [
  16818187, 16859258, 16818187, 16818187, 16979738, 16859258, 16979738, 16938374, 17101079, 16938374, 17178729, 17301492, 16979738, 17301492, 16979738,
  17178729],
  24410850, 4648579506574807007⟩
def keys : List Key := [kc41, kc32, kc23, kc14, kc05, kc30, kc20, kc10, kc00]
def n0 : List (ℤ × ℕ) := [
  (-950, 7298), (6348, 8788), (15136, 9472), (24608, 9562), (34170, 10463), (44633, 12169), (56802, 12173), (68975, 12173), (78195, 9220),
  (85233, 7038), (90539, 5306), (94715, 4176), (98169, 3454), (101138, 2969), (104066, 2949), (107015, 3271), (110286, 3970), (114256, 5089),
  (119345, 6720), (126065, 8956), (135021, 10608), (145629, 12940), (158569, 12940), (169075, 10506), (177564, 8489), (184787, 7223), (191370, 6583),
  (197943, 6736), (204679, 7358), (212037, 8622), (220659, 10541), (231200, 13102), (244302, 16052), (260354, 16299), (276653, 16813), (293466, 17570),
  (311036, 17570), (327088, 16052), (342226, 15272), (357498, 15482), (372980, 17148), (390128, 19477), (409605, 19477), (428576, 19299),
  (447875, 19299), (466185, 18310), (484211, 18268), (502479, 19377), (521856, 21461), (543317, 21461), (562427, 19110), (580212, 17785)]
def n1 : List (ℤ × ℕ) := [
  (597739, 17707), (615446, 18682), (634128, 20421), (654549, 22092), (676641, 22092), (697698, 21057), (716029, 18331), (732386, 16357),
  (748704, 16588), (765292, 17374), (782666, 17830), (800496, 19821), (820317, 19891), (840208, 19891), (858778, 18570), (874581, 15803),
  (887753, 13172), (899174, 11421), (910141, 11084), (921225, 11852), (933077, 13944), (947021, 16303), (963324, 16303), (978418, 15387),
  (993805, 15933), (1009738, 16414), (1026152, 16414), (1040757, 14605), (1054119, 13567), (1067686, 13791), (1081477, 14840), (1096317, 14840),
  (1110667, 14350), (1123913, 13246), (1136941, 13106), (1150047, 14059), (1164106, 16231), (1180337, 16231), (1195107, 14770), (1207176, 12069),
  (1218398, 11423), (1229821, 12649), (1242470, 14434), (1256904, 14434), (1268261, 11357), (1278025, 9764), (1287042, 9036), (1296078, 9275),
  (1305353, 10559), (1315912, 12824), (1328736, 15816), (1344552, 17540)]
def n2 : List (ℤ × ℕ) := [
  (1362092, 17562), (1379654, 17871), (1397525, 17871), (1414085, 16560), (1430042, 15957), (1445674, 16076), (1461750, 16603), (1478353, 18273),
  (1496626, 20827), (1517453, 20827), (1536897, 19444), (1553552, 16655), (1568568, 15225), (1583793, 15257), (1599050, 16994), (1616044, 19404),
  (1635448, 19404), (1654688, 19426), (1674114, 19426), (1691398, 17284), (1706547, 15149), (1721181, 15013), (1736194, 16264), (1752458, 19019),
  (1771477, 20717), (1792194, 20717), (1810988, 18794), (1827792, 16804), (1843735, 15943), (1859383, 16063), (1875446, 16527), (1891973, 17883),
  (1909856, 17883), (1927381, 17793), (1945174, 17793), (1961270, 16096), (1974679, 13409), (1985690, 11011), (1994914, 9224), (2003570, 8842),
  (2012412, 9247), (2021659, 10678), (2032337, 13117), (2045454, 13353), (2058807, 13353), (2070200, 11393), (2081371, 11330), (2092701, 13153),
  (2105854, 15899), (2121753, 15899), (2136530, 14777), (2149825, 13295)]
def n3 : List (ℤ × ℕ) := [
  (2162401, 12950), (2175351, 13670), (2189021, 14783), (2203804, 14783), (2218141, 14337), (2231263, 13515), (2244778, 13731), (2258509, 15285),
  (2273794, 16435), (2290229, 16435), (2305891, 15662), (2321145, 15414), (2336559, 15832), (2352391, 15832), (2365272, 12881), (2376453, 11181),
  (2387153, 11014), (2398167, 11928), (2410095, 13871), (2423966, 16617), (2440583, 19844), (2460427, 19921), (2480348, 19921), (2499295, 18947),
  (2516675, 17380), (2533627, 16952), (2549815, 16463), (2566278, 17079), (2583357, 19158), (2602515, 21553), (2624068, 21553), (2645336, 21268),
  (2665168, 19832), (2683325, 18157), (2700521, 17609), (2718130, 18265), (2736395, 19917), (2756312, 20546), (2776858, 20546), (2795427, 18569),
  (2813282, 18175), (2831457, 18718), (2850175, 19304), (2869479, 19371), (2888850, 19371), (2907377, 18527), (2923737, 16360), (2938540, 15268),
  (2953808, 15280), (2969088, 16741), (2985829, 16741), (3002543, 16714)]
def n4 : List (ℤ × ℕ) := [
  (3019244, 16733), (3035977, 16733), (3051189, 15212), (3063867, 12678), (3073868, 10001), (3082193, 8325), (3089215, 7022), (3095587, 6372),
  (3101957, 6551), (3108508, 7169), (3115677, 8382), (3124059, 10197), (3134256, 12636), (3146892, 12636), (3156351, 9459), (3165327, 8976),
  (3172483, 7156), (3177919, 5436), (3182134, 4215), (3185449, 3315), (3188244, 2795), (3190830, 2646), (3193476, 2806), (3196282, 3305),
  (3199587, 4156), (3203743, 5422), (3209165, 7207), (3216372, 9642), (3226014, 12757), (3238771, 12757), (3250662, 11891), (3260887, 10225),
  (3270283, 9396), (3279475, 9192), (3287831, 8356), (3295168, 7337)]
set_option maxRecDepth 100000 in
theorem ok0 : allN FB_.R15.ft keys n0 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok1 : allN FB_.R15.ft keys n1 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok2 : allN FB_.R15.ft keys n2 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok3 : allN FB_.R15.ft keys n3 = true := by decide +kernel
set_option maxRecDepth 100000 in
theorem ok4 : allN FB_.R15.ft keys n4 = true := by decide +kernel
def nodes : List (ℤ × ℕ) := n0 ++ (n1 ++ (n2 ++ (n3 ++ (n4))))
theorem ok : ∀ n ∈ nodes, nodeOK FB_.R15.tab keys n = true := by
  rw [← FB_.R15.ft_eq]
  intro n hn
  simp only [nodes, List.mem_append] at hn
  rcases hn with hn | hn | hn | hn | hn
  · exact allN_ok FB_.R15.ft_ok ok0 n hn
  · exact allN_ok FB_.R15.ft_ok ok1 n hn
  · exact allN_ok FB_.R15.ft_ok ok2 n hn
  · exact allN_ok FB_.R15.ft_ok ok3 n hn
  · exact allN_ok FB_.R15.ft_ok ok4 n hn
set_option maxRecDepth 100000 in
theorem spans_nodes : spans nodes :=
  ⟨by decide +kernel, _, _, _, rfl, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩
set_option maxRecDepth 100000 in
theorem low : FiveLow ((FB_.R15.tab.map IntWave.toCoef).map changed) low5R15 := by
  refine fiveLow_of_check spans_nodes FB_.R15.rows ok 158652807 40929278 1034502 (by decide +kernel) (by decide +kernel) (by decide +kernel)
    FB_.R15.bounds.k40 ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
    ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩ ⟨rfl, by decide +kernel, ?_, ?_⟩
  all_goals norm_num [kc41, kc32, kc23, kc14, kc05, kc30, kc20, kc10, kc00, low5R15, constR15]
end FB_.R15N5
theorem fiveLow_R15N24 : FiveLow ((W15b198.tableR.map IntWave.toCoef).map (chg s24)) const5R15N24 := by
  refine FiveLow.chg s24 (1101 / 1000) (by norm_num) (rat_s24 fun w hw => ?_) (C₀ := low5R15) ?_ ?_
  · have h : ∀ r ∈ W15b198.tableR, r.p.natAbs ≤ 3 ∧ r.q.natAbs ≤ 3 ∧ r.p.natAbs + r.q.natAbs ≤ 5 := by decide
    obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hw
    exact h r hr
  · rw [FB_.R15.tab_split]
    exact FiveLow.split _ _ FB_.R15.isSum FB_.R15N5.low
  · norm_num [Scale5, low5R15, const5R15N24]
end E99Hoop.Slim.S04
end

section -- E99Hoop.Slim.S04.FB50
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound E99Hoop.Sound.Bounds
namespace E99Hoop.Slim.S04.FB_
noncomputable section
theorem sin_shift5 (x : ℝ) : Real.sin (x + ((5 : ℕ) : ℝ) * (π / 2)) = Real.cos x := by
  rw [show x + ((5 : ℕ) : ℝ) * (π / 2) = (x + π / 2) + 2 * π by push_cast; ring, Real.sin_add_two_pi, Real.sin_add_pi_div_two]
theorem cos_shift5 (x : ℝ) : Real.cos (x + ((5 : ℕ) : ℝ) * (π / 2)) = -Real.sin x := by
  rw [show x + ((5 : ℕ) : ℝ) * (π / 2) = (x + π / 2) + 2 * π by push_cast; ring, Real.cos_add_two_pi, Real.cos_add_pi_div_two]
variable (w : WaveCoef)
theorem cosN_form5 (n t : ℝ) : iteratedDeriv 5 (fun t : ℝ => Real.cos (n * t) * sinP w t) t =
    Real.cos (n * t) * Sd w 5 t - 5 * n * Real.sin (n * t) * Sd w 4 t - 10 * n ^ 2 * Real.cos (n * t) * Sd w 3 t +
      10 * n ^ 3 * Real.sin (n * t) * Sd w 2 t + 5 * n ^ 4 * Real.cos (n * t) * Sd w 1 t - n ^ 5 * Real.sin (n * t) * Sd w 0 t := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := cos_shift (n * t)
  have h5 := cos_shift5 (n * t)
  rw [iteratedDeriv_fun_mul (contDiff_cosN n).contDiffAt (contDiff_sinP w).contDiffAt]
  simp only [iter_cosN, ← Sd.eq_1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, Nat.choose, Nat.sub_self, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd]
  push_cast
  ring
theorem sinN_form5 (n t : ℝ) : iteratedDeriv 5 (fun t : ℝ => Real.sin (n * t) * sinP w t) t =
    Real.sin (n * t) * Sd w 5 t + 5 * n * Real.cos (n * t) * Sd w 4 t - 10 * n ^ 2 * Real.sin (n * t) * Sd w 3 t -
      10 * n ^ 3 * Real.cos (n * t) * Sd w 2 t + 5 * n ^ 4 * Real.sin (n * t) * Sd w 1 t + n ^ 5 * Real.cos (n * t) * Sd w 0 t := by
  obtain ⟨h0, h1, h2, h3, h4⟩ := sin_shift (n * t)
  have h5 := sin_shift5 (n * t)
  rw [iteratedDeriv_fun_mul (contDiff_sinN n).contDiffAt (contDiff_sinP w).contDiffAt]
  simp only [iter_sinN, ← Sd.eq_1]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, h1, h2, h3, h4, h5, Nat.choose, Nat.sub_self, Nat.sub_zero, Nat.reduceSub, Nat.reduceAdd]
  push_cast
  ring
theorem sinP_form5 (t : ℝ) : Sd w 5 t =
    ph1 w t * (ph1 w t * ph1 w t * (ph1 w t * ph1 w t) + 10 * (ph1 w t * ph1 w t) - 15 * (ph w t * ph w t) + 1) * cosP w t -
      ph1 w t * ph w t * (10 * (ph1 w t * ph1 w t) + 15) * sinP w t := by
  have hf := hasDerivAt_ph w
  have ha := hasDerivAt_ph1 w
  have hs : ∀ t : ℝ, HasDerivAt (sinP w) (ph1 w t * cosP w t) t := fun t => ((hf t).sin).congr_deriv (by rw [cosP]; ring)
  have hc : ∀ t : ℝ, HasDerivAt (cosP w) (-(ph1 w t * sinP w t)) t := fun t => ((hf t).cos).congr_deriv (by rw [sinP]; ring)
  have e4 : iteratedDeriv 4 (sinP w) = fun t : ℝ =>
      (ph1 w t * ph1 w t * (ph1 w t * ph1 w t) + 4 * (ph1 w t * ph1 w t) - 3 * (ph w t * ph w t)) * sinP w t +
      (6 * (ph1 w t * ph1 w t * ph w t) + ph w t) * cosP w t := funext fun t => (sinP_forms w t).2.2.2.2
  rw [Sd, iteratedDeriv_succ, e4]
  have a2 := (ha t).mul (ha t)
  have f2 := (hf t).mul (hf t)
  exact (((((((a2.mul a2).add (a2.const_mul 4)).sub (f2.const_mul 3)).mul (hs t)).add ((((a2.mul (hf t)).const_mul 6).add (hf t)).mul (hc t)))).congr_deriv
    (by simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply]; ring)).deriv
theorem polP_form5 (t c s : ℝ) (hc : c = Real.cos (3 * t)) (hs : s = Real.sin (3 * t)) :
    Pd w 5 t * s = 3 * (c * Sd w 5 t - 15 * (s * Sd w 4 t) - 90 * (c * Sd w 3 t) + 270 * (s * Sd w 2 t) + 405 * (c * Sd w 1 t) - 243 * (s * Sd w 0 t)) -
      (15 * (c * Pd w 4 t) - 90 * (s * Pd w 3 t) - 270 * (c * Pd w 2 t) + 405 * (s * Pd w 1 t) + 243 * (c * Pd w 0 t)) := by
  have k5 := cosN_form5 w 3 t
  obtain ⟨g0, g1, g2, g3, g4⟩ := sin_shift (3 * t)
  have g5 := sin_shift5 (3 * t)
  simp only [← hc, ← hs] at k5 g0 g1 g2 g3 g4 g5
  have key : ∑ i ∈ Finset.range (5 + 1), (Nat.choose 5 i : ℝ) * (3 ^ i * Real.sin (3 * t + i * (π / 2))) * Pd w (5 - i) t =
      3 * iteratedDeriv 5 (fun t : ℝ => Real.cos (3 * t) * sinP w t) t := by
    rw [← polP_leibniz]
    simp only [iter_sinN, Pd]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, g0, g1, g2, g3, g4, g5, k5, Nat.choose, Nat.sub_self, Nat.sub_zero, Nat.reduceSub,
    Nat.reduceAdd] at key
  push_cast at key
  linarith
def Vr5 (c a1 a2 a3 b1 b2 b3 : ℤ) (t : ℝ) : ℝ :=
  c * Pd w 5 t + (7776 * Yr 6 a1 b1 t + 248832 * Yr 12 a2 b2 t + 1889568 * Yr 18 a3 b3 t) * Sd w 0 t +
    5 * ((1296 * Xr 6 a1 b1 t + 20736 * Xr 12 a2 b2 t + 104976 * Xr 18 a3 b3 t) * Sd w 1 t) +
    10 * (-(216 * Yr 6 a1 b1 t + 1728 * Yr 12 a2 b2 t + 5832 * Yr 18 a3 b3 t) * Sd w 2 t) +
    10 * (-(36 * Xr 6 a1 b1 t + 144 * Xr 12 a2 b2 t + 324 * Xr 18 a3 b3 t) * Sd w 3 t) +
    5 * ((6 * Yr 6 a1 b1 t + 12 * Yr 12 a2 b2 t + 18 * Yr 18 a3 b3 t) * Sd w 4 t) + (Xr 6 a1 b1 t + Xr 12 a2 b2 t + Xr 18 a3 b3 t) * Sd w 5 t
theorem Vr5_eq (c a1 a2 a3 b1 b2 b3 : ℤ) (t : ℝ) : Vr5 w c a1 a2 a3 b1 b2 b3 t = c * iteratedDeriv 5 (polP w) t +
      (a1 * iteratedDeriv 5 (fun t : ℝ => Real.cos (6 * t) * sinP w t) t + b1 * iteratedDeriv 5 (fun t : ℝ => Real.sin (6 * t) * sinP w t) t +
      (a2 * iteratedDeriv 5 (fun t : ℝ => Real.cos (12 * t) * sinP w t) t + b2 * iteratedDeriv 5 (fun t : ℝ => Real.sin (12 * t) * sinP w t) t) +
      (a3 * iteratedDeriv 5 (fun t : ℝ => Real.cos (18 * t) * sinP w t) t + b3 * iteratedDeriv 5 (fun t : ℝ => Real.sin (18 * t) * sinP w t) t)) := by
  rw [cosN_form5, cosN_form5, cosN_form5, sinN_form5, sinN_form5, sinN_form5]
  simp only [Vr5, Xr, Yr, Pd]
  ring
theorem wave_form5 (r : IntWave) (h3 : r.α.length = 3) (t : ℝ) :
    (iteratedDeriv 5 (wt r.toCoef) t).re * 1048576 = Vr5 r.toCoef r.c.1 (r.α.getD 0 (0, 0)).1 (r.α.getD 1 (0, 0)).1 (r.α.getD 2 (0, 0)).1
      (r.β.getD 0 (0, 0)).1 (r.β.getD 1 (0, 0)).1 (r.β.getD 2 (0, 0)).1 t ∧
    (iteratedDeriv 5 (wt r.toCoef) t).im * 1048576 = Vr5 r.toCoef r.c.2 (r.α.getD 0 (0, 0)).2 (r.α.getD 1 (0, 0)).2 (r.α.getD 2 (0, 0)).2
      (r.β.getD 0 (0, 0)).2 (r.β.getD 1 (0, 0)).2 (r.β.getD 2 (0, 0)).2 t := by
  have hd : r.toCoef.deg = 3 := h3
  rw [iter_W, hd, Vr5_eq, Vr5_eq]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
  rw [show ((6 * 1 : ℕ) : ℝ) = 6 by norm_num, show ((6 * (1 + 1) : ℕ) : ℝ) = 12 by norm_num, show ((6 * (2 + 1) : ℕ) : ℝ) = 18 by norm_num]
  simp only [IntWave.toCoef, coef20, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
    sub_zero, zero_add]
  constructor <;> ring
def s5J (f a c s : ℤ) : ℤ :=
  mu (mu a (mu (mu a a) (mu a a) + 10 * mu a a - 15 * mu f f + 1208925819614629174706176)) c -
    mu (mu (mu a f) (10 * mu a a + 18133887294219437620592640)) s
def p5J (c3 s3 : ℤ) (S P : SJ) (s5 : ℤ) : ℤ :=
  dv (3 * (mu c3 s5 - 15 * mu s3 S.s4 - 90 * mu c3 S.s3 + 270 * mu s3 S.s2 + 405 * mu c3 S.s1 - 243 * mu s3 S.s0) -
    (15 * mu c3 P.s4 - 90 * mu s3 P.s3 - 270 * mu c3 P.s2 + 405 * mu s3 P.s1 + 243 * mu c3 P.s0)) s3
def part5J (nd : Bounds.Node) (S : SJ) (s5 p5 c a1 a2 a3 b1 b2 b3 : ℤ) : ℤ :=
  let X1 := a1 * nd.z6.re + b1 * nd.z6.im
  let Y1 := b1 * nd.z6.re - a1 * nd.z6.im
  let X2 := a2 * nd.z12.re + b2 * nd.z12.im
  let Y2 := b2 * nd.z12.re - a2 * nd.z12.im
  let X3 := a3 * nd.z18.re + b3 * nd.z18.im
  let Y3 := b3 * nd.z18.re - a3 * nd.z18.im
  c * p5 + mu (7776 * Y1 + 248832 * Y2 + 1889568 * Y3) S.s0 + 5 * mu (1296 * X1 + 20736 * X2 + 104976 * X3) S.s1 +
    10 * mu (-(216 * Y1 + 1728 * Y2 + 5832 * Y3)) S.s2 + 10 * mu (-(36 * X1 + 144 * X2 + 324 * X3)) S.s3 +
    5 * mu (6 * Y1 + 12 * Y2 + 18 * Y3) S.s4 + mu (X1 + X2 + X3) s5
def w5J (nd : Bounds.Node) (r : IntWave) : ℕ :=
  let e := CI.mul (pick nd.U r.p) (pick nd.V r.q)
  let f := r.p * nd.A + (2 * r.q - r.p) * nd.B
  let a := (2 * r.q - r.p) * nd.B' - r.p * nd.A'
  let S := sinJ f a e.re e.im
  let s5 := s5J f a e.re e.im
  let p5 := p5J nd.z3.re nd.z3.im S (polJ nd.z3.re nd.z3.im S) s5
  modB 25640000000000
    (part5J nd S s5 p5 r.c.1 (r.α.getD 0 (0, 0)).1 (r.α.getD 1 (0, 0)).1 (r.α.getD 2 (0, 0)).1 (r.β.getD 0 (0, 0)).1 (r.β.getD 1 (0, 0)).1
      (r.β.getD 2 (0, 0)).1)
    (part5J nd S s5 p5 r.c.2 (r.α.getD 0 (0, 0)).2 (r.α.getD 1 (0, 0)).2 (r.α.getD 2 (0, 0)).2 (r.β.getD 0 (0, 0)).2 (r.β.getD 1 (0, 0)).2
      (r.β.getD 2 (0, 0)).2)
variable {w} {t : ℝ}
theorem s5J_ap {f a c s : ℤ} (hf : Ap (ph w t) f 105304 13) (ha : Ap (ph1 w t) a 105304 13) (hc : Ap (cosP w t) c (2 ^ 20) 1)
    (hs : Ap (sinP w t) s (2 ^ 20) 1) : Ap (Sd w 5 t) (s5J f a c s) (2 ^ 40) 714376 := by
  have a2 := (ha.mul ha).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have f2 := (hf.mul hf).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have af := (ha.mul hf).weaken' (2 ^ 22) 169 (by norm_num) (by norm_num)
  have h1 : Ap (1 : ℝ) 1208925819614629174706176 0 1 := Ap.exact _ _ _ (by norm_num) (by norm_num)
  have h15 : Ap (15 : ℝ) 18133887294219437620592640 0 15 := Ap.exact _ _ _ (by norm_num) (by norm_num)
  have B := (((a2.mul a2).add (a2.imul 10 10 (by norm_num))).sub (f2.imul 15 15 (by norm_num))).add h1
  have D := (a2.imul 10 10 (by norm_num)).add h15
  refine ((((ha.mul B).mul hc).sub ((af.mul D).mul hs)).weaken' (2 ^ 40) 714376 (by norm_num) (by norm_num)).congr ?_
  rw [sinP_form5]
  push_cast
  ring
theorem p5J_ap {c s s5 : ℤ} {S P : SJ} (hS : SinAp w t S) (hP : PolAp w t P) (h5 : Ap (Sd w 5 t) s5 (2 ^ 40) 714376)
    (hc : Ap (Real.cos (3 * t)) c 2118 1) (hs : Ap (Real.sin (3 * t)) s 2118 1) (hs0 : 3022314549036572936766 ≤ s.natAbs)
    (hP5 : |Pd w 5 t| ≤ ((35430000 : ℕ) : ℝ)) : Ap (Pd w 5 t) (p5J c s S P s5) (3281780240000200 * 2 ^ 38) 35430000 := by
  have A1 := ((((((hc.mul h5).sub ((hs.mul hS.h4).imul 15 15 (by norm_num))).sub ((hc.mul hS.h3).imul 90 90 (by norm_num))).add
    ((hs.mul hS.h2).imul 270 270 (by norm_num))).add ((hc.mul hS.h1).imul 405 405 (by norm_num))).sub ((hs.mul hS.h0).imul 243 243 (by norm_num))).imul 3 3
    (by norm_num)
  have A2 := (((((hc.mul hP.h4).imul 15 15 (by norm_num)).sub ((hs.mul hP.h3).imul 90 90 (by norm_num))).sub
    ((hc.mul hP.h2).imul 270 270 (by norm_num))).add ((hs.mul hP.h1).imul 405 405 (by norm_num))).add ((hc.mul hP.h0).imul 243 243 (by norm_num))
  have N := (A1.sub A2).weaken' (8204450600000 * 2 ^ 38) 31200000 (by norm_num) (by norm_num)
  refine (N.div hs ((polP_form5 w t _ _ rfl rfl).trans ?_) hs0 35430000 hP5).weaken' _ _ (by norm_num) le_rfl
  push_cast
  ring
theorem part5J_ap {N : Bounds.Node} (hN : NodeAp N t) {S : SJ} {s5 p5 : ℤ} (hS : SinAp w t S) (h5 : Ap (Sd w 5 t) s5 (2 ^ 40) 714376)
    (hp : Ap (Pd w 5 t) p5 (3281780240000200 * 2 ^ 38) 35430000) {c a1 a2 a3 b1 b2 b3 : ℤ}
    (hc : |c| ≤ ((32768 : ℕ) : ℤ)) (h1 : |a1| ≤ ((32768 : ℕ) : ℤ)) (h2 : |a2| ≤ ((32768 : ℕ) : ℤ)) (h3 : |a3| ≤ ((32768 : ℕ) : ℤ))
    (k1 : |b1| ≤ ((32768 : ℕ) : ℤ)) (k2 : |b2| ≤ ((32768 : ℕ) : ℤ)) (k3 : |b3| ≤ ((32768 : ℕ) : ℤ)) :
    ∃ A : ℕ, Ap (Vr5 w c a1 a2 a3 b1 b2 b3 t) (part5J N S s5 p5 c a1 a2 a3 b1 b2 b3) (25639999999999 * 2 ^ 60) A := by
  obtain ⟨X1, Y1⟩ := XY_ap (hN.z6.weaken 84798 (by norm_num)) h1 k1
  obtain ⟨X2, Y2⟩ := XY_ap (hN.z12.weaken 84798 (by norm_num)) h2 k2
  obtain ⟨X3, Y3⟩ := XY_ap hN.z18 h3 k3
  have T0 := ((X1.add X2).add X3).weaken' (2 ^ 35) 196608 (by norm_num) (by norm_num)
  have T1 := (((Y1.imul 6 6 (by norm_num)).add (Y2.imul 12 12 (by norm_num))).add (Y3.imul 18 18 (by norm_num))).weaken' (2 ^ 39) 2359296
    (by norm_num) (by norm_num)
  have T2 := ((((X1.imul 36 36 (by norm_num)).add (X2.imul 144 144 (by norm_num))).add (X3.imul 324 324 (by norm_num))).neg).weaken' (2 ^ 42)
    33030144 (by norm_num) (by norm_num)
  have T3 := ((((Y1.imul 216 216 (by norm_num)).add (Y2.imul 1728 1728 (by norm_num))).add (Y3.imul 5832 5832 (by norm_num))).neg).weaken'
    (2 ^ 46) 509607936 (by norm_num) (by norm_num)
  have T4 := (((X1.imul 1296 1296 (by norm_num)).add (X2.imul 20736 20736 (by norm_num))).add (X3.imul 104976 104976 (by norm_num))).weaken'
    (2 ^ 50) 8323596288 (by norm_num) (by norm_num)
  have T5 := (((Y1.imul 7776 7776 (by norm_num)).add (Y2.imul 248832 248832 (by norm_num))).add (Y3.imul 1889568 1889568 (by norm_num))).weaken'
    (2 ^ 55) 140651790336 (by norm_num) (by norm_num)
  obtain ⟨S0, S1, S2, S3, S4⟩ := hS
  refine ⟨_, Ap.congr (((((((hp.imul c 32768 hc).add (T5.mul S0)).add ((T4.mul S1).imul 5 5 (by norm_num))).add
    ((T3.mul S2).imul 10 10 (by norm_num))).add ((T2.mul S3).imul 10 10 (by norm_num))).add ((T1.mul S4).imul 5 5 (by norm_num))).add
      (T0.mul h5) |>.weaken' (25639999999999 * 2 ^ 60) _ (by norm_num) le_rfl) ?_⟩
  simp only [Vr5]
  push_cast
  ring
theorem w5J_le {N : Bounds.Node} (hN : NodeAp N t) (hs0 : 3022314549036572936766 ≤ N.z3.im.natAbs) {r : IntWave} (hr : RowOK r) (hn : RowN r) :
    ‖iteratedDeriv 5 (wt r.toCoef) t‖ * 2 ^ 40 ≤ (w5J N r : ℝ) := by
  have hk := hr.norm_k
  obtain ⟨h3, hp, hq, -, hh, c1, c2, hab⟩ := hr
  obtain ⟨a1, a1', b1, b1'⟩ := hab 0 (by simp)
  obtain ⟨a2, a2', b2, b2'⟩ := hab 1 (by simp)
  obtain ⟨a3, a3', b3, b3'⟩ := hab 2 (by simp)
  have hp' : |r.p| ≤ ((4 : ℕ) : ℤ) := by rw [Int.abs_eq_natAbs]; exact_mod_cast hp
  have hE : CS (ph r.toCoef t) (CI.mul (pick N.U r.p) (pick N.V r.q)) (2 ^ 20) := by
    refine (((hN.U r.p hp).mul (hN.V r.q hq) (by norm_num) (by norm_num)).weaken (2 ^ 20) (by norm_num)).congr ?_
    rw [ph_eq, aU, aV]
    simp only [IntWave.toCoef]
    push_cast
    ring
  have hf : Ap (ph r.toCoef t) (r.p * N.A + (2 * r.q - r.p) * N.B) 105304 13 := by
    refine ((((hN.A.imul r.p 4 hp').add (hN.B.imul (2 * r.q - r.p) 12 hh))).congr (ph_eq r.toCoef t).symm).weaken 105304 (by norm_num) ?_
    exact (abs_ph_le _ _).trans (by exact_mod_cast hk)
  have ha : Ap (ph1 r.toCoef t) ((2 * r.q - r.p) * N.B' - r.p * N.A') 105304 13 := by
    refine ((((hN.B'.imul (2 * r.q - r.p) 12 hh).sub (hN.A'.imul r.p 4 hp'))).congr (ph1_eq r.toCoef t).symm).weaken 105304 (by norm_num) ?_
    exact (abs_ph1_le _ _).trans (by exact_mod_cast hk)
  have hS := sinJ_ap hf ha hE.1 hE.2
  have hQ := polJ_ap hS (polSize hn t) hN.z3.1 hN.z3.2 hs0
  have h5 := s5J_ap hf ha hE.1 hE.2
  have hp5 := p5J_ap hS hQ h5 hN.z3.1 hN.z3.2 hs0 (A8.size5 hn t)
  obtain ⟨_, u⟩ := part5J_ap hN hS h5 hp5 c1 a1 a2 a3 b1 b2 b3
  obtain ⟨_, v⟩ := part5J_ap hN hS h5 hp5 c2 a1' a2' a3' b1' b2' b3'
  obtain ⟨e1, e2⟩ := wave_form5 r h3 t
  have h := norm_le_modB (z := iteratedDeriv 5 (wt r.toCoef) t * ((1048576 : ℝ) : ℂ))
    (by rw [Complex.re_mul_ofReal, e1]; exact u) (by rw [Complex.im_mul_ofReal, e2]; exact v) 25640000000000 (by norm_num) (by norm_num)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)] at h
  calc _ = ‖iteratedDeriv 5 (wt r.toCoef) t‖ * 1048576 * 2 ^ 20 := by ring
    _ ≤ _ := h
def s5F (f a c s : ℤ) (K : ℤ → Bool) : Bool :=
  letZ (zmu a a) fun a2 : ℤ => letZ (zmu a f) fun af : ℤ =>
  letZ (zadd (zsub (zadd (zmu a2 a2) (zml 10 a2)) (zml 15 (zmu f f))) (Int.ofNat 1208925819614629174706176)) fun B : ℤ =>
  letZ (zsub (zmu (zmu a B) c) (zmu (zmu af (zadd (zml 10 a2) (Int.ofNat 18133887294219437620592640))) s)) K
theorem s5F_eq (f a c s : ℤ) (K : ℤ → Bool) : s5F f a c s K = K (s5J f a c s) := by
  simp only [s5F, letZ_eq, zsub_eq, zadd_eq, zmu_eq, zml_eq]
  rfl
def p5F (c3 s3 S0 S1 S2 S3 S4 P0 P1 P2 P3 P4 s5 : ℤ) (K : ℤ → Bool) : Bool :=
  letZ (zdv (zsub
    (zml 3 (zsub (zadd (zadd (zsub (zsub (zmu c3 s5) (zml 15 (zmu s3 S4))) (zml 90 (zmu c3 S3))) (zml 270 (zmu s3 S2))) (zml 405 (zmu c3 S1)))
      (zml 243 (zmu s3 S0))))
    (zadd (zadd (zsub (zsub (zml 15 (zmu c3 P4)) (zml 90 (zmu s3 P3))) (zml 270 (zmu c3 P2))) (zml 405 (zmu s3 P1))) (zml 243 (zmu c3 P0)))) s3) K
theorem p5F_eq (c3 s3 : ℤ) (S P : SJ) (s5 : ℤ) (K : ℤ → Bool) :
    p5F c3 s3 S.s0 S.s1 S.s2 S.s3 S.s4 P.s0 P.s1 P.s2 P.s3 P.s4 s5 K = K (p5J c3 s3 S P s5) := by
  simp only [p5F, letZ_eq, zsub_eq, zadd_eq, zmu_eq, zml_eq, zdv_eq]
  rfl
def part5F (x6 y6 x12 y12 x18 y18 S0 S1 S2 S3 S4 s5 p5 c a1 a2 a3 b1 b2 b3 : ℤ) (K : ℤ → Bool) : Bool :=
  letZ (zadd (zmul a1 x6) (zmul b1 y6)) fun X1 : ℤ => letZ (zsub (zmul b1 x6) (zmul a1 y6)) fun Y1 : ℤ =>
  letZ (zadd (zmul a2 x12) (zmul b2 y12)) fun X2 : ℤ => letZ (zsub (zmul b2 x12) (zmul a2 y12)) fun Y2 : ℤ =>
  letZ (zadd (zmul a3 x18) (zmul b3 y18)) fun X3 : ℤ => letZ (zsub (zmul b3 x18) (zmul a3 y18)) fun Y3 : ℤ =>
  letZ (zadd (zadd (zadd (zadd (zadd (zadd (zmul c p5) (zmu (zadd (zadd (zml 7776 Y1) (zml 248832 Y2)) (zml 1889568 Y3)) S0))
    (zml 5 (zmu (zadd (zadd (zml 1296 X1) (zml 20736 X2)) (zml 104976 X3)) S1)))
    (zml 10 (zmu (zneg (zadd (zadd (zml 216 Y1) (zml 1728 Y2)) (zml 5832 Y3))) S2)))
    (zml 10 (zmu (zneg (zadd (zadd (zml 36 X1) (zml 144 X2)) (zml 324 X3))) S3)))
    (zml 5 (zmu (zadd (zadd (zml 6 Y1) (zml 12 Y2)) (zml 18 Y3)) S4))) (zmu (zadd (zadd X1 X2) X3) s5)) K
theorem part5F_eq (nd : Bounds.Node) (S : SJ) (s5 p5 c a1 a2 a3 b1 b2 b3 : ℤ) (K : ℤ → Bool) :
    part5F nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im S.s0 S.s1 S.s2 S.s3 S.s4 s5 p5 c a1 a2 a3 b1 b2 b3 K =
      K (part5J nd S s5 p5 c a1 a2 a3 b1 b2 b3) := by
  simp only [part5F, letZ_eq, zsub_eq, zadd_eq, zmul_eq, zmu_eq, zml_eq, zneg_eq]
  rfl
def wave5F (nd : Bounds.Node) (r : FW) (K : ℕ → Bool) : Bool :=
  pickF nd.U r.p fun u v : ℤ => pickF nd.V r.q fun x y : ℤ => cmF u v x y fun c s : ℤ =>
  letZ (zsub (zml 2 r.q) r.p) fun h : ℤ =>
  letZ (zadd (zmul r.p nd.A) (zmul h nd.B)) fun f : ℤ => letZ (zsub (zmul h nd.B') (zmul r.p nd.A')) fun a : ℤ =>
  s5F f a c s fun s5 : ℤ => sinF f a c s fun S1 S2 S3 S4 : ℤ => polF nd.z3.re nd.z3.im s S1 S2 S3 S4 fun P0 P1 P2 P3 P4 : ℤ =>
  p5F nd.z3.re nd.z3.im s S1 S2 S3 S4 P0 P1 P2 P3 P4 s5 fun p5 : ℤ =>
  part5F nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im s S1 S2 S3 S4 s5 p5 r.c1 r.a1 r.a2 r.a3 r.b1 r.b2 r.b3 fun u : ℤ =>
  part5F nd.z6.re nd.z6.im nd.z12.re nd.z12.im nd.z18.re nd.z18.im s S1 S2 S3 S4 s5 p5 r.c2 r.a1' r.a2' r.a3' r.b1' r.b2' r.b3' fun v : ℤ =>
  modF 25640000000000 u v K
theorem wave5F_eq (nd : Bounds.Node) (r : FW) (K : ℕ → Bool) : wave5F nd r K = K (w5J nd r.toWave) := by
  have h2 : zml 2 r.q = 2 * r.q := zml_eq _ _
  rw [wave5F, pickF_eq, pickF_eq, cmF_eq]
  simp only [letZ_eq, zsub_eq, zadd_eq, zmul_eq, h2]
  rw [s5F_eq, sinF_eq]
  have hw : w5J nd r.toWave = (fun (S : SJ) (s5 : ℤ) => (fun p5 : ℤ => modB 25640000000000
      (part5J nd S s5 p5 r.c1 r.a1 r.a2 r.a3 r.b1 r.b2 r.b3) (part5J nd S s5 p5 r.c2 r.a1' r.a2' r.a3' r.b1' r.b2' r.b3'))
      (p5J nd.z3.re nd.z3.im S (polJ nd.z3.re nd.z3.im S) s5))
      (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A') (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re
        (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im)
      (s5J (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A') (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re
        (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im) := rfl
  rw [hw]
  clear hw
  have hs : (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im = (sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im).s0 := rfl
  generalize s5J (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A') (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im = s5 at *
  generalize sinJ (r.p * nd.A + (2 * r.q - r.p) * nd.B) ((2 * r.q - r.p) * nd.B' - r.p * nd.A')
    (CI.mul (pick nd.U r.p) (pick nd.V r.q)).re (CI.mul (pick nd.U r.p) (pick nd.V r.q)).im = S at *
  rw [hs, polF_eq, p5F_eq, part5F_eq, part5F_eq, modF_eq]
def sum5F (nd : Bounds.Node) (L : List (FW × ℕ)) : (ℕ → Bool) → Bool :=
  @List.rec (FW × ℕ) (fun _ => (ℕ → Bool) → Bool) (fun K => K 0)
    (fun x _ ih K => ih fun s : ℕ => wave5F nd x.1 fun n : ℕ => letN (Nat.add (Nat.mul x.2 n) s) K) L
theorem sum5F_eq (nd : Bounds.Node) (L : List (FW × ℕ)) : ∀ K : ℕ → Bool, sum5F nd L K = K (L.map fun x : FW × ℕ => x.2 * w5J nd x.1.toWave).sum := by
  induction L with
  | nil => exact fun K => rfl
  | cons x L ih =>
    intro K
    have h : sum5F nd (x :: L) K = sum5F nd L fun s : ℕ => wave5F nd x.1 fun n : ℕ => letN (Nat.add (Nat.mul x.2 n) s) K := rfl
    rw [h, ih, wave5F_eq, letN_eq, List.map_cons, List.sum_cons]
    rfl
def node5F (L : List (FW × ℕ)) (M C : ℕ) (n : ℤ × ℕ) : Bool :=
  mkF n.1 fun nd : Bounds.Node => andF (Nat.ble 3022314549036572936766 (zabs nd.z3.im))
    (letN (Nat.mul (Nat.mul n.2 n.2) M) fun e : ℕ => sum5F nd L fun s : ℕ => Nat.ble (Nat.add s e) C)
def all5F (L : List (FW × ℕ)) (M C : ℕ) (l : List (ℤ × ℕ)) : Bool :=
  @List.rec (ℤ × ℕ) (fun _ => Bool) true (fun n _ ih => andF (node5F L M C n) ih) l
theorem all5F_ok {L : List (FW × ℕ)} {M C : ℕ} {l : List (ℤ × ℕ)} (h : all5F L M C l = true) : ∀ n ∈ l, node5F L M C n = true := by
  induction l with
  | nil => exact fun n hn => absurd hn (List.not_mem_nil)
  | cons a l ih =>
    have h1 : all5F L M C (a :: l) = andF (node5F L M C a) (all5F L M C l) := rfl
    rw [h1, andF_eq, Bool.and_eq_true] at h
    intro n hn
    rcases List.mem_cons.1 hn with rfl | hn
    · exact h.1
    · exact ih h.2 n hn
def LineOK (x : FW × ℕ) : Prop := (RowOK x.1.toWave ∧ RowN x.1.toWave) ∧ wN 0 true x.1.toWave ≤ x.2
instance (x : FW × ℕ) : Decidable (LineOK x) := by unfold LineOK; infer_instance
theorem sum5_ge {N : Bounds.Node} (hN : NodeAp N t) (hs0 : 3022314549036572936766 ≤ N.z3.im.natAbs) (L : List (FW × ℕ)) (hL : ∀ x ∈ L, LineOK x) :
    wsum (gw 0 true) (L.map fun x : FW × ℕ => x.1.toWave) 5 t * 2 ^ 64 ≤ (((L.map fun x : FW × ℕ => x.2 * w5J N x.1.toWave).sum : ℕ) : ℝ) := by
  induction L with
  | nil => simp [wsum]
  | cons x L ih =>
    have h1 := ih fun y h => hL y (by simp [h])
    obtain ⟨⟨h2, h2'⟩, h3⟩ := hL x (by simp)
    have h4 := w5J_le hN hs0 h2 h2'
    have h5 : gw 0 true x.1.toWave * 2 ^ 24 ≤ (x.2 : ℝ) := (gw_le h2 0 true).trans (by exact_mod_cast h3)
    rw [List.map_cons, wsum_cons, List.map_cons, List.sum_cons]
    push_cast at h1 ⊢
    have h6 := mul_le_mul h5 h4 (by positivity) (Nat.cast_nonneg _)
    nlinarith
theorem node5F_ok {L : List (FW × ℕ)} (hL : ∀ x ∈ L, LineOK x) {M C : ℕ} {n : ℤ × ℕ} (hn : |((n.1 : ℤ) : ℝ) / 2 ^ 20| ≤ 39 / 10)
    (h : node5F L M C n = true) : wsum (gw 0 true) (L.map fun x : FW × ℕ => x.1.toWave) 5 ((n.1 : ℝ) / 2 ^ 20) * 2 ^ 64 + (n.2 : ℝ) ^ 2 * M ≤ C := by
  rw [node5F, mkF_eq, andF_eq, letN_eq, sum5F_eq, zabs_eq, Bool.and_eq_true] at h
  have h1 := sum5_ge (mkNode_ap n.1 hn) (Nat.le_of_ble_eq_true h.1) L hL
  have h2 := Nat.le_of_ble_eq_true h.2
  have h3 : (((L.map fun x : FW × ℕ => x.2 * w5J (mkNode n.1) x.1.toWave).sum : ℕ) : ℝ) + (n.2 : ℝ) * n.2 * M ≤ C := by exact_mod_cast h2
  nlinarith
theorem grid_of_nodes {T : List IntWave} {ns : List (ℤ × ℕ)} (hns : spans ns) {g : IntWave → ℝ} (hg : ∀ r ∈ T, 0 ≤ g r) {j m C : ℕ}
    (hnode : ∀ n ∈ ns, wsum g T j ((n.1 : ℝ) / 2 ^ 20) * 2 ^ 64 + (n.2 : ℝ) ^ 2 * m ≤ C) {M : ℝ} (hM' : M * 2 ^ 21 ≤ (m : ℝ))
    (hM : ∀ t : ℝ, wsum g T (j + 2) t ≤ M) (t : ℝ) : wsum g T j t * 2 ^ 64 ≤ (C : ℝ) := by
  obtain ⟨hch, a, b, l, rfl, ha, hlast, -, -⟩ := hns
  obtain ⟨y, hy, hty⟩ := (wsum_periodic g T j).exists_mem_Ico₀ Real.pi_pos t
  rw [hty]
  have hpi : π * 2 ^ 20 ≤ 3294199 := by
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  have hy0 : ((a.1 : ℤ) : ℝ) ≤ y * 2 ^ 20 := by
    have h1 : ((a.1 : ℤ) : ℝ) ≤ 0 := by exact_mod_cast ha
    have h2 : 0 ≤ y * 2 ^ 20 := mul_nonneg hy.1 (by positivity)
    linarith
  have hy1 : y * 2 ^ 20 ≤ ((((a :: b :: l).getLast (by simp)).1 : ℤ) : ℝ) := by
    have h1 : (3294199 : ℝ) ≤ ((((a :: b :: l).getLast (by simp)).1 : ℤ) : ℝ) := by exact_mod_cast hlast
    have h2 : y * 2 ^ 20 ≤ π * 2 ^ 20 := mul_le_mul_of_nonneg_right hy.2.le (by positivity)
    exact h2.trans (hpi.trans h1)
  obtain ⟨u, hu, v, hv, hux, hxv, huv, h1, h2⟩ := chain_cover (b :: l) a hch (y * 2 ^ 20) hy0 hy1 (by simp)
  have ku := hnode u hu
  have kv := hnode v hv
  have hM0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  set d : ℝ := (v.1 : ℝ) - u.1 with hd
  have hd0 : 0 < d := by
    have : (u.1 : ℝ) < v.1 := by exact_mod_cast huv
    rw [hd]; linarith
  have hdu : d ≤ u.2 := by rw [hd]; exact_mod_cast h1
  have hdv : d ≤ v.2 := by rw [hd]; exact_mod_cast h2
  have ku' : wsum g T j ((u.1 : ℝ) / 2 ^ 20) ≤ (C - d ^ 2 * m) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdu 2) hM0
    linarith
  have kv' : wsum g T j ((v.1 : ℝ) / 2 ^ 20) ≤ (C - d ^ 2 * m) / 2 ^ 64 := by
    rw [le_div_iff₀ (by positivity)]
    have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hd0.le hdv 2) hM0
    linarith
  have h20 : (0 : ℝ) < 2 ^ 20 := by positivity
  have h3 := wsum_between hg hM (a := (u.1 : ℝ) / 2 ^ 20) (b := (v.1 : ℝ) / 2 ^ 20) (x := y)
    (by rw [div_lt_div_iff_of_pos_right h20]; linarith) ku' kv' (by rw [div_le_iff₀ h20]; exact hux) (by rw [le_div_iff₀ h20]; exact hxv)
  have h4 : ((v.1 : ℝ) / 2 ^ 20 - (u.1 : ℝ) / 2 ^ 20) ^ 2 / 8 * M = d ^ 2 * (M * 2 ^ 21) / 2 ^ 64 := by
    rw [← sub_div, ← hd]
    ring
  rw [h4] at h3
  have h5 : d ^ 2 * (M * 2 ^ 21) ≤ d ^ 2 * m := mul_le_mul_of_nonneg_left hM' (sq_nonneg _)
  have h6 : wsum g T j y ≤ C / 2 ^ 64 := by
    refine h3.trans ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  rwa [le_div_iff₀ (by positivity)] at h6
theorem k50_of_check {T : List IntWave} {L : List (FW × ℕ)} {ns : List (ℤ × ℕ)} (hns : spans ns) (hLT : (L.map fun x : FW × ℕ => x.1.toWave) = T)
    (hL : ∀ x ∈ L, LineOK x) {M C : ℕ} (hok : ∀ n ∈ ns, node5F L M C n = true) (M70 : ℕ)
    (h70 : (T.map fun r => wN 0 true r * A8.apW r 7).sum ≤ M70 * 2 ^ 54) (hM : M70 * 2 ^ 21 ≤ M) {c : ℝ} (hC : (C : ℝ) ≤ c * 2 ^ 64) (t : ℝ) :
    derivSum ((T.map IntWave.toCoef).map changed) 5 0 t ≤ c := by
  have hT : ∀ r ∈ T, RowOK r ∧ RowN r := by
    intro r hr
    rw [← hLT] at hr
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hr
    exact (hL x hx).1
  rw [derivSum_changed_eq_wsum T fun r hr => (hT r hr).1]
  have hnode : ∀ n ∈ ns, wsum (gw 0 true) T 5 ((n.1 : ℝ) / 2 ^ 20) * 2 ^ 64 + (n.2 : ℝ) ^ 2 * M ≤ C := by
    intro n hn
    have hb : |((n.1 : ℤ) : ℝ) / 2 ^ 20| ≤ 39 / 10 := by
      obtain ⟨-, -, -, -, -, -, -, -, h5⟩ := hns
      have h6 : |((n.1 : ℤ) : ℝ)| ≤ 4000000 := by exact_mod_cast h5 n hn
      rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 ^ 20), div_le_iff₀ (by positivity)]
      exact h6.trans (by norm_num)
    have h := node5F_ok hL hb (hok n hn)
    rwa [hLT] at h
  have h7 : ∀ t : ℝ, wsum (gw 0 true) T (5 + 2) t ≤ (M70 : ℝ) := fun t => by
    have h1 : wsum (gw 0 true) T 7 t * 2 ^ 54 ≤ (M70 : ℝ) * 2 ^ 54 := (A8.apW_sum T hT 0 true 7 (by norm_num) t).trans (by exact_mod_cast h70)
    exact le_of_mul_le_mul_right h1 (by positivity)
  have h := grid_of_nodes hns (fun r hr => gw_nonneg (hT r hr).1 0 true) hnode (by exact_mod_cast hM) h7 t
  exact le_of_mul_le_mul_right (h.trans hC) (by positivity)
end
end E99Hoop.Slim.S04.FB_
end

section -- E99Hoop.Slim.S04.Tip5Geo
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04.Tip5
noncomputable section
namespace Geo_
theorem sideT_move (ws : List WaveCoef) (O v : R2d) (c φ δ B t : ℝ) :
    sideT ws O (c • e φ + v) δ B t = sideVal ws (O + rot t v + c • e (t + φ)) (t + δ) B := by
  rw [sideT, rot_add, rot_smul, rot_e, add_comm φ t, add_assoc O, add_comm (rot t v)]
theorem three_circ {α A₁ A₂ : ℝ} (hs : AngleShape α A₁ A₂ (π - A₁ - A₂)) (ws : List WaveCoef) (O v : R2d) (θ t : ℝ) :
    three ws O v (circR α) A₁ A₂ θ t = circSum (tablePhi ws) (O + rot t v) (t + θ + 2 * A₂) α A₁ (π - A₁ - A₂) := by
  obtain ⟨s1, s2, s3⟩ := hs.side
  obtain ⟨-, -, B1, C1⟩ := arccos_side s1.1 s1.2
  obtain ⟨-, -, B2, C2⟩ := arccos_side s2.1 s2.2
  obtain ⟨-, -, B3, C3⟩ := arccos_side s3.1 s3.2
  have m1 : t + θ + 2 * A₂ + 2 * (π - A₁ - A₂) + A₁ = t + (θ - A₁) + 2 * π := by ring
  have m2 : t + θ + 2 * A₂ + 2 * (π - A₁ - A₂) + 2 * A₁ + A₂ = t + (θ + A₂) + 2 * π := by ring
  have m3 : t + θ + 2 * A₂ + (π - A₁ - A₂) = t + (θ + π + A₂ - A₁) := by ring
  rw [circSum_sides ws _ _ α hs.2.2.2.2 B1 B2 B3 C1 C2 C3, m1, m2, m3, S18.side_per ws _ (circR α) _ _ B1 C1, S18.side_per ws _ (circR α) _ _ B2 C2]
  simp only [three, mY, mF, mX, dY, dF, dX, op, sideT_move]
  simp only [← add_assoc]
  ring
theorem circ_unit (ws : List WaveCoef) (O : R2d) (ω : ℝ) : circSum (tablePhi ws) O ω (π / 3) (π / 3) (π - π / 3 - π / 3) = 0 := by
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have h30 : √3 ≠ 0 := by positivity
  rw [circSum, circR_sixty, show π - π / 3 - π / 3 = π / 3 by ring]
  have h := tablePhi_unit_triangle ws (O + (1 / √3) • e ω) (ω + 5 * π / 6)
  have k : ∀ θ : ℝ, (1 / √3) • e θ + e (θ + 5 * π / 6) = (1 / √3) • e (θ + 2 * (π / 3)) := by
    intro θ
    have c1 : Real.cos (5 * π / 6) = -(√3 / 2) := by
      rw [show 5 * π / 6 = π - π / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
    have s1 : Real.sin (5 * π / 6) = 1 / 2 := by rw [show 5 * π / 6 = π - π / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
    have c2 : Real.cos (2 * (π / 3)) = -(1 / 2) := by
      rw [show 2 * (π / 3) = π - π / 3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three]
    have s2 : Real.sin (2 * (π / 3)) = √3 / 2 := by rw [show 2 * (π / 3) = π - π / 3 by ring, Real.sin_pi_sub, Real.sin_pi_div_three]
    have h4 : 1 / √3 = √3 / 3 := by
      rw [div_eq_div_iff h30 (by norm_num)]
      linarith
    rw [h4]
    apply ext2
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, c1, s1, c2, s2]
      linear_combination (Real.sin θ / 6) * h3
    · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, c1, s1, c2, s2]
      linear_combination (-Real.cos θ / 6) * h3
  have k1 : O + (1 / √3) • e ω + e (ω + 5 * π / 6) = O + (1 / √3) • e (ω + 2 * (π / 3)) := by rw [add_assoc, k]
  have k2 : O + (1 / √3) • e ω + e (ω + 5 * π / 6 + π / 3) = O + (1 / √3) • e (ω + 2 * (π / 3) + 2 * (π / 3)) := by
    have h5 := k (ω + 2 * (π / 3))
    have h6 := e_add_two_pi_div_three (ω + 5 * π / 6)
    have h7 : e (ω + 2 * (π / 3) + 5 * π / 6) = e (ω + 5 * π / 6 + π / 3) - e (ω + 5 * π / 6) := by
      rw [← h6]
      congr 1
      ring
    rw [← h5, ← k, h7]
    abel
  rw [k1, k2] at h
  linarith
theorem circ_zero (ws : List WaveCoef) (O : R2d) (ω : ℝ) : circSum (tablePhi ws) O ω (π / 6) (π / 6) (π - π / 6 - π / 6) = 0 := by
  rw [circSum, circR_thirty, one_smul, one_smul, one_smul, show π - π / 6 - π / 6 = 2 * π / 3 by ring]
  have h := tablePhi_rhomb_triangle ws (O + e (ω + 2 * (2 * π / 3))) (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3)
  have k1 : O + e (ω + 2 * (2 * π / 3)) + e (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3) = O + e (ω + 2 * (2 * π / 3) + 2 * (π / 6)) := by
    have h1 := e_add_two_pi_div_three (ω + 2 * (2 * π / 3))
    rw [show ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3 = ω + 2 * (2 * π / 3) + π / 3 + π / 3 by ring, h1,
      show ω + 2 * (2 * π / 3) + 2 * (π / 6) = ω + 2 * (2 * π / 3) + π / 3 by ring]
    abel
  have k2 : O + e (ω + 2 * (2 * π / 3) + 2 * (π / 6)) + e (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3 + π / 3) = O + e ω := by
    have h1 := e_add_two_pi_div_three (ω + 2 * (2 * π / 3) + 2 * (π / 6))
    have h2 : e (ω + 2 * (2 * π / 3) + 2 * (π / 6) + π / 3) = e ω := by
      rw [← e_add_two_pi ω]
      congr 1
      ring
    rw [h1, h2]
    abel
  rw [k1, k2] at h
  linarith
theorem norm_e_sub_le (α β : ℝ) : ‖e α - e β‖ ≤ |α - β| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, norm_sub_sq_real, norm_e, norm_e, inner_e_e]
  have := Real.one_sub_sq_div_two_le_cos (x := α - β)
  linarith
theorem mY_apex (R A θ : ℝ) : mY R A θ = R • e θ + (R * Real.sin A) • e (dY A θ) := by
  have h := Real.sin_sq_add_cos_sq A
  rw [mY, dY]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination (R * Real.cos θ) * h
  · simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.cos_add, Real.sin_add, Real.cos_pi_div_two, Real.sin_pi_div_two]
    linear_combination (R * Real.sin θ) * h
theorem mX_apex (R A θ : ℝ) : mX R A θ = R • e θ - (R * Real.sin A) • e (dX A θ) := by
  have h := Real.sin_sq_add_cos_sq A
  rw [mX, dX]
  apply ext2
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    linear_combination (R * Real.cos θ) * h
  · simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.sin_add, Real.cos_sub, Real.sin_sub, Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    linear_combination (R * Real.sin θ) * h
theorem mF_apex (R A₁ A₂ θ : ℝ) :
    mF R A₁ A₂ θ = R • e θ + (R * Real.sin A₂) • e (dY A₂ θ) - (R * Real.sin A₁) • e (dX A₁ θ) := by
  have h1 := Real.sin_sq_add_cos_sq A₁
  have h2 := Real.sin_sq_add_cos_sq A₂
  rw [mF, dY, dX]
  apply ext2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
    linear_combination (R * (Real.cos θ * Real.cos A₂ ^ 2 - Real.sin θ * Real.cos A₂ * Real.sin A₂)) * h1 +
      (R * (Real.cos θ * (1 - Real.sin A₁ ^ 2) + Real.sin θ * Real.cos A₁ * Real.sin A₁)) * h2
  · simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, e_one_coord, Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
      Real.cos_pi_div_two, Real.sin_pi_div_two, Real.cos_pi, Real.sin_pi]
    linear_combination (R * (Real.sin θ * Real.cos A₂ ^ 2 + Real.cos θ * Real.cos A₂ * Real.sin A₂)) * h1 +
      (R * (Real.sin θ * (1 - Real.sin A₁ ^ 2) - Real.cos θ * Real.cos A₁ * Real.sin A₁)) * h2
theorem dist_seg (r d d' : ℝ) : 2 * ‖r • e d - (1 / 2 : ℝ) • e d'‖ ≤ |2 * r - 1| + |d - d'| := by
  have h1 : r • e d - (1 / 2 : ℝ) • e d' = (r - 1 / 2) • e d + (1 / 2 : ℝ) • (e d - e d') := by
    rw [sub_smul, smul_sub]
    abel
  have h2 := norm_add_le ((r - 1 / 2) • e d) ((1 / 2 : ℝ) • (e d - e d'))
  have h3 : ‖(1 / 2 : ℝ) • (e d - e d')‖ = 1 / 2 * ‖e d - e d'‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
  have h4 : |2 * r - 1| = 2 * |r - 1 / 2| := by
    rw [show 2 * r - 1 = 2 * (r - 1 / 2) by ring, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  rw [h3, norm_e_mul] at h2
  rw [h1, h4]
  linarith [norm_e_sub_le d d']
theorem nY {R₀ α₀ : ℝ} (h₀ : R₀ * Real.sin α₀ = 1 / 2) (R A θ : ℝ) :
    2 * ‖mY R A 0 - (mY R₀ α₀ θ + (R • e 0 - R₀ • e θ))‖ ≤ |2 * (R * Real.sin A) - 1| + |dY A 0 - dY α₀ θ| := by
  have h : mY R A 0 - (mY R₀ α₀ θ + (R • e 0 - R₀ • e θ)) = (R * Real.sin A) • e (dY A 0) - (1 / 2 : ℝ) • e (dY α₀ θ) := by
    rw [mY_apex, mY_apex, h₀]
    abel
  rw [h]
  exact dist_seg _ _ _
theorem nX {R₀ α₀ : ℝ} (h₀ : R₀ * Real.sin α₀ = 1 / 2) (R A θ : ℝ) :
    2 * ‖mX R A 0 - (mX R₀ α₀ θ + (R • e 0 - R₀ • e θ))‖ ≤ |2 * (R * Real.sin A) - 1| + |dX A 0 - dX α₀ θ| := by
  have h : mX R A 0 - (mX R₀ α₀ θ + (R • e 0 - R₀ • e θ)) = (1 / 2 : ℝ) • e (dX α₀ θ) - (R * Real.sin A) • e (dX A 0) := by
    rw [mX_apex, mX_apex, h₀]
    abel
  rw [h, norm_sub_rev]
  exact dist_seg _ _ _
theorem nF {R₀ α₀ : ℝ} (h₀ : R₀ * Real.sin α₀ = 1 / 2) (R A₁ A₂ θ : ℝ) :
    2 * ‖mF R A₁ A₂ 0 - (mF R₀ α₀ α₀ θ + (R • e 0 - R₀ • e θ))‖ ≤
      (|2 * (R * Real.sin A₂) - 1| + |dY A₂ 0 - dY α₀ θ|) + (|2 * (R * Real.sin A₁) - 1| + |dX A₁ 0 - dX α₀ θ|) := by
  have h : mF R A₁ A₂ 0 - (mF R₀ α₀ α₀ θ + (R • e 0 - R₀ • e θ)) = ((R * Real.sin A₂) • e (dY A₂ 0) - (1 / 2 : ℝ) • e (dY α₀ θ)) -
      ((R * Real.sin A₁) • e (dX A₁ 0) - (1 / 2 : ℝ) • e (dX α₀ θ)) := by
    rw [mF_apex, mF_apex, h₀]
    abel
  rw [h]
  have h1 := norm_sub_le ((R * Real.sin A₂) • e (dY A₂ 0) - (1 / 2 : ℝ) • e (dY α₀ θ)) ((R * Real.sin A₁) • e (dX A₁ 0) - (1 / 2 : ℝ) • e (dX α₀ θ))
  linarith [dist_seg (R * Real.sin A₂) (dY A₂ 0) (dY α₀ θ), dist_seg (R * Real.sin A₁) (dX A₁ 0) (dX α₀ θ)]
theorem v_norm {R₀ : ℝ} (h₀ : 0 ≤ R₀) (R θ : ℝ) : ‖R • e 0 - R₀ • e θ‖ ≤ |R - R₀| + R₀ * |θ| := by
  have h1 : R • e 0 - R₀ • e θ = (R - R₀) • e 0 + R₀ • (e 0 - e θ) := by
    rw [sub_smul, smul_sub]
    abel
  have h2 := norm_add_le ((R - R₀) • e 0) (R₀ • (e 0 - e θ))
  have h3 : ‖R₀ • (e 0 - e θ)‖ = R₀ * ‖e 0 - e θ‖ := by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg h₀]
  have h4 := norm_e_sub_le 0 θ
  rw [zero_sub, abs_neg] at h4
  have h5 := mul_le_mul_of_nonneg_left h4 h₀
  rw [h3, norm_e_mul] at h2
  rw [h1]
  linarith
theorem op_at {R α : ℝ} (h : R * Real.sin α = 1 / 2) : op R α = π / 3 := by
  rw [op, h, ← Real.cos_pi_div_three, Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])]
theorem op_far {R α : ℝ} (h : R * Real.sin α = 1 / 2) (h0 : 0 ≤ α) (h1 : α ≤ π) : op R (π - α - α) = α := by
  have h2 : R * Real.sin (π - α - α) = Real.cos α := by
    rw [show π - α - α = π - 2 * α by ring, Real.sin_pi_sub, Real.sin_two_mul]
    linear_combination (2 * Real.cos α) * h
  rw [op, h2, Real.arccos_cos h0 h1]
theorem sin_ge {α A : ℝ} (h0 : 0 ≤ α) (hA : α ≤ A) (hA' : A ≤ π - α) : Real.sin α ≤ Real.sin A := by
  have hpi := Real.pi_pos
  rcases le_total A (π / 2) with h | h
  · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) h hA
  · rw [← Real.sin_pi_sub A]
    exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
theorem arc1_le {R κ A : ℝ} (h0 : 0 < R) (h1 : R < 1) (hκ : 0 ≤ κ) (h : (R * Real.cos A) ^ 2 ≤ κ ^ 2 * (1 - (R * Real.sin A) ^ 2)) :
    |S18.arc1 R A| ≤ κ := by
  have hp : 0 < 1 - (R * Real.sin A) ^ 2 := S18.aco_pos h0 h1 A
  have hq := Real.sqrt_pos.2 hp
  have h2 : |R * Real.cos A| ≤ κ * √(1 - (R * Real.sin A) ^ 2) := by
    refine abs_le_of_sq_le_sq ?_ (mul_nonneg hκ hq.le)
    rw [mul_pow κ, Real.sq_sqrt hp.le]
    exact h
  have h3 : S18.arc1 R A = -(R * Real.cos A / √(1 - (R * Real.sin A) ^ 2)) := rfl
  rw [h3, abs_neg, abs_div, abs_of_pos hq, div_le_iff₀ hq]
  exact h2
theorem op_lip {R κ lo hi x y : ℝ} (h0 : 0 < R) (h1 : R < 1) (hκ : 0 ≤ κ)
    (h : ∀ A : ℝ, lo ≤ A → A ≤ hi → (R * Real.cos A) ^ 2 ≤ κ ^ 2 * (1 - (R * Real.sin A) ^ 2)) (hx : lo ≤ x ∧ x ≤ hi) (hy : lo ≤ y ∧ y ≤ hi) :
    |op R x - op R y| ≤ κ * |x - y| := by
  have k := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := fun A : ℝ => Real.arccos (R * Real.sin A)) (f' := S18.arc1 R) (C := κ)
    (s := Set.Icc lo hi) (x := y) (y := x) (fun z _ => ((S18.arcStmt R h0 h1).d1 z).hasDerivWithinAt)
    (fun z hz => by rw [Real.norm_eq_abs]; exact arc1_le h0 h1 hκ (h z hz.1 hz.2)) (convex_Icc lo hi) hy hx
  simp only [Real.norm_eq_abs] at k
  exact k
theorem op_one {A : ℝ} (h0 : 0 ≤ A) (h1 : A ≤ π) : op 1 A = |π / 2 - A| := by
  have hpi := Real.pi_pos
  have h2 : |π / 2 - A| ≤ π := abs_le.2 ⟨by linarith, by linarith⟩
  rw [op, one_mul, ← Real.cos_pi_div_two_sub, ← Real.cos_abs (π / 2 - A), Real.arccos_cos (abs_nonneg _) h2]
theorem op_one_lip {x y : ℝ} (hx : 0 ≤ x ∧ x ≤ π) (hy : 0 ≤ y ∧ y ≤ π) : |op 1 x - op 1 y| ≤ |x - y| := by
  rw [op_one hx.1 hx.2, op_one hy.1 hy.2]
  have h1 := abs_sub_abs_le_abs_sub (π / 2 - x) (π / 2 - y)
  have h2 := abs_sub_abs_le_abs_sub (π / 2 - y) (π / 2 - x)
  rw [show π / 2 - x - (π / 2 - y) = -(x - y) by ring, abs_neg] at h1
  rw [show π / 2 - y - (π / 2 - x) = x - y by ring] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩
theorem lip_one {R α x y : ℝ} (h0 : 0 < R) (h1 : R ≤ 1) (hα : 0 ≤ α) (hx : α ≤ x ∧ x ≤ π - α) (hy : α ≤ y ∧ y ≤ π - α) :
    |op R x - op R y| ≤ |x - y| := by
  rcases h1.lt_or_eq with h1 | rfl
  · have h5 : ∀ A : ℝ, α ≤ A → A ≤ π - α → (R * Real.cos A) ^ 2 ≤ 1 ^ 2 * (1 - (R * Real.sin A) ^ 2) := by
      intro A _ _
      have h2 := Real.sin_sq_add_cos_sq A
      have h3 : (R * Real.cos A) ^ 2 + (R * Real.sin A) ^ 2 = R ^ 2 := by linear_combination R ^ 2 * h2
      have h4 : R ^ 2 ≤ 1 := by nlinarith
      linarith
    have k := op_lip h0 h1 zero_le_one h5 hx hy
    rwa [one_mul] at k
  · exact op_one_lip ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
theorem lip_half {R α x y : ℝ} (h0 : 0 < R) (h1 : R ^ 2 ≤ 7 / 16) (hs : R * Real.sin α = 1 / 2) (hα : 0 ≤ α) (hx : α ≤ x ∧ x ≤ π - α)
    (hy : α ≤ y ∧ y ≤ π - α) : |op R x - op R y| ≤ 1 / 2 * |x - y| := by
  refine op_lip (lo := α) (hi := π - α) h0 (by nlinarith) (by norm_num) (fun A ha hb => ?_) hx hy
  have h2 := Real.sin_sq_add_cos_sq A
  have h3 : (R * Real.cos A) ^ 2 + (R * Real.sin A) ^ 2 = R ^ 2 := by linear_combination R ^ 2 * h2
  have h4 := mul_le_mul_of_nonneg_left (sin_ge hα ha hb) h0.le
  rw [hs] at h4
  have h5 : 1 / 4 ≤ (R * Real.sin A) ^ 2 := by nlinarith
  linarith
theorem nsq (x φ c ψ : ℝ) : ‖x • e φ + c • e ψ‖ ^ 2 = x ^ 2 + c ^ 2 + 2 * x * c * Real.cos (φ - ψ) := by
  rw [norm_sq_eq, Real.cos_sub]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e_zero_coord, e_one_coord]
  linear_combination x ^ 2 * Real.sin_sq_add_cos_sq φ + c ^ 2 * Real.sin_sq_add_cos_sq ψ
theorem stepR {x φ c ψ P : ℝ} (hP : 0 ≤ P) (h : 4 * (x ^ 2 + c ^ 2 + 2 * x * c * Real.cos (φ - ψ)) ≤ P ^ 2) : 2 * ‖x • e φ + c • e ψ‖ ≤ P := by
  refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ hP)
  rw [mul_pow, nsq]
  linarith
theorem rad_of {x φ B P Q : ℝ} (hP : 0 ≤ P) (hQ : 0 ≤ Q) (h1 : 4 * (x ^ 2 + 1 / 4 - x * Real.sin B) ≤ P ^ 2)
    (h2 : 4 * (x ^ 2 + 1 / 4 + x * Real.sin B) ≤ Q ^ 2) : Rad (x • e φ) (φ + π / 2) B P Q := by
  have c1 : Real.cos (φ - (φ + π / 2 - B)) = Real.sin B := by
    rw [show φ - (φ + π / 2 - B) = -(π / 2 - B) by ring, Real.cos_neg, Real.cos_pi_div_two_sub]
  have c2 : Real.cos (φ - (φ + π / 2 + B)) = -Real.sin B := by
    rw [show φ - (φ + π / 2 + B) = -(B + π / 2) by ring, Real.cos_neg, Real.cos_add_pi_div_two]
  have m : ∀ ψ : ℝ, x • e φ - (1 / 2 : ℝ) • e ψ = x • e φ + (-(1 / 2 : ℝ)) • e ψ := fun ψ => by rw [neg_smul, sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [m]
    exact stepR hP (by rw [c1]; linarith)
  · exact stepR hQ (by rw [c1]; linarith)
  · rw [m]
    exact stepR hQ (by rw [c2]; linarith)
  · exact stepR hP (by rw [c2]; linarith)
theorem rad_shift {m v : R2d} {δ B P Q P' Q' ε : ℝ} (h : Rad m δ B P Q) (hv : 2 * ‖v‖ ≤ ε) (hP : P + ε ≤ P') (hQ : Q + ε ≤ Q') :
    Rad (m + v) δ B P' Q' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have k1 : ∀ w : R2d, ‖m + v - w‖ ≤ ‖m - w‖ + ‖v‖ := fun w => by
    rw [show m + v - w = m - w + v by abel]
    exact norm_add_le _ _
  have k2 : ∀ w : R2d, ‖m + v + w‖ ≤ ‖m + w‖ + ‖v‖ := fun w => by
    rw [show m + v + w = m + w + v by abel]
    exact norm_add_le _ _
  refine ⟨?_, ?_, ?_, ?_⟩
  · linarith [k1 ((1 / 2 : ℝ) • e (δ - B))]
  · linarith [k2 ((1 / 2 : ℝ) • e (δ - B))]
  · linarith [k1 ((1 / 2 : ℝ) • e (δ + B))]
  · linarith [k2 ((1 / 2 : ℝ) • e (δ + B))]
theorem rad_facts {R A : ℝ} (h0 : 1 / 2 ≤ R * Real.sin A) (h1 : R * Real.sin A ≤ 1) (hR : R ^ 2 ≤ 1) :
    0 ≤ Real.sin (op R A) ∧ Real.sin (op R A) ^ 2 ≤ 3 / 4 ∧ (R * Real.cos A) ^ 2 ≤ R ^ 2 - 1 / 4 ∧ (R * Real.cos A) ^ 2 ≤ Real.sin (op R A) ^ 2 := by
  obtain ⟨b0, -, -, hc⟩ := arccos_side h0 h1
  have e1 : (R * Real.cos A) ^ 2 = R ^ 2 - (R * Real.sin A) ^ 2 := by linear_combination R ^ 2 * Real.sin_sq_add_cos_sq A
  have e2 := Real.sin_sq_add_cos_sq (op R A)
  have e3 : Real.cos (op R A) = R * Real.sin A := hc
  rw [e3] at e2
  have e4 : 1 / 4 ≤ (R * Real.sin A) ^ 2 := by nlinarith
  exact ⟨Real.sin_nonneg_of_nonneg_of_le_pi b0 (Real.arccos_le_pi _), by linarith, by linarith, by linarith⟩
theorem radPos {R A P Q : ℝ} (φ : ℝ) (h0 : 1 / 2 ≤ R * Real.sin A) (h1 : R * Real.sin A ≤ 1) (hR : R ^ 2 ≤ 1) (hx : 0 ≤ R * Real.cos A) (hP : 1 ≤ P)
    (hQ : 0 ≤ Q) (hq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ R ^ 2 - 1 / 4 → y ^ 2 ≤ 3 / 4 → 4 * (x ^ 2 + 1 / 4 + x * y) ≤ Q ^ 2) :
    Rad ((R * Real.cos A) • e φ) (φ + π / 2) (op R A) P Q := by
  obtain ⟨f0, f1, f2, f3⟩ := rad_facts h0 h1 hR
  have f4 := (le_abs_self _).trans (abs_le_of_sq_le_sq f3 f0)
  refine rad_of (by linarith) hQ ?_ (hq _ _ hx f0 f2 f1)
  have f5 := mul_le_mul_of_nonneg_left f4 hx
  have f6 : 1 ≤ P ^ 2 := by nlinarith
  have f7 : (R * Real.cos A) ^ 2 = R * Real.cos A * (R * Real.cos A) := sq _
  linarith
theorem radNeg {R A P Q : ℝ} (φ : ℝ) (h0 : 1 / 2 ≤ R * Real.sin A) (h1 : R * Real.sin A ≤ 1) (hR : R ^ 2 ≤ 1) (hx : R * Real.cos A ≤ 0) (hP : 1 ≤ P)
    (hQ : 0 ≤ Q) (hq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ R ^ 2 - 1 / 4 → y ^ 2 ≤ 3 / 4 → 4 * (x ^ 2 + 1 / 4 + x * y) ≤ Q ^ 2) :
    Rad ((R * Real.cos A) • e φ) (φ + π / 2) (op R A) Q P := by
  obtain ⟨f0, f1, f2, f3⟩ := rad_facts h0 h1 hR
  have f4 := (neg_le_abs _).trans (abs_le_of_sq_le_sq f3 f0)
  have hx' : 0 ≤ -(R * Real.cos A) := by linarith
  have k := hq (-(R * Real.cos A)) _ hx' f0 (by rw [neg_sq]; exact f2) f1
  rw [neg_sq] at k
  refine rad_of hQ (by linarith) (by linarith) ?_
  have f5 := mul_le_mul_of_nonneg_left f4 hx'
  have f6 : 1 ≤ P ^ 2 := by nlinarith
  have f7 : (R * Real.cos A) ^ 2 = -(R * Real.cos A) * -(R * Real.cos A) := by ring
  linarith
theorem circR_mul {α : ℝ} (h : Real.sin α ≠ 0) : circR α * Real.sin α = 1 / 2 := by
  rw [circR]
  field_simp
theorem tipU_mul : circR (π / 3) * Real.sin (π / 3) = 1 / 2 := circR_mul (by rw [Real.sin_pi_div_three]; positivity)
theorem tipZ_mul : circR (π / 6) * Real.sin (π / 6) = 1 / 2 := circR_mul (by rw [Real.sin_pi_div_six]; norm_num)
theorem r_mul : circR (π / 3) * √3 = 1 := by
  have h := tipU_mul
  rw [Real.sin_pi_div_three] at h
  linarith
theorem r_sq : circR (π / 3) ^ 2 = 1 / 3 := by
  rw [circR_sixty, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
theorem tipU {A : ℝ} (hA : A = π / 3) (φ : ℝ) :
    Rad ((circR (π / 3) * Real.cos A) • e φ) (φ + π / 2) (op (circR (π / 3)) A) (289 / 500) (191 / 125) := by
  rw [hA, op_at tipU_mul]
  have h1 := r_mul
  have h2 := r_sq
  refine rad_of (by norm_num) (by norm_num) ?_ ?_
  · rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith
  · rw [Real.cos_pi_div_three, Real.sin_pi_div_three]
    nlinarith
theorem tipZ (φ : ℝ) :
    Rad ((circR (π / 6) * Real.cos (π / 6)) • e φ) (φ + π / 2) (op (circR (π / 6)) (π / 6)) 1 (1323 / 500) := by
  rw [op_at tipZ_mul, circR_thirty, one_mul]
  have h3 : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine rad_of (by norm_num) (by norm_num) ?_ ?_
  · rw [Real.cos_pi_div_six, Real.sin_pi_div_three]
    nlinarith
  · rw [Real.cos_pi_div_six, Real.sin_pi_div_three]
    nlinarith
theorem tipZF (φ : ℝ) :
    Rad ((circR (π / 6) * Real.cos (π - π / 6 - π / 6)) • e φ) (φ + π / 2) (op (circR (π / 6)) (π - π / 6 - π / 6)) (1323 / 500) 1 := by
  have hpi := Real.pi_pos
  rw [op_far tipZ_mul (by positivity) (by linarith), circR_thirty, one_mul, show π - π / 6 - π / 6 = π - π / 3 by ring, Real.cos_pi_sub,
    Real.cos_pi_div_three]
  refine rad_of (by norm_num) (by norm_num) ?_ ?_
  · rw [Real.sin_pi_div_six]
    norm_num
  · rw [Real.sin_pi_div_six]
    norm_num
theorem chord_le {R α b c : ℝ} (hR : 0 < R) (hs : R * Real.sin α = 1 / 2) (hα : 0 ≤ α) (hα' : α ≤ π / 2) (hb : 0 ≤ b) (hb' : α + b ≤ π - α)
    (hc : 2 * (R * Real.cos α) ≤ c) : |2 * (R * Real.sin (α + b)) - 1| ≤ c * b := by
  have hpi := Real.pi_pos
  have h1 := mul_le_mul_of_nonneg_left (sin_ge hα (by linarith : α ≤ α + b) hb') hR.le
  rw [hs] at h1
  have s0 : 0 ≤ Real.sin α := Real.sin_nonneg_of_nonneg_of_le_pi hα (by linarith)
  have c0 : 0 ≤ Real.cos α := Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) hα'
  have h2 : Real.sin (α + b) ≤ Real.sin α + Real.cos α * b := by
    rw [Real.sin_add]
    have h3 := mul_le_mul_of_nonneg_left (Real.cos_le_one b) s0
    have h4 := mul_le_mul_of_nonneg_left (Real.sin_le hb) c0
    linarith
  have h5 := mul_le_mul_of_nonneg_left h2 hR.le
  have h6 : R * (Real.sin α + Real.cos α * b) = 1 / 2 + R * Real.cos α * b := by rw [mul_add, hs]; ring
  have h7 := mul_le_mul_of_nonneg_right hc hb
  rw [abs_of_nonneg (by linarith)]
  linarith
theorem near_core {Z₁ Z₂ α₀ α b₁ b₂ c D β₁ β₂ β₃ U W : ℝ} (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂)))
    (h₀ : circR α₀ * Real.sin α₀ = 1 / 2) (hc : 2 * (circR α * Real.cos α) ≤ c) (hD : |α - α₀ + (b₁ + b₂) / 2| ≤ D)
    (hB2 : |op (circR α) (α + b₂) - op (circR α₀) α₀| ≤ β₂) (hB1 : |op (circR α) (α + b₁) - op (circR α₀) α₀| ≤ β₁)
    (hB3 : |op (circR α) (π - (α + b₁) - (α + b₂)) - op (circR α₀) (π - α₀ - α₀)| ≤ β₃)
    (rY : Rad (mY (circR α) (α + b₂) 0) (dY (α + b₂) 0) (op (circR α) (α + b₂)) Z₁ Z₂ ∧
      Rad (mY (circR α₀) α₀ ((b₂ - b₁) / 2) + (circR α • e 0 - circR α₀ • e ((b₂ - b₁) / 2))) (dY α₀ ((b₂ - b₁) / 2)) (op (circR α₀) α₀) Z₁ Z₂)
    (rX : Rad (mX (circR α) (α + b₁) 0) (dX (α + b₁) 0) (op (circR α) (α + b₁)) Z₁ Z₂ ∧
      Rad (mX (circR α₀) α₀ ((b₂ - b₁) / 2) + (circR α • e 0 - circR α₀ • e ((b₂ - b₁) / 2))) (dX α₀ ((b₂ - b₁) / 2)) (op (circR α₀) α₀) Z₁ Z₂)
    (rF : (Rad (mF (circR α) (α + b₁) (α + b₂) 0) (dF (α + b₁) (α + b₂) 0) (op (circR α) (π - (α + b₁) - (α + b₂))) Z₁ Z₂ ∧
        Rad (mF (circR α₀) α₀ α₀ ((b₂ - b₁) / 2) + (circR α • e 0 - circR α₀ • e ((b₂ - b₁) / 2))) (dF α₀ α₀ ((b₂ - b₁) / 2))
          (op (circR α₀) (π - α₀ - α₀)) Z₁ Z₂) ∨
      (Rad (mF (circR α) (α + b₁) (α + b₂) 0) (dF (α + b₁) (α + b₂) 0) (op (circR α) (π - (α + b₁) - (α + b₂))) Z₂ Z₁ ∧
        Rad (mF (circR α₀) α₀ α₀ ((b₂ - b₁) / 2) + (circR α • e 0 - circR α₀ • e ((b₂ - b₁) / 2))) (dF α₀ α₀ ((b₂ - b₁) / 2))
          (op (circR α₀) (π - α₀ - α₀)) Z₂ Z₁))
    (hU : 2 * D + β₁ + β₂ + β₃ + (b₁ + b₂) / 2 ≤ U) (hW : 6 * D + β₁ + β₂ + β₃ + (b₁ + b₂) / 2 + 2 * (c * (b₁ + b₂)) ≤ W) :
    TipNear Z₁ Z₂ α₀ α b₁ b₂ U W := by
  have hpi := Real.pi_pos
  obtain ⟨hα, -, hR, -, hRs, -⟩ := h.basic
  obtain ⟨g0, g1, g2, g3, -⟩ := id h
  have hs : circR α * Real.sin α = 1 / 2 := by linarith
  have x2 : |2 * (circR α * Real.sin (α + b₂)) - 1| ≤ c * b₂ := chord_le hR hs (by linarith) (by linarith) (by linarith) (by linarith) hc
  have x1 : |2 * (circR α * Real.sin (α + b₁)) - 1| ≤ c * b₁ := chord_le hR hs (by linarith) (by linarith) (by linarith) (by linarith) hc
  have d2 : |dY (α + b₂) 0 - dY α₀ ((b₂ - b₁) / 2)| ≤ D := by
    rw [dY, dY, show 0 + (α + b₂) + π / 2 - ((b₂ - b₁) / 2 + α₀ + π / 2) = α - α₀ + (b₁ + b₂) / 2 by ring]
    exact hD
  have d1 : |dX (α + b₁) 0 - dX α₀ ((b₂ - b₁) / 2)| ≤ D := by
    rw [dX, dX, show 0 - (α + b₁) + π / 2 - ((b₂ - b₁) / 2 - α₀ + π / 2) = -(α - α₀ + (b₁ + b₂) / 2) by ring, abs_neg]
    exact hD
  have d3 : |dF (α + b₁) (α + b₂) 0 - dF α₀ α₀ ((b₂ - b₁) / 2)| ≤ (b₁ + b₂) / 2 := by
    rw [dF, dF, show 0 + π + (α + b₂) - (α + b₁) + π / 2 - ((b₂ - b₁) / 2 + π + α₀ - α₀ + π / 2) = (b₂ - b₁) / 2 by ring]
    exact abs_le.2 ⟨by linarith, by linarith⟩
  have n2 := nY h₀ (circR α) (α + b₂) ((b₂ - b₁) / 2)
  have n1 := nX h₀ (circR α) (α + b₁) ((b₂ - b₁) / 2)
  have n3 := nF h₀ (circR α) (α + b₁) (α + b₂) ((b₂ - b₁) / 2)
  refine ⟨(b₂ - b₁) / 2, circR α • e 0 - circR α₀ • e ((b₂ - b₁) / 2), D + β₂, (b₁ + b₂) / 2 + β₃, D + β₁, c * b₂ + D + (D + β₂),
    c * b₁ + c * b₂ + 2 * D + ((b₁ + b₂) / 2 + β₃), c * b₁ + D + (D + β₁), ⟨?_, ?_, Or.inl rY⟩, ⟨?_, ?_, rF⟩, ⟨?_, ?_, Or.inl rX⟩, ?_, ?_⟩
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith
end Geo_
open Geo_
theorem three_shape (ws : List WaveCoef) (O : R2d) {α b₁ b₂ : ℝ} (t : ℝ) (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂))) :
    fL ws O α t (2 * b₁) (2 * b₂) = three ws O 0 (circR α) (α + b₁) (α + b₂) 0 t - excess α (α + b₁) (α + b₂) := by
  have h1 := S18.flStmt ws O α b₁ b₂ t h
  have e1 : O + rot t 0 = O := by simp [rot]
  have e2 : t + 0 + 2 * (α + b₂) = t + 2 * α + 2 * b₂ := by ring
  rw [h1, three_circ h, e1, e2]
theorem three_tip_unit (ws : List WaveCoef) (O v : R2d) (θ t : ℝ) : three ws O v (circR (π / 3)) (π / 3) (π / 3) θ t = 0 := by
  have hpi := Real.pi_pos
  have h : AngleShape (π / 3) (π / 3) (π / 3) (π - π / 3 - π / 3) := ⟨by linarith, le_rfl, le_rfl, by linarith, by ring⟩
  rw [three_circ h]
  exact circ_unit ws _ _
theorem three_tip_zero (ws : List WaveCoef) (O v : R2d) (θ t : ℝ) : three ws O v (circR (π / 6)) (π / 6) (π / 6) θ t = 0 := by
  have hpi := Real.pi_pos
  have h : AngleShape (π / 6) (π / 6) (π / 6) (π - π / 6 - π / 6) := ⟨le_rfl, le_rfl, le_rfl, by linarith, by ring⟩
  rw [three_circ h]
  exact circ_zero ws _ _
theorem near_zero {α b₁ b₂ : ℝ} (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂))) (hα : α ≤ π / 6 + π / 180)
    (hs : b₁ + b₂ ≤ π / 180) :
    TipNear (27 / 25) (273 / 100) (π / 6) α b₁ b₂ (3 * (α - π / 6) + 7 / 2 * (b₁ + b₂)) (7 * (α - π / 6) + 9 * (b₁ + b₂)) := by
  have hpi := Real.pi_pos
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨hα3, -, hR, hR1, hRs, -⟩ := h.basic
  obtain ⟨s1, s2, s3⟩ := h.side
  obtain ⟨g0, g1, g2, g3, -⟩ := id h
  have b1 : 0 ≤ b₁ := by linarith
  have b2 : 0 ≤ b₂ := by linarith
  have hsα : circR α * Real.sin α = 1 / 2 := by linarith
  have hR2 : circR α ^ 2 ≤ 1 := by nlinarith
  have hR3 : 9704 / 10000 ≤ circR α := by
    have k1 : Real.sin α ≤ 5152 / 10000 := by
      have k2 : Real.sin α = 1 / 2 * Real.cos (α - π / 6) + √3 / 2 * Real.sin (α - π / 6) := by
        rw [← Real.sin_pi_div_six, ← Real.cos_pi_div_six, ← Real.sin_add]
        congr 1
        ring
      have k3 := Real.cos_le_one (α - π / 6)
      have k4 := Real.sin_le (by linarith : 0 ≤ α - π / 6)
      have k5 : √3 ≤ 17321 / 10000 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      have k6 := Real.sqrt_nonneg 3
      have k7 := mul_le_mul_of_nonneg_left k4 k6
      have k8 := mul_le_mul k5 (by linarith : α - π / 6 ≤ 17454 / 1000000) (by linarith) (by norm_num : (0 : ℝ) ≤ 17321 / 10000)
      linarith
    have k9 := mul_le_mul_of_nonneg_left k1 hR.le
    linarith
  have hθ : |(b₂ - b₁) / 2| ≤ π / 360 := abs_le.2 ⟨by linarith, by linarith⟩
  have hv : 2 * ‖circR α • e 0 - circR (π / 6) • e ((b₂ - b₁) / 2)‖ ≤ 2 / 25 := by
    have k := v_norm (R₀ := circR (π / 6)) (by rw [circR_thirty]; norm_num) (circR α) ((b₂ - b₁) / 2)
    have k1 : |circR α - circR (π / 6)| ≤ 296 / 10000 := by
      rw [circR_thirty]
      exact abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : circR (π / 6) * |(b₂ - b₁) / 2| ≤ π / 360 := by
      rw [circR_thirty, one_mul]
      exact hθ
    linarith
  have hq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ circR α ^ 2 - 1 / 4 → y ^ 2 ≤ 3 / 4 → 4 * (x ^ 2 + 1 / 4 + x * y) ≤ (273 / 100 : ℝ) ^ 2 := by
    intro x y _ _ hx hy
    nlinarith [sq_nonneg (x - y)]
  have cY : 0 ≤ circR α * Real.cos (α + b₂) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cX : 0 ≤ circR α * Real.cos (α + b₁) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cF : circR α * Real.cos (π - (α + b₁) - (α + b₂)) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos hR.le (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith))
  have o1 := op_at hsα
  have o2 := op_at tipZ_mul
  have o3 := op_far hsα (by linarith) (by linarith)
  have o4 := op_far tipZ_mul (by linarith) (by linarith)
  refine near_core (c := 17321 / 10000) (D := α - π / 6 + (b₁ + b₂) / 2) (β₁ := b₁) (β₂ := b₂) (β₃ := α - π / 6 + (b₁ + b₂)) h tipZ_mul ?_ ?_ ?_ ?_ ?_
    ⟨radPos _ s2.1 s2.2 hR2 cY (by norm_num) (by norm_num) hq, rad_shift (tipZ _) hv (by norm_num) (by norm_num)⟩
    ⟨radPos _ s1.1 s1.2 hR2 cX (by norm_num) (by norm_num) hq, rad_shift (tipZ _) hv (by norm_num) (by norm_num)⟩
    (Or.inr ⟨radNeg _ s3.1 s3.2 hR2 cF (by norm_num) (by norm_num) hq, rad_shift (tipZF _) hv (by norm_num) (by norm_num)⟩) (by linarith) (by linarith)
  · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by norm_num))
    have k : (2 * (circR α * Real.cos α)) ^ 2 = 4 * circR α ^ 2 - 1 := by
      linear_combination 4 * circR α ^ 2 * Real.sin_sq_add_cos_sq α - (4 * (circR α * Real.sin α) + 2) * hsα
    rw [k]
    linarith
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [o2, ← o1]
    refine (lip_one hR hR1 (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b2]
  · rw [o2, ← o1]
    refine (lip_one hR hR1 (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b1]
  · have k := lip_one (R := circR α) (α := α) (x := π - (α + b₁) - (α + b₂)) (y := π - α - α) hR hR1 (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    rw [o3, show π - (α + b₁) - (α + b₂) - (π - α - α) = -(b₁ + b₂) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ b₁ + b₂)] at k
    rw [o4]
    rw [abs_le] at k ⊢
    constructor <;> linarith [k.1, k.2]
theorem near_unit {α b₁ b₂ : ℝ} (h : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂))) (hα : 3 * π / 10 ≤ α) :
    TipNear 1 (9 / 5) (π / 3) α b₁ b₂ (3 * (π / 3 - α) + 7 / 6 * (b₁ + b₂)) (7 * (π / 3 - α) + 2 * (b₁ + b₂)) := by
  have hpi := Real.pi_pos
  have p1 := Real.pi_gt_d4
  have p2 := Real.pi_lt_d4
  obtain ⟨hα3, -, hR, hR1, hRs, -⟩ := h.basic
  obtain ⟨s1, s2, s3⟩ := h.side
  obtain ⟨g0, g1, g2, g3, -⟩ := id h
  have b1 : 0 ≤ b₁ := by linarith
  have b2 : 0 ≤ b₂ := by linarith
  have hsα : circR α * Real.sin α = 1 / 2 := by linarith
  have hR3 : circR α ≤ 61805 / 100000 := by
    have k1 : 809 / 1000 ≤ Real.sin α := by
      have k2 : Real.sin (3 * π / 10) = (1 + √5) / 4 := by
        rw [← Real.cos_pi_div_five, ← Real.cos_pi_div_two_sub]
        congr 1
        ring
      have k3 : 2236 / 1000 ≤ √5 := Real.le_sqrt_of_sq_le (by norm_num)
      have k4 := Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith : -(π / 2) ≤ 3 * π / 10) (by linarith) hα
      linarith
    have k9 := mul_le_mul_of_nonneg_left k1 hR.le
    linarith
  have hR4 : circR α ^ 2 ≤ 382 / 1000 := by nlinarith
  have hR2 : circR α ^ 2 ≤ 1 := by linarith
  have r0 : 0 < circR (π / 3) := by rw [circR_sixty]; positivity
  have r1 : 5773 / 10000 ≤ circR (π / 3) := by nlinarith [r_sq]
  have r2 : circR (π / 3) ≤ 5774 / 10000 := by nlinarith [r_sq]
  have r3 : circR (π / 3) ≤ circR α := by
    have k1 : Real.sin α ≤ √3 / 2 := by
      rw [← Real.sin_pi_div_three]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) hα3
    have k2 := mul_le_mul_of_nonneg_left k1 hR.le
    have k3 : 0 < √3 := by positivity
    have k4 := r_mul
    refine le_of_mul_le_mul_right ?_ k3
    linarith
  have hθ : |(b₂ - b₁) / 2| ≤ π / 20 := abs_le.2 ⟨by linarith, by linarith⟩
  have hv : 2 * ‖circR α • e 0 - circR (π / 3) • e ((b₂ - b₁) / 2)‖ ≤ 34 / 125 := by
    have k := v_norm r0.le (circR α) ((b₂ - b₁) / 2)
    have k1 : |circR α - circR (π / 3)| ≤ 4075 / 100000 := abs_le.2 ⟨by linarith, by linarith⟩
    have k2 : circR (π / 3) * |(b₂ - b₁) / 2| ≤ 5774 / 10000 * (15708 / 100000) := mul_le_mul r2 (by linarith) (abs_nonneg _) (by norm_num)
    linarith
  have hq : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x ^ 2 ≤ circR α ^ 2 - 1 / 4 → y ^ 2 ≤ 3 / 4 → 4 * (x ^ 2 + 1 / 4 + x * y) ≤ (9 / 5 : ℝ) ^ 2 := by
    intro x y _ _ hx hy
    nlinarith [sq_nonneg (2 * x - y)]
  have cY : 0 ≤ circR α * Real.cos (α + b₂) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cX : 0 ≤ circR α * Real.cos (α + b₁) := mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have cF : 0 ≤ circR α * Real.cos (π - (α + b₁) - (α + b₂)) :=
    mul_nonneg hR.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le (by linarith) (by linarith))
  have o1 := op_at hsα
  have o2 := op_at tipU_mul
  have o3 := op_far hsα (by linarith) (by linarith)
  have o4 := op_far tipU_mul (by linarith) (by linarith)
  have hR7 : circR α ^ 2 ≤ 7 / 16 := by linarith
  refine near_core (c := 73 / 100) (D := π / 3 - α - (b₁ + b₂) / 6) (β₁ := b₁ / 2) (β₂ := b₂ / 2) (β₃ := π / 3 - α + (b₁ + b₂) / 2) h tipU_mul
    ?_ ?_ ?_ ?_ ?_
    ⟨radPos _ s2.1 s2.2 hR2 cY (by norm_num) (by norm_num) hq, rad_shift (tipU rfl _) hv (by norm_num) (by norm_num)⟩
    ⟨radPos _ s1.1 s1.2 hR2 cX (by norm_num) (by norm_num) hq, rad_shift (tipU rfl _) hv (by norm_num) (by norm_num)⟩
    (Or.inl ⟨radPos _ s3.1 s3.2 hR2 cF (by norm_num) (by norm_num) hq, rad_shift (tipU (by ring) _) hv (by norm_num) (by norm_num)⟩)
    (by linarith) (by linarith)
  · refine (le_abs_self _).trans (abs_le_of_sq_le_sq ?_ (by norm_num))
    have k : (2 * (circR α * Real.cos α)) ^ 2 = 4 * circR α ^ 2 - 1 := by
      linear_combination 4 * circR α ^ 2 * Real.sin_sq_add_cos_sq α - (4 * (circR α * Real.sin α) + 2) * hsα
    rw [k]
    linarith
  · exact abs_le.2 ⟨by linarith, by linarith⟩
  · rw [o2, ← o1]
    refine (lip_half hR hR7 hsα (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b2]
    linarith
  · rw [o2, ← o1]
    refine (lip_half hR hR7 hsα (by linarith) ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).trans ?_
    rw [add_sub_cancel_left, abs_of_nonneg b1]
    linarith
  · have k := lip_half (R := circR α) (α := α) (x := π - (α + b₁) - (α + b₂)) (y := π - α - α) hR hR7 hsα (by linarith) ⟨by linarith, by linarith⟩
      ⟨by linarith, by linarith⟩
    rw [o3, show π - (α + b₁) - (α + b₂) - (π - α - α) = -(b₁ + b₂) by ring, abs_neg, abs_of_nonneg (by linarith : 0 ≤ b₁ + b₂)] at k
    rw [o4]
    rw [abs_le] at k ⊢
    constructor <;> linarith [k.1, k.2]
end
end E99Hoop.Slim.S04.Tip5
end

section -- E99Hoop.Slim.S04.Tip5NumDef
open E99Hoop.PairCert
namespace E99Hoop.Slim.S04.Tip5
noncomputable section
namespace TNum_
def sTopN (p : Pan) : Nat :=
  ifN (Nat.beq p.kind 0) (Nat.mul p.g (Nat.add (Nat.add p.j₁ p.k₁) 2)) (ifN (Nat.beq p.kind 1) (Nat.mul p.g 5) (Nat.mul p.g (Nat.add p.j₀ p.k₀)))
def regB (K : TipK) (a S : Nat) : Bool :=
  @Bool.rec (fun _ => Bool) (Nat.ble 4194304 (Nat.mul 5 a)) (andB (Nat.ble (Nat.mul 30 a) 1048576) (Nat.ble (Nat.mul 30 S) 1048576)) K.zero
def numT (K : TipK) (a S : Nat) : Nat := Nat.add (Nat.mul K.ka (ifN K.zero a (Nat.sub 1048576 a))) (Nat.mul K.kb S)
def e1T (V n : Nat) : Nat := Nat.succ (Nat.div (Nat.mul (Nat.mul 714047602499 V) (Nat.pow 2 140)) (Nat.mul 28800000000 (Nat.pow n 4)))
end TNum_
open Num_ TNum_
def panErrTB (cn : KConst) (K : TipK) (p : Pan) (n1 n3 m' : Nat) : Bool :=
  letN p.a (fun a : Nat => letN p.n (fun n : Nat => letN p.g (fun g : Nat => letN p.lx (fun lx : Nat => letN p.hx (fun hx : Nat => letN p.ly (fun ly : Nat =>
    letN p.hy (fun hy : Nat => letN (Nat.add (Nat.mul 2 a) (Nat.mul g (Nat.add hx hy))) (fun z1 : Nat =>
      andB (andB (andB (Nat.ble 1 n) (Nat.ble 1 g)) (andB (Nat.ble a 1048576) (Nat.ble p.j₀ p.j₁))) (andB (andB (Nat.ble p.k₀ p.k₁) (Nat.ble z1 4194304))
        (letN (sTopN p) (fun S : Nat => andB (regB K a S)
          (letN (Cs.s (csU (Nat.add 1048576 a))) (fun sa : Nat => letN (loN sa) (fun sL : Nat => letN (upN sa) (fun sU : Nat => letN (ovN sL DD) (fun RU : Nat =>
            letN (letN (unN sU DD) (fun r : Nat => Nat.sub DD (mulL r r))) (fun kU : Nat => letN (cosq RU) (fun kL : Nat =>
              sideB cn a sL sU RU kU kL (Nat.add (Nat.add 1048576 a) (Nat.mul g (minN lx ly))) (Nat.add (Nat.add 1048576 a) (Nat.mul g (maxN hx hy))) n1 (fun M1 : Nat =>
                sideB cn a sL sU RU kU kL (Nat.sub 4194304 z1) (Nat.sub 4194304 (Nat.add (Nat.mul 2 a) (Nat.mul g (Nat.add lx ly)))) n3 (fun M3 : Nat =>
                  Nat.ble (Nat.add (Nat.add (Nat.mul m' (Nat.pow 2 100)) (e1T (numT K a S) n)) (e2N (Nat.add (Nat.mul 9 p.Kx) (Nat.mul p.νx p.Ky)) g (Nat.add M1 M3)))
                    (Nat.mul p.m (Nat.pow 2 100))))))))))))))))))))))
end
end E99Hoop.Slim.S04.Tip5
end

section -- E99Hoop.Slim.S04.Tip5Pan
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04.Tip5
noncomputable section
theorem TPan_.cell_step {ws : List WaveCoef} {O : R2d} {α ω₀ d m B M₁ M₃ : ℝ} {n : ℕ} {rx ry : List Row} {p q Kx νx p' q' Ky νy : ℝ} {lx hx ly hy : ℤ}
    (hn : 0 < n) (Rx : Rule rx p q Kx νx lx hx) (Ry : Rule ry p' q' Ky νy ly hy) (hν : 0 ≤ νx) (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃) (hd : 0 ≤ d)
    (h1 : SideFour ws O (circR α) (2 * α + d * min (lx : ℝ) (ly : ℝ)) (2 * α + d * max (hx : ℝ) (hy : ℝ)) M₁)
    (h3 : SideFour ws O (circR α) (2 * π - 4 * α - d * ((hx : ℝ) + (hy : ℝ))) (2 * π - 4 * α - d * ((lx : ℝ) + (ly : ℝ))) M₃)
    (ht : ∀ ρ ∈ rx, ∀ σ ∈ ry, ∀ t : ℤ, ((Row.ctl t).app fun i : ℤ => ρ.app fun j : ℤ => σ.app fun k : ℤ =>
      fL ws O α (ω₀ + 2 * π / (n : ℝ) * (i : ℝ)) (d * (j : ℝ)) (d * (k : ℝ))) ≤ -m)
    {x y : ℝ} (x0 : p ≤ x) (x1 : x ≤ q) (y0 : p' ≤ y) (y1 : y ≤ q') (hB : TurnB ws α (d * x / 2) (d * y / 2) B) (t : ℝ) :
    fL ws O α t (d * x) (d * y) ≤ -m + errT B (M₁ + M₃) n d Kx νx Ky := by
  have hpi := Real.pi_pos
  have hn' : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hη : 0 < 2 * π / (n : ℝ) := by positivity
  have core : ∀ i : ℤ, ((Row.ctl i).app fun i' : ℤ => fL ws O α (ω₀ + 2 * π / (n : ℝ) * (i' : ℝ)) (d * x) (d * y)) ≤
      -m + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * (M₁ + M₃) := fun i => E99Hoop.Slim.S18.cell_core Rx Ry hν hM₁ hM₃ hd h1 h3 ht x0 x1 y0 y1 i
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := hB O
  have e : ∀ s : ℝ, fL ws O α s (d * x) (d * y) = fL ws O α s (2 * (d * x / 2)) (2 * (d * y / 2)) := by
    intro s
    rw [show 2 * (d * x / 2) = d * x by ring, show 2 * (d * y / 2) = d * y by ring]
  have hc2 := hc.congr e
  have hsp : E99Hoop.Slim.S01.SplineLE (fun j : ℤ => fL ws O α (ω₀ + 2 * π / (n : ℝ) * (j : ℝ)) (d * x) (d * y))
      (-m + 5 / 3 * (Kx + νx * Ky) * d ^ 4 * (M₁ + M₃)) := by
    intro j
    have k := core j
    rw [E99Hoop.Slim.S18.cellCtl_app] at k
    exact k
  refine (E99Hoop.Slim.S01.le_of_splineLE hc2 hb ω₀ _ hη hsp t).trans (le_of_eq ?_)
  unfold errT
  ring
theorem cellT {ws : List WaveCoef} {O : R2d} {α ω₀ m B M₁ M₃ : ℝ} {n g : ℕ} {rx ry : List Row} {p q Kx νx p' q' Ky νy : ℝ} {lx hx ly hy : ℤ}
    (hn : 0 < n) (Rx : Rule rx p q Kx νx lx hx) (Ry : Rule ry p' q' Ky νy ly hy) (hν : 0 ≤ νx) (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃)
    (h1 : SideFour ws O (circR α) (2 * α + 2 * ang g * min (lx : ℝ) (ly : ℝ)) (2 * α + 2 * ang g * max (hx : ℝ) (hy : ℝ)) M₁)
    (h3 : SideFour ws O (circR α) (2 * π - 4 * α - 2 * ang g * ((hx : ℝ) + (hy : ℝ))) (2 * π - 4 * α - 2 * ang g * ((lx : ℝ) + (ly : ℝ))) M₃)
    (ht : ∀ ρ ∈ rx, ∀ σ ∈ ry, ∀ t : ℤ, testVal ws O α ω₀ n g ρ σ t ≤ -m)
    {x y : ℝ} (x0 : p ≤ x) (x1 : x ≤ q) (y0 : p' ≤ y) (y1 : y ≤ q') (hB : TurnB ws α (2 * ang g * x / 2) (2 * ang g * y / 2) B) (t : ℝ) :
    fL ws O α t (2 * ang g * x) (2 * ang g * y) ≤ -m + errT B (M₁ + M₃) n (2 * ang g) Kx νx Ky :=
  TPan_.cell_step hn Rx Ry hν hM₁ hM₃ (by linarith [Tree_.ang_nonneg g]) h1 h3 ht x0 x1 y0 y1 hB t
namespace TPan_
theorem TurnB.mono {ws : List WaveCoef} {α b₁ b₂ B B' : ℝ} (h : TurnB ws α b₁ b₂ B) (hB : B ≤ B') : TurnB ws α b₁ b₂ B' := by
  intro O
  obtain ⟨F1, F2, F3, F4, hc, hb⟩ := h O
  exact ⟨F1, F2, F3, F4, hc, fun t => (hb t).trans hB⟩
theorem reg_mono {K : TipK} {α s s' : ℝ} (h : K.Reg α s) (hs : s' ≤ s) : K.Reg α s' := by
  unfold TipK.Reg at h ⊢
  by_cases hz : K.zero = true
  · rw [if_pos hz] at h ⊢
    exact ⟨h.1, hs.trans h.2⟩
  · rw [if_neg hz] at h ⊢
    exact h
theorem bd_mono (K : TipK) (α : ℝ) {s s' : ℝ} (hs : s' ≤ s) : K.bd α s' ≤ K.bd α s := by
  unfold TipK.bd
  have := mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) K.kb)
  linarith
theorem errT_mono (B : ℝ) {M d K K' ν ν' L L' : ℝ} (n : ℕ) (hM : 0 ≤ M) (hν0 : 0 ≤ ν) (hL0 : 0 ≤ L) (hK : K ≤ K') (hν : ν ≤ ν') (hL : L ≤ L') :
    errT B M n d K ν L ≤ errT B M n d K' ν' L' := by
  have h1 : K + ν * L ≤ K' + ν' * L' := add_le_add hK (mul_le_mul hν hL hL0 (hν0.trans hν))
  have h2 : 5 / 3 * (K + ν * L) ≤ 5 / 3 * (K' + ν' * L') := mul_le_mul_of_nonneg_left h1 (by norm_num)
  have h3 : 5 / 3 * (K + ν * L) * d ^ 4 * M ≤ 5 / 3 * (K' + ν' * L') * d ^ 4 * M :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2 (by positivity)) hM
  unfold errT
  linarith
theorem cell_claimT (hP : PosStmt) {ws : List WaveCoef} {s : List ℤ} {N D : ℕ} (hN : s.length + D ≤ N)
    (hs : ∀ i ≤ D, 0 < kb s i) (hD : ∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D) {p : Pan} {m' : ℕ}
    (hH : p.Holds (ws.map (chg s)) N) (hn : 0 < p.n) {α : ℝ} (hα : π / 6 + ang p.a = α) {B M₁ M₃ : ℝ} (hM₁ : 0 ≤ M₁) (hM₃ : 0 ≤ M₃)
    (S1 : ∀ O : R2d, SideFour (ws.map (chg s)) O (circR α) (2 * α + 2 * ang p.g * min (p.lx : ℝ) (p.ly : ℝ))
      (2 * α + 2 * ang p.g * max (p.hx : ℝ) (p.hy : ℝ)) M₁)
    (S3 : ∀ O : R2d, SideFour (ws.map (chg s)) O (circR α) (2 * π - 4 * α - 2 * ang p.g * ((p.hx : ℝ) + (p.hy : ℝ)))
      (2 * π - 4 * α - 2 * ang p.g * ((p.lx : ℝ) + (p.ly : ℝ))) M₃)
    (hE : (m' : ℝ) / 2 ^ 60 + errT B (M₁ + M₃) p.n (2 * ang p.g) ((p.Kx : ℝ) / 1152) ((p.νx : ℝ) / 9) ((p.Ky : ℝ) / 1152) ≤ (p.m : ℝ) / 2 ^ 60)
    {rx ry : List Row} {P Q Kx νx P' Q' Ky νy : ℝ} {lx hx ly hy : ℤ} (Rx : Rule rx P Q Kx νx lx hx) (Ry : Rule ry P' Q' Ky νy ly hy)
    (kx0 : 0 ≤ Kx) (kx : Kx ≤ (p.Kx : ℝ) / 1152) (nx0 : 0 ≤ νx) (nx : νx ≤ (p.νx : ℝ) / 9) (ky0 : 0 ≤ Ky) (ky : Ky ≤ (p.Ky : ℝ) / 1152)
    (ilx : (p.lx : ℤ) ≤ lx) (ihx : hx ≤ (p.hx : ℤ)) (ily : (p.ly : ℤ) ≤ ly) (ihy : hy ≤ (p.hy : ℤ))
    (hrx : ∀ ρ ∈ rx, ρ ∈ p.rx) (hry : ∀ σ ∈ ry, σ ∈ p.ry) {X Y b₁ b₂ : ℝ} (X0 : P ≤ X) (X1 : X ≤ Q) (Y0 : P' ≤ Y) (Y1 : Y ≤ Q')
    (e1 : ang p.g * X = b₁) (e2 : ang p.g * Y = b₂) (hsh : AngleShape α (α + b₁) (α + b₂) (π - (α + b₁) - (α + b₂)))
    (hB : TurnB (ws.map (chg s)) α b₁ b₂ B) :
    Tree_.RClaim (tablePhi ws) (ang p.a) b₁ b₂ ((m' : ℝ) / 2 ^ 60) := by
  rw [Tree_.RClaim, Claim, hα]
  rw [Pan.Holds, LevelTests, hα] at hH
  obtain ⟨ω₀, hT⟩ := hH
  intro O ω
  refine hP s N D hN hs ws hD _ _ _ ω _ (fun x y hx0 hy0 => ?_) O
  have ht := hT x y hx0 hy0
  have hd : 0 ≤ 2 * ang p.g := by linarith [Tree_.ang_nonneg p.g]
  have jlx : (p.lx : ℝ) ≤ (lx : ℝ) := by exact_mod_cast ilx
  have jhx : (hx : ℝ) ≤ (p.hx : ℝ) := by exact_mod_cast ihx
  have jly : (p.ly : ℝ) ≤ (ly : ℝ) := by exact_mod_cast ily
  have jhy : (hy : ℝ) ≤ (p.hy : ℝ) := by exact_mod_cast ihy
  have q1 := mul_le_mul_of_nonneg_left (min_le_min jlx jly) hd
  have q2 := mul_le_mul_of_nonneg_left (max_le_max jhx jhy) hd
  have q3 := mul_le_mul_of_nonneg_left (add_le_add jhx jhy) hd
  have q4 := mul_le_mul_of_nonneg_left (add_le_add jlx jly) hd
  have hB' : TurnB (ws.map (chg s)) α (2 * ang p.g * X / 2) (2 * ang p.g * Y / 2) B := by
    rw [show 2 * ang p.g * X / 2 = b₁ by linarith, show 2 * ang p.g * Y / 2 = b₂ by linarith]
    exact hB
  have k := cellT (ws := ws.map (chg s)) (O := gridN N x y) (ω₀ := ω₀) (m := (p.m : ℝ) / 2 ^ 60) hn Rx Ry nx0
    hM₁ hM₃ (Pan_.SideFour.mono (S1 _) (by linarith) (by linarith)) (Pan_.SideFour.mono (S3 _) (by linarith) (by linarith))
    (fun ρ hρ σ hσ t => ht (ρ, σ) (Pan_.mem_L p (hrx ρ hρ) (hry σ hσ)) t) X0 X1 Y0 Y1 hB' (ω - 2 * α - 2 * b₂)
  have f := flStmt (ws.map (chg s)) (gridN N x y) α b₁ b₂ (ω - 2 * α - 2 * b₂) hsh
  rw [show ω - 2 * α - 2 * b₂ + 2 * α + 2 * b₂ = ω by ring] at f
  rw [show 2 * ang p.g * X = 2 * b₁ by linarith, show 2 * ang p.g * Y = 2 * b₂ by linarith, f] at k
  have hm := errT_mono B (d := 2 * ang p.g) p.n (add_nonneg hM₁ hM₃) nx0 ky0 kx nx ky
  linarith
end TPan_
theorem panStmtT (hS : SideFourStmt) (hP : PosStmt) (h0 : Rule (rowsOf 0) 0 1 (1 / 24) 2 0 3)
    (h1 : Rule (rowsOf 1) 1 2 (35 / 1152) 2 0 4)
    (h2 : ∀ j : ℕ, 2 ≤ j → Rule (rowsOf j) j (j + 1) (35 / 1152) (5 / 3) (j - 2) (j + 3)) {ws : List WaveCoef} {C : StepConst}
    {s : List ℤ} {N D : ℕ} (hN : s.length + D ≤ N) (hs : ∀ i ≤ D, 0 < kb s i) (hD : ∀ w ∈ ws, w.p.natAbs ≤ D ∧ w.q.natAbs ≤ D)
    (hk : ∀ w ∈ ws, 2 / √3 ≤ ‖w.k‖) (hF : FourBounds (ws.map (chg s)) C) {K : TipK} (hK : K.Ok (ws.map (chg s))) :
    ∀ (p : Pan) (m' : ℕ), p.Holds (ws.map (chg s)) N → p.ErrT C K m' → (p.toRec m').Claim (tablePhi ws) := by
  intro p m' hH hE
  obtain ⟨hn, hg, ha, hj, hk', hle, hreg, M₁, M₃, hM₁, hM₃, L1, L3, hm⟩ := hE
  intro y z hy0 hy1 hz0 hz1 hsum
  have ra : (p.toRec m').a = p.a := by
    unfold Pan.toRec
    split_ifs <;> rfl
  have rm : (p.toRec m').m = m' := by
    unfold Pan.toRec
    split_ifs <;> rfl
  rw [ra] at hsum ⊢
  rw [rm]
  have y0 : 0 ≤ y := (Tree_.ang_nonneg _).trans hy0
  have z0 : 0 ≤ z := (Tree_.ang_nonneg _).trans hz0
  have a0 := Tree_.ang_nonneg p.a
  have g0 : 0 < ang p.g := Tree_.ang_pos hg
  have hpi := Real.pi_pos
  obtain ⟨α, hα⟩ : ∃ α : ℝ, π / 6 + ang p.a = α := ⟨_, rfl⟩
  have hsh : AngleShape α (α + y) (α + z) (π - (α + y) - (α + z)) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  obtain ⟨-, -, hR, hR1, -, -, -, -⟩ := hsh.basic
  rw [hα] at L1 L3 hm hreg
  have hyz : y + z ≤ ang (sTop p) := by
    have eu : (p.toRec m').u₁ = (p.toRec 0).u₁ := by
      unfold Pan.toRec
      split_ifs <;> rfl
    have ev : (p.toRec m').v₁ = (p.toRec 0).v₁ := by
      unfold Pan.toRec
      split_ifs <;> rfl
    rw [eu] at hy1
    rw [ev] at hz1
    unfold sTop
    rw [Tree_.ang_add]
    exact add_le_add hy1 hz1
  have hB : TurnB (ws.map (chg s)) α y z (K.bd α (ang (sTop p))) := TPan_.TurnB.mono (hK α y z hsh (TPan_.reg_mono hreg hyz)) (TPan_.bd_mono K α hyz)
  have hkw : ∀ w ∈ ws.map (chg s), 2 / √3 ≤ ‖w.k‖ := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    exact hk v hv
  have hlx : p.lx ≤ p.hx := by
    unfold Pan.lx Pan.hx
    split_ifs <;> omega
  have hly : p.ly ≤ p.hy := by
    unfold Pan.ly Pan.hy
    split_ifs <;> omega
  have hle' : 2 * p.a + p.g * (p.lx + p.ly) ≤ 4 * 2 ^ 20 :=
    (Nat.add_le_add_left (Nat.mul_le_mul_left p.g (Nat.add_le_add hlx hly)) _).trans hle
  have u1 : ∀ k : ℕ, 2 * ang (2 ^ 20 + p.a + p.g * k) = 2 * α + 2 * ang p.g * (k : ℝ) := by
    intro k
    rw [Tree_.ang_add, Tree_.ang_add, Tree_.ang_full, Pan_.ang_mul', ← hα]
    ring
  have u3 : ∀ k l : ℕ, 2 * p.a + p.g * (k + l) ≤ 4 * 2 ^ 20 →
      2 * ang (4 * 2 ^ 20 - (2 * p.a + p.g * (k + l))) = 2 * π - 4 * α - 2 * ang p.g * ((k : ℝ) + (l : ℝ)) := by
    intro k l h
    rw [Tree_.ang_sub h, Tree_.ang_mul 4, Tree_.ang_full, Tree_.ang_add, Tree_.ang_mul 2, Pan_.ang_mul', ← hα]
    push_cast
    ring
  have S1 : ∀ O : R2d, SideFour (ws.map (chg s)) O (circR α) (2 * α + 2 * ang p.g * min (p.lx : ℝ) (p.ly : ℝ))
      (2 * α + 2 * ang p.g * max (p.hx : ℝ) (p.hy : ℝ)) M₁ := by
    intro O
    have h := hS _ C hF hkw O _ _ _ M₁ hR hR1 L1
    rw [u1, u1, Nat.cast_min, Nat.cast_max] at h
    exact h
  have S3 : ∀ O : R2d, SideFour (ws.map (chg s)) O (circR α) (2 * π - 4 * α - 2 * ang p.g * ((p.hx : ℝ) + (p.hy : ℝ)))
      (2 * π - 4 * α - 2 * ang p.g * ((p.lx : ℝ) + (p.ly : ℝ))) M₃ := by
    intro O
    have h := hS _ C hF hkw O _ _ _ M₃ hR hR1 L3
    rw [u3 _ _ hle, u3 _ _ hle'] at h
    exact h
  have ex : ang p.g * (y / ang p.g) = y := mul_div_cancel₀ _ g0.ne'
  have ez : ang p.g * (z / ang p.g) = z := mul_div_cancel₀ _ g0.ne'
  have lo : ∀ {k : ℕ} {x : ℝ}, ang (p.g * k) ≤ x → (k : ℝ) ≤ x / ang p.g := by
    intro k x h
    rw [Pan_.ang_mul'] at h
    rw [le_div_iff₀ g0]
    linarith
  have up : ∀ {k : ℕ} {x : ℝ}, x ≤ ang (p.g * k) → x / ang p.g ≤ (k : ℝ) := by
    intro k x h
    rw [Pan_.ang_mul'] at h
    rw [div_le_iff₀ g0]
    linarith
  by_cases k0 : p.kind = 0
  · rw [Pan.toRec, if_pos k0] at hy0 hy1 hz0 hz1
    have y1 := up hy1
    have z1 := up hz1
    rw [Nat.cast_add, Nat.cast_one] at y1 z1
    obtain ⟨rx, P, Q, Kx, νx, lx, hx, Rx, kx0, kx, nx0, nx, ilx, ihx, hrx, X0, X1⟩ := Pan_.cellRule h0 h1 h2 hj (lo hy0) y1
    obtain ⟨ry, P', Q', Ky, νy, ly, hy, Ry, ky0, ky, -, -, ily, ihy, hry, Y0, Y1⟩ := Pan_.cellRule h0 h1 h2 hk' (lo hz0) z1
    refine TPan_.cell_claimT hP hN hs hD hH hn hα hM₁ hM₃ S1 S3 hm Rx Ry kx0 ?_ nx0 ?_ ky0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ X0 X1 Y0 Y1 ex ez hsh hB
    · rw [Pan.Kx, if_pos k0]
      exact kx
    · rw [Pan.νx, if_pos k0]
      exact nx
    · rw [Pan.Ky, if_pos k0]
      exact ky
    · rw [Pan.lx, if_pos k0]
      exact ilx
    · rw [Pan.hx, if_pos k0]
      exact ihx
    · rw [Pan.ly, if_pos k0]
      exact ily
    · rw [Pan.hy, if_pos k0]
      exact ihy
    · rw [Pan.rx, if_pos k0]
      exact hrx
    · rw [Pan.ry, if_pos k0]
      exact hry
  · by_cases k1 : p.kind = 1
    · rw [Pan.toRec, if_neg k0, if_pos k1] at hy0 hy1 hz0 hz1
      have y1 := up hy1
      have z1 := up hz1
      rw [Nat.cast_ofNat] at y1 z1
      refine TPan_.cell_claimT hP hN hs hD hH hn hα hM₁ hM₃ S1 S3 hm rule_T2 rule_T3 (by norm_num) ?_ (by norm_num) ?_ (by norm_num) ?_ ?_ ?_ ?_ ?_
        ?_ ?_ (div_nonneg y0 g0.le) y1 (div_nonneg z0 g0.le) z1 ex ez hsh hB
      · rw [Pan.Kx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.νx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.Ky, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.lx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.hx, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.ly, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.hy, if_neg k0, if_pos k1]
        norm_num
      · rw [Pan.rx, if_neg k0, if_pos k1]
        exact fun _ h => h
      · rw [Pan.ry, if_neg k0, if_pos k1]
        exact fun _ h => h
    · rw [Pan.toRec, if_neg k0, if_neg k1] at hy0 hy1 hz0 hz1
      refine TPan_.cell_claimT hP hN hs hD hH hn hα hM₁ hM₃ S1 S3 hm (rule_raw (p.j₀ : ℤ)) (rule_raw (p.k₀ : ℤ)) (le_refl _) ?_ zero_le_one ?_
        (le_refl _) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ex ez hsh hB
      · positivity
      · rw [Pan.νx, if_neg k0, if_neg k1]
        norm_num
      · positivity
      · rw [Pan.lx, if_neg k0, if_neg k1]
      · rw [Pan.hx, if_neg k0, if_neg k1]
      · rw [Pan.ly, if_neg k0, if_neg k1]
      · rw [Pan.hy, if_neg k0, if_neg k1]
      · rw [Pan.rx, if_neg k0, if_neg k1]
        exact fun _ h => h
      · rw [Pan.ry, if_neg k0, if_neg k1]
        exact fun _ h => h
      · rw [Int.cast_natCast]
        exact lo hy0
      · rw [Int.cast_natCast]
        exact up hy1
      · rw [Int.cast_natCast]
        exact lo hz0
      · rw [Int.cast_natCast]
        exact up hz1
end
end E99Hoop.Slim.S04.Tip5
end

section -- E99Hoop.Slim.S04.Tip5Step
open scoped EuclideanGeometry
open Real E99Hoop.PairCert E99Hoop.Sound
namespace E99Hoop.Slim.S04.Tip5
noncomputable section
namespace Step_
theorem J_rot (t : ℝ) (z : R2d) : J (rot t z) = rot t (J z) := by simp only [rot, J_add, J_smul]
theorem rot_hd (z : R2d) (t : ℝ) : HasDerivAt (fun s : ℝ => rot s z) (J (rot t z)) t := by
  have h : HasDerivAt (fun s : ℝ => Real.cos s • z + Real.sin s • J z) (-Real.sin t • z + Real.cos t • J z) t :=
    ((Real.hasDerivAt_cos t).smul_const z).add ((Real.hasDerivAt_sin t).smul_const (J z))
  refine HasDerivAt.congr_deriv (f := fun s : ℝ => rot s z) h ?_
  simp only [rot, J_add, J_smul, J_J]
  module
theorem Jrot_hd (z : R2d) (t : ℝ) : HasDerivAt (fun s : ℝ => J (rot s z)) (-rot t z) t := by
  have e1 : (fun s : ℝ => J (rot s z)) = fun s : ℝ => rot s (J z) := funext fun s => J_rot s z
  rw [e1]
  refine (rot_hd (J z) t).congr_deriv ?_
  rw [← J_rot, J_J]
theorem chain_mid (O z : R2d) : TurnH.Chain4 (fun s : ℝ => O + rot s z) (fun s : ℝ => J (rot s z)) (fun s : ℝ => -rot s z) (fun s : ℝ => -J (rot s z))
    (fun s : ℝ => rot s z) :=
  ⟨fun s => (rot_hd z s).const_add O, fun s => Jrot_hd z s, fun s => (rot_hd z s).neg, fun s => (Jrot_hd z s).neg.congr_deriv (neg_neg _)⟩
def P4 (u0 u1 u2 u3 u4 g a b : ℂ) : ℂ :=
  u4 * g + 4 * (u3 * (g * a)) + 6 * (u2 * (g * (a * a + b))) + 4 * (u1 * (g * (a * a * a + 3 * (a * b) - a))) +
    u0 * (g * (a * a * a * a + 6 * (a * a * b) + 3 * (b * b) - 4 * (a * a) - b))
def dP (β' u0 u1 u2 u3 u4 u5 g a b c' a' b' : ℂ) : ℂ :=
  β' * P4 u1 u2 u3 u4 u5 g a b +
    (u4 * (g * c') + 4 * (u3 * (g * (c' * a + a'))) + 6 * (u2 * (g * (c' * (a * a + b) + (a' * a + a * a' + b')))) +
      4 * (u1 * (g * (c' * (a * a * a + 3 * (a * b) - a) + (a' * a * a + a * a' * a + a * a * a' + 3 * (a' * b + a * b') - a')))) +
      u0 * (g * (c' * (a * a * a * a + 6 * (a * a * b) + 3 * (b * b) - 4 * (a * a) - b) +
        (4 * (a * a * a * a') + 6 * ((a' * a + a * a') * b + a * a * b') + 3 * (b' * b + b * b') - 4 * (a' * a + a * a') - b'))))
def W4 (w : WaveCoef) (O : R2d) (β : ℝ) (z : R2d) (t : ℝ) : ℂ :=
  P4 (iteratedDeriv 0 (wt w) (t + β)) (iteratedDeriv 1 (wt w) (t + β)) (iteratedDeriv 2 (wt w) (t + β)) (iteratedDeriv 3 (wt w) (t + β))
    (iteratedDeriv 4 (wt w) (t + β)) (w.E (O + rot t z)) (TurnH.D w.k (J (rot t z))) (TurnH.D w.k (-rot t z))
def S4 (ws : List WaveCoef) (O : R2d) (β : ℝ) (z : R2d) (t : ℝ) : ℝ := (ws.map fun w : WaveCoef => (W4 w O β z t).re).sum
theorem wave_chain (w : WaveCoef) (O : R2d) (β : ℝ) (z : R2d) :
    ∃ F1 F2 F3 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => (w.W (e (s + β)) * w.E (O + rot s z)).re) F1 F2 F3 (fun s : ℝ => (W4 w O β z s).re) := by
  have k : ∀ (j : ℕ) (s : ℝ), HasDerivAt (fun x : ℝ => iteratedDeriv j (wt w) (x + β)) (iteratedDeriv (j + 1) (wt w) (s + β)) s :=
    fun j s => (hasDerivAt_wt w j (s + β)).comp_add_const s β
  have hU : TurnH.Chain4 (fun s : ℝ => iteratedDeriv 0 (wt w) (s + β)) (fun s : ℝ => iteratedDeriv 1 (wt w) (s + β))
      (fun s : ℝ => iteratedDeriv 2 (wt w) (s + β)) (fun s : ℝ => iteratedDeriv 3 (wt w) (s + β)) (fun s : ℝ => iteratedDeriv 4 (wt w) (s + β)) :=
    ⟨k 0, k 1, k 2, k 3⟩
  have h := (S18.chain4_re (S18.chain4_mul hU (S18.chain4_E w (chain_mid O z)))).congr (H := fun s : ℝ => (w.W (e (s + β)) * w.E (O + rot s z)).re)
    fun s => by
      rw [iteratedDeriv_zero]
      rfl
  refine ⟨_, _, _, h.d1, h.d2, h.d3, fun s => (h.d4 s).congr_deriv (congrArg Complex.re ?_)⟩
  simp only [W4, P4, TurnH.D_neg]
  ring
theorem step_chain (ws : List WaveCoef) (O : R2d) (β : ℝ) (z : R2d) :
    ∃ F1 F2 F3 : ℝ → ℝ, TurnH.Chain4 (fun s : ℝ => stepU ws (s + β) (O + rot s z)) F1 F2 F3 (S4 ws O β z) := by
  induction ws with
  | nil =>
    refine ⟨fun _ => 0, fun _ => 0, fun _ => 0, fun s => ?_, fun s => hasDerivAt_const s 0, fun s => hasDerivAt_const s 0, fun s => ?_⟩
    · simpa [stepU] using hasDerivAt_const s (0 : ℝ)
    · simpa [S4] using hasDerivAt_const s (0 : ℝ)
  | cons w ws ih =>
    obtain ⟨F1, F2, F3, hF⟩ := ih
    obtain ⟨G1, G2, G3, hG⟩ := wave_chain w O β z
    have h := hG.add hF
    refine ⟨_, _, _, fun s => ?_, h.d2, h.d3, fun s => ?_⟩
    · simpa only [stepU, List.map_cons, List.sum_cons] using h.d1 s
    · simpa only [S4, List.map_cons, List.sum_cons] using h.d4 s
theorem lin_hd (v v' : R2d) (l : ℝ) : HasDerivAt (fun x : ℝ => v + x • v') v' l :=
  (((hasDerivAt_id' l).smul_const v').const_add v).congr_deriv (one_smul ℝ v')
theorem P4_hd {U0 U1 U2 U3 U4 G A B : ℝ → ℂ} {β' u5 c' a' b' : ℂ} {l : ℝ} (h0 : HasDerivAt U0 (β' * U1 l) l) (h1 : HasDerivAt U1 (β' * U2 l) l)
    (h2 : HasDerivAt U2 (β' * U3 l) l) (h3 : HasDerivAt U3 (β' * U4 l) l) (h4 : HasDerivAt U4 (β' * u5) l) (hG : HasDerivAt G (G l * c') l)
    (hA : HasDerivAt A a' l) (hB : HasDerivAt B b' l) :
    HasDerivAt (fun x : ℝ => P4 (U0 x) (U1 x) (U2 x) (U3 x) (U4 x) (G x) (A x) (B x))
      (dP β' (U0 l) (U1 l) (U2 l) (U3 l) (U4 l) u5 (G l) (A l) (B l) c' a' b') l := by
  have aa := hA.mul hA
  have ab := hA.mul hB
  have t4 := h4.mul hG
  have t3 := (h3.mul (hG.mul hA)).const_mul 4
  have t2 := (h2.mul (hG.mul (aa.add hB))).const_mul 6
  have t1 := (h1.mul (hG.mul (((aa.mul hA).add (ab.const_mul 3)).sub hA))).const_mul 4
  have t0 := h0.mul (hG.mul (((((aa.mul hA).mul hA).add ((aa.mul hB).const_mul 6)).add ((hB.mul hB).const_mul 3)).sub (aa.const_mul 4) |>.sub hB))
  refine HasDerivAt.congr_deriv (f := fun x : ℝ => P4 (U0 x) (U1 x) (U2 x) (U3 x) (U4 x) (G x) (A x) (B x)) ((((t4.add t3).add t2).add t1).add t0) ?_
  simp only [Pi.mul_apply, Pi.add_apply, Pi.sub_apply, dP, P4]
  ring
theorem wave_lip (w : WaveCoef) (O : R2d) (t β β' : ℝ) (z z' : R2d) (l : ℝ) :
    HasDerivAt (fun x : ℝ => W4 w O (β + β' * x) (z + x • z') t)
      (dP (β' : ℂ) (iteratedDeriv 0 (wt w) (t + (β + β' * l))) (iteratedDeriv 1 (wt w) (t + (β + β' * l))) (iteratedDeriv 2 (wt w) (t + (β + β' * l)))
        (iteratedDeriv 3 (wt w) (t + (β + β' * l))) (iteratedDeriv 4 (wt w) (t + (β + β' * l))) (iteratedDeriv 5 (wt w) (t + (β + β' * l)))
        (w.E (O + rot t (z + l • z'))) (TurnH.D w.k (J (rot t (z + l • z')))) (TurnH.D w.k (-rot t (z + l • z')))
        (TurnH.D w.k (rot t z')) (TurnH.D w.k (J (rot t z'))) (TurnH.D w.k (-rot t z'))) l := by
  have k : ∀ j : ℕ, HasDerivAt (fun x : ℝ => iteratedDeriv j (wt w) (t + (β + β' * x))) ((β' : ℂ) * iteratedDeriv (j + 1) (wt w) (t + (β + β' * l))) l := by
    intro j
    have a : HasDerivAt (fun x : ℝ => t + (β + β' * x)) β' l := (TurnH.hasDerivAt_lin β β' l).const_add t
    have h := (hasDerivAt_wt w j (t + (β + β' * l))).scomp l a
    exact h.congr_deriv Complex.real_smul
  have r : ∀ x : ℝ, rot t (z + x • z') = rot t z + x • rot t z' := fun x => by rw [rot_add, rot_smul]
  have g1 : HasDerivAt (fun x : ℝ => O + rot t (z + x • z')) (rot t z') l := by
    simp only [r]
    exact (lin_hd (rot t z) (rot t z') l).const_add O
  have g2 : HasDerivAt (fun x : ℝ => J (rot t (z + x • z'))) (J (rot t z')) l := by
    simp only [r, J_add, J_smul]
    exact lin_hd _ _ l
  have g3 : HasDerivAt (fun x : ℝ => -rot t (z + x • z')) (-rot t z') l := by
    simp only [r]
    exact (lin_hd (rot t z) (rot t z') l).neg
  have hG : HasDerivAt (fun x : ℝ => w.E (O + rot t (z + x • z'))) (w.E (O + rot t (z + l • z')) * TurnH.D w.k (rot t z')) l :=
    (TurnH.hasDerivAt_D w.k g1).cexp
  exact P4_hd (k 0) (k 1) (k 2) (k 3) (k 4) hG (TurnH.hasDerivAt_D w.k g2) (TurnH.hasDerivAt_D w.k g3)
theorem norm_dP {β' u0 u1 u2 u3 u4 u5 g a b c' a' b' : ℂ} {T x y : ℝ} (hβ : ‖β'‖ ≤ T) (hg : ‖g‖ ≤ 1) (ha : ‖a‖ ≤ x) (hb : ‖b‖ ≤ x) (hc : ‖c'‖ ≤ y)
    (ha' : ‖a'‖ ≤ y) (hb' : ‖b'‖ ≤ y) :
    ‖dP β' u0 u1 u2 u3 u4 u5 g a b c' a' b'‖ ≤
      T * (‖u5‖ + 4 * (‖u4‖ * x) + 6 * (‖u3‖ * (x ^ 2 + x)) + 4 * (‖u2‖ * (x ^ 3 + 3 * x ^ 2 + x)) + ‖u1‖ * (x ^ 4 + 6 * x ^ 3 + 7 * x ^ 2 + x)) +
        y * (‖u4‖ + 4 * (‖u3‖ * (1 + x)) + 6 * (‖u2‖ * (1 + 3 * x + x ^ 2)) + 4 * (‖u1‖ * (1 + 7 * x + 6 * x ^ 2 + x ^ 3)) +
          ‖u0‖ * (1 + 15 * x + 25 * x ^ 2 + 10 * x ^ 3 + x ^ 4)) := by
  have mm : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x * y‖ ≤ p * q := fun hx hy => by
    rw [norm_mul]
    exact mul_le_mul hx hy (norm_nonneg _) ((norm_nonneg _).trans hx)
  have pp : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x + y‖ ≤ p + q := fun hx hy => (norm_add_le _ _).trans (add_le_add hx hy)
  have ss : ∀ {x y : ℂ} {p q : ℝ}, ‖x‖ ≤ p → ‖y‖ ≤ q → ‖x - y‖ ≤ p + q := fun hx hy => (norm_sub_le _ _).trans (add_le_add hx hy)
  have n3 : ‖(3 : ℂ)‖ ≤ 3 := by simp
  have n4 : ‖(4 : ℂ)‖ ≤ 4 := by simp
  have n6 : ‖(6 : ℂ)‖ ≤ 6 := by simp
  have r : ∀ v : ℂ, ‖v‖ ≤ ‖v‖ := fun _ => le_rfl
  have aa := mm ha ha
  have q2 := pp aa hb
  have q3 := ss (pp (mm aa ha) (mm n3 (mm ha hb))) ha
  have q4 := ss (ss (pp (pp (mm (mm aa ha) ha) (mm n6 (mm aa hb))) (mm n3 (mm hb hb))) (mm n4 aa)) hb
  have da := pp (mm ha' ha) (mm ha ha')
  have d2 := pp da hb'
  have d3 := ss (pp (pp (pp (mm (mm ha' ha) ha) (mm (mm ha ha') ha)) (mm aa ha')) (mm n3 (pp (mm ha' hb) (mm ha hb')))) ha'
  have d4 := ss (ss (pp (pp (mm n4 (mm (mm aa ha) ha')) (mm n6 (pp (mm da hb) (mm aa hb')))) (mm n3 (pp (mm hb' hb) (mm hb hb')))) (mm n4 da)) hb'
  have z1 : ‖P4 u1 u2 u3 u4 u5 g a b‖ ≤ _ :=
    pp (pp (pp (pp (mm (r u5) hg) (mm n4 (mm (r u4) (mm hg ha)))) (mm n6 (mm (r u3) (mm hg q2)))) (mm n4 (mm (r u2) (mm hg q3)))) (mm (r u1) (mm hg q4))
  have z2 := pp (pp (pp (pp (mm (r u4) (mm hg hc)) (mm n4 (mm (r u3) (mm hg (pp (mm hc ha) ha'))))) (mm n6 (mm (r u2) (mm hg (pp (mm hc q2) d2)))))
    (mm n4 (mm (r u1) (mm hg (pp (mm hc q3) d3))))) (mm (r u0) (mm hg (pp (mm hc q4) d4)))
  refine (pp (mm hβ z1) z2).trans (le_of_eq ?_)
  ring
def qT (N : ℕ → ℕ → ℝ) (T Y Z : ℝ) : ℝ :=
  T * (N 5 0 + 4 * (Z * N 4 1) + 6 * (Z ^ 2 * N 3 2 + Z * N 3 1) + 4 * (Z ^ 3 * N 2 3 + 3 * Z ^ 2 * N 2 2 + Z * N 2 1) +
      (Z ^ 4 * N 1 4 + 6 * Z ^ 3 * N 1 3 + 7 * Z ^ 2 * N 1 2 + Z * N 1 1)) +
    Y * (N 4 1 + 4 * (N 3 1 + Z * N 3 2) + 6 * (N 2 1 + 3 * Z * N 2 2 + Z ^ 2 * N 2 3) + 4 * (N 1 1 + 7 * Z * N 1 2 + 6 * Z ^ 2 * N 1 3 + Z ^ 3 * N 1 4) +
      (N 0 1 + 15 * Z * N 0 2 + 25 * Z ^ 2 * N 0 3 + 10 * Z ^ 3 * N 0 4 + Z ^ 4 * N 0 5))
theorem step_lip (ws : List WaveCoef) (O : R2d) (t β β' : ℝ) (z z' : R2d) (l : ℝ) {T Y Z : ℝ} (hT : |β'| ≤ T) (hY : 2 * ‖z'‖ ≤ Y) (hZ : 2 * ‖z + l • z'‖ ≤ Z) :
    ∃ f' : ℝ, HasDerivAt (fun x : ℝ => S4 ws O (β + β' * x) (z + x • z') t) f' l ∧ |f'| ≤ qT (fun j i : ℕ => derivSum ws j i (t + (β + β' * l))) T Y Z := by
  induction ws with
  | nil => exact ⟨0, by simpa [S4] using hasDerivAt_const l (0 : ℝ), by simp [qT, derivSum]⟩
  | cons w ws ih =>
    obtain ⟨f', h1, h2⟩ := ih
    have k := hasDerivAt_re (wave_lip w O t β β' z z' l)
    have ef : (fun x : ℝ => S4 (w :: ws) O (β + β' * x) (z + x • z') t) =
        (fun x : ℝ => (W4 w O (β + β' * x) (z + x • z') t).re) + fun x : ℝ => S4 ws O (β + β' * x) (z + x • z') t :=
      funext fun x => by simp only [S4, List.map_cons, List.sum_cons, Pi.add_apply]
    rw [ef]
    refine ⟨_, k.add h1, ?_⟩
    have hK : 0 ≤ π * ‖w.k‖ := mul_nonneg Real.pi_pos.le (norm_nonneg _)
    have d : ∀ {v v₀ : R2d} {X : ℝ}, ‖v‖ = ‖v₀‖ → 2 * ‖v₀‖ ≤ X → ‖TurnH.D w.k v‖ ≤ π * ‖w.k‖ * X := fun {v v₀ X} e h => by
      refine (TurnH.norm_D_le _ _).trans (le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h hK))
      rw [e]
      ring
    have n1 : ∀ v : R2d, ‖J (rot t v)‖ = ‖v‖ := fun v => by rw [norm_J, norm_rot]
    have n2 : ∀ v : R2d, ‖-rot t v‖ = ‖v‖ := fun v => by rw [norm_neg, norm_rot]
    have hβ : ‖(β' : ℂ)‖ ≤ T := by rwa [Complex.norm_real, Real.norm_eq_abs]
    have q := (Complex.abs_re_le_norm _).trans (norm_dP (u0 := iteratedDeriv 0 (wt w) (t + (β + β' * l))) (u1 := iteratedDeriv 1 (wt w) (t + (β + β' * l)))
      (u2 := iteratedDeriv 2 (wt w) (t + (β + β' * l))) (u3 := iteratedDeriv 3 (wt w) (t + (β + β' * l)))
      (u4 := iteratedDeriv 4 (wt w) (t + (β + β' * l))) (u5 := iteratedDeriv 5 (wt w) (t + (β + β' * l))) hβ (w.norm_E (O + rot t (z + l • z'))).le
      (d (n1 (z + l • z')) hZ) (d (n2 (z + l • z')) hZ) (d (norm_rot t z') hY) (d (n1 z') hY) (d (n2 z') hY))
    refine (abs_add_le _ _).trans ((add_le_add q h2).trans (le_of_eq ?_))
    simp only [qT, derivSum_eq, List.map_cons, List.sum_cons]
    ring
theorem step_diff {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5} (hF : FourBounds ws C) (h5 : FiveBounds ws C5) (O : R2d) (t β β₀ : ℝ) (z z₀ : R2d)
    {T Y Z : ℝ} (hT : |β - β₀| ≤ T) (hY : 2 * ‖z - z₀‖ ≤ Y) (hZ : 2 * ‖z‖ ≤ Z) (hZ₀ : 2 * ‖z₀‖ ≤ Z) :
    |S4 ws O β z t - S4 ws O β₀ z₀ t| ≤ T * qB C C5 Z + Y * qZ C C5 Z := by
  have T0 : 0 ≤ T := (abs_nonneg _).trans hT
  have Y0 : 0 ≤ Y := (mul_nonneg zero_le_two (norm_nonneg _)).trans hY
  have Z0 : 0 ≤ Z := (mul_nonneg zero_le_two (norm_nonneg _)).trans hZ
  have key : ∀ l ∈ Set.Icc (0 : ℝ) 1, ∃ f' : ℝ, HasDerivAt (fun x : ℝ => S4 ws O (β₀ + (β - β₀) * x) (z₀ + x • (z - z₀)) t) f' l ∧
      |f'| ≤ T * qB C C5 Z + Y * qZ C C5 Z := by
    intro l hl
    have hz : 2 * ‖z₀ + l • (z - z₀)‖ ≤ Z := by
      have e1 : z₀ + l • (z - z₀) = (1 - l) • z₀ + l • z := by module
      have l0 := hl.1
      have l1 : 0 ≤ 1 - l := by linarith only [hl.2]
      have h1 := norm_add_le ((1 - l) • z₀) (l • z)
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg l0, abs_of_nonneg l1] at h1
      rw [e1]
      have h2 := mul_le_mul_of_nonneg_left hZ₀ l1
      have h3 := mul_le_mul_of_nonneg_left hZ l0
      linarith only [h1, h2, h3]
    obtain ⟨f', h1, h2⟩ := step_lip ws O t β₀ (β - β₀) z₀ (z - z₀) l hT hY hz
    refine ⟨f', h1, h2.trans ?_⟩
    have c50 := h5.k50 (t + (β₀ + (β - β₀) * l))
    have c41 := h5.k41 (t + (β₀ + (β - β₀) * l))
    have c32 := h5.k32 (t + (β₀ + (β - β₀) * l))
    have c23 := h5.k23 (t + (β₀ + (β - β₀) * l))
    have c14 := h5.k14 (t + (β₀ + (β - β₀) * l))
    have c05 := h5.k05 (t + (β₀ + (β - β₀) * l))
    have c31 := hF.k31 (t + (β₀ + (β - β₀) * l))
    have c22 := hF.k22 (t + (β₀ + (β - β₀) * l))
    have c21 := hF.k21 (t + (β₀ + (β - β₀) * l))
    have c13 := hF.k13 (t + (β₀ + (β - β₀) * l))
    have c12 := hF.k12 (t + (β₀ + (β - β₀) * l))
    have c11 := hF.k11 (t + (β₀ + (β - β₀) * l))
    have c04 := hF.k04 (t + (β₀ + (β - β₀) * l))
    have c03 := hF.k03 (t + (β₀ + (β - β₀) * l))
    have c02 := hF.k02 (t + (β₀ + (β - β₀) * l))
    have c01 := hF.k01 (t + (β₀ + (β - β₀) * l))
    simp only [qT, qB, qZ]
    gcongr
  choose! f' h1 h2 using key
  have h := norm_image_sub_le_of_norm_deriv_le_segment_01' (f := fun x : ℝ => S4 ws O (β₀ + (β - β₀) * x) (z₀ + x • (z - z₀)) t) (f' := f')
    (fun x hx => (h1 x hx).hasDerivWithinAt) fun x hx => by
      rw [Real.norm_eq_abs]
      exact h2 x ⟨hx.1, hx.2.le⟩
  rw [Real.norm_eq_abs] at h
  have e1 : β₀ + (β - β₀) * 1 = β := by ring
  have e2 : z₀ + (1 : ℝ) • (z - z₀) = z := by module
  have e3 : β₀ + (β - β₀) * 0 = β₀ := by ring
  have e4 : z₀ + (0 : ℝ) • (z - z₀) = z₀ := by module
  simp only [e1, e2, e3, e4] at h
  exact h
def D4 (ws : List WaveCoef) (O m : R2d) (δ B t : ℝ) : ℝ :=
  1 / 2 * (S4 ws O (δ + B) (m - (1 / 2 : ℝ) • e (δ - B)) t + S4 ws O (δ + B) (m + (1 / 2 : ℝ) • e (δ - B)) t +
    S4 ws O (δ - B) (m - (1 / 2 : ℝ) • e (δ + B)) t + S4 ws O (δ - B) (m + (1 / 2 : ℝ) • e (δ + B)) t)
theorem side_chain (ws : List WaveCoef) (O m : R2d) (δ B : ℝ) :
    ∃ F1 F2 F3 : ℝ → ℝ, TurnH.Chain4 (sideT ws O m δ B) F1 F2 F3 (D4 ws O m δ B) := by
  obtain ⟨a1, a2, a3, ha⟩ := step_chain ws O (δ + B) (m - (1 / 2 : ℝ) • e (δ - B))
  obtain ⟨b1, b2, b3, hb⟩ := step_chain ws O (δ + B) (m + (1 / 2 : ℝ) • e (δ - B))
  obtain ⟨c1, c2, c3, hc⟩ := step_chain ws O (δ - B) (m - (1 / 2 : ℝ) • e (δ + B))
  obtain ⟨d1, d2, d3, hd⟩ := step_chain ws O (δ - B) (m + (1 / 2 : ℝ) • e (δ + B))
  refine ⟨_, _, _, (((((ha.add hb).add hc).add hd).const_mul (1 / 2)).congr fun s => ?_)⟩
  have m1 : ∀ x : ℝ, O + rot s (m - (1 / 2 : ℝ) • e x) = O + rot s m - (1 / 2 : ℝ) • e (s + x) := fun x => by
    rw [rot_sub, rot_smul, rot_e, add_comm x s, add_sub_assoc]
  have m2 : ∀ x : ℝ, O + rot s (m + (1 / 2 : ℝ) • e x) = O + rot s m + (1 / 2 : ℝ) • e (s + x) := fun x => by
    rw [rot_add, rot_smul, rot_e, add_comm x s, add_assoc]
  simp only [m1, m2, sideT, sideVal, add_sub_assoc, add_assoc]
  ring
theorem norm_e_sub_le (α β : ℝ) : ‖e α - e β‖ ≤ |α - β| := by
  rw [← sq_le_sq₀ (norm_nonneg _) (abs_nonneg _), sq_abs, norm_sub_sq_real, norm_e, norm_e, inner_e_e]
  have := Real.one_sub_sq_div_two_le_cos (x := α - β)
  linarith
theorem side_diff {ws : List WaveCoef} {C : StepConst} {C5 : StepConst5} (hF : FourBounds ws C) (h5 : FiveBounds ws C5) (O : R2d) (t : ℝ)
    {Z₁ Z₂ δ B δ' B' u w : ℝ} {m m' : R2d} (h : Near Z₁ Z₂ m δ B m' δ' B' u w) :
    |D4 ws O m δ B t - D4 ws O m' δ' B' t| ≤ u * (qB C C5 Z₁ + qB C C5 Z₂) + w * (qZ C C5 Z₁ + qZ C C5 Z₂) := by
  obtain ⟨hu, hw, hr⟩ := h
  have x1 := abs_le.1 (le_refl |δ - δ'|)
  have x2 := abs_le.1 (le_refl |B - B'|)
  have p1 : |(δ + B) - (δ' + B')| ≤ u := abs_le.2 ⟨by linarith only [x1.1, x2.1, hu], by linarith only [x1.2, x2.2, hu]⟩
  have p2 : |(δ - B) - (δ' - B')| ≤ u := abs_le.2 ⟨by linarith only [x1.1, x2.2, hu], by linarith only [x1.2, x2.1, hu]⟩
  have s1 : ∀ x y : ℝ, |x - y| ≤ u → 2 * ‖(m - (1 / 2 : ℝ) • e x) - (m' - (1 / 2 : ℝ) • e y)‖ ≤ w := by
    intro x y hxy
    have e1 : (m - (1 / 2 : ℝ) • e x) - (m' - (1 / 2 : ℝ) • e y) = (m - m') - (1 / 2 : ℝ) • (e x - e y) := by module
    have k := norm_sub_le (m - m') ((1 / 2 : ℝ) • (e x - e y))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at k
    rw [e1]
    linarith only [k, norm_e_sub_le x y, hxy, hw]
  have s2 : ∀ x y : ℝ, |x - y| ≤ u → 2 * ‖(m + (1 / 2 : ℝ) • e x) - (m' + (1 / 2 : ℝ) • e y)‖ ≤ w := by
    intro x y hxy
    have e1 : (m + (1 / 2 : ℝ) • e x) - (m' + (1 / 2 : ℝ) • e y) = (m - m') + (1 / 2 : ℝ) • (e x - e y) := by module
    have k := norm_add_le (m - m') ((1 / 2 : ℝ) • (e x - e y))
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at k
    rw [e1]
    linarith only [k, norm_e_sub_le x y, hxy, hw]
  have key : ∀ P Q : ℝ, Rad m δ B P Q → Rad m' δ' B' P Q →
      |D4 ws O m δ B t - D4 ws O m' δ' B' t| ≤ u * (qB C C5 P + qB C C5 Q) + w * (qZ C C5 P + qZ C C5 Q) := by
    intro P Q ⟨r1, r2, r3, r4⟩ ⟨r1', r2', r3', r4'⟩
    have a1 := abs_le.1 (step_diff hF h5 O t _ _ _ _ p1 (s1 _ _ p2) r1 r1')
    have a2 := abs_le.1 (step_diff hF h5 O t _ _ _ _ p1 (s2 _ _ p2) r2 r2')
    have a3 := abs_le.1 (step_diff hF h5 O t _ _ _ _ p2 (s1 _ _ p1) r3 r3')
    have a4 := abs_le.1 (step_diff hF h5 O t _ _ _ _ p2 (s2 _ _ p1) r4 r4')
    rw [D4, D4]
    refine abs_le.2 ⟨?_, ?_⟩
    · linarith only [a1.1, a2.1, a3.1, a4.1]
    · linarith only [a1.2, a2.2, a3.2, a4.2]
  rcases hr with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact key _ _ h1 h2
  · refine (key _ _ h1 h2).trans (le_of_eq ?_)
    ring
end Step_
end
end E99Hoop.Slim.S04.Tip5
end

section -- E99Hoop.Slim.W3.Interp3
open Real E99Hoop.Sound
namespace E99Hoop.Slim.W3
theorem rolle0 {f f' : ℝ → ℝ} (h : ∀ x : ℝ, HasDerivAt f (f' x) x) {a b : ℝ} (hab : a < b) (ha : f a = 0) (hb : f b = 0) :
    ∃ x : ℝ, a < x ∧ x < b ∧ f' x = 0 := by
  obtain ⟨c, hc, h0⟩ := exists_hasDerivAt_eq_zero hab (fun x _ => (h x).continuousAt.continuousWithinAt) (ha.trans hb.symm) fun x _ => h x
  exact ⟨c, hc.1, hc.2, h0⟩
theorem exists_zero3 {F F1 F2 F3 F4 : ℝ → ℝ} (h : TurnH.Chain4 F F1 F2 F3 F4) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ha : F a = 0) (hb : F b = 0) (hc : F c = 0) (hd : F d = 0) : ∃ x : ℝ, a < x ∧ x < d ∧ F3 x = 0 := by
  obtain ⟨p1, l1, u1, z1⟩ := rolle0 h.d1 hab ha hb
  obtain ⟨p2, l2, u2, z2⟩ := rolle0 h.d1 hbc hb hc
  obtain ⟨p3, l3, u3, z3⟩ := rolle0 h.d1 hcd hc hd
  obtain ⟨q1, m1, v1, y1⟩ := rolle0 h.d2 (u1.trans l2) z1 z2
  obtain ⟨q2, m2, v2, y2⟩ := rolle0 h.d2 (u2.trans l3) z2 z3
  obtain ⟨x, n1, w1, hx⟩ := rolle0 h.d3 (v1.trans m2) y1 y2
  exact ⟨x, l1.trans (m1.trans n1), w1.trans (v2.trans u3), hx⟩
theorem interp3 : Interp3Stmt := by
  intro F F1 F2 F3 F4 M l hF h0 hl hl1 hM s hls hs1
  have hne : 1 - l ≠ 0 := (sub_pos.2 hl1).ne'
  obtain ⟨A, hA⟩ : ∃ A : ℝ, A = F l / l := ⟨_, rfl⟩
  have hAl : F l = A * l := by rw [hA, div_mul_cancel₀ _ hl.ne']
  obtain ⟨D, hD⟩ : ∃ D : ℝ, D = F 1 := ⟨_, rfl⟩
  obtain ⟨u, hu⟩ : ∃ u : ℝ, u = (A - l * D) / (1 - l) := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℝ, v = (D - A) / (1 - l) := ⟨_, rfl⟩
  have e1 : u + v * l = A := by
    rw [hu, hv]
    field_simp
    ring
  have e2 : u + v = D := by
    rw [hu, hv]
    field_simp
    ring
  have hQ : s * (((1 - s) * A + (s - l) * D) / (1 - l)) = u * s + v * s ^ 2 := by
    rw [hu, hv]
    ring
  rw [← hA, ← hD, hQ]
  rcases hls.eq_or_lt with rfl | hls
  · rw [hAl, ← e1]
    exact le_of_eq (by ring)
  rcases hs1.eq_or_lt with rfl | hs1
  · rw [← hD, ← e2]
    exact le_of_eq (by ring)
  have hs : 0 < s := hl.trans hls
  have hw : 0 < s * (s - l) * (1 - s) := mul_pos (mul_pos hs (sub_pos.2 hls)) (sub_pos.2 hs1)
  obtain ⟨c, hc⟩ : ∃ c : ℝ, F s - (u * s + v * s ^ 2) = c * (s * (s - l) * (1 - s)) :=
    ⟨(F s - (u * s + v * s ^ 2)) / (s * (s - l) * (1 - s)), (div_mul_cancel₀ _ hw.ne').symm⟩
  have hW := hF.add (TurnH.chain4_poly 0 (-u + c * l) (-v - c * (1 + l)) c 0)
  obtain ⟨z, z0, z1, hz⟩ := exists_zero3 hW hl hls hs1 (by rw [h0]; ring) (by rw [hAl, ← e1]; ring) (by linear_combination hc)
    (by rw [← hD, ← e2]; ring)
  have h3 : -M ≤ F3 z := (abs_le.1 (hM z z0.le z1.le)).1
  have h4 : c ≤ M / 6 := by linarith only [h3, hz]
  have h5 := mul_le_mul_of_nonneg_right h4 hw.le
  linarith only [hc, h5]
end E99Hoop.Slim.W3
end
