import Conjectures.TriangleLogSaving.Lp02

/- The certified column tables and the primality sweep are from the public
   module Conjectures.TriangleLogSaving.Lp02 and its Band submodule.
   We use the five switches 1, 4, 7, 9, and 13, plus 58 fixed columns. -/

namespace LC7
open BandProof

def H := fun S : Finset ℕ => ((rows S).filter fun x => x.minFac^5 ≤ N^2).card

end LC7

namespace LC7

def Plus (i : Fin 5) : List ℕ :=
  match i.val with
  | 0 => [
    178051683, 184154619, 197470964, 208932488, 209775678, 221294619, 223783593, 229597688,
    246199413, 258602234, 271407344, 277875203, 323642298, 441367518, 449710224, 481180943,
    519887078, 525818174, 529738659, 600799593, 623922243, 649465308, 775154298, 804891588,
    822535478, 846359159, 946724093, 947344283, 962878994, 982455684, 1031337368, 1061364423,
    1094168294, 1144069728, 1183593968, 1186928579, 1190883003, 1204875564, 1254365903, 1338460869,
    1430261018, 1439290563, 1454487129, 1517095514, 1525843739, 1533813279, 1550428254, 1568304383,
    1616654804, 1638574938, 1642948578, 1648396904, 1705014878, 1721619029, 1727204399, 1792017834,
    1824493998, 1882648733, 1898887253, 1947059489, 2087109278, 2187128423, 2290094058, 2297916684,
    2298324488, 2371663128, 2449739199, 2458913279, 2472193148, 2509662978, 2523058844, 2548260519,
    2635719219, 2649787688, 2650410033, 2654725544, 2766769499, 2806557359, 2810904933, 2819723898,
    2846573639, 2867831204, 2882721578, 2892033183, 2907694473, 2933109044, 3124978493, 3164091663,
    3204851139, 3221339028, 3231216879, 3248773943, 3277301144, 3314081724, 3317709764, 3399855918,
    3400125768]
  | 1 => [
    2586173, 11963058, 33288593, 127043123, 184734513, 191690408, 192152354, 236588354,
    257434728, 259218768, 345355469, 393998768, 398307753, 414097268, 444391224, 467899418,
    480017858, 490431918, 515398314, 546499608, 574581504, 637412778, 662276678, 785984453,
    836022728, 851319404, 1001230209, 1003703703, 1018775588, 1120030704, 1146083859, 1216759413,
    1280583294, 1319678339, 1381461333, 1400997563, 1409202078, 1415986119, 1437539894, 1467146238,
    1468767939, 1552191093, 1558716189, 1627276263, 1656307518, 1808144294, 1815293249, 1849204578,
    1860621243, 1866793509, 1916876754, 1940184978, 1942842164, 1996228934, 2013974354, 2015369213,
    2016005054, 2154741689, 2333940443, 2350793928, 2391423783, 2415502388, 2471751359, 2573118048,
    2682374933, 2790705764, 2793574058, 2875103054, 2951662583, 3018759224, 3109969839, 3183372078,
    3216853323, 3285977343, 3294553238, 3369813234]
  | 2 => [
    23425799, 128714429, 359133693, 434167743, 607707944, 643162889, 679254333, 682615029,
    790946888, 903864588, 1294055684, 1316195043, 1327579853, 1392161229, 1447862973, 1470874083,
    1500422469, 1500767153, 1520285303, 1564710984, 1845630453, 1946919128, 2121153734, 2442506684,
    2442594338, 2558085723, 2717869838, 2829901709, 2850240743, 3011330103, 3211917408, 3231339759,
    3399264419]
  | 3 => [
    14153493, 208725134, 259837629, 281592554, 295692569, 334689234, 448823118, 593492604,
    620241248, 648626823, 688250399, 800355213, 918092504, 1014516668, 1137063333, 1187302683,
    1239048423, 1293902094, 1511714003, 1603173429, 1621382268, 1726782983, 1727322683, 2025776543,
    2111130329, 2294912363, 2647161018, 2667532698, 2777061459, 2845015149, 3100465853, 3171804279,
    3315684384, 3398843334]
  | _ => [
    36569334, 58860303, 225802689, 228900033, 595864859, 735215444, 895562784, 970966008,
    1052724344, 1143331443, 1200461889, 1256255154, 1290934409, 1521114914, 1591111193, 1622256363,
    1630755849, 1719984474, 1805326443, 1853199278, 2009012423, 2051247963, 2065950059, 2134603434,
    2204434899, 2364164838, 2435832999, 2490607644, 2510034128, 2521516454, 2601470988, 2669648144,
    2796801774, 2986343778, 2988698843, 3091423533, 3398469239]

def Minus (i : Fin 5) : List ℕ :=
  match i.val with
  | 0 => [
    51837039, 148097003, 197209079, 200684034, 238447013, 283783049, 297791298, 386932784,
    410953704, 554745798, 570287079, 593721513, 600647003, 632003103, 654245939, 673465553,
    737314778, 743988599, 809908799, 856247009, 961220619, 966332378, 1028705234, 1029249704,
    1065672519, 1076641673, 1079188469, 1122729099, 1139529083, 1315604969, 1364996094, 1412635023,
    1412859039, 1439780178, 1454532879, 1455022989, 1469460638, 1479981923, 1507538373, 1567694559,
    1694752068, 1755703859, 1786304849, 1816833083, 1841928788, 1876808469, 1898939424, 1917288203,
    1917344909, 2001330464, 2008843629, 2030779664, 2083596879, 2090341043, 2177456019, 2181891864,
    2195157083, 2241477789, 2311653944, 2371549803, 2376526208, 2423817008, 2432123684, 2495216274,
    2498825438, 2542876544, 2563057604, 2580194223, 2581731458, 2622955209, 2623289433, 2712831678,
    2746094568, 2777247099, 2785762464, 2805034503, 2812061733, 2864702103, 2880431904, 2900815094,
    2913136023, 2926685123, 2953538193, 2953621778, 2965140113, 2975009709, 2993874639, 2995946394,
    3037967324, 3111564143, 3132602933, 3161049024, 3188047403, 3191292143, 3218531048, 3265574303,
    3291834039]
  | 1 => [
    9749124, 18269424, 36250788, 105392403, 176595678, 267914768, 273735369, 282699099,
    301418184, 433596588, 447872534, 493335068, 606252689, 838045934, 854007644, 863688098,
    885090854, 887521703, 899092994, 1028352024, 1126937378, 1227876993, 1249078983, 1255518513,
    1272617078, 1288117619, 1289853863, 1384077989, 1389163599, 1487732358, 1501918644, 1521375104,
    1553381664, 1590961194, 1610227563, 1731749219, 1824483603, 1829470143, 1832865228, 1841605719,
    1852316114, 1969952238, 1979709804, 2040889088, 2082613353, 2094490008, 2102507964, 2203592883,
    2239727564, 2401224504, 2431085258, 2493706388, 2535142608, 2562117059, 2628825563, 2674274754,
    2695325063, 2820992703, 2829535464, 3002976149, 3017106918, 3057312939, 3072150428, 3089871164,
    3095009654, 3098109968, 3101653434, 3200288774, 3204658083, 3236955038, 3279535943, 3290526824,
    3321864168, 3348382343, 3399821369, 3399824493]
  | 2 => [
    75734463, 111181313, 311370638, 335484104, 365583923, 505539923, 545348834, 816428373,
    1435210884, 1452711953, 1663965753, 1680461409, 1783134953, 1790168643, 1800880314, 1896468063,
    2000594724, 2054412008, 2130481113, 2143617189, 2191421748, 2297620964, 2342033628, 2753122979,
    2796319734, 2798760918, 2808328124, 3068543058, 3097201289, 3255878934, 3260450529, 3261255879,
    3279923238]
  | 3 => [
    96200519, 205791528, 428480204, 509206689, 537215744, 595817859, 884385233, 911386089,
    1236970968, 1404948678, 1427745204, 1480157534, 1623091113, 1827323999, 1840548644, 1896179093,
    2032865198, 2248853549, 2254982004, 2426096363, 2437472109, 2567601099, 2801716983, 2817444368,
    2856669989, 2944415318, 3112537859, 3117209774, 3131935959, 3177802208, 3222262019, 3279497139,
    3280112288, 3323788844]
  | _ => [
    172510119, 268741209, 289790183, 465794903, 471542759, 572950439, 751932948, 752937323,
    851134988, 947485634, 964488623, 1004030874, 1018428618, 1178446479, 1414413074, 1439952978,
    1756838729, 1771340879, 1786213254, 1896134889, 2003591993, 2150613749, 2169520673, 2365075829,
    2381661674, 2393674049, 2442857589, 2573839203, 2763199623, 2794536698, 2867430869, 2880000044,
    2911420073, 3125554089, 3158209908, 3197595809, 3312549858]

end LC7

namespace LC7
def Filler : List ℕ := [1098749379, 3183722388, 742233, 1616193, 2665983, 4148009, 4618203, 10637123, 18466658, 19865844, 21086819, 21253449, 22687544, 23412179, 24307434, 26156874, 27227079, 30620874, 33375944, 35972664, 39976949, 44103729, 48255314, 48594753, 52995339, 53070873, 54585473, 55175274, 61105788, 63040539, 64481853, 66417813, 68506044, 69285218, 71556728, 78227723, 80957678, 81832343, 90270044, 93893483, 94254029, 94778658, 457314, 494324, 533288, 536478, 634478, 780749, 782759, 1031679, 1192508, 1540404, 1556399, 1785663, 2286114, 2612873, 2643968, 2757029]
end LC7

/- Each quadruple records two ordered pairs in the same exceptional residue. -/
namespace LC7

def wit : List (ℕ × ℕ × ℕ × ℕ) := [
    (2580194223, 26156874, 1468767939, 1454487129),
    (643162889, 69285218, 2817444368, 1755703859),
    (3124978493, 2953621778, 1610227563, 2371549803),
    (208932488, 2563057604, 2087109278, 854007644),
    (197470964, 2121153734, 2933109044, 365583923),
    (1568304383, 1454487129, 1272617078, 398307753),
    (1031337368, 1520285303, 2365075829, 2882721578),
    (2785762464, 2442594338, 444391224, 780749),
    (3089871164, 2187128423, 1500767153, 1430261018),
    (1642948578, 1916876754, 1392161229, 1616193),
    (3280112288, 1731749219, 2009012423, 3072150428),
    (2965140113, 1790168643, 1289853863, 301418184),
    (200684034, 1785663, 3222262019, 1014516668),
    (3218531048, 1412635023, 537215744, 3279923238),
    (2580194223, 1204875564, 3183372078, 301418184),
    (1439780178, 2432123684, 1392161229, 2586173),
    (192152354, 3222262019, 545348834, 2025776543),
    (490431918, 1454532879, 1227876993, 2364164838),
    (1327579853, 2248853549, 3261255879, 2805034503),
    (197209079, 2065950059, 1487732358, 529738659),
    (2015369213, 1272617078, 679254333, 2490607644),
    (1705014878, 3072150428, 2882721578, 2025776543),
    (2581731458, 2442506684, 3111564143, 2498825438),
    (1435210884, 4618203, 208725134, 3197595809),
    (2001330464, 283783049, 2181891864, 1468767939),
    (654245939, 1204875564, 1319678339, 105392403),
    (3124978493, 2900815094, 2829535464, 1227876993),
    (593721513, 441367518, 2364164838, 1896134889),
    (3399855918, 3204851139, 856247009, 1192508),
    (2622955209, 2083596879, 447872534, 2376526208),
    (743988599, 2988698843, 3188047403, 1816833083),
    (273735369, 2892033183, 2535142608, 1824493998),
    (2975009709, 1805326443, 359133693, 2819723898),
    (885090854, 2054412008, 1511714003, 3197595809),
    (2054412008, 885090854, 208725134, 780749),
    (2819723898, 359133693, 1805326443, 2975009709),
    (1824493998, 2535142608, 2892033183, 273735369),
    (1816833083, 3188047403, 2562117059, 1996228934),
    (982455684, 1622256363, 2083596879, 2622955209),
    (3204851139, 3399855918, 1028352024, 1553381664),
    (441367518, 593721513, 1786304849, 1556399),
    (2900815094, 3124978493, 1227876993, 2829535464),
    (1204875564, 654245939, 2449739199, 607707944),
    (283783049, 2001330464, 1468767939, 2181891864),
    (1511714003, 780749, 3197595809, 208725134),
    (2498825438, 3111564143, 18269424, 1018428618),
    (3072150428, 1705014878, 1435210884, 570287079),
    (1272617078, 2015369213, 679254333, 58860303),
    (529738659, 1487732358, 595864859, 90270044),
    (2472193148, 2856669989, 2805034503, 3261255879),
    (1454532879, 490431918, 1521114914, 2393674049),
    (2025776543, 545348834, 3222262019, 192152354),
    (2432123684, 1439780178, 2586173, 1392161229),
    (1204875564, 2580194223, 1338460869, 1178446479),
    (1412635023, 3218531048, 3279923238, 537215744),
    (1014516668, 3222262019, 90270044, 1853199278),
    (257434728, 2121153734, 301418184, 1289853863),
    (1731749219, 3280112288, 3072150428, 2009012423),
    (1916876754, 1642948578, 3290526824, 505539923),
    (1430261018, 1500767153, 2187128423, 3089871164),
    (1755703859, 2845015149, 2442594338, 2785762464),
    (982455684, 63040539, 2882721578, 2365075829),
    (221294619, 3348382343, 1454487129, 1568304383),
    (2995946394, 1316195043, 2121153734, 197470964),
    (2563057604, 208932488, 854007644, 2087109278),
    (1079188469, 1853199278, 2371549803, 1610227563),
    (1755703859, 2817444368, 480017858, 1771340879),
    (1454487129, 1468767939, 1979709804, 1663965753)]

end LC7

/- The product of two base-2^20 polynomials counts differences mod 3^15.
   Each of the 68 exceptional residues has two distinct lifts mod 3^20. -/
namespace LC7
def allJ := Plus 0 ++ Plus 1 ++ Plus 2 ++ Plus 3 ++ Plus 4 ++
  Minus 0 ++ Minus 1 ++ Minus 2 ++ Minus 3 ++ Minus 4 ++ Filler
def m : ℕ := 3^15
def w : ℕ := 20
def powB (r : ℕ) := (1 : ℕ) <<< (w*r)
def encode : ℕ → List ℕ → ℕ
  | 0, l => l.length
  | n+1, l => match l with
    | [] => 0
    | [a] => powB a
    | _ =>
      let cut := 2^n
      let p := l.partition (fun r => r < cut)
      encode n p.1 + ((encode n (p.2.map (· - cut))) <<< (w*cut))
def times := encode 24 (allJ.map (· % m)) * encode 24 (allJ.map (fun j => m-j % m))
def exMask := encode 24 (wit.map (fun t => (t.2.1 % m + m -t.1 % m) % m))
def obstacles := wit.map (fun t => (t.2.1 % m + m - t.1 % m) % m)
end LC7

namespace LC7
open BandProof Finset

def pick (b : Finset (Fin 5)) (i : Fin 5) : List ℕ :=
  if i ∈ b then Plus i else Minus i

def sw (b : Finset (Fin 5)) : Finset ℕ :=
  Finset.univ.biUnion fun i => (pick b i).toFinset

def swID (i : Fin 5) : Fin 18 := ![1, 4, 7, 9, 13] i

private def swN (i : Fin 5) : ℕ := ![97, 76, 33, 34, 37] i
private def swG (i : Fin 5) : ℕ := ![192, 151, 66, 68, 74] i
private def swH (i : Fin 5) : ℕ := ![34, 19, 16, 16, 23] i

private def swPart (i : Fin 5) (b : Bool) : List ℕ :=
  if b then Plus i else Minus i

private def swCols (s : List Rec10) (b : Bool) : List ℕ :=
  ((s.filter fun r => r.2.1 == b).map Prod.fst).map addr

private def swMark (z : ℕ × ℕ) : List ℕ :=
  if (if z.2 = 0 then z.1 else z.2)^5 ≤ N^2 then [0] else []

private theorem swMark_spec (z : ℕ × ℕ) (h : ok z.1 z.2 = true) :
    (swMark z).count 0 = if z.1.minFac ^ 5 ≤ N ^ 2 then 1 else 0 := by
  have mf : z.1.minFac = if z.2 = 0 then z.1 else z.2 := by
    rcases (unpack h).2.2.2 with ⟨h0, hp⟩ | ⟨hn,hp,hq,he,ht,_⟩
    · rw [ite_eq_left h0, hp.minFac_eq]
    · have hh := (pair_info hp hq ht).1
      rw [he] at hh
      rw [ite_eq_right hn, hh]
  unfold swMark
  rw [mf]
  split_ifs <;> simp

private theorem sw_Hvalue (i : Fin 18) (b : Bool) :
    LC7.H (indexRows (tbl i) b) =
      ((inRows (tbl i) b).flatMap swMark).count 0 := by
  rw [LC7.H, fullRows (linKnown i)]
  exact tableCount _ (fun x => x.minFac^5 ≤ N^2) swMark 0
    (uniqueRows (incKnown i) (geomRows (known i)) b)
    (fun z hz => swMark_spec z (okRows (known i) b z hz))

private theorem sw_Gvalue (i : Fin 18) (b : Bool) :
    G (indexRows (tbl i) b) = ((inRows (tbl i) b).map Prod.snd).count 0 := by
  rw [G, fullRows (linKnown i), List.map_eq_flatMap (f := Prod.snd)]
  refine tableCount _ Nat.Prime (fun z => [z.2]) 0
    (uniqueRows (incKnown i) (geomRows (known i)) b) ?_
  intro z hz
  have hp := prime_ok _ _ (okRows (known i) b z hz)
  by_cases h : z.2 = 0
  · simp [h, hp.mpr h]
  · simp [h, mt hp.mp h]

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
private theorem swRaw : ∀ (i : Fin 5) (b : Bool),
    swPart i b = swCols (tbl (swID i)) b ∧
    (swPart i b).length = swN i ∧
    ((inRows (tbl (swID i)) b).map Prod.snd).count 0 =
      swG i + (if b then 1 else 0) ∧
    ((inRows (tbl (swID i)) b).flatMap swMark).count 0 = swH i := by
  decide +kernel

set_option maxRecDepth 6000 in
private theorem swCols_toFinset (s : List Rec10) (b : Bool) :
    (swCols s b).toFinset = indexRows s b := by
  apply Finset.ext
  intro x
  rw [swCols, indexRows, roots, List.mem_toFinset, List.mem_map, mem_image]
  simp only [List.mem_toFinset]

private theorem swPart_eq (i : Fin 5) (b : Bool) :
    (swPart i b).toFinset = indexRows (tbl (swID i)) b := by
  rw [(swRaw i b).1, swCols_toFinset]

private theorem swPart_sep (i j : Fin 5) (h : i ≠ j) :
    Disjoint (joinCols (tbl (swID i))) (joinCols (tbl (swID j))) := by
  have hi : ∀ a b : Fin 5, a ≠ b → groupP (swID a) ≠ groupP (swID b) := by
    decide +kernel
  exact separate (linKnown _) (linKnown _) (known _) (known _)
    (crossKnown _ _ (hi i j h))

private theorem swPart_sub (i : Fin 5) (b : Bool) :
    (swPart i b).toFinset ⊆ joinCols (tbl (swID i)) := by
  rw [swPart_eq, joinCols]
  cases b
  · exact subset_union_right
  · exact subset_union_left

private theorem swSide (i : Fin 5) :
    Disjoint (Plus i).toFinset (Minus i).toFinset := by
  change Disjoint (swPart i true).toFinset (swPart i false).toFinset
  rw [swPart_eq, swPart_eq]
  exact indexSplit _ (incKnown _) (linKnown _)

private theorem swPick_eq (b : Finset (Fin 5)) (i : Fin 5) :
    pick b i = swPart i (decide (i ∈ b)) := by
  simp [pick, swPart]

private theorem swPick_sub (b : Finset (Fin 5)) (i : Fin 5) :
    (pick b i).toFinset ⊆ A := by
  rw [swPick_eq, swPart_eq]
  exact outer (known _) (linKnown _) _

private theorem swPick_disj (b c : Finset (Fin 5)) {i j : Fin 5} (h : i ≠ j) :
    Disjoint (pick b i).toFinset (pick c j).toFinset := by
  rw [swPick_eq, swPick_eq]
  exact Disjoint.mono (swPart_sub _ _) (swPart_sub _ _) (swPart_sep i j h)

private theorem swPick_same (b : Finset (Fin 5)) (i : Fin 5) :
    same (pick b i).toFinset (pick ∅ i).toFinset := by
  by_cases h : i ∈ b
  · have e : same (indexRows (tbl (swID i)) true) (indexRows (tbl (swID i)) false) :=
      (finishRows _ (known _) (linKnown _) (incKnown _) (lenKnown _) (primeKnown _)
        (lcBalanced _ (prodKnown _) (known _))).2.2.1
    simpa [swPick_eq, swPart_eq, h] using e
  · simp only [pick, h, notMem_empty, ite_false]
    exact fun _ _ => rfl

set_option maxRecDepth 6000 in
set_option maxHeartbeats 2000000 in
theorem swUnique : ∀ i : Fin 5, (Plus i).Nodup ∧ (Minus i).Nodup := by
  decide +kernel

theorem swNodup (b : Finset (Fin 5)) (i : Fin 5) : (pick b i).Nodup := by
  unfold pick
  split
  · exact (swUnique i).1
  · exact (swUnique i).2

private theorem swPick_card (b : Finset (Fin 5)) (i : Fin 5) :
    (pick b i).toFinset.card = swN i := by
  rw [List.toFinset_card_of_nodup (swNodup b i), swPick_eq]
  exact (swRaw _ _).2.1

private theorem swPick_G (b : Finset (Fin 5)) (i : Fin 5) :
    G (pick b i).toFinset = swG i + (if i ∈ b then 1 else 0) := by
  rw [swPick_eq, swPart_eq, sw_Gvalue, (swRaw i _).2.2.1]
  simp

private theorem swPick_H (b : Finset (Fin 5)) (i : Fin 5) :
    LC7.H (pick b i).toFinset = swH i := by
  rw [swPick_eq, swPart_eq, sw_Hvalue, (swRaw i _).2.2.2]

private theorem swSubset (b : Finset (Fin 5)) (I : Finset (Fin 5)) :
    (I.biUnion fun i => (pick b i).toFinset) ⊆ A := by
  intro j hj
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
  exact swPick_sub b i hi

private theorem swCount (b : Finset (Fin 5)) (P : ℕ → Prop) [DecidablePred P] :
    ((rows (sw b)).filter P).card =
      ∑ i, ((rows (pick b i).toFinset).filter P).card := by
  unfold sw
  generalize (univ : Finset (Fin 5)) = I
  induction I using Finset.induction_on with
  | empty => simp [rows]
  | @insert i I h ih =>
    have hd : Disjoint (pick b i).toFinset (I.biUnion (fun j => (pick b j).toFinset)) := by
      refine disjoint_left.mpr ?_
      intro x hx hy
      obtain ⟨j,hj,hj'⟩ := mem_biUnion.mp hy
      have hne : i ≠ j := fun he => h (he.symm ▸ hj)
      exact disjoint_left.mp (swPick_disj b b hne) hx hj'
    have he : (insert i I).biUnion (fun j => (pick b j).toFinset) =
        (pick b i).toFinset ∪ I.biUnion (fun j => (pick b j).toFinset) := by
      ext x
      simp [Finset.mem_biUnion]
    rw [he, sum_insert h, rowAdd (swPick_sub b i) (swSubset b I) hd, ih]

theorem sw_ok (b : Finset (Fin 5)) :
    sw b ⊆ A ∧ same (sw b) (sw ∅) ∧ (sw b).card = 277 ∧
    G (sw b) = 551 + b.card ∧ LC7.H (sw b) = 108 := by
  refine ⟨swSubset b univ, ?_, ?_, ?_, ?_⟩
  · intro d hd
    rw [swCount, swCount]
    exact sum_congr rfl (fun i _ => swPick_same b i d hd)
  · have hd : (↑(univ : Finset (Fin 5)) : Set (Fin 5)).PairwiseDisjoint
        (fun i => (pick b i).toFinset) := by
      intro i _ j _ ne
      exact swPick_disj b b ne
    rw [sw, card_biUnion hd]
    simp_rw [swPick_card]
    decide +kernel
  · rw [G, swCount]
    change (∑ i, G (pick b i).toFinset) = _
    simp_rw [swPick_G]
    rw [sum_add_distrib, show ∑ i, swG i = 551 by decide +kernel]
    simp
  · rw [LC7.H, swCount]
    change (∑ i, LC7.H (pick b i).toFinset) = _
    simp_rw [swPick_H]
    decide +kernel

private theorem swInPart (i : Fin 5) (j : ℕ) (h : j ∈ (Plus i) ∨ j ∈ (Minus i))
    (b : Finset (Fin 5)) : j ∈ sw b ↔ j ∈ pick b i := by
  constructor
  · intro hj
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hj
    by_cases hi : i = l
    · subst l
      exact List.mem_toFinset.mp hl
    have hu : j ∈ joinCols (tbl (swID i)) := by
      rcases h with h|h
      · exact swPart_sub i true (List.mem_toFinset.mpr h)
      · exact swPart_sub i false (List.mem_toFinset.mpr h)
    rw [swPick_eq] at hl
    exact False.elim (disjoint_left.mp (swPart_sep i l hi) hu (swPart_sub _ _ hl))
  · intro hj
    exact mem_biUnion.mpr ⟨i, mem_univ i, List.mem_toFinset.mpr hj⟩

theorem sw_positive (i : Fin 5) (j : ℕ) (h : j ∈ Plus i) (b : Finset (Fin 5)) :
    j ∈ sw b ↔ i ∈ b := by
  have hn : j ∉ Minus i := fun hx =>
    disjoint_left.mp (swSide i) (List.mem_toFinset.mpr h) (List.mem_toFinset.mpr hx)
  rw [swInPart i j (Or.inl h), pick]
  split <;> simp_all

theorem sw_negative (i : Fin 5) (j : ℕ) (h : j ∈ Minus i) (b : Finset (Fin 5)) :
    j ∈ sw b ↔ i ∉ b := by
  have hn : j ∉ Plus i := fun hx =>
    disjoint_left.mp (swSide i) (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr h)
  rw [swInPart i j (Or.inr h), pick]
  split <;> simp_all

theorem sw_deps (j : ℕ) :
    (∀ b, j ∈ sw b ↔ j ∈ sw ∅) ∨
    ∃ i : Fin 5, (∀ b, j ∈ sw b ↔ i ∈ b) ∨ (∀ b, j ∈ sw b ↔ i ∉ b) := by
  by_cases h : ∃ i, j ∈ Plus i ∨ j ∈ Minus i
  · obtain ⟨i,h⟩ := h
    exact Or.inr ⟨i, h.imp (sw_positive i j) (sw_negative i j)⟩
  · have miss (b : Finset (Fin 5)) : j ∉ sw b := by
      intro hj
      obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
      rw [List.mem_toFinset, pick] at hi
      split at hi
      · exact h ⟨i,Or.inl hi⟩
      · exact h ⟨i,Or.inr hi⟩
    exact Or.inl (fun b => iff_of_false (miss b) (miss ∅))

end LC7

namespace LC7
open BandProof Finset

def bigFill : ℕ := 4578760289759681303598096320366266845783755461629139628568635401149770464052162698490177225478031907851711996083567395192379120954540217415204563575280015976515856999585991851520231221316902087830925092530867034466822743026959854684229489023827995945986632843781875556366594854779936576794537683916015332823928086839046865239040974241245610935454735875840123085616408972199199924949237812555654489263264504605845974479388573147833763949167322136127576750091528925889131379907361761043717562800280289480431140067564789487727875816367137736263800781596417337682264187741964172384435077384368742000126217089127230708115507566452206219721535801011343867755838963474997703099661858350662056352500670221448347424821892419213209790412005850823560443576334011795684458130382809183395434587853829410115086143290365298000712112269818635093174231455579296319313461624794197629678391663545051007040832674004546672689859927561758548689182334990557724592729498674147855391385831533395468937342898601386818465235461415137362763178473886506818873753604816130822569711276532571121138063956701932824976754994374673617358674844093603791331522218247994191687951716189145380318684981320454371612606747149829498058168452255663442656940774323032967561413473075041319685682840480435911570328296163593537606496340260377776827760478267442625190472618981094865958528168376216482759456637356546375833502477375011920117088027357769946425785984876523185885817647434937529766150466635032105617155424986179526539682457536454011443416652697085494505418934171373215197936434344933597287986788960741993041081116680971797458670201453553467452506237889549755451476727577217611045788150267618647543603278668463526546840319723687596927078504492159488764311444619628152584776930320732228329195708471622626173866895871145247806167194402381661517516389977842002251721090610010356986302640723696933795250262602097726617447785417448304906685747392843682008827796176697569078084453207751741635555598966133467820410362732049788229746219816212391614887947615859434096682377491675176394433506070113190172198967754112730064297579653402489280571483706258313214660490251397328592069604708774345874225275091816473532337164387959289308793216817110107986360792420414083533948619556866489400902241798212360268893281635261261089791352820041132406828746184262924707573218098815608000230248902264629155020663047987566470098059046744229416307951259302101269691064805291354201231206236177768332710135031415403877651062734490502425714506924709893479739814506063566548064270103466161032930632460441788517344058912196699205567658165136163394005927127397275237216513406123322748856994856586648870008578485036085954198833118699492601743148002956669404926003603594911056096957239230668761302492502189976186727513410648658287424493
def smallFill : ℕ := 237682556707751020218590400661050315730517289970741702446170758891280204570648760934154150168685289831644418123415056733492950842793842005049875036598479864310168976249922802406470136613711617171717735366960660570514989569343055227065308400754918866499399245400386698688310926339717103254346042067660912966220692092347955627385432402590817704978546772273855631012418363917884099720011692006531080340244832388400633457330926707616180868285286486176404168645595391879031748822783052637110186638793962192719209281755645320451529950834796338950981875544541467838197919821959662072605781386128071239398098785217738172146279452874710595445569383543876037956440130499313114894258822361101193165382641423400232302859821326667083343561311161722927932533717810809857718494306486020810171779367392312107070525157930307656445332615542984274330315197611242546105697423150557033086835506381649943471766964168031488501476588349

theorem auditBigFill : bigFill.Coprime (sweep 18 0) :=
  (combine (k := 17) (combine (k := 16) (combine (k := 15) (by decide +kernel) (by decide +kernel)) (combine (k := 15) (by decide +kernel) (by decide +kernel))) (combine (k := 16) (combine (k := 15) (by decide +kernel) (by decide +kernel)) (combine (k := 15) (by decide +kernel) (by decide +kernel))))

theorem auditSmallFill : smallFill.Coprime (sweep 9 0) := by decide +kernel

theorem fillPrime (r : ℕ) (h : check bigFill smallFill r = true) : r.Prime :=
  cert _ _ auditBigFill auditSmallFill r h

def fillTable : List Rec10 :=
  [(22945135669,true,26687,0,0),
   (27115081687,true,0,5387,23251),
   (20749121377,true,75289,92683,50329),
   (20750869297,true,40819,128669,141263),
   (20752968877,true,42979,155539,72883),
   (20755932929,true,28211,32381,27817),
   (20756873317,true,70913,128983,149341),
   (20768911157,true,48371,48179,139133),
   (20784570227,true,63671,163621,70991),
   (20787368599,true,42509,152443,65381),
   (20789810549,true,72139,87697,38603),
   (20790143809,true,56477,35281,29287),
   (20793011999,true,49037,42457,60289),
   (20794461269,true,85847,59509,32647),
   (20796251779,true,56897,83933,70657),
   (20799950659,true,56101,27791,46477),
   (20802091069,true,48821,41957,92413),
   (20808878659,true,34313,30109,24203),
   (20814388799,true,38903,39679,25763),
   (20819582239,true,28163,43013,49871),
   (20827590809,true,116657,36389,23629),
   (20835844369,true,23669,99907,33923),
   (20844147539,true,35447,61861,84857),
   (20844826417,true,67927,39499,167597),
   (20853627589,true,130643,29741,25469),
   (20853778657,true,24469,145289,65609),
   (20856807857,true,23633,35899,31873),
   (20857987459,true,133039,114967,62213),
   (20869848487,true,83423,98773,28439),
   (20873717989,true,67307,46183,178817),
   (20876600617,true,91673,112153,175937),
   (20880472537,true,67589,111847,64381),
   (20884648999,true,78079,77023,114781),
   (20886207347,true,70099,24683,69029),
   (20890750367,true,77731,98963,44269),
   (20904092357,true,32839,118739,172489),
   (20909552267,true,88897,81547,35393),
   (20911301597,true,42019,48449,94421),
   (20928176999,true,83903,150901,146681),
   (20935423877,true,34261,43711,58057),
   (20936144969,true,29269,58189,29429),
   (20937194227,true,33961,157351,69313),
   (20748551539,true,0,40253,34501),
   (20748625559,true,26227,0,52237),
   (20748703487,true,94463,102191,0),
   (20748709867,true,0,72661,84649),
   (20748905867,true,0,71933,117841),
   (20749198409,true,29129,0,50551),
   (20749202429,true,0,93979,185137),
   (20749700269,true,95819,49451,0),
   (20750021927,true,109673,0,112927),
   (20750717719,true,0,77849,46273),
   (20750749709,true,32719,0,92083),
   (20751208237,true,0,40253,159739),
   (20752209139,true,122557,33311,0),
   (20752862657,true,51419,0,31771),
   (20752924847,true,43019,40099,0),
   (20753150969,true,64381,0,75269)]

def okF (x p : ℕ) : Bool :=
  (N ≤ 4*x) && (x < N/2) && check bigFill smallFill (N-x) &&
    if p = 0 then check bigFill smallFill x
    else check bigFill smallFill p && check bigFill smallFill (x / p) && (p * (x/p) == x)
      && (p < x/p) && (N < p^3) && (p ≤ D)

theorem fillChecked : good okF fillTable = true := by decide +kernel

theorem fillLinear : linearOK fillTable = true := by decide +kernel

theorem fillNodup : Filler.Nodup := by decide +kernel

theorem fillLength : Filler.length = 58 := by decide +kernel

theorem fillIndex : Filler.toFinset = indexRows fillTable true := by
  have he : Filler = ((fillTable.filter fun r => r.2.1 == true).map Prod.fst).map addr := by
    decide +kernel
  rw [he]
  ext j
  simp only [indexRows, roots, List.mem_toFinset, List.mem_map, mem_image]

theorem fillUnique : ((inRows fillTable true).map Prod.fst).Nodup := by decide +kernel

theorem fillPrimes : ((inRows fillTable true).map Prod.snd).count 0 = 19 := by decide +kernel

def htags (z : ℕ × ℕ) := if z.2 ≠ 0 ∧ z.2^5 ≤ N^2 then [0] else ([] : List ℕ)

theorem fillHtags : ((inRows fillTable true).flatMap htags).count 0 = 2 := by decide +kernel

end LC7

namespace LC7
open BandProof Finset

theorem fillOkAt (z : ℕ × ℕ) (hz : z ∈ inRows fillTable true) :
    okF z.1 z.2 = true := by
  obtain ⟨r,hr,h⟩ := List.mem_flatMap.mp hz
  exact List.all_eq_true.mp (List.all_eq_true.mp fillChecked r (List.mem_filter.mp hr).1) z h

theorem fillEntry (x p : ℕ) (h : okF x p = true) :
    (N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x) ∧
    (x.Prime ↔ p = 0) ∧ (x.minFac^5 ≤ N^2 ↔ p ≠ 0 ∧ p^5 ≤ N^2) := by
  unfold okF at h
  rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨hl,hu⟩,hq⟩,hm⟩
  have h2 : 2*x < N := by omega
  split_ifs at hm with he
  · have hx := fillPrime _ hm
    have hxl : 20747636910 ≤ x := by unfold N at hl; omega
    have hgt := lt_of_lt_of_le (by decide : N^2 < (20747636910:ℕ)^5)
      (Nat.pow_le_pow_left hxl _)
    rw [hx.minFac_eq]
    refine ⟨⟨hl,h2,fillPrime _ hq,(threshold hl).2.2,?_⟩,iff_of_true hx he,
      iff_of_false (not_le_of_gt hgt) (fun h' => h'.1 he)⟩
    intro hr
    generalize x.sqrt = t at hr
    rw [← hr, pow_two, Nat.prime_mul_iff] at hx
    exact hx.elim (fun h' => h'.1.ne_one h'.2) (fun h' => h'.1.ne_one h'.2)
  · simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
    rcases hm with ⟨⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hf⟩,_⟩
    have ho := pair_info (fillPrime _ ha) (fillPrime _ hb) hd
    rw [hc] at ho
    rw [ho.1]
    exact ⟨⟨hl,h2,fillPrime _ hq,hf,fun e => ho.2.2 ⟨_,e⟩⟩,
      iff_of_false ho.2.1 he, by rw [and_iff_right he]⟩

theorem fillRows : rows Filler.toFinset = full fillTable true := by
  rw [fillIndex, fullRows fillLinear]

theorem fillSubGeneric (S : Finset ℕ) (hk : ∀ j ∈ S, j < k)
    (hrows : rows S = full fillTable true) : S ⊆ A := by
  intro j hj
  refine mem_filter.mpr ⟨mem_range.mpr (hk j hj), ?_⟩
  intro x hx
  have hx' : x ∈ rows S := mem_biUnion.mpr ⟨j,hj,hx⟩
  rw [hrows, full] at hx'
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx')
  exact (fillEntry _ _ (fillOkAt z hz)).1

theorem fillSub : Filler.toFinset ⊆ A := by
  have hlt : Filler.all (fun y => decide (y < k)) = true := by decide +kernel
  refine fillSubGeneric Filler.toFinset ?_ fillRows
  intro j hj
  exact of_decide_eq_true (List.all_eq_true.mp hlt j (List.mem_toFinset.mp hj))

theorem fillG : G Filler.toFinset = 19 := by
  rw [G,fillRows,full,← fillPrimes, List.map_eq_flatMap (f := Prod.snd)]
  refine tableCount _ _ (fun z => [z.2]) 0 fillUnique ?_
  intro z hz
  have h := (fillEntry _ _ (fillOkAt z hz)).2.1
  by_cases e : z.2 = 0
  · simp [e,h.mpr e]
  · simp [e,mt h.mp e]

theorem fillH : LC7.H Filler.toFinset = 2 := by
  rw [LC7.H,fillRows,full]
  refine Eq.trans ?_ fillHtags
  refine tableCount _ _ htags 0 fillUnique ?_
  intro z hz
  have h := (fillEntry _ _ (fillOkAt z hz)).2.2
  by_cases e : z.1.minFac ^ 5 ≤ N ^ 2
  · simp [htags, e, h.mp e]
  · simp [htags, e, mt h.mpr e]

theorem fill_ok : Filler.Nodup ∧ Filler.length = 58 ∧ Filler.toFinset ⊆ A ∧
    G Filler.toFinset = 19 ∧ LC7.H Filler.toFinset = 2 :=
  ⟨fillNodup,fillLength,fillSub,fillG,fillH⟩

end LC7

/- Flip an unused bit to pair even and odd tables. For a nonzero shift,
   the first two moments determine the histogram on the three values 0, 1, 2. -/
namespace LC7
open scoped Classical

def W : Finset (Finset (Fin 5)) := Finset.univ
def E := W.filter fun b => Even b.card
def O := W.filter fun b => Odd b.card

def flipBit (i : Fin 5) (b : Finset (Fin 5)) :=
  if i ∈ b then b.erase i else insert i b

theorem unflip (i : Fin 5) (b : Finset (Fin 5)) : flipBit i (flipBit i b) = b := by
  by_cases h : i ∈ b
  · simp only [flipBit, ite_eq_left h, Finset.notMem_erase, ite_false, Finset.insert_erase h]
  · simp only [flipBit, ite_eq_right h, Finset.mem_insert_self, ite_true, Finset.erase_insert h]

theorem flipOther {i j : Fin 5} (h : j ≠ i) (b : Finset (Fin 5)) :
    j ∈ flipBit i b ↔ j ∈ b := by
  unfold flipBit
  split <;> simp [h]

theorem flipParity (i : Fin 5) (b : Finset (Fin 5)) :
    (flipBit i b ∈ O ↔ b ∈ E) ∧ (flipBit i b ∈ E ↔ b ∈ O) := by
  simp only [O,E,W,Finset.mem_filter,Finset.mem_univ,true_and,Nat.odd_iff,Nat.even_iff]
  by_cases h : i ∈ b
  · have hb := Finset.card_pos.mpr ⟨i,h⟩
    rw [flipBit,ite_eq_left h,Finset.card_erase_of_mem h]
    omega
  · rw [flipBit,ite_eq_right h,Finset.card_insert_of_notMem h]
    omega

def bitRule (R : Finset (Fin 5) → Finset ℕ) :=
  ∀ j : ℕ, (∀ b, j ∈ R b ↔ j ∈ R ∅) ∨
    ∃ i : Fin 5, (∀ b, j ∈ R b ↔ i ∈ b) ∨ (∀ b, j ∈ R b ↔ i ∉ b)

theorem paritySmall (R : Finset (Fin 5) → Finset ℕ) (hbit : bitRule R)
    (J : Finset ℕ) (hJ : J.card ≤ 4) :
    (E.filter fun b => J ⊆ R b).card = (O.filter fun b => J ⊆ R b).card := by
  have hd : ∀ j : ℕ, ∃ t : Fin 5, ∀ i, t ≠ i → ∀ b, j ∈ R (flipBit i b) ↔ j ∈ R b := by
    intro j
    rcases hbit j with hs | ⟨t,hs|hs⟩
    · exact ⟨0,fun i _ b => (hs _).trans (hs b).symm⟩
    · exact ⟨t,fun i hi b => (hs _).trans ((flipOther hi b).trans (hs b).symm)⟩
    · exact ⟨t,fun i hi b => (hs _).trans ((not_congr (flipOther hi b)).trans (hs b).symm)⟩
  let f := fun j => (hd j).choose
  have hlt : (J.image f).card < (Finset.univ : Finset (Fin 5)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact lt_of_le_of_lt (Finset.card_image_le.trans hJ) (by decide)
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  have hs (b : Finset (Fin 5)) (hb : J ⊆ R b) : J ⊆ R (flipBit i b) := by
    intro j hj
    have hne : f j ≠ i := fun h => hi (Finset.mem_image.mpr ⟨j,hj,h⟩)
    exact ((hd j).choose_spec i hne b).mpr (hb hj)
  refine Finset.card_bij' (fun b _ => flipBit i b) (fun b _ => flipBit i b) ?_ ?_
    (fun b _ => unflip i b) (fun b _ => unflip i b)
  · intro b hb
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨(flipParity i b).1.mpr h1, hs b h2⟩
  · intro b hb
    obtain ⟨h1,h2⟩ := Finset.mem_filter.mp hb
    exact Finset.mem_filter.mpr ⟨(flipParity i b).2.mpr h1, hs b h2⟩

theorem passParity (f : Finset (Fin 5) → ℕ) (hf : ∀ b, f b = if b.card = 5 then 1 else 0) :
    (∑ b ∈ O, f b) = (∑ b ∈ E, f b) + 1 := by
  have hc : (Finset.univ : Finset (Fin 5)).card = 5 := by
    rw [Finset.card_univ, Fintype.card_fin]
  have ho : (Finset.univ : Finset (Fin 5)) ∈ O :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,by rw [hc, Nat.odd_iff]⟩
  have he : (Finset.univ : Finset (Fin 5)) ∉ E := by
    intro h
    have h' := (Finset.mem_filter.mp h).2
    rw [hc, Nat.even_iff] at h'
    exact (by decide : ¬ 5 % 2 = 0) h'
  have hfe (b : Finset (Fin 5)) : f b = if b = Finset.univ then 1 else 0 := by
    rw [hf]
    simp only [← Finset.card_eq_iff_eq_univ, Fintype.card_fin]
  simp only [hfe,Finset.sum_ite_eq',ite_eq_left ho,ite_eq_right he,zero_add]

def pq (k : ℕ) (R : Finset (Fin 5) → Finset ℕ) (b : Finset (Fin 5)) (h : ℕ) :=
  ((R b).filter fun j => (j+h) % k ∈ R b).card

def pts (k h j : ℕ) : Finset ℕ := {j,(j+h) % k}

def ind (R : Finset (Fin 5) → Finset ℕ) (b : Finset (Fin 5)) (J : Finset ℕ) : ℕ :=
  if J ⊆ R b then 1 else 0

theorem sumInd {R : Finset (Fin 5) → Finset ℕ} (hbit : bitRule R)
    (J : Finset ℕ) (hJ : J.card ≤ 4) :
    (∑ b ∈ E, ind R b J) = ∑ b ∈ O, ind R b J := by
  simpa only [ind, Finset.card_filter] using paritySmall R hbit J hJ

theorem mulInd (R : Finset (Fin 5) → Finset ℕ) (b : Finset (Fin 5)) (I J : Finset ℕ) :
    ind R b I * ind R b J = ind R b (I ∪ J) := by
  by_cases hi : I ⊆ R b <;> simp [ind, Finset.union_subset_iff, hi]

theorem ptsCard (k h j : ℕ) : (pts k h j).card ≤ 2 :=
  (Finset.card_insert_le _ _).trans (by rw [Finset.card_singleton])

theorem pqSum {k : ℕ} {R : Finset (Fin 5) → Finset ℕ} (hs : ∀ b, R b ⊆ Finset.range k)
    (b : Finset (Fin 5)) (h : ℕ) : pq k R b h = ∑ j ∈ Finset.range k, ind R b (pts k h j) := by
  have he : ((R b).filter fun j => (j+h) % k ∈ R b) =
      ((Finset.range k).filter fun j => pts k h j ⊆ R b) := by
    ext j
    simp only [Finset.mem_filter,pts,Finset.insert_subset_iff,Finset.singleton_subset_iff]
    exact ⟨fun hj => ⟨hs b hj.1,hj⟩, fun hj => hj.2⟩
  rw [pq,he,Finset.card_filter]
  rfl

theorem sumPQ {k : ℕ} {R : Finset (Fin 5) → Finset ℕ} (hs : ∀ b, R b ⊆ Finset.range k)
    (hbit : bitRule R) (h : ℕ) :
    (∑ b ∈ E, pq k R b h) = ∑ b ∈ O, pq k R b h := by
  simp only [pqSum hs]
  rw [Finset.sum_comm (s := E), Finset.sum_comm (s := O)]
  exact Finset.sum_congr rfl fun j _ => sumInd hbit _ ((ptsCard k h j).trans (by decide))

theorem sumPQPQ {k : ℕ} {R : Finset (Fin 5) → Finset ℕ} (hs : ∀ b, R b ⊆ Finset.range k)
    (hbit : bitRule R) (h t : ℕ) :
    (∑ b ∈ E, pq k R b h * pq k R b t) = ∑ b ∈ O, pq k R b h * pq k R b t := by
  simp only [pqSum hs, Finset.sum_mul_sum, mulInd]
  rw [Finset.sum_comm (s := E), Finset.sum_comm (s := O)]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_comm (s := E), Finset.sum_comm (s := O)]
  apply Finset.sum_congr rfl
  intro l _
  exact sumInd hbit _ ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (ptsCard k h j) (ptsCard k t l)))

theorem parityStats (f : Finset (Fin 5) → ℕ) (hf : ∀ b, f b ≤ 2) (s : Finset (Finset (Fin 5))) :
    s.card = (s.filter fun b => f b = 0).card + (s.filter fun b => f b = 1).card +
      (s.filter fun b => f b = 2).card ∧
    (∑ b ∈ s, f b) = (s.filter fun b => f b = 1).card + 2*(s.filter fun b => f b = 2).card ∧
    (∑ b ∈ s, f b * f b) = (s.filter fun b => f b = 1).card +
      4*(s.filter fun b => f b = 2).card := by
  have hv (b) : f b = 0 ∨ f b = 1 ∨ f b = 2 := by have := hf b; omega
  simp only [Finset.card_filter, Finset.mul_sum, ← Finset.sum_add_distrib]
  rw [Finset.card_eq_sum_ones s]
  refine ⟨Finset.sum_congr rfl ?_, Finset.sum_congr rfl ?_, Finset.sum_congr rfl ?_⟩
  all_goals
    intro b _
    rcases hv b with h | h | h <;> rw [h] <;> decide

theorem parityHist (f : Finset (Fin 5) → ℕ) (hf : ∀ b, f b ≤ 2) (hc : E.card = O.card)
    (hs : (∑ b ∈ E, f b) = ∑ b ∈ O, f b)
    (hp : (∑ b ∈ E, f b * f b) = ∑ b ∈ O, f b * f b) (z : ℕ) :
    (E.filter fun b => f b = z).card = (O.filter fun b => f b = z).card := by
  by_cases hz : z ≤ 2
  · obtain ⟨u,v,w⟩ := parityStats f hf E
    obtain ⟨x,y,t⟩ := parityStats f hf O
    rcases show z = 0 ∨ z = 1 ∨ z = 2 by omega with rfl | rfl | rfl <;> omega
  · have hem (s : Finset (Finset (Fin 5))) : (s.filter fun b => f b = z) = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro b hb
      exact hz ((Finset.mem_filter.mp hb).2 ▸ hf b)
    rw [hem, hem]

theorem parity (R : Finset (Fin 5) → Finset ℕ)
    (hsub : ∀ b, R b ⊆ Finset.range (3^20)) (hcard : ∀ b, (R b).card = 335)
    (hbit : ∀ j : ℕ, (∀ b, j ∈ R b ↔ j ∈ R ∅) ∨
      ∃ i : Fin 5, (∀ b, j ∈ R b ↔ i ∈ b) ∨ (∀ b, j ∈ R b ↔ i ∉ b))
    (hq : ∀ h ∈ Finset.range (3^20), h ≠ 0 → ∀ b,
      ((R b).filter fun j => (j+h) % (3^20) ∈ R b).card ≤ 2) :
    let L := Finset.range (3^20)
    let q := fun (b : Finset (Fin 5)) (h : ℕ) =>
      ((R b).filter fun j => (j+h) % (3^20) ∈ R b).card
    (∀ J : Finset ℕ, J.card ≤ 4 →
      (E.filter fun b => J ⊆ R b).card = (O.filter fun b => J ⊆ R b).card) ∧
    (∀ h ∈ L, ∀ z : ℕ, (E.filter fun b => q b h = z).card = (O.filter fun b => q b h = z).card) ∧
    (∀ h ∈ L, ∀ t ∈ L, (∑ b ∈ E, q b h * q b t) = ∑ b ∈ O, q b h * q b t) := by
  have hc : E.card = O.card := by
    simpa using paritySmall R hbit ∅ (by simp)
  refine ⟨paritySmall R hbit, ?_, fun h _ t _ => sumPQPQ hsub hbit h t⟩
  intro h hh z
  by_cases h0 : h = 0
  · subst h
    have hu (b) : pq (3^20) R b 0 = 335 := by
      rw [pq, Finset.filter_true_of_mem, hcard]
      intro j hj
      rw [Nat.add_zero, Nat.mod_eq_of_lt (Finset.mem_range.mp (hsub b hj))]
      exact hj
    change (E.filter fun b => pq (3^20) R b 0 = z).card =
      (O.filter fun b => pq (3^20) R b 0 = z).card
    by_cases he : 335 = z
    · simp only [hu, he, Finset.filter_true, hc]
    · simp only [hu, he, Finset.filter_false]
  · exact parityHist (fun b => pq (3^20) R b h) (hq h hh h0) hc
      (sumPQ hsub hbit h) (sumPQPQ hsub hbit h h) z

end LC7

namespace LC7
open BandProof Finset

def R (b : Finset (Fin 5)) : Finset ℕ := sw b ∪ Filler.toFinset

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1600000 in
private theorem swFillTest : ∀ i, ((Plus i ++ Minus i).all
    (fun j => !(Filler.contains j))) = true := by
  decide +kernel

private theorem swFillSep (i : Fin 5) (j : ℕ) (hj : j ∈ Plus i ∨ j ∈ Minus i) :
    j ∉ Filler.toFinset := by
  have hit := List.all_eq_true.mp (swFillTest i) j (List.mem_append.mpr hj)
  simpa using hit

theorem swFillDisjoint (b : Finset (Fin 5)) : Disjoint (sw b) Filler.toFinset := by
  apply disjoint_left.mpr
  intro j hj
  obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
  rw [List.mem_toFinset, pick] at hi
  split at hi
  · exact swFillSep i j (Or.inl hi)
  · exact swFillSep i j (Or.inr hi)

theorem Rpositive (i : Fin 5) (j : ℕ) (h : j ∈ Plus i) (b : Finset (Fin 5)) :
    j ∈ R b ↔ i ∈ b := by
  rw [R, mem_union, sw_positive i j h, or_iff_left (swFillSep i j (Or.inl h))]

theorem Rdepen : bitRule R := by
  intro j
  by_cases h : j ∈ Filler.toFinset
  · left
    intro b
    exact iff_of_true (mem_union_right _ h) (mem_union_right _ h)
  have hmem (b : Finset (Fin 5)) : j ∈ R b ↔ j ∈ sw b := by
    rw [R, mem_union, or_iff_left h]
  simpa only [hmem] using sw_deps j

theorem good :
    (∀ b, R b ⊆ A ∧ same (R b) (R ∅) ∧ (R b).card = 335 ∧
      G (R b) = 570 + b.card ∧ LC7.H (R b) = 110) ∧ bitRule R := by
  refine ⟨?_, Rdepen⟩
  intro b
  obtain ⟨hs,hd,hc,hg,hh⟩ := sw_ok b
  have sep := swFillDisjoint b
  unfold R
  refine ⟨union_subset hs fillSub, ?_, ?_, ?_, ?_⟩
  · intro d h
    rw [rowAdd hs fillSub sep, rowAdd (sw_ok ∅).1 fillSub (swFillDisjoint ∅), hd d h]
  · rw [card_union_of_disjoint sep,hc,List.toFinset_card_of_nodup fillNodup,fillLength]
  · change ((rows _).filter Nat.Prime).card = _
    rw [rowAdd hs fillSub sep]
    change G (sw b) + G Filler.toFinset = _
    rw [hg, fillG]
    omega
  · rw [LC7.H, rowAdd hs fillSub sep]
    change LC7.H (sw b) + LC7.H Filler.toFinset = _
    rw [hh, fillH]

private theorem swAll (i : Fin 5) (j : ℕ) (h : j ∈ Plus i ∨ j ∈ Minus i) :
    j ∈ allJ := by
  simp only [allJ, List.mem_append]
  fin_cases i <;> simp only [Fin.reduceFinMk] at h <;> tauto

theorem Rsub (b : Finset (Fin 5)) : R b ⊆ allJ.toFinset := by
  intro j hj
  rw [List.mem_toFinset]
  rcases mem_union.mp hj with hj|hj
  · obtain ⟨i,_,hi⟩ := mem_biUnion.mp hj
    rw [List.mem_toFinset, pick] at hi
    split at hi
    · exact swAll i j (Or.inl hi)
    · exact swAll i j (Or.inr hi)
  · exact List.mem_append.mpr (Or.inr (List.mem_toFinset.mp hj))

end LC7

namespace LC7
open BandProof Finset

def M (S : Finset ℕ) : ℤ := 30*(LC7.H S : ℤ) + 10*(G S : ℤ) - 27*(S.card : ℤ)
def pass (S : Finset ℕ) : ℕ := if 0 ≤ M S then 1 else 0
def q (b : Finset (Fin 5)) (h : ℕ) := ((R b).filter fun j => (j+h) % k ∈ R b).card

theorem pass_eq (b : Finset (Fin 5)) : pass (R b) = if b.card = 5 then 1 else 0 := by
  obtain ⟨_,_,hc,hg,hh⟩ := good.1 b
  have hb : b.card ≤ 5 := by
    simpa using b.card_le_univ
  rw [pass, M, hh, hg, hc]
  split_ifs <;> omega

private def endProd (l : List ℕ) := (l.map BandProof.key).prod
private def shifted (h : ℕ) (exc : List ℕ) :=
  (allJ.filter fun j => !(exc.contains j)).map (fun j => (j+h) % k)

set_option maxRecDepth 12000 in
set_option maxHeartbeats 2000000 in
private theorem endGcd :
    Nat.gcd (endProd allJ) (endProd (shifted 194884791 [2586173,903864588])) = 1 ∧
    Nat.gcd (endProd allJ) (endProd (shifted 22415841 [14153493])) = 1 ∧
    Nat.gcd (endProd allJ) (endProd (shifted 1 [])) = 1 := by
  decide +kernel

private theorem div_endProd {j : ℕ} {l : List ℕ} (h : j ∈ l) :
    BandProof.key j ∣ endProd l := by
  induction l with
  | nil => simp at h
  | cons x l ih =>
    rw [endProd, List.map_cons, List.prod_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact dvd_mul_right _ _
    · exact dvd_mul_of_dvd_right (ih h) _

private theorem endHit (h : ℕ) (exc : List ℕ)
    (hg : Nat.gcd (endProd allJ) (endProd (shifted h exc)) = 1)
    {j : ℕ} (hj : j ∈ allJ) (hz : (j+h) % k ∈ allJ) :
    j ∈ exc := by
  by_contra hn
  have hs : (j+h) % k ∈ shifted h exc := by
    refine List.mem_map.mpr ⟨j, List.mem_filter.mpr ⟨hj,?_⟩, rfl⟩
    simp [hn]
  have hd := Nat.dvd_gcd (div_endProd hz) (div_endProd hs)
  rw [hg, Nat.dvd_one] at hd
  have hr : (j+h) % k < k := Nat.mod_lt _ (by decide)
  unfold BandProof.key N k at *
  omega

private theorem q_exc (b : Finset (Fin 5)) (h : ℕ) (exc : List ℕ)
    (hg : Nat.gcd (endProd allJ) (endProd (shifted h exc)) = 1) :
    q b h = (exc.toFinset.filter (fun j => j ∈ R b ∧ (j+h) % k ∈ R b)).card := by
  apply congrArg Finset.card
  ext j
  rw [Finset.mem_filter, Finset.mem_filter, List.mem_toFinset]
  exact ⟨fun ⟨hj,hz⟩ => ⟨endHit h exc hg (List.mem_toFinset.mp (Rsub b hj))
    (List.mem_toFinset.mp (Rsub b hz)),hj,hz⟩, fun h => h.2⟩

private theorem q_a (b : Finset (Fin 5)) :
    q b 194884791 = 2 ↔ (0 : Fin 5) ∈ b ∧ (1 : Fin 5) ∈ b ∧ (2 : Fin 5) ∈ b := by
  have v0 := Rpositive 0 197470964 (by decide +kernel) b
  have v1 := Rpositive 1 2586173 (by decide +kernel) b
  have v2 := Rpositive 2 903864588 (by decide +kernel) b
  have vf : 1098749379 ∈ R b := mem_union_right _ (by
    rw [List.mem_toFinset]
    decide +kernel)
  rw [q_exc b 194884791 [2586173,903864588] endGcd.1,
    show (2 : ℕ) = ([2586173,903864588] : List ℕ).toFinset.card by decide +kernel,
    Finset.card_filter_eq_iff]
  simp only [List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false]
  have u : (2586173 + 194884791) % k = 197470964 := by decide +kernel
  have v : (903864588 + 194884791) % k = 1098749379 := by decide +kernel
  constructor
  · intro h
    have h₁ := h 2586173 (Or.inl rfl)
    have h₂ := h 903864588 (Or.inr rfl)
    rw [u] at h₁
    exact ⟨v0.mp h₁.2, v1.mp h₁.1, v2.mp h₂.1⟩
  · rintro ⟨h₀,h₁,h₂⟩ j (rfl|rfl)
    · rw [u]
      exact ⟨v1.mpr h₁,v0.mpr h₀⟩
    · rw [v]
      exact ⟨v2.mpr h₂,vf⟩

private theorem q_t (b : Finset (Fin 5)) :
    q b 22415841 = 1 ↔ (3 : Fin 5) ∈ b ∧ (4 : Fin 5) ∈ b := by
  have v3 := Rpositive 3 14153493 (by decide +kernel) b
  have v4 := Rpositive 4 36569334 (by decide +kernel) b
  rw [q_exc b 22415841 [14153493] endGcd.2.1,
    show (1 : ℕ) = ([14153493] : List ℕ).toFinset.card by decide +kernel,
    Finset.card_filter_eq_iff]
  simp only [List.mem_toFinset, List.mem_singleton, forall_eq,
    show (14153493 + 22415841) % k = 36569334 by decide +kernel, v3, v4]

private theorem q_one (b : Finset (Fin 5)) : q b 1 = 0 := by
  rw [q_exc b 1 [] endGcd.2.2]
  simp

private theorem q_both (b : Finset (Fin 5)) :
    (q b 194884791 = 2 ∧ q b 22415841 = 1) ↔ b.card = 5 := by
  rw [q_a, q_t]
  have h : ∀ u : Finset (Fin 5),
      ((0 ∈ u ∧ 1 ∈ u ∧ 2 ∈ u) ∧ (3 ∈ u ∧ 4 ∈ u)) ↔ u.card = 5 := by
    decide +kernel
  exact h b

theorem endpoints :
    ∃ a ∈ Finset.range k, ∃ t ∈ Finset.range k, ∃ c ∈ Finset.range k,
    ∃ d ∈ Finset.range k, ∃ e ∈ Finset.range k, ∀ b,
      (pass (R b) : ℤ) = (if q b a = 2 ∧ q b t = 1 then 1 else 0) +
        (q b t : ℤ)*((q b c : ℤ) + (q b d : ℤ) - (q b e : ℤ)) := by
  have ha : 194884791 ∈ Finset.range k := mem_range.mpr (by decide +kernel)
  have ht : 22415841 ∈ Finset.range k := mem_range.mpr (by decide +kernel)
  have hc : 1 ∈ Finset.range k := mem_range.mpr (by decide +kernel)
  refine ⟨_,ha,_,ht,_,hc,_,hc,_,hc,?_⟩
  intro b
  simp only [pass_eq, q_one, q_both]
  by_cases h : b.card = 5 <;> simp [h]

end LC7

namespace LC7
open Finset

def residue (p : ℕ × ℕ) : ℕ := (p.2 % (3^15) + 3^15 - p.1 % (3^15)) % (3^15)

def score (U : Finset ℕ) (r : ℕ) : ℕ :=
  ((U ×ˢ U).filter (fun p => residue p = r)).card

theorem cyclicFold {α : Type} (s : Finset α) (f : α → ℕ) (m B : ℕ)
    (hm : 0 < m) (hB : s.card < B) (hf : ∀ i ∈ s, f i < 2*m) :
    let t := ∑ i ∈ s, B ^ (f i)
    t % (B ^ m) + t / (B ^ m) =
      ∑ r ∈ range m, (s.filter fun i => f i % m = r).card * B ^ r := by
  let lo (i : α) := if f i < m then B ^ (f i) else 0
  let hi (i : α) := if f i < m then 0 else B ^ (f i - m)
  have hb : 0 < B := Nat.zero_lt_of_lt hB
  have low : (∑ i ∈ s, lo i) < B ^ m := by
    have bound : ∀ i ∈ s, lo i ≤ B ^ (m-1) := by
      intro i _
      unfold lo
      split
      · exact Nat.pow_le_pow_right hb (by omega)
      · exact Nat.zero_le _
    apply lt_of_le_of_lt (sum_le_card_nsmul s lo (B ^ (m-1)) bound)
    rw [smul_eq_mul]
    have he : B ^ m = B * B ^ (m-1) := by
      calc
        B ^ m = B ^ (1 + (m-1)) := congrArg (fun k : ℕ => B^k) (by omega)
        _ = _ := by rw [pow_add, pow_one]
    rw [he]
    exact Nat.mul_lt_mul_of_pos_right hB (Nat.pow_pos hb)
  have hs : (∑ i ∈ s, B ^ (f i)) =
      (∑ i ∈ s, lo i) + B ^ m * (∑ i ∈ s, hi i) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl ?_
    intro i _
    by_cases h : f i < m
    · simp [lo, hi, h]
    · simp only [lo, hi, ite_eq_right h, zero_add, ← pow_add, Nat.add_sub_of_le (le_of_not_gt h)]
  dsimp only
  rw [hs, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.pow_pos hb),
    Nat.mod_eq_of_lt low, Nat.div_eq_of_lt low, zero_add, ← sum_add_distrib]
  have hs' : ∀ i ∈ s, f i % m ∈ range m := fun i _ => mem_range.mpr (Nat.mod_lt _ hm)
  rw [← sum_fiberwise_of_maps_to hs' (fun i => lo i + hi i)]
  refine sum_congr rfl ?_
  intro r _
  rw [← smul_eq_mul]
  apply sum_eq_card_nsmul
  intro i hi'
  obtain ⟨his,hir⟩ := mem_filter.mp hi'
  rw [← hir]
  by_cases h : f i < m
  · simp [lo, hi, h, Nat.mod_eq_of_lt h]
  · have hh := hf i his
    have hlt : f i - m < m := by omega
    rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt hlt]
    simp [lo, hi, h]

theorem cyclicGeneral (U : Finset ℕ) (m B : ℕ)
    (hm : 0 < m) (hB : U.card * U.card < B) :
    let t := (∑ j ∈ U, B ^ (j % m)) * (∑ j ∈ U, B ^ (m - j % m))
    t % (B ^ m) + t / (B ^ m) =
      ∑ r ∈ range m,
        ((U ×ˢ U).filter fun p => (p.2 % m + m - p.1 % m) % m = r).card * B ^ r := by
  let f (p : ℕ × ℕ) := p.2 % m + m - p.1 % m
  have hf : ∀ i ∈ U ×ˢ U, f i < 2*m := by
    intro i _
    have h := Nat.mod_lt i.2 hm
    unfold f
    omega
  have hp : (∑ j ∈ U, B ^ (j % m)) * (∑ j ∈ U, B ^ (m - j % m)) =
      ∑ p ∈ U ×ˢ U, B ^ (f p) := by
    rw [mul_comm, sum_mul_sum, sum_product]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    change B ^ (m - i % m) * B ^ (j % m) = B ^ (j % m + m - i % m)
    rw [mul_comm, ← pow_add, Nat.add_sub_assoc (Nat.mod_lt i hm).le]
  dsimp only
  rw [hp]
  exact cyclicFold (U ×ˢ U) f m B hm (by rw [card_product]; exact hB) hf

theorem cyclic_product (U : Finset ℕ) (hcard : U.card = 612) :
    let t := (∑ j ∈ U, (2^20 : ℕ)^(j % (3^15))) *
      (∑ j ∈ U, (2^20 : ℕ)^(3^15-j % (3^15)))
    t % ((2^20)^(3^15)) + t / ((2^20)^(3^15)) =
      ∑ r ∈ Finset.range (3^15), score U r * (2^20)^r :=
  cyclicGeneral U (3^15) (2^20) (by decide) (by rw [hcard]; decide)

end LC7

namespace LC7

theorem geoDigitsAux (n : ℕ) :
    (∑ i ∈ Finset.range n, (2^20 : ℕ)^i) = ((2^20)^n - 1)/(2^20 - 1) := by
  have hs := geom_sum_mul_add ((2 : ℕ)^20 - 1) n
  rw [Nat.sub_add_cancel (show 1 ≤ (2 : ℕ)^20 by decide)] at hs
  rw [← hs, Nat.add_sub_cancel, Nat.mul_div_cancel _ (by decide)]

theorem geoDigits :
    (∑ i ∈ Finset.range (3^15), (2^20 : ℕ)^i) = ((2^20)^(3^15) - 1)/(2^20 - 1) :=
  geoDigitsAux _

theorem digitStep (n : ℕ) (v : ℕ → ℕ) :
    (∑ i ∈ Finset.range (n+1), v i * (2^20)^i) =
      2^20 * (∑ i ∈ Finset.range n, v (i+1) * (2^20)^i) + v 0 := by
  rw [Finset.sum_range_succ', pow_zero, mul_one, Finset.mul_sum]
  apply congrArg (· + v 0)
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_succ, ← mul_assoc, mul_comm _ (2^20)]

theorem testDigit (n : ℕ) (v : ℕ → ℕ) (h : ∀ i < n, v i < 2^20) (i : ℕ) (hi : i < n) :
    (∑ j ∈ Finset.range n, v j * (2^20)^j).testBit (20*i+19) = (v i).testBit 19 := by
  induction n generalizing i v with
  | zero => omega
  | succ n ih =>
    rw [digitStep, Nat.testBit_two_pow_mul_add _ (h 0 (by omega))]
    cases i with
    | zero => rfl
    | succ i =>
      rw [ite_eq_right (by omega), show 20*(i+1)+19-20 = 20*i+19 by omega]
      exact ih (fun j => v (j+1)) (fun j hj => h (j+1) (by omega)) i (by omega)

theorem digitHighAux (n : ℕ) (v : ℕ → ℕ) (h : ∀ i < n, v i < 2^20)
    (hcheck : ((∑ i ∈ Finset.range n, v i * (2^20)^i) &&&
      (2^19 * (((2^20)^n - 1) / (2^20 - 1)))) = 0) : ∀ i < n, v i < 2^19 := by
  rw [← geoDigitsAux, Finset.mul_sum] at hcheck
  intro i hi
  by_contra hl
  have hn : 2^19 ≤ v i := Nat.le_of_not_gt hl
  have hp := Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hn (h i hi)
  have hh := congrArg (fun x : ℕ => x.testBit (20*i+19)) hcheck
  have hc := testDigit n (fun _ => 2^19) (fun _ _ => by decide) i hi
  simp only [Nat.testBit_and, testDigit n v h i hi, hc, hp,
    Nat.testBit_two_pow_self, Nat.zero_testBit] at hh
  exact Bool.noConfusion hh

theorem digitHigh (v : ℕ → ℕ) (h : ∀ i < (3^15 : ℕ), v i < 2^20)
    (hcheck : ((∑ i ∈ Finset.range (3^15), v i * (2^20)^i) &&&
      (2^19 * (((2^20)^(3^15) - 1) / (2^20 - 1)))) = 0) : ∀ i < 3^15, v i < 2^19 :=
  digitHighAux _ v h hcheck

end LC7

/- Bias the digit for each residue so that its top bit detects a violation. -/
namespace LC7

def biasedScore (a : ℕ → ℕ) (B : Finset ℕ) (r : ℕ) : ℕ :=
  a r + (2^19 - 3) - (if r ∈ B then 1 else 0) - (if r = 0 then 612 else 0)

theorem biasedSum (n : ℕ) (hn : 0 < n) (a : ℕ → ℕ) (B : Finset ℕ)
    (hb : B ⊆ Finset.range n) :
    (∑ r ∈ Finset.range n, a r * (2^20)^r) +
      (2^19 - 3) * ((((2^20)^n : ℕ) - 1) / (2^20 - 1)) -
      (∑ r ∈ B, (2^20 : ℕ)^r) - 612 =
    ∑ r ∈ Finset.range n, biasedScore a B r * (2^20)^r := by
  have h1 : (∑ r ∈ Finset.range n, (if r ∈ B then 1 else 0) * (2^20 : ℕ)^r) =
      ∑ r ∈ B, (2^20 : ℕ)^r := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr hb]
  have h2 : (∑ r ∈ Finset.range n, (if r = 0 then 612 else 0) * (2^20 : ℕ)^r) = 612 := by
    simp only [ite_mul, zero_mul]
    rw [Finset.sum_ite_eq', ite_eq_left (Finset.mem_range.mpr hn), pow_zero, mul_one]
  have hadd : (∑ r ∈ Finset.range n, a r * (2^20)^r) +
      (2^19 - 3) * ((((2^20)^n : ℕ) - 1) / (2^20 - 1)) =
      (∑ r ∈ Finset.range n, biasedScore a B r * (2^20)^r) + 612 +
        (∑ r ∈ B, (2^20 : ℕ)^r) := by
    rw [← geoDigitsAux, Finset.mul_sum, ← h1, ← h2]
    simp only [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro r _
    simp only [← add_mul]
    apply congrArg (· * (2^20 : ℕ)^r)
    unfold biasedScore
    split_ifs <;> omega
  rw [hadd, Nat.add_sub_cancel, Nat.add_sub_cancel]

theorem scoreBound (U B : Finset ℕ) (hc : U.card = 612) (hb : B ⊆ Finset.range (3^15))
    (ht : let t := (∑ j ∈ U, (2^20 : ℕ)^(j % (3^15))) *
      (∑ j ∈ U, (2^20 : ℕ)^(3^15 - j % (3^15)))
      (t % ((2^20)^(3^15)) + t / ((2^20)^(3^15)) +
        (2^19 - 3) * ((((2^20)^(3^15) : ℕ) - 1) / (2^20 - 1)) -
        (∑ r ∈ B, (2^20 : ℕ)^r) - 612) &&&
        (2^19 * ((((2^20)^(3^15) : ℕ) - 1) / (2^20 - 1))) = 0) :
    ∀ r < (3^15 : ℕ), score U r ≤ 2 + (if r ∈ B then 1 else 0) +
      (if r = 0 then 612 else 0) := by
  have hlim : ∀ r < (3^15 : ℕ), biasedScore (score U) B r < 2^20 := by
    intro r _
    have hr : score U r ≤ 612*612 := by
      unfold score
      apply le_trans (Finset.card_filter_le _ _)
      rw [Finset.card_product, hc]
    unfold biasedScore
    omega
  have hp := cyclic_product U hc
  dsimp only at hp ht
  rw [hp, biasedSum _ (by decide) (score U) B hb] at ht
  intro r hr
  have hs := digitHigh (biasedScore (score U) B) hlim ht r hr
  unfold biasedScore at hs
  omega

end LC7

namespace LC7
open Finset

def trueShift (p : ℕ × ℕ) := (p.2 + 3^20 - p.1 % (3^20)) % (3^20)

theorem shift_residue (j h : ℕ) : residue (j,(j+h) % (3^20)) = h % (3^15) := by
  unfold residue
  dsimp only
  rw [Nat.mod_mod_of_dvd _ (by decide : (3^15:ℕ) ∣ 3^20)]
  omega

theorem shift_real (j h : ℕ) (hh : h < 3^20) :
    trueShift (j,(j+h) % (3^20)) = h := by
  unfold trueShift
  dsimp only
  omega

theorem diagonal_residue (j : ℕ) : residue (j,j) = 0 := by
  unfold residue
  dsimp only
  omega

theorem diagonal_shift (j : ℕ) : trueShift (j,j) = 0 := by
  unfold trueShift
  dsimp only
  omega

def okWit (t : ℕ × ℕ × ℕ × ℕ) : Bool :=
  allJ.contains t.1 && allJ.contains t.2.1 && allJ.contains t.2.2.1 &&
  allJ.contains t.2.2.2 &&
  decide (residue (t.1,t.2.1) ≠ 0 ∧ residue (t.1,t.2.1) = residue t.2.2 ∧
    trueShift (t.1,t.2.1) ≠ trueShift t.2.2)

theorem allWit : wit.all okWit = true := by decide +kernel

theorem witness_generic (l : List ℕ) (a b c d h : ℕ)
    (ha : a ∈ l) (hb : b ∈ l) (hc : c ∈ l) (hd : d ∈ l)
    (he : residue (a,b) = residue (c,d))
    (hne : trueShift (a,b) ≠ trueShift (c,d)) :
    ∃ p ∈ l.toFinset ×ˢ l.toFinset, residue p = residue (a,b) ∧ trueShift p ≠ h := by
  by_cases hs : trueShift (a,b) = h
  · exact ⟨(c,d),mem_product.mpr ⟨List.mem_toFinset.mpr hc, List.mem_toFinset.mpr hd⟩,
      he.symm,fun e => hne (hs.trans e.symm)⟩
  · exact ⟨(a,b),mem_product.mpr ⟨List.mem_toFinset.mpr ha, List.mem_toFinset.mpr hb⟩,
      rfl,hs⟩

theorem witness_pair (r h : ℕ) (hr : r ∈ obstacles.toFinset) :
    r ≠ 0 ∧ ∃ p ∈ allJ.toFinset ×ˢ allJ.toFinset, residue p = r ∧ trueShift p ≠ h := by
  obtain ⟨t,ht,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
  have hw := List.all_eq_true.mp allWit t ht
  simp only [okWit, Bool.and_eq_true, List.contains_iff_mem, decide_eq_true_eq] at hw
  obtain ⟨⟨⟨⟨ha,hb⟩,hc⟩,hd⟩,hn,he,hne⟩ := hw
  exact ⟨hn,witness_generic allJ t.1 t.2.1 t.2.2.1 t.2.2.2 h ha hb hc hd he hne⟩

theorem cyclicWithWitness (U W : Finset ℕ)
    (hw : ∀ r h : ℕ, r ∈ W →
      r ≠ 0 ∧ ∃ p ∈ U ×ˢ U, residue p = r ∧ trueShift p ≠ h)
    (hb : ∀ r < (3^15:ℕ), score U r ≤
      2 + (if r ∈ W then 1 else 0) + (if r=0 then 612 else 0))
    (hc : U.card = 612) (S : Finset ℕ) (hS : S ⊆ U)
    (h : ℕ) (hh : h < 3^20) (hne : h ≠ 0) :
    (S.filter fun j => (j+h) % (3^20) ∈ S).card ≤ 2 := by
  let r := h % (3^15)
  let P := ((U ×ˢ U).filter fun p => residue p = r)
  let T := S.filter fun j => (j+h) % (3^20) ∈ S
  let f (j : ℕ) := (j,(j+h) % (3^20))
  let F := T.image f
  have hi : Function.Injective f := fun _ _ e => congrArg Prod.fst e
  have hcard : F.card = T.card := card_image_of_injective _ hi
  have hs : F ⊆ P := by
    intro p hp
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
    obtain ⟨hj,hj'⟩ := mem_filter.mp hj
    exact mem_filter.mpr ⟨mem_product.mpr ⟨hS hj,hS hj'⟩, shift_residue j h⟩
  have ht : ∀ p ∈ F, trueShift p = h := by
    intro p hp
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    exact shift_real j h hh
  have hbound : P.card ≤ 2 + (if r ∈ W then 1 else 0) +
      (if r=0 then 612 else 0) := hb r (Nat.mod_lt _ (by decide))
  change T.card ≤ 2
  rw [← hcard]
  by_cases he : r ∈ W
  · obtain ⟨hr,p,hp,hpr,hph⟩ := hw r h he
    have hlt : F.card < P.card := card_lt_card ((ssubset_iff_of_subset hs).mpr
      ⟨p,mem_filter.mpr ⟨hp,hpr⟩,fun hf => hph (ht p hf)⟩)
    simp only [ite_eq_left he, ite_eq_right hr] at hbound
    omega
  · simp only [ite_eq_right he] at hbound
    by_cases hr : r = 0
    · simp only [ite_eq_left hr] at hbound
      let g (j : ℕ) := (j,j)
      let D := U.image g
      have hg : Function.Injective g := fun _ _ e => congrArg Prod.fst e
      have hd : D.card = 612 := (card_image_of_injective U hg).trans hc
      have hdsub : D ⊆ P := by
        intro p hp
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hp
        exact mem_filter.mpr ⟨mem_product.mpr ⟨hj,hj⟩,(diagonal_residue j).trans hr.symm⟩
      have hdis : Disjoint F D := by
        refine disjoint_left.mpr ?_
        intro p hp hpd
        obtain ⟨j,_,rfl⟩ := mem_image.mp hpd
        exact hne ((ht _ hp).symm.trans (diagonal_shift j))
      have hu := card_le_card (union_subset hs hdsub)
      rw [card_union_of_disjoint hdis,hd] at hu
      omega
    · simp only [ite_eq_right hr] at hbound
      exact (card_le_card hs).trans hbound

theorem cyclicBound
    (hb : ∀ r < (3^15:ℕ), score allJ.toFinset r ≤
      2 + (if r ∈ obstacles.toFinset then 1 else 0) + (if r=0 then 612 else 0))
    (hc : allJ.toFinset.card = 612) (S : Finset ℕ) (hS : S ⊆ allJ.toFinset)
    (h : ℕ) (hh : h < 3^20) (hne : h ≠ 0) :
    (S.filter fun j => (j+h) % (3^20) ∈ S).card ≤ 2 :=
  cyclicWithWitness allJ.toFinset obstacles.toFinset witness_pair hb hc S hS h hh hne

end LC7

namespace LC7

theorem encpow (a : ℕ) : powB a = (2^20)^a := by
  rw [powB, Nat.shiftLeft_eq, one_mul, w, pow_mul]

theorem encsum (n : ℕ) (l : List ℕ) (h : ∀ a ∈ l, a < 2^n) :
    encode n l = (l.map (fun a => (2^20)^a)).sum := by
  induction n generalizing l with
  | zero =>
    rw [encode]
    induction l with
    | nil => rfl
    | cons a l ih =>
      have ha := h a (List.mem_cons_self ..)
      have ih' := ih fun b hb => h b (List.mem_cons_of_mem a hb)
      rw [List.length_cons, ih', List.map_cons, List.sum_cons, show a=0 by omega, pow_zero, add_comm]
  | succ n ih =>
    cases l with
    | nil => simp [encode]
    | cons a l =>
      cases l with
      | nil => simp [encode, encpow]
      | cons b l =>
        let L := a :: b :: l
        let p := fun r : ℕ => decide (r < 2^n)
        let f := fun r : ℕ => (2^20 : ℕ)^r
        have hw : ∀ x ∈ L.filter (not ∘ p), 2^n ≤ x := by
          intro x hx
          have e := (List.mem_filter.mp hx).2
          simpa [p] using e
        have hr : ∀ x ∈ (L.filter (not ∘ p)).map (· - 2^n), x < 2^n := by
          intro x hx
          obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
          have hy' := h y (List.mem_filter.mp hy).1
          rw [pow_succ] at hy'
          omega
        have hl : ∀ x ∈ L.filter p, x < 2^n :=
          fun _ hx => of_decide_eq_true (List.mem_filter.mp hx).2
        have ht : (((L.filter (not ∘ p)).map (· - 2^n)).map f).sum * 2^(w*2^n) =
            ((L.filter (not ∘ p)).map f).sum := by
          rw [List.map_map, ← List.sum_map_mul_right (R := ℕ)]
          congr 1
          apply List.map_congr_left
          intro x hx
          dsimp only [f, Function.comp_apply]
          rw [w, pow_mul, ← pow_add, Nat.sub_add_cancel (hw x hx)]
        have he := ((List.filter_append_perm p L).map f).sum_eq
        rw [List.map_append,List.sum_append] at he
        rw [encode]
        pick_goal 2
        · simp
        pick_goal 2
        · simp
        change encode n (L.partition p).1 +
          (encode n ((L.partition p).2.map (· - 2^n)) <<< (w * 2^n)) = (L.map f).sum
        rw [List.partition_eq_filter_filter, Nat.shiftLeft_eq, ih _ hl, ih _ hr]
        exact (congrArg (fun x => ((L.filter p).map f).sum + x) ht).trans he

theorem obBound (j : ℕ) (hj : j ∈ obstacles) : j < 3^15 := by
  obtain ⟨t,_,rfl⟩ := List.mem_map.mp hj
  exact Nat.mod_lt _ (by decide : 0 < m)

set_option maxRecDepth 5000 in
theorem allJlen : allJ.length = 612 := by decide +kernel
set_option maxRecDepth 5000 in
theorem allJnd : allJ.Nodup := by
  have h : ∀ i : Fin 16, (allJ.filter (fun x => x % 16 == i.val)).Nodup := by
    decide +kernel
  apply List.nodup_iff_count_le_one.mpr
  intro a
  have he := List.nodup_iff_count_le_one.mp (h ⟨a % 16, Nat.mod_lt _ (by decide)⟩) a
  rw [List.count_filter (by exact beq_self_eq_true _)] at he
  exact he
set_option maxRecDepth 2000 in
theorem obNd : obstacles.Nodup := by decide +kernel

theorem timesAux (l : List ℕ) (hl : l.Nodup) :
    encode 24 (l.map (· % m)) * encode 24 (l.map (fun j => m-j % m)) = (∑ j ∈ l.toFinset, (2^20:ℕ)^(j % (3^15))) *
    (∑ j ∈ l.toFinset, (2^20:ℕ)^(3^15 - j % (3^15))) := by
  have h₁ : ∀ a ∈ l.map (· % m), a < 2^24 := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact lt_trans (Nat.mod_lt _ (by decide : 0 < m)) (by decide)
  have h₂ : ∀ a ∈ l.map (fun j => m-j % m), a < 2^24 := by
    intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact lt_of_le_of_lt (Nat.sub_le _ _) (by decide)
  rw [encsum _ _ h₁, encsum _ _ h₂, List.sum_toFinset _ hl,
    List.sum_toFinset _ hl, List.map_map, List.map_map]
  rfl

theorem timesEq : times = (∑ j ∈ allJ.toFinset, (2^20:ℕ)^(j % (3^15))) *
    (∑ j ∈ allJ.toFinset, (2^20:ℕ)^(3^15 - j % (3^15))) :=
  timesAux allJ allJnd

theorem exEq : exMask = ∑ r ∈ obstacles.toFinset, (2^20:ℕ)^r := by
  exact (encsum 24 obstacles (fun x hx => lt_trans (obBound x hx) (by decide))).trans
    (List.sum_toFinset _ obNd).symm

end LC7

namespace LC7

def packedTest (t p q e l : ℕ) :=
  (t % p + t / p + (2^19 - 3) * ((p - 1) / (q - 1)) - e - l) &&&
      (2^19 * ((p - 1) / (q - 1)))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem mask_clears : packedTest times (powB m) (powB 1) exMask allJ.length = 0 := by
  decide +kernel
end LC7

namespace LC7

private theorem maskChange (t t' p p' q q' e e' l l' : ℕ)
    (ht : t = t') (hp : p = p') (hq : q = q') (he : e = e') (hl : l = l')
    (h : packedTest t p q e l = 0) :
    (t' % p' + t' / p' + (2^19 - 3) * ((p' - 1) / (q' - 1)) - e' - l') &&&
      (2^19 * ((p' - 1) / (q' - 1))) = 0 := by
  subst t p q e l
  exact h

private theorem baseEq (r s : ℕ) (h : r = s) : powB r = (2^20)^s :=
  (encpow r).trans (congrArg (fun i : ℕ => (2^20:ℕ)^i) h)
private theorem mPow : powB m = (2^20)^(3^15) := baseEq m (3^15) rfl
private theorem onePow : powB 1 = 2^20 := (encpow 1).trans (pow_one _)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 2400000 in
theorem maskBound :
    ∀ r < (3^15:ℕ), score allJ.toFinset r ≤
      2 + (if r ∈ obstacles.toFinset then 1 else 0) + (if r=0 then 612 else 0) := by
  have hc : allJ.toFinset.card = 612 := (List.toFinset_card_of_nodup allJnd).trans allJlen
  have hb : obstacles.toFinset ⊆ Finset.range (3^15) :=
    fun _ hj => Finset.mem_range.mpr (obBound _ (List.mem_toFinset.mp hj))
  have hv := maskChange times _ (powB m) _ (powB 1) _ exMask _ allJ.length _
    timesEq mPow onePow exEq allJlen mask_clears
  exact scoreBound allJ.toFinset obstacles.toFinset hc hb hv

theorem bound :
    ∀ h ∈ Finset.range (3^20), h ≠ 0 → ∀ b,
      ((R b).filter fun j => (j+h) % (3^20) ∈ R b).card ≤ 2 := by
  intro h hh hn b
  exact cyclicBound maskBound ((List.toFinset_card_of_nodup allJnd).trans allJlen)
    (R b) (Rsub b) h (Finset.mem_range.mp hh) hn

end LC7

theorem Conjectures.TriangleLogSaving.Lc07 : (open scoped Classical in
let N : ℕ := 82990547640
let k : ℕ := 3^20
let col := fun j : ℕ => (Finset.range 3).image (fun i => N/4 + 1 + 2*(j+k*i))
let A := (Finset.range k).filter fun j => ∀ x ∈ col j,
  N ≤ 4*x ∧ 2*x < N ∧ (N-x).Prime ∧ N < x.minFac^3 ∧ x.sqrt^2 ≠ x
let rows := fun S : Finset ℕ => S.biUnion col
let same := fun S T : Finset ℕ => ∀ d ∈ Finset.Icc 1 9218586,
  ((rows S).filter fun x => d ∣ x).card = ((rows T).filter fun x => d ∣ x).card
let G := fun S : Finset ℕ => ((rows S).filter Nat.Prime).card
let H := fun S : Finset ℕ => ((rows S).filter fun x => x.minFac^5 ≤ N^2).card
let M := fun S : Finset ℕ => 30*(H S : ℤ) + 10*(G S : ℤ) - 27*(S.card : ℤ)
let C := fun (S : Finset ℕ) (h : ℕ) => (S.filter fun j => (j+h) % k ∈ S).card
let W : Finset (Finset (Fin 5)) := Finset.univ
let good := fun R : Finset (Fin 5) → Finset ℕ =>
  (∀ b, R b ⊆ A ∧ same (R b) (R ∅) ∧ (R b).card = 335 ∧ G (R b) = 570+b.card ∧ H (R b) = 110) ∧
  (∀ j ∈ A, (∀ b, j ∈ R b ↔ j ∈ R ∅) ∨
    ∃ i : Fin 5, (∀ b, j ∈ R b ↔ i ∈ b) ∨ (∀ b, j ∈ R b ↔ i ∉ b))
let pass := fun S : Finset ℕ => if 0 ≤ M S then 1 else (0 : ℕ)
∃ R : Finset (Fin 5) → Finset ℕ, good R ∧
  let E := W.filter fun b => Even b.card
  let O := W.filter fun b => Odd b.card
  let L := Finset.range k
  let q := fun b h => C (R b) h
  (∀ J : Finset ℕ, J ⊆ A → J.card ≤ 4 →
    (E.filter fun b => J ⊆ R b).card = (O.filter fun b => J ⊆ R b).card) ∧
  (∀ h ∈ L, ∀ z : ℕ, (E.filter fun b => q b h = z).card = (O.filter fun b => q b h = z).card) ∧
  (∀ h ∈ L, ∀ t ∈ L, (∑ b ∈ E, q b h * q b t) = ∑ b ∈ O, q b h * q b t) ∧
  (∑ b ∈ O, pass (R b)) = (∑ b ∈ E, pass (R b)) + 1 ∧
  ∃ a ∈ L, ∃ t ∈ L, ∃ c ∈ L, ∃ d ∈ L, ∃ e ∈ L, ∀ b,
    (pass (R b) : ℤ) = (if q b a = 2 ∧ q b t = 1 then 1 else 0) +
      (q b t : ℤ)*((q b c : ℤ) + (q b d : ℤ) - (q b e : ℤ))) := by
  classical
  intro _ _ _ _ _ _ _ _ _ _ _ _ _
  have ha : BandProof.A ⊆ Finset.range BandProof.k := by
    unfold BandProof.A
    exact Finset.filter_subset _ _
  have hs : ∀ b, LC7.R b ⊆ Finset.range (3^20) :=
    fun b => Finset.Subset.trans (LC7.good.1 b).1 ha
  have hc : ∀ b, (LC7.R b).card = 335 := fun b => (LC7.good.1 b).2.2.1
  have hp := LC7.parity LC7.R hs hc LC7.good.2 LC7.bound
  refine ⟨LC7.R, ⟨LC7.good.1, fun j _ => LC7.good.2 j⟩, ?_⟩
  intro _ _ _ _
  exact ⟨fun J _ => hp.1 J, hp.2.1, hp.2.2,
    LC7.passParity (fun b => LC7.pass (LC7.R b)) LC7.pass_eq, LC7.endpoints⟩
