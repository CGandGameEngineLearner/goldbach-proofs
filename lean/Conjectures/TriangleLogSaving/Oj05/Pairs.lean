import Mathlib
import Conjectures.TriangleLogSaving.Oj05.Incidence

/- Adapted from the Apache-2.0 Oh05 proofs by carl-joseph-lee,
https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/c33fb4e14d98/lean/Conjectures/TriangleLogSaving/Oh05
Modified for Oj05: changed completion, incidence tables, linear algebra
and support certificates. The original proof structure is used with the
new row data and fresh kernel checks. -/


namespace Summit
open Finset
open scoped Classical

/-! Four two-point rows suffice to find a measurement avoiding any
two prescribed sides, even when we must also avoid the erased label. -/

private def probes : Finset ℕ := {115,107,91,27}
private def meets (i : ℕ) := probes.filter fun k => code i &&& code k ≠ 0

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem sparse : ∀ i ∈ I, (meets i).card ≤ 1 := by decide +kernel

theorem disjoint_of_zero {i j : ℕ} (h : code i &&& code j = 0) :
    Disjoint (row i) (row j) := by
  apply disjoint_left.mpr
  intro x hi hj
  have t := congrArg (fun v : ℕ => v.testBit x) h
  simp [Nat.testBit_and,(mem_row.mp hi).2,(mem_row.mp hj).2] at t

private lemma vacant {i j : ℕ} (e : ℕ) (hi : i ∈ I) (hj : j ∈ I) :
    ∃ k ∈ I.erase e, Disjoint (row i) (row k) ∧ Disjoint (row j) (row k) := by
  have hn : ¬ probes ⊆ insert e (meets i ∪ meets j) := by
    intro hs
    have hc := (card_le_card hs).trans (card_insert_le _ _)
    have hm := card_union_le (meets i) (meets j)
    have h1 := sparse _ hi
    have h2 := sparse _ hj
    have ha : probes.card = 4 := by decide
    omega
  obtain ⟨k,hk,hf⟩ := not_subset.mp hn
  simp only [mem_insert,mem_union,not_or] at hf
  have hs : probes ⊆ I := by decide
  refine ⟨k,mem_erase.mpr ⟨hf.1,hs hk⟩,disjoint_of_zero ?_,disjoint_of_zero ?_⟩
  · exact Classical.byContradiction fun h => hf.2.1 (mem_filter.mpr ⟨hk,h⟩)
  · exact Classical.byContradiction fun h => hf.2.2 (mem_filter.mpr ⟨hk,h⟩)

variable {e i j : ℕ} {m d : ℕ → ℝ}

set_option maxRecDepth 4096 in
theorem Scene.zero_total (h : Scene e m d) (hi : i ∈ active e d)
    (hj : j ∈ active e d) (hs : Disjoint (row i) (row j)) : ∑ x ∈ D, d x = 0 := by
  obtain ⟨k,hk,ki,kj⟩ := vacant e (active_label hi) (active_label hj)
  have kl := (mem_erase.mp hk).2
  have kk := disjoint_union_left.mpr ⟨ki,kj⟩
  have dz : ∑ x ∈ row k, d x = 0 := by
    apply sum_eq_zero
    intro x hx
    by_contra hn
    have hp := mem_support.mpr (show x ∈ D ∧ d x ≠ 0 from ⟨row_sub _ kl hx,hn⟩)
    exact disjoint_left.mp kk (h.inside hi hj hs hp) hx
  by_contra hz
  have ak : k ∈ active e d := by
    apply mem_active.mpr
    refine ⟨hk,?_⟩
    rwa [lin_eq _ kl, dz, mul_zero, sub_zero]
  have mz : ∑ x ∈ row k, m x = 0 := by
    apply sum_eq_zero
    intro x hx
    have hm := h.bisects hi
    have hm' := h.bisects hj
    rw [lin_eq _ (active_label hi)] at hm
    rw [lin_eq _ (active_label hj)] at hm'
    have hu := union_subset (row_sub _ (active_label hi)) (row_sub _ (active_label hj))
    have t := sum_le_sum_of_subset_of_nonneg (f := m) (insert_subset (row_sub _ kl hx) hu)
      (fun y hy _ => h.hm.1 y hy)
    rw [sum_insert (disjoint_right.mp kk hx), sum_union hs] at t
    linarith only [t,hm,hm',h.hm.1 x (row_sub _ kl hx)]
  have hm := h.bisects ak
  rw [lin_eq _ kl,mz,mul_zero,sub_zero] at hm
  exact (ne_of_gt h.strict) hm

/-- A difference supported on two points is detected precisely by
their separating labels when the total is zero. -/
lemma pair_sep {x y : ℕ} (hi : i ∈ I) (hx : x ∈ support d) (hy : y ∈ support d)
    (hs : support d ⊆ {x,y}) (hz : ∑ u ∈ D, d u = 0) (sp : x ∈ row i ↔ y ∉ row i) :
    lin d i ≠ 0 := by
  have single {p q : ℕ} (hp : p ∈ support d) (sub : support d ⊆ {p,q})
      (hu : p ∈ row i) (hv : q ∉ row i) : (∑ x ∈ row i, d x) ≠ 0 := by
    rw [sum_eq_single_of_mem p hu]
    · exact (mem_support.mp hp).2
    intro u hru hne
    by_contra hdu
    have t := sub (mem_support.mpr (show u ∈ D ∧ d u ≠ 0 from ⟨row_sub _ hi hru,hdu⟩))
    simp only [mem_insert,mem_singleton,hne,false_or] at t
    exact hv (t ▸ hru)
  rw [lin_eq d hi,hz,zero_sub,neg_ne_zero]
  apply mul_ne_zero (by norm_num)
  by_cases h : x ∈ row i
  · exact single hx hs h (sp.mp h)
  · exact single hy (by rw [pair_comm]; exact hs) (not_not.mp (mt sp.mpr h)) h

theorem Scene.disjoint_size (h : Scene e m d) (hi : i ∈ active e d)
    (hj : j ∈ active e d) (hs : Disjoint (row i) (row j)) (hz : ∑ x ∈ D, d x = 0)
    (pair : ∀ x ∈ D, ∀ y ∈ D, x ≠ y →
      (∀ k ∈ I.erase e, (x ∈ row k ↔ y ∉ row k) → lin m k = 0) → False) :
    3 ≤ (support d).card := by
  obtain ⟨x,hx⟩ := h.hits hi hz
  obtain ⟨y,hy⟩ := h.hits hj hz
  obtain ⟨hx,hxi⟩ := mem_inter.mp hx
  obtain ⟨hy,hyj⟩ := mem_inter.mp hy
  have hne : x ≠ y := fun he => disjoint_left.mp hs hxi (he.symm ▸ hyj)
  by_contra! hlt
  have hs' : ({x,y} : Finset ℕ) = support d :=
    eq_of_subset_of_card_le (insert_subset hx (singleton_subset_iff.mpr hy)) (by rw [card_pair hne]; omega)
  apply pair x (mem_support.mp hx).1 y (mem_support.mp hy).1 hne
  intro k hk hxy
  exact h.hide k hk (pair_sep (mem_erase.mp hk).2 hx hy hs'.ge hz hxy)

end Summit

namespace Summit.PairProof
open Finset

/-!
### Two-point differences

Order x,y so that every row containing x but not y survives. Consider a
row j through y. If it survives, any row i through x disjoint from j
forms a pair of disjoint bisectors with j. Every positive coordinate z
then belongs to i or j.

For fixed y we check all (x,z) at once, using bit 171*x + z. Each block
contains the candidates for z at one x. The table below selects a few
x from each row i. Its first entries are checked against the row codes,
and each selected x must lie in its row. Omitting incidences can only
enlarge the candidate set.
-/

private def ones : ℕ := 2^171-1
private def full : ℕ := 2^(171*171)-1
private def block (x p : ℕ) := (p &&& ones) <<< (171*x)

private def book : List (ℕ × List ℕ) :=
  [(46768052395950043945175336218217761847910571484160, [69, 108, 130]),
   (2842123400423663317406066036128350359210321, [0, 30, 50, 63, 135, 141]),
   (348629960354061379150625169080869825024522, [38, 41, 68, 127, 138]),
   (133804472520411737226068362755512243972735140, [2, 146]),
   (192193174321903578683880929703841971565038401486848, [128, 134, 161, 167]),
   (843292154449378176964671086494558489414634768957440, [28, 166, 169]),
   (1526003604695196272217513329989307307482550445801472, [99, 129, 142, 148, 153]),
   (11806404953534435016859521636414183389078065512448, [67, 143, 144, 147, 154, 163]),
   (374559036092380586704252390373804005710508066865152, [151]),
   (681338439336014219871395164845066224800, [77, 129]),
   (5846017700036662074978798489565873760281618040846, [143, 162]),
   (748288838313571500130539516054908427525493566771729, [96, 124, 125, 126]),
   (261336868829708801414015534836732314919232, [136, 137]),
   (268919156123611058863821181444264598662729537945600, [120, 138, 164, 165]),
   (1883144860049317553832488970922123457138808349261824, [31, 86, 163, 168, 170]),
   (3107392806317894861050966618367708994369996455936, [79, 123, 140, 147, 157, 161]),
   (93639649944894532690226805965010177027027201163264, [66, 132, 149, 166]),
   (434240851138335590997967884796257436605677043712, [62, 91, 139, 155]),
   (1826877057607164687511188310671344439676553921544, [85, 110, 133, 158, 160]),
   (23384026200019706814815132073450097000833424345122, [46, 121, 131]),
   (374151555395174724164795813606311876516328864022592, [93, 98, 150, 152]),
   (5581057107691913646325111689133768556163729, [12, 119, 132, 142]),
   (46791960339876202330663046800809511136988598632452, [55, 134]),
   (187257774776050834309455555274247965327239799635968, [32, 49, 103, 139, 144, 151, 157, 167]),
   (2253726957821613286538550314353767337504771089236224, [122, 146, 156, 170]),
   (94324182635193782870771375410351941028364853182464, [45, 141, 155, 159]),
   (187072209589244609271541689418512213953775948267520, [133, 167]),
   (187072209578355573540212863389510061727932991143936, []),
   (2923003274672439660373648992415796495794107842560, []),
   (2923003274661805836486597827946830376905409036288, [96, 161]),
   (2244866514940351952952590137970308016747027621741568, [78, 126, 169]),
   (748288838313422294120286636768588545293095811416064, [81, 169]),
   (93536104789177828303410697572463141501950316511232, [115]),
   (93536104789177786765035829444957840709808329588736, [77, 166]),
   (11417981541647760178104702362277656880067117056, [106, 153]),
   (11417981541647679048466287757901804100275666944, [61, 153]),
   (356811923176491237915171720591775280798892032, [100, 148]),
   (356811923176489970265175957614052904915697664, [55, 61, 148]),
   (11692013098647224643703693295437171289871542648832, [110, 163]),
   (11692013098647223345629478671174997122986750771200, [73]),
   (22835963083295682615486233937918705338144522240, [108, 154]),
   (22835963083295358096932576101487732540829597696, [69, 154]),
   (2854495386741147757901487811802797333045837824, [151]),
   (2854495385411919762116571938899553222718914560, []),
   (46768052394588914151705348786231570750975158255616, [114, 165]),
   (46768052394588893382517914646957950117137260478464, [65, 165]),
   (23384026197294446691892782623574643015243272290304, [164]),
   (23384026197294446691258957323460530672397606453248, [39, 46, 51, 164]),
   (1496577676626844920547572214930442038079439994093568, [118, 170]),
   (1496577676626844588240573273537177090586191622832128, [82]),
   (374144419156711313213642790289852566007801266044928, [117, 168]),
   (374144419156711147060143317176549044652636142305280, [70, 168]),
   (178405961588245302044935803238537266223644672, [98]),
   (178405961588244985132285746183438691861528576, [51, 147]),
   (1393796574908165184286021677420797493248000, [90, 140]),
   (1393796574908163946345982392041622105751552, [40, 140]),
   (713623846436056690265700226781235509458894848, [116, 149]),
   (713623846352979940529142984725029043168083968, [48, 149]),
   (696898297838675690242646453081253955502080, [113, 139]),
   (696898287454081973172991196020265592029184, []),
   (21778071523504880868959315723527668105216, [105]),
   (21778071482940061661655974875633433968640, [134]),
   (182687704708898160640577912022457203385962594304, [125, 157]),
   (182687704666362864775460641868467240414153277440, [75]),
   (22300745198535693743936631190254348318801920, [102]),
   (22300745198530623141536013420553540858806272, [68, 144]),
   (91343852333181594647007131258131080306506072064, [107, 156]),
   (91343852333181432387730302118554665023333990400, [156]),
   (5316911983294405996525900775483768832, [87, 122]),
   (5316911983139663496226914259548766208, [122]),
   (730750819005733826022780879821516117259734482944, [159]),
   (730750818665451459101919787610596846095147466752, [159]),
   (45671926166590736476274754674054268311499177984, [104, 155]),
   (45671926166590716193865153383567085799070498816, [71]),
   (1361129467723367935110630598523844820992, [95, 130]),
   (1361129467683753853853498429727072976896, [17, 130]),
   (2787593149816337796212279067123244381241344, [93, 141]),
   (2787593149816327892691964856138639226175488, [56]),
   (43556142965880132994718506668299728715776, [83, 135]),
   (43556142965880123323311958758465585807360, [53, 135]),
   (348449143727041025272121825678264239128576, [85]),
   (348449143727040986586495598010132796014592, [138]),
   (170141183460488574544801137782679404544, [84, 127]),
   (170141183460469231731687303715917660160, [25, 127]),
   (89202980794122492566747336000400760611274752, [146]),
   (89202980794122492566142873108607844533403648, [54]),
   (44601490397061246283373668000200380305637376, [78, 145]),
   (44601490397061246283071436545331907384049664, [145]),
   (680564733841877002484612940777859842048, [76]),
   (680564733841876926926749214863536423168, [8, 129]),
   (5846006549323611672973195655893660753810818072576, [97, 162]),
   (5846006549323611672814739330865132079173485985792, [39, 162]),
   (11150372599265331377808487702408579138977792, [94]),
   (11150372599265311570767859136324455630897152, [38, 143]),
   (21267647932558653984907657038195064832, [64, 124]),
   (21267647932558653966460912964485513220, [2, 124]),
   (174224571866055794493704257808058730676224, [101, 137]),
   (174224571863520493293248951926569931112448, [60, 137]),
   (87112285931760556131633720847601386913792, [88, 136]),
   (87112285931760246646624475963284965556224, [59, 136]),
   (1461501637331567532201577290652734923186072715264, [119, 160]),
   (1461501637330902918208636592873424540755529039872, [92, 160]),
   (365375409332730921847779743006699285410312355840, [112, 158]),
   (365375409332725729632625401887633304885972173312, [91, 158]),
   (2722258935368126677726639549591595253760, [89, 131]),
   (2722258935367507707706996859522865168384, [36, 131]),
   (2658455991569836468174096990205902848, [72, 121]),
   (2658455991569831745807614120627798016, [26, 121]),
   (5708990770826435672662411291612245793695596544, [111, 152]),
   (5708990770823839524234352803617595174705692672, [80, 152]),
   (1427247692706608918165602822903061448423899136, [109, 150]),
   (1427247692705959881058285978672867173237522432, [63, 150]),
   (5575186299632655785402819034093568957349888, [74]),
   (5575186299632655785383929568164289399750656, [41, 142]),
   (5444517870735015415561567671497967796224, [132]),
   (5444517870735015415413993718916881317888, [33]),
   (2361183663664475930624, [23, 34, 47, 48, 71]),
   (19342813122876656580558848, [36, 37, 45, 53, 84]),
   (1267650600819678133368605671424, [15, 33, 60, 100]),
   (324518553960658219985002332954624, [13, 44, 51, 55, 78]),
   (9671480488008516345267200, [10, 25, 57, 66, 83]),
   (5232861677742140192750428760440961, [0, 17, 30, 63, 112]),
   (10889035741470030840272721529455780038912, [11, 73, 133]),
   (39616499108771398089481191440, [4, 16, 35, 81, 95]),
   (85071899945654051398585996455650017344, [6, 14, 103, 110, 126]),
   (81129639019069663561247386239488, [9, 39, 56, 79, 106]),
   (295165922051765567488, [21, 54]),
   (188894663888754180100096, [12, 46, 52, 75, 77]),
   (10633823976187683000791961600476053506, [1, 32, 42, 82, 93, 123]),
   (41538454096441137598433369484427272, [3, 43, 96, 115]),
   (38686807108082177241251840, [27, 49, 58, 70, 85]),
   (2475880078570760549815025700, [5, 24, 91]),
   (1329227995862287130547290098192613376, [18, 59, 62, 86, 120]),
   (36893488150105030656, [19, 20, 29, 31, 65]),
   (1099582931072, [7, 22, 26, 40]),
   (40564973949808323578022902891648, [7, 10, 56, 87]),
   (669806294750992764080715776324010016, [5, 38, 48, 112, 119]),
   (20779329257915881240810727554416640, [59, 61, 72, 89, 103, 114]),
   (83079285037908814567001936491511808, [16, 55, 58, 101, 116]),
   (20116525676433843518256971776, [30, 42, 60, 65, 88, 94]),
   (1237940039294387474690736130, [1, 29, 53, 90]),
   (20282409604832262044664696160256, [14, 25, 70]),
   (340282366920938463481821370197175435272, [3, 40, 44, 64, 128]),
   (2596148429267413814265265344481284, [2, 11, 34, 111]),
   (166153499473115074413289875228065792, [18, 35, 52, 69, 117]),
   (79228181551305382746080149504, [45, 50, 67, 74]),
   (332469258223058181591595142894587904, [12, 19, 107]),
   (316912650057057913324131352577, [0, 15, 21, 49, 98]),
   (5070602400912917605986825404928, [9, 22, 23, 102]),
   (42535295865122143636344399633745707024, [4, 57, 82]),
   (4951760157141732205829030144, [8, 46, 47, 92]),
   (75557881740313101344832, [6, 13, 28, 54, 76]),
   (633826509039934315381822455808, [17, 20, 32, 80, 99]),
   (158458742880167913379103506432, [27, 37, 43, 81, 97]),
   (11033630824386508710627854472183808, [24, 109, 113]),
   (38761340888718691625074688, [34, 63, 67, 76]),
   (10635122198950285718666264293413487616, [10, 19, 97, 123]),
   (634444572365212294577456676864, [21, 35, 89, 99]),
   (43864526396203424262284435991247716360, [3, 33, 101, 120, 125]),
   (10889036390526945226088938951552895287296, [22, 36, 75, 94, 109]),
   (39614100146598100275621265442, [1, 5, 28, 74, 95]),
   (332306998946833431135776671843483648, [44, 79, 118]),
   (8797175414784, [18, 23, 30, 43]),
   (40564819207303340847894503669760, [14, 15, 20, 105]),
   (10384593717069655689408755909265408, [11, 41, 57, 58]),
   (324518708401226786486770179506176, [29, 50, 68, 87, 108]),
   (81129638414629740266618630504448, [16, 47, 62, 64, 106]),
   (5192613771184958477360765037707328, [6, 26, 52, 66]),
   (162271656234328583677334085697536, [37, 72, 91, 107]),
   (41544713430764771996596522874568704, [88, 100, 102, 115]),
   (85672903136927626126108357971410945, [0, 31, 84, 92, 111, 116]),
   (85236745229707732711139873573362991104, [24, 42, 71, 117, 126]),
   (340303136108372612218621695156509737472, [9, 27, 73, 114, 128]),
   (664613999218649708143121933835177984, [12, 80, 83, 86, 90, 119]),
   (20282409603651670423947251294352, [4, 7, 13, 104]),
   (22835963104563006029491229477652836246121086976, [])]

/-- Selected x in the row, z outside it. -/
private def hot (p : ℕ × List ℕ) : ℕ :=
  p.2.foldr (fun x r => block x (ones ^^^ p.1) ||| r) 0

/-- Repeat a mask in 2^n successive blocks. -/
private def stack (p : ℕ) : ℕ → ℕ
  | 0 => p &&& ones
  | n + 1 =>
    let a := stack p n
    a ||| a <<< (171*2^n)

/-- The candidates allowed by row j. Points inside j are allowed.
Outside j, remove the pairs excluded by any selected disjoint row. -/
private def shield (j : ℕ) : ℕ :=
  let p := code j
  let b := book.foldr (fun u r => if u.1 &&& p = 0 then hot u ||| r else r) 0
  stack p 8 ||| (full ^^^ b)

/-- Intersect the allowed masks, first with no omissions and then with
at most one omission. A new row may be the omitted row precisely when
all earlier constraints have been met. -/
private def sweep : List ℕ → ℕ × ℕ
  | [] => (full,full)
  | j :: js =>
    let p := sweep js
    let b := shield j
    (p.1 &&& b, p.1 ||| (p.2 &&& b))

private def diag := (List.range 171).foldr (fun x r => block x (2^x) ||| r) 0

/-- For each y, list the exceptional x whose candidate set can still
contain a point other than x and y. The check below verifies coverage. -/
private def exceptions : List (List ℕ) := [
  [], [], [], [], [104], [], [], [104], [], [], [], [],
  [46], [104], [105], [0, 105], [], [], [30], [12], [17, 105], [], [], [],
  [113], [], [], [], [], [], [15, 20], [], [], [], [], [],
  [], [], [], [113], [], [], [126], [], [118], [145], [8, 12], [8],
  [], [], [], [], [], [], [], [], [], [], [], [],
  [], [], [], [150], [], [], [], [], [], [], [], [],
  [91], [], [], [], [], [], [145], [118], [], [], [], [],
  [], [], [], [], [], [], [], [], [8], [], [], [],
  [], [], [], [], [], [], [], [], [], [], [], [],
  [], [113], [], [], [], [], [], [], [], [], [], [160],
  [], [26, 72], [62, 87], [], [], [], [], [25, 84], [], [8, 76], [17, 95], [36, 89],
  [33, 67], [], [28, 105], [53, 83], [59, 88], [60, 101], [31, 85], [32, 113], [40, 90], [56, 93], [41, 74], [38, 94],
  [68, 102], [45, 78], [54, 79], [51, 98], [55, 100], [48, 116], [63, 109], [49, 120], [80, 111], [61, 106], [], [71, 104],
  [66, 107], [75, 125], [91, 112], [86, 128], [92, 119], [96, 123], [39, 97], [73, 110], [46, 99], [65, 114], [77, 115], [103, 133],
  [70, 117], [81, 126], [118]]

private def extra (y : ℕ) := exceptions.getD y []

private def slice (e x : ℕ) := e >>> (171*x)

/-- Two surviving x-only rows must have traces on the candidate set
equal to {x} and the complement of {y} there, respectively. Equality of
their masses rules out any positive point other than x and y. -/
private def ends (e y x : ℕ) : Bool :=
  let c := slice e x &&& ones
  (column x).any (fun i => !(code i).testBit y && c &&& code i == 2^x) &&
  (column x).any (fun j => !(code j).testBit y && c &&& (code j ||| 2^y) == c)

private def allow (y : ℕ) :=
  diag ||| block y ones ||| stack (2^y) 8 |||
    (extra y).foldr (fun x r => block x ones ||| r) 0

private def valid (y : ℕ) : Bool :=
  let E := (sweep (column y)).2
  (E &&& allow y == E) && (extra y).all (ends E y)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem book_eq : book.map Prod.fst = codes := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
private theorem book_ok : book.all (fun p => p.2.all (fun x => p.1.testBit x)) = true := by
  decide +kernel

variable {m : ℕ → ℝ} {e i j x y z : ℕ}

set_option maxRecDepth 4096 in
private theorem selected {p : ℕ × List ℕ} (hp : p ∈ book)
    (hx : x ∈ D) (hxp : x ∈ p.2) : ∃ i ∈ I, code i = p.1 ∧ x ∈ row i := by
  have hcode : p.1 ∈ codes := book_eq ▸ List.mem_map_of_mem (f := Prod.fst) hp
  obtain ⟨i, hi, hi'⟩ := List.mem_iff_getElem.mp hcode
  have hm : i ∈ I := mem_range.mpr (hi.trans_le (by decide : codes.length ≤ 176))
  have heq : code i = p.1 := (List.getD_eq_getElem _ _ hi).trans hi'
  refine ⟨i, hm, heq, mem_row.mpr ⟨hx, ?_⟩⟩
  rw [heq]
  exact List.all_eq_true.mp (List.all_eq_true.mp book_ok p hp) x hxp

private theorem full_bit (hx : x ∈ D) (hz : z ∈ D) :
    full.testBit (171*x+z) = true := by
  rw [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
  have : x < 171 := mem_range.mp hx
  have : z < 171 := mem_range.mp hz
  omega

private theorem block_bit (u p : ℕ) (hz : z ∈ D) :
    (block u p).testBit (171*x+z) = true ↔ x = u ∧ p.testBit z = true := by
  have : z < 171 := mem_range.mp hz
  rw [block, Nat.testBit_shiftLeft, Nat.testBit_and, ones, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨lo, hp, hi⟩
    have eq : x = u := by omega
    subst u
    simpa using hp
  · rintro ⟨rfl, hp⟩
    exact ⟨by omega, by simpa using hp, by omega⟩

private theorem stack_bit (n p : ℕ) (hz : z ∈ D) :
    (stack p n).testBit (171*x+z) = true ↔ x < 2^n ∧ p.testBit z = true := by
  have : z < 171 := mem_range.mp hz
  induction n generalizing x with
  | zero =>
    rw [stack, Nat.testBit_and, ones, Nat.testBit_two_pow_sub_one,
      Bool.and_eq_true, decide_eq_true_eq, pow_zero]
    by_cases eq : x = 0
    · simp [eq, this]
    · have h : ¬171*x+z < 171 := by omega
      simp [h, eq]
  | succ n ih =>
    rw [stack, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, pow_succ]
    simp only [ih]
    by_cases h : x < 2^n
    · have lo : ¬171*x+z ≥ 171*2^n := by omega
      have dbl : x < 2^n*2 := by omega
      simp [h, lo, dbl]
    have ge : 171*x+z ≥ 171*2^n := by omega
    rw [show 171*x+z-171*2^n = 171*(x-2^n)+z by omega]
    simp only [ih]
    have eq : x-2^n < 2^n ↔ x < 2^n*2 := by omega
    simp [h, ge, eq]

private theorem fold_bit {α : Type} (L : List α) (f : α → ℕ) (n : ℕ) :
    (L.foldr (fun a r => f a ||| r) 0).testBit n = true ↔
      ∃ a ∈ L, (f a).testBit n = true := by
  induction L with
  | nil => simp
  | cons a L ih => simp [Nat.testBit_or, ih]

private theorem blocked {p : ℕ × List ℕ} (hz : z ∈ D)
    (hp : (hot p).testBit (171*x+z) = true) :
    x ∈ p.2 ∧ p.1.testBit z = false := by
  obtain ⟨u, hu, hbit⟩ := (fold_bit p.2 (fun i => block i (ones ^^^ p.1)) _).mp hp
  obtain ⟨rfl, ht⟩ := (block_bit _ _ hz).mp hbit
  rw [Nat.testBit_xor, ones, Nat.testBit_two_pow_sub_one, decide_eq_true (mem_range.mp hz)] at ht
  exact ⟨hu, by simpa using ht⟩

private theorem outside_hot (L : List (ℕ × List ℕ)) (a n : ℕ)
    (h : ∀ p ∈ L, p.1 &&& a = 0 → (hot p).testBit n ≠ true) :
    (L.foldr (fun u r => if u.1 &&& a = 0 then hot u ||| r else r) 0).testBit n = false := by
  induction L with
  | nil => simp
  | cons p L ih =>
    have ht := ih (fun q hq => h q (List.mem_cons_of_mem p hq))
    rw [List.foldr_cons]
    split
    next hd =>
      have hh := h p (by simp) hd
      simpa [Nat.testBit_or, ht] using hh
    next => exact ht

/-- A good mass has a positive coordinate away from any prescribed pair. -/
private theorem third (hm : good m) (x y : ℕ) :
    ∃ z ∈ D, 0 < m z ∧ z ≠ x ∧ z ≠ y := by
  have hn : ¬ (D.filter fun t => 0 < m t) ⊆ ({x, y} : Finset ℕ) := by
    intro h
    have := hm.2.trans ((card_le_card h).trans (card_insert_le x {y}))
    simp at this
  obtain ⟨z, hz, hnz⟩ := not_subset.mp hn
  simp only [mem_insert, mem_singleton, not_or] at hnz
  exact ⟨z, (mem_filter.mp hz).1, (mem_filter.mp hz).2, hnz⟩

private theorem apart (hd : code i &&& code j = 0) {u : ℕ}
    (h₁ : u ∈ row i) (h₂ : u ∈ row j) : False := by
  have eq := congrArg (fun n : ℕ => n.testBit u) hd
  simp [Nat.testBit_and, (mem_row.mp h₁).2, (mem_row.mp h₂).2] at eq

/-- Disjoint bisectors cover every point carrying positive mass. -/
private theorem cover (hm : good m) (ha : lin m i = 0) (hb : lin m j = 0)
    (hd : code i &&& code j = 0) (hz : z ∈ D) (hp : 0 < m z)
    (hj : z ∉ row j) : z ∈ row i := by
  let f (u : ℕ) := (if u ∈ row i then -m u else m u) + (if u ∈ row j then -m u else m u)
  have nn : ∀ u ∈ D, 0 ≤ f u := by
    intro u hu
    have := hm.1 u hu
    unfold f
    split_ifs with ai bj bj
    · exact (apart hd ai bj).elim
    all_goals linarith
  have hs : ∑ u ∈ D, f u = 0 := by
    unfold f
    rw [sum_add_distrib]
    change lin m i + lin m j = 0
    rw [ha, hb, add_zero]
  have hz0 := (sum_eq_zero_iff_of_nonneg nn).mp hs z hz
  by_contra hi
  simp [f, hi, hj] at hz0
  linarith

set_option maxRecDepth 4096 in
/-- If the first trace only sees x and the second sees everything except
possibly y, their agreement rules out a third positive coordinate. -/
private theorem collapse (hm : good m) (hne : x ≠ y)
    (ha : lin m i = 0) (hb : lin m j = 0)
    (small : ∀ z ∈ D, 0 < m z → z ∈ row i → z = x)
    (large : ∀ z ∈ D, 0 < m z → z ≠ y → z ∈ row j) : False := by
  obtain ⟨z, hz, hp, hzx, hzy⟩ := third hm x y
  have hlt : lin m j < lin m i := by
    unfold lin
    apply sum_lt_sum
    · intro t ht
      rcases lt_or_eq_of_le (hm.1 t ht) with pos | zero
      · by_cases hi : t ∈ row i
        · have hj := large t ht pos ((small t ht pos hi).symm ▸ hne)
          simp [hi, hj]
        · simp only [hi, ↓reduceIte]
          split_ifs <;> linarith
      · simp [← zero]
    · have hi : z ∉ row i := fun h => hzx (small z hz hp h)
      refine ⟨z, hz, ?_⟩
      simp only [large z hz hp hzy, hi, ↓reduceIte]
      linarith
  exact (ne_of_lt hlt) (hb.trans ha.symm)

private theorem shield_keeps (hm : good m) (hx : x ∈ D)
    (hj : j ∈ I.erase e) (hyj : y ∈ row j)
    (left : ∀ i ∈ I, x ∈ row i → y ∉ row i → lin m i = 0)
    (right : ∀ i ∈ I.erase e, y ∈ row i → x ∉ row i → lin m i = 0)
    (hz : z ∈ D) (hp : 0 < m z) : (shield j).testBit (171*x+z) = true := by
  simp only [shield, Nat.testBit_or, Bool.or_eq_true]
  by_cases hjz : z ∈ row j
  · have : x < 171 := mem_range.mp hx
    exact Or.inl ((stack_bit _ _ hz).mpr ⟨by omega, (mem_row.mp hjz).2⟩)
  right
  rw [Nat.testBit_xor, full_bit hx hz]
  suffices h : (book.foldr (fun u r =>
      if u.1 &&& code j = 0 then hot u ||| r else r) 0).testBit (171*x+z) = false by
    rw [h]
    rfl
  refine outside_hot _ _ _ ?_
  intro p hbook hd hbit
  obtain ⟨hxp, hzp⟩ := blocked hz hbit
  obtain ⟨i, hi, heq, hix⟩ := selected hbook hx hxp
  rw [← heq] at hd hzp
  have ha := left i hi hix (fun h => apart hd h hyj)
  have hb := right j hj hyj (fun h => apart hd hix h)
  have hz' := (mem_row.mp (cover hm ha hb hd hz hp hjz)).2
  simp [hz'] at hzp

private theorem sweep_keeps {K : List ℕ} (hx : x ∈ D) (hz : z ∈ D) (hn : K.Nodup)
    (hs : ∀ j ∈ K, j ≠ e → (shield j).testBit (171*x+z) = true) :
    (e ∉ K → (sweep K).1.testBit (171*x+z) = true) ∧ (sweep K).2.testBit (171*x+z) = true := by
  induction K with
  | nil => simp only [sweep, full_bit hx hz, implies_true, and_self]
  | cons j js ih =>
    obtain ⟨hj, hjs⟩ := List.nodup_cons.mp hn
    obtain ⟨all, one⟩ := ih hjs (fun k hk => hs k (List.mem_cons_of_mem j hk))
    simp only [sweep, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true]
    constructor
    · intro he
      exact ⟨all (fun h => he (List.mem_cons_of_mem j h)),
        hs j (by simp) (fun eq => he (by simp [eq]))⟩
    · by_cases he : j = e
      · exact Or.inl (all (he ▸ hj))
      · exact Or.inr ⟨one, hs j (by simp) he⟩

private theorem must_be_extra (hz : z ∈ D) (hne : x ≠ y) (hzx : z ≠ x) (hzy : z ≠ y)
    (ha : (allow y).testBit (171*x+z) = true) : x ∈ extra y := by
  simp only [allow, Nat.testBit_or, Bool.or_eq_true] at ha
  rcases ha with ((h | h) | h) | h
  · obtain ⟨u, _, hu⟩ := (fold_bit _ (fun t => block t (2^t)) _).mp h
    obtain ⟨rfl, hp⟩ := (block_bit _ _ hz).mp hu
    simp [hzx.symm] at hp
  · exact (hne ((block_bit _ _ hz).mp h).1).elim
  · have hp := ((stack_bit _ _ hz).mp h).2
    simp [hzy.symm] at hp
  · obtain ⟨u, hu, hbit⟩ := (fold_bit (extra y) (fun t => block t ones) _).mp h
    exact ((block_bit _ _ hz).mp hbit).1.symm ▸ hu

private theorem resolve (hm : good m) (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y)
    (left : ∀ i ∈ I, x ∈ row i → y ∉ row i → lin m i = 0)
    (right : ∀ i ∈ I.erase e, y ∈ row i → x ∉ row i → lin m i = 0)
    (cert : valid y = true) : False := by
  let E := (sweep (column y)).2
  have sup (t : ℕ) (ht : t ∈ D) (hp : 0 < m t) : E.testBit (171*x+t) = true := by
    refine (sweep_keeps (e := e) hx ht (column_nodup hy) ?_).2
    intro k hk hne'
    obtain ⟨hk', hyk⟩ := (mem_column hy).mp hk
    exact shield_keeps hm hx (mem_erase.mpr ⟨hne', hk'⟩) hyk left right ht hp
  have goodE : E &&& allow y = E ∧ ∀ t ∈ extra y, ends E y t = true := by
    simpa only [valid, E, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] using cert
  obtain ⟨z, hz, hp, hzx, hzy⟩ := third hm x y
  have ha : (allow y).testBit (171*x+z) = true := by
    have h := sup z hz hp
    rw [← goodE.1, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hends := goodE.2 x (must_be_extra hz hne hzx hzy ha)
  let c := slice E x &&& ones
  have live (t : ℕ) (ht : t ∈ D) (hpos : 0 < m t) : c.testBit t = true := by
    rw [show c = slice E x &&& ones from rfl, slice, Nat.testBit_and,
      Nat.testBit_shiftRight, ones, Nat.testBit_two_pow_sub_one, sup t ht hpos,
      decide_eq_true (mem_range.mp ht)]
    rfl
  simp only [ends, Bool.and_eq_true, List.any_eq_true, Bool.not_eq_true', beq_iff_eq] at hends
  obtain ⟨⟨i, hi, hi', hs⟩, ⟨j, hj, hj', hb⟩⟩ := hends
  obtain ⟨hi, hix⟩ := (mem_column hx).mp hi
  obtain ⟨hj, hjx⟩ := (mem_column hx).mp hj
  have ai := left i hi hix (fun h => by simp [(mem_row.mp h).2] at hi')
  have aj := left j hj hjx (fun h => by simp [(mem_row.mp h).2] at hj')
  refine collapse hm hne ai aj ?_ ?_
  · intro t ht hpos hti
    have hit : (c &&& code i).testBit t = true := by
      rw [Nat.testBit_and, live t ht hpos, (mem_row.mp hti).2]
      rfl
    rw [hs, Nat.testBit_two_pow, decide_eq_true_eq] at hit
    exact hit.symm
  · intro t ht hpos hty
    have hit := live t ht hpos
    change c &&& (code j ||| 2^y) = c at hb
    rw [← hb, Nat.testBit_and, Bool.and_eq_true] at hit
    exact mem_row.mpr ⟨ht, by simpa [Nat.testBit_or, Nat.testBit_two_pow, hty.symm] using hit.2⟩

/- Separate groups keep the kernel computation for any one proof bounded. -/

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem group0 : (List.range' 0 19).all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem group1 : (List.range' 19 19).all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem group2 : (List.range' 38 19).all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem group3 : (List.range' 57 19).all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem group4 : (List.range' 76 19).all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem group5 : (List.range' 95 19).all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem group6 : (List.range' 114 19).all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem group7 : (List.range' 133 19).all valid = true := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
private theorem group8 : (List.range' 152 19).all valid = true := by decide +kernel

theorem certified (hy : y ∈ D) : valid y = true := by
  have groups : ∀ k : ℕ, k < 9 → (List.range' (19*k) 19).all valid = true := by
    intro k hk
    interval_cases k
    · exact group0
    · exact group1
    · exact group2
    · exact group3
    · exact group4
    · exact group5
    · exact group6
    · exact group7
    · exact group8
  have h : y < 171 := mem_range.mp hy
  exact List.all_eq_true.mp (groups (y/19) (by omega)) y (List.mem_range'_1.mpr (by omega))

end Summit.PairProof

namespace Summit
open Finset

/-- No good mass can bisect every surviving separator of two distinct coordinates. -/
theorem pair_impossible {e : ℕ} {m d : ℕ → ℝ} (he : e ∈ I) (h : Scene e m d)
    {x y : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y)
    (sep : ∀ i ∈ I.erase e, (x ∈ row i ↔ y ∉ row i) → lin m i = 0) : False := by
  have L : ∀ i ∈ I.erase e, x ∈ row i → y ∉ row i → lin m i = 0 :=
    fun i hi hix hiy => sep i hi (iff_of_true hix hiy)
  have R : ∀ i ∈ I.erase e, y ∈ row i → x ∉ row i → lin m i = 0 :=
    fun i hi hiy hix => sep i hi (iff_of_false hix (not_not.mpr hiy))
  by_cases ex : e ∈ I ∧ x ∈ row e ∧ y ∉ row e
  · refine PairProof.resolve h.hm hy hx hne.symm ?_ L (PairProof.certified hx)
    intro i hi hiy hix
    exact R i (mem_erase.mpr ⟨fun eq => hix (eq.symm ▸ ex.2.1), hi⟩) hiy hix
  · refine PairProof.resolve h.hm hx hy hne ?_ R (PairProof.certified hy)
    intro i hi hix hiy
    exact L i (mem_erase.mpr ⟨fun eq => ex ⟨he, eq ▸ hix, eq ▸ hiy⟩, hi⟩) hix hiy

end Summit
