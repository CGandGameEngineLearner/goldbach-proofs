import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Image
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Defs
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Ring.Parity
import Mathlib.Tactic.Tauto

/- KB05, a counterexample for every extra cut.  Among 68, 117, 100,
two have the same membership in that cut.  For each possible pair
we exhibit two erased rows and two auxiliary points.  On each surviving
row the first pair has equal signs or the auxiliary pair has opposite
signs.  The two signals have unequal weights 3,1 swapped on the first
pair, weights 2,2 on the second pair, and zero elsewhere.
The tape and the exceptional rows are from the frozen JD05 table in KB05. -/

namespace KB

open Finset

def D := Finset.range 171

def good (D : Finset ℕ) (w : ℕ → ℝ) : Prop :=
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card

noncomputable def sq (D U : Finset ℕ) (w : ℕ → ℝ) : ℝ :=
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2

def recov (H : Finset (Finset ℕ)) : Prop :=
  ∀ w v : ℕ → ℝ, good D w → good D v →
    (∀ U ∈ H, sq D U w = sq D U v) → ∀ i ∈ D, w i = v i

def fits (x y u v : ℕ) (S : Finset ℕ) : Prop :=
  (x ∈ S ↔ y ∈ S) ∨ ¬ (u ∈ S ↔ v ∈ S)

private noncomputable def wt (x y u v i : ℕ) : ℝ :=
  (if x = i then 3 else 0) + (if y = i then 1 else 0) +
  (if u = i then 2 else 0) + (if v = i then 2 else 0)

private theorem wt_good (x y u v : ℕ) (hx : x ∈ D) (hy : y ∈ D) (hu : u ∈ D)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v) :
    good D (wt x y u v) := by
  constructor
  · intro i _
    unfold wt
    repeat' first | apply add_nonneg | split <;> norm_num
  · have hs : ({x, y, u} : Finset ℕ) ⊆ D.filter (fun i => 0 < wt x y u v i) := by
      intro i hi
      simp only [mem_insert, mem_singleton] at hi
      apply Finset.mem_filter.mpr
      rcases hi with rfl | rfl | rfl
      · exact ⟨hx, by norm_num [wt, hxy.symm, hxu.symm, hxv.symm]⟩
      · exact ⟨hy, by norm_num [wt, hxy, hyu.symm, hyv.symm]⟩
      · exact ⟨hu, by norm_num [wt, hxu, hyu, huv.symm]⟩
    have hc : ({x, y, u} : Finset ℕ).card = 3 := by simp [hxy, hxu, hyu]
    exact hc ▸ card_le_card hs

private theorem wt_sq (x y u v : ℕ) (hx : x ∈ D) (hy : y ∈ D)
    (hu : u ∈ D) (hv : v ∈ D) (S : Finset ℕ) :
    sq D S (wt x y u v) =
      ((if x ∈ S then (-1 : ℝ) else 1) * 3 +
       (if y ∈ S then (-1 : ℝ) else 1) * 1 +
       (if u ∈ S then (-1 : ℝ) else 1) * 2 +
       (if v ∈ S then (-1 : ℝ) else 1) * 2)^2 := by
  have hi (i : ℕ) : (if i ∈ S then -wt x y u v i else wt x y u v i) =
      (if i ∈ S then (-1 : ℝ) else 1) * wt x y u v i := by
    by_cases h : i ∈ S <;> simp [h]
  simp only [sq, hi]
  simp only [wt, mul_add, mul_ite, mul_zero, sum_add_distrib, sum_ite_eq,
    hx, hy, hu, hv, ite_true]

theorem collision (H : Finset (Finset ℕ)) (x y u v : ℕ)
    (hx : x ∈ D) (hy : y ∈ D) (hu : u ∈ D) (hv : v ∈ D)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (h : ∀ S ∈ H, fits x y u v S) : ¬ recov H := by
  intro hr
  have he := hr (wt x y u v) (wt y x u v)
    (wt_good x y u v hx hy hu hxy hxu hxv hyu hyv huv)
    (wt_good y x u v hy hx hu hxy.symm hyu hyv hxu hxv huv)
  have hag : ∀ S ∈ H, sq D S (wt x y u v) = sq D S (wt y x u v) := by
    intro S hS
    rw [wt_sq x y u v hx hy hu hv, wt_sq y x u v hy hx hu hv]
    have hf := h S hS
    by_cases a : x ∈ S <;> by_cases b : y ∈ S <;>
      by_cases c : u ∈ S <;> by_cases d : v ∈ S <;>
      simp [fits, a, b, c, d] at hf <;> norm_num [a, b, c, d]
  have heq := he hag x hx
  norm_num [wt, hxy.symm, hxu.symm, hxv.symm] at heq

def tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
def row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
def b := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  if i = 175 then ({76, 85, 88, 91, 105, 109} : Finset ℕ) else
  row i
def J := Finset.range 176
def B := J.image b

def specials : Finset ℕ := {28,29,30,31,33,35,52,75,78,175}
def mark (x i : ℕ) : Bool :=
  if i ∈ specials then decide (x ∈ b i)
  else decide (∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1)

theorem mark_iff {x : ℕ} (hx : x ∈ D) (i : ℕ) : mark x i = true ↔ x ∈ b i := by
  unfold mark
  split
  · exact decide_eq_true_iff
  · rename_i h
    have hh : b i = row i := by
      simp only [specials, mem_insert, mem_singleton] at h
      unfold b
      split_ifs with e <;> first | rfl | exfalso; exact h (by tauto)
    rw [hh, decide_eq_true_iff, row, mem_filter, and_iff_right hx]

def guardRow (x y u v i : ℕ) : Bool :=
  (mark x i == mark y i) || (mark u i != mark v i)

theorem guard_fits {x y u v i : ℕ} (hx : x ∈ D) (hy : y ∈ D) (hu : u ∈ D)
    (hv : v ∈ D) (h : guardRow x y u v i = true) : fits x y u v (b i) := by
  unfold fits
  rw [← mark_iff hx, ← mark_iff hy, ← mark_iff hu, ← mark_iff hv]
  unfold guardRow at h
  revert h
  cases mark x i <;> cases mark y i <;> cases mark u i <;> cases mark v i <;> decide

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem check0 : ∀ l : Fin 176, l.val ≠ 93 → l.val ≠ 161 →
    guardRow 68 117 100 44 l.val = true := by decide +kernel
theorem diff0 : b 93 ≠ b 161 := by
  have ha : 68 ∈ b 93 := (mark_iff (x := 68) (by decide) 93).mp (by decide +kernel)
  have hb : 68 ∉ b 161 := fun h => (by decide +kernel : mark 68 161 ≠ true) ((mark_iff (x := 68) (by decide) 161).mpr h)
  exact fun e => hb (e ▸ ha)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem check1 : ∀ l : Fin 176, l.val ≠ 9 → l.val ≠ 93 →
    guardRow 68 100 117 18 l.val = true := by decide +kernel
theorem diff1 : b 9 ≠ b 93 := by
  have ha : 1 ∈ b 9 := (mark_iff (x := 1) (by decide) 9).mp (by decide +kernel)
  have hb : 1 ∉ b 93 := fun h => (by decide +kernel : mark 1 93 ≠ true) ((mark_iff (x := 1) (by decide) 93).mpr h)
  exact fun e => hb (e ▸ ha)
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
theorem check2 : ∀ l : Fin 176, l.val ≠ 21 → l.val ≠ 161 →
    guardRow 117 100 68 18 l.val = true := by decide +kernel
theorem diff2 : b 21 ≠ b 161 := by
  have ha : 21 ∈ b 21 := (mark_iff (x := 21) (by decide) 21).mp (by decide +kernel)
  have hb : 21 ∉ b 161 := fun h => (by decide +kernel : mark 21 161 ≠ true) ((mark_iff (x := 21) (by decide) 161).mpr h)
  exact fun e => hb (e ▸ ha)

theorem blocks (x y u v i j : ℕ)
    (hx : x ∈ D) (hy : y ∈ D) (hu : u ∈ D) (hv : v ∈ D)
    (hxy : x ≠ y) (hxu : x ≠ u) (hxv : x ≠ v)
    (hyu : y ≠ u) (hyv : y ≠ v) (huv : u ≠ v)
    (hi : i ∈ J) (hj : j ∈ J) (hne : b i ≠ b j)
    (cert : ∀ l : Fin 176, l.val ≠ i → l.val ≠ j → guardRow x y u v l.val = true)
    (U : Finset ℕ) (hU : x ∈ U ↔ y ∈ U)
    (h : ∀ E ∈ (insert U B).powersetCard 2, recov (insert U B \ E)) : False := by
  have he : ({b i, b j} : Finset (Finset ℕ)) ∈ (insert U B).powersetCard 2 := by
    apply mem_powersetCard.mpr
    refine ⟨?_, by simp [hne]⟩
    intro S hS
    rcases mem_insert.mp hS with rfl | hS
    · exact mem_insert_of_mem (mem_image_of_mem b hi)
    · obtain rfl := mem_singleton.mp hS
      exact mem_insert_of_mem (mem_image_of_mem b hj)
  apply collision _ x y u v hx hy hu hv hxy hxu hxv hyu hyv huv _ (h _ he)
  intro S hS
  obtain ⟨hin, hout⟩ := mem_sdiff.mp hS
  rcases mem_insert.mp hin with rfl | hin
  · exact Or.inl hU
  obtain ⟨l, hl, rfl⟩ := mem_image.mp hin
  have hli : l ≠ i := by
    rintro rfl
    exact hout (mem_insert_self _ _)
  have hlj : l ≠ j := by
    rintro rfl
    exact hout (mem_insert_of_mem (mem_singleton_self _))
  exact guard_fits hx hy hu hv (cert ⟨l, mem_range.mp hl⟩ hli hlj)

theorem impossible (U : Finset ℕ)
    (h : ∀ E ∈ (insert U B).powersetCard 2, recov (insert U B \ E)) : False := by
  by_cases a : 68 ∈ U ↔ 117 ∈ U
  · exact blocks 68 117 100 44 93 161 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) diff0 check0 U a h
  by_cases c : 68 ∈ U ↔ 100 ∈ U
  · exact blocks 68 100 117 18 9 93 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) diff1 check1 U c h
  have g : 117 ∈ U ↔ 100 ∈ U := by tauto
  exact blocks 117 100 68 18 21 161 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) diff2 check2 U g h

end KB


theorem Conjectures.Cuts.Refuteeebeb07c0a5577741af69d4c : ¬ (open scoped Classical in
let D := Finset.range 171
let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let b := fun i : ℕ =>
  if i = 28 then ({42, 60, 81} : Finset ℕ) else
  if i = 29 then ({2, 25, 63} : Finset ℕ) else
  if i = 30 then ({3, 28, 64} : Finset ℕ) else
  if i = 31 then ({7, 30, 69} : Finset ℕ) else
  if i = 33 then ({9, 32, 73} : Finset ℕ) else
  if i = 35 then ({8, 51, 77} : Finset ℕ) else
  if i = 52 then ({40, 49, 108} : Finset ℕ) else
  if i = 75 then ({31, 48, 140} : Finset ℕ) else
  if i = 78 then ({0, 23, 150} : Finset ℕ) else
  if i = 175 then ({76, 85, 88, 91, 105, 109} : Finset ℕ) else
  row i
let J := Finset.range 176
let B := J.image b
let rows := fun N : ℕ => (Finset.range N).filter fun q =>
  N < 2*q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N-q) ∧ Odd (N-q)
let nonres := fun q p : ℕ => ¬ ∃ x : ℕ, x < q ∧ (x*x) % q = p % q
let bit := fun q j : ℕ => if nonres q (Nat.nth Nat.Prime j) then (1:ℕ) else 0
let Q := rows 16814
let cut := fun V : Finset ℕ => Q.filter fun q => Odd (∑ j ∈ V, bit q j)
let permute : ℕ := 3686971445213100271328382669024180343273744491036150715614693374862655643492191974580678704944878495034267280746136930036367726046600311789135058517613437531434234860173294905845731306606956055350396168186365259328947616933318904785604771080516863276897326862553254472786160015538408324811893588973574889695362994677185442671128672033919763708735999146578278328525479192003023703692341715670664021852562303988656563749423938439297537026680045557731316849895032208510199286809770522707164819579473092104106649722920152153568526277838049754558747400345635690759681604642375726352881664192174052949933801157017155766715056825252556719178175568640544622252968702021995141035636665897455397286268787952401137660811670373123324097930250485510710830475443304323985086089334341905
let f := fun x : ℕ => (permute / 2^(15*x)) % 32768
let allowed := fun U : Finset ℕ => U ⊆ D ∧ U.Nonempty ∧ 2*U.card < 171 ∧
  ∃ V ∈ (Finset.range 169).powerset, cut V = U.image f ∨ cut V = Q \ U.image f
let good := fun (D : Finset ℕ) (w : ℕ → ℝ) =>
  (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card
let sq := fun (D U : Finset ℕ) (w : ℕ → ℝ) =>
  (∑ x ∈ D, if x ∈ U then -w x else w x)^2
let agree := fun (H : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ U ∈ H, sq D U w = sq D U v
let same := fun w v : ℕ → ℝ => ∀ i ∈ D, w i = v i
let recov := fun H : Finset (Finset ℕ) => ∀ w v : ℕ → ℝ, good D w → good D v → agree H w v → same w v
∃ U : Finset ℕ, allowed U ∧ U ∉ B ∧
  ∀ E ∈ (insert U B).powersetCard 2, recov (insert U B \ E)) := by
  rintro ⟨U, _, _, h⟩
  exact KB.impossible U h
