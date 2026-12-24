import Mathlib
import Conjectures.TriangleLogSaving.Ka01

/- We use the parity checks proved in RG02, the JG07 and JR06 tables,
and the perturbation lemma of KA01. When two repairs reuse a point,
three original rows through that point can also be balanced. One
possible obstruction is ruled out by the first separation test. -/
namespace FreshRepetition
open Finset
open Puncture (I)
open C28 (D)
open RepairDual (lost)
open JRSeven (q)
open BalancedBand (Signal)

def row (k : ℕ) := (C28.rows k).toFinset
def fresh (i x : ℕ) := insert x (row i)

lemma row_eq {i : ℕ} (hi : i ∈ I) : row i = JRSeven.row i :=
  (C28.tab hi).trans (HubBand.row hi).symm

lemma sub {i : ℕ} (hi : i ∈ I) : row i ⊆ D := by rw [row,C28.tab hi];exact C28.inside i

def palette : Finset ℕ :=
  {0,1,2,3,7,9,40,48,51,60,63,64,69,73,76,77,80,81,84,85,88,91,105,
   108,109,112,115,116,119,120,128,130,134,140,150,151,159,160,161,163,166,167,169}

def weight (i b : ℕ) := ((row i).image q ∩ RGTwo.stripe b).card
def parity (i x b : ℕ) :=
  (weight i b + if q x ∈ RGTwo.stripe b then 1 else 0) % 2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma palette_ok : ∀ i ∈ lost, ∀ x ∈ D, x ∉ row i →
    parity i x 0 = 0 → parity i x 1 = 0 → x ∈ palette := by decide +kernel

lemma get_color {i x : ℕ} (hi : i ∈ lost) (hx : x ∈ D) (no : x ∉ row i)
    {s : Finset ℕ} (hs : s ⊆ range 169)
    (h : JR11Code.cut s = (fresh i x).image q ∨
      JR11Code.cut s = PhaseRows.rowset \ (fresh i x).image q) :
    x ∈ palette := by
  have out : q x ∉ (row i).image q := by
    intro ex
    obtain ⟨a,ha,e⟩ := mem_image.mp ex
    exact no ((JRSeven.separated _ (sub (HubBand.in_range hi) ha) _ hx e) ▸ ha)
  have ok (b) : parity i x b = 0 := by
    have e := Nat.mod_eq_zero_of_dvd ((ZMod.natCast_eq_zero_iff _ _).mp (RGTwo.nullCut hs h b))
    rw [fresh, image_insert, inter_comm] at e
    unfold parity weight
    by_cases bb : q x ∈ RGTwo.stripe b
    · rw [insert_inter_of_mem bb, card_insert_of_notMem (fun h => out (mem_inter.mp h).1)] at e
      simpa only [ite_eq_left bb] using e
    rw [insert_inter_of_notMem bb] at e
    simpa only [ite_eq_right bb,add_zero] using e
  exact palette_ok i hi x hx no (ok 0) (ok 1)

def center (i : ℕ) : ℕ :=
  if i = 28 then 0 else if i = 29 then 1 else if i = 30 then 2 else if i = 31 then 3 else
  if i = 33 then 7 else if i = 35 then 9 else if i = 52 then 51 else if i = 75 then 40 else 48

def tail (x : ℕ) :=
  let r := C28.points x
  let kids := r.filter fun i => 28 ≤ i ∧ i ∉ lost
  kids ∪ ((r.filter fun i => i < 28) \ kids.image C28.label)

def others (x j : ℕ) : Finset (Finset ℕ) :=
  insert (row j) ((tail x).image fun i => (row i).erase x)

def Petals (T : Finset ℕ) (F : Finset (Finset ℕ)) : Prop :=
  T.card = 2 ∧ ∀ S ∈ F, S.card ≤ 26 ∧ (S ∩ T).card ≤ 1 ∧
    ∃ p ∈ S, p ∉ T ∧ ∀ V ∈ F, p ∈ V → V = S
instance (T F) : Decidable (Petals T F) := by unfold Petals; infer_instance

set_option maxRecDepth 8192 in
set_option maxHeartbeats 16000000 in
lemma tail_ok : ∀ x ∈ palette, (tail x).card = 3 ∧
    ∀ i ∈ tail x, i ∈ I ∧ i ∉ lost ∧ x ∈ row i := by decide +kernel

def Shape (x : ℕ) := ∀ i ∈ lost, x ∉ row i → x ≠ center i →
  ∀ j ∈ lost, i < j → x ∉ row j → x ≠ center j →
    Petals (row i) (others x j) ∨ Petals (row j) (others x i)
instance (x) : Decidable (Shape x) := by unfold Shape; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma geometry : ∀ x ∈ palette, Shape x := by decide +kernel

def isolates (S : Finset ℕ) (a b c : ℕ) :=
  (a ∈ S ↔ b ∉ S) ∧ (a ∈ S ↔ c ∉ S)
instance (S a b c) : Decidable (isolates S a b c) := by unfold isolates; infer_instance

def Test (H : Finset (Finset ℕ)) := ∀ a ∈ D, ∀ b ∈ D, ∀ c ∈ D,
  a ≠ b → a ≠ c → b ≠ c → 2 ≤ (H.filter fun S => isolates S a b c).card

def old := I \ lost
def fixed := old.image row
def family (t : ℕ → ℕ) := fixed ∪ lost.image (fun i => fresh i (t i))

def witnesses : ℕ → ℕ × ℕ × ℕ
  | 28 => (42,136,20)
  | 29 => (25,137,14)
  | 30 => (28,138,15)
  | 31 => (30,139,16)
  | 33 => (32,147,18)
  | 35 => (8,113,6)
  | 52 => (49,129,23)
  | 75 => (31,71,17)
  | _ => (23,90,13)

def Blocked (i : ℕ) : Prop :=
  let a := (witnesses i).1
  let c := (witnesses i).2.1
  let p := (witnesses i).2.2
  a ∈ D ∧ center i ∈ D ∧ c ∈ D ∧ a ≠ center i ∧ a ≠ c ∧ center i ≠ c ∧
    ¬isolates (fresh i (center i)) a (center i) c ∧
    (∀ k ∈ lost, k ≠ i → ∀ x ∈ palette, ¬ isolates (fresh k x) a (center i) c) ∧
    ∀ k ∈ old, isolates (row k) a (center i) c → k = p
instance (i) : Decidable (Blocked i) := by unfold Blocked; infer_instance

set_option maxRecDepth 16384 in
set_option maxHeartbeats 64000000 in
lemma block : ∀ i ∈ lost, Blocked i := by decide +kernel

lemma avoid {t : ℕ → ℕ} (h : Test (family t))
    (col : ∀ i ∈ lost, t i ∈ palette) {i : ℕ} (hi : i ∈ lost) : t i ≠ center i := by
  intro he
  let a := (witnesses i).1
  let c := (witnesses i).2.1
  let p := (witnesses i).2.2
  obtain ⟨ad,bd,cd,ab,ac,bc,no,bad,only⟩ := block i hi
  have sz := h a ad _ bd c cd ab ac bc
  have sub : ((family t).filter fun S => isolates S a (center i) c) ⊆ {row p} := by
    intro U hu
    obtain ⟨hu,iso⟩ := mem_filter.mp hu
    rcases mem_union.mp hu with hold|hnew
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp hold
      rw [only k hk iso]
      exact mem_singleton_self _
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hnew
    by_cases eq : k = i
    · subst k
      change isolates (fresh i (t i)) a (center i) c at iso
      rw [he] at iso
      exact (no iso).elim
    exact (bad k hk eq _ (col k hk) iso).elim
  have le := sz.trans (card_le_card sub)
  rw [card_singleton] at le
  omega


/- To balance five cuts through x, first balance their peripheral
sets. Give the distinguished pair weight 41 per point. Each other
set initially has mass at most 66 and a private point on which it
can absorb the shortfall to 82. -/
noncomputable section

lemma level {T : Finset ℕ} {F : Finset (Finset ℕ)} (h : Petals T F) :
    ∃ u : Signal, (∀ y, 1 ≤ u y) ∧ ∀ S ∈ insert T F, ∑ y ∈ S, u y = 82 := by
  classical
  let base : Signal := fun y => 1 + if y ∈ T then 40 else 0
  have mass (S : Finset ℕ) : ∑ y ∈ S, base y = S.card + (S ∩ T).card * (40:ℝ) := by
    simp [base,sum_add_distrib]
  let gap (S : Finset ℕ) : ℝ := 82 - ∑ y ∈ S, base y
  have nonneg (S) (hs : S ∈ F) : 0 ≤ gap S := by
    have a : (S.card : ℝ) ≤ 26 := by exact_mod_cast (h.2 S hs).1
    have b : ((S ∩ T).card : ℝ) ≤ 1 := by exact_mod_cast (h.2 S hs).2.1
    rw [show gap S = 82 - ∑ y ∈ S, base y from rfl, mass]
    linarith
  choose! p hp using fun S hs => (h.2 S hs).2.2
  let inc (S : Finset ℕ) (y : ℕ) := if p S = y then gap S else 0
  let u : Signal := fun y => base y + ∑ S ∈ F, inc S y
  have expand (S : Finset ℕ) :
      ∑ y ∈ S, u y = ∑ y ∈ S, base y + ∑ V ∈ F, if p V ∈ S then gap V else 0 := by
    simp only [u,inc,sum_add_distrib]
    rw [Finset.sum_comm (s:=S) (t:=F)]
    simp only [sum_ite_eq]
  refine ⟨u,?_,?_⟩
  · intro y
    have low : 1 ≤ base y := by unfold base;split <;> norm_num
    refine low.trans (le_add_of_nonneg_right (sum_nonneg ?_))
    intro S hs
    unfold inc
    split
    · exact nonneg S hs
    exact le_rfl
  intro S hs
  rw [expand]
  rcases mem_insert.mp hs with rfl|hs
  · rw [sum_eq_zero (fun V hv => ite_eq_right (hp V hv).2.1),mass,inter_self,h.1]
    norm_num
  rw [sum_eq_single_of_mem S hs (fun V hv ne =>
    ite_eq_right (fun bad => ne ((hp V hv).2.2 S hs bad).symm)), ite_eq_left (hp S hs).1]
  unfold gap
  ring

lemma lift {x : ℕ} (hx : x ∈ D) {u : Signal} (hu : ∀ y, 1 ≤ u y) :
    ∃ m : Signal, (∀ y ∈ D, 1 ≤ m y) ∧ ∀ W : Finset ℕ, x ∈ W →
      (∑ y ∈ W.erase x, u y) = 82 → BalancedBand.read D W m = 0 := by
  let z := (∑ y ∈ D.erase x, u y) - 164
  have sz : 1 ≤ z := by
    have lo : ∑ _ ∈ D.erase x, (1:ℝ) ≤ ∑ y ∈ D.erase x, u y := sum_le_sum (fun y _ => hu y)
    rw [sum_const,card_erase_of_mem hx,show D.card = 171 from card_range _,nsmul_eq_mul] at lo
    norm_num at lo
    unfold z
    linarith
  let m : Signal := fun y => if y = x then z else u y
  have val (S : Finset ℕ) (hs : x ∈ S) :
      ∑ y ∈ S, m y = ∑ y ∈ S.erase x, u y + z := by
    rw [← add_sum_erase _ m hs,add_comm]
    have e : ∑ y ∈ S.erase x, m y = ∑ y ∈ S.erase x, u y :=
      sum_congr rfl fun y hy => ite_eq_right (mem_erase.mp hy).1
    rw [e]
    simp [m]
  refine ⟨m,?_,?_⟩
  · intro y _
    unfold m
    split
    · exact sz
    exact hu _
  intro W hw e
  rw [BalancedBand.read,val _ hx,val _ hw,e]
  unfold z
  ring


def cut (t : ℕ → ℕ) (k : ℕ) := if k ∈ lost then fresh k (t k) else row k

def Unique (t : ℕ → ℕ) : Prop := ∀ w v : Signal, (∀ y ∈ D, 0 < w y) →
  (∀ y ∈ D, 0 < v y) →
  (∀ k ∈ I, BalancedBand.read D (cut t k) w ^ 2 = BalancedBand.read D (cut t k) v ^ 2) →
    ∀ y ∈ D, w y = v y

set_option maxRecDepth 8192 in
lemma obstruction {t : ℕ → ℕ} (u : Unique t) {L : Finset ℕ} (hl : L ⊆ I) (sz : L.card = 5)
    (m : Signal) (hm : ∀ x ∈ D, 1 ≤ m x)
    (bal : ∀ i ∈ L, BalancedBand.read D (cut t i) m = 0) : False := by
  let c := (∑ y ∈ D, m y) + 1
  have pos (y) (hy : y ∈ D) : 0 < m y := zero_lt_one.trans_le (hm y hy)
  have band : ∀ x ∈ D, ∀ y ∈ D, m x < c * m y := by
    intro x hx y hy
    have less : m x < c := lt_add_of_le_of_pos
      (single_le_sum (fun i hi => (pos i hi).le) hx) zero_lt_one
    exact less.trans_le (le_mul_of_one_le_right ((pos x hx).trans less).le (hm y hy))
  have n : (I \ L).card < D.card := by
    rw [card_sdiff_of_subset hl,sz,show I.card = 175 from card_range _,show D.card = 171 from card_range _]
    decide
  obtain ⟨w,v,hw,hv,ag,diff⟩ := BalancedBand.ambiguity (I:=I) (cut t) n pos band
    (fun i hi hn => bal i (by_contra fun h => hn (mem_sdiff.mpr ⟨hi,h⟩)))
  exact diff (u w v hw.1 hv.1 ag)

lemma impossible {t : ℕ → ℕ} (u : Unique t) {i j x : ℕ} (hi : i ∈ lost) (hj : j ∈ lost)
    (ne : i ≠ j) (ti : t i = x) (tj : t j = x)
    (hx : x ∈ D) (pal : x ∈ palette) (ni : x ∉ row i) (nj : x ∉ row j)
    (p : Petals (row i) (others x j)) : False := by
  obtain ⟨three,inc⟩ := tail_ok x pal
  have out {k : ℕ} (hk : k ∈ lost) : k ∉ tail x := fun h => (inc _ h).2.1 hk
  have sub : insert i (insert j (tail x)) ⊆ I :=
    insert_subset (HubBand.in_range hi) (insert_subset (HubBand.in_range hj) (fun _ hk => (inc _ hk).1))
  have size : (insert i (insert j (tail x))).card = 5 := by
    rw [card_insert_of_notMem (by simp [ne,out hi]),card_insert_of_notMem (out hj),three]
  obtain ⟨w,hw,mass⟩ := level p
  obtain ⟨m,hm,halves⟩ := lift hx hw
  refine obstruction u sub size m hm fun k hk => ?_
  simp only [mem_insert] at hk
  rcases hk with rfl|rfl|hk
  · rw [cut,ite_eq_left hi,ti,fresh]
    apply halves _ (mem_insert_self ..)
    rw [erase_insert ni]
    exact mass _ (mem_insert_self ..)
  · rw [cut,ite_eq_left hj,tj,fresh]
    apply halves _ (mem_insert_self ..)
    rw [erase_insert nj]
    exact mass _ (mem_insert_of_mem (mem_insert_self ..))
  have b := inc k hk
  rw [cut,ite_eq_right b.2.1]
  exact halves _ b.2.2 (mass _ (mem_insert_of_mem (mem_insert_of_mem
    (mem_image_of_mem (fun l => (row l).erase x) hk))))

lemma main {t : ℕ → ℕ} (u : Unique t) (test : Test (family t))
    (valid : ∀ i ∈ lost, t i ∈ D ∧ t i ∉ row i ∧ t i ∈ palette) :
    Set.InjOn t ↑lost := by
  intro i hi j hj eq
  change i ∈ lost at hi
  change j ∈ lost at hj
  have pal (i) (hi : i ∈ lost) := (valid i hi).2.2
  have hx := (valid i hi).1
  have hp := pal i hi
  have ni := (valid i hi).2.1
  have nj : t i ∉ row j := eq.symm ▸ (valid j hj).2.1
  have ai := avoid test pal hi
  have aj : t i ≠ center j := eq.symm ▸ avoid test pal hj
  have alt (ne : i ≠ j) :
      Petals (row i) (others (t i) j) ∨ Petals (row j) (others (t i) i) := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact geometry _ hp i hi ni ai j hj h nj aj
    exact (geometry _ hp j hj nj aj i hi h ni ai).symm
  by_contra ne
  exact (alt ne).elim (impossible u hi hj ne rfl eq.symm hx hp ni nj)
    (impossible u hj hi (Ne.symm ne) eq.symm rfl hx hp nj ni)


def fromTape (t : ℕ → ℕ) := old.image JRSeven.row ∪
  lost.image fun i => insert (t i) (JRSeven.row i)

lemma same_family (t : ℕ → ℕ) : family t = fromTape t := by
  unfold family fixed fromTape
  refine congrArg₂ (fun S T : Finset (Finset ℕ) => S ∪ T) ?_ ?_
  · exact image_congr fun _ hi => row_eq (mem_sdiff.mp hi).1
  exact image_congr fun i hi => by simp only [fresh,row_eq (HubBand.in_range hi)]

lemma reduce {t : ℕ → ℕ} (dom : ∀ i ∈ lost, t i ∈ D)
    (same : ∀ w v : Signal, (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card →
      (∀ x ∈ D, 0 ≤ v x) ∧ 3 ≤ (D.filter fun x => 0 < v x).card →
      (∀ S ∈ fromTape t, (∑ y ∈ D, if y ∈ S then -w y else w y) ^ 2 =
        (∑ y ∈ D, if y ∈ S then -v y else v y) ^ 2) → ∀ y ∈ D, w y = v y) :
    Unique t := by
  have good (w : Signal) (pos : ∀ x ∈ D, 0 < w x) :
      (∀ x ∈ D, 0 ≤ w x) ∧ 3 ≤ (D.filter fun x => 0 < w x).card :=
    ⟨fun x hx => (pos x hx).le,by rw [filter_true_of_mem pos,show D.card = 171 from card_range _]; decide⟩
  intro w v hw hv ag
  refine same w v (good w hw) (good v hv) ?_
  rw [← same_family]
  intro S hs
  obtain ⟨k,hk,e⟩ : ∃ k ∈ I, cut t k = S := by
    rcases mem_union.mp hs with a|a
    · obtain ⟨k,hk,rfl⟩ := mem_image.mp a
      exact ⟨k,(mem_sdiff.mp hk).1,ite_eq_right (mem_sdiff.mp hk).2⟩
    obtain ⟨k,hk,rfl⟩ := mem_image.mp a
    exact ⟨k,HubBand.in_range hk,ite_eq_left hk⟩
  have inside : cut t k ⊆ D := by
    unfold cut
    split
    · next h => exact insert_subset (dom k h) (sub hk)
    exact sub hk
  rw [← e,BalancedBand.read_eq inside,BalancedBand.read_eq inside]
  exact ag k hk

end
end FreshRepetition

open FreshRepetition in
open RepairDual (lost) in
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2400000 in
theorem Conjectures.Cuts.Refute3265ea81f5e35829acc3057e : ¬ (open scoped Classical in
let D := Finset.range 171
let tape : ℕ := 44828133989530488373263082299836426084311983731031720275328120302016306649887866777064797597114316820747537550718859974748651730371454182424207614336774313020739855768786701788042274285836511586249677956376761496480060089294351973462150824699349763210653111723466436092959943511108255679061022551358114317859170307996577861333750629210046290692591432987926870701447697380811336519077246601056929021531724319467166391936302803717269921935057762170165026215325762561145272574695332644195857479593241363093247507621644765769039545557802380721683805234597234039131129095648503627302729232474889356612310787196624037070443177108119770908294007561420873114902211618181891681068794951341668512469342516562939243215973569273528518728430362225865036876555473953115478047423822162674514496420028030862025787778299054804416208262304726861844074259297984219520263925888306915494207442645775711424153701234038446937798594497877781556085572340350760892699694938635930432537284344543211031301570975885567929675517231309286934934390924007144684105444363657685503082820887700544988426310807581674169723132806043992972910539236568024472651134552850884209341653740586582047433974221363063763875847814845473740691062262759191614658907870086103571250642941790162862518893603804989739795875702389367766275062457878414869504118152704149646440608715851557268969095214491016935080761491705759049135823252847311666960084879096292191649468695193918569376268250310370390368379975488006813584996365933822695625762831250855074244176495443809388583210017664099353784900714571585226838187532916729544610465003033042296124029289335042181777027903612933167533852152142737786944017469168649524933930882116974639605692397848239749525615058735551955573581252277587014592242888114026459915893169721502494891351877686572266472881969251455626696386716190836547569749423087267151550471806861196196348130070895047479666732313809581074261188526632594929799047401486841308872038373459394898453917307162102371340434362328338789324106251891376198132367360910714145123028589385371866515536734893771223003247534709439408983061160675123431922714873340859555393261279487847238375344977805249864331238927401843707184532476898648795857350079951691293399818635091085555313585278057127754914931803196992423507573591436125319985257948920317553095817061424184443028654646546223881949153723972656675122408686316575895224461038672191582977604849802991671193577781971118541134844958040063807128934934621182370978308105806132347649
let row := fun i : ℕ => D.filter fun x =>
  ∃ j ∈ Finset.range 6, (tape / 2^(8*(6*x+j))) % 256 = i+1
let lost : Finset ℕ := {28, 29, 30, 31, 33, 35, 52, 75, 78}
let fixed := ((Finset.range 175) \ lost).image row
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
let lin := fun (U : Finset ℕ) (w : ℕ → ℝ) => ∑ x ∈ D, if x ∈ U then -w x else w x
let agree := fun (H : Finset (Finset ℕ)) (w v : ℕ → ℝ) => ∀ U ∈ H, sq D U w = sq D U v
let same := fun w v : ℕ → ℝ => ∀ i ∈ D, w i = v i
let recov := fun H : Finset (Finset ℕ) => ∀ w v : ℕ → ℝ, good D w → good D v → agree H w v → same w v
let sep := fun (U : Finset ℕ) (x y : ℕ) => (x ∈ U ↔ y ∉ U)
let tests := fun H : Finset (Finset ℕ) =>
  (∀ x ∈ D, ∀ y ∈ D, ∀ z ∈ D, x ≠ y → x ≠ z → y ≠ z →
    2 ≤ (H.filter fun U => sep U x y ∧ sep U x z).card ∧
    ∀ w ∈ D, w ≠ x → w ≠ y → w ≠ z →
      2 ≤ (H.filter fun U => sep U x y ∧ ¬ sep U z w).card) ∧
  ∀ E ∈ H, ∀ d : ℕ → ℝ, (∀ U ∈ H.erase E, lin U d = 0) → ∀ i ∈ D, d i = 0
∃ t : ℕ → ℕ,
  let r := fun i => insert (t i) (row i)
  let H := fixed ∪ lost.image r
  (∀ i ∈ lost, t i ∈ D ∧ t i ∉ row i ∧ allowed (r i)) ∧ H.card = 175 ∧
  (∃ i ∈ lost, ∃ j ∈ lost, i ≠ j ∧ t i = t j) ∧ tests H ∧ recov H) := by
  classical
  intro data
  obtain ⟨t,facts,_,⟨i,hi,j,hj,ne,eq⟩,tests,recovers⟩ := data
  have valid : ∀ k ∈ lost, t k ∈ C28.D ∧ t k ∉ row k ∧ t k ∈ palette := by
    intro k hk
    obtain ⟨hx,hn,_,_,_,s,hs,rs⟩ := facts k hk
    have rwk := row_eq (HubBand.in_range hk)
    have out : t k ∉ row k := rwk.symm ▸ hn
    refine ⟨hx,out,get_color hk hx out (Finset.mem_powerset.mp hs) ?_⟩
    have qe : JRSeven.q = fun x => (JRSeven.permute / 2^(15*x)) % 32768 := by
      funext x
      rw [JRSeven.q,Nat.shiftRight_eq_div_pow]
    rw [fresh,rwk,qe]
    simp only [ite_not] at rs
    exact rs
  have test : Test (family t) := by
    rw [same_family]
    exact fun a ha b hb c hc ab ac bc => (tests.1 a ha b hb c hc ab ac bc).1
  have u : Unique t := reduce (fun k hk => (valid k hk).1) recovers
  exact ne (FreshRepetition.main u test valid hi hj eq)
