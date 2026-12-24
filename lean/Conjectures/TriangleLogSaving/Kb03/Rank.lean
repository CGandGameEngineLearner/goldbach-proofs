import Mathlib
import Conjectures.TriangleLogSaving.Kb03.Adapt

namespace OnePoint
open Finset Extra
open JRSeven (D)

lemma rule {q : Bool} {a : GVec} {s r : ℕ}
    (h : safe q a s = true) (hr : r < 175) (hn : ¬ s.testBit (pos r) = true) :
    bil a (column5 q r) ≠ 0 := by
  obtain ⟨hc,eq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨sm,hp,hn'⟩ := of_decide_eq_true hc
  intro e
  have b := bit_pair sm hp hn' hr e
  apply hn
  have hh := congrArg (fun z : ℕ => z.testBit (pos r)) (beq_iff_eq.mp eq)
  simpa only [Nat.testBit_or,b,Bool.true_or] using hh.symm

lemma nonsingular (passed : Passed) {i j k t r : ℕ} {u v w : Bool}
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (a : touch i j) (b : touch i k) (c : touch j k)
    (ui : u = true → 28 ≤ i ∧ label i < 28)
    (vj : v = true → 28 ≤ j ∧ label j < 28)
    (wk : w = true → 28 ≤ k ∧ label k < 28)
    (fit : fitsTail i j k t) (hr : r < 175)
    (out : r ∉ bundle i u ∪ bundle j v ∪ bundle k w ∪ stub t) :
    let q := adapt i j k u v w
    vol (joined5 q i u) (joined5 q j v) (joined5 q k w) (last5 q t) (column5 q r) ≠ 0 := by
  have h₀ := passed i hi
  unfold audit at h₀
  have h₁ := List.all_eq_true.mp h₀ j
    (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),later_ok hi hj ij a⟩)
  have h₂ := List.all_eq_true.mp h₁ k
    (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk),later_ok hi hk (ij.trans jk) b⟩)
  simp only [later_ok hj hk jk c,Bool.not_true,Bool.false_or,triple] at h₂
  have h₃ := List.all_eq_true.mp h₂ u (choice ui)
  have h₄ := List.all_eq_true.mp h₃ v (choice vj)
  have h₅ := List.all_eq_true.mp h₄ w (choice wk)
  apply rule (List.all_eq_true.mp h₅ t (in_fourths hi hj hk ij jk fit)) hr
  have ne : pos 175 ≠ pos r := by unfold pos; omega
  simpa only [Nat.testBit_or,Bool.or_eq_true,token_ok,seal_ok,Nat.testBit_two_pow,
    decide_eq_true_eq,ne,or_false,mem_union] using out


def gain (q : Bool) (i : ℕ) := if i = 175 then 0 else coeff q i

def evalAt (q : Bool) (x : ℕ) : ℤ :=
  if q then (if x = 36 then 361192 else 0)
  else -11 * (if x = 154 then -1 else 1)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 18000000 in
lemma local_eq : ∀ q : Bool, ∀ x ∈ D,
    (∑ i ∈ I, gain q i) - 2*(∑ i ∈ points x, gain q i) = evalAt q x := by decide +kernel

lemma expand (q : Bool) (d : ℕ → ℝ) :
    ∑ i ∈ I, (gain q i : ℝ) * score d i = ∑ x ∈ D, (evalAt q x : ℝ) * d x := by
  have aux (i : ℕ) :
      (gain q i : ℝ) * score d i =
      ∑ x ∈ D, ((gain q i : ℝ) - 2 * if hit x i then (gain q i : ℝ) else 0) * d x := by
    rw [score, R, sum_filter]
    simp only [sub_mul, mul_assoc, ite_mul, zero_mul, sum_sub_distrib, ← mul_sum]
    rw [mul_sub,mul_left_comm _ 2]
    simp only [mul_sum,mul_ite,mul_zero]
  simp_rw [aux]
  rw [sum_comm]
  refine sum_congr rfl fun x hx => ?_
  rw [← sum_mul, sum_sub_distrib, ← mul_sum, ← sum_filter]
  have h := local_eq q x hx
  rw [← point_eq hx] at h
  apply congrArg (fun b : ℝ => b * d x)
  exact_mod_cast h

noncomputable section
open scoped Classical

def eye (d : ℕ → ℝ) := (∑ x ∈ D, d x) - 2*d 154
def val (d : ℕ → ℝ) (i : ℕ) := if i = 175 then 0 else score d i
def carry (q : Bool) (d : ℕ → ℝ) := if q then d 36 = 0 else eye d = 0

lemma newRelation {q : Bool} {d : ℕ → ℝ} (h : carry q d) :
    ∑ i ∈ I, (gain q i : ℝ) * score d i = 0 := by
  rw [expand]
  cases q
  · change eye d = 0 at h
    have aux (x) :
        (evalAt false x : ℝ) * d x = -11 * (d x - 2 * if x = 154 then d x else 0) := by
      by_cases e : x = 154 <;> simp [evalAt,e]
      ring
    simp_rw [aux]
    rw [← mul_sum,sum_sub_distrib,← mul_sum,sum_ite_eq',ite_eq_left (by decide : 154 ∈ D)]
    change -11 * eye d = 0
    rw [h,mul_zero]
  change d 36 = 0 at h
  refine sum_eq_zero fun x _ => ?_
  by_cases e : x = 36 <;> simp [evalAt,e,h]

set_option maxRecDepth 8192 in
lemma row_relation {q : Bool} {d : ℕ → ℝ} (h : carry q d) (p : Fin 5) :
    ∑ i ∈ I, (column5 q i p : ℝ) * val d i = 0 := by
  by_cases f : p = 4
  · subst p
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (newRelation h)
    by_cases e : i = 175 <;> simp [gain,val,e,column5]
  have z : vec 175 p = 0 := by fin_cases p <;> first | contradiction | decide +kernel
  have t (i) : column5 q i p = vec i p := by
    fin_cases p <;> simp [column5] at *
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (annihilate d p)
  by_cases e : i = 175 <;> simp [val,t,e,z]

lemma unique {d : ℕ → ℝ} (h : ∀ i ∈ I, val d i = 0) : ∀ x ∈ D, d x = 0 := by
  have hv (i) (hi : i ∈ I) (ne : i ≠ 175) : score d i = 0 := by simpa only [val,ite_eq_right ne] using h i hi
  have hz := annihilate d 4
  rw [sum_eq_single_of_mem 175 (by decide : 175 ∈ I)
    (fun i hi ne => by rw [hv i hi ne, mul_zero])] at hz
  have r : (vec 175 4 : ℝ) ≠ 0 := by exact_mod_cast (show vec 175 4 ≠ 0 by decide +kernel)
  apply from_zero d
  intro i hi
  rcases eq_or_ne i 175 with rfl|ne
  · exact (mul_eq_zero.mp hz).resolve_left r
  exact hv i hi ne


/- The mass and difference data common to both arguments. We keep
the 176th score outside the active set. -/
def moving (e : ℕ) (d : ℕ → ℝ) :=
  (I.erase e).filter fun i => val d i ≠ 0

structure Data (e : ℕ) (m d : ℕ → ℝ) : Prop where
  valid : e < 175
  mass : Scene 175 m 0
  liveD : diff d ⊆ live m
  halves : ∀ i ∈ moving e d, Half m (R i)
  eyeTest : eye d = 0 ∨ Half m {154}

variable {e : ℕ} {m d : ℕ → ℝ}

lemma bounded (e d) : moving e d ⊆ I := (filter_subset ..).trans (erase_subset ..)

lemma mv {i : ℕ} (hi : i ∈ moving e d) :
    i ∈ I ∧ i ≠ e ∧ i ≠ 175 ∧ score d i ≠ 0 := by
  obtain ⟨hi,hv⟩ := mem_filter.mp hi
  obtain ⟨ne,hi⟩ := mem_erase.mp hi
  have a : i ≠ 175 := by intro eq; simp [val,eq] at hv
  exact ⟨hi, ne, a, by simpa [val,a] using hv⟩

lemma add_moving {i : ℕ} (hi : i ∈ I) (he : i ≠ e) (ht : i ≠ 175)
    (nz : score d i ≠ 0) : i ∈ moving e d :=
  mem_filter.mpr ⟨mem_erase.mpr ⟨he,hi⟩,by simpa [val,ht] using nz⟩

lemma within (h : Data e m d) {i : ℕ} (hi : i ∈ moving e d)
    (hp : label i ∈ moving e d) {x : ℕ} (hx : x ∈ R (label i)) (hn : x ∉ R i) :
    d x = 0 := by
  by_contra non
  have vis := h.liveD (mem_filter.mpr ⟨inside _ hx,non⟩)
  have fit := bind h.mass (h.halves i hi) (h.halves _ hp) vis
  exact hn ((fit.2 (par (bounded e d hi))).resolve_left (not_not.mpr hx))

def flag (e : ℕ) (d : ℕ → ℝ) := paired (moving e d)
def fiber (e : ℕ) (d : ℕ → ℝ) (i : ℕ) := bundle i (flag e d i)

lemma flag_ok (e d i) (u : flag e d i = true) :
    28 ≤ i ∧ label i < 28 :=
  ⟨(of_decide_eq_true u).2.1,(of_decide_eq_true u).2.2.1⟩

lemma tiedVal (h : Data e m d) {i : ℕ} (u : flag e d i = true) :
    val d (label i) = val d i := by
  obtain ⟨hi,_,_,hp⟩ := of_decide_eq_true u
  have same : ∑ x ∈ R i, d x = ∑ x ∈ R (label i), d x :=
    sum_subset (par (bounded e d hi)) (fun _ hx hn => within h hi hp hx hn)
  rw [val,val,ite_eq_right (mv hp).2.2.1,ite_eq_right (mv hi).2.2.1,score,score,same]

lemma chosen (h : Data e m d) (hz : eye d = 0) (i j k : ℕ) :
    carry (adapt i j k (flag e d i) (flag e d j) (flag e d k)) d := by
  have aux (hh : flag e d 102 = true) : d 36 = 0 := by
    obtain ⟨hi,_,_,hp⟩ := of_decide_eq_true hh
    exact within h hi hp (by rw [← bit (parent_in 102)];decide +kernel)
      (by rw [← bit (bounded e d hi)];decide +kernel)
  unfold carry
  split
  · next q =>
    simp only [adapt,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at q
    rcases q with (⟨rfl,u⟩|⟨rfl,u⟩)|⟨rfl,u⟩ <;> exact aux u
  exact hz

lemma fiber_eq (h : Data e m d) {a i : ℕ} (ha : a ∈ fiber e d i) :
    val d a = val d i := by
  unfold fiber bundle at ha
  split at ha
  · next u =>
    rcases mem_insert.mp ha with rfl|ha
    · rfl
    rw [mem_singleton.mp ha]
    exact tiedVal h u
  rw [mem_singleton.mp ha]

lemma fiber_sum (h : Data e m d) (q : Bool) (i : ℕ) (p : Fin 5) :
    ∑ a ∈ fiber e d i, (column5 q a p : ℝ) * val d a =
      (joined5 q i (flag e d i) p : ℝ) * val d i := by
  by_cases u : flag e d i = true
  · have b := flag_ok e d i u
    have ne : i ≠ label i := b.2.trans_le b.1 |>.ne'
    simp [fiber, bundle,u,joined5,ne,tiedVal h u,add_mul]
  simp [fiber, bundle,u,joined5]

def tip (t : ℕ) (d : ℕ → ℝ) := if t = 176 then 0 else val d t
lemma tip_sum (d : ℕ → ℝ) (q : Bool) (t : ℕ) (p : Fin 5) :
    ∑ a ∈ stub t, (column5 q a p : ℝ) * val d a =
      (last5 q t p : ℝ) * tip t d := by
  by_cases ht : t = 176 <;> simp [tip,stub,last5,ht]


lemma spare (h : Data e m d) {U : Finset ℕ} (sz : U.card ≤ 7) :
    ∃ r < 175, r ∉ U ∧ (e ∈ U ∨ e = r) := by
  by_cases he : e ∈ U
  · have no : ¬ range 175 ⊆ U := by
      intro b
      have t := card_le_card b
      rw [card_range] at t
      omega
    obtain ⟨r,hr,hn⟩ := not_subset.mp no
    exact ⟨r,mem_range.mp hr,hn,.inl he⟩
  exact ⟨e,h.valid,he,.inr rfl⟩

set_option maxHeartbeats 1800000 in
set_option maxRecDepth 8192 in
lemma clique (passed : Passed) (h : Data e m d) (eye0 : eye d = 0)
    (pairs : ∀ i ∈ moving e d, ∀ j ∈ moving e d, touch i j) :
    ∀ x ∈ D, d x = 0 := by
  obtain ⟨W,fam,i,hi,j,hj,k,hk,t,ij,jk,ft,pad⟩ :=
    (rep_fam (bounded e d) pairs).pad
  let f := flag e d
  let A := fiber e d i
  let B := fiber e d j
  let C := fiber e d k
  let U := A ∪ B ∪ C ∪ stub t
  have sub : U ⊆ I :=
    union_subset (union_subset (union_subset (bsub (fam.rows hi) _) (bsub (fam.rows hj) _))
      (bsub (fam.rows hk) _)) ft.sub
  have sz : U.card ≤ 7 := by
    have ss : (stub t).card ≤ 1 := by unfold stub; split <;> simp
    exact (card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (add_le_add (bsize ..) (bsize ..))) (bsize ..))) ss)
  have incl : moving e d ⊆ U := by
    intro r hr
    obtain ⟨a,ha,b⟩ := Extra.cover hr
    rcases mem_union.mp (pad ha) with p|p
    · simp only [mem_insert,mem_singleton] at p
      refine mem_union_left _ ?_
      simp only [mem_union]
      rcases p with rfl|rfl|rfl
      · exact .inl (.inl b)
      · exact .inl (.inr b)
      · exact .inr b
    rw [ft.lone _ p] at b
    exact mem_union_right _ b
  obtain ⟨r,hr,out,er⟩ := spare h sz
  have ri : r ∈ I := mem_range.mpr (show r < 176 by omega)
  have off (a) (ha : a ∈ I) (hn : a ∉ insert r U) : val d a = 0 := by
    by_contra nz
    have ne : a ≠ e := by
      rintro rfl
      exact hn (mem_insert.mpr er.symm)
    exact hn (mem_insert_of_mem (incl (mem_filter.mpr ⟨mem_erase.mpr ⟨ne,ha⟩,nz⟩)))
  let q := adapt i j k (f i) (f j) (f k)
  have rk := nonsingular passed (fam.rows hi) (fam.rows hj) (fam.rows hk) ij jk
    (fam.hits _ hi _ hj) (fam.hits _ hi _ hk) (fam.hits _ hj _ hk)
    (flag_ok e d i) (flag_ok e d j) (flag_ok e d k) ft hr out
  have lin : equation (joined5 q i (f i)) (joined5 q j (f j)) (joined5 q k (f k))
      (last5 q t) (column5 q r) (val d i) (val d j) (val d k) (tip t d) (val d r) := by
    intro p
    have eq : ∑ a ∈ insert r U, (column5 q a p : ℝ) * val d a = 0 :=
      (sum_subset (insert_subset ri sub)
        (fun a ha hn => by rw [off a ha hn,mul_zero])).trans (row_relation (chosen h eye0 i j k) p)
    have ab : Disjoint A B := bdisj ij _ _
    have ac : Disjoint (A ∪ B) C :=
      disjoint_union_left.mpr ⟨bdisj (ij.trans jk) _ _,bdisj jk _ _⟩
    have at' : Disjoint (A ∪ B ∪ C) (stub t) :=
      disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨ft.away (ij.trans jk).le _,ft.away jk.le _⟩,
        ft.away le_rfl _⟩
    rw [sum_insert out,show U = A ∪ B ∪ C ∪ stub t from rfl,sum_union at',sum_union ac,
      sum_union ab,tip_sum] at eq
    unfold A B C at eq
    rw [fiber_sum h,fiber_sum h,fiber_sum h] at eq
    exact (add_comm _ _).trans eq
  obtain ⟨zi,zj,zk,zt,zr⟩ := independent rk lin
  apply unique
  intro a ha
  by_cases branch : a ∈ insert r U
  · simp only [mem_insert,U,mem_union] at branch
    rcases branch with rfl|(((s|s)|s)|s)
    · exact zr
    · exact (fiber_eq h s).trans zi
    · exact (fiber_eq h s).trans zj
    · exact (fiber_eq h s).trans zk
    unfold stub at s
    split at s
    · simp at s
    next ht =>
      rw [mem_singleton.mp s]
      simpa only [tip,ite_eq_right ht] using zt
  exact off a ha branch


def ucol (i : ℕ) : ℤ := vec i 0 + vec i 1 + vec i 2 + vec i 3

lemma earlier (d : ℕ → ℝ) (p : Fin 5) (hp : p ≠ 4) :
    ∑ i ∈ I, (vec i p : ℝ) * val d i = 0 := by
  have z : vec 175 p = 0 := by fin_cases p <;> first | contradiction | decide +kernel
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (annihilate d p)
  by_cases e : i = 175 <;> simp [val,e,z]

lemma u_eq (d : ℕ → ℝ) : ∑ i ∈ I, (ucol i : ℝ) * val d i = 0 := by
  simp only [ucol,Int.cast_add,add_mul,sum_add_distrib]
  rw [earlier d 0 (by decide),earlier d 1 (by decide),earlier d 2 (by decide),
      earlier d 3 (by decide)]
  norm_num

def around := points 154

set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma fan : ∀ k ∈ range 175, ucol k ≠ 0 ∧ ∀ A ∈ around.powerset,
    k ∉ A → A.Nonempty →
      (∑ i ∈ A, vec i 0) * ucol k ≠ (∑ i ∈ A, ucol i) * vec k 0 := by
  decide +kernel

lemma projected (h : Data e m d)
    (same : ∀ i ∈ moving e d, val d i = eye d)
    {w : ℕ → ℤ} (zero : ∑ i ∈ I, (w i : ℝ) * val d i = 0) :
    (w e : ℝ) * val d e + (↑(∑ i ∈ moving e d, w i) : ℝ) * eye d = 0 := by
  have he : e ∈ I := mem_range.mpr (h.valid.trans (by decide : 175 < 176))
  have eq : ∑ i ∈ insert e (moving e d), (w i : ℝ) * val d i = 0 := by
    refine Eq.trans (sum_subset (insert_subset he (bounded e d)) ?_) zero
    intro i hi hn
    have hz : val d i = 0 := by
      by_contra nz
      exact hn (mem_insert_of_mem (mem_filter.mpr ⟨mem_erase.mpr
        ⟨fun b => hn (mem_insert.mpr (.inl b)),hi⟩,nz⟩))
    rw [hz,mul_zero]
  rw [sum_insert (fun a => (mv a).2.1 rfl)] at eq
  rw [Int.cast_sum,sum_mul]
  refine Eq.trans (congrArg ((w e:ℝ) * val d e + ·) ?_) eq
  exact sum_congr rfl fun i hi => by rw [same _ hi]

/- A balanced singleton excludes all other mass from a balanced row
through it. Hence all moving original rows have the same score. Two
fixed projections of the old frame suffice for these small fans. -/
set_option maxRecDepth 8192 in
lemma radial (h : Data e m d) (ha : Half m {154})
    (all : ∀ i ∈ moving e d, 154 ∈ R i) : ∀ x ∈ D, d x = 0 := by
  let A := moving e d
  have same (i) (hi : i ∈ moving e d) : val d i = eye d := by
    have sub : ({154} : Finset ℕ) ⊆ R i := singleton_subset_iff.mpr (all i hi)
    have half := h.halves i hi
    unfold Half at ha half
    have mass : (∑ x ∈ ({154} : Finset ℕ),m x) = ∑ x ∈ R i,m x := by
      linarith only [ha,half]
    have eq : ∑ x ∈ ({154} : Finset ℕ),d x = ∑ x ∈ R i,d x := by
      refine sum_subset sub fun x hx no => ?_
      by_contra nz
      exact no (vanish h.mass sub (inside _) mass
        (h.liveD (mem_filter.mpr ⟨inside _ hx,nz⟩)) hx)
    rw [val,ite_eq_right (mv hi).2.2.1,score,← eq,sum_singleton,eye]
  have sub : A ⊆ around := by
    unfold around
    rw [← point_eq (by decide : 154 ∈ D)]
    exact fun i hi => mem_filter.mpr ⟨bounded e d hi,(mem.mp (all i hi)).2⟩
  obtain ⟨ne,good⟩ := fan e (mem_range.mpr h.valid)
  have n : (ucol e : ℝ) ≠ 0 := by exact_mod_cast ne
  have left := projected h same (w:=fun i => vec i 0) (earlier d 0 (by decide))
  have right := projected h same (u_eq d)
  have empty : A = ∅ := by
    by_contra hn
    obtain ⟨a,aa⟩ := nonempty_iff_ne_empty.mpr hn
    have neq := good A (mem_powerset.mpr sub) (fun he => (mv he).2.1 rfl) ⟨a,aa⟩
    have z : ((∑ i ∈ A, vec i 0 : ℤ) : ℝ) * ucol e - ((∑ i ∈ A, ucol i : ℤ) : ℝ) * vec e 0 ≠ 0 :=
      sub_ne_zero.mpr (by exact_mod_cast neq)
    apply (mem_filter.mp aa).2
    rw [same a aa]
    apply (mul_eq_zero.mp (show
      (((∑ i ∈ A, vec i 0 : ℤ) : ℝ) * ucol e - ((∑ i ∈ A, ucol i : ℤ) : ℝ) * vec e 0) * eye d = 0 by
        unfold A
        linear_combination (ucol e:ℝ) * left - (vec e 0:ℝ) * right)).resolve_left z
  change moving e d = ∅ at empty
  rw [empty,sum_empty,Int.cast_zero,zero_mul,add_zero] at right
  apply unique
  intro i hi
  rcases eq_or_ne i e with rfl|hne
  · exact (mul_eq_zero.mp right).resolve_left n
  by_contra nz
  have a : i ∈ moving e d := mem_filter.mpr ⟨mem_erase.mpr ⟨hne,hi⟩,nz⟩
  simp [empty] at a

end
end OnePoint
