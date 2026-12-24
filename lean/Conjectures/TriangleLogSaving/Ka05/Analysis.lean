import Mathlib
import Conjectures.TriangleLogSaving.Ka05.Table

namespace RepairFamily
open Finset Extra
open JRSeven (D)

/- The signed packed test extends the two specializations in our KB03 proof
to eight complete replacement matrices. In each row we allow both the row
alone and its sum with the containing parent, when the two readouts agree. -/
def above (q : ℕ) (r : ℕ) : GVec := fun p => (lane q p + high r) / (2*high r)
def residue (q : ℕ) (r : ℕ) : GVec := fun p =>
  lane q p - 2*high r * above q r p - width r * column q r p

def Sound (q : ℕ) := ∀ r : Fin 176, ∀ p : Fin 5,
    |residue q r p| * 2^125 ≤ width r

lemma error {a : GVec} (h : Extra.small a) {q : ℕ} (bounds : Sound q) {r : ℕ} (hr : r < 176) :
    |2 * bil a (residue q r)| ≤ width r := by
  have t (p) : 16 * |a p * residue q r p| ≤ width r := by
    rw [abs_mul]
    have v := mul_le_mul_of_nonneg_right (h p) (abs_nonneg (residue q r p))
    have u : |residue q r p| * 2^125 ≤ width r := bounds ⟨r,hr⟩ p
    linarith only [v,u,abs_nonneg (residue q r p)]
  have w (p) := (abs_le.mp (le_refl |a p * residue q r p|))
  unfold bil
  rw [abs_le]
  constructor <;> linarith only [t 0,t 1,t 2,t 3,t 4,w 0,w 1,w 2,w 3,w 4,
    show 0 ≤ width r by unfold width; positivity]

set_option maxHeartbeats 2400000 in
lemma bit_pair {q : ℕ} (bounds : Sound q) {a : GVec} (h : Extra.small a)
    (hp : 0 ≤ bias + 2*bil a (lane q)) (hn : 0 ≤ bias - 2*bil a (lane q))
    {r : ℕ} (hr : r < 176) (z : bil a (column q r) = 0) :
    (stamps q a).testBit (pos r) = true := by
  have d : digitOK r := digit_valid ⟨r,by omega⟩
  have eq : bil a (lane q) = bil a (residue q r) + 2*high r * bil a (above q r) := by
    calc
      _ = bil a (residue q r) + 2*high r * bil a (above q r) +
          width r * bil a (column q r) := by unfold bil residue; ring
      _ = _ := by rw [z,mul_zero,add_zero]
  have lift (s : ℤ) (sign : s = 1 ∨ s = -1)
      (lo : 0 ≤ bias + s * (2*bil a (lane q))) :
      (bias + s * (2*bil a (lane q))).toNat.testBit (pos r) = true := by
    have step : high r = 2^pos r := rfl
    have bd : 3 * width r < high r := by
      rw [high_eq]
      exact mul_lt_mul_of_pos_right (by decide) (by unfold width;positivity)
    have cap := abs_le.mp (error h bounds hr)
    apply upper_bit (y:=bias % (2*high r) + s * (2*bil a (residue q r)))
      (h:=bias / (2*high r) + s * (2*bil a (above q r))) lo
    · rw [← step,eq]
      linear_combination -(Int.emod_add_mul_ediv bias (2*high r))
    · rw [← step]
      rcases sign with rfl|rfl <;> linarith only [d.2.1,cap]
    rw [← step]
    rcases sign with rfl|rfl <;> linarith only [d.2.2.1,cap,bd]
  have p := lift 1 (.inl rfl) (by rwa [one_mul])
  have n := lift (-1) (.inr rfl) (by rwa [neg_one_mul,← sub_eq_add_neg])
  rw [one_mul] at p
  rw [neg_one_mul,← sub_eq_add_neg] at n
  rw [stamps,Nat.testBit_and,Nat.testBit_and,p,n,d.1]
  rfl


lemma rule {q : ℕ} (bounds : Sound q) {a : GVec} {s r : ℕ}
    (h : safe q a s = true) (hr : r < 176) (hn : ¬ s.testBit (pos r) = true) :
    bil a (column q r) ≠ 0 := by
  obtain ⟨hc,eq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨sm,hp,hn'⟩ := of_decide_eq_true hc
  intro e
  have b := bit_pair bounds sm hp hn' hr e
  apply hn
  have hh := congrArg (fun z : ℕ => z.testBit (pos r)) (beq_iff_eq.mp eq)
  simpa only [Nat.testBit_or,b,Bool.true_or] using hh.symm

variable {q i j k t r x : ℕ}

lemma spec (hq : q ∈ swaps) : q ∈ fresh ∧ q ∈ I ∧ q ≠ 28 := by
  exact (by decide +kernel : ∀ q ∈ swaps, q ∈ fresh ∧ q ∈ I ∧ q ≠ 28) q hq

lemma rest (hi : i ∈ I) (a : i ≠ 28) (b : i ≠ q) : panel q i = R i := by
  simp only [panel,data,ite_eq_right a,ite_eq_right b,tab hi]

lemma old (hq : q ∈ swaps) (hi : i ∈ I) (li : label i < 28) : panel q i = R i := by
  have z : i ∉ fresh := mt (fresh_iff _).mpr (not_le.mpr li)
  exact rest hi (fun h => z (h.symm ▸ (by decide : 28 ∈ fresh)))
    (fun h => z (h.symm ▸ (spec hq).1))

lemma parts (hi : i ∈ I) (x : ℕ) : (code q i).testBit x = true ↔ x ∈ panel q i := by
  rw [code,panel,data]
  split
  · rw [mark,List.mem_toFinset]
  split
  · rw [mark,List.mem_toFinset]
  rw [tab hi,bit hi]

lemma insideD (hq : q ∈ swaps) (hi : i ∈ I) : panel q i ⊆ D := by
  rw [panel,data]
  split
  · decide
  split
  · exact (by decide +kernel : ∀ q ∈ swaps,(hub q).toFinset ⊆ D) q hq
  rw [tab hi]
  exact inside _

def link (q i j : ℕ) := ¬ Disjoint (panel q i) (panel q j)
def Tail (q i j k t : ℕ) := t = 176 ∨
  t ∈ fresh ∧ label k < label t ∧ link q i t ∧ link q j t ∧ link q k t

lemma hit_iff (hi : i ∈ I) (hj : j ∈ I) (h : link q i j) : code q i &&& code q j ≠ 0 := by
  obtain ⟨x,hx,hy⟩ := not_disjoint_iff.mp h
  have m : (code q i &&& code q j).testBit x = true := by
    rw [Nat.testBit_and,Bool.and_eq_true,parts hi,parts hj];exact ⟨hx,hy⟩
  intro e
  simp [e] at m

lemma cross_ok (hi : i ∈ I) (hj : j ∈ I) (ij : label i < label j) (h : link q i j) :
    crosses q i j = true := by simp [crosses,ij,hit_iff hi hj h]

lemma opt_ok (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I) (ij : label i < label j)
    (jk : label j < label k) (ft : Tail q i j k t) : t ∈ options q i j k := by
  rcases ft with rfl|⟨h,lt,a,b,c⟩
  · exact List.mem_cons_self
  have ht : t ∈ I := mem_range.mpr (fresh_range t h).2
  exact List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h,by
    rw [cross_ok hi ht (ij.trans (jk.trans lt)) a,cross_ok hj ht (jk.trans lt) b,
      cross_ok hk ht lt c];rfl⟩)

lemma nonsingular (passed : Passed q) (bnd : Sound q) {u v w : Bool}
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (a : link q i j) (b : link q i k) (c : link q j k)
    (ui : u = true → 28 ≤ i ∧ label i < 28)
    (vj : v = true → 28 ≤ j ∧ label j < 28)
    (wk : w = true → 28 ≤ k ∧ label k < 28)
    (fit : Tail q i j k t) (hr : r < 176)
    (out : r ∉ bundle i u ∪ bundle j v ∪ bundle k w ∪ stub t) :
    vol (joinedCol q i u) (joinedCol q j v) (joinedCol q k w) (lastCol q t) (column q r) ≠ 0 := by
  have h₀ := passed i hi
  unfold audit at h₀
  have h₁ := List.all_eq_true.mp h₀ j
    (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hj),cross_ok hi hj ij a⟩)
  have h₂ := List.all_eq_true.mp h₁ k
    (List.mem_filter.mpr ⟨List.mem_range.mpr (mem_range.mp hk),cross_ok hi hk (ij.trans jk) b⟩)
  simp only [cross_ok hj hk jk c,Bool.not_true,Bool.false_or,triple] at h₂
  have h₃ := List.all_eq_true.mp h₂ u (choice ui)
  have h₄ := List.all_eq_true.mp h₃ v (choice vj)
  have h₅ := List.all_eq_true.mp h₄ w (choice wk)
  apply rule bnd (List.all_eq_true.mp h₅ t (opt_ok hi hj hk ij jk fit)) hr
  simpa only [Nat.testBit_or,Bool.or_eq_true,token_ok,seal_ok,mem_union] using out

/- Independence after every swap follows from the old five relations.
Only scores at 28 and q can differ. The first two old relations have an
invertible restriction there, even if both new scores vanish. -/
noncomputable section
def measure (q : ℕ) (d : ℕ → ℝ) (i : ℕ) :=
  (∑ x ∈ D,d x) - 2*∑ x ∈ panel q i,d x

variable {d m : ℕ → ℝ} {e : ℕ}

lemma from_all (hq : q ∈ swaps) (h : ∀ i ∈ I, measure q d i = 0) :
    ∀ x ∈ D, d x = 0 := by
  have nr := (spec hq).2.2
  have qi := (spec hq).2.1
  have ny (i) (hi : i ∈ I) (a : i ≠ 28) (b : i ≠ q) : score d i = 0 := by
    simpa only [measure,rest hi a b,score] using h i hi
  have w (l : Fin 5) :
      (vec q l : ℝ)*score d q + vec 28 l * score d 28 = 0 := by
    have sub : ({q,28} : Finset ℕ) ⊆ I := by simp [insert_subset_iff,qi,show 28 ∈ I by decide]
    have ht : ∑ i ∈ ({q,28} : Finset ℕ), (vec i l : ℝ)*score d i = 0 := by
      rw [sum_subset sub (by
        intro i hi out
        simp only [mem_insert,mem_singleton,not_or] at out
        rw [ny i hi out.2 out.1,mul_zero])]
      exact annihilate d l
    simpa only [sum_insert (by simpa using nr : q ∉ ({28} : Finset ℕ)),sum_singleton] using ht
  have det : (vec q 0 : ℝ)*vec 28 1 - (vec q 1 : ℝ)*vec 28 0 ≠ 0 := by
    exact_mod_cast (by decide +kernel : ∀ j ∈ swaps, vec j 0*vec 28 1-vec j 1*vec 28 0 ≠ 0) q hq
  apply from_zero
  intro i hi
  by_cases iq : i = q
  · rw [iq]
    apply (mul_eq_zero.mp (show ((vec q 0 : ℝ)*vec 28 1 - (vec q 1 : ℝ)*vec 28 0) * score d q = 0 by
      linear_combination (vec 28 1 : ℝ) * w 0 - (vec 28 0 : ℝ) * w 1)).resolve_left det
  by_cases ii : i = 28
  · rw [ii]
    apply (mul_eq_zero.mp (show ((vec q 0 : ℝ)*vec 28 1 - (vec q 1 : ℝ)*vec 28 0) * score d 28 = 0 by
      linear_combination (vec q 0 : ℝ) * w 1 - (vec q 1 : ℝ) * w 0)).resolve_left det
  exact ny i hi ii iq

end

def atPoint (q x : ℕ) := (insert 28 (insert q (points x))).filter (fun i => x ∈ panel q i)
def solid (q : ℕ) := ∀ l : Fin 5, ∀ x : Fin 171,
  (∑ i ∈ I,column q i l) = 2 * ∑ i ∈ atPoint q x,column q i l

lemma point_law (hq : q ∈ swaps) (hx : x ∈ D) :
    I.filter (fun i => x ∈ panel q i) = atPoint q x := by
  rw [atPoint,← point_eq hx,traceCol]
  ext i
  simp only [mem_filter,mem_insert]
  constructor
  · rintro ⟨hi,h⟩
    refine ⟨?_,h⟩
    by_cases a : i = 28
    · exact .inl a
    by_cases b : i = q
    · exact .inr (.inl b)
    rw [rest hi a b] at h
    exact .inr (.inr ⟨hi,(mem.mp h).2⟩)
  rintro ⟨h,hi⟩
  refine ⟨?_,hi⟩
  rcases h with rfl|rfl|h
  · decide
  · exact (spec hq).2.1
  exact h.1

noncomputable section
lemma relation (hq : q ∈ swaps) (ok : solid q) (d : ℕ → ℝ) (l : Fin 5) :
    ∑ i ∈ I,(column q i l : ℝ) * measure q d i = 0 := by
  have expand (i) (hi : i ∈ I) :
      (column q i l : ℝ) * measure q d i =
        ∑ x ∈ D, ((column q i l : ℝ) - 2 * if x ∈ panel q i then (column q i l : ℝ) else 0) * d x := by
    rw [measure]
    simp only [sub_mul,mul_assoc,ite_mul,zero_mul,sum_sub_distrib,← mul_sum,mul_ite,mul_zero]
    rw [mul_sub,mul_left_comm _ 2,mul_sum (s:=panel q i),sum_ite_mem,inter_eq_right.mpr (insideD hq hi),mul_sum (s:=panel q i)]
  rw [sum_congr rfl expand,sum_comm]
  apply sum_eq_zero
  intro x hx
  rw [← sum_mul,sum_sub_distrib,← mul_sum,← sum_filter,point_law hq hx]
  have col : ∑ i ∈ I,(column q i l : ℝ) = 2 * ∑ i ∈ atPoint q x,(column q i l : ℝ) := by
    exact_mod_cast (show (∑ i ∈ I,column q i l) = 2 * ∑ i ∈ atPoint q x,column q i l
      from ok l ⟨x,mem_range.mp hx⟩)
  rw [col,sub_self,zero_mul]
end


/- The 166 retained rows are governed by the JD05 label geometry. Only
the ten exceptional vertices change the graph. Compress an active parent
and child into their child, then extend rows with fewer than three labels
using unchanged parents through a common point. -/
set_option maxRecDepth 8192 in
lemma lone : ∀ q ∈ swaps, ∀ i ∈ fresh, ∀ j ∈ fresh,
    code q i &&& code q j ≠ 0 → i = j := by decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 20000000 in
lemma depth : ∀ x : Fin 171, 3 ≤ (points x ∩ range 28).card := by decide +kernel

lemma oldLink (hq : q ∈ swaps) (hi : i ∈ I) (hj : j ∈ I)
    (a : label i < 28) (b : label j < 28) (l : link q i j) : touch i j := by
  rwa [link,old hq hi a,old hq hj b] at l

lemma cohost (hq : q ∈ swaps) (hi : i ∈ I) (hj : j ∈ I)
    (l : link q i j) (eq : label i = label j) (bi : 28 ≤ i) (bj : 28 ≤ j) : i = j := by
  by_cases h : label i < 28
  · exact sibling hi hj (oldLink hq hi hj h (eq ▸ h) l) eq bi bj
  have u := le_of_not_gt h
  exact lone q hq i ((fresh_iff i).mp u) j ((fresh_iff j).mp (eq ▸ u)) (hit_iff hi hj l)

structure Clique (q : ℕ) (A : Finset ℕ) : Prop where
  rows : A ⊆ I
  hits : ∀ i ∈ A, ∀ j ∈ A, link q i j
  sep : Set.InjOn label (A : Set ℕ)

variable {A W : Finset ℕ}
lemma compress (hq : q ∈ swaps) (sub : A ⊆ I) (pairs : ∀ i ∈ A, ∀ j ∈ A, link q i j) :
    Clique q (reps A) := by
  have h : reps A ⊆ A := filter_subset _ _
  refine ⟨h.trans sub,fun i hi j hj => pairs i (h hi) j (h hj),?_⟩
  intro i hi j hj eq
  obtain ⟨ai,bi⟩ := mem_filter.mp hi
  obtain ⟨aj,bj⟩ := mem_filter.mp hj
  by_cases li : 28 ≤ i
  · exact cohost hq (sub ai) (sub aj) (pairs i ai j aj) eq li
      (bj.resolve_right fun hn => hn ⟨i,ai,li,eq⟩)
  by_cases lj : 28 ≤ j
  · exact (bi.resolve_left li ⟨j,aj,lj,eq.symm⟩).elim
  rw [base_eq (by omega : i < 28),base_eq (by omega : j < 28)] at eq
  exact eq

lemma Clique.limit (h : Clique q A) (hq : q ∈ swaps) (bound : ∀ i ∈ A, label i < 28) :
    A.card ≤ 3 := by
  refine Extra.Family.bound ⟨h.rows,?_,h.sep⟩ bound
  exact fun i hi j hj => oldLink hq (h.rows hi) (h.rows hj) (bound i hi)
    (bound j hj) (h.hits i hi j hj)

lemma Clique.common {A : Finset ℕ} (h : Clique q A) (hq : q ∈ swaps) (hc : A.card < 3) :
    ∃ x ∈ D, ∀ i ∈ A, x ∈ panel q i := by
  have : A.card = 0 ∨ A.card = 1 ∨ A.card = 2 := by omega
  rcases this with z|o|t
  · rw [card_eq_zero.mp z]
    exact ⟨0,by decide,by simp⟩
  · obtain ⟨i,hi⟩ := card_eq_one.mp o
    obtain ⟨x,hx,_⟩ := not_disjoint_iff.mp (h.hits i (by simp [hi]) i (by simp [hi]))
    exact ⟨x,insideD hq (h.rows (by simp [hi])) hx,by simpa [hi]⟩
  obtain ⟨i,j,_,he⟩ := card_eq_two.mp t
  obtain ⟨x,hi,hj⟩ := not_disjoint_iff.mp (h.hits i (by simp [he]) j (by simp [he]))
  exact ⟨x,insideD hq (h.rows (by simp [he])) hi,by simp [he,hi,hj]⟩

lemma Clique.add_parent (h : Clique q A) (hq : q ∈ swaps) (hc : A.card < 3) :
    ∃ j ∉ A, Clique q (insert j A) := by
  obtain ⟨x,hx,ha⟩ := h.common hq hc
  obtain ⟨p,hp,out⟩ := not_subset.mp (show ¬ points x ∩ range 28 ⊆ A.image label by
    intro hs
    exact (not_le.mpr hc) ((depth ⟨x,mem_range.mp hx⟩).trans ((card_le_card hs).trans card_image_le)))
  obtain ⟨a,b⟩ := mem_inter.mp hp
  rw [← point_eq hx,traceCol] at a
  obtain ⟨u,v⟩ := mem_filter.mp a
  have pb := mem_range.mp b
  have pl := base_eq pb
  have xp : x ∈ panel q p := by rw [old hq u (pl.symm ▸ pb)];exact mem.mpr ⟨hx,v⟩
  have all (i) (hi : i ∈ insert p A) : x ∈ panel q i :=
    (mem_insert.mp hi).elim (fun eq => eq.symm ▸ xp) (ha i)
  have miss (i) (hi : i ∈ A) (eq : label i = p) := out (mem_image.mpr ⟨i,hi,eq⟩)
  refine ⟨p,fun hp => miss p hp pl,insert_subset u h.rows,
    fun i hi j hj => not_disjoint_iff.mpr ⟨x,all _ hi,all _ hj⟩,?_⟩
  intro i hi j hj eq
  rcases mem_insert.mp hi with rfl|hi1 <;> rcases mem_insert.mp hj with rfl|hj1
  · rfl
  · exact (miss _ hj1 (eq.symm.trans pl)).elim
  · exact (miss _ hi1 (eq.trans pl)).elim
  · exact h.sep hi1 hj1 eq

lemma Clique.fill {A : Finset ℕ} (h : Clique q A) (hq : q ∈ swaps) :
    ∃ W, A ⊆ W ∧ Clique q W ∧ 3 ≤ W.card := by
  generalize he : 3-A.card = n
  induction n using Nat.strong_induction_on generalizing A with
  | ind n ih =>
    rcases le_or_gt 3 A.card with hh|hh
    · exact ⟨A,Subset.rfl,h,hh⟩
    obtain ⟨j,hj,hf⟩ := h.add_parent hq hh
    obtain ⟨W,ha,hw,h3⟩ := ih (3-(insert j A).card)
      (by rw [card_insert_of_notMem hj];omega) hf rfl
    exact ⟨W,(subset_insert ..).trans ha,hw,h3⟩

lemma Clique.triangle {W : Finset ℕ} (h : Clique q W) (hc : W.card = 3) :
    ∃ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, label i < label j ∧ label j < label k ∧ W = {i,j,k} := by
  let B := W.image label
  have hb : B.card = 3 := (card_image_of_injOn h.sep).trans hc
  let f := B.orderEmbOfFin hb
  obtain ⟨i,hi,ei⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 0)
  obtain ⟨j,hj,ej⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 1)
  obtain ⟨k,hk,ek⟩ := mem_image.mp (B.orderEmbOfFin_mem hb 2)
  have ij : label i < label j := by rw [ei,ej];exact f.strictMono (by decide)
  have jk : label j < label k := by rw [ej,ek];exact f.strictMono (by decide)
  refine ⟨i,hi,j,hj,k,hk,ij,jk,Eq.symm (eq_of_subset_of_card_le ?_ ?_)⟩
  · simp [insert_subset_iff,hi,hj,hk]
  · have h1 : i ≠ j := fun h => ij.ne (congrArg _ h)
    have h2 : i ≠ k := fun h => (ij.trans jk).ne (congrArg _ h)
    have h3 : j ≠ k := fun h => jk.ne (congrArg _ h)
    rw [hc,(card_eq_three.mpr ⟨i,j,k,h1,h2,h3,rfl⟩)]

lemma Clique.pad {A : Finset ℕ} (ha : Clique q A) (hq : q ∈ swaps) :
    ∃ W, Clique q W ∧ ∃ i ∈ W, ∃ j ∈ W, ∃ k ∈ W, ∃ t,
       label i < label j ∧ label j < label k ∧ Tail q i j k t ∧ A ⊆ {i,j,k} ∪ stub t := by
  obtain ⟨W,hs,h,hc⟩ := ha.fill hq
  rcases hc.eq_or_lt with sz|sz
  · obtain ⟨i,hi,j,hj,k,hk,ij,jk,eq⟩ := h.triangle sz.symm
    refine ⟨W,h,i,hi,j,hj,k,hk,176,ij,jk,.inl rfl,?_⟩
    simpa [stub,← eq] using hs
  obtain ⟨t,ht,nt⟩ : ∃ t ∈ W, 28 ≤ label t := by
    by_contra! hp
    exact (Nat.not_lt.mpr (h.limit hq hp)) sz
  have ft := (fresh_iff t).mp nt
  have sub := erase_subset t W
  have fam : Clique q (W.erase t) :=
    ⟨sub.trans h.rows, fun i hi j hj => h.hits _ (sub hi) _ (sub hj),
      fun _ hi _ hj => h.sep (sub hi) (sub hj)⟩
  have old (i) (hi : i ∈ W.erase t) : label i < 28 := by
    by_contra! ge
    exact (mem_erase.mp hi).1 (lone q hq i ((fresh_iff i).mp ge) t ft
      (hit_iff (h.rows (sub hi)) (h.rows ht) (h.hits _ (sub hi) _ ht)))
  have cc := fam.limit hq old
  have ce := card_erase_add_one ht
  obtain ⟨i,hi,j,hj,k,hk,ij,jk,eq⟩ := fam.triangle (by omega)
  refine ⟨W,h,i,sub hi,j,sub hj,k,sub hk,t,ij,jk,
    .inr ⟨ft,(old k hk).trans_le nt,h.hits _ (sub hi) _ ht,h.hits _ (sub hj) _ ht,
          h.hits _ (sub hk) _ ht⟩,?_⟩
  have ne : t ≠ 176 := (fresh_range _ ft).2.ne
  rw [← eq,stub,ite_eq_right ne]
  intro r hr
  by_cases e : r = t
  · exact mem_union_right _ (mem_singleton.mpr e)
  · exact mem_union_left _ (mem_erase.mpr ⟨e,hs hr⟩)

/- Adapt the bundling identities of JD05.Bundles and JD05.Collision
(fyyyaug, after JR06 by alkaid910) to a moving pair of rows.
The mass and support inclusions are kept separate from the measurement
equations so we can use the JD05 lemmas for every configuration. -/
lemma Tail.sub {i j k t : ℕ} (h : Tail q i j k t) : stub t ⊆ I := by
  rcases h with rfl | ⟨ft,_⟩
  · simp [stub]
  · have x : t ∈ I := mem_range.mpr (fresh_range t ft).2
    simp [stub,(fresh_range t ft).2.ne,x]

lemma Tail.away {i j k t : ℕ} (h : Tail q i j k t)
    {r : ℕ} (le : label r ≤ label k) (u) : Disjoint (bundle r u) (stub t) := by
  rcases h with rfl | ⟨ft,lt,_⟩
  · simp [stub]
  · rw [stub,ite_eq_right (fresh_range t ft).2.ne]
    exact disjoint_singleton_right.mpr fun hc => (le.trans_lt lt).ne (bgroup hc).symm

lemma Tail.lone {i j k t : ℕ} (h : Tail q i j k t) (A : Finset ℕ)
    {r : ℕ} (hr : r ∈ stub t) : bundle r (paired A r) = stub t := by
  rcases h with rfl| ⟨ft,_⟩
  · simp [stub] at hr
  · rw [stub,ite_eq_right (fresh_range t ft).2.ne] at hr ⊢
    rw [mem_singleton.mp hr]
    have n : ¬label t < 28 := Nat.not_lt.mpr ((fresh_iff t).mpr ft)
    simp [bundle,paired,n]


noncomputable section
open scoped Classical
variable {e : ℕ} {m d : ℕ → ℝ}
def moving (q e : ℕ) (d : ℕ → ℝ) :=
  (I.erase e).filter (fun i => measure q d i ≠ 0)

structure Readings (q e : ℕ) (m d : ℕ → ℝ) : Prop where
  plan : q ∈ swaps
  erased : e ∈ I
  mass : Scene e m 0
  support : diff d ⊆ live m
  half : ∀ i ∈ moving q e d, Half m (panel q i)

lemma mv (h : i ∈ moving q e d) : i ∈ I ∧ i ≠ e ∧ measure q d i ≠ 0 := by
  obtain ⟨t,v⟩ := mem_filter.mp h
  exact ⟨(mem_erase.mp t).2,(mem_erase.mp t).1,v⟩

lemma contained : moving q e d ⊆ I := fun _ h => (mv h).1
lemma constant_on (h : Readings q e m d) (hr : r ∈ bundle i (paired (moving q e d) i)) :
    measure q d r = measure q d i := by
  unfold bundle at hr
  split at hr
  · next hp =>
    rcases mem_insert.mp hr with rfl|hh
    · rfl
    obtain ⟨hi,_,bi,hl⟩ := of_decide_eq_true hp
    rw [mem_singleton.mp hh]
    have un := old h.plan (mv hi).1 bi
    have vn := old h.plan (mv hl).1 (by rw [label_idem];exact bi)
    have ah := h.half i hi
    have bh := h.half _ hl
    rw [un] at ah
    rw [vn] at bh
    have sub := par (mv hi).1
    have eq : (∑ x ∈ R i,d x) = ∑ x ∈ R (label i),d x := by
      apply sum_subset sub
      intro x hx hn
      by_contra fail
      have hs := h.support (mem_filter.mpr ⟨inside _ hx,fail⟩)
      exact hn (((bind h.mass ah bh hs).2 sub).resolve_left (not_not.mpr hx))
    rw [measure,measure,vn,un,eq]
  · rw [mem_singleton.mp hr]

lemma bundle_sum (h : Readings q e m d) (i l) :
    ∑ r ∈ bundle i (paired (moving q e d) i), ((column q r l : ℝ)*measure q d r) =
    (joinedCol q i (paired (moving q e d) i) l : ℝ)*measure q d i := by
  let u := paired (moving q e d) i
  have weights : (∑ r ∈ bundle i u, (column q r l : ℝ)) = (joinedCol q i u l : ℝ) := by
    by_cases hb : u = true
    · have w := of_decide_eq_true hb
      have ne : i ≠ label i := by omega
      simp [bundle,joinedCol,hb,ne]
    simp [bundle,joinedCol,hb]
  rw [← weights,sum_mul]
  exact sum_congr rfl fun r hr => by rw [constant_on h hr]

def extraMass (q t : ℕ) (d : ℕ → ℝ) := if t = 176 then (0:ℝ) else measure q d t
lemma tip_sum (q) (d : ℕ → ℝ) (t : ℕ) (l : Fin 5) :
    ∑ r ∈ stub t, ((column q r l : ℝ)*measure q d r) = (lastCol q t l : ℝ) * extraMass q t d := by
  by_cases n : t = 176 <;> simp [stub,lastCol,extraMass,n]

lemma tip {q : ℕ} {d : ℕ → ℝ} (h : r ∈ stub t) : measure q d r = extraMass q t d := by
  by_cases n : t = 176
  · simp [stub,n] at h
  · simp only [stub,ite_eq_right n,mem_singleton] at h
    rw [h,extraMass,ite_eq_right n]

set_option maxHeartbeats 2500000 in
set_option maxRecDepth 8192 in
theorem overlap (passed : Passed q) (bound : Sound q) (ok : solid q) (h : Readings q e m d)
    (pairs : ∀ i ∈ moving q e d, ∀ j ∈ moving q e d, link q i j) : ∀ x ∈ D,d x = 0 := by
  have he := h.erased
  obtain ⟨W,fam,i,hi,j,hj,k,hk,t,ij,jk,ft,subW⟩ :=
    (compress h.plan contained pairs).pad h.plan
  let b := paired (moving q e d)
  let X := bundle i (b i)
  let Y := bundle j (b j)
  let Z := bundle k (b k)
  let U := X ∪ Y ∪ Z ∪ stub t
  have sub : U ⊆ I := union_subset (union_subset (union_subset (bsub (fam.rows hi) _)
    (bsub (fam.rows hj) _)) (bsub (fam.rows hk) _)) ft.sub
  have cov : moving q e d ⊆ U := by
    intro r hr
    obtain ⟨v,hv,ha⟩ := Extra.cover hr
    rcases mem_union.mp (subW hv) with hv'|hv'
    · simp only [mem_insert,mem_singleton] at hv'
      apply mem_union_left
      rcases hv' with rfl|rfl|rfl
      · exact mem_union_left _ (mem_union_left _ ha)
      · exact mem_union_left _ (mem_union_right _ ha)
      · exact mem_union_right _ ha
    · rw [ft.lone _ hv'] at ha
      exact mem_union_right _ ha
  have size : U.card ≤ 7 := by
    have ss : (stub t).card ≤ 1 := by unfold stub;split <;> simp
    exact (card_union_le _ _).trans (add_le_add ((card_union_le _ _).trans (add_le_add
      ((card_union_le _ _).trans (add_le_add (bsize ..) (bsize ..))) (bsize ..))) ss)
  obtain ⟨r,hr,out,only⟩ := outside size he
  have off (a) (ha : a ∈ I) (hu : a ∉ U) (hne : a ≠ r) : measure q d a = 0 :=
    by_contra fun hz => hu (cov (mem_filter.mpr ⟨mem_erase.mpr ⟨only a ha hu hne,ha⟩,hz⟩))
  have hb (a) (ht : b a = true) : 28 ≤ a ∧ label a < 28 :=
    ⟨(of_decide_eq_true ht).2.1,(of_decide_eq_true ht).2.2.1⟩
  have rk := nonsingular passed bound (fam.rows hi) (fam.rows hj) (fam.rows hk) ij jk
    (fam.hits _ hi _ hj) (fam.hits _ hi _ hk) (fam.hits _ hj _ hk) (hb i) (hb j) (hb k) ft (mem_range.mp hr) out
  have zero : equation (joinedCol q i (b i)) (joinedCol q j (b j)) (joinedCol q k (b k)) (lastCol q t) (column q r)
      (measure q d i) (measure q d j) (measure q d k) (extraMass q t d) (measure q d r) := by
    intro l
    have ht : ∑ a ∈ insert r U, (column q a l : ℝ)*measure q d a = 0 := by
      rw [sum_subset (insert_subset hr sub) (by
        intro a ha hn
        rw [off a ha (fun hu => hn (mem_insert_of_mem hu)) (fun e => hn (mem_insert.mpr (.inl e))),
          mul_zero])]
      exact relation h.plan ok d l
    have xy : Disjoint X Y := bdisj ij _ _
    have yz : Disjoint (X ∪ Y) Z := disjoint_union_left.mpr
      ⟨bdisj (ij.trans jk) _ _,bdisj jk _ _⟩
    have zz : Disjoint (X ∪ Y ∪ Z) (stub t) := disjoint_union_left.mpr
      ⟨disjoint_union_left.mpr ⟨ft.away (ij.trans jk).le _,ft.away jk.le _⟩,ft.away le_rfl _⟩
    rw [sum_insert out,sum_union zz,tip_sum,sum_union yz,sum_union xy] at ht
    unfold X Y Z b at ht
    rw [bundle_sum h,bundle_sum h,bundle_sum h] at ht
    rw [add_comm]
    exact ht
  obtain ⟨a1,a2,a3,a4,a5⟩ := independent rk zero
  apply from_all h.plan
  intro a ha
  by_cases hq : a ∈ U
  · rcases mem_union.mp hq with hs|hs
    · rcases mem_union.mp hs with hu|hu
      · rcases mem_union.mp hu with hf|hf
        · exact (constant_on h hf).trans a1
        · exact (constant_on h hf).trans a2
      · exact (constant_on h hu).trans a3
    · exact (tip hs).trans a4
  rcases eq_or_ne a r with rfl|ne
  · exact a5
  exact off a ha hq ne

end

end RepairFamily
