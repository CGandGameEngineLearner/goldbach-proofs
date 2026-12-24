import Mathlib
import Conjectures.TriangleLogSaving.Ks03.Certificate


namespace InteriorRank
open Finset Extra
open JRSeven (D)
open OnePoint (bounded mv add_moving moving flag flag_ok tip val unique fiber)
lemma rule {q : Fin 12} {a : GVec} {s r : ℕ}
    (h : safe q a s = true) (hr : r < 175) (hn : ¬ s.testBit (pos r) = true) :
    bil a (column5 q r) ≠ 0 := by
  obtain ⟨hc,eq⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨sm,hp,hn'⟩ := of_decide_eq_true hc
  intro e
  have b := bit_pair sm hp hn' hr e
  apply hn
  have hh := congrArg (fun z : ℕ => z.testBit (pos r)) (beq_iff_eq.mp eq)
  simpa only [Nat.testBit_or,b,Bool.true_or] using hh.symm

def gain (q : Fin 12) (i : ℕ) := if i = 175 then 0 else coeff q i


def evalAt (q : Fin 12) (x : ℕ) : ℤ :=
  if x = probe q then factor q else 0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 48000000 in
lemma local_eq : ∀ q : Fin 12, ∀ x ∈ D,
    (∑ i ∈ I, gain q i) - 2*(∑ i ∈ points x, gain q i) = evalAt q x := by decide +kernel

lemma expand (q : Fin 12) (d : ℕ → ℝ) :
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

def carry (q : Fin 12) (d : ℕ → ℝ) := q = 0 ∨ d (probe q) = 0

lemma newRelation {q : Fin 12} {d : ℕ → ℝ} (h : carry q d) :
    ∑ i ∈ I, (gain q i : ℝ) * score d i = 0 := by
  rw [expand]
  refine sum_eq_zero fun x _ => ?_
  rcases h with rfl|h
  · simp [evalAt,factor]
  by_cases e : x = probe q <;> simp [evalAt,e,h]

set_option maxRecDepth 8192 in
lemma row_relation {q : Fin 12} {d : ℕ → ℝ} (h : carry q d) (p : Fin 5) :
    ∑ i ∈ I, (column5 q i p : ℝ) * val d i = 0 := by
  by_cases f : p = 4
  · subst p
    refine Eq.trans (sum_congr rfl fun i _ => ?_) (newRelation h)
    by_cases e : i = 175 <;> simp [gain,OnePoint.val,e,column5]
  have z : vec 175 p = 0 := by fin_cases p <;> first | contradiction | decide +kernel
  have t (i) : column5 q i p = vec i p := by
    fin_cases p <;> simp [column5] at *
  refine Eq.trans (sum_congr rfl fun i _ => ?_) (annihilate d p)
  by_cases e : i = 175 <;> simp [OnePoint.val,t,e,z]

structure Tied (e : ℕ) (d : ℕ → ℝ) : Prop where
  valid : e < 175
  same : ∀ i, flag e d i = true → val d (label i) = val d i
  pin : ∀ i, flag e d i = true → ∀ x ∈ R (label i), x ∉ R i → d x = 0

variable {e : ℕ} {d : ℕ → ℝ}

lemma nonsingular (passed : Passed) (h : Tied e d)
    {i j k t r : ℕ} {u v w : Bool}
    (marked : (u || v || w) = true)
    (ei : u = flag e d i) (ej : v = flag e d j) (ek : w = flag e d k)
    (hi : i ∈ I) (hj : j ∈ I) (hk : k ∈ I)
    (ij : label i < label j) (jk : label j < label k)
    (a : touch i j) (b : touch i k) (c : touch j k)
    (ui : u = true → 28 ≤ i ∧ label i < 28)
    (vj : v = true → 28 ≤ j ∧ label j < 28)
    (wk : w = true → 28 ≤ k ∧ label k < 28)
    (fit : fitsTail i j k t) (hr : r < 175)
    (out : r ∉ bundle i u ∪ bundle j v ∪ bundle k w ∪ stub t) :
    ∃ q : Fin 12, carry q d ∧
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
  have ok := List.all_eq_true.mp h₅ t (in_fourths hi hj hk ij jk fit)
  have witness : ∃ q, carry q d ∧ checkRow i j k t u v w q = true := by
    unfold test at ok
    rw [marked,Bool.not_true,Bool.false_or] at ok
    rcases Bool.or_eq_true_iff.mp ok with a|b
    · exact ⟨0,.inl rfl,(Bool.and_eq_true_iff.mp a).2⟩
    obtain ⟨q,_,eq⟩ := List.any_eq_true.mp b
    obtain ⟨fr,okq⟩ := Bool.and_eq_true_iff.mp eq
    refine ⟨q,.inr ?_,okq⟩
    have use (a) (ha : a ∈ I) (hfr : forces a (flag e d a) q = true) :
        d (probe q) = 0 := by
      obtain ⟨s,t⟩ := Bool.and_eq_true_iff.mp hfr
      obtain ⟨a1,a2⟩ := Bool.and_eq_true_iff.mp s
      refine h.pin a a1 _ ((bit (parent_in a) _).mp a2) ?_
      intro hx
      simp only [(bit ha _).mpr hx,Bool.not_true] at t
      contradiction
    rw [ei,ej,ek] at fr
    rcases Bool.or_eq_true_iff.mp fr with a'|c'
    · exact (Bool.or_eq_true_iff.mp a').elim (use i hi) (use j hj)
    exact use k hk c'
  obtain ⟨q,car,ch⟩ := witness
  refine ⟨q,car,rule ch hr ?_⟩
  have ne : pos 175 ≠ pos r := by unfold pos; omega
  simpa only [Nat.testBit_or,Bool.or_eq_true,token_ok,seal_ok,Nat.testBit_two_pow,
    decide_eq_true_eq,ne,or_false,mem_union] using out


lemma fiber_eq (h : Tied e d) {a i : ℕ} (ha : a ∈ fiber e d i) :
    val d a = val d i := by
  unfold fiber bundle at ha
  split at ha
  · next u =>
    rcases mem_insert.mp ha with rfl|ha
    · rfl
    rw [mem_singleton.mp ha]
    exact h.same _ u
  rw [mem_singleton.mp ha]

lemma fiber_sum (h : Tied e d) (q : Fin 12) (i : ℕ) (p : Fin 5) :
    ∑ a ∈ fiber e d i, (column5 q a p : ℝ) * val d a =
      (joined5 q i (flag e d i) p : ℝ) * val d i := by
  by_cases u : flag e d i = true
  · have b := flag_ok e d i u
    have ne : i ≠ label i := b.2.trans_le b.1 |>.ne'
    simp [fiber, bundle,u,joined5,ne,h.same _ u,add_mul]
  simp [fiber, bundle,u,joined5]

lemma tip_sum (d : ℕ → ℝ) (q : Fin 12) (t : ℕ) (p : Fin 5) :
    ∑ a ∈ stub t, (column5 q a p : ℝ) * val d a =
      (last5 q t p : ℝ) * tip t d := by
  by_cases ht : t = 176 <;> simp [tip,stub,last5,ht]


lemma spare (h : Tied e d) {U : Finset ℕ} (sz : U.card ≤ 7) :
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
lemma clique (passed : Passed) (h : Tied e d) (hasPair : ∃ i, flag e d i = true)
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
  have usePair : (flag e d i || flag e d j || flag e d k) = true := by
    obtain ⟨a,ha⟩ := hasPair
    obtain ⟨ha',lo,up,_⟩ := of_decide_eq_true ha
    have rep : a ∈ reps (moving e d) := mem_filter.mpr ⟨ha',.inl lo⟩
    rcases mem_union.mp (pad rep) with hh|hh
    · simp only [mem_insert,mem_singleton] at hh
      rcases hh with rfl|rfl|rfl <;> simp [ha]
    rcases ft with he|⟨ht,_⟩
    · simp [stub,he] at hh
    rw [stub,ite_eq_right (fresh_range t ht).2.ne] at hh
    rw [mem_singleton.mp hh] at up
    exact (Nat.not_lt.mpr ((fresh_iff _).mpr ht) up).elim
  obtain ⟨q,car,rk⟩ := nonsingular passed h usePair rfl rfl rfl (fam.rows hi) (fam.rows hj) (fam.rows hk) ij jk
    (fam.hits _ hi _ hj) (fam.hits _ hi _ hk) (fam.hits _ hj _ hk)
    (flag_ok e d i) (flag_ok e d j) (flag_ok e d k) ft hr out
  have lin : equation (joined5 q i (f i)) (joined5 q j (f j)) (joined5 q k (f k))
      (last5 q t) (column5 q r) (val d i) (val d j) (val d k) (tip t d) (val d r) := by
    intro p
    have eq : ∑ a ∈ insert r U, (column5 q a p : ℝ) * val d a = 0 :=
      (sum_subset (insert_subset ri sub)
        (fun a ha hn => by rw [off a ha hn,mul_zero])).trans (row_relation car p)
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



end
end InteriorRank
