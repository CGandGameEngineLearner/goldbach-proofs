import Mathlib

/- Multiset peeling and separation by two colors after Du, Shen and Wang,
   from the previous DswBreachCut worktree. -/
/- Short divisor peeling in the proof of Theorem 6.2 of Du, Shen and Wang.
   The powerset is a multiset so equal degrees keep their multiplicities. -/
namespace DswBreach

open Multiset
noncomputable section

def short (T : ℝ) (c : Multiset ℕ) : ℝ :=
  -(c.powerset.map fun s => if (s.sum : ℝ) ≤ T then (-2 : ℝ) ^ s.card else 0).sum

def residual (T : ℝ) (c : Multiset ℕ) : ℝ :=
  (-1 : ℝ) ^ c.card - short T c

theorem powerset_eval (c : Multiset ℕ) :
    (c.powerset.map fun s => (-2 : ℝ) ^ s.card).sum = (-1 : ℝ) ^ c.card := by
  induction c using Multiset.induction_on with
  | empty => simp
  | @cons a c ih =>
    rw [powerset_cons, map_add, sum_add, map_map, card_cons, pow_succ, ih]
    simp only [Function.comp_def, card_cons, pow_succ]
    rw [sum_map_mul_right, ih]
    ring

theorem short_of_large {T : ℝ} {p : ℕ} {c : Multiset ℕ}
    (hp : T < p) (hc : (c.sum : ℝ) ≤ T) :
    short T (p ::ₘ c) = (-1 : ℝ) ^ (p ::ₘ c).card := by
  unfold short
  rw [powerset_cons, map_add, sum_add, map_map]
  have h₁ : (c.powerset.map fun s => if (s.sum : ℝ) ≤ T then (-2 : ℝ) ^ s.card else 0) =
      c.powerset.map (fun s => (-2 : ℝ) ^ s.card) := by
    apply Multiset.map_congr rfl
    intro s hs
    obtain ⟨u, e⟩ := Multiset.le_iff_exists_add.mp (mem_powerset.mp hs)
    rw [e, sum_add, Nat.cast_add] at hc
    exact ite_eq_left (le_trans (le_add_of_nonneg_right (Nat.cast_nonneg _)) hc)
  have h₂ (s : Multiset ℕ) : ¬ (↑(p ::ₘ s).sum : ℝ) ≤ T := by
    rw [sum_cons, Nat.cast_add]
    exact not_le.mpr (lt_of_lt_of_le hp (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [h₁, powerset_eval, card_cons, pow_succ]
  simp only [Function.comp_def, h₂, ite_false]
  simp

theorem residual_no_large {T : ℝ} {c : Multiset ℕ} (ht : 3 * T < c.sum)
    (hr : residual T c ≠ 0) : ∀ p ∈ c, (p : ℝ) < c.sum - T := by
  intro p hp
  obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hp
  rw [sum_cons, Nat.cast_add] at ht ⊢
  by_contra! he
  apply hr
  have hs : (s.sum : ℝ) ≤ T := by linarith
  rw [residual, short_of_large (by linarith : T < (p : ℝ)) hs, sub_self]

theorem cross_threshold {T : ℝ} (hT : 0 ≤ T) (c : Multiset ℕ)
    (h : T < c.sum) (hb : ∀ p ∈ c, (p : ℝ) ≤ T) :
    ∃ z a : Multiset ℕ, c = z + a ∧ T < z.sum ∧ (z.sum : ℝ) ≤ 2 * T := by
  induction c using Multiset.induction_on with
  | empty => simp at h; linarith
  | @cons p s ih =>
    by_cases he : T < s.sum
    · obtain ⟨z, a, hz, h₁, h₂⟩ := ih he (fun x hx => hb x (mem_cons_of_mem hx))
      exact ⟨z, p ::ₘ a, by rw [hz, add_cons], h₁, h₂⟩
    · refine ⟨p ::ₘ s, 0, (add_zero _).symm, h, ?_⟩
      rw [sum_cons, Nat.cast_add]
      linarith [hb p (mem_cons_self _ _)]

theorem split_residual {T : ℝ} {c : Multiset ℕ} (hT : 0 ≤ T) (ht : 3 * T < c.sum)
    (hr : residual T c ≠ 0) :
    ∃ z a : Multiset ℕ, c = z + a ∧ T < z.sum ∧ z.sum ≤ a.sum := by
  have hs : ∃ x y : Multiset ℕ, c = x + y ∧ T < x.sum ∧ T < y.sum := by
    by_cases h : ∀ p ∈ c, (p : ℝ) ≤ T
    · obtain ⟨z, a, he, hz, hz'⟩ := cross_threshold hT c (by linarith) h
      rw [he, sum_add, Nat.cast_add] at ht
      exact ⟨z, a, he, hz, by linarith⟩
    · push Not at h
      obtain ⟨p, hp, hl⟩ := h
      have hb := residual_no_large ht hr p hp
      obtain ⟨s, rfl⟩ := Multiset.exists_cons_of_mem hp
      rw [sum_cons, Nat.cast_add] at hb
      exact ⟨{p}, s, by simp, by simpa using hl, by linarith⟩
  obtain ⟨x, y, e, hx, hy⟩ := hs
  rcases le_total x.sum y.sum with h|h
  · exact ⟨x, y, e, hx, h⟩
  · exact ⟨y, x, e.trans (add_comm _ _), hy, h⟩

end
end DswBreach

namespace DswBreach
open Finset
open scoped Classical
noncomputable section

variable {α ι β : Type} [DecidableEq α]

theorem color_card {U A B : Finset α} (ha : A ⊆ U) (hb : B ⊆ U)
    (hd : Disjoint A B) :
    (U.powerset.filter fun S => A ⊆ S ∧ Disjoint B S).card * 2^(A.card+B.card) =
    U.powerset.card := by
  let E := U \ (A ∪ B)
  have he : E.powerset.card = (U.powerset.filter fun S => A ⊆ S ∧ Disjoint B S).card := by
    apply card_bij (fun R _ => A ∪ R)
    · intro R hr
      have hh := mem_powerset.mp hr
      refine mem_filter.mpr ⟨mem_powerset.mpr (union_subset ha (hh.trans sdiff_subset)),
        subset_union_left,disjoint_left.mpr ?_⟩
      intro x hxb hxr
      rcases mem_union.mp hxr with h|h
      · exact disjoint_left.mp hd h hxb
      · exact (mem_sdiff.mp (hh h)).2 (mem_union_right _ hxb)
    · intro R hr S hs h
      have hr' := mem_powerset.mp hr
      have hs' := mem_powerset.mp hs
      ext x
      by_cases hx : x ∈ A
      · exact iff_of_false (fun ht => (mem_sdiff.mp (hr' ht)).2 (mem_union_left _ hx))
          (fun ht => (mem_sdiff.mp (hs' ht)).2 (mem_union_left _ hx))
      · simpa [hx] using (show x ∈ A ∪ R ↔ x ∈ A ∪ S by rw [h])
    · intro S hs
      obtain ⟨hu,ha',hb'⟩ := mem_filter.mp hs
      refine ⟨S \ A,mem_powerset.mpr ?_,?_⟩
      · intro x hx
        obtain ⟨h₁,h₂⟩ := mem_sdiff.mp hx
        exact mem_sdiff.mpr ⟨mem_powerset.mp hu h₁,fun hx' =>
          (mem_union.mp hx').elim h₂ (fun ht => disjoint_left.mp hb' ht h₁)⟩
      · ext x
        simp only [mem_union,mem_sdiff]
        exact ⟨fun hh => hh.elim (fun h => ha' h) And.left,fun h =>
          (em (x ∈ A)).elim Or.inl (fun hn => Or.inr ⟨h,hn⟩)⟩
  rw [← he,card_powerset,card_powerset,← pow_add,← card_union_of_disjoint hd]
  rw [show E.card + (A ∪ B).card = U.card from card_sdiff_add_card_eq_card (union_subset ha hb)]

theorem color_sum {U A B : Finset α} (ha : A ⊆ U) (hb : B ⊆ U) (x : ℂ) :
    (∑ S ∈ U.powerset, (if Disjoint B S then (2:ℂ) ^ B.card else 0) *
        ((if A ⊆ S then (2:ℂ)^A.card else 0)*x)) =
    (U.powerset.card : ℂ) * (if Disjoint A B then x else 0) := by
  have hs (S : Finset α) :
      (if Disjoint B S then (2:ℂ)^B.card else 0) * ((if A ⊆ S then (2:ℂ)^A.card else 0)*x) =
        if A ⊆ S ∧ Disjoint B S then (2:ℂ)^(A.card+B.card)*x else 0 := by
    by_cases h₁ : Disjoint B S <;> by_cases h₂ : A ⊆ S <;> simp [h₁,h₂,pow_add]
    ring
  simp_rw [hs,← sum_filter]
  rw [sum_const,nsmul_eq_mul,← mul_assoc]
  split
  next hd =>
    have hc := color_card ha hb hd
    have hcc := congrArg (fun n : ℕ => (n : ℂ)) hc
    push_cast at hcc
    rw [hcc]
  next hd =>
    have he : (U.powerset.filter fun S => A ⊆ S ∧ Disjoint B S) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro S hs
      obtain ⟨_,hs₁,hs₂⟩ := mem_filter.mp hs
      exact hd (Disjoint.mono_left hs₁ hs₂.symm)
    simp [he]

theorem separate (I : Finset ι) (J : Finset β) (A : β → Finset α) (B : ι → Finset α)
    {a b : ℕ} (ha : ∀ j ∈ J, (A j).card = a) (hb : ∀ i ∈ I, (B i).card = b)
    (f : ι → β → ℂ) {Y : ℝ}
    (hy : ∀ S : Finset α, ‖∑ i ∈ I, ∑ j ∈ J,
      if A j ⊆ S ∧ Disjoint (B i) S then f i j else 0‖ ≤ Y) :
    ‖∑ i ∈ I, ∑ j ∈ J, if Disjoint (A j) (B i) then f i j else 0‖ ≤ (2:ℝ)^(a+b)*Y := by
  let U := I.biUnion B ∪ J.biUnion A
  let F (S : Finset α) (i : ι) (j : β) : ℂ :=
    if A j ⊆ S ∧ Disjoint (B i) S then f i j else 0
  let X (i : ι) (j : β) := if Disjoint (A j) (B i) then f i j else 0
  have hpt (i : ι) (hi : i ∈ I) (j : β) (hj : j ∈ J) :
      (U.powerset.card : ℂ) * X i j = ∑ S ∈ U.powerset, (2:ℂ)^(a+b) * F S i j := by
    have hA : A j ⊆ U := fun _ h => mem_union_right _ (mem_biUnion.mpr ⟨_,hj,h⟩)
    have hB : B i ⊆ U := fun _ h => mem_union_left _ (mem_biUnion.mpr ⟨_,hi,h⟩)
    unfold X
    rw [← color_sum hA hB (f i j)]
    refine sum_congr rfl fun S _ => ?_
    rw [ha j hj,hb i hi]
    by_cases hd : Disjoint (B i) S <;> by_cases hs : A j ⊆ S <;> simp [F,hd,hs,pow_add]
    ring
  have hsum :
      (U.powerset.card : ℂ) * (∑ i ∈ I, ∑ j ∈ J, X i j) =
        ∑ S ∈ U.powerset, (2:ℂ)^(a+b) * ∑ i ∈ I, ∑ j ∈ J, F S i j := by
    simp only [mul_sum]
    rw [sum_comm (s := U.powerset)]
    refine sum_congr rfl fun i hi => ?_
    rw [sum_comm (s := U.powerset)]
    exact sum_congr rfl (hpt i hi)
  have hpos : 0 < (U.powerset.card : ℝ) := by rw [card_powerset]; positivity
  apply le_of_mul_le_mul_left _ hpos
  change _ * ‖∑ i ∈ I, ∑ j ∈ J, X i j‖ ≤ _
  rw [← Complex.norm_natCast U.powerset.card,← norm_mul,hsum,Complex.norm_natCast]
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun S _ => ?_
  rw [norm_mul,norm_pow,Complex.norm_ofNat]
  exact mul_le_mul_of_nonneg_left (hy S) (by positivity)

end
end DswBreach
