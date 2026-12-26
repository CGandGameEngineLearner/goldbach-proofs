import Mathlib

/-!
# Transport of distinct subset sums to positive integers

A rational linear functional separates any finite set of distinct vectors.
Choosing its overall sign retains at least half the nonzero images, after
which one common denominator gives a model in the positive integers.
-/

namespace RankDescentLift

open Finset

/-- A finite set is dissociated if its subset sums are all distinct. -/
def Independent {G : Type*} [AddCommMonoid G] (S : Finset G) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, A.sum id = B.sum id → A = B

variable {V : Type*} [AddCommGroup V] [Module ℚ V]

/-- Separate all pairs in a finite set, then choose the more frequent strict sign. -/
private lemma orient (S : Finset V) :
    ∃ f : V →ₗ[ℚ] ℚ, Set.InjOn f ↑S ∧
      S.card ≤ 2 * (S.filter fun x => 0 < f x).card + 1 := by
  classical
  let I := {p : S × S // p.1 ≠ p.2}
  obtain ⟨f, hf⟩ := Module.exists_dual_forall_apply_ne_zero (K := ℚ)
    (fun p : I => (p.1.1 : V) - p.1.2) (fun p => sub_ne_zero.mpr fun h => p.2 (Subtype.ext h))
  have hi : Set.InjOn f ↑S := by
    intro x hx y hy h
    by_contra hne
    apply hf ⟨(⟨x, hx⟩, ⟨y, hy⟩), fun e => hne (congrArg Subtype.val e)⟩
    exact (map_sub f x y).trans (sub_eq_zero.mpr h)
  let P := S.filter fun x => 0 < f x
  let N := S.filter fun x => 0 < (-f) x
  let Z := S.filter fun x => f x = 0
  have hz : Z.card ≤ 1 := by
    refine card_le_one.mpr fun x hx y hy => ?_
    obtain ⟨hx, hx'⟩ := mem_filter.mp hx
    obtain ⟨hy, hy'⟩ := mem_filter.mp hy
    exact hi hx hy (hx'.trans hy'.symm)
  have hs : S ⊆ N ∪ P ∪ Z := by
    intro x hx
    simpa only [P, N, Z, mem_union, mem_filter, hx, true_and, LinearMap.neg_apply,
      neg_pos, ← ne_iff_lt_or_gt] using ne_or_eq (f x) 0
  have hc : S.card ≤ N.card + P.card + 1 :=
    (card_le_card hs).trans <| (card_union_le _ _).trans (Nat.add_le_add (card_union_le _ _) hz)
  rcases le_total N.card P.card with h | h
  · exact ⟨f, hi, show S.card ≤ 2 * P.card + 1 by omega⟩
  · refine ⟨-f, ?_, show S.card ≤ 2 * N.card + 1 by omega⟩
    exact fun _ hx _ hy he => hi hx hy (neg_injective he)

/-- One positive multiplier suffices to make all the selected values integral. -/
private lemma clear_denominators {α : Type*} (S : Finset α) (f : α → ℚ) :
    ∃ m : ℚ, 0 < m ∧ ∃ g : α → ℤ, ∀ x ∈ S, (g x : ℚ) = m * f x := by
  let d := ∏ x ∈ S, (f x).den
  have hd : 0 < d := prod_pos fun x _ => (f x).den_pos
  refine ⟨d, Nat.cast_pos.mpr hd, ?_⟩
  have h : ∀ x ∈ S, ∃ z : ℤ, (z : ℚ) = d * f x := by
    intro x hx
    obtain ⟨a, ha⟩ := dvd_prod_of_mem (fun y => (f y).den) hx
    refine ⟨(f x).num * a, ?_⟩
    rw [show d = (f x).den * a from ha, Nat.cast_mul, Int.cast_mul, Int.cast_natCast,
      mul_right_comm, Rat.den_mul_eq_num]
  choose! g hg using h
  exact ⟨g, hg⟩

/-- Positive integer model for a finite subset of any rational vector space.
Every dissociated subset of the model lifts with its cardinality unchanged. -/
theorem to_positive (S : Finset V) :
    ∃ P : Finset ℤ, (∀ p ∈ P, 0 < p) ∧ S.card ≤ 2 * P.card + 1 ∧
      ∀ D ⊆ P, Independent D → ∃ T ⊆ S, T.card = D.card ∧ Independent T := by
  obtain ⟨f, hf, hc⟩ := orient S
  let U := S.filter fun x => 0 < f x
  obtain ⟨m, hm, g, hg⟩ := clear_denominators U f
  have hi : Set.InjOn g ↑U := by
    intro x hx y hy h
    apply hf (mem_filter.mp hx).1 (mem_filter.mp hy).1
    apply mul_left_cancel₀ hm.ne'
    rw [← hg x hx, ← hg y hy, h]
  have hsum (A : Finset V) (hA : A ⊆ U) :
      (((A.image g).sum id : ℤ) : ℚ) = m * f (A.sum id) := by
    rw [sum_image (hi.mono (coe_subset.mpr hA)), Int.cast_sum, map_sum, mul_sum]
    exact sum_congr rfl fun x hx => hg x (hA hx)
  refine ⟨U.image g, ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hp
    apply (Int.cast_pos (R := ℚ)).mp
    rw [hg x hx]
    exact mul_pos hm (mem_filter.mp hx).2
  · rw [card_image_of_injOn hi]
    exact hc
  · intro D hD hI
    obtain ⟨T, hT, rfl⟩ := subset_image_iff.mp hD
    refine ⟨T, hT.trans (filter_subset _ _),
      (card_image_of_injOn (hi.mono (coe_subset.mpr hT))).symm, ?_⟩
    intro A hA B hB h
    apply (image_eq_image_iff_of_injOn hi (hA.trans hT) (hB.trans hT)).mp
    apply hI _ (image_mono g hA) _ (image_mono g hB)
    apply (Int.cast_inj (α := ℚ)).mp
    rw [hsum _ (hA.trans hT), hsum _ (hB.trans hT), h]

end RankDescentLift
