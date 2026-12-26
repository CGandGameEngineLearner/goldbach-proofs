import Mathlib
import Conjectures.Erdos.DissociatedRankDescent.Independent

namespace RankDescent
open Finset RankDescentLift

/-- Scaling by a nonzero integer preserves distinct subset sums. -/
private lemma mul_independent {P : Finset ℤ} (h : Independent P) {c : ℤ} (hc : c ≠ 0) :
    Independent (P.image fun y => c * y) := by
  have scale_sum (D : Finset ℤ) :
      (D.image fun y => c * y).sum id = c * D.sum id := by
    rw [sum_image (mul_right_injective₀ hc).injOn, mul_sum]
    rfl
  intro A hA B hB he
  obtain ⟨A', hA', rfl⟩ := subset_image_iff.mp hA
  obtain ⟨B', hB', rfl⟩ := subset_image_iff.mp hB
  rw [scale_sum, scale_sum] at he
  exact congrArg _ (h A' hA' B' hB' (mul_left_cancel₀ hc he))

/-- The parity of a subset sum detects whether the unique odd element occurs. -/
private lemma adjoin_odd {E : Finset ℤ} (hi : Independent E)
    (he : ∀ y ∈ E, Even y) {x : ℤ} (hx : Odd x) : Independent (insert x E) := by
  have key (A : Finset ℤ) (hA : A ⊆ insert x E) : x ∈ A ↔ Odd (A.sum id) := by
    by_cases ha : x ∈ A
    · rw [← add_sum_erase A id ha]
      exact iff_of_true ha (hx.add_even <| even_sum id fun y hy =>
        he y (subset_insert_iff.mp hA hy))
    · apply iff_of_false ha
      exact Int.not_odd_iff_even.mpr <| even_sum id fun y hy =>
        he y ((subset_insert_iff_of_notMem ha).mp hA hy)
  intro A hA B hB h
  have hm : x ∈ A ↔ x ∈ B := by rw [key _ hA, key _ hB, h]
  by_cases ha : x ∈ A
  · have hb := hm.mp ha
    rw [← add_sum_erase A id ha, ← add_sum_erase B id hb] at h
    have heq := hi _ (subset_insert_iff.mp hA) _ (subset_insert_iff.mp hB) (add_left_cancel h)
    exact (insert_erase ha).symm.trans ((congrArg (insert x) heq).trans (insert_erase hb))
  · exact hi A ((subset_insert_iff_of_notMem ha).mp hA)
      B ((subset_insert_iff_of_notMem (mt hm.mpr ha)).mp hB) h

/-- Dividing by the common gcd preserves cardinality and the rank bound,
and the resulting set has an odd element. -/
private lemma normalize_set {P : Finset ℤ} {r : ℕ} (hp : ∀ x ∈ P, 0 < x)
    (hs : dim P ≤ r) (hP : P.Nonempty) :
    ∃ Q : Finset ℤ, Q.card = P.card ∧ (∀ x ∈ Q, 0 < x) ∧ dim Q ≤ r ∧ ∃ x ∈ Q, Odd x := by
  obtain ⟨a, ha⟩ := hP
  let g := P.gcd id
  let Q := P.image fun x => x / g
  have hg : g ≠ 0 := gcd_ne_zero_iff.mpr ⟨a, ha, (hp a ha).ne'⟩
  have hgn : 0 ≤ g := Int.nonneg_of_normalize_eq_self Finset.normalize_gcd
  have hQ : (Q.image fun x => g * x) = P := by
    unfold Q
    rw [image_image]
    refine (image_congr (g := id) ?_).trans image_id
    exact fun _ hx => Int.mul_ediv_cancel' (gcd_dvd (f := id) hx)
  have hi := mul_right_injective₀ hg
  refine ⟨Q, (card_image_of_injective Q hi).symm.trans (congrArg card hQ), ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    exact Int.ediv_pos_of_pos_of_dvd (hp y hy) hgn (gcd_dvd (f := id) hy)
  · obtain ⟨D,hD,hd,he⟩ := dim_witness Q
    rw [← he, ← card_image_of_injective D hi]
    exact (le_dim ((image_mono _ hD).trans hQ.subset) (mul_independent hd hg)).trans hs
  · by_contra! hall
    have heven : 2 ∣ P.gcd (fun x => x / g) :=
      Finset.dvd_gcd fun x hx =>
        even_iff_two_dvd.mp (hall _ (mem_image_of_mem _ hx))
    rw [gcd_div_id_eq_one ha (hp a ha).ne'] at heven
    norm_num at heven

/-- Splitting primitive positive integers costs one dimension on the even part. -/
theorem split_positive (P : Finset ℤ) (hp : ∀ x ∈ P, 0 < x) (hne : P.Nonempty) :
    ∃ O E : Finset ℤ, (∀ x ∈ O, 0 < x ∧ Odd x) ∧ (∀ x ∈ E, 0 < x) ∧
      O.card + E.card = P.card ∧ dim O ≤ dim P ∧ dim E + 1 ≤ dim P := by
  obtain ⟨Q, hc, hq, hd, x, hx, ho⟩ := normalize_set hp le_rfl hne
  let O := Q.filter Odd
  let E := Q.filter fun x => ¬Odd x
  refine ⟨O, E, fun y hy => ⟨hq y (mem_filter.mp hy).1, (mem_filter.mp hy).2⟩,
    fun y hy => hq y (mem_filter.mp hy).1,
    (card_filter_add_card_filter_not Odd).trans hc, ?_, ?_⟩
  · obtain ⟨D,hD,hi,he⟩ := dim_witness O
    rw [← he]
    exact (le_dim (hD.trans (filter_subset _ _)) hi).trans hd
  · obtain ⟨D,hD,hi,he⟩ := dim_witness E
    have heven : ∀ y ∈ D, Even y :=
      fun y hy => Int.not_odd_iff_even.mp (mem_filter.mp (hD hy)).2
    have hn : x ∉ D := fun h => (mem_filter.mp (hD h)).2 ho
    have ha := le_dim (insert_subset hx (hD.trans (filter_subset _ _))) (adjoin_odd hi heven ho)
    rw [card_insert_of_notMem hn, he] at ha
    exact ha.trans hd

end RankDescent
