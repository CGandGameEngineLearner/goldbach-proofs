import Mathlib

/-! Ordered accounting for projective loss, with arbitrary multiplicities. -/

namespace RankDescent
open Finset
variable {ι : Type}

noncomputable def mass (A : Finset ι) (w : ι → ℕ) : ℝ := ∑ i ∈ A, (w i : ℝ)

noncomputable def loss [DecidableEq ι] (D : Finset (Finset ι)) (w : ι → ℕ) (i : ι) : ℝ :=
  (w i : ℝ) + ∑ L ∈ D with i ∈ L, (mass (L.erase i) w - (↑((L.erase i).sup w) : ℝ))

variable [LinearOrder ι]

noncomputable def past (B : Finset ι) (w : ι → ℕ) (i : ι) : ℝ :=
  ∑ j ∈ B with j < i, (w j : ℝ)

noncomputable def future (B : Finset ι) (w : ι → ℕ) (i : ι) : ℝ :=
  ∑ j ∈ B with i < j, (w j : ℝ)

noncomputable def debt (L B : Finset ι) (w : ι → ℕ) (i : ι) : ℝ :=
  max (mass (L.erase i) w - (↑((L.erase i).sup w) : ℝ) - future B w i) 0

theorem mass_erase (B : Finset ι) (w : ι → ℕ) (i : ι) :
    mass (B.erase i) w = past B w i + future B w i := by
  have h : (B.erase i).filter (fun j => j < i) = B.filter (fun j => j < i) := by
    ext j
    simp only [mem_filter, mem_erase]
    grind
  have h' : (B.erase i).filter (fun j => ¬j < i) = B.filter (fun j => i < j) := by
    ext j
    simp only [mem_filter, mem_erase]
    grind
  unfold mass past future
  rw [← h, ← h', sum_filter_add_sum_filter_not]

theorem past_twice (R : Finset ι) (w : ι → ℕ) :
    2 * (∑ i ∈ R, (w i : ℝ) * past R w i) =
      mass R w ^ 2 - ∑ i ∈ R, (w i : ℝ) ^ 2 := by
  have hs : (∑ i ∈ R, (w i : ℝ) * past R w i) =
      ∑ i ∈ R, (w i : ℝ) * future R w i := by
    simp only [past, future, sum_filter, mul_sum, mul_ite, mul_zero]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    exact sum_congr rfl fun j _ => by rw [mul_comm]
  have h : (∑ i ∈ R, (w i : ℝ) * past R w i) +
      (∑ i ∈ R, (w i : ℝ) * future R w i) + (∑ i ∈ R, (w i : ℝ) ^ 2) =
      mass R w ^ 2 := by
    rw [← sum_add_distrib, ← sum_add_distrib, sq, show mass R w = ∑ i ∈ R, (w i : ℝ) from rfl,
        sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← mul_add, ← mass_erase, sq, ← mul_add, mass, sum_erase_add _ _ hi]
  linarith


/-- Free removal of one point of a pencil line. -/
theorem cost_erase_le (L : Finset ι) (w : ι → ℕ) (m i : ι) (hm : m ∈ L) :
    mass (L.erase i) w - (↑((L.erase i).sup w) : ℝ) ≤ mass ((L.erase m).erase i) w := by
  by_cases hi : m = i
  · rw [hi, erase_idem]
    exact sub_le_self _ (Nat.cast_nonneg _)
  have hmi := mem_erase.mpr ⟨hi, hm⟩
  have hs : (w m : ℝ) ≤ ↑((L.erase i).sup w) := by exact_mod_cast le_sup (f := w) hmi
  rw [erase_right_comm, mass, mass, ← sum_erase_add _ _ hmi]
  linarith

/-- Removing the earliest surviving index, or the unique index that did not survive,
pays for every contribution except pairs ordered within the remaining set. -/
theorem debt_bound (L B : Finset ι) (w : ι → ℕ) (m : ι) (hm : m ∈ L)
    (hr : L.erase m ⊆ B) (hb : B ⊆ L) (hf : m ∈ B → ∀ i ∈ B, m ≤ i) :
    2 * (∑ i ∈ B, (w i : ℝ) * debt L B w i) ≤
      mass (L.erase m) w ^ 2 - ∑ i ∈ L.erase m, (w i : ℝ) ^ 2 := by
  have ha (i : ι) : debt L B w i ≤ past (L.erase m) w i := by
    apply max_le _ (by unfold past; positivity)
    have hu : future (L.erase m) w i ≤ future B w i := by
      exact sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hr) (by intros; positivity)
    have hl := cost_erase_le L w m i hm
    rw [mass_erase (L.erase m)] at hl
    linarith
  rw [← past_twice]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (ha i) (Nat.cast_nonneg _)).trans ?_
  apply le_of_eq
  symm
  apply sum_subset hr
  intro i hi hn
  have he : i = m := by
    by_contra ne
    exact hn (mem_erase.mpr ⟨ne, hb hi⟩)
  subst i
  suffices past (L.erase m) w m = 0 by rw [this, mul_zero]
  apply sum_eq_zero
  intro j hj
  exact ((not_lt.mpr (hf hi j (hr (mem_filter.mp hj).1))) (mem_filter.mp hj).2).elim

theorem tail_energy (L : Finset ι) (w : ι → ℕ) (m : ι) (hm : m ∈ L)
    (hw : ∀ j ∈ L, w j ≤ w m) :
    (∑ i ∈ L, (w i : ℝ) ^ 2) +
     (mass (L.erase m) w ^ 2 - ∑ i ∈ L.erase m, (w i : ℝ) ^ 2) / 2 ≤
     (w m : ℝ) ^ 2 + (mass L w - w m) ^ 2 - max (mass L w - w m - w m) 0 ^ 2 / 2 := by
  let R := L.erase m
  let S := mass R w
  have hs : mass L w - w m = S := sub_eq_of_eq_add (sum_erase_add L (fun i => (w i : ℝ)) hm).symm
  rw [hs, ← sum_erase_add L (fun i => (w i : ℝ)^2) hm]
  have hh : (∑ i ∈ R, (w i : ℝ) ^ 2) ≤ S * min S (w m : ℝ) := by
    change _ ≤ (∑ i ∈ R, (w i : ℝ)) * _
    rw [sum_mul]
    refine sum_le_sum fun j hj => ?_
    rw [sq]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (Nat.cast_nonneg _)
    · exact single_le_sum (f := fun i => (w i : ℝ)) (fun _ _ => Nat.cast_nonneg _) hj
    · exact_mod_cast hw j (mem_of_mem_erase hj)
  change (∑ i ∈ R, (w i : ℝ) ^ 2) + (w m : ℝ) ^ 2 + (S ^ 2 - ∑ i ∈ R, (w i : ℝ) ^ 2) / 2 ≤ _
  rcases le_total S (w m : ℝ) with h|h
  · rw [min_eq_left h] at hh
    rw [max_eq_right (sub_nonpos.mpr h)]
    linarith
  · rw [min_eq_right h] at hh
    rw [max_eq_left (sub_nonneg.mpr h)]
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) (w m)) (sub_nonneg.mpr h)]

end RankDescent
