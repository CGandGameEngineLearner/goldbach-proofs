import Conjectures.TriangleLogSaving.Oa07.Witnesses

namespace OF05
open OA07Frame Finset

abbrev Weights := ℤ × ℤ × ℤ × ℤ

structure Pattern where
  er : ℕ
  flips : List ℕ
  pivot : ℕ
  vec : ℕ
  dual : List Weights
  spare : List ℕ

def Pattern.d (p : Pattern) := getS20 p.vec
def Pattern.rest (p : Pattern) := (p.er :: p.flips).filter (fun i => i != p.pivot && i < 179)

def dot (w : Weights) (i : ℕ) : ℤ :=
  w.1 * f4 i 0 + w.2.1 * f4 i 1 + w.2.2.1 * f4 i 2 + w.2.2.2 * f4 i 3

def total (f : ℕ → ℤ) := (List.range 171).foldl (fun s x => s + f x) 0
def part (f : ℕ → ℤ) (i : ℕ) := (rows i).foldl (fun s x => s + f x) 0

def isolated (p : Pattern) : Bool :=
  p.rest.all fun i => p.dual.any fun u =>
    dot u i != 0 && p.rest.all fun j => j == i || dot u j == 0

def valid (p : Pattern) : Bool :=
  total p.d == 0 &&
  p.flips.all (fun i => decide (i < 179)) &&
  (List.range 179).all (fun i => i == p.er || p.flips.contains i || part p.d i == 0) &&
  (decide (p.pivot < 179) && part p.d p.pivot != 0) &&
  isolated p &&
  (decide (p.spare.Nodup ∧ 3 ≤ p.spare.length) &&
    p.spare.all fun x => decide (x < 171) && p.d x != 0 &&
      p.flips.all fun i => !(rb i).testBit x)

def Verified (p : Pattern) : Prop :=
  total p.d = 0 ∧
  (∀ i ∈ p.flips, i < 179) ∧
  (∀ i < 179, i = p.er ∨ i ∈ p.flips ∨ part p.d i = 0) ∧
  (p.pivot < 179 ∧ part p.d p.pivot ≠ 0) ∧
  (∀ i ∈ p.rest, ∃ u ∈ p.dual, dot u i ≠ 0 ∧ ∀ j ∈ p.rest, j = i ∨ dot u j = 0) ∧
  (p.spare.Nodup ∧ 3 ≤ p.spare.length) ∧
  ∀ x ∈ p.spare, x < 171 ∧ p.d x ≠ 0 ∧ ∀ i ∈ p.flips, (rb i).testBit x = false

lemma verified {p : Pattern} (h : valid p = true) : Verified p := by
  simpa only [valid, isolated, Verified, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true',
    List.all_eq_true, List.any_eq_true, List.mem_range, List.contains_iff_mem,
    decide_eq_true_eq, beq_iff_eq, bne_iff_ne, and_assoc, or_assoc] using h

noncomputable section

def realVec (f : ℕ → ℤ) (x : ℕ) : ℝ := f x
lemma real_sum (f : ℕ → ℤ) : ∑ x ∈ D, realVec f x = (total f : ℝ) := by
  rw [total, foldl_range_int_eq_sum, Int.cast_sum]
  rfl
lemma real_part (f : ℕ → ℤ) {i : ℕ} (hi : i ∈ I) :
    ∑ x ∈ R i, realVec f x = (part f i : ℝ) := by
  rw [← tab hi, part, foldl_fn_int_eq_sum, zero_add,
    ← List.sum_toFinset f (rows_nodup ⟨i, mem_range.mp hi⟩), Int.cast_sum]
  rfl

lemma dot_sum (w : Weights) (z : ℕ → ℝ) : ∑ i ∈ I, (dot w i : ℝ) * score z i = 0 := by
  simp only [dot, Int.cast_add, Int.cast_mul, add_mul, mul_assoc, sum_add_distrib, ← mul_sum,
    annihilate4, mul_zero, add_zero]

-- Cancel the pivot. The remaining readings can each be isolated by a linear combination.
lemma rest_zero {p : Pattern} (hp : Verified p) (z : ℕ → ℝ)
    (h : ∀ i ∈ I, i ∉ p.rest → score z i = 0) : ∀ x ∈ D, z x = 0 := by
  apply from_zero
  intro i hi
  by_cases hr : i ∈ p.rest
  · obtain ⟨u, _, hu, hu'⟩ := hp.2.2.2.2.1 i hr
    have hsum := dot_sum u z
    rw [sum_eq_single_of_mem i hi] at hsum
    · exact (mul_eq_zero.mp hsum).resolve_left (by exact_mod_cast hu)
    · intro j hj hn
      by_cases hrest : j ∈ p.rest
      · rw [(hu' j hrest).resolve_left hn, Int.cast_zero, zero_mul]
      · rw [h j hj hrest, mul_zero]
  · exact h i hi hr

lemma direction {p : Pattern} (hp : Verified p) {v : ℕ → ℝ}
    (hs : ∀ i ∈ I, i ≠ p.er → i ∉ p.flips → score v i = 0)
    (hn : ¬ ∀ x ∈ D, v x = 0) :
    ∃ c : ℝ, c ≠ 0 ∧ ∀ x ∈ D, v x = c * realVec p.d x := by
  let d := realVec p.d
  have hd (i : ℕ) (hi : i ∈ I) : score d i = -2 * (part p.d i : ℝ) := by
    rw [score, real_sum, hp.1, real_part _ hi, Int.cast_zero]
    ring
  have hv : score d p.pivot ≠ 0 := by
    rw [hd _ (mem_range.mpr hp.2.2.2.1.1)]
    exact mul_ne_zero (by norm_num) (by exact_mod_cast hp.2.2.2.1.2)
  let c := score v p.pivot / score d p.pivot
  have he : ∀ x ∈ D, v x - c * d x = 0 := by
    apply rest_zero hp (fun x => v x - c * d x)
    intro i hi hh
    have hem : score (fun x => v x - c * d x) i = score v i - c * score d i := by
      simp only [score, sum_sub_distrib, ← mul_sum]
      ring
    rw [hem]
    by_cases heq : i = p.pivot
    · subst i
      rw [show c * score d p.pivot = score v p.pivot from div_mul_cancel₀ _ hv, sub_self]
    have hm : i ∉ p.er :: p.flips := by
      intro hmem
      exact hh (List.mem_filter.mpr ⟨hmem, by simp [heq, mem_range.mp hi]⟩)
    rw [List.mem_cons, not_or] at hm
    have h0 := ((hp.2.2.1 i (mem_range.mp hi)).resolve_left hm.1).resolve_left hm.2
    rw [hs i hi hm.1 hm.2, hd i hi, h0]
    simp
  refine ⟨c, ?_, fun x hx => sub_eq_zero.mp (he x hx)⟩
  intro hc
  exact hn fun x hx => by simpa only [hc, zero_mul, sub_zero] using he x hx
end
end OF05
