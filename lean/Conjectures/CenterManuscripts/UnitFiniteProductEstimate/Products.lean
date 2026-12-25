import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.HeightFloor
import Conjectures.CenterManuscripts.UnitFiniteProductEstimate.Bounds

namespace Conjectures.CenterManuscripts.UnitFiniteProductEstimate
open NumberField Height Real Finset
noncomputable section
variable {K : Type} [Field K] [NumberField K] {s d : ℕ}

def Independent {ι : Type} [Fintype ι] (u : ι → K) : Prop :=
  ∀ t : ι → ℤ, (∏ i, u i ^ t i) = 1 → t = 0

omit [NumberField K] in
theorem Independent.not_root {ι : Type} [Fintype ι] {u : ι → K} (hi : Independent u)
    (i : ι) (n : ℕ) (hn : 0 < n) : u i ^ n ≠ 1 := by
  classical
  intro he
  let t : ι → ℤ := fun j ↦ if j = i then n else 0
  have h : ∏ j, u j ^ t j = 1 := by
    rw [prod_eq_single i]
    · simpa [t] using he
    · intro j _ hji
      simp [t,hji]
    · simp
  have hh := congrFun (hi t h) i
  simp [t,hn.ne'] at hh

def N (s d : ℕ) : ℝ := (64 * (d:ℝ)^2) ^ (s-1)

def cutoff (d : ℕ) : ℝ := 1/(16 * (exp 1)^2 * (d:ℝ)^2)

def hAbs (x : K) := logHeight₁ x / (Module.finrank ℚ K:ℝ)

theorem exp_ge_two : (2:ℝ) ≤ exp 1 := by linarith [add_one_le_exp 1]

theorem cutoff_le (hd : 0 < d) : cutoff d ≤ 1/(36 * (d:ℝ)^2) := by
  refine one_div_le_one_div_of_le (by positivity) (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _))
  nlinarith [exp_ge_two]

theorem hAbs_floor {x : K} (hx : x ≠ 0) (hn : ∀ n : ℕ, 0 < n → x^n ≠ 1) :
    1/(36 * (Module.finrank ℚ K:ℝ)^2) ≤ hAbs x := by
  have hd : 0 < Module.finrank ℚ K := Module.finrank_pos
  rw [hAbs, sq, ← mul_assoc, ← div_div]
  exact div_le_div_of_nonneg_right (height_floor x hx hn) (Nat.cast_nonneg _)

theorem prod_hAbs (u : Fin (s-1) → K) :
    ∏ i, hAbs (u i) = P s (Module.finrank ℚ K) (∏ i, logHeight₁ (u i)) := by
  simp [hAbs, P, prod_div_distrib]

theorem prod_truncated {u : Fin (s-1) → K} (hu : ∀ i, u i ≠ 0) (hi : Independent u) :
    ∏ i, max (hAbs (u i)) (cutoff (Module.finrank ℚ K)) =
      P s (Module.finrank ℚ K) (∏ i, logHeight₁ (u i)) := by
  rw [← prod_hAbs u]
  exact prod_congr rfl fun i _ ↦ max_eq_left
    ((cutoff_le Module.finrank_pos).trans (hAbs_floor (hu i) (hi.not_root i)))

theorem prod_control {u : Fin (s-1) → K} (hu : ∀ i, u i ≠ 0) (hi : Independent u) :
    let d := Module.finrank ℚ K
    let W := N s d * P s d (∏ i, logHeight₁ (u i))
    1 ≤ W ∧ (∀ i, logHeight₁ (u i) ≤ W) ∧
      ∑ i, logHeight₁ (u i) ≤ ((s-1 : ℕ):ℝ) * W := by
  intro d W
  have hd : 0 < d := Module.finrank_pos
  have hdr : (1:ℝ) ≤ d := by exact_mod_cast hd
  let g := fun i ↦ 64 * (d:ℝ)^2 * hAbs (u i)
  have hg (i) : 1 ≤ g i := by
    have h := (div_le_iff₀ (by positivity : (0:ℝ) < 36 * (d:ℝ)^2)).mp
      (hAbs_floor (hu i) (hi.not_root i))
    unfold g
    linarith only [h]
  have he : ∏ i, g i = W := by
    simp only [g, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, prod_hAbs u]
    rw [← mul_pow]
    rfl
  have hle (i) : logHeight₁ (u i) ≤ W := by
    rw [← he]
    classical
    refine le_trans (b := g i) ?_ ?_
    have hi' : g i = (64*d) * logHeight₁ (u i) := by
      change 64 * (d:ℝ)^2 * (logHeight₁ (u i) / (d:ℝ)) = _
      field_simp
    rw [hi']
    exact le_mul_of_one_le_left (zero_le_logHeight₁ _) (by linarith)
    rw [← mul_prod_erase univ g (mem_univ i)]
    exact le_mul_of_one_le_right (zero_le_one.trans (hg i)) (one_le_prod₀ (fun j _ ↦ hg j))
  refine ⟨he ▸ one_le_prod₀ (s := univ) (f := g) (fun i _ ↦ hg i), hle, ?_⟩
  simpa using (sum_le_sum (s := univ) (fun i _ ↦ hle i))

end
end Conjectures.CenterManuscripts.UnitFiniteProductEstimate
