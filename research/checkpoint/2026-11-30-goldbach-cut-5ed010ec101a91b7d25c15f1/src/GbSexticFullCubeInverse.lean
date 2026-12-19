import OAI.NumberTheory.DirichletL.RowCompletion.SupportBounds
import OAI.NumberTheory.DirichletL.QuadraticSieve.ProductColumns

namespace GoldbachSexticFullCubeInverse

open OAI OAI.CanonicalRowCompletion
open OAI.CompletedGauss hiding O
open OAI.CanonicalQuadraticSieve (columnDyadicLength fixedBadPrimes)
open OAI.ActualEisensteinCubic (O)
open scoped BigOperators Classical

theorem outsideCanonicalRow_eq_full_cube_inverse
    (S : Finset (Ideal O)) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (hSp : ∀ P ∈ S, Prime P) (Ψ : O →* ℂ) (m f z : O)
    (W : ℝ → ℂ) (hWc : HasCompactSupport W) (b X : ℝ) (hX : 0 < X)
    (hW : ∀ t, W t ≠ 0 → t ≤ b) (hD : b * X ≤ D) :
    (Real.sqrt X : ℂ)⁻¹ * outsideCanonicalRow S D hbad Ψ m f z W X =
      shortCompletedSum (rowTwist Ψ (m * excludedGenerator S) f z) W X (b * X + 1) := by
  let Φ := rowTwist Ψ (m * excludedGenerator S) f z
  have hvanish (I B : Ideal O) :
      largeCubeCoefficient (b * X + 1) B * summand Φ W X I B = 0 := by
    by_contra hn
    have hs : summand Φ W X I B ≠ 0 := fun hz => hn (by rw [hz, mul_zero])
    have hcoeff : largeCubeCoefficient (b * X + 1) B ≠ 0 :=
      fun hz => hn (by rw [hz, zero_mul])
    obtain ⟨hB, hlarge⟩ := largeCubeCoefficient_support (b * X + 1) B hcoeff
    have hI : I ≠ 0 := fun hz => hs (hz ▸ summand_zero_left Φ W X B)
    have hI1 := norm_at_least_one I hI
    have hB1 := norm_at_least_one B hB
    have hw : W ((Ideal.absNorm I : ℝ) * (Ideal.absNorm B : ℝ) ^ 3 / X) ≠ 0 :=
      fun hz => hs (summand_zero_window Φ W X I B hz)
    have hc : (Ideal.absNorm B : ℝ) ≤
        (Ideal.absNorm I : ℝ) * (Ideal.absNorm B : ℝ) ^ 3 := by
      calc
        _ ≤ (Ideal.absNorm B : ℝ) ^ 3 := by
          simpa only [pow_one] using pow_le_pow_right₀ hB1 (show (1 : ℕ) ≤ 3 by decide)
        _ ≤ _ := le_mul_of_one_le_left (by positivity) hI1
    have hsize := (div_le_iff₀ hX).mp (hW _ hw)
    linarith only [hlarge, hc, hsize]
  rw [outsideCanonicalRow_cube_split S D hbad hSp Ψ m f z W hWc b X (b * X + 1) hX hW hD]
  change shortCompletedSum Φ W X (b * X + 1) +
    (∑' I : Ideal O, ∑' B : Ideal O, largeCubeCoefficient (b * X + 1) B * summand Φ W X I B) = _
  simp only [hvanish, tsum_zero, add_zero, Φ]

theorem outsideCanonicalRow_energy_of_full_cube_inverse
    (rows : Finset O) (S : Finset (Ideal O)) (D : ℕ) (hbad : fixedBadPrimes ⊆ S)
    (hSp : ∀ P ∈ S, Prime P) (Ψ : O →* ℂ) (hΨ : ∀ z, ‖Ψ z‖ ≤ 1)
    (m f : O) (W : ℝ → ℂ) (hWc : HasCompactSupport W)
    (b X E : ℝ) (hX : 0 < X) (hE : 0 ≤ E)
    (hW : ∀ t, W t ≠ 0 → t ≤ b) (hD : b * X ≤ D)
    (hcompleted : ∀ H ∈ shortCubeRange (b * X + 1),
      (∑ z ∈ rows, ‖completedT (rowTwist Ψ (m * excludedGenerator S) f z) W
        (X / (Ideal.absNorm H : ℝ) ^ 3)‖ ^ 2) ≤ E) :
    (∑ z ∈ rows, ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2) ≤
      X * E * (256 * (columnDyadicLength (b * X + 1) + 1 : ℝ)) ^ 2 := by
  have hsum := short_completed_energy
    (fun z : rows => rowTwist Ψ (m * excludedGenerator S) f z)
    (fun z => rowTwist_norm Ψ hΨ _ _ _) W X (b * X + 1) E hE
    (fun H hH => by
      rw [Finset.sum_coe_sort rows (fun z : O =>
        ‖completedT (rowTwist Ψ (m * excludedGenerator S) f z) W (X / (Ideal.absNorm H : ℝ) ^ 3)‖ ^ 2)]
      exact hcompleted H hH)
  rw [Finset.sum_coe_sort rows (fun z : O =>
    ‖shortCompletedSum (rowTwist Ψ (m * excludedGenerator S) f z) W X (b * X + 1)‖ ^ 2)] at hsum
  have hterm (z : O) : ‖outsideCanonicalRow S D hbad Ψ m f z W X‖ ^ 2 =
      X * ‖shortCompletedSum (rowTwist Ψ (m * excludedGenerator S) f z) W X (b * X + 1)‖ ^ 2 := by
    have he := congrArg (fun w : ℂ => ‖w‖ ^ 2)
      (outsideCanonicalRow_eq_full_cube_inverse S D hbad hSp Ψ m f z W hWc b X hX hW hD)
    simp only [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
      mul_pow, inv_pow, Real.sq_sqrt hX.le] at he
    rwa [inv_mul_eq_div, div_eq_iff (ne_of_gt hX), mul_comm] at he
  simp_rw [hterm, ← Finset.mul_sum]
  exact (mul_le_mul_of_nonneg_left hsum hX.le).trans_eq (by ring)

#print axioms outsideCanonicalRow_eq_full_cube_inverse
#print axioms outsideCanonicalRow_energy_of_full_cube_inverse

end GoldbachSexticFullCubeInverse
