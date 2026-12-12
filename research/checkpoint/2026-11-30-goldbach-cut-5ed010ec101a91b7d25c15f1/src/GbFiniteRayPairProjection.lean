import GbSeparableCoprimeProjection
import GbPoissonTwoColumnSeparation

namespace GoldbachFiniteRayPairProjection

open OAI.ActualEisensteinCubic OAI.FourierBridge
open GoldbachSeparableCoprimeProjection GoldbachActualLargeGcdRegroup MeasureTheory
open UniqueFactorizationMonoid (moebius)
open scoped Classical BigOperators ComplexConjugate

local notation "Id" => Ideal O

private theorem ray_value_sum {τ : Type} [Fintype τ] (Q : τ → τ → ℂ) (L R : τ) :
    (∑ r : τ, ∑ s : τ, if L = r ∧ R = s then Q r s else 0) = Q L R := by
  simp_rw [ite_and]
  simp

set_option maxHeartbeats 850000 in
/-- A finite ray coupling is separated by coordinate projections. Each
coprime condition becomes a common-divisor Möbius factor. -/
theorem ray_pair_off_diag_eq_mobius {τ : Type} [Fintype τ] (T U : Finset Id) (hT : ∀ A ∈ T, A ≠ 0)
    (rL rR : Id → τ) (Q : τ → τ → ℂ) (a b : Id → ℂ) (h1 : a 1 * star (b 1) = 0) :
    (∑ p ∈ (T ×ˢ U).filter (fun p => IsCoprime p.1 p.2 ∧ p.1 ≠ p.2),
      Q (rL p.1) (rR p.2) * (a p.1 * star (b p.2))) =
      ∑ r : τ, ∑ s : τ, Q r s * ∑ D ∈ divisorPool T, (moebius D : ℂ) *
        ((∑ A ∈ T.filter (fun A => D ∣ A), if rL A = r then a A else 0) *
          star (∑ B ∈ U.filter (fun B => D ∣ B), if rR B = s then b B else 0)) := by
  let pairs := (T ×ˢ U).filter (fun p => IsCoprime p.1 p.2 ∧ p.1 ≠ p.2)
  let l (r : τ) (A : Id) := if rL A = r then a A else 0
  let n (s : τ) (B : Id) := if rR B = s then b B else 0
  have hPoint (r s : τ) (p : Id × Id) :
      Q r s * (l r p.1 * star (n s p.2)) =
        (if rL p.1 = r ∧ rR p.2 = s then Q r s else 0) * (a p.1 * star (b p.2)) := by
    by_cases hL : rL p.1 = r <;> by_cases hR : rR p.2 = s <;> simp [l, n, hL, hR]
  have hOuter (r s : τ) : l r 1 * star (n s 1) = 0 := by
    by_cases hL : rL 1 = r <;> by_cases hR : rR 1 = s <;> simp only [l, n, hL, hR, ite_true, ite_false,
      star_zero, mul_zero, zero_mul, h1]
  calc
    _ = ∑ p ∈ pairs, ∑ r : τ, ∑ s : τ, Q r s * (l r p.1 * star (n s p.2)) := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [hPoint, ← Finset.sum_mul]
      rw [ray_value_sum Q (rL p.1) (rR p.2)]
    _ = ∑ r : τ, ∑ s : τ, Q r s * ∑ p ∈ pairs, l r p.1 * star (n s p.2) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro r _
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun s _ => (Finset.mul_sum ..).symm)
    _ = _ := by
      apply Finset.sum_congr rfl
      intro r _
      apply Finset.sum_congr rfl
      intro s _
      rw [off_diag_coprime_product_eq_mobius T U hT (l r) (n s) (hOuter r s)]

set_option maxHeartbeats 1000000 in
/-- The finite coupled radial kernel is an integral of separately projected
column sums. The second side uses the opposite log frequency under star. -/
theorem ray_pair_kernel_eq_integral_projection {τ : Type} [Fintype τ]
    (T U : Finset Id) (hT : ∀ A ∈ T, A ≠ 0) (rL rR : Id → τ) (Q : τ → τ → ℂ)
    (a b : Id → ℂ) (h1 : a 1 * star (b 1) = 0) (x y : Id → ℝ) (ψ : ℝ → ℂ) (hψ : Integrable ψ)
    (K : Id → Id → ℂ)
    (hK : ∀ A ∈ T, ∀ B ∈ U, IsCoprime A B → A ≠ B →
      K A B = ∫ θ : ℝ, (logPhase θ (x A) * logPhase θ (y B)) * ψ θ) :
    (∑ p ∈ (T ×ˢ U).filter (fun p => IsCoprime p.1 p.2 ∧ p.1 ≠ p.2),
      Q (rL p.1) (rR p.2) * (a p.1 * star (b p.2)) * K p.1 p.2) =
      ∫ θ : ℝ, (∑ r : τ, ∑ s : τ, Q r s * ∑ D ∈ divisorPool T, (moebius D : ℂ) *
        ((∑ A ∈ T.filter (fun A => D ∣ A), if rL A = r then a A * logPhase θ (x A) else 0) *
          star (∑ B ∈ U.filter (fun B => D ∣ B), if rR B = s then b B * logPhase (-θ) (y B) else 0))) * ψ θ := by
  let pairs := (T ×ˢ U).filter (fun p => IsCoprime p.1 p.2 ∧ p.1 ≠ p.2)
  let c (p : Id × Id) := Q (rL p.1) (rR p.2) * (a p.1 * star (b p.2))
  let f (p : Id × Id) (θ : ℝ) := c p * (logPhase θ (x p.1) * logPhase θ (y p.2)) * ψ θ
  have hf (p : Id × Id) : Integrable (f p) := by
    apply hψ.bdd_mul (((logPhase_continuous_left (x p.1)).mul
      (logPhase_continuous_left (y p.2))).const_mul (c p)).aestronglyMeasurable (c := ‖c p‖)
    exact Filter.Eventually.of_forall (fun θ => by
      change ‖c p * (logPhase θ (x p.1) * logPhase θ (y p.2))‖ ≤ ‖c p‖
      simp only [norm_mul, logPhase_norm, mul_one, le_rfl])
  calc
    _ = ∑ p ∈ pairs, ∫ θ, f p θ := by
      apply Finset.sum_congr rfl
      intro p hp
      obtain ⟨hpT, hpU⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
      obtain ⟨hcop, hne⟩ := (Finset.mem_filter.mp hp).2
      rw [hK p.1 hpT p.2 hpU hcop hne, ← integral_const_mul]
      apply integral_congr_ae
      exact Filter.Eventually.of_forall (fun θ => by dsimp only [f, c]; ring)
    _ = ∫ θ, ∑ p ∈ pairs, f p θ := by
      rw [integral_finsetSum _ (fun p _ => hf p)]
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with θ
      let aθ (A : Id) := a A * logPhase θ (x A)
      let bθ (B : Id) := b B * logPhase (-θ) (y B)
      have hF (p : Id × Id) : f p θ = Q (rL p.1) (rR p.2) * (aθ p.1 * star (bθ p.2)) * ψ θ := by
        dsimp only [f, c, aθ, bθ]
        simp only [star_mul, OAI.SecondPassIntegration.logPhase_conjugate, neg_neg]
        ring
      have hZero : aθ 1 * star (bθ 1) = 0 := by
        dsimp only [aθ, bθ]
        rw [star_mul, show a 1 * logPhase θ (x 1) * (star (logPhase (-θ) (y 1)) * star (b 1)) =
          (a 1 * star (b 1)) * (logPhase θ (x 1) * star (logPhase (-θ) (y 1))) by ring, h1, zero_mul]
      simp only [hF, ← Finset.sum_mul]
      exact congrArg (fun z => z * ψ θ) (ray_pair_off_diag_eq_mobius T U hT rL rR Q aθ bθ hZero)

#print axioms ray_pair_off_diag_eq_mobius
#print axioms ray_pair_kernel_eq_integral_projection

end GoldbachFiniteRayPairProjection
