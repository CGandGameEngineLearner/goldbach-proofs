import GbFarGramDivisorTail
import OAI.NumberTheory.DirichletL.Arithmetic.SquarefreeDivisors

namespace GoldbachFarGramDivisorFibre

open OAI.ActualEisensteinCubic GoldbachFarGramDivisorTail GoldbachSexticDirectDetector
open GoldbachSexticCompletedRowSplit
open OAI.IdealMobiusDivisorSum (idealDivisors mem_idealDivisors)
open scoped BigOperators Classical

local notation "I" => Ideal O
local notation "N[" J "]" => (Ideal.absNorm (J : I) : ℝ)

private theorem product_fibre_card (P : Finset (I × I)) {H : I} (hH : H ≠ 0) :
    (P.filter fun p => p.1 * p.2 = H).card ≤ (idealDivisors H).card := by
  let f (p : I × I) := p.1
  apply Finset.card_le_card_of_injOn f
  · intro p hp
    have h := (Finset.mem_filter.mp hp).2
    exact (mem_idealDivisors hH).mpr ⟨p.2, h.symm⟩
  · intro p hp q hq he
    change p.1 = q.1 at he
    have hp' := (Finset.mem_filter.mp hp).2
    have hq' := (Finset.mem_filter.mp hq).2
    have h₀ : p.1 ≠ 0 := by
      intro hp₀
      exact hH (by simpa [hp₀] using hp'.symm)
    refine Prod.ext he ?_
    exact mul_left_cancel₀ h₀ (hp'.trans (hq'.symm.trans (by rw [he])))

/-- Sum the direct-detector contribution for the exact two-divisor fibres. -/
theorem large_common_divisor_product_tail :
    ∃ C : ℝ, 0 < C ∧ ∀ (P : Finset (I × I)) (Z k ell r : ℝ),
      1 ≤ Z → 0 ≤ r → k + 2 * r ≤ 99901 / 100000 →
      17 / 20000 ≤ ell → ell + r ≤ 1 + 1 / 100000 →
      (∀ p ∈ P, p.1 * p.2 ≠ 0 ∧ Z ^ (17 / 20000 : ℝ) ≤ N[p.1 * p.2] ∧
        N[p.1 * p.2] ≤ Z ^ ell) →
      (∑ p ∈ P, N[p.1 * p.2] ^ (-1 : ℝ) *
        directDetectorEnvelope (1 / 1000000) (Z ^ k) (Z ^ ell / N[p.1 * p.2])) ≤
        C * Z ^ (1 - r + 663 / 4000) := by
  obtain ⟨C, hC, hD⟩ := OAI.IdealDivisorBound.ideal_divisor_small_power (1 / 1000000) (by norm_num)
  have hMass := inverseNormMass_nonneg (1001 / 1000)
  refine ⟨3 * inverseNormMass (1001 / 1000) * C + 1, by positivity, ?_⟩
  intro P Z k ell r hZ hr hrow hell hcol hP
  let prod (p : I × I) := p.1 * p.2
  let s := P.image prod
  let a (H : I) := ((P.filter fun p => prod p = H).card : ℝ)
  let W (H : I) := N[H] ^ (-1 : ℝ) *
    directDetectorEnvelope (1 / 1000000) (Z ^ k) (Z ^ ell / N[H])
  have hs (H : I) (hH : H ∈ s) : H ≠ 0 ∧ Z ^ (17 / 20000 : ℝ) ≤ N[H] ∧ N[H] ≤ Z ^ ell := by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hH
    exact hP p hp
  have hCount (H : I) (hH : H ∈ s) : a H ≤ C * N[H] ^ (1 / 1000000 : ℝ) :=
    (Nat.cast_le.mpr (product_fibre_card P (hs H hH).1)).trans (hD H (hs H hH).1)
  have hEq : (∑ p ∈ P, W (prod p)) = ∑ H ∈ s, a H * W H := by
    rw [← Finset.sum_fiberwise_of_maps_to (s := P) (t := s) (g := prod)
      (fun p hp => Finset.mem_image_of_mem prod hp) (fun p => W (prod p))]
    apply Finset.sum_congr rfl
    intro H _
    calc
      _ = ∑ _p ∈ P.filter (fun p => prod p = H), W H := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [(Finset.mem_filter.mp hp).2]
      _ = a H * W H := by rw [Finset.sum_const, nsmul_eq_mul]
  change (∑ p ∈ P, W (prod p)) ≤ (3 * inverseNormMass (1001 / 1000) * C + 1) * Z ^ (1 - r + 663 / 4000)
  rw [hEq]
  exact (weighted_large_divisor_direct_tail s a hZ hr hrow hell hcol (by norm_num) le_rfl hC.le hs hCount).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

#print axioms large_common_divisor_product_tail

end GoldbachFarGramDivisorFibre
