import OAI.NumberTheory.DirichletL.QuadraticSieve.DyadicColumns

namespace GoldbachIdealConvolutionL2

open OAI
open OAI.CubicEisenstein (fullIdealWeight fullIdealWeight_summable_norm)
open scoped Classical BigOperators

local notation "Id" => Ideal OAI.ActualEisensteinCubic.O
local notation "N[" I "]" => (Ideal.absNorm (I : Id) : ℝ)

set_option maxHeartbeats 750000 in
/-- An inverse-norm convolution preserves a positive column decay exponent in the summed square norm. -/
theorem inverse_norm_l2_transfer (p : ℝ) (hp : 0 < p) :
    ∃ K : ℝ, 0 < K ∧ ∀ {α : Type} (rows : Finset α) (parts : Finset Id),
      (∀ A ∈ parts, A ≠ 0) → ∀ (a B : Id → α → ℂ) (E : ℝ), 0 ≤ E →
      (∀ A ∈ parts, ∀ i ∈ rows, ‖a A i‖ ≤ 1/N[A]) →
      (∀ A ∈ parts, (∑ i ∈ rows, ‖B A i‖^2) ≤ E*N[A] ^ (-p)) →
      (∑ i ∈ rows, ‖∑ A ∈ parts, a A i * B A i‖^2) ≤ K*E := by
  let q := 1+p/2
  have hq : 1 < q := by dsimp only [q]; linarith only [hp]
  let w (A : Id) := ‖fullIdealWeight (q:ℂ) A‖
  have hs : Summable w := fullIdealWeight_summable_norm (q:ℂ) (by simpa only [Complex.ofReal_re] using hq)
  let C := 1+∑' A, w A
  have hC : 0 < C := add_pos_of_pos_of_nonneg zero_lt_one (tsum_nonneg (fun _ => norm_nonneg _))
  refine ⟨C^2,by positivity,?_⟩
  intro α rows parts hParts a B E hE ha hBound
  let v (A : Id) := N[A] ^ (-(q/2))
  let u (A : Id) := N[A] ^ ((q-2)/2)
  let M := ∑ A ∈ parts, w A
  have hM : 0 ≤ M := Finset.sum_nonneg (fun A _ => norm_nonneg _)
  have hMC : M ≤ C :=
    (hs.sum_le_tsum parts (fun A _ => norm_nonneg _)).trans (le_add_of_nonneg_left zero_le_one)
  have hn (A : Id) (hA : A ∈ parts) : 0 < N[A] :=
    zero_lt_one.trans_le (OAI.CompletedGauss.norm_at_least_one _ (hParts A hA))
  have hw (A : Id) (hA : A ∈ parts) : w A = N[A] ^ (-q) := by
    dsimp only [w]
    rw [fullIdealWeight, ite_eq_right (hParts A hA), ← Complex.ofReal_natCast,
      Complex.norm_cpow_eq_rpow_re_of_pos (hn A hA), Complex.neg_re, Complex.ofReal_re]
  have hsv (A : Id) (hA : A ∈ parts) : v A ^ 2 = w A := by
    dsimp only [v]
    rw [hw A hA,← Real.rpow_natCast,← Real.rpow_mul (hn A hA).le]
    congr 1
    push_cast
    ring
  have hsu (A : Id) (hA : A ∈ parts) : u A ^ 2 * N[A] ^ (-p) = w A := by
    dsimp only [u]
    rw [hw A hA,← Real.rpow_natCast,← Real.rpow_mul (hn A hA).le,← Real.rpow_add (hn A hA)]
    congr 1
    dsimp only [q]
    push_cast
    ring
  have hvu (A : Id) (hA : A ∈ parts) : v A * u A = 1/N[A] := by
    dsimp only [v,u]
    rw [← Real.rpow_add (hn A hA), show -(q/2)+(q-2)/2 = -1 by ring, Real.rpow_neg_one, one_div]
  have hrow (i : α) (hi : i ∈ rows) :
      ‖∑ A ∈ parts, a A i * B A i‖^2 ≤ M * (∑ A ∈ parts, u A^2 * ‖B A i‖^2) := by
    have hc : ‖∑ A ∈ parts, a A i * B A i‖ ≤ ∑ A ∈ parts, v A*(u A*‖B A i‖) := by
      apply (norm_sum_le _ _).trans
      apply Finset.sum_le_sum
      intro A hA
      rw [norm_mul,← mul_assoc,hvu A hA]
      exact mul_le_mul_of_nonneg_right (ha A hA i hi) (norm_nonneg _)
    have hq := Finset.sum_mul_sq_le_sq_mul_sq parts v (fun A => u A * ‖B A i‖)
    calc
      _ ≤ (∑ A ∈ parts, v A*(u A*‖B A i‖))^2 :=
        pow_le_pow_left₀ (norm_nonneg _) hc 2
      _ ≤ _ := by
        have he : (∑ A ∈ parts, v A^2) = M := Finset.sum_congr rfl hsv
        rw [he] at hq
        simpa only [mul_pow] using hq
  calc
    _ ≤ ∑ i ∈ rows, M * (∑ A ∈ parts, u A^2 * ‖B A i‖^2) := Finset.sum_le_sum hrow
    _ = M * (∑ A ∈ parts, u A^2 * ∑ i ∈ rows, ‖B A i‖^2) := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ ≤ M * (∑ A ∈ parts, u A^2 * (E*N[A] ^ (-p))) := by
      apply mul_le_mul_of_nonneg_left _ hM
      exact Finset.sum_le_sum (fun A hA => mul_le_mul_of_nonneg_left (hBound A hA) (sq_nonneg _))
    _ = M * (E*M) := by
      have he : (∑ A ∈ parts, u A^2 * (E*N[A] ^ (-p))) = E*M := by
        dsimp only [M]
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro A hA
        rw [← hsu A hA]
        ring
      rw [he]
    _ = M^2*E := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hM hMC 2) hE

#print axioms inverse_norm_l2_transfer

end GoldbachIdealConvolutionL2
