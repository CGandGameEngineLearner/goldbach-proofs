module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.LamBox
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.DistLeLam
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.LamLeSubmoduleZMod

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction ShareDistSmulTheory

variable {p : ℕ} [Fact p.Prime] {W : ResidueGaussianGeometry p} {Γ : Type} [W.IsDense]
theorem distLeBinEntropy [Fintype Γ] [AddCommGroup Γ] {δ τ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
    (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E) {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E')
    (hτ : eventProbability (fun ω => E ω ≠ E' ω) ≤ τ) (h2 : τ ≤ 1 / 2) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * √(Real.binEntropy τ + τ * Real.log (Fintype.card Γ)) :=
  distLeBinEntropy_2 hx h hE hEImpl hτ h2

private theorem lamBound_31 (c : ℝ) (b : ℕ) : ∀ᶠ s : Sc in subIff_2, ∀ x : ℝ,
    x ≤ c * s.t * s.erImpl (2 * b + 1 + 1) * s.lam ^ 2 → √x ≤ s.erImpl b * s.lam := by
  filter_upwards [powBoundInProof_19 c 1 (2 * b), antitoneStrictBound, cLeLam 0] with s h ⟨pos, _⟩ hl x hx
  refine Real.sqrt_le_iff.2 ⟨mul_nonneg (pos b).le hl, hx.trans ?_⟩
  rw [mul_pow, show s.erImpl b ^ 2 = s.erImpl (2 * b) from (pow_mul' _ 2 b).symm]
  exact mul_le_mul_of_nonneg_right (by simpa only [pow_one] using h) (sq_nonneg _)

theorem distLePolynomialIff (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J)
    (W : ResidueGaussianGeometry p.1) [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n →
    ∀ B : Box (s.logHeightLeFinrank_2 n C₀ (ex n j + 1)) (s.logHeightLeFinrank_2 n C₀ (ex n j)), ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
      (∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.Y) → dist z (s.lamIdentity • entropyFiltration W B.X ⊞₂ s.lamIdentity • T.G j E) ≤ 1) ∧
      (radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) ≤ s.erImpl a * s.lam →
        submoduleInProof_7 T j (s.erImpl a' * s.lam) (locInProof_3 B.submoduleZMod_5 (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)))) := by
  refine ⟨2 * (a' + 1) + 1 + 1, ?_⟩
  filter_upwards [arithmeticSubIff_9 h₀, arithmeticSubIff_10 n C₀, mulLeLam_2 n h₀, lamBound_2, lamBound_31 40 (a' + 1), powBoundInProof_19 3 0 a',
    oneLeLam_2 (a' + 1), oneLeLam_2 (2 * (a' + 1) + 1 + 1)] with s hp ok sz ⟨ht, htlImpl, _⟩ root last one one' p W _ T j hj B
  have hl : 0 < s.lam := by linarith
  have dimInProof : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, subringInProof_8, isOpenMemTarget, main⟩ := distLeLam (T := T) (ok p) (hp p) hj B (sz p _ _ (by unfold ex; omega) (lt_add_one _))
  rw [dimInProof] at isOpenMemTarget main
  refine ⟨z, subringInProof_8, fun E hE => (isOpenMemTarget E hE).trans (by norm_num), fun hπ => (main _ hπ).mono ?_⟩
  have := root (20 * s.lam * s.t * (s.erImpl (2 * (a' + 1) + 1 + 1) * s.lam + 6 * (1 / 20)))
    (by nlinarith [mul_pos hl (by linarith : 0 < s.t)])
  have := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at this
  linarith
theorem polynomialIffLeLam (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀) (a' : ℕ) : ∃ a : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J)
    (W : ResidueGaussianGeometry p.1) [W.IsDense] (T : TowerConstantsImpl W n s.lam s.subringMembership) (j : ℕ), j < n →
    ∀ (B : Box (s.logHeightLeFinrank_2 n C₀ (ex n (j + 1) + 1)) (s.logHeightLeFinrank_2 n C₀ 1)) (δ : ℝ) (yh), SubmoduleSubmoduleConditionCondition T j δ yh →
    ∃ z : W.M.F, IsFixedByStabilizer (pairVariables B.X B.Y) z ∧
      (∀ E₁ E₂, FilterPrimesPrimesCondition s E₁ (lieLeNorm B.X) → FilterPrimesPrimesCondition s E₂ (lieLeNorm B.Y) → dist z (yh E₁ ⊞₂ s.lamIdentity • T.G j E₂) ≤ 4 * δ + 1) ∧
      (δ ≤ s.erImpl a * s.lam → radius (polynomialIff (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) ≤ s.erImpl a * s.lam →
        radius (polynomialIff (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z))) ≤ s.erImpl a * s.lam →
        ∀ E, FilterPrimesPrimesCondition s E (lieLeNorm B.submoduleZMod_5) → dist (projFixedByStabilizer B.submoduleZMod_5 (countableAlgebraicNumbers (toNNRealSubmodule_3 s.subringMembership s.lam) B z)) (T.q j E) ≤ s.erImpl a' * s.lam) := by
  set c := a' + 1
  set b := 2 * c + 1 + 1
  refine ⟨2 * b + 1 + 1, ?_⟩
  filter_upwards [arithmeticSubIff_9 h₀, arithmeticSubIff_10 n C₀, mulLeLam_2 n h₀, lamBound_2, lamBound_31 320 b, lamBound_31 572 c, powBoundInProof_19 17 0 a',
    oneLeLam_2 (2 * b + 1 + 1), antitoneStrictBound, evalEqDep (2 * √(n + 1))] with
    s hp ok sz ⟨ht, htlImpl, _⟩ root algebraMapEqZero_3 last one ⟨_, anti, _⟩ hn p W _ T j hj B δ yh mid
  have hl : 0 < s.lam := by linarith
  have dimInProof : s.lam * (20 * s.lam)⁻¹ = 1 / 20 := by field_simp
  obtain ⟨z, subringInProof_8, isOpenMemTarget, main⟩ := lamLeSubmoduleZMod (ok p) (hp p) hj B (sz p _ _ le_rfl (by unfold ex; omega)) mid
  simp only [mul_assoc 2 s.lam, dimInProof] at isOpenMemTarget main
  refine ⟨z, subringInProof_8, fun E₁ E₂ h₁ h₂ => (isOpenMemTarget E₁ E₂ h₁ h₂).trans (by norm_num), fun hδ hπ hπ' E hE => ?_⟩
  set x := s.erImpl (2 * b + 1 + 1) * s.lam with hx
  have idealQuotient : x ≤ s.erImpl b * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have pointSubmodule_2 : s.erImpl b * s.lam ≤ s.erImpl c * s.lam := mul_le_mul_of_nonneg_right (anti (by omega)) hl.le
  have isSymmOneUnivIdentity : s.erImpl b * s.lam ≤ s.lam * s.t := by
    have : s.erImpl b ≤ 1 := anti (Nat.zero_le b) |>.trans_eq (pow_zero _)
    nlinarith
  have r₁ := root (20 * s.lam * s.t * (x + 3 * (5 * x))) (le_of_eq (by rw [hx]; ring))
  have r₂ := algebraMapEqZero_3 (22 * (s.erImpl b * s.lam) * (4 * (s.lam * s.t) + 22 * (s.erImpl b * s.lam))) (by nlinarith)
  have := main x (5 * x) (22 * (s.erImpl b * s.lam)) (s.lam * s.t) (by linarith) hπ hπ' (by linarith) (by nlinarith) E hE
  have hMulLeMulOfNonnegRightIdentity_24 := mul_le_mul_of_nonneg_right last hl.le
  simp only [pow_zero, mul_one, add_zero] at hMulLeMulOfNonnegRightIdentity_24
  linarith

end ArithmeticProofFramework.ResidueGeometry
