module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.Matrix
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.Injective
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.UnipotentAveraging.MulLeLam

@[expose] public section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
open RadialMetricAction ExpectSumCommExpectConstTheory

variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}

structure RankFuncCarrier (d : ArakelovDegree A) (C₀ : ℕ) (s : Sc) (y G : A.M.F) (R D : ℝ) (r : ℕ) (z₀ : A.M.F) : Prop where
  low : R + 3 * s.lam * s.t ≤ r * s.polynomialMvPolynomial 16
  high : (r : ℝ) * s.polynomialMvPolynomial 16 ≤ R + 3 * s.lam * s.t + s.tiImpl 16
  fin : A.IsFiniteStepGenerated z₀
  cellInProof : StepStepConditionCondition z₀ (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16)
  ht : d.D z₀ ≤ D
  mean : |z₀.firstMoment| ≤ 2 * s.tiImpl 16
  isOpenMemTarget : dist z₀ (y ⊞₂ hiN s.subringMembership s.lam • G) ≤ 3 * s.tiImpl 16
  red : EvalGtNcardCondition (s.tiImpl 16) fun p : submoduleInProof_12 C₀ s.J =>
    dist (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 y ⊞₂ hiN s.subringMembership s.lam • A.reduceFiltration p.1 G) ≤ 3 * s.tiImpl 16

theorem IsRat.rNonneg {y : A.M.F} {R D : ℝ} (h : IsRat d y R D) : 0 ≤ R :=
  (valueNonneg y).trans (h.range.filterLeB A.mass).1

theorem dLeLam (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C₁ : ℕ, ∀ᶠ s : Sc in subIff_2, ∀ (y G : A.M.F) (R D : ℝ),
    IsRat d y R D → IsRat d G (s.t + 1) (s.lam ^ c) → R ≤ s.lam ^ 3 → D ≤ s.J →
    ∃ r z₀, RankFuncCarrier d C₀ s y G R (D + s.lam ^ C₁) r z₀ := by
  obtain ⟨C', box⟩ := isRatBound hA h₀ 16
  refine ⟨c + C' + 2, ?_⟩
  filter_upwards [box, evalEqDep 5, aevalIdentity_9 2 1, cLeLam 4, lamBound 2 (c + 1), cBound 1, antitoneStrictBound]
    with s box ht hl boxAnti hJImpl hJ₁ anti y G R D hy hG hR hD
  have l₁ : 1 ≤ s.lam := by linarith
  have ϱ := arithmeticLeLam (zero_le_one.trans l₁) (by linarith)
  have finrankEqSubmodule : ∀ {a b : ℕ}, a ≤ b → s.lam ^ a ≤ s.lam ^ b := fun h => pow_le_pow_right₀ l₁ h
  have submoduleMvPolynomial : s.J ≤ s.J ^ 3 := le_self_pow₀ hJ₁ (by norm_num)
  have range : (hiN s.subringMembership s.lam : ℝ) * (s.t + 1) ≤ 2 * s.lam * (s.t + 1) := by gcongr
  have expIdentity : 2 * s.lam * (s.t + 1) ≤ s.lam ^ 3 :=
    calc 2 * s.lam * (s.t + 1) ≤ 2 * s.lam * s.lam := by gcongr; linarith
      _ ≤ s.lam * s.lam * s.lam := by gcongr; linarith
      _ = s.lam ^ 3 := by ring
  have height : (hiN s.subringMembership s.lam : ℝ) * s.lam ^ c ≤ 2 * s.lam ^ (c + 1) := by
    rw [pow_succ', ← mul_assoc]
    gcongr
  obtain ⟨w, hw, isOpenMemTarget, red⟩ := box y _ R _ D _ hy (hG.smul hA (hiN s.subringMembership s.lam)) (hR.trans (finrankEqSubmodule (by norm_num)))
    (range.trans (expIdentity.trans (finrankEqSubmodule (by norm_num)))) (hD.trans submoduleMvPolynomial) (height.trans (hJImpl.trans submoduleMvPolynomial))
  have pos : 0 < s.tiImpl 16 := anti.2.2.1 16
  have one : s.tiImpl 16 ≤ 1 := anti.2.2.2 (Nat.zero_le 16)
  have R₀ := IsRat.rNonneg hy
  have top : 0 ≤ R + 3 * s.lam * s.t := by positivity
  set r := ⌈(R + 3 * s.lam * s.t) / s.tiImpl 16⌉₊
  have low : R + 3 * s.lam * s.t ≤ r * s.tiImpl 16 := (div_le_iff₀ pos).1 (Nat.le_ceil _)
  have high : (r : ℝ) * s.tiImpl 16 ≤ R + 3 * s.lam * s.t + s.tiImpl 16 := by
    have := mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (div_nonneg top pos.le)).le pos.le
    rwa [add_mul, div_mul_cancel₀ _ pos.ne', one_mul] at this
  obtain ⟨z₀, fin, cellInProof, ht', totalDegreeEqElim, mean⟩ := hw.inlBound hA pos (R' := r * s.tiImpl 16) (by nlinarith)
  rw [← lamIdentity_5 (zero_le_one.trans l₁)] at low cellInProof
  refine ⟨r, z₀, low, (lamIdentity_5 (zero_le_one.trans l₁) 16).symm ▸ high, fin, cellInProof, ht'.trans ?_, mean, ?_,
    red.mono le_rfl fun p hp => ?_⟩
  · have : s.lam ^ (c + C' + 1) * 4 ≤ s.lam ^ (c + C' + 2) := by rw [pow_succ _ (c + C' + 1)]; gcongr
    linarith [finrankEqSubmodule (show c + 1 ≤ c + C' + 1 by omega), finrankEqSubmodule (show C' ≤ c + C' + 1 by omega),
      pow_nonneg (zero_le_one.trans l₁) C']
  · linarith [dist_triangle z₀ w (y ⊞₂ hiN s.subringMembership s.lam • G)]
  · rw [ArithmeticGaussianGeometry.resIdentity] at hp
    linarith [dist_triangle (A.reduceFiltration p.1 z₀) (A.reduceFiltration p.1 w) (A.reduceFiltration p.1 y ⊞₂ hiN s.subringMembership s.lam • A.reduceFiltration p.1 G),
      distBound_3 p.1 z₀ w]

theorem injectiveBound (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in subIff_2, ∀ (r : ℕ) (z₀ : A.M.F)
    (g : Fin (s.boxSubmoduleZMod C₀ + 1) → mixedRenamingGroup) (σ : Fin (2 * r) → Fin (s.boxSubmoduleZMod C₀ + 1)), A.IsFiniteStepGenerated z₀ →
    StepStepConditionCondition z₀ (s.polynomialMvPolynomial 16) (r * s.polynomialMvPolynomial 16) → (r : ℝ) * s.polynomialMvPolynomial 16 ≤ s.lam ^ 4 → d.D z₀ ≤ s.J ^ 2 →
    Function.Injective (boxSubmoduleZMod_2 ℚ ∘ σ) →
    A.IsFiniteStepGenerated (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => g i • z₀) σ 0) ∧
    d.D (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => g i • z₀) σ 0) ≤ d.D z₀ + s.lam ^ 42 ∧
    EvalGtNcardCondition (s.tiImpl 21) fun p : submoduleInProof_12 C₀ s.J => Function.Injective (boxSubmoduleZMod_2 (AlgebraicClosureZMod p.1) ∘ σ) → ∀ x : ℕ,
      (∀ v, (x : AlgebraicClosureZMod p.1) ≠ boxSubmoduleZMod_2 _ (σ v)) →
      dist (A.reduceFiltration p.1 (injectiveData A.mass (boxSubmoduleZMod_2 ℚ) (s.polynomialMvPolynomial 16) r (fun i => g i • z₀) σ x))
        (injectiveData (A.res p.1).mass (boxSubmoduleZMod_2 _) (s.polynomialMvPolynomial 16) r (fun i => g i • A.reduceFiltration p.1 z₀) σ x) ≤ s.tiImpl 21 := by
  filter_upwards [sumLeData hA h₀ 21, mulLeLam_2 h₀, cLeLam 2, cLeLam (4 * C), lamBound 1 16, cBound 1, antitoneStrictBound]
    with s fib sizes hl hC hJImpl hJ₁ anti r z₀ g σ fin cellInProof hr hD h
  obtain ⟨count, log, -, -⟩ := sizes r hr
  have l₀ : 0 < s.lam := by linarith
  have pos : 0 < s.polynomialMvPolynomial 16 := by rw [← NNReal.coe_pos, lamIdentity_5 l₀.le]; exact anti.2.2.1 16
  have one : (s.polynomialMvPolynomial 16 : ℝ) ≤ 1 := by rw [lamIdentity_5 l₀.le]; exact anti.2.2.2 (Nat.zero_le 16)
  obtain ⟨powLeAck, ht⟩ := injectiveDataLeLog g hA pos fin cellInProof h
  refine ⟨powLeAck, ht.trans (add_le_add_right ?_ _), ?_⟩
  · have C₀ := hA.nonneg
    calc _ ≤ s.polynomialMvPolynomial 16 * (C * (2 * r) ^ 2 * s.lam) := by gcongr
      _ ≤ 1 * (C * (2 * s.lam ^ 20) ^ 2 * s.lam) := by gcongr
      _ = 4 * C * s.lam ^ 41 := by ring
      _ ≤ s.lam * s.lam ^ 41 := by gcongr
      _ = s.lam ^ 42 := by ring
  obtain ⟨h₁, h₂⟩ := labIdentity_3 g (σ := σ) hA pos fin cellInProof
  obtain ⟨E, hE, hH, hg⟩ := dataIdentity h h₁
  have dEqAdd : E.sumR = 2 * r := by simp [hE, BinaryForms.Data.sumR, dataInProof_2]
  have sum : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := by
    have e : ∑ v, d.D (E.z v) = d.D z₀ * s.lam ^ 16 := by
      have inv : (s.polynomialMvPolynomial 16 : ℝ) * s.lam ^ 16 = 1 := by rw [lamIdentity_5 l₀.le]; exact lamIdentity_8 l₀ 0 16
      rw [← h₂, mul_right_comm, inv, one_mul, hE]
      rfl
    calc _ = d.D z₀ * s.lam ^ 16 := e
      _ ≤ s.J ^ 2 * s.J := by gcongr; linarith
      _ ≤ s.J ^ 4 := by rw [← pow_succ]; exact pow_le_pow_right₀ hJ₁ (by norm_num)
  refine (fib E ?_ ?_ sum).mono le_rfl fun p hp h' x hx => (distLeMul_18 g p.1 h h' hE hg hp x hx).trans ?_
  · rw [dEqAdd, pow_succ']
    push_cast
    gcongr
  · rw [dEqAdd, hH]
    push_cast
    exact log.trans (le_self_pow₀ (by linarith) (by norm_num))
  · exact mul_le_of_le_one_left (anti.2.2.1 21).le one

theorem injectiveDataMass {K ι : Type} [Field K] [Infinite K] [Fintype ι] [Nonempty ι] {W : GaussianGeometry K} (ν : ι → K)
    (ϑ : ℝ≥0) (r : ℕ) (g : ι → mixedRenamingGroup) (z₀ : W.M.F) (σ : Fin (2 * r) → ι) :
    let ξ := injectiveData W.mass ν ϑ r (fun i => g i • z₀) σ
    (𝔼 i, dist (g i • z₀) (ξ (ν i)) ^ 2) =
      radius z₀ ^ 2 - radius (ξ 0) ^ 2 + 2 * (radius (ξ 0) ^ 2 - 𝔼 i, conePairing (g i • z₀) (ξ (ν i))) := by
  intro ξ
  have term : ∀ i, dist (g i • z₀) (ξ (ν i)) ^ 2 = radius z₀ ^ 2 + radius (ξ 0) ^ 2 - 2 * conePairing (g i • z₀) (ξ (ν i)) :=
    fun i => by rw [integrableOnEqIoi, ← matrixEqPow (g i • z₀), matrixIdentity_11, matrixEqPow, injectiveDataIdentity_2 W.mass σ (ν i) 0]
  simp only [term, Finset.expect_sub_distrib, ← Finset.mul_expect, Fintype.expect_const]
  ring

theorem distBound_56 (P : Nat.Primes) {m k : ℕ} (hk : 8 * k ≤ (P : ℕ)) (hm : 4 * (P : ℕ) ≤ m + 1) {g : ℕ → mixedRenamingGroup}
    (hg : ∀ v v', g (v + v') = g v * g v') (z₀ : A.M.F) (ξ : ℚ → A.M.F) (finiteIndexInProof : AlgebraicClosureZMod P → (A.res P).M.F)
    (c : Fin k → AlgebraicClosureZMod P) {δ : ℝ} (h : ∀ x : ℕ, (∀ v, (x : AlgebraicClosureZMod P) ≠ c v) → dist (A.reduceFiltration P (ξ x)) (finiteIndexInProof x) ≤ δ) :
    dist (g P • A.reduceFiltration P z₀) (A.reduceFiltration P z₀) ≤
      3 * √(𝔼 i : Fin (m + 1), dist (g (i + 1) • z₀) (ξ (boxSubmoduleZMod_2 ℚ i)) ^ 2) + 2 * δ := by
  obtain ⟨i, i', off, e, sum⟩ := addEqPow_4 (K := AlgebraicClosureZMod P) P P.2.pos hk hm c
    fun i => dist (g (i + 1) • z₀) (ξ (boxSubmoduleZMod_2 ℚ i))
  have statement_eq_proof_type : (((i' : ℕ) + 1 : ℕ) : AlgebraicClosureZMod P) = (((i : ℕ) + 1 : ℕ) : AlgebraicClosureZMod P) := by
    rw [e, add_right_comm, Nat.cast_add _ (P : ℕ), CharP.cast_eq_zero (AlgebraicClosureZMod P) P, add_zero]
  have h₁ : dist (A.reduceFiltration P (ξ (boxSubmoduleZMod_2 ℚ i))) (finiteIndexInProof _) ≤ δ := h _ off
  have h₂ : dist (A.reduceFiltration P (ξ (boxSubmoduleZMod_2 ℚ i'))) (finiteIndexInProof _) ≤ δ := h _ (statement_eq_proof_type ▸ off)
  have d₁ := distBound_3 P (ξ (boxSubmoduleZMod_2 ℚ i)) (g (i + 1) • z₀)
  have d₂ := distBound_3 P (g (i' + 1) • z₀) (ξ (boxSubmoduleZMod_2 ℚ i'))
  have shift : dist (g (i' + 1) • A.reduceFiltration P z₀) (g (i + 1) • A.reduceFiltration P z₀) = dist (g P • A.reduceFiltration P z₀) (A.reduceFiltration P z₀) := by
    rw [e, add_right_comm, hg, mul_smul, _root_.dist_smul]
  rw [statement_eq_proof_type] at h₂
  rw [resIdentity_7, dist_comm (ξ _)] at d₁
  rw [resIdentity_7] at d₂
  have t₁ := dist_triangle4 (g (i' + 1) • A.reduceFiltration P z₀) (A.reduceFiltration P (ξ (boxSubmoduleZMod_2 ℚ i'))) (finiteIndexInProof ((i : ℕ) + 1 : ℕ))
    (g (i + 1) • A.reduceFiltration P z₀)
  have t₂ := dist_triangle_left (finiteIndexInProof ((i : ℕ) + 1 : ℕ)) (g (i + 1) • A.reduceFiltration P z₀) (A.reduceFiltration P (ξ (boxSubmoduleZMod_2 ℚ i)))
  linarith

end ArithmeticProofFramework.ResidueGeometry.MatrixTranslateIsSymmPhaseCases
