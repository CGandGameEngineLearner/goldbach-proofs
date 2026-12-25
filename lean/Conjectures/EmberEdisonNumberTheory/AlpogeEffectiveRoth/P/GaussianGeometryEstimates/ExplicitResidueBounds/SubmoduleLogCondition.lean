import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryEstimates.ExplicitResidueBounds.SubmoduleSubringCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.ExpIsUnitCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.MultiPrimeLifting.CardCondition

open scoped NNReal BigOperators

noncomputable section

namespace ExplicitBounds.TranslationMassTheory

open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits RadialMetricAction ExplicitBounds.SubalgebraDifferentiableOnCondition

variable {A : ArithmeticGaussianGeometry} {σ : Type} [DecidableEq σ] {Z : σ → submoduleInProof_63} {α γ : σ} {y : A.M.F}
  {ρ k H : ℕ} {N : Fin k → ℤ} {π' : ℝ}

private theorem sumEqMul_18 (d : ArakelovDegree A) (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') :
    ∑ v, d.D (F.dataExtIff.z v) = k * d.D y := by
  have h v : d.D (F.dataExtIff.z v) = d.D y := by
    have e := d.actNatAbsEq (F.translation v)⁻¹ (F.dataExtIff.fin v)
    rw [F.hTranslationIdentity] at e ⊢
    rw [show A.toGaussianGeometry.actFiltration (F.translation v)⁻¹ (F.translation v • y) = y from
      inv_smul_smul (F.translation v) y] at e
    exact e.symm
  simp [h]

private theorem mulIdentity_1296 (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') :
    (F.dataExtIff.sumR : ℝ) = k * ρ := by
  change ((∑ v, F.dataExtIff.R v : ℕ) : ℝ) = _
  simp [F.arrIdentityIdentity]

private theorem maxLeExp_7 {s : ℤ × ℤ} {T : ℝ} (hs : s.2 ≠ 0)
    (hT : ht s + Real.log (H + 1) ≤ T) :
    ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| ≤ Real.exp T := by
  have hpos : (0 : ℝ) < (max s.1.natAbs s.2.natAbs : ℕ) := by
    exact_mod_cast lt_max_of_lt_right (Int.natAbs_pos.2 hs)
  calc ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| = Real.exp (ht s + Real.log (H + 1)) := by
        rw [Real.exp_add, Real.exp_log (by positivity), ht, Real.exp_log hpos]
        push_cast [Nat.cast_max, Nat.cast_natAbs, Int.cast_abs]
        ring
    _ ≤ Real.exp T := Real.exp_le_exp.2 hT

def SubmoduleLogCondition : Prop :=
  ∀ {A : ArithmeticGaussianGeometry} {σ : Type} [Fintype σ] [DecidableEq σ] {Z : σ → submoduleInProof_63} {α γ : σ} {y : A.M.F}
      {ρ k H : ℕ}
    {N : Fin k → ℤ} {π' : ℝ} (F : SubmoduleTranslationSubgroupEquiv Z α γ y ρ k N H π') {d : ArakelovDegree A} {n : ℕ}
        (S : RootAckPrimesLogSizesData d n) (s : ℤ × ℤ) (T : ℝ),
    F.NatAbsMinCondition s → 2 * H < S.naturalInProof_17 → ht s + Real.log (H + 1) ≤ T →
    S.PrimesCardCondition_2 (4 * (k * ρ) * F.rootAckLog S / S.η + 2 * (k + 1) * T) fun P =>
      ¬ ((P : ℕ) : ℤ) ∣ s.2 ∧ Function.Injective (fun v => (N v : ZMod P)) ∧
      (∀ v, ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0) ∧
      dist (A.reduceFiltration P (F.subringInProof_68 s))
          (evalIdentity_7 (K := AlgebraicClosure (ZMod P)) P (fun v => onePointAlgebraicClosure (N v : ZMod P))
        (fun v => A.reduceFiltration P (F.dataExtIff.z v)) (onePointAlgebraicClosure ((s.1 : ZMod P) / s.2))) ≤ √(4 * (k * ρ) * S.η)

theorem elimNodeEval : SubmoduleLogCondition := by
  rintro A σ _ _ Z α γ y ρ k H N π' F d n S s T ⟨-, hs₂, elimNode⟩ hH hT
  obtain ⟨evalInProof_2, evalNonnegInProof, hEvalEvalNonneg, completionIdentity⟩ := S.finrankFinrankPos_2.goodReduction F.dataExtIff
  have hCardLeR := mulIdentity_1296 F
  have hbound := maxLeExp_7 hs₂ hT
  have hExpEqBy_82 : |((s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    nlinarith [le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|, abs_nonneg (s.2 : ℝ)]
  have hExpEqBy_33 v : |((s.1 - N v * s.2 : ℤ) : ℝ)| ≤ Real.exp T := by
    have hN : |((N v : ℤ) : ℝ)| ≤ H := by exact_mod_cast F.abs_le v
    have h₁ := le_max_left |(s.1 : ℝ)| |(s.2 : ℝ)|
    have h₂ := le_max_right |(s.1 : ℝ)| |(s.2 : ℝ)|
    push_cast
    calc |(s.1 : ℝ) - N v * s.2| ≤ |(s.1 : ℝ)| + |((N v : ℤ) : ℝ)| * |(s.2 : ℝ)| := by
          rw [← abs_mul]; exact abs_sub _ _
      _ ≤ ((H : ℝ) + 1) * max |(s.1 : ℝ)| |(s.2 : ℝ)| := by
          nlinarith [abs_nonneg ((N v : ℤ) : ℝ), abs_nonneg (s.2 : ℝ)]
      _ ≤ Real.exp T := hbound
  obtain ⟨B₁, hB₁, h₁⟩ := filterNotLt S evalInProof_2 (2 * (k * ρ) * F.rootAckLog S) S.η evalNonnegInProof
    S.hValuePos_2 fun t => (hEvalEvalNonneg t).trans_eq <| by
      rw [hCardLeR, sumEqMul_18, F.diteEqLeftConstEq, SubmoduleTranslationSubgroupEquiv.rootAckLog]
  obtain ⟨B₂, hB₂, h₂⟩ := filterPrimes_4 S s.2 T hs₂ (by exact_mod_cast hExpEqBy_82)
  obtain ⟨B₃, hEncardLePow, h₃⟩ := biUnionMemBiUnion S Finset.univ (2 * T) _ fun v _ =>
    filterPrimes_4 S (s.1 - N v * s.2) T (sub_ne_zero.2 (elimNode v)) (by exact_mod_cast hExpEqBy_33 v)
  refine ⟨B₁ ∪ B₂ ∪ B₃, ?_, fun P hP hB => ?_⟩
  · rw [Finset.card_univ, Fintype.card_fin] at hEncardLePow
    have hcard : ((B₁ ∪ B₂ ∪ B₃).card : ℝ) ≤ B₁.card + B₂.card + B₃.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    calc ((B₁ ∪ B₂ ∪ B₃).card : ℝ)
        ≤ 2 * (2 * (k * ρ) * F.rootAckLog S) / S.η + 2 * T + k * (2 * T) := by linarith
      _ = _ := by ring
  simp only [Finset.mem_union, not_or] at hB
  obtain ⟨⟨hP₁, hP₂⟩, hP₃⟩ := hB
  have hexc := h₁ P hP hP₁
  obtain ⟨hdvd, -⟩ := h₂ P hP hP₂
  have hunit : ((s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    hdvd ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hZModDistinct_11 v : ((s.1 - N v * s.2 : ℤ) : ZMod P) ≠ 0 := fun e =>
    (h₃ P hP hP₃ v (Finset.mem_univ _)).1 ((ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 e)
  have hinj : Function.Injective fun v => (N v : ZMod P) := by
    intro v w e
    have hdvd := (ZMod.intCast_eq_intCast_iff_dvd_sub (N v) (N w) P).1 e
    have hPowIdentity_31 := (S.hLogBound_17 P hP).1
    obtain ⟨a₁, a₂⟩ := abs_le.1 (F.abs_le v)
    obtain ⟨b₁, b₂⟩ := abs_le.1 (F.abs_le w)
    exact F.injective (Int.eq_of_sub_eq_zero
      (Int.eq_zero_of_abs_lt_dvd hdvd (abs_lt.2 ⟨by omega, by omega⟩))).symm
  have isOpenMemTarget := PrimesMassTheory.distRes F.dataExtIff F.hEqInProof_27 P (b := 4 * (k * ρ) * S.η)
    (fun E' hred hoff => ((completionIdentity P E' hred).2 s hoff).trans <| by rw [hCardLeR]; gcongr) hinj hunit
    hZModDistinct_11
  exact ⟨hdvd, hinj, hZModDistinct_11, Real.le_sqrt_of_sq_le isOpenMemTarget⟩

end ExplicitBounds.TranslationMassTheory
