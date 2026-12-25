import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open ArithmeticProofFramework
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (MatrixMvPolynomialMatrixZeroLocus subringInProof IdealIndRenameBindData natDegreeNeEval morGt measurableInProof_4)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials (elimInr)

section mEInProof
variable {B : Type} (P : IdealIndRenameBindData)

private theorem subBound_77 {ω : subringInProof B} (h : ω ∈ P.subringPadicAlgCl) (β : B) :
    P.y ω β - P.Δ ≤ (ω β).2 ∧ (ω β).2 < P.y ω β := by
  simp only [IdealIndRenameBindData.subringPadicAlgCl, IdealIndRenameBindData.subringInProof_49, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  have hvImpl := (h.1 β)
  simp only [IdealIndRenameBindData.y, morGt] at hvImpl ⊢
  constructor <;> linarith [hvImpl.1, hvImpl.2]

private theorem subringInclusion_5 : (P.subringPadicAlgCl : Set (subringInProof B)) ⊆ P.subringInProof_28 := by
  intro ω h
  simp only [IdealIndRenameBindData.subringPadicAlgCl, IdealIndRenameBindData.subringInProof_49, Set.mem_inter_iff, Set.mem_ofPred_eq] at h
  exact fun β => ⟨(h.1 β).1, (h.2 β).1⟩

private theorem measurableSetBound [Finite B] (τ : B → ℝ) (r : ℝ) :
    MeasurableSet {ω : subringInProof B | ∀ β, |P.y ω β - τ β| ≤ r} := by
  have := Fintype.ofFinite B
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun β =>
    measurableSet_le (continuous_abs.measurable.comp
      (((measurable_pi_apply β).comp P.measurableSubring).sub_const _)) measurable_const

end mEInProof

variable {p : ℕ} {ι : Type} [Fintype ι] {dep : ι → ℕ}

private theorem depEqSum_4 (t : elimInr dep → ℕ) : depInProof_31 p 1 t = ∑ β, elimInrDep_5 p t β := by
  simp [depInProof_31]

private theorem cardLeDistBound [Fact p.Prime] [DecidableEq ι] {n : ℕ} {a e σ : ℝ} (scale : DistBoundCondition)
    (S : PrimeDepDepthDepData p dep n a e σ) :
    3 * (Fintype.card (elimInr dep) : ℝ) +
        Fintype.card (elimInr dep) * (distBound_6 (Fintype.card (elimInr dep)) n a e σ).Δ ≤
      e * (distBound_6 (Fintype.card (elimInr dep)) n a e σ).N ∧
    0 ≤ (Fintype.card (elimInr dep) : ℝ) * (distBound_6 (Fintype.card (elimInr dep)) n a e σ).Δ ∧
    (distBound_6 (Fintype.card (elimInr dep)) n a e σ).N ≤ (distBound_6 (Fintype.card (elimInr dep)) n a e σ).R := by
  obtain ⟨h80, -, h2, zModCastHom_3, -, -, hPowEqLeTrans_2, -⟩ := scale _ n a e σ _ S.sizes rfl
  have hb : (1 : ℝ) ≤ Fintype.card (elimInr dep) := by exact_mod_cast S.sizes.blocks
  have hn : (1 : ℝ) ≤ n := by exact_mod_cast S.sizes.order
  have hR : (distBound_6 (Fintype.card (elimInr dep)) n a e σ).R = σ ^ 2 := rfl
  have hΔ : 3 ≤ (distBound_6 (Fintype.card (elimInr dep)) n a e σ).Δ := by linarith
  have hσ : 1 ≤ σ := by nlinarith [one_le_mul_of_one_le_of_one_le hb hn]
  refine ⟨?_, by positivity, ?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left hΔ (by linarith : (0 : ℝ) ≤ Fintype.card (elimInr dep))]
  · rw [hR]
    nlinarith

private theorem cardBound_299 {P : IdealIndRenameBindData} {t : elimInr dep → ℕ} {ω : subringInProof (elimInr dep)} (hO : ω ∈ P.subringInProof_50)
    (hg : ω ∈ P.subringPadicAlgCl) (hω : ∀ β, |P.y ω β - elimInrDep_5 p t β| ≤ 3) :
    P.N - 3 * Fintype.card (elimInr dep) ≤ depInProof_31 p 1 t := by
  obtain ⟨-, aMemB⟩ := hO
  have hsum : P.N ≤ ∑ β, (ω β).2 := by
    rcases aMemB with ⟨β, hβ⟩ | h
    · simp only [IdealIndRenameBindData.subringPadicAlgCl, IdealIndRenameBindData.subringInProof_49, Set.mem_inter_iff, Set.mem_ofPred_eq] at hg
      exact absurd hβ (not_le.2 (hg.1 β).2)
    · exact h
  have key : ∑ β, ((ω β).2 - 3) ≤ ∑ β, elimInrDep_5 p t β := Finset.sum_le_sum fun β _ => by
    linarith [(subBound_77 P hg β).2, (abs_le.1 (hω β)).2]
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
  rw [depEqSum_4]
  linarith

theorem scaleDep : LiftConditionCondition_27 := by
  intro scale p _ ι _ _ dep n a e σ S
  obtain ⟨hMatrixBound, hSize_8, realInProof_33⟩ := cardLeDistBound scale S
  have he := S.sizes.completionIdentity.1
  set P := distBound_6 (Fintype.card (elimInr dep)) n a e σ
  have hO : ∀ {t : elimInr dep → ℕ} {ω : subringInProof (elimInr dep)}, ω ∈ P.subringInProof_50 → ω ∈ P.subringPadicAlgCl →
      (∀ β, |P.y ω β - elimInrDep_5 p t β| ≤ 3) → (1 - e) * P.N ≤ depInProof_31 p 1 t :=
    fun hO hg hω => by linarith [cardBound_299 (p := p) hO hg hω]
  have primeCondition_23 := P.measurableSetSubring (B := elimInr dep)
  have hAintInProof := P.measurableSetSubring_3 (B := elimInr dep)
  have hRLeG := P.measurableSetSubring_2 (B := elimInr dep)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine S.X.C.cellBound (primeCondition_23.diff hRLeG) hAintInProof
      (LE.le.eventuallySubset fun ω ⟨hM, hg⟩ => ⟨hM, ?_⟩)
    by_contra hO'
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_exists, not_le] at hO'
    refine hg ⟨fun β => ⟨(hM β).1, hO'.1 β⟩, fun β => ⟨(hM β).2, ?_⟩⟩
    have := Finset.single_le_sum (f := fun β => (ω β).2) (fun β _ => (hM β).2) (Finset.mem_univ β)
    linarith [hO'.2]
  · exact S.X.C.cellBound hAintInProof primeCondition_23
      (LE.le.eventuallySubset Set.inter_subset_left)
  · refine S.Z.G.coordLeWithZero fun t ht => (S.Z.L.le_lift t).trans (S.Z.L.mono ?_)
    refine S.X.C.cellBound (hRLeG.inter (measurableSetBound _ _ _)) hAintInProof
      (LE.le.eventuallySubset fun ω ⟨hg, hω⟩ => ⟨subringInclusion_5 _ hg, .inr ?_⟩)
    have key : ∑ β, (elimInrDep_5 p t β - (3 + P.Δ)) ≤ ∑ β, (ω β).2 :=
      Finset.sum_le_sum fun β _ => by
        linarith [(subBound_77 _ hg β).1, (abs_le.1 (hω β)).1]
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
    have ht' : (1 + e) * P.N ≤ ∑ β, elimInrDep_5 p t β := by
      simpa [depEqSum_4] using ht
    change P.N ≤ ∑ β, (ω β).2
    nlinarith
  · exact (S.Z.L.lift_le _ hAintInProof).trans
      (S.Z.G.sBoundSubLe fun t ⟨ω, ⟨hO', hg⟩, hω⟩ _ => hO hO' hg hω)
  · intro w γ hw
    have hlinImpl : MeasurableSet {ω : subringInProof (elimInr dep) | γ * P.N ≤ natDegreeNeEval 0 (fun β => w β.1.1) ω} :=
      measurableSet_le measurable_const (measurableInProof_4 _ _)
    have hMulEqAlgebraMap : sizeZMod S.X.toMatrixMvPolynomialMatrixZeroLocus P (.c w γ) =
        S.X.C.cell (P.subringInProof_28 ∩ {ω | γ * P.N ≤ natDegreeNeEval 0 (fun β => w β.1.1) ω} ∪ P.subringInProof_50) := by
      rw [sizeZMod, S.X.oneIdentity_7, MatrixMvPolynomialMatrixZeroLocus.M, MatrixMvPolynomialMatrixZeroLocus.idealMvPowerSeries, ← S.X.C.hCellIdentity _ _ primeCondition_23 hlinImpl,
        ← S.X.C.hCellIdentity_2 _ _ (primeCondition_23.inter hlinImpl) hAintInProof]
    rw [hMulEqAlgebraMap]
    refine (S.Z.L.lift_le _ ((primeCondition_23.inter hlinImpl).union hAintInProof)).trans
      (S.Z.G.sBoundSubLe fun t ⟨ω, ⟨hE, hg⟩, hω⟩ _ => ?_)
    rcases hE with ⟨-, hγ⟩ | hO'
    · refine .inl ?_
      simp only [Set.mem_ofPred_eq, natDegreeNeEval, Pi.zero_apply, NNReal.coe_zero, zero_mul, zero_add] at hγ
      have key : ∑ β, ((w β.1.1 : ℝ) * (ω β).2 - 3) ≤ ∑ β, (w β.1.1 : ℝ) * elimInrDep_5 p t β :=
        Finset.sum_le_sum fun β _ => by
          have h0 : (0 : ℝ) ≤ w β.1.1 := (w β.1.1).2
          have h1 : (w β.1.1 : ℝ) ≤ 1 := by exact_mod_cast hw β.1.1
          have hc : (ω β).2 - 3 ≤ elimInrDep_5 p t β := by
            linarith [(subBound_77 _ hg β).2, (abs_le.1 (hω β)).2]
          nlinarith [mul_le_mul_of_nonneg_left hc h0]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at key
      change _ ≤ depInProof_31 p (fun l => (w l : ℝ)) t
      simp only [depInProof_31]
      nlinarith
    · exact .inr (hO hO' hg hω)

end Arithmetic.AbcPolynomialMethod
