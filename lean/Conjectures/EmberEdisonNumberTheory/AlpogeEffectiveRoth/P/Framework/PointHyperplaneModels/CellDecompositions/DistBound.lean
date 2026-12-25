module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.SubCardStep
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.MatrixIdentity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K} {p : ℕ} [Fact p.Prime] [CharP K p] [PerfectRing K p]

theorem distIdentity_151 {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] {x : L2Filtration L} {y : L2Filtration L'} (h : x.rankMeasure = y.rankMeasure) (A : ℝ≥0) :
    dist x (x.truncate A) = dist y (y.truncate A) := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, L2Filtration.distEqMax, L2Filtration.distEqMax, h]

theorem stepBoundInProof_56 (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (R : ℕ) (u : M.toSubmoduleSystem.subalgebraEnd)
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).subInProof_3 u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((dataOfPoints T z R).saturatedFiltration.step a).b q).subInProof_3 u ≤ ((dataOfPoints T z R).saturatedFiltration.step a).b q := by
  refine (stepDistinct _ u fun v b => ?_).2.1 _ q
  simp only [dataOfPoints, roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity]
  split_ifs
  · exact le_top
  · exact hu _ (T.equivFin.symm v).2 _
  · exact iffSubEnd.1 fun _ hx =>
      SubmoduleSystem.Sub.subIff_3.2 (funext fun i => by rw [SubmoduleSystem.Sub.subIff_3.1 hx]; exact map_zero _)
theorem valuationBoundBound_4 (T : Finset (OnePoint K)) (z : OnePoint K → M.F) (f : ℕ) (u : M.toSubmoduleSystem.subalgebraEnd)
    (hu : ∀ v ∈ T, ∀ a, ((z v).step a).subInProof_3 u ≤ (z v).step a) (a : ℝ) (q : ℕ) :
    (((frobeniusData (Frobenius.ofPerfectRing K p) T z f).saturatedFiltration.step a).b q).subInProof_3 u ≤ ((frobeniusData (Frobenius.ofPerfectRing K p) T z f).saturatedFiltration.step a).b q := by
  refine stepBoundInProof_56 _ _ _ u (fun v hvImpl b => ?_) a q
  simp only [Finset.mem_image] at hvImpl
  obtain ⟨w, hw, rfl⟩ := hvImpl
  rw [Frobenius.sIdentity_5, L2Filtration.stepBoundInProof ((Frobenius.ofPerfectRing K p).starPos f).ne']
  exact hu w hw _

theorem distBound_151 (hM : M.mass = 1) {α α' : M.F} (h : L2Filtration.IsOpposite α α') (ϱ f : ℕ) (b : SaturatedFiltration M) {t : ℝ≥0} (ht : t ≠ 0)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ j in atTop, ∀ (e c : BinaryForms.TopIntSmulSubData M) (τ : ℤ → ℝ), (∀ m, τ m ∈ Set.Ico (0 : ℝ) 1) →
      (∀ u : M.toSubmoduleSystem.subalgebraEnd, (∀ S, L2Filtration.PairingsCancelAt e.z e.z' S → S.subInProof_3 u ≤ S) →
        ∀ a q, ((b.step a).b q).subInProof_3 u ≤ (b.step a).b q) →
      L2Filtration.PairingsCancelOnSteps e.z e.z' α → L2Filtration.PairingsCancelOnSteps e.z e.z' α' → SupportMonomialComapBoundStepStep e c (fun m => supportMonomial_3 p h j (τ m) ϱ) → ∀ᶠ j' in atTop,
        dist (submonoidEnd.subInProof_12 (t • b.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) j' (0 : K) (supportMonomial_3 p h j' 0 ϱ))
          ((supportMonomial_3 p h j' 0 ϱ).valueNonnegPolynomialLe.mapFiltration (submonoidEnd.subInProof_12 (t • b.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f) j (0 : K) c)) ≤ ε := by
  obtain ⟨A, hA⟩ := ((L2Filtration.tendstoGtDist_2 (t • b.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f)).eventually_le_const
    (show 0 < ε / 4 by positivity)).exists
  have hη : 0 < ε / (4 * (A + 1)) := by positivity
  have := b.fin.to_subtype
  have all := eventually_all.2 fun X : Set.range b.step =>
    submonoidEndBound_2 (p := p) h ϱ f (X := X) (X.2.elim fun a ha => ha ▸ b.deg a) (pow_pos hη 2)
  filter_upwards [all] with j hj e c τ hτ hb h₁ h₂ hc
  have all' := eventually_all.2 fun X : Set.range b.step =>
    hj X e c τ hτ (fun u hu => X.2.elim fun a ha => ha ▸ hb u hu a) h₁ h₂ hc
  filter_upwards [all'] with j' hj'
  refine (distBound_138 hM (η := (ε / (4 * (A + 1))) ^ 2) (fun a => ?_) A).trans ?_
  · have step : (t • b.submonoidEnd_3 (Frobenius.ofPerfectRing K p) f).step a = submonoidEnd_2.gen _ f (b.step (a / t)) (b.deg _) := L2Filtration.stepBoundInProof ht _ a
    have := hj' ⟨_, a / t, rfl⟩
    rw [← step] at this
    exact this
  · rw [distIdentity_151 (submonoidEnd.matrixIdentityMatrixEq_2 ..),
      distIdentity_151 (x := FiniteMassSubmoduleSystem.LaxHom.mapFiltration ..) ((L2Filtration.stepIdentityEq ..).trans (submonoidEnd.matrixIdentityMatrixEq_2 ..)),
      Real.sqrt_sq hη.le]
    have : 2 * (A : ℝ) * (ε / (4 * (A + 1))) ≤ ε / 2 := by
      rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]; nlinarith
    simp only [NNReal.coe_natCast]
    linarith
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
