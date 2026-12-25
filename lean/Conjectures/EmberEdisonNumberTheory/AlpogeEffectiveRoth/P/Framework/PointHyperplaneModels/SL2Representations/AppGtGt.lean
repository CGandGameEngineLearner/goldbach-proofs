module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepIciData
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ProjectiveLineConfigurations.TendstoNhdsUniqueHEGt
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.TendstoIdentity

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 BinaryForms
variable {K : Type} [Field K] [Infinite K] {M : FiniteMassSubmoduleSystem.{0} K}
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p]
variable (N : Finset (OnePoint K)) (z z' : OnePoint K → OneCoordFiltration M) (s : OnePoint K)
theorem matrixBound_185 {V : OneCoordFiltration M} (h : conePairing V (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing V (z v)) (a : ℝ) :
    conePairing (L2Filtration.ofLatticeElement (V.step a)) (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement (V.step a)) (z v) :=
  L2Filtration.matrixBound_80 N (fun _ => PerfectRingLaxTheory.matrixBound_63 p N z s _) (sumIdentity_12 p N z s) h a
theorem stepConditionIdentity_7 (C : M.SubAntiAntitoneCastSuccLeSuccData)
    (h : ∀ j, conePairing (L2Filtration.ofLatticeElement (C.c j)) (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing (L2Filtration.ofLatticeElement (C.c j)) (z v)) :
    C.stepCondition_4 (frobeniusLimit p N z s) = frobeniusLimit p N (fun v => C.stepCondition_4 (z v)) s := by
  obtain ⟨ρ, hρ⟩ := castSuccIffApp C
  refine L2Filtration.xEqY_5 (PerfectRingLaxTheory.stepBoundInProof_31 p N z s _ ρ _ hρ (fun j => h _) _ fun _ _ => rfl) ?_
  have mean : ∀ x, (C.stepCondition_4 x).firstMoment = x.firstMoment := fun x => L2Filtration.measurableSndEq _ _ _ x
  simp only [sumIdentity_12, mean, le_refl]
theorem distBound_143 {ε : ℝ} (hε : 0 < ε) : ∃ δ > 0, ∀ O : OneCoordSub M, FiniteMassSubmoduleSystem.rank O ≤ δ →
    dist (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ O le_top (z v)) s) (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N z s)) ≤ ε := by
  obtain ⟨A, hA⟩ := PerfectRingLaxTheory.distBound_29 N z (show 0 < ε / 4 by positivity)
  obtain ⟨w, hw⟩ : ∃ w : OnePoint K → OneCoordFiltration M, w = fun v => (z v).truncate A := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = 2 * (N.card * A) * (2 * ∑ v ∈ N, radius (w v)) := ⟨_, rfl⟩
  have constantZeroImpl : 0 ≤ B := hB ▸ mul_nonneg (by positivity) (mul_nonneg two_pos.le (Finset.sum_nonneg fun _ _ => valueNonneg _))
  refine ⟨((ε / 2) ^ 2 / (B + 1)) ^ 2, by positivity, fun O hO => ?_⟩
  have tail : ∑ v ∈ N, dist (z v) (w v) < ε / 4 := hw ▸ hA
  have h₁ := (distBound_8 p N (fun v => constantCoeffMemRange ⊤ O le_top (z v)) (fun v => constantCoeffMemRange ⊤ O le_top (w v)) s).trans
    (Finset.sum_le_sum fun v _ => distBound_96 _ _ _ _ _)
  have h₂ := (distBound_96 ⊤ O le_top _ _).trans (distBound_8 p N z w s)
  have h₃ : dist (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N w s)) (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ O le_top (w v)) s) ≤ ε / 2 := by
    refine (pow_le_pow_iff_left₀ dist_nonneg (by positivity) two_ne_zero).1
      ((PerfectRingLaxTheory.distLeCard_14 p N w s A.coe_nonneg (fun v _ => hw ▸ L2Filtration.lowIteEqLeft _ _) O).trans ?_)
    have root : √(FiniteMassSubmoduleSystem.rank O) ≤ (ε / 2) ^ 2 / (B + 1) := Real.sqrt_le_iff.2 ⟨by positivity, hO⟩
    rw [le_div_iff₀ (by positivity)] at root
    rw [← hB]
    nlinarith [Real.sqrt_nonneg (FiniteMassSubmoduleSystem.rank O)]
  have h₄ := dist_triangle4 (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ O le_top (z v)) s)
    (frobeniusLimit p N (fun v => constantCoeffMemRange ⊤ O le_top (w v)) s) (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N w s)) (constantCoeffMemRange ⊤ O le_top (frobeniusLimit p N z s))
  rw [dist_comm] at h₂ h₃
  linarith
theorem distBound_215 (A : ℝ≥0) : dist (frobeniusLimit p N z s) ((frobeniusLimit p N z s).truncate (N.card * A)) ≤
    2 * ∑ v ∈ N, dist (z v) ((z v).truncate A) := by
  have existsComputableEffectiveCase : (frobeniusLimit p N (fun v => (z v).truncate A) s).LowStepFtopData (N.card * A : ℝ≥0) := by
    simpa using PerfectRingLaxTheory.cardInProof_58 p N (fun v => (z v).truncate A) s fun v _ => L2Filtration.lowIteEqLeft (z v) A
  exact (L2Filtration.distBound_53 existsComputableEffectiveCase).trans (mul_le_mul_of_nonneg_left (distBound_8 p N z _ s) two_pos.le)
section Ultra
variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{0} K} {M' : FiniteMassSubmoduleSystem.{0} K} (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 M M') {C : ℝ}
  (hC : ∀ i, (M i).mass ≤ C) (x : OnePoint K → ∀ i, (M i).F)
include hC
set_option linter.unusedSectionVars false in
theorem filterBoundCardGt (hx : ∀ v ∈ N, FilterDistCondition 𝒰 (x v)) : FilterDistCondition 𝒰 fun i => frobeniusLimit p N (fun v => x v i) s := by
  intro ε hε
  obtain ⟨A, hA⟩ := filterBound_2 N hx (show 0 < ε / (2 * N.card + 1) by positivity)
  refine ⟨N.card * A, hA.mono fun i hi => (distBound_215 p N _ s A).trans ?_⟩
  have sum := Finset.sum_le_card_nsmul N _ _ hi
  have e : ε / (2 * N.card + 1) * (2 * N.card + 1) = ε := div_mul_cancel₀ _ (by positivity)
  rw [nsmul_eq_mul] at sum
  nlinarith [show 0 < ε / (2 * N.card + 1) by positivity]
theorem distCardGt (hx : ∀ v ∈ N, FilterDistCondition 𝒰 (x v)) (y : OnePoint K → OneCoordFiltration M') (hy : ∀ v ∈ N, StepIciData U (x v) (y v)) :
    StepIciData U (fun i => frobeniusLimit p N (fun v => x v i) s) (frobeniusLimit p N y s) := by
  obtain ⟨H, hH⟩ := (filterBoundCardGt p N s hC x hx).existsIntMeasurable U hC
  suffices h : ∀ ε > 0, dist H (frobeniusLimit p N y s) ≤ 2 * N.card * ε by
    have lim : Tendsto (fun ε : ℝ => 2 * N.card * ε) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const_mul (2 * N.card : ℝ)).tendsto 0).mono_left nhdsWithin_le_nhds
    exact dist_le_zero.1 (ge_of_tendsto lim (eventually_nhdsWithin_of_forall h)) ▸ hH
  intro ε hε
  obtain ⟨e, R, w, hw, isOpenMemTarget⟩ := PerfectRingLaxTheory.tendstoIdentity p N hC hx hε
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ≥0, Q = ((p : ℝ≥0) ^ e)⁻¹ := ⟨_, rfl⟩
  have LatticeSubmoduleCondition : Q ≠ 0 := hQ ▸ inv_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero))
  choose W hW using fun v => (ofForallLamIdentity fun i => PerfectRingLaxTheory.lowTopLeIff (hw v i)).existsIntMeasurable U hC
  have lim := PerfectRingLaxTheory.powGt_19 p N s (fun v _ => hw v) (fun v _ => hW v) e
  rw [← hQ] at isOpenMemTarget lim
  have lamGt : ∀ v, FilterDistCondition 𝒰 fun i => Q • w v i := fun v =>
    ofForallLamIdentity (R := Q * R) fun i => (PerfectRingLaxTheory.lowTopLeIff (hw v i)).smul Q
  have h₁ : dist H (frobeniusLimit p N (fun v => Q • W v) s) ≤ N.card * ε :=
    hH.filterLeDist hC (filterBoundCardGt p N s hC x hx) (filterBoundCardGt p N s hC _ fun v _ => lamGt v) lim <| isOpenMemTarget.mono fun i hi =>
      (distBound_8 p N _ _ s).trans ((Finset.sum_le_card_nsmul N _ _ hi).trans_eq (nsmul_eq_mul _ _))
  have h₂ : dist (frobeniusLimit p N y s) (frobeniusLimit p N (fun v => Q • W v) s) ≤ N.card * ε :=
    (distBound_8 p N _ _ s).trans <| (Finset.sum_le_card_nsmul N _ _ fun v hvImpl =>
      (hy v hvImpl).filterLeDist hC (hx v hvImpl) (lamGt v) ((hW v).smul LatticeSubmoduleCondition) (isOpenMemTarget.mono fun i hi => hi v hvImpl)).trans_eq
      (nsmul_eq_mul _ _)
  linarith [dist_triangle_right H (frobeniusLimit p N y s) (frobeniusLimit p N (fun v => Q • W v) s)]
omit hC [Infinite K] in
theorem _root_.ArithmeticProofFramework.BinaryForms.iffKeySubmoduleSystem {x : ∀ i, (M i).F} (hx : L2Filtration.FilterDistCondition 𝒰 x) (y : M'.F) : StepIciData U x y ↔ y = U.mvPolynomialIffHyperfilter x := by
  have key : ∀ A : ℝ → (SubmoduleSystem.productSubmodules fun i => (M i).toSubmoduleSystem).Sub Unit,
      (∀ b w, w ∈ (A b).1 ↔ ∀ i, (fun k => w k i) ∈ ((x i).step b).1) →
      ∀ b, U.hom.app Unit (A b) = U.idealInclusion fun i => (x i).step b := fun A hA b => by
    rw [show A b = SubmoduleSystem.productSubmodulesSub fun i => (x i).step b from SubmoduleSystem.Sub.ext fun w => (hA b w).trans SubmoduleSystem.iffSubmoduleMemIInf_2.symm]; rfl
  constructor
  · intro h
    refine L2Filtration.ext (funext fun a => ?_)
    rw [h (fun b => SubmoduleSystem.productSubmodulesSub fun i => (x i).step b) (fun _ _ => SubmoduleSystem.iffSubmoduleMemIInf_2) a, (U.subInProof_35 Unit).stepEqIio hx]
    rfl
  · rintro rfl A hA a
    rw [(U.subInProof_35 Unit).stepEqIio hx]
    simp only [key A hA, FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.clsEqIdealInclusion]
theorem ultraUltrafilterGt (hx : ∀ v ∈ N, L2Filtration.FilterDistCondition 𝒰 (x v)) :
    frobeniusLimit p N (fun v => U.mvPolynomialIffHyperfilter (x v)) s = U.mvPolynomialIffHyperfilter fun i => frobeniusLimit p N (fun v => x v i) s :=
  (iffKeySubmoduleSystem U (filterBoundCardGt p N s hC x hx) _).1
    (distCardGt p N s U hC x hx _ fun v hvImpl => (iffKeySubmoduleSystem U (hx v hvImpl) _).2 rfl)
end Ultra
theorem appGtGt {I : Type} {𝒰 : Ultrafilter I} (C : I → M.SubAntiAntitoneCastSuccLeSuccData) {M' : FiniteMassSubmoduleSystem.{0} K}
    (U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 (fun i => (C i).grImpl) M') {V : OneCoordFiltration M}
    (hC : ∀ i j, (C i).c j = ⊤ ∨ (C i).c j = ⊥ ∨ ∃ t, (C i).c j = V.step t)
    (h : conePairing V (frobeniusLimit p N z s) ≤ ∑ v ∈ N, conePairing V (z v)) :
    (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration (frobeniusLimit p N z s) =
      frobeniusLimit p N (fun v => (U.valueNonnegPolynomialLe fun i => (C i).valueNonnegPolynomialLe).mapFiltration (z v)) s := by
  simp only [U.appGt]
  rw [ultraUltrafilterGt p N s U (fun i => (C i).valueNonnegPolynomialLe.eNNRealLeMetric.le) (fun v i => (C i).valueNonnegPolynomialLe.mapFiltration (z v))
    fun v _ => FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct.ofForallGt _ _]
  congr 1
  funext i
  refine stepConditionIdentity_7 p N z s (C i) fun j => ?_
  rcases hC i j with e | e | ⟨t, e⟩ <;> rw [e]
  · simp only [L2Filtration.topEqConst, L2Filtration.matrixEqMul, one_mul, sumIdentity_12, le_refl]
  · simp only [L2Filtration.botEqZero, matrixEqZero_2, Finset.sum_const_zero, le_refl]
  · exact matrixBound_185 p N z s h t
end ArithmeticProofFramework.ResidueGeometry
