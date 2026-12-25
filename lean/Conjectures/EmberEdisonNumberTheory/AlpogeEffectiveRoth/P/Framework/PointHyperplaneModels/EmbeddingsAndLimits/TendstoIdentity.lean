module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.Isomorphic2
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.LaxApp

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.PerfectRingLaxTheory
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] [Infinite K]
variable (p : ℕ) [Fact p.Prime] [CharP K p] [PerfectRing K p] (N : Finset (OnePoint K)) (s : OnePoint K)

theorem powEqImage [DecidableEq (OnePoint K)] {M : FiniteMassSubmoduleSystem.{0} K} (w : OnePoint K → OneCoordFiltration M) (e : ℕ) :
    frobeniusLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s =
      ((p : ℝ≥0) ^ e)⁻¹ • frobeniusLimit p (N.image (pNeNatDegree p e)) (fun v => w ((Frobenius.ofPerfectRing K p).up e v)) (pNeNatDegree p e s) := by
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have := imageEqPow p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v) s e
  simp only [smul_smul, mul_inv_cancel₀ hQ, one_smul] at this
  rw [this, smul_smul, inv_mul_cancel₀ hQ, one_smul]

omit [Infinite K] in
theorem distLeMul_35 {M : FiniteMassSubmoduleSystem.{0} K} (x : M.F) {A Q : ℝ≥0} (hQ : Q ≠ 0) {R : ℕ} (hR : Q * A ≤ R) :
    dist x (Q⁻¹ • roundedTruncation R (Q • x.truncate A)) ≤ dist x (x.truncate A) + (Q⁻¹ : ℝ≥0) * √M.mass := by
  refine (dist_triangle _ (x.truncate A) _).trans (add_le_add le_rfl ?_)
  have existsComputableEffectiveCase : (Q • x.truncate A).LowStepFtopData (R : ℝ≥0) := ((L2Filtration.lowIteEqLeft x A).smul Q).mono (by exact_mod_cast hR)
  have e : x.truncate A = Q⁻¹ • Q • x.truncate A := by rw [smul_smul, inv_mul_cancel₀ hQ, one_smul]
  rw [roundedTruncation, existsComputableEffectiveCase.lamIdentity_2]
  nth_rw 1 [e]
  rw [RadialMetricAction.distIdentity]
  exact mul_le_mul_of_nonneg_left ((L2Filtration.distLeMul one_pos _).trans_eq (one_mul _)) (NNReal.coe_nonneg _)

omit [Infinite K] in
theorem lowTopLeIff {M : FiniteMassSubmoduleSystem.{0} K} {x : M.F} {R : ℕ} (h : IsIntegerStepWithin x R) : x.LowStepFtopData (R : ℝ≥0) := by
  refine ⟨fun a ha => top_unique (h.2.1.ge.trans (x.anti ha)), fun a ha => bot_unique ?_⟩
  rw [h.1 a]
  refine (x.anti ?_).trans h.2.2.le
  exact_mod_cast Int.lt_ceil.2 (show ((R : ℤ) : ℝ) < a from by exact_mod_cast ha)

variable {I : Type} {𝒰 : Ultrafilter I} {M : I → FiniteMassSubmoduleSystem.{0} K} {M' : FiniteMassSubmoduleSystem.{0} K} {U : FiniteMassSubmoduleSystem.UltrafilterSubmoduleSystemProduct 𝒰 M M'}
  {w : OnePoint K → ∀ i, (M i).F} {y : OnePoint K → OneCoordFiltration M'} {R : ℕ}

theorem intStepIffGt (hw : ∀ v ∈ N, ∀ i, IsIntegerStepWithin (w v i) R) (hy : ∀ v ∈ N, StepIciData U (w v) (y v)) :
    StepIciData U (fun i => frobeniusLimit p N (fun v => w v i) s) (frobeniusLimit p N y s) := by
  have int : ∀ v ∈ N, IsIntegerStepWithin (y v) R := fun v hvImpl => (hy v hvImpl).mulGeValuation (hw v hvImpl)
  rw [rangeConditionDataEq p N y s int, funext fun i => rangeConditionDataEq p N (fun v => w v i) s fun v hvImpl => hw v hvImpl i]
  refine stepIff_2 (idealInclusionEqStep (D := fun i => dataOfPoints N (fun v => w v i) R) (fun _ => rfl) (fun _ => rfl)
    (fun v a => ?_) (valueNeZero_4 s))
  have hvImpl := (N.equivFin.symm v).2
  simp only [dataOfPoints, fun i => (hw _ hvImpl i).zIdentity, (int _ hvImpl).zIdentity]
  exact (hy _ hvImpl).idealInclusionEqIio (hw _ hvImpl) a

theorem powGt_19 (hw : ∀ v ∈ N, ∀ i, IsIntegerStepWithin (w v i) R) (hy : ∀ v ∈ N, StepIciData U (w v) (y v)) (e : ℕ) :
    StepIciData U (fun i => frobeniusLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • w v i) s)
      (frobeniusLimit p N (fun v => ((p : ℝ≥0) ^ e)⁻¹ • y v) s) := by
  classical
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  have mem : ∀ v ∈ N.image (pNeNatDegree p e), (Frobenius.ofPerfectRing K p).up e v ∈ N := fun v hvImpl => by
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hvImpl
    rwa [Frobenius.sIdentity_5]
  simp only [powEqImage]
  exact (intStepIffGt p _ _ (fun v hvImpl => hw _ (mem v hvImpl)) fun v hvImpl => hy _ (mem v hvImpl)).smul (inv_ne_zero hQ)

omit [Infinite K] [CharP K p] [PerfectRing K p] in
theorem tendstoIdentity {C : ℝ} (hC : ∀ i, (M i).mass ≤ C) {x : OnePoint K → ∀ i, (M i).F} (hx : ∀ v ∈ N, FilterDistCondition 𝒰 (x v))
    {ε : ℝ} (hε : 0 < ε) : ∃ (e R : ℕ) (w : OnePoint K → ∀ i, (M i).F), (∀ v i, IsIntegerStepWithin (w v i) R) ∧
      ∀ᶠ i in (𝒰 : Filter I), ∀ v ∈ N, dist (x v i) (((p : ℝ≥0) ^ e)⁻¹ • w v i) ≤ ε := by
  obtain ⟨A, hA⟩ := filterBound_2 N hx (half_pos hε)
  have hp : (1 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨e, he⟩ := pow_unbounded_of_one_lt (√C / (ε / 2)) hp
  have hQ : (p : ℝ≥0) ^ e ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨e, ⌈(p : ℝ≥0) ^ e * A⌉₊, fun v i => roundedTruncation _ ((p : ℝ≥0) ^ e • (x v i).truncate A),
    fun v i => rangeStepIdentity _ _, hA.mono fun i hi v hvImpl => (distLeMul_35 _ hQ (Nat.le_ceil _)).trans ?_⟩
  have small : ((((p : ℝ≥0) ^ e)⁻¹ : ℝ≥0) : ℝ) * √(M i).mass ≤ ε / 2 := by
    push_cast
    rw [inv_mul_le_iff₀ (by positivity)]
    exact (Real.sqrt_le_sqrt (hC i)).trans ((div_lt_iff₀ (half_pos hε)).1 he).le
  linarith [hi v hvImpl]

end ArithmeticProofFramework.ResidueGeometry.PerfectRingLaxTheory
