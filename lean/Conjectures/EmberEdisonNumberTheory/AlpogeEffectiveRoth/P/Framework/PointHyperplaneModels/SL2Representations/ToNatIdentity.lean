module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.UnivIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.OnePointCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.IsCoprimeIdentity

@[expose] public section

open Filter Topology Polynomial
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
open RadialMetricAction BinaryForms Matrix
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem leTopSubmoduleSystem (u : M.toSubmoduleSystem.subalgebraEndˣ) {x : M.F} {R : ℕ} (h : IsIntegerStepWithin x R) : IsIntegerStepWithin (subalgebraEndStep u x) R := by
  refine ⟨fun a => by rw [stepIdentity_6, stepIdentity_6, ← h.1], ?_, ?_⟩
  · rw [stepIdentity_6, h.2.1]
    exact FiniteMassSubmoduleSystem.aEqB_4 le_top (appIdentitySubalgebraEnd u _).ge
  · rw [stepIdentity_6, h.2.2, SubmoduleSystem.Sub.subEqBot_5]

theorem mulGe_2 {S : SpecialLinearGroupSubalgebraEndOne M} {m : ℕ} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) (n : ℕ) (l : OnePoint K) :
    IsIntegerStepWithin (((2 * n : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter l) (2 * n * m) := by
  rw [SpecialLinearGroupSubalgebraEndOne.isWeightedHomogeneousIffFilter, ← subalgebraEndMatrixEq]
  exact leTopSubmoduleSystem _ (hS.mulGeValuation n)

theorem valuationIdentity_52 (S : SpecialLinearGroupSubalgebraEndOne M) (l : OnePoint K) : radius (S.isWeightedHomogeneousIffFilter l) = radius S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 := by
  rw [← sq_eq_sq₀ (valueNonneg _) (valueNonneg _), ← matrixEqPow, ← matrixEqPow, SpecialLinearGroupSubalgebraEndOne.isWeightedHomogeneousIffFilter, matrixIdentity_219]

variable (p : ℕ) [Fact p.Prime] [CharP K p] [Algebra (ZMod p) K] [IsAlgClosed K]

theorem backOnePointEq [DecidableEq K] (C : Finset (OnePoint (ZMod p))) {γ : GL (Fin 2) K}
    {b : OnePoint (ZMod p) → K} (hb : ∀ v, γ • (b v : OnePoint K) = onePointEmbedding p v) (z : OnePoint K → OneCoordFiltration M)
    (D : Data M C.card) (hg : ∀ v, D.g v = toZeroMatrix (b (C.equivFin.symm v) : OnePoint K))
    (hz : ∀ v, D.z v = z (onePointEmbedding p (C.equivFin.symm v))) (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) z (onePointEmbedding p s) = D.saturatedFiltration.fiber (b s, 1) := by
  classical
  have back : ∀ v, γ⁻¹ • onePointEmbedding p v = (b v : OnePoint K) := fun v => by rw [← hb, inv_smul_smul]
  rw [← imageIdentity p _ z _ γ⁻¹, back]
  refine singleLeSumZeroLeEq p _ _ _ D (fun v => (b (C.equivFin.symm v) : OnePoint K)) (fun v => ?_) (fun v => ?_) fun v => ?_
  · simp only [Finset.mem_image, Finset.mem_map, Set.mem_range]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
      exact ⟨C.equivFin ⟨u, hu⟩, by rw [Equiv.symm_apply_apply, back]⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨_, (C.equivFin.symm u).2, rfl⟩, back _⟩
  · simp [Data.natDegreeNeEval, hg, toZeroMatrix, homogeneousCoords]
  · rw [hz, inv_inv, hb]

omit [CharP K p] [IsAlgClosed K] in
theorem equivFinIdentity (C : Finset (OnePoint (ZMod p))) {b : OnePoint (ZMod p) → K} (hb : Function.Injective b)
    (z : OnePoint K → OneCoordFiltration M) (hz : ∀ v ∈ C, ∃ R, IsIntegerStepWithin (z (onePointEmbedding p v)) R) : ∃ D : Data M C.card,
      (∀ v, D.g v = toZeroMatrix (b (C.equivFin.symm v) : OnePoint K)) ∧ ∀ v, D.z v = z (onePointEmbedding p (C.equivFin.symm v)) := by
  choose R hR using fun v : Fin C.card => hz _ (C.equivFin.symm v).2
  refine ⟨⟨fun v => toZeroMatrix (b (C.equivFin.symm v) : OnePoint K), fun v => ?_, fun v w h => ?_, _, R, hR⟩,
    fun _ => rfl, fun _ => rfl⟩
  · rw [matrixEqOne_2]; exact one_ne_zero
  · simpa [toZeroMatrix, hb.eq_iff, Subtype.val_inj, eq_comm] using h

theorem toNatIdentity {S : SpecialLinearGroupSubalgebraEndOne M} {m : ℕ} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m) (C : Finset (OnePoint (ZMod p)))
    {n : OnePoint (ZMod p) → ℕ} {f g : (ZMod p)[X]} (powMemO : IsMaxOrderIndexSet (fun v => 2 * n v) C f g)
    {z z' : OnePoint K → OneCoordFiltration M} (int : ∀ v ∈ C, ∃ R, IsIntegerStepWithin (z (onePointEmbedding p v)) R)
    (hy : ∀ v ∈ C, ∀ a, S.DerivationIntermediateFieldCondition ((z (onePointEmbedding p v)).step a))
    (hz : ∀ v ∈ C, z' (onePointEmbedding p v) = ((2 * n v : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter (onePointEmbedding p v) ⊞₂ z (onePointEmbedding p v)) (s : OnePoint (ZMod p)) :
    frobeniusLimit p (C.map (onePointEmbedding p)) z' (onePointEmbedding p s) = ((matrixIdentityOnePoint (fun v => 2 * n v) C f g).toNat : ℝ≥0) •
      S.isWeightedHomogeneousIffFilter (onePointEmbedding p (onePoint_4 f g s)) ⊞₂ frobeniusLimit p (C.map (onePointEmbedding p)) z (onePointEmbedding p s) := by
  classical
  obtain ⟨γ, b, hb⟩ := onePointIdentity_20 (algebraMap (ZMod p) K)
  have inj : Function.Injective b := fun v w h => (onePointEmbedding (K := K) p).injective (by
    rw [← show γ • (b v : OnePoint K) = onePointEmbedding p v from hb v, h]; exact hb w)
  obtain ⟨F, G, co, completionIdentity, val, max⟩ := isCoprimeIdentity (algebraMap (ZMod p) K) powMemO γ (fun v => b v) hb
  obtain ⟨D, hg, hD⟩ := equivFinIdentity p C inj z int
  obtain ⟨D', hg', hD'⟩ := equivFinIdentity p C inj z' fun v hvImpl => by
    obtain ⟨R, hR⟩ := int v hvImpl
    exact ⟨_, hz v hvImpl ▸ (mulGe_2 hS _ _).box hR⟩
  have idx := equivFinIdentity_3 (fun v => 2 * n v) C (fun v => (b v : OnePoint K)) (onePointEmbedding p)
  have := S.univIdentity_5 hS D D' (fun v => b (C.equivFin.symm v)) (fun v => onePointEmbedding p (C.equivFin.symm v))
    (fun v => n (C.equivFin.symm v)) hg (funext fun v => by rw [hg, hg'])
    (fun v => hD v ▸ hy _ (C.equivFin.symm v).2) (fun v => by rw [hD, hD', hz _ (C.equivFin.symm v).2]) co
    (fun F' G' h => by rw [idx, idx]; exact (max F' G' h).trans completionIdentity.ge) (b s)
  rw [backOnePointEq p C hb z D hg hD, backOnePointEq p C hb z' D' hg' hD', this, idx, val]
  exact congrArg (fun t : ℤ => (t.toNat : ℝ≥0) • _ ⊞₂ _) completionIdentity

end ArithmeticProofFramework.ResidueGeometry.MatrixNumberFieldCondition
