module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.Clear
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SumIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.FiltrationHeights.Matrix2

@[expose] public section

open Polynomial TensorProduct
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
open BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {k : ℕ}

def lab (D : Data M k) (v : Fin k) (a : ℤ) : Submodule K M.W := analyticAtIdentity ((D.z v).step a)

variable {D : Data M k} {b : Fin k → K}
theorem antitoneLab (v : Fin k) : Antitone (lab D v) := fun _ _ h => hALe ((D.z v).anti (Int.cast_le.2 h))
theorem labEqBot (v : Fin k) (a : ℤ) (ha : (D.R v : ℤ) < a) : lab D v a = ⊥ := by
  have h : (D.z v).step a ≤ ⊥ := (D.int v).2.2 ▸ (D.z v).anti (by exact_mod_cast ha)
  exact bot_unique fun x hx => congrFun (show (fun _ : Unit => x) = 0 from h hx) ()

variable (hg : ∀ v, D.g v = toZeroMatrix (b v : OnePoint K))
include hg
theorem injectiveInProof_23 : Function.Injective b := fun v w h => by_contra fun hNeInProof => by
  simpa [hg, toZeroMatrix, h] using D.pairwise_point_ne hNeInProof
theorem mulIdentity_766 : D.vanishingPoly = monicMonicProdOfMonic b fun v => 2 * D.R v :=
  Finset.prod_congr rfl fun v _ => by simp [hg, rowPolynomial, toZeroMatrix, sub_eq_add_neg]
theorem arithmeticActionIff_2 {e : ℕ} {x : Fin e → M.W} : x ∈ (D.sections e).1 ↔ ∀ v, ∃ u : Fin e → M.W,
    (∀ j : Fin e, u j ∈ lab D v (D.R v - (j : ℕ))) ∧ arithmeticAction M.W (symPowMatrix (toZeroMatrix (b v : OnePoint K)) e) u = x := by
  rw [Data.sections, ← Finset.inf_univ_eq_iInf, SubmoduleSystem.Sub.infIff]
  simp only [Finset.mem_univ, forall_const, SubmoduleSystem.Sub.specIffTop, iffEquivIdentity, hg, lab, iffIffSub_4, Int.cast_sub, Int.cast_natCast]

theorem labSupIdentity {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.sections e).1) {c : ℤ} (hc : c + e ≤ D.sumR + 1) :
    mvPowerSeries_2 b (lab D) c ((mNePolynomial (monicMonicProdOfMonic b D.R))⁻¹ • supIdentity K e x) := by
  refine ⟨fun v => ?_, fun s hs => nMembershipLinearMapMem (detDistinct (evalNeZero_13 _ hs)) (wMemOnePoint (supIdentityArithmeticAction s e x)),
    ?_⟩
  · obtain ⟨u, hu, rfl⟩ := (arithmeticActionIff_2 hg).1 hx v
    obtain ⟨q, hq, e⟩ := evalNePow D.R (injectiveInProof_23 hg) v
    rw [supIdentityEqSum, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    convert aevalIdentityMembership_3 _ (detDistinct hq) (hu j) using 1
    rw [smul_tmul', smul_tmul', e, map_mul, map_pow, map_pow, subEqAevalIdentity, neg_sub, zpow_sub₀ (aevalIdentityNeZero _),
      zpow_natCast, zpow_natCast, smul_eq_mul, smul_eq_mul]
    congr 1; ring
  · rw [supIdentityEqAlgebraMap, smul_smul, Finset.smul_sum]
    refine sum_mem fun j _ => ?_
    rw [smul_tmul', smul_eq_mul, mul_assoc, mul_comm _⁻¹, ← div_eq_mul_inv]
    refine submoduleSubsetSpanMem (ratFuncMemOnePoint c (valueNeZero_62 _ _) ?_) trivial
    rw [natDegree_X_pow, natDegreeEqSum]
    have := j.2
    rw [Data.sumR] at hc
    omega

theorem supIdentityMemGen_3 {e : ℕ} {x : Fin e → M.W} (hx : x ∈ (D.sections e).1) {c : ℤ} (hc : c + e ≤ D.sumR + 1) :
    supIdentity K e x ∈ gen b (lab D) c :=
  (Submodule.smul_mem_iff _ (inv_ne_zero (iffNotIffNotNotNot (valueNeZero_62 b D.R)))).1
    (Submodule.subset_span (labSupIdentity hg hx hc))

theorem supIdentityMemGen_2 {e e' : ℕ} (he : e ≤ e') {x : Fin e' → M.W} (hx : x ∈ (D.generatedSections e e').1) {c : ℤ}
    (hc : c + e ≤ D.sumR + 1) : supIdentity K e' x ∈ gen b (lab D) c := by
  have hJImpl : (D.generatedSections e e').1 ≤ ((gen b (lab D) c).restrictScalars K).comap (supIdentity K e') := by
    rw [Data.generatedSections, ← Finset.sup_univ_eq_iSup, SubmoduleSystem.Sub.supIdentity_2]
    refine Finset.sup_le fun i _ => ?_
    rintro _ ⟨γ, hγ, rfl⟩
    have hi : e + (X ^ (i : ℕ) : K[X]).natDegree ≤ e' := by
      have := i.2
      rw [natDegree_X_pow]; omega
    rw [Submodule.mem_comap, supIdentityIdentity_7 hi]
    exact Submodule.smul_mem (gen b (lab D) c) _ (supIdentityMemGen_3 hg hγ hc)
  exact hJImpl hx

theorem supIdentityMemGen {e : ℕ} {y : Fin e → M.W} (hy : y ∈ (D.saturatedHullFamily e e).1) {c : ℤ} (hc : c + e ≤ D.sumR + 1) :
    supIdentity K e y ∈ gen b (lab D) c := by
  have h := supIdentityMemGen_2 hg (c := c) (by omega) (SubmoduleSystem.Sub.submoduleSystemIffArithmeticAction.1 hy) (by omega)
  rw [mulIdentity_766 hg, supIdentityIdentity_7 (by simp [natDegreeEqSum, Data.sumR, Finset.mul_sum])] at h
  exact (Submodule.smul_mem_iff _ (iffNotIffNotNotNot (valueNeZero_62 _ _))).1 h

theorem labMembership_2 {e : ℕ} (v : Fin k) {u : Fin e → M.W} {w} (hw : w ∈ submoduleRatFunc (b v) (lab D v))
    (h : ∑ j : Fin e, mNePolynomial ((X - C (b v)) ^ (j : ℕ)) ⊗ₜ[K] u j = mNePolynomial (monicMonicProdOfMonic b D.R) • w) (j : Fin e) :
    u j ∈ lab D v (D.R v - (j : ℕ)) := by
  refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff _ _).1 fun φ hφ => ?_
  obtain ⟨q, -, e⟩ := evalNePow D.R (injectiveInProof_23 hg) v
  have hr := aevalIdentityMemOnePoint_4 (antitoneLab v) ((Submodule.mem_dualAnnihilator φ).1 hφ) hw
  refine valueEqZero_274 (c := b v) (fun j => φ (u j)) j
    (powDvdP_2 (mul_mem (onePointMembership (b v) q) hr) ?_)
  have hu : aevalIdentity (b v) ^ D.R v = aevalIdentity (b v) ^ ((j : ℕ) + 1) * aevalIdentity (b v) ^ ((D.R v : ℤ) - (j : ℕ) - 1) := by
    rw [← zpow_natCast, ← zpow_natCast, ← zpow_add₀ (aevalIdentityNeZero _)]
    congr 1; push_cast; ring
  rw [← monomialIdentity, h, map_smul, e, map_mul, map_pow, subEqAevalIdentity, hu, smul_eq_mul]
  ring

variable [IsAlgClosed K]
theorem supIdentityIdentity_27 {c : ℤ} {w} (hw : mvPowerSeries_2 b (lab D) c w) {e : ℕ} (he : (D.sumR : ℤ) < c + e) :
    ∃ x ∈ (D.sections e).1, supIdentity K e x = mNePolynomial (monicMonicProdOfMonic b D.R) • w := by
  have hP := iffNotIffNotNotNot (valueNeZero_62 b D.R)
  obtain ⟨e', y, hy⟩ := strictMonoEqValuation (w := mNePolynomial (monicMonicProdOfMonic b D.R) • w) fun s => by
    by_cases hs : ∀ v, s ≠ b v
    · exact nMembershipLinearMapMem (onePointMembership s _) (hw.off s hs)
    · obtain ⟨v, rfl⟩ : ∃ v, s = b v := by simpa using hs
      obtain ⟨q, -, e⟩ := evalNePow D.R (injectiveInProof_23 hg) v
      rw [e, mul_comm, map_mul, mul_smul, map_pow, subEqAevalIdentity]
      exact nMembershipLinearMapMem (onePointMembership _ q) (aevalIdentityMemOnePoint_2  (labEqBot v) (hw.node v))
  obtain ⟨x, hx⟩ := supIdentityIdentity_8 y (valueNeZero_62 b D.R) (c := c) (e := e) (by rwa [natDegreeEqSum])
    (by rw [← hy, mul_smul, inv_smul_smul₀ hP]; exact hw.infty)
  refine ⟨x, (arithmeticActionIff_2 hg).2 fun v => ?_, hx.trans hy.symm⟩
  have hd : IsUnit (symPowMatrix (toZeroMatrix (b v : OnePoint K)) e).det :=
    (matrixNeZero_2 (by rw [matrixEqOne_2]; exact one_ne_zero) e).isUnit
  have hu : arithmeticAction M.W (symPowMatrix (toZeroMatrix (b v : OnePoint K)) e)
      (arithmeticAction M.W (symPowMatrix (toZeroMatrix (b v : OnePoint K)) e)⁻¹ x) = x := by
    rw [arithmeticActionIdentity_4, Matrix.mul_nonsing_inv _ hd, arithmeticActionEqEval]
  exact ⟨_, labMembership_2 hg v (hw.node v) (by rw [← supIdentityEqSum, hu, hx, hy]), hu⟩

theorem xMemStep {c : ℤ} {w} (hw : w ∈ gen b (lab D) c) {s : K} {x : M.W} (hx : OnePointSubmoduleCondition s w x) :
    x ∈ analyticAtIdentity ((D.saturatedFiltration.fiber (s, 1)).step c) := by
  refine iffOrderEmbOfFin (D.saturatedHull (D.sectionCoeffCountAt c)) ((Submodule.span_le (p := clear _)).2 (fun w hw => ?_) hw) hx
  obtain ⟨y, hy, e⟩ := supIdentityIdentity_27 hg hw (e := D.sectionCoeffCountAt c) (by rw [Data.sectionCoeffCountAt, Int.ceil_intCast]; omega)
  exact ⟨_, valueNeZero_62 b D.R, _, y, D.leRflMonotoneLe le_rfl hy, e.symm⟩

theorem appIdentity_2 {c : ℤ} {s : K} {x : M.W} (hx : x ∈ analyticAtIdentity ((D.saturatedFiltration.fiber (s, 1)).step c)) :
    ∃ w ∈ gen b (lab D) c, OnePointSubmoduleCondition s w x := by
  rw [D.stepIdentity_4, D.isSaturatedIdentity _ (by simp)] at hx
  obtain ⟨y, hy, e⟩ := hx
  refine ⟨_, ?_, (show _ = x from congrFun e ()) ▸ supIdentityArithmeticAction s _ y⟩
  rcases le_or_gt (c + D.sectionCoeffCountAt c) (D.sumR + 1) with hc | hc
  · exact supIdentityMemGen hg hy hc
  · have h₀ : D.sectionCoeffCountAt c = 0 := by rw [Data.sectionCoeffCountAt, Int.ceil_intCast] at hc ⊢; omega
    have : IsEmpty (Fin (D.sectionCoeffCountAt c)) := h₀ ▸ Fin.isEmpty
    simp [supIdentityEqAlgebraMap]

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
