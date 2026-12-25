module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.FpSpace

@[expose] public section

open Filter
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ContTwoTheory
variable {p : ℕ} [Fact p.Prime]

theorem addNeZero_3 : e p 0 + e p 1 ≠ 0 := fun h => by simpa using congrArg (coordFunctional p 0) h
theorem addIdentity_239 : finsuppLinearCombination (e p 0 + e p 1) = coordFunctional p 0 + coordFunctional p 1 := by rw [addIdentity_67, finsuppLapplyIdentity_3, finsuppLapplyIdentity_3]
theorem addIdentityZMod : IsNonzeroFinitelySupported p (coordFunctional p 0 + coordFunctional p 1) := by
  rw [← addIdentity_239]; exact injectiveMono addNeZero_3
theorem addIdentity_188 : injectiveMono_2 (coordFunctional p 0 + coordFunctional p 1) = e p 0 + e p 1 := by
  rw [← addIdentity_239, injectiveMonoEqU addNeZero_3]
theorem iffSmulSmulInvMulCancel {c : ZMod p} (hc : c ≠ 0) {φ : FpDual p} : IsNonzeroFinitelySupported p (c • φ) ↔ IsNonzeroFinitelySupported p φ :=
  ⟨fun h => by simpa [smul_smul, inv_mul_cancel₀ hc] using h.smul (inv_ne_zero hc), fun h => h.smul hc⟩
theorem convLhsSmulNeZeroEq {c : ZMod p} (hc : c ≠ 0) {φ : FpDual p} (h : IsNonzeroFinitelySupported p φ) : injectiveMono_2 (c • φ) = c • injectiveMono_2 φ := by
  conv_lhs => rw [← injectiveMonoIdentity_3 h, ← finsuppLapplyIfCongrEq]
  exact injectiveMonoEqU (smul_ne_zero hc (injectiveMonoNeZero h))
theorem smulSomeEqIteEq (ι : ℕ ↪ ℕ) (c : ZMod p) (φ : FpDual p) : finsuppLcomapDomain ι (c • φ) = c • finsuppLcomapDomain ι φ := rfl

theorem valueNeZero_90 {v : FpSpace p} (hvImpl : v ≠ 0) : ∃ i, coordFunctional p i v ≠ 0 := Finsupp.ne_iff.1 hvImpl
theorem valueNeZero_148 {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) : ∃ v, φ v ≠ 0 := DFunLike.ne_iff.1 hφ.1

theorem algebraMapMemCardIdentity {v : FpSpace p} {φ : FpDual p} (hφ : IsNonzeroFinitelySupported p φ) (h : φ v ≠ 0) :
    ∃ g : eventuallyFixingGL p, g.1 (e p 0) = v ∧ toLinearMapOnePoint g (coordFunctional p 0) = (φ v)⁻¹ • φ := by
  obtain ⟨g, hg⟩ := eventuallyFixingGL.derivationIdentity (n := 1) (fun _ => v) (fun _ => (φ v)⁻¹ • φ)
    (fun _ => hφ.smul (inv_ne_zero h)) fun i j => by simp [Subsingleton.elim i j, inv_mul_cancel₀ h]
  exact ⟨g, hg 0⟩

theorem iciBound (ι : ℕ ↪ ℕ) : ∃ g : eventuallyFixingGL p,
    (∀ v ∈ [e p 0, e p 1, e p 0 + e p 1], g.1 v = zMod_14 ι v) ∧
    ∀ φ ∈ [coordFunctional p 0, coordFunctional p 1, coordFunctional p 0 + coordFunctional p 1], toLinearMapOnePoint g φ = finsuppLcomapDomain ι φ := by
  obtain ⟨c, hvImpl, hφ, -⟩ := tendstoIdentity (p := p) ι
  obtain ⟨n, h⟩ := (((hvImpl (e p 0)).and ((hvImpl (e p 1)).and (hvImpl (e p 0 + e p 1)))).and
    ((hφ _ (eventuallyGtAtTopMono 0)).and ((hφ _ (eventuallyGtAtTopMono 1)).and (hφ _ addIdentityZMod)))).exists
  exact ⟨c n, by simpa only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true] using h⟩

def matrixGeneralLinearGroup (p : ℕ) [Fact p.Prime] : Matrix.GeneralLinearGroup (Fin 2) (ZMod p) :=
  .mkOfDetNeZero !![0, -1; 1, 0] (by simp)

theorem onePointEqZMod : matrixGeneralLinearGroup p • (OnePoint.infty : OnePoint (ZMod p)) = (0 : ZMod p) := by
  rw [OnePoint.smul_infty_eq_ite]; simp [matrixGeneralLinearGroup]
theorem zModEqOnePoint_2 : matrixGeneralLinearGroup p • ((0 : ZMod p) : OnePoint (ZMod p)) = OnePoint.infty := by
  rw [OnePoint.smul_some_eq_ite]; simp [matrixGeneralLinearGroup]
theorem onePointEqZMod_2 {s : ZMod p} (hs : s ≠ 0) : matrixGeneralLinearGroup p • (s : OnePoint (ZMod p)) = (-s⁻¹ : ZMod p) := by
  rw [OnePoint.smul_some_eq_ite]; simp [matrixGeneralLinearGroup, hs, div_eq_mul_inv]

theorem zModDistinct_2 (s : OnePoint (ZMod p)) :
    (∃ c : ZMod p, c ≠ 0 ∧ finsuppLinearCombination (pointVector s) = c • pointCovector (matrixGeneralLinearGroup p • s)) ∧
      ∃ c : ZMod p, c ≠ 0 ∧ pointCovector s = finsuppLinearCombination (c • pointVector (matrixGeneralLinearGroup p • s)) := by
  induction s using OnePoint.rec with
  | infty =>
    rw [onePointEqZMod]
    exact ⟨⟨-1, by simp, by simp [pointVector, pointCovector]⟩, 1, one_ne_zero, by simp [pointVector, pointCovector]⟩
  | coe s =>
    rcases eq_or_ne s 0 with rfl | hs
    · rw [zModEqOnePoint_2]
      exact ⟨⟨1, one_ne_zero, by simp [pointVector, pointCovector]⟩, -1, by simp,
        by rw [finsuppLapplyIfCongrEq]; simp [pointVector, pointCovector]⟩
    · rw [onePointEqZMod_2 hs]
      refine ⟨⟨-s, by simpa, ?_⟩, s, hs, ?_⟩
      · simp [pointVector, pointCovector, addIdentity_67, finsuppLapplyIfCongrEq, smul_sub, smul_smul, hs]
      · rw [finsuppLapplyIfCongrEq]
        simp only [pointVector, pointCovector, addIdentity_67, finsuppLapplyIfCongrEq, finsuppLapplyIdentity_3, smul_add, smul_smul, mul_neg,
          mul_inv_cancel₀ hs]
        rw [neg_one_smul, sub_eq_add_neg]

end ArithmeticProofFramework.ResidueGeometry.ContTwoTheory
