import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.GradedOperatorSlices.ArithmeticCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.MvPolynomialIffAeval

noncomputable section
namespace Arithmetic.AbcPolynomialMethod
open MvPolynomial
open ArithmeticProofFramework.PrimePowerModules.WittCellGeometry (intermediateFieldAlgebraicClosure)
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials

variable {p : ℕ} [Fact p.Prime] {ι : Type} [Fintype ι] [DecidableEq ι] {dep : ι → ℕ}

private theorem iEqZero {I : ProjectiveVarietiesCondition dep} (h : asIdealEqP p (valuationLtOne_2 Finset.univ) I ≤ 0) :
    I = 0 := by
  by_contra hI
  have hp : (0 : ℝ) < p := Nat.cast_pos.2 (Fact.out : p.Prime).pos
  have hpos : ∀ v : elimInr dep, 0 < valuationLtOne_2 Finset.univ v.1.1 * natDegreeBound p v := fun v => by
    simp only [valuationLtOne_2, Finset.mem_univ, ↓reduceIte, one_mul, natDegreeBound]
    exact div_pos (pow_pos hp _) (pow_pos hp _)
  have hsum : 0 < ∑ v ∈ I.support, (I v : ℝ) * (valuationLtOne_2 Finset.univ v.1.1 * natDegreeBound p v) :=
    Finset.sum_pos (fun v hvImpl => mul_pos
      (Nat.cast_pos.2 (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.1 hvImpl))) (hpos v))
      (Finsupp.support_nonempty_iff.2 hI)
  simp only [asIdealEqP, Finsupp.weight_apply, Finsupp.sum, nsmul_eq_mul] at h
  linarith

private theorem fMemDep_3 {z : ι → ℤ} {F : idealMvPowerSeries (intermediateFieldAlgebraicClosure p) dep}
    (h : ev (intermediateFieldAlgebraicClosure p) dep (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) F = 0) :
    F ∈ submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) z) (valuationLtOne_2 Finset.univ) 0 := by
  rw [depEqZero_2]
  intro I hI
  rw [iEqZero hI, depEqOne, Module.End.one_apply, h]

theorem depLinearMap_2 : PrimeDepCondition_34 := by
  intro p _ ι _ _ dep π E hD N x z ws T _ hNLeP hz
  set S := ⨆ w ∈ ws, (submoduleDep_10 p dep (intermediateFieldAlgebraicClosure p) (valuationLtOne_2 T) x).map (LinearMap.mulLeft (intermediateFieldAlgebraicClosure p) (E w)) with hS
  suffices h : π N (E z) ∈ S.map (π N) by
    obtain ⟨s, hs, hs'⟩ := h
    have hk : E z - s ∈ submoduleDep_9 p dep (intermediateFieldAlgebraicClosure p) 1 N := by
      rw [← hD.ker N hNLeP, LinearMap.mem_ker, map_sub, hs', sub_self]
    simpa using Submodule.add_mem_sup hs hk
  simp only [hS, Submodule.map_iSup, hD.realInProof_21 N hNLeP]
  set b := ⨆ w ∈ ws, natDegreeEqPolynomial p dep (intermediateFieldAlgebraicClosure p) N (submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) w) (valuationLtOne_2 T) x)
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := b), Submodule.mem_dualAnnihilator]
  intro v hvImpl
  have hw : ∀ w ∈ ws, v.1 ∈ submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) w) (valuationLtOne_2 T) x := fun w hw => by
    have hle : natDegreeEqPolynomial p dep (intermediateFieldAlgebraicClosure p) N (submoduleDep_4 dep (intermediateFieldAlgebraicClosure p) (wittVector_2 p (intermediateFieldAlgebraicClosure p) w) (valuationLtOne_2 T) x) ≤ b :=
      le_iSup₂_of_le w hw le_rfl
    have := Submodule.dualCoannihilator_anti hle hvImpl
    rwa [natDegreeEqPolynomial, Subspace.dualAnnihilator_dualCoannihilator_eq, Submodule.mem_comap] at this
  have honeImpl :
      E z ∈ (submoduleDep_10 p dep (intermediateFieldAlgebraicClosure p) (valuationLtOne_2 Finset.univ) 0).map (LinearMap.mulLeft (intermediateFieldAlgebraicClosure p) (E z)) := by
    classical
    refine ⟨1, ?_, mul_one _⟩
    rw [SetLike.mem_coe, submoduleDep_10, ← C_1, mem_restrictSupport_iff]
    intro a ha
    simp only [support_C, one_ne_zero, ↓reduceIte, Finset.coe_singleton,
      Set.mem_singleton_iff] at ha
    subst ha
    change finsuppWeight p (valuationLtOne_2 Finset.univ) 0 ≤ 0
    rw [finsuppWeight, map_zero]
  have hLamEqZero := Submodule.mem_map_of_mem (f := π N) honeImpl
  rw [hD.realInProof_21 N hNLeP, natDegreeEqPolynomial, Submodule.mem_dualAnnihilator] at hLamEqZero
  exact hLamEqZero v (fMemDep_3 (hz v.1 v.2 hw))

end Arithmetic.AbcPolynomialMethod
