module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.PullEqMul
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.PullIdentity
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.SubLeMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.L2Filtrations.CarryProjection

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

def LowOrbitRangeActionData (A B S : M.Sub Unit) : Prop := S = (S ⊓ A) ⊔ (S ⊓ B)

namespace SaturatedFamily
set_option linter.unusedSectionVars false
variable {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (𝔟 : SaturatedFamily M) (c : TopIntSmulSubData M)
include hg
theorem swapIdentityEq : FiniteMassSubmoduleSystem.rank (𝔟.subInProof_12 g c) = 𝔟.rank := IntSubTheory.swapIdentityEq hg 𝔟 c
omit hg in
theorem iSupMonoInfLeInfRightLe {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟 ≤ limInProof_3) : 𝔟.subInProof_12 g c ≤ limInProof_3.subInProof_12 g c := IntSubTheory.iSupMonoInfLeInfRightLe h g c
theorem constIdentity_5 (S : M.Sub Unit) : (const S).subInProof_12 g c = c.subInProof_27 Unit S := IntSubTheory.constIdentity_5 hg c S
theorem submonoidEndComapBound : L2Filtration.PairingsCancelAt c.z c.z' (𝔟.subInProof_12 g c) := IntSubTheory.submonoidEndComapBound 𝔟 g c
theorem stepIdentity_29 (j : ℕ) (hj : j ≤ 2 * c.R) :
    (𝔟.subInProof_12 g c ⊓ c.z.step (c.R - j)) ⊔ c.z.step (c.R - j + 1) = 𝔟.oneLeValuation g c.z c.R j := by
  rw [IntSubTheory.stepIdentity_25 c.z (m := c.R - j) (by simp), IntSubTheory.stepIdentity_25 c.z (m := c.R - j + 1) (by simp)]
  exact IntSubTheory.stepIdentity_29 𝔟 g c ⟨j, Nat.lt_succ_of_le hj⟩
theorem submonoidEndIsomorphicEq {g' : Matrix (Fin 2) (Fin 2) K} (hg' : g'.det ≠ 0) {a : K} (h : g' 0 = a • g 0) (c' : TopIntSmulSubData M)
    (m : ℤ) (hz : c'.z = c.z.shift m) (hz' : c'.z' = c.z'.shift (-m)) : 𝔟.subInProof_12 g' c' = 𝔟.subInProof_12 g c :=
  (IntSubTheory.hzSwapIdentityEq hz hz' hg' 𝔟).trans (IntSubTheory.hgMatrixEq hg hg' h 𝔟 c)
theorem submonoidEndAevalIffEq (hz : c.z = 0) : 𝔟.subInProof_12 g c = 𝔟.fiber (onePointMatrix g) := IntSubTheory.submonoidEndAevalIffEq hg 𝔟 hz
theorem algebraMapIdentity_29 (γ : GL (Fin 2) K) : (𝔟.algebraMapInProof_7 γ).subInProof_12 (g * γ) c = 𝔟.subInProof_12 g c := by
  simp only [subInProof_12, oneLeValuation, algebraMapIdentity_41]
theorem appHz {N : FiniteMassSubmoduleSystem.{0} K} (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) (c' : TopIntSmulSubData N)
    (hz : c'.z = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z) (hz' : c'.z' = FiniteMassSubmoduleSystem.mapFiltration φ hφ c.z') :
    (𝔟.hom φ).subInProof_12 g c' = φ.app Unit (𝔟.subInProof_12 g c) := IntSubTheory.appHz φ hg 𝔟 c hφ c' hz hz'
omit hg in
theorem pullIdentity_4 (Λ : Frobenius K) (s : OnePoint K) :
    (𝔟.pull Λ).subInProof_12 (toZeroMatrix s) (c.smul Λ.q) = 𝔟.subInProof_12 (toZeroMatrix (Λ.up 1 s)) c := IntSubTheory.pullIdentity_4 𝔟 c Λ s
theorem subLeMatrix_2 (y : M.F) :
    𝔟.isIntegralToSubring g y - 𝔟.isIntegralToSubring g c.z ≤ conePairing (L2Filtration.ofLatticeElement (𝔟.subInProof_12 g c)) (c.valueNonnegPolynomialLe.mapFiltration y ⊞₂ c.z') := IntSubTheory.subLeMatrix_2 hg 𝔟 c y
theorem stepLeMul (c' : TopIntSmulSubData M) {A B : M.Sub Unit} (hAB : IsCompl A B)
    (hs : ∀ a, LowOrbitRangeActionData A B (c.z.step a) ∧ LowOrbitRangeActionData A B (c.z'.step a) ∧ LowOrbitRangeActionData A B (c'.z.step a) ∧
      LowOrbitRangeActionData A B (c'.z'.step a))
    (he : ∀ a, c.z.step a ⊓ A = c'.z.step a ⊓ A ∧ c.z'.step a ⊓ A = c'.z'.step a ⊓ A) :
    RealValuedLattice.rankDistance (𝔟.subInProof_12 g c) (𝔟.subInProof_12 g c') ≤ 4 * FiniteMassSubmoduleSystem.rank B :=
  IntSubTheory.stepLeMul hg 𝔟 c c' hAB (fun a => by
    simpa only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, LowOrbitRangeActionData] using hs a) he
end SaturatedFamily

theorem SaturatedFiltration.stepGt_18 (b : SaturatedFiltration M) {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (c : TopIntSmulSubData M) :
    IsL2Filtration fun a => (b.step a).subInProof_12 g c :=
  b.stepGt (·.subInProof_12 g c) (fun _ _ h => SaturatedFamily.iSupMonoInfLeInfRightLe c h) ((SaturatedFamily.constIdentity_5 hg c _).trans (c.topIdentity_13 _))
    ((SaturatedFamily.constIdentity_5 hg c _).trans (c.botIdentity_8 _))
def SaturatedFiltration.subInProof_12 (b : SaturatedFiltration M) (g : Matrix (Fin 2) (Fin 2) K) (hg : g.det ≠ 0) (c : TopIntSmulSubData M) : M.F :=
  (b.stepGt_18 hg c).toL2Filtration
end BinaryForms
end ArithmeticProofFramework
