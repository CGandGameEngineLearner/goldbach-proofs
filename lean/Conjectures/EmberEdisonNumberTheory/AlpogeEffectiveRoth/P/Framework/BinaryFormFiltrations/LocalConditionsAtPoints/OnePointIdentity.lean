module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.UnitsSubalgebraEnd
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SmulTmulCeilIntCast
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.AevalAevalEqEvalEval
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.LocalConditionsAtPoints.SqEqSqValueNonnegLe
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.ModelAxioms.DistLeMeasure

@[expose] public section

open Polynomial Matrix
open scoped NNReal
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
open BinaryForms RadialMetricAction
variable {K : Type} [Field K] [IsAlgClosed K] {M : FiniteMassSubmoduleSystem.{0} K} {m k : ℕ} {S : SpecialLinearGroupSubalgebraEndOne M} (hS : S.toSubalgebraEndIdemSupportIdentityData_2.lamInProof_5 m)
  {D D' : Data M k} {b : Fin k → K} {l : Fin k → OnePoint K} {n : Fin k → ℕ}
  (hg : ∀ v, D.g v = toZeroMatrix (b v : OnePoint K)) (hg' : D'.g = D.g) (hy : ∀ v a, S.DerivationIntermediateFieldCondition ((D.z v).step a))
  (hz : ∀ v, D'.z v = ((2 * n v : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter (l v) ⊞₂ D.z v)
  {G : ℕ} {g : SpecialLinearGroup (Fin 2) (RatFunc K)} (hc : NullCondition b (fun v => specialLinearGroup_4 (l v)) n G g)
  {t : (RatFunc K)ˣ} {β : RatFunc K} {g₀ : SpecialLinearGroup (Fin 2) K} {s : K}
  (h₀ : ∀ i j, ElimIntDegreeCondition (s : OnePoint K) ((g * (specialLinearGroup_2 t * specialLinearGroup β)) i j) ∧
    g₀ i j = RatFunc.eval (RingHom.id K) s ((g * (specialLinearGroup_2 t * specialLinearGroup β)) i j))
include hS hg hg' hy hz hc h₀

theorem stepMembership_3 {c : ℤ} {x : M.W} (hx : x ∈ analyticAtIdentity ((D.saturatedFiltration.fiber (s, 1)).step c)) (i : ℤ) :
    (S.ρ g₀).1.1 ((S.π i).1 x) ∈ analyticAtIdentity ((D'.saturatedFiltration.fiber (s, 1)).step (c + G * (2 * i + 1) : ℤ)) := by
  obtain ⟨R, hR⟩ := idealBound_2 S hS
  obtain ⟨w, hw, hvImpl⟩ := appIdentity_2 hg hx
  have hv' := R.specialLinearGroupRatFunc s _ g₀ h₀ _ _ (baseChangeRatFunc (R.π i) hvImpl)
  have hw' := R.mulMemGen (z' := lab D') hc (fun v a => hR ▸ iffSubSubalgebraEnd S hS (hy v a))
    (fun v a j => hR ▸ stabIff_3.1 ((hy v a).1 j)) (fun v a j u hu => ?_) t β i hw
  · have := xMemStep (fun v => hg' ▸ hg v) hw' hv'
    rwa [hR] at this
  · rw [hR, lab, hz, add_comm a, Int.cast_add, Int.cast_mul, Int.cast_add, Int.cast_mul, Int.cast_natCast,
      Int.cast_ofNat, Int.cast_one]
    exact valuationMembership_3 S (specialLinearGroup_4 (l v)) (n v) (hy v a) j hu

theorem subgroupIffMatrix (a a' : ℝ) : (((2 * G : ℕ) : ℝ≥0) • subalgebraEndStep (S.ρ g₀) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2).step a ⊓ (D.saturatedFiltration.fiber (s, 1)).step a' ≤
    (D'.saturatedFiltration.fiber (s, 1)).step (a + a') := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine uLeV fun x ⟨hx, hx'⟩ => ?_
  rw [← subalgebraEndMatrixEq, stepIdentity_6] at hx
  obtain ⟨x₀, hx₀, rfl⟩ := iffSubalgebraEndIff.1 hx
  have back : x₀ ∈ analyticAtIdentity ((D.saturatedFiltration.fiber (s, 1)).step (⌈a'⌉ : ℤ)) := by
    have h := stabIff_3.1 ((stepDistinct D (S.ρ g₀⁻¹).1 fun v a => S.stabInProof_9 (hy v a) g₀⁻¹).2.2 _ hp a') _ hx'
    rw [← Module.End.mul_apply, ← MulMemClass.coe_mul, ← Units.val_mul, ← map_mul, inv_mul_cancel, map_one] at h
    rwa [← (D.onePointInfty hp).1]
  rw [← supportEqOne_2 hS x₀, map_sum]
  refine sum_mem fun i _ => ?_
  rcases eq_or_ne ((S.π i).1 x₀) 0 with h | h
  · rw [h, map_zero]; exact zero_mem _
  · refine hALe ((D'.saturatedFiltration.fiber (s, 1)).anti ?_) (stepMembership_3 hS hg hg' hy hz hc h₀ back i)
    have := aLeAdd hx₀ h
    have := Int.le_ceil a'
    push_cast
    linarith

theorem valuationIdentity_73 : D'.saturatedFiltration.fiber (s, 1) = ((2 * G : ℕ) : ℝ≥0) • subalgebraEndStep (S.ρ g₀) S.toSubalgebraEndIdemSupportIdentityData_2.valuationInProof_2 ⊞₂ D.saturatedFiltration.fiber (s, 1) := by
  have hp : ((s, 1) : K × K) ≠ 0 := by simp
  refine (L2Filtration.zIdentity_6 (subgroupIffMatrix hS hg hg' hy hz hc h₀) (le_of_eq ?_)).symm
  simp only [D'.sumIdentity_3 hp, D.sumIdentity_3 hp, hz, L2Filtration.addIdentity, L2Filtration.mulIdentity_2, S.valuationEqMatrixIdentity, valueEqZero_267, mul_zero, zero_add]

omit hc h₀ in
theorem onePointIdentity_19 {x y x' y' : K[X]} (hG : G ≤ ∑ v, n v)
    (h : NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v - G) x y)
    (h' : NatDegreeElimVAddCondition n Finset.univ (fun v => (b v : OnePoint K)) l (∑ v, n v + G) x' y')
    (hd : x * y' - y * x' = elimSplit n Finset.univ fun v => (b v : OnePoint K)) {f f' : K[X]} (hf : IsCoprime f f')
    (hparImpl : f * y = f' * x) (s : K) :
    D'.saturatedFiltration.fiber (s, 1) = ((2 * G : ℕ) : ℝ≥0) • S.isWeightedHomogeneousIffFilter (onePoint_4 f f' s) ⊞₂ D.saturatedFiltration.fiber (s, 1) := by
  obtain ⟨g, hc, e₀, e₁⟩ := nullConditionIdentity (injectiveInProof_23 hg) hG h h' hd
  obtain ⟨t, β, g₀, v₀, v₁, h₀⟩ := aevalAevalEqEvalEval (g := g) hf
    (by rw [e₀, e₁, ← mul_div_assoc, ← mul_div_assoc, ← map_mul, ← map_mul, hparImpl]) s
  rw [valuationIdentity_73 hS hg hg' hy hz hc h₀, S.valuationEqMatrixIdentity, v₀, v₁]
  rfl

end ArithmeticProofFramework.ResidueGeometry.RatFuncOnePointTheory
