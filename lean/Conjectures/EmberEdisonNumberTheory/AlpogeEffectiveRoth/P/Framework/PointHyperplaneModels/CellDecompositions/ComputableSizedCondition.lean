module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.AddIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.AdjoinIdentity

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0
open BinaryForms
variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M}
open PointHyperplaneModel
namespace PerfectRingInftyTheory

section General
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
theorem distLeMul_62 (d : FiniteMassSubmoduleSystem.LaxHom M N) (x y : M.F) :
    dist (d.mapFiltration (x ⊞₂ y)) (d.mapFiltration x ⊞₂ d.mapFiltration y) ^ 2 ≤ 2 * (conePairing (d.mapFiltration x) (d.mapFiltration y) - conePairing x y) := by
  have self (u v : M.F) : conePairing (u ⊞₂ v) u = radius u ^ 2 + conePairing u v := by
    rw [conePairing, dist_comm, distIdentity_4, powEqMatrix]; ring
  have h₁ := matrixBound_10 d (x ⊞₂ y) x
  have h₂ := matrixBound_10 d (x ⊞₂ y) y
  have h₃ := matrixBound (d.mapFiltration (x ⊞₂ y)) (d.mapFiltration x) (d.mapFiltration y)
  rw [self] at h₁
  rw [boxMidIdentityEq x, self, boxMidIdentityEq y, matrixIdentity y] at h₂
  rw [integrableOnEqIoi, powEqMatrix, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq, matrixIdentityLipschitzWithEq, powEqMatrix]
  linarith
variable (c : TopIntSmulSubData M) {x x' : M.F} (hx : L2Filtration.PairingsCancelOnSteps c.z c.z' x) (hx' : L2Filtration.PairingsCancelOnSteps c.z c.z' x') (y : M.F)
include hx
theorem hxTopLe : conePairing y x ≤ conePairing (c.valueNonnegPolynomialLe.mapFiltration y) x := by
  simpa only [yIdentity_11 c hx] using matrixBound_10 c.valueNonnegPolynomialLe y x
include hx'
theorem hxTopLe_2 : polynomialMvPolynomial_2 x x' (c.valueNonnegPolynomialLe.mapFiltration y) ≤ polynomialMvPolynomial_2 x x' y := by
  rw [polynomialMvPolynomial_2, polynomialMvPolynomial_2]; linarith [hxTopLe c hx y, hxTopLe c hx' y]
omit hx in
theorem addBound_265 (topInProof : L2Filtration.IsOpposite x x') : conePairing (c.valueNonnegPolynomialLe.mapFiltration y) x ≤ conePairing y x + polynomialMvPolynomial_2 x x' y := by
  rw [polynomialMvPolynomial_2]; linarith [hxTopLe c hx' y, topInProof.matrixNonpos (c.valueNonnegPolynomialLe.mapFiltration y)]
end General

structure ComputableSizedCondition (X : PointHyperplaneModel a) (c : TopIntSmulSubData M) : Prop where
  inv : ∀ g, a.smul (valuationEqOne_7 p succSuccInjective g) c.z = c.z ∧ a.smul (valuationEqOne_7 p succSuccInjective g) c.z' = c.z'
  comapBound : ∀ i ≤ 1, L2Filtration.PairingsCancelOnSteps c.z c.z' (X.f i) ∧ L2Filtration.PairingsCancelOnSteps c.z c.z' (X.h i)
namespace ComputableSizedCondition
variable {X : PointHyperplaneModel a} {c : TopIntSmulSubData M} (h : ComputableSizedCondition X c) {η : ℝ} (Φ : ZModTailDistSigData X η)
include h
omit [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem infiniteCharPEq (g : eventuallyFixingGL p) (y : M.F) :
    a.smul (valuationEqOne_7 p succSuccInjective g) (c.valueNonnegPolynomialLe.mapFiltration y) = c.valueNonnegPolynomialLe.mapFiltration (a.smul (valuationEqOne_7 p succSuccInjective g) y) :=
  appHz_4 c _ _ c (h.inv g).1.symm (h.inv g).2.symm y
omit [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K] in
theorem ltOrEqComapBound (i : ℕ) (hi : i ≤ 2) : L2Filtration.PairingsCancelOnSteps c.z c.z' (X.f i) ∧ L2Filtration.PairingsCancelOnSteps c.z c.z' (X.h i) := by
  rcases hi.lt_or_eq with hi | rfl
  · exact h.comapBound i (by omega)
  have swap : valuationEqOne_7 p succSuccInjective (subgroupZMod_5 p 0 1) = subgroupZMod_5 p 1 2 := subgroupZModIdentity succSuccInjective 0 1
  obtain ⟨hz, hz'⟩ := h.inv (subgroupZMod_5 p 0 1)
  have hf := equivIdentity_2 X 1 2 1
  have hh := equivIdentity_3 X 1 2 1
  rw [swap] at hz hz'
  rw [Equiv.swap_apply_left] at hf hh
  rw [← hz, ← hz', ← hf, ← hh]
  exact ⟨(coneInProof_4 _ _).2 (h.comapBound 1 le_rfl).1, (coneInProof_4 _ _).2 (h.comapBound 1 le_rfl).2⟩
theorem comapBoundZeroLeOneLe (i : ℕ) (hi : i ≤ 2) : polynomialMvPolynomial_2 (X.f i) (X.h i) (c.valueNonnegPolynomialLe.mapFiltration Φ.H₀) ≤ η :=
  (hxTopLe_2 c (h.ltOrEqComapBound i hi).1 (h.ltOrEqComapBound i hi).2 _).trans (Φ.comapBoundZeroLeOneLe i hi)
theorem powLeMul_7 : |conePairing (c.valueNonnegPolynomialLe.mapFiltration Φ.H₀) (X.f 0) + conePairing (c.valueNonnegPolynomialLe.mapFiltration Φ.H₀) (X.f 1) - (p + 1) * radius (X.f 0) ^ 2| ≤
    3 * η := by
  obtain ⟨f₀, h₀⟩ := h.comapBound 0 zero_le_one
  obtain ⟨f₁, h₁⟩ := h.comapBound 1 le_rfl
  have topInProof : L2Filtration.IsOpposite (X.f 1) (X.h 1) := X.valueEqZero_32 (eventuallyGtAtTopMono 1) (by simp)
  obtain ⟨lo, hi⟩ := abs_le.1 Φ.hMatrixBound_5
  rw [abs_le]
  constructor <;> linarith [hxTopLe c f₀ Φ.H₀, hxTopLe c f₁ Φ.H₀, addBound_265 c h₀ Φ.H₀ X.antipodal,
    addBound_265 c h₁ Φ.H₀ topInProof, Φ.comapBoundZeroLeOneLe 0 (by omega), Φ.comapBoundZeroLeOneLe 1 (by omega)]
omit h in
theorem addBound_335 (s) : polynomialMvPolynomial_2 (X.f 0) (X.h 0) (Φ.H (pointVector s)) ≤ η ∧ radius (Φ.H (pointVector s)) ≤ radius X.onePointInfty_3 + η := by
  obtain ⟨g, hg⟩ := existsInftyUIdentity s
  rw [← hg, ← Φ.hToLinearMapIdentity g _ (valueNeZero_3 0)]
  refine ⟨?_, by rw [Action.smul, coneIdentity_4]; linarith [(abs_le.1 Φ.norm).2]⟩
  rw [← equivSwapEq X g, ← equivSwapEq_2 X g]
  simpa only [polynomialMvPolynomial_2, Action.smul, matrixIdentity_20] using Φ.comapBoundZeroLeOneLe 0 (by omega)
theorem distLeMul_77 {t : ℝ≥0} (ht : t ≤ 1) (s) :
    dist (c.valueNonnegPolynomialLe.mapFiltration (Φ.H (pointVector s) ⊞₂ t • X.h 0)) (c.valueNonnegPolynomialLe.mapFiltration (Φ.H (pointVector s)) ⊞₂ t • X.h 0) ≤ √(2 * η) := by
  obtain ⟨f₀, h₀⟩ := h.comapBound 0 zero_le_one
  have box := distLeMul_62 c.valueNonnegPolynomialLe (Φ.H (pointVector s)) (t • X.h 0)
  have subCard := addBound_265 c f₀ (Φ.H (pointVector s)) ((boxMidIdentityEq _ _).trans X.antipodal)
  have hAddBoundIdentity_15 := (addBound_335 Φ s).1
  have hη : 0 ≤ η := (abs_nonneg _).trans Φ.mean
  have ht' : (t : ℝ) ≤ 1 := ht
  rw [matrixEq, yIdentity_11 c h₀, matrixIdentity_2, matrixIdentity_2] at box
  rw [polynomialMvPolynomial_2] at subCard hAddBoundIdentity_15
  refine Real.le_sqrt_of_sq_le ?_
  nlinarith [t.coe_nonneg]
variable [IsAlgClosed K]
theorem finsuppEqAdd (hM : M.mass = 1) : (p ^ 2 + p + 1) * (X.aevalIdentity_4 - p * radius (X.f 0) ^ 2) ≤
    matrixInProof_54 (fun s => c.valueNonnegPolynomialLe.mapFiltration (Φ.H (pointVector s)) ⊞₂ ((p : ℝ≥0) / (p + 1)) • X.h 0) ^ 2 +
      (η + 2 * ((p + 1) * √(2 * η)) * ((p + 1) * (radius X.onePointInfty_3 + η + radius (X.f 0)))) := by
  set t : ℝ≥0 := p / (p + 1)
  have ht : t ≤ 1 := div_le_one_of_le₀ le_self_add zero_le
  have count := Φ.finsuppEqAdd
  set T := matrixInProof_54 fun s => Φ.H (pointVector s) ⊞₂ t • X.h 0
  set T' := matrixInProof_54 fun s => c.valueNonnegPolynomialLe.mapFiltration (Φ.H (pointVector s)) ⊞₂ t • X.h 0
  have isOpenMemTarget : T ≤ T' + (p + 1) * √(2 * η) := by
    refine (matrixBound_16 hM c.valueNonnegPolynomialLe _).trans ((matrixBound_36 _ _).trans (add_le_add le_rfl ?_))
    exact (Finset.sum_le_sum fun s _ => h.distLeMul_77 Φ ht s).trans_eq (onePointEqAdd _)
  have label (s) : radius (Φ.H (pointVector s) ⊞₂ t • X.h 0) ≤ radius X.onePointInfty_3 + η + radius (X.f 0) := by
    have := distBound (Φ.H (pointVector s)) (t • X.h 0) 0 0
    rw [boxEqTop, ← radius, ← radius, ← radius, valuationIdentity_3, X.matrixEqMatrixEq (eventuallyGtAtTopMono 0)] at this
    linarith [(addBound_335 Φ s).2, mul_le_of_le_one_left (valueNonneg (X.f 0)) (show (t : ℝ) ≤ 1 from ht)]
  have bound : T ≤ (p + 1) * (radius X.onePointInfty_3 + η + radius (X.f 0)) :=
    (matrixLeSum_2 _).trans ((Finset.sum_le_sum fun s _ => label s).trans_eq (onePointEqAdd _))
  have hT : 0 ≤ T := valueNonneg _
  have hu : 0 ≤ (p + 1) * √(2 * η) := by positivity
  nlinarith [mul_le_mul_of_nonneg_left bound hu, mul_le_mul_of_nonneg_left isOpenMemTarget hT, sq_nonneg (T - T')]
end ComputableSizedCondition

theorem appHz_3 (c : TopIntSmulSubData M) (φ : M.toSubmoduleSystem.Hom N.toSubmoduleSystem)
    (hφ : ∀ A : M.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (φ.app Unit A) = FiniteMassSubmoduleSystem.rank A) {n n' : N.F} (hn : L2Filtration.IsOpposite n n')
    (hk : ∀ x, L2Filtration.PairingsCancelOnSteps n n' (FiniteMassSubmoduleSystem.mapFiltration φ hφ x)) (y : M.F) :
    conePairing (FiniteMassSubmoduleSystem.mapFiltration φ hφ y) n ≤ conePairing (FiniteMassSubmoduleSystem.mapFiltration φ hφ (c.valueNonnegPolynomialLe.mapFiltration y)) n := by
  obtain ⟨c', hz, hz'⟩ := appTopInProof c φ hφ
  rw [appHz_4 c φ hφ c' hz hz']
  exact hxTopLe c' (matrixNonposMatrixIdentity c'.topInProof hn (hz ▸ hk _) (hz' ▸ hk _)).1 _

theorem toSubmoduleBound_3 {E : ℝ → ℝ} (hE : Continuous E) (h0 : E 0 = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ η in 𝓝[>] 0, E η ≤ ε :=
  ((hE.tendsto' 0 0 h0).eventually (eventually_le_nhds hε)).filter_mono nhdsWithin_le_nhds

end PerfectRingInftyTheory
end ArithmeticProofFramework.ResidueGeometry
