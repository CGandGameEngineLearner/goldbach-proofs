module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.PolynomialIffLeLam
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.TacticTraceDivisibilityY

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ Θ : Type}

theorem distBound_17 (x y y' : W.M.F) : dist (x ⊞₂ y) (x ⊞₂ y') ≤ dist y y' := by simpa using distBound x y x y'
theorem distBound_18 (x x' y : W.M.F) : dist (x ⊞₂ y) (x' ⊞₂ y) ≤ dist x x' := by simpa using distBound x y x' y
theorem spanLeCard (x y : W.M.F) : radius (x ⊞₂ y) ≤ radius x + radius y := by simpa [radius] using distBound x y 0 0
theorem mulActionFixedPoints_2 (Z : MixedSampleSpace → Γ) : IsCompleteCAT0.IsClosedConvexNonempty {y : W.M.F | IsFixedByStabilizer Z y} := (submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2
theorem distBound_12 (Z : MixedSampleSpace → Γ) (u u' : W.M.F) : dist (projFixedByStabilizer Z u) (projFixedByStabilizer Z u') ≤ dist u u' := by
  simpa [projFixedByStabilizer] using (IsCompleteCAT0.lipschitzWithProj (mulActionFixedPoints_2 Z)).dist_le_mul u u'
theorem submoduleMatrix_11 (Z : MixedSampleSpace → Γ) (u : W.M.F) : IsFixedByStabilizer Z (projFixedByStabilizer Z u) := IsCompleteCAT0.projMembership (mulActionFixedPoints_2 Z) u
theorem uIdentity_4 {Z : MixedSampleSpace → Γ} {u : W.M.F} (h : IsFixedByStabilizer Z u) : projFixedByStabilizer Z u = u := IsCompleteCAT0.projEqX (mulActionFixedPoints_2 Z) h
theorem distBound_173 (Z : MixedSampleSpace → Γ) (u : W.M.F) : dist u (projFixedByStabilizer Z u) ≤ radius u :=
  IsCompleteCAT0.distBound_14 (mulActionFixedPoints_2 Z) u (submoduleMatrixIsClosed Z).1.zero
theorem distBound_16 (u u' : W.M.F) : radius (polynomialIff u) ≤ radius (polynomialIff u') + dist u u' := by
  have evalBoundInProof : dist (polynomialIff u) (polynomialIff u') ≤ dist u u' := by
    simpa [polynomialIff] using (IsCompleteCAT0.lipschitzWithProj (isClosedInProof_2.1.projIdentitySmul isClosedInProof_2.2)).dist_le_mul u u'
  have := dist_triangle (polynomialIff u) (polynomialIff u') 0
  unfold radius
  linarith
theorem submoduleMatrixGt {Z : MixedSampleSpace → Γ} {x y : W.M.F} (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) : IsFixedByStabilizer Z (x ⊞₂ y) :=
  (submoduleMatrixIsClosed Z).1.box x hx y hy
theorem submoduleMatrix_7 {Z : MixedSampleSpace → Γ} {x : W.M.F} (hx : IsFixedByStabilizer Z x) (c : ℝ≥0) : IsFixedByStabilizer Z (c • x) := (submoduleMatrixIsClosed Z).1.smul c x hx
theorem submoduleMatrix_33 [Fintype Γ] {x : (MixedSampleSpace → Γ) → W.M.F} (h : Eqv x) {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) {Z : MixedSampleSpace → Δ}
    (hZImpl : IsDeterminedBy E Z) (c : ℝ≥0) : IsFixedByStabilizer Z (c • x E) := submoduleMatrix_7 ((h.aevalEqU hE).mono hZImpl) c
theorem eqvSmul [Fintype Γ] {x : (MixedSampleSpace → Γ) → W.M.F} (h : Eqv x) (c : ℝ≥0) : Eqv fun E => c • x E :=
  fun g E hE => by rw [smul_comm, h g E hE]
theorem oneSmulGe [Fintype Γ] [AddCommGroup Γ] {x : (MixedSampleSpace → Γ) → W.M.F} (h : Le x (entropyFiltration W)) :
    DistSubmoduleCondition 0 x fun E => (1 : ℝ≥0) • entropyFiltration W E := by simpa only [one_smul] using valuationIffComap.1 h

theorem resEq {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h : Indep B A) (hE : IsDeterminedBy E A) {u : W.M.F}
    (hu : IsFixedByStabilizer (pairVariables B E) u) : projFixedByStabilizer A u = projFixedByStabilizer E u := mvPolynomialNeAeval (eqOrNeIndep h hE) hE hu

def zilberPinkHeightsIdentity (s : Sc) : ℝ := √(Real.binEntropy (s.J⁻¹ ^ 3) + s.J⁻¹ ^ 3 * s.J)
theorem valueNonneg_23 (s : Sc) : 0 ≤ zilberPinkHeightsIdentity s := Real.sqrt_nonneg _
theorem powBoundInProof_430 {s : Sc} (hJImpl : 2 ≤ s.J) : s.J⁻¹ ^ 3 ≤ 1 / 2 :=
  calc s.J⁻¹ ^ 3 ≤ (2 : ℝ)⁻¹ ^ 3 := by gcongr
    _ ≤ 1 / 2 := by norm_num
theorem distLeMul_14 {s : Sc} (hJImpl : 2 ≤ s.J) {Z Z' : MixedSampleSpace → Γ} (h : Loc Z) (h' : Loc Z') {N : ℕ}
    (hN : (Set.range Z).ncard ≤ N) (hN' : (Set.range Z').ncard ≤ N) (hl : Real.log N ≤ s.J)
    (hpr : eventProbability (fun ω => Z ω ≠ Z' ω) ≤ s.J⁻¹ ^ 3) : dist (entropyFiltration W Z) (entropyFiltration W Z') ≤ 2 * zilberPinkHeightsIdentity s := by
  have mulMemOfReal := powBoundInProof_430 hJImpl
  have binEntropyBound : ∀ τ : ℝ, 0 ≤ τ → τ ≤ s.J⁻¹ ^ 3 → √(Real.binEntropy τ + τ * Real.log N) ≤ zilberPinkHeightsIdentity s := fun τ h0 hτ => by
    refine Real.sqrt_le_sqrt (add_le_add ?_ (mul_le_mul hτ hl (Real.log_natCast_nonneg N) (h0.trans hτ)))
    exact Real.binEntropy_strictMonoOn.monotoneOn ⟨h0, by linarith⟩ ⟨h0.trans hτ, by linarith⟩ hτ
  have swap : H (pairVariables Z Z') ≤ H (pairVariables Z' Z) := logIdentityCardBoundLe (h'.evalEqZero h) (zInProof (submoduleInjective_2 _ _) (submoduleInjective _ _))
  have e₁ := (Real.sqrt_le_sqrt (subLeBinEntropy h h' hN)).trans (binEntropyBound _ (valueNonneg_6 _) hpr)
  have e₂ := (Real.sqrt_le_sqrt ((sub_le_sub_right swap _).trans (subLeBinEntropy h' h hN'))).trans
    (binEntropyBound _ (valueNonneg_6 _) (neCommGt Z Z' ▸ hpr))
  linarith [dist_entropyFiltration_le_sqrt_condEntropy_add (W := W) h h']

section Res
variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : ResidueGaussianGeometry p} [W.IsDense] [Fintype Γ] [AddCommGroup Γ] {s : Sc}
  (hJImpl : 2 ≤ s.J) (hl : Real.log (Fintype.card Γ) ≤ s.J) {δ : ℝ} {x : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) {ϱ : ℝ≥0}
  (h : DistSubmoduleCondition δ x fun E => ϱ • entropyFiltration W E)
include hJImpl hl hx h
theorem isOpenMemTarget {E E' : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (hEImpl : IsUniformLocal E') (hpr : eventProbability (fun ω => E ω ≠ E' ω) ≤ s.J⁻¹ ^ 3) :
    dist (x E) (x E') ≤ 2 * δ + 4 * ϱ * zilberPinkHeightsIdentity s := by
  refine (distLeBinEntropy hx h hE hEImpl hpr (powBoundInProof_430 hJImpl)).trans ?_
  have : 0 < s.J := by linarith
  unfold zilberPinkHeightsIdentity
  gcongr
theorem distLeAdd_6 {E f : MixedSampleSpace → Γ} {V : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (hV : Loc V) (hf : IsDeterminedBy f V) {τ : ℝ}
    (hpr : eventProbability (fun ω => E ω ≠ f ω) ≤ τ) (hτ : τ + τ ≤ s.J⁻¹ ^ 3) :
    dist (x E) (projFixedByStabilizer V (x E)) ≤ 2 * δ + 4 * ϱ * zilberPinkHeightsIdentity s := by
  refine distBound_30 V (x E) fun g hg => ?_
  have existsMatrixFull : eventProbability (fun ω => moveVar g E ω ≠ f ω) ≤ τ := by
    have loc : Loc fun ω => E ω ≠ f ω := (hE.1.evalEqZero (hV.rootSharpMordellConjecture hf)).comp fun a => a.1 ≠ a.2
    refine le_trans (le_of_eq ?_) ((locIdentity_2 g loc).trans_le hpr)
    exact propextSubmoduleEq fun ω => by rw [hf ω (g.1.symm ω) (congrFun hg ω).symm]; rfl
  rw [hx g E hE]
  refine isOpenMemTarget hJImpl hl hx h (hE.locInProof g) hE ((addBound_5 existsMatrixFull hpr fun ω h₁ h₂ => ?_).trans hτ)
  exact not_not.2 ((not_not.1 h₁).trans (not_not.1 h₂).symm)
end Res

variable [W.IsDense]
theorem indepIndepGtEq {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {a y b : W.M.F} (hN : IsPolarToInvariants a) (ha : IsFixedByStabilizer Z a)
    (hy : IsFixedByStabilizer Z' y) (hb : IsFixedByStabilizer Z' b) : a ⊞₂ (y ⊞₂ b) = y ⊞₂ (a ⊞₂ b) := by
  rw [boxMidIdentityEq y b, (distIdentity_3 h hN ha hb hy).2, boxMidIdentityEq]
theorem distLeMul_17 {Γ' : Type} {Z₁ : MixedSampleSpace → Γ'} {Z₂ : MixedSampleSpace → Θ} (h : Indep Z₁ Z₂) {Z : MixedSampleSpace → Γ} {E : MixedSampleSpace → Δ} (hZImpl : IsDeterminedBy Z Z₁)
    (hE : IsDeterminedBy E Z₂) {x y : W.M.F} (hx : IsFixedByStabilizer Z₁ x) (hy : IsFixedByStabilizer Z₂ y) (hN : IsPolarToInvariants x) (hN₀ : IsPolarToInvariants (projFixedByStabilizer Z x)) {D ν : ℝ}
    (hD : radius x ≤ D) (hν : radius (polynomialIff (projFixedByStabilizer E y)) ≤ ν) :
    dist (projFixedByStabilizer (pairVariables Z E) (x ⊞₂ y)) (projFixedByStabilizer Z x ⊞₂ projFixedByStabilizer E y) ≤ √(2 * D * ν) := by
  refine Real.le_sqrt_of_sq_le ((distBound_55 h hZImpl hE hx hy hN hN₀).trans ?_)
  have := (distBound_173 Z x).trans hD
  have := (valueNonneg x).trans hD
  have := valueNonneg (polynomialIff (projFixedByStabilizer E y))
  gcongr

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
