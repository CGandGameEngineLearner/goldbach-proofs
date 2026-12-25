module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.CompletionIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.SubmoduleMatrix

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

variable {K : Type} [Field K] [Infinite K]

section Sums
variable {M : FiniteMassSubmoduleSystem.{0} K} {hM : M.mass = 1} {L : SubBoundedLatticeHomData M hM} {u : ℕ → L2Filtration L.S} {R D : ℝ}

theorem negNonposTransLt {S : Type*} [CompleteRankLattice S] : StepCondition (0 : L2Filtration S) 0 :=
  ⟨L2Filtration.constEqTop_2 neg_zero.le, fun _ ha => L2Filtration.constEqBot_3 ha⟩

theorem evalIdentityEqZero (L : SubBoundedLatticeHomData M hM) (s : K) : L.evalIdentity_14 s 0 = 0 := by simpa using L.evalIdentityIdentity_8 s 0 0

theorem valueEqZero_279 (L : SubBoundedLatticeHomData M hM) : L.stepSub_2 0 = 0 := by simpa using L.mulIdentity_109 0 0

theorem stepConditionNeStepSub (hR : 0 ≤ R) (hu : ∀ l, StepCondition (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) (k : ℕ) :
    StepCondition (succBoxMem u k) (k * R) ∧ L.stepSub_2 (succBoxMem u k) ≠ ∞ ∧ (L.stepSub_2 (succBoxMem u k)).toReal ≤ k * D := by
  induction k with
  | zero => simpa [succBoxMem, valueEqZero_279] using negNonposTransLt
  | succ k ih =>
    have hValueEqZero_15 : 0 ≤ k * R := by positivity
    have dg := toRealDistinct (R := k * R + R) (ih.1.mono (by linarith)) ((hu k).1.mono (by linarith)) ih.2.1
      (hu k).2.1
    rw [succBoxMem, Nat.cast_succ, add_one_mul, add_one_mul]
    exact ⟨ih.1.box (hu k).1, dg.1, dg.2.trans (add_le_add ih.2.2 (hu k).2.2)⟩

variable {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K} {π ε : ℝ}

theorem distLeMul_55 (hν : UnivFilterCondition ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, StepCondition (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) {N : ℕ} (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) {k : ℕ} (hk : k ≤ N) :
    mulExpect (fun i => dist (L.evalIdentity_14 (ν i) (succBoxMem u k)) (succBoxMem (fun l => L.evalIdentity_14 (ν i) (u l)) k)) ≤ k * ε := by
  induction k with
  | zero => simp [succBoxMem, evalIdentityEqZero, mulExpect]
  | succ k ih =>
    have hkN : (k : ℝ) + 1 ≤ N := by exact_mod_cast hk
    have hD : 0 ≤ D := ENNReal.toReal_nonneg.trans (hu 0).2.2
    obtain ⟨range, fin, dg⟩ := stepConditionNeStepSub hR hu k
    have step := distBound_147 (R := N * R) (ε := ε) hν (by positivity) (range.mono (by gcongr; linarith))
      ((hu k).1.mono (le_mul_of_one_le_left hR (by linarith [k.cast_nonneg (α := ℝ)]))) fin (hu k).2.1 hε₀ <| by
        have : (L.stepSub_2 (succBoxMem u k)).toReal + (L.stepSub_2 (u k)).toReal ≤ N * D := by nlinarith [(hu k).2.2]
        calc _ ≤ 2 * (π * (2 * (N * R) * (N * D))) := by gcongr
          _ = 4 * π * N ^ 2 * R * D := by ring
          _ ≤ ε ^ 2 := hε
    refine ((sqrtLeSqrtExpectLeExpectLe (fun _ => dist_nonneg) fun i => ?_).trans (addBound_235 _ _)).trans
      ((add_le_add step (ih (by omega))).trans_eq (by push_cast; ring))
    refine (dist_triangle _ (L.evalIdentity_14 (ν i) (succBoxMem u k) ⊞₂ L.evalIdentity_14 (ν i) (u k)) _).trans (add_le_add le_rfl ?_)
    simpa [succBoxMem] using distBound (L.evalIdentity_14 (ν i) (succBoxMem u k)) (L.evalIdentity_14 (ν i) (u k))
      (succBoxMem (fun l => L.evalIdentity_14 (ν i) (u l)) k) (L.evalIdentity_14 (ν i) (u k))

theorem stepSubDistinct_2 (hν : UnivFilterCondition ν π) (hπ : 0 ≤ π) (hR : 0 ≤ R)
    (hu : ∀ l, StepCondition (u l) R ∧ L.stepSub_2 (u l) ≠ ∞ ∧ (L.stepSub_2 (u l)).toReal ≤ D) {N : ℕ} (hN : 0 < N) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * D ≤ ε ^ 2) : L.stepSub_2 (spanToList u N) ≠ ∞ ∧ (L.stepSub_2 (spanToList u N)).toReal ≤ D ∧
    mulExpect (fun i => dist (L.evalIdentity_14 (ν i) (spanToList u N)) (spanToList (fun l => L.evalIdentity_14 (ν i) (u l)) N)) ≤ ε := by
  obtain ⟨-, fin, dg⟩ := stepConditionNeStepSub hR hu N
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  simp only [spanToList, L.mulIdentity_109, L.evalIdentityIdentity_8, RadialMetricAction.distIdentity, ENNReal.toReal_mul, ENNReal.coe_toReal, NNReal.coe_inv,
    NNReal.coe_natCast]
  refine ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top fin, (inv_mul_le_iff₀ hN').2 dg, ?_⟩
  rw [mulIdentity_335 (by positivity), inv_mul_le_iff₀ hN']
  exact distLeMul_55 hν hπ hR hu hε₀ hε le_rfl
end Sums

variable {W : GaussianGeometry K}

theorem subEqApp (L : SubBoundedLatticeHomData W.M W.mass) (g : mixedRenamingGroup) : ∃ Ψ : L2Filtration L.S → L2Filtration L.S,
    (∀ ζ s, L.evalIdentity_14 s (Ψ ζ) = g • L.evalIdentity_14 s ζ) ∧ (∀ ζ, L.stepSub_2 (Ψ ζ) ≤ L.stepSub_2 ζ) ∧ (∀ ζ R, StepCondition ζ R → StepCondition (Ψ ζ) R) ∧
    ∀ {ι : Type} [Fintype ι] [Nonempty ι] (ν : ι → K) (ϑ : ℝ) (z : ι → W.M.F) (ζ ζ' : L2Filtration L.S), 0 ≤ ϑ →
      L.StepSubSubalgebraEndCondition ν ϑ z ζ → L.StepSubSubalgebraEndCondition ν ϑ (fun i => g • z i) ζ' → ζ' = Ψ ζ := by
  obtain ⟨Ψ, -, h⟩ := L.appSub_2 (W.act.hom g) (W.act.hom g⁻¹) (W.rank_act g) (W.rank_act g⁻¹) fun A => by
    rw [← W.act.mul, inv_mul_cancel, W.act.one]
  exact ⟨Ψ, h⟩

variable [W.IsDense] {Γ Δ : Type} {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ}

omit [Infinite K] in
theorem distLePow_45 {arithmeticRoth : ℕ → MixedSampleSpace → Γ} {g : ℕ → mixedRenamingGroup} (h : SubmoduleKeepLocDisjointUnionRight Z arithmeticRoth g) (hi : Indep (arithmeticRoth 0) Z) {x z : W.M.F}
    (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer (arithmeticRoth 0) x) (hz : IsFixedByStabilizer Z z) {N : ℕ} (hN₀ : 0 < N) :
    dist (spanToList (fun l => g l • (x ⊞₂ z)) N) z ^ 2 ≤ radius (x ⊞₂ z) ^ 2 / N := by
  have fix : IsFixedByStabilizer (pairVariables Z (arithmeticRoth 0)) (x ⊞₂ z) :=
    submoduleMatrixGt (hx.mono fun _ _ e => congrArg Prod.snd e) (hz.mono fun _ _ e => congrArg Prod.fst e)
  have mean := (distLeTendsto h fix).1 N hN₀
  rwa [projectionToBaseCongrMatrixEq hi (fun _ _ e => e) hN hx hz, vIdentity_5 hz] at mean

theorem finitePlaceEqFinrank [Fintype Γ] (L : SubBoundedLatticeHomData W.M W.mass) {ι : Type} [Fintype ι] [Nonempty ι] {ν : ι → K}
    {ϑ π R A τ κ ε : ℝ} {x pointSubmodule z : ι → W.M.F} {ξ : L2Filtration L.S} (hν : UnivFilterCondition ν π) (hπ : 0 ≤ π) (hValuePos_4 : 0 ≤ ϑ) (hR : 0 ≤ R)
    (hE : IsUniformLocal E) (hi : Indep E Z) (hx : ∀ i, IsPolarToInvariants (x i) ∧ IsFixedByStabilizer E (x i) ∧ dist (pointSubmodule i) (x i) ≤ τ) (hz : ∀ i, IsFixedByStabilizer Z (z i))
    (hA : ∀ i, radius (pointSubmodule i ⊞₂ z i) ≤ A) (h : L.StepSubSubalgebraEndCondition ν ϑ (fun i => pointSubmodule i ⊞₂ z i) ξ) (hξ : StepCondition ξ R) {N : ℕ}
    (hN : 0 < N) (hInfinitePlaceNonneg : 0 ≤ κ) (hκ : (A + τ) ^ 2 / N ≤ κ ^ 2) (hε₀ : 0 ≤ ε)
    (hε : 4 * π * N ^ 2 * R * (L.stepSub_2 ξ).toReal ≤ ε ^ 2) : ∃ ζ, L.stepSub_2 ζ ≠ ∞ ∧
      L.subalgebraEnd_2 ν ϑ z ζ ≤ L.subalgebraEnd_2 ν ϑ (fun i => pointSubmodule i ⊞₂ z i) ξ + A * (τ + κ + ε) + (τ + κ + ε) ^ 2 / 2 := by
  obtain ⟨arithmeticRoth, g, rfl, hArithmeticRothAddGt⟩ := addGt_11 hE hi
  choose Ψ ev dg range _ using fun l => subEqApp L (g l)
  obtain ⟨fin, hFinFib, fib⟩ := stepSubDistinct_2 (u := fun l => Ψ l ξ) hν hπ hR (fun l => ⟨range l ξ R hξ,
    ne_top_of_le_ne_top h.1 (dg l ξ), ENNReal.toReal_mono h.1 (dg l ξ)⟩) hN hε₀ hε
  have hτ : 0 ≤ τ := dist_nonneg.trans (hx (Classical.arbitrary ι)).2.2
  have hDistBoundIdentity : ∀ i, dist (x i ⊞₂ z i) (pointSubmodule i ⊞₂ z i) ≤ τ := fun i =>
    (distBound _ _ _ _).trans (by simpa [dist_comm] using (hx i).2.2)
  refine ⟨_, fin, ?_⟩
  have triImpl : completionIdentity L ν z (spanToList (fun l => Ψ l ξ) N) ≤ completionIdentity L ν (fun i => pointSubmodule i ⊞₂ z i) ξ + (τ + κ + ε) := by
    refine (addBound_106 (add_nonneg hτ hInfinitePlaceNonneg) (fun _ => dist_nonneg) fun i => ?_).trans
      (add_le_add_right (add_le_add_right fib _) _)
    have long : radius (x i ⊞₂ z i) ≤ A + τ := by linarith [distBound_65 (x i ⊞₂ z i) (pointSubmodule i ⊞₂ z i), hDistBoundIdentity i, hA i]
    have onePointInfinite : dist (spanToList (fun l => g l • (x i ⊞₂ z i)) N) (z i) ≤ κ := by
      refine (abs_le_of_sq_le_sq' ((distLePow_45 hArithmeticRothAddGt hi (hx i).1 (hx i).2.1 (hz i) hN).trans (le_trans ?_ hκ)) hInfinitePlaceNonneg).2
      gcongr
      exact valueNonneg _
    have prodEqCard : dist (spanToList (fun l => g l • (x i ⊞₂ z i)) N) (spanToList (fun l => L.evalIdentity_14 (ν i) (Ψ l ξ)) N) ≤
        τ + dist (pointSubmodule i ⊞₂ z i) (L.evalIdentity_14 (ν i) ξ) := distBound_113 _ _ _ (by positivity) fun l _ => by
      rw [ev, _root_.dist_smul]
      linarith [dist_triangle (x i ⊞₂ z i) (pointSubmodule i ⊞₂ z i) (L.evalIdentity_14 (ν i) ξ), hDistBoundIdentity i]
    beta_reduce
    linarith [dist_triangle4_left (spanToList (fun l => g l • (x i ⊞₂ z i)) N) (spanToList (fun l => L.evalIdentity_14 (ν i) (Ψ l ξ)) N) (z i)
      (L.evalIdentity_14 (ν i) (spanToList (fun l => Ψ l ξ) N)), dist_comm (L.evalIdentity_14 (ν i) (spanToList (fun l => Ψ l ξ) N))
      (spanToList (fun l => L.evalIdentity_14 (ν i) (Ψ l ξ)) N)]
  have sq := pow_le_pow_left₀ (valueNonneg_81 _) triImpl 2
  have cross := mul_le_mul_of_nonneg_right (completionIdentityLeToReal h hValuePos_4 hA).1 (show 0 ≤ τ + κ + ε by positivity)
  have hMulLeMulOfNonnegLeftIdentity_53 := mul_le_mul_of_nonneg_left hFinFib hValuePos_4
  rw [subalgebraEndEqCompletionIdentity, subalgebraEndEqCompletionIdentity]
  linarith

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
