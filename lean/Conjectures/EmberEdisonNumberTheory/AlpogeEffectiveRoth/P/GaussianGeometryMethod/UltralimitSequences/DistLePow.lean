module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.InfDepth
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.XBelow
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.OfDiscrete
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.UltralimitSequences.ElimLePow

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace ArithmeticProofFramework.Ultralimits
open OptionMapProdMapTheory

theorem leSelfAddLtOrGe {n : ℕ} (o : Fin n) (i : ℕ) : SubMembershipCondition (infInProof o (i + 1)) (infInProof o i) := by
  have up : ∀ l, subMembership (infInProof o (i + 1)) l ≤ subMembership (infInProof o i) l + 1 := fun l => by
    rw [addEqElim, subMembershipIdentity, subMembershipIdentity_16]
    split_ifs <;> simp
  refine fun l => ⟨?_, up l, ?_⟩
  · rw [addEqElim, subMembershipIdentity]
    exact le_self_add
  · rcases lt_or_ge l o with h | h
    · have := subMembershipIdentity_3 (infInProof o i) ⟨l, by omega⟩
      rw [infInProof, ite_eq_right (Fin.ne_of_lt h), ite_eq_left (Fin.lt_def.2 h), add_comm] at this
      exact (up (l + 1)).trans this.ge
    · rw [subMembershipEqZero_3 o _ (by omega)]
      exact zero_le

theorem exactsLeRflLe_2 {n : ℕ} (o : Fin n) {t t' : ℝ≥0} (h : t ≤ t') (l : ℕ) : subMembership (elimInProof_7 o t) l ≤ subMembership (elimInProof_7 o t') l := by
  rw [subMembershipIdentity_16, subMembershipIdentity_16]
  split_ifs
  exacts [h, le_rfl]

namespace ConeActMulActionDepthData
open UltrafilterFilterAtTopUniformOnData
variable {R : UltrafilterFilterAtTopUniformOnData} (W : ConeActMulActionDepthData R) {σ : Type} [Fintype σ] {o : Fin R.n}

theorem mulIdentity_332 {X z} (h : R.MeasureUniformOnCondition X z) (s t : ℝ≥0) : W.elimInProof_26 o (s * t) X = s • W.elimInProof_26 o t X := by
  rw [elimInProof_26, elimInProof_26, ← W.combIdentityFamEq (FamImpl.famInProof_2 h)]
  refine congrArg (W.K _) (funext fun p => ?_)
  simp [elimInProof_7]

theorem powIdentity_73 {X z} (h : R.MeasureUniformOnCondition X z) (t : ℝ≥0) : idealEqLog (W.elimInProof_26 o t X) ^ 2 = t ^ 2 * ((o + 1) * W.κ) := by
  rw [MetricSpaceZeroMulActionCombClass.powEqFinrank, elimInProof_26, W.matrixEqMin (FamImpl.famInProof_2 h), Fintype.sum_unique]
  simp only [mul_assoc, ← Finset.mul_sum, elimEqMul, min_self]
  ring

theorem mulBoundInProof_40 {X z} (h : R.MeasureUniformOnCondition X z) (t : ℝ≥0) : idealEqLog (W.elimInProof_26 o t X) ≤ t * √W.z2Impl := by
  have hκ := W.hValuePos_7.le
  have ho : ((o : ℕ) : ℝ) + 1 ≤ R.n := by exact_mod_cast o.2
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [W.powIdentity_73 h, mul_pow, Real.sq_sqrt (by unfold z2Impl; positivity), z2Impl]
  gcongr

theorem rangeMembership_4 {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (t : ℝ≥0) (α : σ) : W.elimInProof_26 o t (Z α) ∈ Set.range (W.K Z) := by
  classical
  exact ⟨_, W.iteEqRightIteEqLeftGt h α (elimInProof_7 o t)⟩

theorem sumEqZeroGt [DecidableEq σ] {Z : σ → submoduleProjectiveVarieties} (h : FamImpl R Z) (a : σ × Fin R.n → ℝ≥0) (α : σ) {t : ℝ≥0}
    (ha : ∀ j, a (α, j) = elimInProof_7 o t j) :
    W.K Z a = W.elimInProof_26 o t (Z α) ⊞ W.K Z (fun p => if p.1 = α then 0 else a p) ∧
      matrixInProof (W.elimInProof_26 o t (Z α)) (W.K Z fun p => if p.1 = α then 0 else a p) = 0 := by
  have split : a = (fun p => if p.1 = α then elimInProof_7 o t p.2 else 0) + fun p => if p.1 = α then 0 else a p := by
    funext ⟨β, j⟩
    by_cases hβ : β = α <;> simp [hβ, ha]
  rw [elimInProof_26, ← W.iteEqRightIteEqLeftGt h α (elimInProof_7 o t), ← W.addIdentity_24 h, ← split, W.matrixEqMin h]
  refine ⟨rfl, Finset.sum_eq_zero fun β _ => ?_⟩
  by_cases hβ : β = α <;> simp [hβ]

private theorem distLeMul_34 {X Y : submoduleProjectiveVarieties} {x y} (h : R.LocMeasureCondition_2 ![X, Y] ![x, y]) (r : ℕ) :
    dist (W.K ![X, Y] (ofDiscreteInProof (infInProof o) r)) (W.elimInProof_26 o r X) ≤ (o : ℕ) * √W.z2Impl := by
  have hF := FamImpl.famInProof_2 h
  have hζ : W.elimInProof_26 o r X = W.K ![X, Y] fun p => elimInProof_7 o (![r, 0] p.1 : ℕ) p.2 := by
    refine (W.iteEqRightIteEqLeftGt hF 0 (elimInProof_7 o r)).symm.trans (congrArg _ (funext fun ⟨α, j⟩ => ?_))
    fin_cases α <;> simp [elimInProof_7]
  have hκ := W.hValuePos_7.le
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [hζ, W.distEqMin hF, mul_pow, Real.sq_sqrt (by unfold z2Impl; positivity)]
  simp only [ofDiscreteInProof, ← mul_assoc, ← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun α _ => elimLePow o _) hκ).trans_eq ?_
  rw [Fin.sum_univ_two, z2Impl]
  ring

theorem distLeMul_68 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hr : 0 < r) (hl : W.DepLamCondition 𝔭 𝔖 r z)
    {Z Y : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 ![Z, Y] ![z 0, z r]) :
    dist (W.ν 𝔭 (W.elimInProof_26 o r Z)) (W.ν 𝔭 (W.elimInProof_26 o r (Z + (𝔭.finInf ^ r) • Y))) ≤ 2 * (o : ℕ) * √W.z2Impl := by
  obtain ⟨h', e⟩ := finInfIdentity (leSelfAddLtOrGe o) hWeightedHomogeneousComponent hc hr hl h
  have d := (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 (o := o) h r)
  have d' := (W.hDistBound 𝔭 _ _ hWeightedHomogeneousComponent).trans (W.distLeMul_34 (o := o) h' r)
  rw [← e] at d'
  linarith [dist_triangle_left (W.ν 𝔭 (W.elimInProof_26 o r Z)) (W.ν 𝔭 (W.elimInProof_26 o r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.K ![Z, Y] (ofDiscreteInProof (infInProof o) r)))]

theorem distLeMul_23 {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {r z} (hl : W.DepLamCondition 𝔭 𝔖 r z) {Z Y : submoduleProjectiveVarieties}
    (hZImpl : R.MeasureUniformOnCondition Z (z 0)) (hY : ∀ i, Loc (Y i))
    (hi : R.FilterRealCondition fun i => fderivEqAdd (productUniformMeasure.map fun ω => (Z i ω, Y i ω)) ((productUniformMeasure.map (Z i)).prod (productUniformMeasure.map (Y i))))
    (hb : R.BelowInProof Y fun i => Real.exp (z r i) / R.J i) :
    dist (W.ν 𝔭 (W.elimInProof_26 o r Z)) (W.ν 𝔭 (W.elimInProof_26 o r (Z + (𝔭.finInf ^ r) • Y))) ≤ 4 * (o : ℕ) * √W.z2Impl := by
  have small : R.BelowInProof ((𝔭.finInf ^ r) • Y) fun i => 1 * Real.exp (z 0 i) / R.J i := by
    refine MeasureRealNonnegMeasureRealMonoTheory.belowInProof_2 hb _ ?_
    filter_upwards [MeasureRealNonnegMeasureRealMonoTheory.finInfLeExp hl r le_rfl, IndexOfDiscreteTheory.valuePos_18] with i h hJImpl
    rw [Pi.pow_apply, abs_of_nonneg (by exact_mod_cast pow_nonneg (MeasureRealNonnegMeasureRealMonoTheory.finInfNonneg 𝔭 i) r), one_mul, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast h) hJImpl.le
  have hZ' : R.MeasureUniformOnCondition (Z + (𝔭.finInf ^ r) • Y) (z 0) :=
    (addGt_9 hZImpl (fun _ => hY) (yGt (hZImpl.1 ()) hY hi) (fun i y => (𝔭.finInf ^ r) i * y ()) ⟨1, small⟩).1
  rcases r.eq_zero_or_pos with rfl | hr
  · rw [Nat.cast_zero, ← zero_mul 0, W.mulIdentity_332 hZImpl, W.mulIdentity_332 hZ', MetricSpaceZeroMulActionCombClass.zero_smul', MetricSpaceZeroMulActionCombClass.zero_smul', dist_self]
    positivity
  have l : ∀ α i, Loc (![Z, Y] α i) := fun α => by
    fin_cases α
    exacts [hZImpl.1 (), hY]
  obtain ⟨T, hT, hind⟩ := indepFunGt l (hl.1 r le_rfl).2
  have hTi := zeroGtCongr (R := R) (hT.1 ()) l hind
  obtain ⟨hT', ncardInProof_7⟩ := addGt_9 hT l hTi (fun _ x => x 1) ⟨1, by
    simp only [one_mul]
    exact hb⟩
  have c₁ : R.LocMeasureCondition_2 ![Z, T + Y] ![z 0, z r] :=
    optionFinCases hZImpl hT' (ncardInProof_7.comp (hT'.1 ()) l fun _ _ x => x 0)
  have c₂ : R.LocMeasureCondition_2 ![Z + (𝔭.finInf ^ r) • Y, T] ![z 0, z r] :=
    optionFinCases hZ' hT (hTi.comp (hT.1 ()) l fun _ i x => x 0 + (𝔭.finInf ^ r) i * x 1)
  have d₁ := W.distLeMul_68 (o := o) hWeightedHomogeneousComponent hc hr hl c₁
  have d₂ := W.distLeMul_68 (o := o) hWeightedHomogeneousComponent hc hr hl c₂
  rw [smul_add, ← add_assoc, add_right_comm] at d₁
  linarith [dist_triangle_right (W.ν 𝔭 (W.elimInProof_26 o r Z)) (W.ν 𝔭 (W.elimInProof_26 o r (Z + (𝔭.finInf ^ r) • Y)))
    (W.ν 𝔭 (W.elimInProof_26 o r (Z + (𝔭.finInf ^ r) • Y + (𝔭.finInf ^ r) • T)))]

theorem distLePow_8 [DecidableEq σ] {𝔭 : valuationSubringInProof} (hWeightedHomogeneousComponent : 𝔭.SubringLamCondition R) {𝔖} (hc : W.RangeValuationSubringCondition 𝔭 𝔖) {Z : σ → submoduleProjectiveVarieties} {z}
    (hz : ∀ α, z α ∈ 𝔖) (α : σ) {Z' : submoduleProjectiveVarieties} (h : R.LocMeasureCondition_2 Z z) (h' : R.LocMeasureCondition_2 (Function.update Z α Z') z)
    (a : σ × Fin R.n → ℝ≥0) {t : ℝ≥0} (ha : ∀ j, a (α, j) = elimInProof_7 o t j) {δ : ℝ}
    (hδ : dist (W.ν 𝔭 (W.elimInProof_26 o t (Z α))) (W.ν 𝔭 (W.elimInProof_26 o t Z')) ≤ δ) :
    dist (W.ν 𝔭 (W.K Z a)) (W.ν 𝔭 (W.K (Function.update Z α Z') a)) ^ 2 ≤ 8 * δ * idealEqLog (W.K Z a) + 4 * δ ^ 2 := by
  have hF := FamImpl.famInProof_2 h
  have hF' := FamImpl.famInProof_2 h'
  set sumMemSubmodule_2 : σ × Fin R.n → ℝ≥0 := fun p => if p.1 = α then 0 else a p with hrestImpl
  have statement_eq_proof_type : W.K (Function.update Z α Z') sumMemSubmodule_2 = W.K Z sumMemSubmodule_2 := W.embeddingSubtypeEq hF' hF _ fun β ⟨j, hj⟩ =>
    Function.update_of_ne (fun e => hj (ite_eq_left e)) _ _
  obtain ⟨e, p⟩ := W.sumEqZeroGt hF a α ha
  obtain ⟨e', p'⟩ := W.sumEqZeroGt hF' a α ha
  rw [← hrestImpl] at e p
  rw [← hrestImpl, statement_eq_proof_type, Function.update_self] at e' p'
  have hcd : W.contDiffAtEqFderiv 𝔭 (W.K Z sumMemSubmodule_2) (W.elimInProof_26 o t (Z α)) = 0 := hc Z z h hz _ (W.rangeMembership_4 hF t α) _ ⟨sumMemSubmodule_2, rfl⟩
  have h4 := ProbabilityTheoryMeasurableIdTheory.distLePow_3 W hWeightedHomogeneousComponent (p.trans p'.symm).le hδ
  rw [hcd, mul_zero, add_zero, ← e, ← e'] at h4
  have hω : idealEqLog (W.K Z sumMemSubmodule_2) ≤ idealEqLog (W.K Z a) := by
    refine abs_le_of_sq_le_sq' ?_ dist_nonneg |>.2
    rw [MetricSpaceZeroMulActionCombClass.powEqFinrank (W.K Z a), e, MetricSpaceZeroMulActionCombClass.hMatrixIdentity, p, ← MetricSpaceZeroMulActionCombClass.powEqFinrank, ← MetricSpaceZeroMulActionCombClass.powEqFinrank]
    linarith [sq_nonneg (idealEqLog (W.elimInProof_26 o t (Z α)))]
  have h0 : 0 ≤ δ := dist_nonneg.trans hδ
  refine h4.trans ?_
  gcongr

end ConeActMulActionDepthData
end ArithmeticProofFramework.Ultralimits
