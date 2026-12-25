module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.CentralLimitModels.DetGtFromBlocks
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModels.StepRankIntegrals.InrBoundLeSum

@[expose] public section

open MeasureTheory Filter Topology Set
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.AntitoneIoiTheory

variable (Z : PowerInvariantGaussianModel) {ℓ : ℕ} (hℓ : ℓ.Prime) (R : ClosedSubUZeroData PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ)) (hp : ValuationBoundCondition PartitionPath.IsFinitelySupportedFiltration (Z.Δ ℓ))
  {ρ κ : Type} [Fintype ρ] [Fintype κ]
include hℓ hp

theorem normIdentity_6 {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFinitelySupportedFiltration) (β : ℝ) : R.T.IsPure (R.mvPolynomialEqLam x β) :=
  (R.normIdentity_6 aevalIffImpMap (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hp hx β).1

theorem submoduleSystemBound_10 (v : Matrix ρ κ ℤ) {x : κ → PartitionPath MixedAlphabetIndex} (hx : ∀ i, (x i).IsFinitelySupportedFiltration) (b : κ → ℝ) :
    SubmoduleSystem.Sub.isUnitGtElim v (fun i => R.mvPolynomialEqLam (x i) (b i)) ∈ R.T.C ρ ∧
      SubmoduleSystem.Sub.isUnitGtElim v (fun i => R.mvPolynomialEqLam (x i) (b i)) ≤ R.T.o.pow ρ :=
  ⟨ClosedSubmoduleSystem.submoduleSystemMembership_2 v fun i => (normIdentity_6 Z hℓ R hp (hx i) _).1,
    supLeLe v fun i => (normIdentity_6 Z hℓ R hp (hx i) _).2.1.trans (SubmoduleSystem.Sub.nIdentity _).le⟩

theorem inrBoundIdentity_12 [DecidableEq ρ] {s : FilteredColumnSystem MixedAlphabetIndex ρ κ} (hs : s.IsAdmissible PartitionPath.IsFinitelySupportedFiltration) :
    ∫ b, (R.T.localRank (R.T.inrBound (R.subInProof_19 s b)) - if b < 0 then (Fintype.card ρ : ℝ) else 0) = Z.J s := by
  obtain ⟨int, normLeEval⟩ := R.integrablePos aevalIffImpMap (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hp s hs
  have valid : ∀ {ξ : ℝ}, 0 < ξ → (s.evalIff ξ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration :=
    fun hξ => ⟨fun i => aevalIffImpMap.scale (hs.1 i) hξ, hs.2⟩
  refine le_antisymm ?_ ?_
  ·
    have pos : ∀ n : ℕ, (0 : ℝ) < n + 1 := fun n => n.cast_add_one_pos
    have mem := fun b => submoduleSystemBound_10 Z hℓ R hp s.v hs.1 fun i => b - s.β i
    refine le_of_tendsto' (integral_tendsto_of_tendsto_of_monotone (fun n : ℕ => (normLeEval _ 1 (pos n) one_pos).1) int
      (.of_forall fun b n n' h => ?_) (.of_forall fun b => ?_)) fun n => aLeB_6 fun ξ hξ =>
        (normLeEval _ ξ (pos n) hξ).2.1.trans ((Z.model.primeDefectAxioms.le ℓ hℓ _ (valid hξ)).trans (Z.model.scale s ξ hξ hs).le)
    · exact sub_le_sub_right (monotoneOnGtIoi (mem b).1 (mem b).2 (pos n) (pos n') (by simpa using h)) _
    · exact ((ClosedSubmoduleSystem.inrBoundBound (mem b).1 (mem b).2).2.2.comp
        (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)).sub_const _
  ·
    obtain ⟨C, hC⟩ := matrixLeLam s.v
    refine aLeB_6 (C := C / Real.log ℓ) fun ξ hξ => le_trans ?_ (normLeEval 1 ξ one_pos hξ).2.2
    rw [← Z.model.scale s ξ hξ hs, sub_le_comm, le_div_iff₀' (Real.log_pos (by exact_mod_cast hℓ.one_lt))]
    exact logLeC_2 Z hℓ (valid hξ) hC

variable (v : Matrix ρ κ ℤ) {x : κ → PartitionPath MixedAlphabetIndex} (hx : ∀ i, (x i).IsFinitelySupportedFiltration) (b : κ → ℝ)

omit hℓ hp in
variable (x) in
def inrBoundSubmoduleSystem (t : ℝ) : ℝ := R.T.localRank (R.T.inrBound (SubmoduleSystem.Sub.isUnitGtElim v fun i => R.mvPolynomialEqLam (x i) (t + b i)))

omit hℓ hp in
variable (x) in
def stepInProof_6 (t : ℝ) : ℝ := FiniteMassSubmoduleSystem.rank (M := Z.M) (SubmoduleSystem.Sub.isUnitGtElim (intMatrixCast ℚ v) fun i => (Z.F (x i)).step (t + b i))

include hx
theorem antitoneInProof_11 : Antitone (inrBoundSubmoduleSystem Z R v x b) := fun _ _ h =>
  inrBoundBound_3 (submoduleSystemBound_10 Z hℓ R hp v hx _).1 (submoduleSystemBound_10 Z hℓ R hp v hx _).1 (submoduleSystemBound_10 Z hℓ R hp v hx _).2
    (iSupMonoLe v fun i => R.antitoneInProof_4 aevalIffImpMap (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hp (hx i) (add_le_add h le_rfl))

omit hℓ hp hx in
theorem antitoneStep : Antitone (stepInProof_6 Z v x b) := fun _ _ h =>
  FiniteMassSubmoduleSystem.powLePowLeftSuccLeSuccLe (iSupMonoLe _ fun i => (Z.F (x i)).anti (add_le_add h le_rfl))

theorem subLeNorm_3 {ε : ℝ} (hε : 0 < ε) : inrBoundSubmoduleSystem Z R v x b (-ε) - inrBoundSubmoduleSystem Z R v x b 0 ≤
    ∑ i, (gaussianRealReal (x i).norm (b i - ε) - gaussianRealReal (x i).norm (b i)) := by
  have hf := Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ
  refine (inrBoundLeSum v (fun i => normIdentity_6 Z hℓ R hp (hx i) _) (fun i => normIdentity_6 Z hℓ R hp (hx i) _)
    fun i => R.antitoneInProof_4 aevalIffImpMap hf hp (hx i) (by linarith)).trans_eq ?_
  simp only [(R.normIdentity_6 aevalIffImpMap hf hp (hx _) _).2, zero_add, neg_add_eq_sub]

omit hℓ hp in
theorem stepLeNorm {ε : ℝ} (hε : 0 < ε) : stepInProof_6 Z v x b (-ε) - stepInProof_6 Z v x b 0 ≤
    ∑ i, (gaussianRealReal (x i).norm (b i - ε) - gaussianRealReal (x i).norm (b i)) := by
  refine (eNNRealToRealSum _ fun i => (Z.F (x i)).anti (by linarith)).trans_eq ?_
  simp only [Z.rep.stepEqNorm aevalIffImpMap Z.model (hx _), zero_add, neg_add_eq_sub]

section Cut
variable [DecidableEq ρ]

omit hℓ hp hx in
variable (x) in
def aevalEqRange (δ : ℝ) : FilteredColumnSystem MixedAlphabetIndex ρ (κ ⊕ ρ) :=
  ⟨Matrix.fromCols v 1, Sum.elim x fun _ => PartitionPath.zero, Sum.elim (fun i => -b i) fun _ => δ⟩

omit hℓ hp [Fintype ρ] [Fintype κ] in
theorem isAdmissibleInProof_10 (δ : ℝ) : (aevalEqRange v x b δ).IsAdmissible PartitionPath.IsFinitelySupportedFiltration :=
  ⟨by rintro (i | j); exacts [hx i, aevalIffImpMap.zero], fun j => ⟨.inr j, fun _ => Matrix.one_apply⟩⟩

theorem inrBoundEqCard_2 (δ t : ℝ) : R.T.localRank (R.T.inrBound (R.subInProof_19 (aevalEqRange v x b δ) t)) =
    if t ≤ δ then (Fintype.card ρ : ℝ) else inrBoundSubmoduleSystem Z R v x b t := by
  rw [ClosedSubUZeroData.subInProof_19, aevalEqRange, matrixEqInl_4 v fun _ => R.aevalIffEqBot_2 aevalIffImpMap (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hp (t - δ)]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  split_ifs
  · rw [sup_eq_right.2 (submoduleSystemBound_10 Z hℓ R hp v hx _).2, inrBoundEqCard]
  · rw [SubmoduleSystem.Sub.subEqBot_8, sup_bot_eq, inrBoundSubmoduleSystem]

omit hℓ hp hx in
theorem stepCardEqCard (δ t : ℝ) : stepCard (aevalEqRange v x b δ).v (fun i => Z.F ((aevalEqRange v x b δ).x i)) (aevalEqRange v x b δ).β t =
    (if t ≤ δ then (Fintype.card ρ : ℝ) else stepInProof_6 Z v x b t) - if t < 0 then (Fintype.card ρ : ℝ) else 0 := by
  have e : intMatrixCast ℚ (Matrix.fromCols v (1 : Matrix ρ ρ ℤ)) = Matrix.fromCols (intMatrixCast ℚ v) 1 := by
    rw [intMatrixCast, Matrix.fromCols_map, Matrix.map_one _ Int.cast_zero Int.cast_one]
  rw [stepCard, submoduleSystemIdentity_5, aevalEqRange, e, matrixEqInl_4 (V := (Z.F PartitionPath.zero).step (t - δ)) _ fun _ => rfl,
    Z.rep.zero, L2Filtration.stepEqBot]
  simp only [Sum.elim_inl, sub_neg_eq_add, sub_nonpos]
  congr 1
  split_ifs
  · rw [SubmoduleSystem.Sub.subEqTop_3, sup_top_eq, FiniteMassSubmoduleSystem.rank_top_eq_card_mul_mass, Z.rep.mass, mul_one]
  · rw [SubmoduleSystem.Sub.subEqBot_8, sup_bot_eq, stepInProof_6]

theorem integralEqStep {s t : ℝ} (h : s ≤ t) :
    ∫ r in s..t, inrBoundSubmoduleSystem Z R v x b r = ∫ r in s..t, stepInProof_6 Z v x b r := by
  refine integralIdentity_11 (e := fun t => if t < 0 then (Fintype.card ρ : ℝ) else 0) (m := Fintype.card ρ)
    (antitoneInProof_11 Z hℓ R hp v hx b) (antitoneStep Z v b) (fun δ => ?_) (fun δ => ?_) (fun δ => ?_) h
  · simpa only [inrBoundEqCard_2 Z hℓ R hp v hx] using
      (R.integrablePos aevalIffImpMap (Z.model.primeDefectAxioms.columnFunctionalAxioms ℓ hℓ) hp _ (isAdmissibleInProof_10 v hx b δ)).1
  · simp only [← stepCardEqCard]
    exact integrableInProof_2 Z.rep.mass (isAdmissibleInProof_10 v hx b δ).2 _ _
  · simp only [← stepCardEqCard, ← inrBoundEqCard_2 Z hℓ R hp v hx]
    rw [inrBoundIdentity_12 Z hℓ R hp (isAdmissibleInProof_10 v hx b δ), ← Z.rep.deg _ (isAdmissibleInProof_10 v hx b δ), diteEqLeftOfFintypeGt, jd]
end Cut

theorem stepIdentity_46 : inrBoundSubmoduleSystem Z R v x b 0 = stepInProof_6 Z v x b 0 := by
  classical
  have tail := tendsto_finsetSum Finset.univ fun i _ =>
    (tendstoGtSub (x i).norm (b i)).sub_const (gaussianRealReal (x i).norm (b i))
  simp only [sub_self, Finset.sum_const_zero] at tail
  exact le_antisymm
    (limConstAddLe (antitoneInProof_11 Z hℓ R hp v hx b) (antitoneStep Z v b)
      (integralEqStep Z hℓ R hp v hx b) tail fun _ => stepLeNorm Z v hx b)
    (limConstAddLe (antitoneStep Z v b) (antitoneInProof_11 Z hℓ R hp v hx b)
      (fun h => (integralEqStep Z hℓ R hp v hx b h).symm) tail fun _ => subLeNorm_3 Z hℓ R hp v hx b)

end ArithmeticProofFramework.AntitoneIoiTheory
