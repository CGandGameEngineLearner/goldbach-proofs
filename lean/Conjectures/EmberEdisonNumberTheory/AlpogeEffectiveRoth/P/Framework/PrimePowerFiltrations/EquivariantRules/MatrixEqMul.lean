module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MoveMulUnionComm
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.SubPower

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0 FiniteMassSubmoduleSystem

theorem rNonpos {r D : ℝ} (h : ∀ N : ℕ, 0 < N → N * r ≤ D * √N) : r ≤ 0 := by
  by_contra! hr
  obtain ⟨N, hN⟩ := exists_nat_gt ((D / r) ^ 2)
  have pos : (0 : ℝ) < N := (sq_nonneg _).trans_lt hN
  have h₁ : D < √N * r := (div_lt_iff₀ hr).1 (Real.lt_sqrt_of_sq_lt hN)
  have h₂ := h N (Nat.cast_pos.1 pos)
  have h₃ := mul_lt_mul_of_pos_right h₁ (Real.sqrt_pos.2 pos)
  rw [mul_right_comm, Real.mul_self_sqrt pos.le] at h₃
  linarith

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X]

theorem mulIdentity_533 {z : ℕ → X} {c : ℝ} (hc : 0 ≤ c) (hn : ∀ i, radius (z i) = c)
    (h : ∀ N, conePairing (succBoxMem z N) (z N) = 0) (N : ℕ) : radius (succBoxMem z N) = c * √N := by
  have sq : radius (succBoxMem z N) ^ 2 = c ^ 2 * N := by
    induction N with
    | zero => simp [succBoxMem]
    | succ N ih => rw [succBoxMem, powEqMatrix, ih, hn, h]; push_cast; ring
  rw [← Real.sqrt_sq (valueNonneg _), sq, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

theorem SmulBoxSpanDisjointUnionRightData.succBoxMem {𝒦 : Set X} (h : SmulBoxSpanDisjointUnionRightData 𝒦) {z : ℕ → X} {N : ℕ} (hz : ∀ i < N, z i ∈ 𝒦) : succBoxMem z N ∈ 𝒦 := by
  induction N with
  | zero => exact h.zero
  | succ N ih => exact h.box _ (ih fun i hi => hz i (by omega)) _ (hz N (by omega))

variable [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X] [SMulCommClass mixedRenamingGroup ℝ≥0 X]
theorem rNonposRoot {x : X} (g : ℕ → mixedRenamingGroup) (h : ∀ N, conePairing (succBoxMem (fun i => g i • x) N) (g N • x) = 0) : IsPolarToInvariants x := by
  intro p hp
  refine rNonpos (D := radius p * radius x) fun N _ => ?_
  have hn : ∀ i, radius (g i • x) = radius x := fun i => by rw [radius, ← valueEqZero_4 (g i), _root_.dist_smul, radius]
  have h₁ := rangeLeMatrix p (fun i => g i • x) N
  have h₂ : ∀ i, conePairing p (g i • x) = conePairing x p := fun i => by rw [← hp (g i), matrixIdentity_11, hp, matrixIdentity]
  simp only [h₂, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc, ← mulIdentity_533 (valueNonneg x) hn h]
  exact h₁.trans ((le_abs_self _).trans (matrixLeMul _ _))

theorem mulBoundInProof_63 {I σ J} (h : DepConditionCondition ∅ I σ J) {x : X} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) {N : ℕ}
    (pos : 0 < N) : radius (succBoxMem (fun i => σ i • x) N) ≤ radius x * √N := by
  have hN' : (0 : ℝ) < N := Nat.cast_pos.2 pos
  have h₁ := distLePow_17 h (u := x) (by simpa using hx) pos
  rw [projMatrixEqPolynomialIff hx, (matrixConditionIffPolynomialIff x).1 hN, ← radius, spanToList, valuationIdentity_3, NNReal.coe_inv, NNReal.coe_natCast, mul_pow, inv_pow,
    inv_mul_le_iff₀ (by positivity)] at h₁
  refine (pow_le_pow_iff_left₀ (valueNonneg _) (mul_nonneg (valueNonneg _) (Real.sqrt_nonneg _)) two_ne_zero).1 ?_
  rw [mul_pow, Real.sq_sqrt hN'.le]
  refine h₁.trans_eq ?_
  field_simp
end Cone

variable {K : Type} [Field K] {W : GaussianGeometry K} {ι : Type} [Fintype ι]

theorem valueEqZero_92 {x : W.M.F} (h : IsPolarToInvariants x) : x.firstMoment = 0 := by
  have inv : ∀ c, IsRenamingInvariant (L2Filtration.const c : W.M.F) := fun c g =>
    L2Filtration.constIdentity_6 _ (W.rank_act g Unit) ((W.act.hom g).app Unit).map_top' c
  have h₁ := h _ (inv 1)
  have h₂ := h _ (inv (-1))
  rw [matrixIdentity, L2Filtration.matrixEqMul] at h₁ h₂
  linarith

theorem rangeBound_48 (z : ℕ → W.M.F) (S : W.M.Sub ι) (N : ℕ) :
    ∑ i ∈ Finset.range N, stepSub (z i) S ≤ stepSub (succBoxMem z N) S := by
  induction N with
  | zero =>
    have e : stepSub_3 (0 : W.M.F) S = 0 := funext fun a => by
      rw [stepSub_3, L2Filtration.stepEqBot]; split_ifs <;> simp [FiniteMassSubmoduleSystem.rank_bot]
    simp [succBoxMem, stepSub, e]
  | succ N ih => rw [Finset.sum_range_succ, succBoxMem]; linarith [addBound_190 (succBoxMem z N) (z N) S]

theorem actIdentity_15 (g : mixedRenamingGroup) (x : W.M.F) (S : W.M.Sub ι) : stepSub (g • x) ((W.act.hom g).app ι S) = stepSub x S := by
  simp only [stepSub, stepSub_3, W.arithmeticActionLeftMulMatrix, W.stepEqAct, ← SubmoduleSystem.Hom.appIdentity_11, ← SubmoduleSystem.Hom.appIdentity, W.rank_act]

theorem moveIdentity_13 {I : Finset MixedAlphabetIndex} {x : PartitionPath MixedAlphabetIndex} (h : x.IsFiltrationOn I) : RenamingDisjointCondition I (W.F x) := fun g _ hg hd => by
  rw [W.arithmeticActionLeftMulMatrix, W.moveIdentity g ⟨I, h⟩, h.moveEqX hg hd.symm]

theorem actEqS {I : Finset MixedAlphabetIndex} {S : W.M.Sub ι} (hS : SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι S) :
    ∃ I', Disjoint I I' ∧ ∀ (g : mixedRenamingGroup) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι S = S := by
  have two : ∀ {ι : Type} [Fintype ι] {A B : W.M.Sub ι},
      (∃ I', Disjoint I I' ∧ ∀ (g : mixedRenamingGroup) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι A = A) →
      (∃ I', Disjoint I I' ∧ ∀ (g : mixedRenamingGroup) J, Renaming g.1 J → Disjoint I' J → (W.act.hom g).app ι B = B) →
      ∃ I', Disjoint I I' ∧ ∀ (g : mixedRenamingGroup) J, Renaming g.1 J → Disjoint I' J →
        (W.act.hom g).app ι A = A ∧ (W.act.hom g).app ι B = B := fun ⟨I₁, d₁, h₁⟩ ⟨I₂, d₂, h₂⟩ =>
    ⟨I₁ ∪ I₂, Finset.disjoint_union_right.2 ⟨d₁, d₂⟩, fun g J hg hd =>
      ⟨h₁ g J hg (Finset.disjoint_union_left.1 hd).1, h₂ g J hg (Finset.disjoint_union_left.1 hd).2⟩⟩
  induction hS with
  | gen h =>
    obtain ⟨I', hd, x, a, -, hx, rfl⟩ := h
    exact ⟨I', hd, fun g J hg hJImpl => congrArg (L2Filtration.step · a) (moveIdentity_13 hx g J hg hJImpl)⟩
  | bot => exact ⟨∅, by simp, fun g _ _ _ => SubmoduleSystem.Hom.appEqBot _⟩
  | inf _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [SubmoduleSystem.Hom.appIdentity, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | sup _ _ ha hb =>
    exact (two ha hb).imp fun _ h => ⟨h.1, fun g J hg hd => by
      rw [SubmoduleSystem.Hom.appIdentity_3, (h.2 g J hg hd).1, (h.2 g J hg hd).2]⟩
  | map t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [SubmoduleSystem.Hom.app_map, h.2 g J hg hd]⟩
  | comap t _ ha => exact ha.imp fun _ h => ⟨h.1, fun g J hg hd => by rw [SubmoduleSystem.Hom.app_comap, h.2 g J hg hd]⟩

theorem valueNonpos_21 {I : Finset MixedAlphabetIndex} {x : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x) {S : W.M.Sub ι}
    (hS : SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι S) : stepSub x S ≤ 0 := by
  obtain ⟨I', hd, fix⟩ := actEqS hS
  obtain ⟨σ, J, hσ, hJImpl⟩ := integralEqSum (Finset.disjoint_empty_left I) I'
  obtain ⟨C, hC, le⟩ := mulNonneg S
  refine rNonpos (D := C * radius x) fun N pos => ?_
  have e : ∀ i, stepSub (σ i • x) S = stepSub x S := fun i => by
    rw [← actIdentity_15 (σ i) x S,
      fix (σ i) _ (hσ.elimNeZero i).renaming.1 (Finset.disjoint_union_right.2 ⟨hd.symm, (hJImpl i).symm⟩)]
  have h₁ := rangeBound_48 (fun i => σ i • x) S N
  simp only [e, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h₁
  rw [mul_assoc]
  exact h₁.trans ((le _).trans (mul_le_mul_of_nonneg_left (mulBoundInProof_63 hσ hN hx pos) hC))

theorem valueEqZero_304 {I : Finset MixedAlphabetIndex} {x : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x)
    (ind : ∀ U ∈ subInProof_66 W I, conePairing (L2Filtration.ofLatticeElement U) x = 0) {S : W.M.Sub ι} (hS : SubmoduleSystem.GeneratedBy (subInProof_66 W I) ι S) :
    stepSub x S = 0 :=
  valueEqZero_301 (valueEqZero_92 hN) (fun _ _ _ h => valueNonpos_21 hN hx h) (fun U hU => by rw [matrixIdentity_250, ind U hU]) hS

theorem matrixEqZero_31 {I : Finset MixedAlphabetIndex} {x y : W.M.F} (hN : IsPolarToInvariants x) (hx : RenamingDisjointCondition I x)
    (ind : ∀ U ∈ subInProof_66 W I, conePairing (L2Filtration.ofLatticeElement U) x = 0) (hy : StepIntegrableCondition W I y) : conePairing x y = 0 :=
  matrixEqZero_56 (valueEqZero_92 hN) (fun _ hS => valueEqZero_304 hN hx ind hS) hy

theorem matrixEqMul_18 {U : W.M.Sub Unit} {x : W.M.F} (h : ∀ a, rank (U ⊓ x.step a) = rank U * rank (x.step a)) :
    conePairing (L2Filtration.ofLatticeElement U) x = rank U * x.firstMoment := by
  have top : rank (⊤ : W.M.Sub Unit) = 1 := W.mass
  rw [← one_mul x.firstMoment, ← L2Filtration.matrixEqMul, ← L2Filtration.topEqConst, L2Filtration.stepIdentity_3, L2Filtration.stepIdentity_3,
    ← integral_const_mul]
  simp only [subCardEq, h, top, top_inf_eq, mul_sub, mul_ite, mul_one, mul_zero]

end ArithmeticProofFramework.ResidueGeometry
