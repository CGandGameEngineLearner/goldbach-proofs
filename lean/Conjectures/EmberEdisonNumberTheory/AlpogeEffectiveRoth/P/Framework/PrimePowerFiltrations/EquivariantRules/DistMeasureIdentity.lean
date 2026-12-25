module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.LevelLift
open RadialMetricAction IsCompleteCAT0

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type}

theorem spanIdentity {s : Finset σ} {u v : σ → X} (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  rw [boxSum, boxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]

theorem spanIdentity_14 [DecidableEq σ] {a b : σ} (h : a ≠ b) (u : σ → X) : boxSum {a, b} u = u a ⊞₂ u b := by
  have perm : ({a, b} : Finset σ).toList.Perm [a, b] := by
    simpa using Finset.toList_insert (s := {b}) (a := a) (by simpa using h)
  rcases List.perm_pair.1 perm with e | e <;> simp [boxSum, e, boxMidIdentityEq (u b)]

theorem spanIdentity_6 (u : Fin 2 → X) : boxSum Finset.univ u = u 0 ⊞₂ u 1 :=
  spanIdentity_14 (a := (0 : Fin 2)) (b := 1) (by simp) u

theorem spanEqZero_4 {s : Finset σ} {u : σ → X} (h : ∀ i ∈ s, u i = 0) : boxSum s u = 0 :=
  SmulBoxSpanDisjointUnionRightData.spanInProof (𝒦 := {0}) ⟨rfl, by simp, by simp⟩ h

theorem spanIdentity_9 {s : Finset σ} {a : σ} (ha : a ∈ s) {u : σ → X} (hu : ∀ i ∈ s, i ≠ a → u i = 0) :
    boxSum s u = u a := by
  classical
  have flat : SmulBoxMatrixInfixlData (Set.range fun c : ℝ≥0 => c • u a) := by
    refine ⟨⟨0, RadialMetricAction.valueEqZero_3 _⟩, ?_, ?_, ?_⟩
    · rintro c _ ⟨b, rfl⟩; exact ⟨c * b, mul_smul _ _ _⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩; exact ⟨b + c, (addIdentity_5 _ _ _).symm⟩
    · rintro _ ⟨b, rfl⟩ _ ⟨c, rfl⟩ z -
      rw [addIdentity_5, matrixIdentity_2, matrixIdentity_2, matrixIdentity_2, NNReal.coe_add, add_mul]
  rw [← Finset.insert_erase ha, spanIdentity_4 flat (Finset.notMem_erase a s),
    spanEqZero_4 fun i hi => hu i (Finset.mem_of_mem_erase hi) (Finset.ne_of_mem_erase hi), boxEqTop]
  intro i hi
  rcases eq_or_ne i a with rfl | hNeInProof
  · exact ⟨1, one_smul _ _⟩
  · rw [hu i (by rwa [Finset.insert_erase ha] at hi) hNeInProof]; exact flat.zero

theorem SmulBoxMatrixInfixlData.elimBoxEq {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {a b c d : X} (ha : a ∈ 𝒦) (hb : b ∈ 𝒦) (hc : c ∈ 𝒦)
    (hd : d ∈ 𝒦) : (a ⊞₂ b) ⊞₂ (c ⊞₂ d) = (a ⊞₂ c) ⊞₂ (b ⊞₂ d) := by
  rw [h.elimInProof ha hb (h.box _ hc _ hd), ← h.elimInProof hb hc hd, boxMidIdentityEq b c, h.elimInProof hc hb hd,
    ← h.elimInProof ha hc (h.box _ hb _ hd)]

theorem spanIdentity_5 {𝒦 : Set X} (h : SmulBoxMatrixInfixlData 𝒦) {s : Finset σ} {u v : σ → X} (hu : ∀ i ∈ s, u i ∈ 𝒦)
    (hvImpl : ∀ i ∈ s, v i ∈ 𝒦) : boxSum s u ⊞₂ boxSum s v = boxSum s fun i => u i ⊞₂ v i := by
  classical
  have cone : SmulBoxSpanDisjointUnionRightData 𝒦 := ⟨h.zero, h.smul, h.box⟩
  induction s using Finset.induction_on with
  | empty => simp [boxSum]
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => hvImpl i (Finset.mem_insert_of_mem hi)
    rw [spanIdentity_4 h ha hu, spanIdentity_4 h ha hvImpl, spanIdentity_4 h ha fun i hi => h.box _ (hu i hi) _ (hvImpl i hi),
      ← ih hu' hv', SmulBoxMatrixInfixlData.elimBoxEq h (hu a (by simp)) (cone.spanInProof hu') (hvImpl a (by simp)) (cone.spanInProof hv')]

theorem matrixIdentity_31 (ξ x : X) : conePairing ξ (x ⊞₂ ξ) = conePairing ξ x + radius ξ ^ 2 := by
  have h₁ := distIdentity_4 x ξ
  have h₂ := distIdentity_4 ξ x
  rw [boxMidIdentityEq ξ x] at h₂
  rw [conePairing, h₂, powEqMatrix, matrixIdentity x]
  ring

theorem matrixIdentity_654 {n n' x y : X} (h : n ⊞₂ n' = 0) (hx : conePairing x n = 0 ∧ conePairing x n' = 0) (hy : conePairing y n = 0 ∧ conePairing y n' = 0) :
    conePairing (x ⊞₂ y) n = 0 ∧ conePairing (x ⊞₂ y) n' = 0 := by
  have h₁ := matrixBound n x y
  have h₂ := matrixBound n' x y
  have h₃ := matrixNonpos_2 h (x ⊞₂ y)
  simp only [matrixIdentity n, matrixIdentity n', hx.1, hx.2, hy.1, hy.2] at h₁ h₂
  constructor <;> linarith

theorem grpOverLeAdd (u : ℕ → X) (N : ℕ) : (N + 1) * radius (grpOver u N) ≤ radius (succBoxMem u (N + 1)) := by
  have pos : (0 : ℝ) < N + 1 := by positivity
  have h₁ := (sumEqPow (Finset.range (N + 1)) (fun _ => 1 / (N + 1 : ℝ)) u (fun _ _ => by positivity)
    (by simp; field_simp)).2
  rw [← Finset.mul_sum] at h₁
  change _ * ∑ i ∈ _, conePairing (u i) (grpOver u N) = radius (grpOver u N) ^ 2 at h₁
  simp only [matrixIdentity _ (grpOver u N)] at h₁
  have h₂ := (rangeLeMatrix (grpOver u N) u (N + 1)).trans (le_abs_self _ |>.trans (matrixLeMul _ _))
  rcases (valueNonneg (grpOver u N)).eq_or_lt with e | lt
  · rw [← e, mul_zero]; exact valueNonneg _
  · refine le_of_mul_le_mul_left ?_ lt
    have : ∑ i ∈ Finset.range (N + 1), conePairing (grpOver u N) (u i) = (N + 1) * radius (grpOver u N) ^ 2 := by
      rw [← h₁]; field_simp
    nlinarith

theorem grpOverLeDist {ξ : X} {P N : ℕ → X} (topInProof : ∀ i, N i ⊞₂ P i = 0) (hξ : ∀ i, conePairing ξ (N i) = 0 ∧ conePairing ξ (P i) = 0)
    (hN : ∀ i i', i' ≠ i → conePairing (N i') (N i) = 0 ∧ conePairing (N i') (P i) = 0) {C : ℝ} (hC : ∀ i, radius (N i) ^ 2 = C)
    (n : ℕ) : radius (grpOver (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ radius ξ ^ 2 + C / (n + 1) ∧
      dist (grpOver (fun i => ξ ⊞₂ N i) n) ξ ^ 2 ≤ C / (n + 1) := by
  have par : ∀ {i x}, conePairing x (N i) = 0 ∧ conePairing x (P i) = 0 → RadialMetricAction.IdealIndRenameBindData (N i) (P i) x := fun hx => by
    rw [RadialMetricAction.IdealIndRenameBindData, hx.1, hx.2, add_zero]
  have sum : ∀ m, (∀ i ≥ m, conePairing (succBoxMem (fun i => ξ ⊞₂ N i) m) (N i) = 0 ∧
      conePairing (succBoxMem (fun i => ξ ⊞₂ N i) m) (P i) = 0) ∧ conePairing ξ (succBoxMem (fun i => ξ ⊞₂ N i) m) = m * radius ξ ^ 2 ∧
      radius (succBoxMem (fun i => ξ ⊞₂ N i) m) ^ 2 = m ^ 2 * radius ξ ^ 2 + m * C := by
    intro m
    induction m with
    | zero => simp [succBoxMem]
    | succ m ih =>
      obtain ⟨i₁, i₂, i₃⟩ := ih
      have p₁ := matrixIdentity_654 (topInProof m) (i₁ m le_rfl) (hξ m)
      refine ⟨fun i hi => matrixIdentity_654 (topInProof i) (i₁ i (by omega)) (matrixIdentity_654 (topInProof i) (hξ i) (hN i m (by omega))), ?_⟩
      rw [succBoxMem, ← RadialMetricAction.IdealIndRenameBindData.elimInProof (topInProof m) (par (i₁ m le_rfl)) (par (hξ m)),
        RadialMetricAction.IdealIndRenameBindData.matrixBound (topInProof m) (par p₁) (par (hξ m)), matrixIdentity_31, powEqMatrix, powEqMatrix, p₁.1, (hξ m).1,
        matrixIdentity _ ξ, i₂, i₃, hC]
      push_cast
      constructor <;> ring
  have pos : (0 : ℝ) < n + 1 := by positivity
  have h₁ : radius (grpOver (fun i => ξ ⊞₂ N i) n) ^ 2 ≤ radius ξ ^ 2 + C / (n + 1) := by
    have := pow_le_pow_left₀ (mul_nonneg pos.le (valueNonneg _)) (grpOverLeAdd (fun i => ξ ⊞₂ N i) n) 2
    rw [(sum _).2.2, mul_pow] at this
    push_cast at this
    refine le_of_mul_le_mul_left (this.trans_eq ?_) (pow_pos pos 2)
    field_simp
  have h₂ := (grpOverMembership (fun i => ξ ⊞₂ N i) n).1 ξ
  simp only [matrixIdentity _ ξ, boxMidIdentityEq ξ, matrixIdentity_31, (hξ _).1, zero_add, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul] at h₂
  simp only [boxMidIdentityEq _ ξ] at h₂
  push_cast at h₂
  rw [mul_div_cancel_left₀ _ pos.ne'] at h₂
  exact ⟨h₁, by rw [integrableOnEqIoi, matrixIdentity]; linarith⟩

theorem unfoldFderivEqEq {u v : ℕ → X} {N : ℕ} (h : ∀ i ≤ N, u i = v i) : grpOver u N = grpOver v N := by
  refine dist_le_zero.1 (((grpOverMembership u N).2.2.1 v).trans_eq ?_)
  rw [Finset.sum_eq_zero fun i hi => by rw [h i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)), dist_self], zero_div]
end Cone

section Ray
variable {K : Type} [Field K] {M M' : FiniteMassSubmoduleSystem.{0} K}

theorem evalIffSmul_2 {a a' x : M.F} (h : L2Filtration.IsOpposite a a') (hx : L2Filtration.PairingsCancelOnSteps a a' x) : RadialMetricAction.IdealIndRenameBindData a a' x :=
  (h.sEqStep x).1 hx
theorem evalIffSmul_4 {a a' : M.F} (h : L2Filtration.IsOpposite a a') : L2Filtration.IsOpposite a' a := (boxMidIdentityEq a' a).trans h
theorem evalIffSmul {a a' : M.F} (h : L2Filtration.IsOpposite a a') : SmulBoxSpanDisjointUnionRightData {x | L2Filtration.PairingsCancelOnSteps a a' x} where
  zero := (h.sEqStep _).2 (evalIff_2 a a')
  smul c _ hx := (h.sEqStep _).2 ((evalIffSmul_2 h hx).smul c)
  box _ hx _ hy := (h.sEqStep _).2 (RadialMetricAction.IdealIndRenameBindData.box h (evalIffSmul_2 h hx) (evalIffSmul_2 h hy))

theorem leAntisymmTransEq (Ξ x : M.F) : IsAsymptotic Ξ x x := leAntisymmTransEq_2 (t := 0) rfl
theorem leAntisymmTransEq_3 {Ξ x y : M.F} (h : IsAsymptotic Ξ x y) : IsAsymptotic Ξ y x := (distMeasureIdentity_2 Ξ y x).trans h
theorem valuationStrictBound_3 {Ξ x y z : M.F} (h : IsAsymptotic Ξ x y) (h' : IsAsymptotic Ξ y z) : IsAsymptotic Ξ x z :=
  le_antisymm ((distMeasureBound Ξ x y z).trans_eq (by rw [h, h', add_zero])) (distMeasureNonneg Ξ x z)
theorem subfieldGe {Ξ x y : M.F} (h : IsAsymptotic Ξ x y) (c : ℝ≥0) : IsAsymptotic Ξ (c • x) (c • y) := by
  rw [IsAsymptotic, distMeasureIdentity, h, mul_zero]
theorem distMeasureBound_2 {Ξ x y : M.F} {hyInProof_2 x' y' : M'.F}
    (h : ∀ t : ℝ≥0, dist (x ⊞₂ t • Ξ) (y ⊞₂ t • Ξ) ≤ dist (x' ⊞₂ t • hyInProof_2) (y' ⊞₂ t • hyInProof_2)) :
    asymptoticDist Ξ x y ≤ asymptoticDist hyInProof_2 x' y' := ciInf_mono ⟨0, by rintro _ ⟨t, rfl⟩; exact dist_nonneg⟩ h
end Ray

section Model
variable {K : Type} [Field K] {W : GaussianGeometry K} {Γ Δ Θ : Type}

theorem subringIff {I : Finset MixedAlphabetIndex} {y : W.M.F} : (FamElimInrDepNilData.cardLeMul I).subringInProof_3 y ↔ RenamingDisjointCondition I y := by
  rw [FamElimInrDepNilData.subringInProof_3, FamElimInrDepNilData.cardLeMul, inv_one, one_smul]
theorem iffInvOneOneSmul {I : Finset MixedAlphabetIndex} {y : W.M.F} : (FamElimInrDepNilData.cardLeMul I).subalgebraMvPolynomial W y ↔ StepIntegrableCondition W I y := by
  rw [FamElimInrDepNilData.subalgebraMvPolynomial, FamElimInrDepNilData.cardLeMul, inv_one, one_smul]
theorem oneSmulDisjointEq (I : Finset MixedAlphabetIndex) : (FamElimInrDepNilData.cardLeMul I).existsCharZeroIsAlgClosed W = negCoordinateFiltration W I := one_smul _ _
theorem arithmeticCondition_8 (g : mixedRenamingGroup) {I J : Finset MixedAlphabetIndex} (h : Disjoint I J) :
    (FamElimInrDepNilData.mk g (I ∪ J)).ArithmeticCondition ⟨g, I⟩ ⟨g, J⟩ := ⟨g, I, J, h, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem yIdentity_8 {X : Type} [MulAction mixedRenamingGroup X] {B : FamElimInrDepNilData} {y : X} (hy : B.subringInProof_3 y) {γ : mixedRenamingGroup}
    (h₁ : ∀ ω, B.existsArithmeticAbelianHeights (γ.1 ω) ω) (h₂ : ∀ a b, B.evalEqFderiv a b → B.evalEqFderiv (γ.1 a) (γ.1 b)) : γ • y = y := by
  obtain ⟨J, hJImpl⟩ := (B.g⁻¹ * γ * B.g).2
  have supportEqAlgebraMap : Renaming (B.g⁻¹ * γ * B.g).1 (J \ B.I) := by
    refine ⟨fun ω => funext fun n => ?_, fun ω ω' e => funext fun n => ?_⟩
    · by_cases hn : n.1 ∈ B.I
      · simpa using congrFun (h₁ (B.g.1 ω)) ⟨n.1, hn⟩
      · exact congrFun (hJImpl.1 ω) ⟨n.1, fun hJImpl => n.2 (Finset.mem_sdiff.2 ⟨hJImpl, hn⟩)⟩
    · obtain ⟨realInProof_56, hnI⟩ := Finset.mem_sdiff.1 n.2
      let ω₁ : MixedSampleSpace := fun m => if m ∈ B.I then ω' m else ω m
      have e₁ := congrFun (h₂ (B.g.1 ω) (B.g.1 ω₁) (funext fun m => by simp [ω₁, m.2])) ⟨n.1, hnI⟩
      have e₂ := congrFun (hJImpl.2 ω₁ ω' (funext fun m => by
        by_cases hm : m.1 ∈ B.I
        · simp [ω₁, hm]
        · simpa [ω₁, hm] using congrFun e ⟨m.1, Finset.mem_sdiff.2 ⟨m.2, hm⟩⟩)) ⟨n.1, realInProof_56⟩
      exact e₁.trans e₂
  have := hy _ _ supportEqAlgebraMap Finset.disjoint_sdiff
  rw [mul_smul, mul_smul, smul_inv_smul] at this
  exact smul_left_cancel _ this

variable [W.IsDense]
theorem topInProof_4 {B : FamElimInrDepNilData} {y : W.M.F} (h : B.subringInProof_3 y) : RadialMetricAction.IdealIndRenameBindData (B.top W) (B.existsCharZeroIsAlgClosed W) y :=
  evalIffSmul_2 B.topInProof (FamElimInrDepNilData.topInProof_3 h)
omit [W.IsDense] in
theorem topEqZero (B : FamElimInrDepNilData) : B.existsCharZeroIsAlgClosed W ⊞₂ B.top W = 0 := evalIffSmul_4 B.topInProof

theorem matrixIdentity_27 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') {x y u : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x)
    (hy : IsFixedByStabilizer Z' y) (hu : IsFixedByStabilizer Z' u) : conePairing (x ⊞₂ y) u = conePairing y u := by
  simpa using (distIdentity_2 h hN (x' := 0) (fun p _ => (matrixEqZero_2 p).le) (by simpa using hN) hx
    (submoduleMatrixIsClosed Z).1.zero hy hu).2.1

theorem distMeasureIdentity_3 {I J : Finset MixedAlphabetIndex} (hd : Disjoint J I) {Ξ finiteSet_5 x y : W.M.F} (hN : IsPolarToInvariants finiteSet_5) (h₂ : RenamingDisjointCondition J finiteSet_5)
    (powerSeriesCoeff_13 : RenamingDisjointCondition I Ξ) (hx : RenamingDisjointCondition I x) (hy : RenamingDisjointCondition I y) : asymptoticDist (Ξ ⊞₂ finiteSet_5) x y = asymptoticDist Ξ x y := by
  refine iInf_congr fun t => ?_
  have on : (FamElimInrDepNilData.cardLeMul J).subringInProof_3 (t • finiteSet_5) := subringIff.2 ((isClosedInProof J).1.smul t _ h₂)
  have off : ∀ {z : W.M.F}, RenamingDisjointCondition I z → (FamElimInrDepNilData.cardLeMul J).subalgebraMvPolynomial W z := fun hz => iffInvOneOneSmul.2 (hz.existsMvPolynomialAeval hd)
  have submoduleMatrix_218 := (isClosedInProof I).1.smul t _ powerSeriesCoeff_13
  have e : ∀ {z : W.M.F}, RenamingDisjointCondition I z → z ⊞₂ t • (Ξ ⊞₂ finiteSet_5) = t • finiteSet_5 ⊞₂ (z ⊞₂ t • Ξ) := fun {z} hz => by
    rw [boxMidIdentityEq z (t • Ξ), (distIdentity_21 (hN.smul t) on (off submoduleMatrix_218) (off hz)).2, boxIdentity, boxMidIdentityEq (t • Ξ), boxMidIdentityEq z]
  rw [e hx, e hy]
  exact (distIdentity_21 (hN.smul t) on (off ((isClosedInProof I).1.box _ hx _ submoduleMatrix_218))
    (off ((isClosedInProof I).1.box _ hy _ submoduleMatrix_218))).1
end Model

end ArithmeticProofFramework.ResidueGeometry.LevelLift
