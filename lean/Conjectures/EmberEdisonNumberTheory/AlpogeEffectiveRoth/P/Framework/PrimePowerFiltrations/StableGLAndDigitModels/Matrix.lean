module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.MatrixCondition

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
open RadialMetricAction IsCompleteCAT0

section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] {σ : Type} {𝒦 : Set X} {s : Finset σ} {u v : σ → X}

theorem coneGen (h : SmulBoxMatrixInfixlData 𝒦) : SmulBoxSpanDisjointUnionRightData 𝒦 := ⟨h.zero, h.smul, h.box⟩
@[simp] theorem spanEqZero (u : σ → X) : boxSum ∅ u = 0 := by simp [boxSum]
theorem spanIdentity (h : ∀ i ∈ s, u i = v i) : boxSum s u = boxSum s v := by
  rw [boxSum, boxSum, List.map_congr_left fun i hi => h i (Finset.mem_toList.1 hi)]
theorem spanIdentity_3 (c : ℝ≥0) (s : Finset σ) (u : σ → X) : c • boxSum s u = boxSum s fun i => c • u i := by
  rw [boxSum, boxSum]
  induction s.toList with
  | nil => exact RadialMetricAction.valueEqZero_10 c
  | cons a l ih => exact (boxIdentity c _ _).trans (congrArg _ ih)

theorem shiftElimEq (h : SmulBoxMatrixInfixlData 𝒦) {x y z w : X} (hx : x ∈ 𝒦) (hy : y ∈ 𝒦) (hz : z ∈ 𝒦) (hw : w ∈ 𝒦) :
    (x ⊞₂ y) ⊞₂ (z ⊞₂ w) = (x ⊞₂ z) ⊞₂ (y ⊞₂ w) := by
  rw [h.elimInProof hx hy (h.box _ hz _ hw), ← h.elimInProof hy hz hw, boxMidIdentityEq y z, h.elimInProof hz hy hw,
    ← h.elimInProof hx hz (h.box _ hy _ hw)]

theorem spanIdentity_5 (h : SmulBoxMatrixInfixlData 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) (hvImpl : ∀ i ∈ s, v i ∈ 𝒦) :
    (boxSum s fun i => u i ⊞₂ v i) = boxSum s u ⊞₂ boxSum s v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    have hv' := fun i hi => hvImpl i (Finset.mem_insert_of_mem hi)
    rw [spanIdentity_4 h ha fun i hi => h.box _ (hu i hi) _ (hvImpl i hi), spanIdentity_4 h ha hu, spanIdentity_4 h ha hvImpl,
      ih hu' hv', shiftElimEq h (hu a (by simp)) (hvImpl a (by simp)) ((coneGen h).spanInProof hu') ((coneGen h).spanInProof hv')]

theorem spanEqCard (h : SmulBoxMatrixInfixlData 𝒦) {x : X} (hx : x ∈ 𝒦) (s : Finset σ) :
    (boxSum s fun _ => x) = (s.card : ℝ≥0) • x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [spanIdentity_4 h ha fun _ _ => hx, ih, Finset.card_insert_of_notMem ha, Nat.cast_succ, add_comm,
      ← addIdentity_5, one_smul]

theorem matrixIdentity_40 (h : SmulBoxMatrixInfixlData 𝒦) {z : X} (hz : z ∈ 𝒦) (hu : ∀ i ∈ s, u i ∈ 𝒦) :
    conePairing z (boxSum s u) = ∑ i ∈ s, conePairing z (u i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hu' := fun i hi => hu i (Finset.mem_insert_of_mem hi)
    rw [spanIdentity_4 h ha hu, h.add _ (hu a (by simp)) _ ((coneGen h).spanInProof hu') _ hz, ih hu', Finset.sum_insert ha]

theorem spanIdentity_7 (h : SmulBoxMatrixInfixlData 𝒦) {τ : Type} (f : τ ↪ σ) {t : Finset τ} (hu : ∀ i ∈ t, u (f i) ∈ 𝒦) :
    boxSum (t.map f) u = boxSum t fun i => u (f i) := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert a t ha ih =>
    rw [Finset.map_insert, spanIdentity_4 h (by simpa using ha) (by simpa using hu), spanIdentity_4 h ha hu,
      ih fun i hi => hu i (Finset.mem_insert_of_mem hi)]

variable {u : ℕ → X} {n : ℕ}
theorem spanIdentity_22 (h : SmulBoxMatrixInfixlData 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    boxSum (Finset.range (n + 1)) u = boxSum (Finset.range n) u ⊞₂ u n := by
  rw [Finset.range_add_one, spanIdentity_4 h Finset.notMem_range_self (by simpa [← Finset.range_add_one] using hu),
    boxMidIdentityEq]
theorem spanIdentity_25 (h : SmulBoxMatrixInfixlData 𝒦) (hu : ∀ i < n + 1, u i ∈ 𝒦) :
    boxSum (Finset.range (n + 1)) u = u 0 ⊞₂ boxSum (Finset.range n) fun i => u (i + 1) := by
  rw [Finset.range_add_one', spanIdentity_4 h (by simp) (by simpa [← Finset.range_add_one'] using hu),
    spanIdentity_7 h _ fun i hi => hu (i + 1) (by simpa using hi)]
  rfl
theorem spanIdentity_31 (h : SmulBoxMatrixInfixlData 𝒦) (hu : ∀ i < n, u i ∈ 𝒦) :
    boxSum (Finset.range n) u = boxSum Finset.univ fun i : Fin n => u i := by
  rw [← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ, spanIdentity_7 h _ fun i _ => hu _ i.2]
  rfl
theorem spanIdentity_44 (h : SmulBoxMatrixInfixlData 𝒦) {j : ℕ} (hj : j ≤ n) (hu : ∀ i < j, u i ∈ 𝒦)
    (h0 : ∀ i, j ≤ i → i < n → u i = 0) : boxSum (Finset.range n) u = boxSum (Finset.range j) u := by
  induction n, hj using Nat.le_induction with
  | base => rfl
  | succ n hj ih =>
    have mem : ∀ i < n + 1, u i ∈ 𝒦 := fun i hi =>
      (lt_or_ge i j).elim (hu i) fun hji => (h0 i hji hi).symm ▸ h.zero
    rw [spanIdentity_22 h mem, h0 n hj n.lt_succ_self, boxEqTop, ih fun i hi hi' => h0 i hi (hi'.trans n.lt_succ_self)]

theorem evalIffSmul_6 {n n' : X} (h : n ⊞₂ n' = 0) : SmulBoxSpanDisjointUnionRightData {z | IdealIndRenameBindData n n' z} :=
  ⟨evalIff_2 n n', fun c _ hx => IdealIndRenameBindData.smul hx c, fun _ hx _ hy => IdealIndRenameBindData.box h hx hy⟩
end Cone

variable {K : Type} [Field K] {W : GaussianGeometry K} [W.IsDense]
theorem spanMatrixCondition {σ : Type} (s : Finset σ) {n n' : σ → W.M.F} (topInProof : ∀ i ∈ s, n i ⊞₂ n' i = 0)
    (comm : ∀ i ∈ s, ∀ l ∈ s, IdealIndRenameBindData (n i) (n' i) (n l) ∧ IdealIndRenameBindData (n i) (n' i) (n' l))
    (hn : ∀ i ∈ s, IsPolarToInvariants (n i) ∧ SubmoduleMatrixSubmoduleSize_2 (n i)) (hn' : ∀ i ∈ s, IsPolarToInvariants (n' i) ∧ SubmoduleMatrixSubmoduleSize_2 (n' i)) :
    boxSum s n ⊞₂ boxSum s n' = 0 ∧ IsPolarToInvariants (boxSum s n) ∧ IsPolarToInvariants (boxSum s n') ∧
      ∀ z, (∀ i ∈ s, IdealIndRenameBindData (n i) (n' i) z) → IdealIndRenameBindData (boxSum s n) (boxSum s n') z := by
  simp only [← Finset.mem_toList] at topInProof comm hn hn' ⊢
  unfold boxSum
  suffices ∀ l : List σ, (∀ i ∈ l, i ∈ s.toList) →
      (∀ i ∈ s.toList, IdealIndRenameBindData (n i) (n' i) ((l.map n).foldr (· ⊞₂ ·) 0) ∧
        IdealIndRenameBindData (n i) (n' i) ((l.map n').foldr (· ⊞₂ ·) 0)) ∧
      (l.map n).foldr (· ⊞₂ ·) 0 ⊞₂ (l.map n').foldr (· ⊞₂ ·) 0 = 0 ∧ IsPolarToInvariants ((l.map n).foldr (· ⊞₂ ·) 0) ∧
      IsPolarToInvariants ((l.map n').foldr (· ⊞₂ ·) 0) ∧ ∀ z, (∀ i ∈ s.toList, IdealIndRenameBindData (n i) (n' i) z) →
        IdealIndRenameBindData ((l.map n).foldr (· ⊞₂ ·) 0) ((l.map n').foldr (· ⊞₂ ·) 0) z from (this _ fun _ hi => hi).2
  intro l hl
  induction l with
  | nil => exact ⟨fun _ _ => ⟨evalIff_2 _ _, evalIff_2 _ _⟩, boxEqTop _, fun q _ => (matrixEqZero_2 q).le,
      fun q _ => (matrixEqZero_2 q).le, fun z _ => by simp [IdealIndRenameBindData]⟩
  | cons a l ih =>
    obtain ⟨comapBoundZeroLeOneLe, valueEqZero_32, topInProof_2, matrixCondition_13, comapBound⟩ := ih fun i hi => hl i (List.mem_cons_of_mem a hi)
    have ha := hl a List.mem_cons_self
    obtain ⟨sum, both⟩ := matrixIdentityHnEq (topInProof a ha) valueEqZero_32 (comapBoundZeroLeOneLe a ha).1 (comapBoundZeroLeOneLe a ha).2
    have shift := fun {x : W.M.F} (hx : IsPolarToInvariants x) (k : IdealIndRenameBindData (n a) (n' a) x) =>
      matrixCondition_5 (topInProof a ha) (hn a ha) (hn' a ha) hx ((L2Filtration.IsOpposite.sEqStep (topInProof a ha) x).2 k) 1
    simp only [one_smul] at shift
    simp only [List.map_cons, List.foldr_cons]
    refine ⟨fun i hi => ⟨IdealIndRenameBindData.box (topInProof i hi) (comm i hi a ha).1 (comapBoundZeroLeOneLe i hi).1,
      IdealIndRenameBindData.box (topInProof i hi) (comm i hi a ha).2 (comapBoundZeroLeOneLe i hi).2⟩, ?_⟩
    rw [boxMidIdentityEq (n a), boxMidIdentityEq (n' a)]
    exact ⟨sum, (shift topInProof_2 (comapBoundZeroLeOneLe a ha).1).1, (shift matrixCondition_13 (comapBoundZeroLeOneLe a ha).2).2, fun z hz => both z (hz a ha) (comapBound z hz)⟩

variable {Γ Δ : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ}
omit [W.IsDense] in
theorem matrixCondition_3 : IsPolarToInvariants (0 : W.M.F) := fun q _ => (matrixEqZero_2 q).le
theorem matrixIdentity_51 (h : Indep Z Z') {x y u : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y) (hu : IsFixedByStabilizer Z' u) :
    conePairing (x ⊞₂ y) u = conePairing y u := by
  simpa using (distIdentity_2 h hN matrixCondition_3 (by simpa using hN) hx (submoduleMatrixIsClosed Z).1.zero hy hu).2.1
theorem distIdentity_51 (h : Indep Z Z') {x y y' : W.M.F} (hN : IsPolarToInvariants x) (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z' y) (hy' : IsFixedByStabilizer Z' y')
    (a b : ℝ≥0) : conePairing (a • x ⊞₂ y) (b • x ⊞₂ y') = a * b * radius x ^ 2 + conePairing y y' ∧
      (a • x ⊞₂ y) ⊞₂ (b • x ⊞₂ y') = (a + b) • x ⊞₂ (y ⊞₂ y') := by
  have := (distIdentity_2 h (hN.smul a) (hN.smul b) (addIdentity_5 a b x ▸ hN.smul _) ((submoduleMatrixIsClosed Z).1.smul a _ hx)
    ((submoduleMatrixIsClosed Z).1.smul b _ hx) hy hy').2
  rwa [matrixIdentity_9, matrixEqPow, addIdentity_5] at this
theorem matrixInProof_149 (h : Indep Z Z') {F Ξ x y : W.M.F} (hN : IsPolarToInvariants F) (hF : IsFixedByStabilizer Z F) (powerSeriesCoeff_13 : IsFixedByStabilizer Z' Ξ) (hx : IsFixedByStabilizer Z' x)
    (hy : IsFixedByStabilizer Z' y) (c : ℝ≥0) (hn : IsAsymptotic Ξ x y) : IsAsymptotic (c • F ⊞₂ Ξ) (F ⊞₂ x) (F ⊞₂ y) := by
  have cone := (submoduleMatrixIsClosed (X := W.M.F) Z').1
  have split : ∀ (t : ℝ≥0) {z : W.M.F}, IsFixedByStabilizer Z' z →
      (F ⊞₂ z) ⊞₂ t • (c • F ⊞₂ Ξ) = (1 + t * c) • F ⊞₂ (z ⊞₂ t • Ξ) := fun t z hz => by
    rw [boxIdentity, ← mul_smul, ← (distIdentity_51 h hN hF hz (cone.smul t _ powerSeriesCoeff_13) 1 (t * c)).2, one_smul]
  rw [IsAsymptotic, asymptoticDist, ← hn, asymptoticDist]
  refine congrArg iInf (funext fun t => ?_)
  rw [split t hx, split t hy]
  exact (distIdentity_3 h (hN.smul _) ((submoduleMatrixIsClosed Z).1.smul _ _ hF) (cone.box _ hx _ (cone.smul t _ powerSeriesCoeff_13))
    (cone.box _ hy _ (cone.smul t _ powerSeriesCoeff_13))).1

end ArithmeticProofFramework.ResidueGeometry.IndepIsDenseTheory
