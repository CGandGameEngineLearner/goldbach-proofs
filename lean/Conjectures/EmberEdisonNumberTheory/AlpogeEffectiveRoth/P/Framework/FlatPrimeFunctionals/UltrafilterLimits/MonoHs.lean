module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.SValid
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.GrothendieckAddGroupAddSubmonoid
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.FlatPrimeFunctionals.UltrafilterLimits.Local

@[expose] public section

open Finset
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory

variable {ρ κ ρ' κ' : Type} {I : Finset BinaryIndex} {E : Finset ℝ} {q J : ColumnFunctional BinaryIndex} {ℓ : ℕ}

section rel
variable [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ'] [Fintype κ'] {s : FilteredColumnSystem BinaryIndex ρ κ}
  {s' : FilteredColumnSystem BinaryIndex ρ' κ'}

theorem idealInclusionHs (hq : MatrixIsAdmissibleCondition I E q) (hs : s.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : FilteredColumnSystem BinaryIndex ρ₁ κ₁), t.IsAdmissible (LocalImpl I E) →
      q (s.directSum t) ≤ q (s'.directSum t) + c) : ValuationSubmonoidCondition (quotientOutInProof q) (idealInclusion hs) (idealInclusion hs') c := fun u =>
  u.adjoinEqTop fun ht => by
    rw [idealInclusionIdentity_5, idealInclusionIdentity_5, quotientOutIdentity hq, quotientOutIdentity hq]
    exact h _ ht

theorem tendstoBound_2 (hs : s.IsAdmissible (LocalImpl I E)) : ∃ (x : ρ → PartitionPath BinaryIndex) (β : ρ → ℝ) (hx : ∀ j, LocalImpl I E (x j)),
    ∀ q : ColumnFunctional BinaryIndex, MatrixIsAdmissibleCondition I E q → ValuationSubmonoidCondition (quotientOutInProof q) (idealInclusion (isAdmissibleInProof hx β)) (idealInclusion hs) 0 := by
  choose g hg using hs.2
  refine ⟨fun j => s.x (g j), fun j => s.β (g j), fun j => hs.1 _, fun q hq => idealInclusionHs hq _ _ fun t ht => ?_⟩
  have h : StepSubmoduleSystemCondition (FilteredColumnSystem.identitySystem (fun j => s.x (g j)) fun j => s.β (g j)) s id g :=
    ⟨fun j i => (Matrix.one_apply (α := ℤ)).trans (hg i j).symm, fun _ => rfl, fun _ => rfl⟩
  rw [add_zero]
  exact StepSubmoduleSystemCondition.le hq (isAdmissibleInProof_3 (isAdmissibleInProof (fun j => hs.1 _) _) ht) (isAdmissibleInProof_3 hs ht)
    (e := (Equiv.refl ρ).sumCongr (.refl _)) (h.mprInProof (StepSubmoduleSystemCondition.reflImpl t))

theorem relBound_11 (hq : MatrixIsAdmissibleCondition I E q) (hs : s.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E)) {p : Matrix ρ' ρ ℤ}
    {p' : Matrix ρ ρ' ℤ} {m : Matrix κ κ' ℤ} (h₁ : p * p' = 1) (h₂ : p' * p = 1) (hvImpl : s'.v = p * s.v * m)
    (hm : ∀ i i', m i i' ≠ 0 → s.x i = s'.x i' ∧ s'.β i' ≤ s.β i) : ValuationSubmonoidCondition (quotientOutInProof q) (idealInclusion hs') (idealInclusion hs) 0 := by
  classical
  refine idealInclusionHs hq _ _ fun t ht => ?_
  rw [add_zero]
  refine hq (s.directSum t) (s'.directSum t) (Matrix.fromBlocks p 0 0 1) (Matrix.fromBlocks p' 0 0 1) (Matrix.fromBlocks m 0 0 1)
    (isAdmissibleInProof_3 hs ht) (isAdmissibleInProof_3 hs' ht) ?_ ?_ ?_ ?_
  · simp [Matrix.fromBlocks_multiply, h₁]
  · simp [Matrix.fromBlocks_multiply, h₂]
  · simp [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, Matrix.fromBlocks_multiply, hvImpl]
  · rintro (i | i) (i' | i') hi
    · exact hm i i' hi
    · exact absurd rfl hi
    · exact absurd rfl hi
    · obtain rfl : i = i' := by
        by_contra hNeInProof
        exact hi (Matrix.one_apply_ne hNeInProof)
      exact ⟨rfl, le_rfl⟩

theorem idealInclusionIsAdmissible (hq : MatrixIsAdmissibleCondition I E q) (htriImpl : MatrixIsAdmissibleCondition_2 I E q) (hs : s.IsAdmissible (LocalImpl I E)) (hs' : s'.IsAdmissible (LocalImpl I E))
    {u : Matrix ρ κ' ℤ} (hu : (s.blockUpperTriangular u s').IsAdmissible (LocalImpl I E)) :
    ValuationSubmonoidCondition (quotientOutInProof q) (idealInclusion (isAdmissibleInProof_3 hs hs')) (idealInclusion hu) 0 := by
  refine idealInclusionHs hq _ _ fun {ρ₁ κ₁} _ _ _ t ht => ?_
  have hiso : StepSubmoduleSystemCondition ((s.blockUpperTriangular u s').directSum t) (s.blockUpperTriangular (Matrix.fromCols u 0) (s'.directSum t)) (Equiv.sumAssoc _ _ _)
      (Equiv.sumAssoc _ _ _) :=
    ⟨by rintro ((j | j) | j) ((i | i) | i) <;> rfl, by rintro ((i | i) | i) <;> rfl,
      by rintro ((i | i) | i) <;> rfl⟩
  have hvImpl : (s.blockUpperTriangular (Matrix.fromCols u 0) (s'.directSum t)).IsAdmissible (LocalImpl I E) := by
    refine ⟨(isAdmissibleInProof_3 hs (isAdmissibleInProof_3 hs' ht)).1, fun j => ?_⟩
    obtain ⟨i, hi⟩ := (isAdmissibleInProof_3 hu ht).2 ((Equiv.sumAssoc _ _ _).symm j)
    refine ⟨Equiv.sumAssoc _ _ _ i, fun j' => ?_⟩
    obtain ⟨j', rfl⟩ := (Equiv.sumAssoc ρ ρ' ρ₁).surjective j'
    rw [← hiso.v, hi]
    simp only [Equiv.eq_symm_apply]
  rw [add_zero, (subsemiringDepS s s' t).eq hq (isAdmissibleInProof_3 (isAdmissibleInProof_3 hs hs') ht) (isAdmissibleInProof_3 hs (isAdmissibleInProof_3 hs' ht)),
    subsemiringDep.eq hq (isAdmissibleInProof_3 hu ht) hvImpl ⟨_, _, hiso⟩]
  exact htriImpl _ _ _ hs (isAdmissibleInProof_3 hs' ht) hvImpl

theorem inlHprimeEq [DecidableEq κ] (hprime : IsAdmissibleLocalCondition_5 I E q ℓ) (hs : s.IsAdmissible (LocalImpl I E))
    (hs' : s'.IsAdmissible (LocalImpl I E)) {i : κ} (hi : (s.scaleAndShiftColumn i ℓ 1).IsAdmissible (LocalImpl I E)) :
    q ((s.scaleAndShiftColumn i ℓ 1).directSum s') = q (s.directSum s') := by
  classical
  have e : (s.scaleAndShiftColumn i ℓ 1).directSum s' = (s.directSum s').scaleAndShiftColumn (.inl i) ℓ 1 := by
    simp only [FilteredColumnSystem.directSum, FilteredColumnSystem.blockUpperTriangular, FilteredColumnSystem.scaleAndShiftColumn]
    congr 1
    · ext (j | j) (i' | i') <;> simp <;> rfl
    · ext (i' | i') <;> simp
  rw [e]
  exact hprime _ _ (isAdmissibleInProof_3 hs hs') (e ▸ isAdmissibleInProof_3 hi hs')

end rel

variable {Δ : MvPolynomialSubringCondition I E →+ ℝ} (hΔ : ∀ a b c, ValuationSubmonoidCondition (quotientOutInProof q) a b c → Δ a ≤ Δ b + c)

theorem hsBetaReduce (Δ : MvPolynomialSubringCondition I E →+ ℝ) : IsAdmissibleLocalCondition I E (matrixInProof_282 Δ) := fun s s' hs hs' => by
  beta_reduce
  rw [matrixEqIdealInclusion _ (isAdmissibleInProof_3 hs hs'), matrixEqIdealInclusion _ hs, matrixEqIdealInclusion _ hs', ← idealInclusionIdentity_5, map_add]

include hΔ

theorem matrixIdentity_162 (hq : MatrixIsAdmissibleCondition I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] {s₁ s₂ : FilteredColumnSystem BinaryIndex ρ κ}
    (h₁ : s₁.IsAdmissible (LocalImpl I E)) (h₂ : s₂.IsAdmissible (LocalImpl I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : FilteredColumnSystem BinaryIndex ρ₁ κ₁), t.IsAdmissible (LocalImpl I E) →
      q (s₁.directSum t) = q (s₂.directSum t) + c) : matrixInProof_282 Δ s₁ = matrixInProof_282 Δ s₂ + c := by
  have h₃ := hΔ _ _ _ (idealInclusionHs hq h₁ h₂ fun t ht => (h t ht).le)
  have h₄ := hΔ _ _ (-c) (idealInclusionHs hq h₂ h₁ fun t ht => by linarith [h t ht])
  rw [matrixEqIdealInclusion _ h₁, matrixEqIdealInclusion _ h₂]
  linarith

theorem addIdentity_559 (hq : MatrixIsAdmissibleCondition I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ] [Fintype ρ'] [DecidableEq ρ']
    [Fintype κ'] {s₁ s₂ : FilteredColumnSystem BinaryIndex ρ κ} {s' : FilteredColumnSystem BinaryIndex ρ' κ'} (h₁ : s₁.IsAdmissible (LocalImpl I E)) (h₂ : s₂.IsAdmissible (LocalImpl I E))
    (hs' : s'.IsAdmissible (LocalImpl I E)) {c : ℝ}
    (h : ∀ {ρ₁ κ₁ : Type} [Fintype ρ₁] [DecidableEq ρ₁] [Fintype κ₁] (t : FilteredColumnSystem BinaryIndex ρ₁ κ₁), t.IsAdmissible (LocalImpl I E) →
      q (s₁.directSum t) = q (s₂.directSum t) + c) : matrixInProof_282 Δ (s₁.directSum s') = matrixInProof_282 Δ (s₂.directSum s') + c := by
  have e₁ : matrixInProof_282 Δ (s₁.directSum s') = matrixInProof_282 Δ s₁ + matrixInProof_282 Δ s' := hsBetaReduce Δ _ _ h₁ hs'
  have e₂ : matrixInProof_282 Δ (s₂.directSum s') = matrixInProof_282 Δ s₂ + matrixInProof_282 Δ s' := hsBetaReduce Δ _ _ h₂ hs'
  rw [e₁, e₂, matrixIdentity_162 hΔ hq h₁ h₂ h, add_right_comm]

theorem idealInclusionZeroAddLe (hq : MatrixIsAdmissibleCondition I E q) (hsub : IsAdmissibleLocalCondition_3 I E q) [Fintype ρ] [DecidableEq ρ] [Fintype κ]
    {s : FilteredColumnSystem BinaryIndex ρ κ} (hs : s.IsAdmissible (LocalImpl I E)) : matrixInProof_282 Δ s ≤ q s := by
  have h : ValuationSubmonoidCondition (quotientOutInProof q) (idealInclusion hs) 0 (q s) := fun u => u.adjoinEqTop fun ht => by
    rw [zero_add, idealInclusionIdentity_5, quotientOutIdentity hq, quotientOutIdentity hq, add_comm]
    exact hsub _ _ hs ht
  rw [matrixEqIdealInclusion _ hs]
  simpa using hΔ _ _ _ h

theorem monoHs_2 (hq : MonoTriPrimeUltrafilterData I E q J ℓ) (hsub : IsAdmissibleLocalCondition_3 I E q) : MonoTriPrimeUltrafilterData I E (matrixInProof_282 Δ) J ℓ where
  mono s s' p p' m hs hs' h₁ h₂ hvImpl hm := by
    beta_reduce
    rw [matrixEqIdealInclusion _ hs, matrixEqIdealInclusion _ hs']
    simpa using hΔ _ _ _ (relBound_11 hq.mono hs hs' h₁ h₂ hvImpl hm)
  triImpl s u s' hs hs' hu := by
    beta_reduce
    rw [matrixEqIdealInclusion _ (isAdmissibleInProof_3 hs hs'), matrixEqIdealInclusion _ hu]
    simpa using hΔ _ _ _ (idealInclusionIsAdmissible hq.mono hq.triImpl hs hs' hu)
  prime s i hs hi := by
    simpa using matrixIdentity_162 hΔ hq.mono hi hs (c := 0) fun t ht => by rw [inlHprimeEq hq.prime hs ht hi, add_zero]
  move s s' g hs hs' hg := by
    have hvImpl : (s.mapLabels (PartitionPath.move g)).IsAdmissible (LocalImpl I E) := ⟨fun i => localMove (hs.1 i) hg, hs.2⟩
    simpa using addIdentity_559 hΔ hq.mono hvImpl hs hs' (c := 0) fun t ht =>
      (hq.move s t g hs ht hg).trans (add_zero _).symm
  context s s' I₁ I₂ x' hs hs' hon hx hx' hd h₁ h₂ := by
    have hvImpl : (s.mapLabels fun x => x.add x').IsAdmissible (LocalImpl I E) := ⟨fun i => localInProof (hs.1 i) hx, hs.2⟩
    simpa using addIdentity_559 hΔ hq.mono hvImpl hs hs' (c := 0) fun t ht =>
      (hq.context s t I₁ I₂ x' hs ht hon hx hx' hd h₁ h₂).trans (add_zero _).symm
  raise s s' c hs hs' :=
    addIdentity_559 hΔ hq.mono (s₁ := s.withShifts fun i => s.β i + c) hs hs hs' fun t ht => hq.raise s t c hs ht
  le s hs := (idealInclusionZeroAddLe hΔ hq.mono hsub hs).trans (hq.le s hs)

end ArithmeticProofFramework.FlatRealization.AddSubmonoidBddBelowTheory
