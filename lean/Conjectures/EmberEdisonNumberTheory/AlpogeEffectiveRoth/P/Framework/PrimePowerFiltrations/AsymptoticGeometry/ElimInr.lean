module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.AsymptoticGeometry.ICondition

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory

variable {Γ Δ Θ : Type}

theorem disjointGt (I₁ A : Finset MixedAlphabetIndex) : ∃ (σ : ℕ → mixedRenamingGroup) (J : ℕ → Finset MixedAlphabetIndex),
    (∀ i, EquivPermCondition (σ i) I₁ (J i)) ∧ (∀ i, Disjoint (J i) (I₁ ∪ A)) ∧
      Pairwise fun i i' => Disjoint (J i) (J i') := by
  choose σ J indepFunGt elimNeZero using existsDisjoint I₁
  let used : ℕ → Finset MixedAlphabetIndex := fun n => Nat.rec A (fun _ B => B ∪ J B) n
  have step : ∀ n, used (n + 1) = used n ∪ J (used n) := fun _ => rfl
  have mono : Monotone used := monotone_nat_of_le_succ fun n => step n ▸ Finset.subset_union_left
  have lt : ∀ i i', i < i' → Disjoint (J (used i)) (J (used i')) := fun i i' h =>
    ((indepFunGt (used i')).mono_right (le_trans (le_trans Finset.subset_union_right (mono h))
      Finset.subset_union_right)).symm
  refine ⟨fun i => σ (used i), fun i => J (used i), fun i => elimNeZero _, fun i => ?_, fun i i' h => ?_⟩
  · exact (indepFunGt (used i)).mono_right (Finset.union_subset_union le_rfl (mono i.zero_le))
  · exact (lt_or_gt_of_ne h).elim (lt i i') fun h' => (lt i' i h').symm

private theorem propextSubmoduleEq {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : eventProbability A = eventProbability B :=
  congrArg eventProbability (funext fun ω => propext (h ω))

private theorem valueEqZero_28 {A : MixedSampleSpace → Prop} (h : ∀ ω, ¬A ω) : eventProbability A = 0 := by
  rw [propextSubmoduleEq (B := fun _ => False) fun ω => iff_false_intro (h ω)]
  simp [eventProbability]

theorem locMono {V : MixedSampleSpace → Θ} {Z : MixedSampleSpace → Γ} {W : MixedSampleSpace → Δ} (h : Indep W V) (hZImpl : IsDeterminedBy Z V) :
    ConditionallyIndependent V (pairVariables Z W) Z := by
  have hLocIdentity_53 : Loc Z := h.2.1.rootSharpMordellConjecture hZImpl
  refine ⟨h.2.1, hLocIdentity_53.evalEqZero h.1, hLocIdentity_53, fun c ⟨z, w⟩ e => ?_⟩
  by_cases hz : z = e
  · subst hz
    have h₁ := (h.mono (Y := W) (Y' := pairVariables V Z) (fun _ _ e => e) fun _ _ e => Prod.ext e (hZImpl _ _ e)).2.2 w (c, z)
    have h₂ := (h.mono (Y := W) (fun _ _ e => e) hZImpl).2.2 w z
    simp only [Prod.mk.injEq] at h₁ ⊢
    rw [propextSubmoduleEq (A := fun ω => V ω = c ∧ (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ V ω = c ∧ Z ω = z)
        fun ω => by tauto, h₁,
      propextSubmoduleEq (A := fun ω => (Z ω = z ∧ W ω = w) ∧ Z ω = z) (B := fun ω => W ω = w ∧ Z ω = z) fun ω => by tauto, h₂]
    ring
  · have none : ∀ ω, ¬(pairVariables Z W ω = (z, w) ∧ Z ω = e) := fun ω h => hz ((congrArg Prod.fst h.1).symm.trans h.2)
    rw [valueEqZero_28 none, valueEqZero_28 fun ω h => none ω h.2, zero_mul, mul_zero]

theorem usedGt {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') : ConditionallyIndependent Z Z' fun _ => () :=
  ⟨h.1, h.2.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z _ => by simpa [eventProbability] using h.2.2 c z⟩

def elimInr_4 (Z : MixedSampleSpace → Γ) (W : ℕ → MixedSampleSpace → Δ) (i N : ℕ) : MixedSampleSpace → Γ × ({l // l < N ∧ l ≠ i} → Δ) :=
  pairVariables Z fun ω l => W l ω

theorem elimInr_34 {Z : MixedSampleSpace → Γ} {W : ℕ → MixedSampleSpace → Δ} {i N j : ℕ} (hj : j < N) (hi : j ≠ i) :
    IsDeterminedBy (pairVariables Z (W j)) (elimInr_4 Z W i N) :=
  fun _ _ e => Prod.ext (congrArg Prod.fst e :) (congrFun (congrArg Prod.snd e) ⟨j, hj, hi⟩)

theorem indepElimInr {Z : MixedSampleSpace → Γ} {W : ℕ → MixedSampleSpace → Δ} (h : ∀ i, Indep (W i) (pairVariables Z fun ω (l : Fin i) => W l ω))
    (i N : ℕ) : Indep (W i) (elimInr_4 Z W i N) := by
  induction N with
  | zero => exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :) (funext fun l => by omega)
  | succ N ih =>
    by_cases hN : N ≤ i
    · exact (h i).mono (fun _ _ e => e) fun _ _ e => Prod.ext (congrArg Prod.fst e :)
        (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, by omega⟩)
    · have new : Indep (W N) (pairVariables (W i) (elimInr_4 Z W i N)) := (h N).mono (fun _ _ e => e) fun _ _ e =>
        Prod.ext (congrFun (congrArg Prod.snd e) ⟨i, by omega⟩) (Prod.ext (congrArg Prod.fst e :)
          (funext fun l => congrFun (congrArg Prod.snd e) ⟨l, l.2.1⟩))
      refine (new.elimInProof ih).2.mono (fun _ _ e => e) fun ω ω' e => Prod.ext (congrArg (·.2.1) e) (funext fun l => ?_)
      by_cases hl : l.1 = N
      · have last : W N ω = W N ω' := congrArg Prod.fst e
        exact show W l ω = W l ω' by rw [hl, last]
      · exact congrFun (congrArg (·.2.2) e) ⟨l, by omega, l.2.2⟩

end ArithmeticProofFramework.ResidueGeometry.ILeSqrtOfSqLeTheory
