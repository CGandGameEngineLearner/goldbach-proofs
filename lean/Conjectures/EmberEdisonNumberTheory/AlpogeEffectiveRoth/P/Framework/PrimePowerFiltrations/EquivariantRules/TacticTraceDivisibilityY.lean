module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
open RadialMetricAction

variable {Γ Δ Θ : Type}

theorem valueNonneg_6 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := measureReal_nonneg
theorem measureRealMonoSubmoduleLe {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := measureReal_mono h
theorem propextSubmoduleEq {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : eventProbability A = eventProbability B := congrArg eventProbability (funext fun ω => propext (h ω))
theorem valueEqZero_28 {A : MixedSampleSpace → Prop} (h : ∀ ω, ¬A ω) : eventProbability A = 0 := by
  rw [eventProbability, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem addBound_5 {A B C : MixedSampleSpace → Prop} {b c : ℝ} (hb : eventProbability B ≤ b) (hc : eventProbability C ≤ c) (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) :
    eventProbability A ≤ b + c :=
  calc eventProbability A ≤ eventProbability fun ω => B ω ∨ C ω := measureRealMonoSubmoduleLe fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ eventProbability B + eventProbability C := measureReal_union_le {ω | B ω} {ω | C ω}
    _ ≤ b + c := add_le_add hb hc
theorem addBound_10 {B C : MixedSampleSpace → Prop} {b c : ℝ} (hb : eventProbability B ≤ b) (hc : eventProbability C ≤ c) : eventProbability (fun ω => B ω ∨ C ω) ≤ b + c :=
  addBound_5 hb hc fun _ hB hC => not_or.2 ⟨hB, hC⟩
theorem neCommGt (Z Z' : MixedSampleSpace → Γ) : eventProbability (fun ω => Z ω ≠ Z' ω) = eventProbability fun ω => Z' ω ≠ Z ω := propextSubmoduleEq fun _ => ne_comm

macro "traceDivisibilityY" : tactic =>
  `(tactic| (intro ω ω' h; simp only [pairVariables, mvPolynomialPolynomial_2, lieLeNorm, submoduleInProof_2, Prod.mk.injEq, Nat.cast_inj] at h ⊢; simp [h]))

theorem submoduleInjectiveSubmodule (Z : MixedSampleSpace → Γ) : IsDeterminedBy Z Z := fun _ _ h => h
theorem submoduleInjective (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') := fun _ _ h => congrArg Prod.fst h
theorem submoduleInjective_2 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') := fun _ _ h => congrArg Prod.snd h
theorem zInProof_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Z'' : MixedSampleSpace → Θ} (h : IsDeterminedBy Z Z') (h' : IsDeterminedBy Z' Z'') : IsDeterminedBy Z Z'' :=
  fun ω ω' e => h ω ω' (h' ω ω' e)
theorem zInProof {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Z'' : MixedSampleSpace → Θ} (h : IsDeterminedBy Z Z'') (h' : IsDeterminedBy Z' Z'') :
    IsDeterminedBy (pairVariables Z Z') Z'' := fun ω ω' e => Prod.ext (h ω ω' e) (h' ω ω' e)
theorem detLogLeToSubring [Nonempty Γ] {f : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : IsDeterminedBy f Z) : ∃ κ : Δ → Γ, ∀ ω, f ω = κ (Z ω) :=
  ⟨Function.extend Z f fun _ => Classical.arbitrary Γ, fun ω => (Function.FactorsThrough.extend_apply
    (fun a b e => h a b e) _ ω).symm⟩
theorem zModValInjective {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) : IsDeterminedBy X (lieLeNorm X) := fun _ _ h =>
  ZMod.val_injective q (Nat.cast_injective (R := ℤ) h)

theorem indepInProof_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Y : MixedSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z) : Indep Y Z' :=
  h.mono hY (submoduleInjectiveSubmodule _)
theorem indepInProof_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Y : MixedSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z') : Indep Z Y :=
  h.mono (submoduleInjectiveSubmodule _) hY
theorem indepInProof_12 {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} {Z₃ : MixedSampleSpace → Θ} (h : Indep Z₁ (pairVariables Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep Z₃ (pairVariables Z₁ Z₂) := (h.elimInProof h').1.symm
theorem finTwoArrowEquivLinearIndependent [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal E) (h' : IsUniformLocal E') (hi : Indep E E') :
    IsUniformLocal (pairVariables E E') := indepIff.2 ⟨h, h', hi⟩
theorem shift [Fintype Γ] [AddCommGroup Γ] {E f : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z)
    (hf : IsDeterminedBy f Z) : IsUniformLocal (fun ω => E ω + f ω) ∧ Indep (fun ω => E ω + f ω) Z := by
  obtain ⟨κ, hκ⟩ := detLogLeToSubring hf
  simpa only [Equiv.coe_addRight, ← hκ] using h.mvPolynomialDvdAeval hE fun z => Equiv.addRight (κ z)
theorem indepGt_6 [Fintype Γ] [AddCommGroup Γ] {E f : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z)
    (hf : IsDeterminedBy f Z) : IsUniformLocal (fun ω => E ω - f ω) ∧ Indep (fun ω => E ω - f ω) Z := by
  simpa only [sub_eq_add_neg] using shift (f := fun ω => -f ω) hE h fun ω ω' e => congrArg Neg.neg (hf ω ω' e)
theorem indepInProof_7 {q : ℕ} [NeZero q] {X : MixedSampleSpace → ZMod q} {V : MixedSampleSpace → ℤ} {Z : MixedSampleSpace → Δ} (hX : IsUniformLocal X) (h : Indep X Z)
    (hV : IsDeterminedBy V Z) : IsUniformLocal (mvPolynomialPolynomial_2 X V) ∧ Indep (mvPolynomialPolynomial_2 X V) Z :=
  shift hX h fun ω ω' e => congrArg Int.cast (hV ω ω' e)
theorem bothInProof [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') : SameLaw E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem eqOrNeIndep {A : MixedSampleSpace → Γ} {B : MixedSampleSpace → Δ} {E : MixedSampleSpace → Θ} (h : Indep B A) (hE : IsDeterminedBy E A) :
    ConditionallyIndependent A (pairVariables B E) E := by
  have lE := h.2.1.rootSharpMordellConjecture hE
  refine ⟨h.2.1, h.1.evalEqZero lE, lE, fun c ⟨b, e'⟩ e => ?_⟩
  rcases eq_or_ne e' e with rfl | hNeInProof
  · have h₁ := (indepInProof_2 h (zInProof (submoduleInjectiveSubmodule A) hE)).2.2 b (c, e')
    have h₂ := (indepInProof_2 h hE).2.2 b e'
    simp only [pairVariables, Prod.mk.injEq] at h₁ ⊢
    rw [propextSubmoduleEq (B := fun ω => B ω = b ∧ A ω = c ∧ E ω = e') (by tauto), h₁,
      propextSubmoduleEq (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e') (B := fun ω => B ω = b ∧ E ω = e') (by tauto), h₂]
    ring
  · simp only [pairVariables, Prod.mk.injEq]
    rw [valueEqZero_28 (A := fun ω => A ω = c ∧ (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => hNeInProof (h.2.1.2.symm.trans h.2.2),
      valueEqZero_28 (A := fun ω => (B ω = b ∧ E ω = e') ∧ E ω = e) fun ω h => hNeInProof (h.1.2.symm.trans h.2)]
    ring

theorem existsSubmoduleZMod [Fintype Γ] {A : MixedSampleSpace → Δ} {B : MixedSampleSpace → Θ} {V E₀ : MixedSampleSpace → Γ} (h : Indep A B) (hV : IsDeterminedBy V A)
    (h₀ : IsUniformLocal E₀) : ∃ E : MixedSampleSpace → Γ, IsUniformLocal E ∧ Indep (pairVariables E A) B ∧
      eventProbability (fun ω => E ω ≠ V ω) ≤ eventProbability fun ω => E₀ ω ≠ V ω := by
  obtain ⟨I, hI⟩ := h.1.evalEqZero h.2.1
  have triv : Indep E₀ fun _ => () := ⟨h₀.1, ⟨∅, fun _ _ _ => rfl⟩, fun c z => by simp [eventProbability]⟩
  obtain ⟨E, U, hU, hE, -, hpr, hf⟩ := disjointBound (h.1.rootSharpMordellConjecture hV) h₀ triv I
  have hT : Indep (submoduleSize U) (pairVariables A B) :=
    indepInProof (I := U) (fun ω ω' e => funext fun n => e n n.2) hI hU.symm
  refine ⟨E, hE, indepInProof_3 (hT.elimInProof h).1 (zInProof (zInProof_2 hf ?_) (submoduleInjective_2 _ _)), hpr⟩
  exact zInProof (zInProof (fun _ _ _ => rfl) (zInProof_2 hV (submoduleInjective_2 _ _))) (submoduleInjective _ _)

theorem zModIdentity_13 {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : ((lieLeNorm X ω : ℤ) : ZMod q) = X ω := by simp [lieLeNorm]
theorem neZeroSubmoduleLe {q : ℕ} (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : (0 : ℝ) ≤ (lieLeNorm X ω : ℝ) := by simp [lieLeNorm]
theorem qBound_3 {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : (lieLeNorm X ω : ℝ) ≤ q := by
  rw [lieLeNorm, Int.cast_natCast]
  exact_mod_cast (ZMod.val_lt (X ω)).le
theorem qBound {q : ℕ} [NeZero q] (X : MixedSampleSpace → ZMod q) (ω : MixedSampleSpace) : |(lieLeNorm X ω : ℝ)| ≤ q := by
  rw [abs_of_nonneg (neZeroSubmoduleLe X ω)]
  exact qBound_3 X ω

end ArithmeticProofFramework.ResidueGeometry.ENNRealIsDenseTheory
