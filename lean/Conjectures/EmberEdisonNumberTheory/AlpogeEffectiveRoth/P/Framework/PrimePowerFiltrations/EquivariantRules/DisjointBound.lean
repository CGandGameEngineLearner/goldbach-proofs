module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaloisReductionEstimates.UniformModularVariables.FoundationsLemmas

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory

variable {Γ Δ Θ : Type}

theorem valueNonneg_6 (A : MixedSampleSpace → Prop) : 0 ≤ eventProbability A := measureReal_nonneg
theorem oneBound_8 (A : MixedSampleSpace → Prop) : eventProbability A ≤ 1 := measureReal_le_one
theorem measureRealMonoSubmoduleLe {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω → B ω) : eventProbability A ≤ eventProbability B := measureReal_mono h
theorem propextSubmoduleEq {A B : MixedSampleSpace → Prop} (h : ∀ ω, A ω ↔ B ω) : eventProbability A = eventProbability B := congrArg eventProbability (funext fun ω => propext (h ω))
theorem valueEqZero_28 {A : MixedSampleSpace → Prop} (h : ∀ ω, ¬A ω) : eventProbability A = 0 := by
  rw [eventProbability, show {ω | A ω} = ∅ from Set.eq_empty_of_forall_notMem h, measureReal_empty]
theorem oneIdentity_55 : eventProbability (fun _ => True) = 1 := by simp [eventProbability]
theorem submoduleInlLe {A B : MixedSampleSpace → Prop} {τ : ℝ} (hB : eventProbability (fun ω => ¬B ω) ≤ τ) (h : ∀ ω, B ω → A ω) :
    eventProbability (fun ω => ¬A ω) ≤ τ := (measureRealMonoSubmoduleLe fun ω => mt (h ω)).trans hB
theorem addBound_5 {A B C : MixedSampleSpace → Prop} (h : ∀ ω, ¬B ω → ¬C ω → ¬A ω) : eventProbability A ≤ eventProbability B + eventProbability C :=
  calc eventProbability A ≤ eventProbability fun ω => B ω ∨ C ω := measureRealMonoSubmoduleLe fun ω hA => by_contra fun hn => h ω (hn ∘ .inl) (hn ∘ .inr) hA
    _ ≤ eventProbability B + eventProbability C := measureReal_union_le {ω | B ω} {ω | C ω}
theorem addDistinct_2 (Z Z' : MixedSampleSpace → Γ) (P : Γ → Prop) :
    eventProbability (fun ω => P (Z ω)) ≤ eventProbability (fun ω => P (Z' ω)) + eventProbability fun ω => Z ω ≠ Z' ω :=
  addBound_5 fun _ h h' => not_not.1 h' ▸ h
theorem addDistinctNeComm (Z Z' : MixedSampleSpace → Γ) (P : Γ → Prop) :
    |eventProbability (fun ω => P (Z ω)) - eventProbability fun ω => P (Z' ω)| ≤ eventProbability fun ω => Z ω ≠ Z' ω := by
  have h := addDistinct_2 Z' Z P
  rw [propextSubmoduleEq (A := fun ω => Z' ω ≠ Z ω) fun _ => ne_comm] at h
  exact abs_sub_le_iff.2 ⟨by linarith [addDistinct_2 Z Z' P], by linarith⟩

theorem locGt {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') (f : Γ → Δ → Θ) :
    Loc fun ω => f (Z ω) (Z' ω) := (h.evalEqZero h').comp fun c => f c.1 c.2
theorem locGtC (c : Γ) : Loc fun _ : MixedSampleSpace => c := ⟨∅, fun _ _ _ => rfl⟩
theorem measurableSetInProof_2 {A : MixedSampleSpace → Prop} (h : Loc A) : MeasurableSet {ω | A ω} := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, rfl⟩ := dependsOn_iff_exists_comp.1 hI
  exact (Measurable.of_eval fun n => measurable_pi_apply n.1) (MeasurableSet.of_discrete (s := {x | g x}))
theorem addIdentity_311 (A : MixedSampleSpace → Prop) {B : MixedSampleSpace → Prop} (hB : Loc B) :
    eventProbability A = eventProbability (fun ω => A ω ∧ B ω) + eventProbability fun ω => A ω ∧ ¬B ω :=
  (measureReal_inter_add_sdiff (s := {ω | A ω}) (measurableSetInProof_2 hB)).symm
theorem sumIdentity_43 {A : MixedSampleSpace → Prop} {W : MixedSampleSpace → Γ} (hA : Loc A) (hW : Loc W) {s : Finset Γ} (hs : ∀ ω, W ω ∈ s) :
    eventProbability A = ∑ w ∈ s, eventProbability fun ω => A ω ∧ W ω = w := by
  have e : {ω | A ω} = ⋃ w ∈ s, {ω | A ω ∧ W ω = w} := by
    ext ω
    simp [hs ω]
  rw [eventProbability, e, measureReal_biUnion_finset]
  · rfl
  · exact fun w _ w' _ hNeInProof => Set.disjoint_left.2 fun ω h h' => hNeInProof (h.2.symm.trans h'.2)
  · exact fun w _ => measurableSetInProof_2 (locGt hA hW fun a b => a ∧ b = w)
theorem polynomialNeNum {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Loc Z) (h' : Loc Z') :
    ∃ I : Finset MixedAlphabetIndex, DependsOn Z (I : Set MixedAlphabetIndex) ∧ DependsOn Z' (I : Set MixedAlphabetIndex) :=
  let ⟨I, hI⟩ := h.evalEqZero h'
  ⟨I, fun _ _ e => congrArg Prod.fst (hI e), fun _ _ e => congrArg Prod.snd (hI e)⟩

theorem indepGt {Z : MixedSampleSpace → Γ} (h : Loc Z) : Indep Z fun _ => () :=
  ⟨h, locGtC _, fun _ _ => by simp [eventProbability]⟩
theorem indepInProof_3 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Y : MixedSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z) : Indep Y Z' :=
  h.mono hY fun _ _ e => e
theorem indepInProof_2 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Y : MixedSampleSpace → Θ} (h : Indep Z Z') (hY : IsDeterminedBy Y Z') : Indep Z Y :=
  h.mono (fun _ _ e => e) hY
theorem mulIdentity_206 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') (P : Γ → Prop) (z : Δ) :
    eventProbability (fun ω => P (Z ω) ∧ Z' ω = z) = eventProbability (fun ω => P (Z ω)) * eventProbability fun ω => Z' ω = z := by
  simpa using (indepInProof_3 h (Y := fun ω => P (Z ω)) fun _ _ e => congrArg P e).2.2 True z
theorem sumIdentityLocGtGt [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z) (P : Δ → Γ → Prop) :
    eventProbability (fun ω => P (Z ω) (E ω)) = 𝔼 c, eventProbability fun ω => P (Z ω) c := by
  rw [sumIdentity_43 (locGt h.2.1 h.1 P) h.1 fun ω => Finset.mem_univ (E ω), Fintype.expect_eq_sum_div_card,
    Finset.sum_div]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [propextSubmoduleEq (B := fun ω => P (Z ω) c ∧ E ω = c) fun ω => and_congr_left fun e => by rw [e],
    mulIdentity_206 h.symm (P · c) c, hE.2, mul_one_div]
open Classical in
theorem indepGtExpectCongrGt [Fintype Γ] {E : MixedSampleSpace → Γ} (hE : IsUniformLocal E) (P : Γ → Prop) :
    eventProbability (fun ω => P (E ω)) = 𝔼 c, if P c then (1 : ℝ) else 0 := by
  rw [sumIdentityLocGtGt hE (indepGt hE.1) fun _ c => P c]
  refine Finset.expect_congr rfl fun c _ => ?_
  by_cases hc : P c <;> simp [eventProbability, hc]
open Classical in
theorem cardBound_36 [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z) (P : Δ → Γ → Prop)
    {m : ℝ} (hm : ∀ ω, ((Finset.univ.filter (P (Z ω))).card : ℝ) ≤ m) :
    eventProbability (fun ω => P (Z ω) (E ω)) ≤ m / Fintype.card Γ := by
  have hs : ∀ ω, Z ω ∈ h.2.1.finiteDimensionalFieldRange.toFinset := fun ω => by simp
  have honeImpl := sumIdentity_43 (locGtC True) h.2.1 hs
  rw [oneIdentity_55] at honeImpl
  rw [sumIdentity_43 (locGt h.2.1 h.1 P) h.2.1 hs, ← mul_one (m / _), honeImpl, Finset.mul_sum]
  refine Finset.sum_le_sum fun z hz => ?_
  obtain ⟨dimInProof_29, rfl⟩ : z ∈ Set.range Z := by simpa using hz
  rw [propextSubmoduleEq (B := fun ω => P (Z dimInProof_29) (E ω) ∧ Z ω = Z dimInProof_29) fun ω => and_congr_left fun e => by rw [e],
    mulIdentity_206 h, indepGtExpectCongrGt hE, Fintype.expect_eq_sum_div_card, Finset.sum_boole]
  simp only [true_and]
  gcongr
  · exact valueNonneg_6 _
  · exact hm dimInProof_29

open Classical in
theorem existsHIHV {Z : MixedSampleSpace → Δ} {V V' : MixedSampleSpace → Γ} (hZImpl : Loc Z) (hV : Loc V) (hV' : Loc V') {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), eventProbability (fun ω => (Z ω, V ω) ∈ A) - eventProbability (fun ω => (Z ω, V' ω) ∈ A) ≤ τ) :
    ∃ k : mixedRenamingGroup, moveVar k Z = Z ∧ eventProbability (fun ω => moveVar k V' ω ≠ V ω) ≤ τ := by
  obtain ⟨I, hI, hI'⟩ := polynomialNeNum (hZImpl.evalEqZero hV) (hZImpl.evalEqZero hV')
  obtain ⟨g, -, hg⟩ := renamingBound hI hI' h
  obtain ⟨good, hgood⟩ : ∃ good : MixedSampleSpace → Prop, good = fun ω => moveVar g (pairVariables Z V) ω = pairVariables Z V' ω := ⟨_, rfl⟩
  have hLocEqHgood : Loc good := hgood ▸ locGt ((hZImpl.evalEqZero hV).locInProof g) (hZImpl.evalEqZero hV') Eq
  set submoduleLoc_2 : MixedSampleSpace → Prop := moveVar g⁻¹ good
  have hLocIdentity_57 : Loc submoduleLoc_2 := hLocEqHgood.locInProof g⁻¹
  have move : ∀ P : Δ × Γ → Prop, eventProbability (fun ω => P (Z ω, V' ω) ∧ good ω) = eventProbability fun ω => P (Z ω, V ω) ∧ submoduleLoc_2 ω := by
    intro P
    rw [← locIdentity_2 g⁻¹ (locGt (hZImpl.evalEqZero hV') hLocEqHgood fun c b => P c ∧ b)]
    refine propextSubmoduleEq fun ω => and_congr_left fun e => ?_
    have e' : pairVariables Z V (g.1.symm (g.1 ω)) = pairVariables Z V' (g.1 ω) := by
      rw [hgood] at e
      exact e
    rw [Equiv.symm_apply_apply] at e'
    exact (iff_of_eq (congrArg P e')).symm
  have law : SameLaw (fun ω => (Z ω, if good ω then some (V' ω) else none))
      fun ω => (Z ω, if submoduleLoc_2 ω then some (V ω) else none) := by
    rintro ⟨z, _ | c⟩
    · have h₁ := addIdentity_311 (fun ω => Z ω = z) hLocEqHgood
      have h₂ := addIdentity_311 (fun ω => Z ω = z) hLocIdentity_57
      have h₃ := move fun c => c.1 = z
      simp only [Prod.mk.injEq, ite_eq_right_iff, reduceCtorEq, imp_false]
      linarith
    · simpa [and_assoc, and_comm, and_left_comm] using move fun c' => c' = (z, c)
  obtain ⟨k, hk⟩ := conj' (locGt (hZImpl.evalEqZero hV') hLocEqHgood fun c b => (c.1, if b then some c.2 else none))
    (locGt (hZImpl.evalEqZero hV) hLocIdentity_57 fun c b => (c.1, if b then some c.2 else none)) law
  refine ⟨k, funext fun ω => congrArg Prod.fst (congrFun hk ω), ?_⟩
  have hUnivGtGood : eventProbability (fun ω => ¬submoduleLoc_2 ω) ≤ τ := (locIdentity_2 g⁻¹ (hLocEqHgood.comp Not)).trans_le (hgood ▸ hg)
  refine submoduleInlLe hUnivGtGood fun ω hω => ?_
  have e := congrArg Prod.snd (congrFun hk ω)
  simp only [Function.comp, ite_eq_left (show submoduleLoc_2 ω from hω), Option.ite_none_right_eq_some, Option.some.injEq] at e
  exact e.2

theorem disjointIdentity [Fintype Γ] [Nonempty Γ] {Z : MixedSampleSpace → Δ} {V : MixedSampleSpace → Γ} (hZImpl : Loc Z) (hV : Loc V) {τ : ℝ}
    (h : ∀ A : Set (Δ × Γ), eventProbability (fun ω => (Z ω, V ω) ∈ A) ≤ (𝔼 c : Γ, eventProbability fun ω => (Z ω, c) ∈ A) + τ) :
    ∃ E : MixedSampleSpace → Γ, IsUniformLocal E ∧ Indep E Z ∧ eventProbability (fun ω => E ω ≠ V ω) ≤ τ := by
  obtain ⟨E, hE, hi⟩ := isRatLeSqrt Γ hZImpl
  obtain ⟨k, hk, hτ⟩ := existsHIHV hZImpl hV hE.1 (τ := τ) fun A => by
    rw [sumIdentityLocGtGt hE hi fun z c => (z, c) ∈ A]
    linarith [h A]
  exact ⟨moveVar k E, hE.locInProof k, hk ▸ hi.locInProof k, hτ⟩

theorem indepDistinct [Fintype Γ] [Nonempty Γ] {L L' : MixedSampleSpace → Δ} {V E : MixedSampleSpace → Γ} (hL : Loc L) (hV : Loc V)
    (hE : IsUniformLocal E) (hi : Indep E L') : ∃ E' : MixedSampleSpace → Γ, IsUniformLocal E' ∧ Indep E' L ∧
      eventProbability (fun ω => E' ω ≠ V ω) ≤ eventProbability (fun ω => E ω ≠ V ω) + 2 * eventProbability fun ω => L ω ≠ L' ω := by
  refine disjointIdentity hL hV fun A => ?_
  have h₁ : eventProbability (fun ω => (L ω, V ω) ∈ A) ≤ eventProbability (fun ω => (L' ω, V ω) ∈ A) + eventProbability fun ω => L ω ≠ L' ω :=
    addBound_5 fun _ h h' => not_not.1 h' ▸ h
  have h₂ : eventProbability (fun ω => (L' ω, V ω) ∈ A) ≤ eventProbability (fun ω => (L' ω, E ω) ∈ A) + eventProbability fun ω => E ω ≠ V ω :=
    addBound_5 fun _ h h' => not_not.1 h' ▸ h
  have h₃ : (𝔼 c : Γ, eventProbability fun ω => (L' ω, c) ∈ A) ≤
      𝔼 c : Γ, ((eventProbability fun ω => (L ω, c) ∈ A) + eventProbability fun ω => L ω ≠ L' ω) :=
    Finset.expect_le_expect fun c _ => addBound_5 fun _ h h' => not_not.1 h' ▸ h
  rw [Finset.expect_add_distrib, Fintype.expect_const] at h₃
  rw [sumIdentityLocGtGt hE hi fun z c => (z, c) ∈ A] at h₂
  linarith

theorem disjointBound [Fintype Γ] {Z : MixedSampleSpace → Δ} {V E₀ : MixedSampleSpace → Γ} (hV : Loc V) (h₀ : IsUniformLocal E₀) (hi : Indep E₀ Z)
    (I : Finset MixedAlphabetIndex) : ∃ (E : MixedSampleSpace → Γ) (U : Finset MixedAlphabetIndex), Disjoint I U ∧ IsUniformLocal E ∧ Indep E Z ∧
      eventProbability (fun ω => E ω ≠ V ω) ≤ eventProbability (fun ω => E₀ ω ≠ V ω) ∧ IsDeterminedBy E (pairVariables (pairVariables Z V) (submoduleSize U)) := by
  have hW := hi.2.1.evalEqZero hV
  have hc : ConditionallyIndependent (pairVariables Z V) E₀ (pairVariables Z V) := by
    refine ⟨hW, h₀.1, hW, fun c z e => ?_⟩
    rcases eq_or_ne c e with rfl | hNeInProof
    · rw [propextSubmoduleEq (B := fun ω => E₀ ω = z ∧ pairVariables Z V ω = c) (by tauto), mul_comm]
      simp only [and_self]
    · rw [valueEqZero_28 fun ω h => hNeInProof (h.1.symm.trans h.2.2),
        valueEqZero_28 (A := fun ω => pairVariables Z V ω = c ∧ pairVariables Z V ω = e) fun ω h => hNeInProof (h.1.symm.trans h.2),
        zero_mul, zero_mul]
  obtain ⟨I', hI'⟩ := hW
  obtain ⟨g, U, hU, hg, hf⟩ := hc.algebraicNumbersEqConj (fun _ _ e => e) (I := I ∪ I') (hI'.mono (by simp))
  have hZImpl : moveVar g Z = Z := funext fun ω => congrArg Prod.fst (congrFun hg ω)
  have hVg : moveVar g V = V := funext fun ω => congrArg Prod.snd (congrFun hg ω)
  refine ⟨moveVar g E₀, U, hU.mono_left Finset.subset_union_left, h₀.locInProof g, hZImpl ▸ hi.locInProof g, ?_, hf⟩
  rw [← locIdentity_2 g (locGt h₀.1 hV Ne)]
  exact measureRealMonoSubmoduleLe fun ω h e => h (e.trans (congrFun hVg ω))

end ArithmeticProofFramework.ResidueGeometry.AbsSubLeExpectEqSumDivCardTheory
