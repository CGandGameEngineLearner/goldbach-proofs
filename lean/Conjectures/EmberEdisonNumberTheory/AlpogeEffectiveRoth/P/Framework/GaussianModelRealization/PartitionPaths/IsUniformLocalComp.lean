module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ProductSubmodules

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
variable {Γ Δ Θ : Type}

theorem submoduleSize_4 (I : Finset MixedAlphabetIndex) : IsUniformLocal (submoduleSize I) := by
  refine ⟨ExportDependsOnTheory.locSubmoduleSize I, fun c => ?_⟩
  rw [← ExportDependsOnTheory.submoduleSizeEqCard I c, map_measureReal_apply (ExportDependsOnTheory.measurableSubmoduleSize I) MeasurableSet.of_discrete]
  rfl

theorem IsUniformLocal.locInProof [Fintype Γ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (g : mixedRenamingGroup) : IsUniformLocal (moveVar g E) :=
  ⟨h.1.locInProof g, fun c => (locIdentity_2 g (h.1.comp (· = c))).trans (h.2 c)⟩

theorem IsUniformLocal.comp [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) {f : Γ → Δ} (hf : SubmoduleCondition_3 f) :
    IsUniformLocal (f ∘ E) := by
  classical
  refine ⟨h.1.comp f, fun c => (ExportDependsOnTheory.filterIdentityUnivGt h (f · = c)).trans ?_⟩
  have hΓ : (Fintype.card Γ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E 0⟩).ne'
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨c⟩).ne'
  rw [ContinuousDifferentiableCondition.degreeOfEqMinpoly, div_eq_div_iff hΓ hΔ, one_mul, ← hf c, Nat.cast_mul, Nat.card_eq_fintype_card, Fintype.card_subtype]

theorem uniqueApplySymmApply [Fintype Γ] [Fintype Δ] (e : Γ ≃ Δ) : SubmoduleCondition_3 e := fun c => by
  have : Unique {a // e a = c} :=
    ⟨⟨⟨e.symm c, e.apply_symm_apply c⟩⟩, fun a => Subtype.ext (e.eq_symm_apply.2 a.2)⟩
  rw [Nat.card_unique, one_mul, Fintype.card_congr e]

theorem cardEqFintypeCardCardSubtype [Fintype Γ] [Fintype Δ] [AddCommGroup Γ] [AddCommGroup Δ] (f : Γ →+ Δ)
    (hf : Function.Surjective f) : SubmoduleCondition_3 f := fun c => by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, ← Finset.card_univ (α := Γ),
    Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ) (t := Finset.univ) fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun c' _ => AddMonoidHom.card_fiber_eq_of_mem_range f (hf c') (hf c),
    Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm]

namespace ExportDependsOnTheory
theorem submoduleIndep [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} (h : IsUniformLocal E) (e : Γ ≃ Δ) : IsUniformLocal fun ω => e (E ω) :=
  h.comp (uniqueApplySymmApply e)

theorem mulIdentity_56 {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') (P : Γ → Prop) (Q : Δ → Prop) :
    eventProbability (fun ω => P (Z ω) ∧ Q (Z' ω)) = eventProbability (fun ω => P (Z ω)) * eventProbability fun ω => Q (Z' ω) := by
  classical
  obtain ⟨s, hs⟩ := separableEqEval h.1
  obtain ⟨t, ht⟩ := separableEqEval h.2.1
  rw [filterIdentity_3 (h.1.evalEqZero h.2.1) (fun x => P x.1 ∧ Q x.2) (s := s ×ˢ t) fun ω => Finset.mem_product.2 ⟨hs ω, ht ω⟩,
    filterIdentity_3 h.1 P hs, filterIdentity_3 h.2.1 Q ht, Finset.sum_mul_sum, ← Finset.sum_product', ← Finset.filter_product]
  refine Finset.sum_congr (by congr) fun x _ => ?_
  rw [← h.2.2]
  exact propextSubmoduleEq fun ω => Prod.ext_iff

theorem submoduleInjectiveSubmodule (Z : MixedSampleSpace → Γ) : IsDeterminedBy Z Z := fun _ _ e => e
theorem submoduleInjective (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z (pairVariables Z Z') := fun _ _ e => congrArg Prod.fst e
theorem submoduleInjective_2 (Z : MixedSampleSpace → Γ) (Z' : MixedSampleSpace → Δ) : IsDeterminedBy Z' (pairVariables Z Z') := fun _ _ e => congrArg Prod.snd e

theorem submoduleSubmoduleHA [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal E := by
  refine ⟨h.1.rootSharpMordellConjecture (submoduleInjective E E'), fun c => ?_⟩
  have hΔ : (Fintype.card Δ : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Fintype.card_pos_iff.2 ⟨E' 0⟩).ne'
  rw [← sumIdentity_27 (h.1.rootSharpMordellConjecture (submoduleInjective_2 E E')) (A := fun ω => E ω = c) (h.1.comp (·.1 = c)) (s := Finset.univ)
    fun _ _ => Finset.mem_univ _,
    Finset.sum_congr rfl fun z _ => (propextSubmoduleEq fun ω => and_comm.trans Prod.ext_iff.symm).trans (h.2 (c, z)),
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_prod, Nat.cast_mul, mul_one_div,
    div_mul_cancel_right₀ hΔ, one_div]

theorem submoduleHASubmodule [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E E')) : IsUniformLocal E' :=
  submoduleSubmoduleHA (submoduleIndep h (Equiv.prodComm Γ Δ))
end ExportDependsOnTheory

theorem indepIff [Fintype Γ] [Fintype Δ] {E : MixedSampleSpace → Γ} {E' : MixedSampleSpace → Δ} :
    IsUniformLocal (pairVariables E E') ↔ IsUniformLocal E ∧ IsUniformLocal E' ∧ Indep E E' := by
  have card : (1 : ℝ) / Fintype.card (Γ × Δ) = 1 / Fintype.card Γ * (1 / Fintype.card Δ) := by
    rw [Fintype.card_prod, Nat.cast_mul, one_div_mul_one_div]
  constructor
  · intro h
    have h₁ := ExportDependsOnTheory.submoduleSubmoduleHA h
    have h₂ := ExportDependsOnTheory.submoduleHASubmodule h
    refine ⟨h₁, h₂, h₁.1, h₂.1, fun c z => ?_⟩
    rw [h₁.2, h₂.2, ← card, ← h.2 (c, z)]
    exact ExportDependsOnTheory.propextSubmoduleEq fun ω => (Prod.mk_inj).symm
  · rintro ⟨h₁, h₂, h⟩
    refine ⟨h₁.1.evalEqZero h₂.1, fun c => ?_⟩
    rw [card, ← h₁.2 c.1, ← h₂.2 c.2, ← h.2.2]
    exact ExportDependsOnTheory.propextSubmoduleEq fun ω => Prod.ext_iff

theorem iffCardSubmoduleIndep {σ : Type} [Fintype σ] [DecidableEq σ] {Γ : σ → Type} [∀ α, Fintype (Γ α)]
    {E : ∀ α, MixedSampleSpace → Γ α} : IsUniformLocal (fun ω α => E α ω) ↔ (∀ α, IsUniformLocal (E α)) ∧ MutuallyIndependent E := by
  have card : (1 : ℝ) / Fintype.card (∀ α, Γ α) = ∏ α, (1 : ℝ) / Fintype.card (Γ α) := by simp
  constructor
  · intro h
    have h₁ : ∀ α, IsUniformLocal (E α) := fun α => ExportDependsOnTheory.submoduleSubmoduleHA (ExportDependsOnTheory.submoduleIndep h (Equiv.piSplitAt α Γ))
    refine ⟨h₁, fun α => (h₁ α).1, fun c => ?_⟩
    rw [Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← card, ← h.2 c]
    exact ExportDependsOnTheory.propextSubmoduleEq fun ω => funext_iff.symm
  · rintro ⟨h₁, h⟩
    refine ⟨Loc.productSubmodules h.1, fun c => ?_⟩
    rw [card, ← Finset.prod_congr rfl fun α _ => (h₁ α).2 (c α), ← h.2]
    exact ExportDependsOnTheory.propextSubmoduleEq fun ω => funext_iff

theorem Indep.symm {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') : Indep Z' Z :=
  ⟨h.2.1, h.1, fun z c => by rw [mul_comm, ← h.2.2]; exact ExportDependsOnTheory.propextSubmoduleEq fun ω => and_comm⟩

theorem Indep.locInProof {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} (h : Indep Z Z') (g : mixedRenamingGroup) : Indep (moveVar g Z) (moveVar g Z') := by
  refine ⟨h.1.locInProof g, h.2.1.locInProof g, fun c z => ?_⟩
  have e := locIdentity_2 g ((h.1.evalEqZero h.2.1).comp fun x => x.1 = c ∧ x.2 = z)
  have e₁ := locIdentity_2 g (h.1.comp (· = c))
  have e₂ := locIdentity_2 g (h.2.1.comp (· = z))
  exact e.trans ((h.2.2 c z).trans (congrArg₂ (· * ·) e₁ e₂).symm)

theorem Indep.mono {Γ' Δ' : Type} {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {Y : MixedSampleSpace → Γ'} {Y' : MixedSampleSpace → Δ'} (h : Indep Z Z')
    (hY : IsDeterminedBy Y Z) (hY' : IsDeterminedBy Y' Z') : Indep Y Y' := by
  refine ⟨h.1.rootSharpMordellConjecture hY, h.2.1.rootSharpMordellConjecture hY', fun c z => ?_⟩
  obtain ⟨P, hP⟩ := ExportDependsOnTheory.existsPropext (Z := Z) (A := fun ω => Y ω = c) fun ω ω' e => congrArg (· = c) (hY ω ω' e)
  obtain ⟨Q, hQ⟩ := ExportDependsOnTheory.existsPropext (Z := Z') (A := fun ω => Y' ω = z) fun ω ω' e => congrArg (· = z) (hY' ω ω' e)
  rw [hP, hQ, ← ExportDependsOnTheory.mulIdentity_56 h]
  exact ExportDependsOnTheory.propextSubmoduleEq fun ω => by rw [congrFun hP ω, congrFun hQ ω]

theorem indepInProof {Z : MixedSampleSpace → Γ} {Z' : MixedSampleSpace → Δ} {I I' : Finset MixedAlphabetIndex} (h : DependsOn Z (I : Set MixedAlphabetIndex))
    (h' : DependsOn Z' (I' : Set MixedAlphabetIndex)) (hd : Disjoint I I') : Indep Z Z' :=
  ⟨⟨I, h⟩, ⟨I', h'⟩, fun c z => ExportDependsOnTheory.mulIdentity_115 (ExportDependsOnTheory.dependsOnInProof_3 h (ExportDependsOnTheory.dependsOnGt Z (· = c)))
    (ExportDependsOnTheory.dependsOnInProof_3 h' (ExportDependsOnTheory.dependsOnGt Z' (· = z))) hd⟩

theorem Indep.elimInProof {Z₁ : MixedSampleSpace → Γ} {Z₂ : MixedSampleSpace → Δ} {Z₃ : MixedSampleSpace → Θ} (h : Indep Z₁ (pairVariables Z₂ Z₃)) (h' : Indep Z₂ Z₃) :
    Indep (pairVariables Z₁ Z₂) Z₃ ∧ Indep Z₂ (pairVariables Z₁ Z₃) := by
  have all : ∀ a b c, eventProbability (fun ω => Z₁ ω = a ∧ pairVariables Z₂ Z₃ ω = (b, c)) =
      eventProbability (fun ω => Z₁ ω = a) * (eventProbability (fun ω => Z₂ ω = b) * eventProbability fun ω => Z₃ ω = c) := fun a b c => by
    rw [h.2.2, ← h'.2.2]
    exact congrArg _ (ExportDependsOnTheory.propextSubmoduleEq fun ω => Prod.ext_iff)
  have h₂ := h.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Z₁) (ExportDependsOnTheory.submoduleInjective Z₂ Z₃)
  have h₃ := h.mono (ExportDependsOnTheory.submoduleInjectiveSubmodule Z₁) (ExportDependsOnTheory.submoduleInjective_2 Z₂ Z₃)
  refine ⟨⟨h.1.evalEqZero h'.1, h'.2.1, fun ⟨a, b⟩ c => ?_⟩, h'.1, h.1.evalEqZero h'.2.1, fun b ⟨a, c⟩ => ?_⟩
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₂.2.2, mul_assoc, ← all]
    exact ExportDependsOnTheory.propextSubmoduleEq fun ω => and_assoc
  · simp only [Prod.mk.injEq] at all ⊢
    rw [h₃.2.2, mul_left_comm, ← all]
    exact ExportDependsOnTheory.propextSubmoduleEq fun ω => and_left_comm

theorem Indep.mvPolynomialDvdAeval [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    IsUniformLocal (fun ω => e (Z ω) (E ω)) ∧ Indep (fun ω => e (Z ω) (E ω)) Z := by
  have loc : Loc fun ω => e (Z ω) (E ω) := (h.1.evalEqZero h.2.1).comp fun x => e x.2 x.1
  have valuationLtOne_7 : ∀ c z, eventProbability (fun ω => e (Z ω) (E ω) = c ∧ Z ω = z) = 1 / Fintype.card Γ * eventProbability fun ω => Z ω = z := by
    intro c z
    rw [← hE.2 ((e z).symm c), ← h.2.2]
    exact ExportDependsOnTheory.propextSubmoduleEq fun ω => and_congr_left fun hz => by rw [hz, Equiv.eq_symm_apply]
  have valuationIdentity_2 : IsUniformLocal fun ω => e (Z ω) (E ω) := by
    refine ⟨loc, fun c => ?_⟩
    obtain ⟨s, hs⟩ := ExportDependsOnTheory.separableEqEval h.2.1
    rw [← ExportDependsOnTheory.sumIdentity_27 h.2.1 (A := fun ω => e (Z ω) (E ω) = c) (loc.comp (· = c)) fun ω _ => hs ω,
      Finset.sum_congr rfl fun z _ => (ExportDependsOnTheory.propextSubmoduleEq fun ω => and_comm).trans (valuationLtOne_7 c z),
      ← Finset.mul_sum, ExportDependsOnTheory.iccEqW h.2.1 hs, mul_one]
  exact ⟨valuationIdentity_2, loc, h.2.1, fun c z => by rw [valuationLtOne_7, valuationIdentity_2.2]⟩

namespace ExportDependsOnTheory
theorem keyInductionOn {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, MixedSampleSpace → Γ α} {I : σ → Finset MixedAlphabetIndex}
    (h : ∀ α, DependsOn (Z α) (I α : Set MixedAlphabetIndex)) (hd : Pairwise fun α β => Disjoint (I α) (I β)) : MutuallyIndependent Z := by
  classical
  refine ⟨fun α => ⟨I α, h α⟩, fun c => ?_⟩
  have key : ∀ s : Finset σ, eventProbability (fun ω => ∀ α ∈ s, Z α ω = c α) = ∏ α ∈ s, eventProbability fun ω => Z α ω = c α := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using oneIdentity_10 fun _ => trivial
    | insert α s hα ih =>
      have dep : DependsOn (fun ω => ∀ β ∈ s, Z β ω = c β) ((s.biUnion I : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
        fun ω ω' e => propext (forall₂_congr fun β hβ => by
          rw [h β fun n hn => e n (Finset.mem_biUnion.2 ⟨β, hβ, hn⟩)])
      rw [Finset.prod_insert hα, ← ih, ← mulIdentity_115 (dependsOnInProof_3 (h α) (dependsOnGt _ (· = c α))) dep
        ((Finset.disjoint_biUnion_right ..).2 fun β hβ => hd fun e => hα (e ▸ hβ))]
      exact propextSubmoduleEq fun ω => Finset.forall_mem_insert ..
  simpa using key Finset.univ

theorem locInProof_6 {Z : MixedSampleSpace → Γ} (h : Loc Z) (g : mixedRenamingGroup) : SameLaw (moveVar g Z) Z := fun c => locIdentity_2 g (h.comp (· = c))

theorem bothInProof [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') : SameLaw E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm

theorem extIffHE {Z Y : MixedSampleSpace → Γ} {Z' Y' : MixedSampleSpace → Δ} (h : Indep Z Z') (h' : Indep Y Y') (l : SameLaw Z Y)
    (l' : SameLaw Z' Y') : SameLaw (pairVariables Z Z') (pairVariables Y Y') := fun ⟨c, z⟩ => by
  simp only [Prod.mk.injEq]
  rw [h.2.2, h'.2.2, l, l']
end ExportDependsOnTheory

end ArithmeticProofFramework.ResidueGeometry
