import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.GaussianGeometryMethod.RandomIntegerVariables.ZModCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.Box
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.HIDependsOn
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.MeasureTheory.Measure.Real

open MeasureTheory
noncomputable section
namespace ExplicitBounds
open ArithmeticProofFramework ArithmeticProofFramework.Ultralimits

def SubmoduleExpCondition_10 : Prop := ∀ {σ : Type} [Fintype σ] (Z : σ → submoduleInProof_63) (z : σ → ℝ)
  (π : ℝ), LocMeasureCondition_4 Z z π → ∀ Q : σ → ℕ, (∀ α, 1 ≤ Q α) →
  MeasureMeasureCondition Z Q (π + ∑ α, if Q α = 1 then 0 else 2 * (Q α : ℝ) / Real.exp (z α))

def NeZeroSubmoduleCondition_18 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → submoduleInProof_63) (π : ℝ), (∀ α, Loc (Z α)) → MeasureMeasureCondition Z (fun _ => q) π →
  ∃ E, ZModCondition_2 q Z E π

def NeZeroSubmoduleCondition_15 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → submoduleInProof_63) (I K : Finset MixedAlphabetIndex) (π : ℝ), (∀ α, DependsOn (Z α) (I : Set MixedAlphabetIndex)) →
  MeasureMeasureCondition Z (fun _ => q) π →
  ∃ (E : σ → MixedSampleSpace → ZMod q) (I' : Finset MixedAlphabetIndex), Disjoint K I' ∧
    (∀ α, DependsOn (E α) ((I : Set MixedAlphabetIndex) ∪ I')) ∧ ZModCondition_2 q Z E π

def NeZeroSubmoduleCondition_21 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z Z' : σ → submoduleInProof_63) (E : σ → MixedSampleSpace → ZMod q) (p π : ℝ), ZModCondition_2 q Z E p → ExplicitBoundsCondition Z Z' π →
  ZModCondition_2 q Z' E (p + π)

def NeZeroSubmoduleCondition_14 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → submoduleInProof_63) (E : σ → MixedSampleSpace → ZMod q) (p : ℝ), ZModCondition_2 q Z E p → (∀ α, Loc (Z α)) →
  ∀ g : subgroupEquiv, ZModCondition_2 q (submoduleInProof_91 g Z) (fun α => moveVar g (E α)) p

def NeZeroSubmoduleCondition_16 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ]
  [DecidableEq τ] (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_63) (E : σ → MixedSampleSpace → ZMod q) (p : ℝ)
  (Y : τ → submoduleInProof_63) (Φ : (σ → ZMod q) →+ (τ → ZMod q)),
  ZModCondition_2 q Z E p → Function.Surjective Φ →
  (∀ ω, Φ (fun α => (Z α ω : ZMod q)) = fun β => (Y β ω : ZMod q)) →
  ZModCondition_2 q Y (fun β ω => Φ (fun α => E α ω) β) p

def NeZeroSubmoduleCondition_22 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → submoduleInProof_63) (E : σ → MixedSampleSpace → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ),
  ZModCondition_2 q Z E p → α ≠ γ → IsUnit (β : ZMod q) →
  ZModCondition_2 q (submoduleInProof_131 Z α γ β χ)
    (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) p

def NeZeroSubmoduleCondition_19 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → submoduleInProof_63) (E' : σ → MixedSampleSpace → ZMod q) (p : ℝ) (α γ : σ) (β χ : ℤ), α ≠ γ →
  IsUnit (β : ZMod q) → ZModCondition_2 q (submoduleInProof_131 Z α γ β χ) E' p →
  ∃ E, ZModCondition_2 q Z E p ∧
    E' = Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω

def NeZeroSubmoduleCondition_17 : Prop := ∀ {σ τ : Type} [Fintype σ] [DecidableEq σ] [Fintype τ] [DecidableEq τ]
  (q : ℕ) [NeZero q] (Z : σ → submoduleInProof_63) (E : σ → MixedSampleSpace → ZMod q) (p : ℝ), ZModCondition_2 q Z E p →
  ∀ e : τ ↪ σ, ZModCondition_2 q (Z ∘ e) (E ∘ e) p

def NeZeroSubmoduleCondition_20 : Prop := ∀ {σ : Type} [Fintype σ] [DecidableEq σ] (q : ℕ) [NeZero q]
  (Z : σ → submoduleInProof_63) (E E' : σ → MixedSampleSpace → ZMod q) (p p' : ℝ), ZModCondition_2 q Z E p → ZModCondition_2 q Z E' p' →
  p + p' ≤ 1 / 2 → ∀ α,
  ResidueGeometry.H (fun ω => E α ω - E' α ω) ≤ Real.binEntropy (p + p') + (p + p') * Real.log q

theorem measureBoundMeasure : SubmoduleExpCondition_10 := by
  intro σ _ Z z π ⟨hl, ht⟩ Q hQ
  refine (IndexOfDiscreteTheory.measureBound_2 hl (fun α => (Q α : ℤ)) (fun α => by exact_mod_cast hQ α)
    (Measure.pi fun α => measureInProof_4 (z α))).trans (add_le_add ht ?_)
  refine (measureBound z Q hQ).trans (Finset.sum_le_sum fun α _ => ?_)
  split_ifs with h1
  · simp only [h1, Nat.cast_one, measureIdentity_14, valueEqZero_39, le_refl]
  · exact measureLeExp (z α) (hQ α)

theorem explicitBounds_74 : NeZeroSubmoduleCondition_18 := by
  intro σ _ _ q _ Z π hl hR
  obtain ⟨E, hU, hp⟩ := IndexOfDiscreteTheory.zModLeMeasure (q := q) hl
  exact ⟨E, hU, hp.trans hR⟩

theorem finsuppIdentityZMod : NeZeroSubmoduleCondition_15 := by
  intro σ _ _ q _ Z I K π hZImpl hR
  obtain ⟨E₀, J, hd, distInProof_12, hJImpl⟩ := ResidueGeometry.finsuppIdentity (σ → ZMod q) (I ∪ K)
  have hDependsOnIdentity_3 : DependsOn E₀ ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    (ResidueGeometry.ExportDependsOnTheory.dependsOnInProof_2 hJImpl).mono (by simp)
  have hZc : DependsOn (fun ω α => (Z α ω : ZMod q)) ((I ∪ J : Finset MixedAlphabetIndex) : Set MixedAlphabetIndex) :=
    fun ω ω' e => funext fun α =>
      congrArg (fun z : ℤ => (z : ZMod q)) (hZImpl α fun i hi => e i (by simp [hi]))
  have mulMemToSubmodule : Loc fun ω α => Z α ω % (q : ℤ) :=
    (ResidueGeometry.Loc.productSubmodules fun α => ⟨I, hZImpl α⟩).comp fun x α => x α % (q : ℤ)
  have lv : Loc fun ω α => ((E₀ ω α).val : ℤ) := distInProof_12.1.comp fun x α => ((x α).val : ℤ)
  obtain ⟨g, hg, hgp⟩ := ResidueGeometry.renamingBound hDependsOnIdentity_3 hZc
    (ε := fderivEqAdd (productUniformMeasure.map fun ω α => Z α ω % (q : ℤ)) (Measure.pi fun _ => measureInProof_6 q)) fun A => by
      rw [← IndexOfDiscreteTheory.measureIdentity_16 distInProof_12, absSubCommMeasureEq]
      have h := (abs_sub_le_iff.1 (realBound (productUniformMeasure.map fun ω α => ((E₀ ω α).val : ℤ))
        (productUniformMeasure.map fun ω α => Z α ω % (q : ℤ)) {c | (fun α => (c α : ZMod q)) ∈ A})).1
      rw [map_measureReal_apply (measurableInProof lv) MeasurableSet.of_discrete,
        map_measureReal_apply (measurableInProof mulMemToSubmodule) MeasurableSet.of_discrete] at h
      simpa [eventProbability] using h
  have hvImpl := ResidueGeometry.ExportDependsOnTheory.dependsOnInProof_5 hg hDependsOnIdentity_3
  refine ⟨fun α ω => moveVar g E₀ ω α, J,
    Finset.disjoint_left.2 fun a ha haJ =>
      Finset.disjoint_left.1 hd (Finset.mem_union_right _ ha) haJ,
    fun α ω ω' e => congrFun (hvImpl fun i hi => e i (by simpa using hi)) α,
    distInProof_12.locInProof g, (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe fun ω hω => Function.ne_iff.2 hω).trans (hgp.trans hR)⟩

private theorem addBound_33 (A B : MixedSampleSpace → Prop) : eventProbability (fun ω => A ω ∨ B ω) ≤ eventProbability A + eventProbability B :=
  (measureReal_mono fun _ h => h).trans (measureReal_union_le {ω | A ω} {ω | B ω})

theorem addBoundAddLeAdd : NeZeroSubmoduleCondition_21 := by
  intro σ _ _ q _ Z Z' E p π h hZImpl
  refine ⟨h.1, (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe fun ω ⟨α, hα⟩ => ?_).trans
    ((addBound_33 _ _).trans (add_le_add h.2 hZImpl))⟩
  by_cases hz : Z α ω = Z' α ω
  · exact Or.inl ⟨α, hz ▸ hα⟩
  · exact Or.inr ⟨α, hz⟩

theorem locZMod : NeZeroSubmoduleCondition_14 := by
  intro σ _ _ q _ Z E p h hl g
  have hA : Loc fun ω => ∃ α, E α ω ≠ (Z α ω : ZMod q) :=
    (h.1.1.evalEqZero (ResidueGeometry.Loc.productSubmodules hl)).comp
      fun x : (σ → ZMod q) × (σ → ℤ) => ∃ α, x.1 α ≠ (x.2 α : ZMod q)
  exact ⟨h.1.locInProof g, (ResidueGeometry.locIdentity_2 g hA).le.trans h.2⟩

theorem pushNotInProof_5 : NeZeroSubmoduleCondition_16 := by
  intro σ τ _ _ _ _ q _ Z E p Y Φ h hs hZImpl
  refine ⟨h.1.comp (ResidueGeometry.cardEqFintypeCardCardSubtype Φ hs),
    (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe fun ω ⟨β, hβ⟩ => ?_).trans h.2⟩
  by_contra hcon
  push Not at hcon
  exact hβ (congrFun ((congrArg Φ (funext hcon)).trans (hZImpl ω)) β)

theorem polynomialZMod : NeZeroSubmoduleCondition_22 := by
  intro σ _ _ q _ Z E p α γ β χ h hNeInProof hu
  have hZImpl : ∀ ω, IndexOfDiscreteTheory.polynomialInProof_8 α γ (β : ZMod q) (χ : ZMod q)
      (fun δ => (Z δ ω : ZMod q)) = fun δ => (submoduleInProof_131 Z α γ β χ δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ; simp [IndexOfDiscreteTheory.polynomialInProof_8, submoduleInProof_131]
    · simp [IndexOfDiscreteTheory.polynomialInProof_8, submoduleInProof_131, hδ]
  have hE : (Function.update E α fun ω => (β : ZMod q) * E α ω + (χ : ZMod q) * E γ ω) =
      fun δ ω => IndexOfDiscreteTheory.polynomialInProof_8 α γ (β : ZMod q) (χ : ZMod q) (fun δ' => E δ' ω) δ := by
    funext δ ω
    by_cases hδ : δ = α
    · subst hδ; simp [IndexOfDiscreteTheory.polynomialInProof_8]
    · simp [IndexOfDiscreteTheory.polynomialInProof_8, hδ]
  rw [hE]
  exact pushNotInProof_5 q Z E p _ _ h (IndexOfDiscreteTheory.surjectivePolynomial hNeInProof hu _) hZImpl

theorem hbExistsRightInv : NeZeroSubmoduleCondition_19 := by
  intro σ _ _ q _ Z E' p α γ β χ hNeInProof hu h
  obtain ⟨b', hb'⟩ := hu.exists_right_inv
  have hIsUnitEqIsUnitIffExistsInv : IsUnit b' := IsUnit.of_mul_eq_one_right _ hb'
  have hZImpl : ∀ ω, IndexOfDiscreteTheory.polynomialInProof_8 α γ b' (-(b' * (χ : ZMod q)))
      (fun δ => (submoduleInProof_131 Z α γ β χ δ ω : ZMod q)) = fun δ => (Z δ ω : ZMod q) := fun ω => by
    funext δ
    by_cases hδ : δ = α
    · subst hδ
      simp [IndexOfDiscreteTheory.polynomialInProof_8, submoduleInProof_131, Function.update_apply, hNeInProof.symm]
      linear_combination (Z δ ω : ZMod q) * hb'
    · simp [IndexOfDiscreteTheory.polynomialInProof_8, submoduleInProof_131, hδ]
  refine ⟨fun δ ω => IndexOfDiscreteTheory.polynomialInProof_8 α γ b' (-(b' * (χ : ZMod q))) (fun δ' => E' δ' ω) δ,
    pushNotInProof_5 q _ E' p Z _ h (IndexOfDiscreteTheory.surjectivePolynomial hNeInProof hIsUnitEqIsUnitIffExistsInv _) hZImpl, ?_⟩
  funext δ ω
  by_cases hδ : δ = α
  · subst hδ
    simp [IndexOfDiscreteTheory.polynomialInProof_8, Function.update_apply, hNeInProof.symm]
    linear_combination ((χ : ZMod q) * E' γ ω - E' δ ω) * hb'
  · simp [IndexOfDiscreteTheory.polynomialInProof_8, hδ]

theorem zModAddMonoidHom_2 : NeZeroSubmoduleCondition_17 := by
  intro σ τ _ _ _ _ q _ Z E p h e
  let Φ : (σ → ZMod q) →+ (τ → ZMod q) := AddMonoidHom.mk' (fun x => x ∘ e) fun _ _ => rfl
  have hs : Function.Surjective Φ := fun y =>
    ⟨Function.extend e y 0, funext fun t => e.injective.extend_apply y 0 t⟩
  exact pushNotInProof_5 q Z E p (Z ∘ e) Φ h hs fun ω => rfl

theorem hELoc_2 : NeZeroSubmoduleCondition_20 := by
  intro σ _ _ q _ Z E E' p p' hE hEImpl hpp α
  have hloc : Loc fun ω => E α ω - E' α ω :=
    ((hE.1.1.comp fun v => v α).evalEqZero (hEImpl.1.1.comp fun v => v α)).comp fun x => x.1 - x.2
  have binEntropyBound := ResidueGeometry.binEntropyBound_2 hloc 0
  rw [ZMod.card] at binEntropyBound
  set r := eventProbability fun ω => E α ω - E' α ω ≠ 0
  have hr0 : 0 ≤ r := measureReal_nonneg
  have hr : r ≤ p + p' := by
    refine (IndexOfDiscreteTheory.measureRealMonoSubmoduleLe fun ω hω => ?_).trans
      ((addBound_33 _ _).trans (add_le_add hE.2 hEImpl.2))
    by_contra hn
    push Not at hn
    exact hω (by rw [hn.1 α, hn.2 α, sub_self])
  have submoduleDep_17 : Real.binEntropy r ≤ Real.binEntropy (p + p') :=
    Real.binEntropy_strictMonoOn.monotoneOn ⟨hr0, by norm_num; linarith⟩
      ⟨hr0.trans hr, by norm_num; linarith⟩ hr
  have differentiableOnEqExp : 0 ≤ Real.log q := Real.log_nonneg (by exact_mod_cast NeZero.one_le)
  nlinarith [mul_le_mul_of_nonneg_right hr differentiableOnEqExp]

end ExplicitBounds
