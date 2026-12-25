module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.SpectralRepresentation
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.ZeroNeOneCompat
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.SubgroupEquivEqApp
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SpectralRepresentations.PullCompl

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry
open RadialMetricAction IsCompleteCAT0

variable {K : Type} [Field K] {p : ℕ} [Fact p.Prime] [Infinite K] [CharP K p] [PerfectRing K p] [Algebra (ZMod p) K]
variable {M N : FiniteMassSubmoduleSystem.{0} K} {a : Action (eventuallyFixingGL p) M} {b : Action (eventuallyFixingGL p) N}
open PointHyperplaneModel
structure DenseDenseBaseToNNRealCoeData (X : PointHyperplaneModel a) where
  Λ : Set ℝ≥0
  dense : Dense Λ
  P : ℝ≥0 → PointHyperplaneModel a
  hMem_6 : ∀ l ∈ Λ, ExpSymCondition (l • X) (P l)
  base : ∀ l ∈ Λ, Compatible X (P l)
  compat : ∀ l ∈ Λ, ∀ l' ∈ Λ, Compatible (P l) (P l')
  mono : ∀ l ∈ Λ, ∀ l' ∈ Λ, 0 < l → l < l' → l' < p * l → Le (P l) (P l') ∧ Le (P l') ((p : ℝ≥0) • P l)
private theorem DenseDenseBaseToNNRealCoeData.subgroupEquivEqApp [IsAlgClosed K] (hM : M.mass = 1) {X : PointHyperplaneModel a} (P : DenseDenseBaseToNNRealCoeData X) {l₀ : ℝ≥0}
    (h₀ : l₀ ∈ P.Λ) (hpos : 0 < l₀) :
    Nonempty (CompatPerfectRingTheory.MeasureSubgroupEquivCondition X (P.P l₀) l₀ {t | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}) := by
  classical
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have hlt : (l₀ : ℝ) < p * l₀ := by exact_mod_cast lt_mul_of_one_lt_left hpos hp
  let Q : ℝ → PointHyperplaneModel a := fun t =>
    if t ≤ l₀ then P.P l₀ else if p * (l₀ : ℝ) ≤ t then (p : ℝ≥0) • P.P l₀ else P.P t.toNNReal
  have hcaseImpl : ∀ t ∈ {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ}, (t ≤ l₀ ∧ Q t = P.P l₀) ∨
      (p * (l₀ : ℝ) ≤ t ∧ Q t = (p : ℝ≥0) • P.P l₀) ∨
      ∃ l ∈ P.Λ, t = l ∧ l₀ < l ∧ l < p * l₀ ∧ Q t = P.P l := fun t ht => by
    by_cases h₁ : t ≤ l₀
    · exact .inl ⟨h₁, ite_eq_left h₁⟩
    by_cases h₂ : p * (l₀ : ℝ) ≤ t
    · exact .inr (.inl ⟨h₂, (ite_eq_right h₁).trans (ite_eq_left h₂)⟩)
    obtain ⟨l, rfl⟩ : ∃ l : ℝ≥0, t = l := ⟨⟨t, l₀.2.trans (not_le.1 h₁).le⟩, rfl⟩
    refine .inr (.inr ⟨l, by simpa [h₁, h₂] using ht, rfl, by exact_mod_cast not_le.1 h₁,
      by exact_mod_cast not_le.1 h₂, ?_⟩)
    simp only [Q, h₁, h₂, ite_false, Real.toNNReal_coe]
  have countableAlgebraicNumbers : ∀ {W}, (∀ l ∈ P.Λ, Compatible (P.P l) W) → ∀ t ∈ _, Compatible (Q t) W := fun h t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, -, -, e⟩ := hcaseImpl t ht <;> rw [e]
    exacts [h _ h₀, CompatPerfectRingTheory.xIdentitySmul (h _ h₀) _, h l hl]
  have hpP : Le (P.P l₀) ((p : ℝ≥0) • P.P l₀) := by simpa only [PointHyperplaneModel.xIdentity_5] using actSmul (P.P l₀) hp.le
  have ge : ∀ t ∈ _, Le (P.P l₀) (Q t) := fun t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, h₁, h₂, e⟩ := hcaseImpl t ht <;> rw [e]
    exacts [Le.reflImpl _, hpP, (P.mono _ h₀ l hl hpos h₁ h₂).1]
  have le : ∀ t ∈ _, Le (Q t) ((p : ℝ≥0) • P.P l₀) := fun t ht => by
    obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, h₁, h₂, e⟩ := hcaseImpl t ht <;> rw [e]
    exacts [hpP, Le.reflImpl _, (P.mono _ h₀ l hl hpos h₁ h₂).2]
  have hle := fun l hl => (P.hMem_6 l hl).le hM
  have mvPolynomialBound_4 := P.base _ h₀
  refine CompatPerfectRingTheory.subgroupEquivEqApp hM Q (P.hMem_6 _ h₀).placeInProof mvPolynomialBound_4.symm (countableAlgebraicNumbers fun l hl => (P.base l hl).symm)
    (fun s hs t ht => countableAlgebraicNumbers (fun l hl => (countableAlgebraicNumbers (fun l' hl' => P.compat l' hl' l hl) t ht).symm) s hs)
    (fun t ht => ?_) ge le (fun s hs t ht h => ?_) (fun t _ h => ite_eq_left h.le)
    (fun t _ h => (ite_eq_right (hlt.trans_le h).not_ge).trans (ite_eq_left h)) (fun t ht => ?_) fun t ht h => ?_
  · obtain ⟨-, e⟩ | ⟨-, e⟩ | ⟨l, hl, -, -, -, e⟩ := hcaseImpl t ht <;> rw [e]
    exacts [(P.hMem_6 _ h₀).placeInProof, by simpa using (P.hMem_6 _ h₀).placeInProof.powGe_2 hM 1, (P.hMem_6 l hl).placeInProof]
  · obtain ⟨-, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := hcaseImpl s hs
    · exact e ▸ ge t ht
    · rw [e, show Q t = _ from (ite_eq_right (hlt.trans_le (h₁.trans h)).not_ge).trans (ite_eq_left (h₁.trans h))]
      exact Le.reflImpl _
    obtain ⟨h₃, -⟩ | ⟨-, e'⟩ | ⟨l', hl', rfl, h₃, h₄, e'⟩ := hcaseImpl t ht
    · exact absurd (h.trans h₃) (by exact_mod_cast h₁.not_ge)
    · exact e' ▸ le _ hs
    rw [e, e']
    rcases (NNReal.coe_le_coe.1 h).eq_or_lt with rfl | h
    · exact Le.reflImpl _
    · exact (P.mono l hl l' hl' (hpos.trans h₁) h (h₄.trans (mul_lt_mul_of_pos_left h₁ (zero_lt_one.trans hp)))).1
  · obtain ⟨h₁, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := hcaseImpl t ht <;> rw [e]
    · exact (actSmul X (Real.toNNReal_le_iff_le_coe.2 ((min_le_left _ _).trans h₁))).trans (hle _ h₀).1
        (CompatPerfectRingTheory.xIdentitySmul mvPolynomialBound_4 _)
    · have := (hle _ h₀).1.smul p
      rwa [PointHyperplaneModel.mulIdentity_29, ← Real.toNNReal_coe (r := p * l₀), NNReal.coe_mul, NNReal.coe_natCast,
        ← min_eq_right h₁] at this
    · rw [min_eq_left (by exact_mod_cast h₂.le), Real.toNNReal_coe]
      exact (hle l hl).1
  · have key : ∀ l ∈ P.Λ, Le (P.P l) ((p * (l : ℝ)).toNNReal • X) := fun l hl => by
      have := (hle l hl).2
      rwa [PointHyperplaneModel.mulIdentity_29, ← Real.toNNReal_coe (r := p * l), NNReal.coe_mul, NNReal.coe_natCast] at this
    obtain ⟨h₁, e⟩ | ⟨h₁, e⟩ | ⟨l, hl, rfl, h₁, h₂, e⟩ := hcaseImpl t ht <;> rw [e]
    · exact le_antisymm h h₁ ▸ key _ h₀
    · have := (hle _ h₀).2.smul p
      rw [PointHyperplaneModel.mulIdentity_29, PointHyperplaneModel.mulIdentity_29] at this
      refine this.trans (actSmul X ?_) (mvPolynomialBound_4.symm.smul _ _)
      rw [Real.le_toNNReal_iff_coe_le (mul_nonneg p.cast_nonneg (l₀.2.trans h))]
      push_cast
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left h₁ p.cast_nonneg
    · exact key l hl

theorem DenseDenseBaseToNNRealCoeData.outPrime [IsAlgClosed K] (hM : M.mass = 1) {X : PointHyperplaneModel a} (P : DenseDenseBaseToNNRealCoeData X) :
    Nonempty (SpectralRepresentation X) := by
  have hp : (1 : ℝ≥0) < p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  obtain ⟨l₀, h₀, h₁, h₂⟩ := P.dense.exists_between hp
  obtain ⟨R⟩ := P.subgroupEquivEqApp hM h₀ (zero_lt_one.trans h₁)
  have hD : Dense {t : ℝ | t ≤ l₀ ∨ p * (l₀ : ℝ) ≤ t ∨ t.toNNReal ∈ P.Λ} := fun t => by
    rcases le_total t l₀ with h | h
    · exact subset_closure (.inl h)
    · obtain ⟨l, rfl⟩ : ∃ l : ℝ≥0, t = l := ⟨⟨t, l₀.2.trans h⟩, rfl⟩
      exact map_mem_closure NNReal.continuous_coe (P.dense l) fun x hx => .inr (.inr (by simpa using hx))
  obtain ⟨S⟩ := R.polynomialEqEval_8 hM hD (P.hMem_6 _ h₀).placeInProof
  exact S.outPrime (by exact_mod_cast h₁) (by exact_mod_cast h₂) hM

end ArithmeticProofFramework.ResidueGeometry
