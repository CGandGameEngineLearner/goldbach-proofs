module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.Reindex
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.TagInfLe

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure TagMatrixIccData (r : CardMonoCondition E E) : Prop where
  matrixInProof_95 : r.LocSubmoduleCondition_2
  tagMatrix : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix κ (Option ι) ℚ)
    (ξ finiteIndexInProof : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N b (fun o => o.elim ⟨(1 - θ) • ξ + θ • finiteIndexInProof, (1 - θ) * β + θ * β'⟩ a) m : ℝ) ≤
      (r.N b (fun o => o.elim ⟨ξ, β⟩ a) m : ℝ) ^ (1 - θ) * (r.N b (fun o => o.elim ⟨finiteIndexInProof, β'⟩ a) m : ℝ) ^ θ
  tagMatrix_2 : ∀ {ι κ} [Fintype ι] [Fintype κ] (b : κ → Tag E) (a : ι → Tag E) (m : Matrix (Option κ) ι ℚ)
    (ζ ζ' : E) (β β' θ : ℝ), θ ∈ Set.Icc (0 : ℝ) 1 →
    (r.N (fun o => o.elim ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * β + θ * β'⟩ b) a m : ℝ) ≤
      (r.N (fun o => o.elim ⟨ζ, β⟩ b) a m : ℝ) ^ (1 - θ) * (r.N (fun o => o.elim ⟨ζ', β'⟩ b) a m : ℝ) ^ θ
  pair : ∀ ξ ζ, r.ackMembership ⟨ζ, 0⟩ ⟨ξ, 0⟩ = Real.exp (‖ξ - ζ‖ ^ 2 / 2)

namespace TagMatrixIccData
variable {r : CardMonoCondition E E} (h : TagMatrixIccData r) (ρ : PreorderSubMonotoneTagData r) {ι κ : Type} [Fintype ι] [Fintype κ]
include h

theorem matrixGeneralLinearGroup : TagMatrixIccData r.matrixGeneralLinearGroup where
  matrixInProof_95 := h.matrixInProof_95.matrixGeneralLinearGroup
  tagMatrix b a m ξ finiteIndexInProof β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.existsCharZeroIsAlgClosed ∘ fun o => o.elim t a) = fun o : Option _ => o.elim t.existsCharZeroIsAlgClosed (Tag.existsCharZeroIsAlgClosed ∘ a) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.tagMatrix_2 (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose ξ finiteIndexInProof (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [PreorderMatrixColTagData.tagIdentity, e]
    exact this
  tagMatrix_2 b a m ξ finiteIndexInProof β β' θ hθ := by
    have e : ∀ t : Tag E, (Tag.existsCharZeroIsAlgClosed ∘ fun o => o.elim t b) = fun o : Option _ => o.elim t.existsCharZeroIsAlgClosed (Tag.existsCharZeroIsAlgClosed ∘ b) :=
      fun t => funext fun o => by cases o <;> rfl
    have := h.tagMatrix (Tag.existsCharZeroIsAlgClosed ∘ a) (Tag.existsCharZeroIsAlgClosed ∘ b) m.transpose ξ finiteIndexInProof (-β) (-β') θ hθ
    rw [(by ring : (1 - θ) * -β + θ * -β' = -((1 - θ) * β + θ * β'))] at this
    simp only [PreorderMatrixColTagData.tagIdentity, e]
    exact this
  pair ξ ζ := by
    rw [norm_sub_rev, ← h.pair, PreorderMatrixColTagData.ackMembership, PreorderMatrixColTagData.tagIdentity, Matrix.transpose_one]
    simp only [PreorderMatrixColTagData.ackMembership, Function.comp_def, Tag.existsCharZeroIsAlgClosed, neg_zero]

theorem ackMembershipEqExp (ξ ζ : E) (c d : ℝ) : r.ackMembership ⟨ζ, d⟩ ⟨ξ, c⟩ = Real.exp (c - d + ‖ξ - ζ‖ ^ 2 / 2) := by
  have hc := h.matrixInProof_95.col (fun _ : Unit => (⟨ζ, d⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 c
  have hr := h.matrixInProof_95.row (fun _ : Unit => (⟨ζ, 0⟩ : Tag E)) (fun _ : Unit => (⟨ξ, 0⟩ : Tag E)) 1 d
  simp only [Function.comp_def, Tag.up, zero_add] at hc hr
  rw [PreorderMatrixColTagData.ackMembership, hc, hr, sub_eq_add_neg, Real.exp_add, Real.exp_add, ← h.pair, mul_assoc]
  rfl

theorem addLeLow (ξ finiteIndexInProof : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    ρ.U ⟨(1 - θ) • ξ + θ • finiteIndexInProof, (1 - θ) * c + θ * c'⟩ ≤ ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨finiteIndexInProof, c'⟩ ⊔ ρ.low b := by
  let a : Fin 2 → Tag E := ![⟨ξ, c⟩, ⟨finiteIndexInProof, c'⟩]
  have hN : r.matrixInProof_112 b (fun o : Option (Fin 2) => o.elim _ a) ≤
      r.matrixInProof_112 b (fun o : Option (Fin 2) => o.elim (a 0) a) ^ (1 - θ) *
        r.matrixInProof_112 b (fun o : Option (Fin 2) => o.elim (a 1) a) ^ θ := h.tagMatrix b a (fun _ _ => 1) ξ finiteIndexInProof c c' θ hθ
  rw [IsModularLatticeSupLeSupRightTheory.matrixIdentity_325 ρ, IsModularLatticeSupLeSupRightTheory.matrixIdentity_325 ρ, ← Real.rpow_add' (IsModularLatticeSupLeSupRightTheory.matrixNonneg_24 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.relEqENNReal_7, ← ρ.relEqENNReal_7, IsModularLatticeSupLeSupRightTheory.elimIdentity_27] at hrel
  rw [← IsModularLatticeSupLeSupRightTheory.tagEq_2]
  exact (IsModularLatticeSupLeSupRightTheory.subInProof_129 ρ.M).aBound_3 hrel ((ρ.relEqENNReal_7 _ _).trans_ne ENNReal.ofReal_ne_top)

theorem addBound_219 (ζ ζ' : E) (d d' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (a : ι → Tag E) :
    ρ.K ⟨ζ, d⟩ ⊓ ρ.K ⟨ζ', d'⟩ ⊓ ρ.high a ≤ ρ.K ⟨(1 - θ) • ζ + θ • ζ', (1 - θ) * d + θ * d'⟩ := by
  let b : Fin 2 → Tag E := ![⟨ζ, d⟩, ⟨ζ', d'⟩]
  have hN : r.matrixInProof_112 (fun o : Option (Fin 2) => o.elim _ b) a ≤
      r.matrixInProof_112 (fun o : Option (Fin 2) => o.elim (b 0) b) a ^ (1 - θ) *
        r.matrixInProof_112 (fun o : Option (Fin 2) => o.elim (b 1) b) a ^ θ := h.tagMatrix_2 b a (fun _ _ => 1) ζ ζ' d d' θ hθ
  rw [IsModularLatticeSupLeSupRightTheory.matrixIdentity_356 ρ, IsModularLatticeSupLeSupRightTheory.matrixIdentity_356 ρ, ← Real.rpow_add' (IsModularLatticeSupLeSupRightTheory.matrixNonneg_24 r b a) (by simp), sub_add_cancel,
    Real.rpow_one] at hN
  have hrel := ENNReal.ofReal_le_ofReal hN
  rw [← ρ.relEqENNReal_7, ← ρ.relEqENNReal_7, IsModularLatticeSupLeSupRightTheory.lowIdentity_9] at hrel
  rw [← IsModularLatticeSupLeSupRightTheory.lowIdentity_12]
  exact (IsModularLatticeSupLeSupRightTheory.subInProof_129 ρ.M).evalIdentity_3.aBound_3 (A := OrderDual.toDual _) (B := OrderDual.toDual (ρ.low b))
    (C := OrderDual.toDual (ρ.high a)) hrel ((ρ.relEqENNReal_7 a b).trans_ne ENNReal.ofReal_ne_top)

private def subInProof_152 : IsModularLatticeSupLeSupRightTheory.NormedAddCommGroupInnerProductData_2 E (ρ.Sub Unit) where
  __ := IsModularLatticeSupLeSupRightTheory.subInProof_129 ρ.M
  U := ρ.U
  K := ρ.K
  monotoneInProof_7 := ρ.monotoneInProof_7
  monotoneInProof_10 := ρ.monotoneInProof_10
  pair ξ ζ c d := (ρ.relEqENNReal_3 _ _).trans (by rw [h.ackMembershipEqExp])
  addLeLow ξ finiteIndexInProof c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact h.addLeLow ρ ξ finiteIndexInProof c c' hθ b
  addBound_219 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    exact h.addBound_219 ρ ζ ζ' d d' hθ a
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := IsModularLatticeSupLeSupRightTheory.relEqOfReal h.matrixInProof_95 ρ c (fun _ : Unit => u) b
    simp only [PreorderSubMonotoneTagData.high, univ_unique, sup_singleton, Function.comp_apply] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c :=
    IsModularLatticeSupLeSupRightTheory.relIdentity_40 (IsModularLatticeSupLeSupRightTheory.pullEqMul_2 h.matrixInProof_95 c) ρ (ρ.pull (IsModularLatticeSupLeSupRightTheory.tagInProof_5 E c) (IsModularLatticeSupLeSupRightTheory.tagInProof_5 E c)) u₀ u₁ u k b i hi

private def subInProof_159 : IsModularLatticeSupLeSupRightTheory.NormedAddCommGroupInnerProductData_2 E (ρ.Sub Unit)ᵒᵈ where
  __ := (IsModularLatticeSupLeSupRightTheory.subInProof_129 ρ.M).evalIdentity_3
  U t := OrderDual.toDual (ρ.K t.existsCharZeroIsAlgClosed)
  K t := OrderDual.toDual (ρ.U t.existsCharZeroIsAlgClosed)
  monotoneInProof_7 _ _ h := ρ.monotoneInProof_10 ⟨h.1.symm, neg_le_neg h.2⟩
  monotoneInProof_10 _ _ h := ρ.monotoneInProof_7 ⟨h.1.symm, neg_le_neg h.2⟩
  pair ξ ζ c d := (ρ.relEqENNReal_3 _ _).trans (by rw [Tag.existsCharZeroIsAlgClosed, Tag.existsCharZeroIsAlgClosed, h.ackMembershipEqExp, norm_sub_rev]; congr 2; ring)
  addLeLow ξ finiteIndexInProof c c' θ hθ := by
    rintro _ ⟨κ, _, b, rfl⟩
    exact (h.addBound_219 ρ ξ finiteIndexInProof (-c) (-c') hθ (Tag.existsCharZeroIsAlgClosed ∘ b)).trans (ρ.monotoneInProof_10 ⟨rfl, by simp only [Tag.existsCharZeroIsAlgClosed]; linarith⟩)
  addBound_219 ζ ζ' d d' θ hθ := by
    rintro _ ⟨ι, _, a, rfl⟩
    have := h.addLeLow ρ ζ ζ' (-d) (-d') hθ (Tag.existsCharZeroIsAlgClosed ∘ a)
    rw [(by ring : (1 - θ) * -d + θ * -d' = -((1 - θ) * d + θ * d'))] at this
    exact this
  scale u c := by
    rintro _ ⟨κ, _, b, rfl⟩
    have := IsModularLatticeSupLeSupRightTheory.relEqOfReal_2 h.matrixInProof_95 ρ (-c) (Tag.existsCharZeroIsAlgClosed ∘ b) (fun _ : Unit => u.existsCharZeroIsAlgClosed)
    simp only [PreorderSubMonotoneTagData.low, univ_unique, inf_singleton, Function.comp_apply, neg_neg, ← IsModularLatticeSupLeSupRightTheory.tagNegAddEq] at this
    exact this
  shift u₀ u₁ u k _ _ b i hi c := by
    have := IsModularLatticeSupLeSupRightTheory.relIdentity_44 (IsModularLatticeSupLeSupRightTheory.pullEqMul_2 h.matrixInProof_95 (-c)) ρ (ρ.pull (IsModularLatticeSupLeSupRightTheory.tagInProof_5 E (-c)) (IsModularLatticeSupLeSupRightTheory.tagInProof_5 E (-c)))
      u₀.existsCharZeroIsAlgClosed u₁.existsCharZeroIsAlgClosed u.existsCharZeroIsAlgClosed k.existsCharZeroIsAlgClosed (Tag.existsCharZeroIsAlgClosed ∘ b) i ⟨hi.1.symm, neg_le_neg hi.2⟩
    simp only [Function.comp_def, IsModularLatticeSupLeSupRightTheory.tagNegAddEq]
    exact this

theorem tendstoGtRel_7 (ξ finiteIndexInProof : E) (c c' : ℝ) {θ : ℝ} (hθ : θ ∈ Set.Icc (0 : ℝ) 1) (b : κ → Tag E) :
    Tendsto (fun R : ℝ => ρ.M.rel ((ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓ (ρ.U ⟨finiteIndexInProof, c'⟩ ⊔ ρ.K ⟨0, -R⟩) ⊓
        (ρ.U ⟨ξ, c⟩ ⊔ ρ.U ⟨finiteIndexInProof, c'⟩))
      (ρ.U ⟨(1 - θ) • ξ + θ • finiteIndexInProof, (1 - θ) * c + θ * c'⟩ ⊔ ρ.low b)) atTop (𝓝 0) :=
  (h.subInProof_152 ρ).tendstoGtRel_3 ξ finiteIndexInProof c c' hθ ⟨_, _, b, rfl⟩

theorem lowBound_6 (ξ e : E) (c β : ℝ) (b : κ → Tag E) :
    ρ.U ⟨ξ, c⟩ ≤ (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ + e, c - β⟩ ⊔ ρ.low b) ⊔
      (ρ.U ⟨ξ, c⟩ ⊔ ρ.low b) ⊓ (ρ.U ⟨ξ - e, c + β⟩ ⊔ ρ.low b) :=
  (h.subInProof_152 ρ).split ξ e c β ⟨_, _, b, rfl⟩

theorem addBound_230 (ζ e : E) (d β : ℝ) (a : ι → Tag E) :
    (ρ.high a ⊓ ρ.K ⟨ζ + e, d - β⟩ ⊔ ρ.K ⟨ζ, d⟩) ⊓ (ρ.high a ⊓ ρ.K ⟨ζ - e, d + β⟩ ⊔ ρ.K ⟨ζ, d⟩) ≤ ρ.K ⟨ζ, d⟩ := by
  have hS : IsModularLatticeSupLeSupRightTheory.NumberFieldLogHeightCondition_3 (h.subInProof_159 ρ).K (OrderDual.toDual (ρ.high a)) :=
    ⟨_, _, Tag.existsCharZeroIsAlgClosed ∘ a, congrArg (fun a => OrderDual.toDual (ρ.high a)) (funext fun i => Tag.ext rfl (neg_neg _).symm)⟩
  have key : (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ + e, -(-d - -β)⟩ ⊓ ρ.high a) ⊓
      (ρ.K ⟨ζ, - -d⟩ ⊓ ρ.high a ⊔ ρ.K ⟨ζ - e, -(-d + -β)⟩ ⊓ ρ.high a) ≤ ρ.K ⟨ζ, - -d⟩ :=
    (h.subInProof_159 ρ).split ζ e (-d) (-β) hS
  rw [neg_neg, (by ring : -(-d - -β) = d - β), (by ring : -(-d + -β) = d + β)] at key
  rw [sup_comm (_ ⊓ ρ.K ⟨ζ + e, d - β⟩), sup_inf_assoc_of_le _ le_sup_right]
  refine sup_le le_rfl (le_trans (le_inf ?_ ?_) key)
  · exact inf_le_left.trans (le_sup_of_le_right (inf_comm _ _).le)
  · rw [sup_comm (ρ.K ⟨ζ, d⟩ ⊓ _), inf_comm (ρ.K ⟨ζ - e, d + β⟩), ← sup_inf_assoc_of_le _ inf_le_left]
    exact le_inf inf_le_right (inf_le_left.trans inf_le_left)

end TagMatrixIccData
end ArithmeticProofFramework.FlatRealization
