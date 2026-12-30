import Conjectures.Cuts.Refute6855f8a482f6571ad076abe0.Coordinates

/-
SPDX-License-Identifier: Apache-2.0
-/

/-! The stages have the initial order type of the continuum. We use
König's inequality to bound the stages used in any countable array. -/

noncomputable section
namespace CylinderSpace

open Set Cardinal

abbrev Stage := Cardinal.continuum.{0}.ord.ToType
abbrev X := Gate ⊕ Stage

def Before (j : Stage) : Set X := {x | ∀ i, x = Sum.inr i → i < j}

theorem left_before (j : Stage) (g : Gate) : Sum.inl g ∈ Before j :=
  fun i h => by cases h

@[simp] theorem right_before {j i : Stage} : Sum.inr i ∈ Before j ↔ i < j := by
  simp [Before]

theorem before_mono {i j : Stage} (h : i < j) : Before i ⊆ Before j :=
  fun _ hx k eq => (hx k eq).trans h

@[simp] theorem stage_card : #Stage = 𝔠 := by
  rw [Stage, mk_toType, card_ord]

theorem stage_lt (j : Stage) : #(Iio j) < 𝔠 := by
  have h : (#Stage).ord = Ordinal.type ((· < ·) : Stage → Stage → Prop) := by
    rw [stage_card]
    exact (Ordinal.type_toType _).symm
  exact (mk_Iio_lt j h).trans_eq stage_card

theorem stage_le_lt (j : Stage) : #(Iic j) < 𝔠 := by
  have h : (#Stage).ord = Ordinal.type ((· < ·) : Stage → Stage → Prop) := by
    rw [stage_card]
    exact (Ordinal.type_toType _).symm
  exact (mk_Iic_lt j h (by rw [stage_card]; exact aleph0_le_continuum)).trans_eq stage_card

theorem bound_stages {S : Set Stage} (hs : S.Countable) : ∃ j, ∀ i ∈ S, i < j := by
  apply not_isCofinal_iff.mp
  have h : ℵ₀ < Order.cof Stage := by
    exact (lt_cof_ord_power le_rfl (by exact one_lt_two : (1 : Cardinal.{0}) < 2)).trans_eq
      (Ordinal.cof_toType _).symm
  intro co
  exact h.not_ge ((Order.cof_le co).trans (le_aleph0_iff_set_countable.mpr hs))

theorem countable_arrows {α β : Type} [Countable α] (h : #β ≤ 𝔠) :
    #(α → β) ≤ 𝔠 := by
  rw [mk_arrow,lift_id,lift_id]
  exact (power_le_power_right h).trans
    ((power_le_power_left continuum_ne_zero (mk_le_aleph0 (α:=α))).trans_eq
      continuum_power_aleph0)

theorem card_gate : #Gate ≤ 𝔠 :=
  (mk_subtype_le _).trans (countable_arrows (countable_arrows
    (show #ℕ ≤ 𝔠 by rw [mk_nat]; exact aleph0_le_continuum)))

theorem card_X : #X ≤ 𝔠 := by
  rw [X,mk_sum,lift_id,lift_id]
  exact (add_le_add card_gate stage_card.le).trans_eq continuum_add_self

abbrev Req := ℕ × (ℕ → ℕ → X)

theorem card_req : #Req ≤ 𝔠 := by
  rw [Req,mk_prod,lift_id,lift_id,mk_nat]
  exact (mul_le_mul' aleph0_le_continuum (countable_arrows (countable_arrows card_X))).trans_eq
    continuum_mul_self

end CylinderSpace
