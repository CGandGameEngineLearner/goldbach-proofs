import Mathlib
import Conjectures.Liuxiv.V1OrthogonalSingularSubspaceCount.Hyper
namespace OSCount
open Module Finset
variable {K V : Type} [Field K] [Fintype K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

set_option maxHeartbeats 400000 in
lemma countStep (P : Submodule K V → Prop) (d a : ℕ)
    (hd : ∀ U W, P W → U ≤ W → P U)
    (he : ∀ U, P U → finrank K U = d →
      Nat.card {W : Submodule K V // P W ∧ finrank K W = d+1 ∧ U ≤ W} = a) :
    Nat.card {W : Submodule K V // P W ∧ finrank K W = d+1} *
      (∑ i ∈ range (d+1), Fintype.card K ^ i) =
    Nat.card {U : Submodule K V // P U ∧ finrank K U = d} * a := by
  classical
  haveI : Finite V := Module.finite_of_finite K
  haveI : Finite (Submodule K V) :=
    Finite.of_injective (fun p : Submodule K V => (p : Set V)) SetLike.coe_injective
  let L := {U : Submodule K V // P U ∧ finrank K U = d}
  let H := {W : Submodule K V // P W ∧ finrank K W = d+1}
  let up (U : L) := {W : Submodule K V // P W ∧ finrank K W = d+1 ∧ U.val ≤ W}
  let down (W : H) := {U : Submodule K V // U ≤ W.val ∧ finrank K U = d}
  let e : (Σ W : H, down W) ≃ (Σ U : L, up U) := {
    toFun := fun t => ⟨⟨t.2.val, hd _ _ t.1.property.1 t.2.property.1, t.2.property.2⟩,
      ⟨t.1.val, t.1.property.1, t.1.property.2, t.2.property.1⟩⟩
    invFun := fun t => ⟨⟨t.2.val, t.2.property.1, t.2.property.2.1⟩,
      ⟨t.1.val, t.2.property.2.2, t.1.property.2⟩⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
  }
  letI : Fintype H := Fintype.ofFinite H
  letI : Fintype L := Fintype.ofFinite L
  have hh (W : H) : Nat.card (down W) = ∑ i ∈ range (d+1), Fintype.card K ^ i :=
    hyper W.val d W.property.2
  have hl (U : L) : Nat.card (up U) = a := he U.val U.property.1 U.property.2
  have hs := Nat.card_congr e
  rw [Nat.card_sigma, Nat.card_sigma] at hs
  simp only [hh,hl,sum_const,card_univ,smul_eq_mul] at hs
  rw [Fintype.card_eq_nat_card (α := H), Fintype.card_eq_nat_card (α := L)] at hs
  exact hs

set_option maxHeartbeats 400000 in
theorem count (P : Submodule K V → Prop) (n e : ℕ) (h0 : P ⊥)
    (hd : ∀ U W, P W → U ≤ W → P U)
    (he : ∀ (d : ℕ), d < n → ∀ U, P U → finrank K U = d →
      Nat.card {W : Submodule K V // P W ∧ finrank K W = d+1 ∧ U ≤ W} =
        (∑ i ∈ range (n-d), Fintype.card K ^ i) * (Fintype.card K ^ (n-d-1+e) + 1))
    (d : ℕ) (h : d ≤ n) :
    Nat.card {U : Submodule K V // P U ∧ finrank K U = d} *
      (∏ i ∈ range d, ∑ j ∈ range (i+1), Fintype.card K ^ j) =
      ∏ i ∈ range d, (∑ j ∈ range (n-i), Fintype.card K ^ j) * (Fintype.card K ^ (n-i-1+e) + 1) := by
  induction d with
  | zero =>
    let L := {U : Submodule K V // P U ∧ finrank K U = 0}
    haveI : Nonempty L := ⟨⟨⊥, h0, by simp⟩⟩
    haveI : Subsingleton L := ⟨fun U W => Subtype.ext
      ((Submodule.finrank_eq_zero.mp U.property.2).trans (Submodule.finrank_eq_zero.mp W.property.2).symm)⟩
    simpa only [range_zero, prod_empty, mul_one] using (Nat.card_unique (α := L))
  | succ d ih =>
    specialize ih (by omega)
    rw [prod_range_succ,prod_range_succ, mul_comm (∏ i ∈ range d, ∑ j ∈ range (i+1), Fintype.card K ^ j),
      ← mul_assoc, countStep P d _ hd (he d h), ← ih]
    ac_rfl
end OSCount
