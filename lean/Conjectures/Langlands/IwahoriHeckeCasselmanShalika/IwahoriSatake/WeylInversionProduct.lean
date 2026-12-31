
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.SymmDiff
import Mathlib.Data.Fintype.Prod
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Tauto

/-! Inversions of uv, with weights in a commutative monoid. -/


noncomputable section

namespace LFInfra.IwahoriSatake.Weyl

open Finset Equiv
open scoped symmDiff
variable {n : ℕ}

abbrev Root (n : ℕ) := {p : Fin n × Fin n // p.1 < p.2}

/-- Apply w to an unordered pair, recording the positive representative. -/
def transport (w : Perm (Fin n)) (p : Root n) : Root n :=
  if h : w p.val.1 < w p.val.2 then ⟨(w p.val.1, w p.val.2), h⟩
  else ⟨(w p.val.2, w p.val.1), lt_of_le_of_ne (le_of_not_gt h)
    (w.injective.ne (ne_of_gt p.property))⟩

theorem transport_inv (w : Perm (Fin n)) (p : Root n) :
    transport w⁻¹ (transport w p) = p := by
  rcases p with ⟨⟨i, j⟩, hij⟩
  change i < j at hij
  apply Subtype.ext
  unfold transport
  split <;> simp [hij, not_lt.mpr hij.le]

def act (w : Perm (Fin n)) : Perm (Root n) where
  toFun := transport w
  invFun := transport w⁻¹
  left_inv := transport_inv w
  right_inv := fun p => by simpa only [inv_inv] using transport_inv w⁻¹ p

def inversions (w : Perm (Fin n)) : Finset (Root n) :=
  univ.filter fun p => w p.val.2 < w p.val.1

def shifted (u v : Perm (Fin n)) : Finset (Root n) :=
  (inversions u).map (act v).symm.toEmbedding

def twice (u v : Perm (Fin n)) := inversions v ∩ shifted u v

def length (w : Perm (Fin n)) := (inversions w).card

theorem mem_inv (w : Perm (Fin n)) (p : Root n) :
    p ∈ inversions w ↔ w p.val.2 < w p.val.1 := by simp [inversions]

theorem mem_shifted (u v : Perm (Fin n)) (p : Root n) :
    p ∈ shifted u v ↔ transport v p ∈ inversions u := by
  rw [shifted, mem_map]
  change (∃ a ∈ inversions u, (act v).symm a = p) ↔ act v p ∈ inversions u
  simp [Equiv.symm_apply_eq]

theorem inversion_mul (u v : Perm (Fin n)) :
    inversions (u * v) = inversions v ∆ shifted u v := by
  ext p
  rw [mem_symmDiff, mem_shifted, mem_inv, mem_inv, mem_inv]
  have hv := v.injective.ne (ne_of_lt p.property)
  have hu := u.injective.ne hv
  simp only [Perm.mul_apply, transport]
  split <;> dsimp <;> omega

theorem split_union {α : Type*} [DecidableEq α] (s t : Finset α) :
    (s ∆ t) ∪ (s ∩ t) = s ∪ t := by
  ext a
  simp only [mem_union, mem_inter, mem_symmDiff]
  tauto

theorem split_disjoint {α : Type*} [DecidableEq α] (s t : Finset α) :
    Disjoint (s ∆ t) (s ∩ t) := by
  rw [disjoint_left]
  intro a ha hb
  rw [mem_symmDiff] at ha
  rw [mem_inter] at hb
  tauto

theorem length_mul (u v : Perm (Fin n)) :
    length (u * v) + 2 * (twice u v).card = length u + length v := by
  have h := card_union_add_card_inter (inversions v) (shifted u v)
  rw [← split_union, card_union_of_disjoint (split_disjoint _ _)] at h
  have hs : (shifted u v).card = (inversions u).card := card_map _
  unfold length twice
  rw [inversion_mul]
  omega

variable {M : Type*} [CommMonoid M]

def c (b : Root n → M) (w : Perm (Fin n)) := ∏ p ∈ inversions w, b p

/-- Division-free, even at zero weights. Each double flip contributes two copies. -/
theorem weighted_mul (b : Root n → M) (u v : Perm (Fin n)) :
    c b v * c (b ∘ (act v).symm) u =
      c b (u * v) * (∏ p ∈ twice u v, b p) ^ 2 := by
  have h : c (b ∘ (act v).symm) u = ∏ p ∈ shifted u v, b p := by
    rw [shifted, prod_map]
    rfl
  rw [h, c, c, inversion_mul, ← prod_union_inter, ← split_union,
    prod_union (split_disjoint _ _), twice, pow_two, mul_assoc]

theorem reduced_mul (b : Root n → M) (u v : Perm (Fin n))
    (h : length (u * v) = length u + length v) :
    c b (u * v) = c b v * c (b ∘ (act v).symm) u := by
  have hlen := length_mul u v
  have hz : twice u v = ∅ := card_eq_zero.mp (by omega)
  rw [weighted_mul, hz, prod_empty, one_pow, mul_one]

end LFInfra.IwahoriSatake.Weyl
