
import Conjectures.Langlands.LafforgueExcursionDrinfeldWeightsChebotarev.GOSDrinfeld.Breaks

/-! # Explicit cohomological models
The reduced regular representation is realized on functions based at 1.
These realizations test all character identities in the trace interface.
-/
noncomputable section
open scoped Classical
namespace LanglandsGaloisGeo.GOSDrinfeld

open Representation Module Finset
variable (k G : Type*) [Field k] [Group G]

def based : Submodule k (G → k) := LinearMap.ker (LinearMap.proj 1)

def reduceAtOne : (G → k) →ₗ[k] based k G where
  toFun f := ⟨fun x => f x - f 1, sub_self _⟩
  map_add' f g := by ext; simp; ring
  map_smul' r f := by ext; simp [mul_sub]

def reduced : Representation k G (based k G) where
  toFun g := (reduceAtOne k G).comp ((regular k G g).comp (based k G).subtype)
  map_one' := by
    apply LinearMap.ext
    intro f
    have h : f.val 1 = 0 := f.property
    apply Subtype.ext
    funext x
    change f.val ((1 : G)⁻¹ * x) - f.val ((1 : G)⁻¹ * 1) = f.val x
    simp [h]
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    funext x
    simp [reduceAtOne, regular, mul_assoc]

variable [Fintype G]

theorem reduced_char (g : G) :
    (reduced k G).character g = (regular k G).character g - 1 := by
  let f := (regular k G g).comp (based k G).subtype
  have he : f.comp (reduceAtOne k G) = regular k G g -
      (LinearMap.proj (R := k) (φ := fun _ : G => k) 1).smulRight (1 : G → k) := by
    apply LinearMap.ext
    intro x
    funext i
    change x (g⁻¹ * i) - x 1 = x (g⁻¹ * i) - x 1 * 1
    rw [mul_one]
  change LinearMap.trace k _ ((reduceAtOne k G).comp f) = _
  rw [LinearMap.trace_comp_comm', he, map_sub, LinearMap.trace_smulRight]
  rfl

def constantRep (r : ℕ) := Representation.trivial k G (Fin r → k)

omit [Fintype G] in
theorem constant_char (r : ℕ) (g : G) : (constantRep k G r).character g = r := by
  change LinearMap.trace k (Fin r → k) 1 = _
  simp

def heart (m : ℕ) := FGModuleCat.of k (TensorProduct k (based k G) (Fin (m-1) → k))

def middle (m : ℕ) : Representation k G (heart k G m) :=
  tprod (reduced k G) (constantRep k G (m-1))

theorem middle_char (m : ℕ) (g : G) :
    (middle k G m).character g = ((regular k G).character g - 1) * ↑(m-1) := by
  have h := congrFun (char_tensor (reduced k G) (constantRep k G (m-1))) g
  rw [Pi.mul_apply, reduced_char, constant_char] at h
  exact h

def uniform (S : Type*) (m : ℕ) : Boundary G S where
  localGroup _ := jump G m
  degree _ := 1
  positive _ := Nat.zero_lt_one

variable [CharZero k]
theorem uniform_fixed (S : Type*) [Fintype S] (m : ℕ) (g : G) :
    (uniform G S m).fixed (uniform G S m).allLevels g =
      (Nat.card S : k) * ((m : k) + 1) := by
  have h : (∑ i ∈ (jump G m).layers, translates ((jump G m).level i) g : k) =
      ((m : k)+1) * Nat.card G := by
    calc
      _ = ∑ _i ∈ range (m+1), (Nat.card G : k) := by
        refine sum_congr rfl fun i hi => ?_
        have h : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
        simpa only [jump, h, ↓reduceIte] using top_translates (k := k) g
      _ = _ := by simp
  have hn : (Nat.card G : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  simp only [Boundary.fixed, Boundary.allLevels, uniform, h, jump_e, mul_div_cancel_right₀ _ hn,
    Nat.cast_one, one_mul, sum_const, card_univ, nsmul_eq_mul, Fintype.card_eq_nat_card]

theorem uniform_punctures (S : Type*) [Fintype S] (m : ℕ) (g : G) :
    (uniform G S m).punctures g = (Nat.card S : k) := by
  have hn : (Nat.card G : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  have hz : (jump G m).level 0 = ⊤ := by simp [jump]
  simp only [Boundary.punctures, Boundary.fixed, uniform, sum_singleton, hz, top_translates,
    jump_e, div_self hn, Nat.cast_one, sum_const, card_univ, nsmul_eq_mul, mul_one,
    Fintype.card_eq_nat_card]

theorem constant_fixed (r : ℕ) : (finrank k (invariants (constantRep k G r)) : k) = r := by
  have hn : (Nat.card G : k) ≠ 0 := by exact_mod_cast Nat.card_pos.ne'
  rw [← average]
  simp only [constant_char, sum_const, card_univ, Fintype.card_eq_nat_card, nsmul_eq_mul,
    inv_mul_cancel_left₀ hn]

theorem middle_fixed (m : ℕ) : (finrank k (invariants (middle k G m)) : k) = 0 := by
  rw [← average]
  simp only [middle_char, ← sum_mul, sum_sub_distrib, regular_value, sum_const, card_univ,
    nsmul_eq_mul, Fintype.card_eq_nat_card]
  simp

end LanglandsGaloisGeo.GOSDrinfeld
