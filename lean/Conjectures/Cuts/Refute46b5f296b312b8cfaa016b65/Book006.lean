import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book003
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book004
import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Module.Equiv.Defs
import Mathlib.Algebra.Module.Pi
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.FieldTheory.Finite.GaloisField
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Packing

abbrev Cell (j : ℕ) := Fin j → ZMod 2

def ancestor {i j : ℕ} (h : i ≤ j) (x : Cell j) : Cell i :=
  fun a => x (Fin.castLE h a)

@[simp] theorem ancestor_self {i : ℕ} (h : i ≤ i) (x : Cell i) : ancestor h x = x := rfl

@[simp] theorem ancestor_ancestor {i j k : ℕ} (h : i ≤ j) (h' : j ≤ k) (x : Cell k) :
    ancestor h (ancestor h' x) = ancestor (h.trans h') x := rfl

theorem card_cell (j : ℕ) : Fintype.card (Cell j) = 2 ^ j := by simp [Cell]

theorem card_prefix {i h : ℕ} (hi : i ≤ h) (c : Cell i) :
    Fintype.card {x : Cell h // ancestor hi x = c} = 2 ^ (h - i) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.add_sub_cancel_left, ← card_cell]
  let suffix (x : {x : Cell (i + j) // ancestor hi x = c}) : Cell j :=
    fun a => x.1 (Fin.natAdd i a)
  apply Fintype.card_congr (Equiv.ofBijective suffix ?_)
  constructor
  · intro x y e
    apply Subtype.ext
    funext a
    induction a using Fin.addCases with
    | left a => exact (congrFun x.2 a).trans (congrFun y.2 a).symm
    | right a => exact congrFun e a
  · intro z
    exact ⟨⟨Fin.append c z, funext (Fin.append_left' c z)⟩, funext (Fin.append_right c z)⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

variable {h : ℕ} (l : Cell h → ℝ) (π : Equiv.Perm (Cell h)) (i : ℕ)

def load (z : Cell i) : ℝ :=
  if hi : i ≤ h then ∑ x, if ancestor hi (π x) = z then l x else 0 else 0

def mean := (∑ x, l x) / (2 : ℝ) ^ i

def variance := ∑ z : Cell i, (load l π i z - mean l i) ^ 2

def cross (z : Cell i) := (load l π i z) ^ 2 - load (fun x => l x ^ 2) π i z

theorem load_nonneg (hl : ∀ x, 0 ≤ l x) (z : Cell i) : 0 ≤ load l π i z := by
  unfold load
  split_ifs
  · exact Finset.sum_nonneg fun x _ => by split_ifs <;> first | exact hl _ | exact le_rfl
  · exact le_rfl

theorem sum_load (hi : i ≤ h) : (∑ z, load l π i z) = ∑ x, l x := by
  simp only [load, dite_eq_left hi]
  rw [Finset.sum_comm]
  simp

theorem sum_cross (hi : i ≤ h) :
    (∑ z, cross l π i z) = (∑ z, (load l π i z) ^ 2) - ∑ x, l x ^ 2 := by
  simp only [cross, Finset.sum_sub_distrib, sum_load _ _ _ hi]

theorem variance_eq (hi : i ≤ h) :
    variance l π i = (∑ z, (load l π i z) ^ 2) - (∑ x, l x) ^ 2 / (2 : ℝ) ^ i := by
  simp only [variance, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
    ← Finset.mul_sum, sum_load _ _ _ hi, Finset.sum_const, Finset.card_univ, card_cell,
    nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, mean]
  field_simp
  ring

theorem diagonal_le (z : Cell i) {c : ℝ} (hl : ∀ x, 0 ≤ l x ∧ l x ≤ c) :
    load (fun x => l x ^ 2) π i z ≤ c * load l π i z := by
  unfold load
  split_ifs with hi
  · rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    split_ifs
    · exact (pow_two _).trans_le (mul_le_mul_of_nonneg_right (hl x).2 (hl x).1)
    · simp
  · simp

theorem cross_nonneg (hl : ∀ x, 0 ≤ l x) (z : Cell i) : 0 ≤ cross l π i z := by
  unfold cross load
  split_ifs with hi
  · let f (x : Cell h) := if ancestor hi (π x) = z then l x else 0
    have hf x : 0 ≤ f x := by unfold f; split_ifs <;> first | exact hl _ | exact le_rfl
    apply sub_nonneg.mpr
    rw [pow_two, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro x _
    have hm := mul_le_mul_of_nonneg_right
      (Finset.single_le_sum (fun y _ => hf y) (Finset.mem_univ x)) (hf x)
    by_cases hx : ancestor hi (π x) = z
    · simpa [hx, f, pow_two] using hm
    · simp [hx]
  · simp

theorem square_load (hi : i ≤ h) :
    (∑ z, (load l π i z) ^ 2) =
      ∑ x, ∑ y, if ancestor hi (π x) = ancestor hi (π y) then l x * l y else 0 := by
  simp only [load, dite_eq_left hi, pow_two, Finset.sum_mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  simp [eq_comm, mul_ite]

def Mixes {M : Type} [Fintype M] (p : M → Equiv.Perm (Cell h)) : Prop :=
  ∀ (j : ℕ) (hj : j ≤ h) (x y : Cell h), x ≠ y →
    (∑ m : M, if ancestor hj (p m x) = ancestor hj (p m y) then (1 : ℝ) else 0) ≤
      (Fintype.card M : ℝ) / (2 : ℝ) ^ j

variable {M : Type} [Fintype M] {p : M → Equiv.Perm (Cell h)}

private theorem moment_bound (hp : Mixes p) (hl : ∀ x, 0 ≤ l x) (hi : i ≤ h) :
    (∑ m, ∑ z, (load l (p m) i z) ^ 2) ≤
      (Fintype.card M : ℝ) * ((∑ x, l x ^ 2) + (∑ x, l x) ^ 2 / (2 : ℝ) ^ i) := by
  let C : ℝ := Fintype.card M
  calc
    _ ≤ ∑ x, ∑ y, ((if x = y then C * l x ^ 2 else 0) + C / 2 ^ i * (l x * l y)) := by
      simp_rw [square_load l _ i hi]
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_le_sum
      intro y _
      by_cases he : x = y
      · subst y
        simp only [ite_true, ← pow_two, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        apply le_add_of_nonneg_right
        unfold C
        positivity
      · have hb := mul_le_mul_of_nonneg_right (hp i hi x y he) (mul_nonneg (hl x) (hl y))
        rw [Finset.sum_mul] at hb
        simpa [he, ite_mul, C] using hb
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ite_true,
        ← Finset.mul_sum, ← Finset.sum_mul]
      unfold C
      ring

theorem variance_bound (hp : Mixes p) (hl : ∀ x, 0 ≤ l x) (hi : i ≤ h) :
    (∑ m, variance l (p m) i) ≤ (Fintype.card M : ℝ) * ∑ x, l x ^ 2 := by
  simp only [variance_eq _ _ _ hi, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  linarith [moment_bound l i hp hl hi]

theorem cross_bound (hp : Mixes p) (hl : ∀ x, 0 ≤ l x) (hi : i ≤ h) :
    (∑ m, ∑ z, cross l (p m) i z) ≤ (Fintype.card M : ℝ) * ((∑ x, l x) ^ 2 / (2 : ℝ) ^ i) := by
  simp only [sum_cross _ _ _ hi, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  linarith [moment_bound l i hp hl hi]

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

variable {X Y Z : Type} [Fintype X]

def push (f : X → Y) (l : X → ℝ) (y : Y) := ∑ x, if f x = y then l x else 0

theorem push_nonneg (f : X → Y) (l : X → ℝ) (hl : ∀ x, 0 ≤ l x) (y : Y) :
    0 ≤ push f l y := by
  exact sum_nonneg fun x _ => by split_ifs <;> first | exact hl x | exact le_rfl

theorem push_le_push (f : X → Y) {l m : X → ℝ} (hl : ∀ x, l x ≤ m x) (y : Y) :
    push f l y ≤ push f m y := by
  exact sum_le_sum fun x _ => by split_ifs <;> first | exact hl x | exact le_rfl

theorem sum_push [Fintype Y] (f : X → Y) (l : X → ℝ) :
    (∑ y, push f l y) = ∑ x, l x := by
  unfold push
  rw [sum_comm]
  simp

theorem test_push [Fintype Y] (f : X → Y) (l : X → ℝ) (p : Y → Prop) [DecidablePred p] :
    (∑ y, if p y then push f l y else 0) = ∑ x, if p (f x) then l x else 0 := by
  rw [← sum_filter]
  unfold push
  rw [sum_comm]
  simp

theorem push_comp [Fintype Y] (f : X → Y) (g : Y → Z) (l : X → ℝ) (z : Z) :
    push g (push f l) z = push (g ∘ f) l z :=
  test_push f l (fun y => g y = z)

theorem push_div (f : X → Y) (l : X → ℝ) (r : ℝ) (y : Y) :
    push f (fun x => l x / r) y = push f l y / r := by
  simp only [push, div_eq_mul_inv, sum_mul, ite_mul, zero_mul]

theorem push_fst [Fintype Y] (l : X × Y → ℝ) (x : X) :
    push Prod.fst l x = ∑ y, l (x, y) := by
  unfold push
  rw [Fintype.sum_prod_type, sum_comm]
  simp

theorem push_at [Fintype Y] {W : X → Type} (f : (x : X) → Y → W x)
    (l : X × Y → ℝ) (x : X) (w : W x) :
    push (fun p => (⟨p.1, f p.1 p.2⟩ : Σ x, W x)) l ⟨x, w⟩ =
      push (f x) (fun y => l (x, y)) w := by
  unfold push
  rw [Fintype.sum_prod_type, sum_eq_single x]
  · simp
  · intro y _ hy; simp [hy]
  · simp

theorem push_prefix {h : ℕ} (base : X → ℕ) (hb : ∀ v, base v ≤ h)
    (π : Equiv.Perm (Cell h)) (l : X → Cell h → ℝ) (v : X) (z : Cell (base v)) :
    push (fun p => (⟨p.1, ancestor (hb p.1) (π p.2)⟩ : Σ x, Cell (base x)))
      (Function.uncurry l) ⟨v, z⟩ = load (l v) π (base v) z := by
  rw [push_at (fun v y => ancestor (hb v) (π y))]
  simp only [load, dite_eq_left (hb v), push, Function.uncurry_apply_pair]
  congr! 2

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V E : Type} [Fintype E]

def degree (pair : E → V × V) (v : V) :=
  Fintype.card {e // (pair e).1 = v} + Fintype.card {e // (pair e).2 = v}

def arityCost (v : V) (p : V × V) : ℕ :=
  (if p.1 = v then 1 else 0) + (if p.2 = v then 1 else 0)

theorem degree_sum (pair : E → V × V) (v : V) :
    degree pair v = ∑ e, arityCost v (pair e) := by
  simp only [degree, Fintype.card_subtype, arityCost, sum_add_distrib, ← sum_filter,
    ← card_eq_sum_ones]

theorem degree_map [Fintype V] {X : Type} (pair : E → V × V) (f : V → X) (z : X) :
    degree (fun e => Prod.map f f (pair e)) z =
      ∑ v, if f v = z then degree pair v else 0 := by
  have aux (t : E → V) : Fintype.card {e // f (t e) = z} =
      ∑ v ∈ univ.filter (fun v => f v = z), Fintype.card {e // t e = v} := by
    simp only [Fintype.card_subtype]
    rw [sum_card_fiberwise_eq_card_filter univ _ t]
    simp
  rw [← sum_filter]
  simp only [degree, sum_add_distrib, ← aux]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V W X U : Type} [Fintype U]

theorem push_max [Fintype V] (f : V → W) (p : V → Prop) (l : V → ℝ) (B : ℝ)
    (hb : 0 ≤ B) (hs : ∀ v, l v ≤ B) (hz : ∀ v, ¬p v → l v = 0)
    (hi : Set.InjOn f {v | p v}) (w : W) : push f l w ≤ B := by
  unfold push
  by_cases h : ∃ v, p v ∧ f v = w
  · obtain ⟨v, hv, he⟩ := h
    rw [sum_eq_single v]
    · simpa only [he, ite_true] using hs v
    · intro z _ hne
      split_ifs with h
      · exact hz z fun hp => hne (hi hp hv (h.trans he.symm))
      · rfl
    · simp
  · refine le_trans ?_ hb
    refine (sum_eq_zero (fun v _ => ?_)).le
    split_ifs with hv
    · exact hz v fun hp => h ⟨v, hp, hv⟩
    · rfl

theorem degree_le_map [Fintype V] (P : U → V × V) (f : V → W) (p : V → Prop) (u B : ℝ)
    (hb : 0 ≤ B) (hs : ∀ v, degree P v * u ≤ B) (hz : ∀ v, ¬p v → degree P v = 0)
    (hi : Set.InjOn f {v | p v}) (w : W) :
    degree (fun i => Prod.map f f (P i)) w * u ≤ B := by
  have := push_max f p (fun v => degree P v * u) B hb hs
    (fun v hv => by simp [hz v hv]) hi w
  simpa only [degree_map, Nat.cast_sum, sum_mul, Nat.cast_ite, Nat.cast_zero,
    ite_mul, zero_mul, push] using this

theorem degree_partition [Fintype X] (f : U → V × V) (g : X → V × V) (v : V) :
    degree (Sum.elim f g) v = degree f v + degree g v := by
  simp only [degree_sum, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]

theorem degree_select [Fintype X] (f : U → V × V) (e : X ↪ U) (v : V) :
    degree (f ∘ e) v ≤ degree f v := by
  simp only [degree_sum, Function.comp_apply]
  rw [← sum_map univ e (fun x => arityCost v (f x))]
  exact sum_le_sum_of_subset (subset_univ _)

theorem degree_push (f : U → Bool → V) (u : ℝ) (v : V) :
    (degree (fun i => (f i false, f i true)) v : ℝ) * u =
      push (Function.uncurry f) (fun _ => u) v := by
  unfold push
  rw [degree_sum, Nat.cast_sum, sum_mul, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  simp [arityCost, ite_mul, add_mul, add_comm]
  congr! 2

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

variable {V E F : Type} {a b : Wire} (G : Diagram F a b) {h : ℕ}

structure Bundles (src dst : E → V) (ix : E → Cell h) (u : ℕ) where
  place : G.V → V × Cell h
  bits : G.E ≃ E × Fin u
  left : ∀ e, place (G.source e) = (src (bits e).1, ix (bits e).1)
  right : ∀ e, place (G.target e) = (dst (bits e).1, ix (bits e).1)

end OAI.LinearAlgebra.MatrixExponent.Packing
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V I : Type} [Fintype I]

theorem weighted_degree [Fintype V] (e : I → V × V) (f : V → ℕ) :
    ∑ v, degree e v * f v = ∑ i, (f (e i).1 + f (e i).2) := by
  simp_rw [degree_sum, sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp [arityCost, add_mul, sum_add_distrib, ite_mul]

theorem sum_degree [Fintype V] (e : I → V × V) : ∑ v, degree e v = 2 * Fintype.card I := by
  simpa [mul_comm] using weighted_degree e (fun _ => 1)

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset Classical

variable {F V W E : Type} [Fintype E] {x y : Wire}

theorem degree_bundle (P : E → V × V) (u : ℕ) (z : V) :
    degree (fun q : E × Fin u => P q.1) z = degree P z * u := by
  simp only [degree_sum, Fintype.sum_prod_type, sum_const, card_univ, Fintype.card_fin,
    Nat.nsmul_eq_mul, mul_comm u, ← sum_mul]

def exterior (G : Diagram F x y) (f : G.V → V) (z : V) : ℕ :=
  Fintype.card {t : slots x // f (G.src.symm (.inl t)).1 = z} +
  Fintype.card {t : slots y // f (G.dst.symm (.inl t)).1 = z}

private theorem card_push (f : E → V) (z : V) :
    (Fintype.card {t // f t = z} : ℝ) = push f (fun _ => 1) z := by
  simp only [push, sum_boole, Fintype.card_subtype]

theorem exterior_comp [Fintype V] (G : Diagram F x y) (f : G.V → V) (g : V → W) (z : W) :
    (exterior G (g ∘ f) z : ℝ) = push g (fun v => (exterior G f v : ℝ)) z := by
  let a := fun t : slots x => f (G.src.symm (.inl t)).1
  let b := fun t : slots y => f (G.dst.symm (.inl t)).1
  simp only [exterior, Nat.cast_add, card_push]
  change push (g ∘ a) _ _ + push (g ∘ b) _ _ = _
  rw [← push_comp, ← push_comp]
  unfold push
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro v _
  split_ifs <;> first | rfl | simp

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {F T : Type} {x y : Wire} {h u : ℕ}

structure Fringe (x y : Wire) (T : Type) where
  tensor : slots x ⊕ slots y → T
  charge : T → ℝ
  cover : ∀ t, Fintype.card {q // tensor q = t} ≤ charge t
  scale : ℝ
  pos : 0 < scale
  le : scale ≤ 1
  cap : ℕ := 0
  discount : ℕ := 0

def portEnd (G : Diagram F x y) : slots x ⊕ slots y → G.V :=
  Sum.elim (fun t => (G.src.symm (.inl t)).1) (fun t => (G.dst.symm (.inl t)).1)

structure HostNet (F : Type) (L : Fringe x y T) (h u : ℕ) where
  diagram : Diagram F x y
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  src : E → V
  dst : E → V
  ix : E → Cell h
  units : Bundles diagram src dst ix u
  park : T → V × Cell h
  past : V × Cell h → ℕ := fun _ => 0
  frozen : V → Prop
  N : V → Finset V
  C : V → Finset V
  ns : ∀ v z, z ∈ N v → v ∈ N z
  cs : ∀ v z, z ∈ C v → v ∈ C z
  sub : ∀ v, C v ⊆ N v
  kept : ∀ t, frozen (park t).1
  core : ∀ e, ¬frozen (src e) ∧ ¬frozen (dst e)
  edge : ∀ e, dst e ∈ C (src e)
  tether : ∀ q, let p := units.place (portEnd diagram q)
    let z := park (L.tensor q)
    ¬frozen p.1 ∧ p.2 = z.2 ∧ z.1 ∈ N p.1

instance proofInstance006_1 : ProjectionType (@HostNet.fe) := @HostNet.fe
instance proofInstance006_2 : ProjectionType (@HostNet.fv) := @HostNet.fv

def Fringe.reserve (L : Fringe x y T) := L.cap / (2 : ℝ) ^ L.discount

def Fringe.Z [Fintype T] (L : Fringe x y T) := (∑ t, L.charge t) + L.reserve

theorem Fringe.reserve_nonneg (L : Fringe x y T) : 0 ≤ L.reserve := by
  unfold reserve; positivity

theorem Fringe.nonneg (L : Fringe x y T) (t : T) : 0 ≤ L.charge t :=
  (Nat.cast_nonneg _).trans (L.cover t)

namespace HostNet

variable {L : Fringe x y T} (G : HostNet F L h u)

def X := Fintype.card G.E * u

def pair (e : G.E) := ((G.src e, G.ix e), (G.dst e, G.ix e))

def tetherLoad (p : G.V × Cell h) := exterior G.diagram G.units.place p

def mass := ∑ p, G.past p

def rate := if G.mass ≤ L.cap then 1 / (2 : ℝ) ^ L.discount else 0

theorem rate_nonneg : 0 ≤ G.rate := by unfold rate; positivity

theorem rate_le : G.rate ≤ 1 := by
  unfold rate
  split
  · exact (div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num))
  · norm_num

theorem rate_budget : G.rate * G.mass ≤ L.reserve := by
  unfold rate
  split
  · rw [one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ‹G.mass ≤ L.cap›) (by positivity)
  · rw [zero_mul]; exact L.reserve_nonneg

def carried {W : Type} (f : G.V × Cell h → W) (v : W) :=
  ∑ p, if f p = v then G.past p + degree G.pair p * u else 0

variable [Fintype T]

def load (v : G.V) (i : Cell h) : ℝ :=
  (G.tetherLoad (v, i) : ℝ) + degree G.pair (v, i) * (u : ℝ) +
    L.scale * push G.park L.charge (v, i) + G.rate * G.past (v, i)

def Bounded (Δ D : ℕ) (B : ℝ) : Prop :=
  (∀ v, (G.C v).card ≤ Δ) ∧ (∀ v, (G.N v).card ≤ D) ∧ ∀ v i, G.load v i ≤ B

theorem core_le_load (v : G.V) (i : Cell h) :
    (G.tetherLoad (v, i) : ℝ) + degree G.pair (v, i) * (u : ℝ) ≤ G.load v i :=
  (le_add_of_nonneg_right (mul_nonneg L.pos.le (push_nonneg _ _ L.nonneg _))).trans
    (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _)))

theorem load_nonneg (v : G.V) (i : Cell h) : 0 ≤ G.load v i :=
  le_trans (by positivity) (G.core_le_load v i)

end HostNet
end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {F T V W : Type} {x y : Wire}

theorem port_load (G : Diagram F x y) (f : G.V → V) (v : V) :
    (exterior G f v : ℝ) = push (f ∘ portEnd G) (fun _ => 1) v := by
  unfold push
  rw [Fintype.sum_sum_type]
  change _ = (∑ t : slots x, if f (G.src.symm (.inl t)).1 = v then (1 : ℝ) else 0) +
    ∑ t : slots y, if f (G.dst.symm (.inl t)).1 = v then (1 : ℝ) else 0
  simp only [exterior, Nat.cast_add, Fintype.card_subtype, sum_boole]

theorem Fringe.tethers [Fintype T] (L : Fringe x y T) : Fintype.card (slots x ⊕ slots y) ≤ L.Z := by
  have hx : (∑ t, push L.tensor (fun _ => 1) t) ≤ L.Z := by
    apply le_trans _ (le_add_of_nonneg_right L.reserve_nonneg)
    apply sum_le_sum
    intro t _
    simpa only [push, sum_boole, Fintype.card_subtype] using L.cover t
  simpa only [sum_push, sum_const, card_univ, nsmul_eq_mul, mul_one] using hx

theorem Fringe.total_nonneg [Fintype T] (L : Fringe x y T) : 0 ≤ L.Z := add_nonneg (sum_nonneg fun t _ => L.nonneg t) L.reserve_nonneg

def prefixMap {a h : ℕ} (ha : a ≤ h) : Cell h →ₗ[ZMod 2] Cell a where
  toFun := ancestor ha
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem prefixMap_onto {a h : ℕ} (ha : a ≤ h) : Function.Surjective (prefixMap ha) := by
  intro c
  have : 0 < Fintype.card {x // ancestor ha x = c} := by rw [card_prefix]; positivity
  obtain ⟨x⟩ := Fintype.card_pos_iff.mp this
  exact ⟨x.val, x.property⟩

namespace HostNet

variable {h u : ℕ} {L : Fringe x y T} (G : HostNet F L h u) [Fintype T]

theorem sum_load : (∑ v, ∑ i, G.load v i) ≤ 2 * (G.X : ℝ) + 2 * L.Z := by
  let endpt (e : G.E) (t : Bool) := if t then (G.dst e, G.ix e) else (G.src e, G.ix e)
  have ed (p : G.V × Cell h) : (degree G.pair p : ℝ) * u =
      push (Function.uncurry endpt) (fun _ => (u : ℝ)) p := degree_push endpt _ p
  have eq : (∑ v, ∑ i, G.load v i) =
      Fintype.card (slots x ⊕ slots y) + 2 * (G.X : ℝ) +
        L.scale * (∑ t, L.charge t) + G.rate * G.mass := by
    rw [← Fintype.sum_prod_type (fun p : G.V × Cell h => G.load p.1 p.2)]
    simp only [load, tetherLoad, port_load, ed, Prod.mk.eta, sum_add_distrib, ← mul_sum, sum_push,
      sum_const, card_univ, nsmul_eq_mul, Fintype.card_prod, Fintype.card_bool, X, mass, Nat.cast_sum,
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [eq]
  have hs : 0 ≤ ∑ t, L.charge t := sum_nonneg fun i _ => L.nonneg i
  have ht := L.tethers
  unfold Fringe.Z at ht ⊢
  linarith only [ht, mul_le_of_le_one_left hs L.le, G.rate_budget]

theorem outside_le (o : G.V × Cell h → W) (z : W) :
    (exterior G.diagram (o ∘ G.units.place) z : ℝ) +
        L.scale * push (o ∘ G.park) L.charge z ≤ push o (Function.uncurry G.load) z := by
  rw [exterior_comp, ← push_comp]
  unfold push
  rw [mul_sum, ← sum_add_distrib]
  apply sum_le_sum
  rintro ⟨v, i⟩ _
  split_ifs
  · exact (add_le_add_left (le_add_of_nonneg_right (by positivity)) _).trans
      (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _)))
  · simp

omit [Fintype T] in
theorem carry_sum [Fintype W] (o : G.V × Cell h → W) :
    ∑ v, G.carried o v = G.mass + 2 * G.X := by
  unfold carried
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, sum_add_distrib, ← sum_mul]
  unfold X mass
  rw [sum_degree, mul_assoc]

omit [Fintype T] in
theorem rate_anti {a z : ℕ} (Q : HostNet F L a z) (hm : G.mass ≤ Q.mass) :
    Q.rate ≤ G.rate := by
  unfold rate
  split_ifs <;> first | exact le_rfl | omega | positivity

theorem reassign {a z : ℕ} (Q : HostNet F L a z) (o : G.V × Cell h → Q.V × Cell a)
    (park : Q.park = o ∘ G.park)
    (endpt : ∀ q, Q.units.place (portEnd Q.diagram q) = o (G.units.place (portEnd G.diagram q)))
    (record : Q.past = G.carried o) (p : Q.V × Cell a) :
    Q.load p.1 p.2 ≤ push o (Function.uncurry G.load) p + degree Q.pair p * (z : ℝ) := by
  have hmass : G.mass ≤ Q.mass := by
    change G.mass ≤ ∑ t, Q.past t
    rw [record, carry_sum]; omega
  have hr := G.rate_anti Q hmass
  have he : Q.units.place ∘ portEnd Q.diagram = (o ∘ G.units.place) ∘ portEnd G.diagram :=
    funext endpt
  have outside : (exterior Q.diagram Q.units.place p : ℝ) +
      L.scale * push Q.park L.charge p + Q.rate * Q.past p ≤ push o (Function.uncurry G.load) p := by
    rw [park, port_load, he, ← port_load, exterior_comp, ← push_comp, record]
    unfold carried push
    rw [Nat.cast_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_le_sum
    rintro ⟨v, i⟩ _
    split_ifs with h
    · rw [Nat.cast_add, Nat.cast_mul, mul_add]
      have h₁ := mul_le_mul_of_nonneg_right hr (Nat.cast_nonneg (α := ℝ) (G.past (v, i)))
      have h₂ := mul_le_mul_of_nonneg_right Q.rate_le
        (show 0 ≤ (degree G.pair (v, i) : ℝ) * u by positivity)
      dsimp only [Function.uncurry_apply_pair, load, tetherLoad, push]
      linarith only [h₁, h₂]
    · simp
  change (exterior Q.diagram Q.units.place p : ℝ) + degree Q.pair p * (z : ℝ) +
    L.scale * push Q.park L.charge p + Q.rate * Q.past p ≤ _
  linarith only [outside]

def Preserves {a z : ℕ} (Q : HostNet F L a z) : Prop :=
  ∃ o : G.V × Cell h → Q.V × Cell a, Q.park = o ∘ G.park ∧
    (∀ p, Q.units.place (portEnd Q.diagram p) = o (G.units.place (portEnd G.diagram p))) ∧
      (∃ f : Cell h →ₗ[ZMod 2] Cell a, Function.Surjective f ∧ ∀ p, (o p).2 = f p.2) ∧
      ∃ (B : Type) (_ : Fintype B) (e : Q.V ≃ G.V × B), ∀ t, (e (Q.park t).1).1 = (G.park t).1

omit [Fintype T] in
theorem Preserves.refl : G.Preserves G :=
  ⟨id, rfl, fun _ => rfl, ⟨LinearMap.id, Function.surjective_id, fun _ => rfl⟩,
    Unit, inferInstance, (Equiv.prodUnique G.V Unit).symm, fun _ => rfl⟩

omit [Fintype T] in
theorem Preserves.trans {a z b t : ℕ} {G : HostNet F L h u}
    {Q : HostNet F L a z} {R : HostNet F L b t}
    (h₁ : G.Preserves Q) (h₂ : Q.Preserves R) : G.Preserves R := by
  obtain ⟨o, ho, ht, ⟨f, hf, ef⟩, A, _, j, hj⟩ := h₁
  obtain ⟨p, hp, hu, ⟨g, hg, eg⟩, B, _, k, hk⟩ := h₂
  exact ⟨p ∘ o, by rw [hp, ho]; rfl, fun z => (hu z).trans (congrArg p (ht z)),
    ⟨g.comp f, hg.comp hf, fun z => (eg (o z)).trans (congrArg g (ef z))⟩,
    A × B, inferInstance, k.trans ((j.prodCongr (.refl B)).trans (Equiv.prodAssoc _ _ _)),
    fun t => (congrArg (fun q => (j q).1) (hk t)).trans (hj t)⟩

end HostNet
end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

structure Border (F T : Type) (a b x y : Wire) where
  table : T → Table F
  src : (Σ v, slots (table v).1) ≃ slots a ⊕ slots y
  dst : (Σ v, slots (table v).2.1) ≃ slots b ⊕ slots x

namespace Border

variable {F T : Type} {a b x y : Wire} (B : Border F T a b x y)

def tensor : slots x ⊕ slots y → T :=
  Sum.elim (fun i => (B.dst.symm (.inr i)).1) (fun i => (B.src.symm (.inr i)).1)

def merge (A E X Y : Type) : (X ⊕ E) ⊕ (A ⊕ Y) ≃ A ⊕ E ⊕ X ⊕ Y where
  toFun
    | .inl (.inl i) => .inr (.inr (.inl i))
    | .inl (.inr e) => .inr (.inl e)
    | .inr (.inl s) => .inl s
    | .inr (.inr j) => .inr (.inr (.inr j))
  invFun
    | .inl s => .inr (.inl s)
    | .inr (.inl e) => .inl (.inr e)
    | .inr (.inr (.inl i)) => .inl (.inl i)
    | .inr (.inr (.inr j)) => .inr (.inr j)
  left_inv := by rintro ((_|_)|(_|_)) <;> rfl
  right_inv := by rintro (_|_|_|_) <;> rfl

variable [Fintype T] (G : Diagram F x y)

abbrev attach : Diagram F a b where
  V := G.V ⊕ T
  E := G.E ⊕ slots x ⊕ slots y
  table := Sum.elim G.table B.table
  src := (Equiv.sumSigmaDistrib _).trans ((G.src.sumCongr B.src).trans (merge _ _ _ _))
  dst := (Equiv.sumSigmaDistrib _).trans ((G.dst.sumCongr B.dst).trans
    ((merge _ _ _ _).trans ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)))))

theorem ends_core (e : G.E) :
    ((B.attach G).source (.inl e), (B.attach G).target (.inl e)) =
      (Sum.inl (G.source e), Sum.inl (G.target e)) := rfl

theorem ends_input (i : slots x) :
    ((B.attach G).source (.inr (.inl i)), (B.attach G).target (.inr (.inl i))) =
      (Sum.inl (portEnd G (.inl i)), Sum.inr (B.tensor (.inl i))) := rfl

theorem ends_output (i : slots y) :
    ((B.attach G).source (.inr (.inr i)), (B.attach G).target (.inr (.inr i))) =
      (Sum.inr (B.tensor (.inr i)), Sum.inl (portEnd G (.inr i))) := rfl

variable [Field F]

def weight (s : Val a) (t : Val b) (u : Val x) (v : Val y) : F :=
  ∏ j, (B.table j).2.2
    ((bits (B.table j).1).symm (fun i => Sum.elim (bits a s) (bits y v) (B.src ⟨j, i⟩)))
    ((bits (B.table j).2.1).symm (fun i => Sum.elim (bits b t) (bits x u) (B.dst ⟨j, i⟩)))

theorem eval_attach (s : Val a) (t : Val b) :
    (B.attach G).eval s t = ∑ u : Val x, ∑ v : Val y, G.eval u v * B.weight s t u v := by
  classical
  let _ : DecidableEq (B.attach G).E := fun _ _ => Classical.propDecidable _
  let e : (Val x × Val y) × (G.E → Bool) ≃ ((B.attach G).E → Bool) :=
    (Equiv.prodComm _ _).trans (((Equiv.refl _).prodCongr (bits (.pair x y))).trans
      (Equiv.sumArrowEquivProdArrow _ _ Bool).symm)
  unfold Diagram.eval
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro u _
  apply Finset.sum_congr rfl
  intro v _
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro z _
  change (∏ j : G.V ⊕ T, (B.attach G).vertex s t (e ((u, v), z)) j) = _
  rw [Fintype.prod_sum_type]
  apply congrArg₂ (· * ·)
  · apply Finset.prod_congr rfl
    intro j _
    apply congrArg₂ (G.table j).2.2
    · apply congrArg (bits (G.table j).1).symm
      funext i
      change Sum.elim _ _ (merge _ _ _ _ (.inl (G.src ⟨j, i⟩))) = _
      cases G.src ⟨j, i⟩ <;> rfl
    · apply congrArg (bits (G.table j).2.1).symm
      funext i
      change Sum.elim _ _ (Sum.map id (Sum.map id Sum.swap) (merge _ _ _ _ (.inl (G.dst ⟨j, i⟩)))) = _
      cases G.dst ⟨j, i⟩ <;> rfl
  · apply Finset.prod_congr rfl
    intro j _
    apply congrArg₂ (B.table j).2.2
    · apply congrArg (bits (B.table j).1).symm
      funext i
      change Sum.elim _ _ (merge _ _ _ _ (.inr (B.src ⟨j, i⟩))) = _
      cases B.src ⟨j, i⟩ <;> rfl
    · apply congrArg (bits (B.table j).2.1).symm
      funext i
      change Sum.elim _ _ (Sum.map id (Sum.map id Sum.swap) (merge _ _ _ _ (.inr (B.dst ⟨j, i⟩)))) = _
      cases B.dst ⟨j, i⟩ <;> rfl

theorem attach_sum {I : Type} [Fintype I] (Q : I → Diagram F x y)
    (H : ∀ u v, ∑ i, (Q i).eval u v = G.eval u v) (s : Val a) (t : Val b) :
    ∑ i, (B.attach (Q i)).eval s t = (B.attach G).eval s t := by
  simp_rw [eval_attach]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro u _
  rw [Finset.sum_comm]
  simp_rw [← Finset.sum_mul, H]

end Border
end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open scoped Classical

variable {F : Type} {a b : Wire}

structure Freeze (G : Diagram F a b) where
  frozen : G.V → Prop
  exterior : ∀ q, frozen (portEnd G q)
  separate : ∀ e, ¬(frozen (G.source e) ∧ frozen (G.target e))

namespace Freeze
variable {G : Diagram F a b} (Z : Freeze G)

abbrev Core := {v // ¬ Z.frozen v}
abbrev Fixed := {v // Z.frozen v}
abbrev Internal := {e // ¬ Z.frozen (G.source e) ∧ ¬ Z.frozen (G.target e)}
abbrev Input := {e // Z.frozen (G.target e)}
abbrev Output := {e // Z.frozen (G.source e)}

def x := word (Fintype.card Z.Input)
def y := word (Fintype.card Z.Output)

def input : slots Z.x ≃ Z.Input :=
  Fintype.equivOfCardEq ((card_slots Z.x).trans (wd_word _))

def output : slots Z.y ≃ Z.Output :=
  Fintype.equivOfCardEq ((card_slots Z.y).trans (wd_word _))

def edges : Z.Internal ⊕ slots Z.x ⊕ slots Z.y ≃ G.E where
  toFun := Sum.elim Subtype.val (Sum.elim (Subtype.val ∘ Z.input) (Subtype.val ∘ Z.output))
  invFun e := if hi : Z.frozen (G.target e) then .inr (.inl (Z.input.symm ⟨e, hi⟩))
    else if ho : Z.frozen (G.source e) then .inr (.inr (Z.output.symm ⟨e, ho⟩))
    else .inl ⟨e, ho, hi⟩
  left_inv := by
    rintro (e | i | j)
    · simp [e.property.1, e.property.2]
    · simp [(Z.input i).property]
    · have hn : ¬Z.frozen (G.target (Z.output j)) :=
        fun h => Z.separate _ ⟨(Z.output j).property, h⟩
      simp [hn, (Z.output j).property]
  right_inv e := by dsimp; split_ifs <;> simp

private def forget {V : Type} {I : V → Type} {p : V → Prop}
    (z : Σ v : Subtype p, I v.val) : Σ v, I v := ⟨z.1.val, z.2⟩

private theorem forget_inj {V : Type} {I : V → Type} {p : V → Prop} :
    Function.Injective (forget (I := I) (p := p)) := by
  rintro ⟨⟨v, hv⟩, i⟩ ⟨⟨w, hw⟩, j⟩ h
  cases h; rfl

private def restrict {V A B : Type} {I : V → Type} (e : A ⊕ B ≃ Σ v, I v) (p : V → Prop)
    (ha : ∀ x, p (e (.inl x)).1) (hb : ∀ x, ¬p (e (.inr x)).1) :
    (Σ v : Subtype p, I v.val) ≃ A :=
  (Equiv.ofBijective (fun x => ⟨⟨(e (.inl x)).1, ha x⟩, (e (.inl x)).2⟩) (by
    constructor
    · intro i j he
      exact Sum.inl.inj (e.injective (congrArg forget he))
    · intro z
      obtain ⟨x|x, hx⟩ := e.surjective (forget z)
      · exact ⟨x, forget_inj hx⟩
      · exact (hb x (hx.symm ▸ z.1.property)).elim)).symm

private def srcOrder := ((Border.merge (slots a) Z.Internal (slots Z.x) (slots Z.y)).trans
    ((Equiv.refl _).sumCongr Z.edges)).trans G.src.symm

private def dstOrder := (((Border.merge (slots b) Z.Internal (slots Z.y) (slots Z.x)).trans
    ((Equiv.refl _).sumCongr ((Equiv.refl _).sumCongr (Equiv.sumComm _ _)))).trans
      ((Equiv.refl _).sumCongr Z.edges)).trans G.dst.symm

private theorem src_core (p : slots Z.x ⊕ Z.Internal) : ¬Z.frozen (Z.srcOrder (.inl p)).1 := by
  cases p with
  | inl i => exact fun h => Z.separate _ ⟨h, (Z.input i).property⟩
  | inr e => exact e.property.1

private theorem src_fixed (p : slots a ⊕ slots Z.y) : Z.frozen (Z.srcOrder (.inr p)).1 := by
  cases p with
  | inl i => exact Z.exterior (.inl i)
  | inr i => exact (Z.output i).property

private theorem dst_core (p : slots Z.y ⊕ Z.Internal) : ¬Z.frozen (Z.dstOrder (.inl p)).1 := by
  cases p with
  | inl i => exact fun h => Z.separate _ ⟨(Z.output i).property, h⟩
  | inr e => exact e.property.2

private theorem dst_fixed (p : slots b ⊕ slots Z.x) : Z.frozen (Z.dstOrder (.inr p)).1 := by
  cases p with
  | inl i => exact Z.exterior (.inr i)
  | inr i => exact (Z.input i).property

abbrev core : Diagram F Z.x Z.y where
  V := Z.Core
  E := Z.Internal
  table v := G.table v.val
  src := restrict Z.srcOrder _ Z.src_core (fun i => not_not.mpr (Z.src_fixed i))
  dst := restrict Z.dstOrder _ Z.dst_core (fun i => not_not.mpr (Z.dst_fixed i))

def border : Border F Z.Fixed a b Z.x Z.y where
  table v := G.table v.val
  src := restrict ((Equiv.sumComm _ _).trans Z.srcOrder) Z.frozen Z.src_fixed Z.src_core
  dst := restrict ((Equiv.sumComm _ _).trans Z.dstOrder) Z.frozen Z.dst_fixed Z.dst_core

theorem source (e : Z.Internal) : (Z.core.source e).val = G.source e.val := rfl
theorem target (e : Z.Internal) : (Z.core.target e).val = G.target e.val := rfl

def tether : slots Z.x ⊕ slots Z.y → G.E := fun i => Z.edges (.inr i)

theorem ports (q : slots Z.x ⊕ slots Z.y) :
    let c := (portEnd Z.core q).val
    let t := (Z.border.tensor q).val
    (G.source (Z.tether q), G.target (Z.tether q)) =
      if q.isLeft then (c, t) else (t, c) := by cases q <;> rfl

private abbrev joined := Z.border.attach Z.core

private def vertices : Z.Core ⊕ Z.Fixed ≃ G.V :=
  (Equiv.sumComm _ _).trans (Equiv.sumCompl Z.frozen)

private theorem restrict_apply {V A B : Type} {I : V → Type} (e : A ⊕ B ≃ Σ v, I v)
    (p : V → Prop) (ha : ∀ x, p (e (.inl x)).1) (hb : ∀ x, ¬p (e (.inr x)).1)
    (z : Σ v : Subtype p, I v.val) : e (.inl (restrict e p ha hb z)) = forget z :=
  congrArg forget ((restrict e p ha hb).symm_apply_apply z)

private theorem read {A E E' : Type} (s : A → Bool) (z : E → Bool)
    (e : E' ≃ E) (q : A ⊕ E') (r : A ⊕ E) (h : ((Equiv.refl _).sumCongr e) q = r) :
    Sum.elim s (z ∘ e) q = Sum.elim s z r := by
  subst r
  cases q <;> rfl

private theorem vertex_join (s : Val a) (t : Val b) (z : G.E → Bool) (v : Z.Core ⊕ Z.Fixed) :
    Z.joined.vertex s t (z ∘ Z.edges) v = G.vertex s t z (Z.vertices v) := by
  cases v with
  | inl v =>
    apply congrArg₂ (G.table v.val).2.2
    · apply congrArg (bits (G.table v.val).1).symm
      funext i
      apply read
      apply G.src.symm_apply_eq.mp
      exact restrict_apply Z.srcOrder _ Z.src_core (fun i => not_not.mpr (Z.src_fixed i)) ⟨v, i⟩
    · apply congrArg (bits (G.table v.val).2.1).symm
      funext i
      apply read
      apply G.dst.symm_apply_eq.mp
      exact restrict_apply Z.dstOrder _ Z.dst_core (fun i => not_not.mpr (Z.dst_fixed i)) ⟨v, i⟩
  | inr v =>
    apply congrArg₂ (G.table v.val).2.2
    · apply congrArg (bits (G.table v.val).1).symm
      funext i
      apply read
      apply G.src.symm_apply_eq.mp
      exact restrict_apply ((Equiv.sumComm _ _).trans Z.srcOrder) _ Z.src_fixed Z.src_core ⟨v, i⟩
    · apply congrArg (bits (G.table v.val).2.1).symm
      funext i
      apply read
      apply G.dst.symm_apply_eq.mp
      exact restrict_apply ((Equiv.sumComm _ _).trans Z.dstOrder) _ Z.dst_fixed Z.dst_core ⟨v, i⟩

theorem reconstruct [Field F] (s : Val a) (t : Val b) :
    (Z.border.attach Z.core).eval s t = G.eval s t := by
  let _ : DecidableEq Z.joined.E := fun _ _ => Classical.propDecidable _
  let e := Z.edges.symm.arrowCongr (Equiv.refl Bool)
  unfold Diagram.eval
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  exact Fintype.prod_equiv Z.vertices _ _ (fun v => Z.vertex_join s t z v)

end Freeze
end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open scoped Classical

variable {F : Type} {a b : Wire}

structure Packets (G : Diagram F a b) (u : ℕ) where
  E : Type
  [fe : Fintype E]
  src : E → G.V
  dst : E → G.V
  bits : G.E ≃ E × Fin u
  left : ∀ e, src (bits e).1 = G.source e
  right : ∀ e, dst (bits e).1 = G.target e

instance proofInstance006_3 : ProjectionType (@Packets.fe) := @Packets.fe

private theorem bundle_fibers {E V : Type} [Fintype E] [Fintype V] [DecidableEq V] (p : E → V) (u : ℕ)
    (h : ∀ v, u ∣ Fintype.card {e // p e = v}) :
    ∃ (A : Type) (_ : Fintype A) (f : A → V) (bits : E ≃ A × Fin u),
      ∀ e, f (bits e).1 = p e := by
  choose n hn using h
  let index (v : V) : {e // p e = v} ≃ Fin (n v) × Fin u :=
    Fintype.equivOfCardEq (by simp [hn v, mul_comm])
  let A := Σ v, Fin (n v)
  let flatten : (Σ v, Fin (n v) × Fin u) ≃ A × Fin u :=
    { toFun := fun p => (⟨p.1, p.2.1⟩, p.2.2)
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv _ := rfl, right_inv _ := rfl }
  exact ⟨A, inferInstance, Sigma.fst,
    (Equiv.sigmaFiberEquiv p).symm.trans ((Equiv.sigmaCongrRight index).trans flatten),
    fun _ => rfl⟩

theorem packets_exist (G : Diagram F a b) (u : ℕ)
    (hw : ∀ v w, u ∣ Fintype.card {e // G.source e = v ∧ G.target e = w}) :
    Nonempty (Packets G u) := by
  let p (e : G.E) := (G.source e, G.target e)
  have div (q : G.V × G.V) : u ∣ Fintype.card {e // p e = q} := by
    obtain ⟨v, w⟩ := q
    simpa [p, Fintype.card_subtype] using hw v w
  obtain ⟨E, _, f, bits, hf⟩ := bundle_fibers p u div
  exact ⟨⟨E, fun e => (f e).1, fun e => (f e).2, bits,
    fun e => congrArg Prod.fst (hf e), fun e => congrArg Prod.snd (hf e)⟩⟩

namespace Freeze

variable {G : Diagram F a b} (Z : Freeze G)

def Divisible (u : ℕ) : Prop :=
  ∀ v w, ¬Z.frozen v → ¬Z.frozen w → u ∣ Fintype.card {e // G.source e = v ∧ G.target e = w}

theorem bundles {u : ℕ} (h : Z.Divisible u) : Nonempty (Packets Z.core u) := by
  let p (e : Z.Internal) := (Z.core.source e, Z.core.target e)
  have div (q : Z.Core × Z.Core) : u ∣ Fintype.card {e // p e = q} := by
    let eq : {e // p e = q} ≃ {e // G.source e = q.1.val ∧ G.target e = q.2.val} :=
      { toFun := fun e => ⟨e.val.val, congrArg (fun q => q.1.val) e.property,
          congrArg (fun q => q.2.val) e.property⟩
        invFun := fun e => ⟨⟨e.val, e.property.1.symm ▸ q.1.property,
          e.property.2.symm ▸ q.2.property⟩, Prod.ext (Subtype.ext e.property.1)
            (Subtype.ext e.property.2)⟩
        left_inv _ := rfl, right_inv _ := rfl }
    rw [Fintype.card_congr eq]
    exact h _ _ q.1.property q.2.property
  obtain ⟨E, _, f, bits, hf⟩ := bundle_fibers p u div
  exact ⟨⟨E, fun e => (f e).1, fun e => (f e).2, bits,
    fun e => congrArg Prod.fst (hf e), fun e => congrArg Prod.snd (hf e)⟩⟩

end Freeze
end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

variable {F V T : Type} {a b : Wire} {h u : ℕ}

theorem site_arity (G : Diagram F a b) (p : G.V → V) (v : V) :
    push p (fun i => (G.arity i : ℝ)) v = (exterior G p v : ℝ) +
      degree (fun e => (p (G.source e), p (G.target e))) v := by
  have arity (i : G.V) : (G.arity i : ℝ) = push G.station (fun _ => 1) i := by
    rw [← G.degree]
    simp only [push, sum_boole, Fintype.card_subtype]
  rw [show (fun i => (G.arity i : ℝ)) = push G.station (fun _ => 1) from funext arity, push_comp]
  rw [port_load, degree_sum, Nat.cast_sum]
  simp only [arityCost, Nat.cast_add, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, sum_add_distrib]
  unfold push
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  exact add_add_add_comm _ _ _ _

theorem HostNet.load_eq [Fintype T] {L : Fringe a b T} (H : HostNet F L h u) (v : H.V × Cell h) :
    H.load v.1 v.2 = push H.units.place (fun i => (H.diagram.arity i : ℝ)) v +
      L.scale * push H.park L.charge v + H.rate * H.past v := by
  let p (e : H.diagram.E) := (H.units.place (H.diagram.source e), H.units.place (H.diagram.target e))
  have deg : degree p v = degree H.pair v * u := by
    rw [← degree_bundle H.pair u v, degree_sum, degree_sum]
    exact Fintype.sum_equiv H.units.bits _ _ (fun e =>
      congrArg (arityCost v) (Prod.ext (H.units.left e) (H.units.right e)))
  unfold HostNet.load HostNet.tetherLoad
  rw [site_arity]
  change _ = (exterior H.diagram H.units.place v : ℝ) + degree p v + _ + _
  rw [deg, Nat.cast_mul]

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Freeze

open scoped Classical

variable {F : Type} {a b : Wire} {G : Diagram F a b} (Z : Freeze G)

theorem cover (t : Z.Fixed) :
    Fintype.card {q // Z.border.tensor q = t} ≤ G.arity t.val := by
  let endpt : slots Z.x ⊕ slots Z.y → G.End
    | .inl i => .inr (.inr (Z.input i).val)
    | .inr i => .inl (.inr (Z.output i).val)
  have loc q : G.station (endpt q) = (Z.border.tensor q).val := by cases q <;> rfl
  have hi : Function.Injective endpt := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (Z.input.injective (Subtype.ext (Sum.inr.inj (Sum.inr.inj h))))
    · cases h
    · cases h
    · exact congrArg Sum.inr (Z.output.injective (Subtype.ext (Sum.inr.inj (Sum.inl.inj h))))
  let f (q : {q // Z.border.tensor q = t}) : {e // G.station e = t.val} :=
    ⟨endpt q.val, (loc _).trans (congrArg Subtype.val q.property)⟩
  rw [← G.degree]
  exact Fintype.card_le_of_injective f fun _ _ h => Subtype.ext (hi (congrArg Subtype.val h))

def fringe (charge : Z.Fixed → ℝ) (hc : ∀ t, (G.arity t.val : ℝ) ≤ charge t)
    (s : ℝ) (hs : 0 < s) (hs' : s ≤ 1) : Fringe Z.x Z.y Z.Fixed where
  tensor := Z.border.tensor
  charge := charge
  cover t := by convert! (Nat.cast_le.mpr (Z.cover t)).trans (hc t) using 3
  scale := s
  pos := hs
  le := hs'

end OAI.LinearAlgebra.MatrixExponent.Packing.Freeze
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Freeze
open scoped Classical

variable {F : Type} {a b : Wire} {G : Diagram F a b} (Z : Freeze G)

structure Frame (V : Type) (h : ℕ) where
  place : G.V → V × Cell h
  frozen : V → Prop
  keep : ∀ v, frozen (place v).1 ↔ Z.frozen v
  N : V → Finset V
  C : V → Finset V
  ns : ∀ v z, z ∈ N v → v ∈ N z
  cs : ∀ v z, z ∈ C v → v ∈ C z
  sub : ∀ v, C v ⊆ N v
  group : ∀ e, (place (G.source e)).2 = (place (G.target e)).2
  edge : ∀ e : Z.Internal, (place (G.target e.val)).1 ∈ C (place (G.source e.val)).1
  full : ∀ e, (place (G.target e)).1 ∈ N (place (G.source e)).1

namespace Frame

variable {V : Type} {h u : ℕ} {Z} (H : Z.Frame V h) (hu : 0 < u) (hd : Z.Divisible u)
  (L : Fringe Z.x Z.y Z.Fixed) (hL : L.tensor = Z.border.tensor)

private theorem tether (q : slots Z.x ⊕ slots Z.y) :
    let p := H.place (portEnd Z.core q).val
    let z := H.place (Z.border.tensor q).val
    ¬H.frozen p.1 ∧ p.2 = z.2 ∧ z.1 ∈ H.N p.1 := by
  refine ⟨mt (H.keep _).mp (portEnd Z.core q).property, ?_⟩
  cases q with
  | inl i => exact ⟨H.group (Z.input i).val, H.full (Z.input i).val⟩
  | inr i => exact ⟨(H.group (Z.output i).val).symm, H.ns _ _ (H.full (Z.output i).val)⟩

variable [Fintype V]

def hostOf (r : Packets Z.core u) : HostNet F L h u := by
  let p (v : Z.Core) := H.place v.val
  have hh (e : r.E) : (p (r.src e)).2 = (p (r.dst e)).2 ∧
      (p (r.dst e)).1 ∈ H.C (p (r.src e)).1 := by
    obtain ⟨j, hj⟩ := r.bits.surjective (e, ⟨0, hu⟩)
    have hs := r.left j
    have ht := r.right j
    rw [hj] at hs ht
    rw [hs, ht]
    exact ⟨H.group j.val, H.edge j⟩
  exact {
    diagram := Z.core
    V := V
    E := r.E
    src e := (p (r.src e)).1
    dst e := (p (r.dst e)).1
    ix e := (p (r.src e)).2
    units := {
      place := p
      bits := r.bits
      left e := by rw [r.left]
      right e := by rw [(hh _).1, r.right] }
    park t := H.place t.val
    frozen := H.frozen
    N := H.N, C := H.C, ns := H.ns, cs := H.cs, sub := H.sub
    kept t := (H.keep _).mpr t.property
    core e := ⟨mt (H.keep _).mp (r.src e).property, mt (H.keep _).mp (r.dst e).property⟩
    edge e := (hh e).2
    tether q := by rw [hL]; exact H.tether q }

def host : HostNet F L h u :=
  H.hostOf hu L hL (Classical.choice (Z.bundles hd))

theorem host_load (p : V × Cell h) :
    (H.host hu hd L hL).load p.1 p.2 =
      push (fun v : Z.Core => H.place v.val) (fun v => (G.arity v.val : ℝ)) p +
        L.scale * push (fun t : Z.Fixed => H.place t.val) L.charge p :=
  by
    have ht := HostNet.load_eq (H.host hu hd L hL) p
    rw [show (H.host hu hd L hL).past p = 0 from rfl, Nat.cast_zero, mul_zero, add_zero] at ht
    exact ht

end Frame
end OAI.LinearAlgebra.MatrixExponent.Packing.Freeze
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset

def resetWeight (j : ℕ) := (2 : ℝ) ^ ((j + 7) / 8)

private theorem weight_nonneg (j : ℕ) : 0 ≤ resetWeight j := by
  unfold resetWeight
  positivity

private theorem weight_mono : Monotone resetWeight := by
  intro i j hij
  exact pow_le_pow_right₀ (by norm_num) (by omega)

private theorem weight_add (j : ℕ) : resetWeight (j + 8) = 2 * resetWeight j := by
  unfold resetWeight
  rw [show (j + 8 + 7) / 8 = (j + 7) / 8 + 1 by omega, pow_succ']

private theorem prefix_bound (k : ℕ) :
    ∑ j ∈ range k, resetWeight j ≤ 16 * resetWeight k := by
  have h : 2 * ∑ j ∈ range k, resetWeight j ≤ ∑ j ∈ range (k + 8), resetWeight j := by
    rw [Nat.add_comm k 8, sum_range_add]
    simp only [Nat.add_comm 8, weight_add, ← mul_sum]
    exact le_add_of_nonneg_left (sum_nonneg fun j _ => weight_nonneg j)
  have ht : ∑ j ∈ range 8, resetWeight (k + j) ≤ 16 * resetWeight k := by
    calc
      _ ≤ ∑ _j ∈ range 8, resetWeight (k + 8) := sum_le_sum fun j hj =>
        weight_mono (Nat.add_le_add_left (mem_range.mp hj).le k)
      _ = _ := by simp [weight_add]; ring
  rw [sum_range_add] at h
  linarith

private theorem tail_bound (k n : ℕ) :
    ∑ j ∈ range n, resetWeight (k + j) / (2 : ℝ) ^ (k + j) ≤
      (4 * resetWeight k + 2 * resetWeight (k + 1)) / (2 : ℝ) ^ k := by
  induction n generalizing k with
  | zero =>
    have := weight_nonneg k
    have := weight_nonneg (k + 1)
    simp only [range_zero, sum_empty]
    positivity
  | succ n ih =>
    rw [sum_range_succ']
    have he : (∑ j ∈ range n, resetWeight (k + (j + 1)) / (2 : ℝ) ^ (k + (j + 1))) =
        ∑ j ∈ range n, resetWeight (k + 1 + j) / (2 : ℝ) ^ (k + 1 + j) :=
      sum_congr rfl (fun j _ => by rw [show k + (j + 1) = k + 1 + j by omega])
    rw [he, Nat.add_zero]
    apply (add_le_add_left (ih (k + 1)) (resetWeight k / (2 : ℝ) ^ k)).trans
    have hu := weight_mono (show k + 1 + 1 ≤ k + 8 by omega)
    rw [weight_add] at hu
    rw [pow_succ]
    field_simp
    linarith [weight_nonneg k]

theorem resetWeight_bound (k n : ℕ) :
    ∑ j ∈ range n, resetWeight j / (2 : ℝ) ^ (max k j) ≤
      24 * resetWeight k / (2 : ℝ) ^ k := by
  calc
    _ ≤ ∑ j ∈ range (k + n), resetWeight j / (2 : ℝ) ^ (max k j) :=
      sum_le_sum_of_subset_of_nonneg (range_mono (by omega))
        (fun j _ _ => div_nonneg (weight_nonneg j) (by positivity))
    _ = (∑ j ∈ range k, resetWeight j) / (2 : ℝ) ^ k +
          ∑ j ∈ range n, resetWeight (k + j) / (2 : ℝ) ^ (k + j) := by
      rw [sum_range_add, sum_div]
      congr 1
      · apply sum_congr rfl
        intro j hj
        rw [max_eq_left (mem_range.mp hj).le]
      · simp only [max_eq_right (Nat.le_add_right k _)]
    _ ≤ 16 * resetWeight k / (2 : ℝ) ^ k +
        (4 * resetWeight k + 2 * resetWeight (k + 1)) / (2 : ℝ) ^ k := add_le_add (div_le_div_of_nonneg_right (prefix_bound k) (by positivity)) (tail_bound k n)
    _ ≤ _ := by
      have hu := weight_mono (show k + 1 ≤ k + 8 by omega)
      rw [weight_add] at hu
      rw [← add_div]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)

theorem small_resetWeight (g ε : ℝ) (hε : 0 < ε) (j : ℕ) :
    ∃ k ≥ j, 144 * resetWeight k / (2 : ℝ) ^ k + 4 * g ^ 2 / (2 : ℝ) ^ k ≤ ε := by
  obtain ⟨n, hn⟩ := exists_nat_gt ((144 + 4 * g ^ 2) / ε)
  let r := max n j
  have hN : (n : ℝ) ≤ (2 : ℝ) ^ r := by
    exact_mod_cast (le_max_left n j).trans (Nat.lt_two_pow_self (n := r)).le
  have h : 144 + 4 * g ^ 2 ≤ (2 : ℝ) ^ r * ε := (div_le_iff₀ hε).mp (hn.le.trans hN)
  refine ⟨8 * r, by dsimp [r]; omega, ?_⟩
  rw [resetWeight, show (8 * r + 7) / 8 = r by omega, ← add_div, div_le_iff₀ (by positivity)]
  have hr : 1 ≤ (2 : ℝ) ^ r := one_le_pow₀ (by norm_num)
  calc
    _ ≤ (144 + 4 * g ^ 2) * (2 : ℝ) ^ r := by
      rw [add_mul]
      exact add_le_add_right (le_mul_of_one_le_right (by positivity) hr) _
    _ ≤ ((2 : ℝ) ^ r * ε) * (2 : ℝ) ^ r := mul_le_mul_of_nonneg_right h (by positivity)
    _ = ε * (2 : ℝ) ^ (r + r) := by rw [pow_add]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by norm_num) (by omega)) hε.le

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset

variable {h : ℕ} (l : Cell h → ℝ) (π : Equiv.Perm (Cell h)) (i : ℕ)

def excess := ∑ z : Cell i, if 2 < load l π i z then load l π i z else 0

theorem overload_count :
    2 * (∑ z, if 2 < load l π i z then (1 : ℝ) else 0) ≤ excess l π i := by
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  split_ifs <;> linarith

theorem excess_variance (hm : mean l i ≤ 1) :
    excess l π i ≤ 2 * variance l π i := by
  unfold variance
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  split_ifs with hz
  · have := sq_nonneg (load l π i z - mean l i - 1)
    nlinarith
  · positivity

theorem excess_cross (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1) :
    excess l π i ≤ 2 * ∑ z, cross l π i z := by
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  split_ifs with hz
  · unfold cross
    nlinarith [diagonal_le l π i z hl]
  · exact mul_nonneg (by norm_num) (cross_nonneg l π i (fun x => (hl x).1) z)

variable {M : Type} [Fintype M] {p : M → Equiv.Perm (Cell h)} {k b : ℕ}

private theorem small_variance (hp : Mixes p) (hi : i ≤ h)
    (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / (2 : ℝ) ^ k) :
    (∑ m, variance l (p m) i) ≤ (Fintype.card M : ℝ) * (∑ x, l x) / (2 : ℝ) ^ k := by
  apply (variance_bound l i hp (fun x => (hl x).1) hi).trans
  rw [mul_div_assoc, sum_div]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro x _
  simpa [pow_two, div_eq_mul_inv] using mul_le_mul_of_nonneg_left (hl x).2 (hl x).1

def estimate (k b j : ℕ) : ℝ :=
  if b + j ≤ h then
    if j ≤ k then 2 * variance l π (b + j) else 2 * ∑ z, cross l π (b + j) z
  else 0

theorem excess_le_estimate (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / (2 : ℝ) ^ k)
    (hb : ∑ x, l x ≤ (2 : ℝ) ^ b) (j : ℕ) : excess l π (b + j) ≤ estimate l π k b j := by
  unfold estimate
  split_ifs with hd hj
  · apply excess_variance
    apply (div_le_one (by positivity : 0 < (2 : ℝ) ^ (b + j))).mpr
    exact hb.trans (pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _))
  · apply excess_cross
    exact fun x =>
      ⟨(hl x).1, (hl x).2.trans ((div_le_one (by positivity)).mpr (one_le_pow₀ (by norm_num)))⟩
  · simp [excess, load, hd]

theorem estimate_bound (hp : Mixes p)
    (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / (2 : ℝ) ^ k) (hb : ∑ x, l x ≤ (2 : ℝ) ^ b) (j : ℕ) :
    (∑ m, estimate l (p m) k b j) ≤
      2 * (Fintype.card M : ℝ) * (∑ x, l x) / (2 : ℝ) ^ (max k j) := by
  have hl₀ x := (hl x).1
  have hs : 0 ≤ ∑ x, l x := sum_nonneg fun x _ => hl₀ x
  by_cases hd : b + j ≤ h
  swap
  · simp only [estimate, ite_eq_right hd, sum_const_zero]
    positivity
  by_cases hj : j ≤ k
  · simp only [estimate, ite_eq_left hd, ite_eq_left hj]
    rw [← mul_sum, max_eq_left hj, mul_assoc, mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (small_variance l _ hp hd hl) (by norm_num)
  · simp only [estimate, ite_eq_left hd, ite_eq_right hj]
    calc
      _ ≤ 2 * ((Fintype.card M : ℝ) * ((∑ x, l x) ^ 2 / (2 : ℝ) ^ (b + j))) := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (cross_bound l _ hp hl₀ hd) (by norm_num)
      _ ≤ _ := by
        rw [max_eq_right (le_of_not_ge hj), pow_add]
        field_simp
        nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) (Fintype.card M)) hs)
          (sub_nonneg.mpr hb)]

theorem weighted_estimate (hp : Mixes p)
    (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / (2 : ℝ) ^ k) (hb : ∑ x, l x ≤ (2 : ℝ) ^ b) (n : ℕ) :
    (∑ m, ∑ j ∈ range n, resetWeight j * estimate l (p m) k b j) ≤
      (Fintype.card M : ℝ) * (48 * resetWeight k / (2 : ℝ) ^ k) * ∑ x, l x := by
  have hs : 0 ≤ ∑ x, l x := sum_nonneg fun x _ => (hl x).1
  calc
    _ ≤ ∑ j ∈ range n, 2 * (Fintype.card M : ℝ) * (∑ x, l x) *
        (resetWeight j / (2 : ℝ) ^ (max k j)) := by
      rw [sum_comm]
      apply sum_le_sum
      intro j _
      rw [← mul_sum]
      have he := mul_le_mul_of_nonneg_left (estimate_bound l hp hl hb j)
        (show 0 ≤ resetWeight j by unfold resetWeight; positivity)
      exact he.trans_eq (by ring)
    _ ≤ _ := by
      rw [← mul_sum]
      have he := mul_le_mul_of_nonneg_left (resetWeight_bound k n)
        (show 0 ≤ 2 * (Fintype.card M : ℝ) * (∑ x, l x) by positivity)
      exact he.trans_eq (by ring)

def spills (g : ℝ) := ∑ z : Cell i, if mean l i + 1 / g < load l π i z then (1 : ℝ) else 0

theorem spills_variance {g : ℝ} (hg : 0 < g) : spills l π i g ≤ g ^ 2 * variance l π i := by
  unfold variance
  rw [mul_sum]
  apply sum_le_sum
  intro z _
  split_ifs with hz
  · have hv : 1 ≤ g * (load l π i z - mean l i) := by
      rw [mul_comm]
      exact (div_le_iff₀ hg).mp (by linarith)
    rw [← mul_pow]
    exact one_le_pow₀ hv
  · positivity

theorem spill_estimate (hp : Mixes p) (hi : i ≤ h)
    (hl : ∀ x, 0 ≤ l x ∧ l x ≤ 1 / (2 : ℝ) ^ k) (g : ℝ) :
    (∑ m, g ^ 2 * variance l (p m) i) ≤
      (Fintype.card M : ℝ) * (g ^ 2 / (2 : ℝ) ^ k) * ∑ x, l x := by
  rw [← mul_sum]
  exact (mul_le_mul_of_nonneg_left (small_variance l i hp hi hl) (sq_nonneg g)).trans_eq
    (by ring)

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

variable {V A : Type} (base : V → ℕ) (ends : A → Bool → V)

def contactDepth (c : A) := max (base (ends c false)) (base (ends c true))

theorem le_contactDepth (c : A) (t : Bool) : base (ends c t) ≤ contactDepth base ends c := by
  cases t <;> simp [contactDepth]

def contactEnd (w : Σ c, Cell (contactDepth base ends c)) (t : Bool) : Σ v, Cell (base v) :=
  ⟨ends w.1 t, ancestor (le_contactDepth base ends w.1 t) w.2⟩

private theorem endpoint_sum (c : A) (t : Bool) (v : V) (z : Cell (base v)) (x : ℝ) :
    (∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩ then x else 0) =
    if ends c t = v then (2 : ℝ) ^ (contactDepth base ends c - base v) * x else 0 := by
  by_cases he : ends c t = v
  · subst v
    simp only [contactEnd, Sigma.mk.inj_iff, heq_eq_eq, true_and, ite_true]
    rw [← sum_filter, sum_const, nsmul_eq_mul, ← Fintype.card_subtype, card_prefix (le_contactDepth base ends c t) z]
    norm_cast
  · have hn (w : Cell (contactDepth base ends c)) :
        contactEnd base ends ⟨c, w⟩ t ≠ ⟨v, z⟩ := fun eq => he (congrArg Sigma.fst eq)
    simp only [hn, he, ite_false, sum_const_zero]

theorem reservation_count [Fintype A] (v : V) (z : Cell (base v)) (s : ℕ) (D : ℝ)
    (gap : ∀ c t, ends c t = v → contactDepth base ends c ≤ base v + s)
    (degree : (∑ c, ∑ t : Bool, if ends c t = v then (1 : ℝ) else 0) ≤ D) :
    (∑ c, ∑ t, ∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩ then (1 : ℝ) else 0) ≤
      D * (2 : ℝ) ^ s := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right degree (by positivity))
  simp only [sum_mul, endpoint_sum, mul_one]
  apply sum_le_sum
  intro c _
  apply sum_le_sum
  intro t _
  split_ifs with he
  · rw [one_mul]
    have := gap c t he
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  · simp

theorem reservation_bound [Fintype A] (y : A → ℝ) (v : V) (z : Cell (base v))
    (s : ℕ) (D : ℝ) (hD : 0 < D)
    (gap : ∀ c t, ends c t = v → contactDepth base ends c ≤ base v + s)
    (degree : (∑ c, ∑ t : Bool, if ends c t = v then (1 : ℝ) else 0) ≤ D)
    (mass : (∑ c, ∑ t : Bool, if ends c t = v then y c else 0) ≤ (2 : ℝ) ^ (base v)) :
    (∑ c, ∑ t, ∑ w, if contactEnd base ends ⟨c, w⟩ t = ⟨v, z⟩ then
        y c / (2 : ℝ) ^ (contactDepth base ends c) + 1 / (D * (2 : ℝ) ^ s) else 0) ≤ 2 := by
  calc
    _ ≤ ∑ c, ∑ t : Bool, ((if ends c t = v then y c else 0) / (2 : ℝ) ^ (base v) +
          (if ends c t = v then (1 : ℝ) else 0) / D) := by
      apply sum_le_sum
      intro c _
      apply sum_le_sum
      intro t _
      rw [endpoint_sum]
      by_cases hv : ends c t = v
      swap
      · simp [hv]
      have lo : base v ≤ contactDepth base ends c := hv ▸ le_contactDepth base ends c t
      have hi := gap c t hv
      have hr : (2 : ℝ) ^ (contactDepth base ends c - base v) ≤ (2 : ℝ) ^ s :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      simp only [hv, ite_true, mul_add]
      have he : (2 : ℝ) ^ (contactDepth base ends c) =
          (2 : ℝ) ^ (contactDepth base ends c - base v) * (2 : ℝ) ^ (base v) := by
        rw [← pow_add, Nat.sub_add_cancel lo]
      rw [he]
      apply add_le_add
      · field_simp
        exact le_rfl
      · field_simp
        exact hr
    _ ≤ _ := by
      simp only [sum_add_distrib, ← sum_div]
      have := (div_le_one (by positivity : 0 < (2 : ℝ) ^ (base v))).mpr mass
      have := (div_le_one hD).mpr degree
      linarith

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Packing

theorem mixer (h : ℕ) :
    ∃ (M : Type) (_ : Fintype M) (_ : Nonempty M) (π : M → Equiv.Perm (Cell h)),
      Fintype.card M ≤ 2 ^ h ∧ (∀ m, ∃ f : Cell h ≃ₗ[ZMod 2] Cell h, f.toEquiv = π m) ∧
      Mixes π := by
  classical
  by_cases hh : h = 0
  · subst h
    refine ⟨Unit, inferInstance, inferInstance, fun _ => Equiv.refl _, by simp,
      fun _ => ⟨LinearEquiv.refl _ _, rfl⟩, ?_⟩
    exact fun _ _ x y hxy => (hxy (Subsingleton.elim x y)).elim
  let E := GaloisField 2 h
  let : Fintype E := Fintype.ofFinite _
  let e : Cell h ≃ₗ[ZMod 2] E :=
    LinearEquiv.ofFinrankEq _ _ (by simp [E, GaloisField.finrank 2 hh])
  let f (m : Eˣ) : Cell h ≃ₗ[ZMod 2] Cell h :=
    e.trans (((LinearEquiv.smulOfUnit m : E ≃ₗ[E] E).restrictScalars (ZMod 2)).trans e.symm)
  have hc : Fintype.card Eˣ + 1 = 2 ^ h := by
    rw [Fintype.card_units, Nat.sub_add_cancel Fintype.card_pos, ← Fintype.card_congr e.toEquiv,
      card_cell]
  refine ⟨Eˣ, inferInstance, inferInstance, fun m => (f m).toEquiv, by omega,
    fun m => ⟨f m, rfl⟩, fun i hi x y hxy => ?_⟩
  let B := {m : Eˣ // ancestor hi (f m x) = ancestor hi (f m y)}
  let K := {x : Cell h // ancestor hi x = 0}
  let g (m : B) : K := ⟨f m.1 (x - y), by
    rw [map_sub]
    change ancestor hi (f m.1 x) - ancestor hi (f m.1 y) = 0
    exact sub_eq_zero.mpr m.2⟩
  have inj : Function.Injective g := by
    intro m n eq
    have he : e.symm (m.1.val * e (x - y)) = e.symm (n.1.val * e (x - y)) :=
      congrArg Subtype.val eq
    have hne : e (x - y) ≠ 0 := e.map_eq_zero_iff.not.mpr (sub_ne_zero.mpr hxy)
    exact Subtype.ext (Units.ext (mul_right_cancel₀ hne (e.symm.injective he)))
  have miss : (⟨0, rfl⟩ : K) ∉ Set.range g := by
    rintro ⟨m, hm⟩
    have he : f m.1 (x - y) = 0 := congrArg Subtype.val hm
    exact hxy (sub_eq_zero.mp ((f m.1).map_eq_zero_iff.mp he))
  have hsmall := (Fintype.card_lt_of_injective_of_notMem g inj miss).trans_eq (card_prefix hi 0)
  have bound : Fintype.card B * 2 ^ i ≤ Fintype.card Eˣ := by
    have := Nat.mul_lt_mul_of_pos_right hsmall (by positivity : 0 < 2 ^ i)
    rw [← pow_add, Nat.sub_add_cancel hi] at this
    omega
  rw [Finset.sum_boole, ← Fintype.card_subtype, le_div_iff₀ (by positivity)]
  exact_mod_cast bound

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Packing

variable {P U X W : Type}
  (leaf : P → X) (point : U → Bool → P) (good : U → Prop)
  (edge : U → W) (outLeaf : W → Bool → X) (cap : W → ℝ) (Y w : ℕ)

abbrev Port (x : X) :=
  Σ q : {q : W × Bool // outLeaf q.1 q.2 = x}, Fin ⌈cap q.val.1 * Y / 8⌉₊

abbrev GoodEnd (x : X) :=
  {q : {i // good i} × Bool // leaf (point q.1.val q.2) = x}

def portOf (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊)
    {x : X} (q : GoodEnd leaf point good x) : Port outLeaf cap Y x :=
  ⟨⟨(edge q.val.1.val, q.val.2), (agree _ q.val.1.property _).symm.trans q.property⟩, slot q.val.1⟩

variable [Fintype P]

structure Delivery (out : ∀ x, Port outLeaf cap Y x ↪ Fin Y) (l : P → ℝ) (u : ℝ) where
  agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t
  slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊
  terminal : P → Fin Y
  layers : X → ℕ
  config : ∀ x, Fin (layers x) → Equiv.Perm (Fin Y)
  lane : ∀ x, GoodEnd leaf point good x → Fin (layers x) × Fin w
  load : ∀ x i, push (fun p => (leaf p, terminal p)) l (x, i) * Y ≤ 3
  cost : ∀ x, (layers x : ℝ) * Y * w * u ≤ 10
  empty : ∀ x, IsEmpty (GoodEnd leaf point good x) → layers x = 0
  routes : ∀ x q, config x (lane x q).1 (terminal (point q.val.1.val q.val.2)) =
    out x (portOf leaf point good edge outLeaf cap Y agree slot q)
  input : ∀ x, Function.Injective (fun q : GoodEnd leaf point good x =>
    (terminal (point q.val.1.val q.val.2), lane x q))
  output : ∀ x, Function.Injective (fun q : GoodEnd leaf point good x =>
    (out x (portOf leaf point good edge outLeaf cap Y agree slot q), lane x q))

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Tagged
open scoped Classical

variable {a b : Wire} {k w : ℕ} {I : Type}

private def write (L : Layout a b I) (x : I → Val a) : Val b :=
  (bits b).symm fun j => bits a (x (L.positions.symm j).1) (L.positions.symm j).2

private theorem bits_write (L : Layout a b I) (x : I → Val a) (i : I) (j : slots a) :
    bits b (write L x) (L.positions (i, j)) = bits a (x i) j := by simp [write]

private theorem read_write (L : Layout a b I) (x : I → Val a) :
    L.read (write L x) = x := by
  funext i
  simp [Layout.read, bits_write]

private theorem label_read (P : Layout a (tree k a) (Fin (2 ^ k)))
    (hp : ∀ x, List.ofFn (P.read x) = flatten k x)
    (R : Layout (row k a) (tree k (row k a)) (Fin (2 ^ k)))
    (hr : ∀ x, List.ofFn (R.read x) = flatten k x) :
    ∃ addr : Fin (2 ^ k) → Val (word k), Function.Injective addr ∧
      ∀ x i, R.read (label k x) i = (addr i, P.read x i) := by
  obtain ⟨L, hL⟩ := Layout.exists_tree (word k) k
  refine ⟨L.read (indices k), List.nodup_ofFn.mp ?_, fun x i => Prod.ext ?_ ?_⟩
  · rw [hL]; exact indices_nodup k
  · have ht := label_tags k x
    rw [← hr, ← hL, List.map_ofFn] at ht
    exact congrFun (List.ofFn_injective ht) i
  · have ht := congrArg (flatten k) (label_payloads k x)
    rw [payloads, flatten_mapRows, ← hr, ← hp, List.map_ofFn] at ht
    exact congrFun (List.ofFn_injective ht) i

private theorem perm_tagged {n : ℕ} {X Y : Type} (t : Fin n → X) (ht : Function.Injective t)
    (x y : Fin n → Y) (σ : Equiv.Perm (Fin n)) :
    (List.ofFn (fun i => (t (σ.symm i), y (σ.symm i)))).Perm
      (List.ofFn (fun i => (t i, x i))) ↔ x = y := by
  constructor
  · intro hp
    funext i
    have hi : (t i, y i) ∈ List.ofFn (fun j => (t (σ.symm j), y (σ.symm j))) :=
      List.mem_ofFn.mpr ⟨σ i, by simp⟩
    obtain ⟨j, hj⟩ := List.mem_ofFn.mp (hp.subset hi)
    obtain ⟨e, he⟩ := Prod.mk.inj hj
    simpa only [ht e] using he
  · rintro rfl
    exact Equiv.Perm.ofFn_comp_perm σ.symm (fun i => (t i, x i))

theorem tag_program (F : Type) [Field F] (k w : ℕ) :
    ∃ port : Bool × (Fin (2 ^ k) × Fin w) ↪ slots (inputs k (word w)),
      ∀ σ : Equiv.Perm (Fin (2 ^ k)),
      ∃ cfg : (Fin (2 ^ k) × Fin w → Bool) → (Fin (2 ^ k) × Fin w → Bool) → Val (inputs k (word w)),
        (∀ (x y x' y' : Fin (2 ^ k) × Fin w → Bool) i,
          (∀ j : Fin (2 ^ k) × Fin w, port (false, j) = i → x j = x' j) →
          (∀ j : Fin (2 ^ k) × Fin w, port (true, σ j.1, j.2) = i → y j = y' j) →
          bits (inputs k (word w)) (cfg x y) i = bits (inputs k (word w)) (cfg x' y') i) ∧
        ∀ x y, tag F k (word w) (cfg x y) () = if x = y then 1 else 0 := by
  obtain ⟨P, hp⟩ := Layout.exists_tree (word w) k
  obtain ⟨R, hr⟩ := Layout.exists_tree (row k (word w)) k
  obtain ⟨addr, ha, hl⟩ := label_read P hp R hr
  let e : Fin w ≃ slots (word w) := Fintype.equivOfCardEq (by simp [wd_word])
  let g : Bool × (Fin (2 ^ k) × Fin w) → slots (inputs k (word w))
    | (false, i, j) => .inl (P.positions (i, e j))
    | (true, i, j) => .inr (R.positions (i, .inr (e j)))
  have hg : Function.Injective g := by
    rintro ⟨b, i, j⟩ ⟨b', i', j'⟩ he
    cases b <;> cases b' <;> simp [g] at he ⊢ <;> exact he
  refine ⟨⟨g, hg⟩, fun σ => ?_⟩
  let payload (x : Fin (2 ^ k) × Fin w → Bool) (i : Fin (2 ^ k)) :=
    (bits (word w)).symm fun j => x (i, e.symm j)
  have hinj : Function.Injective payload := by
    intro x y eq
    funext ⟨i, j⟩
    simpa [payload] using congrFun (congrArg (bits (word w)) (congrFun eq i)) (e j)
  let cfg (x y : Fin (2 ^ k) × Fin w → Bool) : Val (inputs k (word w)) :=
    (write P (payload x), write R (fun i => (addr (σ.symm i), payload y (σ.symm i))))
  refine ⟨cfg, ?_, ?_⟩
  · rintro x y x' y' (i | i) hx hy
    · obtain ⟨⟨r, j⟩, rfl⟩ := P.positions.surjective i
      change bits (tree k (word w)) (write P _) _ = bits (tree k (word w)) (write P _) _
      simp only [bits_write, payload, Equiv.apply_symm_apply]
      exact hx (r, e.symm j) (by simp [g])
    · obtain ⟨⟨r, j⟩, rfl⟩ := R.positions.surjective i
      change bits (tree k (row k (word w))) (write R _) _ = bits (tree k (row k (word w))) (write R _) _
      rw [bits_write, bits_write]
      cases j with
      | inl j => rfl
      | inr j =>
        change bits (word w) (payload y _) _ = bits (word w) (payload y' _) _
        simp only [payload, Equiv.apply_symm_apply]
        exact hy (σ.symm r, e.symm j) (by simp [g])
  · intro x y
    have he : R.read (label k (write P (payload x))) = fun i => (addr i, payload x i) := by
      funext i
      rw [hl, read_write]
    simp only [cfg, tag, permuted, ← hr, he, read_write, perm_tagged addr ha, hinj.eq_iff]

end OAI.LinearAlgebra.MatrixExponent.Packing
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {I D : Type}

theorem into_bins [Fintype I] [Fintype D] (size : I → ℕ) (cap : D → ℕ) (B : ℕ) (hsize : ∀ i, size i ≤ B) :
    ∃ p : I → Option D, (∀ i, (p i).isSome → 0 < size i) ∧
      (∀ d, (∑ i, if p i = some d then size i else 0) ≤ cap d) ∧
      min (∑ i, size i) (∑ d, cap d) ≤ (∑ i, if (p i).isSome then size i else 0) +
        B * (univ.filter fun d => 0 < cap d).card := by
  let used (p : I → Option D) d := ∑ i, if p i = some d then size i else 0
  let total (p : I → Option D) := ∑ i, if (p i).isSome then size i else 0
  let valid := univ.filter fun p : I → Option D =>
    (∀ i, (p i).isSome → 0 < size i) ∧ ∀ d, used p d ≤ cap d
  obtain ⟨p, hp, hm⟩ := valid.exists_max_image total ⟨fun _ => none, by simp [valid, used]⟩
  obtain ⟨hpos, hcap⟩ := (mem_filter.mp hp).2
  refine ⟨p, hpos, hcap, ?_⟩
  by_cases hall : ∀ i, p i = none → size i = 0
  · apply le_trans (min_le_left _ _)
    refine le_trans ?_ (Nat.le_add_right _ _)
    apply sum_le_sum
    intro i _
    cases he : p i with
    | none => simp [hall i he]
    | some d => simp
  push Not at hall
  obtain ⟨i, hi, hs⟩ := hall
  have small (d : D) : cap d ≤ used p d + B := by
    by_contra! big
    let q := Function.update p i (some d)
    have add (f : I → Option D → ℕ) (hz : f i none = 0) :
        (∑ j, f j (q j)) = (∑ j, f j (p j)) + f i (some d) := by
      rw [← sum_erase_add _ _ (mem_univ i), ← sum_erase_add _ (fun j => f j (p j)) (mem_univ i)]
      simp only [q, Function.update_self, hi, hz, add_zero]
      congr 1
      exact sum_congr rfl fun j hj => by rw [Function.update_of_ne (ne_of_mem_erase hj)]
    have hq : q ∈ valid := by
      refine mem_filter.mpr ⟨mem_univ _, ?_, ?_⟩
      · intro j hj
        by_cases he : j = i
        · simpa [he] using Nat.pos_of_ne_zero hs
        · exact hpos j (by simpa [q, he] using hj)
      · intro b
        have he : used q b = used p b + if d = b then size i else 0 := by
          simpa only [Option.some.injEq] using
            add (fun j r => if r = some b then size j else 0) (by simp)
        rw [he]
        split_ifs with eq
        · subst b
          exact (Nat.add_le_add_left (hsize i) _).trans big.le
        · simpa using hcap b
    have ht : total q = total p + size i :=
      add (fun j r => if r.isSome then size j else 0) rfl
    have := hm q hq
    omega
  have he : (∑ d, used p d) = total p := by
    unfold used total
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    cases p j <;> simp
  calc
    _ ≤ ∑ d, cap d := min_le_right _ _
    _ ≤ ∑ d, (used p d + if 0 < cap d then B else 0) := by
      apply sum_le_sum
      intro d _
      split_ifs <;> first | exact small d | omega
    _ = _ := by rw [sum_add_distrib, he, ← sum_filter, sum_const, Nat.nsmul_eq_mul, mul_comm]

theorem match_units {E : Type} [Fintype E] (src : E → I) (plan : E → Option D)
    (stock : I → D → Finset E)
    (unique : ∀ i j d c e, e ∈ stock i d → e ∈ stock j c → i = j ∧ d = c)
    (enough : ∀ i d, (univ.filter fun e => src e = i ∧ plan e = some d).card ≤
      (stock i d).card) :
    ∃ mate : {e // (plan e).isSome} ↪ E, ∀ e, ∃ d,
      plan e.val = some d ∧ mate e ∈ stock (src e.val) d := by
  let items i d := univ.filter fun e => src e = i ∧ plan e = some d
  have ex (i d) : ∃ f : E → E, (∀ e ∈ items i d, f e ∈ stock i d) ∧
      Set.InjOn f (items i d) := by
    obtain ⟨g⟩ : Nonempty (items i d ↪ stock i d) := Function.Embedding.nonempty_of_card_le
      (by simpa only [Fintype.card_coe] using enough i d)
    let f e := if he : e ∈ items i d then (g ⟨e, he⟩).val else e
    refine ⟨f, ?_, ?_⟩
    · intro e he; simp [f, he]
    · intro a ha b hb he
      simp only [mem_coe] at ha hb
      simp only [f, dite_eq_left ha, dite_eq_left hb] at he
      exact congrArg Subtype.val (g.injective (Subtype.ext he))
  choose f hm hi using ex
  let D' := {e // (plan e).isSome}
  let bin (e : D') := (plan e.val).get e.property
  have hb (e : D') : plan e.val = some (bin e) := (Option.some_get _).symm
  have he (e : D') : e.val ∈ items (src e.val) (bin e) :=
    mem_filter.mpr ⟨mem_univ _, rfl, hb e⟩
  let g (e : D') := f (src e.val) (bin e) e.val
  have hg (e : D') : g e ∈ stock (src e.val) (bin e) := hm _ _ _ (he e)
  have inj : Function.Injective g := by
    intro x y h
    obtain ⟨h₁, h₂⟩ := unique _ _ _ _ _ (hg x) (h.symm ▸ hg y)
    have hx := he x
    dsimp only [g] at h
    rw [h₁, h₂] at h hx
    exact Subtype.ext (hi _ _ hx (he y) h)
  exact ⟨⟨g, inj⟩, fun e => ⟨bin e, hb e, hg e⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Packing

open scoped Classical

abbrev Color (h : ℕ) := Cell h × ZMod 2

def thick {h} (c : Color h) (x : Cell h) : Prop :=
  (∑ i, c.1 i * x i) + c.2 = 0

private theorem thick_add {h} (c d : Color h) (x : Cell h) :
    thick (c + d) x ↔ (thick c x ↔ thick d x) := by
  have parity : ∀ u v : ZMod 2, u + v = 0 ↔ (u = 0 ↔ v = 0) := by decide
  unfold thick
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  rw [add_add_add_comm, parity]

private noncomputable def signed {h} (w : Cell h → ℝ) (c : Color h) (x : Cell h) : ℝ :=
  if thick c x then w x else -w x

private theorem cross_term {h} (w : Cell h → ℝ) {x y : Cell h} (hxy : y ≠ x) :
    ∑ c : Color h, signed w c x * signed w c y = 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  let d : Color h := (fun j => if j = i then 1 else 0, -x i)
  have hd (z : Cell h) : thick d z ↔ z i = x i := by
    simp only [thick, d, ite_mul, one_mul, zero_mul, Fintype.sum_ite_eq', ← sub_eq_add_neg, sub_eq_zero]
  have flip (c : Color h) :
      signed w (c + d) x * signed w (c + d) y = -(signed w c x * signed w c y) := by
    simp only [signed, thick_add, hd, hi, iff_true, iff_false]
    by_cases hy : thick c y <;> simp [hy]
  have he := Equiv.sum_comp (Equiv.addRight d) (fun c => signed w c x * signed w c y)
  change (∑ c, signed w (c + d) x * signed w (c + d) y) = _ at he
  simp_rw [flip, Finset.sum_neg_distrib] at he
  exact eq_zero_of_neg_eq he

private theorem second_moment {h} (w : Cell h → ℝ) :
    (∑ c : Color h, (∑ x, signed w c x) ^ 2) = ∑ _c : Color h, ∑ x, (w x) ^ 2 := by
  simp_rw [pow_two, Finset.sum_mul_sum]
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.sum_comm, Fintype.sum_eq_single x (fun y hy => cross_term w hy)]
  apply Finset.sum_congr rfl
  intro c _
  by_cases hx : thick c x <;> simp [signed, hx]

theorem coloring {P : Type} [Fintype P] {h : ℕ} (w : P → Cell h → ℝ) (B : ℝ)
    (hw : ∀ p x, 0 ≤ w p x ∧ w p x ≤ B) :
    ∃ c : Color h, (∑ p, |∑ x, if thick c x then w p x else -w p x|) ^ 2 ≤
      B * Fintype.card P * (∑ p, ∑ x, w p x) := by
  have he : (∑ c : Color h, ∑ p, (∑ x, signed (w p) c x) ^ 2) =
      ∑ _c : Color h, ∑ p, ∑ x, (w p x) ^ 2 := by
    rw [Finset.sum_comm]
    simp_rw [second_moment]
    rw [Finset.sum_comm]
  obtain ⟨c, _, hc⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty he.le
  have hb : (∑ p, ∑ x, (w p x) ^ 2) ≤ B * ∑ p, ∑ x, w p x := by
    simp_rw [Finset.mul_sum, pow_two]
    exact Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun x _ =>
      mul_le_mul_of_nonneg_right (hw p x).2 (hw p x).1
  refine ⟨c, ?_⟩
  calc
    _ ≤ (Fintype.card P : ℝ) * ∑ p, |∑ x, signed (w p) c x|^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ (Fintype.card P : ℝ) * (B * ∑ p, ∑ x, w p x) := by
      simp_rw [sq_abs]
      exact mul_le_mul_of_nonneg_left (hc.trans hb) (Nat.cast_nonneg _)
    _ = _ := by ac_rfl

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open Finset
open scoped Classical

variable {E P : Type} {h : ℕ}

structure Matching (src dst : E → P) (ix : E → Cell h) where
  color : Color h
  plan : P → Cell h → Option P
  thin : ∀ p x, (plan p x).isSome → ¬thick color x
  used : ∀ p x, (plan p x).isSome → ∃ e, src e = p ∧ ix e = x
  mate : {e // (plan (src e) (ix e)).isSome} ↪ E
  spec : ∀ e, thick color (ix (mate e)) ∧ src (mate e) = src e.val ∧
    plan (src e.val) (ix e.val) = some (dst (mate e))

def Matching.count [Fintype E] {src dst : E → P} {ix : E → Cell h} (m : Matching src dst ix) :=
  (univ.filter fun e => (m.plan (src e) (ix e)).isSome).card

private theorem count_if {I : Type} [Fintype I] [DecidableEq I] (s : Finset E) (f : E → I) (p : I → Prop) [DecidablePred p] :
    (∑ i, if p i then (s.filter fun e => f e = i).card else 0) =
      (s.filter fun e => p (f e)).card := by
  rw [← sum_filter, sum_card_fiberwise_eq_card_filter s _ f]
  simp

private theorem count_all {I : Type} [Fintype I] [DecidableEq I] (s : Finset E) (f : E → I) :
    ∑ i, (s.filter fun e => f e = i).card = s.card := by
  simpa using count_if s f (fun _ => True)

variable [Fintype E] [Fintype P] (src dst : E → P) (ix : E → Cell h)

private def out (p : P) := univ.filter fun e => src e = p
private def units (p : P) (x : Cell h) := ((out src p).filter fun e => ix e = x).card

private theorem match_color (b K : ℕ) (c : Color h)
    (hs : ∀ p x, units src ix p x ≤ b)
    (hd : ∀ p, ((out src p).image dst).card ≤ K) :
    ∃ m : Matching src dst ix, (∑ p,
      min (∑ x, if thick c x then 0 else units src ix p x)
          (∑ x, if thick c x then units src ix p x else 0)) ≤
      m.count + b * K * Fintype.card P := by
  let size p x := if thick c x then 0 else units src ix p x
  let thickOut p := (out src p).filter fun e => thick c (ix e)
  let stock p d := (thickOut p).filter fun e => dst e = d
  let cap p d := (stock p d).card
  have hsize p x : size p x ≤ b := by unfold size; split_ifs <;> simp [hs]
  choose plan hpos hcap htotal using fun p => into_bins (size p) (cap p) b (hsize p)
  have thin p x (hx : (plan p x).isSome) : ¬thick c x := by
    intro h
    simpa [size, h] using hpos p x hx
  have used p x (hx : (plan p x).isSome) : ∃ e, src e = p ∧ ix e = x := by
    have hn := hpos p x hx
    simp only [size, ite_eq_right (thin p x hx), units, card_pos] at hn
    obtain ⟨e, he⟩ := hn
    exact ⟨e, by simpa [out] using he⟩
  let sel e := plan (src e) (ix e)
  have count p (r : Option P → Prop) [DecidablePred r] (hr : ¬ r none) :
      (∑ x, if r (plan p x) then size p x else 0) =
        (univ.filter fun e => src e = p ∧ r (sel e)).card := by
    trans ∑ x, if r (plan p x) then units src ix p x else 0
    · apply sum_congr rfl
      intro x _
      cases ht : plan p x with
      | none => simp [hr]
      | some d => rw [show size p x = units src ix p x by simp [size, thin p x (by simp [ht])]]
    · rw [show units src ix p = fun x => ((out src p).filter fun e => ix e = x).card from rfl,
        count_if (out src p) ix (fun x => r (plan p x))]
      congr 1
      ext e
      simp only [out, sel, mem_filter, mem_univ, true_and]
      by_cases hp : src e = p <;> simp [hp]
  have mem p d e : e ∈ stock p d ↔ src e = p ∧ thick c (ix e) ∧ dst e = d := by
    simp [stock, thickOut, out, and_assoc]
  obtain ⟨mate, hm⟩ := match_units src sel stock
    (fun i j d t e h h' => by
      rw [mem] at h h'
      exact ⟨h.1.symm.trans h'.1, h.2.2.symm.trans h'.2.2⟩)
    (fun p d => by rw [← count p (· = some d) (by simp)]; exact hcap p d)
  let m : Matching src dst ix := ⟨c, plan, thin, used, mate, fun e => by
    obtain ⟨d, he, hf⟩ := hm e
    rw [mem] at hf
    exact ⟨hf.2.1, hf.1, hf.2.2.symm ▸ he⟩⟩
  refine ⟨m, ?_⟩
  let selected := univ.filter fun e => (sel e).isSome
  have each (p : P) :
      min (∑ x, size p x) (∑ x, if thick c x then units src ix p x else 0) ≤
        (selected.filter fun e => src e = p).card + b * K := by
    have thickSum : (∑ x, if thick c x then units src ix p x else 0) = ∑ d, cap p d :=
      (count_if (out src p) ix (thick c)).trans (count_all (thickOut p) dst).symm
    have bins : (univ.filter fun d => 0 < cap p d).card ≤ K := by
      apply le_trans _ (hd p)
      apply card_le_card
      intro d hx
      obtain ⟨e, he⟩ := card_pos.mp (mem_filter.mp hx).2
      exact mem_image.mpr ⟨e, (mem_filter.mp (mem_filter.mp he).1).1, (mem_filter.mp he).2⟩
    rw [thickSum]
    apply (htotal p).trans
    rw [count p (fun r => r.isSome) (by simp)]
    simpa only [selected, filter_filter, and_comm] using
      Nat.add_le_add_left (Nat.mul_le_mul_left b bins) (selected.filter fun e => src e = p).card
  have all := sum_le_sum (s := univ) (fun p _ => each p)
  rw [sum_add_distrib, count_all selected src, sum_const, card_univ, Nat.nsmul_eq_mul,
    mul_comm (Fintype.card P)] at all
  exact all

omit [Fintype P] in
private theorem color_counts (p : P) (c : Color h) :
    min (∑ x, if thick c x then 0 else units src ix p x)
      (∑ x, if thick c x then units src ix p x else 0) =
    min (univ.filter fun e => src e = p ∧ ¬thick c (ix e)).card
      (univ.filter fun e => src e = p ∧ thick c (ix e)).card := by
  apply congrArg₂ min
  · simpa only [ite_not, units, out, filter_filter] using
      count_if (out src p) ix (fun x => ¬thick c x)
  · simpa only [units, out, filter_filter] using count_if (out src p) ix (thick c)

theorem subround_of_matching (u B : ℝ) (K : ℕ) (hu : 0 < u) (hB : 0 ≤ B)
    (hs : ∀ p x, u * (univ.filter fun e => src e = p ∧ ix e = x).card ≤ B)
    (good : Matching src dst ix → Prop)
    (make : ∀ (c : Color h) (b : ℕ),
      (∀ p x, (univ.filter fun e => src e = p ∧ ix e = x).card ≤ b) →
      ∃ m : Matching src dst ix, good m ∧
        (∑ p, min (univ.filter fun e => src e = p ∧ ¬thick c (ix e)).card
          (univ.filter fun e => src e = p ∧ thick c (ix e)).card) ≤
          m.count + b * K * Fintype.card P) :
    ∃ m : Matching src dst ix, good m ∧
      u * Fintype.card E * (3 / 8) ≤ u * m.count + B * (K + 1) * Fintype.card P := by
  let b := ⌊B / u⌋₊
  let w p x := u * (units src ix p x : ℝ)
  have hw p x : 0 ≤ w p x ∧ w p x ≤ B :=
    ⟨mul_nonneg hu.le (Nat.cast_nonneg _), by simpa [w, units, out, filter_filter] using hs p x⟩
  have hb : u * b ≤ B := by
    rw [mul_comm, ← le_div_iff₀ hu]
    exact Nat.floor_le (div_nonneg hB hu.le)
  have hb' p x : units src ix p x ≤ b :=
    Nat.le_floor ((le_div_iff₀ hu).mpr (by simpa only [mul_comm, w] using (hw p x).2))
  have htotal : (∑ p, ∑ x, w p x) = u * Fintype.card E := by
    have h p : ∑ x, units src ix p x = (out src p).card := count_all _ _
    simp only [w, ← mul_sum, ← Nat.cast_sum, h, out]
    exact congrArg (fun n : ℕ => u * (n : ℝ)) (count_all univ src)
  obtain ⟨c, hc⟩ := coloring w B hw
  obtain ⟨m, hg, hm⟩ := make c b (by simpa only [units, out, filter_filter] using hb')
  simp_rw [← color_counts] at hm
  let err p := ∑ x, if thick c x then w p x else -w p x
  let left p := ∑ x, if thick c x then 0 else units src ix p x
  let right p := ∑ x, if thick c x then units src ix p x else 0
  have he p : ∑ x, w p x ≤ 2 * u * (min (left p) (right p) : ℕ) + |err p| := by
    have hh p : (∑ x, w p x) + err p = 2 * u * right p := by
      simp only [err, right, Nat.cast_sum, ← sum_add_distrib, mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases h : thick c x <;> simp [w, h]
      ring
    have hl p : (∑ x, w p x) - err p = 2 * u * left p := by
      simp only [err, left, Nat.cast_sum, ← sum_sub_distrib, mul_sum]
      apply sum_congr rfl
      intro x _
      by_cases h : thick c x <;> simp [w, h]
      ring
    rcases le_total (left p) (right p) with h | h
    · rw [min_eq_left h, ← hl]
      linarith only [le_abs_self (err p)]
    · rw [min_eq_right h, ← hh]
      linarith only [neg_le_abs (err p)]
  have he' := sum_le_sum (s := univ) fun p _ => he p
  rw [htotal, sum_add_distrib, ← mul_sum, ← Nat.cast_sum] at he'
  have hm' : ((∑ p, min (left p) (right p) : ℕ) : ℝ) ≤
      m.count + (b : ℝ) * K * Fintype.card P := by exact_mod_cast hm
  have h' : (∑ p, |err p|) ≤ u * Fintype.card E / 4 + B * Fintype.card P := by
    rw [htotal] at hc
    change (∑ p, |err p|) ^ 2 ≤ _ at hc
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith only [hc, sq_nonneg (u * Fintype.card E / 4 - B * Fintype.card P)]
  refine ⟨m, hg, ?_⟩
  linarith only [he', h', mul_le_mul_of_nonneg_left hm' hu.le,
    mul_le_mul_of_nonneg_right hb (show 0 ≤ (K : ℝ) * Fintype.card P by positivity),
    show 0 ≤ B * Fintype.card P by positivity]

theorem subround (u B : ℝ) (K : ℕ) (hu : 0 < u) (hB : 0 ≤ B)
    (hs : ∀ p x, u * (univ.filter fun e => src e = p ∧ ix e = x).card ≤ B)
    (hd : ∀ p, ((univ.filter fun e => src e = p).image dst).card ≤ K) :
    ∃ m : Matching src dst ix,
      u * Fintype.card E * (3 / 8) ≤ u * m.count + B * (K + 1) * Fintype.card P := by
  obtain ⟨m, _, hm⟩ := subround_of_matching src dst ix u B K hu hB hs (fun _ => True) (by
    intro c b hb
    obtain ⟨m, hm⟩ := match_color src dst ix b K c (by simpa only [units, out, filter_filter] using hb) hd
    simp_rw [color_counts] at hm
    exact ⟨m, trivial, hm⟩)
  exact ⟨m, hm⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

abbrev Site (V : Type) (h : ℕ) := V × (Σ d : Fin (h + 1), Cell d.val)

variable {V : Type} {h : ℕ}

namespace Site

def depth (p : Site V h) := p.2.1.val

theorem depth_le (p : Site V h) : p.depth ≤ h := Nat.lt_succ_iff.mp p.2.1.isLt

def contains (p : Site V h) (x : Cell h) : Prop := ancestor p.depth_le x = p.2.2

end Site

variable [Fintype V]

def near (N : V → Finset V) (D : ℕ) (p : Site V h) : Finset (Site V h) :=
  insert p (univ.filter fun q =>
    q.1 ∈ N p.1 ∧ (∃ x, p.contains x ∧ q.contains x) ∧
    p.depth ≤ q.depth + 64 * Nat.clog 2 (2 * D) ∧
    q.depth ≤ p.depth + 64 * Nat.clog 2 (2 * D))

theorem mem_near (N : V → Finset V) (D : ℕ) (p q : Site V h) :
    q ∈ near N D p ↔ q = p ∨
    q.1 ∈ N p.1 ∧ (∃ x, p.contains x ∧ q.contains x) ∧
    p.depth ≤ q.depth + 64 * Nat.clog 2 (2 * D) ∧
    q.depth ≤ p.depth + 64 * Nat.clog 2 (2 * D) := by simp [near]

@[simp] theorem near_self (N : V → Finset V) (D : ℕ) (p : Site V h) :
    p ∈ near N D p := (mem_near _ _ _ _).mpr (.inl rfl)

theorem near_symm {N : V → Finset V} (sym : ∀ v u, u ∈ N v → v ∈ N u)
    (D : ℕ) (p q : Site V h) (hq : q ∈ near N D p) : p ∈ near N D q := by
  rw [mem_near] at hq ⊢
  rcases hq with rfl | ⟨hn, ⟨x, hp, hq⟩, h₁, h₂⟩
  · exact .inl rfl
  · exact .inr ⟨sym _ _ hn, ⟨x, hq, hp⟩, h₂, h₁⟩

theorem near_mono {C N : V → Finset V} (sub : ∀ v, C v ⊆ N v)
    {Δ D : ℕ} (hle : Δ ≤ D) (p : Site V h) : near C Δ p ⊆ near N D p := by
  intro q hq
  rw [mem_near] at hq ⊢
  rcases hq with rfl | ⟨hn, hp, h₁, h₂⟩
  · exact .inl rfl
  · have hm := Nat.clog_mono_right 2 (Nat.mul_le_mul_left 2 hle)
    exact .inr ⟨sub _ hn, hp, by omega, by omega⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

theorem Site.card (V : Type) [Fintype V] (h : ℕ) :
    Fintype.card (Site V h) ≤ 2 * 2 ^ h * Fintype.card V := by
  have H (n : ℕ) : (∑ i : Fin n, 2 ^ i.val) < 2 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Fin.sum_univ_castSucc, pow_succ]
      simp only [Fin.val_castSucc, Fin.val_last]
      omega
  rw [Fintype.card_prod, Fintype.card_sigma, mul_comm (Fintype.card V)]
  simp_rw [card_cell]
  apply Nat.mul_le_mul_right
  simpa only [pow_succ'] using (H (h + 1)).le

variable {V : Type} [Fintype V] {h : ℕ}

private theorem near_card_raw (N : V → Finset V) (D : ℕ) (p : Site V h) :
    let s := 64 * Nat.clog 2 (2 * D)
    (near N D p).card ≤ ((N p.1).card + 1) * ((2 * s + 1) * 2 ^ s) := by
  intro s
  have facts (q : Site V h) (hq : q ∈ near N D p) :
      q.1 ∈ insert p.1 (N p.1) ∧ p.depth ≤ q.depth + s ∧ q.depth ≤ p.depth + s ∧
      ∀ (i : Fin q.depth) (hi : i.val < p.depth), q.2.2 i = p.2.2 ⟨i.val, hi⟩ := by
    rcases (mem_near N D p q).mp hq with rfl | ⟨hn, ⟨x, hp, hq⟩, h₁, h₂⟩
    · exact ⟨mem_insert_self _ _, by omega, by omega, fun _ _ => rfl⟩
    · exact ⟨mem_insert_of_mem hn, h₁, h₂, fun i hi =>
        (congrFun hq i).symm.trans (congrFun hp ⟨i.val, hi⟩)⟩
  let extra (q : Site V h) : Cell s := fun i =>
    if hi : p.depth + i.val < q.depth then q.2.2 ⟨p.depth + i.val, hi⟩ else 0
  let code (q : near N D p) : ↥(insert p.1 (N p.1)) × Fin (2 * s + 1) × Cell s :=
    (⟨q.val.1, (facts _ q.property).1⟩, ⟨q.val.depth + s - p.depth, by
      have := (facts _ q.property).2.2.1
      omega⟩, extra q.val)
  have inj : Function.Injective code := by
    rintro ⟨⟨v, d, a⟩, ha⟩ ⟨⟨w, e, b⟩, hb⟩ he
    have hv : v = w := congrArg (fun z => z.1.val) he
    subst w
    obtain ⟨_, ha₁, ha₂, ha₃⟩ := facts _ ha
    obtain ⟨_, hb₁, _, hb₃⟩ := facts _ hb
    change p.depth ≤ d.val + s at ha₁
    change p.depth ≤ e.val + s at hb₁
    change d.val ≤ p.depth + s at ha₂
    have hval : d.val + s - p.depth = e.val + s - p.depth :=
      congrArg (fun z => z.2.1.val) he
    have heq : d = e := Fin.ext (by omega)
    subst e
    have hx : extra (v, ⟨d, a⟩) = extra (v, ⟨d, b⟩) := congrArg (fun z => z.2.2) he
    have hab : a = b := by
      funext i
      by_cases hi : i.val < p.depth
      · exact (ha₃ i hi).trans (hb₃ i hi).symm
      · have hj : p.depth + (i.val - p.depth) = i.val := by omega
        have hz := congrFun hx ⟨i.val - p.depth, by omega⟩
        unfold Site.depth at hj
        simpa [extra, Site.depth, hj, i.isLt] using hz
    subst b
    rfl
  have H := Fintype.card_le_of_injective code inj
  simp only [Fintype.card_coe, Fintype.card_prod, Fintype.card_fin, card_cell] at H
  exact H.trans (Nat.mul_le_mul_right _ (card_insert_le _ _))

theorem near_card (N : V → Finset V) (D : ℕ) (hD : 0 < D)
    (deg : ∀ v, (N v).card ≤ D) (p : Site V h) :
    (near N D p).card ≤ (4 * D) ^ 300 := by
  let n := Nat.clog 2 (2 * D)
  let s := 64 * n
  have hn : 1 ≤ n := Nat.clog_pos (by decide) (by omega)
  have hpred : 2 ^ (n - 1) < 2 * D := Nat.pow_pred_clog_lt_self 2 (by omega)
  have hpow : 2 ^ n ≤ 4 * D := by
    rw [← Nat.sub_add_cancel hn, pow_succ]
    omega
  have hextra : 2 ^ s ≤ (4 * D) ^ 64 := by
    rw [show s = n * 64 by exact Nat.mul_comm _ _, pow_mul]
    exact Nat.pow_le_pow_left hpow _
  have hdepth : 2 * s + 1 ≤ (4 * D) ^ 128 := calc
    _ ≤ 2 ^ (2 * s) := Nat.lt_pow_self (by decide)
    _ = (2 ^ s) ^ 2 := by rw [Nat.mul_comm 2 s, pow_mul]
    _ ≤ ((4 * D) ^ 64) ^ 2 := Nat.pow_le_pow_left hextra _
    _ = _ := by rw [← pow_mul]
  have hbase : (N p.1).card + 1 ≤ 4 * D := by have := deg p.1; omega
  calc
    _ ≤ ((N p.1).card + 1) * ((2 * s + 1) * 2 ^ s) := near_card_raw N D p
    _ ≤ 4 * D * ((4 * D) ^ 128 * (4 * D) ^ 64) := Nat.mul_le_mul hbase (Nat.mul_le_mul hdepth hextra)
    _ = (4 * D) ^ 193 := by rw [← pow_add, ← pow_succ']
    _ ≤ _ := Nat.pow_le_pow_right (by omega) (by decide)

end OAI.LinearAlgebra.MatrixExponent.Packing
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Packing

variable {h : ℕ} {V A : Type}

def suffix (a : ℕ) (x : Cell h) : Cell (h - a) :=
  fun i => x ⟨a + i, by have := i.isLt; omega⟩

def Site.drop (a : ℕ) (p : Site V h) : Site V (h - a) :=
  (p.1, ⟨⟨p.depth - a, by have := p.depth_le; omega⟩, suffix a p.2.2⟩)

def relBase (a : ℕ) (base : V → ℕ) (v : V) := base v - a

theorem relHi (a : ℕ) {base : V → ℕ} (hb : ∀ v, base v ≤ h) (v : V) :
    relBase a base v ≤ h - a := Nat.sub_le_sub_right (hb v) a

theorem relDepth (a : ℕ) (base : V → ℕ) (ends : A → Bool → V) (c : A) :
    contactDepth (relBase a base) ends c = contactDepth base ends c - a := by
  unfold contactDepth relBase
  omega

variable {base : V → ℕ} {ends : A → Bool → V}

def dropContact (a : ℕ) (z : Σ c, Cell (contactDepth base ends c)) :
    Σ c, Cell (contactDepth (relBase a base) ends c) :=
  ⟨z.1, fun i => suffix a z.2 (Fin.cast (relDepth a base ends z.1) i)⟩

theorem dropContact_inj (a : ℕ) (lo : ∀ v, a ≤ base v) (t : Bool)
    {x y : Σ c, Cell (contactDepth base ends c)}
    (hr : dropContact a x = dropContact a y)
    (he : contactEnd base ends x t = contactEnd base ends y t) : x = y := by
  rcases x with ⟨b, x⟩
  rcases y with ⟨c, y⟩
  have eq : b = c := congrArg Sigma.fst hr
  subst c
  have hs := eq_of_heq (Sigma.mk.inj hr).2
  have hp := eq_of_heq (Sigma.mk.inj he).2
  congr 1
  funext i
  by_cases hi : i.val < a
  · exact congrFun hp ⟨i, hi.trans_le (lo _)⟩
  · have hd : i.val - a < contactDepth (relBase a base) ends b := by rw [relDepth]; omega
    have ht := congrFun hs ⟨i.val - a, hd⟩
    simpa [suffix, Nat.add_sub_of_le (Nat.le_of_not_gt hi)] using ht

theorem Site.drop_contains {p : Site V h} {x : Cell h} (a : ℕ) (hx : p.contains x) :
    (p.drop a).contains (suffix a x) :=
  congrArg (suffix a) hx

theorem drop_near [Fintype V] {N : V → Finset V} {D : ℕ} {p q : Site V h}
    (a : ℕ) (hp : q ∈ near N D p) : q.drop a ∈ near N D (p.drop a) := by
  rw [mem_near] at hp ⊢
  rcases hp with rfl | ⟨hn, ⟨x, hx, hy⟩, hp, hq⟩
  · exact .inl rfl
  · have hd (s : Site V h) : (s.drop a).depth = s.depth - a := rfl
    exact .inr ⟨hn, ⟨_, Site.drop_contains a hx, Site.drop_contains a hy⟩,
      by rw [hd, hd]; omega, by rw [hd, hd]; omega⟩

theorem Site.drop_injective {p q : Site V h} (a : ℕ) (hp : a ≤ p.depth) (hq : a ≤ q.depth)
    (e : ancestor hp p.2.2 = ancestor hq q.2.2) (hh : p.drop a = q.drop a) : p = q := by
  have hv : p.1 = q.1 := congrArg (fun z : Site V (h - a) => z.1) hh
  have hd : p.depth - a = q.depth - a := congrArg (fun z : Site V (h - a) => z.depth) hh
  have hd' : p.depth = q.depth := by omega
  obtain ⟨v, ⟨i, x⟩⟩ := p
  obtain ⟨w, ⟨j, y⟩⟩ := q
  have h₁ : v = w := hv
  have h₂ : i = j := Fin.ext hd'
  subst w j
  have hs : suffix a x = suffix a y := eq_of_heq (Sigma.mk.inj (congrArg Prod.snd hh)).2
  suffices x = y by subst y; rfl
  funext k
  by_cases hk : k.val < a
  · exact congrFun e ⟨k, hk⟩
  · have ht := congrFun hs ⟨k.val - a, by have := k.isLt; omega⟩
    simpa [suffix, Nat.add_sub_of_le (Nat.le_of_not_gt hk)] using ht

end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V : Type} [Fintype V] {h : ℕ}

def coreBins (Δ : ℕ) := Δ * 2 ^ (64 * Nat.clog 2 (2 * Δ))

structure Grouping (N C : V → Finset V) (Δ D k : ℕ) (B : ℝ) (l : V → Cell h → ℝ) where
  π : Cell h ≃ₗ[ZMod 2] Cell h
  parts : V → Finset (Σ i, Cell i)
  label : V → Cell h → Σ i, Cell i
  total : (∑ v, ((parts v).card : ℝ)) ≤
    Fintype.card V + 16 * (∑ v, ∑ x, l v x) / ((2 : ℝ) ^ k * B)
  mem : ∀ v x, label v x ∈ parts v
  part : ∀ v c, c ∈ parts v →
    c.1 ≤ h - k ∧ (∃ hi : c.1 ≤ h, ∀ x, label v x = c ↔ ancestor hi (π x) = c.2) ∧
    2 ^ k ≤ (univ.filter fun x => label v x = c).card ∧
    (∑ x, if label v x = c then l v x else 0) ≤ (2 : ℝ) ^ k * B
  edge : ∀ v u, u ∈ N v → ∀ x, (label u x).1 ≤ (label v x).1 +
    64 * Nat.clog 2 (2 * if u ∈ C v then Δ else D)
  bins : ∀ v c, c ∈ parts v →
    (∑ u ∈ C v, ((univ.filter fun x => label v x = c).image (label u)).card) ≤ coreBins Δ

namespace Grouping
variable {N C : V → Finset V} {Δ D k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l)

abbrev Colony := Σ v, ↥(g.parts v)

def loc (v : V) (x : Cell h) : g.Colony := ⟨v, g.label v x, g.mem v x⟩

def ends {E : Type} (src : E → V) (ix : E → Cell h) (e : E) : g.Colony :=
  g.loc (src e) (ix e)

end Grouping
end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {E P V : Type} [Fintype V] {h : ℕ}

abbrev Matching.items {src dst : E → P} {ix : E → Cell h} (m : Matching src dst ix) :=
  {e // (m.plan (src e) (ix e)).isSome}

namespace Grouping

variable {N C : V → Finset V} {Δ D k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l)

def site (p : g.Colony) : Site V h :=
  (p.1, ⟨⟨p.2.val.1, by have := (g.part p.1 p.2.val p.2.property).1; omega⟩, p.2.val.2⟩)

theorem site_injective : Function.Injective g.site := by
  rintro ⟨v, p⟩ ⟨w, q⟩ he
  have : v = w := congrArg Prod.fst he
  subst w
  have : p.val = q.val := congrArg
    (fun z : Site V h => (⟨z.2.1.val, z.2.2⟩ : Σ i, Cell i)) he
  rw [Subtype.ext this]

def here (v : V) (x : Cell h) := g.site (g.loc v x)

theorem here_contains (v : V) (x : Cell h) : (g.here v x).contains (g.π x) := by
  obtain ⟨_, he⟩ := (g.part _ _ (g.mem v x)).2.1
  exact (he x).mp rfl

theorem here_core (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    {v w : V} (hw : w ∈ C v) (x : Cell h) : g.here w x ∈ near C Δ (g.here v x) := by
  have hv := cs _ _ hw
  refine (mem_near _ _ _ _).mpr (.inr ⟨hw, ⟨_, g.here_contains v x, g.here_contains w x⟩,
    ?_, ?_⟩)
  · simpa only [ite_eq_left hv, here, site, loc, Site.depth] using g.edge w v (sub w hv) x
  · simpa only [ite_eq_left hw, here, site, loc, Site.depth] using g.edge v w (sub v hw) x

theorem here_full (ns : ∀ v w, w ∈ N v → v ∈ N w) (le : Δ ≤ D)
    {v w : V} (hw : w ∈ N v) (x : Cell h) : g.here w x ∈ near N D (g.here v x) := by
  have edge (v w : V) (hw : w ∈ N v) :
      (g.here w x).depth ≤ (g.here v x).depth + 64 * Nat.clog 2 (2 * D) := by
    refine (g.edge v w hw x).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ ?_) _)
    apply Nat.clog_mono_right
    split_ifs <;> omega
  exact (mem_near _ _ _ _).mpr (.inr ⟨hw, ⟨_, g.here_contains v x, g.here_contains w x⟩,
    edge _ _ (ns _ _ hw), edge _ _ hw⟩)

variable {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

def route (col : Bool) (v : V) (x : Cell h) : Site V h :=
  if col then g.site ((m.plan (g.loc v x) x).getD (g.loc v x)) else g.here v x

theorem route_thick (col : Bool) (v : V) (x : Cell h) (hx : thick m.color x) :
    g.route m col v x = g.here v x := by
  cases hp : m.plan (g.loc v x) x with
  | none => simp [route, hp, here]
  | some _ => exact (m.thin (g.loc v x) x (by simp [hp]) hx).elim

theorem route_thin (col : Bool) (e : m.items) :
    g.route m col (src e.val) (ix e.val) =
      if col then g.here (dst (m.mate e)) (ix (m.mate e))
        else g.here (src (m.mate e)) (ix (m.mate e)) := by
  obtain ⟨_, hs, ht⟩ := m.spec e
  cases col
  · exact congrArg g.site hs.symm
  · change g.site ((m.plan (g.ends src ix e.val) (ix e.val)).getD _) = _
    rw [ht]
    rfl

theorem route_cases (col : Bool) (v : V) (x : Cell h) :
    g.route m col v x = g.here v x ∨
      ∃ e : m.items, src e.val = v ∧ ix e.val = x ∧
        g.here (src (m.mate e)) (ix (m.mate e)) = g.here v x ∧
        g.route m col v x = g.here (dst (m.mate e)) (ix (m.mate e)) := by
  cases col
  · exact .inl rfl
  cases hp : m.plan (g.loc v x) x with
  | none => exact .inl (by simp [route, hp, here])
  | some p =>
    have hh : (m.plan (g.loc v x) x).isSome := by simp [hp]
    obtain ⟨e, he, hi⟩ := m.used _ _ hh
    have hs : src e = v := congrArg Sigma.fst he
    let i : m.items := ⟨e, by rw [he, hi]; exact hh⟩
    exact .inr ⟨i, hs, hi, congrArg g.site ((m.spec i).2.1.trans he),
      by simpa [i, hs, hi] using g.route_thin m true i⟩

theorem route_near (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (col : Bool) (v : V) (x : Cell h) :
    g.route m col v x ∈ near C Δ (g.here v x) := by
  rcases g.route_cases m col v x with he | ⟨e, _, _, hs, ht⟩
  · rw [he]; exact near_self _ _ _
  · rw [ht, ← hs]; exact g.here_core cs sub (hedge _) _

end Grouping
end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Grouping
open Finset
open scoped Classical

variable {E V : Type} [Fintype V] {h : ℕ}
  {N C : V → Finset V} {Δ D k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l)

theorem here_load (hB : 0 ≤ B) (z : Site V h) :
    (∑ t : V × Cell h, if g.here t.1 t.2 = z then l t.1 t.2 else 0) ≤ (2 : ℝ) ^ k * B := by
  by_cases hz : ∃ p, g.site p = z
  · obtain ⟨⟨v, c, hc⟩, rfl⟩ := hz
    rw [Fintype.sum_prod_type, Fintype.sum_eq_single v]
    · have eq (x : Cell h) : g.here v x = g.site ⟨v, c, hc⟩ ↔ g.label v x = c := by
        simp [here, g.site_injective.eq_iff, loc]
      simp_rw [eq]
      exact (g.part v c hc).2.2.2
    · intro w hw
      apply sum_eq_zero
      intro x _
      exact ite_eq_right (fun he => hw (congrArg Prod.fst he))
  · have hn (t : V × Cell h) : g.here t.1 t.2 ≠ z := fun he => hz ⟨g.loc _ _, he⟩
    simp_rw [ite_eq_right (hn _), sum_const_zero]
    exact mul_nonneg (by positivity) hB

variable {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)

theorem route_load (cs : ∀ v w, w ∈ C v → v ∈ C w) (sub : ∀ v, C v ⊆ N v)
    (hedge : ∀ e, dst e ∈ C (src e)) (hl : ∀ v x, 0 ≤ l v x) (hB : 0 ≤ B)
    (col : Bool) (z : Site V h) :
    (∑ t : V × Cell h, if g.route m col t.1 t.2 = z then l t.1 t.2 else 0) ≤
      (near C Δ z).card * ((2 : ℝ) ^ k * B) := by
  calc
    _ ≤ ∑ t : V × Cell h, ∑ a ∈ near C Δ z, if g.here t.1 t.2 = a then l t.1 t.2 else 0 := by
      apply sum_le_sum
      intro t _
      rw [sum_ite_eq]
      by_cases he : g.route m col t.1 t.2 = z
      · have hn := near_symm cs Δ _ _ (g.route_near m cs sub hedge col t.1 t.2)
        rw [he] at hn
        rw [ite_eq_left he, ite_eq_left hn]
      · rw [ite_eq_right he]
        split_ifs
        · exact hl _ _
        · exact le_rfl
    _ ≤ ∑ _a ∈ near C Δ z, (2 : ℝ) ^ k * B := by
      rw [sum_comm]
      exact sum_le_sum fun a _ => g.here_load hB a
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end OAI.LinearAlgebra.MatrixExponent.Packing.Grouping
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

def Stable {α : Type} {s : ℕ} (d : α → Val (word s)) (xs ys : List α) : Prop :=
  ys.Perm xs ∧ ys.Pairwise (fun i j => d i ≤ d j) ∧
    ∀ k, ys.filter (fun x => d x = k) = xs.filter (fun x => d x = k)

abbrev slot (a : Wire) := Wire.pair .bit a
abbrev aug (s : ℕ) (a : Wire) := Wire.pair (word (s + 1)) (slot a)

def real {α : Type} (xs : List (Bool × α)) : List α :=
  (xs.filter (fun r => !r.1)).map Prod.snd

theorem real_append {α : Type} (xs ys : List (Bool × α)) :
    real (xs ++ ys) = real xs ++ real ys := by simp [real]

def decorate {α : Type} {s : ℕ} (d : α → Val (word s)) (x : Bool × α) :
    Val (word (s + 1)) × (Bool × α) := ((x.1, d x.2), x)

def filler {α : Type} {s : ℕ} (junk : α) (keys : List (Val (word s))) (P e : ℕ) :
    List (Val (word (s + 1)) × (Bool × α)) :=
  keys.flatMap (fun k => List.replicate P ((false, k), true, junk)) ++
    List.replicate e ((true, Lookup.zero s), true, junk)

def homogeneous {α : Type} {s : ℕ} (d : α → Val (word s)) (xs : List α) : Prop :=
  ∀ x ∈ xs, ∀ y ∈ xs, d x = d y

def live {α : Type} (b : List (Bool × α)) : Bool := !(real b).isEmpty

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Routing

def key {w k : ℕ} (e : slots (word k) ↪ slots (word w)) (x : Val (word w)) : Val (word k) :=
  (bits (word k)).symm (fun i => bits (word w) x (e i))

open Classical in
noncomputable def stableTensor (F : Type) [Field F] (h w k : ℕ)
    (e : slots (word k) ↪ slots (word w))
    (x y : Val (tree h (word w))) : F :=
  if Radix.Stable (key e) (flatten h x) (flatten h y) then 1 else 0

def SortingBound (F : Type) [Field F] (h w : ℕ) (M : ℝ) : Prop :=
  (∃ v, Net F (Tagged.inputs h (word w)) .unit (Tagged.tag F h (word w)) v ∧
    (v + 2 ^ h * (h + 2 * w) : ℕ) ≤ M) ∧
  ∀ k (e : slots (word k) ↪ slots (word w)),
    ∃ v, Net F (tree h (word w)) (tree h (word w)) (stableTensor F h w k e) v ∧
      (v + 2 ^ h * (2 * w) : ℕ) ≤ M

end OAI.LinearAlgebra.MatrixExponent.Routing
end
