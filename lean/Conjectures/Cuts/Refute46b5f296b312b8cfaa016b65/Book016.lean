import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book011
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book013
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Order.Sigma
import Mathlib.Order.Interval.Finset.Fin
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

variable {A B Z : Type} [Fintype A] [Fintype B] [Fintype Z] [DecidableEq Z]

private theorem uniform (e : A ≃ Z × B) (z : Z) :
    multiplicity (fun a => (e a).1) z * Fintype.card Z = Fintype.card A := by
  have ht : multiplicity (fun a => (e a).1) z = Fintype.card B := by
    apply Fintype.card_congr
    exact {
      toFun := fun a => (e a.val).2
      invFun := fun b => ⟨e.symm (z, b), congrArg Prod.fst (e.apply_symm_apply (z, b))⟩
      left_inv := fun a => Subtype.ext (e.symm_apply_eq.mpr (Prod.ext a.2.symm rfl))
      right_inv := by intro b; simp }
  rw [ht, Fintype.card_congr e, Fintype.card_prod, mul_comm]

variable {n r d : ℕ}

theorem label_uniform (i : Fin n) (g : Fin r) :
    multiplicity (fun a : Label n r => a i) g * r = r ^ n := by
  have H := uniform (Equiv.funSplitAt i (Fin r)) g
  change multiplicity (fun a : Label n r => a i) g * _ = _ at H
  simpa using H

abbrev Key (n : ℕ) := Fin n × Bool

def symbols (n r : ℕ) : Template n r ≃ (Key n → Fin r) where
  toFun p i := group p i.1 i.2
  invFun f := (fun i => f (i, false), fun i => f (i, true))
  left_inv _ := rfl
  right_inv _ := by funext ⟨i, b⟩; cases b <;> rfl

theorem group_uniform (i : Fin n) (b : Bool) (g : Fin r) :
    multiplicity (fun p : Packet n r d => group p.1 i b) g * r =
      Fintype.card (Packet n r d) := by
  let e := (symbols n r).trans (Equiv.funSplitAt (i, b) (Fin r))
  let t := (e.prodCongr (Equiv.refl (Fin d))).trans (Equiv.prodAssoc _ _ _)
  have H := uniform t g
  change multiplicity (fun p : Packet n r d => group p.1 i b) g * _ = _ at H
  simpa only [Fintype.card_fin] using H

theorem pair_uniform (i j : Key n) (hne : j ≠ i) (g g' : Fin r) :
    multiplicity (fun p : Packet n r d => (symbols n r p.1 i, symbols n r p.1 j)) (g, g') * r ^ 2 =
      Fintype.card (Packet n r d) := by
  let e := (symbols n r).trans (Equiv.funSplitAt i (Fin r))
  let a := Equiv.funSplitAt (⟨j, hne⟩ : {u : Key n // u ≠ i}) (Fin r)
  let f := (e.trans ((Equiv.refl _).prodCongr a)).trans (Equiv.prodAssoc _ _ _).symm
  let t := (f.prodCongr (Equiv.refl (Fin d))).trans (Equiv.prodAssoc _ _ _)
  have H := uniform t (g, g')
  change multiplicity (fun p : Packet n r d => (symbols n r p.1 i, symbols n r p.1 j))
    (g, g') * _ = _ at H
  simpa only [Fintype.card_prod, Fintype.card_fin, pow_two] using H

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Finset

variable {n r d : ℕ}

def contact (i j : Fin n) (H : Finset (Fin r)) (g : Fin r) : Finset (Packet n r d) :=
  univ.filter (fun p => (∃ s, group p.1 i s ∈ H) ∧ (∃ s, group p.1 j s = g))

private theorem contact_pair (i j : Fin n) (g e : Fin r) (b c : Bool)
    (hne : i ≠ j ∨ g ≠ e) :
    (univ.filter (fun p : Packet n r d => group p.1 i b = g ∧ group p.1 j c = e)).card * r ^ 2 ≤
      Fintype.card (Packet n r d) := by
  by_cases hpair : (j, c) = (i, b)
  · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hpair
    have hne' := hne.resolve_left (not_ne_iff.mpr rfl)
    have he (p : Packet n r d) : ¬ (group p.1 j c = g ∧ group p.1 j c = e) :=
      fun h => hne' (h.1.symm.trans h.2)
    simp [he]
  · have he := pair_uniform (d := d) (i, b) (j, c) hpair g e
    change multiplicity (fun p : Packet n r d => (group p.1 i b, group p.1 j c)) (g, e) * r ^ 2 = _ at he
    simpa [multiplicity, Fintype.card_subtype] using he.le

theorem contact_bound (i j : Fin n) (H : Finset (Fin r)) (g : Fin r) (h : i ≠ j ∨ g ∉ H) :
    (contact (d := d) i j H g).card * r ^ 2 ≤ 4 * H.card * Fintype.card (Packet n r d) := by
  let S := H ×ˢ (univ : Finset (Bool × Bool))
  let T (a : Fin r × Bool × Bool) := univ.filter (fun p : Packet n r d =>
    group p.1 i a.2.1 = a.1 ∧ group p.1 j a.2.2 = g)
  have sub : contact (d := d) i j H g ⊆ S.biUnion T := by
    intro p hp
    obtain ⟨_, ⟨b, hb⟩, ⟨c, hc⟩⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨(group p.1 i b, b, c), mem_product.mpr ⟨hb, mem_univ _⟩,
      mem_filter.mpr ⟨mem_univ _, rfl, hc⟩⟩
  calc
    _ ≤ (∑ i ∈ S, (T i).card) * r ^ 2 :=
      Nat.mul_le_mul_right _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ i ∈ S, (T i).card * r ^ 2 := sum_mul ..
    _ ≤ ∑ _ ∈ S, Fintype.card (Packet n r d) := sum_le_sum (fun u hu => by
      apply contact_pair
      rcases h with h | h
      · exact .inl h
      · exact .inr (fun he => h (he ▸ (mem_product.mp hu).1)))
    _ = _ := by simp [S, mul_comm]

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Finset

variable {n r d : ℕ}

def charge (i : Fin n) (q : Packet n r d → ℕ) (g : Fin r) :=
  ∑ p, ((if group p.1 i false = g then q p else 0) + (if group p.1 i true = g then q p else 0))

theorem charge_total (i : Fin n) (q : Packet n r d → ℕ) :
    ∑ g, charge i q g = 2 * ∑ p, q p := by
  unfold charge
  rw [sum_comm]
  simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true, two_mul]

def heavy (T N : ℕ) (i : Fin n) (q : Packet n r d → ℕ) :=
  univ.filter (fun g => N < T * charge i q g)

private theorem heavy_bound {C L W T N : ℕ} (hN : 0 < N)
    (hw : Fintype.card (Packet n r d) * W ≤ C * r * N) (i : Fin n) (q : Packet n r d → ℕ)
    (hs : L * ∑ p, q p ≤ 2 * Fintype.card (Packet n r d) * W) :
    (heavy T N i q).card * L ≤ 4 * T * C * r := by
  let H := heavy T N i q
  have hb : H.card * N ≤ T * ∑ g, charge i q g := by
    calc
      _ = ∑ _ ∈ H, N := by simp
      _ ≤ ∑ g ∈ H, T * charge i q g := sum_le_sum (fun g hg => (mem_filter.mp hg).2.le)
      _ ≤ ∑ g, T * charge i q g := sum_le_sum_of_subset (subset_univ _)
      _ = _ := (mul_sum ..).symm
  rw [charge_total] at hb
  apply (Nat.mul_le_mul_right_iff hN).mp
  calc
    _ = (H.card * N) * L := by unfold H; ring
    _ ≤ (T * (2*∑ p, q p)) * L := Nat.mul_le_mul_right _ hb
    _ = (2 * T) * (L * ∑ p, q p) := by ring
    _ ≤ (2 * T) * (2 * Fintype.card (Packet n r d) * W) := Nat.mul_le_mul_left _ hs
    _ = 4 * T * (Fintype.card (Packet n r d) * W) := by ring
    _ ≤ 4 * T * (C * r * N) := Nat.mul_le_mul_left _ hw
    _ = _ := by ring

theorem workload {C L W T N : ℕ} (hN : 0 < N) (hL : 0 < L)
    (hsave : 32 * T ^ 2 * C ^ 2 ≤ L) (hw : Fintype.card (Packet n r d) * W ≤ C * r * N)
    (i j : Fin n) (q : Packet n r d → ℕ) (hs : L * ∑ p, q p ≤ 2 * Fintype.card (Packet n r d) * W)
    (g : Fin r) (hg : i ≠ j ∨ g ∉ heavy T N i q) :
    T * (2 * W * (contact (d := d) i j (heavy T N i q) g).card) ≤ N := by
  let H := heavy T N i q
  let K := (contact (d := d) i j H g).card
  have hH : H.card * L ≤ 4 * T * C * r := heavy_bound hN hw i q hs
  have hK : K * r ^ 2 ≤ 4 * H.card * Fintype.card (Packet n r d) := contact_bound i j H g hg
  have hr : 0 < r := g.isLt |> Nat.zero_lt_of_lt
  apply (Nat.mul_le_mul_right_iff (by positivity : 0 < L * r ^ 2)).mp
  change (T * (2 * W * K)) * (L * r ^ 2) ≤ N * (L * r ^ 2)
  calc
    _ = (2 * T * W * L) * (K * r ^ 2) := by ring
    _ ≤ (2 * T * W * L) * (4 * H.card * Fintype.card (Packet n r d)) := Nat.mul_le_mul_left _ hK
    _ = 8 * T * (H.card * L) * (Fintype.card (Packet n r d) * W) := by ring
    _ ≤ 8 * T * (4 * T * C * r) * (C * r * N) := by gcongr
    _ = 32 * T ^ 2 * C ^ 2 * (N * r ^ 2) := by ring
    _ ≤ L * (N * r ^ 2) := Nat.mul_le_mul_right _ hsave
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Spectral
variable {n r d h : ℕ}

inductive Worker (r : ℕ) where
  | home (g : Fin r)
  | station (g : Fin r)
  | packet (g : Fin r)
  deriving DecidableEq, Fintype

structure Plan (n r d : ℕ) where
  cut : Fin n
  aux : Fin n
  groups : Finset (Fin r)
  q : Packet n r d → ℕ

namespace Plan
variable (π : Plan n r d)

def base (x : Label n r) : Worker r :=
  if x π.cut ∈ π.groups then .station (x π.aux) else .home (x π.cut)

def marked (p : Packet n r d) : Prop := ∃ s, group p.1 π.cut s ∈ π.groups
  deriving Decidable

abbrev Message (h : ℕ) (p : Packet n r d) :=
  { _m : Bool × Cube n × Fin h // π.marked p } ⊕ { _m : Fin (π.q p) // ¬π.marked p }

def sender (p : Packet n r d) : π.Message h p → Worker r
  | .inl m => π.base (corner p.1 (if m.1.1 then Cube.flip Finset.univ m.1.2.1 else m.1.2.1))
  | .inr _ => .home (group p.1 π.cut false)

def receiver (p : Packet n r d) : π.Message h p → Worker r
  | .inl _ => .packet (group p.1 π.aux false)
  | .inr _ => .home (group p.1 π.cut true)

def slotsAt (h : ℕ) (u : Worker r) (p : Packet n r d) :=
  Fintype.card {m : π.Message h p // π.sender p m = u ∨ π.receiver p m = u}

def eligible (u : Worker r) : Finset (Packet n r d) :=
  match u with
  | .home g => if g ∈ π.groups then ∅ else contact π.cut π.cut π.groups g
  | .station g | .packet g => contact π.cut π.aux π.groups g

private theorem base_mem (p : Packet n r d) (hm : π.marked p) (x : Cube n) :
    p ∈ π.eligible (π.base (corner p.1 x)) := by
  unfold base
  split_ifs with h
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ⟨x π.aux, rfl⟩⟩
  · simp only [eligible, h, ite_false]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ⟨x π.cut, rfl⟩⟩

private theorem receiver_mem (p : Packet n r d) (hm : π.marked p) :
    p ∈ π.eligible (.packet (group p.1 π.aux false)) :=
  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm, ⟨false, rfl⟩⟩

private def light (p : Packet n r d) : Worker r → ℕ
  | .home g => if g ∈ π.groups then 0 else
      (if group p.1 π.cut false = g then π.q p else 0) +
      (if group p.1 π.cut true = g then π.q p else 0)
  | _ => 0

private theorem light_le (p : Packet n r d) (hm : ¬π.marked p) (b : Bool) :
    π.q p ≤ π.light p (.home (group p.1 π.cut b)) := by
  have he : group p.1 π.cut b ∉ π.groups := fun h => hm ⟨b, h⟩
  simp only [light, he, ite_false]
  cases b <;> simp

private theorem slotsAt_le (u : Worker r) (p : Packet n r d) :
    π.slotsAt h u p ≤ π.light p u +
      if p ∈ π.eligible u then 2 * (Fintype.card (Cube n) * h) else 0 := by
  classical
  by_cases hz : π.slotsAt h u p = 0
  · rw [hz]; exact Nat.zero_le _
  have hc : π.slotsAt h u p ≤ Fintype.card (π.Message h p) := Fintype.card_subtype_le _
  obtain ⟨⟨m, hs⟩⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hz)
  rcases m with m|m
  · have he : p ∈ π.eligible u := by
      rcases hs with rfl | rfl
      · exact π.base_mem p m.2 _
      · exact π.receiver_mem p m.2
    rw [ite_eq_left he]
    refine hc.trans (le_trans ?_ (Nat.le_add_left _ _))
    simp [Message, m.2]
  · have he : π.q p ≤ π.light p u := by
      rcases hs with rfl | rfl
      · exact π.light_le p m.2 false
      · exact π.light_le p m.2 true
    refine hc.trans (le_trans ?_ (he.trans (Nat.le_add_right _ _)))
    simp [Message, m.2]

theorem capacity {C L T N : ℕ} (hN : 0 < N) (hL : 0 < L) (hsave : 32 * T ^ 2 * C ^ 2 ≤ L)
    (hw : Fintype.card (Position n r d h) ≤ C * r * N) (hne : π.cut ≠ π.aux)
    (hH : π.groups = heavy T N π.cut π.q)
    (hs : L * ∑ p, π.q p ≤ 2 * Fintype.card (Position n r d h)) (u : Worker r) :
    T * ∑ p, π.slotsAt h u p ≤ 2 * N := by
  let W := Fintype.card (Cube n) * h
  have size : Fintype.card (Position n r d h) = Fintype.card (Packet n r d) * W := by
    simp only [Position, Fintype.card_prod, Fintype.card_fin, W]
  rw [size] at hw
  rw [size, ← mul_assoc] at hs
  have hl : T * ∑ p, π.light p u ≤ N := by
    cases u with
    | station g | packet g => simp [light]
    | home g =>
      by_cases hg : g ∈ π.groups
      · simp [light, hg]
      · simp only [light, hg, ite_false]
        change T * charge π.cut π.q g ≤ N
        simpa only [hH, heavy, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] using hg
  have he : T * (2 * W * (π.eligible u).card) ≤ N := by
    cases u with
    | station g | packet g =>
      simp only [eligible, hH]
      exact workload hN hL hsave hw _ _ _ hs _ (.inl hne)
    | home g =>
      simp only [eligible, hH]
      split_ifs with hg
      · simp
      · exact workload hN hL hsave hw _ _ _ hs _ (.inr hg)
  calc
    _ ≤ T * ∑ p, (π.light p u + if p ∈ π.eligible u then 2 * W else 0) :=
      Nat.mul_le_mul_left T (Finset.sum_le_sum (fun p _ => π.slotsAt_le u p))
    _ = T * (∑ p, π.light p u) + T * (2 * W * (π.eligible u).card) := by
      simp [Finset.sum_add_distrib, mul_add, mul_comm]
    _ ≤ _ := by omega

end Plan
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical

variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b} {n r h B : ℕ}
variable (L : Layout G n r h)

def batchLoad (x : Fin B → G.End → Bool) (p : Packet n r (B * L.d)) : Block n h :=
  L.load (x (finProdFinEquiv.symm p.2).1) (p.1, (finProdFinEquiv.symm p.2).2)

theorem batchLoad_injective : Function.Injective (L.batchLoad (B := B)) := by
  intro x y he
  funext j
  apply L.load_injective
  funext p
  simpa only [batchLoad, Equiv.symm_apply_apply] using
    congrFun he (p.1, finProdFinEquiv (j, p.2))

theorem eval_batch (A : Expansion F n h) (x : Fin B → Val a) (y : Fin B → Val b)
    (cut : (Packet n r (B * L.d) → A.I) → Fin n)
    (split : (Packet n r (B * L.d) → A.I) → Packet n r (B * L.d) → Bool) :
    ∏ j, G.eval (x j) (y j) =
      ∑ u : Fin B → G.End → Bool, ∑ v : Fin B → G.End → Bool,
        (∏ j, ∏ i : G.V, G.normalized.vertex (x j) (y j) (u j) (.inl i)) *
        (∏ j, ∏ i : G.Joint, G.normalized.vertex (x j) (y j) (v j) (.inr i)) *
        ∑ s, ∑ z : A.Wires s (cut s) (split s), ∏ p,
          A.value (s p) (cut s) (L.batchLoad u p) (L.batchLoad v p) (split s p) (z p) := by
  simp only [A.adaptive, L.batchLoad_injective.eq_iff, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.prod_mul_distrib]
  simp_rw [L.eval A, A.full_product, L.load_injective.eq_iff, mul_ite, mul_one,
    mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  exact Fintype.prod_sum _

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Classical Spectral
variable {F J : Type} [Field F] [Fintype J]

namespace Cut

private abbrev Shared (κ : J → Option Bool) := {e // κ e = none}
private abbrev Own (κ : J → Option Bool) (b : Bool) := {e // κ e = some b}

private def combine (κ : J → Option Bool) :
    (Shared κ → Bool) × (Own κ false → Bool) × (Own κ true → Bool) ≃ (J → Bool) where
  toFun u e := if h : κ e = none then u.1 ⟨e, h⟩ else
    if g : κ e = some false then u.2.1 ⟨e, g⟩ else u.2.2 ⟨e, by
      cases he : κ e with
      | none => contradiction
      | some b => cases b <;> simp_all⟩
  invFun p := (fun e => p e, fun e => p e, fun e => p e)
  left_inv u := by
    ext ⟨e, he⟩ <;> simp [he]
  right_inv p := by funext e; simp

private def patch (κ : J → Option Bool) (b : Bool) (u : Shared κ → Bool)
    (v : Own κ b → Bool) (e : J) : Bool :=
  if h : κ e = none then u ⟨e, h⟩ else if h : κ e = some b then v ⟨e, h⟩ else false

def part (κ : J → Option Bool) (φ : Bool → (J → Bool) → F) (b : Bool)
    (u : Fin (Fintype.card (Shared κ)) → Bool) : F :=
  ∑ v, φ b (patch κ b (u ∘ Fintype.equivFin (Shared κ)) v)

theorem split (κ : J → Option Bool) (φ : Bool → (J → Bool) → F)
    (h : ∀ b u v, (∀ e, κ e = none ∨ κ e = some b → u e = v e) → φ b u = φ b v) :
    (∑ u, φ false u * φ true u) = ∑ z, part κ φ false z * part κ φ true z := by
  have hf (u v w) : φ false (combine κ (u, v, w)) = φ false (patch κ false u v) :=
    h _ _ _ (fun e he => by rcases he with he | he <;> simp [combine, patch, he])
  have ht (u v w) : φ true (combine κ (u, v, w)) = φ true (patch κ true u w) :=
    h _ _ _ (fun e he => by rcases he with he | he <;> simp [combine, patch, he])
  rw [← (combine κ).sum_comp, Fintype.sum_prod_type]
  let E := Equiv.arrowCongr (Fintype.equivFin (Shared κ)).symm (Equiv.refl Bool)
  rw [← E.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.sum_prod_type]
  simp only [hf, ht, ← Finset.mul_sum, ← Finset.sum_mul]
  rfl

end Cut

variable {n h : ℕ}

private def region (p : Cube n × Fin n) (i : Fin n) : Option Bool :=
  if p.2 = i then none else some (p.1 i)

private theorem region_card (t : J → Cube n × Fin n) :
    ∑ i, Fintype.card {e // region (t e) i = none} = Fintype.card J := by
  simp [region, Fintype.card_subtype, Finset.sum_card_fiberwise_eq_card_filter]

private def half (i : Fin n) (g : Cube n → F) (b : Bool) : F :=
  ∏ v, if v i = b then g v else 1

private theorem prod_half (i : Fin n) (g : Cube n → F) :
    (∏ v, g v) = half i g false * half i g true := by
  rw [half, half, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro v _
  cases v i <;> simp

private theorem half_congr {i : Fin n} {g g' : Cube n → F} {b : Bool}
    (he : ∀ v, v i = b → g v = g' v) : half i g b = half i g' b := by
  apply Finset.prod_congr rfl
  intro v _
  split
  · apply he; assumption
  · rfl

theorem expand_packet {I : Type} {A : I → Type} [Fintype I] [∀ s, Fintype (A s)]
    (edges : (s : I) → A s → Cube n × Fin n)
    (packet : Spectral.Packet F (fun p : Cube n × Fin h => (p.1, Cube.flip Finset.univ p.1))
      (fun s e => ((edges s e).1, Cube.flip {(edges s e).2} (edges s e).1))) :
    ∃ E : Expansion F n h, Fintype.card E.I = Fintype.card I ∧
      ∀ s, ∃ t : I, ∑ i, E.cross s i = Fintype.card (A t) := by
  obtain ⟨f, hf, full⟩ := packet
  let κ (s : I) (i : Fin n) (e : A s) := region (edges s e) i
  let φ (s : I) (i : Fin n) (x y : Block n h) (b : Bool) (u : A s → Bool) :=
    half i (fun v => f s v x y u) b
  let E : Expansion F n h := {
    I := I
    weight := fun s x y => ∑ u, ∏ v, f s v x y u
    cross := fun s i => Fintype.card {e // κ s i e = none}
    side := fun s i b x y z => Cut.part (κ s i) (φ s i x y) b z
    full := fun x y => (full x y).symm
    split := by
      intro s i x y
      simp_rw [prod_half i]
      apply Cut.split (κ s i) (φ s i x y)
      intro b u u' he
      apply half_congr
      intro v hv
      refine hf _ _ _ _ _ _ _ _ (fun _ _ => rfl) (fun _ _ => rfl) (fun e hh => he e ?_)
      by_cases hc : (edges s e).2 = i
      · exact .inl (by simp [κ, region, hc])
      · right
        rcases hh with h₁ | h₂
        · change (edges s e).1 = v at h₁
          simp [κ, region, hc, h₁, hv]
        · have h₃ := (congrFun h₂ i).trans hv
          simpa [κ, region, Cube.flip, hc, Ne.symm hc] using h₃
    depends := by
      intro s i b x x' y y' z hx hy
      apply Finset.sum_congr rfl
      intro u _
      apply half_congr
      intro v hv
      apply hf
      · intro e he
        exact hx e ((congrFun he i).trans hv)
      · intro e he
        apply hy
        have h₁ := (congrFun he i).trans hv
        simp [Cube.flip] at h₁
        grind
      · intro e _; rfl
  }
  exact ⟨E, rfl, fun s => ⟨s, region_card (edges s)⟩⟩

theorem expansion (F : Type) [Field F] (L n₀ : ℕ) (hL : 0 < L) :
    ∃ n ≥ n₀, ∃ h : ℕ, ∃ E : Expansion F n h, 0 < h ∧
      L * Nat.clog 2 (Fintype.card E.I) ≤ h ∧
      ∀ s, L * ∑ i, E.cross s i < n * Fintype.card (Cube n) * h := by
  obtain ⟨n, hn, b, C, H, hb, hc, hp⟩ := Spectral.Tensor.cube_packets F L n₀ hL
  let z := L * Nat.clog 2 (Fintype.card (Fin C × ↥H)) + 1
  have hz : 0 < z := Nat.zero_lt_succ _
  let edges (s : Fin C × ↥H) (e : Σ j : Cube n × Fin n, Fin (s.2.val j * z)) := e.1
  obtain ⟨E, he, hcost⟩ := expand_packet edges (hp z hz)
  refine ⟨n, hn, b * z, E, Nat.mul_pos hb hz, ?_, ?_⟩
  · rw [he]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left z hb)
  · intro s
    obtain ⟨t, ht⟩ := hcost s
    rw [ht, Fintype.card_sigma]
    simp only [Fintype.card_fin, ← Finset.sum_mul, ← mul_assoc]
    exact Nat.mul_lt_mul_of_pos_right (hc t.2.val t.2.property) hz

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Spectral
variable {F : Type} [Field F] {n h d r : ℕ}

private theorem exists_first (hn : 2 ≤ n) (c : Fin n → ℕ) :
    ∃ i, ∀ j, c i < c j ∨ c i = c j ∧ i ≤ j := by
  obtain ⟨i, -, hi⟩ := Finset.exists_min_image Finset.univ (fun j => toLex (c j, j))
    ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  exact ⟨i, fun j => Prod.Lex.toLex_le_toLex.mp (hi j (Finset.mem_univ _))⟩

def first (hn : 2 ≤ n) (c : Fin n → ℕ) : Fin n := (exists_first hn c).choose

theorem first_spec (hn : 2 ≤ n) (c : Fin n → ℕ) (j : Fin n) :
    c (first hn c) < c j ∨ c (first hn c) = c j ∧ first hn c ≤ j :=
  (exists_first hn c).choose_spec j

def other (hn : 2 ≤ n) (i : Fin n) : Fin n :=
  if i.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩

theorem other_ne (hn : 2 ≤ n) (i : Fin n) : i ≠ other hn i := by
  unfold other
  split_ifs <;> intro h <;> have := congrArg Fin.val h <;> simp_all

namespace Expansion

variable (A : Expansion F n h)

def plan (hn : 2 ≤ n) (N : ℕ) (s : Packet n r d → A.I) : Plan n r d :=
  let i := first hn (fun j => ∑ p, A.cross (s p) j)
  let q := fun p => A.cross (s p) i + Nat.clog 2 (Fintype.card A.I)
  ⟨i, other hn i, heavy 256 N i q, q⟩

def splitPacket (hn : 2 ≤ n) (N : ℕ) (s : Packet n r d → A.I) (p : Packet n r d) : Bool :=
  decide (¬(A.plan hn N s).marked p)

private theorem plan_bound (hn : 2 ≤ n) (N C L : ℕ) (s : Packet n r d → A.I)
    (hN : 0 < N) (hL : 0 < L) (hsave : 32 * 256 ^ 2 * C ^ 2 ≤ L)
    (hw : Fintype.card (Position n r d h) ≤ C * r * N)
    (hc : ∀ s, L * ∑ i, A.cross s i ≤ n * Fintype.card (Cube n) * h)
    (hl : L * Nat.clog 2 (Fintype.card A.I) ≤ h) (u : Worker r) :
    128 * ∑ p, (A.plan hn N s).slotsAt h u p ≤ N := by
  let π := A.plan hn N s
  obtain ⟨i, hi, hm⟩ := A.coordinate (by omega) L hc hl s
  have he : ∑ p, A.cross (s p) π.cut = ∑ p, A.cross (s p) i := by
    refine le_antisymm ?_ (hi _)
    exact (first_spec hn (fun j => ∑ p, A.cross (s p) j) i).elim
      (fun h => h.le) (fun h => h.1.le)
  have hb : L * ∑ p, π.q p ≤ 2 * Fintype.card (Position n r d h) := by
    change L * (∑ p, (A.cross (s p) π.cut + Nat.clog 2 (Fintype.card A.I))) ≤ _
    rw [Finset.sum_add_distrib, he, ← Finset.sum_add_distrib]
    simpa only [Position, Fintype.card_prod, Fintype.card_fin, mul_assoc] using hm
  have := π.capacity hN hL hsave hw (other_ne hn π.cut) rfl hb u
  change 128 * ∑ p, π.slotsAt h u p ≤ N
  omega

end Expansion

theorem bounded_expansion (F : Type) [Field F] (C : ℕ) :
    ∃ n, ∃ hn : 2 ≤ n, ∃ h, ∃ A : Expansion F n h, 0 < h ∧
      ∀ (r d N : ℕ), 0 < N → Fintype.card (Position n r d h) ≤ C * r * N →
        ∀ (s : Packet n r d → A.I) (u : Worker r),
          128 * ∑ p, (A.plan hn N s).slotsAt h u p ≤ N := by
  let L := 32 * 256 ^ 2 * C ^ 2 + 1
  have hl : 0 < L := Nat.zero_lt_succ _
  obtain ⟨n, hn, h, A, hh, hs, hc⟩ := expansion F L 2 hl
  exact ⟨n, hn, h, A, hh, fun _ _ N hN hw s u =>
    A.plan_bound hn N C L s hN hl (Nat.le_succ _) hw (fun t => (hc t).le) hs u⟩

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Finset Classical
variable {F : Type} [Field F] {n h d r : ℕ}

abbrev Class (r : ℕ) := Fin r × Fin r × Fin r

def packetClass (hn : 2 ≤ n) (i : Fin n) (p : Packet n r d) : Class r :=
  (group p.1 i false, group p.1 i true, group p.1 (other hn i) false)

namespace Expansion

variable (A : Expansion F n h) (hn : 2 ≤ n)

abbrev Report (r d : ℕ) :=
  Fin n × (Class r × A.I → Fin (Fintype.card (Packet n r d) + 1))

def counts (s : Packet n r d → A.I) (i : Fin n)
    (z : Class r × A.I) : Fin (Fintype.card (Packet n r d) + 1) :=
  ⟨multiplicity (fun p => (packetClass hn i p, s p)) z,
    Nat.lt_succ_of_le (Fintype.card_subtype_le _)⟩

def total (R : A.Report r d) (f : Class r → A.I → ℕ) :=
  ∑ z, (R.2 z).val * f z.1 z.2

theorem total_counts (s : Packet n r d → A.I) (i : Fin n) (f : Class r → A.I → ℕ) :
    A.total (i, A.counts hn s i) f = ∑ p, f (packetClass hn i p) (s p) := by
  simp only [total, counts, multiplicity, Fintype.card_subtype]
  have he (p : Packet n r d → Prop) [DecidablePred p] : (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
    simp

  simp_rw [he, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]

def report (s : Packet n r d → A.I) : A.Report r d :=
  let i := first hn (fun j => ∑ p, A.cross (s p) j)
  (i, A.counts hn s i)

def checks (R : A.Report r d) (s : Packet n r d → A.I) : Prop :=
  R.1 = first hn (fun j => A.total R (fun _ t => A.cross t j)) ∧
    ∀ c, R.2 c = A.counts hn s R.1 c

theorem checks_iff (R : A.Report r d) (s : Packet n r d → A.I) :
    A.checks hn R s ↔ R = A.report hn s := by
  constructor
  · rcases R with ⟨i, N⟩
    rintro ⟨hi, hs⟩
    have he : N = A.counts hn s i := funext hs
    subst N
    simp only [total_counts] at hi
    exact congrArg (fun i => (i, A.counts hn s i)) hi
  · rintro rfl
    unfold checks report
    simp only [total_counts, implies_true, and_self]

def reportGroups (N : ℕ) (R : A.Report r d) : Finset (Fin r) :=
  univ.filter (fun g => N < 256 * A.total R (fun c t =>
    let w := A.cross t R.1 + Nat.clog 2 (Fintype.card A.I)
    (if c.1 = g then w else 0) + (if c.2.1 = g then w else 0)))

theorem report_groups (N : ℕ) (s : Packet n r d → A.I) :
    A.reportGroups N (A.report hn s) = (A.plan hn N s).groups := by
  simp only [reportGroups, report, total_counts, packetClass, plan, heavy, charge]
  rfl

theorem report_size :
    Fintype.card (A.Report r d) ≤
      2 ^ (Nat.clog 2 n + r ^ 3 * Fintype.card A.I * Nat.clog 2 (Fintype.card (Packet n r d) + 1)) := by
  change Fintype.card (Fin n × (Class r × A.I → Fin (Fintype.card (Packet n r d) + 1))) ≤ _
  rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fun, Fintype.card_fin, Fintype.card_prod (Class r) A.I]
  have he : Fintype.card (Class r) = r ^ 3 := by simp [Class]; ring
  rw [he, pow_add, mul_comm (r ^ 3 * Fintype.card A.I), pow_mul (2 : ℕ)]
  exact Nat.mul_le_mul (Nat.le_pow_clog (by decide : 1 < 2) n)
    (Nat.pow_le_pow_left (Nat.le_pow_clog (by decide : 1 < 2) _) _)

end Expansion
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Finset Classical
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)

abbrev Members (hn : 2 ≤ n) (R : A.Report r d) (c : Class r) :=
  {p : Packet n r d // packetClass hn R.1 p = c}

abbrev Selectors (hn : 2 ≤ n) (R : A.Report r d) (c : Class r) :=
  {s : A.Members hn R c → A.I // ∀ z, multiplicity s z = (R.2 (c, z)).val}

def shared (N : ℕ) (R : A.Report r d) (c : Class r) : Bool :=
  decide (c.1 ∉ A.reportGroups N R ∧ c.2.1 ∉ A.reportGroups N R)

abbrev Alphabet (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (c : Class r) :=
  Σ s : A.Selectors hn R c, A.Wires s.val R.1 (fun _ => A.shared N R c)

def classWidth (R : A.Report r d) (c : Class r) :=
  ∑ z, (R.2 (c, z)).val * (A.cross z R.1 + Nat.clog 2 (Fintype.card A.I))

variable {hn : 2 ≤ n} {R : A.Report r d} {c : Class r}

instance selectorFintype : Fintype (A.Selectors hn R c) := by
  unfold Selectors
  infer_instance

instance wiresFintype {N : ℕ} (s : A.Selectors hn R c) :
    Fintype (A.Wires s.val R.1 (fun _ => A.shared N R c)) := by
  unfold Wires
  infer_instance

instance alphabetFintype {N : ℕ} : Fintype (A.Alphabet hn N R c) := by
  unfold Alphabet
  infer_instance

theorem classWidth_spec (s : A.Selectors hn R c) :
    A.classWidth R c = ∑ p, (A.cross (s.val p) R.1 + Nat.clog 2 (Fintype.card A.I)) := by
  unfold classWidth
  simp_rw [← s.property, multiplicity, Fintype.card_subtype]
  have he (p : A.Members hn R c → Prop) [DecidablePred p] :
      (univ.filter p).card = ∑ i, if p i then 1 else 0 := by
    simp
  simp_rw [he, sum_mul, ite_mul, one_mul, zero_mul]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
open Finset Classical

section Pack
variable {P : Type} [LinearOrder P] [Fintype P] (f : P → ℕ)

def packOrder : Fin (∑ p, f p) ≃o Lex (Σ p, Fin (f p)) :=
  Fintype.orderIsoFinOfCardEq _ (by simp)

variable {l : ℕ} (hl : ∑ p, f p ≤ l)

def pack : ((p : P) → Fin (f p) → Bool) ↪ (Fin l → Bool) := by
  let e := (packOrder f).symm.toEquiv.toEmbedding.trans (Fin.castLEEmb hl)
  refine ⟨fun x => Function.extend e (fun z => x z.1 z.2) (fun _ => false), ?_⟩
  intro x y he
  funext p i
  have hh := congrFun he (e ⟨p, i⟩)
  exact ((e.injective.extend_apply (fun z => x z.1 z.2) _ ⟨p, i⟩).symm.trans hh).trans
    (e.injective.extend_apply (fun z => y z.1 z.2) _ ⟨p, i⟩)

theorem pack_at (x : (p : P) → Fin (f p) → Bool) (z : Lex (Σ p, Fin (f p))) :
    pack f hl x (Fin.castLE hl ((packOrder f).symm z)) = x z.1 z.2 := by
  let e := (packOrder f).symm.toEquiv.toEmbedding.trans (Fin.castLEEmb hl)
  exact e.injective.extend_apply (fun y => x y.1 y.2) (fun _ => false) z

end Pack

variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)

def selectorCode : A.I ↪ (Fin (Nat.clog 2 (Fintype.card A.I)) → Bool) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le
    (by simpa using Nat.le_pow_clog (by decide : 1 < 2) (Fintype.card A.I)))

variable (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (c : Class r)

abbrev memberOrder : LinearOrder (A.Members hn R c) := by
  letI : LinearOrder (Packet n r d) :=
    inferInstanceAs (LinearOrder (Lex (Lex (Lex (Label n r) × Lex (Label n r)) × Fin d)))
  exact LinearOrder.lift' Subtype.val Subtype.val_injective

local instance proofInstance016_1 : ProjectionType (@memberOrder) := @memberOrder

def selectorWidth := ∑ _ : A.Members hn R c, Nat.clog 2 (Fintype.card A.I)

variable {hn R c}

theorem classWidth_split (s : A.Selectors hn R c) :
    A.classWidth R c = A.selectorWidth hn R c + ∑ p, A.cross (s.val p) R.1 := by
  rw [A.classWidth_spec s, sum_add_distrib, add_comm]
  rfl

theorem tail_bound (s : A.Selectors hn R c) :
    ∑ p, A.width (s.val p) R.1 (A.shared N R c) ≤ A.classWidth R c - A.selectorWidth hn R c := by
  rw [A.classWidth_split s, Nat.add_sub_cancel_left]
  apply sum_le_sum
  intro p _
  unfold width
  split_ifs <;> omega

def selectorPrefix (s : A.Selectors hn R c) : Fin (A.selectorWidth hn R c) → Bool :=
  pack (fun _ : A.Members hn R c => Nat.clog 2 (Fintype.card A.I)) le_rfl
    (fun p => A.selectorCode (s.val p))

def crossingSuffix (z : A.Alphabet hn N R c) : Fin (A.classWidth R c - A.selectorWidth hn R c) → Bool :=
  pack _ (A.tail_bound N z.1) z.2

def codeSplit (s : A.Selectors hn R c) :
    Fin (A.classWidth R c) ≃ Fin (A.selectorWidth hn R c + (A.classWidth R c - A.selectorWidth hn R c)) :=
  finCongr (by have := A.classWidth_split s; omega)

def alphabetCode (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (c : Class r) :
    A.Alphabet hn N R c ↪ (Fin (A.classWidth R c) → Bool) where
  toFun z i := Fin.append (A.selectorPrefix z.1) (A.crossingSuffix N z) (A.codeSplit z.1 i)
  inj' := by
    rintro ⟨s, x⟩ ⟨s', y⟩ he
    have he' (i) :
        Fin.append (A.selectorPrefix s) (A.crossingSuffix N ⟨s, x⟩) i =
        Fin.append (A.selectorPrefix s') (A.crossingSuffix N ⟨s', y⟩) i := by
      have hi : A.codeSplit s' = A.codeSplit s := rfl
      simpa only [hi, Equiv.apply_symm_apply] using congrFun he ((A.codeSplit s).symm i)
    have hs : A.selectorPrefix s = A.selectorPrefix s' := funext fun i => by
      simpa only [Fin.append_left] using he' (Fin.castAdd _ i)
    unfold selectorPrefix at hs
    have hs' := (pack _ le_rfl).injective hs
    have : s = s' := Subtype.ext (funext fun p => A.selectorCode.injective (congrFun hs' p))
    subst s'
    have ht : A.crossingSuffix N ⟨s, x⟩ = A.crossingSuffix N ⟨s, y⟩ := funext fun i => by
      simpa only [Fin.append_right] using he' (Fin.natAdd _ i)
    have : x = y := (pack _ (A.tail_bound N s)).injective ht
    rw [this]

theorem alphabetCode_eq (z : A.Alphabet hn N R c) :
    A.alphabetCode hn N R c z =
      Fin.append (A.selectorPrefix z.1) (A.crossingSuffix N z) ∘ A.codeSplit z.1 := rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b)
  {x x' : Val a} {y y' : Val b} {s s' : G.End → Bool}

theorem station_local (v : G.V) (hs : ∀ e, G.station e = v → s e = s' e) :
    G.normalized.vertex x y s (.inl v) = G.normalized.vertex x' y' s' (.inl v) := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2
  · apply congrArg (bits (G.table v).1).symm
    funext i
    exact hs (.inl (G.src ⟨v, i⟩)) (congrArg Sigma.fst (G.src.symm_apply_apply _))
  · apply congrArg (bits (G.table v).2.1).symm
    funext i
    exact hs (.inr (G.dst ⟨v, i⟩)) (congrArg Sigma.fst (G.dst.symm_apply_apply _))

theorem junction_local (v : G.Joint)
    (hx : ∀ i, Sum.inl i = v → bits a x i = bits a x' i)
    (hy : ∀ j, Sum.inr (.inl j) = v → bits b y j = bits b y' j)
    (hs : ∀ e, G.junction e = v → s e = s' e) :
    G.normalized.vertex x y s (.inr v) = G.normalized.vertex x' y' s' (.inr v) := by
  let f (a b : Bool) : F := if a = b then 1 else 0
  rcases v with i|j|e
  · exact congrArg₂ f (hx i rfl) (hs (.inl (.inl i)) rfl)
  · exact congrArg₂ f (hs (.inr (.inl j)) rfl) (hy j rfl)
  · exact congrArg₂ f (hs (.inr (.inr e)) rfl) (hs (.inl (.inr e)) rfl)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Spectral
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d)

abbrev Edge (n r d h : ℕ) := (Position n r d h × Bool) ⊕ Class r

def owner (x : Label n r) : Worker r :=
  if x R.1 ∈ A.reportGroups N R then .station (x (other hn R.1)) else .home (x R.1)

def endpoint (p : Position n r d h) (b : Bool) : Label n r :=
  corner p.1.1 (if b then Cube.flip Finset.univ p.2.1 else p.2.1)

def src : Edge n r d h → Worker r
  | .inl (p, b) => A.owner hn N R (endpoint p b)
  | .inr c => if A.shared N R c then .home c.1 else .packet c.2.2

def dst : Edge n r d h → Worker r
  | .inl (p, b) =>
    let c := packetClass hn R.1 p.1
    if A.shared N R c then A.owner hn N R (endpoint p b) else .packet c.2.2
  | .inr c => if A.shared N R c then .home c.2.1 else .packet c.2.2

def size : Edge n r d h → ℕ
  | .inl _ => 1
  | .inr c => A.classWidth R c

abbrev symbol : Edge n r d h → Type
  | .inl _ => Bool
  | .inr c => A.Alphabet hn N R c

open Classical in
instance symbolFintype : (e : Edge n r d h) → Fintype (A.symbol hn N R e)
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr c => inferInstanceAs (Fintype (A.Alphabet hn N R c))

abbrev Assignment := (e : Edge n r d h) → A.symbol hn N R e

def rows {hn : 2 ≤ n} {N : ℕ} {R : A.Report r d} (a : A.Assignment hn N R) (b : Bool) :
    Packet n r d → Block n h := fun p i => a (.inl ((p, i), b))

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Finset Spectral
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r d h M : ℕ} (L : Layout G n r h)

theorem project_bound {V : Type} [Fintype V] (f : V → Label n r)
    (hv : ∀ z, multiplicity f z * r ^ n ≤ M)
    (i : Fin n) (g : Fin r) :
    multiplicity (fun v => f v i) g * r ≤ M := by
  classical
  let Z := {z : Label n r // z i = g}
  let e : {v // f v i = g} ≃ (Σ z : Z, {v // f v = z.val}) :=
    { toFun := fun v => ⟨⟨f v.val, v.property⟩, v.val, rfl⟩
      invFun := fun p => ⟨p.2.val, by rw [p.2.property, p.1.property]⟩
      left_inv := fun _ => rfl
      right_inv := by rintro ⟨⟨z, hz⟩, v, hv⟩; change f v = z at hv; subst z; rfl }
  have he : multiplicity (fun v => f v i) g = ∑ z : Z, multiplicity f z.val := by
    unfold multiplicity
    rw [Fintype.card_congr e, Fintype.card_sigma]
  have hz : Fintype.card Z * r = r ^ n := label_uniform i g
  apply Nat.le_of_mul_le_mul_right (c := r ^ n) _ (pow_pos (Fin.pos g) _)
  calc
    _ = (∑ z : Z, multiplicity f z.val * r ^ n) * r := by rw [he, ← sum_mul, mul_right_comm]
    _ ≤ (∑ _z : Z, M) * r := Nat.mul_le_mul_right r (sum_le_sum fun z _ => hv z.val)
    _ = M * r ^ n := by simp only [sum_const, card_univ, nsmul_eq_mul, Nat.cast_id]; rw [← hz]; ring

theorem Layout.vertex_bound (hv : ∀ z, multiplicity L.color z * r ^ n ≤ 16 * M)
    (i : Fin n) (g : Fin r) :
    multiplicity (fun v => L.color v i) g * r ≤ 16 * M := project_bound L.color hv i g

theorem endpoint_uniform (b : Bool) (i : Fin n) (g : Fin r) :
    multiplicity (fun p : Position n r d h => Expansion.endpoint p b i) g * r =
      Fintype.card (Position n r d h) := by
  let f (j : Cube n × Fin h) := if b then !(j.1 i) else j.1 i
  have he (p : Packet n r d) (j : Cube n × Fin h) :
      Expansion.endpoint (p, j) b i = group p.1 i (f j) := by
    cases b <;> simp [Expansion.endpoint, corner, group, Cube.flip, f]
  have hm : multiplicity (fun p : Position n r d h => Expansion.endpoint p b i) g =
      ∑ j : Cube n × Fin h, multiplicity (fun p : Packet n r d => group p.1 i (f j)) g := by
    simp only [multiplicity, Fintype.card_subtype]
    have hcard (p : Position n r d h → Prop) [DecidablePred p] :
        (univ.filter p).card = ∑ i, if p i then 1 else 0 := by simp
    rw [hcard, Fintype.sum_prod_type, sum_comm]
    simp only [he, sum_boole, Nat.cast_id]
  rw [hm, sum_mul]
  simp only [group_uniform, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id,
    Position, Fintype.card_prod]
  ring

theorem Layout.end_bound (hv : Fintype.card (Position n r L.d h) ≤ 13 * M)
    (i : Fin n) (g : Fin r) :
    (multiplicity (fun e => L.color (.inl (G.station e)) i) g +
      multiplicity (fun e => L.color (.inr (G.junction e)) i) g) * r ≤ 26 * M := by
  have bound (b : Bool) (f : G.End → Fin r)
      (hf : ∀ e, Expansion.endpoint (L.assign e) b i = f e) :
      multiplicity f g * r ≤ 13 * M := by
    have he : multiplicity f g ≤
        multiplicity (fun p : Position n r L.d h => Expansion.endpoint p b i) g := by
      let lift : {e // f e = g} → {p // Expansion.endpoint p b i = g} :=
        fun e => ⟨L.assign e.val, (hf e.val).trans e.property⟩
      apply Fintype.card_le_of_injective lift
      intro x y hxy
      exact Subtype.ext (L.assign.injective (congrArg Subtype.val hxy))
    exact (Nat.mul_le_mul_right r he).trans ((endpoint_uniform b i g).le.trans hv)
  have h₀ := bound false (fun e => L.color (.inl (G.station e)) i)
    (fun e => congrArg (fun t => t.1 i) (L.follows e))
  have h₁ := bound true (fun e => L.color (.inr (G.junction e)) i)
    (fun e => congrArg (fun t => t.2 i) (L.follows e))
  rw [add_mul]
  omega

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

open Finset
variable {R n : ℕ}

abbrev Link (R : ℕ) := {p : Fin R × Fin R // p.1 < p.2}
abbrev Slot (R n : ℕ) := Link R × Fin (n / (4 * R))

def address (s : Slot R n) : Fin (n / 4) :=
  Fin.castLE (by rw [← Nat.div_div_eq_div_mul]; exact Nat.mul_div_le _ _)
    (finProdFinEquiv (s.1.val.1 + s.1.val.2, s.2))

theorem address_injective {s t : Slot R n} (u : Fin R)
    (hs : u = s.1.val.1 ∨ u = s.1.val.2) (ht : u = t.1.val.1 ∨ u = t.1.val.2)
    (h : address s = address t) : s = t := by
  have he : (s.1.val.1 + s.1.val.2, s.2) = (t.1.val.1 + t.1.val.2, t.2) :=
    finProdFinEquiv.injective (Fin.ext (congrArg (fun i : Fin (n / 4) => i.val) h))
  obtain ⟨he, hp⟩ := Prod.mk.inj he
  refine Prod.ext (Subtype.ext ?_) hp
  have h₁ := s.1.property
  have h₂ := t.1.property
  rcases hs with hs | hs <;> rcases ht with ht | ht <;>
    simp [← hs, ← ht, add_comm] at he <;> apply Prod.ext <;> omega

abbrev Virtual (q : Fin R → Fin R → ℕ) := Σ p : Link R, Fin (q p.val.1 p.val.2)

variable {q : Fin R → Fin R → ℕ}

def via (b : Virtual q) : Fin R :=
  ⟨b.2.val % R, Nat.mod_lt _ b.1.val.1.pos⟩

abbrev Leg (q : Fin R → Fin R → ℕ) :=
  Σ b : Virtual q, {u : Fin R // (u = b.1.val.1 ∨ u = b.1.val.2) ∧ u ≠ via b}

def other (l : Leg q) : Fin R :=
  if l.2.val = l.1.1.val.1 then l.1.1.val.2 else l.1.1.val.1

theorem has_leg (b : Virtual q) : ∃ l : Leg q, l.1 = b := by
  by_cases h : b.1.val.1 = via b
  · exact ⟨⟨b, b.1.val.2, .inr rfl, h ▸ b.1.property.ne'⟩, rfl⟩
  · exact ⟨⟨b, b.1.val.1, .inl rfl, h⟩, rfl⟩

private theorem endpoints (l : Leg q) :
    (l.2.val = l.1.1.val.1 ∧ other l = l.1.1.val.2) ∨
    (l.2.val = l.1.1.val.2 ∧ other l = l.1.1.val.1) := by
  unfold other
  split
  · exact .inl ⟨by assumption, rfl⟩
  · exact .inr ⟨l.2.property.1.resolve_left (by assumption), rfl⟩

private theorem index_lt (hs : ∀ u v, q u v = q v u) (l : Leg q) :
    l.1.2.val < q l.2.val (other l) := by
  rcases endpoints l with ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, h']; exact l.1.2.isLt
  · rw [h, h']; exact l.1.2.isLt.trans_eq (hs _ _)

private def offset (p : Fin R → ℕ) (v : Fin R) : ℕ :=
  ∑ z ∈ Iio v, (p z / R + 1)

private theorem offset_le (p : Fin R → ℕ) (v : Fin R) (s : Finset (Fin R))
    (hs : ∀ z ≤ v, z ∈ s) :
    offset p v + p v / R + 1 ≤ ∑ z ∈ s, (p z / R + 1) := by
  have h : insert v (Iio v) ⊆ s := by
    intro z hz
    simp only [mem_insert, mem_Iio] at hz
    exact hs z (by omega)
  have hb := sum_le_sum_of_subset (f := fun z => p z / R + 1) h
  rw [sum_insert (by simp)] at hb
  unfold offset
  omega

private theorem offset_unique (p : Fin R → ℕ) {v z : Fin R} {i j : ℕ}
    (hi : i < p v) (hj : j < p z)
    (h : offset p v + i / R = offset p z + j / R) : v = z ∧ i / R = j / R := by
  have before (a b : Fin R) (hab : a < b) : offset p a + p a / R + 1 ≤ offset p b :=
    offset_le p a (Iio b) (fun _ hx => mem_Iio.mpr (lt_of_le_of_lt hx hab))
  have := Nat.zero_le (i / R)
  have := Nat.zero_le (j / R)
  rcases lt_trichotomy v z with hv | rfl | hv
  · have := before v z hv
    have := Nat.div_le_div_right (c := R) hi.le
    omega
  · exact ⟨rfl, Nat.add_left_cancel h⟩
  · have := before z v hv
    have := Nat.div_le_div_right (c := R) hj.le
    omega

private theorem capacity (p : Fin R → ℕ) (hp : ∑ v, p v ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)
    (v : Fin R) {i : ℕ} (hi : i < p v) :
    2 * (offset p v + i / R) + 1 < n / (4 * R) := by
  have hb : offset p v + i / R + 1 ≤ ∑ z, (p z / R + 1) := by
    have := offset_le p v univ (fun z _ => mem_univ z)
    have := Nat.div_le_div_right (c := R) hi.le
    omega
  have hd : (offset p v + i / R + 1) * R ≤ n / 64 + R ^ 2 := by
    calc
      _ ≤ (∑ z, (p z / R + 1)) * R := Nat.mul_le_mul_right R hb
      _ ≤ ∑ z, (p z + R) := by
        rw [sum_mul]
        apply sum_le_sum
        intro z _
        rw [Nat.add_mul, Nat.one_mul]
        exact Nat.add_le_add_right (Nat.div_mul_le_self _ _) _
      _ ≤ n / 64 + R ^ 2 := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, pow_two]
        exact Nat.add_le_add_right hp _
  have hr := v.pos
  apply Nat.lt_of_succ_le
  apply (Nat.le_div_iff_mul_le (by omega)).mpr
  nlinarith only [hd, hn, Nat.div_mul_le_self n 64]

def link (l : Leg q) : Link R :=
  if h : l.2.val < via l.1 then ⟨(l.2.val, via l.1), h⟩
  else ⟨(via l.1, l.2.val), lt_of_le_of_ne (le_of_not_gt h) l.2.property.2.symm⟩

theorem incident (l : Leg q) (u : Fin R) :
    (u = (link l).val.1 ∨ u = (link l).val.2) ↔ (u = l.2.val ∨ u = via l.1) := by
  unfold link
  split
  · rfl
  · exact or_comm

theorem at_endpoint (b : Virtual q) (u : Fin R) (h : u = b.1.val.1 ∨ u = b.1.val.2) :
    ∃ l : Leg q, l.1 = b ∧ (u = (link l).val.1 ∨ u = (link l).val.2) := by
  by_cases he : u = via b
  · obtain ⟨l, hl⟩ := has_leg b
    exact ⟨l, hl, (incident l u).mpr (.inr (by rw [hl, he]))⟩
  · let l : Leg q := ⟨b, u, h, he⟩
    exact ⟨l, rfl, (incident l u).mpr (.inl rfl)⟩

def position (l : Leg q) : ℕ :=
  2 * (offset (q l.2.val) (other l) + l.1.2.val / R) + if l.2.val < via l.1 then 0 else 1

private theorem leg_ext {l k : Leg q} (hu : l.2.val = k.2.val) (hv : other l = other k)
    (hi : l.1.2.val = k.1.2.val) : l = k := by
  have he : l.1.1 = k.1.1 := by
    apply Subtype.ext
    have h₁ := l.1.1.property
    have h₂ := k.1.1.property
    rcases endpoints l with ⟨h, h'⟩ | ⟨h, h'⟩ <;>
      rcases endpoints k with ⟨g, g'⟩ | ⟨g, g'⟩ <;> apply Prod.ext <;> omega
  rcases l with ⟨⟨a, i⟩, u⟩
  rcases k with ⟨⟨b, j⟩, v⟩
  change a = b at he
  subst b
  have hh : i = j := Fin.ext hi
  subst j
  have : u = v := Subtype.ext hu
  subst v
  rfl

variable (hs : ∀ u v, q u v = q v u) (hq : ∀ u, ∑ v, q u v ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)

def slot (l : Leg q) : Slot R n :=
  (link l, ⟨position l, by
    have hb := capacity _ (hq l.2.val) hn _ (index_lt hs l)
    unfold position
    split <;> omega⟩)

theorem injective : Function.Injective (slot hs hq hn) := by
  intro l k h
  have he : (link l).val = (link k).val := congrArg (fun s => s.1.val) h
  have hp : position l = position k := congrArg (fun s => s.2.val) h
  have hh : l.2.val = k.2.val ∧ via l.1 = via k.1 ∧
      offset (q l.2.val) (other l) + l.1.2.val / R =
        offset (q k.2.val) (other k) + k.1.2.val / R := by
    unfold link at he
    unfold position at hp
    split_ifs at he hp <;> simp only [Prod.mk.injEq] at he <;> omega
  obtain ⟨hu, hm, ho⟩ := hh
  have ha := index_lt hs k
  rw [← hu] at ho ha
  obtain ⟨hv, hd⟩ := offset_unique _ (index_lt hs l) ha ho
  apply leg_ext hu hv
  have hr : l.1.2.val % R = k.1.2.val % R := congrArg Fin.val hm
  calc
    _ = l.1.2.val % R + R * (l.1.2.val / R) := (Nat.mod_add_div ..).symm
    _ = _ := by rw [hr, hd, Nat.mod_add_div]

theorem encode (x : Virtual q → Bool) :
    ∃! y : Slot R n → Bool, (∀ l, y (slot hs hq hn l) = x l.1) ∧
      (∀ s ∉ Set.range (slot hs hq hn), y s = false) := by
  let y := Function.extend (slot hs hq hn) (fun l => x l.1) (fun _ => false)
  have hy (l : Leg q) : y (slot hs hq hn l) = x l.1 :=
    (injective hs hq hn).extend_apply _ _ _
  have hz (s : Slot R n) (h : s ∉ Set.range (slot hs hq hn)) : y s = false :=
    Function.extend_apply' _ _ _ h
  refine ⟨y, ⟨hy, hz⟩, fun z h => ?_⟩
  funext s
  by_cases hr : s ∈ Set.range (slot hs hq hn)
  · obtain ⟨l, rfl⟩ := hr
    rw [hy, h.1]
  · rw [hz s hr, h.2 s hr]

theorem decode (y : Slot R n → Bool)
    (h : ∀ l k, l.1 = k.1 → y (slot hs hq hn l) = y (slot hs hq hn k)) :
    ∃! x : Virtual q → Bool, ∀ l, y (slot hs hq hn l) = x l.1 := by
  choose g hg using (has_leg (q := q))
  refine ⟨fun b => y (slot hs hq hn (g b)), fun l => h _ _ (hg _).symm, ?_⟩
  intro x hx
  funext b
  exact (congrArg x (hg b)).symm.trans (hx (g b)).symm

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

open Classical
variable {R n : ℕ} {q : Fin R → Fin R → ℕ}

def sees (u : Fin R) (p : Link R) : Prop := u = p.val.1 ∨ u = p.val.2

def view (u : Fin R) (y : Slot R n → Bool) : Fin (n / 4) → Bool :=
  Function.extend (fun s : {s : Slot R n // sees u s.1} => address s.val)
    (fun s => y s.val) (fun _ => false)

theorem view_address (u : Fin R) (y : Slot R n → Bool) (s : Slot R n) (h : sees u s.1) :
    view u y (address s) = y s := by
  have hi : Function.Injective (fun t : {s : Slot R n // sees u s.1} => address t.val) :=
    fun a b he => Subtype.ext (address_injective u a.2 b.2 he)
  exact hi.extend_apply _ _ ⟨s, h⟩

variable (hs : ∀ u v, q u v = q v u) (hq : ∀ u, ∑ v, q u v ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)

def valid (u : Fin R) (t : Fin (n / 4) → Bool) : Prop :=
  (∀ l k, l.1 = k.1 → via l.1 = u →
    t (address (slot hs hq hn l)) = t (address (slot hs hq hn k))) ∧
  (∀ s ∉ Set.range (slot hs hq hn), u = s.1.val.1 → t (address s) = false)

def receive (u : Fin R) (t : Fin (n / 4) → Bool) (b : Virtual q) : Bool :=
  if h : sees u b.1 then t (address (slot hs hq hn (at_endpoint b u h).choose)) else false

private def Tied (x : Virtual q → Bool) (y : Slot R n → Bool) : Prop :=
  (∀ l, y (slot hs hq hn l) = x l.1) ∧ ∀ s ∉ Set.range (slot hs hq hn), y s = false

private theorem via_sees (l : Leg q) : sees (via l.1) (slot hs hq hn l).1 :=
  (incident l _).mpr (.inr rfl)

private theorem valid_of_tied {x y} (h : Tied hs hq hn x y) (u : Fin R) :
    valid hs hq hn u (view u y) := by
  constructor
  · intro l k hl hu
    subst u
    have hk : sees (via l.1) (slot hs hq hn k).1 := hl ▸ via_sees hs hq hn k
    rw [view_address _ _ _ (via_sees hs hq hn l), view_address _ _ _ hk, h.1, h.1, hl]
  · intro s he hu
    rw [view_address _ _ _ (.inl hu), h.2 s he]

private theorem tied_of_valid (y : Slot R n → Bool)
    (hy : ∀ u, valid hs hq hn u (view u y)) : ∃! x, Tied hs hq hn x y := by
  have he (l k : Leg q) (h : l.1 = k.1) : y (slot hs hq hn l) = y (slot hs hq hn k) := by
    have hh := (hy (via l.1)).1 l k h rfl
    have hk : sees (via l.1) (slot hs hq hn k).1 := h ▸ via_sees hs hq hn k
    rwa [view_address _ _ _ (via_sees hs hq hn l), view_address _ _ _ hk] at hh
  obtain ⟨x, hx, hu⟩ := decode hs hq hn y he
  refine ⟨x, ⟨hx, ?_⟩, fun z hz => hu z hz.1⟩
  intro s h
  have := (hy s.1.val.1).2 s h rfl
  rwa [view_address _ _ _ (.inl rfl)] at this

variable {F : Type} [Field F]

def site (g : Fin R → (Virtual q → Bool) → F) (u : Fin R) (t : Fin (n / 4) → Bool) : F :=
  if valid hs hq hn u t then g u (receive hs hq hn u t) else 0

theorem eval (g : Fin R → (Virtual q → Bool) → F)
    (hg : ∀ u x x', (∀ b, sees u b.1 → x b = x' b) → g u x = g u x') :
    (∑ x, ∏ u, g u x) = ∑ y, ∏ u, site hs hq hn g u (view u y) := by
  have heq (x y) (h : Tied hs hq hn x y) (u : Fin R) :
      site hs hq hn g u (view u y) = g u x := by
    rw [site, ite_eq_left (valid_of_tied hs hq hn h u)]
    apply hg
    intro b hb
    rw [receive, dite_eq_left hb]
    obtain ⟨he, hl⟩ := (at_endpoint b u hb).choose_spec
    rw [view_address u y (slot hs hq hn _) hl, h.1, he]
  calc
    _ = ∑ x, ∑ y, if Tied hs hq hn x y then ∏ u, g u x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      obtain ⟨y, hy, hu⟩ : ∃! y, Tied hs hq hn x y := encode hs hq hn x
      rw [Fintype.sum_eq_single y (fun z hz => ite_eq_right (fun h => hz (hu z h))), ite_eq_left hy]
    _ = ∑ y, ∑ x, if Tied hs hq hn x y then ∏ u, g u x else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : ∀ u, valid hs hq hn u (view u y)
      · obtain ⟨x, hx, hu⟩ := tied_of_valid hs hq hn y h
        rw [Fintype.sum_eq_single x (fun z hz => ite_eq_right (fun h => hz (hu z h))), ite_eq_left hx]
        simp_rw [heq x y hx]
      · obtain ⟨u, hu⟩ := not_forall.mp h
        have hb (x) : ¬ Tied hs hq hn x y := fun h => hu (valid_of_tied hs hq hn h u)
        simp only [hb, ite_false, Finset.sum_const_zero]
        exact (Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)).symm

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Links

open Classical
variable {R n : ℕ} {M : Type} [Fintype M] (src dst : M → Fin R)

abbrev Between (u v : Fin R) :=
  {e // (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)}

def count (u v : Fin R) : ℕ := Fintype.card (Between src dst u v)

abbrev Numbering := ∀ u v, Fin (count src dst u v) ≃ Between src dst u v

theorem count_symm (u v : Fin R) : count src dst u v = count src dst v u := by
  simp only [count, Between, or_comm]

theorem count_le (u : Fin R) :
    ∑ v, count src dst u v ≤ Fintype.card {e // src e = u ∨ dst e = u} := by
  let f : (Σ v, Between src dst u v) → {e // src e = u ∨ dst e = u} :=
    fun t => ⟨t.2.val, by rcases t.2.property with h | h <;> grind⟩
  have hi : Function.Injective f := by
    rintro ⟨v, e⟩ ⟨w, k⟩ he
    have eqn : e.val = k.val := congrArg Subtype.val he
    have h₁ := e.property
    have h₂ := k.property
    have : v = w := by grind
    subst w
    rw [Subtype.ext eqn]
  simpa only [Fintype.card_sigma, count] using Fintype.card_le_of_injective f hi

variable (serial : Numbering src dst)

abbrev Private (u : Fin R) := Fin (count src dst u u)
abbrev Edges := Virtual (count src dst) ⊕ Σ u, Private src dst u

def edge : Edges src dst → M
  | .inl ⟨p, i⟩ => (serial p.val.1 p.val.2 i).val
  | .inr ⟨u, i⟩ => (serial u u i).val

private theorem edge_injective : Function.Injective (edge src dst serial) := by
  have distinct (p : Link R) (u : Fin R) i j :
      (serial p.val.1 p.val.2 i).val ≠ (serial u u j).val := by
    have hi := (serial p.val.1 p.val.2 i).property
    have hj := (serial u u j).property
    have hp := p.property
    grind
  rintro (⟨p, i⟩ | ⟨u, i⟩) (⟨q, j⟩ | ⟨v, j⟩) he <;> dsimp only [edge] at he
  · have hi := (serial p.val.1 p.val.2 i).property
    have hj := (serial q.val.1 q.val.2 j).property
    have hp := p.property
    have hq := q.property
    have : p = q := Subtype.ext (Prod.ext (by grind) (by grind))
    subst q
    rw [(serial _ _).injective (Subtype.ext he)]
  · exact (distinct p v i j he).elim
  · exact (distinct q u j i he.symm).elim
  · have hi := (serial u u i).property
    have hj := (serial v v j).property
    have : u = v := by grind
    subst v
    rw [(serial _ _).injective (Subtype.ext he)]

private theorem edge_surjective : Function.Surjective (edge src dst serial) := by
  intro e
  have h (u v : Fin R) (huv : u < v)
      (he : (src e = u ∧ dst e = v) ∨ (src e = v ∧ dst e = u)) :
      ∃ i, edge src dst serial i = e := by
    obtain ⟨i, hi⟩ := (serial u v).surjective ⟨e, he⟩
    exact ⟨.inl ⟨⟨(u, v), huv⟩, i⟩, congrArg Subtype.val hi⟩
  rcases lt_trichotomy (src e) (dst e) with hl | he | hl
  · exact h _ _ hl (.inl ⟨rfl, rfl⟩)
  · obtain ⟨i, hi⟩ := (serial (src e) (src e)).surjective ⟨e, .inl ⟨rfl, he.symm⟩⟩
    exact ⟨.inr ⟨src e, i⟩, congrArg Subtype.val hi⟩
  · exact h _ _ hl (.inr ⟨rfl, rfl⟩)

def ports : Edges src dst ≃ M :=
  Equiv.ofBijective (edge src dst serial) ⟨edge_injective src dst serial, edge_surjective src dst serial⟩

def assignments :
    (Virtual (count src dst) → Bool) × ((u : Fin R) → Private src dst u → Bool) ≃ (M → Bool) :=
  ((Equiv.refl _).prodCongr (Equiv.piCurry (fun _ _ => Bool)).symm).trans
    ((Equiv.sumArrowEquivProdArrow _ _ _).symm.trans
      ((ports src dst serial).arrowCongr (.refl _)))

private theorem assignments_at (x z) (e : Edges src dst) :
    assignments src dst serial (x, z) (ports src dst serial e) =
      Sum.elim x (fun p => z p.1 p.2) e := by
  unfold assignments
  simp only [Equiv.trans_apply, Equiv.arrowCongr_apply, Function.comp_apply, Equiv.symm_apply_apply,
    Equiv.refl_apply]
  cases e <;> rfl

private theorem assignments_local (u : Fin R) (x x' z z')
    (hx : ∀ b, sees u b.1 → x b = x' b) (hz : z u = z' u)
    (e : M) (he : src e = u ∨ dst e = u) :
    assignments src dst serial (x, z) e = assignments src dst serial (x', z') e := by
  obtain ⟨k, rfl⟩ := (ports src dst serial).surjective e
  rw [assignments_at, assignments_at]
  rcases k with ⟨p, i⟩ | ⟨v, i⟩
  · apply hx
    have h := (serial p.val.1 p.val.2 i).property
    change src (serial p.val.1 p.val.2 i).val = u ∨ dst (serial p.val.1 p.val.2 i).val = u at he
    change u = p.val.1 ∨ u = p.val.2
    grind
  · have h := (serial v v i).property
    change src (serial v v i).val = u ∨ dst (serial v v i).val = u at he
    have hv : v = u := by grind
    subst v
    exact congrFun hz i

variable (hd : ∀ u, Fintype.card {e // src e = u ∨ dst e = u} ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)
variable {F : Type} [Field F] (g : Fin R → (M → Bool) → F)

def tally (u : Fin R) (x : Virtual (count src dst) → Bool) : F :=
  ∑ z : Private src dst u → Bool,
    g u (assignments src dst serial (x, Function.update (fun _ _ => false) u z))

def worker (u : Fin R) (t : Fin (n / 4) → Bool) : F :=
  site (count_symm src dst) (fun u => (count_le src dst u).trans (hd u)) hn
    (tally src dst serial g) u t

theorem contract [DecidableEq M]
    (hg : ∀ u x y, (∀ e, src e = u ∨ dst e = u → x e = y e) → g u x = g u y) :
    (∑ x, ∏ u, g u x) = ∑ y, ∏ u, worker src dst serial hd hn g u (view u y) := by
  have ht (u : Fin R) (x x' : Virtual (count src dst) → Bool)
      (hx : ∀ b, sees u b.1 → x b = x' b) :
      tally src dst serial g u x = tally src dst serial g u x' := by
    apply Finset.sum_congr rfl
    intro z _
    exact hg _ _ _ (assignments_local src dst serial u _ _ _ _ hx rfl)
  unfold worker
  rw [← eval _ _ _ _ ht, ← (assignments src dst serial).sum_comp, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro x _
  unfold tally
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.prod_congr rfl
  intro u _
  exact hg _ _ _ (assignments_local src dst serial u _ _ _ _ (fun _ _ => rfl)
    (by simp))

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Links
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Encoded

open Classical
variable {R n : ℕ} {M : Type} (src dst : M → Fin R)
variable (alph : M → Type) (w : M → ℕ) (code : ∀ e, alph e ↪ (Fin (w e) → Bool))

abbrev Shared := {e // src e ≠ dst e}
abbrev Bits := Σ e : Shared src dst, Fin (w e.val)
abbrev Local (u : Fin R) := (e : {e // src e = u ∨ dst e = u}) → alph e.val

abbrev left (b : Bits src dst w) := src b.1.val
abbrev right (b : Bits src dst w) := dst b.1.val

def restrict (u : Fin R) (x : ∀ e, alph e) : Local src dst alph u :=
  fun e => x e.val

def agrees (u : Fin R) (b : Bits src dst w → Bool) (t : Local src dst alph u) : Prop :=
  ∀ (e : Shared src dst) (he : src e.val = u ∨ dst e.val = u) (j : Fin (w e.val)),
    code e.val (t ⟨e.val, he⟩) j = b ⟨e, j⟩

private abbrev State := (Bits src dst w → Bool) × ((u : Fin R) → Local src dst alph u)

private def encode (x : ∀ e, alph e) : State src dst alph w :=
  (fun b => code b.1.val (x b.1.val) b.2, fun u => restrict src dst alph u x)

private theorem injective : Function.Injective (encode src dst alph w code) := by
  intro x y he
  funext e
  exact congrArg (fun s : State src dst alph w => s.2 (src e) ⟨e, .inl rfl⟩) he

private theorem coherent (s : State src dst alph w) :
    (∀ u, agrees src dst alph w code u s.1 (s.2 u)) ↔
      ∃ x, encode src dst alph w code x = s := by
  constructor
  · intro ok
    let x (e : M) := s.2 (src e) ⟨e, .inl rfl⟩
    refine ⟨x, Prod.ext ?_ ?_⟩
    · funext ⟨e, j⟩
      exact ok (src e.val) e (.inl rfl) j
    · funext u ⟨e, he⟩
      by_cases h : src e = u
      · subst u; rfl
      · have hne : src e ≠ dst e := fun heq => h (heq.trans (he.resolve_left h))
        apply (code e).injective
        funext j
        exact (ok (src e) ⟨e, hne⟩ (.inl rfl) j).trans (ok u ⟨e, hne⟩ he j).symm
  · rintro ⟨x, rfl⟩ _ _ _ _
    rfl

variable [Fintype M] [∀ e, Fintype (alph e)]

theorem load (u : Fin R) :
    Fintype.card {b : Bits src dst w // left src dst w b = u ∨ right src dst w b = u} =
      ∑ e ∈ Finset.univ.filter (fun e => src e ≠ dst e ∧ (src e = u ∨ dst e = u)), w e := by
  let T := {e // src e ≠ dst e ∧ (src e = u ∨ dst e = u)}
  let E : {b : Bits src dst w // left src dst w b = u ∨ right src dst w b = u} ≃
      (Σ e : T, Fin (w e.val)) := {
    toFun := fun b => ⟨⟨b.1.1.val, b.1.1.property, b.2⟩, b.1.2⟩
    invFun := fun s => ⟨⟨⟨s.1.val, s.1.property.1⟩, s.2⟩, s.1.property.2⟩
    left_inv _ := rfl
    right_inv _ := rfl
  }
  rw [Fintype.card_congr E, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  exact (Finset.sum_subtype _ (by simp) w).symm

variable [DecidableEq M]
variable (hd : ∀ u, ∑ e ∈ Finset.univ.filter
  (fun e => src e ≠ dst e ∧ (src e = u ∨ dst e = u)), w e ≤ n / 64) (hn : 64 * R ^ 2 ≤ n)

variable {F : Type} [Field F] (g : Fin R → (∀ e, alph e) → F)

def localize (u : Fin R) (t : Local src dst alph u) : F :=
  if h : Nonempty (∀ e, alph e) then
    g u (fun e => if he : src e = u ∨ dst e = u then t ⟨e, he⟩ else (choice h) e)
  else 0

def bitSite (u : Fin R) (b : Bits src dst w → Bool) : F :=
  ∑ t, if agrees src dst alph w code u b t then localize src dst alph g u t else 0

private theorem bitSite_local (u : Fin R) (x y : Bits src dst w → Bool)
    (he : ∀ e, left src dst w e = u ∨ right src dst w e = u → x e = y e) :
    bitSite src dst alph w code g u x = bitSite src dst alph w code g u y := by
  have ho (t) : agrees src dst alph w code u x t ↔ agrees src dst alph w code u y t :=
    ⟨fun h e h' j => (h e h' j).trans (he ⟨e, j⟩ h'),
      fun h e h' j => (h e h' j).trans (he ⟨e, j⟩ h').symm⟩
  simp only [bitSite, ho]

private theorem bit_sum
    (hg : ∀ u x y, (∀ e, src e = u ∨ dst e = u → x e = y e) → g u x = g u y) :
    (∑ x, ∏ u, g u x) = ∑ b, ∏ u, bitSite src dst alph w code g u b := by
  let enc := encode src dst alph w code
  let ok := agrees src dst alph w code
  let v := localize src dst alph g
  have hv (u) (x) : v u ((enc x).2 u) = g u x := by
    unfold v localize
    rw [dite_eq_left (show Nonempty (∀ e, alph e) from ⟨x⟩)]
    exact hg _ _ _ (fun e he => by rw [dite_eq_left he]; rfl)
  have heq (s : State src dst alph w) :
      (∑ x, if enc x = s then ∏ u, g u x else 0) =
        ∏ u, if ok u s.1 (s.2 u) then v u (s.2 u) else 0 := by
    by_cases h : ∀ u, ok u s.1 (s.2 u)
    · obtain ⟨x, hx⟩ := (coherent src dst alph w code s).mp h
      change enc x = s at hx
      simp only [h, ite_true]
      rw [← hx]
      have hi : Function.Injective enc := injective src dst alph w code
      simp only [hi.eq_iff, Finset.sum_ite_eq', Finset.mem_univ, ite_true, hv]
    · have hn (x) : enc x ≠ s :=
        fun e => h ((coherent src dst alph w code s).mpr ⟨x, e⟩)
      obtain ⟨u, hu⟩ := not_forall.mp h
      simp only [hn, ite_false, Finset.sum_const_zero]
      exact (Finset.prod_eq_zero (Finset.mem_univ u) (ite_eq_right hu)).symm
  calc
    _ = ∑ x, ∑ s, if enc x = s then ∏ u, g u x else 0 := by simp
    _ = ∑ s, ∑ x, if enc x = s then ∏ u, g u x else 0 := Finset.sum_comm
    _ = _ := by
      simp_rw [heq]
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro b _
      unfold bitSite
      rw [Fintype.prod_sum]

def worker (serial : Links.Numbering (left src dst w) (right src dst w)) :
    Fin R → (Fin (n / 4) → Bool) → F :=
  Links.worker _ _ serial (fun u => (load src dst w u).le.trans (hd u)) hn
    (bitSite src dst alph w code g)

theorem contract
    (hg : ∀ u x y, (∀ e, src e = u ∨ dst e = u → x e = y e) → g u x = g u y)
    (serial : Links.Numbering (left src dst w) (right src dst w) :=
      fun _ _ => (Fintype.equivFin _).symm) :
    (∑ x, ∏ u, g u x) =
      ∑ y, ∏ u, worker src dst alph w code hd hn g serial u (Links.view u y) := by
  rw [bit_sum src dst alph w code g hg]
  exact Links.contract _ _ serial _ hn _ (bitSite_local src dst alph w code g)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Encoded
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Spectral Finset
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (s : Packet n r d → A.I) (u : Worker r)

private theorem owner_plan (x : Label n r) :
    A.owner hn N (A.report hn s) x = (A.plan hn N s).base x := by
  rw [owner, report_groups]
  rfl

private theorem shared_plan (p : Packet n r d) :
    A.shared N (A.report hn s) (packetClass hn (A.report hn s).1 p) = true ↔
      ¬(A.plan hn N s).marked p := by
  rw [shared, decide_eq_true_eq, report_groups]
  change (_ ∉ _ ∧ _ ∉ _) ↔ ¬ ∃ b, group p.1 (A.report hn s).1 b ∈ _
  simp only [packetClass, Bool.exists_bool, not_or]

private def bill (R : A.Report r d) (e : Edge n r d h) (k : ℕ) : ℕ :=
  if A.src hn N R e ≠ A.dst hn N R e ∧ (A.src hn N R e = u ∨ A.dst hn N R e = u)
    then k else 0

private theorem class_sumFromSiteBound :
    let R := A.report hn s
    ∑ c, A.bill hn N u R (.inr c) (A.classWidth R c) =
      ∑ p, A.bill hn N u R (.inr (packetClass hn R.1 p)) ((A.plan hn N s).q p) := by
  intro R
  let f (c : Class r) (z : A.I) := A.bill hn N u R (.inr c)
    (A.cross z R.1 + Nat.clog 2 (Fintype.card A.I))
  calc
    _ = A.total R f := by
      unfold total
      conv_rhs => rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro c _
      unfold f bill classWidth
      split <;> simp_all
    _ = _ := A.total_counts hn s R.1 f

private abbrev Index (n h : ℕ) := Bool × Cube n × Fin h

private def positionPair : Packet n r d × Index n h ≃ Position n r d h × Bool where
  toFun t := ((t.1, t.2.2), t.2.1)
  invFun t := (t.1.1, t.2, t.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem packet_bill (p : Packet n r d) :
    let R := A.report hn s
    let π := A.plan hn N s
    (∑ k, A.bill hn N u R (.inl (positionPair (p, k))) 1) +
      A.bill hn N u R (.inr (packetClass hn R.1 p)) (π.q p) ≤ π.slotsAt h u p := by
  intro R π
  let c := packetClass hn R.1 p
  let e (k : Index n h) : Edge n r d h := .inl (positionPair (p, k))
  let T := {m : π.Message h p // π.sender p m = u ∨ π.receiver p m = u}
  change (∑ k, A.bill hn N u R (e k) 1) + A.bill hn N u R (.inr c) (π.q p) ≤ Fintype.card T
  have hm : A.shared N R c = true ↔ ¬π.marked p := A.shared_plan hn N s p
  have hd (k) : A.dst hn N R (e k) = if A.shared N R c then A.src hn N R (e k)
      else .packet c.2.2 := rfl
  by_cases hs : A.shared N R c = true
  · have hb (k) : A.bill hn N u R (e k) 1 = 0 := by simp [bill, hd, hs]
    simp only [hb, sum_const_zero, zero_add]
    simp only [bill, src, dst, hs, ite_true]
    split
    · rename_i hu
      let f : Fin (π.q p) → T := fun i => ⟨.inr ⟨i, hm.mp hs⟩, hu.2⟩
      have hf : Function.Injective f := by
        intro i j he
        exact congrArg Subtype.val (Sum.inr.inj (congrArg Subtype.val he))
      simpa using Fintype.card_le_of_injective f hf
    · exact Nat.zero_le _
  · have hb : A.bill hn N u R (.inr c) (π.q p) = 0 := by simp [bill, src, dst, hs]
    rw [hb, add_zero]
    let P (k : Index n h) := A.src hn N R (e k) = u ∨ Worker.packet c.2.2 = u
    have he (k) : A.bill hn N u R (e k) 1 ≤ if P k then 1 else 0 := by
      simp only [bill, hd, ite_eq_right hs, P]
      split_ifs <;> grind
    refine (sum_le_sum (fun k _ => he k)).trans ?_
    rw [sum_boole, ← Fintype.card_subtype]
    have marked : π.marked p := by tauto
    have hu (k : Index n h) : A.src hn N R (e k) = π.sender p (.inl ⟨k, marked⟩) :=
      owner_plan A hn N s _
    let f : {k // P k} → T := fun k =>
      ⟨.inl ⟨k.val, marked⟩, k.2.imp (fun h => (hu _).symm.trans h) id⟩
    apply Fintype.card_le_of_injective f
    intro i j he
    apply Subtype.ext
    have e := Sum.inl.inj (congrArg Subtype.val he)
    exact congrArg (fun x : {_k : Index n h // π.marked p} => x.val) e

theorem site_bound (hb : 128 * ∑ p, (A.plan hn N s).slotsAt h u p ≤ N) :
    let R := A.report hn s
    128 * ∑ e ∈ univ.filter (fun e => A.src hn N R e ≠ A.dst hn N R e ∧
      (A.src hn N R e = u ∨ A.dst hn N R e = u)), A.size R e ≤ N := by
  intro R
  apply le_trans _ hb
  apply Nat.mul_le_mul_left
  rw [sum_filter]
  change (∑ e, A.bill hn N u R e (A.size R e)) ≤ _
  rw [Fintype.sum_sum_type]
  simp only [size]
  rw [← positionPair.sum_comp, Fintype.sum_prod_type, class_sumFromSiteBound, ← sum_add_distrib]
  exact sum_le_sum (fun p _ => A.packet_bill hn N s u p)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Classical
variable {F : Type} [Field F] {n h r d : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d)

def symbolCode (e : Edge n r d h) : A.symbol hn N R e ↪ (Fin (A.size R e) → Bool) :=
  match e with
  | .inl _ => ⟨fun b _ => b, fun _ _ he => congrFun he (0 : Fin 1)⟩
  | .inr c => A.alphabetCode hn N R c

private def coordinates : A.Assignment hn N R ≃
    (Packet n r d → Block n h) × (Packet n r d → Block n h) ×
      ((c : Class r) → A.Alphabet hn N R c) where
  toFun a := (A.rows a false, A.rows a true, fun c => a (.inr c))
  invFun z
    | .inl ((p, i), false) => z.1 p i
    | .inl ((p, i), true) => z.2.1 p i
    | .inr c => z.2.2 c
  left_inv a := by
    funext e
    rcases e with ⟨⟨p, i⟩, b⟩ | c
    · cases b <;> rfl
    · rfl
  right_inv _ := rfl

theorem sum_assignment (f : (Packet n r d → Block n h) → (Packet n r d → Block n h) →
    ((c : Class r) → A.Alphabet hn N R c) → F) :
    (∑ a : A.Assignment hn N R, f (A.rows a false) (A.rows a true) (fun c => a (.inr c))) =
      ∑ x, ∑ y, ∑ z, f x y z := by
  let _ : Fintype (Packet n r d → Block n h) := inferInstance
  let _ : Fintype ((c : Class r) → A.Alphabet hn N R c) := inferInstance
  rw [← (A.coordinates hn N R).symm.sum_comp]
  simp only [Fintype.sum_prod_type]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

private def pools (r : ℕ) : Worker r ≃ Fin 3 × Fin r where
  toFun
    | .home i => (0, i)
    | .station i => (1, i)
    | .packet i => (2, i)
  invFun v := if v.1 = 0 then .home v.2 else if v.1 = 1 then .station v.2 else .packet v.2
  left_inv w := by cases w <;> rfl
  right_inv v := by obtain ⟨i, j⟩ := v; fin_cases i <;> rfl

def Worker.index (r : ℕ) : Worker r ≃ Fin (3 * r) :=
  (pools r).trans finProdFinEquiv

namespace Expansion

open Classical
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d)

def budget : Prop :=
  ∀ u : Worker r, 128 * ∑ e ∈ Finset.univ.filter (fun e => A.src hn N R e ≠ A.dst hn N R e ∧
    (A.src hn N R e = u ∨ A.dst hn N R e = u)), A.size R e ≤ N

theorem report_budget (s : Packet n r d → A.I)
    (hb : ∀ u, 128 * ∑ p, (A.plan hn N s).slotsAt h u p ≤ N) :
    A.budget hn N (A.report hn s) := fun u => A.site_bound hn N s u (hb u)

variable (idx : Worker r ≃ Fin (3 * r))

private theorem indexed (hb : A.budget hn N R) (i : Fin (3 * r)) :
    ∑ e ∈ Finset.univ.filter (fun e => idx (A.src hn N R e) ≠ idx (A.dst hn N R e) ∧
      (idx (A.src hn N R e) = i ∨ idx (A.dst hn N R e) = i)), A.size R e ≤ N / 64 := by
  obtain ⟨u, rfl⟩ := idx.surjective i
  have hb' := hb u
  simp only [ne_eq, idx.injective.eq_iff] at hb' ⊢
  omega

abbrev Serial :=
  Links.Numbering (Encoded.left (idx ∘ A.src hn N R) (idx ∘ A.dst hn N R) (A.size R))
    (Encoded.right (idx ∘ A.src hn N R) (idx ∘ A.dst hn N R) (A.size R))

variable (hb : A.budget hn N R) (hN : 64 * (3 * r) ^ 2 ≤ N)
  (g : Worker r → A.Assignment hn N R → F)

def processor (serial : A.Serial hn N R idx) : Fin (3 * r) → (Fin (N / 4) → Bool) → F :=
  Encoded.worker (idx ∘ A.src hn N R) (idx ∘ A.dst hn N R) (A.symbol hn N R) (A.size R)
    (A.symbolCode hn N R) (A.indexed hn N R idx hb) hN (g ∘ idx.symm) serial

theorem physical
    (hg : ∀ u x y, (∀ e, A.src hn N R e = u ∨ A.dst hn N R e = u → x e = y e) → g u x = g u y)
    (serial : A.Serial hn N R idx := fun _ _ => (Fintype.equivFin _).symm) :
    (∑ a, ∏ u, g u a) =
      ∑ y, ∏ u, A.processor hn N R idx hb hN g serial u (Links.view u y) := by
  calc
    _ = ∑ a, ∏ i, g (idx.symm i) a := by
      apply Finset.sum_congr rfl
      intro a _
      exact (idx.symm.prod_comp (fun u => g u a)).symm
    _ = _ := by
      apply Encoded.contract (idx ∘ A.src hn N R) (idx ∘ A.dst hn N R) (A.symbol hn N R)
        (A.size R) (A.symbolCode hn N R) (A.indexed hn N R idx hb) hN (g ∘ idx.symm) _ serial
      intro i x y he
      apply hg
      intro e h
      exact he e (h.imp idx.eq_symm_apply.mp idx.eq_symm_apply.mp)

end Expansion
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

abbrev Pin (N l b r : ℕ) := (Fin (3 * r) × Fin l) ⊕ Fin b ⊕ Links.Slot (3 * r) N

namespace Pin

variable {N l b r : ℕ}

def position : Pin N l b r → Fin l ⊕ Fin b ⊕ Fin (N / 4)
  | .inl (_, i) => .inl i
  | .inr (.inl i) => .inr (.inl i)
  | .inr (.inr i) => .inr (.inr (Links.address i))

def literal (y : Pin N l b r → Bool) (u : Fin (3 * r)) (i : Fin l) := y (.inl (u, i))

def broadcast (y : Pin N l b r → Bool) (i : Fin b) := y (.inr (.inl i))

def link (y : Pin N l b r → Bool) (i : Links.Slot (3 * r) N) := y (.inr (.inr i))

variable (f : Fin l ⊕ Fin b ⊕ Fin (N / 4) → Worker r)

def dst (e : Pin N l b r) : Worker r := f e.position

def src (e : Pin N l b r) : Worker r :=
  match e with
  | .inl (u, _) => (Worker.index r).symm u
  | .inr _ => dst f e

end Pin
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Pin

open Finset
variable {F : Type} [Field F] {N l b r : ℕ}

def mask (F : Type) [Field F] (u : Worker r) (s : Fin l → Bool) (y : Pin N l b r → Bool) : F :=
  if literal y (Worker.index r u) = s then 1 else 0

theorem mask_local (u : Worker r) (s : Fin l → Bool) (y z : Pin N l b r → Bool)
    (f : Fin l ⊕ Fin b ⊕ Fin (N / 4) → Worker r) (he : ∀ e, src f e = u → y e = z e) :
    mask F u s y = mask F u s z := by
  have h : literal y (Worker.index r u) = literal z (Worker.index r u) :=
    funext (fun i => he (.inl (Worker.index r u, i)) ((Worker.index r).symm_apply_apply u))
  rw [mask, mask, h]

private theorem masks (ξ : Fin (3 * r) → Fin l → Bool) (y : Pin N l b r → Bool) :
    (∏ u, mask F u (ξ (Worker.index r u)) y) = if literal y = ξ then 1 else 0 := by
  by_cases h : literal y = ξ
  · simp [mask, h]
  · rw [ite_eq_right h]
    obtain ⟨u, hu⟩ := Function.ne_iff.mp h
    refine prod_eq_zero (mem_univ ((Worker.index r).symm u)) ?_
    simp [mask, hu]

private def coordinates (N l b r : ℕ) :
    (Pin N l b r → Bool) ≃ (Fin (3 * r) → Fin l → Bool) × (Fin b → Bool) × (Links.Slot (3 * r) N → Bool) :=
  (Equiv.sumPiEquivProdPi (fun _ => Bool)).trans
    ((Equiv.curry _ _ _).prodCongr (Equiv.sumPiEquivProdPi (fun _ => Bool)))

theorem sum_masks (ξ : Fin (3 * r) → Fin l → Bool)
    (g : (Fin (3 * r) → Fin l → Bool) → (Fin b → Bool) → (Links.Slot (3 * r) N → Bool) → F) :
    (∑ y : Pin N l b r → Bool, (∏ u, mask F u (ξ (Worker.index r u)) y) *
      g (literal y) (broadcast y) (link y)) = ∑ z, ∑ t, g ξ z t := by
  simp only [masks]
  rw [← (coordinates N l b r).symm.sum_comp, Fintype.sum_prod_type]
  change (∑ a, ∑ x : (Fin b → Bool) × (Links.Slot (3 * r) N → Bool),
    (if a = ξ then (1 : F) else 0) * g a x.1 x.2) = _
  rw [sum_comm]
  simp only [ite_mul, one_mul, zero_mul, sum_ite_eq', mem_univ, ite_true]
  rw [Fintype.sum_prod_type]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Pin
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Install

private def optionSlots {V : Type} (I : Option V → Type) :
    I none ⊕ (Σ v : V, I (some v)) ≃ (Σ v, I v) where
  toFun := Sum.elim (Sigma.mk none) (fun p => ⟨some p.1, p.2⟩)
  invFun
    | ⟨none, i⟩ => .inl i
    | ⟨some v, i⟩ => .inr ⟨v, i⟩
  left_inv := by rintro (i|⟨v, i⟩) <;> rfl
  right_inv := by rintro ⟨_|v, i⟩ <;> rfl

theorem BNet.sigma {F : Type} [Field F] {V : Type} [Fintype V]
    {I J : V → Type} [∀ v, Fintype (I v)] [∀ v, Fintype (J v)]
    (f : ∀ v, (I v → Bool) → J v → Bool) {m : V → ℕ} (h : ∀ v, BNet F (f v) (m v)) :
    BNet F (fun (x : (Σ v, I v) → Bool) (j : Σ v, J v) =>
      f j.1 (fun i => x ⟨j.1, i⟩) j.2) (∑ v, m v) := by
  classical
  revert V
  apply Fintype.induction_empty_option
  · intro A B _ e ih I J _ _ f m h
    let := Fintype.ofEquiv B e.symm
    have k := ih (fun v => f (e v)) (fun v => h (e v))
    rw [← e.sum_comp m]
    let p := Equiv.sigmaCongrLeft (β := J) e
    convert k.rename (Equiv.sigmaCongrLeft e) p using 1
    funext x j
    obtain ⟨y, rfl⟩ := p.surjective j
    let g (z : Σ v, J (e v)) := f (e z.1) (fun i => x ⟨e z.1, i⟩) z.2
    exact congrArg g (p.symm_apply_apply y).symm
  · intro I J _ _ f m h
    let : IsEmpty (Σ v, I v) := ⟨fun p => p.1.elim⟩
    let : IsEmpty (Σ v, J v) := ⟨fun p => p.1.elim⟩
    apply BNet.of_layout (a := .unit) (b := .unit) (Equiv.equivEmpty _) (Equiv.equivEmpty _)
    rw [Fintype.sum_empty]
    exact DNet.id F .unit
  · intro V _ ih I J _ _ f m h
    have k := ih (fun v => f (some v)) (fun v => h (some v))
    rw [Fintype.sum_option]
    convert ((h none).parallel k).rename (optionSlots I) (optionSlots J) using 1
    funext x j
    rcases j with ⟨_|v, j⟩ <;> rfl

theorem BNet.collect {F I J V : Type} [Field F] [Fintype I] [Fintype J] [Fintype V]
    (f : V → (I → Bool) → J → Bool) {m : ℕ} (h : ∀ v, BNet F (f v) m) :
    BNet F (fun x (t : V × J) => f t.1 x t.2)
      (Fintype.card I + Fintype.card V * (2 * Fintype.card I + m)) := by
  have k := ((BNet.sigma f h).pull (fun p => p.2)).rename (Equiv.refl I) (Equiv.sigmaEquivProd V J)
  apply k.mono
  simp only [Fintype.card_sigma, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id]
  exact le_of_eq (by ring)

namespace Weight

theorem sigma_prod {F : Type} [Field F] {V : Type} [Fintype V]
    {I : V → Type} [∀ v, Fintype (I v)]
    (f : ∀ v, (I v → Bool) → F) {m : V → ℕ} (h : ∀ v, Weight F (f v) (m v)) :
    Weight F (fun x : (Σ v, I v) → Bool => ∏ v, f v (fun i => x ⟨v, i⟩)) (∑ v, m v) := by
  classical
  revert V
  apply Fintype.induction_empty_option
  · intro A B _ e ih I _ f m h
    let := Fintype.ofEquiv B e.symm
    have k := ih (fun v => f (e v)) (fun v => h (e v))
    rw [← e.sum_comp m]
    convert k.rename (Equiv.sigmaCongrLeft e) using 1
    funext x
    rw [← e.prod_comp]
    rfl
  · intro I _ f m h
    have : IsEmpty (Σ v, I v) := ⟨fun p => p.1.elim⟩
    apply of_layout (a := .unit) (Equiv.equivEmpty _)
    exact ⟨0, Nat.zero_le _, by simpa using (Net.empty (F := F))⟩
  · intro V _ ih I _ f m h
    have k := ih (fun v => f (some v)) (fun v => h (some v))
    rw [Fintype.sum_option]
    convert ((h none).parallel k).rename (optionSlots I) using 1
    funext x
    rw [Fintype.prod_option]
    rfl

theorem branch {F I : Type} [Field F] [Fintype I] {f : (I → Bool) → F} {m : ℕ}
    (h : Weight F f m) :
    Weight F (fun x : Unit ⊕ I → Bool => if x (.inl ()) then f (x ∘ Sum.inr) else 1)
      (1000 * (m + Fintype.card I + 1)) := by
  have hf (b : Unit → Bool) :
      Weight F (fun x => if b () then f x else 1) (m + Fintype.card I) := by
    by_cases hb : b () = true
    · simpa [hb] using h.mono (Nat.le_add_right m (Fintype.card I))
    · intro a i
      obtain ⟨v, hv, hs⟩ := DNet.discard F a
      refine ⟨v, ?_, ?_⟩
      · rw [Fintype.card_congr i, card_slots]
        omega
      · simpa [hb] using hs
  apply (switch _ hf).mono
  simp [switchCost, localCost]
  omega

end Weight
end OAI.LinearAlgebra.MatrixExponent.Install
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Install
variable {F : Type} [Field F] {a b : Wire}

def arity (T : Table F) : ℕ := wd T.1 + wd T.2.1

def Cheap (F : Type) [Field F] (K q : ℕ) : Set (Table F) :=
  {T | ∃ m ≤ (1 + arity T) * K * (1 + Nat.clog 2 (1 + arity T)) ^ q, Net F T.1 T.2.1 T.2.2 m}

abbrev PortsOf (T : Table F) := slots T.1 ⊕ slots T.2.1

def weight (T : Table F) (s : PortsOf T → Bool) : F :=
  T.2.2 ((bits T.1).symm (s ∘ Sum.inl)) ((bits T.2.1).symm (s ∘ Sum.inr))

private theorem of_net {k : Val a → Val b → F} {m : ℕ} (h : Net F a b k m) :
    Weight F (weight ⟨a, b, k⟩) (m + wd b) := by
  have t := ((h.par (Tagged.cap b)).pre (.assoc a b b)).post (.swap _ _)
  apply Weight.of_layout (a := .pair a b) (.refl _)
  refine ⟨m + wd b, le_rfl, ?_⟩
  convert t.trace using 1
  funext x y
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  change k ((bits a).symm (bits a x.1)) ((bits b).symm (bits b x.2)) = _
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

def rate (K q D : ℕ) := 2 + K * (1 + Nat.clog 2 (1 + D)) ^ q

theorem weight_cheap {T : Table F} {K q D : ℕ} (hd : arity T ≤ D)
    (ht : arity T ≤ 3 ∨ T ∈ Cheap F K q) :
    Weight F (weight T) ((1 + arity T) * rate K q D) := by
  have hi : wd T.2.1 ≤ arity T := Nat.le_add_left _ _
  rcases ht with ht | ⟨m, hm, hn⟩
  · refine (of_net (Net.table _ _ T.2.2 ht)).mono ?_
    unfold rate
    exact (Nat.add_le_add_left hi 1).trans (Nat.le_mul_of_pos_right _ (by omega))
  · refine (of_net hn).mono ?_
    calc
      _ ≤ (1 + arity T) * K * (1 + Nat.clog 2 (1 + arity T)) ^ q + arity T := Nat.add_le_add hm hi
      _ ≤ (1 + arity T) * K * (1 + Nat.clog 2 (1 + D)) ^ q + arity T := by gcongr
      _ ≤ _ := by unfold rate; ring_nf; omega

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Install Coloring
variable {F I J : Type} [Field F] {w m n : ℕ}

def digits (w k : ℕ) : slots (word w) → Bool := (Control.decode w).symm (Fin.ofNat (2 ^ w) k)

def Register (F : Type) [Field F] (w : ℕ) (f : (I → Bool) → ℕ) (m : ℕ) :=
  BNet F (fun x => digits w (f x)) m

namespace Register

variable {f : (I → Bool) → ℕ}

theorem mono (h : Register F w f m) (le : m ≤ n) : Register F w f n := BNet.mono h le

theorem rename (h : Register F w f m) (e : I ≃ J) :
    Register F w (fun x => f (x ∘ e)) m := BNet.rename h e (.refl _)

theorem const [Fintype I] (k : ℕ) :
    Register F w (fun _ : I → Bool => k) (Fintype.card I + 16 * w) := by
  have h : Depends (fun _ : I → Bool => digits w k) 0 :=
    fun _ => ⟨∅, by simp, fun _ _ _ => rfl⟩
  simpa [Register, localCost] using h.bnet F

private theorem of_bit (k : ℕ) :
    Register F w (fun x : Unit → Bool => if x () then k else 0) (1 + 34 * w) := by
  have h : Depends (fun x : Unit → Bool => digits w (if x () then k else 0)) 1 := by
    intro i
    exact ⟨{()}, by simp, fun x y h => by simp only [h () (by simp)]⟩
  simpa [Register, localCost] using h.bnet F

theorem add_disjoint [Fintype I] [Fintype J] {g : (J → Bool) → ℕ}
    (h : Register F w f m) (k : Register F w g n) :
    Register F w (fun x => f (x ∘ Sum.inl) + g (x ∘ Sum.inr)) (m + n + 10000 * (1 + w)) := by
  have hb := (BNet.parallel h k).comp (numeric_add F w)
  unfold Register
  convert hb using 1
  funext x
  let i := f (x ∘ Sum.inl)
  let j := g (x ∘ Sum.inr)
  change digits w (i + j) = (Control.decode w).symm
    (Control.decode w (digits w i) + Control.decode w (digits w j))
  simp only [digits, Equiv.apply_symm_apply]
  exact congrArg _ (Fin.ext (Nat.add_mod i j (2 ^ w)))

private def optionEquiv (I : Type) : Unit ⊕ I ≃ Option I :=
  ⟨Sum.elim (fun _ => none) some, fun x => x.elim (.inl ()) Sum.inr,
    by rintro (_|_) <;> rfl, by rintro (_|_) <;> rfl⟩

theorem weighted [Fintype I] (F : Type) [Field F] (w : ℕ) (k : I → ℕ) :
    Register F w (fun x => ∑ i, if x i then k i else 0)
      (20000 * (1 + Fintype.card I) * (1 + w)) := by
  classical
  revert I
  apply Fintype.induction_empty_option
  · intro A B _ e ih k
    let _ := Fintype.ofEquiv B e.symm
    rw [← Fintype.card_congr e]
    convert (ih (k ∘ e)).rename e using 1
    funext x
    rw [← e.sum_comp]
    rfl
  · intro k
    simp only [Fintype.sum_empty]
    exact (const 0).mono (by simp; omega)
  · intro I _ ih k
    have h := ((of_bit (F := F) (w := w) (k none)).add_disjoint (ih (k ∘ some))).rename (optionEquiv I)
    simp_rw [Fintype.sum_option]
    apply h.mono
    rw [Fintype.card_option]
    ring_nf
    omega

theorem less [Fintype I] {g : (I → Bool) → ℕ}
    (h : Register F w f m) (k : Register F w g n)
    (hf : ∀ x, f x < 2 ^ w) (hg : ∀ x, g x < 2 ^ w) :
    BNet F (fun x (_ : Unit) => decide (f x < g x)) (5 * Fintype.card I + m + n + 1000 * (1 + w)) := by
  have hb := (BNet.pair h k).comp (numeric_lt F w)
  convert hb using 1
  funext x i
  change _ = decide (Control.decode w (digits w (f x)) < Control.decode w (digits w (g x)))
  simp only [digits, Equiv.apply_symm_apply]
  change _ = decide (f x % 2 ^ w < g x % 2 ^ w)
  rw [Nat.mod_eq_of_lt (hf x), Nat.mod_eq_of_lt (hg x)]

end Register
end OAI.LinearAlgebra.MatrixExponent.Processor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Finset
variable {J : Type} [Fintype J] [LinearOrder J] (w : J → ℕ)

def start (j : J) := ∑ i ∈ univ.filter (fun i => i < j), w i

theorem start_le (j : J) (s : Finset J) (h : ∀ i ≤ j, i ∈ s) :
    start w j + w j ≤ ∑ i ∈ s, w i := by
  let t := univ.filter (fun i => i < j)
  have ht : insert j t ⊆ s := by
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · exact h _ le_rfl
    · exact h i (mem_filter.mp hi).2.le
  have hh := sum_le_sum_of_subset (f := w) ht
  rw [sum_insert (by simp [t])] at hh
  exact (Nat.add_comm _ _).le.trans hh

theorem start_left (i j : J) (h : i < j) : start w i + w i ≤ start w j :=
  start_le w i _ (fun _ hk => mem_filter.mpr ⟨mem_univ _, hk.trans_lt h⟩)

theorem serial_rank {t : ℕ} (ht : Fintype.card (Lex (Σ i, Fin (w i))) = t)
    (s : Lex (Σ i, Fin (w i))) :
    ((Fintype.orderIsoFinOfCardEq _ ht).symm s).val = start w s.1 + s.2.val := by
  let f (p : Lex (Σ i, Fin (w i))) : Fin t := ⟨start w p.1 + p.2.val, by
    have h := start_le w p.1 univ (fun _ _ => mem_univ _)
    have he : ∑ i, w i = t := by simpa using ht
    exact (Nat.add_lt_add_left p.2.isLt _).trans_le (h.trans_eq he)⟩
  have hm : StrictMono f := by
    intro p q hp
    rcases Sigma.Lex.lt_def.mp hp with hl|⟨he, hl⟩
    · exact ((Nat.add_lt_add_left p.2.isLt _).trans_le (start_left w _ _ hl)).trans_le
        (Nat.le_add_right _ _)
    · obtain ⟨i, u⟩ := p
      obtain ⟨j, v⟩ := q
      change i = j at he
      subst j
      exact Nat.add_lt_add_left hl _
  have hs := (Fintype.bijective_iff_injective_and_card f).2 ⟨hm.injective, by simpa using ht⟩
  rw [Subsingleton.elim (Fintype.orderIsoFinOfCardEq _ ht).symm
    (StrictMono.orderIsoOfSurjective f hm hs.2)]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Processor
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Fmt

open Coloring

abbrev rows (m d h : ℕ) (A : Format) : Format :=
  .vec m (.pair (.vec d (.addr m)) (.vec h A))

abbrev occ (d _h e k ℓ : ℕ) : Format :=
  .pair (.addr ℓ) (.vec e (.pair .bit (.pair (.addr d) (.addr k))))

theorem width_rows (m d h : ℕ) (A : Format) :
    (rows m d h A).width = 2 ^ m * (2 ^ d * m + 2 ^ h * A.width) := by
  simp [rows]

theorem width_occ (d h e k ℓ : ℕ) :
    (occ d h e k ℓ).width = ℓ + 2 ^ e * (1 + (d + k)) := by
  simp [occ]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Fmt
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

variable {F : Type} [Field F] {A B C D : Format} {u m n : ℕ} {L : Set (Table F)}

instance finiteObj (A : Format) : Finite A.obj := Finite.of_injective A.code A.code.injective

def names (A : Format) : A.pins ≃ slots (word A.width) := Fintype.equivOfCardEq (by simp [Format.width])

def view (A : Format) {a : Wire} (i : A.pins ≃ slots a) : Val a ≃ A.obj :=
  (bits a).trans ((i.symm.arrowCongr (.refl Bool)).trans A.code.symm)

theorem view_apply (A : Format) {a : Wire} (i : A.pins ≃ slots a) (x : Val a) :
    view A i x = A.code.symm (bits a x ∘ i) := rfl

def Kernel (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (f : A.obj → B.obj → F) (m : ℕ) : Prop :=
  ∀ (a b : Wire) (i : A.pins ≃ slots a) (j : B.pins ≃ slots b),
    ∃ s ≤ m, Wide F u L a b (fun x y => f (view A i x) (view B j y)) s

def Map (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (A B : Format) (f : A.obj → B.obj) (m : ℕ) : Prop :=
  Kernel F u L A B (fun x y => if f x = y then 1 else 0) m

namespace Kernel
variable {f : A.obj → B.obj → F}

theorem mono (h : Kernel F u L A B f m) (hm : m ≤ n) : Kernel F u L A B f n := by
  intro a b i j
  obtain ⟨s, hs, h⟩ := h a b i j
  exact ⟨s, hs.trans hm, h⟩

theorem widen {v : ℕ} {L' : Set (Table F)} (h : Kernel F u L A B f m)
    (hu : u ≤ v) (hl : L ⊆ L') : Kernel F v L' A B f m := by
  intro a b i j
  obtain ⟨s, hs, h⟩ := h a b i j
  exact ⟨s, hs, h.mono hu hl⟩

theorem of_layout {a b : Wire} (i : A.pins ≃ slots a) (j : B.pins ≃ slots b)
    (h : ∃ s ≤ m, Wide F u L a b (fun x y => f (view A i x) (view B j y)) s) :
    Kernel F u L A B f m := by
  intro c d k l
  obtain ⟨s, hs, hw⟩ := h
  refine ⟨s, hs, ?_⟩
  have hp := (hw.pre (rewire_reindex (i.symm.trans k))).post (rewire_reindex (j.symm.trans l))
  simpa [view_apply, reindex, Function.comp_def] using hp

theorem comp [Fintype B.obj] {g : B.obj → C.obj → F}
    (h : Kernel F u L A B f m) (k : Kernel F u L B C g n) :
    Kernel F u L A C (fun x z => ∑ y, f x y * g y z) (m + n) := by
  intro a c i l
  obtain ⟨s, hs, h⟩ := h a _ i (names B)
  obtain ⟨t, ht, k⟩ := k _ c (names B) l
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  have he (x : Val a) (z : Val c) :=
    (view B (names B)).sum_comp (fun y => f (view A i x) y * g y (view C l z))
  simpa only [he] using h.comp k

theorem par {g : C.obj → D.obj → F} (h : Kernel F u L A B f m) (k : Kernel F u L C D g n) :
    Kernel F u L (.pair A C) (.pair B D) (fun x y => f x.1 y.1 * g x.2 y.2) (m + n) := by
  obtain ⟨s, hs, h⟩ := h _ _ (names A) (names B)
  obtain ⟨t, ht, k⟩ := k _ _ (names C) (names D)
  exact of_layout (a := .pair _ _) (b := .pair _ _)
    ((names A).sumCongr (names C)) ((names B).sumCongr (names D))
    ⟨_, Nat.add_le_add hs ht, h.par k⟩

end Kernel

namespace Map
variable {f : A.obj → B.obj}

theorem mono (h : Map F u L A B f m) (hm : m ≤ n) : Map F u L A B f n := Kernel.mono h hm

theorem then_kernel {g : B.obj → C.obj → F} (h : Map F u L A B f m)
    (k : Kernel F u L B C g n) : Kernel F u L A C (fun x y => g (f x) y) (m + n) := by
  let _ := Fintype.ofFinite B.obj
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using Kernel.comp h k

theorem comp {g : B.obj → C.obj} (h : Map F u L A B f m) (k : Map F u L B C g n) :
    Map F u L A C (g ∘ f) (m + n) := h.then_kernel k

theorem par {g : C.obj → D.obj} (h : Map F u L A B f m) (k : Map F u L C D g n) :
    Map F u L (.pair A C) (.pair B D) (Prod.map f g) (m + n) := by
  unfold Map
  simpa only [Prod.ext_iff, Prod.map_fst, Prod.map_snd, ite_and, ite_mul, one_mul, zero_mul]
    using Kernel.par h k

theorem of_layout {a b : Wire} (i : A.pins ≃ slots a) (j : B.pins ≃ slots b)
    {g : Val a → Val b} (h : DWide F u L a b g m) (he : ∀ x, view B j (g x) = f (view A i x)) :
    Map F u L A B f m := by
  apply Kernel.of_layout i j
  obtain ⟨s, hs, hw⟩ := h
  refine ⟨s, hs, ?_⟩
  simpa only [← he, Equiv.apply_eq_iff_eq] using hw

theorem circuit (hu : 3 ≤ u) (h : Circuit F A B f m) : Map F u L A B f (4 * m) := by
  apply of_layout (names A) (names B) (DWide.of_dnet hu (h _ _ (names A) (names B)))
  intro x
  exact (view B (names B)).apply_symm_apply _

end Map
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

universe v

structure Snapshot (F : Type) (x y : Wire) where
  state : Type v
  eval : state → Val x → Val y → F
  port : Format
  encode : state → Val x → Val y → port.obj

variable {F : Type} [Field F] {x y : Wire} {u m n : ℕ} {L : Set (Table F)}
  {X Y Z : Snapshot.{v} F x y}

def Expands (X Y : Snapshot.{v} F x y) (f : X.port.obj → Y.port.obj → F) : Prop :=
  ∀ s : X.state, ∃ (I : Type) (_ : Fintype I) (q : I → Y.state) (c : I → F),
    (∀ a b, X.eval s a b = ∑ i, c i * Y.eval (q i) a b) ∧
    ∀ a b r, f (X.encode s a b) r = ∑ i, if Y.encode (q i) a b = r then c i else 0

def Transforms (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (X Y : Snapshot.{v} F x y) (m : ℕ) : Prop :=
  ∃ f, Kernel F u L X.port Y.port f m ∧ Expands X Y f

private theorem contract {I R : Type} [Fintype I] [Fintype R] (q : I → R) (c : I → F) (f : R → F) :
    (∑ r, (∑ i, if q i = r then c i else 0) * f r) = ∑ i, c i * f (q i) := by
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp

theorem Expands.comp [Fintype Y.port.obj] {f g} (h : Expands X Y f) (k : Expands Y Z g) :
    Expands X Z (fun a b => ∑ y, f a y * g y b) := by
  intro s
  obtain ⟨I, _, q, c, hq, he⟩ := h s
  choose J fJ r d hr hd using fun i => k (q i)
  let _ : ∀ i, Fintype (J i) := fJ
  refine ⟨Σ i, J i, inferInstance, fun v => r v.1 v.2, fun v => c v.1 * d v.1 v.2, ?_, ?_⟩
  · intro a b
    simp only [hq, hr, Finset.mul_sum, Fintype.sum_sigma, mul_assoc]
  · intro a b t
    simp only [he]
    rw [contract, Fintype.sum_sigma]
    simp only [hd, Finset.mul_sum, mul_ite, mul_zero]

namespace Transforms

theorem mono (h : Transforms F u L X Y m) (hm : m ≤ n) : Transforms F u L X Y n :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.mono hm, he⟩

theorem widen {v : ℕ} {L' : Set (Table F)} (h : Transforms F u L X Y m) (hu : u ≤ v)
    (hs : L ⊆ L') : Transforms F v L' X Y m :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.widen hu hs, he⟩

theorem comp (h : Transforms F u L X Y m) (k : Transforms F u L Y Z n) :
    Transforms F u L X Z (m + n) := by
  let _ := Fintype.ofFinite Y.port.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  exact ⟨_, hf.comp hg, he.comp hg'⟩

theorem of_map (f : X.port.obj → Y.port.obj) (q : X.state → Y.state)
    (hm : Map F u L X.port Y.port f m)
    (he : ∀ s, X.eval s = Y.eval (q s))
    (hc : ∀ s a b, f (X.encode s a b) = Y.encode (q s) a b) :
    Transforms F u L X Y m := by
  refine ⟨_, hm, fun s => ⟨Unit, inferInstance, fun _ => q s, fun _ => 1, ?_, ?_⟩⟩
  · intro a b
    simp only [he, Fintype.sum_unique, one_mul]
  · intro a b r
    simp only [hc, Fintype.sum_unique]

theorem refl (hu : 3 ≤ u) (X : Snapshot.{v} F x y) :
    Transforms F u L X X (4 * X.port.width) :=
  of_map id id (Map.circuit hu (Circuit.id F _)) (fun _ => rfl) (fun _ _ _ => rfl)

end Transforms

def Finishes (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (X : Snapshot.{v} F x y) (m : ℕ) : Prop :=
  ∃ k : X.port.obj → F, Kernel F u L X.port (.wire .unit) (fun a _ => k a) m ∧
    ∀ s a b, k (X.encode s a b) = X.eval s a b

theorem Transforms.finish (h : Transforms F u L X Y m) (k : Finishes F u L Y n) :
    Finishes F u L X (m + n) := by
  let _ := Fintype.ofFinite Y.port.obj
  obtain ⟨f, hf, he⟩ := h
  obtain ⟨g, hg, hg'⟩ := k
  refine ⟨fun x => ∑ y, f x y * g y, hf.comp hg, fun s a b => ?_⟩
  obtain ⟨I, _, q, c, hq, hh⟩ := he s
  simp only [hh, contract, hg', hq]

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel

open Coloring Transcript
open scoped Classical

variable {F : Type} [Field F] {A B C : Format} {u m : ℕ} {L : Set (Table F)}

theorem of_weight (hu : 3 ≤ u) {f : ((A.pins ⊕ B.pins) → Bool) → F}
    (h : WideWeight F u L f m) :
    Kernel F u L A B (fun x y => f (Sum.elim (A.code x) (B.code y))) (m + 4 * B.width) := by
  intro a b i j
  obtain ⟨s, hs, k⟩ := h (.pair a b) (i.sumCongr j)
  obtain ⟨t, ht, hc⟩ := (Net.cup F b).includeWide (L := L) hu
  have hw := (((k.par hc).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  have hb := (Fintype.card_congr j).trans (card_slots b)
  refine ⟨s + t, Nat.add_le_add hs (by rw [Format.width, hb]; exact ht), ?_⟩
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at hw
  convert hw using 1
  funext x y
  simp only [view_apply, Equiv.apply_symm_apply]
  apply congrArg f
  funext p
  cases p <;> rfl

theorem factors {I Y : Type} [Fintype I] [Fintype Y] {Z : I → Type} [∀ i, Fintype (Z i)]
    (k : (i : I) → (Z i → Bool) → F) (r : (i : I) → Z i → (A.pins ⊕ B.pins) ⊕ Y)
    (cost : I → ℕ) (hu : 3 ≤ u) (h : ∀ i, WideWeight F u L (k i) (cost i)) :
    Kernel F u L A B (fun x y => weightedSum k r (Sum.elim (A.code x) (B.code y)))
      (8 * (A.width + B.width + Fintype.card Y) + 9 * (∑ i, cost i) + 4 * B.width) := by
  simpa only [Fintype.card_sum] using of_weight hu (wide_sum k r cost hu h)

private theorem free (a : Wire) : Net F .unit a (fun _ _ => 1) (wd a) := by
  induction a with
  | bit => exact .table _ _ _ (by decide)
  | unit => exact .empty
  | pair a b h k => simpa only [wd, one_mul] using (h.par k).pre (.unit' _)

theorem sum_hidden [Fintype C.obj] {f : (A.obj × C.obj) → B.obj → F}
    (hu : 3 ≤ u) (h : Kernel F u L (.pair A C) B f m) :
    Kernel F u L A B (fun a b => ∑ c, f (a, c) b) (m + 4 * C.width) := by
  intro a b i j
  let c := word C.width
  obtain ⟨s, hs, hk⟩ := h (.pair a c) b (i.sumCongr (names C)) j
  obtain ⟨t, ht, hf⟩ := (free (F := F) c).includeWide (L := L) hu
  have hw := ((hk.par hf).pre (.unit' _)).trace
  refine ⟨s + t, Nat.add_le_add hs (by simpa [c] using ht), ?_⟩
  simp only [mul_one] at hw
  convert hw using 1
  funext x y
  exact ((view C (names C)).sum_comp (fun z => f (view A i x, z) (view B j y))).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Transcript
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {u m n : ℕ} {L : Set (Table F)}
  {X Y : Snapshot.{v} F x y} {C : Format}

structure Selected (X Y : Snapshot.{v} F x y) (C : Format) where
  choice : X.state → Type
  [finite : ∀ s, Fintype (choice s)]
  index : ∀ s, Selector (choice s) C.obj
  next : ∀ s, choice s → Y.state
  scalar : ∀ s, choice s → F
  expands : ∀ s a b, X.eval s a b = ∑ i, scalar s i * Y.eval (next s i) a b

instance proofInstance016_2 : ProjectionType (@Selected.finite) := @Selected.finite

theorem Transforms.of_selector (hu : 3 ≤ u) (R : Selected X Y C)
    {k : X.port.obj × C.obj → Y.port.obj → F}
    (hk : Kernel F u L (.pair X.port C) Y.port k m)
    (he : ∀ s a b c t, k (X.encode s a b, c) t = ((R.index s).read c).elim 0
      (fun i => if Y.encode (R.next s i) a b = t then R.scalar s i else 0)) :
    Transforms F u L X Y (m + 4 * C.width) := by
  let _ := Fintype.ofFinite C.obj
  refine ⟨_, Kernel.sum_hidden hu hk, fun s =>
    ⟨R.choice s, inferInstance, R.next s, R.scalar s, R.expands s, fun a b t => ?_⟩⟩
  simp only [he, Selector.sum]

theorem Transforms.of_guard (hu : 3 ≤ u) (R : Selected X Y C)
    (out : X.port.obj × C.obj → Y.port.obj) (weight : X.port.obj × C.obj → F)
    (hk : Kernel F u L (.pair X.port C) Y.port (fun v t => if out v = t then weight v else 0) m)
    (hw : ∀ s a b c, weight (X.encode s a b, c) = ((R.index s).read c).elim 0 (R.scalar s))
    (ho : ∀ s a b i, out (X.encode s a b, (R.index s).write i) = Y.encode (R.next s i) a b) :
    Transforms F u L X Y (m + 4 * C.width) := by
  refine Transforms.of_selector hu R hk fun s a b c t => ?_
  rw [hw]
  cases h : (R.index s).read c with
  | none => simp
  | some i =>
    rw [(R.index s).valid _ _ |>.mp h, ho]
    rfl

theorem Finishes.start (hu : 3 ≤ u) (s : X.state)
    (h : Map F u L (.wire (.pair x y)) X.port (fun p => X.encode s p.1 p.2) m)
    (hf : Finishes F u L X n) :
    ∃ v ≤ m + n + 4 * wd y, Wide F u L x y (X.eval s) v := by
  obtain ⟨k, hk, he⟩ := hf
  obtain ⟨v, hv, hv'⟩ := h.then_kernel hk (.pair x y) .unit (.refl _) (.refl _)
  have viewId (z : Val (.pair x y)) : view (.wire (.pair x y)) (.refl _) z = z :=
    (bits _).symm_apply_apply z
  simp only [viewId, he] at hv'
  obtain ⟨w, hw, hcup⟩ := (Net.cup F y).includeWide (L := L) hu
  have hfin := (((hv'.par hcup).pre (.unit' _)).post ((Rewire.unit' _).comp (.swap _ _))).trace
  refine ⟨v + w, Nat.add_le_add hv hw, ?_⟩
  simpa only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hfin

theorem Finishes.stages (X : ℕ → Snapshot.{v} F x y) (cost : ℕ → ℕ) (j : ℕ)
    (steps : ∀ i < j, Transforms F u L (X i) (X (i + 1)) (cost i))
    (stop : Finishes F u L (X j) m) :
    Finishes F u L (X 0) ((∑ i ∈ Finset.range j, cost i) + m) := by
  induction j generalizing m with
  | zero => simpa using stop
  | succ j ih =>
    rw [Finset.sum_range_succ, add_assoc]
    exact ih (fun i hi => steps i (Nat.lt_succ_of_lt hi)) ((steps j (by omega)).finish stop)

end OAI.LinearAlgebra.MatrixExponent.Assembly
end
end
