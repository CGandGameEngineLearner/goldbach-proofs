import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book008
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book009
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book012
import Mathlib.Logic.Relation
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Detour

variable {w : ℕ} {X : Type}

def steps (w : ℕ) := 2 * Nat.clog 2 w + 3

private def arm (x : X) (pin : Fin w) (k : ℕ) : Hub X w :=
  if k ≤ (Nat.clog 2 w) then .inr (x, Tree.climb pin k) else .inl x

private theorem owner_arm (x : X) (pin : Fin w) (k : ℕ) : owner (arm x pin k) = x := by
  unfold arm
  split_ifs <;> rfl

private theorem arm_inj (x : X) (pin : Fin w) {i j : ℕ} (hi : i ≤ (Nat.clog 2 w) + 1) (hj : j ≤ (Nat.clog 2 w) + 1)
    (he : arm x pin i = arm x pin j) : i = j := by
  unfold arm at he
  split_ifs at he with h h'
  · have eq := (Prod.mk.inj (Sum.inr.inj he)).2
    exact congrArg Fin.val (Tree.climb_injective pin (a₁ := ⟨i, by omega⟩)
      (a₂ := ⟨j, by omega⟩) eq)
  · omega

namespace Switch
variable (sw : Switch X w) {x y : X}

private theorem arm_adj [Fintype X] (x : X) (pin : Fin w) {i : ℕ} (hi : i ≤ (Nat.clog 2 w)) :
    arm x pin (i + 1) ∈ sw.adj (arm x pin i) := by
  rcases hi.eq_or_lt with rfl | hi
  · apply sw.adj_symm
    simp [arm]
  · rw [arm, arm, ite_eq_left hi.le, ite_eq_left (by omega)]
    exact sw.adj_inner _ (Tree.climb_adj _ hi)

def path (hx : y ∈ sw.near x) (i : ℕ) : Hub X w :=
  if i ≤ (Nat.clog 2 w) + 1 then arm x (sw.pin x ⟨y, hx⟩) ((Nat.clog 2 w) + 1 - i)
  else arm y (sw.pin y ⟨x, sw.sym _ _ hx⟩) (i - ((Nat.clog 2 w) + 2))

@[simp] theorem path_zero (hx : y ∈ sw.near x) : sw.path hx 0 = .inl x := by simp [path, arm]

@[simp] theorem path_last (hx : y ∈ sw.near x) : sw.path hx (steps w) = .inl y := by
  unfold path steps arm
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]

theorem path_adj [Fintype X] (hx : y ∈ sw.near x) {i : ℕ} (hi : i < steps w) :
    sw.path hx (i + 1) ∈ sw.adj (sw.path hx i) := by
  unfold steps at hi
  simp only [path]
  rcases lt_trichotomy i ((Nat.clog 2 w) + 1) with h | rfl | h
  · rw [ite_eq_left h.le, ite_eq_left (by omega), show (Nat.clog 2 w) + 1 - i = (Nat.clog 2 w) + 1 - (i + 1) + 1 by omega]
    exact sw.adj_symm _ _ (sw.arm_adj _ _ (by omega))
  · simpa [arm] using sw.adj_bridge x y hx
  · rw [ite_eq_right h.not_ge, ite_eq_right (by omega), show i + 1 - ((Nat.clog 2 w) + 2) = i - ((Nat.clog 2 w) + 2) + 1 by omega]
    exact sw.arm_adj _ _ (by omega)

def side (w i : ℕ) := decide (Nat.clog 2 w + 1 < i)

theorem path_owner (hx : y ∈ sw.near x) (i : ℕ) :
    owner (sw.path hx i) = if side w i then y else x := by
  by_cases h : i ≤ (Nat.clog 2 w) + 1
  · simp [path, owner_arm, side, h, not_lt.mpr h]
  · simp [path, owner_arm, side, h, lt_of_not_ge h]

theorem path_inj (hx : y ∈ sw.near x) {i j : ℕ} (hi : i ≤ steps w) (hj : j ≤ steps w)
    (hs : side w i = side w j) (he : sw.path hx i = sw.path hx j) : i = j := by
  unfold steps at hi hj
  have iff : i ≤ (Nat.clog 2 w) + 1 ↔ j ≤ (Nat.clog 2 w) + 1 := by
    have : (Nat.clog 2 w) + 1 < i ↔ (Nat.clog 2 w) + 1 < j := by simpa [side] using hs
    omega
  unfold path at he
  by_cases h : i ≤ (Nat.clog 2 w) + 1
  · rw [ite_eq_left h, ite_eq_left (iff.mp h)] at he
    have := arm_inj _ _ (by omega) (by omega) he
    omega
  · rw [ite_eq_right h, ite_eq_right (mt iff.mpr h)] at he
    have := arm_inj _ _ (by omega) (by omega) he
    omega

variable {U G : Type} (group : U → G) (ends : U → Bool → X)
  (h : ∀ u, ends u true ∈ sw.near (ends u false))

def route (p : Fin (steps w) × U) : (G × Hub X w) × (G × Hub X w) :=
  ((group p.2, sw.path (h p.2) p.1.val), (group p.2, sw.path (h p.2) (p.1.val + 1)))

theorem route_adj [Fintype X] (p : Fin (steps w) × U) :
    (sw.route group ends h p).1.1 = (sw.route group ends h p).2.1 ∧
    (sw.route group ends h p).2.2 ∈ sw.adj (sw.route group ends h p).1.2 :=
  ⟨rfl, sw.path_adj (h p.2) p.1.isLt⟩

def rule [Fintype X] [Fintype U] [Fintype G] (K : Type) [Field K] :
    Spectral.Packet.Rule K (fun u => ((group u, Sum.inl (ends u false)), (group u, Sum.inl (ends u true))))
      (fun _ : Unit => sw.route group ends h) :=
  (Spectral.Packet.Rule.path K (fun i u => (group u, sw.path (h u) i)) (steps w)).congr
    (by simp only [path_zero, path_last]) rfl

theorem packet [Fintype X] [Fintype U] [Fintype G] (K : Type) [Field K] :
    Spectral.Packet K (fun u => ((group u, Sum.inl (ends u false)), (group u, Sum.inl (ends u true))))
      (fun _ : Unit => sw.route group ends h) :=
  (sw.rule group ends h K).packet

open scoped Classical

theorem route_degree [Fintype U] (z : G × Hub X w) :
    degree (sw.route group ends h) z ≤ 2 *
      degree (fun u => ((group u, ends u false), (group u, ends u true))) (z.1, owner z.2) := by
  let v := (z.1, owner z.2)
  let f (u : U) (s : Bool) := (group u, ends u s)
  let k := degree (fun u => (f u false, f u true)) v
  have each (n : ℕ) (hn : n ≤ 1) :
      Fintype.card {p : Fin (steps w) × U //
        (group p.2, sw.path (h p.2) (p.1.val + n)) = z} ≤ k := by
    let S := {p : Fin (steps w) × U // (group p.2, sw.path (h p.2) (p.1.val + n)) = z}
    let T := {s : U × Bool // f s.1 s.2 = v}
    have hv (p : S) : f p.val.2 (side w (p.val.1.val + n)) = v := by
      unfold v
      refine Eq.trans ?_ (congrArg (fun a => (a.1, owner a.2)) p.property)
      simp only [path_owner]
      cases side w (p.val.1.val + n) <;> rfl
    let index (p : S) : T := ⟨(p.val.2, side w (p.val.1.val + n)), hv p⟩
    have hi : Function.Injective index := by
      rintro ⟨⟨i, u⟩, hu⟩ ⟨⟨j, u'⟩, hu'⟩ e
      obtain ⟨he, hs⟩ := Prod.mk.inj (congrArg Subtype.val e)
      change u = u' at he
      subst u'
      have t := congrArg Prod.snd (hu.trans hu'.symm)
      have ht : i.val + n = j.val + n := sw.path_inj (h u) (by omega) (by omega) hs t
      have : i = j := Fin.ext (by omega)
      subst j
      rfl
    have hk : Fintype.card T = k := by
      simp only [T, k, degree, Fintype.card_subtype, Finset.card_eq_sum_ones, Finset.sum_filter,
        Fintype.sum_prod_type, Fintype.sum_bool, Finset.sum_add_distrib]
      exact add_comm _ _
    exact (Fintype.card_le_of_injective index hi).trans_eq hk
  rw [two_mul]
  unfold degree
  convert! Nat.add_le_add (each 0 (by decide)) (each 1 (by decide)) using 1
  congr! 3

end Switch
end OAI.LinearAlgebra.MatrixExponent.Packing.Detour
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tether
open scoped Classical
open Finset

variable {V G I : Type} {r s w : ℕ} (sw : Detour.Switch (End V r s) w)

structure Plan (G I : Type) where
  group : I → G
  dst : I → V
  src : I → V × Fin r
  pin : I → Fin s
  ok : ∀ i, Sum.inr (src i, Tree.tip (pin i)) ∈ sw.near (.inl (dst i))

namespace Plan
variable {sw} (P : Plan sw G I)

abbrev Wire (s w : ℕ) (I : Type) := (Fin (Detour.steps w) × I) ⊕ (Fin (Nat.clog 2 s) × I)

def ends (i : I) (t : Bool) : End V r s :=
  if t then .inr (P.src i, Tree.tip (P.pin i)) else .inl (P.dst i)

def terminal (i : I) : G × Host V r s w := (P.group i, core (P.dst i))
def frozen (i : I) : G × Host V r s w := (P.group i, member (P.src i))
def climb (k : ℕ) (i : I) : G × Host V r s w :=
  (P.group i, .inl (.inr (P.src i, Tree.climb (P.pin i) k)))

def cold := sw.route P.group P.ends P.ok
def hot (q : Fin (Nat.clog 2 s) × I) := (P.climb q.1.val q.2, P.climb (q.1.val + 1) q.2)
def supply := Sum.elim P.cold P.hot

variable [Fintype V]

theorem support (C : V → Finset V) (e : Wire s w I) :
    (P.supply e).1.1 = (P.supply e).2.1 ∧ (P.supply e).2.2 ∈ adj sw C (P.supply e).1.2 := by
  cases e with
  | inl e => exact ⟨rfl, mem_union_left _ (sw.route_adj P.group P.ends P.ok e).2⟩
  | inr e => exact ⟨rfl, branch_adj sw C (P.src e.2) (Tree.climb_adj (P.pin e.2) e.1.isLt)⟩

variable [Fintype I] [Fintype G]

theorem packet (F : Type) [Field F] :
    Spectral.Packet F (fun i => (P.terminal i, P.frozen i)) (fun _ : Unit => P.supply) := by
  have hc := sw.packet P.group P.ends P.ok F
  have hh := Spectral.Packet.path F P.climb (Nat.clog 2 s)
  have h : Spectral.Packet F (fun i => ((P.group i, Sum.inl (P.ends i true)), P.frozen i))
      (fun _ : Unit => P.hot) := by
    unfold frozen member hot
    simpa only [climb, ends, ite_true, Tree.climb_zero, Tree.climb_top] using hh
  exact hc.series h

theorem cardinality : Fintype.card (Wire s w I) =
    (Detour.steps w + Nat.clog 2 s) * Fintype.card I := by simp [Wire, add_mul]

end Plan
end OAI.LinearAlgebra.MatrixExponent.Packing.Tether
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V G I T : Type} [Fintype I]

private theorem sum_fiber_card [Fintype T] (f : I → T) :
    ∑ i, Fintype.card {j // f j = f i} = ∑ t, (Fintype.card {j // f j = t}) ^ 2 := by
  let n t := Fintype.card {j // f j = t}
  change ∑ i, n (f i) = ∑ t, n t ^ 2
  rw [← Fintype.sum_fiberwise f]
  apply sum_congr rfl
  intro t _
  have he (i : {i // f i = t}) : n (f i.val) = n t := congrArg n i.property
  simp only [he, sum_const, card_univ, Nat.nsmul_eq_mul, pow_two]
  rfl

namespace Tether.Plan
variable {r s w : ℕ} {sw : Detour.Switch (End V r s) w}
  (P : Plan sw G I) (f : I → T)
  (sep : ∀ i j, P.group i = P.group j → P.src i = P.src j → f i = f j)

include sep

theorem hot_at (i : I) (k : ℕ) :
    degree P.hot (P.climb k i) ≤ 2 * Fintype.card {j // f j = f i} := by
  have once (n : ℕ) (hn : n ≤ 1) :
      Fintype.card {e : Fin (Nat.clog 2 s) × I // P.climb (e.1.val + n) e.2 = P.climb k i}
        ≤ Fintype.card {j // f j = f i} := by
    let A := {e : Fin (Nat.clog 2 s) × I // P.climb (e.1.val + n) e.2 = P.climb k i}
    have hlabel (a : A) : f a.val.2 = f i := by
      have he := a.property
      simp only [climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq] at he
      exact sep _ _ he.1 he.2.1
    let send (a : A) : {j // f j = f i} := ⟨a.val.2, hlabel a⟩
    apply Fintype.card_le_of_injective send
    rintro ⟨⟨a, j⟩, ha⟩ ⟨⟨b, l⟩, hb⟩ he
    have eq : j = l := congrArg Subtype.val he
    subst l
    have hc := ha.trans hb.symm
    simp only [climb, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, true_and] at hc
    have e := Tree.climb_injective (P.pin j) (a₁ := ⟨a.val + n, by omega⟩)
      (a₂ := ⟨b.val + n, by omega⟩) hc
    have : a = b := Fin.ext (Nat.add_right_cancel (congrArg Fin.val e))
    subst b
    rfl
  rw [two_mul]
  unfold degree
  convert! Nat.add_le_add (once 0 (by decide)) (once 1 le_rfl) using 1

variable [Fintype V] [Fintype G] [Fintype T]

theorem hot_squares :
    ∑ z, (degree P.hot z) ^ 2 ≤ 4 * Nat.clog 2 s * ∑ t, (Fintype.card {i // f i = t}) ^ 2 := by
  simp_rw [pow_two (degree P.hot _)]
  rw [weighted_degree, Fintype.sum_prod_type]
  calc
    _ ≤ ∑ _k : Fin (Nat.clog 2 s), ∑ i, 4 * Fintype.card {j // f j = f i} := by
      refine sum_le_sum fun k _ => sum_le_sum fun i _ => ?_
      have := P.hot_at f sep i k.val
      have := P.hot_at f sep i (k.val + 1)
      change degree P.hot (P.climb k.val i) + degree P.hot (P.climb (k.val + 1) i) ≤ _
      omega
    _ = _ := by rw [← mul_sum, sum_fiber_card]; simp [mul_assoc, mul_left_comm]

omit [Fintype V] [Fintype G] [Fintype T] in
theorem hot_max (B : ℝ) (hb : 0 ≤ B) (hB : ∀ t, Fintype.card {j // f j = t} ≤ B)
    (z : G × Host V r s w) : degree P.hot z ≤ 2 * B := by
  by_cases hz : ∃ i k, P.climb k i = z
  · obtain ⟨i, k, rfl⟩ := hz
    have hd : (degree P.hot (P.climb k i) : ℝ) ≤ 2 * Fintype.card {j // f j = f i} := by
      exact_mod_cast P.hot_at f sep i k
    exact hd.trans (mul_le_mul_of_nonneg_left (hB _) (by norm_num))
  · push Not at hz
    simp [degree_sum, arityCost, hot, hz, hb]

omit sep [Fintype V] [Fintype G] [Fintype T] in

theorem cold_max (B : ℝ) (hb : 0 ≤ B)
    (dst : ∀ g v, Fintype.card {i // P.group i = g ∧ P.dst i = v} ≤ B)
    (dest : ∀ i j, P.group i = P.group j → P.src i = P.src j → P.pin i = P.pin j → P.dst i = P.dst j)
    (z : G × Host V r s w) : degree P.cold z ≤ 2 * B := by
  let a i := ((P.group i, P.ends i false), (P.group i, P.ends i true))
  have bound (g : G) (v : End V r s) : degree a (g, v) ≤ B := by
    cases v with
    | inl v =>
      simpa [degree_sum, arityCost, a, ends, sum_boole, Fintype.card_subtype] using dst g v
    | inr v =>
      by_cases he : ∃ i, P.group i = g ∧ (P.src i, Tree.tip (P.pin i)) = v
      · obtain ⟨i, hi, hv⟩ := he
        have hd : degree a (g, .inr v) ≤ Fintype.card {j // P.group j = g ∧ P.dst j = P.dst i} := by
          rw [degree_sum, Fintype.card_subtype, card_eq_sum_ones, sum_filter]
          refine sum_le_sum fun j _ => ?_
          by_cases hj : P.group j = g ∧ (P.src j, Tree.tip (P.pin j)) = v
          · obtain ⟨e, p⟩ := Prod.mk.inj (hj.2.trans hv.symm)
            have := dest j i (hj.1.trans hi.symm) e (Tree.tip_injective p)
            simp [arityCost, a, ends, hj.1, hj.2, this]
          · simp [arityCost, a, ends, hj]
        exact (Nat.cast_le.mpr hd).trans (dst _ _)
      · have hn (i : I) : ¬(P.group i = g ∧ (P.src i, Tree.tip (P.pin i)) = v) :=
          fun h => he ⟨i, h⟩
        simp [degree_sum, arityCost, a, ends, hn, hb]
  have h : (degree P.cold z : ℝ) ≤ 2 * degree a (z.1, Detour.owner z.2) := by
    exact_mod_cast sw.route_degree P.group P.ends P.ok z
  exact h.trans (mul_le_mul_of_nonneg_left (bound _ _) (by norm_num))

end Tether.Plan
end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Tether
open Finset
open scoped Classical

variable {I T V : Type} [Fintype I]

theorem number (loc : I → V) (l : I → ℝ) (b : ℝ) (hb : 0 < b)
    (lo : ∀ i, b ≤ l i) (r : ℕ) (hi : ∀ v, push loc l v ≤ r * b) :
    ∃ t : I → Fin r, Function.Injective (fun i => (loc i, t i)) := by
  have slots (v : V) : Nonempty ({i // loc i = v} ↪ Fin r) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_fin, ← Nat.cast_le (α := ℝ)]
    apply le_of_mul_le_mul_right _ hb
    calc
      _ = push loc (fun _ => b) v := by
        rw [push, ← sum_filter, sum_const, nsmul_eq_mul, Fintype.card_subtype]
      _ ≤ push loc l v := push_le_push loc lo v
      _ ≤ _ := hi v
  let p := fun v => Classical.choice (slots v)
  let t i := p (loc i) ⟨i, rfl⟩
  have aux i v (he : loc i = v) : t i = p v ⟨i, he⟩ := by subst v; rfl
  refine ⟨t, fun i j h => ?_⟩
  obtain ⟨e, h⟩ := Prod.mk.inj h
  rw [aux i _ e, aux j _ rfl] at h
  exact congrArg Subtype.val ((p _).injective h)

theorem outlets (f : I → T) (v : I → V) (b : ℝ) (hb : 0 < b)
    (lo : ∀ i, b ≤ Fintype.card {j // f j = f i ∧ v j = v i})
    (s : ℕ) (hi : ∀ t, Fintype.card {i // f i = t} ≤ s * b) :
    ∃ pin : I → Fin s, ∀ i j, f i = f j → (pin i = pin j ↔ v i = v j) := by
  let A := Set.range (fun i => (f i, v i))
  let e (i : I) : A := ⟨(f i, v i), i, rfl⟩
  let wt := push e (fun _ => 1)
  let owner (p : A) := p.val.1
  have hw (p : A) : b ≤ wt p := by
    obtain ⟨i, hi⟩ := p.property
    have he : e i = p := Subtype.ext hi
    rw [← he]
    have eq (j : I) : e j = e i ↔ f j = f i ∧ v j = v i := by
      rw [Subtype.ext_iff]
      simp only [e, Prod.mk.injEq]
    simpa only [wt, push, eq, sum_boole, Fintype.card_subtype] using lo i
  have cap t : push owner wt t ≤ s * b := by
    unfold wt
    rw [push_comp]
    change push f (fun _ => 1) t ≤ _
    simpa only [push, sum_boole, Fintype.card_subtype] using hi t
  obtain ⟨p, hp⟩ := number owner wt b hb hw s cap
  refine ⟨p ∘ e, fun i j he => ⟨fun h => ?_, fun h => congrArg p (Subtype.ext (Prod.ext he h))⟩⟩
  exact congrArg (fun z : A => z.val.2) (hp (show (owner (e i), p (e i)) = _ from Prod.ext he h))

end OAI.LinearAlgebra.MatrixExponent.Packing.Tether
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

variable {F T : Type} {x y : Wire} {h u : ℕ} {L : Fringe x y T} (G : HostNet F L h u)

def far (i : slots x ⊕ slots y) := G.units.place (portEnd G.diagram i)

def parallelBits (i : slots x ⊕ slots y) :=
  letI : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  Fintype.card {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}

theorem Preserves.parallelBits {h' u' : ℕ} {Q : HostNet F L h' u'} (hq : G.Preserves Q)
    (i : slots x ⊕ slots y) : G.parallelBits i ≤ Q.parallelBits i := by
  obtain ⟨o, _, ho, _⟩ := hq
  simp only [HostNet.parallelBits, Fintype.card_subtype]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact ⟨hj.1, (ho j).trans ((congrArg o hj.2).trans (ho i).symm)⟩

structure Restore (D r s : ℕ) where
  degree : ∀ v, (G.N v).card ≤ D
  slot : T → Fin r
  unique : Function.Injective (fun t => (G.park t, slot t))
  pin : slots x ⊕ slots y → Fin s
  outlet : ∀ i j, L.tensor i = L.tensor j → (pin i = pin j ↔ G.far i = G.far j)
  pins : ∀ x, ↥(Tether.near G.N r s x) ↪ Fin (Tether.width D r s) :=
    (Detour.switch (Tether.near G.N r s) (Tether.near_symm G.N G.ns)
      (Tether.near_card G.N D degree)).pin

theorem restore [Fintype T] (D r s : ℕ) (B b : ℝ) (hb : 0 < b)
    (host : G.Bounded 3 D B) (member_cap : B ≤ L.scale * (r * b))
    (charges : ∀ t, b ≤ L.charge t ∧ L.charge t ≤ s * b)
    (contacts : ∀ i, b ≤ G.parallelBits i) : Nonempty (G.Restore D r s) := by
  have upper (v : G.V × Cell h) : push G.park L.charge v ≤ r * b := by
    apply le_of_mul_le_mul_left _ L.pos
    refine le_trans ?_ ((host.2.2 v.1 v.2).trans member_cap)
    change _ ≤ (G.tetherLoad v : ℝ) + degree G.pair v * (u : ℝ) +
      L.scale * push G.park L.charge v + G.rate * G.past v
    refine le_trans ?_ (le_add_of_nonneg_right (mul_nonneg G.rate_nonneg (Nat.cast_nonneg _)))
    exact le_add_of_nonneg_left (by positivity)
  obtain ⟨p, hp⟩ := Tether.number G.park L.charge b hb (fun t => (charges t).1) r upper
  obtain ⟨pin, hit⟩ := Tether.outlets L.tensor G.far b hb contacts s
    (fun t => (L.cover t).trans (charges t).2)
  exact ⟨{ degree := host.2.1, slot := p, unique := hp, pin := pin, outlet := hit }⟩

namespace Restore
variable {G} {D r s : ℕ} (A : G.Restore D r s)

abbrev Space (_ : G.Restore D r s) := Tether.Host G.V r s (Tether.width D r s)

def sw : Detour.Switch (Tether.End G.V r s) (Tether.width D r s) :=
  ⟨Tether.near G.N r s, Tether.near_symm G.N G.ns, A.pins⟩

def plan : Tether.Plan A.sw (Cell h) (slots x ⊕ slots y) where
  group i := (G.far i).2
  dst i := (G.far i).1
  src i := ((G.park (L.tensor i)).1, A.slot (L.tensor i))
  pin := A.pin
  ok i := mem_image_of_mem _ (mem_product.mpr
    ⟨mem_product.mpr ⟨(G.tether i).2.2, mem_univ _⟩, mem_univ _⟩)

def toCore (z : G.V × Cell h) : Cell h × A.Space := (z.2, Tether.core z.1)

theorem core_injective : Function.Injective A.toCore := by
  intro p q he
  simp only [toCore, Tether.core, Prod.mk.injEq, Sum.inl.injEq] at he
  exact Prod.ext he.2 he.1

def toFrozen (t : T) : Cell h × A.Space :=
  ((G.park t).2, Tether.member ((G.park t).1, A.slot t))

theorem frozen_injective : Function.Injective A.toFrozen := by
  intro p q he
  simp only [toFrozen, Tether.member, Prod.mk.injEq, Sum.inl.injEq, Sum.inr.injEq, and_true] at he
  exact A.unique (Prod.ext (Prod.ext he.2.1 he.1) he.2.2)

theorem frozen_eq (i : slots x ⊕ slots y) : A.plan.frozen i = A.toFrozen (L.tensor i) :=
  Prod.ext (G.tether i).2.1 rfl

theorem sep (i j : slots x ⊕ slots y) (hg : A.plan.group i = A.plan.group j)
    (hs : A.plan.src i = A.plan.src j) : L.tensor i = L.tensor j := by
  apply A.frozen_injective
  rw [← frozen_eq, ← frozen_eq, Tether.Plan.frozen, Tether.Plan.frozen, hg, hs]

variable [Fintype T]

omit [Fintype T] in
theorem hot_max (B : ℝ) (hB : 0 ≤ B) (hc : ∀ t, L.charge t ≤ B) (z : Cell h × A.Space) :
    Packing.degree A.plan.hot z ≤ 2 * B :=
  A.plan.hot_max L.tensor A.sep B hB (fun t => (L.cover t).trans (hc t)) z

theorem hot_squares : (∑ z, (Packing.degree A.plan.hot z : ℝ) ^ 2) ≤
    4 * Nat.clog 2 s * ∑ t, (L.charge t) ^ 2 := by
  have h := A.plan.hot_squares L.tensor A.sep
  have h' : (∑ z, (Packing.degree A.plan.hot z : ℝ) ^ 2) ≤
      4 * Nat.clog 2 s * ∑ t, (Fintype.card {i // L.tensor i = t} : ℝ) ^ 2 := by
    exact_mod_cast h
  exact h'.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun t _ =>
    pow_le_pow_left₀ (Nat.cast_nonneg _) (L.cover t) 2) (by positivity))

theorem cold_max (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B) (z : Cell h × A.Space) :
    Packing.degree A.plan.cold z ≤ 2 * B := by
  apply A.plan.cold_max B hb _ _ z
  · intro i v
    have ht : (G.tetherLoad (v, i) : ℝ) ≤ B := le_trans (le_add_of_nonneg_right (by positivity))
      ((G.core_le_load v i).trans (host.2.2 v i))
    rw [tetherLoad, port_load] at ht
    simpa [plan, far, push, Prod.ext_iff, and_comm, sum_boole, Fintype.card_subtype] using ht
  · intro i j hg hs hp
    exact congrArg Prod.fst ((A.outlet i j (A.sep i j hg hs)).mp hp)

end Restore
end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
open scoped Classical
open Spectral

variable {F T : Type} {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)

abbrev Wires (_ : G.Restore D r s) :=
  Tether.Plan.Wire s (Tether.width D r s) (slots x ⊕ slots y) ⊕ G.diagram.E

def owner : G.diagram.V ⊕ T → Cell h × A.Space :=
  Sum.elim (A.toCore ∘ G.units.place) A.toFrozen

def oldCore (e : G.diagram.E) :=
  (A.toCore (G.units.place (G.diagram.source e)), A.toCore (G.units.place (G.diagram.target e)))

def supply : A.Wires → (Cell h × A.Space) × (Cell h × A.Space) :=
  Sum.elim A.plan.supply A.oldCore

def adj : A.Space → Finset A.Space := Tether.adj A.sw G.C

theorem support (e : A.Wires) :
    (A.supply e).1.1 = (A.supply e).2.1 ∧ (A.supply e).2.2 ∈ A.adj (A.supply e).1.2 := by
  cases e with
  | inl e => exact A.plan.support G.C e
  | inr e =>
    simp only [supply, Sum.elim_inr, oldCore, G.units.left, G.units.right, toCore, true_and]
    exact Tether.core_adj _ _ (G.edge _)

variable [Fintype T] [Field F] (B : Border F T a b x y) (hB : L.tensor = B.tensor)

def demands (e : (B.attach G.diagram).E) :=
  (A.owner ((B.attach G.diagram).source e), A.owner ((B.attach G.diagram).target e))

include hB in
theorem packet : Packet F (A.demands B) (fun _ : Unit => A.supply) := by
  let flip : slots x ⊕ slots y → Bool := Sum.elim (fun _ => false) (fun _ => true)
  have ht := (A.plan.packet F).orient flip
  have hp := ((ht.keep A.oldCore).place (Sum.elim id id)).reindex
    (Equiv.sumComm G.diagram.E (slots x ⊕ slots y))
  convert hp using 1
  · funext e
    rcases e with e | i | j
    · rfl
    · change (A.plan.terminal (.inl i), A.toFrozen (B.tensor (.inl i))) =
        (A.plan.terminal (.inl i), A.plan.frozen (.inl i))
      rw [A.frozen_eq, hB]
    · change (A.toFrozen (B.tensor (.inr j)), A.plan.terminal (.inr j)) =
        (A.plan.frozen (.inr j), A.plan.terminal (.inr j))
      rw [A.frozen_eq, hB]
  · funext _ e
    cases e <;> rfl

omit [Field F] in
private theorem aligned :
    (B.attach G.diagram).Aligned (fun _ : Unit => A.owner) (fun _ => id) (A.demands B) :=
  fun _ _ => ⟨rfl, rfl⟩

abbrev graph : Diagram F a b :=
  (B.attach G.diagram).replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id) ()

theorem eval : (A.graph B hB).eval = (B.attach G.diagram).eval := by
  funext x y
  simpa only [Fintype.sum_unique] using
    (B.attach G.diagram).eval_replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id) x y

theorem supported (e : (A.graph B hB).E) :
    let p := (A.graph B hB).source e
    let q := (A.graph B hB).target e
    p.1 = q.1 ∧ q.2 ∈ A.adj p.2 := by
  obtain ⟨i, rfl⟩ := ((B.attach G.diagram).cutEdges (A.packet B hB).rule
    (fun _ => A.owner) (fun _ => id) (A.aligned B) ()).surjective e
  exact A.support i.val

theorem arity (p : Cell h × A.Space) :
    (A.graph B hB).arity p ≤ exterior (B.attach G.diagram) A.owner p + Packing.degree A.supply p :=
  (B.attach G.diagram).arity_replaced (A.packet B hB).rule (fun _ => A.owner) (fun _ => id)
    (A.aligned B) () p

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing
open Finset
open scoped Classical

variable {V W : Type} [Fintype V] {f : V → W}

private theorem push_inj (hf : Function.Injective f) (l : V → ℝ) (v : V) :
    push f l (f v) = l v := by simp [push, hf.eq_iff]

private theorem push_zero (l : V → ℝ) {w : W} (hw : w ∉ Set.range f) :
    push f l w = 0 := by
  have hn v : f v ≠ w := fun h => hw ⟨v, h⟩
  simp [push, hn]

private theorem push_sq (hf : Function.Injective f) (l : V → ℝ) (w : W) :
    (push f l w) ^ 2 = push f (fun v => (l v) ^ 2) w := by
  by_cases h : w ∈ Set.range f
  · obtain ⟨v, rfl⟩ := h
    rw [push_inj hf, push_inj hf]
  · rw [push_zero _ h, push_zero _ h]; norm_num

namespace HostNet.Restore

variable {F T : Type} [Fintype T] {a b x y : Wire} {h u D r s : ℕ}
  {L : Fringe x y T} {G : HostNet F L h u} (A : G.Restore D r s)

def charge (p : Cell h × A.Space) := push A.toFrozen L.charge p + Packing.degree A.supply p

theorem charge_nonneg (p : Cell h × A.Space) : 0 ≤ A.charge p := add_nonneg (push_nonneg _ _ L.nonneg _) (Nat.cast_nonneg _)

theorem exterior_covers (B : Border F T a b x y)
    (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)
    (p : Cell h × A.Space) : exterior (B.attach G.diagram) A.owner p ≤ push A.toFrozen L.charge p := by
  let H := B.attach G.diagram
  let f : slots a ⊕ slots b → T :=
    Sum.elim (fun i => (B.src.symm (.inl i)).1) (fun j => (B.dst.symm (.inl j)).1)
  have hf : portEnd H = Sum.inr ∘ f := by funext q; cases q <;> rfl
  have bound (t : T) : push f (fun _ => 1) t ≤ L.charge t := by
    have hi := site_arity H id (.inr t)
    rw [port_load, hf] at hi
    have bit : push f (fun _ => 1) t ≤ (H.arity (.inr t) : ℝ) := by
      rw [show (H.arity (.inr t) : ℝ) = push id (fun i => (H.arity i : ℝ)) (.inr t)
        by exact (push_inj Function.injective_id (fun i => (H.arity i : ℝ)) (.inr t)).symm, hi]
      have eq : push (id ∘ Sum.inr ∘ f) (fun _ => 1) (Sum.inr t : H.V) =
          push f (fun _ => 1) t := by simp only [push, Function.comp_apply, id_eq, Sum.inr.injEq]
      rw [eq]
      exact le_add_of_nonneg_right (Nat.cast_nonneg _)
    exact bit.trans (cap t)
  change (exterior H A.owner p : ℝ) ≤ _
  rw [port_load, hf]
  change push (A.toFrozen ∘ f) (fun _ => 1) p ≤ _
  rw [← push_comp]
  exact push_le_push A.toFrozen bound p

theorem charge_covers [Field F] (B : Border F T a b x y) (he : L.tensor = B.tensor)
    (cap : ∀ t, ((B.attach G.diagram).arity (.inr t) : ℝ) ≤ L.charge t)
    (p : Cell h × A.Space) : (A.graph B he).arity p ≤ A.charge p := by
  have outside := A.exterior_covers B cap p
  have := Nat.cast_le (α := ℝ) |>.mpr (A.arity B he p)
  rw [Nat.cast_add] at this
  exact this.trans (add_le_add_left outside _)

theorem mass :
    ∑ p, A.charge p ≤ 2 * G.X +
      (1 + 2 * (Detour.steps (Tether.width D r s) + Nat.clog 2 s)) * L.Z := by
  have hc : Fintype.card G.diagram.E = G.X := by
    simp [X, Fintype.card_congr G.units.bits]
  rw [show (∑ p, A.charge p) = ∑ t, L.charge t + 2 * Fintype.card A.Wires by
    simp only [charge, sum_add_distrib, sum_push, ← Nat.cast_sum, sum_degree, Nat.cast_mul, Nat.cast_ofNat]]
  unfold Wires
  rw [Fintype.card_sum, Tether.Plan.cardinality, hc, Nat.cast_add, Nat.cast_mul, Nat.cast_add]
  have ht := mul_le_mul_of_nonneg_left L.tethers
    (show (0 : ℝ) ≤ Detour.steps (Tether.width D r s) + Nat.clog 2 s by positivity)
  have hp := L.reserve_nonneg
  unfold Fringe.Z at *
  linarith [L.reserve_nonneg]

omit [Fintype T] in
theorem core_degree (p : Cell h × A.Space) :
    (Packing.degree A.oldCore p : ℝ) = push A.toCore (fun v => (Packing.degree G.pair v : ℝ) * u) p := by
  let pair (e : G.diagram.E) := (G.units.place (G.diagram.source e), G.units.place (G.diagram.target e))
  have hh (z : G.V × Cell h) : Packing.degree pair z = Packing.degree G.pair z * u := by
    rw [← degree_bundle G.pair u z, degree_sum, degree_sum]
    exact Fintype.sum_equiv G.units.bits _ _ (fun e =>
      congrArg (arityCost z) (Prod.ext (G.units.left e) (G.units.right e)))
  change (Packing.degree (fun e => Prod.map A.toCore A.toCore (pair e)) p : ℝ) = _
  simp only [degree_map, hh, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, Nat.cast_mul, push]

private def light (p : Cell h × A.Space) :=
  (Packing.degree A.oldCore p : ℝ) + Packing.degree A.plan.cold p

private theorem light_bound (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B)
    (p : Cell h × A.Space) : A.light p ≤ 3 * B := by
  have hc : (Packing.degree A.oldCore p : ℝ) ≤ B := by
    rw [core_degree]
    by_cases hx : p ∈ Set.range A.toCore
    · obtain ⟨⟨v, i⟩, rfl⟩ := hx
      rw [push_inj A.core_injective]
      exact le_trans (le_add_of_nonneg_left (Nat.cast_nonneg _))
        ((G.core_le_load v i).trans (host.2.2 v i))
    · rw [push_zero _ hx]; exact hb
  unfold light
  linarith [A.cold_max B hb host p]

private theorem parts (p : Cell h × A.Space) :
    A.charge p = push A.toFrozen L.charge p + Packing.degree A.plan.hot p + A.light p := by
  simp only [charge, light, supply, Tether.Plan.supply, degree_partition, Nat.cast_add]
  ring

theorem maximum (B Q : ℝ) (hb : 0 ≤ B) (hq : 0 ≤ Q)
    (host : G.Bounded 3 D B) (hQ : ∀ t, L.charge t ≤ Q) (p : Cell h × A.Space) :
    A.charge p ≤ 3 * (B + Q) := by
  have hf : push A.toFrozen L.charge p ≤ Q := by
    by_cases h : p ∈ Set.range A.toFrozen
    · obtain ⟨t, rfl⟩ := h
      rw [push_inj A.frozen_injective]
      exact hQ _
    · rw [push_zero _ h]; exact hq
  rw [parts]
  linarith [A.hot_max Q hq hQ p, A.light_bound B hb host p]

theorem squares (B : ℝ) (hb : 0 ≤ B) (host : G.Bounded 3 D B) :
    ∑ p, (A.charge p) ^ 2 ≤ 3 * (1 + 4 * Nat.clog 2 s) * (∑ t, (L.charge t) ^ 2) +
      9 * B * ∑ p, A.charge p := by
  have point (p : Cell h × A.Space) : (A.charge p) ^ 2 ≤
      3 * ((push A.toFrozen L.charge p) ^ 2 + (Packing.degree A.plan.hot p : ℝ) ^ 2) + 9 * B * A.charge p := by
    let x := push A.toFrozen L.charge p
    let y : ℝ := Packing.degree A.plan.hot p
    let z := A.light p
    have hx : 0 ≤ x := push_nonneg _ _ L.nonneg _
    have hy : 0 ≤ y := Nat.cast_nonneg _
    have hz : 0 ≤ z := by unfold z light; positivity
    have he : A.charge p = x + y + z := A.parts p
    have ht : z ≤ 3 * B := A.light_bound B hb host p
    change (A.charge p) ^ 2 ≤ 3 * (x ^ 2 + y ^ 2) + 9 * B * A.charge p
    rw [he]
    nlinarith only [sq_nonneg (x - y), sq_nonneg (x - z), sq_nonneg (y - z),
      mul_nonneg hb hx, mul_nonneg hb hy, mul_le_mul_of_nonneg_right ht hz]
  have := sum_le_sum (fun p (_ : p ∈ univ) => point p)
  simp only [sum_add_distrib, ← mul_sum, push_sq A.frozen_injective, sum_push] at this
  linarith [A.hot_squares]

omit [Fintype T] in
private theorem repeated (b : ℝ) (units : b ≤ u) (contacts : ∀ i, b ≤ G.parallelBits i)
    (e : A.Wires) : b ≤ Fintype.card {i // A.supply i = A.supply e} := by
  let : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  rcases e with (⟨k, i⟩ | ⟨k, i⟩) | e
  · refine (contacts i).trans (Nat.cast_le.mpr ?_)
    unfold parallelBits
    let t (j : {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}) :
        {e // A.supply e = A.supply (.inl (.inl (k, i)))} := ⟨.inl (.inl (k, j.val)), by
      have hh := (A.outlet _ _ j.property.1).mpr j.property.2
      simp only [supply, Tether.Plan.supply, Sum.elim_inl, Tether.Plan.cold, Detour.Switch.route,
        Tether.Plan.ends, plan, j.property.1, j.property.2, hh]⟩
    exact Fintype.card_le_of_injective t (by intro j l h; simpa [t, Subtype.ext_iff] using h)
  · refine (contacts i).trans (Nat.cast_le.mpr ?_)
    unfold parallelBits
    let t (j : {j // L.tensor j = L.tensor i ∧ G.far j = G.far i}) :
        {e // A.supply e = A.supply (.inl (.inr (k, i)))} := ⟨.inl (.inr (k, j.val)), by
      have hh := (A.outlet _ _ j.property.1).mpr j.property.2
      simp only [supply, Tether.Plan.supply, Sum.elim_inl, Sum.elim_inr, Tether.Plan.hot,
        Tether.Plan.climb, plan, j.property.1, j.property.2, hh]⟩
    exact Fintype.card_le_of_injective t (by intro j l h; simpa [t, Subtype.ext_iff] using h)
  · let t (j : Fin u) : {i // A.supply i = A.supply (.inr e)} :=
      ⟨.inr (G.units.bits.symm ((G.units.bits e).1, j)), by
        simp only [supply, Sum.elim_inr, oldCore, G.units.left, G.units.right, Equiv.apply_symm_apply]⟩
    have hi : Function.Injective t := by intro j l he; simpa [t, Subtype.ext_iff] using he
    refine units.trans (Nat.cast_le.mpr ?_)
    simpa only [Fintype.card_fin] using Fintype.card_le_of_injective t hi

theorem floor (b : ℝ) (units : b ≤ u) (contacts : ∀ i, b ≤ G.parallelBits i)
    (frozen : ∀ t, b ≤ L.charge t) (p : Cell h × A.Space) :
    A.charge p = 0 ∨ b ≤ A.charge p := by
  unfold charge
  by_cases hf : p ∈ Set.range A.toFrozen
  · obtain ⟨t, rfl⟩ := hf
    rw [push_inj A.frozen_injective]
    exact .inr ((frozen t).trans (le_add_of_nonneg_right (Nat.cast_nonneg _)))
  rw [push_zero _ hf, zero_add]
  by_cases ha : ∃ e, (A.supply e).1 = p ∨ (A.supply e).2 = p
  · obtain ⟨e, he⟩ := ha
    refine .inr ((A.repeated b units contacts e).trans (Nat.cast_le.mpr ?_))
    rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, degree_sum]
    refine sum_le_sum fun i _ => ?_
    by_cases h : A.supply i = A.supply e
    · rcases he with he|he <;> simp [h, arityCost, he]
    · simp [h]
  · push Not at ha
    left
    simp [degree_sum, arityCost, (ha _).1, (ha _).2]

end HostNet.Restore
end OAI.LinearAlgebra.MatrixExponent.Packing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Freeze
open scoped Classical

variable {F : Type} {a b : Wire} {G : Diagram F a b} (Z : Freeze G)

private theorem parallel_tether (i : slots Z.x ⊕ slots Z.y) (e : G.E)
    (hs : G.source e = G.source (Z.tether i)) (ht : G.target e = G.target (Z.tether i)) :
    ∃ j, Z.tether j = e ∧ Z.border.tensor j = Z.border.tensor i ∧
      portEnd Z.core j = portEnd Z.core i := by
  cases i with
  | inl i =>
    have h : Z.frozen (G.target e) := ht.symm ▸ (Z.input i).property
    obtain ⟨j, hj⟩ := Z.input.surjective ⟨e, h⟩
    have eq : Z.tether (.inl j) = e := congrArg Subtype.val hj
    exact ⟨.inl j, eq, Subtype.ext ((congrArg G.target eq).trans ht),
      Subtype.ext ((congrArg G.source eq).trans hs)⟩
  | inr i =>
    have h : Z.frozen (G.source e) := hs.symm ▸ (Z.output i).property
    obtain ⟨j, hj⟩ := Z.output.surjective ⟨e, h⟩
    have eq : Z.tether (.inr j) = e := congrArg Subtype.val hj
    exact ⟨.inr j, eq, Subtype.ext ((congrArg G.source eq).trans hs),
      Subtype.ext ((congrArg G.target eq).trans ht)⟩

namespace Frame
variable {V : Type} [Fintype V] {h u : ℕ} {Z}
    (H : Z.Frame V h) (hu : 0 < u) (hd : Z.Divisible u)
    (L : Fringe Z.x Z.y Z.Fixed) (hL : L.tensor = Z.border.tensor)

theorem host_parallel
    (hw : ∀ v w, u ∣ Fintype.card {e // G.source e = v ∧ G.target e = w})
    (i : slots Z.x ⊕ slots Z.y) : u ≤ (H.host hu hd L hL).parallelBits i := by
  let Q := H.host hu hd L hL
  let W := {e // G.source e = G.source (Z.tether i) ∧ G.target e = G.target (Z.tether i)}
  have : Nonempty W := ⟨⟨Z.tether i, rfl, rfl⟩⟩
  have lower : u ≤ Fintype.card W := Nat.le_of_dvd Fintype.card_pos (hw _ _)
  refine lower.trans ?_
  choose j he ht hc using fun e : W => Z.parallel_tether i e.val e.property.1 e.property.2
  have far (e : W) : Q.far (j e) = Q.far i :=
    congrArg (fun v : Z.Core => H.place v.val) (hc e)
  let f (e : W) : {p // L.tensor p = L.tensor i ∧ Q.far p = Q.far i} :=
    ⟨j e, by rw [hL]; exact ht e, far e⟩
  have inj : Function.Injective f := by
    intro e e' eq
    exact Subtype.ext ((he e).symm.trans
      ((congrArg (fun p => Z.tether p.val) eq).trans (he e')))
  unfold HostNet.parallelBits
  convert! Fintype.card_le_of_injective f inj using 2

end Frame
end OAI.LinearAlgebra.MatrixExponent.Packing.Freeze
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript.Selector

variable {I A C : Type}

def domain (S : Selector I C) (e : A ≃ I) : Selector A C where
  write a := S.write (e a)
  read c := (S.read c).map e.symm
  valid c a := by
    rw [Option.map_eq_some_iff]
    simp only [e.symm_apply_eq, exists_eq_right, S.valid]

def fiber {C : A → Type} (k : I → A) (S : ∀ a, Selector {i // k i = a} (C a)) :
    Selector I (Σ a, C a) where
  write i := ⟨k i, (S (k i)).write ⟨i, rfl⟩⟩
  read a := ((S a.1).read a.2).map Subtype.val
  valid a i := by
    rcases a with ⟨a, c⟩
    constructor
    · intro he
      obtain ⟨⟨j, hj⟩, hc, rfl⟩ := Option.map_eq_some_iff.mp he
      change k j = a at hj
      subst a
      exact congrArg (Sigma.mk (k j)) (((S _).valid _ _).mp hc)
    · intro he
      cases he
      rw [((S _).valid _ _).mpr rfl]
      rfl

noncomputable section
open scoped Classical
variable {P V k : ℕ} [Fintype I] [LinearOrder I]

def ranked {n : ℕ} (h : Fintype.card I ≤ n) : Selector I (Fin n) :=
  (ordinal _ _ h).domain (Fintype.orderIsoFinOfCardEq I rfl).symm.toEquiv

private def level (f : I → ℕ) (hk : ∀ i, f i ≤ 2 ^ k) (i : I) : Fin (k + 1) :=
  ⟨Nat.clog 2 (f i), Nat.lt_succ_of_le (Nat.clog_le_of_le_pow (hk i))⟩

omit [LinearOrder I] in
private theorem fits (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) (b : Fin (k + 1)) :
    Fintype.card {i // level f hk i = b} ≤ seats P V b.val := by
  rw [Fintype.card_subtype]
  let S := Finset.univ.filter (fun i => level f hk i = b)
  have hb (i : I) (hi : i ∈ S) : 2 ^ b.val ≤ 2 * f i := by
    have he := congrArg Fin.val (Finset.mem_filter.mp hi).2
    rw [← he]
    exact pow_clog_le_twice (hp i)
  refine le_min ((Finset.card_le_univ _).trans hn) ((Nat.le_div_iff_mul_le (by positivity)).mpr ?_)
  calc
    S.card * 2 ^ b.val = ∑ _ ∈ S, 2 ^ b.val := by simp
    _ ≤ ∑ i ∈ S, 2 * f i := Finset.sum_le_sum hb
    _ ≤ ∑ i, 2 * f i := Finset.sum_le_sum_of_subset (Finset.subset_univ _)
    _ ≤ 2 * V := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left _ hs

def packed (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) : Selector I (Slot P V k) :=
  fiber (level f hk) (fun b => ranked (fits f hp hn hs hk b))

theorem packed_size (f : I → ℕ) (hp : ∀ i, 0 < f i) (hn : Fintype.card I ≤ P)
    (hs : ∑ i, f i ≤ V) (hk : ∀ i, f i ≤ 2 ^ k) (i : I) :
    f i ≤ capacity ((packed f hp hn hs hk).write i) :=
  Nat.le_pow_clog (by decide) _

end
end OAI.LinearAlgebra.MatrixExponent.Transcript.Selector
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript

variable {X E T : Type}

structure Copies (X E T : Type) where
  link : X ⊕ T → X ⊕ T → Prop
  root : E → T
  origin : T → X ⊕ E
  root_name : ∀ i, origin (root i) = .inr i
  compatible : ∀ a b, link a b → Sum.elim Sum.inl origin a = Sum.elim Sum.inl origin b
  reaches : ∀ i, Relation.EqvGen link (.inr i) (Sum.map id root (origin i))

namespace Copies
variable (C : Copies X E T) (x : X → Bool)

def source := Sum.elim Sum.inl C.origin

def assign (b : E → Bool) : T → Bool := Sum.elim x b ∘ C.origin

def Agrees (t : T → Bool) : Prop := ∀ a b, C.link a b → Sum.elim x t a = Sum.elim x t b

theorem assign_root (b : E → Bool) : C.assign x b ∘ C.root = b := by
  funext i
  simp [assign, C.root_name]

theorem read (b : E → Bool) (a : X ⊕ T) :
    Sum.elim x (C.assign x b) a = Sum.elim x b (C.source a) := by
  cases a <;> rfl

theorem agrees_assign (b : E → Bool) : C.Agrees x (C.assign x b) := by
  intro i j he
  rw [C.read, C.read, show C.source i = C.source j from C.compatible _ _ he]

theorem determines {t : T → Bool} (h : C.Agrees x t) : t = C.assign x (t ∘ C.root) := by
  have he (i j : X ⊕ T) (hij : Relation.EqvGen C.link i j) : Sum.elim x t i = Sum.elim x t j := by
    induction hij with
    | refl => rfl
    | rel a b hab => exact h a b hab
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih ih' => exact ih.trans ih'
  funext i
  have hi := he _ _ (C.reaches i)
  unfold assign Function.comp
  cases ha : C.origin i <;> simpa only [ha, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, id_eq] using hi

def assignments : (E → Bool) ≃ {t // C.Agrees x t} where
  toFun b := ⟨C.assign x b, C.agrees_assign x b⟩
  invFun t := t.val ∘ C.root
  left_inv b := C.assign_root x b
  right_inv t := Subtype.ext (C.determines x t.2).symm

noncomputable section
open scoped Classical

theorem contract [Fintype E] [Fintype T] {F : Type} [AddCommMonoid F] (f : (T → Bool) → F) :
    (∑ t, if C.Agrees x t then f t else 0) = ∑ b, f (C.assign x b) := by
  rw [← Finset.sum_filter, Finset.sum_subtype (p := C.Agrees x) _ Finset.mem_filter_univ f]
  exact (Fintype.sum_equiv (C.assignments x) _ _ (fun _ => rfl)).symm

end
end Copies
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Transcript
open scoped Classical

variable {F : Type} {x y : Wire}

abbrev Boundary (x y : Wire) := Bool ⊕ (slots x ⊕ slots y)

def exterior (a : Val x) (b : Val y) : Boundary x y → Bool :=
  Sum.elim id (Sum.elim (bits x a) (bits y b))

abbrev Ports (T : Table F) := slots T.1 ⊕ slots T.2.1

def sample (T : Table F) (z : Ports T → Bool) :=
  T.2.2 ((bits T.1).symm (z ∘ Sum.inl)) ((bits T.2.1).symm (z ∘ Sum.inr))

def wires (G : Diagram F x y) (v : G.V) : Ports (G.table v) → Boundary x y ⊕ G.E
  | .inl i => Sum.map (fun p => .inr (.inl p)) id (G.src ⟨v, i⟩)
  | .inr i => Sum.map (fun p => .inr (.inr p)) id (G.dst ⟨v, i⟩)

theorem sample_wires (G : Diagram F x y) (v : G.V) (a : Val x) (b : Val y) (z : G.E → Bool) :
    sample (G.table v) (Sum.elim (exterior a b) z ∘ wires G v) = G.vertex a b z v := by
  unfold sample Diagram.vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext i
  · simp only [Function.comp_apply, wires]
    cases G.src ⟨v, i⟩ <;> rfl
  · simp only [Function.comp_apply, wires]
    cases G.dst ⟨v, i⟩ <;> rfl

structure Route (G : Diagram F x y) (T : Type) where
  copies : Copies (Boundary x y) G.E T
  tap : ∀ v, Ports (G.table v) → Boundary x y ⊕ T
  source : ∀ v i, copies.source (tap v i) = wires G v i

namespace Route
variable {G : Diagram F x y} {T : Type} (r : Route G T)

def vertex (a : Val x) (b : Val y) (t : T → Bool) (v : G.V) :=
  sample (G.table v) (Sum.elim (exterior a b) t ∘ r.tap v)

theorem vertex_assign (a : Val x) (b : Val y) (z : G.E → Bool) (v : G.V) :
    r.vertex a b (r.copies.assign (exterior a b) z) v = G.vertex a b z v := by
  rw [← sample_wires]
  unfold vertex
  congr 1
  funext i
  simp only [Function.comp_apply, Copies.read, r.source]

variable [Field F]

def value (a : Val x) (b : Val y) (t : T → Bool) : F :=
  if r.copies.Agrees (exterior a b) t then ∏ v, r.vertex a b t v else 0

theorem contract [Fintype T] (a : Val x) (b : Val y) :
    ∑ t, r.value a b t = G.eval a b := by
  unfold value
  rw [Copies.contract]
  simp only [vertex_assign, Diagram.eval]

end Route
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Transcript

def positions : (a : Wire) → slots a ≃ Fin (wd a)
  | .unit => Equiv.equivOfIsEmpty Empty (Fin 0)
  | .bit => (Equiv.equivPUnit.{1, 1} Unit).trans (Equiv.equivPUnit (Fin 1)).symm
  | .pair a b => ((positions a).sumCongr (positions b)).trans finSumFinEquiv

variable {F : Type} {d : ℕ}

def query (name : Fin d → Bool) (T : Table F) (u : Ports T → Bool) : List Bool :=
  List.ofFn name ++ List.ofFn (u ∘ (positions (.pair T.1 T.2.1)).symm)

theorem query_length (name : Fin d → Bool) (T : Table F) (u : Ports T → Bool) :
    (query name T u).length = d + (wd T.1 + wd T.2.1) := by simp [query, wd]

noncomputable section
open scoped Classical

structure Dictionary (F : Type) (d : ℕ) where
  table : (Fin d → Bool) → Table F

namespace Dictionary
variable (D : Dictionary F d)

private abbrev Request := Σ c, Ports (D.table c) → Bool

private def encode (u : D.Request) := query u.1 (D.table u.1) u.2

private theorem injected : Function.Injective D.encode := by
  rintro ⟨a, x⟩ ⟨b, y⟩ he
  unfold encode query at he
  have h : a = b := by
    apply List.ofFn_injective
    simpa using congrArg (List.take d) he
  subst b
  have hy := List.ofFn_injective (List.append_cancel_left he)
  have hxy : x = y := by
    funext i
    simpa using congrFun hy (positions (.pair (D.table a).1 (D.table a).2.1) i)
  subst y
  rfl

def eval [Zero F] : List Bool → F :=
  Function.extend D.encode (fun u => sample (D.table u.1) u.2) (fun _ => 0)

theorem eval_query [Zero F] (name : Fin d → Bool) (T : Table F)
    (h : D.table name = T) (u : Ports T → Bool) : D.eval (query name T u) = sample T u := by
  subst T
  exact D.injected.extend_apply _ _ ⟨name, u⟩

theorem of_card [Zero F] (s : Finset (Table F)) (h : s.card ≤ 2 ^ d) :
    ∃ (D : Dictionary F d) (name : s → Fin d → Bool), ∀ a, D.table (name a) = a.val := by
  obtain ⟨f⟩ : Nonempty (s ↪ (Fin d → Bool)) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa using h
  let z : Table F := ⟨.unit, .unit, fun _ _ => 0⟩
  refine ⟨⟨Function.extend f Subtype.val (fun _ => z)⟩, f, ?_⟩
  exact fun a => f.injective.extend_apply Subtype.val (fun _ => z) a

end Dictionary
end
end OAI.LinearAlgebra.MatrixExponent.Transcript
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

open Transcript

variable {F : Type} {a b : Wire} (G : Diagram F a b)

def portPeer (v : G.V) : Ports (G.table v) → Bool × Option (G.V × ℕ)
  | .inl i => (false, (G.src ⟨v, i⟩).elim (fun _ => none) fun e =>
      let p := G.dst.symm (.inr e)
      some (p.1, (positions (G.table p.1).2.1 p.2).val))
  | .inr i => (true, (G.dst ⟨v, i⟩).elim (fun _ => none) fun e =>
      let p := G.src.symm (.inr e)
      some (p.1, (positions (G.table p.1).1 p.2).val))

def peer (v : G.V) (i : Fin (G.arity v)) :=
  G.portPeer v ((positions (.pair (G.table v).1 (G.table v).2.1)).symm i)

def advance {V : Type} (p : Bool × Option (V × ℕ)) : Bool × Option (V × ℕ) :=
  (p.1, p.2.map (fun t => (t.1, t.2 + 1)))

def PortOrder (R : ℕ) : Prop :=
  ∀ v, ∃ block : Fin (G.arity v) → Fin R, Monotone block ∧
    ∀ i j, i.val + 1 = j.val → block i = block j → G.peer v j = advance (G.peer v i)

theorem portOrder_of_arity {R : ℕ} (h : ∀ v, G.arity v ≤ R) : G.PortOrder R := by
  intro v
  refine ⟨Fin.castLE (h v), fun _ _ he => he, fun i j he hh => ?_⟩
  have := congrArg Fin.val hh
  change i.val = j.val at this
  omega

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Transcript

variable {F : Type} {a b : Wire} (G : Diagram F a b)

def srcOffset (e : G.E) : ℕ :=
  let p := G.src.symm (.inr e)
  (positions (G.table p.1).1 p.2).val

theorem srcOffset_inj {e f : G.E} (hs : G.source e = G.source f)
    (ho : G.srcOffset e = G.srcOffset f) : e = f := by
  apply Sum.inr.inj
  apply G.src.symm.injective
  unfold source at hs
  unfold srcOffset at ho
  generalize G.src.symm (.inr e) = p, G.src.symm (.inr f) = q at hs ho ⊢
  rcases p with ⟨v, i⟩
  rcases q with ⟨w, j⟩
  change v = w at hs
  subst w
  have he : i = j := (positions (G.table v).1).injective (Fin.ext ho)
  rw [he]

private abbrev indexAt (v : G.V) : Ports (G.table v) ≃ Fin (G.arity v) :=
  positions (.pair (G.table v).1 (G.table v).2.1)

def wireAt (v : G.V) (i : Fin (G.arity v)) : Boundary a b ⊕ G.E :=
  wires G v ((G.indexAt v).symm i)

private theorem port_next (v : G.V) (i j : Ports (G.table v))
    (hs : (positions (.pair (G.table v).1 (G.table v).2.1) i).val + 1 =
      (positions (.pair (G.table v).1 (G.table v).2.1) j).val)
    (hn : G.portPeer v j = advance (G.portPeer v i)) :
    (∃ x y, wires G v i = .inl x ∧ wires G v j = .inl y) ∨
    (∃ e f, wires G v i = .inr e ∧ wires G v j = .inr f ∧
      G.source e = G.source f ∧ G.target e = G.target f ∧ G.srcOffset e + 1 = G.srcOffset f) := by
  rcases i with i | i <;> rcases j with j | j
  · cases hi : G.src ⟨v, i⟩ <;> cases hj : G.src ⟨v, j⟩ <;>
      simp only [portPeer, advance, hi, hj, Sum.elim_inl, Sum.elim_inr, Option.map_none,
        Option.map_some, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, true_and] at hn
    · exact .inl ⟨_, _, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl⟩
    · rename_i e f
      refine .inr ⟨e, f, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl, ?_, hn.1.symm, ?_⟩
      · simp only [source, ←hi, ←hj, Equiv.symm_apply_apply]
      · unfold srcOffset
        rw [←hi, ←hj, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
        exact hs
  · cases congrArg Prod.fst hn
  · cases congrArg Prod.fst hn
  · cases hi : G.dst ⟨v, i⟩ <;> cases hj : G.dst ⟨v, j⟩ <;>
      simp only [portPeer, advance, hi, hj, Sum.elim_inl, Sum.elim_inr, Option.map_none,
        Option.map_some, Prod.mk.injEq, Option.some.injEq, reduceCtorEq, true_and] at hn
    · exact .inl ⟨_, _, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl⟩
    · rename_i e f
      refine .inr ⟨e, f, by rw [wires, hi]; rfl, by rw [wires, hj]; rfl, hn.1.symm, ?_, hn.2.symm⟩
      simp only [target, ←hi, ←hj, Equiv.symm_apply_apply]

theorem wireAt_next (v : G.V) {i j : Fin (G.arity v)}
    (hs : i.val + 1 = j.val) (hn : G.peer v j = advance (G.peer v i)) :
    (∃ x y, G.wireAt v i = .inl x ∧ G.wireAt v j = .inl y) ∨
    (∃ e f, G.wireAt v i = .inr e ∧ G.wireAt v j = .inr f ∧
      G.source e = G.source f ∧ G.target e = G.target f ∧ G.srcOffset e + 1 = G.srcOffset f) := by
  apply G.port_next _ _ _ _ hn
  change (G.indexAt v ((G.indexAt v).symm i)).val + 1 = (G.indexAt v ((G.indexAt v).symm j)).val
  simpa only [Equiv.apply_symm_apply] using hs

def endAt : (Σ v, Fin (G.arity v)) ≃ G.End :=
  (Equiv.sigmaCongrRight (fun v => (G.indexAt v).symm)).trans G.portEquiv

theorem station_endAt (p : Σ v, Fin (G.arity v)) : G.station (G.endAt p) = p.1 :=
  G.station_port _

def endWire : G.End → Boundary a b ⊕ G.E
  | .inl i => Sum.map (fun t => .inr (.inl t)) id i
  | .inr j => Sum.map (fun t => .inr (.inr t)) id j

theorem wireAt_eq (v : G.V) (i : Fin (G.arity v)) :
    G.wireAt v i = G.endWire (G.endAt ⟨v, i⟩) := by
  change wires G v _ = G.endWire (G.portEquiv ⟨v, (G.indexAt v).symm i⟩)
  cases (G.indexAt v).symm i <;> rfl

theorem peer_side (v : G.V) (i : Fin (G.arity v)) :
    (G.peer v i).1 = (G.endAt ⟨v, i⟩).isRight := by
  change (G.portPeer v ((G.indexAt v).symm i)).1 = (G.portEquiv ⟨v, (G.indexAt v).symm i⟩).isRight
  cases (G.indexAt v).symm i <;> rfl

theorem wireAt_incident (v : G.V) (i : Fin (G.arity v)) {e : G.E} (h : G.wireAt v i = .inr e) :
    G.source e = v ∨ G.target e = v := by
  have hv := G.station_endAt ⟨v, i⟩
  rw [wireAt_eq] at h
  generalize G.endAt ⟨v, i⟩ = z at hv h
  rcases z with (x|e') | (y|e') <;> cases h
  · exact .inl hv
  · exact .inr hv

theorem wireAt_inj (loopless : ∀ e, G.source e ≠ G.target e) (v : G.V) :
    Function.Injective (G.wireAt v) := by
  intro i j h
  have hi := G.station_endAt ⟨v, i⟩
  have hj := G.station_endAt ⟨v, j⟩
  rw [wireAt_eq, wireAt_eq] at h
  have eq : G.endAt ⟨v, i⟩ = G.endAt ⟨v, j⟩ := by
    generalize G.endAt ⟨v, i⟩ = z at hi h ⊢
    generalize G.endAt ⟨v, j⟩ = w at hj h ⊢
    rcases z with (x|e) | (y|e) <;> rcases w with (x'|e') | (y'|e') <;> cases h <;> try rfl
    · exact (loopless _ (hi.trans hj.symm)).elim
    · exact (loopless _ (hj.trans hi.symm)).elim
  exact eq_of_heq (Sigma.mk.inj (G.endAt.injective eq)).2

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Transcript

variable {F E : Type} {a b : Wire}

def pickLeft : Boundary a b ⊕ E → Option (slots a)
  | .inl (.inr (.inl i)) => some i
  | _ => none

def pickRight : Boundary a b ⊕ E → Option (slots b)
  | .inl (.inr (.inr j)) => some j
  | _ => none

variable (G : Diagram F a b) (v : G.V)

def extLeft := (List.ofFn (G.wireAt v)).filterMap pickLeft
def extRight := (List.ofFn (G.wireAt v)).filterMap pickRight

private theorem exterior_spec {X : Type} (pick : Boundary a b ⊕ G.E → Option X)
    (side : X → G.End) (hs : ∀ e t, pick (G.endWire e) = some t ↔ e = side t) :
    ((List.ofFn (G.wireAt v)).filterMap pick).Nodup ∧
      ∀ t, t ∈ (List.ofFn (G.wireAt v)).filterMap pick ↔ G.station (side t) = v := by
  have he i t : pick (G.wireAt v i) = some t ↔ G.endAt ⟨v, i⟩ = side t := by
    rw [wireAt_eq, hs]
  constructor
  · rw [List.ofFn_eq_map, List.filterMap_map]
    apply List.Nodup.filterMap _ (List.nodup_finRange _)
    intro i j t hi hj
    have h := G.endAt.injective (((he i t).mp hi).trans ((he j t).mp hj).symm)
    exact eq_of_heq (Sigma.mk.inj h).2
  · intro t
    constructor
    · rintro ht
      obtain ⟨w, hw, heq⟩ := List.mem_filterMap.mp ht
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hw
      rw [← (he i t).mp heq, station_endAt]
    · intro ht
      obtain ⟨⟨w, i⟩, hi⟩ := G.endAt.surjective (side t)
      have hw : w = v := (G.station_endAt ⟨w, i⟩).symm.trans (hi ▸ ht)
      subst w
      exact List.mem_filterMap.mpr ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, (he i t).mpr hi⟩

private theorem left_spec : (G.extLeft v).Nodup ∧
    ∀ i, i ∈ G.extLeft v ↔ Packing.portEnd G (.inl i) = v := by
  apply G.exterior_spec v pickLeft (fun i => .inl (.inl i))
  rintro ((i|e)|(j|e)) t <;> simp [endWire, pickLeft]

private theorem right_spec : (G.extRight v).Nodup ∧
    ∀ j, j ∈ G.extRight v ↔ Packing.portEnd G (.inr j) = v := by
  apply G.exterior_spec v pickRight (fun j => .inr (.inl j))
  rintro ((i|e)|(j|e)) t <;> simp [endWire, pickRight]

theorem extLeft_nodup : (G.extLeft v).Nodup := (G.left_spec v).1

theorem extRight_nodup : (G.extRight v).Nodup := (G.right_spec v).1

@[simp] theorem mem_extLeft (i : slots a) : i ∈ G.extLeft v ↔ Packing.portEnd G (.inl i) = v :=
  (G.left_spec v).2 i

@[simp] theorem mem_extRight (j : slots b) : j ∈ G.extRight v ↔ Packing.portEnd G (.inr j) = v :=
  (G.right_spec v).2 j

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Transcript

variable {F α : Type} {a b : Wire}

def restore (x : α → Bool) : List (Bool × Option α) → List Bool → List Bool → List Bool
  | [], _, _ => []
  | (_, some i) :: ps, l, r => x i :: restore x ps l r
  | (false, none) :: ps, l, r => l.headD false :: restore x ps l.tail r
  | (true, none) :: ps, l, r => r.headD false :: restore x ps l r.tail

def fromList (T : Table F) (l : List Bool) :=
  sample T (fun i => (l[(positions (.pair T.1 T.2.1) i).val]?).getD false)

variable (G : Diagram F a b) (v : G.V)

theorem exterior_side (i : Fin (G.arity v)) {k : slots a ⊕ slots b}
    (he : G.wireAt v i = .inl (.inr k)) : (G.peer v i).1 = k.isRight := by
  rw [peer_side]
  rw [wireAt_eq] at he
  generalize G.endAt ⟨v, i⟩ = j at he ⊢
  rcases j with (u|e)|(t|e) <;> cases he <;> rfl

theorem vertex_restore (p : Fin (G.arity v) → Bool × Option α) (x : α → Bool)
    (s : Val a) (t : Val b) (z : G.E → Bool)
    (hp : ∀ i e, G.wireAt v i = .inr e → ∃ j, (p i).2 = some j ∧ z e = x j)
    (hl : ∀ i k, G.wireAt v i = .inl (.inr k) → p i = (k.isRight, none)) :
    G.vertex s t z v = fromList (G.table v) (restore x (List.ofFn p)
      ((G.extLeft v).map (bits a s)) ((G.extRight v).map (bits b t))) := by
  let read i := Sum.elim (exterior s t) z (G.wireAt v i)
  have go (l : List (Fin (G.arity v))) :
      restore x (l.map p) (((l.map (G.wireAt v)).filterMap pickLeft).map (bits a s))
        (((l.map (G.wireAt v)).filterMap pickRight).map (bits b t)) = l.map read := by
    induction l with
    | nil => rfl
    | cons i l ih =>
      cases he : G.wireAt v i with
      | inl k =>
        rcases k with c | (u | w)
        · rw [wireAt_eq] at he
          generalize G.endAt ⟨v, i⟩ = j at he
          rcases j with (u|e)|(t|e) <;> cases he
        · simp [he, hl i _ he, restore, read, exterior, pickLeft, pickRight, -List.filterMap_map]
          exact ih
        · simp [he, hl i _ he, restore, read, exterior, pickLeft, pickRight, -List.filterMap_map]
          exact ih
      | inr e =>
        obtain ⟨j, hj, hz⟩ := hp i e he
        obtain ⟨d, hd⟩ : ∃ d, p i = (d, some j) := ⟨_, Prod.ext rfl hj⟩
        simp [he, hd, restore, read, hz, pickLeft, pickRight, -List.filterMap_map]
        exact ih
  have hr : restore x (List.ofFn p) ((G.extLeft v).map (bits a s))
      ((G.extRight v).map (bits b t)) = List.ofFn read := by
    simpa only [extLeft, extRight, List.ofFn_eq_map] using go (List.finRange _)
  rw [hr, ← sample_wires, fromList]
  apply congrArg
  funext i
  let ord : Ports (G.table v) ≃ Fin (G.arity v) := positions (.pair (G.table v).1 (G.table v).2.1)
  change _ = ((List.ofFn read)[(ord i).val]?).getD false
  simp only [List.getElem?_ofFn, dite_eq_left (ord i).isLt, Option.getD_some]
  change _ = Sum.elim (exterior s t) z (wires G v (ord.symm (ord i)))
  rw [Equiv.symm_apply_apply]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Diagram
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Diagram

variable {F : Type} {a b : Wire} (G : Diagram F a b)

private theorem slot_pos {d : Wire} (i : slots d) : 0 < wd d :=
  (card_slots d) ▸ Fintype.card_pos_iff.mpr ⟨i⟩

private def keepSlots (d : G.V → Wire) (h : ∀ v, wd (d v) ≤ G.arity v) :
    (Σ v : {v // 0 < G.arity v}, slots (d v.val)) ≃ Σ v, slots (d v) where
  toFun i := ⟨i.1.val, i.2⟩
  invFun i := ⟨⟨i.1, (slot_pos i.2).trans_le (h i.1)⟩, i.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

abbrev prune : Diagram F a b where
  V := {v : G.V // 0 < G.arity v}
  E := G.E
  table v := G.table v.val
  src := (G.keepSlots (fun v => (G.table v).1) (fun _ => Nat.le_add_right _ _)).trans G.src
  dst := (G.keepSlots (fun v => (G.table v).2.1) (fun _ => Nat.le_add_left _ _)).trans G.dst

theorem arity_prune (v : G.prune.V) : G.prune.arity v = G.arity v.val := rfl

theorem source_prune (e : G.E) : (G.prune.source e).val = G.source e := rfl

theorem target_prune (e : G.E) : (G.prune.target e).val = G.target e := rfl

private theorem scalar_vertex (v : G.V) (hv : ¬0 < G.arity v)
    (x x' : Val a) (y y' : Val b) (z z' : G.E → Bool) :
    G.vertex x y z v = G.vertex x' y' z' v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext i
  · exact (hv ((slot_pos i).trans_le (Nat.le_add_right _ _))).elim
  · exact (hv ((slot_pos i).trans_le (Nat.le_add_left _ _))).elim

theorem eval_prune [Field F] : ∃ c : F, ∀ x y, c * G.prune.eval x y = G.eval x y := by
  classical
  let x₀ := (bits a).symm (fun _ => false)
  let y₀ := (bits b).symm (fun _ => false)
  refine ⟨∏ v : {v // ¬0 < G.arity v}, G.vertex x₀ y₀ (fun _ => false) v.val, ?_⟩
  intro x y
  rw [eval, eval, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_comm, ← Fintype.prod_subtype_mul_prod_subtype (fun v => 0 < G.arity v)
    (G.vertex x y z)]
  apply congrArg
  exact Finset.prod_congr rfl fun v _ => G.scalar_vertex v.val v.property _ _ _ _ _ _

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Classical Diagonal

variable {F I : Type} {n : ℕ} {a b : Wire} (G : Diagram F a b) (c : I ≃ Fin n)

private def collect (Z : G.V → Type) : (Σ q : I × G.V, Z q.2) ≃ I × (Σ v, Z v) where
  toFun q := (q.1.1, ⟨q.1.2, q.2⟩)
  invFun q := ⟨(q.1, q.2.1), q.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

private def io (d : Wire) (Z : G.V → Type) (p : (Σ v, Z v) ≃ slots d ⊕ G.E) :
    (Σ q : I × G.V, Z q.2) ≃ slots (copies d n) ⊕ (I × G.E) :=
  (G.collect Z).trans <| ((Equiv.refl I).prodCongr p).trans <|
    (Equiv.prodSumDistrib _ _ _).trans <|
      (((c.prodCongr (.refl _)).trans (port d n).symm).sumCongr (.refl _))

abbrev replicate [Fintype I] : Diagram F (copies a n) (copies b n) where
  V := I × G.V
  E := I × G.E
  table v := G.table v.2
  src := G.io c a (fun v => slots (G.table v).1) G.src
  dst := G.io c b (fun v => slots (G.table v).2.1) G.dst

private theorem read_io (d : Wire) (Z : G.V → Type) (p : (Σ v, Z v) ≃ slots d ⊕ G.E)
    (x : Fin n → Val d) (z : I → G.E → Bool) (i : I) (v : G.V) (t : Z v) :
    Sum.elim (bits (copies d n) (bundle d n x)) (Function.uncurry z)
      (G.io c d Z p ⟨(i, v), t⟩) = Sum.elim (bits d (x (c i))) (z i) (p ⟨v, t⟩) := by
  change Sum.elim _ _ (Sum.map _ _ (Equiv.prodSumDistrib I _ _ (i, p ⟨v, t⟩))) = _
  cases p ⟨v, t⟩ with
  | inl s =>
    change bits (copies d n) (bundle d n x) ((port d n).symm (c i, s)) = _
    simp [bits_bundle]
  | inr e => rfl

private theorem bundle_surj (d : Wire) (n : ℕ) : Function.Surjective (bundle d n) := by
  intro x
  let v := fun i => (bits d).symm (fun s => bits (copies d n) x ((port d n).symm (i, s)))
  refine ⟨v, (bits _).injective (funext fun s => ?_)⟩
  simp only [bits_bundle, v, Equiv.apply_symm_apply, Prod.mk.eta, Equiv.symm_apply_apply]

variable [Fintype I]

@[simp] theorem source_replicate (i : I) (e : G.E) :
    (G.replicate c).source (i, e) = (i, G.source e) := rfl

@[simp] theorem target_replicate (i : I) (e : G.E) :
    (G.replicate c).target (i, e) = (i, G.target e) := rfl

theorem vertex_replicate (x : Fin n → Val a) (y : Fin n → Val b) (z : I → G.E → Bool)
    (i : I) (v : G.V) :
    (G.replicate c).vertex (bundle a n x) (bundle b n y) (Function.uncurry z) (i, v) =
      G.vertex (x (c i)) (y (c i)) (z i) v := by
  unfold vertex
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext t
  · exact G.read_io c a _ G.src x z i v t
  · exact G.read_io c b _ G.dst y z i v t

private theorem eval_curry [Field F] {E : Type} [Fintype E] (e : G.E ≃ I × E) (x : Val a) (y : Val b) :
    G.eval x y = ∑ z : I → E → Bool, ∏ v, G.vertex x y (Function.uncurry z ∘ e) v := by
  let q := (e.arrowCongr (Equiv.refl Bool)).trans (Equiv.curry I E Bool)
  unfold eval
  rw [← q.symm.sum_comp]
  rfl

theorem eval_replicate [Field F] : (G.replicate c).eval = power G.eval n := by
  funext x y
  obtain ⟨X, rfl⟩ := bundle_surj _ _ x
  obtain ⟨Y, rfl⟩ := bundle_surj _ _ y
  rw [power_bundle, ← c.prod_comp]
  rw [eval_curry (G.replicate c) (I := I) (E := G.E) (Equiv.refl _)]
  unfold eval
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Fintype.prod_prod_type]
  exact Finset.prod_congr rfl (fun i _ => Finset.prod_congr rfl
    (fun v _ => G.vertex_replicate c X Y z i v))

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

section

namespace OAI.LinearAlgebra.MatrixExponent

variable {F : Type} [Field F]

def DWide (F : Type) [Field F] (u : ℕ) (L : Set (Table F))
    (a b : Wire) (f : Val a → Val b) (m : ℕ) : Prop :=
  ∃ s ≤ m, Wide F u L a b (fun x y => if f x = y then 1 else 0) s

namespace DWide
variable {u m n : ℕ} {L : Set (Table F)} {a b c d : Wire}
variable {f : Val a → Val b}

theorem mono (h : DWide F u L a b f m) (hv : m ≤ n) : DWide F u L a b f n :=
  let ⟨s, hs, hw⟩ := h
  ⟨s, hs.trans hv, hw⟩

theorem pre {g : Val b → Val c} (h : DWide F u L b c g m) (k : Rewire a b f) :
    DWide F u L a c (fun x => g (f x)) m :=
  let ⟨s, hs, hw⟩ := h
  ⟨s, hs, hw.pre k⟩

theorem post {g : Val b → Val c} (h : DWide F u L a b f m) (k : Rewire b c g) :
    DWide F u L a c (fun x => g (f x)) m := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨_, hk, he⟩ := k.inverse
  exact ⟨s, hs, by simpa only [he] using hw.post hk⟩

theorem comp {g : Val b → Val c} (h : DWide F u L a b f m) (k : DWide F u L b c g n) :
    DWide F u L a c (fun x => g (f x)) (m + n) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨t, ht, hv⟩ := k
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    using hw.comp hv

theorem par {g : Val c → Val d} (h : DWide F u L a b f m) (k : DWide F u L c d g n) :
    DWide F u L (.pair a c) (.pair b d) (fun x => (f x.1, g x.2)) (m + n) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨t, ht, hv⟩ := k
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  simpa only [Prod.ext_iff, ite_and, ite_mul, one_mul, zero_mul] using hw.par hv

theorem of_dnet (hu : 3 ≤ u) (h : DNet F a b f m) : DWide F u L a b f (4 * m) := by
  obtain ⟨s, hs, hw⟩ := h
  obtain ⟨v, hv, hv'⟩ := hw.includeWide (L := L) hu
  exact ⟨v, hv.trans (Nat.mul_le_mul_left _ hs), hv'⟩

theorem many (h : DWide F u L a b f m) (t : ℕ) :
    DWide F u L (copies a t) (copies b t) (mapCopies f t) (t * m) := by
  induction t with
  | zero => exact ⟨0, Nat.zero_le _, Wide.empty⟩
  | succ t ih => rw [Nat.succ_mul, Nat.add_comm (t * m)]; exact h.par ih

def columnModel (F : Type) [Field F] (u : ℕ) (L : Set (Table F)) : Columns.Model :=
  ⟨DWide F u L, pre, post, comp, mono⟩

end DWide
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram

open Finset Sphere.Layout
open scoped Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b)

def width (v w : G.V) : ℕ := Fintype.card {e // G.source e = v ∧ G.target e = w}

def padWidth (R n : ℕ) : ℕ := n + if R ∣ n then 0 else R - n % R

@[simp] theorem padWidth_zero (R : ℕ) : padWidth R 0 = 0 := by simp [padWidth]

theorem le_padWidth (R n : ℕ) : n ≤ padWidth R n := Nat.le_add_right _ _

theorem padWidth_le (R n : ℕ) : padWidth R n ≤ n + R := by
  unfold padWidth
  split_ifs <;> omega

theorem dvd_padWidth {R : ℕ} (hR : 0 < R) (n : ℕ) : R ∣ padWidth R n := by
  unfold padWidth
  split_ifs with hd
  · simpa using hd
  · refine ⟨n / R + 1, ?_⟩
    rw [mul_add, mul_one]
    have := Nat.mod_add_div n R
    have := Nat.mod_lt n hR
    omega

private abbrev Bundle (p : G.V × G.V) := {e // G.source e = p.1 ∧ G.target e = p.2}

private def padCode (R : ℕ) (p : G.V × G.V) :
    (G.Bundle p → Bool) ↪ (Fin (padWidth R (G.width p.1 p.2)) → Bool) where
  toFun z i := if hi : i.val < G.width p.1 p.2 then
    z ((Fintype.equivFin (G.Bundle p)).symm ⟨i.val, hi⟩) else false
  inj' x y he := by
    funext e
    let i := Fintype.equivFin (G.Bundle p) e
    have hi : i.val < G.width p.1 p.2 := i.isLt
    have h := congrFun he ⟨i.val, hi.trans_le (le_padWidth R _)⟩
    simp only [dite_eq_left hi] at h
    change x ((Fintype.equivFin _).symm i) = y ((Fintype.equivFin _).symm i) at h
    simpa only [i, Equiv.symm_apply_apply] using h

private def bundleBits : (∀ p, G.Bundle p → Bool) ≃ (G.E → Bool) where
  toFun z e := z (G.source e, G.target e) ⟨e, rfl, rfl⟩
  invFun z _ e := z e.val
  left_inv z := by
    funext p e
    rcases p with ⟨v, w⟩
    rcases e with ⟨e, hv, hw⟩
    cases hv
    cases hw
    rfl
  right_inv _ := rfl

private abbrev padded (R : ℕ) : Bundled F a b where
  V := G.V
  E := G.V × G.V
  state p := G.Bundle p → Bool
  width p := padWidth R (G.width p.1 p.2)
  code := G.padCode R
  src := Prod.fst
  dst := Prod.snd
  left i := (G.src.symm (.inl i)).1
  right i := (G.dst.symm (.inl i)).1
  station v x y z := G.vertex x y (G.bundleBits z) v
  locality v x y z x' y' z' hx hy hz := by
    apply G.local_weight
    · rintro (i | e) hi
      · exact hx i hi
      · exact congrFun (hz (G.source e, G.target e) (.inl hi)) ⟨e, rfl, rfl⟩
    · rintro (i | e) hi
      · exact hy i hi
      · exact congrFun (hz (G.source e, G.target e) (.inr hi)) ⟨e, rfl, rfl⟩

variable [Field F]

abbrev pad (R : ℕ) : Diagram F a b := (G.padded R).diagram

theorem eval_pad (R : ℕ) : (G.pad R).eval = G.eval := by
  refine (G.padded R).eval_diagram.trans ?_
  let : DecidableEq (G.V × G.V) := Classical.typeDecidableEq _
  funext x y
  unfold Bundled.eval eval
  apply Fintype.sum_equiv G.bundleBits
  exact fun _ => rfl

theorem width_pad (R : ℕ) (v w : G.V) :
    (G.pad R).width v w = padWidth R (G.width v w) := by
  trans ∑ p : G.V × G.V, if p.1 = v ∧ p.2 = w then padWidth R (G.width p.1 p.2) else 0
  · exact (G.padded R).card_bits (fun p => p.1 = v ∧ p.2 = w)
  · rw [Fintype.sum_prod_type]
    simp [ite_and]

theorem divisible_pad {R : ℕ} (hR : 0 < R) (v w : G.V) : R ∣ (G.pad R).width v w := by
  rw [width_pad]
  exact dvd_padWidth hR _

theorem contact_pad (R : ℕ) (e : (G.pad R).E) :
    ∃ t : G.E, G.source t = (G.pad R).source e ∧ G.target t = (G.pad R).target e := by
  have hp : 0 < G.width e.1.1 e.1.2 := by
    have he : 0 < padWidth R (G.width e.1.1 e.1.2) := Nat.zero_lt_of_lt e.2.isLt
    by_contra! hn
    rw [Nat.eq_zero_of_le_zero hn, padWidth_zero] at he
    exact he.false
  obtain ⟨t⟩ := Fintype.card_pos_iff.mp hp
  exact ⟨t.val, t.property⟩

private def outerArity (v : G.V) :=
  Fintype.card {i // (G.src.symm (.inl i)).1 = v} +
  Fintype.card {i // (G.dst.symm (.inl i)).1 = v}

omit [Field F] in
private theorem arity_width (v : G.V) :
    G.arity v = G.outerArity v + ∑ w, (G.width v w + G.width w v) := by
  have row : (∑ w, G.width v w) = ∑ e, if G.source e = v then 1 else 0 := by
    simp only [width, Fintype.card_subtype, card_filter]
    rw [sum_comm]
    simp [and_comm (a := G.source _ = v), ite_and]
  have col : (∑ w, G.width w v) = ∑ e, if G.target e = v then 1 else 0 := by
    simp only [width, Fintype.card_subtype, card_filter]
    rw [sum_comm]
    simp [ite_and]
  rw [sum_add_distrib, row, col, ← G.degree, Fintype.card_subtype, card_filter, Fintype.sum_sum_type]
  simp only [outerArity, Fintype.card_subtype, card_filter, Fintype.sum_sum_type, station,
    Sum.elim_inl, Sum.elim_inr, source, target]
  ac_rfl

private theorem arity_pad_eq (R : ℕ) (v : G.V) :
    (G.pad R).arity v = G.outerArity v +
      ∑ w, (padWidth R (G.width v w) + padWidth R (G.width w v)) := by
  rw [arity_width]
  congr 1
  apply sum_congr rfl
  intro w _
  rw [width_pad, width_pad]

theorem arity_le_pad (R : ℕ) (v : G.V) : G.arity v ≤ (G.pad R).arity v := by
  rw [arity_pad_eq, arity_width]
  exact Nat.add_le_add_left (sum_le_sum fun w _ =>
    Nat.add_le_add (le_padWidth R (G.width v w)) (le_padWidth R (G.width w v))) _

theorem arity_pad (R : ℕ) (v : G.V) :
    (G.pad R).arity v ≤ G.arity v + 2 * R * Fintype.card {w // 0 < G.width v w ∨ 0 < G.width w v} := by
  rw [arity_pad_eq, arity_width, Fintype.card_subtype, card_filter, mul_sum, add_assoc,
    ← sum_add_distrib]
  apply Nat.add_le_add_left
  apply sum_le_sum
  intro w _
  split_ifs with hw
  · have := padWidth_le R (G.width v w)
    have := padWidth_le R (G.width w v)
    omega
  · have h₁ : G.width v w = 0 := by omega
    have h₂ : G.width w v = 0 := by omega
    simp [h₁, h₂]

theorem arity_pad_le_twice (R : ℕ) (h : ∀ v w, 0 < G.width v w → R ≤ G.width v w) (v : G.V) :
    (G.pad R).arity v ≤ 2 * G.arity v := by
  have hw (v w : G.V) : padWidth R (G.width v w) ≤ 2 * G.width v w := by
    by_cases hz : G.width v w = 0
    · simp [hz]
    · have := h v w (Nat.pos_of_ne_zero hz)
      have := padWidth_le R (G.width v w)
      omega
  rw [arity_pad_eq, arity_width, mul_add, mul_sum]
  apply Nat.add_le_add (by omega)
  exact sum_le_sum fun w _ => by rw [mul_add]; exact Nat.add_le_add (hw v w) (hw w v)

end OAI.LinearAlgebra.MatrixExponent.Diagram
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Classical

variable {V : Type} {t : ℕ} (d : V → ℕ)

abbrev Node := (Σ v, Cell (d v)) × Fin (t + 1)

namespace Node

variable {d} (hd : ∀ v, d v ≤ t)

def address (k : ℕ) (v : V) (x : Cell t) (p : Cell (d v)) : Cell (d v) :=
  fun i => if i.val < k then p i else x (i.castLE (hd v))

def residue (k : ℕ) (v : V) (x : Cell t) (p : Cell (d v)) : Cell t :=
  fun i => if h : k ≤ i.val ∧ i.val < d v then p ⟨i.val, h.2⟩ else x i

theorem inject (k : ℕ) (v : V) {x y : Cell t} {p q : Cell (d v)}
    (h₁ : address hd k v x p = address hd k v y q)
    (h₂ : residue k v x p = residue k v y q) : x = y ∧ p = q := by
  constructor
  · funext i
    by_cases h : k ≤ i.val ∧ i.val < d v
    · simpa only [address, ite_eq_right h.1.not_gt, Fin.castLE_mk, Fin.eta] using
        congrFun h₁ (⟨i, h.2⟩ : Fin (d v))
    · simpa [residue, h] using congrFun h₂ i
  · funext i
    by_cases h : i.val < k
    · simpa [address, h] using congrFun h₁ i
    · simpa [residue, not_lt.mp h] using congrFun h₂ (i.castLE (hd v))

def atLayer (k : Fin (t + 1)) (x : Cell t) (p : Σ v, Cell (d v)) : Node (t := t) d :=
  (⟨p.1, address hd k.val p.1 x p.2⟩, k)

def start (v : V) (x : Cell t) : Node (t := t) d := (⟨v, ancestor (hd v) x⟩, 0)

@[simp] theorem layer_zero (x : Cell t) (p : Σ v, Cell (d v)) :
    atLayer hd 0 x p = start hd p.1 x := rfl

@[simp] theorem layer_last (x : Cell t) (p : Σ v, Cell (d v)) :
    atLayer hd (Fin.last t) x p = (p, Fin.last t) := by
  have he : address hd t p.1 x p.2 = p.2 := by
    funext i; exact ite_eq_left (i.isLt.trans_le (hd _))
  simp only [atLayer, Fin.val_last, he, Sigma.eta]

theorem layer_inj {i j : Fin (t + 1)} {x y : Cell t} {p q : Σ v, Cell (d v)}
    (hp : atLayer hd i x p = atLayer hd j y q)
    (hr : residue i.val p.1 x p.2 = residue j.val q.1 y q.2) :
    i = j ∧ x = y ∧ p = q := by
  have hij : i = j := congrArg Prod.snd hp
  subst j
  rcases p with ⟨u, p⟩; rcases q with ⟨v, q⟩
  have huv : u = v := congrArg (fun z => z.1.1) hp
  subst v
  have h : address hd i u x p = address hd i u y q := by
    simpa [atLayer] using congrArg Prod.fst hp
  obtain ⟨rfl, rfl⟩ := inject hd i u h hr
  exact ⟨rfl, rfl, rfl⟩

def next (p : Node (t := t) d) (j : Fin (t + 1)) (b : ZMod 2) : Node (t := t) d :=
  (⟨p.1.1, fun i => if i.val = min p.2.val j.val then b else p.1.2 i⟩, j)

def links (p : Node (t := t) d) : Finset (Node (t := t) d) :=
  (Finset.univ.image (next p ⟨p.2.val - 1, by have := p.2.isLt; omega⟩)) ∪
    (Finset.univ.image (next p ⟨min t (p.2.val + 1), by omega⟩))

theorem links_card (p : Node (t := t) d) : (links p).card ≤ 4 := by
  unfold links
  refine (Finset.card_union_le _ _).trans ?_
  have h (j) : (Finset.univ.image (next p j)).card ≤ 2 :=
    Finset.card_image_le.trans (by simp)
  exact Nat.add_le_add (h _) (h _)

theorem layer_link (i j : Fin (t + 1)) (hc : i.val + 1 = j.val ∨ j.val + 1 = i.val)
    (x : Cell t) (p : Σ v, Cell (d v)) : atLayer hd j x p ∈ links (atLayer hd i x p) := by
  let v := p.1
  let k := min i.val j.val
  let b := if h : k < d v then address hd j.val v x p.2 ⟨k, h⟩ else 0
  have hm : next (atLayer hd i x p) j b = atLayer hd j x p := by
    unfold next atLayer
    congr 2
    funext e
    change (if e.val = k then b else address hd i.val v x p.2 e) = address hd j.val v x p.2 e
    by_cases he : e.val = k
    · have hv : e.val < d v := e.isLt
      simp [he.symm, b, hv]
    · have : (e.val < i.val) = (e.val < j.val) := propext (by unfold k at he; omega)
      simp only [ite_eq_right he, address, this]
  unfold links
  apply Finset.mem_union.mpr
  rcases hc with h|h
  · right
    have h' : min t ((atLayer hd i x p).2.val + 1) = j.val := by
      change min t (i.val + 1) = _; have := j.isLt; omega
    simp only [h', Fin.eta]
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hm⟩
  · left
    have h' : (atLayer hd i x p).2.val - 1 = j.val := by change i.val - 1 = _; omega
    simp only [h', Fin.eta]
    exact Finset.mem_image.mpr ⟨b, Finset.mem_univ _, hm⟩

end Node
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

theorem bins {A B : Type} [Fintype A] [Fintype B] (f : A → B) (l : A → ℝ)
    (D : ℕ) (T : ℝ) (hD : 0 < D) (hl : ∀ x, 0 ≤ l x) (hb : ∀ b, push f l b ≤ D * T) :
    ∃ s : A → Fin D, (∑ z, (push (fun x => (f x, s x)) l z) ^ 2) ≤
      (∑ x, l x ^ 2) + 2 * T * (∑ x, l x) := by
  have : Nonempty (Fin D) := ⟨⟨0, hD⟩⟩
  let mass (S : Finset A) (s : A → Fin D) (z : B × Fin D) :=
    ∑ x ∈ S, if (f x, s x) = z then l x else 0
  have cap S s b : (∑ i, mass S s (b, i)) ≤ D * T := by
    unfold mass
    rw [sum_comm]
    simp only [Prod.mk.injEq, ite_and, sum_ite_irrel, sum_ite_eq, mem_univ, ite_true, sum_const_zero]
    refine le_trans ?_ (hb b)
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => by
      split_ifs <;> first | exact hl x | exact le_rfl
  have aux (S : Finset A) : ∃ s, (∑ z, (mass S s z) ^ 2) ≤
      (∑ x ∈ S, l x ^ 2) + 2 * T * (∑ x ∈ S, l x) := by
    induction S using Finset.induction with
    | empty => exact ⟨fun _ => ⟨0, hD⟩, by simp [mass]⟩
    | @insert x S hx ih =>
      obtain ⟨s, hs⟩ := ih
      have he : (∑ i, mass S s (f x, i)) ≤ ∑ _i : Fin D, T := by simpa using cap S s (f x)
      obtain ⟨i, _, hi⟩ := exists_le_of_sum_le univ_nonempty he
      let s' := Function.update s x i
      have eq z : mass (insert x S) s' z = (if (f x, i) = z then l x else 0) + mass S s z := by
        unfold mass
        rw [sum_insert hx, show s' x = i by simp [s']]
        congr 1
        apply sum_congr rfl
        intro y hy
        rw [show s' y = s y from Function.update_of_ne (show y ≠ x from fun e => hx (e ▸ hy)) _ _]
      have sq z : (mass (insert x S) s' z) ^ 2 ≤
          (if (f x, i) = z then l x ^ 2 + 2 * T * l x else 0) + (mass S s z) ^ 2 := by
        rw [eq]
        split_ifs with h
        · subst z
          nlinarith only [mul_le_mul_of_nonneg_right hi (hl x)]
        · simp
      refine ⟨s', ?_⟩
      have := sum_le_sum (s := univ) (fun z _ => sq z)
      simp only [sum_add_distrib, sum_ite_eq, mem_univ, ite_true] at this
      rw [sum_insert hx, sum_insert hx]
      linarith
  obtain ⟨s, hs⟩ := aux univ
  refine ⟨s, ?_⟩
  have he z : push (fun x => (f x, s x)) l z = mass univ s z := by
    apply sum_congr rfl
    intro x _
    split_ifs <;> rfl
  simpa only [he] using hs

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) {h t : ℕ}

def dim (v : G.V) := Nat.clog 2 (G.arity v)

abbrev Site (t : ℕ) := Node (t := t) (dim G)

theorem card (t : ℕ) : Fintype.card (Site G t) ≤ 2 * G.cost * (t + 1) := by
  rw [Fintype.card_prod, Fintype.card_sigma, Fintype.card_fin, Diagram.cost, Finset.mul_sum]
  refine Nat.mul_le_mul_right _ (Finset.sum_le_sum (fun v _ => ?_))
  rw [card_cell, dim]
  by_cases h : G.arity v = 0
  · simp [h]
  · exact (Transcript.pow_clog_le_twice (Nat.pos_of_ne_zero h)).trans (by omega)

private def address (v : G.V) : G.Port v ↪ Cell (dim G v) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_sum, card_slots, card_slots, card_cell]
    exact Nat.le_pow_clog (by decide) _))

def port : G.End ↪ Σ v, Cell (dim G v) :=
  G.portEquiv.symm.toEmbedding.trans
    ⟨fun z => ⟨z.1, address G z.1 z.2⟩, by
      rintro ⟨v, p⟩ ⟨w, q⟩ he
      have hv : v = w := congrArg Sigma.fst he
      subst w
      have hp := (address G v).injective (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
      exact congrArg (Sigma.mk v) hp⟩

theorem station (e : G.End) : (port G e).1 = G.station e := by
  have := (G.station_port (G.portEquiv.symm e)).symm
  rwa [Equiv.apply_symm_apply] at this

def other : G.End → G.End
  | .inl (.inr e) => .inr (.inr e)
  | .inr (.inr e) => .inl (.inr e)
  | x => x

def peer (z : Site G t) : Site G t :=
  if h : ∃ e, port G e = z.1 then (port G (other G h.choose), z.2) else z

theorem peer_port (e : G.End) (i : Fin (t + 1)) :
    peer G (port G e, i) = (port G (other G e), i) := by
  have h : ∃ z, port G z = port G e := ⟨e, rfl⟩
  simp only [peer, dite_eq_left h, (port G).injective h.choose_spec]

def adjacent (z : Site G t) :=
  (insert (peer G z) (Node.links z)).filter fun w => z ∈ insert (peer G w) (Node.links w)

theorem adj_sym (v z : Site G t) (hv : z ∈ adjacent G v) : v ∈ adjacent G z := by
  simpa only [adjacent, Finset.mem_filter, and_comm] using hv

theorem adj_card (v : Site G t) : (adjacent G v).card ≤ 5 :=
  (Finset.card_filter_le _ _).trans ((Finset.card_insert_le _ _).trans
    (Nat.add_le_add_right (Node.links_card v) 1))

variable (bound : ∀ v, dim G v ≤ t)

def place (i : Fin (t + 1)) (x : Cell t) (e : G.End) : Site G t :=
  Node.atLayer bound i x (port G e)

theorem line (i j : Fin (t + 1)) (h : i.val + 1 = j.val ∨ j.val + 1 = i.val) (x : Cell t) (e : G.End) :
    place G bound j x e ∈ adjacent G (place G bound i x e) :=
  Finset.mem_filter.mpr
    ⟨Finset.mem_insert_of_mem (Node.layer_link bound i j h x _),
     Finset.mem_insert_of_mem (Node.layer_link bound j i h.symm x _)⟩

def endpoint {t : ℕ} (e : G.E) (k : ℕ) : G.End :=
  if k ≤ t then .inl (.inr e) else .inr (.inr e)

def level (t k : ℕ) : Fin (t + 1) := ⟨min k (2 * t + 1 - k), by omega⟩

def walk (k : ℕ) (x : Cell t) (e : G.E) : Site G t :=
  place G bound (level t k) x (endpoint (t := t) G e k)

theorem walk_start (x : Cell t) (e : G.E) :
    walk G bound 0 x e = Node.start bound (G.source e) x := by
  rw [walk, place, show level t 0 = 0 by ext; simp [level], Node.layer_zero, station]
  simp [endpoint, Diagram.station, Diagram.source]

theorem walk_end (x : Cell t) (e : G.E) :
    walk G bound (2 * t + 1) x e = Node.start bound (G.target e) x := by
  rw [walk, place, show level t (2 * t + 1) = 0 by ext; simp [level], Node.layer_zero, station]
  simp [endpoint, Diagram.station, Diagram.target, show ¬ 2 * t + 1 ≤ t by omega]

theorem walk_adj (x : Cell t) (e : G.E) (k : ℕ) (hk : k < 2 * t + 1) :
    walk G bound (k + 1) x e ∈ adjacent G (walk G bound k x e) := by
  rcases lt_trichotomy k t with h | he | h
  · unfold walk endpoint
    rw [ite_eq_left (show k + 1 ≤ t by omega), ite_eq_left h.le]
    exact line G bound _ _ (by left; dsimp [level]; omega) _ _
  · subst k
    have h₁ : level t t = Fin.last t := Fin.ext (by simp [level]; omega)
    have h₂ : level t (t + 1) = Fin.last t := Fin.ext (by simp [level]; omega)
    simp only [walk, h₁, h₂, endpoint, ite_eq_left le_rfl, ite_eq_right (show ¬t + 1 ≤ t by omega),
      place, Node.layer_last, adjacent, Finset.mem_filter, Finset.mem_insert, peer_port, other]
    simp
  · unfold walk endpoint
    rw [ite_eq_right (show ¬ k + 1 ≤ t by omega), ite_eq_right h.not_ge]
    exact line G bound _ _ (by right; dsimp [level]; omega) _ _

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing Classical

variable {F : Type} {a b : Wire} (G : Diagram F a b) {t h : ℕ} (bound : ∀ v, dim G v ≤ t)

abbrev Index (t h : ℕ) := Cell t × Cell h
abbrev Task := Fin (t + 1) × Index t h × G.End

def atTask (e : Task G (t := t) (h := h)) : Site G t × Cell h :=
  (place G bound e.1 e.2.1.1 e.2.2, e.2.1.2)

private def rest (e : Task G (t := t) (h := h)) : Cell t :=
  Node.residue e.1.val (port G e.2.2).1 e.2.1.1 (port G e.2.2).2

private theorem unique_task {e f : Task G (t := t) (h := h)}
    (he : atTask G bound e = atTask G bound f) (hr : rest G e = rest G f) : e = f := by
  obtain ⟨h₁, h₂, h₃⟩ := Node.layer_inj bound (congrArg Prod.fst he) hr
  have h₄ := congrArg Prod.snd he
  exact Prod.ext h₁ (Prod.ext (Prod.ext h₂ h₄) ((port G).injective h₃))

theorem capacity {X : Type} [Fintype X] (f : X ↪ Task G (t := t) (h := h))
    (k : X → Site G t × Cell h) (eqn : ∀ x, atTask G bound (f x) = k x)
    (y : Site G t × Cell h) : Fintype.card {x // k x = y} ≤ 2 ^ t := by
  rw [← card_cell t]
  apply Fintype.card_le_of_injective (fun x : {x // k x = y} => rest G (f x))
  intro x z hr
  exact Subtype.ext (f.injective (unique_task G bound
    (by rw [eqn, eqn, x.property, z.property]) hr))

abbrev Channel := Fin (2 * t + 1) × Index t h × G.E

def route (j : ℕ) (e : Index t h × G.E) : Site G t × Cell h :=
  (walk G bound j e.1.1 e.2, e.1.2)

private def task (s : ℕ) (e : Channel G (t := t) (h := h)) : Task G (t := t) (h := h) :=
  (level t (e.1.val + s), e.2.1, endpoint (t := t) G e.2.2 (e.1.val + s))

private theorem task_inj (s : ℕ) (hs : s ≤ 1) :
    Function.Injective (task (t := t) (h := h) G s) := by
  rintro ⟨i, x, e⟩ ⟨j, y, f⟩ he
  have h₁ : min (i.val + s) (2 * t + 1 - (i.val + s)) = min (j.val + s) (2 * t + 1 - (j.val + s)) :=
    congrArg (fun z => z.1.val) he
  have h₂ : x = y := congrArg (fun z => z.2.1) he
  have h₃ : endpoint (t := t) G e (i.val + s) = endpoint (t := t) G f (j.val + s) :=
    congrArg (fun z => z.2.2) he
  by_cases hi : i.val + s ≤ t <;> by_cases hj : j.val + s ≤ t
  all_goals simp [endpoint, hi, hj] at h₃
  all_goals have : i = j := Fin.ext (by have := i.isLt; have := j.isLt; omega)
  all_goals simp only [this, h₂, h₃]

theorem edge_capacity (s : ℕ) (hs : s ≤ 1) (y : Site G t × Cell h) :
    Fintype.card {e : Channel G (t := t) (h := h) // route G bound (e.1.val + s) e.2 = y} ≤ 2 ^ t :=
  capacity G bound ⟨_, task_inj G s hs⟩ _ (fun _ => rfl) y

def owner (p : Index t h × G.V) : Site G t × Cell h :=
  (Node.start bound p.2 p.1.1, p.1.2)

theorem exterior_capacity {n : ℕ} (c : Index t h ≃ Fin n) (y : Site G t × Cell h) :
    Fintype.card {i : slots (copies a n) // owner G bound ((G.replicate c).src.symm (.inl i)).1 = y}
      ≤ 2 ^ t ∧
    Fintype.card {i : slots (copies b n) // owner G bound ((G.replicate c).dst.symm (.inl i)).1 = y}
      ≤ 2 ^ t := by
  have aux (w : Wire) (f : slots w ↪ G.End) :
      Fintype.card {i : slots (copies w n) //
        owner G bound (c.symm (Diagonal.port w n i).1, G.station (f (Diagonal.port w n i).2)) = y}
        ≤ 2 ^ t := by
    let e : slots (copies w n) ↪ Task G (t := t) (h := h) :=
      ((Diagonal.port w n).toEmbedding.trans (c.symm.toEmbedding.prodMap f)).trans
        ⟨fun p => (0, p), fun _ _ h => congrArg Prod.snd h⟩
    refine capacity G bound e _ ?_ y
    intro i
    change (Node.atLayer bound 0 _ _, _) = _
    rw [Node.layer_zero, station]
    rfl
  exact ⟨aux a (Function.Embedding.inl.trans Function.Embedding.inl),
    aux b (Function.Embedding.inl.trans Function.Embedding.inr)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset

structure Board (F : Type) (x y : Wire) (h : ℕ) where
  V : Type
  [fv : Fintype V]
  diagram : Diagram F x y
  place : diagram.V → V × Cell h
  one : Function.Injective place
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  edge : ∀ e, let q := place (diagram.source e)
    let p := place (diagram.target e)
    p.2 = q.2 ∧ p.1 ∈ adj q.1
  charge : diagram.V → ℝ
  cover : ∀ v, diagram.arity v ≤ charge v

instance proofInstance013_1 : ProjectionType (@Board.fv) := @Board.fv

namespace Board

variable {F : Type} {x y : Wire} {h : ℕ} (P : Board F x y h)

def seats := Fintype.card P.V * 2 ^ h

def Ready (g D T : ℕ) (L θ : ℝ) : Prop :=
  (∀ v, (P.adj v).card ≤ g) ∧
  (∑ v, P.charge v) ≤ L ∧ (∑ v, P.charge v ^ 2) ≤ L * T ∧
  ∀ v, P.charge v ≤ (D : ℝ) * T / 2 ∧ (P.charge v = 0 ∨ θ * T ≤ P.charge v)

end Board
end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
open Packing Classical

variable {F : Type} [Field F] {a b : Wire} (G : Diagram F a b) {t h n : ℕ}
    (bound : ∀ v, dim G v ≤ t) (c : Index t h ≃ Fin n)

private abbrev paths := Spectral.Packet.Rule.path F (route (h := h) G bound) (2 * t + 1)

omit [Field F] in
private theorem aligned :
    (G.replicate c).Aligned (fun _ : Unit => owner G bound) (fun _ => id)
      (fun e => (route G bound 0 e, route G bound (2 * t + 1) e)) := by
  rintro _ ⟨⟨x, y⟩, e⟩
  simp only [Diagram.source_replicate, Diagram.target_replicate, owner, route, id_eq,
    walk_start, walk_end, and_self]

abbrev diagram := (G.replicate c).replaced (paths G bound) (fun _ => owner G bound) (fun _ => id) ()

theorem eval : (diagram G bound c).eval = power G.eval n := by
  funext x y
  have he := (G.replicate c).eval_replaced (paths G bound)
    (fun _ => owner G bound) (fun _ => id) x y
  rw [Fintype.sum_unique, Diagram.eval_replicate] at he
  exact he

theorem linked (e : (diagram G bound c).E) :
    let p := (diagram G bound c).source e
    let q := (diagram G bound c).target e
    q.2 = p.2 ∧ q.1 ∈ adjacent G p.1 := by
  obtain ⟨⟨⟨k, x, w⟩, he⟩, rfl⟩ := ((G.replicate c).cutEdges (paths G bound) _ _ (aligned G bound c) ()).surjective e
  exact ⟨rfl, walk_adj G bound x.1 w _ k.isLt⟩

theorem arity (v : Site G t × Cell h) :
    (diagram G bound c).arity v ≤ 4 * 2 ^ t := by
  have hw := (G.replicate c).arity_replaced (paths G bound) _ _ (aligned G bound c) () v
  obtain ⟨hin, hout⟩ := exterior_capacity G bound c v
  have hs := edge_capacity G bound 0 (by decide) v
  have ht := edge_capacity G bound 1 le_rfl v
  have hy := Nat.add_le_add (Nat.add_le_add hin hout) (Nat.add_le_add hs ht)
  simp only [← Nat.card_eq_fintype_card, id_eq, add_zero] at hw hy
  refine hw.trans ?_
  refine hy.trans ?_
  omega

def board : Board F (copies a n) (copies b n) h where
  V := Site G t
  diagram := diagram G bound c
  place := id
  one := Function.injective_id
  adj := adjacent G
  sym := adj_sym G
  edge := linked G bound c
  charge _ := 4 * (2 : ℝ) ^ t
  cover := by
    intro v
    exact_mod_cast arity G bound c v

theorem ready {D : ℕ} {θ : ℝ} (hD : 8 ≤ D) (hθ : θ ≤ (4 : ℝ)) :
    (board G bound c).Ready 5 D (2 ^ t) (16 * (2 : ℝ) ^ t * (Fintype.card (Site G t) * 2 ^ h : ℕ)) θ := by
  have hv : Fintype.card (diagram G bound c).V = Fintype.card (Site G t) * 2 ^ h := by
    change Fintype.card (Site G t × Cell h) = _
    rw [Fintype.card_prod, card_cell]
  have hD' : 8 ≤ (D : ℝ) := by exact_mod_cast hD
  refine ⟨adj_card G, ?_, ?_, ?_⟩
  · change (∑ _ : (diagram G bound c).V, 4 * (2 : ℝ) ^ t) ≤ _
    rw [Finset.sum_const, Finset.card_univ, hv, nsmul_eq_mul, mul_comm]
    gcongr; norm_num
  · change (∑ _ : (diagram G bound c).V, (4 * (2 : ℝ) ^ t) ^ 2) ≤ _
    rw [Finset.sum_const, Finset.card_univ, hv, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    exact le_of_eq (by ring)
  · intro v
    change 4 * (2 : ℝ) ^ t ≤ _ ∧ (_ ∨ θ * _ ≤ 4 * (2 : ℝ) ^ t)
    simp only [Nat.cast_pow, Nat.cast_ofNat]
    exact ⟨by rw [le_div_iff₀ (by norm_num)]; nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) t],
      Or.inr (mul_le_mul_of_nonneg_right hθ (by positivity))⟩

theorem initial (G : Diagram F a b) (t h D : ℕ) (θ : ℝ)
    (hu : ∀ v, G.arity v ≤ 2 ^ t) (hD : 8 ≤ D) (hθ : θ ≤ 4) :
    ∃ P : Board F (copies a (2 ^ t * 2 ^ h)) (copies b (2 ^ t * 2 ^ h)) h,
      P.diagram.eval = power G.eval (2 ^ t * 2 ^ h) ∧
      Fintype.card P.V ≤ 2 * G.cost * (t + 1) ∧
      P.Ready 5 D (2 ^ t) (16 * (2 : ℝ) ^ t * P.seats) θ := by
  have bound (v) : dim G v ≤ t := (Nat.clog_le_iff_le_pow (by decide)).mpr (hu v)
  let c : Index t h ≃ Fin (2 ^ t * 2 ^ h) := Fintype.equivOfCardEq (by simp [Index, Cell])
  exact ⟨board G bound c, eval G bound c, card G t, ready G bound c hD hθ⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Stack
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable {h k : ℕ}

def degree (f : Fin (2 ^ h) → Fin (2 ^ k)) (x : Fin (2 ^ h) → Bool) (j : Fin (2 ^ k)) :=
  (Finset.univ.filter fun i => x i = true ∧ f i = j).card

def Regular (S : Finset (Fin (2 ^ k))) (d : ℕ) (L R : Fin (2 ^ h) → Fin (2 ^ k))
    (x : Fin (2 ^ h) → Bool) : Prop :=
  (∀ j, degree L x j = if j ∈ S then d else 0) ∧
  (∀ j, degree R x j = if j ∈ S then d else 0)

def halves (h : ℕ) : Fin (2 ^ h) ⊕ Fin (2 ^ h) ≃ Fin (2 ^ (h + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

def join {α : Type} (f g : Fin (2 ^ h) → α) := Sum.elim f g ∘ (halves h).symm

def dummyLabel (S : Finset (Fin (2 ^ k))) (i : Fin (2 ^ h)) : Fin (2 ^ k) :=
  if ha : i.val < S.card then (S.equivFin.symm ⟨i.val, ha⟩).val else 0

def dummy (h : ℕ) : Fin (2 ^ (h + 1)) → Bool := join (fun _ => false) (fun _ => true)

def weights (S : Finset (Fin (2 ^ k))) (d : ℕ) (x : Fin (2 ^ h) → Bool) :=
  join (fun i => if x i then 2 ^ (h + 1) / d else 0)
    (fun i => if i.val < S.card then 2 ^ (h + 1) % d else 0)

def matching (S : Finset (Fin (2 ^ k))) (d : ℕ) (L R : Fin (2 ^ h) → Fin (2 ^ k))
    (x : Fin (2 ^ h) → Bool) (i : Fin (2 ^ h)) : Bool :=
  let y := (halve (join L (dummyLabel S)) (join R (dummyLabel S)) (dummy h))^[h + 1]
    (weights S d x)
  decide (y (halves h (.inl i)) = 1)

private theorem sum_halves (m : Fin (2 ^ (h + 1)) → ℕ) :
    ∑ i, m i = ∑ i, m (halves h (.inl i)) + ∑ i, m (halves h (.inr i)) := by
  rw [← (halves h).sum_comp, Fintype.sum_sum_type]

private theorem stock_join (f g : Fin (2 ^ h) → Fin (2 ^ k)) (m : Fin (2 ^ (h + 1)) → ℕ)
    (j : Fin (2 ^ k)) :
    stock (join f g) m j = stock f (fun i => m (halves h (.inl i))) j +
      stock g (fun i => m (halves h (.inr i))) j := by
  simp only [stock, Finset.sum_filter]
  rw [sum_halves]
  simp only [join, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]

private theorem stock_uniform (f : Fin (2 ^ h) → Fin (2 ^ k)) (x : Fin (2 ^ h) → Bool)
    (a : ℕ) (j : Fin (2 ^ k)) :
    stock f (fun i => if x i then a else 0) j = degree f x j * a := by
  unfold stock degree
  rw [← Finset.sum_filter, Finset.sum_const, Finset.filter_filter]
  simp only [and_comm, nsmul_eq_mul, Nat.cast_id]

private theorem dummy_degree (S : Finset (Fin (2 ^ k))) (hs : S.card ≤ 2 ^ h) (j : Fin (2 ^ k)) :
    degree (dummyLabel (h := h) S) (fun i => decide (i.val < S.card)) j =
      if j ∈ S then 1 else 0 := by
  let P := Finset.univ.filter (fun i : Fin (2 ^ h) => i.val < S.card ∧ dummyLabel S i = j)
  suffices P.card = if j ∈ S then 1 else 0 by simpa [P, degree] using this
  by_cases hj : j ∈ S
  · let i := (S.equivFin ⟨j, hj⟩).castLE hs
    have h : P = {i} := by
      ext t
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · rintro ⟨ht, he⟩
        rw [dummyLabel, dite_eq_left ht] at he
        have hh : S.equivFin.symm ⟨t.val, ht⟩ = ⟨j, hj⟩ := Subtype.ext he
        exact Fin.ext (congrArg (fun t : Fin S.card => t.val) (S.equivFin.symm_apply_eq.mp hh))
      · rintro rfl
        simp [dummyLabel, i]
    simp [h, hj]
  · have h : P = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro i hi
      obtain ⟨ht, he⟩ := (Finset.mem_filter.mp hi).2
      rw [dummyLabel, dite_eq_left ht] at he
      exact hj (he ▸ (S.equivFin.symm ⟨i.val, ht⟩).property)
    simp [h, hj]

variable {S : Finset (Fin (2 ^ k))} {d : ℕ} {L R : Fin (2 ^ h) → Fin (2 ^ k)} {x : Fin (2 ^ h) → Bool}

private theorem regular_stock (hs : S.card ≤ 2 ^ h)
    (he : ∀ j, degree L x j = if j ∈ S then d else 0) (j : Fin (2 ^ k)) :
    stock (join L (dummyLabel S)) (weights S d x) j = if j ∈ S then 2 ^ (h + 1) else 0 := by
  rw [stock_join]
  simp only [weights, join, Function.comp_apply, Equiv.symm_apply_apply, Sum.elim_inl, Sum.elim_inr]
  have hg := stock_uniform (dummyLabel (h := h) S) (fun i => decide (i.val < S.card))
    (2 ^ (h + 1) % d) j
  simp only [decide_eq_true_eq, dummy_degree S hs] at hg
  rw [stock_uniform, he, hg]
  by_cases hj : j ∈ S
  · simp only [hj, ite_true, one_mul, Nat.div_add_mod]
  · simp [hj]

private theorem few_dummies (hd : 1 ≤ d) (hs : S.card * d ≤ 2 ^ h) :
    dummyStock (dummy h) (weights S d x) < 2 ^ (h + 1) := by
  rw [dummyStock, Finset.sum_filter, sum_halves]
  simp only [dummy, weights, join, Function.comp_apply, Equiv.symm_apply_apply,
    Sum.elim_inl, Sum.elim_inr, Bool.false_eq_true, ite_false, ite_true, Finset.sum_const_zero, zero_add]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Nat.cast_id]
  have hb : (Finset.univ.filter fun i : Fin (2 ^ h) => i.val < S.card).card ≤ S.card := by
    refine le_trans (Finset.card_le_card_of_injOn (t := Finset.range S.card)
      Fin.val ?_ Fin.val_injective.injOn) (Finset.card_range _).le
    exact fun _ hi => Finset.mem_range.mpr (Finset.mem_filter.mp hi).2
  exact ((Nat.mul_le_mul hb (Nat.mod_lt _ hd).le).trans hs).trans_lt
    (by rw [pow_succ]; have := Nat.two_pow_pos h; omega)

theorem Regular.matching (he : Regular S d L R x) (hd : 1 ≤ d) (hs : S.card * d ≤ 2 ^ h) :
    Regular S 1 L R (matching S d L R x) ∧ ∀ i, matching S d L R x i = true → x i = true := by
  have sz := (Nat.le_mul_of_pos_right _ hd).trans hs
  let y := (halve (join L (dummyLabel S)) (join R (dummyLabel S)) (dummy h))^[h + 1] (weights S d x)
  obtain ⟨hl, hr, hm, hz⟩ := perfect S (regular_stock sz he.1) (regular_stock sz he.2) (few_dummies hd hs)
  have hz' (i : Fin (2 ^ h)) : y (halves h (.inr i)) = 0 := hz _ (by simp [dummy, join])
  let Y := MatrixExponent.Coloring.matching S d L R x
  have hy (i) : Y i = true ↔ y (halves h (.inl i)) = 1 := decide_eq_true_iff
  have aux (p : Fin (2 ^ h) → Fin (2 ^ k))
      (hp : ∀ j, stock (join p (dummyLabel S)) y j = if j ∈ S then 1 else 0) (j : Fin (2 ^ k)) :
      degree p Y j = if j ∈ S then 1 else 0 := by
    let m (i) := y (halves h (.inl i))
    have hv (k) : stock p m k = if k ∈ S then 1 else 0 := by
      rw [← hp, stock_join]
      simp [stock, hz', m]
    have hunit : m = (fun i => if Y i then 1 else 0) := by
      funext i
      have hh : m i ≤ stock p m (p i) := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (by simp)
      rw [hv] at hh
      simp only [hy]
      change m i = if m i = 1 then 1 else 0
      split_ifs at * <;> omega
    simpa [hunit, stock_uniform] using hv j
  refine ⟨⟨aux L hl, aux R hr⟩, fun i hi => ?_⟩
  have hc : y (halves h (.inl i)) ≤ weights S d x (halves h (.inl i)) := hm _
  rw [(hy i).mp hi] at hc
  by_contra e
  simp [weights, join, e] at hc

end OAI.LinearAlgebra.MatrixExponent.Coloring
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Classical Finset

abbrev Address (d : ℕ) := Fin d → Bool
abbrev Relay (V : Type) (d : ℕ) := V × Fin (d + 1) × Address d
abbrev Node (V : Type) (d : ℕ) := V ⊕ Relay V d

theorem node_count (V : Type) [Fintype V] (d : ℕ) :
    Fintype.card (Node V d) = (1 + (d + 1) * 2 ^ d) * Fintype.card V := by
  simp [Node, Relay, Address]
  ring

structure Trie (V : Type) (d : ℕ) where
  frozen : V → Prop
  near : V → Finset V
  symm : ∀ u v, u ∈ near v → v ∈ near u
  code : V → V → Address d
  inject : ∀ v, Set.InjOn (code v) (near v)

namespace Trie
variable {V : Type} {d : ℕ}

def make (frozen : V → Prop) (near : V → Finset V)
    (hs : ∀ u v, u ∈ near v → v ∈ near u) (hd : ∀ v, (near v).card ≤ 2 ^ d) : Trie V d where
  frozen := frozen
  near := near
  symm := hs
  code v u := if h : u ∈ near v then
    binaryCode ↥(near v) d (by simpa using hd v) ⟨u, h⟩ else fun _ => false
  inject v u hu w hw he := by
    change u ∈ near v at hu
    change w ∈ near v at hw
    simp only [dite_eq_left hu, dite_eq_left hw] at he
    exact congrArg Subtype.val ((binaryCode _ _ _).injective he)

variable (T : Trie V d)

def fixed : Node V d → Prop := Sum.elim T.frozen (fun _ => False)

def peer (v : V) (c : Address d) : V :=
  if h : ∃ w ∈ T.near v, T.code v w = c then h.choose else v

theorem peer_code {v w : V} (hw : w ∈ T.near v) : T.peer v (T.code v w) = w := by
  have h : ∃ u ∈ T.near v, T.code v u = T.code v w := ⟨w, hw, rfl⟩
  rw [peer, dite_eq_left h]
  exact T.inject v h.choose_spec.1 hw h.choose_spec.2

def mask (c : Address d) (j : ℕ) : Address d :=
  fun i => if i.val < j then c i else false

def address (v w : V) (j : Fin (d + 1)) :=
  if T.frozen v then T.code v w else mask (T.code v w) j

def branch (v w : V) (j : Fin (d + 1)) : Relay V d := (v, j, T.address v w j)

theorem address_last (v w : V) : T.address v w (Fin.last d) = T.code v w := by
  have h : mask (T.code v w) d = T.code v w := funext fun i => ite_eq_left i.isLt
  simp [address, h]

def up (v : V) (j : Fin (d + 1)) (c : Address d) : Node V d :=
  Fin.cases (.inl v) (fun i => .inr (v, i.castSucc, if T.frozen v then c else mask c i)) j

def down (v : V) (j : Fin (d + 1)) (c : Address d) (b : Bool) : Node V d :=
  Fin.lastCases (.inr (T.branch (T.peer v c) v (Fin.last d)))
    (fun i => .inr (v, i.succ, if T.frozen v then c else Function.update c i b)) j

private theorem up_branch (v w : V) (j : Fin d) :
    T.up v j.succ (T.address v w j.succ) = .inr (T.branch v w j.castSucc) := by
  simp only [up, Fin.cases_succ, branch, address]
  by_cases h : T.frozen v
  · simp [h]
  · simp only [ite_eq_right h]
    congr 3
    funext i
    simp only [mask, Fin.val_succ, Fin.val_castSucc]
    split_ifs <;> first | rfl | omega

private theorem down_branch (v w : V) (j : Fin d) :
    T.down v j.castSucc (T.address v w j.castSucc) (T.code v w j) = .inr (T.branch v w j.succ) := by
  simp only [down, Fin.lastCases_castSucc, branch, address]
  by_cases h : T.frozen v
  · simp [h]
  · simp only [ite_eq_right h]
    congr 3
    funext i
    by_cases he : i = j
    · subst i; simp [mask]
    · rw [Function.update_of_ne he]
      simp only [mask, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> first | rfl | omega

def possible : Node V d → Finset (Node V d)
  | .inl v => if T.frozen v then univ.image (fun c : Address d => .inr (v, 0, c))
    else {.inr (v, 0, fun _ => false)}
  | .inr (v, j, c) => {T.up v j c, T.down v j c false, T.down v j c true}

def adj (x : Node V d) := (T.possible x).filter (fun y => x ∈ T.possible y)

def core (x : Node V d) := (T.adj x).filter (fun y => ¬ T.fixed x ∧ ¬ T.fixed y)

theorem adj_symm {x y : Node V d} : y ∈ T.adj x → x ∈ T.adj y := by
  simp [adj, and_comm]

theorem core_symm {x y : Node V d} (h : y ∈ T.core x) : x ∈ T.core y := by
  obtain ⟨h, hx, hy⟩ := mem_filter.mp h
  exact mem_filter.mpr ⟨T.adj_symm h, hy, hx⟩

theorem separate {v w : Node V d} (h : w ∈ T.adj v) : ¬ (T.fixed v ∧ T.fixed w) := by
  rintro ⟨hv, hw⟩
  cases v with
  | inr _ => exact hv
  | inl v =>
    cases w with
    | inr _ => exact hw
    | inl w =>
      change T.frozen v at hv
      have := (mem_filter.mp h).1
      simp [possible, hv] at this

private theorem relay_degree (v : Relay V d) : (T.adj (.inr v)).card ≤ 3 := by
  obtain ⟨u, j, c⟩ := v
  refine (card_filter_le _ _).trans ?_
  unfold possible
  have hh := card_insert_le (T.down u j c false) {T.down u j c true}
  simp only [card_singleton] at hh
  exact (card_insert_le _ _).trans (by omega)

theorem degree (v : Node V d) : (T.adj v).card ≤ max 3 (2 ^ d) := by
  cases v with
  | inl v =>
    refine (card_filter_le _ _).trans ?_
    simp only [possible]
    split_ifs
    · apply le_trans card_image_le
      simp [Address]
    · simp
  | inr v => exact (T.relay_degree v).trans (le_max_left _ _)

theorem core_degree (v : Node V d) : (T.core v).card ≤ 3 := by
  cases v with
  | inl v =>
    by_cases h : T.frozen v
    · simp [core, fixed, h]
    · refine (card_filter_le _ _).trans ((card_filter_le _ _).trans ?_)
      simp [possible, h]
  | inr v => exact (card_filter_le _ _).trans (T.relay_degree v)

private theorem mem_up (v : V) (j : Fin (d + 1)) (c : Address d) :
    T.up v j c ∈ T.possible (.inr (v, j, c)) := mem_insert_self _ _

private theorem mem_down (v : V) (j : Fin (d + 1)) (c : Address d) (b : Bool) :
    T.down v j c b ∈ T.possible (.inr (v, j, c)) := by cases b <;> simp [possible]

theorem root (v w : V) : .inr (T.branch v w 0) ∈ T.adj (.inl v) := by
  apply mem_filter.mpr
  refine ⟨?_, T.mem_up v 0 (T.address v w 0)⟩
  by_cases h : T.frozen v
  · simp [possible, h, branch]
  · have he : mask (T.code v w) 0 = fun _ => false := by funext i; simp [mask]
    simp [possible, h, branch, address, he]

theorem edge (v w : V) (j : Fin d) :
    .inr (T.branch v w j.succ) ∈ T.adj (.inr (T.branch v w j.castSucc)) := by
  apply mem_filter.mpr
  constructor
  · rw [← T.down_branch]
    exact T.mem_down _ _ _ _
  · rw [← T.up_branch]
    exact T.mem_up _ _ _

private theorem end_mem {v w : V} (h : w ∈ T.near v) :
    .inr (T.branch w v (Fin.last d)) ∈ T.possible (.inr (T.branch v w (Fin.last d))) := by
  have he := T.mem_down v (Fin.last d) (T.address v w (Fin.last d)) false
  simpa only [down, Fin.lastCases_last, branch, address_last, T.peer_code h] using he

theorem join {v w : V} (h : w ∈ T.near v) :
    .inr (T.branch w v (Fin.last d)) ∈ T.adj (.inr (T.branch v w (Fin.last d))) :=
  mem_filter.mpr ⟨T.end_mem h, T.end_mem (T.symm w v h)⟩

end Trie
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end
end
