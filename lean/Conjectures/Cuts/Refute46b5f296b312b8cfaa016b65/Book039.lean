import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book035
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book037
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Finset
open scoped Classical

variable {K : Type} [Fintype K]

private theorem by_key {A : Type} [Fintype A] (p : K → A → Prop) [∀ k, DecidablePred (p k)]
    (keys : A → Finset K) (he : ∀ k i, p k i ↔ k ∈ keys i) (f : K → ℕ) (g : A → ℕ) :
    (∑ k, ∑ i : {a // p k a}, g i.val * f k) = ∑ i, g i * (∑ k ∈ keys i, f k) := by
  have row k : (∑ i : {a // p k a}, g i.val * f k) =
      ∑ i, if k ∈ keys i then g i * f k else 0 := by
    rw [← sum_subtype (univ.filter (p k)) (fun _ => mem_filter_univ _) (fun i => g i * f k),
      sum_filter]
    simp only [he]
  simp_rw [row]
  rw [sum_comm]
  simp [mul_sum]

variable {F T X E V : Type} [Field F] [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) T E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y)

private def traffic (f : K → ℕ) (v : S.Vertex) :=
  ∑ e : S.Edge, Packing.arityCost v (S.source e, S.target e) * f e.1

omit [Field F] in
private theorem expanded (f : K → ℕ) (v : S.Vertex) :
    S.traffic f v =
      (∑ a, Packing.arityCost v (.inr (.inl a), .inr (.inr a)) * (∑ k ∈ S.seen a, f k)) +
      (∑ e, Packing.arityCost v (.inr (.inl (S.src e)), .inr (.inl (S.dst e))) *
        (∑ k ∈ S.seen (S.src e) ∩ S.seen (S.dst e), f k)) +
      (∑ i : Place C, Packing.arityCost v (.inr (.inl i.1), .inl i) * (∑ k ∈ S.reads i, f k)) := by
  rw [traffic, Fintype.sum_sigma]
  simp only [Fintype.sum_sum_type, source, start, target, sum_add_distrib,
    ← add_assoc]
  refine congrArg₂ (·+·) (congrArg₂ (·+·) ?_ ?_) ?_
  · exact by_key (fun k a => k ∈ S.seen a) S.seen (fun _ _ => Iff.rfl) f
      (fun a => Packing.arityCost v (.inr (.inl a), .inr (.inr a)))
  · exact by_key (fun k e => k ∈ S.seen (S.src e) ∧ k ∈ S.seen (S.dst e))
      (fun e => S.seen (S.src e) ∩ S.seen (S.dst e)) (fun _ _ => mem_inter.symm) f
      (fun e => Packing.arityCost v (.inr (.inl (S.src e)), .inr (.inl (S.dst e))))
  · exact by_key (fun k i => k ∈ S.reads i) S.reads (fun _ _ => Iff.rfl) f
      (fun i => Packing.arityCost v (.inr (.inl i.1), .inl i))

omit [Field F] in
private theorem traffic_item (f : K → ℕ) (i : Place C) :
    S.traffic f (.inl i) = ∑ k ∈ S.reads i, f k := by
  rw [expanded]
  simp [Packing.arityCost, ite_mul]

omit [Field F] in
private theorem traffic_storage (f : K → ℕ) (v : V) :
    S.traffic f (.inr (.inr v)) = ∑ k ∈ S.seen v, f k := by
  rw [expanded]
  simp [Packing.arityCost, ite_mul]

omit [Field F] in
private theorem traffic_hub (f : K → ℕ) (v : V) :
    S.traffic f (.inr (.inl v)) ≤
      (1 + Packing.degree (fun e => (S.src e, S.dst e)) v) * (∑ k ∈ S.seen v, f k) +
        ∑ i : Place C, if i.1 = v then ∑ k ∈ S.reads i, f k else 0 := by
  rw [expanded, Packing.degree_sum, add_mul, one_mul, sum_mul]
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · simp [Packing.arityCost, ite_mul]
  · apply sum_le_sum
    intro e _
    simp only [Packing.arityCost, Sum.inr.injEq, Sum.inl.injEq]
    by_cases hi : S.src e = v
    · rw [hi]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset inter_subset_left)
    by_cases hj : S.dst e = v
    · rw [hj]; exact Nat.mul_le_mul_left _ (sum_le_sum_of_subset inter_subset_right)
    simp [hi, hj]
  · simp [Packing.arityCost, ite_mul]

private theorem arity_eq (v : S.Vertex) :
    S.backdrop.base.arity v =
      Fintype.card {i // Sum.inl (S.left i) = v} + Fintype.card {i // Sum.inl (S.right i) = v} +
        S.traffic Y.width v := by
  simp only [Bundled.arity, traffic, Packing.arityCost, add_mul, sum_add_distrib, ite_mul,
    one_mul, zero_mul, add_assoc]
  congr! 4

private theorem degree_eq (v : S.Vertex) :
    S.backdrop.base.degree v = S.traffic (fun _ => 1) v := by
  simp only [Bundled.degree, traffic, Packing.arityCost, mul_one, sum_add_distrib]

theorem arity_item (i : Place C) :
    S.backdrop.base.arity (.inl i) = Fintype.card {j // S.left j = i} +
      Fintype.card {j // S.right j = i} + ∑ k ∈ S.reads i, Y.width k := by
  rw [arity_eq, traffic_item]
  simp [Fintype.card_subtype]

theorem arity_storage (v : V) : S.backdrop.base.arity (.inr (.inr v)) = ∑ k ∈ S.seen v, Y.width k := by
  rw [arity_eq, traffic_storage]
  simp

theorem arity_hub (v : V) : S.backdrop.base.arity (.inr (.inl v)) ≤
    (1 + Packing.degree (fun e => (S.src e, S.dst e)) v) * (∑ k ∈ S.seen v, Y.width k) +
      ∑ i : Place C, if i.1 = v then ∑ k ∈ S.reads i, Y.width k else 0 := by
  rw [arity_eq]
  simpa [Fintype.card_subtype] using S.traffic_hub Y.width v

theorem degree_item (i : Place C) : S.backdrop.base.degree (.inl i) = (S.reads i).card := by
  rw [degree_eq, traffic_item]
  simp

theorem degree_storage (v : V) : S.backdrop.base.degree (.inr (.inr v)) = (S.seen v).card := by
  rw [degree_eq, traffic_storage]
  simp

theorem degree_hub (v : V) : S.backdrop.base.degree (.inr (.inl v)) ≤
    (1 + Packing.degree (fun e => (S.src e, S.dst e)) v) * (S.seen v).card +
      ∑ i : Place C, if i.1 = v then (S.reads i).card else 0 := by
  rw [degree_eq]
  simpa using S.traffic_hub (fun _ => 1) v

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) {h D T R g k : ℕ} {W : ℝ} {P : Input F a b h D T R g W}

def seamDegree (v : V) := Packing.degree (fun e => (S.src e, S.dst e)) v

def ordinaryLoad (v : V) :=
  (1 + S.seamDegree v) * (∑ k ∈ S.seen v, Y.width k) +
    ∑ i : Place C, if i.1 = v then ∑ k ∈ S.reads i, Y.width k else 0

def exteriorLoad (i : Place C) := Fintype.card {j // S.left j = i} + Fintype.card {j // S.right j = i}

def stationLoad (i : Place C) := S.exteriorLoad i + legWidth C i

variable {S} (G : S.Geo P k)

structure Geo.Budgets (d ℓ : ℕ) (e : E → ℕ) : Prop where
  occupied : (Fintype.card V : ℝ) * T ≤ W
  keys : ∀ v, (S.seen v).card ≤ D ^ k
  seams : ∀ v, S.seamDegree v ≤ D ^ k
  ordinary : ∀ v, (S.ordinaryLoad v : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 3)
  collectors : (Fintype.card {i // G.frozen i} : ℝ) * D * T ≤ k * W
  max : ∀ i, G.frozen i → S.stationLoad i ≤ k * (D : ℝ) * T
  square : (∑ i : {i // G.frozen i}, (S.stationLoad i.val) ^ 2) ≤ k * W * T
  residue : ∀ i, ¬ G.frozen i → legWidth C i ≤ T / (D : ℝ) ^ (ℓ + 3)
  chambers : ∀ v, S.backdrop.chamberLoad e v ≤ (T / (D : ℝ) ^ (ℓ + 2)) * Real.sqrt M
  total : (∑ i, legWidth C i) + (∑ j, seamWidth C e j) ≤ k * W * (1 + (d : ℝ))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
open Finset Classical Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K} {e : E → ℕ}

omit [Field F] [Fintype E] in
theorem sum_place {R : Type*} [AddCommMonoid R] (f : Place C → R) (v : V) :
    (∑ i, if i.1 = v then f i else 0) = ∑ j, f ⟨v, j⟩ := by
  rw [Fintype.sum_sigma, Fintype.sum_eq_single v (fun x hx => by simp [hx])]
  simp

namespace Backdrop
variable (B : Backdrop C a b) (p : Profile C e) (L : ℕ)

theorem base_degree (v : B.base.V) :
    (B.emitted p L).degree (.inl v) =
      B.base.degree v + ∑ i, if B.owner i = v then 2 * M else 0 := by
  simp only [Bundled.degree, emitted, Attach.net, Fintype.sum_sum_type,
    Fintype.sum_prod_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    Sum.inl.injEq, reduceCtorEq, ite_false, sum_const_zero, add_zero, zero_add,
    arm, Grid.point]
  rw [← sum_add_distrib]
  simp [-sum_boole, two_mul, add_assoc]
  rw [add_comm]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : B.owner i = v <;> simp [h]

theorem degree_a (v : V) (j : Fin M) :
    (B.emitted p L).degree (.inr (.inl (v, j))) =
      Packing.degree (fun e => (B.src e, B.dst e)) v + (C v).stations.length := by
  rw [degree_sum]
  simp [-sum_boole, Bundled.degree, emitted, Attach.net, chambers, seamEnd, socket, Grid.map,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and, arityCost, sum_add_distrib,
    sum_place, add_assoc]

theorem degree_b (v : V) (j : Fin M) :
    (B.emitted p L).degree (.inr (.inr (v, j))) = (C v).stations.length := by
  simp [-sum_boole, Bundled.degree, emitted, Attach.net, chambers, seamEnd, socket, Grid.map,
    Fintype.sum_sum_type, Fintype.sum_prod_type, ite_and, sum_place]

end Backdrop
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Rounds
open SphereScale (q size budget probes)

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k : ℕ} {W : ℝ} {P : Input F a b h D T R g W}

def allocation (g ℓ : ℕ) := 64 * (budget g + 1) ^ 2 + 8 * (ℓ + 32) + 10

def energyAt (C : V → Surface.Cell F (M * r) (M * t) U E X) (L : ℕ) (i : Place C) :=
  L * (item C i).a + (item C i).b

structure Geo.Raw (G : S.Geo P k) (ℓ L B m : ℕ) (e : E → ℕ)
    (thin : Place C → Prop) (selector : K → Prop) : Prop where
  occupied : (Fintype.card V : ℝ) * D * T ≤ W
  seams : ∀ v, S.seamDegree v ≤ budget g
  seamEnergy : ∀ i, e i ≤ budget g * D ^ 2 * SphereScale.energy ℓ D (m * B)
  energy : ∀ i, energyAt C L i ≤ budget g * D ^ 2 * L * SphereScale.energy ℓ D (m * B)
  collected : (∑ i : {i // G.frozen i}, (energyAt C L i.val : ℝ)) ≤
    budget g * (L : ℝ) * size ℓ D * W
  collectors : (Fintype.card {i // G.frozen i} : ℝ) * D * T ≤ budget g * W
  exterior : ∀ i, G.frozen i → S.exteriorLoad i ≤ budget g * D * T
  square : (∑ i : {i // G.frozen i}, (S.exteriorLoad i.val : ℝ) ^ 2) ≤ budget g * W * T
  light : ∀ v, Fintype.card {i : Fin (C v).stations.length // thin ⟨v, i⟩} ≤ probes ℓ D
  heavy : ∀ v, Fintype.card {i : Fin (C v).stations.length // ¬thin ⟨v, i⟩} ≤ D ^ 5
  auxiliary : ∀ i, thin i → (item C i).a ≤ m * B ∧ (item C i).b ≤ m * (Routing.Private.energyConstant * B ^ 2)
  residue : ∀ i, ¬thin i → ¬G.frozen i → (item C i).a = 0
  keys : ∀ v, (S.seen v).card ≤ D ^ 14
  keyWidth : ∀ j, (Y.width j : ℝ) ≤ T / (q ℓ D : ℝ)
  selectorWidth : ∀ j, selector j → (Y.width j : ℝ) ≤ m * B / (q ℓ D : ℝ)
  reads : ∀ i, thin i → ∀ j ∈ S.reads i, selector j

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale.Scales
open Real Sphere.Layout

variable {g ℓ D T L B m M r t : ℕ} (s : Scales g ℓ D T L B m)
include s

private theorem root_bound {x : ℕ} (h : x ≤ budget g * D ^ 2 * (m * B * size ℓ D) ^ 2) :
    sqrt (x : ℝ) ≤ budget g * (D : ℝ) * T := by
  refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hx : x ≤ (budget g * D * T) ^ 2 := calc
    _ ≤ budget g * D ^ 2 * (m * B * size ℓ D) ^ 2 := h
    _ ≤ (budget g) ^ 2 * D ^ 2 * T ^ 2 := by gcongr; exact Nat.le_self_pow (by decide) _; exact s.lower
    _ = _ := by ring
  exact_mod_cast hx

theorem public_root (a : ℕ) (h : a ≤ budget g * D ^ 2 * energy ℓ D (m * B)) :
    sqrt ((m : ℝ) * B * a) ≤ budget g * (D : ℝ) * T := by
  rw [← Nat.cast_mul, ← Nat.cast_mul]
  apply s.root_bound
  exact (Nat.mul_le_mul_left (m * B) h).trans_eq (by unfold energy; ring)

theorem private_root (a : ℕ) (h : a ≤ budget g * D ^ 2 * L * energy ℓ D (m * B)) :
    sqrt ((m : ℝ) * a) * (q ℓ D : ℝ) ^ 2 ≤ budget g * (D : ℝ) * T := by
  have hh : (m * a) * (q ℓ D) ^ 4 ≤ budget g * D ^ 2 * (m * B * size ℓ D) ^ 2 := calc
    _ ≤ m * (budget g * D ^ 2 * L * energy ℓ D (m * B)) * (q ℓ D) ^ 4 := by gcongr
    _ = _ := by unfold energy; rw [s.block]; ring
  have hk := s.root_bound hh
  push_cast at hk
  rw [show (q ℓ D : ℝ) ^ 4 = ((q ℓ D : ℝ) ^ 2) ^ 2 by ring,
    sqrt_mul (by positivity), sqrt_sq (by positivity)] at hk
  exact hk

omit s in
theorem auxiliary_root (a : ℕ) (h : a ≤ m * (Routing.Private.energyConstant * B ^ 2)) :
    sqrt ((m : ℝ) * a) ≤ budget g * ((m : ℝ) * B) := by
  have hg : Routing.Private.energyConstant ≤ (budget g) ^ 2 :=
    (show Routing.Private.energyConstant ≤ budget g by have := overhead (g := g); omega).trans
      (Nat.le_self_pow (by decide) _)
  have hh : m * a ≤ (budget g * (m * B)) ^ 2 := calc
    _ ≤ m * (m * (Routing.Private.energyConstant * B ^ 2)) := Nat.mul_le_mul_left _ h
    _ ≤ m * (m * ((budget g) ^ 2 * B ^ 2)) := by gcongr
    _ = _ := by ring
  exact sqrt_le_iff.mpr ⟨by positivity, by exact_mod_cast hh⟩

theorem small_species : (m : ℝ) * B ≤ T / (q ℓ D : ℝ) := by
  rw [le_div_iff₀ (by exact_mod_cast s.qpos)]
  exact_mod_cast (Nat.mul_le_mul_left (m * B) (Nat.le_self_pow (by decide : 8 ≠ 0) _)).trans s.lower

theorem small_chunks : (chunks ℓ D : ℝ) ≤ T / (q ℓ D : ℝ) :=
  (show (chunks ℓ D : ℝ) ≤ m * B by exact_mod_cast s.smallM).trans s.small_species

theorem hidden_width (j : ℕ) (hj : j ≤ budget g * D ^ 2 * L * energy ℓ D (m * B)) :
    (Sphere.Chunk.width m j : ℝ) ≤ T / (q ℓ D : ℝ) := by
  have hq : (0 : ℝ) < q ℓ D := by exact_mod_cast s.qpos
  have he : 8 * (budget g : ℝ) * D ≤ q ℓ D := by
    have hz : 8 * budget g * D ≤ q ℓ D := calc
      _ ≤ D * D * D := by gcongr <;> have := s.bound <;> have := s.large <;> omega
      _ = D ^ 3 := by ring
      _ ≤ _ := Nat.pow_le_pow_right s.Dpos (by omega)
    exact_mod_cast hz
  have hT : 2 * (q ℓ D : ℝ) ≤ T := by
    have hz : 2 * q ℓ D ≤ T := calc
      _ ≤ q ℓ D * q ℓ D := Nat.mul_le_mul_right _ (by have := s.bound; have := s.Dle; omega)
      _ = chunks ℓ D := (pow_two _).symm
      _ ≤ T := s.smallM.trans ((Nat.le_mul_of_pos_right _ s.apos).trans s.lower)
    exact_mod_cast hz
  have hs : 8 * sqrt ((m : ℝ) * j) * q ℓ D ≤ T := by
    apply (mul_le_mul_iff_left₀ hq).mp
    linarith only [s.private_root j hj, mul_le_mul_of_nonneg_right he (Nat.cast_nonneg T)]
  refine (Sphere.Chunk.width_le m j).trans ((le_div_iff₀ hq).mpr ?_)
  linarith only [hs, hT]

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale.Scales
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d ℓ : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} (hb : G.Budgets d ℓ e) (p : Profile C e) (L : ℕ)

include hb

private theorem hub_degree (v : V) (hD : 4 ≤ D) :
    S.backdrop.base.degree (.inr (.inl v)) ≤ 3 * (D ^ k) ^ 2 := by
  have hr (i : Place C) := (card_le_card (S.within i)).trans (hb.keys i.1)
  have h := S.degree_hub v
  rw [sum_place] at h
  have hsum : (∑ j, (S.reads ⟨v, j⟩).card) ≤ D ^ k * D ^ k := calc
    _ ≤ (C v).stations.length * D ^ k := by
      simpa using sum_le_card_nsmul univ (fun j => (S.reads ⟨v, j⟩).card) (D ^ k) (fun i _ => hr _)
    _ ≤ _ := Nat.mul_le_mul_right _ (G.count v)
  calc
    _ ≤ (1 + D ^ k) * D ^ k + D ^ k * D ^ k := h.trans
      (Nat.add_le_add (Nat.mul_le_mul (Nat.add_le_add_left (hb.seams v) 1) (hb.keys v)) hsum)
    _ ≤ _ := by
      have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
      nlinarith

theorem contacts_bound (hD : 4 ≤ D) (v : S.Position) :
    (S.backdrop.emitted p L).degree v ≤ 8 * (D ^ k) ^ 2 := by
  have h : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  rcases v with v | ⟨v, j⟩ | ⟨v, j⟩
  · rw [Backdrop.base_degree]
    rcases v with i | v | v
    · rw [degree_item]
      simp
      have hr := (card_le_card (S.within i)).trans (hb.keys i.1)
      nlinarith only [hr, h, G.chunks]
    · simp
      exact (hub_degree hb v hD).trans (Nat.mul_le_mul_right _ (by decide : 3 ≤ 8))
    · rw [degree_storage]
      simp
      nlinarith only [hb.keys v, h]
  · rw [Backdrop.degree_a]
    change S.seamDegree v + (C v).stations.length ≤ _
    nlinarith only [hb.seams v, G.count v, h]
  · rw [Backdrop.degree_b]
    nlinarith only [G.count v, h]

theorem size_bound (hD : 4 ≤ D) :
    ((Fintype.card (S.backdrop.emitted p L).V : ℝ) + Fintype.card (S.backdrop.emitted p L).E) * T ≤
      (D : ℝ) ^ radius k * W := by
  let Z := S.backdrop.emitted p L
  have hp : 1 ≤ D ^ k := Nat.one_le_pow _ _ (by omega)
  have hc : Fintype.card (Place C) ≤ Fintype.card V * D ^ k := by
    rw [Fintype.card_sigma]
    simpa using sum_le_card_nsmul univ (fun v => (C v).stations.length) (D ^ k)
      (fun v _ => G.count v)
  have hv : Fintype.card Z.V ≤ Fintype.card V * (5 * D ^ k) := by
    change Fintype.card S.Position ≤ _
    simp only [Position, Vertex, Grid, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    nlinarith only [hc, Nat.mul_le_mul_left (Fintype.card V) hp, Nat.mul_le_mul_left (Fintype.card V) G.chunks]
  have he : Fintype.card Z.E ≤ Fintype.card Z.V * (8 * (D ^ k) ^ 2) := by
    have hsum := sum_le_card_nsmul univ Z.degree (8 * (D ^ k) ^ 2) (fun v _ => contacts_bound hb p L hD v)
    rw [Bundled.degree_total, card_univ, smul_eq_mul] at hsum
    omega
  have h : Fintype.card Z.V + Fintype.card Z.E ≤ Fintype.card V * D ^ radius k := calc
    _ ≤ Fintype.card Z.V * (1 + 8 * (D ^ k) ^ 2) := by rw [mul_add, mul_one]; omega
    _ ≤ Fintype.card V * (5 * D ^ k) * (1 + 8 * (D ^ k) ^ 2) := Nat.mul_le_mul_right _ hv
    _ ≤ Fintype.card V * (64 * (D ^ k) ^ 3) := by
      rw [mul_assoc]
      apply Nat.mul_le_mul_left
      nlinarith [Nat.le_self_pow (by decide : 3 ≠ 0) (D ^ k)]
    _ ≤ _ := Nat.mul_le_mul_left _ (polynomial hD k)
  calc
    _ ≤ ((Fintype.card V : ℝ) * (D : ℝ) ^ radius k) * T := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast h
    _ = (D : ℝ) ^ radius k * (Fintype.card V * T) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hb.occupied (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Rounds
open SphereScale (Scales q size budget probes)

private theorem part_bound {I : Type} [Fintype I] (p : I → Prop) (a b : ℝ) (f : I → ℝ)
    (ha : ∀ i, p i → f i ≤ a) (hb : ∀ i, ¬ p i → f i ≤ b) :
    ∑ i, f i ≤ Fintype.card {i // p i} * a + Fintype.card {i // ¬p i} * b := by
  calc
    _ ≤ ∑ i, if p i then a else b := sum_le_sum (fun i _ => by
      split_ifs with h
      · exact ha i h
      · exact hb i h)
    _ = _ := by simp [sum_ite, Fintype.card_subtype]

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}

namespace Geo.Raw

variable (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)

include hr in
theorem station_sum (v : V) (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (f : Place C → ℝ)
    (hf : ∀ i, thin i → f i ≤ a) (hg : ∀ i, ¬ thin i → f i ≤ b) :
    ∑ j, f ⟨v, j⟩ ≤ (probes ℓ D : ℝ) * a + (D : ℝ) ^ 5 * b := by
  refine (part_bound (fun j => thin ⟨v, j⟩) a b (fun j => f ⟨v, j⟩)
    (fun j => hf ⟨v, j⟩) (fun j => hg ⟨v, j⟩)).trans ?_
  gcongr
  · exact_mod_cast hr.light v
  · exact_mod_cast hr.heavy v

theorem room (hD : 1 ≤ D) {z : ℕ} (hz : z ≤ 29) :
    (D : ℝ) ^ z * (T / (q ℓ D : ℝ)) ≤ T / (D : ℝ) ^ (ℓ + 3) := by
  have h : 1 ≤ (D : ℝ) := by exact_mod_cast hD
  unfold q
  rw [Nat.cast_pow, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity),
    mul_comm ((D : ℝ) ^ z), mul_assoc, ← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h (by omega)) (by positivity)

include hr s in
theorem ordinary_small (v : V) : (S.ordinaryLoad v : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 3) := by
  have hD : 1600 ≤ (D : ℝ) := by exact_mod_cast (show 1600 ≤ D by have := s.bound; omega)
  have hD' : 1 ≤ (D : ℝ) := by linarith
  let x := T / (q ℓ D : ℝ)
  let y := (m : ℝ) * B / (q ℓ D : ℝ)
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := by unfold y; positivity
  have hxy : size ℓ D * y ≤ x := by
    unfold x y
    rw [← mul_div_assoc, mul_comm (size ℓ D : ℝ)]
    gcongr
    exact_mod_cast s.lower
  have per (u : V) (l : Finset K) (hl : l ⊆ S.seen u) (z : ℝ) (hz : 0 ≤ z)
      (hw : ∀ i ∈ l, (Y.width i : ℝ) ≤ z) : ∑ i ∈ l, (Y.width i : ℝ) ≤ (D : ℝ) ^ 14 * z := by
    calc
      _ ≤ l.card * z := by simpa using sum_le_card_nsmul l _ z hw
      _ ≤ _ := by gcongr; exact_mod_cast (card_le_card hl).trans (hr.keys u)
  have hv := per v (S.seen v) Subset.rfl x hx (fun k _ => hr.keyWidth k)
  let f (i : Place C) := ∑ j ∈ S.reads i, (Y.width j : ℝ)
  have hh := hr.station_sum v ((D : ℝ) ^ 14 * y) ((D : ℝ) ^ 14 * x) (by positivity) (by positivity) f
    (fun i hi => per i.1 _ (S.within i) y hy (fun j hj => hr.selectorWidth j (hr.reads i hi j hj)))
    (fun i _ => per i.1 _ (S.within i) x hx (fun j _ => hr.keyWidth j))
  have hd : (1 : ℝ) + S.seamDegree v ≤ (D : ℝ) ^ 2 := by
    have : (S.seamDegree v : ℝ) ≤ D := by exact_mod_cast (hr.seams v).trans (by have := s.large; omega)
    nlinarith
  have hl : (probes ℓ D : ℝ) * ((D : ℝ) ^ 14 * y) ≤ (D : ℝ) ^ 16 * x := by
    calc
      _ = 1600 * (D : ℝ) ^ 15 * (size ℓ D * y) := by unfold probes; push_cast; ring
      _ ≤ D * (D : ℝ) ^ 15 * x := by gcongr
      _ = _ := by ring
  have hsum : (S.ordinaryLoad v : ℝ) ≤ 2 * (D : ℝ) ^ 16 * x + (D : ℝ) ^ 19 * x := by
    unfold ordinaryLoad
    rw [sum_place]
    push_cast
    have := mul_le_mul hd hv (by positivity) (by positivity)
    unfold f at hh
    linarith only [this, hh, hl]
  refine hsum.trans (le_trans ?_ (room s.Dpos (show 20 ≤ 29 by decide)))
  change _ ≤ (D : ℝ) ^ 20 * x
  have h₁ := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD' (by decide : 16 ≤ 19)) hx
  have h₂ := mul_le_mul_of_nonneg_right (show (3 : ℝ) ≤ D by linarith) (show 0 ≤ (D : ℝ) ^ 19 * x by positivity)
  linarith only [h₁, h₂]

end Geo.Raw
end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds Real
open SphereScale (Scales q size budget chunks)

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)

include hr s

private theorem first_bound (i : Place C) :
    (item C i).a ≤ budget g * D ^ 2 * SphereScale.energy ℓ D (m * B) := by
  apply Nat.le_of_mul_le_mul_left _ s.pos
  calc
    _ ≤ energyAt C L i := Nat.le_add_right _ _
    _ ≤ _ := (hr.energy i).trans_eq (by ring)

omit s in
private theorem second_bound (i : Place C) :
    (item C i).b ≤ budget g * D ^ 2 * L * SphereScale.energy ℓ D (m * B) :=
  (Nat.le_add_left _ _).trans (hr.energy i)

omit hr in
private theorem rounds_le : (SphereScale.chunks ℓ D : ℝ) ≤ budget g * (D : ℝ) * T := by
  have hk : 1 ≤ budget g * D := Nat.mul_pos (by have := SphereScale.budget_large g; omega) s.Dpos
  have h := (s.smallM.trans ((Nat.le_mul_of_pos_right _ s.apos).trans s.lower)).trans
    (Nat.le_mul_of_pos_left T hk)
  exact_mod_cast h

include ha hM in
theorem seam_le (i : E) : seamWidth C e i ≤ 5 * (budget g : ℝ) * D * T := by
  unfold seamWidth proxy
  have he : (M : ℝ) * r = m * B := by exact_mod_cast ha
  rw [he, hM]
  linarith only [s.public_root _ (hr.seamEnergy i), rounds_le s]

include ha hb hM

omit hr s hM [Fintype E] [Fintype V] in
theorem leg_eq (i : Place C) :
    legWidth C i = 4 * sqrt ((m : ℝ) * B * (item C i).a) +
      4 * sqrt ((m : ℝ) * (item C i).b) + 2 * M := by
  have he : (M : ℝ) * r = m * B := by exact_mod_cast ha
  have hf : (M : ℝ) * t = m := by exact_mod_cast hb
  unfold legWidth proxy
  rw [he, hf]
  ring

theorem leg_le (i : Place C) : legWidth C i ≤ 10 * (budget g : ℝ) * D * T := by
  have h₁ := s.public_root _ (first_bound hr s i)
  have h₂ := s.private_root _ (second_bound hr i)
  have hq : 1 ≤ (q ℓ D : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast s.qpos)
  have hh := (le_mul_of_one_le_right (sqrt_nonneg _) hq).trans h₂
  rw [leg_eq ha hb, show (M : ℝ) = SphereScale.chunks ℓ D by rw [hM]]
  linarith only [h₁, hh, rounds_le s]

theorem thin_le (i : Place C) (hi : thin i) : legWidth C i ≤ 10 * (budget g : ℝ) * ((m : ℝ) * B) := by
  obtain ⟨h₁, h₂⟩ := hr.auxiliary i hi
  have hm : (M : ℝ) ≤ m * B := by rw [hM]; exact_mod_cast s.smallM
  have h₃ : sqrt ((m : ℝ) * B * (item C i).a) ≤ m * B := by
    refine sqrt_le_iff.mpr ⟨by positivity, ?_⟩
    rw [pow_two]
    gcongr
    exact_mod_cast h₁
  have h₄ : (m : ℝ) * B ≤ budget g * ((m : ℝ) * B) :=
    le_mul_of_one_le_left (by positivity) (by exact_mod_cast (show 1 ≤ budget g by
      have := SphereScale.budget_large g; omega))
  rw [leg_eq ha hb]
  linarith only [h₃, h₄, hm, SphereScale.Scales.auxiliary_root (g := g) _ h₂]

theorem residue_le (i : Place C) (hi : ¬G.frozen i) :
    legWidth C i ≤ (D : ℝ) ^ 3 * (T / (q ℓ D : ℝ)) := by
  have hD : 16 ≤ (D : ℝ) := by exact_mod_cast (show 16 ≤ D by have := s.bound; omega)
  have hg : (budget g : ℝ) ≤ D := by exact_mod_cast (show budget g ≤ D by have := s.large; omega)
  have hq : 1 ≤ (q ℓ D : ℝ) := by exact_mod_cast s.qpos
  have hv : 10 * (budget g : ℝ) ≤ (D : ℝ) ^ 3 := by nlinarith [sq_nonneg ((D : ℝ) - 4)]
  by_cases hthin : thin i
  · exact (hr.thin_le s ha hb hM i hthin).trans (mul_le_mul hv s.small_species (by positivity) (by positivity))
  · have hk := s.private_root _ (second_bound hr i)
    have hh : sqrt ((m : ℝ) * (item C i).b) * (q ℓ D : ℝ) ≤ (budget g : ℝ) * D * T :=
      (mul_le_mul_of_nonneg_left (by nlinarith : (q ℓ D : ℝ) ≤ (q ℓ D : ℝ) ^ 2) (sqrt_nonneg _)).trans hk
    have hm : (M : ℝ) * (q ℓ D : ℝ) ≤ T := (le_div_iff₀ (by positivity)).mp (hM ▸ s.small_chunks)
    have hd : 4 * (budget g : ℝ) * D + 2 ≤ (D : ℝ) ^ 3 := by
      nlinarith [mul_le_mul_of_nonneg_right hg (Nat.cast_nonneg D),
        mul_le_mul_of_nonneg_right hD (sq_nonneg (D : ℝ))]
    rw [leg_eq ha hb, hr.residue i hthin hi, Nat.cast_zero, mul_zero, sqrt_zero, mul_zero,
      zero_add, ← mul_div_assoc, le_div_iff₀ (by positivity)]
    linarith only [hh, hm, mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg T)]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds Real
open SphereScale (Scales size budget)

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)

private theorem three_sq (x y z : ℝ) :
    (4 * x + 4 * y + 2 * z) ^ 2 ≤ 48 * (x ^ 2 + y ^ 2) + 12 * z ^ 2 := by
  nlinarith only [sq_nonneg (2 * x - 2 * y), sq_nonneg (2 * x - z), sq_nonneg (2 * y - z)]

include s ha hb
omit [Fintype E] [Fintype V] in
private theorem leg_square (i : Place C) :
    legWidth C i ^ 2 ≤ 48 * ((m : ℝ) * B / L) * energyAt C L i + 12 * (M : ℝ) ^ 2 := by
  have hL : (0 : ℝ) < L := by exact_mod_cast s.pos
  have hB : (L : ℝ) ≤ B := by
    exact_mod_cast (s.block ▸ Nat.le_mul_of_pos_right L (pow_pos s.qpos 4))
  have h : (m : ℝ) * B * (item C i).a + m * (item C i).b ≤ (m : ℝ) * B / L * energyAt C L i := by
    unfold energyAt
    push_cast
    rw [div_mul_eq_mul_div, le_div_iff₀ hL]
    linarith only [mul_le_mul_of_nonneg_left hB (show 0 ≤ (m : ℝ) * (item C i).b by positivity)]
  rw [leg_eq ha hb]
  refine (three_sq _ _ _).trans ?_
  rw [sq_sqrt (by positivity), sq_sqrt (by positivity)]
  linarith only [h]

include hr hM

theorem frozen_square :
    (∑ i : {i // G.frozen i}, (S.stationLoad i.val) ^ 2) ≤ 122 * (budget g : ℝ) * W * T := by
  have hW : 0 ≤ W := le_trans (by positivity) hr.occupied
  have hL : (0 : ℝ) < L := by exact_mod_cast s.pos
  have hm : M ≤ T := hM ▸ s.smallM.trans ((Nat.le_mul_of_pos_right _ s.apos).trans s.lower)
  let N := Fintype.card {i // G.frozen i}
  have hm' : (N : ℝ) * M ^ 2 ≤ (budget g : ℝ) * W * T := calc
    _ ≤ (N : ℝ) * T ^ 2 := by gcongr
    _ ≤ N * (D : ℝ) * T * T := by
      rw [pow_two, ← mul_assoc]
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast s.Dpos)
    _ ≤ _ := mul_le_mul_of_nonneg_right hr.collectors (by positivity)
  let c := (m : ℝ) * B / L
  have hc : c * (∑ i : {i // G.frozen i}, (energyAt C L i.val : ℝ)) ≤
      (budget g : ℝ) * W * T := calc
    _ ≤ c * ((budget g : ℝ) * L * size ℓ D * W) :=
      mul_le_mul_of_nonneg_left hr.collected (by unfold c; positivity)
    _ = (budget g : ℝ) * W * ((m : ℝ) * B * size ℓ D) := by unfold c; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast s.lower) (by positivity)
  have hp (i : {i // G.frozen i}) : S.stationLoad i.val ^ 2 ≤
      2 * (S.exteriorLoad i.val : ℝ) ^ 2 + 96 * c * energyAt C L i.val + 24 * (M : ℝ) ^ 2 := by
    unfold stationLoad c
    nlinarith only [leg_square s ha hb i.val, sq_nonneg ((S.exteriorLoad i.val : ℝ) - legWidth C i.val)]
  have := sum_le_sum (fun i (_ : i ∈ univ) => hp i)
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul] at this
  unfold N at hm'
  linarith only [this, hc, hm', hr.square]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  (S : Sharing C a b Y) {e : E → ℕ} (p : Profile C e) (L : ℕ)

omit [Field F] [Fintype K] in
theorem seen_load (v : V) : ∑ i ∈ S.seen v, Y.width i ≤ S.ordinaryLoad v := by
  unfold ordinaryLoad
  exact (Nat.le_mul_of_pos_left _ (by omega)).trans (Nat.le_add_right _ _)

theorem item_load (i : Place C) :
    ((S.backdrop.emitted p L).arity (.inl (.inl i)) : ℝ) ≤ S.stationLoad i + S.ordinaryLoad i.1 := by
  have hs := S.backdrop.station_le p L (.inl i)
  have hu := (sum_le_sum_of_subset (f := Y.width) (S.within i)).trans (S.seen_load i.1)
  have hp : push S.backdrop.owner (legWidth C) (.inl i) = legWidth C i := by
    simp [push]
  rw [hp, arity_item] at hs
  unfold stationLoad exteriorLoad
  have hv : ((∑ k ∈ S.reads i, Y.width k : ℕ) : ℝ) ≤ S.ordinaryLoad i.1 := Nat.cast_le.mpr hu
  push_cast at hs hv ⊢
  linarith only [hs, hv]

theorem hubs_load (v : V ⊕ V) :
    ((S.backdrop.emitted p L).arity (.inl (.inr v)) : ℝ) ≤ S.ordinaryLoad (Sum.elim id id v) := by
  have hs := S.backdrop.station_le p L (.inr v)
  have hp : push S.backdrop.owner (legWidth C) (.inr v) = 0 := by simp [push]
  rw [hp, add_zero] at hs
  refine hs.trans (Nat.cast_le.mpr ?_)
  cases v with
  | inl v => exact S.arity_hub v
  | inr v => rw [arity_storage]; exact S.seen_load v

theorem total_base : ∑ i, S.backdrop.base.width i ≤ ∑ v, S.ordinaryLoad v := by
  have h := S.backdrop.base.width_le_source (fun v : V => .inr (.inl v))
    (fun e => ⟨(S.start e.2).val, rfl⟩)
  exact h.trans (sum_le_sum (fun v _ => S.arity_hub v))

theorem ties_zero (i j : Place C) :
    (S.backdrop.emitted p L).ties (.inl (.inl i)) (.inl (.inl j)) = 0 := by
  have he (e : (S.backdrop.emitted p L).E) :
      (∀ w, (S.backdrop.emitted p L).src e ≠ .inl (.inl w)) ∨
        (∀ w, (S.backdrop.emitted p L).dst e ≠ .inl (.inl w)) := by
    rcases e with e | e | e
    · left; intro w h; cases h
    · left; intro w h; cases h
    · right; intro w h; cases h
  unfold Bundled.ties
  rw [← sum_add_distrib]
  apply sum_eq_zero
  intro e _
  rcases he e with hs | ht
  · rw [ite_eq_right (fun h => hs i h.1), ite_eq_right (fun h => hs j h.2), zero_add]
  · rw [ite_eq_right (fun h => ht j h.2), ite_eq_right (fun h => ht i h.1), zero_add]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
open Classical Finset Packing Rounds

variable {F U X E V K : Type} [Field F] [Fintype E] [Fintype V] [Fintype K] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k d ℓ : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  (G : S.Geo P k) (hD : D = 2 ^ d) (hd : 4 ≤ D)
  {e : E → ℕ} (hb : G.Budgets d ℓ e) (p : Profile C e) (L : ℕ)

include hd hb

private theorem ordinary_le (v : V) : (S.ordinaryLoad v : ℝ) ≤ T :=
  (hb.ordinary v).trans (div_le_self (by positivity)
    (one_le_pow₀ (by exact_mod_cast (show 1 ≤ D by omega))))

private theorem sum_width : (∑ i, ((S.backdrop.emitted p L).width i : ℝ)) ≤
    (k + 1) * W * (1 + (d : ℝ)) := by
  have hp : (∑ i, (S.backdrop.base.width i : ℝ)) ≤ W := calc
    _ ≤ ∑ v, (S.ordinaryLoad v : ℝ) := by exact_mod_cast S.total_base
    _ ≤ (Fintype.card V : ℝ) * T := by
      simpa using sum_le_card_nsmul univ _ _ (fun v _ => G.ordinary_le hd hb v)
    _ ≤ _ := hb.occupied
  have hw : 0 ≤ W := (by positivity : 0 ≤ (Fintype.card V : ℝ) * T) |>.trans hb.occupied
  linarith only [S.backdrop.emitted_width p L, hp, hb.total, mul_nonneg hw (Nat.cast_nonneg d)]

private theorem max_core (v : (G.layout hD hd p L).Mobile) :
    ((S.backdrop.emitted p L).arity v.val : ℝ) ≤ T / (D : ℝ) ^ (ℓ + 2) := by
  let B := (T : ℝ) / (D : ℝ) ^ (ℓ + 3)
  have h₀ : 0 ≤ B := by unfold B; positivity
  have hcap : 2 * B ≤ T / (D : ℝ) ^ (ℓ + 2) := by
    unfold B
    rw [show ℓ + 3 = (ℓ + 2) + 1 by omega, pow_succ, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
    have h : (2 : ℝ) ≤ D := by exact_mod_cast (show 2 ≤ D by omega)
    linarith only [mul_le_mul_of_nonneg_right h (show 0 ≤ (T : ℝ) * (D : ℝ) ^ (ℓ + 2) by positivity)]
  obtain ⟨(i | v) | s, hv⟩ := v
  · have hi : ¬ G.frozen i := fun h => hv ((G.fixed_item hD hd p L _).mpr h)
    have hl (j) : S.left j ≠ i := fun h => hi (h ▸ G.left j)
    have hr (j) : S.right j ≠ i := fun h => hi (h ▸ G.right j)
    have hload := S.item_load p L i
    simp [stationLoad, exteriorLoad, hl, hr] at hload
    have hi' := (add_le_add (hb.residue i hi) (hb.ordinary i.1))
    exact (hload.trans hi').trans (by rw [← two_mul]; exact hcap)
  · exact ((S.hubs_load p L v).trans (hb.ordinary _)).trans ((le_mul_of_one_le_left h₀ (by norm_num)).trans hcap)
  · have hm : 0 < M := by
      rcases s with ⟨_, j⟩ | ⟨_, j⟩ <;> exact Nat.zero_lt_of_lt j.isLt
    exact (mul_le_mul_iff_left₀ (by positivity : 0 < Real.sqrt M)).mp
      ((S.backdrop.chamber_le p L s).trans (hb.chambers _))

private theorem square_frozen :
    (∑ v : (G.layout hD hd p L).Frozen, ((S.backdrop.emitted p L).arity v.val : ℝ) ^ 2) ≤
      radius k * W * T := by
  have hW : 0 ≤ W := le_trans (by positivity) hb.occupied
  have hcount : (Fintype.card {i // G.frozen i} : ℝ) * T ≤ k * W := calc
    _ ≤ Fintype.card {i // G.frozen i} * (D : ℝ) * T := by
      gcongr
      exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast (show 1 ≤ D by omega))
    _ ≤ _ := hb.collectors
  rw [← (G.frozenEquiv hD hd p L).sum_comp]
  calc
    _ ≤ ∑ i : {i // G.frozen i}, (2 * (S.stationLoad i.val) ^ 2 + 2 * (T : ℝ) ^ 2) := by
      apply sum_le_sum
      intro i _
      have ht := (S.item_load p L i.val).trans (add_le_add_right (G.ordinary_le hd hb i.val.1) _)
      have h₁ := pow_le_pow_left₀ (by positivity) ht 2
      change ((S.backdrop.emitted p L).arity (.inl (.inl i.val)) : ℝ) ^ 2 ≤ _
      nlinarith only [h₁, sq_nonneg (S.stationLoad i.val - T)]
    _ = 2 * (∑ i : {i // G.frozen i}, (S.stationLoad i.val) ^ 2) +
        2 * (Fintype.card {i // G.frozen i} * T) * T := by
      rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
      ring
    _ ≤ 4 * (k : ℝ) * W * T := by
      linarith only [hb.square, mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg T)]
    _ ≤ _ := by gcongr; exact_mod_cast (show 4 * k ≤ radius k by unfold radius; omega)

theorem caps : (G.layout hD hd p L).Caps P ℓ := by
  have hW : 0 ≤ W := le_trans (by positivity) hb.occupied
  have hrad : 2 * (k + 1) ≤ radius k := by unfold radius; omega
  refine ⟨G.host_count hd, size_bound hb p L hd, ?_, ?_, ?_, G.square_frozen hD hd hb p L,
    G.max_core hD hd hb p L, ?_, ?_, ?_⟩
  · intro v
    refine ((contacts_bound hb p L hd v).trans ?_).trans (polynomial hd k)
    exact Nat.mul_le_mul (by decide) (Nat.pow_le_pow_right (by positivity) (by decide))
  · rw [← Fintype.card_congr (G.frozenEquiv hD hd p L)]
    exact hb.collectors.trans (by gcongr; omega)
  · intro v
    obtain ⟨i, rfl⟩ := (G.frozenEquiv hD hd p L).surjective v
    calc
      _ ≤ S.stationLoad i.val + S.ordinaryLoad i.val.1 := S.item_load p L i.val
      _ ≤ (k : ℝ) * D * T + T := add_le_add (hb.max _ i.property) (G.ordinary_le hd hb _)
      _ ≤ ((k : ℝ) + 1) * D * T := by
        have hh : 1 ≤ (D : ℝ) := by exact_mod_cast (show 1 ≤ D by omega)
        linarith only [le_mul_of_one_le_left (Nat.cast_nonneg T) hh]
      _ ≤ _ := by gcongr; exact_mod_cast (show k + 1 ≤ radius k by omega)
  · intro v w
    obtain ⟨i, rfl⟩ := (G.frozenEquiv hD hd p L).surjective v
    obtain ⟨j, rfl⟩ := (G.frozenEquiv hD hd p L).surjective w
    change ((S.backdrop.emitted p L).ties (.inl (.inl i.val)) (.inl (.inl j.val)) : ℝ) ≤ _
    rw [ties_zero, Nat.cast_zero]
    positivity
  · have hx := G.exposed hD hd p L
    have hh := (S.backdrop.emitted p L).sum_mobile (fun v => ¬ (G.layout hD hd p L).fixed v)
      (fun i he => he (hx.1 i)) (fun i he => he (hx.2 i))
    calc
      _ ≤ 2 * (∑ i, ((S.backdrop.emitted p L).width i : ℝ)) := by exact_mod_cast hh
      _ ≤ 2 * ((k + 1) * W * (1 + (d : ℝ))) := mul_le_mul_of_nonneg_left (G.sum_width hd hb p L) (by positivity)
      _ = (2 * ((k : ℝ) + 1)) * W * (1 + d) := by ring
      _ ≤ _ := by gcongr; exact_mod_cast hrad
  · exact (G.sum_width hd hb p L).trans (by gcongr; exact_mod_cast (show k + 1 ≤ radius k by omega))

variable {u : ℕ} (hu : 0 < u)

abbrev output := (G.layout hD hd p L).finish (G.exposed hD hd p L) hu

omit hb in
theorem sum_output (x : Val a) (y : Val b) :
    ∑ p : Profile C e, p.sign * (G.output hD hd p L hu).diagram.eval x y =
      ∑ s, Surface.eval L C e (S.param x y s) := by
  rw [← S.eval x y (Surface.eval L C e)]
  have ht := S.backdrop.expansion (d := e) L Profile.widths x y
  refine Eq.trans ?_ (ht.trans ?_)
  · apply sum_congr rfl
    intro p _
    rw [output, Fanout.eval_finish, Bundled.eval_diagram]
  · congr!

theorem concentrated {N : ℕ} (hN : Fanout.exponent (radius k) ℓ ≤ N) (hs : u * D ^ N ≤ T) :
    Concentrated P (G.output hD hd p L hu) N d ℓ :=
  (G.layout hD hd p L).concentrated P hD hd (by unfold radius; omega) hN hu hs _
    (G.caps hD hd hb p L)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
open Classical Finset Rounds Real Packing
open SphereScale (Scales size budget probes q)

variable {F U X E V K : Type} [Fintype E] [Fintype V] {M r t : ℕ}
  {C : V → Surface.Cell F (M * r) (M * t) U E X} {a b : Wire} {Y : Alphabet K}
  {S : Sharing C a b Y} {h D T R g k ℓ L B m : ℕ} {W : ℝ} {P : Input F a b h D T R g W}
  {G : S.Geo P k} {e : E → ℕ} {thin : Place C → Prop} {selector : K → Prop}
  (hr : G.Raw ℓ L B m e thin selector) (s : Scales g ℓ D T L B m)
  (ha : M * r = m * B) (hb : M * t = m) (hM : M = SphereScale.chunks ℓ D)

include hr s ha hM in
theorem seam_load (v : V) :
    push S.src (seamWidth C e) v + push S.dst (seamWidth C e) v ≤ 5 * (budget g : ℝ) ^ 2 * D * T := by
  let c := 5 * (budget g : ℝ) * D * T
  have hc : 0 ≤ c := by unfold c; positivity
  calc
    _ ≤ (S.seamDegree v : ℝ) * c := by
      simp only [push, seamDegree, Packing.degree_sum, Packing.arityCost,
        ← sum_add_distrib, Nat.cast_sum, sum_mul, Nat.cast_add, add_mul, Nat.cast_ite,
        Nat.cast_one, Nat.cast_zero, ite_mul, one_mul, zero_mul]
      apply sum_le_sum
      intro i _
      have hh : seamWidth C e i ≤ c := hr.seam_le s ha hM i
      split_ifs <;> linarith only [hh]
    _ ≤ budget g * c := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hr.seams v)) hc
    _ = _ := by unfold c; ring

include hr s ha hb hM

theorem site_load (v : V) (f : Place C → ℝ) (hf : ∀ i, f i ≤ legWidth C i)
    (A : ℝ) (hA : 0 ≤ A) (h : ∀ i, ¬thin i → f i ≤ A) :
    ∑ j, f ⟨v, j⟩ ≤ (budget g : ℝ) ^ 2 * D * T + (D : ℝ) ^ 5 * A := by
  have h₁ := hr.station_sum v (10 * (budget g : ℝ) * ((m : ℝ) * B)) A (by positivity) hA f
    (fun i hi => (hf i).trans (hr.thin_le s ha hb hM i hi)) h
  refine h₁.trans (add_le_add_left ?_ _)
  have hlarge : 16000 ≤ (budget g : ℝ) := by
    exact_mod_cast (show 16000 ≤ budget g by have := SphereScale.budget_large g; omega)
  calc
    _ = 16000 * (budget g : ℝ) * D * ((m : ℝ) * B * size ℓ D) := by unfold probes; push_cast; ring
    _ ≤ (budget g : ℝ) * budget g * D * T := by gcongr; exact_mod_cast s.lower
    _ = _ := by ring

theorem total_load : (∑ i, legWidth C i) + (∑ j, seamWidth C e j) ≤ 17 * (budget g : ℝ) ^ 2 * W := by
  have hW : 0 ≤ W := le_trans (by positivity) hr.occupied
  have sum_cell (f : V → ℝ) (A : ℝ) (hA : 0 ≤ A) (hf : ∀ v, f v ≤ A * D * T) :
      ∑ v, f v ≤ A * W := by
    have he := sum_le_card_nsmul univ f _ (fun i _ => hf i)
    simp only [card_univ, nsmul_eq_mul] at he
    linarith only [he, mul_le_mul_of_nonneg_left hr.occupied hA]
  have hseam : ∑ j, seamWidth C e j ≤ 5 * (budget g : ℝ) ^ 2 * W := by
    rw [← sum_push S.src]
    apply sum_cell _ _ (by positivity)
    intro v
    exact (le_add_of_nonneg_right (push_nonneg S.dst _ (fun _ => proxy_nonneg ..) _)).trans
      (hr.seam_load s ha hM v)
  let f (i : Place C) := if G.frozen i then 0 else legWidth C i
  have hmob : ∑ i, f i ≤ 2 * (budget g : ℝ) ^ 2 * W := by
    rw [Fintype.sum_sigma]
    apply sum_cell _ _ (by positivity)
    intro v
    have hf (i : Place C) : f i ≤ legWidth C i := by
      unfold f
      split_ifs <;> first | exact legWidth_nonneg .. | rfl
    have hh := hr.site_load s ha hb hM v f hf ((D : ℝ) ^ 3 * (T / (q ℓ D : ℝ))) (by positivity)
      (fun i _ => by unfold f; split_ifs with hi; positivity; exact hr.residue_le s ha hb hM i hi)
    have he : (D : ℝ) ^ 5 * ((D : ℝ) ^ 3 * (T / (q ℓ D : ℝ))) ≤ T := by
      rw [← mul_assoc, ← pow_add]
      exact (room s.Dpos (by decide)).trans
        (div_le_self (by positivity) (one_le_pow₀ (by exact_mod_cast s.Dpos)))
    have hp : 1 ≤ (budget g : ℝ) ^ 2 * D := by
      have : 1 ≤ budget g ^ 2 * D :=
        Nat.mul_pos (pow_pos (by have := SphereScale.budget_large g; omega) _) s.Dpos
      exact_mod_cast this
    linarith only [hh, he, mul_le_mul_of_nonneg_right hp (Nat.cast_nonneg T)]
  have hfix : ∑ i : {i // G.frozen i}, legWidth C i.val ≤ 10 * (budget g : ℝ) ^ 2 * W := by
    have hh := sum_le_card_nsmul univ _ _ (fun (i : {i // G.frozen i}) _ => hr.leg_le s ha hb hM i.val)
    simp only [card_univ, nsmul_eq_mul] at hh
    linarith only [hh, mul_le_mul_of_nonneg_left hr.collectors (Nat.cast_nonneg (budget g))]
  have hsplit : (∑ i, legWidth C i) = ∑ i : {i // G.frozen i}, legWidth C i.val + ∑ i, f i := by
    rw [← sum_subtype (univ.filter G.frozen) (by simp) (legWidth C), sum_filter, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    unfold f
    split_ifs <;> simp
  linarith only [hsplit, hmob, hfix, hseam]

variable [Field F] [Fintype K]

theorem chamber_load (v : V) : S.backdrop.chamberLoad e v ≤ T / (D : ℝ) ^ (ℓ + 2) * sqrt M := by
  have hs := hr.seam_load s ha hM v
  have hl := hr.site_load s ha hb hM v (legWidth C) (fun _ => le_rfl)
    (10 * (budget g : ℝ) * D * T) (by positivity) (fun i _ => hr.leg_le s ha hb hM i)
  have hD : 16 ≤ (D : ℝ) := by exact_mod_cast (show 16 ≤ D by have := s.bound; omega)
  have hD' : 1 ≤ (D : ℝ) := by linarith
  have hg : (budget g : ℝ) ≤ D := by exact_mod_cast (show budget g ≤ D by have := s.large; omega)
  have hs' : S.backdrop.chamberLoad e v ≤ 6 * (budget g : ℝ) ^ 2 * D * T + (D : ℝ) ^ 5 * (10 * budget g * D * T) := by
    change push S.src _ v + push S.dst _ v + push Sigma.fst (legWidth C) v ≤ _
    rw [show push Sigma.fst (legWidth C) v = ∑ j, legWidth C ⟨v, j⟩ from sum_place _ _]
    linarith only [hs, hl]
  have hm : sqrt (M : ℝ) = q ℓ D := by
    rw [hM, SphereScale.chunks, Nat.cast_pow, sqrt_sq (by positivity)]
  calc
    _ ≤ _ := hs'
    _ ≤ 6 * (D : ℝ) ^ 2 * D * T + (D : ℝ) ^ 5 * (10 * D * D * T) := by gcongr
    _ ≤ 16 * (D : ℝ) ^ 7 * T := by
      linarith only [mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hD' (by decide : 3 ≤ 7))
        (Nat.cast_nonneg T)]
    _ ≤ (D : ℝ) ^ 8 * T := by rw [pow_succ' (D : ℝ) 7]; gcongr
    _ ≤ _ := by
      rw [hm, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm ((D : ℝ) ^ 8),
        mul_assoc, ← pow_add, q, Nat.cast_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hD' (by omega)) (by positivity)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Layout.Sharing.Geo.Raw
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Control
open Finset
open scoped Classical
variable {α : Type} {n k : ℕ} (next : α → α)

def Sparse (f : Fin n → α) (k : ℕ) : Prop :=
  ∃ s : Finset (Fin n), s.card ≤ k ∧
    ∀ i j : Fin n, i.val + 1 = j.val → i ∉ s → f j = next (f i)

private abbrev Log (α : Type) (n k : ℕ) := Fin (k + 1) → Option (Fin n × α)

private def Encodes (a : Log α n k) (f : Fin n → α) : Prop :=
  (∀ s i v, a s = some (i, v) → f i = v) ∧
    ∀ i : Fin n, (∃ s v, a s = some (i, v)) ∨
      ∃ j : Fin n, j.val + 1 = i.val ∧ f i = next (f j)

private theorem Encodes.unique {a : Log α n k} {f g : Fin n → α}
    (h : Encodes next a f) (e : Encodes next a g) : f = g := by
  funext i
  induction hn : i.val using Nat.strong_induction_on generalizing i with
  | ind n ih =>
    by_cases named : ∃ s v, a s = some (i, v)
    · obtain ⟨s, v, hv⟩ := named
      exact (h.1 s i v hv).trans (e.1 s i v hv).symm
    obtain ⟨j, hj, hu⟩ := (h.2 i).resolve_left named
    obtain ⟨l, hl, hv⟩ := (e.2 i).resolve_left named
    rw [hu, hv, show l = j from Fin.ext (by omega), ih j.val (by omega) j rfl]

private theorem Sparse.encodes {f : Fin n → α} (h : Sparse next f k) :
    ∃ a : Log α n k, Encodes next a f := by
  obtain ⟨s, hk, h⟩ := h
  let e := s.equivFin
  let pos (i : Fin n) := if hi : i.val + 1 < n then (⟨i.val + 1, hi⟩ : Fin n) else i
  let first := if hn : 0 < n then some (⟨0, hn⟩ : Fin n) else none
  let rest (i : Fin k) :=
    if hi : i.val < s.card then some (pos (e.symm ⟨i.val, hi⟩).val) else none
  let p : Fin (k + 1) → Option (Fin n) := Fin.cons first rest
  refine ⟨fun i => (p i).map (fun j => (j, f j)), ?_, ?_⟩
  · intro a i v ha
    obtain ⟨j, _, h⟩ := Option.map_eq_some_iff.mp ha
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
    rfl
  intro i
  have named (j) (hj : p j = some i) :
      ∃ s v, (p s).map (fun j => (j, f j)) = some (i, v) := ⟨j, f i, by simp [hj]⟩
  by_cases hi : i.val = 0
  · apply Or.inl (named 0 ?_)
    simp only [p, Fin.cons_zero, first, dite_eq_left (by omega : 0 < n)]
    exact congrArg some (Fin.ext hi.symm)
  let j : Fin n := ⟨i.val - 1, by omega⟩
  have hj : j.val + 1 = i.val := by dsimp [j]; omega
  by_cases hs : j ∈ s
  · let q := e ⟨j, hs⟩
    refine .inl (named (Fin.castLE hk q).succ ?_)
    have he : pos j = i := by simp [pos, hj]
    simp [p, rest, q, he]
  · exact .inr ⟨j, hj, h j i hj hs⟩

theorem card_sparse [Fintype α] (n k : ℕ) :
    Fintype.card {f : Fin n → α // Sparse next f k} ≤ (n * Fintype.card α + 1) ^ (k + 1) := by
  choose g hg using fun f : {f : Fin n → α // Sparse next f k} => Sparse.encodes next f.property
  have hh : Function.Injective g := by
    intro i j h
    exact Subtype.ext (Encodes.unique next (h ▸ hg i) (hg j))
  simpa [Log] using Fintype.card_le_of_injective g hh

end OAI.LinearAlgebra.MatrixExponent.Sphere.Control
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} {r t P g H U M D : ℕ}

def pending (s : Stage F r t T V E X) : Set (V × F) :=
  {q | ∃ u ∈ (s.scene.cell q.1).stations, u.pos = q.2 ∧ ∃ n, u.label.role = .active n}

def Calm (s : Stage F r t T V E X) : Prop :=
  ∀ v u, u ∈ (s.scene.cell v).stations → u.label.role.clock = 0

def Covers (ports : J → List (L × F)) (v : J) : ℕ → Prop
  | 0 => True
  | n + 1 => ∀ p ∈ ports v, ∃ w y, w ≠ v ∧ (p.1, y) ∈ ports w ∧ Covers ports w n

structure Script (F : Type) (r t : ℕ) (J L K N : Type) where
  I : Type
  [finite : Fintype I]
  weight : I → F
  result : I → Record F r t J L K N
  fresh : I → List (K × ℕ)

instance proofInstance039_1 : ProjectionType (@Script.finite) := @Script.finite

def Script.Ordered (h : Script F r t J L K N) (ν : ℕ → K) (n U : ℕ) :=
  ∀ i, n + (h.fresh i).length ≤ U ∧ ∀ j : Fin (h.fresh i).length, ((h.fresh i).get j).1 = ν (n + j.val)

variable [Field F]

structure Update (P g H U : ℕ) (R : Reference J L N V E T X) (β β' : V ⊕ ℕ → K)
    (s q : Stage F r t T V E X) (a : Record F r t J L K N) (fresh : List (K × ℕ)) : Prop where
  reach : s.Reach P g H U q
  valid : q.Valid U
  match' : Matches R β' q a
  outside : Outside (Set.range R.vertex) (Set.range R.edge) R.key s q β β' fresh

def Script.Executes [Fintype V] [Fintype E] (script : Script F r t J L K N) (P g H U : ℕ)
    (R : Reference J L N V E T X) (β : V ⊕ ℕ → K) (s : Stage F r t T V E X)
    (allowed : Set (V × F)) (f : X → F) : Prop :=
  ∃ (q : script.I → Stage F r t T V E X) (γ : script.I → V ⊕ ℕ → K),
    (∀ i, Update P g H U R β (γ i) s (q i) (script.result i) (script.fresh i) ∧
      Calm (q i) ∧ pending (q i) ⊆ allowed) ∧
    ∀ x, f x = ∑ i, script.weight i * (q i).value P x

def Script.Runs (script : Script F r t J L K N) (a : Record F r t J L K N)
    (P g H U M D : ℕ) (v : J) (z : F) : Prop :=
  ∀ {V E T X : Type} [Fintype V] [Fintype E] (R : Reference J L N V E T X)
    (β : V ⊕ ℕ → K) (s : Stage F r t T V E X) (src dst : E → V),
    Matches R β s a → s.Layout src dst g → s.Valid U →
    (∀ y, s.Reach P g H U y → y.Room M D) → Calm s →
    script.Executes P g H U R β s (pending s \ {(R.vertex v, z)}) (s.value P)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F T V E X J L K N : Type} [Field F] [Fintype E] [Fintype V]
  {r t P g H U M D : ℕ}
variable {R : Reference J L N V E T X} {β β' : V ⊕ ℕ → K}
  {s q : Stage F r t T V E X} {a : Record F r t J L K N}
  {f : X → F} {A : Set (V × F)} {ν : ℕ → K} {n : ℕ}

omit [Fintype V] [Fintype E] in
theorem Update.refl (h : Matches R β s a) (hv : s.Valid U) : Update P g H U R β β s s a [] :=
  ⟨.refl, hv, h, .refl⟩

namespace Script

def pure (a : Record F r t J L K N) : Script F r t J L K N :=
  ⟨Unit, fun _ => 1, fun _ => a, fun _ => []⟩

theorem ordered_pure (a : Record F r t J L K N) (h : n ≤ U) : (pure a).Ordered ν n U :=
  fun _ => ⟨h, fun i => i.elim0⟩

theorem executes_pure (h : Update P g H U R β β' s q a []) (hc : Calm q) (hp : pending q ⊆ A) :
    (pure a).Executes P g H U R β s A (q.value P) :=
  ⟨fun _ => q, fun _ => β', fun _ => ⟨h, hc, hp⟩, fun x => by change _ = ∑ _ : Unit, (1 : F) * q.value P x; simp⟩

variable {w : Script F r t J L K N}

def times (w : Script F r t J L K N) (k : F) := {w with weight := fun i => k * w.weight i}

theorem Executes.times (h : w.Executes P g H U R β s A f) (k : F) :
    (w.times k).Executes P g H U R β s A (fun x => k * f x) := by
  obtain ⟨q, γ, hg, he⟩ := h
  refine ⟨q, γ, hg, fun x => ?_⟩
  change k * f x = ∑ i, (k * w.weight i) * (q i).value P x
  rw [he, mul_sum]
  simp only [mul_assoc]

def prepend (s : Script F r t J L K N) (v : List (K × ℕ)) :=
  {s with fresh := fun i => v ++ s.fresh i}

omit [Field F] in
theorem Ordered.emit (h : w.Ordered ν (n + 1) U) (m : ℕ) :
    (w.prepend [(ν n, m)]).Ordered ν n U := by
  intro i
  obtain ⟨h, he⟩ := h i
  change n + ((ν n, m) :: w.fresh i).length ≤ U ∧ _
  refine ⟨by simp only [List.length_cons]; omega, ?_⟩
  change ∀ j : Fin ((w.fresh i).length + 1), (( (ν n, m) :: w.fresh i).get j).1 = ν (n + j.val)
  intro j
  refine Fin.cases rfl (fun j => ?_) j
  simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using he j

theorem Executes.before {l} (h : w.Executes P g H U R β' q A f)
    (step : Update P g H U R β β' s q a l) :
    (w.prepend l).Executes P g H U R β s A f := by
  obtain ⟨z, γ, hg, he⟩ := h
  refine ⟨z, γ, fun i => ?_, he⟩
  obtain ⟨hr, hc, hp⟩ := hg i
  exact ⟨⟨step.reach.trans hr.reach, hr.valid, hr.match', step.outside.trans hr.outside⟩, hc, hp⟩

theorem Executes.prior (h : w.Executes P g H U R β' q A f)
    (step : Update P g H U R β β' s q a []) : w.Executes P g H U R β s A f :=
  h.before step

variable {I : Type} [Fintype I] (k : I → F) (u : I → Script F r t J L K N)

def sum : Script F r t J L K N where
  I := Σ i, (u i).I
  weight i := k i.1 * (u i.1).weight i.2
  result i := (u i.1).result i.2
  fresh i := (u i.1).fresh i.2

theorem ordered_sum (h : ∀ i, (u i).Ordered ν n U) : (sum k u).Ordered ν n U :=
  fun i => h i.1 i.2

theorem executes_sum (f : I → X → F) (h : ∀ i, (u i).Executes P g H U R β s A (f i)) :
    (sum k u).Executes P g H U R β s A (fun x => ∑ i, k i * f i x) := by
  unfold Executes at h
  choose q γ hq he using h
  refine ⟨fun i => q i.1 i.2, fun i => γ i.1 i.2, fun i => hq i.1 i.2, fun x => ?_⟩
  change _ = ∑ i : Σ i, (u i).I, _
  simp only [he, mul_sum, Fintype.sum_sigma, sum, mul_assoc]

end Script
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical

structure Params where
  P : ℕ
  g : ℕ
  H : ℕ
  U : ℕ
  M : ℕ
  D : ℕ

structure Job (F : Type) (r t : ℕ) (J L K N : Type) where
  a : Record F r t J L K N
  v : J
  x : Entry F r t K N
  tail : List (Entry F r t K N)
  n : ℕ
  row : a.rows v = x :: tail
  active : x.role = .active n

variable {F T V E X J L K N : Type} {r t : ℕ}

def idle (A : Set (V × F)) (v : V) (u : Station F r t (Tag V T) X) :=
  u.label.role.clock = 0 ∧ (∀ n, u.label.role = .active n → (v, u.pos) ∈ A)

theorem idle_done {s : Stage F r t T V E X} {A : Set (V × F)}
    (h : ∀ v u, u ∈ (s.scene.cell v).stations → idle A v u) :
    Calm s ∧ pending s ⊆ A := by
  refine ⟨fun v u hu => (h v u hu).1, ?_⟩
  rintro ⟨v, z⟩ ⟨u, hu, he, n, hn⟩
  change u.pos = z at he
  exact he ▸ (h v u hu).2 n hn

variable [Field F]

structure World (p : Params) (a : Record F r t J L K N) where
  T : Type
  X : Type
  V : Type
  E : Type
  [fv : Fintype V]
  [fe : Fintype E]
  R : Reference J L N V E T X
  β : V ⊕ ℕ → K
  s : Stage F r t T V E X
  src : E → V
  dst : E → V
  allowed : Set (V × F)
  match' : Matches R β s a
  layout : s.Layout src dst p.g
  valid : s.Valid p.U
  room : ∀ y, s.Reach p.P p.g p.H p.U y → y.Room p.M p.D

instance proofInstance039_2 : ProjectionType (@World.fv) := @World.fv
instance proofInstance039_3 : ProjectionType (@World.fe) := @World.fe
variable {p : Params} {a a' : Record F r t J L K N}

def World.next (w : World p a) {q γ h} (u : Update p.P p.g p.H p.U w.R w.β γ w.s q a' h) :
    World p a' where
  T := w.T
  X := w.X
  V := w.V
  E := w.E
  R := w.R
  β := γ
  s := q
  src := w.src
  dst := w.dst
  allowed := w.allowed
  match' := u.match'
  layout := by
    have layout {q} (h : w.s.Reach p.P p.g p.H p.U q) : q.Layout w.src w.dst p.g := by
      induction h with
      | refl => exact w.layout
      | tail _ h ih => exact h.layout ih
    exact layout u.reach
  valid := u.valid
  room _ h := w.room _ (u.reach.trans h)

variable (m : Job F r t J L K N)

structure Task (p : Params) extends World p m.a where
  rest : s.Ct
  raw : s.St
  located : s.scene.cell (R.vertex m.v) = rest.insert raw
  others : ∀ u ∈ rest.stations, idle allowed (R.vertex m.v) u
  away : ∀ k, k ≠ R.vertex m.v → ∀ u ∈ (s.scene.cell k).stations, idle allowed k u

namespace Task
variable {m} (q : Task m p)

private theorem aligned : Represents q.R q.β q.s.hidden q.raw m.x ∧
    List.Forall₂ (Represents q.R q.β q.s.hidden) q.rest.stations m.tail := by
  have e := q.match'.rows m.v
  rw [q.located, m.row] at e
  exact List.forall₂_cons.mp e

private def recast (u : Station F r t T X) (x : F) (a b : ℕ) (h : u.a = a) (g : u.b = b) :
    Station F r t T X :=
  ⟨x, a, b, u.label, fun x i j => u.table x (h.symm ▸ i) (g.symm ▸ j)⟩

omit [Field F] in
private theorem recast_eq (u : Station F r t T X) (x : F) (a b : ℕ)
    (h : u.a = a) (g : u.b = b) (e : u.pos = x) : recast u x a b h g = u := by
  subst_vars
  rfl

def mover := recast q.raw m.x.pos m.x.a m.x.b q.aligned.1.left q.aligned.1.right

theorem mover_eq : q.mover = q.raw := recast_eq _ _ _ _ _ _ q.aligned.1.pos

theorem here : q.s.scene.cell (q.R.vertex m.v) = q.rest.insert q.mover := by
  rw [mover_eq, q.located]

theorem rows : Represents q.R q.β q.s.hidden q.mover m.x ∧
    List.Forall₂ (Represents q.R q.β q.s.hidden) q.rest.stations m.tail := by
  rw [mover_eq]
  exact q.aligned

def move : Move q.s :=
  ⟨q.R.vertex m.v, q.rest, q.mover, m.n, q.here, q.rows.1.role.trans m.active,
    fun u h => (q.others u h).1, fun v h u h' => (q.away v h u h').1⟩

def executes (x : Script F r t J L K N) (f : q.X → F) :=
  x.Executes p.P p.g p.H p.U q.R q.β q.s q.allowed f

end Task

def Job.fuel (p : Params) := (p.U - m.n) * (p.M + 1) + m.tail.length

def Params.limit (p : Params) (F : Type) := breadth p.P p.g p.H p.M p.D (Nat.card F + 1)

def Params.fan (p : Params) (F : Type) := width p.P p.g p.H p.D (Nat.card F + 1)

omit [Field F] in
theorem Params.limit_pos (p : Params) (F : Type) : 0 < p.limit F := by
  unfold limit breadth window; positivity

omit [Field F] in
theorem Params.fan_pos (p : Params) (F : Type) : 0 < p.fan F := by
  unfold fan width window; positivity

def Job.Bounded (p : Params) (ν : ℕ → K) (b : ℕ) (f : ∀ q : Task m p, q.X → F) :=
  ∃ s : Script F r t J L K N, s.Ordered ν m.n p.U ∧
    Fintype.card s.I ≤ b ∧ ∀ q : Task m p, q.executes s (f q)

def Job.Solvable (p : Params) (ν : ℕ → K) :=
  m.Bounded p ν (p.fan F * p.limit F ^ (m.fuel p - 1))

def Job.Solves (p : Params) (ν : ℕ → K) :=
  m.Bounded p ν (p.limit F ^ m.fuel p) (fun q => q.s.value p.P)

def Job.Subtasks (p : Params) (ν : ℕ → K) :=
  ∀ l : Job F r t J L K N, l.fuel p < m.fuel p → l.n ≤ p.U →
    Covers l.a.ports l.v (p.U - l.n) → l.Solves p ν

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset
open scoped Classical
variable {F J L K N T E V X : Type} {r t : ℕ}

theorem split_match {A B : Type} {R : A → B → Prop} {xs : List A}
    {p q : List B} {x : B} (h : List.Forall₂ R xs (p ++ x :: q)) :
    ∃ a b u, xs = a ++ u :: b ∧ List.Forall₂ R a p ∧ R u x ∧ List.Forall₂ R b q := by
  induction p generalizing xs with
  | nil =>
    cases h with
    | cons hu hx => exact ⟨[], _, _, rfl, .nil, hu, hx⟩
  | cons y p ih =>
    cases h with
    | @cons i _ _ _ hu he =>
      obtain ⟨a, b, u, eq, hp, hq, hz⟩ := ih he
      exact ⟨i::a, b, u, congrArg (i :: ·) eq, .cons hu hp, hq, hz⟩

theorem image_match {A B C : Type} {R : A → B → Prop} {xs : List A} {ys : List B}
    {f : A → C} {g : B → C} (h : List.Forall₂ R xs ys) (he : ∀ a b, R a b → f a = g b) :
    xs.map f = ys.map g := by
  induction h with
  | nil => rfl
  | cons h _ ih => simp only [List.map_cons, he _ _ h, ih]

def eA (us : List (Entry F r t K N)) := (us.map Entry.a).sum
def eB (us : List (Entry F r t K N)) := (us.map Entry.b).sum

variable {R : Reference J L N V E T X} {β : V ⊕ ℕ → K} {ns : List ℕ}
  {xs : List (Station F r t (Tag V T) (Stack X t ns))} {ys : List (Entry F r t K N)}

theorem match_a (h : List.Forall₂ (Represents R β ns) xs ys) : sumA xs = eA ys :=
  congrArg List.sum (image_match h fun _ _ h => h.left)

theorem match_b (h : List.Forall₂ (Represents R β ns) xs ys) : sumB xs = eB ys :=
  congrArg List.sum (image_match h fun _ _ h => h.right)

theorem match_pos (h : List.Forall₂ (Represents R β ns) xs ys) :
    xs.map Station.pos = ys.map Entry.pos := image_match h fun _ _ h => h.pos

theorem match_role (h : List.Forall₂ (Represents R β ns) xs ys) :
    xs.map (fun u => (u.pos, u.label.role)) = ys.map (fun u => (u.pos, u.role)) :=
  image_match h fun _ _ h => Prod.ext h.pos h.role

variable {s : Stage F r t T V E X} {a : Record F r t J L K N}

theorem Matches.portWeight (h : Matches R β s a) (l : List (L × F)) :
    Surface.portWeight s.scene.level (l.map (Prod.map R.edge id)) = Surface.portWeight a.level l := by
  simp [Surface.portWeight, Function.comp_def, h.level]

def Record.sites (a : Record F r t J L K N) (v : J) :=
  ((a.rows v).map Entry.pos ++ (a.ports v).map Prod.snd).toFinset

theorem Matches.sites (h : Matches R β s a) (i : J) : (s.scene.cell (R.vertex i)).sites = a.sites i := by
  simp [Cell.sites, Cell.positions, Record.sites, match_pos (h.rows i), h.ports, Function.comp_def]

namespace Job

variable (m : Job F r t J L K N)

def B := (m.tail.map Entry.pos).toFinset
def seams := ((m.a.ports m.v).map Prod.snd).toFinset
def A := m.B ∪ m.seams
def d := (m.x.a + eA m.tail + portWeight m.a.level (m.a.ports m.v)) / 2
def e := (m.x.b + eB m.tail) / 2
def order (P : ℕ) := Motion.poleOrder P m.d m.e m.B
def threshold (p : Params) := p.P * m.x.a + m.x.b + 2 * p.P * p.H

end Job

namespace Task

variable [Field F] {p : Params} {m : Job F r t J L K N} (q : Task m p)

theorem ports : q.rest.ports = (m.a.ports m.v).map (Prod.map q.R.edge id) := by
  have h := q.match'.ports m.v
  rw [q.here] at h
  exact h

theorem inserts : q.rest.inserts = m.B := congrArg List.toFinset (match_pos q.rows.2)

theorem seams : q.rest.seams = m.seams := by simp [Cell.seams, Job.seams, q.ports, Function.comp_def]

theorem sites : q.rest.sites = m.A := by rw [Cell.sites_eq, q.inserts, q.seams]; rfl

theorem orderA : (q.s.scene.cell (q.R.vertex m.v)).orderA q.s.scene.level = m.d := by
  rw [q.here]
  change (m.x.a + sumA q.rest.stations + portWeight q.s.scene.level q.rest.ports) / 2 = _
  rw [match_a q.rows.2, q.ports, q.match'.portWeight]
  rfl

theorem orderB : (q.s.scene.cell (q.R.vertex m.v)).orderB = m.e := by
  rw [q.here]
  change (m.x.b + sumB q.rest.stations) / 2 = _
  rw [match_b q.rows.2]; rfl

end Task
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Function
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {p : Params}
  {m : Job F r t J L K N} {ν : ℕ → K}

theorem Script.card_pure (a : Record F r t J L K N) : Fintype.card (Script.pure a).I = 1 :=
  Fintype.card_unit

theorem Script.card_sum {I : Type} [Fintype I] (w : I → F) (f : I → Script F r t J L K N)
    {k : ℕ} (h : ∀ i, Fintype.card (f i).I ≤ k) :
    Fintype.card (Script.sum w f).I ≤ Fintype.card I * k := by
  change Fintype.card (Σ i, (f i).I) ≤ _
  rw [Fintype.card_sigma]
  simpa using sum_le_sum (s := univ) (fun i _ => h i)

theorem Job.vacuous {b : ℕ} (hb : 0 < b) (hn : m.n ≤ p.U) (h : ¬ Nonempty (Task m p)) (f) :
    m.Bounded p ν b f :=
  ⟨Script.pure m.a, Script.ordered_pure _ hn, by rw [Script.card_pure]; exact hb, fun q => (h ⟨q⟩).elim⟩

theorem Job.combine {I : Type} [Fintype I] (w : I → F) (f : I → ∀ q : Task m p, q.X → F)
    (h : ∀ i, m.Solvable p ν (f i)) (fuel : 0 < m.fuel p)
    (count : Fintype.card I ≤ p.M * window p.P p.g p.H p.D) :
    m.Bounded p ν (p.limit F ^ m.fuel p) (fun q x => ∑ i, w i * f i q x) := by
  unfold Solvable Bounded at h
  choose s hs hc he using h
  refine ⟨Script.sum w s, Script.ordered_sum w s hs, ?_, fun q => Script.executes_sum w s _ (fun i => he i q)⟩
  calc
    _ ≤ Fintype.card I * (p.fan F * p.limit F ^ (m.fuel p - 1)) := Script.card_sum w s hc
    _ ≤ (p.M + 1) * window p.P p.g p.H p.D * (p.fan F * p.limit F ^ (m.fuel p - 1)) :=
      Nat.mul_le_mul_right _ (count.trans (Nat.mul_le_mul_right _ (Nat.le_succ _)))
    _ = p.limit F * p.limit F ^ (m.fuel p - 1) := by
      rw [← mul_assoc]
      congr 1
      unfold Params.limit Params.fan breadth width; ring
    _ = _ := by rw [← pow_succ', Nat.sub_add_cancel fuel]

theorem Task.finished (q : Task m p) (c : q.s.Ct) (n : ℕ)
    (hc : ∀ a ∈ c.stations, idle q.allowed (q.R.vertex m.v) a) :
    let s := {q.s.put (q.R.vertex m.v) c with expired := n}
    Calm s ∧ pending s ⊆ q.allowed := by
  apply idle_done
  intro v a ha
  change a ∈ (update q.s.scene.cell (q.R.vertex m.v) c v).stations at ha
  by_cases hv : v = q.R.vertex m.v
  · subst v; rw [update_self] at ha; exact hc a ha
  · rw [update_of_ne hv] at ha; exact q.away v hv a ha

theorem Job.expire (he : m.n = p.U) : m.Solves p ν := by
  let r := m.a.edit m.v (m.x.freeze :: m.tail)
  refine ⟨Script.pure r, Script.ordered_pure r he.le, by rw [Script.card_pure]; exact pow_pos (p.limit_pos F) _, fun q => ?_⟩
  let v := q.R.vertex m.v
  let u := {q.mover with label := {q.mover.label with role := Role.collector}}
  let c := q.rest.insert u
  let s := q.s.freeze v q.rest q.mover
  have hstep : q.s.Step p.P p.g p.H p.U s :=
    .expire _ _ _ _ q.here (q.rows.1.role.trans (m.active.trans (congrArg Role.active he))) q.move.ready
  have hu : Update p.P p.g p.H p.U q.R q.β q.β q.s s r [] :=
    ⟨.single hstep, q.valid.freeze _ _ _ q.here q.move.ready,
      q.match'.edit m.v c _ (by rw [q.here]; rfl) (.cons q.rows.1.freeze q.rows.2) _,
      Outside.edit v (Set.mem_range_self m.v) c _⟩
  obtain ⟨hc, hp⟩ := q.finished c (q.s.expired + 1) (by
    intro a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · simp [idle, u, Role.clock]
    · exact q.others _ ha)
  change q.executes (Script.pure r) (q.s.value p.P)
  rw [Stage.freeze_value _ _ _ q.here]
  exact Script.executes_pure hu hc hp

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} {r t : ℕ} {p : Params} {m : Job F r t J L K N}

structure Gate (m : Job F r t J L K N) where
  i : L
  w : J
  z : F
  y : F
  left₁ : List (L × F)
  left₂ : List (L × F)
  right₁ : List (L × F)
  right₂ : List (L × F)
  ne : m.v ≠ w
  left : m.a.ports m.v = left₁ ++ (i, z) :: left₂
  right : m.a.ports w = right₁ ++ (i, y) :: right₂

namespace Gate

variable (G : Gate m)

theorem of_cover (hc : Covers m.a.ports m.v (p.U - m.n)) (hn : m.n < p.U) {z : F}
    (hz : z ∈ m.seams) : ∃ G : Gate m, G.z = z ∧ Covers m.a.ports G.w (p.U - (m.n + 1)) := by
  obtain ⟨⟨i, y⟩, hi, hy⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
  change y = z at hy
  subst y
  rw [show p.U - m.n = (p.U - (m.n + 1)) + 1 by omega] at hc
  obtain ⟨w, y, ne, hw, ht⟩ := hc (i, z) hi
  obtain ⟨l, k, hl⟩ := List.append_of_mem hi
  obtain ⟨a, b, hr⟩ := List.append_of_mem hw
  exact ⟨⟨i, w, z, y, l, k, a, b, ne.symm, hl, hr⟩, rfl, ht⟩

def level := m.a.level G.i
def na := eA m.tail + portWeight m.a.level (G.left₁ ++ G.left₂)
def nb (_ : Gate m) := eB m.tail
def fa := eA (m.a.rows G.w) + portWeight m.a.level (G.right₁ ++ G.right₂)
def C := m.a.sites G.w

variable [Field F] (q : Task m p)

def near : q.s.Sock := ⟨G.left₁.map (Prod.map q.R.edge id), G.left₂.map (Prod.map q.R.edge id),
  q.rest.stations⟩
def far : q.s.Sock := ⟨G.right₁.map (Prod.map q.R.edge id), G.right₂.map (Prod.map q.R.edge id),
  (q.s.scene.cell (q.R.vertex G.w)).stations⟩

theorem near_eq : (G.near q).plug (q.R.edge G.i) G.z = q.rest := by
  have h := q.ports
  rw [G.left, List.map_append, List.map_cons] at h
  change (⟨_, q.rest.stations⟩ : q.s.Ct) = _
  rw [show (G.near q).before ++ (q.R.edge G.i, G.z) :: (G.near q).after = q.rest.ports from h.symm]

theorem far_eq : (G.far q).plug (q.R.edge G.i) G.y = q.s.scene.cell (q.R.vertex G.w) := by
  have h := q.match'.ports G.w
  rw [G.right, List.map_append, List.map_cons] at h
  change (⟨_, (q.s.scene.cell (q.R.vertex G.w)).stations⟩ : q.s.Ct) = _
  rw [show (G.far q).before ++ (q.R.edge G.i, G.y) :: (G.far q).after = _ from h.symm]

theorem nearA : (G.near q).base.bigA q.s.scene.level = G.na := by
  unfold na near Socket.base Cell.bigA
  dsimp only
  rw [match_a q.rows.2, ← List.map_append, q.match'.portWeight]

theorem nearB : sumB (G.near q).stations = G.nb := match_b q.rows.2

theorem farA : (G.far q).base.bigA q.s.scene.level = G.fa := by
  unfold fa far Socket.base Cell.bigA
  dsimp only
  rw [match_a (q.match'.rows G.w), ← List.map_append, q.match'.portWeight]

theorem available_ports :
    Unused (q.R.edge G.i) (G.near q).base.ports ∧ Unused (q.R.edge G.i) (G.far q).base.ports ∧
    ∀ k, k ≠ q.R.vertex m.v → k ≠ q.R.vertex G.w → Unused (q.R.edge G.i) (q.s.ports k) := by
  let v := q.R.vertex m.v
  let w := q.R.vertex G.w
  let i := q.R.edge G.i
  have l : ((G.near q).plug i G.z).ports = q.s.ports v := by
    unfold Stage.ports; rw [q.here, G.near_eq]; rfl
  have r : ((G.far q).plug i G.y).ports = q.s.ports w := congrArg Cell.ports (G.far_eq q)
  refine ⟨(G.near q).unused i G.z (by rw [l]; exact q.layout.unique _),
    (G.far q).unused i G.y (by rw [r]; exact q.layout.unique _), fun k hv hw a ha e => ?_⟩
  have hl := (q.layout.incident v i).mp (List.mem_map.mpr ⟨_, l ▸ (G.near q).mem i G.z, rfl⟩)
  have hr := (q.layout.incident w i).mp (List.mem_map.mpr ⟨_, r ▸ (G.far q).mem i G.y, rfl⟩)
  have ht := (q.layout.incident k i).mp (List.mem_map.mpr ⟨a, ha, e⟩)
  have ne : v ≠ w := q.R.vertex.injective.ne G.ne
  grind

include q in
theorem room :
    m.A.card ≤ p.M ∧ G.C.card ≤ p.M ∧
    m.x.a + m.x.b + (G.level + G.na) + G.nb ≤ p.D ∧ G.level + G.fa ≤ p.D ∧
    (m.a.rows G.w).length ≤ p.M := by
  have h := q.room _ .refl
  obtain ⟨h₁, h₂⟩ := q.move.room h
  change q.rest.sites.card ≤ _ at h₁
  rw [q.sites] at h₁
  change m.x.a + m.x.b + q.rest.bigA _ + sumB q.rest.stations ≤ _ at h₂
  have e : q.rest.bigA q.s.scene.level = G.level + G.na := by
    rw [← G.near_eq q, Socket.bigA, q.match'.level, G.nearA]; rfl
  rw [e, match_b q.rows.2] at h₂
  obtain ⟨h₃, h₄⟩ := h (q.R.vertex G.w)
  have size := (q.s.scene.cell (q.R.vertex G.w)).sizes h₃
  rw [q.match'.sites] at size
  have ee := (q.match'.rows G.w).length_eq
  simp only [Cell.positions, List.length_append, List.length_map] at h₃
  rw [← G.far_eq q, Socket.bigA, q.match'.level, G.farA] at h₄
  exact ⟨h₁, size, h₂, (Nat.le_add_right _ _).trans h₄, by omega⟩

end Gate
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Gate

open Finset Motion Stage
open scoped Classical
variable {F J L K N : Type} [Field F] [Fintype F] {r t : ℕ} {p : Params} {m : Job F r t J L K N}

variable (G : Gate m)

def nearSet (_ : Gate m) := fresh m.A
def farSet (P : ℕ) := powered P (fresh G.C)

def root (P : ℕ) (i : G.farSet P) : F := (mem_image.mp i.property).choose

abbrev indices (P : ℕ) (j : ℤ) := Hop P ((G.level + m.x.a + G.na) / 2) G.level m.x.a j G.nearSet (G.farSet P)

variable (d l : ℕ) [ExpChar F d] (hP : p.P = d ^ l) (hF : p.M * (2 * p.D + 1) < Fintype.card F)
  (j : ℤ) (hj : m.threshold p ≤ -j)

def path (q : Task m p) : Passage p.P q.mover where
  z := G.z
  y := G.y
  A := powered p.P m.A
  B := m.B
  C := powered p.P G.C
  U := G.nearSet
  V := G.farSet p.P
  root := G.root p.P
  hroot i := (mem_image.mp i.property).choose_spec.2
  hz := mem_image_of_mem _ (by rw [← q.sites, ← G.near_eq q, Socket.sites]; exact mem_insert_self ..)
  hy := mem_image_of_mem _ (by unfold C; rw [← q.match'.sites, ← G.far_eq q, Socket.sites]; exact mem_insert_self ..)
  hb := by
    rw [← q.inserts]
    exact disjoint_right.mp (q.rest.disjoint (q.move.distinct q.valid).1)
      (q.rest.mem_seams (G.near_eq q ▸ (G.near q).mem (q.R.edge G.i) G.z))
  hu := by rw [hP, powered_iff, ← q.sites]; exact (q.move.distinct q.valid).2
  hu' := by rw [← q.inserts]; exact fun e => (q.move.distinct q.valid).2 (q.rest.inserts_sub e)
  hU := disjoint_left.mpr (fun _ h e => (mem_sdiff.mp h).2 (mem_union_left _ e))
  hV := disjoint_left.mpr (by
    intro x hx he
    obtain ⟨y, hy, rfl⟩ := mem_image.mp hx
    rw [hP, powered_iff] at he
    exact (mem_sdiff.mp hy).2 he)
  e := G.level
  a := G.na
  b := G.nb
  c := G.fa
  sizeU := by
    obtain ⟨hA, _, h, _, _⟩ := G.room q
    have hB := (card_le_card (show m.B ⊆ m.A from subset_union_left)).trans hA
    exact (Nat.mul_le_mul hB (by change (m.x.b + G.nb) / 2 ≤ _; omega)).trans_lt (fresh_size hA hF)
  sizeV := by
    obtain ⟨_, hC, h, h', _⟩ := G.room q
    have hs : (G.farSet p.P).card = (fresh G.C).card := by
      rw [farSet, powered, hP, card_image_of_injective _ (power_injective d l)]
    rw [hs]
    refine (Nat.mul_le_mul (card_image_le.trans hC) ?_).trans_lt (fresh_size hC hF)
    change (G.level + m.x.a + G.fa) / 2 ≤ _
    omega
  H := p.H
  j := j
  low := hj

theorem fits (q : Task m p) :
    (G.path d l hP hF j hj q).Fits (G.near q).base (G.far q).base q.s.scene.level := by
  refine ⟨?_, ⟨(G.far q).base.inserts, ?_⟩, G.nearA q, G.nearB q, G.farA q⟩
  · have he := G.near_eq q
    have hs : m.A = insert G.z (G.near q).base.sites := by rw [← q.sites, ← he, Socket.sites]
    have hn := (G.near q).avoids _ _ (by rw [he]; exact (q.move.distinct q.valid).1)
    change Cell.Fixed p.P _ ((powered p.P m.A).erase (G.z ^ p.P)) m.B
    rw [hP]
    exact (G.near q).base.fixed_erase d l _ hn _ _ (by rw [hs]; exact subset_insert ..)
      (by rw [← q.inserts, ← he]; rfl)
  · have he := G.far_eq q
    have hs : G.C = insert G.y (G.far q).base.sites := by unfold C; rw [← q.match'.sites, ← he, Socket.sites]
    have hn := (G.far q).avoids _ _ (he.symm ▸ q.valid.distinct (q.R.vertex G.w))
    change Cell.Fixed p.P _ ((powered p.P G.C).erase (G.y ^ p.P)) _
    rw [hP]
    exact (G.far q).base.fixed_erase d l _ hn _ _ (by rw [hs]; exact subset_insert ..) Subset.rfl

theorem uniform (q v : Task m p) (i : G.indices p.P j) :
    (G.path d l hP hF j hj q).signed q.s.scene.level (G.near q) (G.far q) d l hP i =
      (G.path d l hP hF j hj v).signed v.s.scene.level (G.near v) (G.far v) d l hP i := by
  have left (q : Task m p) (e k : ℕ) : (G.near q).sign q.s.scene.level e k =
      (-1 : F) ^ ((k + eA m.tail + portWeight m.a.level G.left₁) * e) := by
    simp only [Socket.sign, near, match_a q.rows.2, q.match'.portWeight]
  have right (q : Task m p) (e k : ℕ) : (G.far q).sign q.s.scene.level e k =
      (-1 : F) ^ ((k + eA (m.a.rows G.w) + portWeight m.a.level G.right₁) * e) := by
    simp only [Socket.sign, far, match_a (q.match'.rows G.w), q.match'.portWeight]
  simp only [Passage.signed, left, right]
  rcases p with ⟨P, g, H, U, M, D⟩
  change P = d ^ l at hP
  subst P
  rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local.Gate
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local

open Finset Function Stage
open scoped Classical
variable {F J L K N V E T X : Type} [Field F] [Fintype V] [Fintype E] {r t : ℕ}
  {p : Params} {a : Record F r t J L K N} {s : Stage F r t T V E X}
  {R : Reference J L N V E T X} {β : V ⊕ ℕ → K}

def rotSign (ls : List (Entry F r t K N)) (u : Entry F r t K N) : F :=
  (-1) ^ (eA ls * u.a + eB ls * u.b)

theorem Matches.rotate (h : Matches R β s a) (valid : s.Valid p.U) (j : J)
    (l rest : List s.St) (u : s.St) (ls ts : List (Entry F r t K N)) (v : Entry F r t K N)
    (here : (s.scene.cell (R.vertex j)).stations = l ++ u :: rest)
    (hl : List.Forall₂ (Represents R β s.hidden) l ls)
    (ht : List.Forall₂ (Represents R β s.hidden) rest ts) (hu : Represents R β s.hidden u v) :
    let s' := s.reord (R.vertex j) l [u] rest
    Update p.P p.g p.H p.U R β β s s' (a.edit j (v :: (ls ++ ts))) [] ∧
      ∀ f : Test F r t, Signed f → s.observe p.P (R.vertex j) f =
        fun x => rotSign ls v * s'.observe p.P (R.vertex j) f x := by
  intro s'
  have perm : (s.scene.cell (R.vertex j)).stations.Perm ([u] ++ l ++ rest) := by
    rw [here]
    exact List.perm_middle
  refine ⟨⟨.single (.perm _ _ _ perm), valid.perm _ _ perm, ?_, Outside.put _ (Set.mem_range_self j) _⟩, ?_⟩
  · exact h.edit j ⟨(s.scene.cell (R.vertex j)).ports, u :: (l ++ rest)⟩ _ rfl (.cons hu (List.rel_append hl ht)) s.expired
  · intro f hf
    have e := s.scene.rotate (P := p.P) (R.vertex j) f hf l [u] rest (by simpa using here)
    have ha : sumA [u] = v.a := by simp [sumA, hu.left]
    have hb : sumB [u] = v.b := by simp [sumB, hu.right]
    rw [match_a hl, match_b hl, ha, hb] at e
    funext x
    unfold observe
    rw [funext e, trace_mul]
    rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
open scoped Classical
variable {F J L K N : Type} [Field F] {r t : ℕ} {m : Job F r t J L K N} {p : Params} {ν : ℕ → K}

def Script.Resumes (f : Script F r t J L K N) (p : Params) (a : Record F r t J L K N) (v : J) : Prop :=
  ∀ (w : World p a) (c : w.s.Ct) (u : w.s.St), w.s.scene.cell (w.R.vertex v) = c.insert u →
    (∀ z ∈ c.stations, idle w.allowed (w.R.vertex v) z) →
    (∀ k, k ≠ w.R.vertex v → ∀ z ∈ (w.s.scene.cell k).stations, idle w.allowed k z) →
    f.Executes p.P p.g p.H p.U w.R w.β w.s w.allowed (w.s.value p.P)

theorem Job.Subtasks.resume (rec : m.Subtasks p ν) (a : Record F r t J L K N) (v : J)
    (x : Entry F r t K N) (xs : List (Entry F r t K N)) (n : ℕ)
    (row : a.rows v = x::xs) (role : x.role = .active n ∨ x.role = .collector) (hn : n ≤ p.U)
    (safe : Covers a.ports v (p.U - n)) (decr : (p.U - n) * (p.M + 1) + xs.length < m.fuel p) :
    ∃ f : Script F r t J L K N, f.Ordered ν n p.U ∧
      Fintype.card f.I ≤ p.limit F ^ (m.fuel p - 1) ∧ f.Resumes p a v := by
  rcases role with ha|hc
  · let j : Job F r t J L K N := ⟨a, v, x, xs, n, row, ha⟩
    obtain ⟨f, hf, hc, he⟩ := rec j decr hn safe
    have hd : j.fuel p ≤ m.fuel p - 1 := Nat.le_pred_of_lt decr
    exact ⟨f, hf, hc.trans (Nat.pow_le_pow_right (p.limit_pos F) hd), fun w c u hv h₁ h₂ => he ⟨w, c, u, hv, h₁, h₂⟩⟩
  refine ⟨Script.pure a, Script.ordered_pure _ hn, by rw [Script.card_pure]; exact pow_pos (p.limit_pos F) _, fun w c u hv h₁ h₂ => ?_⟩
  have h := w.match'.rows v
  rw [hv, row] at h
  have hrole := (List.forall₂_cons.mp h).1.role.trans hc
  have closed : Calm w.s ∧ pending w.s ⊆ w.allowed := by
    apply idle_done
    intro i z hz
    by_cases e : i = w.R.vertex v
    · subst i; rw [hv] at hz
      rcases List.mem_cons.mp hz with rfl|hz
      · simp [idle, hrole, Role.clock]
      · exact h₁ z hz
    · exact h₂ i e z hz
  exact Script.executes_pure (.refl w.match' w.valid) closed.1 closed.2

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Local
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

private def side {α : Type} (b : Bool) (xs : List (Bool × α)) : List α :=
  (xs.filter (fun r => r.1 == b)).map Prod.snd

private def paired {α : Type} : List (Bool × α) → Prop
  | [] => True
  | [_] => False
  | x :: y :: xs => x.1 ≠ y.1 ∧ x.2 = y.2 ∧ paired xs

private theorem paired_iff {α : Type} [LinearOrder α] (xs : List (Bool × α))
    (hs : xs.Pairwise (fun i j => i.2 ≤ j.2)) (hn : (side false xs).Nodup) :
    paired xs ↔ (side false xs).Perm (side true xs) := by
  induction xs using List.twoStepInduction with
  | nil => simp [paired, side]
  | singleton x => obtain ⟨_ | _, _⟩ := x <;> simp [paired, side]
  | cons_cons x y xs ih _ =>
    obtain ⟨hx, hys⟩ := List.pairwise_cons.mp hs
    obtain ⟨hy, hxs⟩ := List.pairwise_cons.mp hys
    have mate (h : (side false (x::y::xs)).Perm (side true (x::y::xs))) :
        x.1 ≠ y.1 ∧ x.2 = y.2 := by
      have hn' : (side x.1 (x::y::xs)).Nodup := by
        cases x.1
        · exact hn
        · exact h.nodup hn
      have hp : (side x.1 (x::y::xs)).Perm (side (!x.1) (x::y::xs)) := by
        cases x.1
        · exact h
        · exact h.symm
      have hm := hp.subset (show x.2 ∈ side x.1 (x::y::xs) by simp [side])
      have hmy : x.2 ∈ side (!x.1) (y::xs) := by simpa [side] using hm
      obtain ⟨z, hz, he⟩ := List.mem_map.mp hmy
      have ey : x.2 = y.2 := by
        apply le_antisymm (hx y (by simp))
        rw [← he]
        rcases List.mem_cons.mp (List.mem_filter.mp hz).1 with rfl | h
        · exact le_rfl
        · exact hy _ h
      refine ⟨fun e => ?_, ey⟩
      simp [side, e, ey] at hn'
    by_cases good : x.1 ≠ y.1 ∧ x.2 = y.2
    · have drop (b : Bool) : side b (x::y::xs) = x.2 :: side b xs := by
        obtain ⟨p, u⟩ := x
        obtain ⟨q, v⟩ := y
        cases p <;> cases q <;> cases b <;> simp_all [side]
      rw [drop] at hn
      simp only [paired, good.1, good.2, ne_eq, not_false_eq_true, true_and, drop, List.perm_cons]
      exact ih hxs (List.nodup_cons.mp hn).2
    · exact iff_of_false (fun h => good ⟨h.1, h.2.1⟩) (fun h => good (mate h))

private abbrev recWire (n : ℕ) := word (n + 1)
private abbrev pairState (n : ℕ) := word (n + 3)

private def pairStep (n : ℕ) (s : Val (pairState n)) (r : Val (recWire n)) :
    Val (pairState n) :=
  (s.1 && (!s.2.1 || (decide (s.2.2.1 ≠ r.1) && decide (s.2.2.2 = r.2))), !s.2.1, r)

private def slotStep (n : ℕ) (s : Val (pairState n)) (r : Val (slot (recWire n))) :
    Val (pairState n) := if r.1 then s else pairStep n s r.2

private def finish (n : ℕ) (s : Val (pairState n)) : Bool := s.1 && !s.2.1

private theorem skip_empty (n : ℕ) (xs : List (Val (slot (recWire n)))) (s : Val (pairState n)) :
    xs.foldl (slotStep n) s = (real xs).foldl (pairStep n) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨b, r⟩ := x
    cases b <;> simp [slotStep, real, ih]

private theorem check_pairs (n : ℕ) (xs : List (Val (recWire n))) (ok : Bool)
    (last : Val (recWire n)) :
    finish n (xs.foldl (pairStep n) (ok, false, last)) = true ↔ ok = true ∧ paired xs := by
  induction xs using List.twoStepInduction generalizing ok last with
  | nil => simp [finish, paired]
  | singleton x => simp [finish, pairStep, paired]
  | cons_cons x y xs ih _ =>
    simp [pairStep, paired, Bool.and_eq_true, ih, and_assoc]

variable (F : Type) [Field F]

private theorem slot_net (n : ℕ) :
    DNet F (.pair (pairState n) (slot (recWire n))) (pairState n)
      (fun x => slotStep n x.1 x.2) (500 * (n + 1)) := by
  have old := DNet.fst F (pairState n) (slot (recWire n))
  have next := DNet.snd F (pairState n) (slot (recWire n))
  have ok := old.comp (DNet.fst F .bit (word (n + 2)))
  have prev := old.comp (DNet.snd F .bit (word (n + 2)))
  have wait := (prev.comp (DNet.fst F .bit (recWire n))).comp
    (DNet.table F .bit .bit (fun b => !b) (by decide))
  have blank := next.comp (DNet.fst F .bit (recWire n))
  have x := prev.comp (DNet.snd F .bit (recWire n))
  have y := next.comp (DNet.snd F .bit (recWire n))
  have both := DNet.table F (.pair .bit .bit) .bit (fun p => p.1 && p.2) (by decide)
  have either := DNet.table F (.pair .bit .bit) .bit (fun p => p.1 || p.2) (by decide)
  have diff := DNet.table F (.pair .bit .bit) .bit (fun p => decide (p.1 ≠ p.2)) (by decide)
  have test := (((diff.par (Lookup.eq_net F n)).pre (.middle .bit (word n) .bit (word n))).comp both)
  have matchRow := (x.pair y).comp test
  have step := ((ok.pair ((wait.pair matchRow).comp either)).comp both).pair (wait.pair y)
  have h := ((old.pair step).pair blank).comp (selectWord F (n + 3))
  exact h.mono (by simp only [wd, wd_word]; omega)

private def checked (n l : ℕ) (x : Val (tree l (slot (recWire n)))) : Bool :=
  finish n ((flatten l x).foldl (slotStep n) (true, false, Lookup.zero _))

private theorem check_net (n l : ℕ) :
    DNet F (tree l (slot (recWire n))) .bit (checked n l) (1000 * 2 ^ l * (n + 1)) := by
  have seed := ((Lookup.const_net F (pairState n) (true, false, Lookup.zero _)).par
    (DNet.id F (tree l (slot (recWire n))))).pre ((Rewire.unit' _).comp (.swap _ _))
  have done := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && !x.2) (by decide)
  have readout := ((DNet.id F .bit).par (DNet.fst F .bit (recWire n))).comp done
  have net := (seed.comp (Lookup.fold_net F (slot_net F n) l)).comp readout
  apply net.mono
  simp only [wd_tree, wd, wd_word]
  have h : 1 ≤ 2 ^ l := Nat.one_le_pow _ _ (by decide)
  nlinarith [Nat.mul_le_mul_right n h]

private def blanks (n : ℕ) : (l : ℕ) → Val (tree l (slot (recWire n)))
  | 0 => (true, Lookup.zero _)
  | l + 1 => (blanks n l, blanks n l)

private theorem blanks_empty (n l : ℕ) : real (flatten l (blanks n l)) = [] := by
  induction l with
  | zero => rfl
  | succ l ih =>
    simp only [blanks, flatten, real, List.filter_append, List.map_append] at *
    rw [ih, List.nil_append]

private def mark {a : Wire} {n : ℕ} (e : Val a → Val (word n)) (b : Bool) (x : Val a) :
    Val (slot (recWire n)) := (false, b, e x)

private abbrev addr (w : ℕ) := Tagged.row w (word w)

private def prepare (w : ℕ) (e : Val (addr w) → Val (word (2 * w)))
    (x : Val (Tagged.inputs w (word w))) : Val (tree (w + 2) (slot (recWire (2 * w)))) :=
  ((Tagged.mapRows (mark e false) w (Tagged.label w x.1), Tagged.mapRows (mark e true) w x.2),
    blanks _ _)

private theorem prepared {w : ℕ} (e : Val (addr w) → Val (word (2 * w)))
    (x : Val (Tagged.inputs w (word w))) :
    real (flatten (w + 2) (prepare w e x)) =
      (flatten w (Tagged.label w x.1)).map (fun u => (false, e u)) ++
      (flatten w x.2).map (fun u => (true, e u)) := by
  have hm (b : Bool) (xs : List (Val (addr w))) :
      real (xs.map (mark e b)) = xs.map (fun u => (b, e u)) := by
    induction xs with
    | nil => rfl
    | cons y ys ih => simpa [real, mark] using congrArg (List.cons (b, e y)) ih
  have ha (xs ys : List (Val (slot (recWire (2 * w))))) :
      real (xs ++ ys) = real xs ++ real ys := by simp [real]
  simp only [prepare, blanks, flatten, Tagged.flatten_mapRows, ha, hm]
  rw [blanks_empty (2 * w) w, List.nil_append, List.append_nil]

private theorem prepare_net {w : ℕ} {e : Val (addr w) → Val (word (2 * w))}
    (he : Rewire (addr w) (word (2 * w)) e) :
    DNet F (Tagged.inputs w (word w)) (tree (w + 2) (slot (recWire (2 * w))))
      (prepare w e) (100 * 2 ^ w * (w + 1)) := by
  have hm (b : Bool) : DNet F (addr w) (slot (recWire (2 * w))) (mark e b)
      (2 + wd (addr w)) := by
    have flag := Lookup.const_net F (.pair .bit .bit) (false, b)
    exact (((flag.par ((DNet.id F _).post he)).pre
      ((Rewire.unit' _).comp (.swap _ _))).post (.assoc _ _ _))
  have h₁ := (Tagged.label_net F w (word w)).comp (Tagged.mapRows_net (hm false) w)
  have h₂ := Tagged.mapRows_net (hm true) w
  have padding := Lookup.const_net F _ (blanks (2 * w) (w + 1))
  apply (((h₁.par h₂).par padding).pre (.unit' _)).mono
  simp only [wd_tree, wd_word, wd]
  ring_nf
  omega

private theorem check_spec {w : ℕ} {e : Val (addr w) → Val (word (2 * w))}
    (he : Function.Injective e) (x : Val (Tagged.inputs w (word w)))
    (y : Val (tree (w + 2) (slot (recWire (2 * w)))))
    (hp : (real (flatten (w + 2) y)).Perm (real (flatten (w + 2) (prepare w e x))))
    (hs : (real (flatten (w + 2) y)).Pairwise (fun i j => (wordOrder (2 * w)).le i.2 j.2)) :
    checked (2 * w) (w + 2) y = true ↔ (flatten w x.2).Perm (flatten w (Tagged.label w x.1)) := by
  let ys := real (flatten (w + 2) y)
  have hm (b : Bool) : (side b ys).Perm (side b (real (flatten (w + 2) (prepare w e x)))) :=
    (hp.filter _).map _
  rw [prepared e x] at hm
  have hl : (side false ys).Perm ((flatten w (Tagged.label w x.1)).map e) := by
    simpa [side, List.filter_map, Function.comp_def] using hm false
  have hr : (side true ys).Perm ((flatten w x.2).map e) := by
    simpa [side, List.filter_map, Function.comp_def] using hm true
  have hn := hl.symm.nodup ((Tagged.label_nodup w x.1).map he)
  rw [checked, skip_empty, check_pairs, eq_self_iff_true, true_and, paired_iff _ hs hn]
  exact ⟨fun h => (List.map_perm_map_iff he).mp (hr.symm.trans (h.symm.trans hl)),
    fun h => hl.trans ((h.symm.map e).trans hr.symm)⟩

theorem tag_of_sort {F : Type} [Field F] {w m : ℕ}
    {sort : Val (tree (w + 2) (slot (word (2 * w + 1)))) → Val (tree (w + 2) (slot (word (2 * w + 1))))}
    (h : DNet F (tree (w + 2) (slot (word (2 * w + 1)))) (tree (w + 2) (slot (word (2 * w + 1)))) sort m)
    (hs : ∀ x, (real (flatten (w + 2) x)).length ≤ 2 ^ (w + 1) →
      (real (flatten (w + 2) (sort x))).Perm (real (flatten (w + 2) x)) ∧
      (real (flatten (w + 2) (sort x))).Pairwise (fun i j => (wordOrder (2 * w)).le i.2 j.2)) :
    ∃ v ≤ m + 100000 * 2 ^ w * (w + 1), Net F (Tagged.inputs w (word w)) .unit
      (Tagged.tag F w (word w)) v := by
  obtain ⟨e, he, hinj⟩ := Rewire.exists_of_width (a := addr w) (b := word (2 * w))
    (by simp [wd, two_mul])
  have good (x : Val (Tagged.inputs w (word w))) :
      checked (2 * w) (w + 2) (sort (prepare w e x)) = true ↔
        (flatten w x.2).Perm (flatten w (Tagged.label w x.1)) := by
    obtain ⟨hp, ho⟩ := hs (prepare w e x) (by
      rw [prepared e x]
      rw [List.length_append, List.length_map, List.length_map, Tagged.length_flatten,
        Tagged.length_flatten, pow_succ]
      omega)
    exact check_spec hinj x _ hp ho
  obtain ⟨v, hv, net⟩ := ((prepare_net F he).comp h).comp (check_net F (2 * w) (w + 2))
  have pin := Net.table (F := F) .bit .unit (fun b _ => if b then 1 else 0) (by decide)
  refine ⟨v + 1, ?_, ?_⟩
  · have hpos : 0 < 2 ^ w := by positivity
    rw [pow_add] at hv
    ring_nf at hv ⊢
    omega
  · convert net.comp pin using 1
    funext x _
    simp only [Tagged.tag, Tagged.permuted, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, good]

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

private theorem split_word (n s : ℕ) :
    ∃ f : Val (word (n + s)) → Val (.pair (word s) (word n)),
      Rewire (word (n + s)) (.pair (word s) (word n)) f ∧
      ∀ x y, x ≤ y ↔ (f x).1 < (f y).1 ∨ (f x).1 = (f y).1 ∧ (f x).2 ≤ (f y).2 := by
  induction s with
  | zero =>
    refine ⟨_, (Rewire.unit' _).comp (.swap _ _), ?_⟩
    intro x y
    simp
  | succ s ih =>
    obtain ⟨f, hf, ho⟩ := ih
    refine ⟨_, ((Rewire.id .bit).par hf).comp (.assoc' _ _ _), ?_⟩
    rintro ⟨b, x⟩ ⟨c, y⟩
    change toLex (b, x) ≤ toLex (c, y) ↔
      toLex (b, (f x).1) < toLex (c, (f y).1) ∨
        (b, (f x).1) = (c, (f y).1) ∧ (f x).2 ≤ (f y).2
    rw [Prod.Lex.toLex_le_toLex, Prod.Lex.toLex_lt_toLex, Prod.mk.injEq, ho]
    tauto

private theorem combine {α : Type} {s n : ℕ} {d : α → Val (word s)}
    {low : α → Val (word n)} {xs ys : List α} (hs : Stable d xs ys)
    (hl : xs.Pairwise (fun x y => low x ≤ low y)) :
    ys.Pairwise (fun x y => d x < d y ∨ d x = d y ∧ low x ≤ low y) := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj hij
  rcases (List.pairwise_iff_getElem.mp hs.2.1 i j hi hj hij).lt_or_eq with h | h
  · exact .inl h
  · refine .inr ⟨h, ?_⟩
    have hk := hl.filter (fun x => d x = d ys[j])
    rw [← hs.2.2] at hk
    exact List.pairwise_iff_getElem.mp (List.pairwise_filter.mp hk) i j hi hj hij
      (decide_eq_true h) (decide_eq_true rfl)

variable {F : Type} [Field F] {a : Wire} {n s : ℕ}

private theorem pad_key {p : ℕ} (hp : n ≤ p) (f : Val a → Val (word n))
    (hf : DNet F a (word n) f (wd a)) :
    ∃ g : Val a → Val (word p), DNet F a (word p) g (wd a + p) ∧
      ∀ x y, g x ≤ g y → f x ≤ f y := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hp
  obtain ⟨u, hu, ho⟩ := split_word n j
  obtain ⟨v, hv, hi⟩ := hu.inverse
  have hz := Tagged.literal_net F (word j) (Lookup.zero j)
  have net := ((hz.par hf).pre ((Rewire.unit' a).comp (.swap _ _))).post hv
  refine ⟨_, net.mono (by simp only [wd_word]; omega), ?_⟩
  intro x y h
  have huv (z) : u (v z) = z := (hi _ _).mpr rfl
  rw [ho, huv, huv] at h
  exact (h.resolve_left (lt_irrefl _)).2

theorem radix (F : Type) [Field F] (a : Wire) (h s M : ℕ) (hs : 0 < s)
    (H : ∀ d : Val a → Val (word s), DNet F a (word s) d (100 * (1 + wd a + s)) →
      ∃ f, DNet F (tree h (slot a)) (tree h (slot a)) f M ∧
        ∀ x, 2 * (real (flatten h x)).length ≤ 2 ^ h →
          Stable d (real (flatten h x)) (real (flatten h (f x))))
    {n : ℕ} (hn : n ≤ wd a) (f : Val a → Val (word n)) (hf : DNet F a (word n) f (wd a)) :
    ∃ g, DNet F (tree h (slot a)) (tree h (slot a)) g ((n / s + 1) * M + 2 ^ h * (1 + wd a)) ∧
      ∀ x, 2 * (real (flatten h x)).length ≤ 2 ^ h →
        (real (flatten h (g x))).Perm (real (flatten h x)) ∧
        (real (flatten h (g x))).Pairwise (fun i j => (wordOrder n).le (f i) (f j)) := by
  let A := tree h (slot a)
  have aux (k : ℕ) (b : Wire) (hw : wd b + s * k ≤ wd a + s)
      (q : Val a → Val (.pair b (word (s * k))))
      (hq : DNet F a (.pair b (word (s * k))) q (2 * wd a + s)) :
      ∃ g, DNet F A A g (k * M + wd A) ∧
        ∀ x, 2 * (real (flatten h x)).length ≤ 2 ^ h →
          (real (flatten h (g x))).Perm (real (flatten h x)) ∧
          (real (flatten h (g x))).Pairwise (fun i j => (q i).2 ≤ (q j).2) := by
    induction k generalizing b with
    | zero =>
      refine ⟨_, (DNet.id F A).mono (by simp), fun x _ => ⟨.refl _, ?_⟩⟩
      exact List.pairwise_iff_getElem.mpr fun _ _ _ _ _ => (wordOrder 0).le_refl ()
    | succ k ih =>
      obtain ⟨u, hu, ho⟩ := split_word (s * k) s
      have key := hq.post ((Rewire.id b).par hu)
      have low := key.post (.assoc' _ _ _)
      obtain ⟨g, hg, ok⟩ := ih (.pair b (word s))
        (by simp only [wd, wd_word, Nat.mul_succ] at hw ⊢; omega) _ low
      have high := (key.comp (DNet.snd F b _)).comp (DNet.fst F (word s) (word (s * k)))
      obtain ⟨z, hz, ok'⟩ := H (fun x => (u (q x).2).1)
        (high.mono (by simp only [wd, wd_word, Nat.mul_succ] at hw ⊢; omega))
      refine ⟨_, (hg.comp hz).mono (by rw [Nat.succ_mul]; omega), fun x hx => ?_⟩
      obtain ⟨hp, hl⟩ := ok x hx
      have hst := ok' (g x) (by rwa [hp.length_eq])
      refine ⟨hst.1.trans hp, ?_⟩
      exact (combine hst hl).imp fun e => (ho _ _).mpr e
  have hw : s * (n / s + 1) ≤ wd a + s := by
    rw [Nat.mul_succ, Nat.mul_comm s]
    exact Nat.add_le_add_right ((Nat.div_mul_le_self n s).trans hn) s
  obtain ⟨key, hkey, ho⟩ := pad_key (Nat.lt_mul_div_succ n hs).le f hf
  have net := hkey.post ((Rewire.unit' _).comp (.swap _ _))
  obtain ⟨g, hg, ok⟩ := aux (n / s + 1) .unit (by simpa [wd] using hw) _ (net.mono (by omega))
  refine ⟨g, by simpa only [A, wd_tree, wd] using hg, fun x hx => ?_⟩
  obtain ⟨hp, hl⟩ := ok x hx
  exact ⟨hp, hl.imp (fun e => ho _ _ e)⟩

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix
open Tagged

variable {F : Type} [Field F] {a b c : Wire} {m w : ℕ}

private theorem common_input {k : Val (.pair a b) → Val .unit → F}
    (h : Net F (.pair a b) .unit k m) :
    ∃ v ≤ wd a + 2 * m, Net F (.pair a (.pair b b)) .unit
      (fun x z => k (x.1, x.2.1) z * k (x.1, x.2.2) z) v := by
  obtain ⟨u, hu, dup⟩ := DNet.dup F a
  have both := ((h.par h).pre (.middle a a b b)).post (.unit' _)
  have rin := (Rewire.assoc a (.pair b b) (.pair a a)).comp
    ((Rewire.id a).par (.swap _ _))
  have net := (((dup.par both).pre rin).post (.swap _ _)).trace
  refine ⟨u + (m + m), by omega, ?_⟩
  simpa only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true] using net

private theorem map_map (f : Val a → Val b) (g : Val b → Val c) (w : ℕ)
    (x : Val (tree w a)) : mapRows g w (mapRows f w x) = mapRows (fun y => g (f y)) w x := by
  induction w with
  | zero => rfl
  | succ w ih => exact Prod.ext (ih _) (ih _)

private theorem separate (w : ℕ) (a b : Wire) :
    Rewire (tree w (.pair a b)) (.pair (tree w a) (tree w b))
      (fun x => (mapRows (a := .pair a b) Prod.fst w x, mapRows (a := .pair a b) Prod.snd w x)) := by
  induction w with
  | zero => exact .id _
  | succ w ih => exact (ih.par ih).comp (.middle _ _ _ _)

private abbrev data (w : ℕ) (a : Wire) := Wire.pair (tree w a) (tree w a)
private abbrev tags (w : ℕ) := tree w (word w)

private def extract (w : ℕ) (a : Wire) (x : Val (inputs w a)) : Val (.pair (tags w) (data w a)) :=
  (mapRows (a := row w a) Prod.fst w x.2, x.1, mapRows (a := row w a) Prod.snd w x.2)

private theorem extract_wire (w : ℕ) (a : Wire) :
    Rewire (inputs w a) (.pair (tags w) (data w a)) (extract w a) :=
  ((Rewire.id _).par (separate w (word w) a)).comp <|
    (Rewire.assoc' _ _ _).comp <| ((Rewire.swap _ _).par (.id _)).comp (.assoc _ _ _)

private theorem extract_project (f : Val a → Val b) (w : ℕ) (x : Val (inputs w a)) :
    extract w b (project w f x) =
      ((extract w a x).1, mapRows f w (extract w a x).2.1, mapRows f w (extract w a x).2.2) := by
  simp only [extract, project, map_map, Prod.map, id_eq]

private theorem double (h : Net F (inputs w a) .unit (tag F w a) m) :
    ∃ v ≤ 2 ^ w * w + 2 * m, Net F (inputs w (.pair a a)) .unit (tag F w (.pair a a)) v := by
  obtain ⟨join, hj, he⟩ := (extract_wire w a).inverse
  obtain ⟨v, hv, net⟩ := common_input (h.pre hj)
  have sep := separate w a a
  have split := (sep.par sep).comp (.middle _ _ _ _)
  have hn := net.pre ((extract_wire w (.pair a a)).comp ((Rewire.id _).par split))
  refine ⟨v, by simpa [tags, wd_tree] using hv, ?_⟩
  convert hn using 1
  funext x y
  rw [tag_pair]
  congr 2 <;> exact (he _ _).mp (extract_project _ w x)

private theorem double_iter (h : Net F (inputs w a) .unit (tag F w a) m) (k : ℕ) :
    ∃ n, Net F (inputs w (tree k a)) .unit (tag F w (tree k a)) n ∧
      n + 2 ^ w * w ≤ 2 ^ k * (m + 2 ^ w * w) := by
  induction k with
  | zero => exact ⟨m, h, by simp⟩
  | succ k ih =>
    obtain ⟨v, hv, hc⟩ := ih
    obtain ⟨n, hn, g⟩ := double hv
    refine ⟨n, g, ?_⟩
    rw [pow_succ, mul_two, add_mul]
    omega

private theorem dyadic_cover {u v : ℕ} (hu : 1 ≤ u) (hv : u ≤ v) :
    ∃ k : ℕ, v ≤ 2 ^ k * u ∧ 2 ^ k * u ≤ 2 * v := by
  have hex : ∃ k : ℕ, v ≤ 2 ^ k * u :=
    ⟨v, (Nat.lt_two_pow_self.le).trans (by simpa using Nat.mul_le_mul_left (2 ^ v) hu)⟩
  refine ⟨Nat.find hex, Nat.find_spec hex, ?_⟩
  cases he : Nat.find hex with
  | zero => simpa using (show u ≤ 2 * v by omega)
  | succ k =>
    have h := Nat.find_min hex (show k < Nat.find hex by omega)
    rw [pow_succ, mul_two, add_mul]
    omega

theorem widen {u v : ℕ} (hw : 1 ≤ w) (hu : w ≤ u) (hv : u ≤ v) (ht : Tag F w u m) :
    ∃ n, Tag F w v n ∧ n * u ≤ 2 * v * m + 100 * 2 ^ w * v * u := by
  obtain ⟨k, h₁, h₂⟩ := dyadic_cover (hw.trans hu) hv
  obtain ⟨l, hl, hc⟩ := double_iter ht k
  obtain ⟨n, hn, net⟩ := tag_shrink (b := word v) (Batch.of_net hl 1)
    (by simpa only [wd_tree, wd_word] using h₁)
  refine ⟨n, ?_, ?_⟩
  · simpa only [power, mul_one, Tag] using (net.pre (.unit' _)).post (.unit' _)
  · simp only [wd_tree, wd_word, one_mul] at hn
    have hb : n ≤ 2 ^ k * m + 3 * 2 ^ w * (2 ^ k * u) := by
      have hw' := Nat.mul_le_mul_left (2 ^ k * 2 ^ w) hu
      ring_nf at hw' hn hc ⊢
      omega
    calc
      n * u ≤ (2 ^ k * m + 3 * 2 ^ w * (2 ^ k * u)) * u := Nat.mul_le_mul_right _ hb
      _ = (2 ^ k * u) * m + 3 * 2 ^ w * (2 ^ k * u) * u := by ring
      _ ≤ (2 * v) * m + 3 * 2 ^ w * (2 * v) * u := by gcongr
      _ ≤ _ := by ring_nf; omega

end OAI.LinearAlgebra.MatrixExponent.Radix
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Radix

variable {F : Type} [Field F]

private theorem bounded_heights (A N : ℕ) :
    ∃ B : ℕ, ∀ h < N, ∃ m ≤ B, Tag F h (h ^ A) m := by
  induction N with
  | zero => exact ⟨0, by simp⟩
  | succ N ih =>
    obtain ⟨B, hB⟩ := ih
    obtain ⟨m, hm, _⟩ := Net.dense _ _ (Tagged.tag F N (word (N ^ A)))
    refine ⟨B + m, fun h hh => ?_⟩
    rcases (Nat.lt_succ_iff.mp hh).eq_or_lt with rfl | hn
    · exact ⟨m, by omega, hm⟩
    · obtain ⟨k, hk, ht⟩ := hB h hn
      exact ⟨k, by omega, ht⟩

private theorem widen_bound {D ζ : ℝ} (hD : 204 ≤ D) (hζ : 0 < ζ)
    {h u v m : ℕ} (hh : 1 ≤ h) (hu : h ≤ u) (hv : u ≤ v) (ht : Tag F h u m)
    (hm : (m : ℝ) ≤ (1 + D / 4) * (2 : ℝ) ^ h * u * (h : ℝ) ^ ζ) :
    ∃ n, Tag F h v n ∧ (n : ℝ) ≤ D * (2 : ℝ) ^ h * v * (h : ℝ) ^ ζ := by
  obtain ⟨n, hn, hc⟩ := widen hh hu hv ht
  refine ⟨n, hn, le_of_mul_le_mul_right (a := (u : ℝ)) ?_ (by exact_mod_cast (show 0 < u by omega))⟩
  have hr := Real.one_le_rpow (by exact_mod_cast hh : 1 ≤ (h : ℝ)) hζ.le
  calc
    (n : ℝ) * u ≤ 2 * v * m + 100 * (2 : ℝ) ^ h * v * u := by exact_mod_cast hc
    _ ≤ 2 * v * ((1 + D / 4) * (2 : ℝ) ^ h * u * (h : ℝ) ^ ζ) + 100 * (2 : ℝ) ^ h * v * u * (h : ℝ) ^ ζ := add_le_add (mul_le_mul_of_nonneg_left hm (by positivity))
        (le_mul_of_one_le_right (by positivity) hr)
    _ = (102 + D / 2) * ((2 : ℝ) ^ h * v * (h : ℝ) ^ ζ * u) := by ring
    _ ≤ D * ((2 : ℝ) ^ h * v * (h : ℝ) ^ ζ * u) := by gcongr; linarith
    _ = _ := by ring

theorem wide_of_protocol (prot : Protocol F) : WideTag F := by
  intro ζ hζ
  obtain ⟨C, hC, prop⟩ := prot
  let τ := ((4 * C)⁻¹) ^ ζ⁻¹
  have ht : 0 < τ := by unfold τ; positivity
  have ht' : τ < 1 := Real.rpow_lt_one (by positivity) (inv_lt_one_of_one_lt₀ (by linarith))
    (inv_pos.mpr hζ)
  have hct : C * τ ^ ζ = 1 / 4 := by
    unfold τ
    rw [Real.rpow_inv_rpow (by positivity) hζ.ne']
    field_simp
  obtain ⟨Y, hY, J, rec⟩ := prop τ ht
  obtain ⟨a, ha⟩ := exists_pow_lt_of_lt_one hY ht'
  let A := a + J + 2
  have hA : 2 ≤ A := by omega
  have hratio : τ ^ A ≤ Y := (pow_le_pow_of_le_one ht.le ht'.le (show a ≤ A by omega)).trans ha.le
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (rec A (by omega) ζ hζ)
  obtain ⟨B, hB⟩ := bounded_heights (F := F) A N
  let D : ℝ := 204 + 4 * B
  have hD : 204 ≤ D := by unfold D; linarith
  refine ⟨A, hA, D, ?_⟩
  intro h
  induction h using Nat.strong_induction_on with
  | ind h ih =>
    intro v hh hv
    have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
    have base : ∃ m, Tag F h (h ^ A) m ∧ (m : ℝ) ≤ (1 + D / 4) * (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ := by
      by_cases hsmall : h < N
      · obtain ⟨m, hm, hs⟩ := hB h hsmall
        refine ⟨m, hs, ?_⟩
        calc
          (m : ℝ) ≤ B := by exact_mod_cast hm
          _ ≤ (1 + D / 4) * 1 * 1 * 1 := by unfold D; linarith
          _ ≤ _ := by
            gcongr
            · exact one_le_pow₀ (by norm_num)
            · exact one_le_pow₀ hh'
            · exact Real.one_le_rpow hh' hζ.le
      obtain ⟨l, u, M, L, hl, hlt, hu, hsize, hM, make⟩ := hN h (le_of_not_gt hsmall)
      have hle : l < h := by
        exact_mod_cast hlt.trans_lt (mul_lt_of_lt_one_left (by linarith) ht')
      have hwide : l ^ A ≤ u := by
        have hp := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) l) hlt A
        rw [mul_pow] at hp
        exact_mod_cast hp.trans ((mul_le_mul_of_nonneg_right hratio (by positivity)).trans hu)
      obtain ⟨s, hs, hc⟩ := ih l hle u hl hwide
      obtain ⟨m, hm, htag⟩ := make s hs
      have hr : (l : ℝ) ^ ζ ≤ τ ^ ζ * (h : ℝ) ^ ζ := by
        rw [← Real.mul_rpow ht.le (by positivity)]
        exact Real.rpow_le_rpow (by positivity) hlt hζ.le
      have hcost : (L : ℝ) * s ≤ (D / 4) * (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ := by
        calc
          (L : ℝ) * s ≤ L * (D * (2 : ℝ) ^ l * u * (l : ℝ) ^ ζ) := mul_le_mul_of_nonneg_left hc (by positivity)
          _ = D * (L * (2 : ℝ) ^ l * u) * (l : ℝ) ^ ζ := by ring
          _ ≤ D * (C * (2 : ℝ) ^ h * (h : ℝ) ^ A) * (τ ^ ζ * (h : ℝ) ^ ζ) := by gcongr
          _ = D * (C * τ ^ ζ) * (2 : ℝ) ^ h * (h : ℝ) ^ A * (h : ℝ) ^ ζ := by ring
          _ = _ := by rw [hct]; ring
      refine ⟨m, htag, ?_⟩
      calc
        (m : ℝ) ≤ M + (L : ℝ) * s := by exact_mod_cast hm
        _ ≤ _ := by linarith only [hM, hcost]
    obtain ⟨m, htag, hm⟩ := base
    exact widen_bound hD hζ hh (Nat.le_pow (by omega)) hv htag (by simpa using hm)

end OAI.LinearAlgebra.MatrixExponent.Radix
end
end
