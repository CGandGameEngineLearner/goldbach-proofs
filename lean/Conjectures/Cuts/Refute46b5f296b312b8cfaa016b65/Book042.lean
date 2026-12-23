import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book034
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book035
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book037
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book040
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book041
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

abbrev Occupied := ↥(univ.image P.place)

def packets := (ordered_packets P.diagram r P.width).choose

theorem packets_succ : P.packets.Ordered := (ordered_packets P.diagram r P.width).choose_spec.1

theorem packets_numbered : P.packets.Numbered := (ordered_packets P.diagram r P.width).choose_spec.2

abbrev Edges := P.packets.E

def stationRank : P.diagram.V → ℕ := P.ranks.elim (fun _ => 0) Prod.fst
def hostRank : P.V → ℕ := P.ranks.elim (fun _ => 0) Prod.snd
def nodeRank (v : P.diagram.V) := Nat.pair (P.hostRank (P.place v).1) (P.stationRank v)

def packetRank (e : P.Edges) : ℕ :=
  if h : P.ranks.isSome ∧ 0 < r then
    let u := P.packets.bits.symm (e, ⟨0, h.2⟩)
    Nat.pair (P.nodeRank (P.packets.src e))
      (Nat.pair (P.nodeRank (P.packets.dst e)) (ordinal P.diagram u / r))
  else 0

def grid : Grid P.diagram.V P.Edges P.Occupied where
  stationRank := P.stationRank
  cellRank c := P.hostRank c.val.1
  packetRank := P.packetRank
  src := P.packets.src
  dst := P.packets.dst
  cell v := ⟨P.place v, mem_image_of_mem _ (mem_univ _)⟩

theorem station_place (v : P.diagram.V) : (P.grid.cell v).val = P.place v := rfl

theorem contact (hr : 0 < r) (e : P.Edges) :
    let q := P.place (P.grid.src e)
    let p := P.place (P.grid.dst e)
    p.2 = q.2 ∧ (p.1 = q.1 ∨ p.1 ∈ P.adj q.1) := by
  obtain ⟨i, hi⟩ := P.packets.bits.surjective (e, ⟨0, hr⟩)
  have hs := P.packets.left i
  have ht := P.packets.right i
  rw [hi] at hs ht
  simpa only [grid, hs, ht] using P.edge i

theorem uses_card (v : P.diagram.V) : r * (P.grid.uses v).card ≤ P.diagram.arity v := by
  let A := ↥(P.grid.uses v) × Fin r
  let bit (p : A) := P.packets.bits.symm (p.1.val, p.2)
  let endpoint (p : A) : P.diagram.End :=
    if P.grid.src p.1.val = v then .inl (.inr (bit p)) else .inr (.inr (bit p))
  have hv (p : A) : P.diagram.station (endpoint p) = v := by
    have hs := P.packets.left (bit p)
    have ht := P.packets.right (bit p)
    simp only [bit, Equiv.apply_symm_apply] at hs ht
    unfold endpoint
    split_ifs with he
    · exact hs.symm.trans he
    · exact ht.symm.trans ((mem_filter.mp p.1.property).2.resolve_left he)
  let f (p : A) : {e // P.diagram.station e = v} := ⟨endpoint p, hv p⟩
  have hi : Function.Injective f := by
    intro p q he
    have eq : endpoint p = endpoint q := congrArg Subtype.val he
    have hb : bit p = bit q := by unfold endpoint at eq; split_ifs at eq <;> simpa using eq
    obtain ⟨hp, hq⟩ := Prod.mk.inj (P.packets.bits.symm.injective hb)
    exact Prod.ext (Subtype.ext hp) hq
  simpa only [A, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin, P.diagram.degree,
    mul_comm] using Fintype.card_le_of_injective f hi

def unpack : (P.Edges → Fin r → Bool) ≃ (P.diagram.E → Bool) :=
  (Equiv.curry _ _ _).symm.trans (P.packets.bits.symm.arrowCongr (Equiv.refl _))

def weight (v : P.diagram.V) (p : Val x × Val y) (z : P.Edges → Fin r → Bool) :=
  P.diagram.vertex p.1 p.2 (P.unpack z) v

theorem local_weight : P.grid.LocalWeight P.weight := by
  intro v p s t he
  have hb (e : P.diagram.E) (h : P.diagram.source e = v ∨ P.diagram.target e = v) :
      P.unpack s e = P.unpack t e := by
    have hh : (P.packets.bits e).1 ∈ P.grid.uses v := by
      refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      simpa only [grid, P.packets.left, P.packets.right] using h
    exact congrFun (he _ hh) (P.packets.bits e).2
  unfold weight Diagram.vertex
  apply congrArg₂ (P.diagram.table v).2.2
  · apply congrArg (bits (P.diagram.table v).1).symm
    funext i
    cases eq : P.diagram.src ⟨v, i⟩ with
    | inl _ => rfl
    | inr e => exact hb e (.inl (congrArg Sigma.fst (P.diagram.src.symm_apply_eq.mpr eq.symm)))
  · apply congrArg (bits (P.diagram.table v).2.1).symm
    funext i
    cases eq : P.diagram.dst ⟨v, i⟩ with
    | inl _ => rfl
    | inr e => exact hb e (.inr (congrArg Sigma.fst (P.diagram.dst.symm_apply_eq.mpr eq.symm)))

variable [Field F] (K : Type) [Field K] [Algebra K F]

theorem sew (s : Val x) (t : Val y) :
    (∑ z : P.grid.State r, ∏ c, (P.grid.template K P.weight c).eval (s, t) (fun e => (z e).val)) =
      P.diagram.eval s t := by
  refine (P.grid.sew K P.weight P.local_weight (s, t)).trans ?_
  exact Equiv.sum_comp P.unpack (fun z => ∏ v, P.diagram.vertex s t z v)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input

open Finset Sphere Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h D T r g : ℕ} {W : ℝ}
  (P : Input F x y h D T r g W)

private theorem stations_eq (c : P.Occupied) :
    P.grid.stations c = univ.filter fun v => P.place v = c.val := by
  ext v
  simp only [Grid.stations, mem_filter_univ, Subtype.ext_iff, station_place]

theorem stations_bound (c : P.Occupied) : (P.grid.stations c).card ≤ 100 * D := by
  simpa only [P.stations_eq, Fintype.card_subtype] using P.count c.val

theorem ports_bound (hr : 0 < r) (c : P.Occupied) : (P.grid.ports c).card ≤ 2 * g := by
  let N (p : P.Occupied) := univ.filter fun q : P.Occupied =>
    q.val.2 = p.val.2 ∧ q.val.1 ∈ P.adj p.val.1
  have sym p q (hq : q ∈ N p) : p ∈ N q := by
    obtain ⟨_, hx, ha⟩ := mem_filter.mp hq
    exact mem_filter.mpr ⟨mem_univ _, hx.symm, P.sym _ _ ha⟩
  have adj e (hne : P.grid.cell (P.grid.src e) ≠ P.grid.cell (P.grid.dst e)) :
      P.grid.cell (P.grid.dst e) ∈ N (P.grid.cell (P.grid.src e)) := by
    obtain ⟨hx, he | he⟩ := P.contact hr e
    · exact (hne (Subtype.ext (Prod.ext he.symm hx.symm))).elim
    · exact mem_filter.mpr ⟨mem_univ _, hx, he⟩
  have le : (N c).card ≤ (P.adj c.val.1).card := by
    apply card_le_card_of_injOn (fun p : P.Occupied => p.val.1)
    · exact fun p hp => (mem_filter.mp hp).2.2
    · intro p hp q hq he
      exact Subtype.ext (Prod.ext he ((mem_filter.mp hp).2.1.trans (mem_filter.mp hq).2.1.symm))
  exact (P.grid.ports_bound N sym adj c).trans (Nat.mul_le_mul_left 2 (le.trans (P.degree _)))

private theorem sum_number {I : Type} {rank : I → ℕ} (s : Finset I) (f : I → ℕ) :
    (∑ i, f (Grid.number rank s i).val) = ∑ i ∈ s, f i := by
  rw [Equiv.sum_comp (Grid.number rank s) (fun a => f a.val), sum_coe_sort]

theorem grid_width (c : P.Occupied) :
    (∑ i, P.grid.width c i) * r ≤ 200 * D * T := by
  let a := ∑ v ∈ P.grid.stations c, (P.grid.uses v).card
  have H : ∑ i, P.grid.width c i ≤ 2 * a := by
    rw [Fin.sum_univ_add]
    simp only [Grid.width, Grid.mark_label, Grid.mark_seam, Grid.label, Grid.seam]
    rw [sum_number _ (fun v => (P.grid.uses v).card),
      sum_number _ (fun s => (P.grid.carries s).card)]
    exact (Nat.add_le_add_left (P.grid.carries_le_uses c) _).trans_eq (two_mul a).symm
  have ha : r * a ≤ ∑ v ∈ P.grid.stations c, P.diagram.arity v := by
    dsimp only [a]
    rw [mul_sum]
    exact sum_le_sum fun v _ => P.uses_card v
  have hm : (∑ v ∈ P.grid.stations c, P.diagram.arity v) ≤ 100 * D * T := by
    have hm : (∑ v ∈ P.grid.stations c, (P.diagram.arity v : ℝ)) ≤ 100 * (D : ℝ) * T := by
      refine le_trans ?_ (P.mass c.val)
      rw [stations_eq, sum_filter, push]
      apply sum_le_sum
      intro v _
      by_cases hv : P.place v = c.val <;> simp [hv]
    exact_mod_cast hm
  calc
    _ ≤ (2 * a) * r := Nat.mul_le_mul_right _ H
    _ = 2 * (r * a) := by ac_rfl
    _ ≤ 2 * (100 * D * T) := Nat.mul_le_mul_left _ (ha.trans hm)
    _ = _ := by ring

private theorem scale_energy {I : Type} [Fintype I] (m : I → ℕ) (r : ℕ) :
    (∑ i, (↑(r * (8 * (m i) ^ 2) : ℕ) : ℝ)) * r = 8 * ∑ i, ((m i : ℝ) * r) ^ 2 := by
  rw [sum_mul, mul_sum]
  apply sum_congr rfl
  intro i _
  push_cast
  ring

theorem grid_energy (hr : 0 < r) (c : P.Occupied) :
    (∑ i, (↑(r * (8 * (P.grid.width c i) ^ 2) : ℕ) : ℝ)) ≤ 8 * (200 * (D : ℝ) * T) ^ 2 / r := by
  apply (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr
  rw [scale_energy]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  apply le_trans (sum_sq_le_sq_sum_of_nonneg (fun i _ => by positivity))
  rw [← sum_mul]
  apply pow_le_pow_left₀ (by positivity)
  exact_mod_cast P.grid_width c

theorem station_energy (hr : 0 < r) :
    (∑ c, ∑ i : Fin (P.grid.stations c).card,
      (↑(r * (8 * (P.grid.width c (Fin.castAdd _ i)) ^ 2) : ℕ) : ℝ)) ≤ 8 * W * T / r := by
  let m (v : P.diagram.V) := (P.grid.uses v).card
  let cost (v : P.diagram.V) : ℝ := ↑(r * (8 * (m v) ^ 2) : ℕ)
  have he : (∑ c, ∑ i : Fin (P.grid.stations c).card, cost (P.grid.label c i)) =
      ∑ v, cost v := by
    rw [← Equiv.sum_comp P.grid.labelEquiv cost, Fintype.sum_sigma]
    rfl
  simp only [Grid.width, Grid.mark_label]
  change (∑ c, ∑ i, cost (P.grid.label c i)) ≤ _
  rw [he]
  apply (le_div_iff₀ (Nat.cast_pos.mpr hr)).mpr
  unfold cost
  rw [scale_energy, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  refine le_trans ?_ P.squares
  apply sum_le_sum
  intro v _
  apply pow_le_pow_left₀ (by positivity)
  rw [mul_comm]
  exact_mod_cast P.uses_card v

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)

def exposedBit (p : Val x × Val y) : slots x ⊕ slots y → Bool :=
  Sum.elim (bits x p.1) (bits y p.2)

theorem weight_exposed (v : P.diagram.V) (p q : Val x × Val y) (s : P.Edges → Fin (d * b) → Bool)
    (H : ∀ i, Packing.portEnd P.diagram i = v → exposedBit p i = exposedBit q i) :
    P.weight v p s = P.weight v q s := by
  unfold weight Diagram.vertex
  apply congrArg₂ (P.diagram.table v).2.2
  · apply congrArg (bits (P.diagram.table v).1).symm
    funext i
    cases eq : P.diagram.src ⟨v, i⟩ with
    | inr _ => rfl
    | inl j => exact H (.inl j) (congrArg Sigma.fst (P.diagram.src.symm_apply_eq.mpr eq.symm))
  · apply congrArg (bits (P.diagram.table v).2.1).symm
    funext i
    cases eq : P.diagram.dst ⟨v, i⟩ with
    | inr _ => rfl
    | inl j => exact H (.inr j) (congrArg Sigma.fst (P.diagram.dst.symm_apply_eq.mpr eq.symm))

variable [Field F] [Field K] [Algebra K F]

abbrev Kits (K : Type) [Field K] [Algebra K F] (m n : ℕ) (ε : ℝ) :=
  Template.Kits (P.grid.template K P.weight) m n ε

variable {L : Type} (p : P.Kits K m n ε) (tag : P.Occupied → Template.Name P.diagram.V n → L)

def initial (s : P.Occupied → Shape n b d) :
    Surface.Scene F (d * b) d L P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p) :=
  ⟨Template.cells p tag s, P.grid.energy (d * b)⟩

private theorem sum_instances {I J S : Type} [i : Fintype I] [j : Fintype J] [s : Fintype S]
    {i' : Fintype I} {j' : Fintype J} {s' : Fintype S} {f : I → J → F} {r : S → F}
    (h : (∑ x ∈ @univ I i', ∑ y ∈ @univ J j', f x y) = ∑ z ∈ @univ S s', r z) :
    (∑ x ∈ @univ I i, ∑ y ∈ @univ J j, f x y) = ∑ z ∈ @univ S s, r z := by
  rwa [Subsingleton.elim i' i, Subsingleton.elim j' j, Subsingleton.elim s' s] at h

theorem eval_initial (x' : Val x) (y' : Val y) :
    ∑ s, ∑ z, (P.initial p tag s).value m ((x', y'), z) = P.diagram.eval x' y' := by
  have he (i : P.Occupied) (j : Fin (P.grid.ports i).card) :
      P.grid.energy (d * b) (P.grid.seam i j) =
        (P.grid.template K P.weight i).level (Fin.natAdd _ j) := by
    exact congrArg (fun v : Finset P.Edges => (d * b) * (8 * v.card ^ 2)) (P.grid.mark_seam i j).symm
  have H := Template.eval_cells p tag (P.grid.energy (d * b)) he (x', y')
  refine Eq.trans ?_ (P.sew K x' y')
  exact sum_instances (I := P.Occupied → Shape n b d) (J := Template.Keys p) (S := P.grid.State (d * b)) H

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)

def tag (c : P.Occupied) : Template.Name P.diagram.V n → Tag P.Occupied P.diagram.V
  | .inl v => if P.mobile v then ⟨.active 0, none, ∅⟩ else ⟨.collector, some v, ∅⟩
  | .inr none => ⟨.collector, none, {Sum.inl c}⟩
  | .inr (some _) => ⟨.residue, none, {Sum.inl c}⟩

variable [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def plant : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p) where
  hidden := []
  scene := P.initial p P.tag s
  hits _ := 0
  expired := 0
  footprint c := {Sum.inl c}

theorem eval_plant (v : Val x) (w : Val y) :
    ∑ s, ∑ z, (P.plant p s).value m ((v, w), z) = P.diagram.eval v w :=
  P.eval_initial p P.tag v w

variable (c : P.Occupied)

theorem plant_stations : ((P.plant p s).scene.cell c).stations =
    Template.collectorAt p P.tag s c ::
      (List.ofFn (Template.auxAt p P.tag s c) ++ List.ofFn (Template.originalAt p P.tag c)) :=
  Template.cells_stations p P.tag s c

theorem plant_ports : ((P.plant p s).ports c).map Prod.fst = List.ofFn (P.grid.seam c) := by
  change ((Template.cells p P.tag s c).ports.map Prod.fst) = _
  rw [Template.cells_ports, List.map_ofFn]
  rfl

theorem plant_edges : (P.plant p s).edges c = P.grid.ports c := by
  change (((P.plant p s).ports c).map Prod.fst).toFinset = _
  rw [plant_ports]
  ext e
  rw [List.mem_toFinset, List.mem_ofFn]
  constructor
  · rintro ⟨i, rfl⟩
    exact (Grid.number P.grid.seamRank (P.grid.ports c) i).property
  · intro he
    exact P.grid.seam_installed c e (by simpa only [Grid.ports, mem_filter, mem_univ, true_and] using he)

theorem plant_layout (hr : 0 < d * b) :
    (P.plant p s).Layout (fun e => e.val.1) (fun e => e.val.2) (2 * g) where
  loopless e := e.property.1
  incident c e := by
    have he := P.plant_edges p s c
    rw [← List.mem_toFinset]
    change e ∈ (P.plant p s).edges c ↔ _
    rw [he]
    simp only [Grid.ports, mem_filter, mem_univ, true_and]
  unique c := by
    rw [plant_ports, List.nodup_ofFn]
    exact Subtype.val_injective.comp (Grid.number P.grid.seamRank (P.grid.ports c)).injective
  degree c := by
    rw [← List.length_map (f := Prod.fst), plant_ports, List.length_ofFn]
    exact P.ports_bound hr c

theorem plant_cases (u : (P.plant p s).St) (hu : u ∈ ((P.plant p s).scene.cell c).stations) :
    u = Template.collectorAt p P.tag s c ∨
      (∃ i, Template.auxAt p P.tag s c i = u) ∨ ∃ i, Template.originalAt p P.tag c i = u := by
  unfold Stage.St plant at u hu
  change u ∈ (Template.cells p P.tag s c).stations at hu
  rwa [Template.cells_stations, List.mem_cons, List.mem_append, List.mem_ofFn, List.mem_ofFn] at hu

theorem plant_clock (u : (P.plant p s).St) (hu : u ∈ ((P.plant p s).scene.cell c).stations) :
    u.label.role.clock = 0 := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · rfl
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).role.clock = 0
    by_cases h : P.mobile (P.grid.label c i) <;> simp [tag, h, Role.clock]

theorem plant_valid (U : ℕ) : (P.plant p s).Valid U where
  distinct c := Template.cells_positions p P.tag s c
  collector c := ⟨Template.collectorAt p P.tag s c, by rw [P.plant_stations]; exact List.mem_cons_self .., rfl⟩
  bound c u h := by rw [P.plant_clock p s c u h]; exact Nat.zero_le _
  focus c u h hn := (hn (P.plant_clock p s c u h)).elim

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def reserve (D b d n m H : ℕ) := (2 * m * H) * (100 * D) + n * (m * (d * b) + d * (energyConstant * b ^ 2))

theorem plant_length (c : P.Occupied) :
    ((P.plant p s).scene.cell c).stations.length ≤ 100 * D + n + 1 := by
  change (Template.cells p P.tag s c).stations.length ≤ _
  rw [Template.cells_stations, List.length_cons, List.length_append, List.length_ofFn, List.length_ofFn]
  have h := P.stations_bound c
  change n + (P.grid.stations c).card + 1 ≤ _
  omega

theorem plant_zero (H : ℕ) : ((P.plant p s).ledger m H).clock = 0 := by
  apply sum_eq_zero
  intro c _
  unfold Stage.tally
  apply List.sum_eq_zero
  rintro i hi
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hi
  exact P.plant_clock p s c u hu

private theorem tally (f : Role → ℕ → ℕ) (c : P.Occupied) :
    (P.plant p s).tally m f c = f .collector 0 +
      ((∑ i, f .residue (m * ((s c).1 i).val + ((s c).2 i).val)) +
       ∑ i : Fin (P.grid.stations c).card,
         f (P.tag (n := n) c (.inl (P.grid.label c i))).role
           (m * ((d * b) * (8 * P.grid.width c (Fin.castAdd _ i) ^ 2)))) := by
  unfold Stage.tally
  change ((Template.cells p P.tag s c).stations.map (fun v => f v.label.role (energyOf m v))).sum = _
  rw [Template.cells_stations]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.sum_cons, List.sum_append, List.sum_ofFn]
  rfl

theorem initial_sum (H : ℕ) (c : P.Occupied) :
    let a := (P.plant p s).ledger m H
    a.mobile c + a.collected c ≤ reserve D b d n m H + m *
      ∑ i : Fin (P.grid.stations c).card, (d * b) * (8 * P.grid.width c (Fin.castAdd _ i) ^ 2) := by
  let role i := (P.tag (n := n) c (.inl (P.grid.label c i))).role
  let E (i : Fin (P.grid.stations c).card) := m * ((d * b) * (8 * P.grid.width c (Fin.castAdd _ i) ^ 2))
  let B i := m * ((s c).1 i).val + ((s c).2 i).val
  have aux : (∑ i, B i) ≤ n * (m * (d * b) + d * (energyConstant * b ^ 2)) := calc
    _ ≤ ∑ _ : Fin n, (m * (d * b) + d * (energyConstant * b ^ 2)) :=
      sum_le_sum fun i _ => Nat.add_le_add
        (Nat.mul_le_mul_left m (Nat.le_of_lt_succ ((s c).1 i).isLt))
        (Nat.le_of_lt_succ ((s c).2 i).isLt)
    _ = _ := by simp
  have old : (∑ i, Role.mobile (2 * m * H) (role i) (E i)) + (∑ i, Role.collected (role i) (E i)) ≤
      (2 * m * H) * (100 * D) + ∑ i, E i := calc
    _ ≤ ∑ i, (2 * m * H + E i) := by
      rw [← sum_add_distrib]
      apply sum_le_sum
      intro i _
      cases role i <;> simp [Role.mobile, Role.collected, add_comm]
    _ ≤ _ := by
      rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_comm _ (2 * m * H)]
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (P.stations_bound c)) _
  dsimp only [Stage.ledger]
  rw [tally, tally, mul_sum]
  change (0 + ((∑ i, B i) + ∑ i, Role.mobile (2 * m * H) (role i) (E i))) +
    (0 + ((∑ _i : Fin n, 0) + ∑ i, Role.collected (role i) (E i))) ≤
      reserve D b d n m H + ∑ i, E i
  simp only [sum_const_zero, zero_add, reserve]
  omega

private theorem initial_seams (H : ℕ) (c : P.Occupied) :
    (∑ e ∈ (P.plant p s).edges c, ((P.plant p s).ledger m H).seam e) =
      m * ∑ i : Fin (P.grid.ports c).card, (d * b) * (8 * P.grid.width c (Fin.natAdd _ i) ^ 2) := by
  rw [P.plant_edges]
  change (∑ e ∈ P.grid.ports c, m * P.grid.energy (d * b) e) = _
  rw [← mul_sum, ← sum_coe_sort, ← Equiv.sum_comp (Grid.number P.grid.seamRank (P.grid.ports c))]
  congr 1
  apply sum_congr rfl
  intro i _
  exact congrArg (fun a : Finset P.Edges => (d * b) * (8 * a.card ^ 2)) (P.grid.mark_seam c i).symm

theorem plant_local_energy (hr : 0 < d * b) (H : ℕ) (c : P.Occupied) :
    let A := (P.plant p s).ledger m H
    ((A.mobile c + A.collected c + ∑ e ∈ (P.plant p s).edges c, A.seam e : ℕ) : ℝ) ≤
      reserve D b d n m H + m * (8 * (200 * (D : ℝ) * T) ^ 2 / (d * b : ℕ)) := by
  let A := (P.plant p s).ledger m H
  have he : A.mobile c + A.collected c + (∑ e ∈ (P.plant p s).edges c, A.seam e) ≤
      reserve D b d n m H + m * ∑ i, (d * b) * (8 * P.grid.width c i ^ 2) := by
    rw [Fin.sum_univ_add, mul_add, ← add_assoc, ← P.initial_seams p s H c]
    exact Nat.add_le_add_right (P.initial_sum p s H c) _
  refine ((Nat.cast_le (α := ℝ)).mpr he).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (P.grid_energy hr c) (Nat.cast_nonneg _)) _

theorem plant_global_energy (hr : 0 < d * b) (H : ℕ) :
    let A := (P.plant p s).ledger m H
    ((∑ c, (A.mobile c + A.collected c) : ℕ) : ℝ) ≤
      Fintype.card P.Occupied * (reserve D b d n m H : ℝ) + m * (8 * W * T / (d * b : ℕ)) := by
  have he := sum_le_sum (s := univ) fun c _ => P.initial_sum p s H c
  simp only [sum_add_distrib, sum_const, Nat.nsmul_eq_mul, card_univ] at he
  rw [← mul_sum] at he
  dsimp only
  rw [sum_add_distrib]
  refine ((Nat.cast_le (α := ℝ)).mpr he).trans ?_
  rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul]
  simp only [Nat.cast_sum]
  exact add_le_add_right (mul_le_mul_of_nonneg_left (P.station_energy hr) (Nat.cast_nonneg _)) _

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

variable (c : P.Occupied) (u : (P.plant p s).St) (hu : u ∈ ((P.plant p s).scene.cell c).stations)

include hu

theorem plant_reads : u.label.reads ⊆ {Sum.inl c} := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · exact Subset.rfl
  · exact Subset.rfl
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).reads ⊆ _
    by_cases h : P.mobile (P.grid.label c i) <;> simp [tag, h]

theorem plant_collector (hn : u.label.name ≠ none) : u.label.role = .collector := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rfl
  · exact (hn rfl).elim
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).role = _
    change (P.tag (n := n) c (.inl (P.grid.label c i))).name ≠ none at hn
    by_cases h : P.mobile (P.grid.label c i)
    · simp [tag, h] at hn
    · simp [tag, h]

theorem plant_local (v w : (Val x × Val y) × Template.Keys p)
    (he : ∀ i, u.label.name = some (Packing.portEnd P.diagram i) → exposedBit v.1 i = exposedBit w.1 i)
    (hk : ∀ t, Sum.inl t ∈ u.label.reads → v.2 t = w.2 t) : u.table v = u.table w := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · have eq := hk c (mem_singleton_self _)
    funext a b
    exact congrArg ((p c).program.scalar (s c)) eq
  · have eq := hk c (mem_singleton_self _)
    exact congrArg (fun j => (p c).program.table (s c) j i) eq
  · let t := P.grid.label c i
    have ext (j) (hj : Packing.portEnd P.diagram j = t) :
        exposedBit v.1 j = exposedBit w.1 j := by
      apply he j
      change (P.tag (n := n) c (.inl t)).name = _
      have ht : ¬P.mobile t := hj ▸ P.ext j
      simp [tag, ht, hj]
    let u := P.grid.template K P.weight c
    have H (z : Level (d * b) (u.level (u.old i))) : u.stationWeight v.1 i z = u.stationWeight w.1 i z := by
      unfold Template.stationWeight
      apply sum_congr rfl
      intro t' _
      split_ifs
      · exact P.weight_exposed t _ _ _ ext
      · rfl
    exact funext fun z => funext fun _ => H z

theorem plant_name (v : P.diagram.V) (hv : u.label.name = some v) :
    ¬P.mobile v ∧ ∃ i, P.grid.label c i = v ∧ u = Template.originalAt p P.tag c i := by
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases hv
  · cases hv
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).name = some v at hv
    by_cases h : P.mobile (P.grid.label c i)
    · simp [tag, h] at hv
    · simp only [tag, ite_eq_right h, Option.some.injEq] at hv
      exact ⟨hv ▸ h, i, hv, rfl⟩

omit hu in
theorem plant_unique (v : P.diagram.V) (hv : ¬P.mobile v) :
    ∃! q : P.Occupied × (P.plant p s).St,
      q.2 ∈ ((P.plant p s).scene.cell q.1).stations ∧ q.2.label.name = some v := by
  obtain ⟨⟨c, i⟩, hi⟩ := P.grid.labelEquiv.surjective v
  change P.grid.label c i = v at hi
  let u := Template.originalAt p P.tag c i
  refine ⟨(c, u), ⟨?_, ?_⟩, ?_⟩
  · rw [P.plant_stations]
    exact List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_ofFn.mpr ⟨i, rfl⟩))
  · change (P.tag (n := n) c (.inl (P.grid.label c i))).name = some v
    simp [tag, hi, hv]
  · rintro ⟨z, t⟩ ⟨ht, hn⟩
    obtain ⟨_, j, hj, rfl⟩ := P.plant_name p s z t ht v hn
    have eq : (⟨z, j⟩ : Σ z, Fin (P.grid.stations z).card) = ⟨c, i⟩ :=
      P.grid.labelEquiv.injective (hj.trans hi.symm)
    cases eq
    rfl

omit hu

abbrev Parameters := (Val x × Val y) × Template.Keys p

def keyEq (i : P.Occupied) (a b : P.Parameters p) := a.2 i = b.2 i

def extEq (v : P.diagram.V) (a b : P.Parameters p) :=
  ∀ i, Packing.portEnd P.diagram i = v → exposedBit a.1 i = exposedBit b.1 i

theorem plant_controls : (P.plant p s).Controls (P.keyEq p) (P.extEq p) := by
  intro c u hu
  refine ⟨P.plant_collector p s c u hu, P.plant_reads p s c u hu, ?_⟩
  intro a b keys ext
  apply P.plant_local p s c u hu
  · exact fun i hi => ext _ hi i rfl
  · exact fun t ht => keys (.inl t) ht

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

private theorem nodup_names {A B : Type} (f : A → Option B) (l : List A) (hl : l.Nodup)
    (hi : ∀ x ∈ l, ∀ y ∈ l, ∀ b, f x = some b → f y = some b → x = y) :
    (l.filterMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := List.nodup_cons.mp hl
    have ht := ih hl (fun x hx y hy => hi x (by simp [hx]) y (by simp [hy]))
    cases h : f a with
    | none => simpa [h] using ht
    | some b =>
      simp only [List.filterMap_cons, h, List.nodup_cons]
      refine ⟨?_, ht⟩
      intro hb
      obtain ⟨x, hx, hf⟩ := List.mem_filterMap.mp hb
      exact ha ((hi x (by simp [hx]) a (by simp) b hf h) ▸ hx)

private theorem unique_name {A B : Type} (f : A → Option B) {l : List A} (h : (l.filterMap f).Nodup)
    {x y : A} (hx : x ∈ l) (hy : y ∈ l) {b : B} (h₁ : f x = some b) (h₂ : f y = some b) : x = y := by
  induction l with
  | nil => simp at hx
  | cons a l ih =>
    have hn (ha : f a = some b) : b ∉ l.filterMap f := by
      rw [List.filterMap_cons, ha, List.nodup_cons] at h
      exact h.1
    rcases List.mem_cons.mp hx with rfl | hx' <;> rcases List.mem_cons.mp hy with rfl | hy'
    · rfl
    · exact (hn h₁ (List.mem_filterMap.mpr ⟨y, hy', h₂⟩)).elim
    · exact (hn h₂ (List.mem_filterMap.mpr ⟨x, hx', h₁⟩)).elim
    · apply ih _ hx' hy'
      cases he : f a with
      | none => simpa [he] using h
      | some b => rw [List.filterMap_cons, he, List.nodup_cons] at h; exact h.2

variable {F K : Type} {x y : Wire} {h D T b d g n m H U : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W) [Field F] [Field K] [Algebra K F]
  (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)
  {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam (P.Parameters p)}

theorem plant_nodup (c : P.Occupied) : ((P.plant p s).names c).Nodup := by
  apply nodup_names
  · exact List.Nodup.of_map Station.pos (List.nodup_append.mp ((P.plant_valid p s 0).distinct c)).1
  · intro a ha b hb v hv hw
    obtain ⟨hn, _⟩ := P.plant_name p s c a ha v hv
    obtain ⟨_, _, hu⟩ := P.plant_unique p s v hn
    exact congrArg Prod.snd ((hu (c, a) ⟨ha, hv⟩).trans (hu (c, b) ⟨hb, hw⟩).symm)

variable (hz : (P.plant p s).Reach m (2 * g) H U z)
include hz

theorem reached_name {c : P.Occupied} {a : z.St} (ha : a ∈ (z.scene.cell c).stations)
    {v : P.diagram.V} (hv : a.label.name = some v) : ¬P.mobile v ∧ P.grid.cell v = c := by
  have h := (hz.names (P.plant_controls p s) c).mem_iff.mp ((z.mem_names c v).mpr ⟨a, ha, hv⟩)
  obtain ⟨u, hu, he⟩ := ((P.plant p s).mem_names c v).mp h
  obtain ⟨hn, i, hi, _⟩ := P.plant_name p s c u hu v he
  exact ⟨hn, hi ▸ P.grid.label_cell c i⟩

theorem reached_unique (v : P.diagram.V) (hv : ¬P.mobile v) :
    ∃! q : P.Occupied × z.St, q.2 ∈ (z.scene.cell q.1).stations ∧ q.2.label.name = some v := by
  obtain ⟨⟨c, i⟩, ⟨hi, he⟩, _⟩ := P.plant_unique p s v hv
  have perm := hz.names (P.plant_controls p s) c
  have hm := perm.mem_iff.mpr (((P.plant p s).mem_names c v).mpr ⟨i, hi, he⟩)
  obtain ⟨u, hu, he⟩ := (z.mem_names c v).mp hm
  refine ⟨(c, u), ⟨hu, he⟩, ?_⟩
  rintro ⟨c', u'⟩ ⟨hu', he'⟩
  have eq : c' = c := (P.reached_name p s hz hu' he').2.symm.trans (P.reached_name p s hz hu he).2
  subst c'
  refine Prod.ext rfl ?_
  exact unique_name _ (perm.nodup_iff.mpr (P.plant_nodup p s c)) hu' hu he' he

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

private theorem aux_thin (c : P.Occupied) (i : Fin n) : thinStation (Template.auxAt p P.tag s c i) := by
  refine ⟨rfl, ?_⟩
  change ∀ k ∈ ({.inl c} : Finset (P.Occupied ⊕ ℕ)), k.isLeft
  simp

private theorem original_role (c : P.Occupied) (i : Fin (P.grid.stations c).card) :
    (Template.originalAt p P.tag c i).label.role ≠ .residue := by
  change (P.tag (n := n) c (.inl (P.grid.label c i))).role ≠ _
  by_cases h : P.mobile (P.grid.label c i) <;> simp [tag, h]

theorem plant_residues : (P.plant p s).Residues (d * b) (d * (energyConstant * b ^ 2)) := by
  intro c u hu hr
  rcases P.plant_cases p s c u hu with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
  · cases hr
  · change if thinStation (Template.auxAt p P.tag s c i) then _ else _
    rw [ite_eq_left (P.aux_thin p s c i)]
    exact ⟨Nat.le_of_lt_succ ((s c).1 i).isLt, Nat.le_of_lt_succ ((s c).2 i).isLt⟩
  · exact (P.original_role p c i hr).elim

theorem plant_counts (c : P.Occupied) :
    thinCount ((P.plant p s).scene.cell c).stations = n ∧
      heavyCount ((P.plant p s).scene.cell c).stations ≤ 100 * D + 1 := by
  have ha := P.aux_thin p s c
  have hc : ¬thinStation (Template.collectorAt p P.tag s c) := by intro h; cases h.1
  have ho (i) : ¬thinStation (Template.originalAt p P.tag c i) :=
    fun h => P.original_role p c i h.1
  change thinCount (Template.cells p P.tag s c).stations = n ∧
    heavyCount (Template.cells p P.tag s c).stations ≤ 100 * D + 1
  rw [Template.cells_stations]
  simp only [thinCount, heavyCount, List.map_cons, List.map_append, List.map_ofFn, List.sum_cons,
    List.sum_append, List.sum_ofFn, Function.comp_apply, ha, hc, ho, ite_true, ite_false, sum_const,
    Nat.nsmul_eq_mul, card_univ, Fintype.card_fin, mul_zero, mul_one, zero_add, add_zero]
  have := P.stations_bound c
  change True ∧ 1 + (P.grid.stations c).card ≤ 100 * D + 1
  exact ⟨True.intro, by omega⟩

private theorem count_get {A : Type} (l : List A) (f : A → Prop) [DecidablePred f] :
    Fintype.card {i : Fin l.length // f (l.get i)} = (l.map (fun a => if f a then 1 else 0)).sum := by
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, ←List.sum_ofFn]
  change (List.ofFn ((fun a => if f a then 1 else 0) ∘ l.get)).sum = _
  rw [← List.map_ofFn, List.ofFn_get]

theorem plant_final {ℓ g' H U : ℕ} (sc : SphereScale.Scales g ℓ D T m b d)
    {t : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)}
    (reach : (P.plant p s).Reach m g' H U t) (stop : t.Stopped)
    (visits : ∀ v, t.visits v ≤ SphereScale.budget g * D ^ 2) :
    let C := t.scene.cell
    let thin := fun i => thinStation (Sphere.Layout.item C i)
    (∀ v, Fintype.card {i : Fin (C v).stations.length // thin ⟨v, i⟩} ≤ n) ∧
    (∀ v, Fintype.card {i : Fin (C v).stations.length // ¬thin ⟨v, i⟩} ≤ D ^ 5) ∧
    (∀ i, thin i → (Sphere.Layout.item C i).a ≤ d * b ∧
      (Sphere.Layout.item C i).b ≤ d * (energyConstant * b ^ 2)) ∧
    (∀ i, ¬thin i → (Sphere.Layout.item C i).label.role ≠ .collector →
      (Sphere.Layout.item C i).a = 0) := by
  intro C thin
  have hres := reach.residues (P.plant_residues p s)
  refine ⟨?_, ?_, fun i => (hres.classify stop _ _ (List.get_mem ..)).1,
    fun i => (hres.classify stop _ _ (List.get_mem ..)).2⟩
  · intro v
    exact (count_get (C v).stations thinStation).le.trans
      ((reach.counts v).1.trans_eq (P.plant_counts p s v).1)
  · intro v
    have hcount := (reach.counts v).2
    have hv := visits v
    rw [Stage.visits, reach.edges_eq] at hv
    have hb := (P.plant_counts p s v).2
    have he : heavyCount (C v).stations ≤ 100 * D + 1 + SphereScale.budget g * D ^ 2 := by
      unfold C; omega
    have hl := sc.large
    have hD := sc.bound
    have hd := Nat.le_self_pow (by decide : 2 ≠ 0) D
    calc
      _ = heavyCount (C v).stations := by
        have hc := count_get (C v).stations (fun a => ¬ thinStation a)
        simp only [ite_not] at hc
        exact hc
      _ ≤ 100 * D + 1 + SphereScale.budget g * D ^ 2 := he
      _ ≤ (101 + SphereScale.budget g) * D ^ 2 := by rw [add_mul]; omega
      _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ (by omega)
      _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right sc.Dpos (by decide)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Packing
open scoped Classical

private def discard {V I : Type} (X : V ⊕ I → Type) (empty : ∀ i, X (.inr i) → False) :
    (Σ j, X j) ≃ Σ j, X (.inl j) where
  toFun
    | ⟨.inl v, p⟩ => ⟨v, p⟩
    | ⟨.inr i, p⟩ => (empty i p).elim
  invFun t := ⟨.inl t.1, t.2⟩
  left_inv := by
    rintro ⟨v|i, p⟩
    · rfl
    · exact (empty i p).elim
  right_inv _ := rfl

variable {F I : Type} [Fintype I] {x y : Wire} (G : Diagram F x y) (c : I → F)

abbrev scalarTable (v : F) : Table F := ⟨.unit, .unit, fun _ _ => v⟩

abbrev withScalars : Diagram F x y where
  V := G.V ⊕ I
  E := G.E
  table := Sum.elim G.table (scalarTable ∘ c)
  src := (discard (fun j => slots ((Sum.elim G.table (scalarTable ∘ c)) j).1) (fun _ => Empty.elim)).trans G.src
  dst := (discard (fun j => slots ((Sum.elim G.table (scalarTable ∘ c)) j).2.1) (fun _ => Empty.elim)).trans G.dst

theorem scalar_portEnd (i : slots x ⊕ slots y) : portEnd (G.withScalars c) i = .inl (portEnd G i) := by
  cases i <;> rfl

theorem scalar_source (i : G.E) : (G.withScalars c).source i = .inl (G.source i) := rfl
theorem scalar_target (i : G.E) : (G.withScalars c).target i = .inl (G.target i) := rfl

theorem eval_scalars [Field F] (a : Val x) (b : Val y) :
    (G.withScalars c).eval a b = (∏ i, c i) * G.eval a b := by
  unfold eval
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  change (∏ i : G.V ⊕ I, (G.withScalars c).vertex a b z i) = _
  rw [Fintype.prod_sum_type, mul_comm]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
open Finset
open scoped Classical
variable {F T V E X : Type} {r t : ℕ} [Fintype V] (s : Stage F r t T V E X)

theorem card_collectors :
    Fintype.card {i : Sphere.Layout.Place s.scene.cell //
      (Sphere.Layout.item s.scene.cell i).label.role = .collector} = s.collectors := by
  have eq (r : Role) : (if r = .collector then 1 else 0) = r.collected 1 := by
    cases r <;> simp [Role.collected]
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, Fintype.sum_sigma]
  unfold collectors
  apply sum_congr rfl
  intro v _
  simp only [Sphere.Layout.item, tally]
  let l := (s.scene.cell v).stations
  let f := fun a : s.St => a.label.role.collected 1
  trans ∑ i : Fin l.length, f (l.get i)
  · exact sum_congr rfl fun i _ => eq _
  change _ = (l.map f).sum
  rw [←List.sum_ofFn]
  change (List.ofFn (f ∘ l.get)).sum = _
  rw [←List.map_ofFn, List.ofFn_get]

theorem hits_le_visits [Fintype E] (src : E → V) (incident : ∀ e, e ∈ s.edges (src e)) :
    (∑ e, s.hits e) ≤ ∑ v, s.visits v := by
  rw [← sum_fiberwise univ src]
  apply sum_le_sum
  intro v _
  apply sum_le_sum_of_subset
  intro e he
  rw [← (mem_filter.mp he).2]
  exact incident e

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private SphereScale
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def collectorCount (c : P.Occupied) : ℕ :=
  1 + ∑ v ∈ P.grid.stations c, if ¬P.mobile v then 1 else 0

theorem plant_collector_cell (t : ℕ) (c : P.Occupied) :
    (P.plant p s).tally t (fun r _ => r.collected 1) c = P.collectorCount c := by
  let wt := fun v => if ¬P.mobile v then 1 else 0
  unfold Stage.tally collectorCount
  change ((Template.cells p P.tag s c).stations.map (fun u => u.label.role.collected 1)).sum =
    1 + ∑ v ∈ P.grid.stations c, wt v
  rw [Template.cells_stations, ←sum_coe_sort, ←(Grid.number P.grid.stationRank (P.grid.stations c)).sum_comp]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.sum_cons, List.sum_append, List.sum_ofFn]
  change 1 + ((∑ _ : Fin n, 0) + ∑ i, (P.tag (n := n) c (.inl (P.grid.label c i))).role.collected 1)
    = 1 + ∑ i, wt (P.grid.label c i)
  simp only [sum_const_zero, zero_add]
  congr 1
  apply sum_congr rfl
  intro i _
  by_cases h : P.mobile (P.grid.label c i) <;> simp [wt, tag, h, Role.collected]

theorem plant_collectors :
    (P.plant p s).collectors = Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v} := by
  let wt := fun v => if ¬P.mobile v then 1 else 0
  have each c : (P.plant p s).tally 0 (fun r _ => r.collected 1) c =
      1 + ∑ v ∈ P.grid.stations c, wt v := P.plant_collector_cell p s 0 c
  unfold Stage.collectors
  simp only [each, sum_add_distrib, sum_const, card_univ, Nat.nsmul_eq_mul, mul_one]
  simp only [Grid.stations, sum_filter]
  rw [sum_comm]
  simp only [sum_ite_eq, mem_univ, ite_true, wt, sum_boole, Nat.cast_id, Fintype.card_subtype]

theorem final_count {ℓ : ℕ} (sc : Scales g ℓ D T m b d)
    {t : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)}
    (reach : (P.plant p s).Reach m (2 * g) (SphereScale.energy ℓ D (d * b)) (D ^ 5) t)
    (visits : ∀ v, t.visits v ≤ budget g * D ^ 2) :
    (t.collectors : ℝ) * D * T ≤ budget g * W := by
  have total : D ^ 5 * t.expired ≤ ∑ v, t.visits v := by
    have ht := (reach.budget.limits (fun _ => rfl) (P.plant_zero p s _) rfl).2.2.2.1
    refine ht.trans (t.hits_le_visits (fun e => e.val.1) ?_)
    intro e
    rw [reach.edges_eq, Stage.edges, List.mem_toFinset]
    exact ((P.plant_layout p s sc.Rpos).incident _ e).mpr (Or.inl rfl)
  have hb : budget g * D ^ 2 ≤ D ^ 5 := calc
    _ ≤ D * D ^ 2 := Nat.mul_le_mul_right _ (by have := sc.large; omega)
    _ ≤ _ := by rw [←pow_succ']; exact Nat.pow_le_pow_right sc.Dpos (by decide)
  have exp : t.expired ≤ Fintype.card P.Occupied := by
    apply Nat.le_of_mul_le_mul_left _ (pow_pos sc.Dpos 5)
    apply total.trans
    simpa [mul_comm] using sum_le_sum (fun v (_ : v ∈ univ) => (visits v).trans hb)
  have cnt := reach.collectors
  rw [P.plant_collectors] at cnt
  have bnd : t.collectors ≤ 2 * Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v} := by omega
  have occ : (Fintype.card P.Occupied : ℝ) * D * T ≤ W := by
    simpa only [Occupied, Fintype.card_coe] using P.occupied
  calc
    _ ≤ (2 * Fintype.card P.Occupied + Fintype.card {v // ¬P.mobile v} : ℝ) * D * T := by
      gcongr
      exact_mod_cast bnd
    _ ≤ 3 * W := by linarith only [occ, P.immobile]
    _ ≤ budget g * W := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show 3 ≤ budget g by have := budget_large g; omega))
      (le_trans (by positivity) occ)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Sphere Surface Finset Routing.Private
open scoped Classical

variable {F K : Type} {x y : Wire} {h D T b d g n m H U : ℕ} {W ε : ℝ}
  (P : Input F x y h D T (d * b) g W)
  [Field F] [Field K] [Algebra K F] (p : P.Kits K m n ε) (s : P.Occupied → Shape n b d)

def initialEnergy (D T b d n m H : ℕ) : ℝ :=
  reserve D b d n m H + m * (8 * (200 * (D : ℝ) * T) ^ 2 / (d * b : ℕ))

theorem plant_room (hr : 0 < d * b) (hm : 0 < m) (hh : 0 < H) (M N : ℕ)
    (size : (2 * m * H * (100 * D + n + 1 + 2 * g) : ℕ) + initialEnergy D T b d n m H ≤ (2 * m * H * M : ℕ))
    (en : (1 + 4 * g : ℕ) * initialEnergy D T b d n m H ≤ N)
    {z : Stage F (d * b) d P.diagram.V P.Occupied P.grid.Seam ((Val x × Val y) × Template.Keys p)}
    (hz : (P.plant p s).Reach m (2 * g) H U z) : z.Room M N := by
  let S := P.plant p s
  let A := S.ledger m H
  let seam c := ∑ e ∈ S.edges c, A.seam e
  let total c := A.mobile c + A.collected c + seam c
  have ht c : (total c : ℝ) ≤ initialEnergy D T b d n m H := P.plant_local_energy p s hr H c
  apply hz.room hm hh (P.plant_layout p s hr).unique M N
  · intro c
    have pos : (S.scene.cell c).positions.length ≤ 100 * D + n + 1 + 2 * g := by
      rw [Cell.positions, List.length_append, List.length_map, List.length_map]
      exact Nat.add_le_add (P.plant_length p s c) ((P.plant_layout p s hr).degree c)
    have hs : (seam c : ℝ) ≤ initialEnergy D T b d n m H :=
      ((Nat.cast_le (α := ℝ)).mpr (Nat.le_add_left _ _)).trans (ht c)
    change (2 * m * H) * (S.scene.cell c).positions.length + seam c ≤ 2 * m * H * M
    apply (Nat.cast_le (α := ℝ)).mp
    rw [Nat.cast_add]
    exact (add_le_add ((Nat.cast_le (α := ℝ)).mpr (Nat.mul_le_mul_left _ pos)) hs).trans size
  · intro c
    change A.cost (2 * g) c + (1 + 2 * (2 * g)) * (seam c) ≤ N
    calc
      _ ≤ (1 + 4 * g) * (total c) := by
        dsimp only [total, Ledger.cost]
        rw [show 2 * (2 * g) = 4 * g by omega, mul_add, mul_add]
        exact Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_mul_of_pos_left _ (by omega)) _) _
      _ ≤ N := by
        apply (Nat.cast_le (α := ℝ)).mp
        rw [Nat.cast_mul]
        exact (mul_le_mul_of_nonneg_left (ht c) (Nat.cast_nonneg _)).trans en

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Input
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u : ℕ} {W : ℝ}
    (P : Input F x y h D T R g W) (Q : LocalTerm F x y h u) (c : P.Occupied → F)

def scalarPlace : Q.diagram.V ⊕ P.Occupied → (Q.V ⊕ P.V) × Cell h
  | .inl v => (.inl (Q.frame.place v).1, (Q.frame.place v).2)
  | .inr i => (.inr i.val.1, i.val.2)

private theorem scalar_one : Function.Injective (P.scalarPlace Q) := by
  rintro (a|a) (b|b) e
  · exact congrArg Sum.inl (Q.one (Prod.ext (Sum.inl.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2))
  · cases (Prod.mk.inj e).1
  · cases (Prod.mk.inj e).1
  · exact congrArg Sum.inr (Subtype.ext (Prod.ext (Sum.inr.inj (Prod.mk.inj e).1) (Prod.mk.inj e).2))

abbrev scalarAdj (N : Q.V → Finset Q.V) : Q.V ⊕ P.V → Finset (Q.V ⊕ P.V) :=
  Sum.elim (fun v => (N v).map Function.Embedding.inl) (fun _ => ∅)

private theorem scalar_sym {N : Q.V → Finset Q.V} (hn : ∀ v w, w ∈ N v → v ∈ N w) :
    ∀ v w, w ∈ P.scalarAdj Q N v → v ∈ P.scalarAdj Q N w := by
  rintro (v|v) w hw
  · obtain ⟨z, hz, rfl⟩ := mem_map.mp hw
    exact mem_map_of_mem _ (hn v z hz)
  · exact (notMem_empty w hw).elim

abbrev scalarFreeze : Freeze ((Q.diagram.withScalars c)) where
  frozen := Sum.elim Q.freeze.frozen (fun _ => False)
  exterior i := by rw [Diagram.scalar_portEnd]; exact Q.freeze.exterior i
  separate i := Q.freeze.separate i

abbrev scalarFrame : (P.scalarFreeze Q c).Frame (Q.V ⊕ P.V) h where
  place := P.scalarPlace Q
  frozen := Sum.elim Q.frame.frozen (fun _ => False)
  keep v := by cases v with | inl v => exact Q.frame.keep v | inr _ => rfl
  N := P.scalarAdj Q Q.frame.N
  C := P.scalarAdj Q Q.frame.C
  ns := P.scalar_sym Q Q.frame.ns
  cs := P.scalar_sym Q Q.frame.cs
  sub v := by
    cases v with
    | inl v => exact map_subset_map.mpr (Q.frame.sub v)
    | inr _ => exact Subset.rfl
  group e := Q.frame.group e
  edge e := mem_map_of_mem _ (Q.frame.edge ⟨e.val, e.property⟩)
  full e := mem_map_of_mem _ (Q.frame.full e)

private theorem scalar_width (v w : ((Q.diagram.withScalars c)).V) :
    u ∣ Fintype.card {e // ((Q.diagram.withScalars c)).source e = v ∧ ((Q.diagram.withScalars c)).target e = w} := by
  rcases v with v|v <;> rcases w with w|w <;>
    simp only [Fintype.card_subtype, Diagram.scalar_source, Diagram.scalar_target, Sum.inl.injEq,
      reduceCtorEq, false_and, and_false, filter_false, card_empty, dvd_zero]
  simpa only [Fintype.card_subtype] using Q.width v w

abbrev weighted : LocalTerm F x y h u where
  V := Q.V ⊕ P.V
  diagram := (Q.diagram.withScalars c)
  freeze := P.scalarFreeze Q c
  frame := P.scalarFrame Q c
  one := P.scalar_one Q
  width v w := by simpa only [Fintype.card_eq_nat_card] using P.scalar_width Q c v w
  charge := Sum.elim Q.charge (fun _ => (u : ℝ))
  cover v := by
    cases v with
    | inl v => exact Q.cover v
    | inr _ => exact Nat.cast_le.mpr (Nat.zero_le _)
  floor v := by cases v with | inl v => exact Q.floor v | inr _ => rfl

theorem weighted_eval [Field F] (a : Val x) (b : Val y) :
    (P.weighted Q c).diagram.eval a b = (∏ v, c v) * Q.diagram.eval a b :=
  Q.diagram.eval_scalars c a b

theorem weighted_portEnd (i : slots x ⊕ slots y) :
    portEnd (P.weighted Q c).diagram i = .inl (portEnd Q.diagram i) :=
  Q.diagram.scalar_portEnd c i

end OAI.LinearAlgebra.MatrixExponent.Rounds.Input
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h D T R g u C d ℓ : ℕ} {W : ℝ}
    (P : Input F x y h D T R g W) (Q : LocalTerm F x y h u) (c : P.Occupied → F)

namespace Input

def scalarFixed : Q.freeze.Fixed ≃ ((P.weighted Q c)).freeze.Fixed where
  toFun v := ⟨.inl v.val, v.property⟩
  invFun
    | ⟨.inl v, h⟩ => ⟨v, h⟩
    | ⟨.inr _, h⟩ => False.elim h
  left_inv _ := rfl
  right_inv := by rintro ⟨v|i, h⟩; rfl; exact False.elim h

def scalarCore : Q.freeze.Core ⊕ P.Occupied ≃ ((P.weighted Q c)).freeze.Core where
  toFun
    | .inl v => ⟨.inl v.val, v.property⟩
    | .inr i => ⟨.inr i, fun h => h⟩
  invFun
    | ⟨.inl v, h⟩ => .inl ⟨v, h⟩
    | ⟨.inr i, _⟩ => .inr i
  left_inv := by rintro (_|_) <;> rfl
  right_inv := by rintro ⟨_|_, _⟩ <;> rfl

theorem scalar_sum :
    (∑ v : ((P.weighted Q c)).freeze.Core, ((P.weighted Q c)).charge v.val) =
      (∑ v : Q.freeze.Core, Q.charge v.val) + Fintype.card P.Occupied * u := by
  rw [← (P.scalarCore Q c).sum_comp, Fintype.sum_sum_type]
  change (∑ v : Q.freeze.Core, Q.charge v.val) + (∑ _ : P.Occupied, (u : ℝ)) = _
  simp only [sum_const, card_univ, nsmul_eq_mul]

end Input

variable {P Q}

theorem Concentrated.weighted (hc : Concentrated P Q C d ℓ) (c : P.Occupied → F)
    (hD : 2 ≤ D) (hu : u * D ^ ℓ ≤ T) : Concentrated P (P.weighted Q c) (C + 2) d ℓ := by
  have hd : 0 < D := by omega
  have hw : 0 ≤ W := (by positivity : (0 : ℝ) ≤ (univ.image P.place).card * D * T) |>.trans P.occupied
  have he : D ^ C + 1 ≤ D ^ (C + 2) := Nat.pow_lt_pow_right (by omega) (by omega)
  have hpow : D ^ C ≤ D ^ (C + 2) := (Nat.le_add_right ..).trans he
  have hC : (C : ℝ) ≤ (C + 2 : ℕ) := Nat.cast_le.mpr (by omega)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change Fintype.card (Q.V ⊕ P.V) ≤ _
    rw [Fintype.card_sum]
    calc
      _ ≤ D ^ C * Fintype.card P.V + Fintype.card P.V := Nat.add_le_add_right hc.cells _
      _ = (D ^ C + 1) * Fintype.card P.V := by rw [add_mul, one_mul]
      _ ≤ _ := Nat.mul_le_mul_right _ he
  · rintro (v|v)
    · exact (card_map _).le.trans ((hc.coreDegree v).trans (by omega))
    · exact Nat.zero_le _
  · rintro (v|v)
    · exact (card_map _).le.trans ((hc.fullDegree v).trans hpow)
    · exact Nat.zero_le _
  · rw [← Fintype.card_congr (P.scalarFixed Q c)]
    exact hc.frozenCount.trans (mul_le_mul_of_nonneg_right hC hw)
  · intro i
    obtain ⟨v, rfl⟩ := (P.scalarFixed Q c).surjective i
    exact (hc.frozenMax v).trans (by gcongr)
  · rw [← (P.scalarFixed Q c).sum_comp]
    exact hc.frozenSquare.trans (by gcongr)
  · rintro ⟨v|j, hv⟩
    · exact hc.coreMax ⟨v, hv⟩
    · change (u : ℝ) * D ^ ℓ ≤ T
      exact_mod_cast hu
  · rw [P.scalar_sum]
    have hu' : u ≤ D * T := ((Nat.le_mul_of_pos_right _ (pow_pos hd _)).trans hu).trans
      (Nat.le_mul_of_pos_left _ hd)
    have cost : (Fintype.card P.Occupied : ℝ) * u ≤ W := calc
      _ ≤ (Fintype.card P.Occupied : ℝ) * (D * T) := mul_le_mul_of_nonneg_left (by exact_mod_cast hu') (by positivity)
      _ ≤ _ := by simpa only [Input.Occupied, Fintype.card_coe, mul_assoc] using P.occupied
    refine (add_le_add hc.coreSum cost).trans ?_
    have hh : (1 : ℝ) ≤ (1 + (d : ℝ)) ^ 2 := one_le_pow₀ (by simp)
    rw [Nat.cast_add, Nat.cast_ofNat]
    linarith only [mul_le_mul_of_nonneg_left hh hw, hw]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel

open Coloring
open scoped Classical
variable {F : Type} [Field F] {u m n : ℕ} {L : Set (Table F)}
  {X Y C A B : Format}

theorem with_channels [Fintype C.obj] {f : X.obj → (Y.pair C).obj → F}
    {g : (C.pair A).obj → B.obj → F} (hf : Kernel F u L X (.pair Y C) f n)
    (hg : Kernel F u L (.pair C A) B g m) :
    Kernel F u L (.pair X A) (.pair Y B)
      (fun x y => ∑ t, f x.1 (y.1, t) * g (t, x.2) y.2) (n + m) := by
  let a := word A.width
  let b := word B.width
  let c := word C.width
  let x := word X.width
  let y := word Y.width
  obtain ⟨s, hs, hf⟩ := hf x (.pair y c) (names X) ((names Y).sumCongr (names C))
  obtain ⟨t, ht, hg⟩ := hg (.pair c a) b ((names C).sumCongr (names A)) (names B)
  let pre := (Rewire.assoc x a c).comp ((Rewire.id x).par (Rewire.swap a c))
  let post := ((Rewire.assoc y b c).comp ((Rewire.id y).par (Rewire.swap b c))).comp
    (Rewire.assoc' y c b)
  have h := (((hf.par hg).pre pre).post post).trace
  apply of_layout (a := .pair x a) (b := .pair y b) ((names X).sumCongr (names A))
    ((names Y).sumCongr (names B))
  refine ⟨s + t, Nat.add_le_add hs ht, ?_⟩
  convert h using 1
  funext i j
  exact ((view C (names C)).sum_comp (fun w =>
    f (view X (names X) i.1) (view Y (names Y) j.1, w) *
      g (w, view A (names A) i.2) (view B (names B) j.2))).symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Kernel
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

variable {F T : Type} {m d k e : ℕ}

def Pattern.volume (P : Assembly.Pattern F d k e) (inside : Bool) :=
  ∑ i, if (P.peer 0 i).isSome = inside then P.width 0 i else 0

namespace Scheme
variable (S : Scheme F) (r : S.format.obj)

private theorem by_span (v : B S.m) (c : B S.h) (inside : Bool) :
    ∑ q : S.Pin r, (if q.1.1 = (v, c, 0) ∧ (S.peer r q.1).isSome = inside then 1 else 0) =
      (S.decode ((r v).2 c)).volume inside := by
  change (∑ q : Σ p : S.Span, Fin (S.width r p), _) = _
  rw [Fintype.sum_sigma]
  change (∑ p : S.Span, ∑ _ : Fin (S.width r p),
    if p.1 = (v, c, 0) ∧ (S.peer r p).isSome = inside then (1 : ℕ) else 0) = _
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_eq_single ((v, c, 0) : S.Vtx)]
  · unfold Pattern.volume
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [peer, Option.isSome_map, true_and]
    rfl
  · intro i hi
    simp [hi]

namespace Posting
variable [Field F] {S r} {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {G : HostNet F L h u} (p : S.Posting r G) (v : G.V × Cell h)

def atBlock := S.decode ((r (p.host v.1)).2 (p.block v.2))

private theorem end_at (t : G.diagram.End) :
    (p.toSeating.ends t).1.1 = (p.host v.1, p.block v.2, 0) ↔ G.units.place (G.diagram.station t) = v := by
  obtain ⟨⟨w, i⟩, rfl⟩ := G.diagram.portEquiv.surjective t
  rw [p.toSeating.ends_at, Diagram.station_port]
  change p.vertex w = _ ↔ _
  rw [p.vertex_eq]
  simp only [Prod.mk.injEq, p.host.injective.eq_iff, p.block.injective.eq_iff, and_true]
  exact Prod.ext_iff.symm

private theorem tabs (i : G.diagram.E) :
    (S.peer r (p.toSeating.ends (.inl (.inr i))).1).isSome = true ∧
    (S.peer r (p.toSeating.ends (.inr (.inr i))).1).isSome = true := by
  rw [(p.internal i).1, (p.proper _ _ (p.internal i).1).1]
  exact ⟨rfl, rfl⟩

theorem internal_volume : (p.atBlock v).volume true = degree G.pair v * u := by
  unfold atBlock
  rw [← S.by_span r, ← p.toSeating.ends.sum_comp]
  simp only [Fintype.sum_sum_type, p.input, p.output, (p.tabs _).1, (p.tabs _).2, Option.isSome_none,
    Bool.false_eq_true, and_false, ite_false, Finset.sum_const_zero, zero_add, and_true, p.end_at]
  rw [← degree_bundle G.pair u v, degree_sum, ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv G.units.bits _ _ fun i => ?_
  change (if G.units.place (G.diagram.source i) = v then 1 else 0) +
    (if G.units.place (G.diagram.target i) = v then 1 else 0) = _
  rw [G.units.left, G.units.right]
  unfold arityCost HostNet.pair
  congr

theorem exterior_volume : (p.atBlock v).volume false = G.tetherLoad v := by
  unfold atBlock
  rw [← S.by_span r, ← p.toSeating.ends.sum_comp]
  simp only [Fintype.sum_sum_type, p.input, p.output, (p.tabs _).1, (p.tabs _).2, Option.isSome_none,
    Bool.true_eq_false, and_false, ite_false, Finset.sum_const_zero, add_zero, and_true, p.end_at]
  unfold HostNet.tetherLoad Packing.exterior
  simp only [Fintype.card_subtype, Finset.card_filter]
  congr

end Posting
end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Encoding
open Coloring Transcript
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {I J : Type v}
  {G : I → Diagram F x y} {H : J → Diagram F x y}
  (E : Encoding G) (D : Encoding H) {C T : Format} {u m n : ℕ} {L : Set (Table F)}

abbrev info (i : I) : E.control.obj := (E.rows i, E.data i)

def body (i : I) (a : Val x) (b : Val y) : E.payload.obj := (E.frame i a b).2

variable (R : Selected E.snapshot D.snapshot C)

theorem transfer (hu : 3 ≤ u) (cmd : ∀ i, R.choice i → T.obj)
    {f : (E.control.pair C).obj → (D.control.pair T).obj → F}
    (hk : Kernel F u L (.pair E.control C) (.pair D.control T) f m)
    (he : ∀ i c y, f (E.info i, c) y = ((R.index i).read c).elim 0 fun j =>
      if (D.info (R.next i j), cmd i j) = y then R.scalar i j else 0)
    {g : (T.pair E.payload).obj → D.payload.obj → F}
    (hg : Kernel F u L (.pair T E.payload) D.payload g n)
    (hv : ∀ i j a b y, g (cmd i j, E.body i a b) y =
      if D.body (R.next i j) a b = y then 1 else 0) :
    Transforms F u L E.snapshot D.snapshot (m + 4 * C.width + n) := by
  let _ := Fintype.ofFinite C.obj
  let _ := Fintype.ofFinite T.obj
  have h := (Kernel.sum_hidden hu hk).with_channels hg
  refine ⟨_, h, fun i => ⟨R.choice i, inferInstance, R.next i, R.scalar i, R.expands i, ?_⟩⟩
  rintro a b ⟨z, w⟩
  change I at i
  let _ := R.finite i
  change (∑ t, (∑ c, f (E.info i, c) (z, t)) * g (t, E.body i a b) w) = _
  have hs (t : T.obj) : (∑ c, f (E.info i, c) (z, t)) =
      ∑ j, if (D.info (R.next i j), cmd i j) = (z, t) then R.scalar i j else 0 :=
    (Finset.sum_congr rfl fun c _ => he i c (z, t)).trans ((R.index i).sum _)
  simp only [hs, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  change _ = @ite F ((D.info (R.next i j), D.body (R.next i j) a b) = (z, w))
    (Classical.propDecidable _) (R.scalar i j) 0
  by_cases e : D.info (R.next i j) = z
  · simp only [Prod.mk.injEq, e, true_and, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
    rw [hv i j a b w, mul_ite, mul_one, mul_zero]
  · simp only [Prod.mk.injEq, e, false_and, ite_false, zero_mul, Finset.sum_const_zero]

theorem transfer_of_computes (hu : 3 ≤ u) (cmd : ∀ i, R.choice i → T.obj)
    (out : I × C.obj → (D.control.pair T).obj)
    (ho : ∀ i j, out (i, (R.index i).write j) = (D.info (R.next i j), cmd i j))
    (h : Assembly.Computes F u L (.pair E.control C) (.pair D.control T)
      (fun z => (E.info z.1, z.2)) out (fun z => ((R.index z.1).read z.2).elim 0 (R.scalar z.1)) m)
    {g : (T.pair E.payload).obj → D.payload.obj → F}
    (hg : Kernel F u L (.pair T E.payload) D.payload g n)
    (hv : ∀ i j a b y, g (cmd i j, E.body i a b) y =
      if D.body (R.next i j) a b = y then 1 else 0) :
    Transforms F u L E.snapshot D.snapshot (m + 4 * C.width + n) := by
  obtain ⟨f, hf, he⟩ := h
  refine E.transfer D R hu cmd hf ?_ hg hv
  intro i c y
  have h := he (i, c) y
  cases e : (R.index i).read c with
  | none => simp only [e, Option.elim_none, ite_self] at h ⊢; exact h
  | some j =>
    have ho' := ho i j
    rw [← ((R.index i).valid _ _).mp e] at ho'
    simp only [ho', e, Option.elim_some] at h
    exact h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Encoding
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

universe v
variable {F : Type} [Field F] {x y : Wire} {I : Type v} {u n : ℕ} {L : Set (Table F)}

theorem Transforms.of_action {X Y : Snapshot.{v} F x y} (q : X.state → Y.state)
    (c : X.state → F) (f : X.port.obj → Y.port.obj) (w : X.port.obj → F)
    (h : Action F u L X.port Y.port f w n)
    (he : ∀ i a b, X.eval i a b = c i * Y.eval (q i) a b)
    (hf : ∀ i a b, f (X.encode i a b) = Y.encode (q i) a b)
    (hw : ∀ i a b, w (X.encode i a b) = c i) : Transforms F u L X Y n := by
  refine ⟨_, h, fun i => ⟨Unit, inferInstance, fun _ => q i, fun _ => c i, ?_, ?_⟩⟩
  · intro a b
    simp only [he, Fintype.sum_unique]
  · intro a b t
    simp only [hf, hw, Fintype.sum_unique]

namespace Encoding
variable {G : I → Diagram F x y} (E : Encoding G)

abbrev sweep : Encoding (fun i => (G i).sweep) :=
  { E with scheme := E.scheme.sweep, presents := fun i => (E.presents i).sweep }

def sweepTable := weightTable (A := .addr E.scheme.ℓ) (D := .addr E.scheme.ℓ) id E.scheme.scalar

def sweepCost := updateCost E.scheme.m E.scheme.d E.scheme.h (.addr E.scheme.ℓ) (.addr E.scheme.ℓ) +
  4 * E.extra.width + 4 * E.payload.width

theorem sweep_stage (hu : 3 ≤ u) (hw : 2 * E.scheme.ℓ ≤ u) (hl : E.sweepTable ∈ L) :
    Transforms F u L E.snapshot E.sweep.snapshot E.sweepCost := by
  let A := Format.addr E.scheme.ℓ
  have h := update (m := E.scheme.m) (d := E.scheme.d) (h := E.scheme.h)
    (A := A) (D := A) id E.scheme.scalar hu (by simpa [A, two_mul] using hw) hl
  have keep (X : Format) := Action.of_map (Map.circuit (L := L) hu (Circuit.id F X))
  have k := (h.par (keep E.extra)).par (keep E.payload)
  simp only [mul_one] at k
  refine Transforms.of_action (X := E.snapshot) (Y := E.sweep.snapshot) (fun i => i)
    (fun i => Fmt.weight E.scheme.scalar (E.rows i)) _ _ k ?_ ?_ ?_
  · exact fun i a b => (E.presents i).sweep_eval a b
  · intro i a b
    rfl
  · exact fun _ _ _ => rfl

end Encoding
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {x y : Wire}
  {G : Diagram F x y} (p : S.Presentation r G) (Z : Freeze G) (live : B S.m → Bool)
  (hl : ∀ v, live (p.vertex v).1 = true ↔ ¬Z.frozen v)

theorem freeze_borderWidth {u : ℕ} (hw : p.Uniform u) (j : (p.freeze Z live hl).BorderSpan) :
    (p.freeze Z live hl).borderWidth j = u := by
  let q := p.freeze Z live hl
  let b : q.BorderBit := ⟨j, ⟨0, j.property.1⟩⟩
  let i := q.exteriorBits b
  have ht : S.width r (p.toSeating.ends (fullEnd Z (boundaryEnd Z.core i))).1 = u := by
    cases i with
    | inl t => exact p.wirePin_width hw (Z.input t).val false
    | inr t => exact p.wirePin_width hw (Z.output t).val true
  have he : (p.toSeating.ends (fullEnd Z (boundaryEnd Z.core i))).1 = (q.vertex j.val.1, j.val.2) :=
    (p.span_full Z live hl _).symm.trans (congrArg Sigma.fst (q.border_pin b))
  rw [he] at ht
  unfold borderWidth
  have ha : live ((p.freeze Z live hl).vertex j.val.1).1 = true := (hl _).mpr j.val.1.property
  rw [S.width_cut, ite_eq_left ha]
  exact ht

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring Transcript
open scoped Classical
variable {F K : Type} [Field F] [Field K] [Algebra F K]

theorem tag_map {j v m : ℕ} (ht : Radix.Tag F j v m) : Radix.Tag K j v m := by
  unfold Radix.Tag Tagged.tag Tagged.permuted at ht ⊢
  simpa only [apply_ite (algebraMap F K), map_one, map_zero] using ht.map (algebraMap F K)

theorem wide_cost (h : Radix.WideTag F) {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ A : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ n j v : ℕ, 1 ≤ j → j ≤ n → n ^ A ≤ v →
      ∃ m ≤ ⌈C * (n : ℝ) ^ ζ⌉₊*(2 ^ j * v), Radix.Tag F j v m := by
  obtain ⟨A, _, C, ht⟩ := h ζ hζ
  refine ⟨A, max C 0, le_max_right _ _, fun n j v hj hle hv => ?_⟩
  obtain ⟨m, hm, hb⟩ := ht j v hj ((Nat.pow_le_pow_left hle _).trans hv)
  refine ⟨m, ?_, hm⟩
  have h' : (m : ℝ) ≤ ⌈max C 0 * (n : ℝ) ^ ζ⌉₊ * ((2 : ℝ) ^ j * v) := by
    calc
      _ ≤ (C * (j : ℝ) ^ ζ) * ((2 : ℝ) ^ j * v) := by linarith only [hb]
      _ ≤ (max C 0 * (n : ℝ) ^ ζ) * ((2 : ℝ) ^ j * v) := by gcongr; exact le_max_left _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (by positivity)
  exact_mod_cast h'

variable (m V k m' V' k' d : ℕ)

abbrev payloadChannels := (payloadBank m V k m' V' k').channels (max k k') d

theorem bank_capacity : (payloadBank m V k m' V' k').capacity =
    (Fmt.payload m V k).width + (Fmt.payload m' V' k').width := by
  unfold Bank.capacity payloadBank
  rw [Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Fmt.payload, Format.width, Fintype.card_sigma, Fintype.card_fin]
  rfl

theorem bank_slots : Fintype.card (payloadBank m V k m' V' k').Slot ≤
    (max k k' + 1) * (2 ^ m + 2 ^ m') := by
  change Fintype.card (Slot (2 ^ m) V k ⊕ Slot (2 ^ m') V' k') ≤ _
  rw [Fintype.card_sum, mul_add]
  refine Nat.add_le_add ((Transcript.card_slots ..).trans ?_) ((Transcript.card_slots ..).trans ?_)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_left _ _) _)
  · exact Nat.mul_le_mul_right _ (Nat.add_le_add_right (le_max_right _ _) _)

private theorem budget {q a b H V d T v : ℕ} (ha : a ≤ 2 * (q + 1) * V) (hb : b ≤ (q + 1) * H) :
    20000 * T * (1 + a + (q + 1) * (10 * a + 4 * d * b * v)) ≤ 500000 * T * (q + 1) ^ 2 * (1 + V + d * H * v) := by
  calc
    _ ≤ 20000 * T * (1 + 2 * (q + 1) * V + (q + 1) * (10 * (2 * (q + 1) * V) + 4 * d * ((q + 1) * H) * v)) := by gcongr
    _ ≤ _ := by ring_nf; omega

theorem payload_kernel {L : Set (Table K)} {u H W A : ℕ}
    (hu : 3 ≤ u) (hn : d * ((max k k' + 1) * (2 ^ m + 2 ^ m')) < 2 ^ H)
    (ht : ∀ j v, 1 ≤ j → j ≤ H → H ^ A ≤ v → ∃ s ≤ W * (2 ^ j * v), Radix.Tag F j v s) :
    let S := payloadChannels m V k m' V' k' d
    let ℓ := max k k'
    Kernel K u L (S.control.pair (Fmt.payload m V k)) (Fmt.payload m' V' k') (S.kernel K)
      (500000 * ((102 + ℓ) ^ 8 + W) * (ℓ + 1) ^ 2 * (1 + (V + V') + d * (2 ^ m + 2 ^ m') * (H ^ A + H + 1))) := by
  intro S ℓ
  let P := payloadBank m V k m' V' k'
  let T := (102 + ℓ) ^ 8 + W
  let v := H ^ A + H + 1
  have hdepth (i : P.Slot) : P.depth i ≤ ℓ := by
    rcases i with i | i
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_left _ _)
    · exact (Nat.lt_succ_iff.mp i.1.isLt).trans (le_max_right _ _)
  have hs := bank_slots m V k m' V' k'
  have hw := P.realize (F := K) (L := L) ℓ d H T v hu hdepth
    ((Nat.mul_le_mul_left d hs).trans_lt hn)
    (Nat.le_add_right _ _) (by unfold v; omega) (by
      intro a b ha hb hbig
      obtain ⟨t, he, ht⟩ := ht a b ha hb (le_trans (by unfold v; omega) hbig)
      exact ⟨t, he.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ _)), tag_map ht⟩)
  have hcap : P.capacity ≤ 2 * (ℓ + 1) * (V + V') := by
    rw [bank_capacity]
    calc
      _ ≤ (k + 1) * (2 * V) + (k' + 1) * (2 * V') := Nat.add_le_add (Fmt.width_payload ..) (Fmt.width_payload ..)
      _ ≤ (ℓ + 1) * (2 * V) + (ℓ + 1) * (2 * V') := by gcongr <;> unfold ℓ <;> omega
      _ = _ := by ring
  intro a b i j
  obtain ⟨s, hs', hnet⟩ := hw a b i j
  refine ⟨s, hs'.trans ?_, hnet⟩
  rw [add_assoc 1, ← bank_capacity]
  exact budget (q := ℓ) (T := T) (v := v) (d := d) hcap hs

end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly

open Coloring
open scoped Classical

namespace Payload
variable {a b c a' b' c' d : ℕ} {x : Payload a b c} {y : Payload a' b' c'}

def contacts (f : y.Bit ↪ x.Bit) (left : B a → Fin d → B a') (right : B a' → Fin d → B a)
    (hl : ∀ i, ∃ k, left (f i).1 k = i.1) (hr : ∀ i, ∃ k, right i.1 k = (f i).1) :
    Contacts f d := by
  let E := {e : B a × B a' // ∃ i, ((f i).1, i.1) = e}
  have hs (e : E) : ∃ k, left e.val.1 k = e.val.2 := by
    obtain ⟨i, h⟩ := e.property
    rw [← h]; exact hl i
  have ht (e : E) : ∃ k, right e.val.2 k = e.val.1 := by
    obtain ⟨i, h⟩ := e.property
    rw [← h]; exact hr i
  let l (e : E) := (Finset.univ.filter (fun k => left e.val.1 k = e.val.2)).min'
    (Finset.filter_nonempty_iff.mpr (by simpa using hs e))
  let r (e : E) := (Finset.univ.filter (fun k => right e.val.2 k = e.val.1)).min'
    (Finset.filter_nonempty_iff.mpr (by simpa using ht e))
  have h₁ (e : E) : left e.val.1 (l e) = e.val.2 :=
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun k => left e.val.1 k = e.val.2)) _)).2
  have h₂ (e : E) : right e.val.2 (r e) = e.val.1 :=
    (Finset.mem_filter.mp (Finset.min'_mem (Finset.univ.filter (fun k => right e.val.2 k = e.val.1)) _)).2
  refine { E := E
           src := ⟨fun e => (e.val.1, l e), ?_⟩
           dst := ⟨fun e => (e.val.2, r e), ?_⟩
           edge := fun i => ⟨((f i).1, i.1), i, rfl⟩
           from_host := fun _ => rfl
           to_host := fun _ => rfl
           no_repeat := f.injective }
  · intro u v he
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext ha ((h₁ u).symm.trans ((congrArg₂ left ha hb).trans (h₁ v))))
  · intro u v he
    obtain ⟨ha, hb⟩ := Prod.mk.inj he
    exact Subtype.ext (Prod.ext ((h₂ u).symm.trans ((congrArg₂ right ha hb).trans (h₂ v))) ha)

end Payload

namespace Encoding

universe v
variable {F : Type} [Field F] {x y : Wire} {I J : Type v}
  {G : I → Diagram F x y} {H : J → Diagram F x y}
  (E : Encoding G) (D : Encoding H)

def relabel (i : I) (j : J) : D.scheme.exposed (D.rows j) ≃ E.scheme.exposed (E.rows i) :=
  (D.presents j).boundary.symm.trans (E.presents i).boundary

def sources (i : I) (j : J) : (D.scheme.payload (D.rows j) (D.fits j)).Bit ≃
    (E.scheme.payload (E.rows i) (E.fits i)).Bit :=
  (D.scheme.index _ _).symm.trans ((E.relabel D i j).trans (E.scheme.index _ _))

abbrev channels (d : ℕ) :=
  payloadChannels E.scheme.m E.volume E.height D.scheme.m D.volume D.height d

theorem routed {d : ℕ} (i : I) (j : J) (M : Payload.Contacts (E.sources D i j) d)
    (a : Val x) (b : Val y) (z : D.payload.obj) :
    (E.channels D d).kernel F (M.traffic.links.plan.control, E.body i a b) z =
      if D.body j a b = z then 1 else 0 := by
  let f := E.relabel D i j
  have he : (E.presents i).exterior a b ∘ f = (D.presents j).exterior a b := by
    funext p
    obtain ⟨u, rfl⟩ := (D.presents j).boundary.surjective p
    simp only [Function.comp_apply, f, relabel, Equiv.trans_apply, Equiv.symm_apply_apply,
      Scheme.Presentation.exterior_boundary]
  have hc := Scheme.transfer_kernel E.scheme D.scheme (E.fits i) (D.fits j) f M
    ((E.presents i).exterior a b) z
  rw [he] at hc
  change _ = if D.scheme.store _ _ _ = z then 1 else 0
  refine hc.trans ?_
  exact if_congr eq_comm rfl rfl

end Encoding
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset

variable {w p n : ℕ}

abbrev Entry (w p n : ℕ) := Format.pair (.addr p) (.pair (.addr w) (.pair (.addr n) (.addr w)))
abbrev Input (w p n : ℕ) := Format.vec n (Entry w p n)

def pack (x : (Input w p n).obj) : (Fragments.Input w p n).obj :=
  (fun c => ∑ j with (x j).1 = c, (x j).2.1,
   fun i => ((x i).1, (∑ j with (x j).1 = (x i).1 ∧ (x j).2.2.1 < (x i).2.2.1, (x j).2.1),
      (x i).2.1, (x i).2.2.2))

def Fits (x : (Input w p n).obj) : Prop :=
  ∀ c, (∑ i with (x i).1 = c, (x i).2.1.val) < 2 ^ w

theorem val_sum {I : Type} (S : Finset I) (y : I → B w)
    (h : (∑ i ∈ S, (y i).val) < 2 ^ w) :
    (∑ i ∈ S, y i).val = ∑ i ∈ S, (y i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi] at h
    rw [sum_insert hi, sum_insert hi, Fin.val_add, ih (by omega), Nat.mod_eq_of_lt h]

theorem lengths (x : (Input w p n).obj) (h : Fits x) (c : B p) :
    ((pack x).1 c).val = ∑ j with (x j).1 = c, (x j).2.1.val := val_sum _ _ (h c)

theorem starts (x : (Input w p n).obj) (h : Fits x) (i : B n) :
    ((pack x).2 i).2.1.val = ∑ j with (x j).1 = (x i).1 ∧ (x j).2.2.1 < (x i).2.2.1,
      (x j).2.1.val := by
  apply val_sum
  exact (sum_le_sum_of_subset (by intro j hj; simpa using (mem_filter.mp hj).2.1)).trans_lt (h (x i).1)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset
variable {w k n : ℕ}

def earlier (f : B n → B k) (x : B n → B w) (i : B n) := ∑ j with f j < f i, x j

private theorem earlier_sorted (f : B n → B k) (x : B n → B w) (i : B n) :
    earlier f x i = ∑ j with j < leader (f ∘ order f) ((order f).symm i), x (order f j) := by
  have hm := order_mono f
  let j := leader (f ∘ order f) ((order f).symm i)
  obtain ⟨he, hl⟩ := leader_spec _ hm ((order f).symm i)
  have hj : f (order f j) = f i := by simpa using he
  have key (t : B n) : f (order f t) < f i ↔ t < j := by
    constructor
    · exact fun h => lt_of_not_ge fun hu => h.not_ge (hj ▸ hm hu)
    · intro h
      refine lt_of_le_of_ne ((hm h.le).trans_eq hj) (fun eq => h.not_ge (hl t ?_))
      simpa using eq
  unfold earlier
  simp only [sum_filter]
  rw [← Equiv.sum_comp (order f) (fun t => if f t < f i then x t else 0)]
  simp only [key, j]

variable (F : Type) [Field F] {t : ℕ}

theorem cheap_prefix (hw : w ≤ t) :
    Cheap F n t (Column n w) (Column n w) (fun x j => ∑ i with i < j, x i) 5 := by
  refine ⟨_, BatchDescent.prefix_sum F n w, ?_⟩
  have he : 2 * w + 100000 * (1 + w) ≤ (100 + t) ^ 5 := by ring_nf; omega
  simp only [Column, Format.width_vec, Format.width_addr]
  linarith only [Nat.mul_le_mul_left (2 ^ n) he]

private abbrev Columns (n k w : ℕ) := Format.pair (Column n k) (Column n w)

theorem cheap_earlier (h : n + k + w ≤ t) :
    Cheap F n t (Columns n k w) (Column n w) (fun z => earlier z.1 z.2) 110 := by
  have hk : n + k ≤ t := by omega
  have hn : n ≤ t := by omega
  have hw : w ≤ t := by omega
  have hi : (Columns n k w).width ≤ 2 ^ n * (100 + t) ^ 1 := by
    simp only [Columns, Column, Format.width_pair, Format.width_vec, Format.width_addr, ← mul_add, pow_one]
    exact Nat.mul_le_mul_left _ (by omega)
  have z := Cheap.id F hi
  have σ := z.fst.comp ((cheap_order F n k).widen hk)
  have read := Cheap.lookup F n t (.addr w) hn (by simpa using hw)
  have weights := (z.snd.pair σ).comp read
  have scan := weights.comp (cheap_prefix F hw)
  have l := z.fst.comp ((cheap_sorted_leader F n k).widen hk)
  have inv := z.fst.comp ((cheap_inverse_order F n k).widen hk)
  have key := (l.pair inv).comp (Cheap.lookup F n t (.addr n) hn (by simpa using hn))
  have net := ((scan.pair key).comp read).mono (d := 110) (by decide)
  convert net using 1
  funext z i
  exact earlier_sorted z.1 z.2 i

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan

open Coloring Finset
variable {w p n t : ℕ}

private def joint (x : (Entry w p n).obj) : B (p + n) :=
  (Match.rowIndex p n).symm (x.1, x.2.2.1)

private theorem joint_lt (x y : (Entry w p n).obj) :
    joint x < joint y ↔ x.1 < y.1 ∨ (x.1 = y.1 ∧ x.2.2.1 < y.2.2.1) := by
  have h (x y : (Entry w p n).obj) (h : x.1 < y.1) : joint x < joint y := by
    change x.2.2.1.val + 2 ^ n * x.1.val < y.2.2.1.val + 2 ^ n * y.1.val
    have he := Nat.mul_le_mul_left (2 ^ n) (show x.1.val + 1 ≤ y.1.val from h)
    rw [mul_add, mul_one] at he
    have hx := x.2.2.1.isLt
    omega
  rcases lt_trichotomy x.1 y.1 with he | he | he
  · simp [he, h x y he]
  · change (x.2.2.1.val + 2 ^ n * x.1.val < y.2.2.1.val + 2 ^ n * y.1.val) ↔ _
    rw [he]
    simp
  · simp [he.not_gt, he.ne', (h y x he).not_gt]

private theorem start_eq (x : (Input w p n).obj) (i : B n) :
    ((pack x).2 i).2.1 =
      earlier (joint ∘ x) (fun j => (x j).2.1) i -
        earlier (fun j => (x j).1) (fun j => (x j).2.1) i := by
  simp only [pack, earlier, sum_filter, Function.comp_apply, ← sum_sub_distrib, joint_lt]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : (x j).1 < (x i).1
  · simp [h, h.ne]
  · simp [h]

variable (F : Type) [Field F]

theorem entry_width (h : 2 * n + p + w ≤ t) : (Entry w p n).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
  simp [Entry]; ring_nf; omega

private theorem cheap_joint (h : 2 * n + p + w ≤ t) :
    Cheap F 0 t (Entry w p n) (.addr (p + n)) joint 10 := by
  have x := Cheap.id F (entry_width h)
  have a : Cheap F 0 t (.pair (.addr p) (.addr n)) (.addr (p + n)) (Match.rowIndex p n).symm 2 := by
    refine ⟨_, Match.append_address F p n, ?_⟩
    simp; ring_nf; omega
  exact ((x.fst.pair x.snd.snd.fst).comp a).mono (by decide)

private theorem cheap_sub (h : w ≤ t) :
    Cheap F 0 t (.pair (.addr w) (.addr w)) (.addr w) (fun y => y.1 - y.2) 20 := by
  have x := Cheap.id F (show (Format.pair (.addr w) (.addr w)).width ≤ 2 ^ 0 * (100 + t) ^ 2 by
    simp; ring_nf; omega)
  have neg := x.snd.comp ((Intervals.cheap_neg F w).widen h)
  convert ((x.fst.pair neg).comp (Intervals.cheap_add F h)).mono (d := 20) (by decide) using 1
  funext y
  exact sub_eq_add_neg _ _

theorem cheap_fragments (h : 2 * n + p + w ≤ t) :
    Cheap F n t (Input w p n) (.vec n (Fragments.Entry w p)) (fun x => (pack x).2) 130 := by
  have x := Cheap.id F (entry_width h)
  have keys := Cheap.map _ (fun _ : B n => cheap_joint F h)
  have contacts := Cheap.map _ (fun _ : B n => x.fst)
  have weights := Cheap.map _ (fun _ : B n => x.snd.fst)
  have banks := Cheap.map _ (fun _ : B n => x.snd.snd.snd)
  have before := (keys.pair weights).comp (cheap_earlier F (show n + (p + n) + w ≤ t by omega))
  have base := (contacts.pair weights).comp (cheap_earlier F (show n + p + w ≤ t by omega))
  have sub := Cheap.map _ (fun _ : B n => cheap_sub F (show w ≤ t by omega))
  have start := (before.pair base).zip.comp sub
  have lenPtr := (weights.pair banks).zip
  have record := (contacts.pair (start.pair lenPtr).zip).zip
  convert record.mono (d := 130) (by decide) using 1
  funext x i
  exact Prod.ext rfl (Prod.ext (start_eq x i) rfl)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset
variable (F : Type) [Field F] {w p n t : ℕ}

theorem cheap_sum (h : w ≤ t) :
    Cheap F n t (Column n w) (.addr w) (fun y => ∑ i, y i) 10 := by
  have ha : (Format.addr w).width ≤ 2 ^ n * (100 + t) ^ 1 := by
    rw [Format.width_addr, pow_one]
    exact le_trans (by omega) (Nat.le_mul_of_pos_left _ (by positivity))
  have get := Cheap.project F (A := Column n w) (D := .addr w) (f := fun y => y ⊤)
    (column_width n h) ha (fun j => (⊤, j)) (fun _ _ => rfl)
  have add := Peers.lift F (Intervals.cheap_add F h) (Nat.zero_le n)
  have total := (((cheap_prefix F h).comp get).pair get).comp add
  convert total.mono (d := 10) (by decide) using 1
  funext y
  change (∑ i, y i) = (∑ i with i < ⊤, y i) + y ⊤
  rw [show ({i : B n | i < ⊤} : Finset _) = univ.erase ⊤ by ext; simp [lt_top_iff_ne_top]]
  exact (sum_erase_add _ _ (mem_univ _)).symm

private theorem cheap_amount (h : 2 * n + p + w ≤ t) (a : B p) :
    Cheap F 0 t (Entry w p n) (.addr w) (fun x => if x.1 = a then x.2.1 else 0) 12 := by
  have hi := entry_width h
  have hp : (Format.addr p).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have hw : (Format.addr w).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by simp; ring_nf; omega
  have x := Cheap.id F hi
  have eq := (x.fst.pair (Cheap.const F hi hp a)).comp (cheap_eq F (show p ≤ t by omega))
  have args := (x.snd.fst.pair (Cheap.const F hi hw 0)).pair eq
  have net := args.comp ((cheap_select F w).widen (show w ≤ t by omega))
  convert net.mono (d := 12) (by decide) using 1
  funext z
  simp

private theorem cheap_lengths (h : 2 * n + p + w ≤ t) :
    Cheap F (n + p) t (Input w p n) (Column p w) (fun x => (pack x).1) 15 := by
  let A := Input w p n
  have one (a : B p) : Cheap F n t A (.addr w) (fun x => (pack x).1 a) 13 := by
    have f := (Cheap.map _ (fun _ : B n => cheap_amount F h a)).comp
      (cheap_sum F (show w ≤ t by omega))
    convert f.mono (d := 13) (by decide) using 1
    funext x
    simp only [pack, Function.comp_apply, sum_filter]
  let C := 2 ^ n * (100 + t) ^ 13
  have each (a : B p) : Circuit F A (.addr w) (fun x => (pack x).1 a) C := by
    obtain ⟨m, hm, hb⟩ := one a
    exact hm.mono (by unfold C; omega)
  let D := Format.vec p A
  have copy : Circuit F A D (fun x _ => x) (A.width + 2 * D.width) :=
    Circuit.project (fun i => i.2) (fun _ _ => rfl)
  have k := copy.comp (Circuit.map _ each)
  refine ⟨_, k, ?_⟩
  obtain ⟨m, _, hb⟩ := one 0
  change A.width + (Format.addr w).width + m ≤ C at hb
  have he := Nat.mul_le_mul_left (2 ^ p) hb
  have hc := Nat.le_mul_of_pos_left C (Nat.two_pow_pos p)
  have hu : 10 * (2 ^ p * C) ≤ 2 ^ (n + p) * (100 + t) ^ 15 := by
    rw [show 2 ^ (n + p) * (100 + t) ^ 15 = (2 ^ p * C) * (100 + t) ^ 2 by
      unfold C; rw [pow_add, show 15 = 13 + 2 from rfl, pow_add]; ac_rfl, mul_comm 10]
    exact Nat.mul_le_mul_left _ (by ring_nf; omega)
  change A.width + (Column p w).width + (A.width + 2 * D.width + 2 ^ p * C) ≤ _
  simp only [Column, D, Format.width_vec]
  linarith only [hu, hb, he, hc, Nat.zero_le (2 ^ p * m), Nat.zero_le (2 ^ p * (Format.addr w).width)]

theorem cheap (w p n : ℕ) :
    Cheap F (n + p) (2 * n + p + w) (Input w p n) (Fragments.Input w p n) pack 131 := by
  have h₁ := cheap_lengths F (le_rfl : 2 * n + p + w ≤ 2 * n + p + w)
  have h₂ := Peers.lift F (cheap_fragments F (le_rfl : 2 * n + p + w ≤ 2 * n + p + w)) (Nat.le_add_right n p)
  exact h₁.pair h₂

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
open Coloring Finset

abbrev header (w p n : ℕ) := Format.pair (.addr p) (.pair (.addr w) (.addr n))
abbrev entries (w p n : ℕ) := Format.vec n (header w p n)

variable {w p n : ℕ} (x : (entries w p n).obj)

def total := ∑ i, (x i).2.1

def offsets : (Input w p n).obj := fun i =>
  ((x i).1, (x i).2.1, (x i).2.2, ∑ j with j < i, (x j).2.1)

theorem total_val (hx : (∑ i, (x i).2.1.val) < 2 ^ w) :
    (total x).val = ∑ i, (x i).2.1.val := val_sum _ _ hx

theorem offset_val (hx : (∑ i, (x i).2.1.val) < 2 ^ w) (i : B n) :
    ((offsets x i).2.2.2).val = ∑ j with j < i, (x j).2.1.val :=
  val_sum _ _ ((sum_le_sum_of_subset (subset_univ _)).trans_lt hx)

abbrev Row (w p n : ℕ) := Format.pair (.addr w) (Fragments.Input w p n)

def compile : (Row w p n).obj := (total x, pack (offsets x))

variable (F : Type) [Field F]

theorem cheap_entries (w p n : ℕ) :
    Cheap F (n + p) (2 * n + p + w) (entries w p n) (Row w p n) compile 140 := by
  let t := 2 * n + p + w
  have ht : w ≤ t := Nat.le_add_left _ _
  have h₁ : (header w p n).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
    simp only [header, Format.width_pair, Format.width_addr, pow_zero, one_mul]
    ring_nf
    omega
  have h₂ : (Format.pair (header w p n) (.addr w)).width ≤ 2 ^ 0 * (100 + t) ^ 2 := by
    simp only [header, Format.width_pair, Format.width_addr, pow_zero, one_mul]
    ring_nf
    omega
  have h₃ : (entries w p n).width ≤ 2 ^ n * (100 + t) ^ 2 := by
    rw [entries, Format.width_vec]
    exact Nat.mul_le_mul_left _ (by simpa using h₁)
  have strip := Cheap.map _ (fun _ : B n => (Cheap.id F h₁).snd.fst)
  have size := strip.comp (cheap_sum F ht)
  have offsets' := strip.comp (cheap_prefix F ht)
  have rekey : Cheap F 0 t (.pair (header w p n) (.addr w)) (Entry w p n)
      (fun x => (x.1.1, x.1.2.1, x.1.2.2, x.2)) 3 := by
    let key : (Entry w p n).pins → (Format.pair (header w p n) (.addr w)).pins
      | .inl i => .inl (.inl i)
      | .inr (.inl i) => .inl (.inr (.inl i))
      | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
      | .inr (.inr (.inr i)) => .inr i
    exact Cheap.project F h₂ (entry_width le_rfl) key (by rintro _ (i|i|i|i) <;> rfl)
  have h := (((Cheap.id F h₃).pair offsets').zip.comp (Cheap.map _ (fun _ => rekey)))
  have h' := (Peers.lift F h (Nat.le_add_right n p)).comp (cheap F w p n)
  exact ((Peers.lift F size (Nat.le_add_right n p)).pair h').mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.SpanPlan
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
open Coloring
variable (F : Type) [Field F] {m q t : ℕ}

theorem cheap_equal (hm : m ≤ t) (hq : 2 ^ q ≤ t) :
    Cheap F m t (Rows m q) (.vec m (Format.vec q (.vec q .bit)))
      (fun a x i j => decide (a x i = a x j)) 25 := by
  have cols (i j : B q) := ((column F hm hq i).pair (column F hm hq j)).zip
  have test (i j : B q) := (cols i j).comp (Cheap.map _ (fun _ => cheap_eq F hm))
  have all := Cheap.share _ (fun i => Cheap.share _ (test i) hq) hq
  let X := Format.vec q (.vec q (.vec m .bit))
  let Y := Format.vec m (Format.vec q (.vec q .bit))
  have hb : Y.width ≤ 2 ^ m * (100 + t) ^ 2 := by
    simp only [Y, Format.width_vec]
    rw [Format.width_bit, mul_one]
    apply Nat.mul_le_mul_left
    nlinarith only [Nat.mul_le_mul hq hq]
  have hc : X.width = Y.width := by simp only [X, Y, Format.width_vec]; ring
  have copy : Cheap F m t X Y (fun a x i j => a i j x) 3 :=
    Cheap.project F (hc.le.trans hb) hb (fun z => (z.2.1, z.2.2.1, z.1, z.2.2.2)) fun _ _ => rfl
  exact (all.comp copy).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Neighborhood
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private def count (h : ℕ) (x : B h → Bool) : B (h + 1) :=
  ⟨Control.histogram x true none, (Control.histogram_le ..).trans_lt
    (Nat.pow_lt_pow_right (by decide) (by omega))⟩

variable (F : Type) [Field F]

private theorem cheap_count (h : ℕ) : Cheap F h h (.vec h .bit) (.addr (h + 1)) (count h) 3 := by
  obtain ⟨L, hL⟩ := Layout.exists_tree .bit h
  have hc := (Control.prefix_net F h).comp (DNet.snd F _ _)
  have hr : Circuit F (.vec h .bit) (.addr (h + 1)) (count h)
      (500 * 2 ^ h * (h + 1) + wd (.pair (tree h (word (h + 1))) (word (h + 1)))) := by
    apply Circuit.of_dnet L.positions (.refl _) hc
    intro x
    change bits (word (h + 1)) (Control.bitPrefix h x).2 =
      bits (word (h + 1)) (Lookup.bits (h + 1) (Control.histogram (L.read x) true none))
    rw [(Control.prefix_eq h x _ (hL _)).2]
  refine ⟨_, hr, ?_⟩
  rw [Format.width_vec, Format.width_bit, Format.width_addr]
  simp only [wd, wd_word, wd_tree]
  have hh := Nat.mul_le_mul_right (h + 1) (Nat.one_le_pow h 2 (by decide))
  ring_nf at hh ⊢
  omega

private abbrev masks (h : ℕ) := Format.pair (.pair (.vec h .bit) (.vec h .bit)) (.vec h .bit)
abbrev Triple := Format.pair (.pair .bit .bit) .bit

private def marked (b : Bool) (x : Triple.obj) : Bool :=
  decide (x.1.1 = true ∧ x.1.2 = true ∧ x.2 = b)

theorem cheap_triple (h : ℕ) (f : Triple.obj → Bool) : Cheap F 0 h Triple .bit f 2 := by
  refine ⟨_, small (F := F) (A := Triple) (by simp [Triple]) _, ?_⟩
  simp only [Format.width_pair]
  rw [Format.width_bit]
  ring_nf
  omega

private theorem cheap_cmp (h : ℕ) :
    Cheap F h h (.pair (.addr (h + 1)) (.addr (h + 1))) .bit
      (fun x => !(decide (x.1 < x.2))) 3 := by
  refine ⟨_, (numeric_lt F (h + 1)).comp (small (F := F) (A := .bit) (by simp) Bool.not), ?_⟩
  rw [Format.width_pair, Format.width_addr, Format.width_bit]
  apply le_trans _ (Nat.le_mul_of_pos_left _ (Nat.two_pow_pos h))
  ring_nf; omega

theorem cheap_minority (h : ℕ) :
    Cheap F h h (.pair (.pair (.vec h .bit) (.vec h .bit)) (.vec h .bit)) .bit
      (fun x => minority x.1.1 x.1.2 x.2) 30 := by
  have hw : (masks h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
    simp only [Format.width_pair, Format.width_vec]
    rw [Format.width_bit, ← mul_add, ← mul_add, pow_one]
    apply Nat.mul_le_mul_left; omega
  have base := Cheap.id F hw
  have get := (base.fst.zip.pair base.snd).zip
  have hc (b : Bool) := (get.comp (Cheap.map _ (fun _ : B h => cheap_triple F h (marked b)))).comp
    (cheap_count F h)
  convert (((hc false).pair (hc true)).comp (cheap_cmp F h)).mono (d := 30) (by decide) using 1
  funext x
  apply Bool.eq_iff_iff.mpr
  simp [minority, count, Control.histogram_none, marked, Function.comp_def]

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

abbrev Weighted (h k r : ℕ) := Format.pair (GraphInput h k) (.vec h (.addr r))

private def reduce {r : ℕ} (v : B r) (b : Bool) : B r :=
  if b then half v + 1 else half v

private theorem reduce_val {r : ℕ} (v : B r) (b : Bool) (hb : b = true → odd v = true) :
    (reduce v b).val = v.val / 2 + if b then 1 else 0 := by
  cases b
  · rfl
  · have hv : v.val % 2 = 1 := of_decide_eq_true (hb rfl)
    have := v.isLt
    change (v.val / 2 + 1 % 2 ^ r) % 2 ^ r = v.val / 2 + 1
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt (by omega)]

variable {h k r : ℕ}

def halveStep (x : (Weighted h k r).obj) : (Weighted h k r).obj :=
  let a := fun i => odd (x.2 i)
  let c := split x.1.1.1 x.1.1.2 a
  (x.1, fun i => reduce (x.2 i) (a i && (c i == minority x.1.2 a c)))

private theorem halve_val (x : (Weighted h k r).obj) :
    Fin.val ∘ (halveStep x).2 = halve x.1.1.1 x.1.1.2 x.1.2 (Fin.val ∘ x.2) := by
  funext i
  exact reduce_val _ _ (fun h => (Bool.and_eq_true_iff.mp h).1)

theorem halve_steps (x : (Weighted h k r).obj) (d : ℕ) :
    (halveStep^[d] x).1 = x.1 ∧
    Fin.val ∘ (halveStep^[d] x).2 = (halve x.1.1.1 x.1.1.2 x.1.2)^[d] (Fin.val ∘ x.2) := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    refine ⟨ih.1, ?_⟩
    rw [halve_val, ih.1, ih.2]

variable (F : Type) [Field F]

private theorem unary {r : ℕ} {A : Format} {f : B r → A.obj}
    (hw : A.width ≤ 1 + r) (hc : Circuit F (.addr r) A f (1000 * (1 + r))) :
    Cheap F 0 r (.addr r) A f 3 := by
  refine ⟨_, hc, ?_⟩
  rw [Format.width_addr]
  ring_nf
  omega

private theorem cheap_reduce (r : ℕ) :
    Cheap F 0 r (.pair (.addr r) .bit) (.addr r) (fun x => reduce x.1 x.2) 10 := by
  have hw : (Format.pair (.addr r) .bit).width ≤ 2 ^ 0 * (100 + r) ^ 1 := by
    rw [Format.width_pair, Format.width_addr, Format.width_bit]; simp
  have haddr : (Format.addr r).width ≤ 1 + r := by simp
  have base := Cheap.id F hw
  have a := base.fst.comp (unary F haddr (numeric_half F r))
  have b := a.comp (unary F haddr (numeric_inc F r))
  exact (((b.pair a).pair base.snd).comp (cheap_select F r)).mono (by decide)

private theorem broadcast (h t : ℕ) :
    Cheap F h t .bit (.vec h .bit) (fun b _ => b) 1 := by
  apply Cheap.project (c := 0) F _ _ Prod.snd (fun _ _ => rfl)
  · rw [Format.width_bit, pow_zero, mul_one]
    exact Nat.one_le_pow h 2 (by decide)
  · rw [Format.width_vec, Format.width_bit, pow_zero]

theorem cheap_halve (h k r : ℕ) :
    Cheap F h (h + k + r) (Weighted h k r) (Weighted h k r) halveStep 160 := by
  let t := h + k + r
  have hw : (Weighted h k r).width ≤ 2 ^ h * (100 + t) ^ 2 := by
    rw [Format.width_pair, graph_width, Format.width_vec, Format.width_addr, ← mul_add]
    apply Nat.mul_le_mul_left
    dsimp [t]; ring_nf; omega
  have base := Cheap.id F hw
  have m := base.snd
  have bit := unary F (A := .bit) (by rw [Format.width_bit]; omega) (numeric_odd F r)
  have a := m.comp (Cheap.map _ (fun _ : B h => bit.widen (l := t) (by omega)))
  have c := (base.fst.fst.pair a).comp ((cheap_split F h k).widen (l := t) (by omega))
  have hm := cheap_minority F h
  have b := ((base.fst.snd.pair a).pair c).comp (hm.widen (l := t) (by omega))
  have args := ((a.pair c).zip.pair (b.comp (broadcast F h t))).zip
  have mark := cheap_triple F t (fun x => x.1.1 && (x.1.2 == x.2))
  have flag := args.comp (Cheap.map _ (fun _ : B h => mark))
  have next := (m.pair flag).zip.comp
    (Cheap.map _ (fun _ : B h => (cheap_reduce F r).widen (l := t) (by omega)))
  exact (base.fst.pair next).mono (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable (F : Type) [Field F] {h k r : ℕ}

private theorem cheap_join (A : Format) (ha : A.width ≤ r) :
    Cheap F h r (.pair (.vec h A) (.vec h A)) (.vec (h + 1) A)
      (fun x => join x.1 x.2) 3 := by
  have hw : 2 ^ h * (2 * A.width) ≤ 2 ^ h * (100 + r) ^ 2 := by
    apply Nat.mul_le_mul_left; nlinarith
  let p (ij : B (h + 1) × A.pins) :=
    Sum.map (fun i => (i, ij.2)) (fun i => (i, ij.2)) ((halves h).symm ij.1)
  apply Cheap.project (c := 2) F _ _ p
  · intro x ⟨i, j⟩
    obtain ⟨i | i, rfl⟩ := (halves h).surjective i <;>
      simp only [p, Equiv.symm_apply_apply, Sum.map_inl, Sum.map_inr] <;>
      change A.code (join x.1 x.2 _) j = _ <;>
      simp only [join, Function.comp_apply, Equiv.symm_apply_apply] <;> rfl
  · rw [Format.width_pair, Format.width_vec, ← mul_add, ← two_mul]
    exact hw
  · rw [Format.width_vec, pow_succ, mul_assoc]; exact hw

private theorem cheap_from_bit {A : Format} (ha : A.width ≤ r) (f : Bool → A.obj) :
    Cheap F 0 r .bit A f 2 := by
  have t : Install.Depends (A.code ∘ f ∘ Format.bit.code.symm) 1 := by
    intro i
    exact ⟨Finset.univ, by rfl, fun x y he => by rw [funext (fun j => he j (Finset.mem_univ _))]⟩
  refine ⟨_, t.bnet F, ?_⟩
  change 1 + A.width + (1 + 34 * A.width) ≤ _
  nlinarith

private def coeff (h d : ℕ) (rem : Bool) : B (h + 2) :=
  ⟨if rem then 2 ^ (h + 1) % d else 2 ^ (h + 1) / d, by
    have he : 2 ^ (h + 1) < 2 ^ (h + 2) := Nat.pow_lt_pow_right (by decide) (by omega)
    split
    · exact (Nat.mod_le ..).trans_lt he
    · exact (Nat.div_le_self ..).trans_lt he⟩

private abbrev extent (h k : ℕ) := (h + 1) + k + (h + 2)
private abbrev enlarged (h k : ℕ) := Weighted (h + 1) k (h + 2)

private def init (S : Finset (B k)) (d : ℕ) (x : (GraphInput h k).obj) : (enlarged h k).obj :=
  (((join x.1.1 (dummyLabel S), join x.1.2 (dummyLabel S)), dummy h),
    join (fun i => if x.2 i then coeff h d false else 0)
      (fun i => if i.val < S.card then coeff h d true else 0))

private theorem init_val (S : Finset (B k)) (d : ℕ) (x : (GraphInput h k).obj) :
    Fin.val ∘ (init S d x).2 = weights S d x.2 := by
  funext i
  obtain ⟨i | i, rfl⟩ := (halves h).surjective i <;>
    simp only [init, weights, join, Function.comp_apply, Equiv.symm_apply_apply,
      Sum.elim_inl, Sum.elim_inr] <;> split <;> rfl

private theorem cheap_init (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (extent h k) (GraphInput h k) (enlarged h k) (init S d) 20 := by
  let r := extent h k
  have ha : (Format.addr k).width ≤ r := by rw [Format.width_addr]; unfold r extent; omega
  have hz : (Format.addr (h + 2)).width ≤ r := by rw [Format.width_addr]; unfold r extent; omega
  have hw : (GraphInput h k).width ≤ 2 ^ h * (100 + r) ^ 2 := by
    rw [graph_width]
    apply Nat.mul_le_mul_left
    dsimp [r, extent]; ring_nf; omega
  have vec (A : Format) (ha : A.width ≤ r) : (Format.vec h A).width ≤ 2 ^ h * (100 + r) ^ 2 := by
    rw [Format.width_vec]; apply Nat.mul_le_mul_left; nlinarith
  have flag : (Format.vec (h + 1) .bit).width ≤ 2 ^ h * (100 + r) ^ 2 := by
    rw [Format.width_vec, Format.width_bit, mul_one, pow_succ]
    apply Nat.mul_le_mul_left; nlinarith
  have base := Cheap.id F hw
  have label := Cheap.const F hw (vec _ ha) (dummyLabel S)
  have add := cheap_join (h := h) F (.addr k) ha
  have left := (base.fst.fst.pair label).comp add
  have right := (base.fst.snd.pair label).comp add
  have graph := (left.pair right).pair (Cheap.const F hw flag (dummy h))
  have pick := cheap_from_bit F hz (fun b => if b then coeff h d false else 0)
  have real := base.snd.comp (Cheap.map _ (fun _ : B h => pick))
  have fill := Cheap.const F hw (vec _ hz) (fun i => if i.val < S.card then coeff h d true else 0)
  have nums := (real.pair fill).comp (cheap_join (h := h) F (.addr (h + 2)) hz)
  exact (graph.pair nums).mono (by decide)

private theorem cheap_one (r : ℕ) :
    Cheap F 0 r (.addr r) .bit (fun i => decide (i.val = 1)) 3 := by
  refine ⟨10 * r + 1, ?_, by rw [Format.width_addr, Format.width_bit]; ring_nf; omega⟩
  apply Circuit.of_dnet (.refl _) (.refl _) (Control.quotient_test F r 0 1)
  intro i
  simp only [Equiv.coe_refl, Function.comp_id, pow_zero, Nat.div_one]
  exact congrArg (fun j : B r => bits .bit (decide (j.val = 1))) (decode_addr r i).symm

private def finish (x : (enlarged h k).obj) (i : B h) : Bool :=
  decide ((x.2 (halves h (.inl i))).val = 1)

private theorem cheap_finish (h k : ℕ) :
    Cheap F h (extent h k) (enlarged h k) (.vec h .bit) finish 5 := by
  let A := Format.vec h (.addr (h + 2))
  have hw : (enlarged h k).width ≤ 2 ^ h * (100 + extent h k) ^ 2 := by
    rw [Format.width_pair, graph_width, Format.width_vec, Format.width_addr,
      ← mul_add, pow_succ, mul_assoc]
    apply Nat.mul_le_mul_left
    dsimp [extent]; ring_nf; omega
  have hv : A.width ≤ 2 ^ h * (100 + extent h k) ^ 2 := by
    rw [Format.width_vec, Format.width_addr]
    apply Nat.mul_le_mul_left
    dsimp [extent]; ring_nf; omega
  have extract := Cheap.project (A := enlarged h k) (D := A) F hw hv (f := fun x i => x.2 (halves h (.inl i)))
    (fun ij => Sum.inr (halves h (.inl ij.1), ij.2)) (fun _ _ => rfl)
  have test := (cheap_one F (h + 2)).widen (l := extent h k) (by unfold extent; omega)
  exact (extract.comp (Cheap.map _ (fun _ : B h => test))).mono (by decide)

private theorem recost {A D : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F (h + 1) r A D f c) : Cheap F h r A D f (c + 1) := by
  obtain ⟨m, hm, hw⟩ := hf
  refine ⟨m, hm, hw.trans ?_⟩
  rw [pow_succ, pow_succ', mul_assoc]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (by omega))

private theorem extent_cost {A D : Format} {f : A.obj → D.obj} {c : ℕ}
    (hf : Cheap F h (extent h k) A D f c) : Cheap F h (h + k) A D f (2 * c) := by
  obtain ⟨m, hm, hw⟩ := hf
  refine ⟨m, hm, hw.trans ?_⟩
  rw [pow_mul]
  apply Nat.mul_le_mul_left
  apply Nat.pow_le_pow_left
  dsimp [extent]; ring_nf; omega

theorem cheap_matching (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (.vec h .bit)
      (fun x => matching S d x.1.1 x.1.2 x.2) 400 := by
  have hc := cheap_halve F (h + 1) k (h + 2)
  have it := recost F (hc.iterate (r := h + 1) (by omega))
  have t := ((cheap_init F h k S d).comp it).comp (cheap_finish F h k)
  convert (extent_cost F t).mono (d := 400) (by decide) using 1
  funext x i
  have hv := (halve_steps (init S d x) (h + 1)).2
  rw [init_val] at hv
  exact congrArg (fun y : B (h + 1) → ℕ => decide (y (halves h (.inl i)) = 1)) hv.symm

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

variable (F : Type) [Field F]

private abbrev Mask (h : ℕ) := Format.vec h .bit
private abbrev Flags (h : ℕ) := Format.pair (Mask h) (Mask h)
private abbrev Local (h : ℕ) := Format.pair (.pair .bit .bit) (.addr h)
private abbrev Final (h : ℕ) := Format.pair (Flags h) (Perm h)

private theorem cheap_combine (h d : ℕ) : Cheap F 0 h (Local h) (.addr h)
    (fun x => combine d x.1.1 x.1.2 x.2) 30 := by
  have hw : (Local h).width ≤ 2 ^ 0 * (100 + h) ^ 1 := by simp [Local]
  have hw' : (Format.addr h).width ≤ 2 ^ 0 * (100 + h) ^ 1 := by simp
  have inp := Cheap.id F hw
  let z : B h := ⟨(d - 1) % 2 ^ h, Nat.mod_lt _ (Nat.two_pow_pos h)⟩
  have fixed := Cheap.const F hw hw' z
  have add : Cheap F 0 h (.pair (.addr h) (.addr h)) (.addr h) (fun x => x.1 + x.2) 3 :=
    ⟨_, numeric_add F h, by simp only [Format.width_pair, Format.width_addr]; ring_nf; omega⟩
  have inc : Cheap F 0 h (.addr h) (.addr h) (fun x => x + 1) 3 :=
    ⟨_, numeric_inc F h, by simp only [Format.width_addr]; ring_nf; omega⟩
  have dbl := (inp.snd.pair inp.snd).comp add
  have c := (((dbl.comp inc).pair dbl).pair inp.fst.snd).comp (cheap_select F h)
  have t := ((fixed.pair c).pair inp.fst.fst).comp (cheap_select F h)
  convert t.mono (d := 30) (by decide) using 1
  funext ⟨⟨p, q⟩, j⟩
  change combine d p q j = if p then z else if q then j + j + 1 else j + j
  cases p <;> cases q <;> apply Fin.ext <;> simp [combine, z, Fin.add_def, two_mul]

private def collect (h d : ℕ) (x : (Final h).obj) (i : B h) : B h :=
  combine d (x.1.1 i) (x.1.2 i) (x.2 i)

private theorem cheap_collect (h d : ℕ) :
    Cheap F h h (Final h) (Perm h) (collect h d) 32 := by
  have hw : (Final h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr,
      pow_one, ← mul_add]
    rw [Format.width_bit]
    gcongr
    omega
  have inp := Cheap.id F hw
  have args := (inp.fst.zip.pair inp.snd).zip
  exact (args.comp (Cheap.map _ (fun _ : B h => cheap_combine F h d))).mono (by decide)

private theorem cheap_rest : Cheap F 0 0 (.pair .bit .bit) .bit
    (fun x => x.1 && !x.2) 1 := by
  have h := DNet.table F (.pair .bit .bit) .bit (fun x => x.1 && !x.2) (by decide)
  exact ⟨1, Circuit.of_dnet (.refl _) (.refl _) h (by intro x; rfl), by simp⟩

private theorem cheap_double (k : ℕ) : Cheap F 0 k (.pair (.addr k) .bit) (.addr (k + 1))
    (fun x => double x.1 x.2) 3 :=
  ⟨_, numeric_double F k, by
    rw [Format.width_pair, Format.width_addr, Format.width_addr, Format.width_bit]; ring_nf; omega⟩

private noncomputable def prepare (h k : ℕ) (S : Finset (B k)) (d : ℕ)
    (x : (GraphInput h k).obj) : (Flags h).obj × (GraphInput h (k + 1)).obj :=
  let y := retired S d x.1.1 x.1.2 x.2
  let a := rest x.2 y
  let b := split x.1.1 x.1.2 a
  ((y, b), (nextEnd x.1.1 b, nextEnd x.1.2 b), a)

private theorem width_input (h k : ℕ) : (GraphInput h k).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
  rw [graph_width]
  gcongr
  ring_nf
  omega

private theorem cheap_prepare (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (.pair (Flags h) (GraphInput h (k + 1)))
      (prepare h k S d) 415 := by
  have hw := width_input h k
  have mask : (Mask h).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
    rw [Format.width_vec, Format.width_bit]
    gcongr
    ring_nf
    omega
  have inp := Cheap.id F hw
  have y : Cheap F h (h + k) (GraphInput h k) (Mask h)
      (fun x => retired S d x.1.1 x.1.2 x.2) 400 := by
    by_cases he : d % 2 = 0
    · simp only [retired, he, ite_true]
      exact (Cheap.const F hw mask (fun _ => false)).mono (by decide)
    · simp only [retired, he, ite_false]
      exact cheap_matching F h k S d
  have a := ((inp.snd.pair y).zip).comp
    (Cheap.map _ (fun _ : B h => (cheap_rest F).widen (l := h + k) (by omega)))
  have b := (inp.fst.pair a).comp (cheap_split F h k)
  have ext := Cheap.map _ (fun _ : B h => (cheap_double F k).widen (l := h + k) (by omega))
  have left := ((inp.fst.fst.pair b).zip).comp ext
  have right := ((inp.fst.snd.pair b).zip).comp ext
  exact ((y.pair b).pair ((left.pair right).pair a)).mono (by decide)

private theorem recurse_cost (fuel h k K : ℕ) (hk : h + k + fuel ≤ K) (S : Finset (B k)) (d : ℕ) :
    ∃ m, Circuit F (GraphInput h k) (Perm h) (fun x => recurse fuel S d x.1.1 x.1.2 x.2) m ∧
      (GraphInput h k).width + (Perm h).width + m ≤ (2 * fuel + 1) * (2 ^ h * (100 + K) ^ 415) := by
  induction fuel generalizing k d with
  | zero =>
    have ho : (Perm h).width ≤ 2 ^ h * (100 + (h + k)) ^ 2 := by
      rw [Format.width_vec, Format.width_addr]
      gcongr
      ring_nf
      omega
    have c := Cheap.const F (width_input h k) ho (fun _ => 0)
    obtain ⟨m, hm, le⟩ := (c.widen (l := K) (by omega)).mono (d := 415) (by decide)
    exact ⟨m, hm, by simpa only [mul_zero, zero_add, one_mul] using le⟩
  | succ n ih =>
    obtain ⟨a, ha, la⟩ := (cheap_prepare F h k S d).widen (l := K) (by omega)
    obtain ⟨b, hb, lb⟩ := ih (k + 1) (by omega) (enlarge S) (d / 2)
    obtain ⟨c, hc, lc⟩ := ((cheap_collect F h d).widen (l := K) (by omega)).mono
      (d := 415) (by decide)
    have net := (ha.comp ((Circuit.id F (Flags h)).par hb)).comp hc
    refine ⟨a + ((Flags h).width + b) + c, ?_, ?_⟩
    · simp only [recurse]
      exact net
    · rw [Format.width_pair (Flags h) _] at la
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, add_mul]
      omega

private theorem total_cost (h k c d : ℕ) (le : 2 + 2 * c ≤ d) :
    (2 * (h + 1) + 1) * (2 ^ h * (100 + (h + k + (h + 1))) ^ c) ≤ 2 ^ h * (100 + (h + k)) ^ d := by
  let x := 100 + (h + k)
  have ha : 100 + (h + k + (h + 1)) ≤ x ^ 2 := by unfold x; ring_nf; omega
  have hb : 2 * (h + 1) + 1 ≤ x ^ 2 := by unfold x; ring_nf; omega
  have hx : 0 < x := by omega
  calc
    _ ≤ x ^ 2 * (2 ^ h * (x ^ 2) ^ c) := Nat.mul_le_mul hb (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ha _))
    _ = 2 ^ h * x ^ (2 + 2 * c) := by rw [pow_add, pow_mul, mul_left_comm]
    _ ≤ 2 ^ h * x ^ d := Nat.mul_le_mul_left (2 ^ h) (Nat.pow_le_pow_right hx le)

theorem cheap_colours (h k : ℕ) (S : Finset (B k)) (d : ℕ) :
    Cheap F h (h + k) (GraphInput h k) (Perm h)
      (fun x => colours S d x.1.1 x.1.2 x.2) 860 := by
  obtain ⟨m, hm, hc⟩ := recurse_cost F (h + 1) h k (h + k + (h + 1)) le_rfl S d
  refine ⟨m, hm, hc.trans ?_⟩
  exact total_cost h k 415 860 (by decide)

end OAI.LinearAlgebra.MatrixExponent.Coloring
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Coloring

private theorem cheap_add (F : Type) [Field F] (h : ℕ) :
    Cheap F 0 h (.pair (.addr h) (.addr h)) (.addr h) (fun x => x.1 + x.2) 4 := by
  refine ⟨_, numeric_add F h, ?_⟩
  simp only [Format.width_pair, Format.width_addr]
  ring_nf
  omega

namespace Chart

variable (F : Type) [Field F] {h : ℕ} (p : Chart h)

private theorem width_perm : (Perm h).width ≤ 2 ^ h * (100 + h) ^ 1 := by
  simp [Perm]

private theorem width_mask : (Format.vec h .bit).width ≤ 2 ^ h * (100 + h) ^ 1 := by
  rw [Format.width_vec, Format.width_bit, pow_one]
  exact Nat.mul_le_mul_left _ (by omega)

private theorem read_table (h : ℕ) : Cheap F h h (.pair (Perm h) (Perm h)) (Perm h)
    (fun x => x.1 ∘ x.2) 8 :=
  Cheap.lookup F h h (.addr h) le_rfl (by rw [Format.width_addr])

private theorem route_cheap {b c : (Perm h).obj → (Perm h).obj} {n : ℕ}
    (hb : Cheap F h h (Perm h) (Perm h) b n) (hc : Cheap F h h (Perm h) (Perm h) c n) :
    Cheap F h h (Perm h) (Perm h) (fun y => p.route (b y) (c y)) (n + 20) := by
  have add := Cheap.map _ (fun _ : B h => cheap_add F h)
  have pos := ((hb.pair hc).zip).comp add
  have table := Cheap.const F (width_perm (h := h)) width_perm p.location
  have self := Cheap.const F (width_perm (h := h)) width_perm id
  have mask := Cheap.const F (width_perm (h := h)) width_mask p.mask
  have get := (table.pair pos).comp (read_table F h)
  have data := ((get.pair self).zip.pair mask).zip
  exact (data.comp (Cheap.map _ (fun _ : B h => cheap_select F h))).mono (by omega)

private theorem twice_height (h n m : ℕ) (hm : m = 2 * n) : (100 + (h + h)) ^ n ≤ (100 + h) ^ m := by
  rw [hm, pow_mul]
  exact Nat.pow_le_pow_left (by ring_nf; omega) n

private theorem label_bound
    (hl : Cheap F h (h + h) (GraphInput h h) (Perm h)
      (fun x => colours p.support p.degree x.1.1 x.1.2 x.2) 860) :
    Cheap F h h (GraphInput h h) (Perm h)
      (fun x => colours p.support p.degree x.1.1 x.1.2 x.2) 1720 := by
  obtain ⟨m, hm, hc⟩ := hl
  refine ⟨m, hm, hc.trans (Nat.mul_le_mul_left _ ?_)⟩
  exact twice_height h 860 1720 rfl

private theorem label_cheap
    (hl : Cheap F h (h + h) (GraphInput h h) (Perm h)
      (fun x => colours p.support p.degree x.1.1 x.1.2 x.2) 860) :
    Cheap F h h (Perm h) (Perm h) p.label 1721 := by
  have y := Cheap.id F (width_perm (h := h))
  have mask := Cheap.const F (width_perm (h := h)) width_mask p.mask
  have a := Cheap.const F (width_perm (h := h)) width_perm p.base
  have b := (a.pair y).comp (read_table F h)
  have q := ((a.pair b).pair mask).comp (label_bound F p hl)
  exact q.mono (d := 1721) (by decide)

private theorem routes_cheap
    (hl : Cheap F h (h + h) (GraphInput h h) (Perm h)
      (fun x => colours p.support p.degree x.1.1 x.1.2 x.2) 860) :
    Cheap F h h (Perm h) (Perm h) p.left 1741 ∧
    Cheap F h h (Perm h) (Perm h) p.right 1741 := by
  have y := Cheap.id F (width_perm (h := h))
  have a := Cheap.const F (width_perm (h := h)) width_perm p.base
  have b := (a.pair y).comp (read_table F h)
  have c := label_cheap F p hl
  have L := route_cheap F p (a.mono (d := 1721) (by decide)) c
  have R := route_cheap F p (b.mono (d := 1721) (by decide)) c
  exact ⟨L, R⟩

theorem run_cheap (inv : (B h → B h) → (B h → B h))
    (hi : Cheap F h h (Perm h) (Perm h) inv 100)
    (hl : Cheap F h (h + h) (GraphInput h h) (Perm h)
      (fun x => colours p.support p.degree x.1.1 x.1.2 x.2) 860) :
    Cheap F h h (Perm h) (.pair (Perm h) (.pair (Perm h) (Perm h))) (p.run inv) 1800 := by
  have y := Cheap.id F (width_perm (h := h))
  obtain ⟨L, R⟩ := routes_cheap F p hl
  have u := (y.pair (R.comp hi)).comp (read_table F h)
  have v := (R.pair (L.comp hi)).comp (read_table F h)
  exact (u.pair (v.pair L)).mono (by decide)

end Chart

theorem factors (F : Type) [Field F] : Factors F 1800 := by
  intro h X C A D _ _ _ _ s e
  obtain ⟨inv, hcost, hi⟩ := cheap_inverse F h
  obtain ⟨p, hp⟩ := chart_exists h X C A D s e inv hi
  exact ⟨p.run inv, p.run_cheap F inv hcost (cheap_colours F h h p.support p.degree), hp⟩

end OAI.LinearAlgebra.MatrixExponent.Coloring
end
end
