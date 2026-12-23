import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book020
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book025
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Tactic.SplitIfs
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} {h a g D T : ℕ} {L θ : ℝ}
variable (P : Board F x y h)

structure Cells (a g D T : ℕ) (L : ℝ) where
  V : Type
  [fv : Fintype V]
  seats : Fintype.card V * 2 ^ a ≤ 2 * P.seats
  A : Type
  [fa : Fintype A]
  size : (Fintype.card A : ℝ) * D * T ≤ 17 * L
  site : A ↪ V × Cell a
  cell : P.diagram.V → A
  mass : ∀ c, push cell P.charge c ≤ (D : ℝ) * T
  adj : V → Finset V
  sym : ∀ v z, z ∈ adj v → v ∈ adj z
  degree : ∀ v, (adj v).card ≤ g
  edge : ∀ e, let q := site (cell (P.diagram.source e))
    let p := site (cell (P.diagram.target e))
    p.2 = q.2 ∧ p.1 ∈ adj q.1

instance proofInstance028_1 : ProjectionType (@Cells.fv) := @Cells.fv
instance proofInstance028_2 : ProjectionType (@Cells.fa) := @Cells.fa

theorem Board.charge_nonneg (v : P.diagram.V) : 0 ≤ P.charge v :=
  (Nat.cast_nonneg _).trans (P.cover v)

abbrev Board.groupLoad (a : ℕ) (ha : a ≤ h) (v : P.V × Cell a) (i : Cell (h - a)) :=
  push (splitAddr P.V a ha ∘ P.place) P.charge (v, i)

abbrev Board.Plan (a : ℕ) (ha : a ≤ h) (g D T : ℕ) :=
  Grouping (inGroup a P.adj) (inGroup a P.adj) g g 1 ((D : ℝ) * T / 2) (P.groupLoad a ha)

theorem Board.groupBound (ha : a ≤ h) (ok : P.Ready g D T L θ) (v : P.V × Cell a) (i : Cell (h - a)) :
    0 ≤ P.groupLoad a ha v i ∧ P.groupLoad a ha v i ≤ (D : ℝ) * T / 2 := by
  refine ⟨push_nonneg _ _ P.charge_nonneg _, ?_⟩
  exact push_max _ (fun _ => True) P.charge _ (by positivity) (fun v => (ok.2.2.2 v).1)
    (by simp) ((splitAddr _ a ha).injective.comp P.one).injOn _

private theorem inGroup_sym (v z : P.V × Cell a) (hz : z ∈ inGroup a P.adj v) :
    v ∈ inGroup a P.adj z := by
  obtain ⟨he, hb⟩ := (mem_inGroup _ _ _ _).mp hz
  exact (mem_inGroup _ _ _ _).mpr ⟨P.sym _ _ he, hb.symm⟩

def Board.withCells (hg : 0 < g) (hD : 0 < D) (hT : 0 < T) (ha : a < h) (ok : P.Ready g D T L θ)
    (slack : (P.seats : ℝ) * D * T ≤ L * (2 : ℝ) ^ (h - a))
    (G : P.Plan a ha.le g D T) : Cells P a ((4 * g) ^ 300) D T L := by
  let f := splitAddr P.V a ha.le ∘ P.place
  let w v i := push f P.charge (v, i)
  let N := inGroup a P.adj
  let B := (D : ℝ) * T / 2
  have hb : 0 < B := by unfold B; positivity
  let loc (p : (P.V × Cell a) × Cell (h - a)) := G.loc p.1 p.2
  let place : G.Colony ↪ Site P.V (h - a) × Cell a :=
    ⟨splitSite ∘ G.site, splitSite.injective.comp G.site_injective⟩
  have eq : (2 : ℝ) ^ 1 * B = (D : ℝ) * T := by unfold B; ring
  have count : (Fintype.card G.Colony : ℝ) * D * T ≤ 17 * L := by
    have total : (∑ v, ∑ i, w v i) ≤ L := by
      rw [← Fintype.sum_prod_type (push f P.charge), sum_push]
      exact ok.2.1
    have hs : (Fintype.card (P.V × Cell a) : ℝ) * ((D : ℝ) * T) ≤ L := by
      apply le_of_mul_le_mul_right _ (by positivity : (0 : ℝ) < 2 ^ (h - a))
      refine le_trans ?_ slack
      simp only [Board.seats, Fintype.card_prod, card_cell, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
      have he : (2 : ℝ) ^ a * 2 ^ (h - a) = 2 ^ h := by rw [← pow_add, Nat.add_sub_of_le ha.le]
      rw [← he]
      exact le_of_eq (by ring)
    have hm := G.card_bound
    change (Fintype.card G.Colony : ℝ) ≤ Fintype.card (P.V × Cell a) + 16 * (∑ v, ∑ i, w v i) / ((2 : ℝ) ^ 1 * B) at hm
    rw [eq] at hm
    have ht := mul_le_mul_of_nonneg_right hm (show 0 ≤ (D : ℝ) * T by positivity)
    rw [add_mul, div_mul_cancel₀ _ (by positivity)] at ht
    linarith
  refine {
    V := Site P.V (h - a)
    seats := ?_
    A := G.Colony
    size := count
    site := place
    cell := loc ∘ f
    mass := ?_
    adj := near P.adj g
    sym := near_symm P.sym g
    degree := near_card P.adj g hg ok.1
    edge := ?_ }
  · refine (Nat.mul_le_mul_right _ (Site.card P.V (h - a))).trans_eq ?_
    unfold Board.seats
    have he : (2 : ℕ) ^ (h - a) * 2 ^ a = 2 ^ h := by rw [← pow_add, Nat.sub_add_cancel ha.le]
    rw [← he]
    ring
  · intro c
    rw [← push_comp]
    refine le_trans ?_ eq.le
    have hm := G.here_load hb.le (G.site c)
    simp only [Grouping.here, G.site_injective.eq_iff] at hm
    refine le_trans ?_ hm
    exact sum_le_sum (fun p _ => by unfold loc; split_ifs <;> rfl)
  · intro e
    let v := P.place (P.diagram.source e)
    let z := P.place (P.diagram.target e)
    obtain ⟨he, hz⟩ := P.edge e
    change z.2 = v.2 at he
    have h' : (z.1, ancestor ha.le z.2) ∈ N (v.1, ancestor ha.le v.2) :=
      (mem_inGroup _ _ _ _).mpr ⟨hz, congrArg (ancestor ha.le) he⟩
    have hd := G.here_full (inGroup_sym P) le_rfl h' (suffix a v.2)
    have hm := split_near P.adj g hd
    change (splitSite (G.here (z.1, ancestor ha.le z.2) (suffix a z.2))).2 = _ ∧
      (splitSite (G.here (z.1, ancestor ha.le z.2) (suffix a z.2))).1 ∈ _
    rw [congrArg (suffix a) he]
    exact ⟨hm.1.symm, hm.2⟩

theorem cells (hg : 0 < g) (hD : 0 < D) (hT : 0 < T) (ha : a < h) (ok : P.Ready g D T L θ)
    (slack : (P.seats : ℝ) * D * T ≤ L * (2 : ℝ) ^ (h - a)) :
    Nonempty (Cells P a ((4 * g) ^ 300) D T L) := by
  let N := inGroup a P.adj
  have hd v : (N v).card ≤ g := by simpa [N, inGroup] using ok.1 v.1
  obtain ⟨G⟩ := pack_group N N g g hg hg (inGroup_sym P) (inGroup_sym P) (fun _ => subset_rfl) hd hd
    (le_refl 1) (by omega : 1 ≤ h - a) _ (by positivity) _ (P.groupBound ha.le ok)
  exact ⟨P.withCells hg hD hT ha ok slack G⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Finset
open scoped Classical

variable {F V : Type} [Field F] {x y : Wire}

private def forget (T : Type) : (Σ _ : T, Unit) ≃ T where
  toFun := Sigma.fst
  invFun t := ⟨t, ()⟩
  left_inv _ := rfl
  right_inv _ := rfl

def ident (F : Type) [Field F] (x y : Wire) : Border F (slots x ⊕ slots y) x y x y where
  table _ := ⟨.bit, .bit, fun i j => if i = j then 1 else 0⟩
  src := forget _
  dst := (forget _).trans (Equiv.sumComm _ _)

theorem ident_tensor (t : slots x ⊕ slots y) : (ident F x y).tensor t = t := by
  cases t <;> rfl

private theorem weight_ident (s u : Val x) (t v : Val y) :
    (ident F x y).weight s t u v = if s = u ∧ t = v then 1 else 0 := by
  unfold Border.weight
  rw [Fintype.prod_sum_type]
  change (∏ i, if bits x s i = bits x u i then (1 : F) else 0) *
    (∏ j, if bits y v j = bits y t j then 1 else 0) = _
  have delta (a : Wire) (b c : Val a) :
      (∏ i, if bits a b i = bits a c i then (1 : F) else 0) = if b = c then 1 else 0 := by
    by_cases h : b = c
    · simp [h]
    · obtain ⟨i, hi⟩ := Function.ne_iff.mp ((bits a).injective.ne h)
      rw [ite_eq_right h]
      exact prod_eq_zero (mem_univ i) (ite_eq_right hi)
  simp only [delta, eq_comm (a := v), ite_mul, one_mul, zero_mul, ite_and]

variable (G : Diagram F x y)

theorem eval_ident : ((ident F x y).attach G).eval = G.eval := by
  funext s t
  rw [Border.eval_attach]
  simp [weight_ident, ite_and, mul_ite]

theorem port_ident (i : slots x ⊕ slots y) : portEnd ((ident F x y).attach G) i = Sum.inr i := by
  cases i <;> rfl

variable [Fintype V] (o : G.V → V)

theorem port_coarsen (i : slots x ⊕ slots y) :
    portEnd (G.coarsen o) i = o (portEnd G i) := by cases i <;> rfl

theorem arity_coarsen (v : V) : (G.coarsen o).arity v ≤ push o (fun i => (G.arity i : ℝ)) v := by
  let f := fun i => (o (G.source i), o (G.target i))
  let e : (G.coarsen o).E ↪ G.E := Function.Embedding.subtype _
  have ha := site_arity (G.coarsen o) id v
  have h₁ : push id (fun i : (G.coarsen o).V => ((G.coarsen o).arity i : ℝ)) v =
      (G.coarsen o).arity v := by simp [push]
  rw [h₁] at ha
  rw [ha, site_arity]
  apply add_le_add
  · simp only [port_load, Function.id_comp]
    rw [show portEnd (G.coarsen o) = o ∘ portEnd G from funext (port_coarsen _ _)]
  · exact Nat.cast_le.mpr (degree_select f e v)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Cells

open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g D T : ℕ} {L : ℝ}
variable {P : Board F x y h} (C : Cells P a g D T L) (bin : P.diagram.V → Fin D)

abbrev Slot := C.A × Option (Fin D)
abbrev before (P : Board F x y h) := (ident F x y).attach P.diagram

def pack (v : P.diagram.V) : C.A × Fin D := (C.cell v, bin v)

def seat : (before P).V → C.Slot
  | .inl v => (C.cell v, some (bin v))
  | .inr q => (C.cell (portEnd P.diagram q), none)

abbrev grouped := (before P).coarsen (C.seat bin)
abbrev stations := (C.grouped bin).prune

def place (v : (C.stations bin).V) := C.site v.val.1

theorem evaluation : ∃ c : F, ∀ x y,
    c * (C.stations bin).eval x y = P.diagram.eval x y := by
  obtain ⟨c, hc⟩ := (C.grouped bin).eval_prune
  refine ⟨c, fun x y => (hc _ _).trans ?_⟩
  rw [Diagram.eval_coarsen, eval_ident]

theorem port (q : slots x ⊕ slots y) :
    (portEnd (C.stations bin) q).val = (C.cell (portEnd P.diagram q), none) := by
  cases q <;> rfl

theorem loopless (e : (C.stations bin).E) :
    (C.stations bin).source e ≠ (C.stations bin).target e :=
  fun h => e.property (congrArg Subtype.val h)

theorem contact (e : (C.stations bin).E) :
    let p := C.place bin ((C.stations bin).source e)
    let q := C.place bin ((C.stations bin).target e)
    q.2 = p.2 ∧ (q.1 = p.1 ∨ q.1 ∈ C.adj p.1) := by
  rcases e with ⟨i|j|k, _⟩
  · exact ⟨(C.edge i).1, .inr (C.edge i).2⟩
  · exact ⟨rfl, .inl rfl⟩
  · exact ⟨rfl, .inl rfl⟩

def estimate (q : C.Slot) : ℝ :=
  q.2.elim (2 * exterior P.diagram C.cell q.1)
    (fun i => push (C.pack bin) P.charge (q.1, i))

omit [Field F] in
theorem estimate_nonneg (q : C.Slot) : 0 ≤ C.estimate bin q := by
  obtain ⟨c, _|i⟩ := q
  · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
  · exact push_nonneg _ _ P.charge_nonneg _

theorem arity (v : (C.stations bin).V) : (C.stations bin).arity v ≤ C.estimate bin v.1 := by
  refine (arity_coarsen (before P) (C.seat bin) v.val).trans ?_
  unfold push
  rw [Fintype.sum_sum_type]
  obtain ⟨⟨c, _|i⟩, hv⟩ := v
  · simp only [seat, Prod.mk.injEq, reduceCtorEq, and_false, ite_false, sum_const_zero, zero_add,
      and_true]
    change _ ≤ 2 * (exterior P.diagram C.cell c : ℝ)
    rw [port_load, push, mul_sum]
    apply sum_le_sum
    intro q _
    change (if C.cell (portEnd P.diagram q) = c then (2 : ℝ) else 0) ≤ _
    simp [Function.comp_apply, mul_ite]
  · simp only [seat, Prod.mk.injEq, reduceCtorEq, and_false, ite_false, sum_const_zero, add_zero,
      Option.some.injEq]
    apply sum_le_sum
    intro v _
    simp only [pack, Prod.mk.injEq]
    split_ifs
    · exact P.cover v
    · exact le_rfl

omit [Field F] in
theorem exterior_le (c : C.A) : (exterior P.diagram C.cell c : ℝ) ≤ (D : ℝ) * T := calc
  _ ≤ push C.cell (fun v => (P.diagram.arity v : ℝ)) c := by
    rw [site_arity]
    exact le_add_of_nonneg_right (Nat.cast_nonneg _)
  _ ≤ push C.cell P.charge c := push_le_push _ P.cover _
  _ ≤ _ := C.mass c

omit [Field F] in
theorem cell_estimate (c : C.A) : (∑ i, C.estimate bin (c, i)) ≤ 3 * (D : ℝ) * T := by
  rw [Fintype.sum_option]
  change 2 * (exterior P.diagram C.cell c : ℝ) + (∑ i, push (C.pack bin) P.charge (c, i)) ≤ _
  rw [← push_fst, push_comp, show Prod.fst ∘ C.pack bin = C.cell from rfl]
  linarith [C.exterior_le c, C.mass c]

omit [Field F] in
theorem estimate_squares
    (bound : ∑ z, (push (C.pack bin) P.charge z) ^ 2 ≤ 3 * L * T)
    (exposed : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) :
    (∑ z, (C.estimate bin z) ^ 2) ≤ 7 * L * T := by
  have he : (∑ c, (exterior P.diagram C.cell c : ℝ)) = wd x + wd y := by
    simp only [port_load, sum_push, sum_const, card_univ, nsmul_eq_mul, mul_one,
      Fintype.card_sum, card_slots, Nat.cast_add]
  have he' : (∑ c, (2 * (exterior P.diagram C.cell c : ℝ)) ^ 2) ≤ 4 * L * T := calc
    _ ≤ ∑ c, 4 * ((D : ℝ) * T) * exterior P.diagram C.cell c := by
      apply sum_le_sum
      intro c _
      nlinarith only [mul_le_mul_of_nonneg_right (C.exterior_le c)
        (Nat.cast_nonneg (α := ℝ) (exterior P.diagram C.cell c))]
    _ ≤ _ := by
      rw [← mul_sum, he]
      rw [Nat.cast_add] at exposed
      linarith only [mul_le_mul_of_nonneg_right exposed (Nat.cast_nonneg (α := ℝ) T)]
  rw [Fintype.sum_prod_type]
  simp_rw [Fintype.sum_option]
  rw [sum_add_distrib]
  rw [Fintype.sum_prod_type] at bound
  exact (add_le_add he' bound).trans_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Cells
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Cells

open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g D T R : ℕ} {L : ℝ}
variable {P : Board F x y h} (C : Cells P a g D T L) (bin : P.diagram.V → Fin D)

theorem count_slots (s : Finset C.V) (i : Cell a) (p : (C.stations bin).V → Prop)
    [DecidablePred p]
    (hp : ∀ v, p v → (C.place bin v).1 ∈ s ∧ (C.place bin v).2 = i) :
    Fintype.card {v // p v} ≤ s.card * (D + 1) := by
  let f (v : {v // p v}) : s × Option (Fin D) :=
    (⟨(C.place bin v.1).1, (hp _ v.2).1⟩, v.1.val.2)
  have inj : Function.Injective f := by
    intro v w he
    have ha := congrArg (fun t : s × Option (Fin D) => t.1.val) he
    have hz := (hp _ v.2).2.trans (hp _ w.2).2.symm
    have hb := congrArg Prod.snd he
    exact Subtype.ext (Subtype.ext (Prod.ext (C.site.injective (Prod.ext ha hz)) hb))
  simpa [Fintype.card_prod] using Fintype.card_le_of_injective f inj

omit [Field F] in
private theorem width_pos {G : Diagram F x y} {v w : G.V} (h : 0 < G.width v w) :
    ∃ e, G.source e = v ∧ G.target e = w := by
  obtain ⟨e⟩ := Fintype.card_pos_iff.mp h
  exact ⟨e.1, e.2⟩

private theorem contacts (v : (C.stations bin).V) :
    Fintype.card {w // 0 < (C.stations bin).width v w ∨ 0 < (C.stations bin).width w v} ≤
      (g + 1) * (D + 1) := by
  let p := C.place bin v
  let s := insert p.1 (C.adj p.1)
  have hs : s.card ≤ g + 1 := (card_insert_le _ _).trans (Nat.add_le_add_right (C.degree p.1) _)
  refine le_trans (C.count_slots bin s p.2 _ ?_) (Nat.mul_le_mul_right _ hs)
  intro w hw
  rw [show s = insert p.1 (C.adj p.1) from rfl, mem_insert]
  rcases hw with hw | hw
  · obtain ⟨e, hs, ht⟩ := width_pos hw
    have he := C.contact bin e
    rw [hs, ht] at he
    exact ⟨he.2, he.1⟩
  · obtain ⟨e, hs, ht⟩ := width_pos hw
    have he := C.contact bin e
    rw [hs, ht] at he
    exact ⟨he.2.imp Eq.symm (C.sym _ _), he.1.symm⟩

abbrev padded (R : ℕ) := (C.stations bin).pad R

theorem arity_padded (hg : g < D) (hR : R * D ^ 2 ≤ T) (v : (C.stations bin).V) :
    ((C.padded bin R).arity v : ℝ) ≤ C.estimate bin v.1 + 4 * T := by
  have hm : 2 * R * ((g + 1) * (D + 1)) ≤ 4 * T := calc
    _ ≤ 2 * R * (D * (2 * D)) := by gcongr <;> omega
    _ = 4 * (R * D ^ 2) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hR
  have hx : (C.padded bin R).arity v ≤ (C.stations bin).arity v + 4 * T :=
    ((C.stations bin).arity_pad R v).trans (Nat.add_le_add_left
      ((Nat.mul_le_mul_left (2 * R) (C.contacts bin v)).trans hm) _)
  exact (Nat.cast_le.mpr hx).trans (by push_cast; exact add_le_add_left (C.arity bin v) _)

private theorem sum_slots (f : C.Slot → ℝ) (hf : ∀ z, 0 ≤ f z) :
    (∑ v : (C.stations bin).V, f v.1) ≤ ∑ z, f z := by
  let e : (C.stations bin).V ↪ C.Slot := Function.Embedding.subtype _
  change (∑ v : (C.stations bin).V, f (e v)) ≤ _
  rw [← sum_map]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun z _ _ => hf z

theorem padded_mass (hg : g < D) (hR : R * D ^ 2 ≤ T) (p : C.V × Cell a) :
    push (C.place bin) (fun v => ((C.padded bin R).arity v : ℝ)) p ≤ 100 * (D : ℝ) * T := by
  let f (z : C.Slot) := if C.site z.1 = p then C.estimate bin z + 4 * T else 0
  have hf z : 0 ≤ f z := by
    have := C.estimate_nonneg bin z
    unfold f
    positivity
  refine le_trans ?_ ((C.sum_slots bin f hf).trans ?_)
  · apply sum_le_sum
    intro v _
    by_cases h : C.site v.1.1 = p
    · simpa only [f, place, h, ite_true] using C.arity_padded bin hg hR v
    · simp only [f, place, h, ite_false, le_refl]
  rw [Fintype.sum_prod_type]
  by_cases hp : ∃ c, C.site c = p
  · obtain ⟨c, rfl⟩ := hp
    rw [Fintype.sum_eq_single c]
    swap
    · intro b hb
      simp [f, hb]
    simp only [f, ite_true, sum_add_distrib, sum_const, card_univ, Fintype.card_option, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
    have ht : (T : ℝ) ≤ D * T := le_mul_of_one_le_left (by positivity)
      (by exact_mod_cast (show 1 ≤ D by omega))
    nlinarith only [ht, C.cell_estimate bin c, Nat.cast_nonneg (α := ℝ) T]
  · have hn c : C.site c ≠ p := fun he => hp ⟨c, he⟩
    simp only [f, hn, ite_false, sum_const_zero]
    positivity

theorem padded_squares (hg : g < D) (hR : R * D ^ 2 ≤ T)
    (budget : ∑ z, (C.estimate bin z) ^ 2 ≤ 7 * L * T) :
    (∑ v, ((C.padded bin R).arity v : ℝ) ^ 2) ≤ 10000 * L * T := by
  let f (z : C.Slot) := 2 * (C.estimate bin z) ^ 2 + 32 * (T : ℝ) ^ 2
  have hf z : 0 ≤ f z := by unfold f; positivity
  refine le_trans ?_ ((C.sum_slots bin f hf).trans ?_)
  · apply sum_le_sum
    intro v _
    have he := C.arity_padded bin hg hR v
    have := pow_le_pow_left₀ (Nat.cast_nonneg _) he 2
    unfold f
    nlinarith only [this, sq_nonneg (C.estimate bin v.1 - 4 * T)]
  have hL : 0 ≤ L := by
    have hn : (0 : ℝ) ≤ (Fintype.card C.A : ℝ) * D * T := by positivity
    linarith [C.size]
  have count : Fintype.card C.Slot ≤ 2 * Fintype.card C.A * D := by
    simp only [Slot, Fintype.card_prod, Fintype.card_option, Fintype.card_fin]
    rw [mul_comm 2, mul_assoc]
    exact Nat.mul_le_mul_left _ (by omega)
  have hcount : (Fintype.card C.Slot : ℝ) * T ≤ 34 * L := by
    have hx := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr count) (Nat.cast_nonneg (α := ℝ) T)
    push_cast at hx
    linarith only [hx, C.size]
  have ht := mul_le_mul_of_nonneg_right hcount (Nat.cast_nonneg (α := ℝ) T)
  simp only [f, sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul]
  nlinarith only [budget, ht, mul_nonneg hL (Nat.cast_nonneg (α := ℝ) T)]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Cells
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h a g D T R : ℕ} {L θ : ℝ}

def Cells.input {P : Board F x y h} (C : Cells P a g D T L)
    (hg : g < D) (hR : 0 < R) (hr : R * D ^ 2 ≤ T)
    (hL : 0 ≤ L) (ext : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) (b : P.diagram.V → Fin D)
    (hb' : ∑ z, (push (C.pack b) P.charge z) ^ 2 ≤ 3 * L * T) :
    Input F x y a D T R g (10000 * L) := by
  let G := C.stations b
  let p := C.place b
  let mobile (v : G.V) := v.val.2 ≠ none
  have present : (univ.image p).card ≤ Fintype.card C.A := by
    refine (card_le_card (t := univ.image C.site) ?_).trans card_image_le
    rintro z hz
    obtain ⟨v, _, rfl⟩ := mem_image.mp hz
    exact mem_image_of_mem _ (mem_univ v.val.1)
  have fixed : Fintype.card {v : G.V // ¬mobile v} ≤ Fintype.card C.A := by
    apply Fintype.card_le_of_injective (fun v : {v : G.V // ¬mobile v} => v.val.val.1)
    intro v w he
    exact Subtype.ext (Subtype.ext (Prod.ext he ((not_ne_iff.mp v.2).trans (not_ne_iff.mp w.2).symm)))
  have hsize (m : ℕ) (hm : m ≤ Fintype.card C.A) : (m : ℝ) * D * T ≤ 10000 * L := calc
    _ ≤ (Fintype.card C.A : ℝ) * D * T := by gcongr
    _ ≤ _ := C.size.trans (by linarith)
  exact {
    V := C.V
    diagram := G.pad R
    place := p
    adj := C.adj
    sym := C.sym
    degree := C.degree
    edge e := by
      obtain ⟨i, h₁, h₂⟩ := G.contact_pad R e
      rw [← h₁, ← h₂]
      exact C.contact b i
    loopless e := by
      obtain ⟨i, h₁, h₂⟩ := G.contact_pad R e
      rw [← h₁, ← h₂]
      exact C.loopless b i
    positive v := v.property.trans_le (G.arity_le_pad R v)
    width := G.divisible_pad hR
    mobile := mobile
    ext t := by
      have hv : portEnd (G.pad R) t = portEnd G t := by cases t <;> rfl
      unfold mobile
      rw [hv, C.port b]
      exact not_not.mpr rfl
    occupied := by exact_mod_cast hsize _ present
    immobile := by
      have hh := hsize _ fixed
      simp only [Fintype.card_eq_nat_card] at hh ⊢
      exact_mod_cast hh
    count m := by
      have hx := C.count_slots b {m.1} m.2 (fun v => C.place b v = m)
        (fun _ he => by rw [he]; simp)
      rw [card_singleton, one_mul] at hx
      exact hx.trans (by omega)
    mass := C.padded_mass b hg hr
    squares := C.padded_squares b hg hr (C.estimate_squares b hb' ext) }

private theorem Cells.prepare {P : Board F x y h} (C : Cells P a g D T L)
    (hg : g < D) (hR : 0 < R) (hr : R * D ^ 2 ≤ T)
    (sum : ∑ v, P.charge v ≤ L) (sq : ∑ v, P.charge v ^ 2 ≤ L * T)
    (ext : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) :
    ∃ (Q : Input F x y a D T R g (10000 * L)) (c : F),
      (∀ i j, c * Q.diagram.eval i j = P.diagram.eval i j) ∧
      Fintype.card Q.V * 2 ^ a ≤ 2 * P.seats := by
  obtain ⟨b, hb⟩ := bins C.cell P.charge D T (by omega) P.charge_nonneg C.mass
  have hb' : ∑ z, (push (C.pack b) P.charge z) ^ 2 ≤ 3 * L * T := by
    refine hb.trans ?_
    linarith only [sq, mul_le_mul_of_nonneg_left sum (Nat.cast_nonneg (α := ℝ) T)]
  let G := C.stations b
  let Q := C.input hg hR hr ((sum_nonneg fun v _ => P.charge_nonneg v).trans sum) ext b hb'
  obtain ⟨c, hc⟩ := C.evaluation b
  refine ⟨Q, c, fun i j => ?_, C.seats⟩
  change c * (G.pad R).eval i j = _
  rw [G.eval_pad]
  exact hc i j

theorem prepare (P : Board F x y h) (hg : 0 < g) (hd : (4 * g) ^ 300 < D) (ht : 0 < T)
    (hR : 0 < R) (hr : R * D ^ 2 ≤ T) (ha : a < h) (ok : P.Ready g D T L θ)
    (slack : (P.seats : ℝ) * D * T ≤ L * (2 : ℝ) ^ (h - a)) (ext : ((wd x + wd y : ℕ) : ℝ) * D ≤ L) :
    ∃ (Q : Input F x y a D T R ((4 * g) ^ 300) (10000 * L)) (c : F),
      (∀ i j, c * Q.diagram.eval i j = P.diagram.eval i j) ∧
      Fintype.card Q.V * 2 ^ a ≤ 2 * P.seats := by
  obtain ⟨C⟩ := cells P hg (by omega) ht ha ok slack
  exact C.prepare hd hR hr ok.2.1 ok.2.2.1 ext

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

open Finset

def localDegree := (4 * 5 : ℕ) ^ 300

theorem localDegree_large : 8 ≤ localDegree := by
  unfold localDegree
  generalize he : 300 = n
  exact (by decide : 8 ≤ 4 * 5).trans (Nat.le_self_pow (by omega : n ≠ 0) _)

variable {F : Type} [Field F] {δ : ℝ}

theorem Design.step (p : Design δ) (T R H n : ℕ) (θ : ℝ)
    (hD : localDegree < p.D) (ht : 0 < T) (hR : 0 < R) (hr' : R * p.D ^ 2 ≤ T)
    (hH : 2 * H ≤ p.overhead) (hd : p.D ≤ p.overhead) (hs : p.steps = n + 1) (hf : p.floor ≤ θ)
    (next : ∀ (x y : Wire) (h a r : ℕ) (L : ℝ)
      (Q : Input F x y h p.D T R localDegree (10000 * L)),
      a + n * r ≤ h → H ≤ 2 ^ r → (H : ℝ) * T * (Fintype.card Q.V * 2 ^ h : ℕ) ≤ L * (2 : ℝ) ^ r →
      Expansion Q.diagram.eval (H * (1 + Nat.clog 2 (T + 1))*⌈L / (T : ℝ)⌉₊) (fun S : Board F x y a =>
        S.Ready 4 p.D (2 ^ p.growth * T) (L / 2 ^ p.gain) θ ∧ S.seats ≤ H * (Fintype.card Q.V * 2 ^ h))) :
    p.Works F T := by
  intro x y h P r a L ok ha hsize ext slack
  have hr : 0 < r := by
    by_contra! h
    have := p.overhead_large
    rw [show r = 0 by omega, pow_zero] at hsize
    omega
  have hL : 0 ≤ L := (by positivity : 0 ≤ ((wd x + wd y : ℕ) : ℝ) * p.D).trans ext
  let b := a + n * r
  have hb : b + r ≤ h := by
    rw [hs, add_mul, one_mul] at ha
    unfold b
    omega
  have budget : (P.seats : ℝ) * p.D * T ≤ L * (2 : ℝ) ^ (h - b) := calc
    _ = (p.D : ℝ) * T * P.seats := by ring
    _ ≤ (p.overhead : ℝ) * T * P.seats := by gcongr
    _ ≤ L * (2 : ℝ) ^ r := slack
    _ ≤ _ := by gcongr <;> solve | norm_num | omega
  obtain ⟨Q, c, he, hq⟩ := prepare P (by decide : 0 < 5) hD ht hR hr' (by omega : b < h) ok budget ext
  have cap : H * (Fintype.card Q.V * 2 ^ b) ≤ p.overhead * P.seats := calc
    _ ≤ H * (2 * P.seats) := Nat.mul_le_mul_left _ hq
    _ = 2 * H * P.seats := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hH
  have hsl : (H : ℝ) * T * (Fintype.card Q.V * 2 ^ b : ℕ) ≤ L * (2 : ℝ) ^ r := by
    have ht' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr cap) (Nat.cast_nonneg (α := ℝ) T)
    simp only [Nat.cast_mul] at ht' ⊢
    linarith
  obtain ⟨I, _, Q', coeff, hI, he', out⟩ := next x y b a r L Q le_rfl (by omega) hsl
  refine ⟨I, inferInstance, Q', fun i => c * coeff i, hI.trans ?_, ?_, ?_⟩
  · unfold bits
    gcongr; omega
  · intro x y
    simp only [mul_assoc, ← mul_sum, he', he]
  · exact fun i => ⟨(out i).1.relax (by decide) le_rfl hf, (out i).2.trans cap⟩

theorem design (tag : Radix.WideTag F) (law : LocalLaw F 10) (hδ : 0 < δ) (hδ' : δ ≤ 1) :
    ∃ (p : Design δ) (A T₀ : ℕ) (M : Type) (_ : Field M) (_ : Finite M) (_ : Algebra F M),
      ∀ T ≥ T₀, ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra M K),
        A * (1 + T) ^ A ≤ Fintype.card K → p.Works K T := by
  obtain ⟨D, n, v, b, H, θ, hD, hn, hv, hb, hvb, hθ, A, M, _, _, _, hm⟩ :=
    downstream tag law hδ hδ' localDegree (by have := localDegree_large; omega)
  let p : Design δ :=
    ⟨D, n + 1, v, b, 2 * H + D, min θ 4, localDegree_large.trans hD.le, by omega, hv, hb,
      by have := localDegree_large; omega, lt_min hθ (by norm_num), min_le_right _ _, hvb⟩
  obtain ⟨T₀, hcut⟩ := Filter.eventually_atTop.mp hm
  refine ⟨p, A, T₀ + 1, M, inferInstance, inferInstance, inferInstance, ?_⟩
  intro T hT K _ _ _ large
  obtain ⟨R, hR, hr, ok⟩ := hcut T (by omega)
  exact p.step T R H n θ hD (by omega) hR hr (Nat.le_add_right _ _) (Nat.le_add_left _ _)
    rfl (min_le_left _ _) (ok K inferInstance inferInstance inferInstance large)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing Filter

variable {δ : ℝ} {p : Design δ} {M n T₀ : ℕ} {a b ξ : ℝ}

def Levels.Terminal {K : Type} [Field K] {x y : Wire} (v : Levels p M)
    (k : Val x → Val y → K) (m : ℕ) : Prop :=
  Expansion (power k v.batch) (v.selector m)
    (fun Q : Board K _ _ v.remaining =>
      Q.Ready 5 p.D v.finalWidth (v.finalBudget m) p.floor ∧
        Q.seats ≤ p.overhead ^ v.j * v.allocation m)

theorem Levels.Suits.mass {v : Levels p M} (h : v.Suits n T₀ a b ξ) (m : ℕ) :
    v.finalBudget m ≤ 32 * (m : ℝ) * (v.stack + 1) * v.batch * (Nat.clog 2 n : ℝ) ^ (-a) := by
  obtain ⟨_, hh, _, _, _, _, _, hb, _⟩ := h
  rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv]
  unfold Levels.finalBudget
  have eq : (v.allocation m : ℝ) * 2 ^ v.stack = 32 * (m : ℝ) * (v.stack + 1) * v.batch := by
    unfold Levels.allocation Levels.batch
    push_cast
    ring
  rw [eq]
  gcongr

private theorem exterior_limit {e D m j : ℕ} {H a : ℝ} (hh : 1 < H)
    (he : (e : ℝ) ≤ m * H ^ (-(2 * a))) (hsize : (D : ℝ) * (2 : ℝ) ^ j ≤ H ^ (2 * a)) :
    e * D * 2 ^ j ≤ m := by
  have bound : (e : ℝ) * D * 2 ^ j ≤ m := by
    rw [mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left hsize (Nat.cast_nonneg _)) ?_
    rw [Real.rpow_neg (by positivity), ← div_eq_mul_inv] at he
    exact (le_div_iff₀ (by positivity)).mp he
  exact_mod_cast bound

theorem Levels.Suits.run {v : Levels p M} (h : v.Suits n T₀ a b ξ)
    {K : Type} [Field K] (works : ∀ T, T₀ ≤ T → T ≤ (Nat.clog 2 n) ^ 4 → p.Works K T)
    {x y : Wire} (G : Diagram K x y) (m : ℕ) (hm : G.cost ≤ m)
    (arity : ∀ i, (G.arity i : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ b)
    (ext : ((wd x + wd y : ℕ) : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a))) :
    v.Terminal G.eval m := by
  obtain ⟨_, hh, _, _, hw, _, hcut, _, hsize, _, hT, _⟩ := h
  apply p.run G v.stack v.j v.remaining v.group m hm _ _
    (exterior_limit hh ext hsize) v.room
  · intro i
    exact_mod_cast (arity i).trans hw
  · intro i hi
    apply works
    · exact hcut.trans (Nat.le_mul_of_pos_left _ (by positivity))
    · refine le_trans ?_ hT
      unfold Design.width Levels.finalWidth
      rw [mul_comm, ← pow_add]
      gcongr

theorem terminal {F : Type} [Field F] (tag : Radix.WideTag F) (law : LocalLaw F 10)
    (hδ : 0 < δ) (hd : δ ≤ 1) :
    ∃ (p : Design δ) (A T₀ : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L),
      ∀ (M : ℕ) (a b ξ : ℝ), 0 < a → a ≤ 1 → 0 < b → b ≤ 1 → 0 < ξ →
      ∀ᶠ n : ℕ in atTop, ∃ v : Levels p M, v.Suits n T₀ a b ξ ∧
        ∀ (K : Type) (_ : Field K) (_ : Fintype K) (_ : Algebra L K),
          A * (1 + (Nat.clog 2 n) ^ 4) ^ A ≤ Fintype.card K →
          ∀ (x y : Wire) (k : Val x → Val y → K) (m s u : ℕ) (labels : Set (Table K)),
            Wide K u labels x y k s → s ≤ m → (u : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ b →
            ((wd x + wd y : ℕ) : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a)) → v.Terminal k m := by
  obtain ⟨p, A, T₀, L, _, _, _, ok⟩ := design tag law hδ hd
  refine ⟨p, A, T₀, L, inferInstance, inferInstance, inferInstance, ?_⟩
  intro M a b ξ ha ha' hb hb' hx
  filter_upwards [p.levels hd T₀ M ha ha' hb hb' hx] with n hn
  obtain ⟨v, hv⟩ := hn
  refine ⟨v, hv, ?_⟩
  intro K _ _ _ size x y k m s u labels net hm hu he
  obtain ⟨G, rfl, hs, hc⟩ := net.diagram
  refine hv.run ?_ G m (hc.le.trans hm) (fun i => (Nat.cast_le.mpr (hs i).1).trans hu) he
  intro T ht hmax
  apply ok T ht K inferInstance inferInstance inferInstance
  refine le_trans ?_ size
  gcongr

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Filter

variable {δ : ℝ} {p : Design δ} {M n T₀ : ℕ} {a b ξ : ℝ}

private def C₀ := 2 / Real.log 2 + 3

private theorem c_pos : 0 < C₀ := by unfold C₀; positivity

private theorem log_bound {t : ℕ} {h : ℝ} (hh : 1 ≤ Real.log h)
    (ht : (2 : ℝ) ^ t ≤ h ^ 2) : (t : ℝ) + 2 ≤ C₀ * Real.log h := by
  have hb := Real.log_le_log (by positivity) ht
  rw [Real.log_pow, Real.log_pow, Nat.cast_ofNat] at hb
  have := (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr hb
  unfold C₀
  rw [add_mul, div_mul_eq_mul_div]
  linarith

private theorem indices {v : Levels p M} (hv : v.Suits n T₀ a b ξ)
    (ha : a ≤ 1) (hb : b ≤ 1) (hh : 2 ≤ (Nat.clog 2 n : ℝ)) (hl : 1 ≤ Real.log (Nat.clog 2 n)) :
    let c := C₀ * Real.log (Nat.clog 2 n)
    (v.stack : ℝ) + 2 ≤ c ∧ (v.j : ℝ) ≤ c := by
  let h : ℝ := Nat.clog 2 n
  have hh' : 1 ≤ h := by linarith
  obtain ⟨_, _, _, _, _, ht, _, _, hj, _⟩ := hv
  constructor
  · apply log_bound hl
    calc
      _ ≤ _ := ht
      _ ≤ h * h := mul_le_mul hh (by simpa using Real.rpow_le_rpow_of_exponent_le hh' hb)
        (by positivity) (by positivity)
      _ = _ := (pow_two h).symm
  · have he : (2 : ℝ) ^ v.j ≤ h ^ 2 := calc
      _ ≤ (2 : ℝ) ^ (p.gain * v.j) := pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ p.gain_pos)
      _ ≤ (p.D : ℝ) * (2 : ℝ) ^ (p.gain * v.j) := le_mul_of_one_le_left (by positivity)
        (by exact_mod_cast (show 1 ≤ p.D by have := p.large; omega))
      _ ≤ h ^ (2 * a) := hj
      _ ≤ h ^ (2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hh' (by linarith)
      _ = _ := Real.rpow_two h
    exact (le_add_of_nonneg_right (by norm_num)).trans (log_bound hl he)

def Levels.Costs (v : Levels p M) (n m : ℕ) (a b τ : ℝ) : Prop :=
  let h : ℝ := Nat.clog 2 n
  let S := (2 : ℝ) ^ v.blocks
  (v.selector m : ℝ) ≤ m * S * h ^ τ ∧
  ((p.overhead ^ v.j * v.allocation m : ℕ) : ℝ) ≤ m * S * h ^ (p.groupRate * a + τ) ∧
  v.finalBudget m ≤ m * v.batch * h ^ (-a + τ) ∧
  (p.D : ℝ) * v.finalWidth ≤ h ^ (b + (1 + δ / 3) * a + τ)

theorem Design.costs (p : Design δ) {τ : ℝ} (hτ : 0 < τ) (ha : a ≤ 1) (hb : b ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∀ (v : Levels p M), v.Suits n T₀ a b ξ →
      ∀ m, v.Costs n m a b τ := by
  let A : ℝ := 32 * p.overhead * (1 + p.growth) * C₀ ^ 3
  let B : ℝ := 32 * (2 : ℝ) ^ (2 * p.groupRate) * C₀
  have ht := Shaving.tendsto_height
  filter_upwards [ht.eventually_ge_atTop 2,
    (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually (Shaving.polylog_le A 3 hτ),
    ht.eventually (Shaving.polylog_le B 1 hτ),
    ht.eventually (Shaving.polylog_le (32 * C₀) 1 hτ),
    ((tendsto_rpow_atTop hτ).comp ht).eventually_ge_atTop ((p.D : ℝ) * (2 : ℝ) ^ (p.growth + 1))]
    with n hh hl hA hB hC hD v hv m
  let h : ℝ := Nat.clog 2 n
  have hpos : 0 < h := by linarith
  let S := (2 : ℝ) ^ v.blocks
  let c := C₀ * Real.log h
  have hc : 0 ≤ c := mul_nonneg c_pos.le (zero_le_one.trans hl)
  obtain ⟨hs, hj⟩ := indices hv ha hb hh hl
  have hs' : (v.stack : ℝ) + 1 ≤ c := by linarith
  have hi : 2 + (v.stack : ℝ) + p.growth * v.j ≤ (1 + p.growth) * c := by
    linarith only [hs, mul_le_mul_of_nonneg_left hj (Nat.cast_nonneg (α := ℝ) p.growth)]
  have mass := hv.mass m
  obtain ⟨_, _, _, _, _, _, _, _, _, hw, _, hr, _⟩ := hv
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc
      _ ≤ c * (p.overhead * ((1 + p.growth) * c) * (32 * m * c * S)) := by
        unfold Levels.selector Levels.allocation
        push_cast
        gcongr
      _ = m * S * (A * (Real.log h) ^ 3) := by unfold A c; ring
      _ ≤ m * S * h ^ τ := mul_le_mul_of_nonneg_left hA (by unfold S; positivity)
  · have hp : p.overhead ^ v.j ≤ 2 ^ v.group := calc
      _ ≤ p.overhead ^ (v.j + 1) := Nat.pow_le_pow_right (by have := p.overhead_large; omega) (by omega)
      _ ≤ _ := (Nat.le_mul_of_pos_right _ (by positivity)).trans v.room
    have hp' : (p.overhead : ℝ) ^ v.j ≤ (2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a) :=
      le_trans (by exact_mod_cast hp) hr
    calc
      _ ≤ ((2 : ℝ) ^ (2 * p.groupRate) * h ^ (p.groupRate * a)) * (32 * m * c * S) := by
        unfold Levels.allocation
        push_cast
        gcongr
      _ = m * S * h ^ (p.groupRate * a) * (B * (Real.log h) ^ 1) := by unfold B c; ring
      _ ≤ m * S * h ^ (p.groupRate * a) * h ^ τ := mul_le_mul_of_nonneg_left hB (by unfold S; positivity)
      _ = _ := by rw [Real.rpow_add hpos, mul_assoc]
  · calc
      _ ≤ _ := mass
      _ ≤ 32 * (m : ℝ) * c * v.batch * h ^ (-a) := by gcongr
      _ = (m : ℝ) * v.batch * h ^ (-a) * (32 * C₀ * (Real.log h) ^ 1) := by unfold c; ring
      _ ≤ (m : ℝ) * v.batch * h ^ (-a) * h ^ τ := mul_le_mul_of_nonneg_left hC (by positivity)
      _ = _ := by rw [Real.rpow_add hpos, mul_assoc]
  · calc
      _ ≤ (p.D : ℝ) * ((2 : ℝ) ^ (p.growth + 1) * h ^ (b + (1 + δ / 3) * a)) := mul_le_mul_of_nonneg_left hw (by positivity)
      _ ≤ h ^ τ * h ^ (b + (1 + δ / 3) * a) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right hD (by positivity)
      _ = _ := by rw [mul_comm, ← Real.rpow_add hpos]

end OAI.LinearAlgebra.MatrixExponent.Rounds
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Filter Assembly

variable {δ : ℝ} {p : Design δ} {M : ℕ}
variable {K : Type} [Field K] {x y : Wire}

structure Installation (k : Val x → Val y → K) (d : ℕ) where
  u : ℕ
  hu : 3 ≤ u
  labels : Finset (Table K)
  start : Snapshot.{1} K (copies x d) (copies y d)
  stop : Snapshot.{1} K (copies x d) (copies y d)
  first : start.state
  scalar : K
  exactPower : (fun x y => scalar * start.eval first x y) = power k d
  m₁ : ℕ
  m₂ : ℕ
  m₃ : ℕ
  init : Map K u labels (.wire (.pair (copies x d) (copies y d))) start.port
    (fun q => start.encode first q.1 q.2) m₁
  run : Transforms K u labels start stop m₂
  finish : Finishes K u labels stop m₃

def Installation.cost {k : Val x → Val y → K} {d : ℕ} (A : Installation k d) :=
  A.m₁ + (A.m₂ + A.m₃) + 4 * (d * wd y) + 1

theorem Installation.labeled {k : Val x → Val y → K} {d : ℕ} (A : Installation k d)
    {B : ℕ} (h : A.labels.card ≤ B) :
    ∃ s ≤ A.cost, Labeled (power k d) B s A.u := by
  obtain ⟨s, hs, hw⟩ := Finishes.start A.hu A.first A.init (A.run.finish A.finish)
  have sc : Wide K A.u A.labels .unit .unit (fun _ _ => A.scalar) 1 :=
    .table _ _ _ (Nat.zero_le _) (.inl (by decide))
  have net := ((hw.par sc).pre (.unit' _)).post (.unit' _)
  rw [wd_copies] at hs
  refine ⟨s + 1, Nat.add_le_add_right hs _, A.labels, h, ?_⟩
  rw [← A.exactPower]
  simpa only [mul_comm] using net

variable (v : Levels p M)

def Levels.work (m e : ℕ) (h a : ℝ) (c : ℕ) : ℝ :=
  (p.overhead ^ v.j * v.allocation m : ℕ) * h ^ (c * a) + v.finalBudget m + (v.batch * e : ℕ)

def Levels.Installed (n m c : ℕ) (a : ℝ) (k : Val x → Val y → K) : Prop :=
  let h : ℝ := Nat.clog 2 n
  let τ := a * δ / 6
  ∃ I : Installation k v.batch, I.labels.card ≤ Shaving.dictionary n ∧
    (I.cost : ℝ) ≤ h ^ τ * v.work m (wd x + wd y) h a c ∧
    (I.u : ℝ) ≤ h ^ τ * (p.D * (v.finalWidth : ℝ))

private theorem costs {n m c T₀ : ℕ} {a b ξ : ℝ} (ha : 0 < a) (hd : 0 < δ)
    (small : (p.groupRate + c + 1 : ℕ) * a ≤ b)
    (hv : v.Suits n T₀ a b ξ) (hcost : v.Costs n m a b (a * δ / 6))
    (large : 3 ≤ (Nat.clog 2 n : ℝ) ^ (a * δ / 6))
    {e : ℕ} (he : (e : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a))) :
    let h : ℝ := Nat.clog 2 n
    h ^ (a * δ / 6) * v.work m e h a c ≤ m * (v.batch : ℝ) * h ^ (-((1 - δ) * a)) ∧
      h ^ (a * δ / 6) * (p.D * (v.finalWidth : ℝ)) ≤ h ^ (b + (1 + δ) * a) := by
  let h : ℝ := Nat.clog 2 n
  let τ := a * δ / 6
  have hτ : 0 < τ := by unfold τ; positivity
  have hh : 1 ≤ h := hv.2.1.le
  have hh' : 0 < h := zero_lt_one.trans_le hh
  let X := (m : ℝ) * (v.batch : ℝ) * h ^ (-a + τ)
  have hx : 0 ≤ X := by unfold X; positivity
  have hS : (2 : ℝ) ^ v.blocks * h ^ b ≤ v.batch := by
    unfold Levels.batch
    push_cast
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right hv.2.2.2.2.1 (by positivity)
  obtain ⟨_, hctrl, hterm, hwidth⟩ := hcost
  have control : (p.overhead ^ v.j * v.allocation m : ℕ) * h ^ (c * a) ≤ X := calc
    _ ≤ (m : ℝ) * (2 : ℝ) ^ v.blocks * h ^ (p.groupRate * a + τ) * h ^ (c * a) := by gcongr
    _ = (m : ℝ) * (2 : ℝ) ^ v.blocks * h ^ (p.groupRate * a + τ + c * a) := by rw [Real.rpow_add hh' _ (c * a)]; ring
    _ ≤ (m : ℝ) * (2 : ℝ) ^ v.blocks * h ^ (b + (-a + τ)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_le hh
      push_cast at small; linarith
    _ = m * ((2 : ℝ) ^ v.blocks * h ^ b) * h ^ (-a + τ) := by rw [Real.rpow_add hh']; ring
    _ ≤ X := by unfold X; gcongr
  have ext : (v.batch * e : ℕ) ≤ X := calc
    _ = (v.batch : ℝ) * e := Nat.cast_mul _ _
    _ ≤ v.batch * ((m : ℝ) * h ^ (-(2 * a))) := by gcongr
    _ = (m : ℝ) * v.batch * h ^ (-(2 * a)) := by ring
    _ ≤ X := by unfold X; gcongr; linarith
  have work : v.work m e h a c ≤ 3 * X := by
    unfold Levels.work
    change v.finalBudget m ≤ X at hterm
    linarith only [control, hterm, ext]
  constructor
  · calc
      _ ≤ h ^ τ * (h ^ τ * X) := mul_le_mul_of_nonneg_left
        (work.trans (mul_le_mul_of_nonneg_right large hx)) (by positivity)
      _ = (m : ℝ) * v.batch * h ^ (τ + (τ + (-a + τ))) := by
        rw [Real.rpow_add hh' τ, Real.rpow_add hh' τ]; unfold X; ring
      _ ≤ _ := by gcongr; dsimp [τ]; nlinarith
  · calc
      _ ≤ h ^ τ * h ^ (b + (1 + δ / 3) * a + τ) := mul_le_mul_of_nonneg_left hwidth (by positivity)
      _ = h ^ (τ + (b + (1 + δ / 3) * a + τ)) := (Real.rpow_add hh' _ _).symm
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hh (by unfold τ; nlinarith)

theorem Levels.stage_of_installations {n c T₀ S : ℕ} {a b ξ : ℝ}
    (ha : 0 < a) (hδ : 0 < δ) (small : (p.groupRate + c + 1 : ℕ) * a ≤ b)
    (hv : v.Suits n T₀ a b ξ) (hc : ∀ m, v.Costs n m a b (a * δ / 6))
    (hg : 3 ≤ (Nat.clog 2 n : ℝ) ^ (a * δ / 6))
    (h : ∀ (x y : Wire) (G : Diagram K x y) (m u : ℕ) (labels : Finset (Table K)),
      n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) → G.cost ≤ m →
      G.Admits u labels → labels.card ≤ S → (u : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ b →
      ((wd x + wd y : ℕ) : ℝ) ≤ m * (Nat.clog 2 n : ℝ) ^ (-(2 * a)) → v.Installed n m c a G.eval) :
    ArityStep K n S (Shaving.dictionary n) b δ a ξ := by
  intro x y k s u m hnet hu hs hl hm he
  obtain ⟨labels, hlabels, hnet⟩ := hnet
  obtain ⟨G, rfl, had, hsc⟩ := hnet.diagram
  obtain ⟨I, hfew, hsize, hwidth⟩ := h x y G m u labels hl hm (hsc.le.trans hs) had hlabels hu he
  obtain ⟨t, ht, hnet⟩ := I.labeled hfew
  obtain ⟨hc, hw⟩ := costs v ha hδ small hv (hc m) hg he
  have hpos : 1 ≤ v.batch := by unfold Levels.batch; exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  have hbatch : (v.batch : ℝ) ≤ (n : ℝ) ^ ξ := by
    rcases hv with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩
    exact h
  exact ⟨v.batch, t, I.u, hpos, hbatch, hnet, (Nat.cast_le.mpr ht).trans (hsize.trans hc), hwidth.trans hw⟩

def Installable (F : Type) [Field F] : Prop :=
  ∀ δ β : ℝ, 0 < δ → δ ≤ 1 / 10 → 0 < β → β ≤ 1 / 2 →
    ∃ (p : Design δ) (A T₀ c : ℕ) (L : Type) (_ : Field L) (_ : Finite L) (_ : Algebra F L),
      ∀ a b ξ : ℝ, 0 < a → (p.groupRate + c + 1 : ℕ) * a < β → β ≤ b → b ≤ 1 / 2 → 0 < ξ →
      ∃ M : ℕ, ∀ᶠ n : ℕ in atTop, ∃ v : Levels p M, v.Suits n T₀ a b ξ ∧
        ∀ (K : Type) [Field K] [Fintype K] [Algebra L K] [Algebra F K] [IsScalarTower F L K],
          let h := Nat.clog 2 n
          A * (1 + h ^ 4) ^ A ≤ Fintype.card K → Fintype.card K ≤ h ^ (5 * A + 2) →
          ∀ (x y : Wire) (G : Diagram K x y) (m u : ℕ) (labels : Finset (Table K)),
            n ≤ m → (m : ℝ) ≤ (n : ℝ) ^ (11 / 10 : ℝ) → G.cost ≤ m →
            G.Admits u labels → labels.card ≤ Shaving.dictionary n → (u : ℝ) ≤ (h : ℝ) ^ b →
            ((wd x + wd y : ℕ) : ℝ) ≤ m * (h : ℝ) ^ (-(2 * a)) → v.Installed n m c a G.eval

theorem Installable.reduction {F : Type} [Field F] (install : Installable F) : ArityReduction F := by
  apply Shaving.UniformStage.reduction
  intro δ β hδ hδ' hβ hβ'
  obtain ⟨p, A, T₀, c, L, _, _, _, go⟩ := install δ β hδ hδ' hβ hβ'
  let q := p.groupRate + c + 1
  have hq : 1 ≤ (q : ℝ) := by unfold q; push_cast; linarith
  refine ⟨β / q, A, L, inferInstance, inferInstance, inferInstance, by positivity, ?_⟩
  intro a b ξ ha ha' hb hb' hξ
  have small : (q : ℝ) * a < β := by rwa [lt_div_iff₀ (by positivity), mul_comm] at ha'
  have ha1 : a ≤ 1 := by nlinarith
  have hτ : 0 < a * δ / 6 := by positivity
  obtain ⟨M, hm⟩ := go a b ξ ha small hb hb' hξ
  have hc := p.costs (M := M) (T₀ := T₀) (ξ := ξ) (b := b) hτ ha1 (by linarith)
  have grow := (tendsto_rpow_atTop hτ).comp Shaving.tendsto_height
  filter_upwards [hm, hc, grow.eventually_ge_atTop 3] with n hn hc hg K _ _ _ _ _
  dsimp only
  intro hlo hhi x y k s u m hnet hu hs hl hm he
  obtain ⟨v, hv, h⟩ := hn
  exact v.stage_of_installations ha hδ (small.le.trans hb) hv (hc v hv) hg (h K hlo hhi)
    x y k s u m hnet hu hs hl hm he

end OAI.LinearAlgebra.MatrixExponent.Rounds
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Packing Finset
open scoped Classical

variable {h a : ℕ} (ha : a ≤ h) (π : Equiv.Perm (Cell h)) (s : Cell a)

def InGroup (x : Cell h) : Prop := ancestor ha (π x) = s

theorem load_eq {l m : Cell h → ℝ} (hl : ∀ x, InGroup ha π s x → l x = m x)
    {i : ℕ} (hi : a ≤ i) {z : Cell i} (hz : ancestor hi z = s) :
    load l π i z = load m π i z := by
  unfold load
  split
  · refine sum_congr rfl fun x _ => ?_
    split
    · rename_i he
      exact hl x ((congrArg (ancestor hi) he).trans hz)
    · rfl
  · rfl

variable {V W : Type} {N : V → Finset V} {N' : W → Finset W}
  {d : V → V → ℕ} {d' : W → W → ℕ} {l : V → Cell h → ℝ} {l' : W → Cell h → ℝ}

abbrev High (l : V → Cell h → ℝ) (π : Equiv.Perm (Cell h)) (v : V) (i : ℕ) (z : Cell i) :=
  2 < load (l v) π i z

theorem high_lt (hl : ∀ v x, l v x ≤ 1) {v : V} {i : ℕ} {z : Cell i}
    (hq : High l π v i z) : i < h := by
  unfold High load at hq
  split at hq
  · rename_i hi
    exact heavy.lt (hl v) ⟨hi, lt_trans (by norm_num) hq⟩
  · norm_num at hq

structure Forward (R : ℕ → V → W → Prop) (N : V → Finset V) (N' : W → Finset W)
    (d : V → V → ℕ) (d' : W → W → ℕ) (l : V → Cell h → ℝ) (l' : W → Cell h → ℝ) : Prop where
  item : ∀ v x, l v x ≤ 1
  values : ∀ k v w, R k v w → k < h - a → ∀ x, InGroup ha π s x → l v x = l' w x
  edges : ∀ k v w, R k v w → k < h - a → ∀ t ∈ N v, 2 * d v t < h - a →
    0 < d v t ∧ ∃ t' ∈ N' w, d v t = d' w t' ∧ R (k + 1) t t'

variable {π s ha} {R : ℕ → V → W → Prop}

private theorem move {v w : W} {i k : ℕ} (he : w ∈ N' v) (hk : k = d' v w)
    (j : Cell (i + 2 * k)) (hg : Spread N' d' (High l' π) w _ j) :
    Spread N' d' (High l' π) v i (ancestor (Nat.le_add_right ..) j) := by
  subst k
  exact .move he j hg

theorem Forward.spread (hf : Forward ha π s R N N' d d' l l') {v : V} {i : ℕ} {z : Cell i}
    (hm : Spread N d (High l π) v i z) :
    ∀ {k w}, R k v w → (hi : a + k ≤ i) → ancestor (by omega : a ≤ i) z = s →
      Spread N' d' (High l' π) w i z := by
  have bound : ∀ v i z, High l π v i z → i < h := fun _ _ _ => high_lt π hf.item
  induction hm with
  | @start v i z hm =>
    intro k w hr hi hz
    have ht := bound v i z hm
    exact .start (show 2 < load (l' w) π i z by
      rw [← load_eq ha π s (hf.values k v w hr (by omega)) (by omega) hz]
      exact hm)
  | @move v t i he z hm ih =>
    intro k w hr hi hz
    have ht := hm.depth bound
    obtain ⟨hd, u, hu, heq, hR⟩ := hf.edges k v w hr (by omega) t he (by omega)
    exact move hu heq z (ih hR (by omega) hz)

variable {v : V} {w : W} {base : V → ℕ} {base' : W → ℕ}

theorem split_eq {R' : ℕ → W → V → Prop}
    (hf : Forward ha π s R N N' (fun x y => 8 * d x y) (fun x y => 8 * d' x y) l l')
    (hg : Forward ha π s R' N' N (fun x y => 8 * d' x y) (fun x y => 8 * d x y) l' l)
    (hr : R 0 v w) (hr' : R' 0 w v) (hb : a ≤ base v) (he : base v = base' w)
    (x : Cell h) (hx : InGroup ha π s x) (i : ℕ) (hi : i ≤ h) :
    ResetSplit N d base l π v i (ancestor hi (π x)) ↔
      ResetSplit N' d' base' l' π w i (ancestor hi (π x)) := by
  unfold ResetSplit
  rw [← he]
  by_cases ht : i < base v
  · exact ⟨fun _ => .inl ht, fun _ => .inl ht⟩
  simp only [ht, false_or]
  exact ⟨fun hm => hf.spread hm hr (by omega) hx, fun hm => hg.spread hm hr' (by omega) hx⟩

theorem depth_eq {M M' : (i : ℕ) → Cell i → Prop} (x : Cell h)
    (he : ∀ i (hi : i ≤ h), M i (ancestor hi x) ↔ M' i (ancestor hi x)) :
    leafDepth M x = leafDepth M' x := by
  unfold leafDepth
  congr! 2 with i
  exact forall_congr' (fun hi => not_congr (he i hi.le))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Finset Packing
open scoped Classical

variable {V W A A' K : Type} {b d h Y : ℕ}

private def numbering (s : Finset K) (x : K) : ℕ :=
  if hx : x ∈ s then (Fintype.equivFin ↥s ⟨x, hx⟩).val else 0

def rank [Fintype A] (key : A ↪ K) (bound : Fintype.card A ≤ b) : A ↪ Fin b where
  toFun x := ⟨numbering (univ.map key) (key x), by
    rw [numbering, dite_eq_left (mem_map_of_mem key (mem_univ x))]
    exact (Fin.isLt _).trans_le (by simpa using bound)⟩
  inj' x y h := by
    have eq := congrArg Fin.val h
    dsimp only at eq
    rw [numbering, numbering, dite_eq_left (mem_map_of_mem key (mem_univ x)),
      dite_eq_left (mem_map_of_mem key (mem_univ y))] at eq
    exact key.injective (congrArg Subtype.val ((Fintype.equivFin _).injective (Fin.ext eq)))

theorem rank_eq [Fintype A] [Fintype A'] {key : A ↪ K} {key' : A' ↪ K}
    {bound : Fintype.card A ≤ b} {bound' : Fintype.card A' ≤ b} {x : A} {y : A'}
    (sur : ∀ a, ∃ a', key a = key' a') (inv : ∀ a', ∃ a, key' a' = key a)
    (he : key x = key' y) :
    rank key bound x = rank key' bound' y := by
  have hs : univ.map key = univ.map key' := by
    ext t
    simp only [mem_map, mem_univ, true_and]
    constructor
    · rintro ⟨a, rfl⟩
      obtain ⟨a', he⟩ := sur a
      exact ⟨a', he.symm⟩
    · rintro ⟨a', rfl⟩
      obtain ⟨a, he⟩ := inv a'
      exact ⟨a, he.symm⟩
  exact Fin.ext (congrArg₂ numbering hs he)

structure Chart (C : V → Finset V) (d : ℕ) where
  label : V → V → Option (Fin (2 ^ d))
  self : ∀ v, label v v = none
  inj : ∀ v, Set.InjOn (label v) (↑(insert v (C v)))

namespace Chart
variable {C : V → Finset V} {D : W → Finset W} (s : Chart C d) (t : Chart D d)

def Maps (v : V) (w : W) : Prop :=
  ∀ x ∈ C v, ∃ y ∈ D w, s.label v x = t.label w y

theorem same_root {v x : V} {w y : W} (hx : x ∈ insert v (C v)) (hy : y ∈ insert w (D w))
    (he : s.label v x = t.label w y) : x = v ↔ y = w := by
  constructor
  · intro h; apply t.inj w hy (mem_insert_self _ _); rw [← he, h, s.self, t.self]
  · intro h; apply s.inj v hx (mem_insert_self _ _); rw [he, h, s.self, t.self]

variable [Fintype V] [Fintype W] {Δ : ℕ}

theorem near_host {x y : Site V h} (he : y ∈ near C Δ x) : y.1 ∈ insert x.1 (C x.1) := by
  rcases (mem_near ..).mp he with rfl | he
  · exact mem_insert_self _ _
  · exact mem_insert_of_mem he.1

theorem Maps.near {v : V} {w : W} (hs : s.Maps t v w) (x : Schedule.Address h)
    (y : Site V h) (hy : y ∈ near C Δ (v, x)) :
    ∃ z, (z, y.2) ∈ near D Δ (w, x) ∧ s.label v y.1 = t.label w z := by
  rcases (mem_near ..).mp hy with rfl | ⟨hy, h⟩
  · exact ⟨w, near_self _ _ _, (s.self v).trans (t.self w).symm⟩
  obtain ⟨z, hz, he⟩ := hs _ hy
  exact ⟨z, (mem_near ..).mpr (.inr ⟨hz, h⟩), he⟩

def treeKey (x : Site V h × Fin Y) :
    ↥(terminalNear C Δ Y x) ↪ Option (Fin (2 ^ d)) × Schedule.Address h × Fin Y where
  toFun y := (s.label x.1.1 y.val.1.1, y.val.1.2, y.val.2)
  inj' a b h := by
    obtain ⟨hq, ht⟩ := Prod.mk.inj h
    have hu := s.inj _ (near_host (mem_product.mp a.property).1)
      (near_host (mem_product.mp b.property).1) hq
    exact Subtype.ext (Prod.ext (Prod.ext hu (Prod.mk.inj ht).1) (Prod.mk.inj ht).2)

def treePin (hΔ : 0 < Δ) (hc : ∀ v, (C v).card ≤ Δ) (x : Site V h × Fin Y) :
    ↥(terminalNear C Δ Y x) ↪ Fin (terminalWidth Δ Y) :=
  rank (s.treeKey x) (by simpa using terminal_card C Δ Y hΔ hc x)

private theorem treeKey_maps {v : V} {w : W} (hs : s.Maps t v w)
    (x : Schedule.Address h) (i : Fin Y) (q : ↥(terminalNear C Δ Y ((v, x), i))) :
    ∃ r : ↥(terminalNear D Δ Y ((w, x), i)), s.treeKey ((v, x), i) q = t.treeKey ((w, x), i) r := by
  obtain ⟨z, hz, he⟩ := Maps.near s t hs x _ (mem_product.mp q.property).1
  exact ⟨⟨((z, q.val.1.2), q.val.2), mem_product.mpr ⟨hz, mem_univ _⟩⟩, Prod.ext he rfl⟩

theorem treePin_eq {v : V} {w : W} (hs : s.Maps t v w) (ht : t.Maps s w v)
    (hΔ : 0 < Δ) (hc : ∀ v, (C v).card ≤ Δ) (hd : ∀ w, (D w).card ≤ Δ)
    (x : Schedule.Address h) (i : Fin Y) (q : ↥(terminalNear C Δ Y ((v, x), i)))
    (r : ↥(terminalNear D Δ Y ((w, x), i))) (he : s.treeKey ((v, x), i) q = t.treeKey ((w, x), i) r) :
    s.treePin hΔ hc _ q = t.treePin hΔ hd _ r :=
  rank_eq (s.treeKey_maps t hs x i) (t.treeKey_maps s ht x i) he

end Chart
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
open Packing
variable {F : Type} [Field F] {Y l : ℕ}

noncomputable def extra (P : Rotor F Y l) (Δ n : ℕ) := n + Nat.clog 2 (resetPositions P Δ)

noncomputable def width (D Y : ℕ) (full : Bool) := if full then Nat.clog 2 (4 + terminalWidth D Y) else 2

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Chart
open Packing Finset
open scoped Classical

variable {V W : Type} {C : V → Finset V} {D : W → Finset W} {h Y d : ℕ}

theorem partner_mem (sym : ∀ v w, w ∈ C v → v ∈ C w) (q : CoreContact C) (t : Bool) :
    unitEnds q (!t) ∈ C (unitEnds q t) := by
  cases t
  · exact q.property
  · exact sym _ _ q.property

theorem contact_ext (q r : CoreContact C) (t : Bool)
    (hq : unitEnds q t = unitEnds r t) (hr : unitEnds q (!t) = unitEnds r (!t)) : q = r := by
  cases t
  · exact Subtype.ext (Prod.ext hq hr)
  · exact Subtype.ext (Prod.ext hr hq)

abbrev Address := Σ i : ℕ, Cell i
abbrev PlugKey (d : ℕ) := Bool × Option (Fin (2 ^ d)) × Address × ℕ

def address {base : V → ℕ} (z : Link base (unitEnds (C := C))) : Address := ⟨_, z.2⟩

theorem address_inj {base : V → ℕ} {p q : Link base (unitEnds (C := C))}
    (he : p.1 = q.1) (hz : address p = address q) : p = q := Sigma.ext he (Sigma.mk.inj hz).2

variable (s : Chart C d) (sym : ∀ v w, w ∈ C v → v ∈ C w) {base : V → ℕ}
    (hb : ∀ v, base v ≤ h) (cap : CoreContact C → ℝ)

abbrev Ports (Y : ℕ) (x : Site V h) := Slots base unitEnds hb cap Y x

def plugKey (x : Site V h) : Ports hb cap Y x ↪ PlugKey d where
  toFun p := (p.1.val.2, s.label x.1 (unitEnds p.1.val.1.1 (!p.1.val.2)), address p.1.val.1, p.2.val)
  inj' := by
    rintro ⟨⟨⟨i, t⟩, hi⟩, a⟩ ⟨⟨⟨j, t'⟩, hj⟩, b⟩ he
    change (t, _, _, _) = (t', _, _, _) at he
    obtain ⟨rfl, he⟩ := Prod.mk.inj he
    obtain ⟨he, h⟩ := Prod.mk.inj he
    obtain ⟨h, h'⟩ := Prod.mk.inj h
    have hv : unitEnds i.1 t = x.1 := congrArg (fun z : Site V _ => z.1) hi
    have hw : unitEnds j.1 t = x.1 := congrArg (fun z : Site V _ => z.1) hj
    have hm : unitEnds i.1 (!t) = unitEnds j.1 (!t) := s.inj _
      (mem_insert_of_mem (hv ▸ partner_mem sym i.1 t)) (mem_insert_of_mem (hw ▸ partner_mem sym j.1 t)) he
    have := address_inj (contact_ext _ _ t (hv.trans hw.symm) hm) h
    subst j
    cases Fin.ext h'
    rfl

def plugs [Fintype V] (bound : ∀ x, Nonempty (Ports hb cap Y x ↪ Fin Y)) (x : Site V h) :
    Ports hb cap Y x ↪ Fin Y :=
  rank (s.plugKey sym hb cap x) (by simpa using Fintype.card_le_of_embedding (bound x).some)

variable (s' : Chart D d) (sym' : ∀ v w, w ∈ D v → v ∈ D w) {base' : W → ℕ}
    (hb' : ∀ v, base' v ≤ h) (cap' : CoreContact D → ℝ)

def Matches (base : V → ℕ) (base' : W → ℕ) (q : CoreContact C) (r : CoreContact D) :=
  ∀ b, base (unitEnds q b) = base' (unitEnds r b)

theorem Matches.depth {q : CoreContact C} {r : CoreContact D} (hm : Matches base base' q r) :
    contactDepth base unitEnds q = contactDepth base' unitEnds r :=
  congrArg₂ max (hm false) (hm true)

private theorem prefix_eq {i j k l : ℕ} (a : Cell k) (b : Cell l)
    (hi : i ≤ k) (hj : j ≤ l) (hk : i ≤ h) (hl : j ≤ h)
    (e : i = j) (f : (⟨k, a⟩ : Address) = ⟨l, b⟩) :
    (⟨⟨i, Nat.lt_succ_of_le hk⟩, ancestor hi a⟩ : Schedule.Address h) =
      ⟨⟨j, Nat.lt_succ_of_le hl⟩, ancestor hj b⟩ := by cases e; cases f; rfl

theorem Matches.site {z : Link base (unitEnds (C := C))} {z' : Link base' (unitEnds (C := D))}
    (hm : Matches base base' z.1 z'.1) (ha : address z = address z') (t : Bool) :
    (outLeaf base unitEnds hb z t).2 = (outLeaf base' unitEnds hb' z' t).2 :=
  prefix_eq z.2 z'.2 (le_contactDepth _ _ _ _) (le_contactDepth _ _ _ _) (hb _) (hb' _) (hm t) ha

def Reserves (base : V → ℕ) (base' : W → ℕ) (v : V) (w : W) : Prop :=
  ∀ (q : CoreContact C) t, unitEnds q t = v → ∃ r : CoreContact D,
    unitEnds r t = w ∧ s.label v (unitEnds q (!t)) = s'.label w (unitEnds r (!t)) ∧
    Matches base base' q r ∧ cap q = cap' r

theorem link_exists (z : Link base (unitEnds (C := C))) (c : CoreContact D)
    (hm : Matches base base' z.1 c) :
    ∃ z' : Link base' unitEnds, z'.1 = c ∧ address z = address z' := by
  exact ⟨⟨c, cast (congrArg Cell hm.depth) z.2⟩, rfl,
    Sigma.ext hm.depth (cast_heq _ _).symm⟩

theorem key_maps {v : V} {w : W} (hs : s.Reserves cap s' cap' base base' v w)
    (x : Schedule.Address h) (p : Ports hb cap Y (v, x)) :
    ∃ q : Ports hb' cap' Y (w, x), s.plugKey sym hb cap _ p = s'.plugKey sym' hb' cap' _ q := by
  obtain ⟨⟨⟨z, t⟩, hz⟩, i⟩ := p
  obtain ⟨c, hc, he, hm, hy⟩ := hs z.1 t (congrArg (fun z : Site V h => z.1) hz)
  obtain ⟨u, rfl, ha⟩ := link_exists z c hm
  have hloc : outLeaf base' unitEnds hb' u t = (w, x) :=
    Prod.ext hc ((Matches.site hb hb' hm ha t).symm.trans (congrArg Prod.snd hz))
  have hi : i.val < ⌈cap' u.1 * Y / 8⌉₊ := hy ▸ i.isLt
  exact ⟨⟨⟨(u, t), hloc⟩, ⟨i.val, hi⟩⟩, Prod.ext rfl (Prod.ext he (Prod.ext ha rfl))⟩

theorem plugs_eq [Fintype V] [Fintype W] {v : V} {w : W}
    (hs : s.Reserves cap s' cap' base base' v w) (ht : s'.Reserves cap' s cap base' base w v)
    (bound : ∀ x, Nonempty (Ports hb cap Y x ↪ Fin Y))
    (bound' : ∀ x, Nonempty (Ports hb' cap' Y x ↪ Fin Y))
    (x : Schedule.Address h) (p : Ports hb cap Y (v, x)) (q : Ports hb' cap' Y (w, x))
    (he : s.plugKey sym hb cap _ p = s'.plugKey sym' hb' cap' _ q) :
    s.plugs sym hb cap bound _ p = s'.plugs sym' hb' cap' bound' _ q :=
  rank_eq (s.key_maps sym hb cap s' sym' hb' cap' hs x)
    (s'.key_maps sym' hb' cap' s sym hb cap ht x) he

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Chart
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Packing
open scoped Classical

variable {h a : ℕ} {ha : a ≤ h} {s : Cell a} {π : Equiv.Perm (Cell h)}

private def overfull (π : Equiv.Perm (Cell h)) (x : Cell h) {i k : ℕ} (hi : i ≤ h)
    (hk : i ≤ k) (cap : ℝ) (m : Cell h → ℝ) : Prop :=
  ∃ z : Cell k, ancestor hk z = ancestor hi (π x) ∧ cap < load m π k z

private theorem overfull_eq {x : Cell h} (hx : InGroup ha π s x)
    {i i' k k' : ℕ} (hi : i ≤ h) (hk : i ≤ k) (hi' : i' ≤ h) (hk' : i' ≤ k')
    (hm : a ≤ i) (e : i = i') (f : k = k')
    {c c' : ℝ} (hc : c = c') {m m' : Cell h → ℝ}
    (hw : ∀ y, InGroup ha π s y → m y = m' y) :
    overfull π x hi hk c m ↔ overfull π x hi' hk' c' m' := by
  subst i'; subst k'; subst c'
  unfold overfull
  apply exists_congr
  intro z
  by_cases hz : ancestor hk z = ancestor hi (π x)
  · have hs : ancestor (hm.trans hk) z = s := (congrArg (ancestor hm) hz).trans hx
    rw [load_eq ha π s hw (hm.trans hk) hs]
  · simp [hz]

variable {V W A A' : Type} {N : V → Finset V} {N' : W → Finset W}
  {d : V → V → ℕ} {d' : W → W → ℕ} {l : V → Cell h → ℝ} {l' : W → Cell h → ℝ}
  {v : V} {w : W} {base : V → ℕ} {base' : W → ℕ}
  {ends : A → Bool → V} {ends' : A' → Bool → W}
  {y : A → Cell h → ℝ} {y' : A' → Cell h → ℝ} {g g' : ℝ}

private def pressure (N : V → Finset V) (d : V → V → ℕ) (l : V → Cell h → ℝ)
    (π : Equiv.Perm (Cell h)) (v : V) {i : ℕ} (hi : i ≤ h) (x : Cell h) : Prop :=
  Spread N (fun p q => 8 * d p q) (High l π) v i (ancestor hi (π x))

private theorem failed_iff (hb : ∀ v, base v ≤ h) (x : Cell h) :
    BadBase N d base (contactDepth base ends) (contactEnd base ends) l y g π (prefixSite base hb π (v, x)) ↔
      pressure N d l π v (hb v) x ∨ ∃ c t, ends c t = v ∧
        overfull π x (hb (ends c t)) (le_contactDepth base ends c t)
          (mean (y c) (contactDepth base ends c) + 1 / g) (y c) := by
  unfold BadBase prefixSite pressure
  apply or_congr_right
  constructor
  · rintro ⟨⟨c, z⟩, t, hc, he⟩
    have hv : ends c t = v := congrArg Sigma.fst he
    subst v
    exact ⟨c, t, rfl, z, eq_of_heq (Sigma.mk.inj he).2, hc⟩
  · rintro ⟨c, t, rfl, z, he, hc⟩
    exact ⟨⟨c, z⟩, t, hc, congrArg (Sigma.mk (ends c t)) he⟩

def Contacts (ha : a ≤ h) (π : Equiv.Perm (Cell h)) (s : Cell a)
    (base : V → ℕ) (ends : A → Bool → V) (y : A → Cell h → ℝ) (cap : A → ℝ)
    (base' : W → ℕ) (ends' : A' → Bool → W) (y' : A' → Cell h → ℝ) (cap' : A' → ℝ)
    (v : V) (w : W) : Prop :=
  ∀ c t, ends c t = v → ∃ c', ends' c' t = w ∧
    contactDepth base ends c = contactDepth base' ends' c' ∧ cap c = cap' c' ∧
    ∀ x, InGroup ha π s x → y c x = y' c' x

private theorem pressure_mono {R : ℕ → V → W → Prop}
    (hf : Forward ha π s R N N' (fun v w => 8 * d v w) (fun v w => 8 * d' v w) l l')
    (hr : R 0 v w) {i i' : ℕ} (hi : i ≤ h) (hi' : i' ≤ h) (ho : a ≤ i) (he : i = i')
    {x : Cell h} (hx : InGroup ha π s x) (p : pressure N d l π v hi x) :
    pressure N' d' l' π w hi' x := by
  subst i'
  exact hf.spread p hr ho hx

theorem Forward.failed {R : ℕ → V → W → Prop}
    (hf : Forward ha π s R N N' (fun v w => 8 * d v w) (fun v w => 8 * d' v w) l l')
    (hr : R 0 v w) (ho : a ≤ base v) (he : base v = base' w) (hb : ∀ v, base v ≤ h)
    (hb' : ∀ w, base' w ≤ h) (hc : Contacts ha π s base ends y
      (fun c => mean (y c) (contactDepth base ends c) + 1 / g) base' ends' y'
      (fun c' => mean (y' c') (contactDepth base' ends' c') + 1 / g') v w)
    {x : Cell h} (hx : InGroup ha π s x) :
    BadBase N d base (contactDepth base ends) (contactEnd base ends) l y g π (prefixSite base hb π (v, x)) →
      BadBase N' d' base' (contactDepth base' ends') (contactEnd base' ends') l' y' g' π
        (prefixSite base' hb' π (w, x)) := by
  rw [failed_iff, failed_iff]
  rintro (hp|⟨c, t, rfl, hc'⟩)
  · exact .inl (pressure_mono hf hr _ _ ho he hx hp)
  · obtain ⟨c', rfl, he', hcap, hy⟩ := hc c t rfl
    exact .inr ⟨c', t, rfl, (overfull_eq hx _ _ _ _ ho he he' hcap hy).mp hc'⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Machine

abbrev Ports (N l b : ℕ) := Fin l ⊕ Fin b ⊕ Fin (N / 4)
abbrev tape (N l b : ℕ) := word (l + b + N / 4)

def address (N l b : ℕ) : slots (tape N l b) ≃ Ports N l b :=
  Fintype.equivOfCardEq (by simp [tape, Ports, Nat.add_assoc])

variable {N l b R B d : ℕ}

def feed (ξ : Fin l → Bool) (z : Fin b → Bool) (s : Fin (N / 4) → Bool) : Val (tape N l b) :=
  (bits (tape N l b)).symm (Sum.elim ξ (Sum.elim z s) ∘ address N l b)

theorem bits_feed (ξ : Fin l → Bool) (z : Fin b → Bool) (s : Fin (N / 4) → Bool)
    (i : slots (tape N l b)) :
    bits (tape N l b) (feed ξ z s) i = Sum.elim ξ (Sum.elim z s) (address N l b i) :=
  congrFun ((bits _).apply_symm_apply _) i

def padded (x : Val (tape N l b)) (ξ : Fin R → Fin l → Bool) (z : Fin b → Bool)
    (y : Links.Slot R N → Bool) (u : Fin (B * d)) : Val (tape N l b) :=
  if h : u.val < R then feed (ξ ⟨u.val, h⟩) z (Links.view ⟨u.val, h⟩ y) else x

def inputs (x : Val (tape N l b)) (ξ : Fin R → Fin l → Bool) (z : Fin b → Bool)
    (y : Links.Slot R N → Bool) (j : Fin B) : Val (copies (tape N l b) d) :=
  bundle _ d (fun i => padded x ξ z y (finProdFinEquiv (j, i)))

variable {F : Type} [Field F] (U : Val (tape N l b) → Val .unit → F) (ξ : Fin R → Fin l → Bool)

def scalar : F :=
  ∑ z : Fin b → Bool, ∑ y : Links.Slot R N → Bool, ∏ u, U (feed (ξ u) z (Links.view u y)) ()

private theorem product_pad {K : ℕ} (h : R ≤ K) (f : Fin R → F) :
    (∏ u : Fin K, if hp : u.val < R then f ⟨u.val, hp⟩ else 1) = ∏ u, f u := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Fin.prod_univ_add]
  simp

theorem substitute (x : Val (tape N l b))
    (G : Diagram F (copies (tape N l b) d) (copies .unit d))
    (hR : R ≤ B * d) (hx : U x () = 1) (hG : G.eval = power U d) :
    scalar U ξ = ∑ z, ∑ y, ∏ j : Fin B, G.eval (inputs x ξ z y j) (unitCopies d) := by
  unfold scalar
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  let f (u : Fin R) := U (feed (ξ u) z (Links.view u y)) ()
  have he (u : Fin (B * d)) : U (padded x ξ z y u) () =
      if hp : u.val < R then f ⟨u.val, hp⟩ else 1 := by
    unfold padded
    split <;> simp_all [f]
  symm
  rw [hG, ← eq_unitCopies d (bundle .unit d (fun _ => ()))]
  simp_rw [inputs, power_bundle]
  rw [← Fintype.prod_prod_type (fun ji => U (padded x ξ z y (finProdFinEquiv ji)) ()),
    Equiv.prod_comp finProdFinEquiv (fun u => U (padded x ξ z y u) ())]
  simp_rw [he]
  exact product_pad hR f

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Machine
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Machine

open Finset Classical
variable {F : Type} [Field F] {N R b : ℕ} {Q : Type} [Fintype Q]

private theorem view_zero (u : Fin R) :
    Links.view u (fun _ : Links.Slot R N => false) = fun _ => false := by
  funext i
  by_cases hi : ∃ s : {s : Links.Slot R N // Links.sees u s.1}, Links.address s.1 = i
  · obtain ⟨s, rfl⟩ := hi
    exact Links.view_address u _ s.val s.2
  · simp [Links.view, Function.extend_apply' _ _ _ hi]

private theorem zero_iff (y : Links.Slot R N → Bool) :
    (∀ u, Links.view u y = fun _ => false) ↔ y = fun _ => false := by
  constructor
  · intro hv
    funext e
    rw [← Links.view_address e.1.1.1 y e (.inl rfl), hv]
  · rintro rfl u
    exact view_zero u

def branch (code : Option Q ↪ (Fin b → Bool)) (run : Q → (Fin (N / 4) → Bool) → F)
    (z : Fin b → Bool) (y : Fin (N / 4) → Bool) : F :=
  Function.extend code (fun q => q.elim (if y = (fun _ => false) then 1 else 0) (fun t => run t y))
    (fun _ => 0) z

theorem branch_sum (hR : 0 < R) (code : Option Q ↪ (Fin b → Bool))
    (run : Fin R → Q → (Fin (N / 4) → Bool) → F) :
    (∑ z, ∑ y, ∏ u, branch code (run u) z (Links.view u y)) =
      1 + ∑ q, ∑ y, ∏ u, run u q (Links.view u y) := by
  rw [← sum_subset (subset_univ (univ.map code)), sum_map]
  · simp only [branch, code.injective.extend_apply]
    rw [Fintype.sum_option]
    simp only [Option.elim_none, Option.elim_some, prod_ite_zero, mem_univ, forall_const,
      prod_const_one, zero_iff, sum_ite_eq', ite_true]
  · intro z _ h
    have hz : ¬∃ q, code q = z := by
      rintro ⟨q, rfl⟩
      exact h (mem_map.mpr ⟨q, mem_univ q, rfl⟩)
    apply sum_eq_zero
    intro y _
    apply prod_eq_zero (mem_univ (⟨0, hR⟩ : Fin R))
    exact Function.extend_apply' _ _ _ hz

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Machine
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Finset Classical

variable {P C I F : Type} [Fintype P] [Fintype C] [Fintype I] [Field F]
  [DecidableEq P] [DecidableEq C] [DecidableEq I]

omit [Fintype C] [Fintype I] [DecidableEq P] in
theorem count_in_class (key : P → C) (s : P → I) (c : C) (i : I) :
    multiplicity (fun p : {p // key p = c} => s p.1) i =
      multiplicity (fun p => (key p, s p)) (c, i) := by
  refine Fintype.card_congr ?_
  exact (Equiv.subtypeSubtypeEquivSubtypeInter _ (fun p => s p = i)).trans
    (Equiv.subtypeEquivRight (fun _ => by simp))

omit [DecidableEq P] in
theorem prod_class (key : P → C) (w : P → F) :
    ∏ c, ∏ p : {p // key p = c}, w p.val = ∏ p, w p := by
  let e := Equiv.sigmaFiberEquiv key
  rw [← e.prod_comp, Fintype.prod_sigma]
  rfl

private theorem sum_condition {A : Type} [Fintype A] (p : A → Prop) [DecidablePred p] [Fintype {x // p x}] (w : A → F) :
    ∑ a : {a // p a}, w a.1 = ∑ a, if p a then w a else 0 := by
  rw [← sum_filter]
  exact (sum_subtype _ (by simp) _).symm

omit [DecidableEq I] in

theorem sum_classes (key : P → C) (p : (c : C) → ({u // key u = c} → I) → Prop)
    [∀ c, DecidablePred (p c)] [∀ c, Fintype {s // p c s}] (w : P → I → F) :
    (∏ c, ∑ s : {s // p c s}, ∏ i : {u // key u = c}, w i.1 (s.1 i)) =
      ∑ s : P → I, if ∀ c, p c (fun i => s i.val) then ∏ i, w i (s i) else 0 := by
  let e := ((Equiv.sigmaFiberEquiv key).symm.arrowCongr (Equiv.refl I)).trans
    (Equiv.piCurry (fun _ _ => I))
  have h (c : C) :
      (∑ s : {s // p c s}, ∏ i : {u // key u = c}, w i.1 (s.1 i)) =
        ∑ s, if p c s then ∏ i : {u // key u = c}, w i.1 (s i) else 0 :=
    sum_condition (p c) (fun s => ∏ i, w i.1 (s i))
  simp_rw [h]
  rw [Fintype.prod_sum, ← e.sum_comp]
  apply sum_congr rfl
  intro s _
  change (∏ c, if p c (fun i => s i.val) then
    ∏ i : {u // key u = c}, w i.1 (s i.val) else 0) = _
  rw [prod_ite_zero, prod_class key (fun i => w i (s i))]
  simp only [mem_univ, forall_const]

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout

open Classical Finset
variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h)

abbrev Slots (B : ℕ) := Packet n r (B * L.d) → Block n h

def pos (j : Fin B) (e : G.End) : Position n r (B * L.d) h :=
  let s := L.assign e
  ((s.1.1, finProdFinEquiv (j, s.1.2)), s.2)

def read (u : L.Slots B) (j : Fin B) (e : G.End) := u (L.pos j e).1 (L.pos j e).2

theorem read_load (u : Fin B → G.End → Bool) : L.read (L.batchLoad u) = u := by
  funext j e
  simp only [read, pos, batchLoad, Equiv.symm_apply_apply]
  exact L.load_assign _ _

def pin (u : L.Slots B) (s : Position n r (B * L.d) h) : F :=
  if u s.1 s.2 = false ∨ ∃ (j : Fin B) (e : G.End), L.pos j e = s then 1 else 0

private theorem unoccupied (v : Fin B → G.End → Bool) (s : Position n r (B * L.d) h)
    (hs : ¬ ∃ (j : Fin B) (e : G.End), L.pos j e = s) : L.batchLoad v s.1 s.2 = false := by
  unfold batchLoad load
  apply Function.extend_apply'
  rintro ⟨e, he⟩
  apply hs
  refine ⟨(finProdFinEquiv.symm s.1.2).1, e, ?_⟩
  simp only [pos, he, Prod.mk.eta, Equiv.apply_symm_apply]

theorem pin_load (v : Fin B → G.End → Bool) (s : Position n r (B * L.d) h) :
    L.pin (L.batchLoad v) s = 1 := by
  unfold pin
  by_cases he : ∃ (j : Fin B) (e : G.End), L.pos j e = s
  · exact ite_eq_left (.inr he)
  · exact ite_eq_left (.inl (L.unoccupied v s he))

private theorem restore (u : L.Slots B) (hpin : ∏ s, L.pin u s ≠ 0) :
    L.batchLoad (L.read u) = u := by
  funext p i
  let s := (p, i)
  change L.batchLoad (L.read u) s.1 s.2 = u s.1 s.2
  by_cases he : ∃ (j : Fin B) (e : G.End), L.pos j e = s
  · obtain ⟨j, e, he⟩ := he
    rw [← he]
    exact congrFun (congrFun (L.read_load (L.read u)) j) e
  · have hp := prod_ne_zero_iff.mp hpin s (mem_univ _)
    rw [L.unoccupied _ _ he]
    by_contra hh
    exact hp (ite_eq_right (not_or.mpr ⟨Ne.symm hh, he⟩))

def ground (x : Fin B → Val a) (y : Fin B → Val b) (u v : L.Slots B) : F :=
  (∏ j, ∏ q : G.V, G.normalized.vertex (x j) (y j) (L.read u j) (.inl q)) *
  (∏ j, ∏ q : G.Joint, G.normalized.vertex (x j) (y j) (L.read v j) (.inr q)) *
    ∏ s, L.pin u s

theorem ground_sum (x : Fin B → Val a) (y : Fin B → Val b) :
    ∑ u : L.Slots B, L.ground x y u u = ∏ j, G.eval (x j) (y j) := by
  let e : (Fin B → G.End → Bool) ↪ L.Slots B := ⟨L.batchLoad, L.batchLoad_injective⟩
  rw [← sum_subset (subset_univ (univ.map e)), sum_map]
  · change (∑ u, L.ground x y (L.batchLoad u) (L.batchLoad u)) = _
    simp only [ground, read_load, pin_load, prod_const_one, mul_one, ← prod_mul_distrib]
    have he (j : Fin B) : G.eval (x j) (y j) = ∑ s : G.End → Bool,
        (∏ q : G.V, G.normalized.vertex (x j) (y j) s (.inl q)) *
        (∏ q : G.Joint, G.normalized.vertex (x j) (y j) s (.inr q)) := by
      rw [← G.eval_normalized]
      unfold Diagram.eval
      apply sum_congr
      · ext; simp
      · exact fun _ _ => Fintype.prod_sum_type _
    simp_rw [he]
    rw [Fintype.prod_sum]
  · intro u _ hu
    have hpin : ∏ s, L.pin u s = 0 := by
      by_contra hn
      exact hu (mem_map.mpr ⟨_, mem_univ _, L.restore u hn⟩)
    simp only [ground, hpin, mul_zero]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Finset Classical
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d)

def classFactor (x y : Packet n r d → Block n h) (c : Class r)
    (z : A.Alphabet hn N R c) : F :=
  ∏ p, A.value (z.1.val p) R.1 (x p.val) (y p.val) (A.shared N R c) (z.2 p)

theorem class_sum (x y : Packet n r d → Block n h) (c : Class r) :
    ∑ z, A.classFactor hn N R x y c z =
      ∑ s : A.Selectors hn R c, ∏ p, A.weight (s.val p) (x p.val) (y p.val) := by
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro s _
  exact A.sum_wires _ _ _ _ _

theorem counts_match (s : Packet n r d → A.I) :
    (∀ c z, multiplicity (fun p : A.Members hn R c => s p.1) z = (R.2 (c, z)).val) ↔
      ∀ c, R.2 c = A.counts hn s R.1 c := by
  constructor
  · rintro h ⟨c, z⟩
    apply Fin.ext
    exact (h c z).symm.trans (count_in_class (packetClass hn R.1) s c z)
  · intro h c z
    rw [h (c, z)]
    exact count_in_class _ s c z

def valid : Prop := R.1 = first hn (fun j => A.total R (fun _ t => A.cross t j))

theorem report_sum (x y : Packet n r d → Block n h) :
    (if A.valid hn R then ∏ c, ∑ z, A.classFactor hn N R x y c z else 0) =
      ∑ s, if R = A.report hn s then ∏ p, A.weight (s p) (x p) (y p) else 0 := by
  have eq (s) : A.checks hn R s ↔ A.valid hn R ∧ ∀ c, R.2 c = A.counts hn s R.1 c := Iff.rfl
  simp_rw [← checks_iff, eq]
  by_cases hv : A.valid hn R
  · rw [ite_eq_left hv]
    simp only [hv, true_and]
    simp_rw [class_sum]
    have he := sum_classes (packetClass hn R.1)
      (fun c s => ∀ z, multiplicity s z = (R.2 (c, z)).val)
      (fun p t => A.weight t (x p) (y p))
    simp only [← A.counts_match hn R]
    exact he
  · rw [ite_eq_right hv]
    simp only [hv, false_and, ite_false, sum_const_zero]

theorem partitioned (x y : Packet n r d → Block n h) :
    (∑ R, if A.valid hn R then ∏ c, ∑ z, A.classFactor hn N R x y c z else 0) =
      if x = y then 1 else 0 := by
  simp_rw [A.report_sum hn N]
  rw [sum_comm]
  simp only [sum_ite_eq', mem_univ, ite_true, A.full_product]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Finset Spectral
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)

def piece (s : A.I) (i : Fin n) (x y : Block n h) (b : Bool) :
    (l : Bool) → (Fin (A.width s i l) → Bool) → F
  | true, z => A.side s i b x y z
  | false, _ => if b then 1 else A.weight s x y

private theorem prod_piece (s : A.I) (i : Fin n) (x y : Block n h)
    (l : Bool) (z : Fin (A.width s i l) → Bool) :
    (∏ b, A.piece s i x y b l z) = A.value s i x y l z := by
  cases l <;> simp [piece, value, mul_comm]

theorem piece_local (s : A.I) (i : Fin n) (x x' y y' : Block n h)
    (b l : Bool) (z : Fin (A.width s i l) → Bool)
    (hx : ∀ p, (l = true → p.1 i = b) → x p = x' p)
    (hy : ∀ p, (l = true → p.1 i ≠ b) → y p = y' p) :
    A.piece s i x y b l z = A.piece s i x' y' b l z := by
  cases l
  · have : x = x' := funext (fun p => hx p (by simp))
    have : y = y' := funext (fun p => hy p (by simp))
    subst x'
    subst y'
    rfl
  · exact A.depends s i b x x' y y' z (fun p h => hx p (fun _ => h))
      (fun p h => hy p (fun _ => h))

variable (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d)

def worker (c : Class r) (b : Bool) :=
  if b then A.dst hn N R (.inr c) else A.src hn N R (.inr c)

theorem row_dst (c : Class r) (p : A.Members hn R c)
    (i : Cube n × Fin h) (v b : Bool) (hi : A.shared N R c = true →
      (if v then !(i.1 R.1) else i.1 R.1) = b) :
    A.dst hn N R (.inl ((p.val, i), v)) = A.worker hn N R c b := by
  simp only [worker, dst, src, p.property]
  by_cases hl : A.shared N R c = true
  · have hg : c.1 ∉ A.reportGroups N R ∧ c.2.1 ∉ A.reportGroups N R :=
      of_decide_eq_true hl
    have he : endpoint (p.val, i) v R.1 = group p.val.1 R.1 b := by
      rw [← hi hl]
      cases v <;> simp [endpoint, corner, group, Cube.flip]
    have h₀ : group p.val.1 R.1 false = c.1 := congrArg Prod.fst p.property
    have h₁ : group p.val.1 R.1 true = c.2.1 := congrArg (fun c => c.2.1) p.property
    cases b <;> simp [hl, owner, he, h₀, h₁, hg]
  · simp [hl]

variable {hn N R}

def half (a : A.Assignment hn N R) (c : Class r) (b : Bool) :=
  let z := a (.inr c)
  ∏ p, A.piece (z.1.val p) R.1 (A.rows a false p.val) (A.rows a true p.val) b
    (A.shared N R c) (z.2 p)

def factor (a : A.Assignment hn N R) (u : Worker r) :=
  ∏ c, ∏ b, if A.worker hn N R c b = u then A.half a c b else 1

theorem prod_factor (a : A.Assignment hn N R) :
    (∏ u, A.factor a u) =
      ∏ c, A.classFactor hn N R (A.rows a false) (A.rows a true) c (a (.inr c)) := by
  unfold factor
  rw [prod_comm]
  apply prod_congr rfl
  intro c _
  rw [prod_comm]
  simp only [prod_ite_eq, mem_univ, ite_true, half, classFactor]
  rw [prod_comm]
  exact prod_congr rfl fun p _ => A.prod_piece _ _ _ _ _ _

theorem factor_local (a a' : A.Assignment hn N R) (u : Worker r)
    (ha : ∀ e, A.src hn N R e = u ∨ A.dst hn N R e = u → a e = a' e) :
    A.factor a u = A.factor a' u := by
  unfold factor
  apply prod_congr rfl
  intro c _
  apply prod_congr rfl
  intro b _
  by_cases he : A.worker hn N R c b = u
  · simp only [ite_eq_left he, half]
    have hz : a (.inr c) = a' (.inr c) := ha _ (by
      cases b
      · exact .inl he
      · exact .inr he)
    rw [hz]
    apply prod_congr rfl
    intro p _
    apply A.piece_local
    · intro i hi
      exact ha _ (.inr ((A.row_dst hn N R c p i false b hi).trans he))
    · intro i hi
      have hj : A.shared N R c = true → (!(i.1 R.1)) = b := by
        intro hl
        exact (show ∀ x y : Bool, x ≠ y → (!x) = y by decide) _ _ (hi hl)
      exact ha _ (.inr ((A.row_dst hn N R c p i true b hj).trans he))
  · simp [he]

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
open Finset Classical

variable {F : Type} [Field F] {a b : Wire} {G : Diagram F a b}
  {n r h B : ℕ} (L : Layout G n r h)

private abbrev Atom (B : ℕ) := (Fin B × G.normalized.V) ⊕ Position n r (B * L.d) h

private def loc : L.Atom B → Label n r
  | .inl q => L.color q.2
  | .inr p => Expansion.endpoint p false

private def atom (x : Fin B → Val a) (y : Fin B → Val b) (s t : L.Slots B) : L.Atom B → F
  | .inl (j, .inl v) => G.normalized.vertex (x j) (y j) (L.read s j) (.inl v)
  | .inl (j, .inr v) => G.normalized.vertex (x j) (y j) (L.read t j) (.inr v)
  | .inr p => L.pin s p

private theorem atom_prod (x : Fin B → Val a) (y : Fin B → Val b) (s t : L.Slots B) :
    ∏ v, L.atom x y s t v = L.ground x y s t := by
  rw [Fintype.prod_sum_type, Fintype.prod_prod_type]
  have H (j : Fin B) :
      (∏ v, L.atom x y s t (.inl (j, v))) =
        (∏ v : G.V, G.normalized.vertex (x j) (y j) (L.read s j) (.inl v)) *
        (∏ v : G.Joint, G.normalized.vertex (x j) (y j) (L.read t j) (.inr v)) :=
    Fintype.prod_sum_type _
  simp_rw [H, prod_mul_distrib]
  rfl

theorem endpoint_false (j : Fin B) (e : G.End) :
    Expansion.endpoint (L.pos j e) false = L.color (.inl (G.station e)) :=
  congrArg Prod.fst (L.follows e)

theorem endpoint_true (j : Fin B) (e : G.End) :
    Expansion.endpoint (L.pos j e) true = L.color (.inr (G.junction e)) :=
  congrArg Prod.snd (L.follows e)

variable (A : Expansion F n h) {hn : 2 ≤ n} {N : ℕ} {R : A.Report r (B * L.d)}

def base (x : Fin B → Val a) (y : Fin B → Val b) (s : A.Assignment hn N R) (u : Worker r) : F :=
  ∏ q : L.Atom B, if A.owner hn N R (L.loc q) = u then
    L.atom x y (A.rows s false) (A.rows s true) q else 1

theorem prod_base (x : Fin B → Val a) (y : Fin B → Val b) (s : A.Assignment hn N R) :
    ∏ u, L.base A x y s u = L.ground x y (A.rows s false) (A.rows s true) := by
  unfold base
  rw [prod_comm]
  simpa only [prod_ite_eq, mem_univ, ite_true] using L.atom_prod x y (A.rows s false) (A.rows s true)

theorem base_local {x x' : Fin B → Val a} {y y' : Fin B → Val b}
    {s t : A.Assignment hn N R} (u : Worker r)
    (hx : ∀ j i, A.owner hn N R (L.color (.inr (.inl i))) = u → bits a (x j) i = bits a (x' j) i)
    (hy : ∀ j i, A.owner hn N R (L.color (.inr (.inr (.inl i)))) = u →
      bits b (y j) i = bits b (y' j) i)
    (he : ∀ e, A.src hn N R e = u → s e = t e) :
    L.base A x y s u = L.base A x' y' t u := by
  apply prod_congr rfl
  intro q _
  split_ifs with hq
  · rcases q with ⟨j, v|v⟩|p
    · apply G.station_local
      intro e h
      apply he (.inl (L.pos j e, false))
      simpa only [loc, Expansion.src, endpoint_false, h] using hq
    · apply G.junction_local
      · intro i hi
        exact hx j i (by rw [hi]; exact hq)
      · intro i hi
        exact hy j i (by rw [hi]; exact hq)
      · intro e h
        apply he (.inl (L.pos j e, true))
        simpa only [loc, Expansion.src, endpoint_true, h] using hq
    · have hp : A.rows s false p.1 p.2 = A.rows t false p.1 p.2 := he (.inl (p, false)) hq
      simp only [atom, pin, hp]
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Layout
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Finset Classical

variable {F : Type} [Field F] {n h d r : ℕ}

namespace Expansion
variable (A : Expansion F n h) (hn : 2 ≤ n) (N : ℕ)

abbrev Accepted (ok : A.Report r d → Prop) := {R // A.valid hn R ∧ ok R}

theorem partitioned_filter (ok : A.Report r d → Prop)
    (ho : ∀ s, ok (A.report hn s)) (x y : Packet n r d → Block n h) :
    (∑ R : A.Accepted hn ok, ∏ c, ∑ z, A.classFactor hn N R.1 x y c z) =
      if x = y then 1 else 0 := by
  let f (R : A.Report r d) := ∏ c, ∑ z, A.classFactor hn N R x y c z
  have he (R : A.Report r d) (hv : A.valid hn R) (hbad : ¬ok R) : f R = 0 := by
    have h := A.report_sum hn N R x y
    rw [ite_eq_left hv] at h
    refine h.trans (sum_eq_zero ?_)
    intro s _
    have he : R ≠ A.report hn s := fun hs => hbad (hs.symm ▸ ho s)
    exact ite_eq_right he
  have hi := sum_subtype (F := inferInstanceAs (Fintype (A.Accepted hn ok))) (univ.filter (fun R => A.valid hn R ∧ ok R))
    (p := fun R => A.valid hn R ∧ ok R) (by simp) f
  change (∑ R : A.Accepted hn ok, f R.1) = _
  rw [← hi, sum_filter, ← A.partitioned hn N]
  apply sum_congr rfl
  intro R _
  change (if A.valid hn R ∧ ok R then f R else 0) = if A.valid hn R then f R else 0
  by_cases hv : A.valid hn R
  · by_cases hg : ok R
    · simp [hv, hg]
    · simp [hv, hg, he R hv hg]
  · simp [hv]

end Expansion

namespace Layout

variable {a b : Wire} {G : Diagram F a b} {B : ℕ} (L : Layout G n r h)
  (A : Expansion F n h) {hn : 2 ≤ n} {N : ℕ} {R : A.Report r (B * L.d)}

def localWeight (x : Fin B → Val a) (y : Fin B → Val b) (u : Worker r)
    (s : A.Assignment hn N R) : F := L.base A x y s u * A.factor s u

theorem localWeight_depends {x x' : Fin B → Val a} {y y' : Fin B → Val b}
    (u : Worker r) (s t : A.Assignment hn N R)
    (hx : ∀ j i, A.owner hn N R (L.color (.inr (.inl i))) = u → bits a (x j) i = bits a (x' j) i)
    (hy : ∀ j i, A.owner hn N R (L.color (.inr (.inr (.inl i)))) = u →
      bits b (y j) i = bits b (y' j) i)
    (he : ∀ e, A.src hn N R e = u ∨ A.dst hn N R e = u → s e = t e) :
    L.localWeight A x y u s = L.localWeight A x' y' u t :=
  congrArg₂ (· * ·) (L.base_local A u hx hy (fun e h => he e (.inl h))) (A.factor_local s t u he)

private theorem localWeight_sum (x : Fin B → Val a) (y : Fin B → Val b) :
    (∑ s : A.Assignment hn N R, ∏ u, L.localWeight A x y u s) =
      ∑ v, ∑ w, L.ground x y v w * ∏ c, ∑ z, A.classFactor hn N R v w c z := by
  simp only [localWeight, prod_mul_distrib, prod_base, Expansion.prod_factor]
  rw [A.sum_assignment hn N R
    (fun v w z => L.ground x y v w * ∏ c, A.classFactor hn N R v w c (z c))]
  simp only [← mul_sum, ← Fintype.prod_sum]

theorem virtual (hn : 2 ≤ n) (N : ℕ) (ok : A.Report r (B * L.d) → Prop)
    (ho : ∀ s, ok (A.report hn s)) (x : Fin B → Val a) (y : Fin B → Val b) :
    (∏ j, G.eval (x j) (y j)) =
      ∑ R : A.Accepted hn ok, ∑ s : A.Assignment hn N R.1, ∏ u, L.localWeight A x y u s := by
  rw [← L.ground_sum]
  simp_rw [localWeight_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro v _
  rw [sum_comm]
  simp only [← mul_sum, A.partitioned_filter hn N ok ho, mul_ite, mul_one, mul_zero,
    sum_ite_eq, mem_univ, ite_true]

end Layout
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Classical Finset
variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N : ℕ) (R : A.Report r d) (idx : Worker r ≃ Fin (3 * r))
  (hb : A.budget hn N R) (hN : 64 * (3 * r) ^ 2 ≤ N) {T : Type} [Fintype T]
  (s t : T → Worker r)

def extraSrc := idx ∘ Sum.elim s (A.src hn N R)
def extraDst := idx ∘ Sum.elim t (A.dst hn N R)
def extraSize := Sum.elim (fun _ : T => 1) (A.size R)
abbrev ExtraSymbol := Sum.elim (fun _ : T => Bool) (A.symbol hn N R)

instance extraFintype : (e : T ⊕ Edge n r d h) → Fintype (A.ExtraSymbol hn N R e)
  | .inl _ => inferInstanceAs (Fintype Bool)
  | .inr e => inferInstanceAs (Fintype (A.symbol hn N R e))

def extraCode (e : T ⊕ Edge n r d h) : A.ExtraSymbol hn N R e ↪ (Fin (A.extraSize R e) → Bool) :=
  match e with
  | .inl _ => ⟨fun b _ => b, fun _ _ he => congrFun he (0 : Fin 1)⟩
  | .inr e => A.symbolCode hn N R e

variable (ht : ∀ u, 128 * Fintype.card {e // s e ≠ t e ∧ (s e = u ∨ t e = u)} ≤ N)

include hb ht in
theorem extra_bound (i : Fin (3 * r)) :
    ∑ e ∈ univ.filter (fun e => A.extraSrc hn N R idx s e ≠ A.extraDst hn N R idx t e ∧
      (A.extraSrc hn N R idx s e = i ∨ A.extraDst hn N R idx t e = i)), A.extraSize R e ≤ N / 64 := by
  obtain ⟨u, rfl⟩ := idx.surjective i
  have hb' := hb u
  have ht' := ht u
  rw [sum_filter, Fintype.sum_sum_type]
  simp only [extraSrc, extraDst, extraSize, Function.comp_apply, Sum.elim_inl, Sum.elim_inr,
    ne_eq, idx.injective.eq_iff, sum_boole, Nat.cast_id]
  simp only [ne_eq, sum_filter, Fintype.card_subtype] at hb' ht'
  omega

abbrev ExtraSerial :=
  Links.Numbering (Encoded.left (A.extraSrc hn N R idx s) (A.extraDst hn N R idx t) (A.extraSize R))
    (Encoded.right (A.extraSrc hn N R idx s) (A.extraDst hn N R idx t) (A.extraSize R))

variable [DecidableEq T] (g : Worker r → (T → Bool) → A.Assignment hn N R → F)

private def joint (i : Fin (3 * r)) (x : (e : T ⊕ Edge n r d h) → A.ExtraSymbol hn N R e) : F :=
  g (idx.symm i) (fun e => x (.inl e)) (fun e => x (.inr e))

def extraProcessor (serial : A.ExtraSerial hn N R idx s t) : Fin (3 * r) → (Fin (N / 4) → Bool) → F :=
  Encoded.worker (A.extraSrc hn N R idx s) (A.extraDst hn N R idx t) (A.ExtraSymbol hn N R)
    (A.extraSize R) (A.extraCode hn N R) (A.extra_bound hn N R idx hb s t ht) hN
    (A.joint hn N R idx g) serial

theorem extraProcessor_congr {g g' : Worker r → (T → Bool) → A.Assignment hn N R → F}
    (serial : A.ExtraSerial hn N R idx s t) (u : Fin (3 * r)) (he : g (idx.symm u) = g' (idx.symm u)) :
    A.extraProcessor hn N R idx hb hN s t ht g serial u =
      A.extraProcessor hn N R idx hb hN s t ht g' serial u := by
  funext v
  simp only [extraProcessor, Encoded.worker, Links.worker, Links.site, Links.tally,
    Encoded.bitSite, Encoded.localize, joint, he]

theorem physical_extra
    (hg : ∀ u y y' a a', (∀ e, s e = u ∨ t e = u → y e = y' e) →
      (∀ e, A.src hn N R e = u ∨ A.dst hn N R e = u → a e = a' e) → g u y a = g u y' a')
    (serial : A.ExtraSerial hn N R idx s t := fun _ _ => (Fintype.equivFin _).symm) :
    (∑ y, ∑ a, ∏ u, g u y a) =
      ∑ z, ∏ i, A.extraProcessor hn N R idx hb hN s t ht g serial i (Links.view i z) := by
  calc
    _ = ∑ x, ∏ i, A.joint hn N R idx g i x := by
      let e := Equiv.sumPiEquivProdPi (A.ExtraSymbol (T := T) hn N R)
      rw [← e.symm.sum_comp, Fintype.sum_prod_type]
      apply sum_congr rfl
      intro y _
      apply sum_congr rfl
      intro a _
      exact (idx.symm.prod_comp (fun u => g u y a)).symm
    _ = _ := by
      apply Encoded.contract (A.extraSrc hn N R idx s) (A.extraDst hn N R idx t)
        (A.ExtraSymbol hn N R) (A.extraSize R) (A.extraCode hn N R)
        (A.extra_bound hn N R idx hb s t ht) hN (A.joint hn N R idx g) _ serial
      intro i x y he
      apply hg
      · intro e h
        exact he (.inl e) (h.imp idx.eq_symm_apply.mp idx.eq_symm_apply.mp)
      · intro e h
        exact he (.inr e) (h.imp idx.eq_symm_apply.mp idx.eq_symm_apply.mp)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Pin

open Machine
variable {N l b r B d : ℕ} (pad : Val (tape N l b))

def input (y : Pin N l b r → Bool) (j : Fin B) : Val (copies (tape N l b) d) :=
  inputs pad (literal y) (broadcast y) (link y) j

private theorem view_local {R : ℕ} (x y : Links.Slot R N → Bool) (u : Fin R)
    (i : Fin (N / 4)) (he : ∀ e, Links.address e = i → x e = y e) :
    Links.view u x i = Links.view u y i := by
  by_cases h : ∃ s : {s : Links.Slot R N // Links.sees u s.1}, Links.address s.1 = i
  · obtain ⟨s, rfl⟩ := h
    rw [Links.view_address _ _ _ s.2, Links.view_address _ _ _ s.2]
    exact he s.1 rfl
  · simp [Links.view, Function.extend_apply' _ _ _ h]

theorem input_local (x y : Pin N l b r → Bool) (j : Fin B)
    (i : slots (copies (tape N l b) d))
    (he : ∀ e, position e = address N l b (port (tape N l b) d i).2 → x e = y e) :
    bits (copies (tape N l b) d) (input pad x j) i = bits (copies (tape N l b) d) (input pad y j) i := by
  rw [input, input, inputs, inputs, bits_bundle, bits_bundle]
  unfold padded
  split
  · rw [bits_feed, bits_feed]
    generalize address N l b (port (tape N l b) d i).2 = t at he ⊢
    rcases t with k|k|k
    · exact he (.inl (_, k)) rfl
    · exact he (.inr (.inl k)) rfl
    · apply view_local
      exact fun e h => he (.inr (.inr e)) (congrArg (fun s => (.inr (.inr s) : Ports N l b)) h)
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Pin
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Classical Machine
variable {F : Type} [Field F] {N l b n h d B r : ℕ}

abbrev MachineDiagram (F : Type) (N l b d : ℕ) :=
  Diagram F (copies (tape N l b) d) (copies .unit d)

structure Scheme (A : Expansion F n h) (hn : 2 ≤ n) (G : MachineDiagram F N l b d) (r B : ℕ) where
  links : 64 * (3 * r) ^ 2 ≤ N
  layout : Layout G n r h
  colors : Ports N l b → Label n r
  exterior : ∀ i, layout.color (.inr (.inl i)) = colors (address N l b (port (tape N l b) d i).2)
  packets : ∀ s : Packet n r (B * layout.d) → A.I, A.budget hn N (A.report hn s)
  pins : ∀ (R : A.Report r (B * layout.d)) (u : Worker r),
    let f := A.owner hn N R ∘ colors
    128 * Fintype.card {e : Pin N l b r // Pin.src f e ≠ Pin.dst f e ∧
      (Pin.src f e = u ∨ Pin.dst f e = u)} ≤ N

namespace Scheme

variable {A : Expansion F n h} {hn : 2 ≤ n} {G : MachineDiagram F N l b d}
  (S : Scheme A hn G r B)

abbrev Report := A.Accepted (r := r) (d := B * S.layout.d) hn (A.budget hn N)

def toSite (R : S.Report) := A.owner hn N R.1 ∘ S.colors

abbrev Serial (R : S.Report) :=
  A.ExtraSerial hn N R.1 (Worker.index r) (Pin.src (S.toSite R)) (Pin.dst (S.toSite R))

variable (pad : Val (tape N l b)) (R : S.Report)

def joint (ξ : Fin l → Bool) (u : Worker r) (y : Pin N l b r → Bool)
    (z : A.Assignment hn N R.1) : F :=
  Pin.mask F u ξ y * S.layout.localWeight A (Pin.input pad y) (fun _ => unitCopies d) u z

theorem joint_local (ξ : Fin l → Bool) (u : Worker r) (y y' : Pin N l b r → Bool)
    (s t : A.Assignment hn N R.1)
    (hy : ∀ e, Pin.src (S.toSite R) e = u ∨ Pin.dst (S.toSite R) e = u → y e = y' e)
    (hs : ∀ e, A.src hn N R.1 e = u ∨ A.dst hn N R.1 e = u → s e = t e) :
    S.joint pad R ξ u y s = S.joint pad R ξ u y' t := by
  unfold joint
  apply congrArg₂ (· * ·) (Pin.mask_local u ξ y y' _ (fun e h => hy e (.inl h)))
  apply S.layout.localWeight_depends A u s t _ (fun _ _ _ => rfl) hs
  intro j i hi
  apply Pin.input_local
  intro e he
  apply hy e
  right
  unfold Pin.dst toSite Function.comp
  rw [he, ← S.exterior]
  exact hi

def simulate (serial : S.Serial R) (u : Fin (3 * r)) (ξ : Fin l → Bool) (bits : Fin (N / 4) → Bool) : F :=
  A.extraProcessor hn N R.1 (Worker.index r) R.2.2 S.links
    (Pin.src (S.toSite R)) (Pin.dst (S.toSite R)) (S.pins R.1) (S.joint pad R ξ) serial u bits

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme

open Finset Classical Machine
variable {F : Type} [Field F] {N l b n h d B r : ℕ} {A : Expansion F n h}
  {hn : 2 ≤ n} {G : MachineDiagram F N l b d} (S : Scheme A hn G r B)
  (pad : Val (tape N l b)) (ξ : Fin (3 * r) → Fin l → Bool)

private theorem route (R : S.Report) (serial : S.Serial R) :
    (∑ y, ∑ a : A.Assignment hn N R.1, ∏ u, S.joint pad R (ξ (Worker.index r u)) u y a) =
      ∑ t, ∏ i, S.simulate pad R serial i (ξ i) (Links.view i t) := by
  let g := fun u => S.joint pad R (ξ (Worker.index r u)) u
  have he := A.physical_extra hn N R.1 (Worker.index r) R.2.2 S.links
    (Pin.src (S.toSite R)) (Pin.dst (S.toSite R)) (S.pins R.1) g
    (fun u => S.joint_local pad R _ u) serial
  refine he.trans (sum_congr rfl (fun t _ => prod_congr rfl (fun i _ => ?_)))
  unfold simulate
  apply congrFun
  apply A.extraProcessor_congr
  simp only [g, Equiv.apply_symm_apply]

private theorem unpinned (serial : (R : S.Report) → S.Serial R) :
    (∑ z, ∑ y, ∏ j : Fin B, G.eval (inputs pad ξ z y j) (unitCopies d)) =
      ∑ R, ∑ t, ∏ i, S.simulate pad R (serial R) i (ξ i) (Links.view i t) := by
  rw [← Pin.sum_masks ξ (fun s z y => ∏ j : Fin B, G.eval (inputs pad s z y j) (unitCopies d))]
  have he (y : Pin N l b r → Bool) :=
    S.layout.virtual A hn N (A.budget hn N) S.packets (Pin.input pad y) (fun _ => unitCopies d)
  simp only [Pin.input] at he
  simp_rw [he, mul_sum, ← prod_mul_distrib]
  rw [sum_comm]
  apply sum_congr rfl
  intro R _
  exact S.route pad ξ R (serial R)

theorem replay (U : Val (tape N l b) → Val .unit → F) (serial : (R : S.Report) → S.Serial R)
    (hR : 3 * r ≤ B * d) (hx : U pad () = 1) (hG : G.eval = power U d) :
    scalar U ξ = ∑ R, ∑ t, ∏ i, S.simulate pad R (serial R) i (ξ i) (Links.view i t) :=
  (substitute U ξ pad G hR hx hG).trans (S.unpinned pad ξ serial)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme
end
end

section
namespace OAI

open scoped BigOperators

namespace MatrixMultiplication.Foundation
namespace Tensor

variable {K A B C D E F : Type*} [CommSemiring K]

def matrixCoefficients (A B C : Type*) [DecidableEq A] [DecidableEq B] [DecidableEq C] :
    Tensor K (A × B) (B × C) (C × A) :=
  fun x y z => if x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1 then 1 else 0

theorem matrixMultiplication_eq_matrixCoefficients (a b c : ℕ) :
    matrixMultiplication a b c = matrixCoefficients (K := ℂ) (Fin a) (Fin b) (Fin c) := rfl

theorem contract_matrixCoefficients [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (left : A × B → K) (right : B × C → K) (i : A) (k : C) :
    contract (matrixCoefficients A B C) left right (k, i) =
      ∑ j, left (i, j) * right (j, k) := by
  simp [contract, matrixCoefficients, Fintype.sum_prod_type, ite_and, ite_mul]

theorem matrixCoefficients_product [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq D] [DecidableEq E] [DecidableEq F]
    (x : (A × D) × (B × E)) (y : (B × E) × (C × F)) (z : (C × F) × (A × D)) :
    product (matrixCoefficients (K := K) A B C) (matrixCoefficients D E F)
      ((x.1.1, x.2.1), (x.1.2, x.2.2))
      ((y.1.1, y.2.1), (y.1.2, y.2.2))
      ((z.1.1, z.2.1), (z.1.2, z.2.2)) =
      matrixCoefficients (A × D) (B × E) (C × F) x y z := by
  simp only [product, matrixCoefficients, Prod.ext_iff]
  split_ifs <;> simp_all

theorem matrixCoefficients_cyclic [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (x : B × C) (y : C × A) (z : A × B) :
    matrixCoefficients (K := K) A B C z x y = matrixCoefficients B C A x y z := by
  have h : (z.2 = x.1 ∧ x.2 = y.1 ∧ y.2 = z.1) ↔
      (x.2 = y.1 ∧ y.2 = z.1 ∧ z.2 = x.1) :=
    ⟨fun h => ⟨h.2.1, h.2.2, h.1⟩, fun h => ⟨h.2.2, h.1, h.2.1⟩⟩
  simp only [matrixCoefficients, h]

theorem matrixCoefficients_rank_of_product [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq D] [DecidableEq E] [DecidableEq F] {r : ℕ}
    (hproduct : RankAtMost (product (matrixCoefficients (K := K) A B C)
      (matrixCoefficients D E F)) r) :
    RankAtMost (matrixCoefficients (K := K) (A × D) (B × E) (C × F)) r := by
  have h := hproduct.pullback
    (fun x : (A × D) × (B × E) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
    (fun y : (B × E) × (C × F) => ((y.1.1, y.2.1), (y.1.2, y.2.2)))
    (fun z : (C × F) × (A × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
  have heq : pullback
      (fun x : (A × D) × (B × E) => ((x.1.1, x.2.1), (x.1.2, x.2.2)))
      (fun y : (B × E) × (C × F) => ((y.1.1, y.2.1), (y.1.2, y.2.2)))
      (fun z : (C × F) × (A × D) => ((z.1.1, z.2.1), (z.1.2, z.2.2)))
      (product (matrixCoefficients (K := K) A B C) (matrixCoefficients D E F)) =
      matrixCoefficients (K := K) (A × D) (B × E) (C × F) := by
    funext x y z
    exact matrixCoefficients_product x y z
  rw [heq] at h
  exact h

theorem matrixCoefficients_product_rank [DecidableEq A] [DecidableEq B] [DecidableEq C]
    [DecidableEq D] [DecidableEq E] [DecidableEq F] {r s : ℕ}
    (hT : RankAtMost (matrixCoefficients (K := K) A B C) r)
    (hS : RankAtMost (matrixCoefficients (K := K) D E F) s) :
    RankAtMost (matrixCoefficients (K := K) (A × D) (B × E) (C × F)) (r * s) :=
  matrixCoefficients_rank_of_product (hT.product hS)

theorem matrixCoefficients_batch_rank [DecidableEq A] [DecidableEq B] [Fintype B]
    {R k r batches : ℕ}
    (houter : RankAtMost (matrixCoefficients (K := K) A A A) R)
    (hbatch : RankAtMost (directSum (fun _ : Fin k => matrixCoefficients (K := K) B B B)) r)
    (hfit : R ≤ batches * k) :
    RankAtMost (matrixCoefficients (K := K) (A × B) (A × B) (A × B)) (batches * r) :=
  matrixCoefficients_rank_of_product (houter.batch_product hbatch hfit)

theorem matrixCoefficients_power [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (n : ℕ) (x : (Fin n → A) × (Fin n → B))
    (y : (Fin n → B) × (Fin n → C)) (z : (Fin n → C) × (Fin n → A)) :
    Tensor.power (matrixCoefficients (K := K) A B C) n
      (fun i => (x.1 i, x.2 i)) (fun i => (y.1 i, y.2 i)) (fun i => (z.1 i, z.2 i)) =
      matrixCoefficients (Fin n → A) (Fin n → B) (Fin n → C) x y z := by
  simp only [Tensor.power, matrixCoefficients, Fintype.prod_boole, forall_and, ← funext_iff]

theorem matrixCoefficients_cyclic_rank [DecidableEq A] [DecidableEq B] [DecidableEq C]
    {r : ℕ} (h : RankAtMost (matrixCoefficients (K := K) A B C) r) :
    RankAtMost (matrixCoefficients (K := K) B C A) r := by
  rcases h with ⟨a, b, c, heq⟩
  refine ⟨b, c, a, ?_⟩
  funext x y z
  rw [← matrixCoefficients_cyclic (K := K) x y z]
  rw [congrFun (congrFun (congrFun heq z) x) y]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [rankOne]
  ring

end Tensor
end MatrixMultiplication.Foundation

end OAI
end
