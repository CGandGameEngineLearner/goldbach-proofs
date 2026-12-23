import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book029
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book033
import Mathlib.FieldTheory.Finite.Basic
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere

open Plant
open scoped Classical

structure Template (F B T E X : Type) (r : ℕ) where
  stations : ℕ
  ports : ℕ
  label : Fin stations → T
  seam : Fin ports → E
  width : Fin (stations + ports) → ℕ
  weight : (i : Fin stations) → X → bitsAt (width (Fin.castAdd ports i)) r → B
  rule : Bits width → F

namespace Template

variable {F B T E X : Type} [Field F] [Field B] [Algebra F B] {r : ℕ}
  (u : Template F B T E X r)

def eval (x : X) (h : E → Wedge r) : B :=
  ∑ σ : (i : Fin (u.stations + u.ports)) → bitsAt (u.width i) r,
    (∏ j, algebraMap F B (u.rule (fun i => σ i j))) *
      (∏ i, u.weight i x (σ (Fin.castAdd u.ports i))) *
      (if ∀ i, (markCode (u.width (Fin.natAdd u.stations i)) r
        (σ (Fin.natAdd u.stations i))).val = h (u.seam i) then 1 else 0)

end Template
end OAI.LinearAlgebra.MatrixExponent.Sphere
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid

open Finset Plant
open scoped Classical

variable {V E C : Type} {r : ℕ}

def read (rank : E → ℕ) (s : Finset E) (x : Fin s.card → Bool) (e : E) : Bool :=
  if h : e ∈ s then x ((number rank s).symm ⟨e, h⟩) else false

def write (rank : E → ℕ) (s : Finset E) (x : E → Fin r → Bool) : bitsAt s.card r :=
  fun j i => x (number rank s i).val j

theorem read_write (rank : E → ℕ) {s : Finset E} (x : E → Fin r → Bool) (j : Fin r) {e : E} (he : e ∈ s) :
    read rank s (write rank s x j) e = x e j := by simp [read, write, he]

theorem read_ext {rank : E → ℕ} {s : Finset E} {x y : Fin s.card → Bool}
    (h : ∀ e ∈ s, read rank s x e = read rank s y e) : x = y := by
  funext i
  let e := number rank s i
  have he := h e.val e.property
  simpa [read, e, (number rank s i).property] using he

variable [Fintype V] [Fintype E] [Fintype C] (g : Grid V E C)

abbrev Index (c : C) := Fin ((g.stations c).card + (g.ports c).card)

def label (c : C) (i : Fin (g.stations c).card) : V := (number g.stationRank (g.stations c) i).val

def seam (c : C) (i : Fin (g.ports c).card) : g.Seam := (number g.seamRank (g.ports c) i).val

def mark (c : C) : g.Index c → Finset E :=
  Fin.append (g.uses ∘ g.label c) (g.carries ∘ g.seam c)

@[simp] theorem mark_label (c : C) (i : Fin (g.stations c).card) :
    g.mark c (Fin.castAdd _ i) = g.uses (g.label c i) := Fin.append_left _ _ _

@[simp] theorem mark_seam (c : C) (i : Fin (g.ports c).card) :
    g.mark c (Fin.natAdd _ i) = g.carries (g.seam c i) := Fin.append_right _ _ _

omit [Fintype E] [Fintype C] in
theorem label_cell (c : C) (i : Fin (g.stations c).card) : g.cell (g.label c i) = c :=
  (mem_filter.mp (number g.stationRank (g.stations c) i).property).2

omit [Fintype V] [Fintype E] in
theorem seam_installed (c : C) (s : g.Seam) (hs : s.val.1 = c ∨ s.val.2 = c) :
    ∃ i, g.seam c i = s := by
  have h : s ∈ g.ports c := mem_filter.mpr ⟨mem_univ _, hs⟩
  exact ⟨(number g.seamRank (g.ports c)).symm ⟨s, h⟩, by simp [seam]⟩

theorem appears (e : E) : ∃ i, e ∈ g.mark (g.cell (g.src e)) i := by
  let c := g.cell (g.src e)
  have h : g.src e ∈ g.stations c := by simp [stations, c]
  refine ⟨Fin.castAdd _ ((number g.stationRank (g.stations c)).symm ⟨g.src e, h⟩), ?_⟩
  simp [c, label, uses]

theorem touches (c : C) (i : g.Index c) {e : E} (he : e ∈ g.mark c i) :
    g.cell (g.src e) = c ∨ g.cell (g.dst e) = c := by
  induction i using Fin.addCases with
  | left i =>
    rw [mark_label] at he
    rcases (mem_filter.mp he).2 with hs | hd
    · exact .inl (hs ▸ g.label_cell _ i)
    · exact .inr (hd ▸ g.label_cell _ i)
  | right i =>
    rw [mark_seam] at he
    obtain ⟨hs, hd⟩ := (mem_filter.mp he).2
    rw [hs, hd]
    exact (mem_filter.mp (number g.seamRank (g.ports c) i).property).2

def width (c : C) (i : g.Index c) := (g.mark c i).card

abbrev Local (r : ℕ) (c : C) := ∀ i, bitsAt (g.width c i) r

def Agree (c : C) (x : Bits (g.width c)) : Prop :=
  ∀ i j e, e ∈ g.mark c i → e ∈ g.mark c j →
    read g.packetRank (g.mark c i) (x i) e = read g.packetRank (g.mark c j) (x j) e

def template (F : Type) [Field F] {B X : Type}
    (weight : V → X → (E → Fin r → Bool) → B) (c : C) : Template F B V g.Seam X r where
  stations := (g.stations c).card
  ports := (g.ports c).card
  label := g.label c
  seam := g.seam c
  width := g.width c
  weight i x z := weight (g.label c i) x (fun e j => read g.packetRank (g.mark c (Fin.castAdd _ i)) (z j) e)
  rule p := if g.Agree c p then 1 else 0

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
open Finset
open scoped Classical

variable {V E C : Type} (g : Grid V E C)

def labelEquiv [Fintype V] : (Σ c, Fin (g.stations c).card) ≃ V :=
  Equiv.ofBijective (fun p => g.label p.1 p.2) (by
    constructor
    · rintro ⟨c, i⟩ ⟨d, j⟩ he
      have eq : c = d := (g.label_cell c i).symm.trans
        ((congrArg g.cell he).trans (g.label_cell d j))
      subst d
      have h : i = j := (number g.stationRank (g.stations c)).injective (Subtype.ext he)
      subst j
      rfl
    · intro v
      have h : v ∈ g.stations (g.cell v) := by simp [stations]
      exact ⟨⟨g.cell v, (number g.stationRank _).symm ⟨v, h⟩⟩, by simp [label]⟩)

def endCell (s : g.Seam) (t : Bool) := cond t s.val.2 s.val.1

variable [Fintype C]

def side (c : C) (i : Fin (g.ports c).card) := decide ((g.seam c i).val.2 = c)

theorem endCell_side (c : C) (i : Fin (g.ports c).card) :
    g.endCell (g.seam c i) (g.side c i) = c := by
  have hs : (g.seam c i).val.1 = c ∨ (g.seam c i).val.2 = c :=
    (mem_filter.mp (number g.seamRank (g.ports c) i).property).2
  by_cases h : (g.seam c i).val.2 = c
  · simp [endCell, side, h]
  · simp [endCell, side, h, hs.resolve_right h]

def seamEquiv : (Σ c, Fin (g.ports c).card) ≃ g.Seam × Bool :=
  Equiv.ofBijective (fun p => (g.seam p.1 p.2, g.side p.1 p.2)) (by
    constructor
    · rintro ⟨c, i⟩ ⟨d, j⟩ he
      obtain ⟨hs, ht⟩ := Prod.mk.inj he
      have eq : c = d := (g.endCell_side c i).symm.trans
        ((congrArg₂ g.endCell hs ht).trans (g.endCell_side d j))
      subst d
      have h : i = j := (number g.seamRank (g.ports c)).injective (Subtype.ext hs)
      subst j
      rfl
    · rintro ⟨q, _|_⟩
      · obtain ⟨i, hi⟩ := g.seam_installed q.val.1 q (.inl rfl)
        exact ⟨⟨_, i⟩, Prod.ext hi (by simp [side, hi, q.property.1.symm])⟩
      · obtain ⟨i, hi⟩ := g.seam_installed q.val.2 q (.inr rfl)
        exact ⟨⟨_, i⟩, Prod.ext hi (by simp [side, hi])⟩)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
open Finset Plant
open scoped Classical

variable {V E C : Type} {r : ℕ}

private theorem code_read {rank : E → ℕ} {s t : Finset E} (x : bitsAt s.card r) (y : bitsAt t.card r)
    (h : s = t) (he : (markCode _ r x).val = (markCode _ r y).val) (j : Fin r) (e : E) :
    read rank s (x j) e = read rank t (y j) e := by
  subst t
  rw [(markCode _ r).injective (Subtype.ext he)]

variable [Fintype V] [Fintype E] [Fintype C] (g : Grid V E C)

def energy (r : ℕ) (s : g.Seam) := r * (8 * (g.carries s).card ^ 2)

abbrev State (r : ℕ) := ∀ s, Level r (g.energy r s)
abbrev Profile (r : ℕ) := g.State r × (∀ c, g.Local r c)

def Fits (h : g.State r) (c : C) (x : g.Local r c) : Prop :=
  ∀ i, (markCode (g.width c (Fin.natAdd _ i)) r (x (Fin.natAdd _ i))).val = (h (g.seam c i)).val

def Valid (z : g.Profile r) : Prop :=
  ∀ c, (∀ j, g.Agree c (fun i => z.2 c i j)) ∧ g.Fits z.1 c (z.2 c)

def record (x : E → Fin r → Bool) : g.Profile r :=
  (fun s => markCode _ r (write g.packetRank (g.carries s) x), fun c i => write g.packetRank (g.mark c i) x)

theorem valid_record (x : E → Fin r → Bool) : g.Valid (g.record x) := by
  intro c
  constructor
  · intro j i i' e hi hi'
    exact (read_write g.packetRank x j hi).trans (read_write g.packetRank x j hi').symm
  · intro i
    exact congrArg (fun s : Finset E => (markCode _ r (write g.packetRank s x)).val) (g.mark_seam c i)

theorem record_injective : Function.Injective (g.record (r := r)) := by
  intro x y he
  funext e j
  let c := g.cell (g.src e)
  obtain ⟨i, hi⟩ := g.appears e
  rw [← read_write g.packetRank x j hi, ← read_write g.packetRank y j hi]
  exact congrArg (fun z : g.Profile r => read g.packetRank (g.mark c i) (z.2 c i j) e) he

private theorem across {z : g.Profile r} (hz : g.Valid z) (e : E) (j : Fin r)
    (i : g.Index (g.cell (g.src e))) (i' : g.Index (g.cell (g.dst e)))
    (hi : e ∈ g.mark _ i) (hi' : e ∈ g.mark _ i')
    (hne : g.cell (g.src e) ≠ g.cell (g.dst e)) :
    read g.packetRank (g.mark _ i) (z.2 _ i j) e = read g.packetRank (g.mark _ i') (z.2 _ i' j) e := by
  let c := g.cell (g.src e)
  let d := g.cell (g.dst e)
  let s : g.Seam := ⟨(c, d), hne, e, rfl, rfl⟩
  obtain ⟨u, hu⟩ := g.seam_installed c s (.inl rfl)
  obtain ⟨v, hv⟩ := g.seam_installed d s (.inr rfl)
  let k := Fin.natAdd (g.stations c).card u
  let l := Fin.natAdd (g.stations d).card v
  have hk : g.mark c k = g.carries s := by rw [mark_seam, hu]
  have hl : g.mark d l = g.carries s := by rw [mark_seam, hv]
  have he : e ∈ g.carries s := mem_filter.mpr ⟨mem_univ _, rfl, rfl⟩
  have eq := ((hz c).2 u).trans
    ((congrArg (fun s => (z.1 s).val) (hu.trans hv.symm)).trans ((hz d).2 v).symm)
  exact ((hz c).1 j i k e hi (hk.symm ▸ he)).trans
    ((code_read _ _ (hk.trans hl.symm) eq j e).trans ((hz d).1 j l i' e (hl.symm ▸ he) hi'))

theorem valid_range {z : g.Profile r} (hz : g.Valid z) : ∃ x, g.record x = z := by
  choose i hi using g.appears
  let x e j := read g.packetRank (g.mark _ (i e)) (z.2 _ (i e) j) e
  have hx c k j e (he : e ∈ g.mark c k) : x e j = read g.packetRank (g.mark c k) (z.2 c k j) e := by
    by_cases h : g.cell (g.src e) = c
    · subst c
      exact (hz _).1 j _ k e (hi e) he
    · have ht := (g.touches c k he).resolve_left h
      subst c
      exact g.across hz e j _ _ (hi e) he h
  have local_eq : (g.record x).2 = z.2 := by
    funext c k j
    exact read_ext fun e he => (read_write g.packetRank x j he).trans (hx c k j e he)
  refine ⟨x, Prod.ext ?_ local_eq⟩
  funext s
  obtain ⟨p, hp⟩ := g.seam_installed s.val.1 s (.inl rfl)
  have h₁ := (g.valid_record x s.val.1).2 p
  have h₂ := (hz s.val.1).2 p
  rw [local_eq] at h₁
  exact Subtype.ext ((congrArg (fun t => ((g.record x).1 t).val) hp.symm).trans
    ((h₁.symm.trans h₂).trans (congrArg (fun t => (z.1 t).val) hp)))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
open Finset Plant
open scoped Classical

variable {V E C X B : Type} [Fintype V] [Fintype E] [Fintype C] {r : ℕ}
  (g : Grid V E C) (F : Type) [Field F] [Field B] [Algebra F B]
  (w : V → X → (E → Fin r → Bool) → B)

instance stateFintype : Fintype (g.State r) := inferInstance

def LocalWeight := ∀ v x s t, (∀ e ∈ g.uses v, s e = t e) → w v x s = w v x t

private def term (x : X) (s : g.State r) (c : C) (t : g.Local r c) : B :=
  (∏ j, algebraMap F B ((g.template F w c).rule (fun i => t i j))) *
    (∏ i, (g.template F w c).weight i x (t (Fin.castAdd _ i))) *
      if g.Fits s c t then 1 else 0

private theorem term_valid {z : g.Profile r} (x : X)
    (h : (∏ c, g.term F w x z.1 c (z.2 c)) ≠ 0) : g.Valid z := by
  intro c
  have hc := prod_ne_zero_iff.mp h c (mem_univ _)
  unfold term at hc
  refine ⟨?_, ?_⟩
  · intro j
    have hj := prod_ne_zero_iff.mp (mul_ne_zero_iff.mp (mul_ne_zero_iff.mp hc).1).1 j (mem_univ _)
    by_contra hn
    simp [template, hn] at hj
  · by_contra hn
    rw [ite_eq_right hn, mul_zero] at hc
    exact hc rfl

private theorem term_record (hw : g.LocalWeight w) (x : X) (s : E → Fin r → Bool) (c : C) :
    g.term F w x (g.record s).1 c ((g.record s).2 c) = ∏ v ∈ g.stations c, w v x s := by
  have hv := g.valid_record s c
  unfold term
  rw [ite_eq_left hv.2, mul_one]
  have he (j : Fin r) : (g.template F w c).rule (fun i => (g.record s).2 c i j) = 1 :=
    ite_eq_left (hv.1 j)
  simp_rw [he, map_one]
  rw [prod_const_one, one_mul]
  trans ∏ i : Fin (g.stations c).card, w (g.label c i) x s
  · refine prod_congr rfl fun i _ => ?_
    apply hw
    intro e he
    funext j
    exact read_write g.packetRank s j ((g.mark_label c i).symm ▸ he)
  · rw [prod_subtype (g.stations c) (fun _ => Iff.rfl)]
    exact Equiv.prod_comp (number g.stationRank (g.stations c)) (fun v => w v.val x s)

theorem sew (hw : g.LocalWeight w) (x : X) :
    (∑ s : g.State r, ∏ c, (g.template F w c).eval x (fun e => (s e).val)) =
      ∑ t : E → Fin r → Bool, ∏ v, w v x t := by
  let value (p : g.Profile r) := ∏ c, g.term F w x p.1 c (p.2 c)
  trans ∑ p, value p
  · rw [Fintype.sum_prod_type]
    apply sum_congr rfl
    intro s _
    trans ∏ c, ∑ t, g.term F w x s c t
    · apply prod_congr rfl
      intro c _
      unfold Template.eval term
      apply sum_congr rfl
      intro t _
      congr! 2
    · rw [Fintype.prod_sum]
  · rw [← sum_subset (subset_univ (univ.image (g.record (r := r)))) (by
        intro p _ hp
        by_contra h
        obtain ⟨t, ht⟩ := g.valid_range (g.term_valid F w x h)
        exact hp (mem_image.mpr ⟨t, mem_univ _, ht⟩)),
      sum_image g.record_injective.injOn]
    apply sum_congr rfl
    intro t _
    simp only [value, term_record g F w hw]
    exact prod_fiberwise _ _ _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Grid
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Private

open Sphere Plant Finset
variable {F B : Type} [Field F] [Field B] [Algebra F B] {m n b d r : ℕ}

def Program.lift (B : Type) [Field B] [Algebra F B] (p : Program F n b d) :
    Program B n b d where
  labels := p.labels
  scalar e i := algebraMap F B (p.scalar e i)
  table e i j x y := algebraMap F B (p.table e i j x y)

private def push (u : Site F r) : Site B r := (algebraMap F B u.1, u.2)

private theorem push_bundle (z : Fin m → F) (V : Fin m → Wedge r) (l : List (Fin m)) :
    (bundle z V l).map push = bundle (algebraMap F B ∘ z) V l := by
  simp [bundle, List.map_flatMap, Function.comp_def, push]

private theorem push_sphere (xs : List (Site F r)) :
    algebraMap F B (wick fieldKernel xs) = wick fieldKernel (xs.map push) := by
  rw [wick_hom, wick_map]
  simp only [map_kernel, push]

theorem lift_eval (p : Program F n b d) (z : Fin m → F) (y q : Fin n → F)
    {w : Fin m → ℕ} (X : Marks w (d * b)) :
    algebraMap F B (p.eval q (marked z y X)) =
      (p.lift B).eval (algebraMap F B ∘ q) (marked (algebraMap F B ∘ z) (algebraMap F B ∘ y) X) := by
  simp only [Program.eval, Program.lift, term, marked, map_sum, map_prod, map_mul,
    push_sphere, List.map_append, push_bundle]
  rfl

theorem lift_demand (w : Fin m → ℕ) (L : Bits w → F) (X : Marks w r) :
    algebraMap F B (demand w L X) = demand w (algebraMap F B ∘ L) X := by
  simp only [demand, map_sum, apply_ite (algebraMap F B), map_prod, map_zero, Function.comp_apply]

end OAI.LinearAlgebra.MatrixExponent.Routing.Private
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Template

open Plant Routing.Private Finset
open scoped Classical

variable {F B T E X : Type} [Field F] [Field B] [Algebra F B] {r : ℕ}
  (u : Template F B T E X r)

abbrev old (i : Fin u.stations) := Fin.castAdd u.ports i
abbrev edge (i : Fin u.ports) := Fin.natAdd u.stations i

abbrev level (i : Fin (u.stations + u.ports)) := r * (8 * (u.width i) ^ 2)

abbrev Local := ∀ i, Level r (u.level (u.old i))

def complete (a : u.Local) (h : E → Wedge r) (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    Marks u.width r :=
  Fin.addCases a (fun j => ⟨h (u.seam j), he j⟩)

def stationWeight (x : X) (i : Fin u.stations) (w : Level r (u.level (u.old i))) : B :=
  ∑ y, if markCode _ r y = w then u.weight i x y else 0

omit [Field F] [Algebra F B] in
theorem stationWeight_code (x : X) (i : Fin u.stations) (y : bitsAt (u.width (u.old i)) r) :
    u.stationWeight x i (markCode _ r y) = u.weight i x y := by
  simp [stationWeight, (markCode (u.width (u.old i)) r).injective.eq_iff]

theorem eval_demand (x : X) (h : E → Wedge r)
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    u.eval x h = ∑ a : u.Local, (∏ i, u.stationWeight x i (a i)) *
      demand u.width (algebraMap F B ∘ u.rule) (u.complete a h he) := by
  unfold eval demand
  simp_rw [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro σ _
  let y : u.Local := fun i => markCode _ r (σ (u.old i))
  have agree (v : u.Local) :
      (∀ i, markCode (u.width i) r (σ i) = u.complete v h he i) ↔
        y = v ∧ ∀ i, (markCode (u.width (u.edge i)) r (σ (u.edge i))).val = h (u.seam i) := by
    rw [Fin.forall_fin_add]
    simp only [old, edge, complete, Fin.addCases_left, Fin.addCases_right, funext_iff, y, Subtype.ext_iff]
  simp only [agree, ite_and, mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true, y, old, edge,
    stationWeight_code, Function.comp_apply, mul_one]
  split_ifs
  · exact mul_comm _ _
  · rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Template

open Plant Surface Routing.Private Finset
open scoped Classical

variable {F B T E X : Type} [Field B] {n b d : ℕ}
  (u : Template F B T E X (d * b))

abbrev Name (T : Type) (n : ℕ) := T ⊕ Option (Fin n)

variable (p : Program B n b d)

abbrev Atom := Station B (d * b) d (Name T n) (X × Fin p.labels)

variable (s : Shape n b d) (z : Fin (u.stations + u.ports) → B) (y : Fin n → B) (w : B)

def original (i : Fin u.stations) : Atom (T := T) (X := X) p where
  pos := z (u.old i)
  label := .inl (u.label i)
  a := u.level (u.old i)
  b := 0
  table x a _ := u.stationWeight x.1 i a

def aux (i : Fin n) : Atom (T := T) (X := X) p where
  pos := y i
  label := .inr (some i)
  a := (s.1 i).val
  b := (s.2 i).val
  table x := p.table s x.2 i

def collector : Atom (T := T) (X := X) p where
  pos := w
  label := .inr none
  a := 0
  b := 0
  table x _ _ := p.scalar s x.2

def cell : Cell B (d * b) d (Name T n) E (X × Fin p.labels) where
  ports := List.ofFn fun i => (u.seam i, z (u.edge i))
  stations := collector p s w :: (List.ofFn (aux p s y) ++ List.ofFn (u.original p z))

variable (P : ℕ) (x : X) (v : Fin p.labels)

private theorem batch_original (f : Test B (d * b) d) :
    batch P (x, v) (List.ofFn (u.original p z)) f =
      ∑ a : u.Local, (∏ i, u.stationWeight x i (a i)) *
        f (bundle (fun i => z (u.old i) ^ P) (fun i => (a i).val) (List.finRange _)) [] := by
  rw [batch_ofFn]
  change (∑ a : u.Local, ∑ a' : Fin u.stations → Level d 0,
    (∏ i, u.stationWeight x i (a i)) *
      f (bundle (fun i => z (u.old i) ^ P) (fun i => (a i).val) (List.finRange _))
        (bundle (fun i => z (u.old i)) (fun i => (a' i).val) (List.finRange _))) = _
  refine sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_unique]
  have hempty : bundle (fun i => z (u.old i)) (fun _ => (vac d).val)
      (List.finRange u.stations) = [] := by simp [bundle, vac]
  rw [show (default : Fin u.stations → Level d 0) = fun _ => vac d from Subsingleton.elim _ _, hempty]

private theorem bundle_complete (a : u.Local) (h : E → Wedge (d * b))
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    bundle (fun i => z i ^ P) (fun i => (u.complete a h he i).val) (List.finRange _) =
      bundle (fun i => z (u.old i) ^ P) (fun i => (a i).val) (List.finRange _) ++
        ends P h (List.ofFn fun i => (u.seam i, z (u.edge i))) := by
  unfold bundle ends modes
  rw [show List.finRange (u.stations + u.ports) =
    (List.finRange u.stations).map u.old ++ (List.finRange u.ports).map u.edge by
    rw [← List.ofFn_id, List.ofFn_add]
    simp [List.ofFn_eq_map, old]; exact fun _ => rfl]
  simp only [List.ofFn_eq_map, List.flatMap_append, List.flatMap_map,
    complete, old, edge, Fin.addCases_left, Fin.addCases_right]

private theorem reverse_sums {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (f : I → J → K → B) : (∑ i, ∑ j, ∑ k, f i j k) = ∑ k, ∑ j, ∑ i, f i j k := by
  simp_rw [sum_comm (s := univ (α := J)) (t := univ (α := K))]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

private theorem eval_cell (h : E → Wedge (d * b))
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    (u.cell p s z y w).eval P (x, v) h =
      ∑ a : u.Local, (∏ i, u.stationWeight x i (a i)) * p.scalar s v *
        term y s (p.table s v) (marked (fun i => z i ^ P) (fun i => y i ^ P) (u.complete a h he)) := by
  simp only [Cell.eval, cell, batch, collector]
  rw [Fintype.sum_unique, Fintype.sum_unique]
  change p.scalar s v * batch P (x, v) _ (fun l m => forms (l ++ _) m) = _
  rw [batch_append, batch_ofFn]
  simp_rw [batch_original]
  unfold term marked
  simp only [bundle_complete, mul_sum, forms, List.append_nil, List.append_assoc]
  rw [reverse_sums]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro l _
  apply sum_congr rfl
  intro m _
  simp only [aux, modes, bundle]
  ring

theorem eval_install [Field F] [Algebra F B] (h : E → Wedge (d * b))
    (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j))
    (hp : ∀ a : Marks u.width (d * b),
      p.eval y (marked (fun i => z i ^ P) (fun i => y i ^ P) a) =
        demand u.width (algebraMap F B ∘ u.rule) a) :
    (∑ s, ∑ v, (u.cell p s z y w).eval P (x, v) h) = u.eval x h := by
  rw [eval_demand u x h he]
  simp_rw [← hp, Program.eval, mul_sum, eval_cell u _ _ _ _ _ _ _ _ _ he, mul_assoc]
  simp_rw [sum_comm (s := univ (α := Fin p.labels)) (t := univ (α := u.Local))]
  rw [sum_comm]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Template

open Filter
open Routing.Private
open scoped Classical

variable {F K B T E X : Type} [Field F] [Field B] [Algebra F B] {m n b d P : ℕ}

abbrev MarksAt (B : Type) (n m : ℕ) := Fin m ⊕ Option (Fin n) ↪ B

def oldPos (q : MarksAt B n m) : Fin m ↪ B := ⟨fun i => q (.inl i), q.injective.comp Sum.inl_injective⟩

def auxPos (q : MarksAt B n m) : Fin n ↪ B :=
  ⟨fun i => q (.inr (some i)), q.injective.comp (Sum.inr_injective.comp (Option.some_injective _))⟩

structure Patch (u : Template F B T E X (d * b)) (P n : ℕ) (ε : ℝ) where
  pos : MarksAt B n (u.stations + u.ports)
  program : Program B n b d
  small : (program.labels : ℝ) ≤ Real.exp (ε * d * b)
  sound : ∀ a : Marks u.width (d * b),
    program.eval (auxPos pos) (marked (fun i => oldPos pos i ^ P) (fun i => auxPos pos i ^ P) a) =
      demand u.width (algebraMap F B ∘ u.rule) a

def Patch.cell {u : Template F B T E X (d * b)} {ε : ℝ} (p : u.Patch P n ε) (s : Shape n b d) :=
  u.cell p.program s (oldPos p.pos) (auxPos p.pos) (p.pos (.inr none))

theorem Patch.eval {u : Template F B T E X (d * b)} {ε : ℝ} (p : u.Patch P n ε)
    (x : X) (h : E → Wedge (d * b)) (he : ∀ j, energy (h (u.seam j)).val = u.level (u.edge j)) :
    (∑ s, ∑ v, (p.cell s).eval P (x, v) h) = u.eval x h :=
  u.eval_install _ _ _ _ _ _ _ he p.sound

theorem patches [Fintype F] [Field K] [Infinite K] [Algebra F K] [NeZero n]
    (sync : Prices.SharedPrice K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ d : ℕ in atTop,
      ∀ (P : ℕ), Function.Injective (fun x : F => x ^ P) →
      ∀ (B T E X : Type) (_ : Field B) (_ : Algebra F B) (u : Template F B T E X (d * b)),
        (∑ i, 4 * u.width i) ≤ n → u.stations + u.ports + n + 1 ≤ Fintype.card F →
        Nonempty (u.Patch P n ε) := by
  filter_upwards [install (n := n) (F := F) sync hε] with b hb
  filter_upwards [hb] with d hd
  intro P hP B T E X _ _ u hw hcard
  let q : MarksAt F n (u.stations + u.ports) := Classical.choice
    (Function.Embedding.nonempty_of_card_le (by simpa [add_assoc] using hcard))
  let f : F ↪ F := ⟨fun x => x ^ P, hP⟩
  let z := (oldPos q).trans f
  let y := (auxPos q).trans f
  have distinct (i j) : y j ≠ z i := by
    intro h
    have he := q.injective (f.injective h)
    contradiction
  obtain ⟨p, hp, he⟩ := hd _ z y (auxPos q) distinct u.width hw u.rule
  let g : F ↪ B := ⟨algebraMap F B, (algebraMap F B).injective⟩
  refine ⟨⟨q.trans g, p.lift B, hp, fun a => ?_⟩⟩
  have h := congrArg (algebraMap F B) (he a)
  rw [lift_eval, lift_demand] at h
  have hz : algebraMap F B ∘ z = fun i => oldPos (q.trans g) i ^ P :=
    funext fun _ => map_pow _ _ _
  have hy : algebraMap F B ∘ y = fun i => auxPos (q.trans g) i ^ P :=
    funext fun _ => map_pow _ _ _
  rw [hz, hy] at h
  exact h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Template

open Finset Routing.Private
open scoped Classical

variable {F B T E X V L : Type} [Field F] [Field B] [Algebra F B]
  {n b d P : ℕ} {ε : ℝ} {u : V → Template F B T E X (d * b)}

abbrev Kits (u : V → Template F B T E X (d * b)) (P n : ℕ) (ε : ℝ) :=
  ∀ i, (u i).Patch P n ε

abbrev Keys (p : Kits u P n ε) := ∀ i, Fin (p i).program.labels

def cells (p : Kits u P n ε) (tag : V → Name T n → L) (s : V → Shape n b d) (i : V) :
    Surface.Cell B (d * b) d L E (X × Keys p) :=
  ((p i).cell (s i)).pull (fun x => (x.1, x.2 i)) (tag i)

variable [Fintype V] [Fintype E]

theorem eval_cells (p : Kits u P n ε) (tag : V → Name T n → L) (D : E → ℕ)
    (he : ∀ i j, D ((u i).seam j) = (u i).level ((u i).edge j)) (x : X) :
    (∑ s, ∑ v, Surface.eval P (cells p tag s) D (x, v)) =
      ∑ h : ∀ e, Level (d * b) (D e), ∏ i, (u i).eval x (fun e => (h e).val) := by
  unfold Surface.eval
  simp_rw [sum_comm (s := univ (α := Keys p)) (t := univ (α := ∀ e, Level (d * b) (D e)))]
  rw [sum_comm]
  apply sum_congr rfl
  intro h _
  have each (i : V) := (p i).eval x (fun e => (h e).val)
    (fun j => (h ((u i).seam j)).property.trans (he i j))
  simp only [cells, Surface.Cell.eval_pull, ← each]
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro a _
  rw [Fintype.prod_sum]

end OAI.LinearAlgebra.MatrixExponent.Sphere.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Template
open Routing.Private Surface

variable {F B T E X C L : Type} [Field F] [Field B] [Algebra F B]
  {n d b m : ℕ} {ε : ℝ} {u : C → Template F B T E X (d * b)}
  (p : Kits u m n ε) (tag : C → Name T n → L) (s : C → Shape n b d) (c : C)

private def place (v : Atom (T := T) (X := X) (p c).program) :
    Station B (d * b) d L (X × Keys p) :=
  v.pull (fun x => (x.1, x.2 c)) (tag c)

def originalAt (i : Fin (u c).stations) :=
  place p tag c ((u c).original (p c).program (oldPos (p c).pos) i)

def auxAt (i : Fin n) :=
  place p tag c (aux (p c).program (s c) (auxPos (p c).pos) i)

def collectorAt :=
  place p tag c (collector (p c).program (s c) ((p c).pos (.inr none)))

theorem cells_stations :
    (cells p tag s c).stations = collectorAt p tag s c ::
      (List.ofFn (auxAt p tag s c) ++ List.ofFn (originalAt p tag c)) := by
  simp only [cells, Cell.pull, Patch.cell, cell, List.map_cons, List.map_append, List.map_ofFn]
  rfl

theorem cells_ports : (cells p tag s c).ports =
    List.ofFn (fun j => ((u c).seam j, oldPos (p c).pos ((u c).edge j))) := rfl

private theorem marks_nodup {B : Type} {k n : ℕ} (q : MarksAt B n k) :
    (q (.inr none) :: (List.ofFn (auxPos q) ++ List.ofFn (oldPos q))).Nodup := by
  simp only [List.nodup_cons, List.mem_append, List.mem_ofFn, List.nodup_append,
    List.nodup_ofFn]
  refine ⟨?_, (auxPos q).injective, (oldPos q).injective, ?_⟩
  · rintro (⟨i, h⟩ | ⟨i, h⟩) <;> cases q.injective h
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ h
    cases q.injective h

theorem cells_positions :
    ((cells p tag s c).stations.map Station.pos ++ (cells p tag s c).ports.map Prod.snd).Nodup := by
  rw [cells_stations, cells_ports]
  simp only [List.map_cons, List.map_append, List.map_ofFn, List.cons_append, List.append_assoc]
  have h := marks_nodup (p c).pos
  rw [List.ofFn_add (f := ⇑(oldPos (p c).pos))] at h
  exact h

end OAI.LinearAlgebra.MatrixExponent.Sphere.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing

open scoped Classical

private theorem ordered_index {A : Type} [Fintype A] (t : A → ℕ) (ht : Function.Injective t)
    (n r : ℕ) (hcard : Fintype.card A = n * r) :
    ∃ f : A ≃ Fin n × Fin r,
      (∀ i, (finProdFinEquiv (f i)).val = (Finset.univ.filter (fun j => t j < t i)).card) ∧
      ∀ i j, t i + 1 = t j → (f i).2.val + 1 < r →
      (f i).1 = (f j).1 ∧ (f i).2.val + 1 = (f j).2.val := by
  let : LinearOrder A := LinearOrder.lift' t ht
  let g := (Fintype.orderIsoFinOfCardEq A hcard).symm
  let f := g.toEquiv.trans finProdFinEquiv.symm
  have index (a : A) : finProdFinEquiv (f a) = g a := finProdFinEquiv.apply_symm_apply _
  refine ⟨f, fun i => ?_, fun i j hij hi => ?_⟩
  · have eq : (Finset.univ.filter (fun j => t j < t i)).image g = Finset.Iio (g i) := by
      ext j
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      constructor
      · rintro ⟨x, h, rfl⟩
        exact g.lt_iff_lt.mpr h
      · exact fun h => ⟨g.symm j, g.symm_apply_lt.mpr h, g.apply_symm_apply _⟩
    rw [index, ← Fin.card_Iio, ← eq, Finset.card_image_of_injective _ g.injective]
  have hlt : g i < g j := g.strictMono (show t i < t j by omega)
  have hstep : (g i).val + 1 = (g j).val := by
    by_contra hn
    let k : Fin (n * r) := ⟨(g i).val + 1, by omega⟩
    have h₁ : t i < t (g.symm k) := g.lt_symm_apply.mpr (show (g i).val < k.val by simp [k])
    have h₂ : t (g.symm k) < t j := g.symm_apply_lt.mpr (show k.val < (g j).val by dsimp [k]; omega)
    omega
  have he : ((f i).1, ⟨(f i).2.val + 1, hi⟩) = f j := by
    apply finProdFinEquiv.injective
    apply Fin.ext
    rw [index, finProdFinEquiv_apply_val, ← hstep, ← index, finProdFinEquiv_apply_val]
    exact Nat.add_right_comm _ _ _
  have h₁ := congrArg Prod.fst he
  have h₂ := congrArg (fun p => p.2.val) he
  exact ⟨h₁, h₂⟩

variable {F : Type} {a b : Wire} {G : Diagram F a b} {r : ℕ}

def Packets.Ordered (p : Packets G r) : Prop :=
  ∀ {e f}, G.source e = G.source f → G.target e = G.target f →
    G.srcOffset e + 1 = G.srcOffset f → (p.bits e).2.val + 1 < r →
      (p.bits e).1 = (p.bits f).1 ∧ (p.bits e).2.val + 1 = (p.bits f).2.val

def ordinal (G : Diagram F a b) (i : G.E) :=
  (Finset.univ.filter fun j => (G.source j, G.target j) = (G.source i, G.target i) ∧
    G.srcOffset j < G.srcOffset i).card

def Packets.Numbered (p : Packets G r) : Prop :=
  (∀ i, (p.bits i).2.val = ordinal G i % r) ∧
  ∀ i j, G.source i = G.source j → G.target i = G.target j →
    ((p.bits i).1 = (p.bits j).1 ↔ ordinal G i / r = ordinal G j / r)

theorem ordered_packets (G : Diagram F a b) (r : ℕ)
    (hw : ∀ v w, r ∣ Fintype.card {e // G.source e = v ∧ G.target e = w}) :
    ∃ p : Packets G r, p.Ordered ∧ p.Numbered := by
  let edge e := (G.source e, G.target e)
  let fiber q := {e // edge e = q}
  have div (q : G.V × G.V) : r ∣ Fintype.card (fiber q) := by
    obtain ⟨v, w⟩ := q
    simpa [fiber, edge, Fintype.card_subtype] using hw v w
  choose n hn using div
  let off q (e : fiber q) := G.srcOffset e.val
  have inj q : Function.Injective (off q) := fun i j he =>
    Subtype.ext (G.srcOffset_inj (congrArg Prod.fst (i.property.trans j.property.symm)) he)
  choose idx hrank hidx using fun q => ordered_index (off q) (inj q) (n q) r (by rw [hn, mul_comm])
  let E := Σ q, Fin (n q)
  let flat : (Σ q, Fin (n q) × Fin r) ≃ E × Fin r :=
    { toFun := fun p => (⟨p.1, p.2.1⟩, p.2.2)
      invFun := fun p => ⟨p.1.1, p.1.2, p.2⟩
      left_inv _ := rfl, right_inv _ := rfl }
  let p : Packets G r :=
    { E := E
      src := fun i => i.1.1
      dst := fun i => i.1.2
      bits := (Equiv.sigmaFiberEquiv edge).symm.trans ((Equiv.sigmaCongrRight idx).trans flat)
      left _ := rfl
      right _ := rfl }
  have read (q) (e) (he : edge e = q) :
      p.bits e = (⟨q, (idx q ⟨e, he⟩).1⟩, (idx q ⟨e, he⟩).2) := by subst q; rfl
  have rank (q) (e : G.E) (he : edge e = q) :
      (finProdFinEquiv (idx q ⟨e, he⟩)).val = ordinal G e := by
    rw [hrank]
    unfold ordinal
    apply Finset.card_bij (fun x _ => x.val)
    · intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2.trans he.symm, (Finset.mem_filter.mp hx).2⟩
    · exact fun _ _ _ _ h => Subtype.ext h
    · intro x hx
      obtain ⟨_, h, ho⟩ := Finset.mem_filter.mp hx
      exact ⟨⟨x, h.trans he⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ho⟩, rfl⟩
  have val (q) (e : G.E) (he : edge e = q) :
      (idx q ⟨e, he⟩).1.val = ordinal G e / r ∧ (idx q ⟨e, he⟩).2.val = ordinal G e % r := by
    rw [← rank q e he]
    have h := finProdFinEquiv.symm_apply_apply (idx q ⟨e, he⟩)
    rw [finProdFinEquiv_symm_apply] at h
    exact ⟨congrArg (fun x => x.1.val) h.symm, congrArg (fun x => x.2.val) h.symm⟩
  refine ⟨p, ?_, ?_, ?_⟩
  · intro e f hs ht ho hm
    have eq : edge f = edge e := Prod.ext hs.symm ht.symm
    rw [read _ e rfl] at hm ⊢
    rw [read _ f eq]
    obtain ⟨he, hi⟩ := hidx (edge e) ⟨e, rfl⟩ ⟨f, eq⟩ ho hm
    exact ⟨congrArg (Sigma.mk (edge e)) he, hi⟩
  · intro e
    rw [read _ e rfl]
    exact (val _ e rfl).2
  · intro e f hs ht
    have eq : edge f = edge e := Prod.ext hs.symm ht.symm
    rw [read _ e rfl, read _ f eq, ← (val _ e rfl).1, ← (val _ f eq).1]
    exact ⟨congrArg (fun x : E => x.2.val), fun h => congrArg (Sigma.mk _) (Fin.ext h)⟩

end OAI.LinearAlgebra.MatrixExponent.Packing
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
open Finset
open scoped Classical

variable {F T E V X : Type} {r t P g H U : ℕ} (s : Stage F r t T V E X)

theorem portWeight_eq_sum (v : V) (h : ((s.ports v).map Prod.fst).Nodup) :
    portWeight s.scene.level (s.scene.cell v).ports = ∑ e ∈ s.edges v, s.scene.level e := by
  unfold ports at h
  rw [edges, List.sum_toFinset _ h, List.map_map]
  rfl

variable [Fintype V]

theorem energy_le (P H : ℕ) (v : V) :
    P * sumA (s.scene.cell v).stations + sumB (s.scene.cell v).stations ≤
      (s.ledger P H).mobile v + (s.ledger P H).collected v := by
  simp only [ledger, tally, sumA, sumB]
  generalize (s.scene.cell v).stations = us
  induction us with
  | nil => simp
  | cons a as ih =>
    have ha : P * a.a + a.b ≤ a.label.role.mobile (2 * P * H) (energyOf P a) +
        a.label.role.collected (energyOf P a) := by
      cases a.label.role <;> simp [Role.mobile, Role.collected, energyOf]
    simp only [List.map_cons, List.sum_cons, mul_add]
    omega

variable [Field F] [Fintype E] {s} {s' : Stage F r t T V E X}

theorem Reach.room (h : s.Reach P g H U s') (hp : 0 < P) (hh : 0 < H)
    (unique : ∀ v, ((s.ports v).map Prod.fst).Nodup) (M N : ℕ)
    (hm : ∀ v, (2 * P * H) * (s.scene.cell v).positions.length +
      (∑ e ∈ s.edges v, P * s.scene.level e) ≤ (2 * P * H) * M)
    (hn : ∀ v, (s.ledger P H).cost g v +
      (1 + 2 * g) * (∑ e ∈ s.edges v, P * s.scene.level e) ≤ N) : s'.Room M N := by
  intro v
  have he := h.budget
  have pt := congrFun h.ports_eq v
  change (s'.scene.cell v).ports = (s.scene.cell v).ports at pt
  constructor
  · have hs : (s'.scene.cell v).positions.length + (∑ e ∈ s.edges v, s.hits e) ≤
        (s.scene.cell v).positions.length + (∑ e ∈ s.edges v, s'.hits e) := by
      have := h.stations_le v
      simp only [Cell.positions, List.length_append, List.length_map, pt]
      omega
    have hsum : (2 * P * H) * (∑ e ∈ s.edges v, s'.hits e) ≤
        (∑ e ∈ s.edges v, P * s.scene.level e) + (2 * P * H) * (∑ e ∈ s.edges v, s.hits e) := by
      rw [mul_sum, mul_sum, ←sum_add_distrib]
      exact sum_le_sum fun e _ => le_trans (Nat.le_add_left _ _) (he.edge e)
    have hs' := Nat.mul_le_mul_left (2 * P * H) hs
    simp only [mul_add] at hs'
    have := hm v
    apply Nat.le_of_mul_le_mul_left _ (show 0 < 2 * P * H by positivity)
    omega
  · have ht := (he.site v).trans (hn v)
    have hcost := s'.energy_le P H v
    have ha := Nat.le_mul_of_pos_left (sumA (s'.scene.cell v).stations) hp
    have hb := Nat.le_mul_of_pos_left ((s'.ledger P H).mobile v) (show 0 < 1 + 2 * g by omega)
    have huniq : ((s'.ports v).map Prod.fst).Nodup := by rw [h.ports_eq]; exact unique v
    have hw : portWeight s'.scene.level (s'.scene.cell v).ports ≤
        (1 + 2 * g) * ∑ e ∈ s.edges v, (s'.ledger P H).seam e := by
      rw [s'.portWeight_eq_sum v huniq, h.edges_eq]
      refine le_trans ?_ (Nat.le_mul_of_pos_left _ (by omega))
      exact sum_le_sum fun e _ => Nat.le_mul_of_pos_left _ hp
    unfold Ledger.cost at ht
    unfold Cell.bigA
    omega

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
open Finset Function
open scoped Classical

variable {F T V E X : Type} {r t P g H U : ℕ}

def thinStation (u : Station F r t (Tag V T) X) : Prop :=
  u.label.role = .residue ∧ ∀ k ∈ u.label.reads, k.isLeft

def thinCount (us : List (Station F r t (Tag V T) X)) :=
  (us.map fun u => if thinStation u then 1 else 0).sum

def heavyCount (us : List (Station F r t (Tag V T) X)) :=
  (us.map fun u => if thinStation u then 0 else 1).sum

private theorem parts (us : List (Station F r t (Tag V T) X)) :
    thinCount us + heavyCount us = us.length := by
  induction us with
  | nil => rfl
  | cons a as ih =>
    unfold thinCount heavyCount at ih ⊢
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    split_ifs <;> omega

namespace Stage
variable [Field F] {s s' : Stage F r t T V E X}

theorem Step.counts (h : Step P g H U s s') (z : V) :
    thinCount (s'.scene.cell z).stations ≤ thinCount (s.scene.cell z).stations ∧
      heavyCount (s'.scene.cell z).stations + (∑ e ∈ s.edges z, s.hits e) ≤
        heavyCount (s.scene.cell z).stations + ∑ e ∈ s.edges z, s'.hits e := by
  have hsize := h.stations_le z
  have hp := parts (s.scene.cell z).stations
  have hp' := parts (s'.scene.cell z).stations
  suffices ht : thinCount (s'.scene.cell z).stations = thinCount (s.scene.cell z).stations ∨
      (thinCount (s'.scene.cell z).stations + 1 = thinCount (s.scene.cell z).stations ∧
        (s'.scene.cell z).stations.length < (s.scene.cell z).stations.length ∧ s'.hits = s.hits) by
    rcases ht with ht | ⟨ht, hl, he⟩
    · omega
    · rw [he]; omega
  cases h with
  | perm v ls hs =>
    left
    by_cases he : z = v
    · subst z
      simp only [put, Scene.put, update_self, thinCount]
      exact (hs.symm.map _).sum_eq
    · simp [put, Scene.put, he]
  | expire v c u hv ha =>
    left
    by_cases he : z = v <;> simp [freeze, put, Scene.put, he, hv, Cell.insert, thinCount, thinStation, ha]
  | merge v c a b n hv ha _ j q =>
    by_cases he : z = v
    · subst z
      have hb : ¬thinStation b := by simp [thinStation, ha]
      have hm : ¬thinStation (mergeAt a b (a.label.join b.label) q) := by
        by_cases h : a.label.role = .collector <;> simp [thinStation, mergeAt, Surface.merge, Tag.join, ha, h]
      by_cases ha' : thinStation a
      · right
        simp [put, Scene.put, hv, Cell.insert, thinCount, hb, hm, ha', add_comm]
        rfl
      · left
        simp [put, Scene.put, hv, Cell.insert, thinCount, hb, hm, ha']
        rfl
    · left
      simp [put, Scene.put, he]
  | cross v w j L R u a S i n hv hw ne _ _ ha =>
    left
    by_cases h : z = w
    · simp [advance, Scene.crossed, h, hw, Passage.right, Cell.insert, Cell.pull, Station.pull,
        Passage.arrives, transfer, Tag.take, thinCount, thinStation, Function.comp_def]
    by_cases h' : z = v
    · simp [advance, Scene.crossed, h', ne, hv, ha, Passage.left, Cell.insert, Cell.pull, Station.pull,
        Passage.leaves, residue, Tag.leave, thinCount, thinStation, Function.comp_def]
    simp [advance, Scene.crossed, h, h', Cell.pull, Station.pull, thinCount, thinStation, Function.comp_def]

theorem Reach.counts (h : s.Reach P g H U s') (v : V) :
    thinCount (s'.scene.cell v).stations ≤ thinCount (s.scene.cell v).stations ∧
      heavyCount (s'.scene.cell v).stations + (∑ e ∈ s.edges v, s.hits e) ≤
        heavyCount (s.scene.cell v).stations + ∑ e ∈ s.edges v, s'.hits e := by
  induction h with
  | refl => exact ⟨le_rfl, le_rfl⟩
  | tail r q ih =>
    have hs := q.counts v
    rw [Reach.edges_eq r] at hs
    omega

theorem Reach.hidden_le (h : s.Reach P g H U s') {M : ℕ} (init : ∀ k ∈ s.hidden, k ≤ M)
    (bnd : ∀ y, s.Reach P g H U y → ∀ v a, a ∈ (y.scene.cell v).stations → a.b ≤ M) :
    ∀ k ∈ s'.hidden, k ≤ M := by
  induction h with
  | refl => exact init
  | tail r q ih =>
    cases q with
    | perm => exact ih
    | expire => exact ih
    | merge => exact ih
    | cross v w j L R u a S i n hv =>
      intro k hk
      rcases List.mem_cons.mp hk with he|he
      · rw [he]; exact bnd _ r v u (by simp [hv, Cell.insert])
      · exact ih k he

def Residues (s : Stage F r t T V E X) (A B : ℕ) : Prop :=
  ∀ v u, u ∈ (s.scene.cell v).stations → u.label.role = .residue →
    if thinStation u then u.a ≤ A ∧ u.b ≤ B else u.a = 0

theorem Step.residues (h : Step P g H U s s') {A B : ℕ} (initial : s.Residues A B) :
    s'.Residues A B := by
  cases h with
  | perm v ls hs =>
    intro z (b : s.St) hb hr
    apply initial z b _ hr
    by_cases he : z = v
    · subst z
      simp only [put, Scene.put, update_self] at hb
      exact hs.mem_iff.mpr hb
    · simp [put, Scene.put, he] at hb
      exact hb
  | expire v c u hv =>
    intro z (b : s.St) hb hr
    apply initial z b _ hr
    by_cases he : z = v
    · subst z
      simp only [freeze, put, Scene.put, update_self, Cell.insert] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · cases hr
      · rw [hv]; exact List.mem_cons_of_mem _ hm
    · simp [freeze, put, Scene.put, he] at hb
      exact hb
  | merge v c a u n hv ha _ j q =>
    intro z (b : s.St) hb hr
    apply initial z b _ hr
    by_cases he : z = v
    · subst z
      simp only [put, Scene.put, update_self, Cell.insert] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · by_cases h : a.label.role = .collector <;>
          simp [mergeAt, Surface.merge, Tag.join, h, ha] at hr
      · rw [hv]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hm)
    · simp [put, Scene.put, he] at hb
      exact hb
  | cross v w j L R u a S i n hv hw ne =>
    intro z (b : Station F r t (Tag V T) (Stack X t s.hidden × Level t u.b)) hb hr
    by_cases hz : z = w
    · subst z
      simp only [advance, Scene.crossed, update_self, Passage.right, Cell.insert, Cell.pull] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · cases hr
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact initial w q (by rw [hw]; exact hq) hr
    by_cases hz' : z = v
    · subst z
      simp only [advance, Scene.crossed, update_of_ne ne, update_self, Passage.left, Cell.insert, Cell.pull] at hb
      rcases List.mem_cons.mp hb with rfl | hm
      · simp [thinStation, Passage.leaves, residue, Tag.leave]
      · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
        exact initial v q (by rw [hv]; exact List.mem_cons_of_mem _ hq) hr
    simp only [advance, Scene.crossed, update_of_ne hz, update_of_ne hz', Cell.pull] at hb
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
    exact initial z q hq hr

theorem Reach.residues (h : s.Reach P g H U s') {A B : ℕ} (initial : s.Residues A B) :
    s'.Residues A B := by
  induction h with
  | refl => exact initial
  | tail _ q ih => exact q.residues ih

omit [Field F] in
theorem Residues.classify {A B : ℕ} (h : s.Residues A B) (stop : s.Stopped) (v : V)
    (u : s.St) (hu : u ∈ (s.scene.cell v).stations) :
    (thinStation u → u.a ≤ A ∧ u.b ≤ B) ∧
    (¬thinStation u → u.label.role ≠ .collector → u.a = 0) := by
  refine ⟨fun ht => by simpa [ht] using h v u hu ht.1, fun ht hc => ?_⟩
  cases hr : u.label.role with
  | active i => exact (stop v u hu i hr).elim
  | collector => exact (hc hr).elim
  | residue => simpa [ht] using h v u hu hr

end Stage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype V] [Fintype E] {r t P : ℕ}

theorem trace_mul (t : ℕ) (x : X) (l : List ℕ) (a : F) (f : Stack X t l → F) :
    traceStack t x l (fun y => a * f y) = a * traceStack t x l f := by
  induction l with
  | nil => rfl
  | cons n l ih => simp only [traceStack, ← mul_sum, ih]

theorem trace_sum {I : Type} [Fintype I] (t : ℕ) (x : X) (l : List ℕ)
    (f : I → Stack X t l → F) :
    traceStack t x l (fun y => ∑ i, f i y) = ∑ i, traceStack t x l (f i) := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    simp only [traceStack, ← ih]
    congr 1
    funext y
    exact sum_comm

namespace Stage

def observe (s : Stage F r t T V E X) (P : ℕ) (v : V) (f : Test F r t) (x : X) :=
  traceStack t x s.hidden (s.scene.observe P v f)

theorem observe_forms (s : Stage F r t T V E X) (v : V) : s.observe P v forms = s.value P := by
  unfold observe value
  rw [funext (s.scene.observe_forms v)]

def Terms (P : ℕ) (good : Stage F r t T V E X → Prop) (n : ℕ) (f : X → F) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (c : I → F) (y : I → Stage F r t T V E X),
    Fintype.card I ≤ n ∧ (∀ i, good (y i)) ∧ ∀ x, f x = ∑ i, c i * (y i).value P x

namespace Terms
variable {good : Stage F r t T V E X → Prop} {n m : ℕ} {f : X → F}

theorem mono (h : Terms P good n f) (e : n ≤ m) : Terms P good m f := by
  obtain ⟨I, fi, c, y, hc, hy, hf⟩ := h
  exact ⟨I, fi, c, y, hc.trans e, hy, hf⟩

theorem one {s : Stage F r t T V E X} (h : good s) : Terms P good 1 (s.value P) :=
  ⟨Unit, inferInstance, fun _ => 1, fun _ => s, by simp, fun _ => h, by simp⟩

theorem scale (h : Terms P good n f) (a : F) : Terms P good n (fun x => a * f x) := by
  obtain ⟨I, fi, c, y, hc, hy, hf⟩ := h
  exact ⟨I, fi, fun i => a * c i, y, hc, hy, fun x => by simp only [hf, mul_sum, mul_assoc]⟩

theorem combine {I : Type} [Fintype I] (c : I → F) (u : I → X → F)
    (hu : ∀ i, Terms P good n (u i)) : Terms P good (Fintype.card I * n) (fun x => ∑ i, c i * u i x) := by
  unfold Terms at hu ⊢
  choose A hA k y hk hy he using hu
  let _ := hA
  refine ⟨Σ i, A i, inferInstance, fun i => c i.1 * k i.1 i.2, fun i => y i.1 i.2,
    ?_, fun i => hy i.1 i.2, fun x => ?_⟩
  · rw [Fintype.card_sigma]
    simpa using sum_le_sum (s := univ) (fun i _ => hk i)
  · simp only [he, mul_sum, Fintype.sum_sigma, mul_assoc]

end Terms
end Stage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Function
open scoped Classical
variable {F T V E X : Type} {r t P g H U : ℕ}

@[simp] theorem Cell.positions_insert (c : Cell F r t T E X) (u : Station F r t T X) :
    (c.insert u).positions = u.pos :: c.positions := rfl

@[simp] theorem Cell.positions_pull {Y K : Type} (c : Cell F r t T E X) (f : Y → X) (q : T → K) :
    (c.pull f q).positions = c.positions := by simp [Cell.positions, Cell.pull, Station.pull, Function.comp_def]

namespace Stage

variable {s : Stage F r t T V E X}

private theorem valid_of_one (hd : ∀ v, (s.scene.cell v).positions.Nodup)
    (hc : ∀ v, ∃ u ∈ (s.scene.cell v).stations, u.label.role = .collector)
    (v : V) (u : s.St) (hu : u.label.role.clock ≤ U)
    (h : ∀ w b, b ∈ (s.scene.cell w).stations → b.label.role.clock ≠ 0 → w = v ∧ b = u) :
    s.Valid U := by
  refine ⟨hd, hc, ?_, ?_⟩
  · intro w b hb
    by_cases hz : b.label.role.clock = 0
    · simp [hz]
    rw [(h w b hb hz).2]
    exact hu
  · intro w b hb hb' w' a ha ha'
    obtain ⟨rfl, rfl⟩ := h w b hb hb'
    exact h w' a ha ha'

theorem Valid.choose (h : s.Valid U) (hs : ¬ s.Stopped) :
    ∃ (v : V) (a b : List s.St) (u : s.St) (n : ℕ),
      (s.scene.cell v).stations = a ++ u :: b ∧ u.label.role = .active n ∧
        n ≤ U ∧ s.Ready v (a ++ b) := by
  have pick : ∃ v u, u ∈ (s.scene.cell v).stations ∧ (∃ n, u.label.role = .active n) ∧
      (∀ w t, t ∈ (s.scene.cell w).stations → t.label.role.clock ≠ 0 → w = v ∧ t = u) := by
    by_cases pos : ∃ v u, u ∈ (s.scene.cell v).stations ∧ u.label.role.clock ≠ 0
    · obtain ⟨v, u, hu, hc⟩ := pos
      refine ⟨v, u, hu, ?_, h.focus v u hu hc⟩
      cases e : u.label.role <;> simp_all [Role.clock]
    · push Not at pos
      unfold Stopped at hs
      push Not at hs
      obtain ⟨v, u, hu, n, hn⟩ := hs
      exact ⟨v, u, hu, ⟨n, hn⟩, fun w t ht hc => (hc (pos w t ht)).elim⟩
  obtain ⟨v, u, hu, ⟨n, hn⟩, hp⟩ := pick
  obtain ⟨a, b, hb⟩ := List.append_of_mem hu
  have hnd : u ∉ a ++ b := by
    have h' := (List.nodup_append.mp (h.distinct v)).1.of_map Station.pos
    rw [hb] at h'
    exact (List.nodup_cons.mp (List.perm_middle.nodup_iff.mp h')).1
  refine ⟨v, a, b, u, n, hb, hn, by simpa [hn, Role.clock] using h.bound v u hu, ?_, ?_⟩
  · intro t ht
    by_contra h'
    have he : t ∈ (s.scene.cell v).stations := by rw [hb]; exact List.perm_middle.mem_iff.mpr (.tail _ ht)
    exact hnd ((hp v t he h').2 ▸ ht)
  · intro w hw t ht
    by_contra h'
    exact hw (hp w t ht h').1

theorem Valid.perm (h : s.Valid U) (v : V) (ls : List s.St) (hl : (s.scene.cell v).stations.Perm ls) :
    (s.put v ⟨(s.scene.cell v).ports, ls⟩).Valid U := by
  let s' := s.put v ⟨(s.scene.cell v).ports, ls⟩
  have mem (w : V) (u : s.St) : u ∈ (s'.scene.cell w).stations ↔ u ∈ (s.scene.cell w).stations := by
    change u ∈ (update s.scene.cell v ⟨(s.scene.cell v).ports, ls⟩ w).stations ↔ _
    by_cases hv : w = v
    · subst w; simpa using hl.mem_iff.symm
    · simp [hv]
  change s'.Valid U
  refine ⟨?_, ?_, fun w u hu => h.bound w u ((mem w u).mp hu), ?_⟩
  · intro w
    by_cases hv : w = v
    · subst w
      simpa [s', put, Scene.put, Cell.positions] using
        ((hl.map Station.pos).append_right ((s.scene.cell v).ports.map Prod.snd)).nodup_iff.mp
          (h.distinct v)
    · simpa [s', put, Scene.put, hv] using h.distinct w
  · intro w
    obtain ⟨u, hu, he⟩ := h.collector w
    exact ⟨u, (mem w u).mpr hu, he⟩
  · exact fun w u hu hc w' b hb hb' => h.focus w u ((mem w u).mp hu) hc w' b ((mem w' b).mp hb) hb'

private theorem Valid.place (hs : s.Valid U) (v : V) (c : s.Ct) (u : s.St) (n : ℕ)
    (hr : s.Ready v c.stations) (hc : ∃ a ∈ (c.insert u).stations, a.label.role = .collector)
    (hd : (c.insert u).positions.Nodup) (hu : u.label.role.clock ≤ U) :
    ({s.put v (c.insert u) with expired := n}).Valid U := by
  refine valid_of_one ?_ ?_ v u hu ?_
  · intro w
    change (update s.scene.cell v (c.insert u) w).positions.Nodup
    by_cases e : w = v
    · subst w; simpa using hd
    · rw [update_of_ne e]; exact hs.distinct w
  · intro w
    change ∃ a ∈ (update s.scene.cell v (c.insert u) w).stations, a.label.role = .collector
    by_cases e : w = v
    · subst w; rw [update_self]; exact hc
    · rw [update_of_ne e]; exact hs.collector w
  · intro w b hb hn
    change b ∈ (update s.scene.cell v (c.insert u) w).stations at hb
    by_cases e : w = v
    · subst w
      rw [update_self] at hb
      rcases List.mem_cons.mp hb with h|h
      · exact ⟨rfl, h⟩
      · exact (hn (hr.1 _ h)).elim
    · rw [update_of_ne e] at hb
      exact (hn (hr.2 w e _ hb)).elim

theorem Valid.freeze (hs : s.Valid U) (v : V) (c : s.Ct) (u : s.St)
    (hv : s.scene.cell v = c.insert u) (hr : s.Ready v c.stations) :
    (s.freeze v c u).Valid U := by
  unfold Stage.freeze
  apply hs.place v c _ _ hr
  · exact ⟨_, List.mem_cons_self, rfl⟩
  · simpa only [hv, Cell.positions_insert] using hs.distinct v
  · exact Nat.zero_le U

variable [Field F]

theorem Valid.merge (hs : s.Valid U) (v : V) (c : s.Ct) (a b : s.St) (n : ℕ)
    (hv : s.scene.cell v = (c.insert b).insert a) (ha : b.label.role = .active n)
    (hr : s.Ready v (a :: c.stations)) (q : ℤ × ℤ) :
    (s.put v (c.insert (mergeAt a b (a.label.join b.label) q))).Valid U := by
  let y := mergeAt a b (a.label.join b.label) q
  have ready : s.Ready v c.stations := ⟨fun t ht => hr.1 t (.tail _ ht), hr.2⟩
  apply hs.place v c y s.expired ready
  · by_cases h : a.label.role = .collector
    · exact ⟨y, List.mem_cons_self, by simp [y, mergeAt, Surface.merge, Tag.join, h]⟩
    obtain ⟨u, hu, hc⟩ := hs.collector v
    rw [hv] at hu
    rcases List.mem_cons.mp hu with rfl|hu
    · exact (h hc).elim
    rcases List.mem_cons.mp hu with rfl|hu
    · simp [ha] at hc
    · exact ⟨u, .tail _ hu, hc⟩
  · have h := hs.distinct v
    rw [hv, Cell.positions_insert, Cell.positions_insert] at h
    exact ((List.Sublist.refl _).cons b.pos |>.cons_cons a.pos).nodup h
  · have h := hs.bound v b (by rw [hv]; exact List.mem_cons_of_mem _ List.mem_cons_self)
    change (a.label.join b.label).role.clock ≤ U
    unfold Tag.join
    split_ifs with he
    · simp [he, Role.clock]
    · exact h

theorem Valid.advance (hs : s.Valid U) (v w : V) (j : E) (L R : s.Sock)
    (u : s.St) (a : Passage P u) (S : Lower F r) (i : a.Branch) (n : ℕ)
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    (ne : v ≠ w) (ha : u.label.role = .active n) (hn : n < U) (ready : s.Ready v L.stations)
    (hl : i.2.1.val ∉ (L.plug j a.z).positions) (hr : a.root i.2.2.2 ∉ (R.plug j a.y).positions) :
    (s.advance a v w j L R S i).Valid U := by
  let s' := s.advance a v w j L R S i
  let l : s'.St := a.leaves (Tag.leave s.hidden.length) i
  let z : s'.St := a.arrives (u.label.take s.hidden.length) S i
  let f : Stack X t s'.hidden → Stack X t s.hidden := Prod.fst
  let c (i : V) := if i = v then L.plug j a.z else s.scene.cell i
  have old (k) : (c k).positions.Nodup ∧
      (∃ u ∈ (c k).stations, u.label.role = .collector) ∧ ∀ u ∈ (c k).stations, u.label.role.clock = 0 := by
    by_cases e : k = v
    · subst k
      unfold c; rw [ite_eq_left rfl]
      have h := hs.distinct v
      obtain ⟨p, hp, ht⟩ := hs.collector v
      rw [hv, Cell.positions_insert] at h
      rw [hv] at hp
      rcases List.mem_cons.mp hp with rfl|hp
      · simp [ha] at ht
      · exact ⟨(List.nodup_cons.mp h).2, ⟨p, hp, ht⟩, ready.1⟩
    · unfold c; rw [ite_eq_right e]
      exact ⟨hs.distinct k, hs.collector k, ready.2 k e⟩
  let add (k : V) : List s'.St := if k = v then [l] else if k = w then [z] else []
  have eqn (k : V) : s'.scene.cell k =
      ⟨(c k).ports, add k ++ (c k).stations.map (Station.pull · f id)⟩ := by
    by_cases e : k = v
    · subst k
      simp only [s', Stage.advance, Scene.crossed, update_of_ne ne, update_self, c, add, ↓reduceIte]
      rfl
    by_cases e' : k = w
    · subst k
      simp only [s', Stage.advance, Scene.crossed, update_self, c, add, ite_eq_right e, ↓reduceIte, hw]
      rfl
    simp only [s', Stage.advance, Scene.crossed, update_of_ne e', update_of_ne e, c, add,
      ite_eq_right e, ite_eq_right e']
    rfl
  change s'.Valid U
  refine valid_of_one ?_ ?_ w z ?_ ?_
  · intro k
    rw [eqn]
    have h := (old k).1
    simp only [Cell.positions, List.map_append, List.map_map, Function.comp_def, Station.pull,
      List.append_assoc]
    change ((add k).map Station.pos ++ (c k).positions).Nodup
    by_cases e : k = v
    · subst k
      rw [show add v = [l] by simp [add]]
      change (i.2.1.val :: (c v).positions).Nodup
      exact h.cons (by simpa [c] using hl)
    by_cases e' : k = w
    · subst k
      rw [show add w = [z] by simp [add, e]]
      change (a.root i.2.2.2 :: (c w).positions).Nodup
      exact h.cons (by simpa [c, e, hw] using hr)
    simpa [add, e, e'] using h
  · intro k
    obtain ⟨u, hu, hr⟩ := (old k).2.1
    rw [eqn]
    exact ⟨u.pull f id, List.mem_append_right _ (List.mem_map_of_mem hu), hr⟩
  · change u.label.role.clock + 1 ≤ U
    simpa [ha, Role.clock] using hn
  · intro k b hb hb'
    rw [eqn] at hb
    rcases List.mem_append.mp hb with hm|hm
    · unfold add at hm
      split_ifs at hm with hv' hw'
      · rw [List.mem_singleton.mp hm] at hb'
        exact (hb' rfl).elim
      · exact ⟨hw', List.mem_singleton.mp hm⟩
      · contradiction
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hm
      exact (hb' ((old k).2.2 u hu)).elim

end Stage
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N : ℕ}

def window (P g H N : ℕ) := P * N + N + g * (P * N + N + 2 * P * H) + 1

theorem pairs_card {a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) {j : ℤ}
    (hj : j ≤ (g * (P * N + N + 2 * P * H) : ℕ)) :
    (pairs P a b j).card ≤ window P g H N := by
  unfold pairs
  dsimp only
  split_ifs with he
  · simp
  apply card_image_le.trans
  apply (card_filter_le _ _).trans
  rw [card_range]
  have e := Nat.mul_le_mul_left P ha
  unfold window
  omega

theorem orders_card {D : F → ℕ} {seams S : Finset F} {collector : F} {L : ℕ}
    (hD : ∀ i, D i ≤ P * N + N) (hL : L ≤ P * N + N + 2 * P * H) (hS : S.card ≤ M) :
    Fintype.card (Σ i : S, Fin (orders seams collector D g L i.val)) ≤ M * window P g H N := by
  rw [Fintype.card_sigma]
  calc
    _ ≤ ∑ _ : S, window P g H N := by
      refine sum_le_sum fun i _ => ?_
      rw [Fintype.card_fin]
      have := hD i.val
      have := Nat.mul_le_mul_left g hL
      unfold orders window
      split_ifs <;> omega
    _ ≤ _ := by simpa using Nat.mul_le_mul_right (window P g H N) hS

namespace Cell

variable (c : Cell F r t T E X)

def sites := c.positions.toFinset
def inserts := (c.stations.map Station.pos).toFinset
def seams := (c.ports.map Prod.snd).toFinset

@[simp] theorem sites_eq : c.sites = c.inserts ∪ c.seams := by simp [sites, inserts, seams, positions]
theorem inserts_sub : c.inserts ⊆ c.sites := by rw [sites_eq]; exact subset_union_left
theorem seams_sub : c.seams ⊆ c.sites := by rw [sites_eq]; exact subset_union_right
theorem mem_inserts {u} (h : u ∈ c.stations) : u.pos ∈ c.inserts :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)
theorem mem_seams {i} (h : i ∈ c.ports) : i.2 ∈ c.seams :=
  List.mem_toFinset.mpr (List.mem_map_of_mem h)
theorem disjoint (h : c.positions.Nodup) : Disjoint c.inserts c.seams := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact (List.nodup_append.mp h).2.2 x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hy) rfl

theorem order_bounds (d : E → ℕ) (h : c.bigA d + sumB c.stations ≤ N) :
    c.orderA d ≤ N ∧ c.orderB ≤ N := by
  unfold orderA orderB bigA at *
  omega

theorem sizes (h : c.positions.length ≤ M) : c.sites.card ≤ M :=
  (List.toFinset_card_le _).trans h

end Cell

variable [Field F]
theorem powered_iff (p l : ℕ) [ExpChar F p] (A : Finset F) (x : F) :
    x ^ (p ^ l) ∈ powered (p ^ l) A ↔ x ∈ A := by
  simp only [powered, mem_image, (power_injective p l).eq_iff, exists_eq_right]

def fresh [Fintype F] (s : Finset F) := univ \ s

omit [Field F] in
theorem fresh_size [Fintype F] {s : Finset F} (hs : s.card ≤ M) (h : M * (2 * N + 1) < Fintype.card F) :
    M * (2 * N) < (fresh s).card := by
  rw [fresh, card_sdiff_of_subset (subset_univ s), card_univ]
  rw [mul_add, mul_one] at h
  omega

def breadth (P g H M N K : ℕ) := (M + 1) * window P g H N ^ 2 * (N + 1) * K ^ 2

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T V E X : Type} {r t g : ℕ}

namespace Socket

theorem exists_of_mem {c : Cell F r t T E X} {j : E} {z : F} (h : (j, z) ∈ c.ports) :
    ∃ L : Socket F r t T E X, L.plug j z = c := by
  obtain ⟨a, b, e⟩ := List.append_of_mem h
  exact ⟨⟨a, b, c.stations⟩, by simp [plug, ← e]⟩

variable (L : Socket F r t T E X) (j : E) (z : F)

theorem mem : (j, z) ∈ (L.plug j z).ports := by simp [plug]

theorem unused (h : ((L.plug j z).ports.map Prod.fst).Nodup) : Unused j L.base.ports := by
  have e := (List.perm_middle.map Prod.fst).nodup_iff.mp h
  intro k hk h'
  exact (List.nodup_cons.mp e).1 (List.mem_map.mpr ⟨k, hk, h'⟩)

theorem bigA (d : E → ℕ) : (L.plug j z).bigA d = d j + L.base.bigA d := by
  simp only [plug, base, Cell.bigA, portWeight, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons]
  omega

theorem sites : (L.plug j z).sites = insert z L.base.sites := by
  ext k
  simp [plug, base, Cell.sites, Cell.positions]

theorem avoids (hd : (L.plug j z).positions.Nodup) : z ∉ L.base.sites := by
  have h : (L.plug j z).positions.Perm (z :: L.base.positions) := by
    simp only [Cell.positions, plug, base, List.map_append, List.map_cons, ← List.append_assoc]
    exact List.perm_middle
  exact fun h' => (List.nodup_cons.mp (h.nodup_iff.mp hd)).1 (List.mem_toFinset.mp h')

end Socket

theorem Stage.Layout.partner {s : Stage F r t T V E X} {src dst : E → V}
    (hl : s.Layout src dst g) {v : V} {i : E} {z : F} (h : (i, z) ∈ s.ports v) :
    ∃ (w : V) (y : F) (R : s.Sock), v ≠ w ∧ s.scene.cell w = R.plug i y ∧
      (∀ k, k ≠ v → k ≠ w → Unused i (s.ports k)) := by
  have h₁ := (hl.incident v i).mp (List.mem_map.mpr ⟨_, h, rfl⟩)
  let w := if src i = v then dst i else src i
  have e (k : V) : i ∈ (s.ports k).map Prod.fst ↔ k = v ∨ k = w := by
    rw [hl.incident]
    unfold w
    grind
  have ne : v ≠ w := by have := hl.loopless i; unfold w; grind
  obtain ⟨⟨_, y⟩, hy, rfl⟩ := List.mem_map.mp ((e w).mpr (.inr rfl))
  obtain ⟨R, hr⟩ := Socket.exists_of_mem hy
  refine ⟨w, y, R, ne, hr.symm, fun k hv hw a ha he => ?_⟩
  exact ((e k).mp (List.mem_map.mpr ⟨a, ha, he⟩)).elim hv hw

variable [Field F]

theorem Cell.fixed_erase (c : Cell F r t T E X) (p l : ℕ) [ExpChar F p] (z : F)
    (hz : z ∉ c.sites) (S B : Finset F) (hS : c.sites ⊆ S) (hB : c.inserts ⊆ B) :
    c.Fixed (p ^ l) ((powered (p ^ l) S).erase (z ^ (p ^ l))) B := by
  have h (y : F) (hy : y ∈ c.sites) : y ^ (p ^ l) ∈ (powered (p ^ l) S).erase (z ^ (p ^ l)) :=
    mem_erase.mpr ⟨(power_injective p l).ne (fun e => hz (e ▸ hy)), mem_image_of_mem _ (hS hy)⟩
  exact ⟨fun _ hx => h _ (c.seams_sub (c.mem_seams hx)), fun _ hx =>
    ⟨h _ (c.inserts_sub (c.mem_inserts hx)), hB (c.mem_inserts hx)⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset Function Motion
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype V] [Fintype E] {r t P g H U M N : ℕ}
variable {s q : Stage F r t T V E X}

def Gain (s : Stage F r t T V E X) (P g H U : ℕ) (q : Stage F r t T V E X) : Prop :=
  s.Reach P g H U q ∧ q.Valid U ∧ q.potential U < s.potential U

theorem Terms.transfer {f : X → F} {k : ℕ} (h : Terms P (q.Gain P g H U) k f)
    (he : Step P g H U s q) (hle : q.potential U = s.potential U) :
    Terms P (s.Gain P g H U) k f := by
  obtain ⟨I, fi, w, y, hc, hy, hf⟩ := h
  exact ⟨I, fi, w, y, hc, fun i => ⟨(hy i).1.head he, (hy i).2.1, (hy i).2.2.trans_eq hle⟩, hf⟩

theorem freeze_value (v : V) (c : s.Ct) (u : s.St)
    (he : s.scene.cell v = c.insert u) : s.value P = (s.freeze v c u).value P := by
  have e (x : Stack X t s.hidden) : s.scene.value P x = (s.freeze v c u).scene.value P x := by
    unfold Scene.value eval
    apply sum_congr rfl
    intro y _
    refine prod_congr rfl fun k _ => ?_
    by_cases h : k = v
    · subst k
      simp only [freeze, put, Scene.put, update_self, he]
      rfl
    · simp only [freeze, put, Scene.put, update_of_ne h]
  unfold value
  rw [funext e]
  rfl

theorem freeze_terms (hv : s.Valid U) (v : V) (c : s.Ct) (u : s.St)
    (he : s.scene.cell v = c.insert u) (ha : u.label.role = .active U)
    (hr : s.Ready v c.stations) : Terms P (s.Gain P g H U) 1 (s.value P) := by
  rw [freeze_value v c u he]
  exact Terms.one ⟨.single (.expire _ _ _ _ he ha hr), hv.freeze v c u he hr,
    s.potential_expire v c u he ha⟩

def reord (s : Stage F r t T V E X) (v : V) (a b c : List s.St) :=
  s.put v ⟨(s.scene.cell v).ports, b ++ a ++ c⟩

theorem rotate_terms (v : V) (f : Test F r t) (hf : Signed f) (a b c : List s.St)
    (hs : (s.scene.cell v).stations = a ++ b ++ c) {k : ℕ}
    (ht : Terms P ((s.reord v a b c).Gain P g H U) k ((s.reord v a b c).observe P v f)) :
    Terms P (s.Gain P g H U) k (s.observe P v f) := by
  have e : s.observe P v f = fun x => (-1 : F) ^ (sumA a * sumA b + sumB a * sumB b) *
      (s.reord v a b c).observe P v f x := by
    funext x
    unfold observe
    rw [funext (s.scene.rotate v f hf a b c hs), trace_mul]
    rfl
  rw [e]
  have perm : (s.scene.cell v).stations.Perm (b ++ a ++ c) := by
    rw [hs]
    exact List.perm_append_comm.append_right c
  exact (ht.transfer (.perm _ _ _ perm) (s.potential_perm v _ perm)).scale _

theorem merge_terms (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (hvalid : s.Valid U)
    (v : V) (c : s.Ct) (a b : s.St) (n : ℕ) (hv : s.scene.cell v = (c.insert b).insert a)
    (ha : b.label.role = .active n) (hr : s.Ready v (a :: c.stations))
    (A B : Finset F) (ha' : a.pos ^ P ∈ A) (hb' : a.pos ∈ B) (hm : b.pos ^ P ∉ A) (hm' : b.pos ∉ B)
    (hc : c.Fixed P (A.erase (a.pos ^ P)) (B.erase a.pos)) (j : ℤ)
    (hj : j ≤ if a.label.role = .collector then (g * (energyOf P b + 2 * P * H) : ℕ) else 0) :
    Terms P (s.Gain P g H U) (merges P a b ((s.scene.cell v).orderA s.scene.level)
      (s.scene.cell v).orderB j).card (s.observe P v (coefficient P A B a.pos j)) := by
  subst P
  let I := merges (p ^ l) a b ((s.scene.cell v).orderA s.scene.level) (s.scene.cell v).orderB j
  let z (q : I) := mergeAt a b (a.label.join b.label) q.val
  refine ⟨I, inferInstance, fun _ => 1, fun q => s.put v (c.insert (z q)), by simp [I], ?_, ?_⟩
  · intro q
    exact ⟨.single (.merge _ _ _ _ _ n hv ha hr j _ q.property hj),
      hvalid.merge v c a b n hv ha hr q.val, s.potential_merge _ _ _ _ _ hv ha rfl⟩
  · intro x
    unfold observe
    have h := s.scene.merge p l v c a b hv (a.label.join b.label) A B ha' hb' hm hm' hc j
    rw [funext h, trace_sum]
    simp only [one_mul]
    rfl

theorem cross_terms (p l : ℕ) [ExpChar F p] (hP : P = p ^ l) (hvalid : s.Valid U)
    (v w : V) (j : E) (L R : s.Sock) (u : s.St) (a : Passage P u) (n : ℕ)
    (hv : s.scene.cell v = (L.plug j a.z).insert u) (hw : s.scene.cell w = R.plug j a.y)
    (ne : v ≠ w) (he : s.scene.level j = a.e) (hH : a.H = H) (ha : u.label.role = .active n)
    (hn : n < U) (hr : s.Ready v L.stations)
    (fits : a.Fits L.base R.base s.scene.level) (hl : Unused j L.base.ports) (hr' : Unused j R.base.ports)
    (other : ∀ z, z ≠ v → z ≠ w → Unused j (s.scene.cell z).ports)
    (freshL : ∀ i : a.U, i.val ∉ (L.plug j a.z).positions)
    (freshR : ∀ i : a.V, a.root i ∉ (R.plug j a.y).positions) :
    Terms P (s.Gain P g H U) (Fintype.card a.Branch) (s.observe P v a.coeff) := by
  let S := lowering F r
  let f := a.signed s.scene.level L R p l hP
  have hf := s.scene.cross a v w j L R (Tag.leave s.hidden.length)
    (u.label.take s.hidden.length) p l hP fits ne he hv hw hl hr' other
  refine ⟨a.Branch, inferInstance, f, s.advance a v w j L R S, le_rfl, fun i => ?_, fun x => ?_⟩
  · exact ⟨.single (.cross _ _ _ _ _ _ _ _ _ _ n hv hw ne he hH ha hn hr rfl),
      hvalid.advance v w j L R u a S i n hv hw ne ha hn hr (freshL _) (freshR _),
      s.potential_advance _ _ _ _ _ _ _ _ _ hv hw ne ha hn⟩
  · unfold observe
    rw [funext hf, trace_sum]
    exact sum_congr rfl fun i _ => trace_mul _ _ _ _ _

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
def Poly (f : ℕ → ℕ) := ∃ k : ℕ, ∀ d, f d ≤ (d + 2) ^ k

theorem Poly.const (a : ℕ) : Poly (fun _ => a) :=
  ⟨a, fun _ => Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left (by omega) a)⟩

theorem Poly.var : Poly (fun d => d) := ⟨1, by simp⟩

theorem Poly.add {f g : ℕ → ℕ} (a : Poly f) (b : Poly g) : Poly (fun d => f d + g d) := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  refine ⟨max i j + 1, fun d => ?_⟩
  have hf := (hi d).trans (Nat.pow_le_pow_right (by omega) (le_max_left i j))
  have hg := (hj d).trans (Nat.pow_le_pow_right (by omega) (le_max_right i j))
  rw [pow_succ]
  exact (Nat.add_le_add hf hg).trans (by rw [← Nat.mul_two]; gcongr; omega)

theorem Poly.mul {f g : ℕ → ℕ} (a : Poly f) (b : Poly g) : Poly (fun d => f d * g d) := by
  obtain ⟨i, hi⟩ := a
  obtain ⟨j, hj⟩ := b
  exact ⟨i + j, fun d => by rw [pow_add]; exact Nat.mul_le_mul (hi d) (hj d)⟩

theorem Poly.pow {f : ℕ → ℕ} (a : Poly f) (n : ℕ) : Poly (fun d => f d ^ n) := by
  obtain ⟨i, hi⟩ := a
  exact ⟨i * n, fun d => by rw [pow_mul]; exact Nat.pow_le_pow_left (hi d) _⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N : ℕ}

def width (P g H N K : ℕ) := window P g H N * (N + 1) * K ^ 2

structure Move (s : Stage F r t T V E X) where
  atCell : V
  rest : s.Ct
  mover : s.St
  clock : ℕ
  cell : s.scene.cell atCell = rest.insert mover
  role : mover.label.role = .active clock
  ready : s.Ready atCell rest.stations

namespace Move

variable {s : Stage F r t T V E X} (u : Move s)

theorem distinct (hv : s.Valid U) : u.rest.positions.Nodup ∧ u.mover.pos ∉ u.rest.sites := by
  have h := hv.distinct u.atCell
  rw [u.cell, Cell.positions_insert, List.nodup_cons] at h
  exact ⟨h.2, fun e => h.1 (List.mem_toFinset.mp e)⟩

theorem collector (hv : s.Valid U) : ∃ a ∈ u.rest.stations, a.label.role = .collector := by
  obtain ⟨a, ha, h⟩ := hv.collector u.atCell
  rw [u.cell] at ha
  rcases List.mem_cons.mp ha with rfl|ha
  · simp [u.role] at h
  · exact ⟨a, ha, h⟩

theorem room (hr : s.Room M N) :
    u.rest.sites.card ≤ M ∧ u.mover.a + u.mover.b + u.rest.bigA s.scene.level + sumB u.rest.stations ≤ N := by
  obtain ⟨h, k⟩ := hr u.atCell
  rw [u.cell, Cell.positions_insert, List.length_cons] at h
  refine ⟨u.rest.sizes (by omega), ?_⟩
  rw [u.cell] at k
  simp only [Cell.bigA, Cell.insert, sumA, sumB, List.map_cons, List.sum_cons] at k ⊢
  omega

def threshold (P H : ℕ) := energyOf P u.mover + 2 * P * H

theorem threshold_le (hr : s.Room M N) : u.threshold P H ≤ P * N + N + 2 * P * H := by
  have h := (u.room hr).2
  have e := Nat.mul_le_mul_left P (by omega : u.mover.a ≤ N)
  unfold threshold energyOf
  omega

variable [Field F]

def order (P : ℕ) := poleOrder P ((s.scene.cell u.atCell).orderA s.scene.level)
  (s.scene.cell u.atCell).orderB u.rest.inserts

omit [Field F] in
theorem order_le (hr : s.Room M N) (z : F) : u.order P z ≤ P * N + N := by
  obtain ⟨h₁, h₂⟩ := (s.scene.cell u.atCell).order_bounds s.scene.level (hr u.atCell).2
  have h := Nat.mul_le_mul_left P h₁
  unfold order poleOrder
  split_ifs <;> omega

def test (P : ℕ) (z : F) (j : ℤ) : Test F r t := coefficient P (powered P u.rest.sites) u.rest.inserts z j

end Move
end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Function Motion Stage
open scoped Classical
variable {F T V E X : Type} {r t P g H U M N : ℕ} {s : Stage F r t T V E X}

theorem Stage.Room.perm (h : s.Room M N) (v : V) (ls : List s.St) (hl : (s.scene.cell v).stations.Perm ls) :
    (s.put v ⟨(s.scene.cell v).ports, ls⟩).Room M N := by
  intro w
  by_cases hv : w = v
  · subst w
    have hA := (hl.map Station.a).sum_eq
    have hB := (hl.map Station.b).sum_eq
    have hn := hl.length_eq
    simpa only [put, Scene.put, update_self, Cell.positions, List.length_append, List.length_map,
      Cell.bigA, sumA, sumB, hA, hB, hn] using h v
  · simpa only [put, Scene.put, update_of_ne hv] using h w

variable [Field F] [Fintype V] [Fintype E]

theorem Move.absorb (u : Move s) (p l : ℕ) [ExpChar F p]
    (hv : s.Valid U) (hr : s.Room M N) (a : s.St) (ha : a ∈ u.rest.stations) (j : ℤ)
    (hj : j ≤ if a.label.role = .collector then (g * u.threshold (p ^ l) H : ℕ) else 0) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (width (p ^ l) g H N (M * (2 * N) + 1))
      (s.observe (p ^ l) u.atCell (u.test (p ^ l) a.pos j)) := by
  let P := p ^ l
  obtain ⟨ls, rs, hc⟩ := List.append_of_mem ha
  let c : s.Ct := ⟨u.rest.ports, ls ++ rs⟩
  let n := s.reord u.atCell (u.mover :: ls) [a] rs
  have hk : (s.scene.cell u.atCell).stations = (u.mover :: ls) ++ [a] ++ rs := by
    simp [u.cell, Cell.insert, hc]
  have perm : (s.scene.cell u.atCell).stations.Perm ([a] ++ (u.mover :: ls) ++ rs) := by
    rw [hk]
    exact List.perm_append_comm.append_right rs
  have hv' : n.Valid U := hv.perm _ _ perm
  have hr' : n.Room M N := hr.perm _ _ perm
  have e : n.scene.cell u.atCell = (c.insert u.mover).insert a := by
    simp [n, reord, put, Scene.put, u.cell, c, Cell.insert]
  have ready : n.Ready u.atCell (a :: c.stations) := by
    constructor
    · intro b hb
      apply u.ready.1
      rw [hc]
      exact List.perm_middle.mem_iff.mpr hb
    · intro w hw b hb
      apply u.ready.2 w hw
      simp only [n, reord, put, Scene.put, update_of_ne hw] at hb
      exact hb
  have he : u.rest.positions.Perm (a.pos :: c.positions) := by
    simp only [Cell.positions, hc, c, List.map_append, List.map_cons, List.append_assoc,
      List.cons_append]
    exact List.perm_middle
  have h₁ : a.pos ∉ c.sites := fun h =>
    (List.nodup_cons.mp (he.nodup_iff.mp (u.distinct hv).1)).1 (List.mem_toFinset.mp h)
  have h₂ : c.sites ⊆ u.rest.sites := fun i hi =>
    List.mem_toFinset.mpr (he.mem_iff.mpr (.tail _ (List.mem_toFinset.mp hi)))
  have h₃ : c.inserts ⊆ u.rest.inserts.erase a.pos := by
    intro z hz
    refine mem_erase.mpr ⟨fun h => h₁ (h ▸ c.inserts_sub hz), ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    apply u.rest.mem_inserts
    rw [hc]
    exact List.perm_middle.mem_iff.mpr (.tail _ hi)
  let A := powered P u.rest.sites
  let B := u.rest.inserts
  have aB : a.pos ∈ B := u.rest.mem_inserts ha
  have old := merge_terms p l rfl hv' u.atCell c a u.mover u.clock e u.role ready A B
    (mem_image_of_mem _ (u.rest.inserts_sub aB)) aB
    ((powered_iff p l _ _).not.mpr (u.distinct hv).2)
    (fun h => (u.distinct hv).2 (u.rest.inserts_sub h))
    (c.fixed_erase p l a.pos h₁ _ _ h₂ h₃) j hj
  refine rotate_terms u.atCell _ (coefficient_signed _ _ _ _ _) _ _ _ hk (old.mono ?_)
  have bound : j ≤ (g * (P * N + N + 2 * P * H) : ℕ) := by
    have ht := Nat.mul_le_mul_left g (u.threshold_le (P := P) (H := H) hr)
    unfold P at *
    split_ifs at hj <;> omega
  obtain ⟨hA, hB⟩ := (n.scene.cell u.atCell).order_bounds n.scene.level (hr' u.atCell).2
  refine (card_filter_le _ _).trans ((pairs_card hA hB bound).trans ?_)
  unfold width
  exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_mul_of_pos_right _ (by positivity))

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion Stage
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype F] [Fintype E] [Fintype V]
  {r t P g H U M N : ℕ} {s : Stage F r t T V E X}

omit [Field F] [Fintype F] in
theorem hop_card (d e m : ℕ) (j : ℤ) (A B : Finset F) (K : ℕ)
    (ha : A.card ≤ K) (hb : B.card ≤ K) (hd : d ≤ N) (hm : m ≤ N) (hj : j ≤ 0) :
    Fintype.card (Hop P d e m j A B) ≤ width P g H N K := by
  have h : (crossings P d e m j).card ≤ window P g H N :=
    (card_filter_le _ _).trans (pairs_card hd (Nat.zero_le _) (hj.trans (Int.natCast_nonneg _)))
  simp only [Hop, Fintype.card_prod, Fintype.card_coe, Fintype.card_fin]
  calc
    _ ≤ window P g H N * (K * ((N + 1) * K)) :=
      Nat.mul_le_mul h (Nat.mul_le_mul ha (Nat.mul_le_mul (Nat.succ_le_succ hm) hb))
    _ = _ := by unfold width; ring

theorem Move.exit (u : Move s) (p l : ℕ) [ExpChar F p] {src dst : E → V}
    (hl : s.Layout src dst g) (hv : s.Valid U) (hr : s.Room M N) (hc : u.clock < U)
    (hs : M * (2 * N + 1) < Fintype.card F) (i : E) (z : F) (hi : (i, z) ∈ u.rest.ports)
    (j : ℤ) (hj : u.threshold (p ^ l) H ≤ -j) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (width (p ^ l) g H N (M * (2 * N) + 1))
      (s.observe (p ^ l) u.atCell (u.test (p ^ l) z j)) := by
  let P := p ^ l
  have hi' : (i, z) ∈ s.ports u.atCell := by unfold ports; rw [u.cell]; exact hi
  obtain ⟨w, y, R, ne, hw, other⟩ := hl.partner hi'
  obtain ⟨L, hL⟩ := Socket.exists_of_mem hi
  let A := u.rest.sites
  let B := u.rest.inserts
  let C := (s.scene.cell w).sites
  have vz : z ∈ u.rest.seams := u.rest.mem_seams hi
  have vy : y ∈ C := by unfold C; rw [hw, Socket.sites]; exact mem_insert_self _ _
  have hz : z ∉ B := disjoint_right.mp (u.rest.disjoint (u.distinct hv).1) vz
  have hA : A.card ≤ M := (u.room hr).1
  have hB : B.card ≤ M := (card_le_card u.rest.inserts_sub).trans hA
  have hC : C.card ≤ M := (s.scene.cell w).sizes (hr w).1
  obtain ⟨U', hu', hcu⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (fresh_size hA hs))
  obtain ⟨W', hw', hcw⟩ := exists_subset_card_eq (Nat.succ_le_of_lt (fresh_size hC hs))
  let V' := powered P W'
  have hcv : V'.card = M * (2 * N) + 1 := (card_image_of_injective _ (power_injective p l)).trans hcw
  have hAf : M * (2 * N) < U'.card := by omega
  have hCf : M * (2 * N) < V'.card := by omega
  have bound₁ : u.mover.a + u.mover.b + (s.scene.level i + L.base.bigA s.scene.level) +
      sumB L.stations ≤ N := by
    have h := (u.room hr).2
    rw [← hL, Socket.bigA] at h
    exact h
  have bound₂ : s.scene.level i + R.base.bigA s.scene.level ≤ N := by
    have h := (hr w).2
    rw [hw, Socket.bigA] at h
    omega
  choose f hf hf' using fun j : V' => mem_image.mp j.property
  let a : Passage P u.mover :=
    { z := z, y := y, A := powered P A, B := B, C := powered P C, U := U', V := V'
      root := f, hroot := hf'
      hz := mem_image_of_mem _ (u.rest.seams_sub vz)
      hy := mem_image_of_mem _ vy
      hb := hz
      hu := (powered_iff p l A _).not.mpr (u.distinct hv).2
      hu' := fun h => (u.distinct hv).2 (u.rest.inserts_sub h)
      hU := disjoint_left.mpr fun k hk e => (mem_sdiff.mp (hu' hk)).2 (u.rest.inserts_sub e)
      hV := disjoint_left.mpr (by
        intro k hk e
        obtain ⟨y, hy, rfl⟩ := mem_image.mp hk
        exact (mem_sdiff.mp (hw' hy)).2 ((powered_iff p l C y).mp e))
      e := s.scene.level i, a := L.base.bigA s.scene.level, b := sumB L.stations
      c := R.base.bigA s.scene.level
      sizeU := (Nat.mul_le_mul hB (by omega)).trans_lt hAf
      sizeV := (Nat.mul_le_mul (card_image_le.trans hC) (by omega)).trans_lt hCf
      H := H, j := j, low := hj }
  have fits : a.Fits L.base R.base s.scene.level := by
    refine ⟨?_, ⟨R.base.inserts, ?_⟩, rfl, rfl, rfl⟩
    · have e : A = insert z L.base.sites := by unfold A; rw [← hL, Socket.sites]
      have hz := L.avoids i z (hL.symm ▸ (u.distinct hv).1)
      exact L.base.fixed_erase p l z hz A B (by rw [e]; exact subset_insert _ _)
        (by unfold B; rw [← hL]; rfl)
    · have e : C = insert y R.base.sites := by unfold C; rw [hw, Socket.sites]
      have hy := R.avoids i y (hw ▸ hv.distinct w)
      exact R.base.fixed_erase p l y hy C R.base.inserts (by rw [e]; exact subset_insert _ _) Subset.rfl
  have vhere : s.scene.cell u.atCell = (L.plug i z).insert u.mover := by rw [hL, u.cell]
  have vl : Unused i L.base.ports := L.unused i z (by
    have h := hl.unique u.atCell; rw [ports, vhere] at h; exact h)
  have vr : Unused i R.base.ports := R.unused i y (by
    have h := hl.unique w; rw [ports, hw] at h; exact h)
  have ready : s.Ready u.atCell L.stations := by
    have h := u.ready; rw [← hL] at h; exact h
  have old := cross_terms (g := g) p l rfl hv u.atCell w i L R u.mover a u.clock
    vhere hw ne rfl rfl u.role hc ready fits vl vr other
    (fun k hk => (mem_sdiff.mp (hu' k.2)).2 (List.mem_toFinset.mpr (hL ▸ hk)))
    (fun k hk => (mem_sdiff.mp (hw' (hf k))).2 (List.mem_toFinset.mpr (hw.symm ▸ hk)))
  apply old.mono
  exact hop_card ((s.scene.level i + u.mover.a + L.base.bigA s.scene.level) / 2)
    (s.scene.level i) u.mover.a j U' V' _ hcu.le hcv.le (by omega) (by omega) (by omega)

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface

open Finset Motion Stage
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype F] [Fintype E] [Fintype V]
  {r t g H U M N : ℕ} {s : Stage F r t T V E X} {src dst : E → V}

def branches (P g H M N : ℕ) := breadth P g H M N (M * (2 * N) + 1)

theorem branches_pos (P g H M N : ℕ) : 0 < branches P g H M N := by
  unfold branches breadth window
  positivity

theorem Move.run (u : Move s) (p l : ℕ) [ExpChar F p] (hl : s.Layout src dst g)
    (hv : s.Valid U) (hr : s.Room M N) (hs : M * (2 * N + 1) < Fintype.card F) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (branches (p ^ l) g H M N) (s.value (p ^ l)) := by
  let P := p ^ l
  let K := M * (2 * N) + 1
  by_cases old : u.clock = U
  · exact (freeze_terms hv u.atCell u.rest u.mover u.cell (u.role.trans (by rw [old])) u.ready).mono
      (branches_pos _ _ _ _ _)
  have ht : u.clock < U := by
    have he := hv.bound u.atCell u.mover (by rw [u.cell]; exact List.mem_cons_self)
    rw [u.role] at he
    exact lt_of_le_of_ne he old
  obtain ⟨c, hc, hc'⟩ := u.collector hv
  let Z := u.rest.sites
  let B := u.rest.inserts
  let D := u.rest.seams
  have cz : c.pos ∈ Z := u.rest.inserts_sub (u.rest.mem_inserts hc)
  have cd : c.pos ∉ D := disjoint_left.mp (u.rest.disjoint (u.distinct hv).1) (u.rest.mem_inserts hc)
  have hd : D.card ≤ g := by
    have e := hl.degree u.atCell
    rw [ports, u.cell] at e
    exact (List.toFinset_card_le _).trans ((List.length_map _).le.trans e)
  let L := u.threshold P H
  obtain ⟨w, hw⟩ := s.scene.reconstruct p l u.atCell Z B D u.rest.inserts_sub u.rest.seams_sub
    c.pos cz cd g L hd u.mover.pos (u.distinct hv).2 (by
      rw [u.cell]; intro a ha
      rcases List.mem_cons.mp ha with rfl|ha
      · exact .inl rfl
      · exact .inr (u.rest.mem_inserts ha)) (by
      rw [u.cell]; exact fun _ h => u.rest.seams_sub (u.rest.mem_seams h))
  let I := Σ y : Z, Fin (orders D c.pos (u.order P) g L y.val)
  let order (i : I) : ℤ := (i.2.val : ℤ) - u.order P i.1.val
  let term (i : I) := s.observe P u.atCell (u.test P i.1.val (order i))
  have eqn : s.value P = fun x => ∑ i : I, w i * term i x := by
    funext x
    unfold value
    rw [funext hw, trace_sum]
    exact sum_congr rfl fun i _ => trace_mul _ _ _ _ _
  have inter (i : I) : Terms P (s.Gain P g H U) (width P g H N K) (term i) := by
    let z := i.1.val
    have hi : i.2.val < orders D c.pos (u.order P) g L z := i.2.isLt
    change Terms _ _ _ (s.observe P u.atCell (u.test P z (order i)))
    by_cases seam : z ∈ D
    · have he : (L : ℤ) ≤ -(order i) := by
        conv at hi => rhs; rw [orders, ite_eq_left seam]
        dsimp only [order, z] at *
        omega
      obtain ⟨⟨j, y⟩, hj, hy⟩ := List.mem_map.mp (List.mem_toFinset.mp seam)
      exact u.exit p l hl hv hr ht hs j z (hy ▸ hj) _ he
    conv at hi => rhs; rw [orders, ite_eq_right seam]
    by_cases dest : z = c.pos
    · rw [ite_eq_left dest] at hi
      have he : order i ≤ (g * L : ℕ) := by dsimp only [order, z] at *; omega
      rw [dest]
      exact u.absorb p l hv hr c hc _ (by rw [ite_eq_left hc']; exact he)
    rw [ite_eq_right dest] at hi
    have he : order i ≤ 0 := by dsimp only [order, z] at *; omega
    have hz : z ∈ B := by
      have hz : z ∈ u.rest.sites := i.1.property
      rw [Cell.sites_eq] at hz
      exact (mem_union.mp hz).resolve_right seam
    obtain ⟨a, ha, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rw [← heq]
    exact u.absorb p l hv hr a ha _ (by split_ifs <;> omega)
  have bound : Fintype.card I ≤ M * window P g H N :=
    orders_card (u.order_le hr) (u.threshold_le hr) (u.room hr).1
  rw [eqn]
  refine (Terms.combine w term inter).mono ?_
  calc
    _ ≤ (M + 1) * window P g H N * width P g H N K :=
      Nat.mul_le_mul_right _ (bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ M)))
    _ = _ := by unfold branches breadth width K P; ring

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage

open Finset
open scoped Classical
variable {F T V E X : Type} [Field F] [Fintype F] [Fintype V] [Fintype E]
  {r t g H U M N : ℕ} {src dst : E → V} (s : Stage F r t T V E X)

private theorem one_step (p l : ℕ) [ExpChar F p] (hl : s.Layout src dst g)
    (hv : s.Valid U) (hr : s.Room M N) (hs : M * (2 * N + 1) < Fintype.card F)
    (active : ¬s.Stopped) :
    Terms (p ^ l) (s.Gain (p ^ l) g H U) (branches (p ^ l) g H M N) (s.value (p ^ l)) := by
  obtain ⟨v, a, b, u, n, hc, ha, _, hk⟩ := hv.choose active
  let y := s.reord v a [u] b
  have perm : (s.scene.cell v).stations.Perm ([u] ++ a ++ b) := by
    rw [hc]
    exact List.perm_middle
  have step : s.Step (p ^ l) g H U y := .perm s v _ perm
  have valid : y.Valid U := hv.perm v _ perm
  have room : y.Room M N := hr.perm v _ perm
  let c : y.Ct := ⟨(s.scene.cell v).ports, a ++ b⟩
  have he : y.scene.cell v = c.insert u := by simp [y, reord, put, Scene.put, Cell.insert, c]
  have ready : y.Ready v c.stations := by
    refine ⟨hk.1, fun w hw t ht => hk.2 w hw t ?_⟩
    simp only [y, reord, put, Scene.put, Function.update_of_ne hw] at ht
    exact ht
  let m : Move y := ⟨v, c, u, n, he, ha, ready⟩
  have go := m.run (H := H) p l (step.layout hl) valid room hs
  rw [← observe_forms y v] at go
  rw [← observe_forms s v]
  exact rotate_terms v forms forms_signed a [u] b (by simpa using hc) go

theorem complete (p l : ℕ) [ExpChar F p] (hl : s.Layout src dst g) (hv : s.Valid U)
    (room : ∀ y, s.Reach (p ^ l) g H U y → y.Room M N) (hF : M * (2 * N + 1) < Fintype.card F) :
    Terms (p ^ l) (fun y => s.Reach (p ^ l) g H U y ∧ y.Valid U ∧ y.Stopped)
      (branches (p ^ l) g H M N ^ s.potential U) (s.value (p ^ l)) := by
  let P := p ^ l
  let good (y) := s.Reach P g H U y ∧ y.Valid U ∧ y.Stopped
  let k := branches P g H M N
  have hk : 0 < k := branches_pos _ _ _ _ _
  have layout (y) (h : s.Reach P g H U y) : y.Layout src dst g := by
    induction h with
    | refl => exact hl
    | tail _ h ih => exact h.layout ih
  have go (n : ℕ) (y : Stage F r t T V E X) (hy : s.Reach P g H U y) (valid : y.Valid U)
      (hdecr : y.potential U ≤ n) : Terms P good (k ^ n) (y.value P) := by
    induction n using Nat.strong_induction_on generalizing y with
    | ind n ih =>
      by_cases stop : y.Stopped
      · exact (Terms.one (good := good) ⟨hy, valid, stop⟩).mono (pow_pos hk _)
      obtain ⟨I, fi, c, z, hc, hz, he⟩ :=
        y.one_step (H := H) p l (layout y hy) valid (room y hy) hF stop
      cases n with
      | zero =>
        have e (i : I) : False := by have := (hz i).2.2; omega
        have : IsEmpty I := ⟨e⟩
        exact ⟨I, fi, c, z, by simp, fun i => (e i).elim, he⟩
      | succ n =>
        have h (i : I) : Terms P good (k ^ n) ((z i).value P) := by
          obtain ⟨reach, hv, lt⟩ := hz i
          exact ih n (by omega) (z i) (hy.trans reach) hv (by omega)
        rw [funext he, pow_succ']
        exact (Terms.combine c _ h).mono (Nat.mul_le_mul_right _ hc)
  exact go _ s .refl hv le_rfl

end OAI.LinearAlgebra.MatrixExponent.Sphere.Surface.Stage
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Routing.Private

def q (ℓ D : ℕ) := D ^ (ℓ + 32)
def size (ℓ D : ℕ) := q ℓ D ^ 8
def chunks (ℓ D : ℕ) := q ℓ D ^ 2
def probes (ℓ D : ℕ) := 1600 * D * size ℓ D
def energy (ℓ D R : ℕ) := R * size ℓ D ^ 2
def budget (g : ℕ) := 10000000 * (1 + 4 * g) * (energyConstant + 1)
def rate (ℓ D : ℕ) := 1 / (4 * (q ℓ D : ℝ))

def slots (ℓ D g : ℕ) := 100 * D + 2 * g + probes ℓ D + 1

def room (ℓ D g : ℕ) := slots ℓ D g + budget g * D ^ 2
def depth (ℓ D g m R : ℕ) := budget g * D ^ 2 * m * energy ℓ D R

structure Scales (g ℓ D T P b d : ℕ) : Prop where
  large : 2 * budget g ≤ D
  pos : 0 < P
  block : b = P * q ℓ D ^ 4
  divides : chunks ℓ D ∣ d
  many : q ℓ D ^ 4 ≤ d * b
  lower : d * b * size ℓ D ≤ T
  upper : T ≤ 2 * (d * b * size ℓ D)

theorem budget_large (g : ℕ) : 10000000 ≤ budget g := by
  unfold budget
  calc
    10000000 = 10000000 * 1 * 1 := by norm_num
    _ ≤ _ := by gcongr <;> omega

namespace Scales
variable {g ℓ D T P b d : ℕ} (h : Scales g ℓ D T P b d)
include h

theorem bound : 10000000 ≤ D := (budget_large _).trans ((Nat.le_mul_of_pos_left _ (by decide)).trans h.large)
theorem Dpos : 0 < D := lt_of_lt_of_le (by decide) h.bound
theorem Dle : D ≤ q ℓ D := by
  simpa only [q, pow_one] using Nat.pow_le_pow_right h.Dpos (by omega : 1 ≤ ℓ + 32)
theorem qpos : 0 < q ℓ D := h.Dpos.trans_le h.Dle
theorem apos : 0 < size ℓ D := pow_pos h.qpos _
theorem Mpos : 0 < chunks ℓ D := pow_pos h.qpos _
theorem Rpos : 0 < d * b := (pow_pos h.qpos _).trans_le h.many
theorem Tpos : 0 < T := (Nat.mul_pos h.Rpos h.apos).trans_le h.lower
theorem Hpos : 0 < energy ℓ D (d * b) := Nat.mul_pos h.Rpos (pow_pos h.apos _)
theorem rate_pos : 0 < rate ℓ D := by have := h.qpos; unfold rate; positivity

theorem smallR : d * b * D ^ 2 ≤ T := by
  refine (Nat.mul_le_mul_left _ ?_).trans h.lower
  exact (Nat.pow_le_pow_left h.Dle 2).trans (Nat.pow_le_pow_right h.qpos (by decide))

theorem smallH : energy ℓ D (d * b) ≤ T * size ℓ D := by
  simpa only [energy, pow_two, mul_assoc] using Nat.mul_le_mul_right (size ℓ D) h.lower

theorem smallM : chunks ℓ D ≤ d * b :=
  (Nat.pow_le_pow_right h.qpos (by decide : 2 ≤ 4)).trans h.many

omit h in
theorem overhead : energyConstant + 1 ≤ budget g := by
  unfold budget
  apply Nat.le_mul_of_pos_left
  positivity

theorem degree : 2 * g ≤ D := by
  have hl := h.large
  have : 10000000 * (1 + 4 * g) ≤ budget g := Nat.le_mul_of_pos_right _ (by omega)
  omega

end Scales
end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Sphere.Surface Routing.Private

def initialChoices (ℓ D b d : ℕ) := ((d * b + 1) * (d * (energyConstant * b ^ 2) + 1)) ^ probes ℓ D
def moveChoices (g ℓ D m b d : ℕ) :=
  branches m (2 * g) (energy ℓ D (d * b)) (room ℓ D g) (depth ℓ D g m (d * b)) ^
    ((2 + 2 * D ^ 5) * (100 * D + probes ℓ D + 1))
def finalChoices (g ℓ D m b d : ℕ) :=
  (depth ℓ D g m (d * b) + 1) ^ (chunks ℓ D * (2 * g + 2 * room ℓ D g))

private theorem polynomial (g ℓ D m b : ℕ) :
    Poly (fun d => room ℓ D g * (2 * depth ℓ D g m (d * b) + 1) + 1 +
      initialChoices ℓ D b d * moveChoices g ℓ D m b d * finalChoices g ℓ D m b d) := by
  let M := room ℓ D g
  let H d := energy ℓ D (d * b)
  let N d := depth ℓ D g m (d * b)
  have he : Poly H := (Poly.var.mul (.const b)).mul (.const _)
  have hd : Poly N := (Poly.const _).mul he
  have hf : Poly (fun d => M * (2 * N d + 1) + 1) :=
    ((Poly.const M).mul (((Poly.const 2).mul hd).add (.const 1))).add (.const 1)
  have h₁ : Poly (initialChoices ℓ D b) :=
    (((Poly.var.mul (.const b)).add (.const 1)).mul
      ((Poly.var.mul (.const _)).add (.const 1))).pow _
  have hr : Poly (fun d => m * N d + N d) := ((Poly.const m).mul hd).add hd
  have hw : Poly (fun d => window m (2 * g) (H d) (N d)) :=
    (hr.add ((Poly.const _).mul (hr.add ((Poly.const _).mul he)))).add (.const 1)
  have hk : Poly (fun d => M * (2 * N d) + 1) :=
    ((Poly.const M).mul ((Poly.const 2).mul hd)).add (.const 1)
  have h₂ : Poly (moveChoices g ℓ D m b) :=
    ((((Poly.const (M + 1)).mul (hw.pow 2)).mul (hd.add (.const 1))).mul (hk.pow 2)).pow _
  have h₃ : Poly (finalChoices g ℓ D m b) := (hd.add (.const 1)).pow _
  exact hf.add ((h₁.mul h₂).mul h₃)

theorem choice_bound (g ℓ D m b : ℕ) :
    ∃ A : ℕ, ∀ {T d : ℕ}, Scales g ℓ D T m b d →
      room ℓ D g * (2 * depth ℓ D g m (d * b) + 1) < A * (1 + T) ^ A ∧
      initialChoices ℓ D b d * moveChoices g ℓ D m b d * finalChoices g ℓ D m b d ≤
        2 ^ (A * (1 + Nat.clog 2 (T + 1))) := by
  obtain ⟨k, hk⟩ := polynomial g ℓ D m b
  refine ⟨2 ^ k, fun {T d} sc => ?_⟩
  have ht : d ≤ T := by
    have := sc.Rpos
    exact (Nat.le_mul_of_pos_right d (Nat.pos_of_mul_pos_left sc.Rpos)).trans
      ((Nat.le_mul_of_pos_right _ sc.apos).trans sc.lower)
  have ub := (hk d).trans (Nat.pow_le_pow_left (by omega : d + 2 ≤ 2 * (1 + T)) k)
  have hb : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
  constructor
  · have h : (2 * (1 + T)) ^ k ≤ 2 ^ k * (1 + T) ^ (2 ^ k) := by
      rw [mul_pow]
      exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) hb)
    exact (Nat.lt_of_succ_le (Nat.le_add_right _ _)).trans_le (ub.trans h)
  · refine (Nat.le_add_left _ _).trans (ub.trans ?_)
    calc
      _ ≤ (2 ^ (1 + Nat.clog 2 (T + 1))) ^ k := by
        apply Nat.pow_le_pow_left
        rw [pow_add, pow_one, Nat.add_comm 1 T]
        exact Nat.mul_le_mul_left _ (Nat.le_pow_clog (by decide) _)
      _ ≤ _ := by rw [← pow_mul, Nat.mul_comm]; exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hb)

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale

open Filter Finset Sphere

private theorem large_subfield (k : Type) [Field k] [Finite k] (M : ℕ) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F)
      (_ : Algebra F (AlgebraicClosure k)), M ≤ Fintype.card F := by
  classical
  let x : Fin M ↪ AlgebraicClosure k := Fin.valEmbedding.trans (Infinite.natEmbedding _)
  let K := IntermediateField.adjoin k (Set.range x)
  have : Finite (Set.range x) := Set.finite_range _ |>.to_subtype
  have : Module.Finite k K := IntermediateField.finiteDimensional_adjoin
    (fun x _ => Algebra.IsIntegral.isIntegral x)
  have : Finite K := Module.finite_of_finite k
  let _ : Fintype K := Fintype.ofFinite K
  let f (i : Fin M) : K := ⟨x i, IntermediateField.subset_adjoin k _ ⟨i, rfl⟩⟩
  exact ⟨K, inferInstance, inferInstance, inferInstance, inferInstance,
    by simpa using Fintype.card_le_of_injective f (fun _ _ h => x.injective (congrArg Subtype.val h))⟩

variable {g ℓ D : ℕ}

private theorem scales_eventual (large : 2 * budget g ≤ D)
    (P b : ℕ) (hp : 0 < P) (hb : b = P * q ℓ D ^ 4) (d₀ : ℕ) :
    ∀ᶠ T : ℕ in atTop, ∃ d ≥ d₀, Scales g ℓ D T P b d := by
  have hd : 0 < D := by have := budget_large g; omega
  have hq : 0 < q ℓ D := pow_pos hd _
  have ha : 0 < size ℓ D := pow_pos hq _
  have hm : 0 < chunks ℓ D := pow_pos hq _
  have hb' : 0 < b := by rw [hb]; positivity
  let v := chunks ℓ D * b * size ℓ D
  have hv : 0 < v := by unfold v; positivity
  filter_upwards [eventually_ge_atTop ((d₀ + 1) * v)] with T hT
  have h : d₀ + 1 ≤ T / v := (Nat.le_div_iff_mul_le hv).mpr hT
  let d := chunks ℓ D * (T / v)
  have h₀ : d₀ + 1 ≤ d := h.trans (Nat.le_mul_of_pos_left _ hm)
  have he : d * b * size ℓ D = T / v * v := by unfold d v; ring
  refine ⟨d, by omega, large, hp, hb, ⟨T / v, rfl⟩, ?_, ?_, ?_⟩
  · exact (show q ℓ D ^ 4 ≤ b by rw [hb]; exact Nat.le_mul_of_pos_left _ hp).trans
      (Nat.le_mul_of_pos_left b (by omega))
  · rw [he]; exact Nat.div_mul_le_self _ _
  · rw [he]
    have hh := Nat.le_mul_of_pos_left v (by omega : 0 < T / v)
    have := Nat.div_add_mod' T v
    have := Nat.mod_lt T hv
    omega

def Ready (F : Type) [Field F] (ℓ D g P b d : ℕ) : Prop :=
  ∀ (B T E X : Type) (_ : Field B) (_ : Algebra F B) (u : Template F B T E X (d * b)),
    (∑ i, 4 * u.width i) ≤ probes ℓ D → u.stations ≤ 100 * D → u.ports ≤ 2 * g →
    Nonempty (u.Patch P (probes ℓ D) (rate ℓ D))

theorem choose (k : Type) [Field k] [Finite k] (sync : Prices.SharedPrice (AlgebraicClosure k))
    (large : 2 * budget g ≤ D) :
    ∃ (F : Type) (_ : Field F) (_ : Fintype F) (_ : Algebra k F)
      (p l b : ℕ) (_ : CharP F p) (_ : Fact p.Prime),
      ∀ᶠ T : ℕ in atTop, ∃ d, Scales g ℓ D T (p ^ l) b d ∧ Ready F ℓ D g (p ^ l) b d := by
  have hd : 0 < D := by have := budget_large g; omega
  have hq : 0 < q ℓ D := pow_pos hd _
  have ha : 0 < size ℓ D := pow_pos hq _
  have : NeZero (probes ℓ D) := ⟨by unfold probes; positivity⟩
  obtain ⟨F, _, _, _, _, hF⟩ := large_subfield k (slots ℓ D g)
  obtain ⟨p, hp⟩ := CharP.exists F
  have : Fact p.Prime := ⟨CharP.char_is_prime F p⟩
  obtain ⟨b₀, hb⟩ := eventually_atTop.mp
    (Template.patches (F := F) (n := probes ℓ D) sync (show 0 < rate ℓ D by unfold rate; positivity))
  let b := p ^ b₀ * q ℓ D ^ 4
  have hp' : 0 < p := (Fact.out : p.Prime).pos
  have big : b₀ ≤ b := (Nat.lt_two_pow_self.le.trans
    (Nat.pow_le_pow_left (Fact.out : p.Prime).two_le _)).trans (Nat.le_mul_of_pos_right _ (pow_pos hq _))
  obtain ⟨d₀, hd₀⟩ := eventually_atTop.mp (hb b big)
  refine ⟨F, inferInstance, inferInstance, inferInstance, p, b₀, b, hp, inferInstance, ?_⟩
  filter_upwards [scales_eventual large _ b (pow_pos hp' b₀) rfl d₀] with T hT
  obtain ⟨d, hd, hs⟩ := hT
  refine ⟨d, hs, ?_⟩
  intro B V E X _ _ u hw hu hv
  apply hd₀ d hd _ ?_ B V E X inferInstance inferInstance u hw (by unfold slots at hF; omega)
  exact (iterateFrobenius F p b₀).injective

end OAI.LinearAlgebra.MatrixExponent.Rounds.SphereScale
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring
open scoped Classical

variable {F : Type} {S U : Scheme F} {h d e : ℕ}

abbrev source (S : Scheme F) (h d e : ℕ) := S.format.pair (format S h d e)
abbrev bank (S : Scheme F) (h d e : ℕ) := Fmt.bank S.m S.d (rowFormat S h d e)
private abbrev mail (S : Scheme F) (h d e : ℕ) := receipts S S S.d h d e

private def rebank (x : (source S h d e).obj) : (bank S h d e).obj :=
  fun i => ((x.1 i).1, x.2.row i)

private def dispatch (parent : B U.m → B S.m) (x : (bank S h d e).obj × (mail S h d e).obj) :
    (receipts S U (S.d + 1) h d e).obj :=
  fun i j => if hj : j.val < 2 ^ S.d then x.2 (parent i) ⟨j.val, hj⟩ else (x.1 (parent i)).2

def gatherBound (S U : Scheme F) (h d e v n : ℕ) :=
  gatherCost S.m S.d v n + 64 * ((source S h d e).width + (bank S h d e).width +
    (mail S h d e).width + (receipts S U (S.d + 1) h d e).width)

variable [Field F] {I : Type*} {u v n : ℕ} {L : Set (Table F)}

private theorem rebank_net :
    Circuit F (source S h d e) (bank S h d e) rebank
      ((source S h d e).width + 2 * (bank S h d e).width) := by
  let read : (bank S h d e).pins → (source S h d e).pins
    | (i, .inl p) => .inl (i, .inl p)
    | (i, .inr (.inl (j, p))) => .inr (.inl (locate i j, p))
    | (i, .inr (.inr p)) => .inr (.inr (i, p))
  apply Circuit.project read
  rintro x ⟨i, p | ⟨j, p⟩ | p⟩ <;> rfl

private theorem dispatch_net (parent : B U.m → B S.m) :
    Circuit F (.pair (bank S h d e) (mail S h d e)) (receipts S U (S.d + 1) h d e) (dispatch parent)
      ((Format.pair (bank S h d e) (mail S h d e)).width + 2 * (receipts S U (S.d + 1) h d e).width) := by
  let read : (receipts S U (S.d + 1) h d e).pins → (Format.pair (bank S h d e) (mail S h d e)).pins
    | (i, j, p) => if hj : j.val < 2 ^ S.d then .inr (parent i, ⟨j.val, hj⟩, p)
        else .inl (parent i, .inr p)
  apply Circuit.project read
  rintro x ⟨i, j, p⟩
  change dispatch parent x i j p = _
  unfold dispatch read
  dsimp only
  split <;> rfl

theorem gather (hu : 3 ≤ u) (ht : Access F u L (S.m + S.d) v n) (hv : (rowFormat S h d e).width ≤ v)
    (r : I → S.format.obj) (a : I → Record S h d e) (M : I → Move S U (S.d + 1))
    (parent : B U.m → B S.m)
    (hr : ∀ i, Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) (r i))
    (hn : ∀ i, (M i).nav = subroundNav (U := U) parent (r i)) :
    Assembly.Computes F u L (source S h d e) (receipts S U (S.d + 1) h d e) (fun i => (r i, a i))
      (fun i => (M i).received (a i)) (fun _ => 1) (gatherBound S U h d e v n) := by
  let Y (i : I) := rebank (S := S) (r i, a i)
  let A := rowFormat S h d e
  have start := Computes.of_map (L := L) (x := fun i => (r i, a i)) (y := Y)
    (Map.circuit hu (rebank_net (S := S))) (fun _ => rfl)
  have keep := Computes.of_map (L := L) (x := Y) (y := Y)
    (Map.circuit hu (Circuit.id F (bank S h d e))) (fun _ => rfl)
  have send := gather_neighbors A hu ht hv Y hr
  have post := Computes.of_map (L := L) (x := fun i => (Y i, Fmt.gather A (Y i)))
    (y := fun i => (M i).received (a i)) (Map.circuit hu (dispatch_net (U := U) parent)) (by
      intro i
      funext j k
      unfold dispatch Move.received
      rw [hn]
      unfold subroundNav
      split <;> rfl)
  have all := (start.comp (keep.pair hu send)).comp post
  simp only [one_mul] at all
  refine all.mono ?_
  simp only [gatherBound, Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring

variable {F : Type} {S U : Scheme F} {k h d e : ℕ}

def carryCost (S U : Scheme F) (k h d d' e : ℕ) (A T : Format) :=
  20 * A.width + 16 * (T.width + (feed S U k h d e).width) + 4 * cost S U k h d d' e

variable [Field F] {I : Type*} {u m n : ℕ} {L : Set (Table F)}
  {A T : Format} {x : I → A.obj} {y : I → T.obj} {w : I → F}

theorem carry (hu : 3 ≤ u) (d' : ℕ) (M : I → Move S U k) (a : I → Record S h d e)
    (commands : Assembly.Computes F u L A (.pair T (controls S U k))
      x (fun i => (y i, (M i).commands)) w m)
    (mail : Assembly.Computes F u L A (receipts S U k h d e)
      x (fun i => (M i).received (a i)) (fun _ => 1) n) :
    Assembly.Computes F u L A (.pair T (format U h d' e))
      x (fun i => (y i, (M i).update d' (a i))) w (m + n + carryCost S U k h d d' e A T) := by
  let C := controls S U k
  let R := receipts S U k h d e
  let X := (T.pair C).pair R
  let Y := T.pair (R.pair C)
  have order : Circuit F X Y (fun z => (z.1.1, z.2, z.1.2)) (X.width + 2 * Y.width) := by
    apply Circuit.project (Sum.elim (Sum.inl ∘ Sum.inl) (Sum.elim Sum.inr (Sum.inl ∘ Sum.inr)))
    rintro _ (i|i|i) <;> rfl
  obtain ⟨f, hf, he⟩ := execute_net F S U k h d d' e
  have post := Map.circuit (L := L) hu (order.comp ((Circuit.id F T).par hf))
  have run := (commands.pair hu mail).comp (Computes.of_map post
    (y := fun i => (y i, (M i).update d' (a i))) (by intro i; exact congrArg (Prod.mk (y i)) (he (M i) (a i))))
  simp only [mul_one] at run
  refine run.mono ?_
  simp only [carryCost, feed, X, Y, C, R, Format.width_pair]
  omega

theorem propagate {v s : ℕ} (hu : 3 ≤ u) (d' : ℕ)
    (ht : Access F u L (S.m + S.d) v s) (hv : (rowFormat S h d e).width ≤ v)
    (r : I → S.format.obj) (a : I → Record S h d e) (M : I → Move S U (S.d + 1))
    (parent : B U.m → B S.m)
    (hr : ∀ i, Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) (r i))
    (hn : ∀ i, (M i).nav = subroundNav (U := U) parent (r i))
    (commands : Assembly.Computes F u L A (.pair T (controls S U (S.d + 1)))
      x (fun i => (y i, (M i).commands)) w m)
    (read : Assembly.Computes F u L A (source S h d e) x (fun i => (r i, a i)) (fun _ => 1) n) :
    Assembly.Computes F u L A (.pair T (format U h d' e))
      x (fun i => (y i, (M i).update d' (a i))) w
      (m + n + gatherBound S U h d e v s + carryCost S U (S.d + 1) h d d' e A T) := by
  have mail := read.comp (gather hu ht hv r a M parent hr hn)
  simp only [one_mul] at mail
  simpa only [add_assoc] using carry hu d' M a commands mail

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
open Assembly Coloring
variable {F : Type} [Field F] {S U : Scheme F} {I : Type*} {h d d' e u m : ℕ}
  {L : Set (Table F)} {A T : Format} {x : I → A.obj} {y : I → T.obj} {w : I → F}

theorem one (hu : 3 ≤ u) (M : I → Move S U 0) (a : I → Record S h d e)
    (parent : B U.m → B S.m) (hp : ∀ i j b, (M i).nav j b = parent j)
    (commands : Assembly.Computes F u L A (.pair T (controls S U 0))
      x (fun i => (y i, (M i).commands)) w m) :
    Assembly.Computes F u L (.pair A (format S h d e)) (.pair T (format U h d' e))
      (fun i => (x i, a i)) (fun i => (y i, (M i).update d' (a i))) w
      (m + 2 * carryCost S U 0 h d d' e (.pair A (format S h d e)) T) := by
  let D := A.pair (format S h d e)
  let R := receipts S U 0 h d e
  let old : I → D.obj := fun i => (x i, a i)
  have read : Circuit F D A Prod.fst (D.width + 2 * A.width) := Circuit.project Sum.inl fun _ _ => rfl
  let f (s : D.obj) : R.obj := fun j _ => s.2.row (parent j)
  let pins : R.pins → D.pins
    | (j, _, .inl (i, b)) => .inr (.inl (locate (parent j) i, b))
    | (j, _, .inr p) => .inr (.inr (parent j, p))
  have send : Circuit F D R f (D.width + 2 * R.width) := by
    apply Circuit.project pins
    rintro b ⟨j, k, i|p⟩ <;> rfl
  have step := (Computes.of_map (x := old) (y := x) (Map.circuit (L := L) hu read)
    (fun _ => rfl)).comp commands
  have mail := Computes.of_map (x := old) (y := fun i => (M i).received (a i))
    (Map.circuit (L := L) hu send) (by
      intro i; funext j k; simp only [f, old, Move.received, hp])
  simp only [one_mul] at step
  refine (carry hu d' M a step mail).mono ?_
  simp only [carryCost, feed, D, R, Format.width_pair]
  omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Trail
end
end
