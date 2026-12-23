import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book028
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book034
import Mathlib.Algebra.Field.Defs
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch

open Classical
variable {P Q A B O : Type} [Fintype P] [Fintype Q] [Fintype A] [Fintype B]
  {Y w : ℕ}

structure Route (Y w : ℕ) where
  terminal : ℕ → Fin Y
  layers : ℕ
  config : ℕ → Equiv.Perm (Fin Y)
  lane : ℕ → ℕ × Fin w

structure Site (P A : Type) (Y : ℕ) where
  occurrence : P → ℕ
  contact : A → ℕ
  load : P → ℝ
  input : A → ℕ
  output : A → Fin Y

structure RouteOK (D : Site P A Y) (u : ℝ) (s : Route Y w) : Prop where
  load : ∀ i, (∑ t, if s.terminal (D.occurrence t) = i then D.load t else 0) * Y ≤ 3
  cost : (s.layers : ℝ) * Y * w * u ≤ 10
  empty : IsEmpty A → s.layers = 0
  bound : ∀ a, (s.lane (D.contact a)).1 < s.layers
  route : ∀ a, s.config (s.lane (D.contact a)).1 (s.terminal (D.input a)) = D.output a
  input : Function.Injective (fun a => (s.terminal (D.input a), s.lane (D.contact a)))
  output : Function.Injective (fun a => (D.output a, s.lane (D.contact a)))

variable [NeZero Y] [NeZero w]

instance : Nonempty (Route Y w) := ⟨⟨fun _ => 0, 0, fun _ => .refl _, fun _ => (0, 0)⟩⟩

def route (D : Site P A Y) (w : ℕ) [NeZero w] (u : ℝ) : Route Y w :=
  epsilon (RouteOK D u)

structure Match (D : Site P A Y) (D' : Site Q B Y) (e : P ≃ Q) (f : A ≃ B) : Prop where
  occurrence : ∀ t, D'.occurrence (e t) = D.occurrence t
  contact : ∀ a, D'.contact (f a) = D.contact a
  load : ∀ t, D'.load (e t) = D.load t
  input : ∀ a, D'.input (f a) = D.input a
  output : ∀ a, D'.output (f a) = D.output a

omit [Fintype P] [Fintype Q] [Fintype A] [Fintype B] [NeZero Y] in
theorem Match.symm {D : Site P A Y} {D' : Site Q B Y} {e : P ≃ Q} {f : A ≃ B}
    (h : Match D D' e f) : Match D' D e.symm f.symm := by
  constructor
  · intro t; rw [← h.occurrence, Equiv.apply_symm_apply]
  · intro t; rw [← h.contact, Equiv.apply_symm_apply]
  · intro t; rw [← h.load, Equiv.apply_symm_apply]
  · intro t; rw [← h.input, Equiv.apply_symm_apply]
  · intro t; rw [← h.output, Equiv.apply_symm_apply]

omit [NeZero Y] [NeZero w] [Fintype A] [Fintype B] in
private theorem Match.map {D : Site P A Y} {D' : Site Q B Y} {e : P ≃ Q} {f : A ≃ B}
    (h : Match D D' e f) {u : ℝ} {s : Route Y w} (hs : RouteOK D' u s) : RouteOK D u s := by
  refine ⟨?_, hs.cost, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have := hs.load i
    rw [← e.sum_comp] at this
    simpa only [h.occurrence, h.load] using this
  · intro he
    exact hs.empty ⟨fun b => he.false (f.symm b)⟩
  · intro a
    simpa only [h.contact] using hs.bound (f a)
  · intro a
    simpa only [h.contact, h.input, h.output] using hs.route (f a)
  · simpa only [Function.comp_def, h.contact, h.input] using hs.input.comp f.injective
  · simpa only [Function.comp_def, h.contact, h.output] using hs.output.comp f.injective

omit [Fintype A] [Fintype B] in
theorem route_eq {D : Site P A Y} {D' : Site Q B Y} {e : P ≃ Q} {f : A ≃ B}
    (h : Match D D' e f) (u : ℝ) : route D w u = route D' w u := by
  unfold route
  congr 1
  exact funext fun _ => propext ⟨h.symm.map, h.map⟩

theorem route_ok (src : A → P) (dst : A → O) (out : O ↪ Fin Y) (l : P → ℝ)
    (on : P → ℕ) (en : A → ℕ) (hp : Function.Injective on) (ha : Function.Injective en)
    (u : ℝ) (hu : 0 < u) (ho : (Y : ℝ) ^ 2 * w * u ≤ 1)
    (ht : ∑ t, l t ≤ 2) (hi : ∀ t, 0 ≤ l t ∧ l t * Y ≤ 1)
    (hs : ∀ t, (∑ a, if src a = t then u else 0) ≤ l t)
    (hd : ∀ o, (∑ a, if dst a = o then u else 0) * Y ≤ 9) :
    let D := Site.mk on en l (on ∘ src) (out ∘ dst)
    RouteOK D u (route D w u) := by
  intro D
  apply epsilon_spec
  obtain ⟨p, k, σ, t, hp', hk, hσ, hin, hout⟩ :=
    route_good_base (NeZero.pos Y) (NeZero.pos w) u hu ho src dst out l ht hi hs hd
  let lane (v : Fin k × Fin w) := (v.1.val, v.2)
  have hlane : Function.Injective lane := fun _ _ h =>
    Prod.ext (Fin.ext (Prod.mk.inj h).1) (Prod.mk.inj h).2
  let z : Route Y w := {
    terminal := Function.extend on p (fun _ => 0)
    layers := if Nonempty A then k else 0
    config := fun j => if hj : j < k then σ ⟨j, hj⟩ else .refl _
    lane := Function.extend en (lane ∘ t) (fun _ => (0, 0))
  }
  have pt v : z.terminal (on v) = p v := hp.extend_apply p (fun _ => 0) v
  have lt a : z.lane (en a) = lane (t a) := ha.extend_apply (lane ∘ t) (fun _ => (0, 0)) a
  refine ⟨z, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [D, pt] using hp'
  · by_cases h : Nonempty A <;> simp [z, h, hk]
  · intro h; simp [z, not_nonempty_iff.mpr h]
  · intro a
    rw [show D.contact a = en a from rfl, lt]
    simp [z, lane, show Nonempty A from ⟨a⟩]
  · intro a
    simp only [D, Function.comp_apply, pt, lt]
    simpa [z, lane] using hσ a
  · intro a b h
    apply hin
    simpa only [D, Function.comp_apply, pt, lt, Prod.mk.injEq, hlane.eq_iff] using h
  · intro a b h
    apply hout
    simpa only [D, Function.comp_apply, lt, Prod.mk.injEq, hlane.eq_iff] using h

end OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch

open Finset Classical
variable {A A' U W : Type} [Fintype A] [Fintype A']

def SlotOK (name : A → ℕ) (c : ℝ) (Y : ℕ) (u : ℝ) (slots : ℕ → ℕ) : Prop :=
  (∀ a, slots (name a) < ⌈c * Y / 8⌉₊) ∧
    ∀ k, (∑ a, if slots (name a) = k then u else 0) * Y ≤ 9

def slotCode (name : A → ℕ) (c : ℝ) (Y : ℕ) (u : ℝ) : ℕ → ℕ :=
  epsilon (SlotOK name c Y u)

theorem slotCode_eq (name : A → ℕ) (name' : A' → ℕ) (c c' : ℝ) (Y : ℕ) (u : ℝ)
    (e : A ≃ A') (he : ∀ a, name' (e a) = name a) (hc : c' = c) :
    slotCode name' c' Y u = slotCode name c Y u := by
  subst c'
  unfold slotCode
  congr 1
  funext f
  apply propext
  unfold SlotOK
  rw [e.surjective.forall (p := fun a => f (name' a) < ⌈c * Y / 8⌉₊)]
  have hs (k : ℕ) : (∑ a, if f (name' a) = k then u else 0) =
      ∑ a, if f (name a) = k then u else 0 := by
    rw [← e.sum_comp]
    simp only [he]
  simp only [he, hs]

theorem slotCode_ok (name : A → ℕ) (hinj : Function.Injective name)
    {c u : ℝ} {Y : ℕ} (hY : 0 < Y) (hu : 0 < u) (he : u * Y ≤ 1)
    (h : ∑ _ : A, u ≤ c) : SlotOK name c Y u (slotCode name c Y u) := by
  apply epsilon_spec
  obtain ⟨s, hs, ht⟩ := delivery_slots (fun _ : A => ()) (fun _ => c) Y hY u hu he
    (fun _ => by simpa using h)
  refine ⟨Function.extend name s (fun _ => 0), ?_⟩
  simp only [SlotOK, hinj.extend_apply]
  exact ⟨hs, fun k => by simpa using ht () k⟩

abbrev LinkFiber (good : U → Prop) (edge : U → W) (i : W) := {a : {a // good a} // edge a.val = i}

variable [Fintype U] (good : U → Prop) (edge : U → W) (cap : W → ℝ) (Y : ℕ) (u : ℝ) (ln : U → ℕ)

def slotsAt (i : W) :=
  slotCode (fun a : LinkFiber good edge i => ln a.val.val) (cap i) Y u

theorem assign_slots (hY : 0 < Y) (hu : 0 < u) (he : u * Y ≤ 1)
    (hi : ∀ i, Function.Injective (fun a : LinkFiber good edge i => ln a.val.val))
    (hd : ∀ i, push edge (fun a => if good a then u else 0) i ≤ cap i) :
    ∃ slot : ∀ a : {a // good a}, Fin ⌈cap (edge a.val) * Y / 8⌉₊,
      (∀ a, (slot a).val = slotsAt good edge cap Y u ln (edge a.val) (ln a.val)) ∧
      (∀ i k, (∑ a : {a // good a}, if edge a.val = i ∧ (slot a).val = k then u else 0) * Y ≤ 9) := by
  have ht (i : W) : ∑ _ : LinkFiber good edge i, u ≤ cap i := by
    apply le_trans _ (hd i)
    rw [sub_sum (fun a : {a // good a} => edge a.val = i) (fun _ => u),
      sub_sum good (fun a => if edge a = i then u else 0)]
    unfold push
    apply sum_le_sum
    intro a _
    dsimp only
    split_ifs <;> rfl
  have hs (i : W) := slotCode_ok _ (hi i) hY hu he (ht i)
  let f := slotsAt good edge cap Y u ln
  let s (a : {a // good a}) : Fin ⌈cap (edge a.val) * Y / 8⌉₊ :=
    ⟨f (edge a.val) (ln a.val), (hs (edge a.val)).1 ⟨a, rfl⟩⟩
  refine ⟨s, fun _ => rfl, fun i k => ?_⟩
  have hb := (hs i).2 k
  change (∑ a : LinkFiber good edge i, if f i (ln a.val.val) = k then u else 0) * Y ≤ 9 at hb
  rw [sub_sum (fun a : {a // good a} => edge a.val = i)
    (fun a => if f i (ln a.val) = k then u else 0)] at hb
  convert hb using 2
  apply sum_congr rfl
  intro a _
  by_cases ha : edge a.val = i <;> simp [ha, s]

end OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch

open Classical Finset
variable {P U X W : Type} [Fintype P] [Fintype U] {Y w : ℕ}
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ} {u : ℝ}

abbrev Base (leaf : P → X) (x : X) := {p // leaf p = x}

private def siteData
    (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊)
    (out : ∀ x, Port outLeaf cap Y x ↪ Fin Y) (l : P → ℝ)
    (on : P → ℕ) (en : U → Bool → ℕ) (x : X) : Site (Base leaf x) (GoodEnd leaf point good x) Y :=
  ⟨fun t => on t.val, fun q => en q.val.1.val q.val.2, fun t => l t.val,
   fun q => on (point q.val.1.val q.val.2),
   fun q => out x (portOf leaf point good edge outLeaf cap Y agree slot q)⟩

def site (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (on : P → ℕ) (en : U → Bool → ℕ) (x : X) : Site (Base leaf x) (GoodEnd leaf point good x) Y :=
  siteData m.agree m.slot out l on en x

variable [NeZero Y] [NeZero w]

def schedule (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (on : P → ℕ) (en : U → Bool → ℕ) (x : X) : Route Y w :=
  route (site m on en x) w u

structure Local (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (ln : U → ℕ) (on : P → ℕ) (en : U → Bool → ℕ) : Prop where
  slot_eq : ∀ a, (m.slot a).val = slotsAt good edge cap Y u ln (edge a.val) (ln a.val)
  terminal_eq : ∀ x (t : Base leaf x), m.terminal t.val = (schedule m on en x).terminal (on t.val)
  layers_eq : ∀ x, m.layers x = (schedule m on en x).layers
  config_eq : ∀ x i, m.config x i = (schedule m on en x).config i.val
  lane_eq : ∀ x q, ((m.lane x q).1.val, (m.lane x q).2) =
    (schedule m on en x).lane (en q.val.1.val q.val.2)

private theorem assemble (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (slot : ∀ a : {i // good i}, Fin ⌈cap (edge a.val) * Y / 8⌉₊)
    (ln : U → ℕ) (on : P → ℕ) (en : U → Bool → ℕ)
    (hslot : ∀ a, (slot a).val = slotsAt good edge cap Y u ln (edge a.val) (ln a.val))
    (hs : ∀ x,
      let T := siteData agree slot out l on en x
      RouteOK T u (route T w u)) :
    ∃ m : Delivery leaf point good edge outLeaf cap Y w out l u, Local m ln on en := by
  let T := siteData agree slot out l on en
  let v x := route (T x) w u
  have hv (x) : RouteOK (T x) u (v x) := hs x
  let t (p : P) := (v (leaf p)).terminal (on p)
  let E := GoodEnd leaf point good
  let raw x (q : E x) := (v x).lane ((T x).contact q)
  let j (x : X) (q : E x) : Fin (v x).layers × Fin w :=
    (⟨(raw x q).1, (hv x).bound q⟩, (raw x q).2)
  have ht x (a : Base leaf x) : t a.val = (v x).terminal (on a.val) := by
    unfold t; rw [a.property]
  have he x (q : E x) : t (point q.val.1.val q.val.2) = (v x).terminal ((T x).input q) :=
    ht x ⟨_, q.property⟩
  let m : Delivery leaf point good edge outLeaf cap Y w out l u := {
    agree := agree
    slot := slot
    terminal := t
    layers := fun x => (v x).layers
    config := fun x i => (v x).config i.val
    lane := j
    load := by
      intro x i
      have h := (hv x).load i
      change (∑ a : Base leaf x, if (v x).terminal (on a.val) = i then l a.val else 0) * Y ≤ 3 at h
      simp_rw [← ht x] at h
      rw [sub_sum (fun p => leaf p = x) (fun p => if t p = i then l p else 0)] at h
      simpa only [push, Prod.mk.injEq, ite_and] using h
    cost := fun x => (hv x).cost
    empty := fun x => (hv x).empty
    routes := fun x q => by rw [he]; exact (hv x).route q
    input := fun x => by
      intro a b h
      apply (hv x).input
      simp only [he, Prod.mk.injEq] at h
      exact Prod.ext h.1 (congrArg (fun p : Fin (v x).layers × Fin w => (p.1.val, p.2)) h.2)
    output := fun x => by
      intro a b h
      apply (hv x).output
      obtain ⟨ha, hb⟩ := Prod.mk.inj h
      exact Prod.ext ha (congrArg (fun p : Fin (v x).layers × Fin w => (p.1.val, p.2)) hb)
  }
  exact ⟨m, hslot, ht, fun _ => rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem deliver (leaf : P → X) (point : U → Bool → P) (good : U → Prop)
    (edge : U → W) (outLeaf : W → Bool → X) (cap : W → ℝ) (Y w : ℕ) [NeZero Y] [NeZero w]
    (out : ∀ x, Port outLeaf cap Y x ↪ Fin Y) (l : P → ℝ) (u : ℝ)
    (hY : 0 < Y) (hw : 0 < w) (hu : 0 < u) (overhead : (Y : ℝ) ^ 2 * w * u ≤ 1)
    (agree : ∀ a, good a → ∀ t, leaf (point a t) = outLeaf (edge a) t)
    (total : ∀ x, push leaf l x ≤ 2) (item : ∀ p, 0 ≤ l p ∧ l p * Y ≤ 1)
    (hs : ∀ p, push (Function.uncurry point) (fun _ => u) p ≤ l p)
    (hd : ∀ i, push edge (fun a => if good a then u else 0) i ≤ cap i)
    (ln : U → ℕ) (on : P → ℕ) (en : U → Bool → ℕ)
    (hl : ∀ i, Function.Injective (fun a : LinkFiber good edge i => ln a.val.val))
    (ho : ∀ x, Function.Injective (fun t : Base leaf x => on t.val))
    (he : ∀ x, Function.Injective (fun q : GoodEnd leaf point good x => en q.val.1.val q.val.2)) :
    ∃ m : Delivery leaf point good edge outLeaf cap Y w out l u, Local m ln on en := by
  have hunit : u * Y ≤ 1 := by
    rw [mul_comm]
    refine (mul_le_mul_of_nonneg_right ?_ hu.le).trans overhead
    exact_mod_cast (Nat.le_pow (by decide : 0 < 2)).trans (Nat.le_mul_of_pos_right (Y ^ 2) hw)
  obtain ⟨slot, hslot, hb⟩ := assign_slots good edge cap Y u ln hY hu hunit hl hd
  refine assemble agree slot ln on en hslot (fun x => ?_)
  let src (q : GoodEnd leaf point good x) : Base leaf x := ⟨point q.val.1.val q.val.2, q.property⟩
  let dst := portOf leaf point good edge outLeaf cap Y agree slot (x := x)
  have hbound := delivery_bound leaf point good edge outLeaf cap Y l u hu agree slot hs hb x
  exact route_ok src dst (out x) (fun t => l t.val) _ _ (ho x) (he x) u hu overhead
    ((sub_sum _ _).le.trans (total x)) (fun t => item t.val) hbound.1 hbound.2

end OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch

open Classical
variable {P U X W Q V Z K : Type} [Fintype P] [Fintype Q] [Fintype U] [Fintype V]
  {Y w : ℕ} [NeZero Y] [NeZero w] {u : ℝ}
  {leaf : P → X} {point : U → Bool → P} {good : U → Prop}
  {edge : U → W} {outLeaf : W → Bool → X} {cap : W → ℝ}
  {out : ∀ x, Port outLeaf cap Y x ↪ Fin Y} {l : P → ℝ}
  {leaf' : Q → Z} {point' : V → Bool → Q} {good' : V → Prop}
  {edge' : V → K} {outLeaf' : K → Bool → Z} {cap' : K → ℝ}
  {out' : ∀ x, Port outLeaf' cap' Y x ↪ Fin Y} {l' : Q → ℝ}
  {m : Delivery leaf point good edge outLeaf cap Y w out l u}
  {m' : Delivery leaf' point' good' edge' outLeaf' cap' Y w out' l' u}
  {ln : U → ℕ} {on : P → ℕ} {en : U → Bool → ℕ}
  {ln' : V → ℕ} {on' : Q → ℕ} {en' : V → Bool → ℕ}
  (hm : Local m ln on en) (hm' : Local m' ln' on' en')

include hm hm' in
theorem Local.slot_congr {i : W} {j : K} (e : LinkFiber good edge i ≃ LinkFiber good' edge' j)
    (h : ∀ a, ln' (e a).val.val = ln a.val.val) (hc : cap i = cap' j)
    (a : LinkFiber good edge i) : (m.slot a.val).val = (m'.slot (e a).val).val := by
  have he : slotsAt good' edge' cap' Y u ln' j = slotsAt good edge cap Y u ln i :=
    slotCode_eq _ _ _ _ _ _ e h hc.symm
  rw [hm.slot_eq, hm'.slot_eq, a.property, (e a).property, he, h]

variable {x : X} {y : Z} {e : Base leaf x ≃ Base leaf' y}
  {f : GoodEnd leaf point good x ≃ GoodEnd leaf' point' good' y}

structure Aligned (m : Delivery leaf point good edge outLeaf cap Y w out l u)
    (m' : Delivery leaf' point' good' edge' outLeaf' cap' Y w out' l' u)
    (e : Base leaf x ≃ Base leaf' y) (f : GoodEnd leaf point good x ≃ GoodEnd leaf' point' good' y) :
    Prop where
  terminal : ∀ p : Base leaf x, m.terminal p.val = m'.terminal (e p).val
  layers : m.layers x = m'.layers y
  config : ∀ (i : Fin (m.layers x)) (j : Fin (m'.layers y)), i.val = j.val → m.config x i = m'.config y j
  lane : ∀ q, ((m.lane x q).1.val, (m.lane x q).2) = ((m'.lane y (f q)).1.val, (m'.lane y (f q)).2)

omit [Fintype U] [Fintype V] in
theorem schedule_eq (h : Match (site m on en x) (site m' on' en' y) e f) :
    schedule m on en x = schedule m' on' en' y := route_eq h u

include hm hm' in
theorem Local.compare (h : Match (site m on en x) (site m' on' en' y) e f) :
    Aligned m m' e f := by
  have hh := schedule_eq h
  constructor
  · intro p
    have he : on' (e p).val = on p.val := h.occurrence p
    rw [hm.terminal_eq x p, hm'.terminal_eq y (e p), hh, he]
  · rw [hm.layers_eq, hm'.layers_eq, hh]
  · intro i j he
    rw [hm.config_eq, hm'.config_eq, hh, he]
  · intro q
    have he : en' (f q).val.1.val (f q).val.2 = en q.val.1.val q.val.2 := h.contact q
    rw [hm.lane_eq, hm'.lane_eq, hh, he]

theorem equivalent {I J T : Type} (k : I → T) (l : J → T)
    (hk : Function.Injective k) (hl : Function.Injective l)
    (fwd : ∀ i, ∃ j, k i = l j) (bwd : ∀ j, ∃ i, l j = k i) :
    ∃ e : I ≃ J, ∀ i, l (e i) = k i := by
  choose e he using fwd
  have hi : Function.Injective e := fun i j h => hk (by rw [he, he, h])
  have hs : Function.Surjective e := by
    intro j
    obtain ⟨i, h⟩ := bwd j
    exact ⟨i, hl ((he i).symm.trans h.symm)⟩
  exact ⟨Equiv.ofBijective e ⟨hi, hs⟩, fun i => (he i).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Packing.Dispatch
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] {x y : Wire} {L : Fringe x y T} {h u a k Δ D : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj}
  (p : S.Posting r G) (hu : 0 < u)
  {l : G.V → Cell h → ℝ} {v g ε : ℝ}

abbrev demands (G : HostNet F L h u) := coreDemands G.ix G.edge

variable (Z : Schedule (demands G) G.N (resetDelay G.C Δ D) a k l v g ε)

def occName (p : G.V × Cell h) : ℕ := (cellIndex h p.2).val

def endName (i : G.E) (t : Bool) := Encodable.encode (cellIndex h (G.ix i), p.stub i t, t)

def linkName (i : G.E) := endName p i false

omit [Field F] in
theorem occName_inj (x : Site G.V h) :
    Function.Injective (fun z : {q // Z.leaf q = x} => occName (G := G) z.val) := by
  intro t r he
  apply Subtype.ext
  exact Prod.ext (congrArg (fun z : Site G.V h => z.1) (t.property.trans r.property.symm))
    ((cellIndex h).injective (Fin.ext he))

omit [Field F] in
theorem point_side (i : G.E) (t : Bool) : ((demands G).point i t).1 = Scheme.side G i t := by
  cases t <;> rfl

include hu

theorem endName_inj (x : Site G.V h) :
    Function.Injective (fun z : GoodEnd Z.leaf (demands G).point Z.good x =>
      endName p z.val.1.val z.val.2) := by
  rintro ⟨⟨⟨i, hi⟩, t⟩, h₁⟩ ⟨⟨⟨j, hj⟩, t'⟩, h₂⟩ he
  obtain ⟨hb, hs⟩ := Prod.mk.inj (Encodable.encode_injective he)
  obtain ⟨hs, rfl⟩ := Prod.mk.inj hs
  have hh : ((demands G).point i t).1 = ((demands G).point j t).1 :=
    congrArg (fun z : Site G.V h => z.1) (h₁.trans h₂.symm)
  rw [point_side, point_side] at hh
  have := p.stub_unique hu i j t hh ((cellIndex h).injective hb) hs
  subst j
  rfl

theorem linkName_inj (z : Link Z.base (demands G).ends) :
    Function.Injective (fun i : {q : {e // Z.good e} // Z.link q.val = z} => linkName p i.val.val) := by
  intro i j he
  obtain ⟨hb, hs⟩ := Prod.mk.inj (Encodable.encode_injective he)
  have hh : G.src i.val.val = G.src j.val.val :=
    congrArg (fun q => q.1.val.1) (i.property.trans j.property.symm)
  exact Subtype.ext (Subtype.ext (p.stub_unique hu _ _ false hh
    ((cellIndex h).injective hb) (Prod.mk.inj hs).1))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical

structure Setup {F : Type} [Field F] (S : Scheme F) (h u a Δ D Y w : ℕ) (B' : ℝ) where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L h u
  r : S.format.obj
  post : S.Posting r G
  chart : Chart G.C S.d
  k : ℕ
  g : ℝ
  ε : ℝ
  Z : Schedule (demands G) G.N (resetDelay G.C Δ D) a k
    (fun v i => G.load v i / B') ((u : ℝ) / B') g ε
  bound : ∀ x, Nonempty (Chart.Ports (relHi a Z.depth) Z.capacity Y x ↪ Fin Y)
  hu : 0 < u
  hB : 0 < B'
  hΔ : 0 < Δ
  deg : ∀ v, (G.C v).card ≤ Δ
  space : Y ^ 2 * w ≤ 2 ^ k
  unit : (u : ℝ) / B' ≤ 1 / (2 : ℝ) ^ k

instance proofInstance047_1 : ProjectionType (@Setup.finite) := @Setup.finite

namespace Setup
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B')

def plugs : U.Z.Plugs Y := U.chart.plugs U.G.cs (relHi a U.Z.depth) U.Z.capacity U.bound

def pins (x : Site U.G.V (h - a) × Fin Y) := U.chart.treePin U.hΔ U.deg x

variable [NeZero Y] [NeZero w]

private theorem exists_local :
    ∃ v : U.Z.Dispatch U.plugs w, Dispatch.Local v (linkName U.post) (occName (G := U.G))
      (endName U.post) := by
  have hspace : (Y : ℝ) ^ 2 * w ≤ (2 : ℝ) ^ U.k := by exact_mod_cast U.space
  have hY : (Y : ℝ) ≤ (2 : ℝ) ^ U.k := hspace.trans' (by
    exact_mod_cast (Nat.le_pow (by decide : 0 < 2)).trans
      (Nat.le_mul_of_pos_right (Y ^ 2) (NeZero.pos w)))
  have ho : (Y : ℝ) ^ 2 * w * ((u : ℝ) / B') ≤ 1 :=
    (mul_le_mul_of_nonneg_right hspace U.Z.width.le).trans
      (by rw [mul_comm]; exact (le_div_iff₀ (by positivity)).mp U.unit)
  apply Dispatch.deliver _ _ _ _ _ _ _ _ _ _ _ (NeZero.pos Y) (NeZero.pos w) U.Z.width ho
    U.Z.routes U.Z.at_leaf
  · rintro ⟨v, x⟩
    obtain ⟨hl, hh⟩ := U.Z.sizes v x
    exact ⟨hl, (mul_le_mul_of_nonneg_left hY hl).trans ((le_div_iff₀ (by positivity)).mp hh)⟩
  · exact fun p => U.Z.mass p.1 p.2
  · exact U.Z.at_link
  · exact linkName_inj U.post U.hu U.Z
  · exact occName_inj U.Z
  · exact endName_inj U.post U.hu U.Z

def delivery : U.Z.Dispatch U.plugs w := U.exists_local.choose

theorem local_delivery : Dispatch.Local U.delivery (linkName U.post)
    (occName (G := U.G)) (endName U.post) := U.exists_local.choose_spec

end Setup
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B') (σ : Cell a) (v : U.G.V) (z : V.G.V)

abbrev contact (e : U.G.E) : CoreContact U.G.C := (demands U.G).contact e

theorem ends (e : U.G.E) (t : Bool) : unitEnds (U.contact e) t = Scheme.side U.G e t :=
  point_side e t

structure Related (t : Bool) (e : U.G.E) (f : V.G.E) : Prop where
  ix : U.G.ix e = V.G.ix f
  stub : ∀ b, U.post.stub e b = V.post.stub f b
  label : U.chart.label v (Scheme.side U.G e (!t)) = V.chart.label z (Scheme.side V.G f (!t))

def Maps := ∀ e t, U.Z.good e → U.Z.group (U.G.ix e) = σ → Scheme.side U.G e t = v →
  ∃ f, V.Z.good f ∧ Scheme.side V.G f t = z ∧ Related U V v z t e f

structure Agree : Prop where
  mix : U.Z.π = V.Z.π
  leaf : ∀ j, U.Z.group j = σ → (U.Z.leaf (v, j)).2 = (V.Z.leaf (z, j)).2
  load : ∀ j, U.Z.group j = σ → U.G.load v j = V.G.load z j
  reserves : U.chart.Reserves U.Z.capacity V.chart V.Z.capacity U.Z.base V.Z.base v z
  reserves' : V.chart.Reserves V.Z.capacity U.chart U.Z.capacity V.Z.base U.Z.base z v
  fwd : Maps U V σ v z
  bwd : Maps V U σ z v

variable {U V σ v z} {t : Bool} {e : U.G.E} {f : V.G.E}

theorem Related.symm (r : Related U V v z t e f) : Related V U z v t f e :=
  ⟨r.ix.symm, fun b => (r.stub b).symm, r.label.symm⟩

theorem Related.name (r : Related U V v z t e f) (b : Bool) :
    endName U.post e b = endName V.post f b := by rw [endName, endName, r.ix, r.stub]

theorem Agree.group (c : Agree U V σ v z) (j : Cell h) : U.Z.group j = V.Z.group j := by
  unfold Schedule.group
  rw [c.mix]

theorem Agree.symm (c : Agree U V σ v z) : Agree V U σ z v :=
  ⟨c.mix.symm, fun j hj => (c.leaf j ((c.group j).trans hj)).symm,
   fun j hj => (c.load j ((c.group j).trans hj)).symm, c.reserves', c.reserves, c.bwd, c.fwd⟩

theorem Agree.relative (c : Agree U V σ v z) :
    U.chart.Reserves U.Z.capacity V.chart V.Z.capacity (relBase a U.Z.base) (relBase a V.Z.base) v z := by
  intro q t ht
  obtain ⟨q', h₁, h₂, h₃, h₄⟩ := c.reserves q t ht
  exact ⟨q', h₁, h₂, fun i => congrArg (· - a) (h₃ i), h₄⟩

theorem unique_contact {x y : CoreContact U.G.C} (hx : unitEnds x t = v) (hy : unitEnds y t = v)
    (he : U.chart.label v (unitEnds x (!t)) = U.chart.label v (unitEnds y (!t))) : x = y := by
  apply Chart.contact_ext _ _ t (hx.trans hy.symm)
  exact U.chart.inj _ (Finset.mem_insert_of_mem (hx ▸ Chart.partner_mem U.G.cs x t))
    (Finset.mem_insert_of_mem (hy ▸ Chart.partner_mem U.G.cs y t)) he

theorem Agree.contact (c : Agree U V σ v z) (r : Related U V v z t e f)
    (he : Scheme.side U.G e t = v) (hf : Scheme.side V.G f t = z) :
    Chart.Matches U.Z.base V.Z.base (U.contact e) (V.contact f) ∧
      U.Z.capacity (U.contact e) = V.Z.capacity (V.contact f) := by
  obtain ⟨q, hq, hn, hd, hc⟩ := c.reserves (U.contact e) t ((U.ends e t).trans he)
  have h : q = V.contact f := by
    apply unique_contact hq ((V.ends f t).trans hf)
    rw [← hn, U.ends, V.ends]
    exact r.label
  subst q
  exact ⟨hd, hc⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (c : ℝ)

structure Fits : Prop where
  upper : Δ ≤ D
  full : ∀ v, (U.G.N v).card ≤ D
  nonneg : 0 ≤ c
  cost : (Fintype.card R.E : ℝ) ≤ c * Y * w
  small : Detour.steps (terminalWidth Δ Y) * U.ε ≤ 1

variable [NeZero Y] [NeZero w] {c}

def result (fits : U.Fits R c) :
    ResetResult F a U.G.N U.G.src U.G.dst U.G.ix U.G.load u B' (resetWidth c w)
      (resetPositions R Δ) (3 + terminalWidth D Y) :=
  (U.Z.result U.delivery R (NeZero.pos Y) (NeZero.pos w) U.hΔ fits.upper U.G.ns U.G.cs U.G.sub
    fits.full U.pins c fits.nonneg fits.cost fits.small).unscale U.hB

abbrev graph (fits : U.Fits R c) := U.G.afterReset (U.result R fits)

theorem bounds (fits : U.Fits R c) {σ : ℝ} (slack : B' * (Fintype.card U.G.V * 2 ^ a : ℕ) ≤ σ) :
    let Q := U.graph R fits
    (∀ x y, Q.diagram.eval x y = U.G.diagram.eval x y) ∧
    Fintype.card Q.V ≤ resetPositions R Δ * 2 ^ (h - a) * Fintype.card U.G.V ∧
    Q.Bounded 3 (3 + terminalWidth D Y) (89 * B') ∧
    Q.X ≤ resetWidth c w * (σ + 2 * U.G.X + 2 * U.L.Z) ∧ U.G.Preserves Q ∧
    Q.mass = U.G.mass + 2 * U.G.X ∧ U.G.Tracks Q (resetPositions R Δ + 1) := by
  let q := U.result R fits
  exact ⟨q.eval_contract _, q.positions, U.G.afterReset_spec q
    (by unfold resetWidth; have := fits.nonneg; positivity) slack⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B')

abbrev Relation := ℕ → U.G.V → V.G.V → Prop

abbrev flip {U V : Setup S h u a Δ D Y w B'} (R : Relation U V) : Relation V U := fun k x y => R k y x

abbrev amount := (demands U.G).amounts ((u : ℝ) / B')
abbrev score (x : U.G.V) (j : Cell h) := U.G.load x j / B'
abbrev delay := resetDelay U.G.C Δ D

include U in
theorem groups : a ≤ h := (Nat.le_add_right _ _).trans U.Z.block

variable (σ : Cell a) (R : Relation U V)

def Siblings (k : ℕ) (v : U.G.V) (z : V.G.V) : Prop :=
  ∀ (c : CoreContact U.G.C) t, unitEnds c t = v → ∃ c' : CoreContact V.G.C,
    unitEnds c' t = z ∧ R (k + 1) (unitEnds c (!t)) (unitEnds c' (!t)) ∧
    U.chart.label v (unitEnds c (!t)) = V.chart.label z (unitEnds c' (!t)) ∧
    U.Z.capacity c = V.Z.capacity c' ∧
    ∀ j, U.Z.group j = σ → U.amount c j = V.amount c' j

structure SurveySide (n : ℕ) : Prop where
  mix : U.Z.π = V.Z.π
  base : ∀ k v z, R k v z → k ≤ n → U.Z.base v = V.Z.base z
  data : ∀ k v z, R k v z → k ≤ n → ∀ j, U.Z.group j = σ → U.G.load v j = V.G.load z j
  edges : ∀ k v z, R k v z → k < n → ∀ t ∈ U.G.N v, 16 * U.delay v t < h - a →
    0 < U.delay v t ∧ ∃ t' ∈ V.G.N z, U.delay v t = V.delay z t' ∧ R (k + 1) t t'
  siblings : ∀ k v z, R k v z → k < n → U.Siblings V σ R k v z
  hits : ∀ k v z, R k v z → k < n → ∀ e t, U.Z.group (U.G.ix e) = σ → Scheme.side U.G e t = v →
    ∃ f, Scheme.side V.G f t = z ∧ Related U V v z t e f ∧
      R (k + 1) (Scheme.side U.G e (!t)) (Scheme.side V.G f (!t))

structure Survey (n : ℕ) : Prop where
  fwd : SurveySide U V σ R n
  bwd : SurveySide V U σ (flip R) n

variable {U V σ R} {n k : ℕ} {v : U.G.V} {z : V.G.V}

theorem Survey.symm (p : Survey U V σ R n) : Survey V U σ (flip R) n := ⟨p.bwd, p.fwd⟩

namespace SurveySide
variable (p : SurveySide U V σ R n)
include p

theorem group (j : Cell h) : U.Z.group j = V.Z.group j := by unfold Schedule.group; rw [p.mix]

theorem spread (hk : k + (h - a) ≤ n) :
    Forward U.groups U.Z.π.toEquiv σ (fun i => R (k + i))
      U.G.N V.G.N (fun v w => 8 * U.delay v w) (fun v w => 8 * V.delay v w) U.score V.score := by
  constructor
  · intro v x
    exact (U.Z.sizes v x).2.trans (by
      apply (div_le_iff₀ (by positivity)).mpr
      simp only [one_mul]
      exact one_le_pow₀ (by norm_num))
  · intro i v z hR hi x hx
    exact congrArg (·/B') (p.data (k + i) v z hR (by omega) x hx)
  · intro i v z hR hi t ht hd
    obtain ⟨hq, t', ht', he, hr⟩ := p.edges (k + i) v z hR (by omega) t ht (by omega)
    exact ⟨by omega, t', ht', congrArg (8*·) he, hr⟩

theorem matchBase (hk : k < n) (hR : R k v z) {c : CoreContact U.G.C} {c' : CoreContact V.G.C}
    {t : Bool} (he : unitEnds c t = v) (he' : unitEnds c' t = z)
    (hp : R (k + 1) (unitEnds c (!t)) (unitEnds c' (!t))) : Chart.Matches U.Z.base V.Z.base c c' := by
  intro b
  by_cases hb : b = t
  · rw [hb, he, he']
    exact p.base _ _ _ hR hk.le
  have : b = !t := by cases b <;> cases t <;> first | rfl | contradiction
  rw [this]
  exact p.base _ _ _ hp hk

theorem reserves (hk : k < n) (hR : R k v z) :
    U.chart.Reserves U.Z.capacity V.chart V.Z.capacity U.Z.base V.Z.base v z := by
  intro c t hc
  obtain ⟨c', hc', hp, he, hw, _⟩ := p.siblings _ _ _ hR hk c t hc
  exact ⟨c', hc', he, p.matchBase hk hR hc hc' hp, hw⟩

theorem contacts (hk : k < n) (hR : R k v z) :
    Contacts U.groups U.Z.π.toEquiv σ U.Z.base unitEnds U.amount U.Z.capacity
      V.Z.base unitEnds V.amount V.Z.capacity v z := by
  intro c t hc
  obtain ⟨c', hc', hp, _, hw, hs⟩ := p.siblings _ _ _ hR hk c t hc
  exact ⟨c', hc', (p.matchBase hk hR hc hc' hp).depth, hw, hs⟩

theorem failed (hk : k + (h - a) + 1 ≤ n) (hR : R k v z) {x : Cell h} (hx : U.Z.group x = σ) :
    U.Z.failed (U.Z.baseOf (v, x)) → V.Z.failed (V.Z.baseOf (z, x)) := by
  have hf := (p.spread (k := k) (by omega)).failed hR (U.Z.lo v) (p.base k v z hR (by omega))
    U.Z.depth V.Z.depth (p.contacts (by omega) hR) hx
  unfold Schedule.failed Schedule.baseOf
  rw [← p.mix]
  exact hf

end SurveySide

private theorem ancestor_pack {i j : ℕ} (hi : i ≤ h) (hj : j ≤ h) (e : i = j) (x : Cell h) :
    (⟨⟨i, by omega⟩, ancestor hi x⟩ : Schedule.Address h) = ⟨⟨j, by omega⟩, ancestor hj x⟩ := by cases e; rfl

namespace Survey
variable (p : Survey U V σ R n)
include p

theorem leaf (hk : k + (h - a) ≤ n) (hR : R k v z) {x : Cell h} (hx : U.Z.group x = σ) :
    (U.Z.leaf (v, x)).2 = (V.Z.leaf (z, x)).2 := by
  have hf := p.fwd.spread hk
  have hg := p.bwd.spread hk
  rw [← p.fwd.mix] at hg
  have hs := split_eq hf hg hR hR (U.Z.lo v) (p.fwd.base k v z hR (by omega)) x hx
  unfold Schedule.leaf leafSite Schedule.mark
  rw [← p.fwd.mix]
  exact ancestor_pack _ _ (depth_eq (U.Z.π x) hs) _

theorem good (hk : k + (h - a) + 2 ≤ n) {e : U.G.E} {f : V.G.E} {t : Bool} (he : U.G.ix e = V.G.ix f)
    (hR : R k (Scheme.side U.G e t) (Scheme.side V.G f t))
    (hh : R (k + 1) (Scheme.side U.G e (!t)) (Scheme.side V.G f (!t)))
    (hx : U.Z.group (U.G.ix e) = σ) : U.Z.good e ↔ V.Z.good f := by
  have hx' : V.Z.group (U.G.ix e) = σ := (p.fwd.group _).symm.trans hx
  have eq (b : Bool) : U.Z.failed (U.Z.baseOf ((demands U.G).point e b)) ↔
      V.Z.failed (V.Z.baseOf ((demands V.G).point f b)) := by
    have hm : ∃ m ≤ k + 1, R m (Scheme.side U.G e b) (Scheme.side V.G f b) := by
      by_cases hb : b = t
      · exact ⟨k, by omega, hb ▸ hR⟩
      have : b = !t := by cases b <;> cases t <;> first | rfl | contradiction
      exact ⟨k + 1, le_rfl, this ▸ hh⟩
    obtain ⟨m, hm, hr⟩ := hm
    have hh' := p.fwd.failed (k := m) (by omega) hr hx
    have hh'' := p.bwd.failed (k := m) (by omega) hr hx'
    have key {U : Setup S h u a Δ D Y w B'} (e : U.G.E) :
        (demands U.G).point e b = (Scheme.side U.G e b, U.G.ix e) := Prod.ext (point_side e b) rfl
    rw [key, key, ← he]
    exact ⟨hh', hh''⟩
  exact forall_congr' fun t => not_congr (eq t)

theorem units (hk : k + (h - a) + 2 ≤ n) (hR : R k v z) : Maps U V σ v z := by
  intro e t good hx hv
  obtain ⟨f, hz, r, hr⟩ := p.fwd.hits _ _ _ hR (by omega) e t hx hv
  refine ⟨f, ?_, hz, r⟩
  apply (p.good hk r.ix _ hr hx).mp good
  rw [hv, hz]
  exact hR

theorem agree (hk : k + (h - a) + 2 ≤ n) (hR : R k v z) : Agree U V σ v z :=
  ⟨p.fwd.mix, fun _ hx => p.leaf (by omega) hR hx, p.fwd.data _ _ _ hR (by omega),
    p.fwd.reserves (by omega) hR, p.bwd.reserves (by omega) hR, p.units hk hR, p.symm.units hk hR⟩

end Survey
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' : ℝ}
  (U V : Setup S h u a Δ D Y w B') (σ : Cell a) (R : Relation U V) (n : ℕ)

structure Region : Prop extends Survey U V σ R n where
  widen : ∀ {k j v z}, k ≤ j → R k v z → R j v z
  same : ∀ {v z v' z'}, R n v z → R n v' z' → (v = v' ↔ z = z')
  labels : ∀ {k v z v' z'}, k < n → R k v z → R n v' z' →
    U.chart.label v v' = V.chart.label z z'

variable {U V σ R n}

theorem Region.symm (p : Region U V σ R n) : Region V U σ (flip R) n :=
  ⟨p.toSurvey.symm, fun h r => p.widen h r, fun r s => (p.same r s).symm,
    fun h r s => (p.labels h r s).symm⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Filter

structure Scales (C k h I N r l b d D B : ℕ) : Prop where
  pos : 0 < r
  labels : r ^ k ≤ l
  tape : l + b + N / 4 ≤ N
  literal : 1024 * l ≤ N
  links : 64 * (3 * r) ^ 2 ≤ N
  cover : 3 * r ≤ B * d
  copies : B * d ≤ 4 * r
  degree : (D + 1) * (r ^ k) ^ 4 ≤ C * N * d
  padding : (r ^ k) ^ 2 * 2 ^ k * h ≤ C * N * d
  broadcast : Nat.clog 2 k + r ^ 3 * I * Nat.clog 2 (52 * C * N * r + 1) + 1 ≤ b

private theorem batch_size (d r : ℕ) (hd : 1 ≤ d) (hr : d ^ 2 ≤ r) :
    3 * r ≤ ((3 * r + d - 1) / d) * d ∧ ((3 * r + d - 1) / d) * d ≤ 4 * r := by
  have := (Nat.le_pow (by decide : 0 < 2)).trans hr
  have hm := Nat.mod_lt (3 * r + d - 1) hd
  have he := Nat.mod_add_div (3 * r + d - 1) d
  rw [Nat.mul_comm d] at he
  omega

private theorem scale_bounds {C k h I N r d D : ℕ} (hc : 4 ≤ C) (hk : 2 ≤ k)
    (hr : 6144 ≤ r) (hp : r ^ (8 * k) ≤ N) (hpad : 2 ^ k * h ≤ r)
    (hi : I ≤ r) (hk' : Nat.clog 2 k ≤ r) (hrep : Nat.clog 2 (52 * C * N * r + 1) ≤ r)
    (hd : 1 ≤ d) (hd' : d ^ 2 ≤ r) (hD : D ^ 2 ≤ N) :
    Scales C k h I N r (N / 2048) (N / 2048) d D ((3 * r + d - 1) / d) := by
  have pow_bound (j : ℕ) (hj : j ≤ 8 * k) : r ^ j ≤ N :=
    (Nat.pow_le_pow_right (by omega) hj).trans hp
  have hCN : 2 * N ≤ C * N * d := by
    exact (Nat.mul_le_mul_right N (by omega : 2 ≤ C)).trans (Nat.le_mul_of_pos_right _ hd)
  obtain ⟨hlo, hhi⟩ := batch_size d r hd hd'
  refine ⟨by omega, ?_, by omega, by omega, ?_, hlo, hhi, ?_, ?_, ?_⟩
  · apply (Nat.le_div_iff_mul_le (by decide)).mpr
    calc
      _ ≤ r ^ k * r := Nat.mul_le_mul_left _ (by omega)
      _ ≤ N := by rw [← pow_succ]; exact pow_bound _ (by omega)
  · calc
      _ = r ^ 2 * 576 := by ring
      _ ≤ r ^ 2 * r := Nat.mul_le_mul_left _ (by omega)
      _ ≤ N := pow_bound 3 (by omega)
  · let p := (r ^ k) ^ 4
    have hs : p ^ 2 ≤ N := by
      unfold p
      rw [← pow_mul, ← pow_mul]
      exact pow_bound _ (by omega)
    have hv : D * p ≤ N := by
      rcases le_total D p with h | h
      · exact (Nat.mul_le_mul_right p h).trans (by rwa [pow_two] at hs)
      · exact (Nat.mul_le_mul_left D h).trans (by rwa [pow_two] at hD)
    change (D + 1) * p ≤ _
    rw [Nat.add_mul, one_mul]
    have := (Nat.le_pow (by decide : 0 < 2)).trans hs
    omega
  · calc
      _ ≤ (r ^ k) ^ 2 * r := by rw [mul_assoc]; exact Nat.mul_le_mul_left _ hpad
      _ ≤ N := by rw [← pow_mul, ← pow_succ]; exact pow_bound _ (by omega)
      _ ≤ C * N * d := by omega
  · have hfive : r ≤ r ^ 5 := Nat.le_pow (by decide)
    have hb : Nat.clog 2 k + r ^ 3 * I * Nat.clog 2 (52 * C * N * r + 1) + 1 ≤ 3 * r ^ 5 := by
      have : r ^ 3 * I * Nat.clog 2 (52 * C * N * r + 1) ≤ r ^ 5 :=
        Nat.mul_le_mul (Nat.mul_le_mul_left _ hi) hrep
      omega
    apply (Nat.le_div_iff_mul_le (by decide)).mpr
    calc
      _ ≤ (3 * r ^ 5) * 2048 := Nat.mul_le_mul_right _ hb
      _ = r ^ 5 * 6144 := by ring
      _ ≤ r ^ 5 * r := Nat.mul_le_mul_left _ hr
      _ ≤ N := pow_bound 6 (by omega)

private theorem square_exp (m : ℕ) (hm : 4 ≤ m) : m ^ 2 ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih => rw [pow_succ 2]; nlinarith

private theorem small_batch {d w K m : ℕ} (hk : 0 < K) (hw : w ≤ 2 * K * m)
    (hd : (d : ℝ) ≤ ((2 : ℝ) ^ w) ^ (1 / (4 * (K : ℝ)))) : d ^ 2 ≤ 2 ^ m := by
  have hk' : 0 < (K : ℝ) := by exact_mod_cast hk
  have he : (w : ℝ) * (1 / (4 * (K : ℝ))) * 2 ≤ (m : ℝ) := by
    rw [show (w : ℝ) * (1 / (4 * (K : ℝ))) * 2 = w / (2 * (K : ℝ)) by ring,
      div_le_iff₀ (by positivity)]
    rw [mul_comm]
    exact_mod_cast hw
  have h : (d : ℝ) ^ 2 ≤ (2 : ℝ) ^ m := calc
    _ ≤ (((2 : ℝ) ^ w) ^ (1 / (4 * (K : ℝ)))) ^ 2 := by gcongr
    _ = (2 : ℝ) ^ ((w : ℝ) * (1 / (4 * (K : ℝ))) * 2) := by
      rw [← Real.rpow_natCast_mul (by positivity), ← Real.rpow_mul_natCast (by positivity)]
      rfl
    _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) he
  exact_mod_cast h

theorem scales (C k h I : ℕ) (hc : 4 ≤ C) (hk : 2 ≤ k) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ w : ℕ in atTop,
      let N : ℕ := 2 ^ w
      let r := 2 ^ (w / (16 * k))
      let l := N / 2048
      (∀ d : ℕ, (d : ℝ) ≤ (N : ℝ) ^ δ → d ^ 2 ≤ r) ∧
      (∀ d D : ℕ, 1 ≤ d → d ^ 2 ≤ r → D ^ 2 ≤ N →
        Scales C k h I N r l l d D ((3 * r + d - 1) / d)) := by
  let K := 16 * k
  have hK : 0 < K := by omega
  let T := 6144 + 2 ^ k * h + I + Nat.clog 2 k + 52 * C + 6 * K
  refine ⟨1 / (4 * (K : ℝ)), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (T * K)] with w hw
  intro N r l
  let m := w / K
  have hm : T ≤ m := (Nat.le_div_iff_mul_le hK).mpr hw
  have hm' : 4 ≤ m := by omega
  have hw' : w ≤ 2 * K * m := by
    have he := Nat.mod_add_div w K
    have hd := Nat.mod_lt w hK
    change w % K + K * m = w at he
    have := Nat.le_mul_of_pos_right K (by omega : 0 < m)
    rw [mul_assoc]
    omega
  constructor
  · intro d hd
    apply small_batch hK hw'
    simpa only [N, Nat.cast_pow, Nat.cast_ofNat] using hd
  · have hr : m ^ 2 ≤ r := square_exp m hm'
    have hmr := (Nat.le_pow (by decide : 0 < 2)).trans hr
    have hp : r ^ (8 * k) ≤ N := by
      change (2 ^ m) ^ (8 * k) ≤ 2 ^ w
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide)
        ((Nat.mul_le_mul_left m (by omega : 8 * k ≤ K)).trans (Nat.div_mul_le_self w K))
    have hrN := (Nat.le_pow (by omega : 0 < 8 * k)).trans hp
    have hw3 : 3 * w ≤ r := calc
      _ ≤ 3 * (2 * K * m) := Nat.mul_le_mul_left _ hw'
      _ = (6 * K) * m := by ring
      _ ≤ m * m := Nat.mul_le_mul_right m (by omega)
      _ ≤ _ := by rwa [← pow_two]
    have hrep : Nat.clog 2 (52 * C * N * r + 1) ≤ 3 * w := by
      apply Nat.clog_le_of_le_pow
      rw [mul_comm 3, pow_mul]
      change _ ≤ N ^ 3
      have hz : 1 ≤ N * r := Nat.mul_pos (by omega) (by omega)
      calc
        _ ≤ 52 * C * N * r + N * r := Nat.add_le_add_left hz _
        _ = (52 * C + 1) * N * r := by ring
        _ ≤ N * N * N := by gcongr; omega
        _ = _ := by ring
    intro d D hd hd' hD
    exact scale_bounds hc hk (by omega) hp (by omega) (by omega) (by omega)
      (hrep.trans hw3) hd hd' hD

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

variable {N l b r n : ℕ}

theorem exterior (hr : 0 < r) (hl : r ^ n ≤ l) (hs : l + b + N / 4 ≤ N) :
    ∃ fa : Machine.Ports N l b → Label n r,
      (∀ g, multiplicity fa g * r ^ n ≤ 4 * N) ∧
      (∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have bal (k : ℕ) : ∃ f : Fin k → Label n r, ∀ z, multiplicity f z * r ^ n ≤ k + r ^ n := by
    simpa [Label] using (even_labels (A := Fin k) (Z := Label n r))
  obtain ⟨x, hx⟩ := bal l
  obtain ⟨y, hy⟩ := bal b
  obtain ⟨z, hz⟩ := bal (N / 4)
  refine ⟨Sum.elim x (Sum.elim y z), ?_, fun i g => (project_bound x hx i g).trans (by omega)⟩
  intro g
  rw [multiplicity_elim, multiplicity_elim, add_mul, add_mul]
  have := hx g
  have := hy g
  have := hz g
  omega

theorem exterior_copies (fa : Machine.Ports N l b → Label n r)
    (hfa : ∀ g, multiplicity fa g * r ^ n ≤ 4 * N) (d : ℕ) (g : Label n r) :
    multiplicity (fun s : slots (copies (Machine.tape N l b) d) =>
      fa (Machine.address N l b (port (Machine.tape N l b) d s).2)) g * r ^ n ≤ 4 * N * d := by
  let e := (port (Machine.tape N l b) d).trans
    ((Equiv.refl _).prodCongr (Machine.address N l b))
  have he : multiplicity (fun s => fa (e s).2) g ≤ d * multiplicity fa g := by
    let f : {s // fa (e s).2 = g} → Fin d × {p // fa p = g} :=
      fun s => ((e s.1).1, ⟨(e s.1).2, s.2⟩)
    have hf : Function.Injective f := by
      intro x y h
      apply Subtype.ext
      apply e.injective
      exact congrArg (fun p => (p.1, p.2.1)) h
    simpa only [multiplicity, Fintype.card_prod, Fintype.card_fin] using
      Fintype.card_le_of_injective f hf
  calc
    _ ≤ d * multiplicity fa g * r ^ n := Nat.mul_le_mul_right _ he
    _ ≤ 4 * N * d := by rw [mul_assoc, mul_comm d]; exact Nat.mul_le_mul_right _ (hfa g)

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

variable {F : Type} [Field F] {n h d r N l b : ℕ}
  (A : Expansion F n h) (hn : 2 ≤ n) (R : A.Report r d)

theorem Expansion.owner_coordinate (u : Worker r) :
    ∃ (i : Fin n) (g : Fin r), ∀ z, A.owner hn N R z = u → z i = g := by
  cases u with
  | home g =>
    refine ⟨R.1, g, ?_⟩
    intro z h
    unfold Expansion.owner at h
    split_ifs at h
    exact Worker.home.inj h
  | station g =>
    refine ⟨other hn R.1, g, ?_⟩
    intro z h
    unfold Expansion.owner at h
    split_ifs at h
    exact Worker.station.inj h
  | packet g =>
    refine ⟨R.1, g, ?_⟩
    intro z h
    unfold Expansion.owner at h
    split_ifs at h

theorem Pin.budget (fa : Machine.Ports N l b → Label n r)
    (hf : ∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l)
    (hl : 1024 * l ≤ N) (u : Worker r) :
    let f := A.owner hn N R ∘ fa
    128 * Fintype.card {e : Pin N l b r //
      Pin.src f e ≠ Pin.dst f e ∧ (Pin.src f e = u ∨ Pin.dst f e = u)} ≤ N := by
  classical
  intro f
  obtain ⟨i, g, hg⟩ := A.owner_coordinate (N := N) hn R u
  let E := {e : Pin N l b r // Pin.src f e ≠ Pin.dst f e ∧ (Pin.src f e = u ∨ Pin.dst f e = u)}
  let T := Fin l ⊕ (Fin (3 * r) × {t : Fin l // fa (.inl t) i = g})
  let pin : T → Pin N l b r :=
    Sum.elim (fun t => .inl (Worker.index r u, t)) (fun x => .inl (x.1, x.2.val))
  have cover (e : E) : ∃ t, pin t = e.val := by
    rcases e with ⟨⟨v, t⟩|e, hn', he⟩
    · rcases he with h | h
      · exact ⟨.inl t, by simp [pin, ← h, Pin.src]⟩
      · exact ⟨.inr (v, ⟨t, hg _ h⟩), rfl⟩
    · exact (hn' rfl).elim
  choose pick hp using cover
  have hi : Function.Injective pick :=
    fun x y h => Subtype.ext ((hp x).symm.trans ((congrArg pin h).trans (hp y)))
  have he := Fintype.card_le_of_injective pick hi
  have hT : Fintype.card T ≤ 7 * l := by
    simp only [T, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    have hh : Fintype.card {t : Fin l // fa (.inl t) i = g} * r ≤ 2 * l := hf i g
    rw [mul_assoc, mul_comm r]
    omega
  change 128 * Fintype.card E ≤ N
  omega

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

private def binary (n : ℕ) : Fin n ↪ (Fin (Nat.clog 2 n) → Bool) where
  toFun := fun x i => x.val.testBit i
  inj' := by
    intro x y h
    apply Fin.ext
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < Nat.clog 2 n
    · exact congrFun h ⟨i, hi⟩
    · have hm : n ≤ 2 ^ i := (Nat.le_pow_clog (by decide : 1 < 2) n).trans
        (Nat.pow_le_pow_right (by decide) (le_of_not_gt hi))
      rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hm), Nat.testBit_lt_two_pow (y.isLt.trans_le hm)]

variable {F : Type} [Field F] {n h : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (N r d : ℕ)

private abbrev Count (n r d : ℕ) := Fintype.card (Packet n r d) + 1

abbrev CountBit := (Class r × A.I) × Fin (Nat.clog 2 (Fintype.card (Packet n r d) + 1))

def countBits {r d : ℕ} (R : A.Report r d) (j : A.CountBit r d) : Bool :=
  (R.2 j.1).val.testBit j.2.val

abbrev Cell := Unit ⊕ Fin (Nat.clog 2 n) ⊕ A.CountBit r d

private def fields : Option (A.Accepted (r := r) (d := d) hn (A.budget hn N)) → A.Cell r d → Bool
  | none, _ => false
  | some _, .inl _ => true
  | some R, .inr (.inl i) => binary n R.1.1 i
  | some R, .inr (.inr (z, i)) => binary (Count n r d) (R.1.2 z) i

private theorem fields_injective : Function.Injective (A.fields hn N r d) := by
  intro x y he
  have hf := congrFun he (.inl ())
  cases x <;> cases y
  · rfl
  · exact (Bool.false_ne_true hf).elim
  · exact (Bool.false_ne_true hf.symm).elim
  · apply congrArg some
    apply Subtype.ext
    apply Prod.ext
    · exact (binary n).injective (funext fun i => congrFun he (.inr (.inl i)))
    · funext z
      exact (binary (Count n r d)).injective (funext fun i => congrFun he (.inr (.inr (z, i))))

variable (b : ℕ)
  (hb : Nat.clog 2 n + r ^ 3 * Fintype.card A.I *
    Nat.clog 2 (Fintype.card (Packet n r d) + 1) + 1 ≤ b)

def reportPort : A.Cell r d ↪ Fin b := by
  let e := Fintype.equivFin A.I
  letI : LinearOrder A.I := LinearOrder.lift' e e.injective
  let Z := Lex (Lex (Fin r × Lex (Fin r × Fin r)) × A.I)
  letI : LinearOrder (A.Cell r d) := inferInstanceAs
    (LinearOrder (Lex (Unit ⊕ Lex (Fin (Nat.clog 2 n) ⊕ Lex (Z × Fin (Nat.clog 2 (Count n r d)))))))
  have hc : Fintype.card (A.Cell r d) ≤ b := by
    have hr : Fintype.card (Class r) = r ^ 3 := by simp [Class]; ring
    rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, hr]
    simp only [Fintype.card_unit, Fintype.card_fin]
    omega
  exact (Fintype.orderIsoFinOfCardEq (A.Cell r d) rfl).toEquiv.symm.toEmbedding.trans (Fin.castLEEmb hc)

def encodeReport : Option (A.Accepted (r := r) (d := d) hn (A.budget hn N)) ↪ (Fin b → Bool) := by
  let idx := A.reportPort r d b hb
  refine ⟨fun R => Function.extend idx (A.fields hn N r d R) (fun _ => false), ?_⟩
  intro R R' he
  apply A.fields_injective hn N r d
  funext i
  exact ((idx.injective.extend_apply _ _ i).symm.trans (congrFun he (idx i))).trans
    (idx.injective.extend_apply _ _ i)

private theorem encodeReport_at (R) (i : A.Cell r d) :
    A.encodeReport hn N r d b hb R (A.reportPort r d b hb i) = A.fields hn N r d R i :=
  (A.reportPort r d b hb).injective.extend_apply (A.fields hn N r d R) (fun _ => false) i

theorem encodeReport_pad (R) (i : Fin b) (hi : i ∉ Set.range (A.reportPort r d b hb)) :
    A.encodeReport hn N r d b hb R i = false :=
  Function.extend_apply' (A.fields hn N r d R) (fun _ => false) i hi

@[simp] theorem encodeReport_none (i : Fin b) : A.encodeReport hn N r d b hb none i = false := by
  by_cases hi : i ∈ Set.range (A.reportPort r d b hb)
  · obtain ⟨j, rfl⟩ := hi
    exact A.encodeReport_at hn N r d b hb none j
  · exact A.encodeReport_pad hn N r d b hb none i hi

variable (R : A.Accepted (r := r) (d := d) hn (A.budget hn N))

@[simp] theorem encodeReport_flag :
    A.encodeReport hn N r d b hb (some R) (A.reportPort r d b hb (.inl ())) = true :=
  A.encodeReport_at hn N r d b hb (some R) (.inl ())

@[simp] theorem encodeReport_cut (i : Fin (Nat.clog 2 n)) :
    A.encodeReport hn N r d b hb (some R) (A.reportPort r d b hb (.inr (.inl i))) =
      R.val.1.val.testBit i.val :=
  A.encodeReport_at hn N r d b hb (some R) (.inr (.inl i))

@[simp] theorem encodeReport_count (j : A.CountBit r d) :
    A.encodeReport hn N r d b hb (some R) (A.reportPort r d b hb (.inr (.inr j))) =
      A.countBits R.val j :=
  A.encodeReport_at hn N r d b hb (some R) (.inr (.inr j))

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme

variable {F : Type} [Field F] {N l b n h d B r : ℕ}
  {A : Expansion F n h} {hn : 2 ≤ n} {G : MachineDiagram F N l b d}
  (S : Scheme A hn G r B)

abbrev encodeReport
    (hb : Nat.clog 2 n + r ^ 3 * Fintype.card A.I *
      Nat.clog 2 (Fintype.card (Packet n r (B * S.layout.d)) + 1) + 1 ≤ b) :
    Option S.Report ↪ (Fin b → Bool) :=
  A.encodeReport hn N r (B * S.layout.d) b hb

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

open Machine
variable {F : Type} [Field F] {N l b n h d B r C D : ℕ}

theorem prepare (A : Expansion F n h) (hn : 2 ≤ n) (hh : 0 < h) (hr : 0 < r) (hC : 4 ≤ C)
    (hA : ∀ d', Fintype.card (Position n r d' h) ≤ 52 * C * r * N →
      ∀ (s : Packet n r d' → A.I) (u : Worker r), 128 * ∑ p, (A.plan hn N s).slotsAt h u p ≤ N)
    (fa : Ports N l b → Label n r) (hfa : ∀ g, multiplicity fa g * r ^ n ≤ 4 * N)
    (hlit : ∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l)
    (hl : 1024 * l ≤ N) (hlink : 64 * (3 * r) ^ 2 ≤ N) (hB : B * d ≤ 4 * r)
    (G : MachineDiagram F N l b d) (hc : G.cost ≤ C * N * d) (hd : ∀ v, G.arity v ≤ D)
    (hsize : (D + 1) * (r ^ n) ^ 4 ≤ C * N * d) (hpad : (r ^ n) ^ 2 * 2 ^ n * h ≤ C * N * d) :
    ∃ S : Scheme A hn G r B, S.colors = fa ∧
      S.layout.d = rounds n r h (12 * (C * N * d)) ∧
      Fintype.card (Position n r S.layout.d h) ≤ 13 * C * N * d ∧
      ∀ z, multiplicity S.layout.color z * r ^ n ≤ 16 * C * N * d := by
  let f := fun s => fa (address N l b (port (tape N l b) d s).2)
  let g : slots (copies .unit d) → Label n r := fun s => (port .unit d s).2.elim
  have hf (z) : multiplicity f z * r ^ n ≤ C * N * d :=
    (exterior_copies fa hfa d z).trans (by gcongr)
  have hg (z) : multiplicity g z * r ^ n ≤ C * N * d := by
    have : IsEmpty (slots (copies .unit d)) := ⟨fun s => (port .unit d s).2.elim⟩
    simp [multiplicity]
  obtain ⟨L, heq, hpos, hf', _, hv⟩ := layout G f g hc hd hr hh hf hg hsize hpad
  have hall : Fintype.card (Position n r (B * L.d) h) ≤ 52 * C * r * N := by
    calc
      _ = B * Fintype.card (Position n r L.d h) := by
        simp only [Position, Packet, Fintype.card_prod, Fintype.card_fin]
        ring
      _ ≤ B * (13 * (C * N * d)) := Nat.mul_le_mul_left B hpos
      _ = 13 * C * N * (B * d) := by ring
      _ ≤ 13 * C * N * (4 * r) := Nat.mul_le_mul_left _ hB
      _ = _ := by ring
  let S : Scheme A hn G r B :=
    ⟨hlink, L, fa, hf', fun s => A.report_budget hn N s (hA _ hall s),
      fun R u => Pin.budget A hn R fa hlit hl u⟩
  exact ⟨S, rfl, heq, by simpa only [S, mul_assoc] using hpos,
    fun z => by simpa only [S, mul_assoc] using hv z⟩

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme

open Classical Machine
variable {F : Type} [Field F] {N l b n h d B r : ℕ} {A : Expansion F n h}
  {hn : 2 ≤ n} {G : MachineDiagram F N l b d} (S : Scheme A hn G r B)
  (pad : Val (tape N l b)) (U : Val (tape N l b) → Val .unit → F)

def Programs (code : Option S.Report ↪ (Fin b → Bool)) : Prop :=
  ∃ serial : (R : S.Report) → S.Serial R, ∀ i : Fin (3 * r), ∃ ξ : Fin l → Bool,
    ∀ z y, U (feed ξ z y) () = branch code (fun R => S.simulate pad R (serial R) i ξ) z y

theorem diagonal (code : Option S.Report ↪ (Fin b → Bool))
    (hr : 0 < r) (hR : 3 * r ≤ B * d) (hx : U pad () = 1)
    (hU : S.Programs pad U code) : G.eval ≠ power U d := by
  intro hG
  obtain ⟨serial, hprog⟩ := hU
  choose ξ hξ using hprog
  have h := S.replay pad ξ U serial hR hx hG
  unfold scalar at h
  simp_rw [hξ] at h
  rw [branch_sum (by omega : 0 < 3 * r) code
    (fun i R => S.simulate pad R (serial R) i (ξ i))] at h
  exact one_ne_zero (add_eq_right.mp h)

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Scheme
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Filter

variable {F : Type} [Field F] {L : Set (Table F)}

theorem join {x y : Wire} {U : Val x → Val y → F} {t d m D : ℕ}
    (h : Wide F D L (copies (copies x t) d) (copies (copies y t) d) (power (power U t) d) m) :
    Wide F D L (copies x (t * d)) (copies y (t * d)) (power U (t * d)) m := by
  obtain ⟨f, hf, ef⟩ := (Rewire.joinCopies x t d).inverse
  obtain ⟨g, hg, eg⟩ := (Rewire.joinCopies y t d).inverse
  have he : (fun a b => power (power U t) d (f a) (g b)) = power U (t * d) := by
    funext a b
    rw [← power_join, (ef _ a).mpr rfl, (eg _ b).mpr rfl]
  exact he ▸ (h.pre hf).post hg

private theorem large {α : ℝ} (hα : 0 < α) (k : ℕ) :
    ∀ᶠ w : ℕ in atTop, 2 ≤ w ∧ 3 ≤ (w : ℝ) ^ (α / 4) ∧
      (w : ℝ) ^ ((k : ℝ) + 1) ≤ ((2 ^ w : ℕ) : ℝ) ^ (1 / 40 : ℝ) := by
  have ht : Tendsto (fun w : ℕ => (w : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have he := isLittleO_rpow_exp_pos_mul_atTop ((k : ℝ) + 1) (by positivity : 0 < Real.log 2 / 40)
  filter_upwards [eventually_ge_atTop 2, ((tendsto_rpow_atTop (by positivity : 0 < α / 4)).comp ht).eventually_ge_atTop 3,
    ht.eventually he.eventuallyLE] with w hw hb he'
  refine ⟨hw, hb, ?_⟩
  calc
    _ ≤ Real.exp (Real.log 2 / 40 * w) := by
      simpa only [Real.norm_of_nonneg (by positivity : 0 ≤ (w : ℝ) ^ ((k : ℝ) + 1)),
        Real.norm_of_nonneg (Real.exp_nonneg _)] using he'
    _ = _ := by
      rw [Nat.cast_pow, Nat.cast_ofNat, Real.rpow_def_of_pos (by positivity), Real.log_pow]
      congr 1
      ring

private theorem absorb {w α x y : ℝ} (hw : 0 < w) (hx : 0 ≤ x)
    (hlarge : 3 ≤ w ^ (α / 4)) (hy : y ≤ x * w ^ (-α)) :
    x * w ^ (-α) + y * w ^ (α / 4) + y ≤ x * w ^ (-(α / 2)) := by
  calc
    _ ≤ x * w ^ (-α) + (x * w ^ (-α)) * w ^ (α / 4) + x * w ^ (-α) := by gcongr
    _ = x * w ^ (-α) * (2 + w ^ (α / 4)) := by ring
    _ ≤ x * w ^ (-α) * (w ^ (α / 4) * w ^ (α / 4)) := by gcongr; nlinarith
    _ = _ := by
      rw [mul_assoc, ← Real.rpow_add hw, ← Real.rpow_add hw]
      congr 2
      ring

theorem hard_of_resists (hr : Resists F L) (hd : Descent F L) : Tagged.Hard F := by
  by_contra bad
  obtain ⟨C, hC, α, hα, step⟩ := hd bad
  obtain ⟨k, δ, hδ, resist⟩ := hr (2 * C) (by omega)
  let b := α / 2
  have hb : 0 < b := half_pos hα
  obtain ⟨J, hJ⟩ := exists_nat_gt (((k : ℝ) + 1) / b)
  have hstop : (k : ℝ) + 1 < J * b := (div_lt_iff₀ hb).mp hJ
  have hJpos : 0 < (J : ℝ) := lt_trans (by positivity) hJ
  let κ := min δ (1 / 40 : ℝ) / J
  have hκ : 0 < κ := by unfold κ; positivity
  obtain ⟨w, hstep, ⟨hw, hlarge, hexp⟩, a, U, v, ha, hv, hcost, hard⟩ :=
    ((step κ hκ).and_eventually ((large hα k).and resist)).exists
  let N : ℕ := 2 ^ w
  have hw₁ : 1 < (w : ℝ) := by exact_mod_cast (by omega : 1 < w)
  have hN : 1 ≤ (N : ℝ) := by exact_mod_cast (one_le_pow₀ (by decide : 1 ≤ 2) : 1 ≤ 2 ^ w)
  have hN₀ : 0 < (N : ℝ) := zero_lt_one.trans_le hN
  have budget {j : ℕ} (hj : j ≤ J) : (j : ℝ) * κ ≤ min δ (1 / 40 : ℝ) := by
    calc
      _ ≤ (J : ℝ) * κ := by gcongr
      _ = _ := by unfold κ; field_simp
  have iterate (j : ℕ) (hj : j ≤ J) :
      ∃ t u : ℕ, 1 ≤ t ∧ (t : ℝ) ≤ (N : ℝ) ^ ((j : ℝ) * κ) ∧
        Net F (copies a t) (copies .unit t) (power U t) u ∧
        (u : ℝ) + t * (N : ℝ) ≤ t * N * (w : ℝ) ^ ((k : ℝ) + 1 - j * b) := by
    induction j with
    | zero =>
      refine ⟨1, v, le_rfl, by simp, by simpa only [one_mul] using hv.power 1, ?_⟩
      have h : v + N ≤ N * w ^ (k + 1) := by
        calc
          _ ≤ N * w ^ k + N * 1 := by rw [mul_one]; exact Nat.add_le_add_right hcost _
          _ ≤ _ := by
            rw [← mul_add, pow_succ]
            gcongr
            nlinarith [Nat.one_le_pow k w (by omega)]
      simp only [Nat.cast_one, Nat.cast_zero, one_mul, zero_mul, sub_zero,
        ← Nat.cast_add_one, Real.rpow_natCast]
      exact_mod_cast h
    | succ j ih =>
      obtain ⟨t, u, ht, ht', hnet, hu⟩ := ih (by omega)
      let M := u + t * N
      let e := wd (copies a t) + wd (copies .unit t)
      have he : e ≤ t * N := by
        simp only [e, wd_copies, wd, Nat.mul_zero, Nat.add_zero]
        exact Nat.mul_le_mul_left t ha
      have hM : (M : ℝ) ≤ t * N * (w : ℝ) ^ ((k : ℝ) + 1 - j * b) := by simpa only [M, Nat.cast_add, Nat.cast_mul]
      have ht₀ := ht'.trans (Real.rpow_le_rpow_of_exponent_le hN
        ((budget (j := j) (by omega)).trans (min_le_right _ _)))
      have hsize : (M : ℝ) ≤ (N : ℝ) ^ (21 / 20 : ℝ) := by
        calc
          _ ≤ _ := hM
          _ ≤ (N : ℝ) ^ (1 / 40 : ℝ) * N * (N : ℝ) ^ (1 / 40 : ℝ) := by
            gcongr
            exact (Real.rpow_le_rpow_of_exponent_le hw₁.le (sub_le_self _ (by positivity))).trans hexp
          _ = _ := by
            rw [show (21 / 20 : ℝ) = 1 / 40 + 1 + 1 / 40 by norm_num,
              Real.rpow_add hN₀, Real.rpow_add hN₀, Real.rpow_one]
      have copies_le {d : ℕ} (hd : (d : ℝ) ≤ (N : ℝ) ^ κ) :
          ((t * d : ℕ) : ℝ) ≤ (N : ℝ) ^ ((j.succ : ℝ) * κ) := by
        rw [Nat.cast_mul, Nat.cast_succ, add_mul, one_mul, Real.rpow_add hN₀]
        exact mul_le_mul ht' hd (by positivity) (by positivity)
      obtain ⟨htri, hwide⟩ := hstep _ _ _ _ M hnet (by omega)
        ((Nat.le_mul_of_pos_left N ht).trans (Nat.le_add_left _ _)) hsize
      have he' : (e : ℝ) ≤ t * (N : ℝ) := by exact_mod_cast he
      have hl : (t : ℝ) * N ≤ M * (w : ℝ) ^ (-α) := by
        obtain ⟨d, D, m, hd, hdk, hD, hwide, hm⟩ := hwide
        have hc := (copies_le hdk).trans
          (Real.rpow_le_rpow_of_exponent_le hN ((budget hj).trans (min_le_left _ _)))
        have hlow := hard (t * d) D m (Nat.mul_pos ht hd) hc hD (join hwide)
        have hlo : 2 * (C : ℝ) * N * (t * (d : ℝ)) < m := by exact_mod_cast hlow
        have hc' : 0 < (C : ℝ) * d := by positivity
        have h : 2 * ((t : ℝ) * N) < M * (w : ℝ) ^ (-α) + (e : ℝ) :=
          (mul_lt_mul_iff_right₀ hc').mp (by
            calc
              _ = 2 * (C : ℝ) * N * (t * (d : ℝ)) := by ring
              _ < _ := hlo.trans_le hm)
        linarith
      obtain ⟨d, m, hd, hdk, ⟨u', hnet', hm'⟩, hm⟩ := htri
      have hvm : (u' : ℝ) ≤ m := by exact_mod_cast (show u' ≤ m by omega)
      refine ⟨t * d, u', Nat.mul_pos ht hd, copies_le hdk,
        hnet'.rewire (.joinCopies a t d) (.joinCopies .unit t d) (power_join U t d), ?_⟩
      calc
        _ ≤ (d : ℝ) * (M * (w : ℝ) ^ (-α) + (e : ℝ) * (w : ℝ) ^ (α / 4)) + (t * d : ℕ) * (N : ℝ) := add_le_add_left (hvm.trans hm) _
        _ ≤ (d : ℝ) * (M * (w : ℝ) ^ (-α) + ((t : ℝ) * N) * (w : ℝ) ^ (α / 4) + (t : ℝ) * N) := by
          rw [Nat.cast_mul, mul_add (d : ℝ) _ ((t : ℝ) * N), mul_comm (t : ℝ) (d : ℝ), mul_assoc]
          gcongr
        _ ≤ (d : ℝ) * (M * (w : ℝ) ^ (-b)) := mul_le_mul_of_nonneg_left
          (absorb (by linarith) (by positivity) hlarge hl) (by positivity)
        _ ≤ (d : ℝ) * ((t * N * (w : ℝ) ^ ((k : ℝ) + 1 - j * b)) * (w : ℝ) ^ (-b)) := by gcongr
        _ = _ := by
          rw [Nat.cast_mul, Nat.cast_succ, show (k : ℝ) + 1 - (j + 1) * b =
            ((k : ℝ) + 1 - j * b) + -b by ring, Real.rpow_add (by linarith : 0 < (w : ℝ))]
          ring
  obtain ⟨t, u, ht, _, _, hu⟩ := iterate J le_rfl
  have hlt : (w : ℝ) ^ ((k : ℝ) + 1 - J * b) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hw₁ (by linarith)
  have := mul_lt_mul_of_pos_left hlt (by positivity : 0 < (t : ℝ) * N)
  linarith

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

variable {F : Type} [Field F] {D : ℕ} {L : Set (Table F)} {a b : Wire} {m d : ℕ}

private theorem repeat_wide {k : Val a → Val b → F} (h : Wide F D L a b k m) (e : ℕ) :
    Wide F D L (copies a e) (copies b e) (power k e) (e * m) := by
  induction e with
  | zero => rw [Nat.zero_mul]; exact .empty
  | succ e ih => rw [Nat.succ_mul, Nat.add_comm (e * m) m]; exact h.par ih

variable {U : Val a → Val .unit → F} (pad : Val a) (hp : U pad () = 1)

include hp in
private theorem trim (hD : 3 ≤ D) {s : ℕ} (hs : s ≤ d)
    (h : Wide F D L (copies a d) (copies .unit d) (power U d) m) :
    ∃ v ≤ m + 4 * d * wd a, Wide F D L (copies a s) (copies .unit s) (power U s) v := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hs
  let z := bundle a j (fun _ => pad)
  have hz : power U j z (unitCopies j) = 1 := by
    rw [← eq_unitCopies j (bundle .unit j (fun _ => ()))]
    unfold z
    rw [power_bundle]
    simp only [hp, Finset.prod_const_one]
  have p := ((Tagged.literal_net F _ z).par (DNet.id F (copies a s))).pre
    ((Rewire.unit' _).comp (.swap _ _))
  obtain ⟨n, hn, g⟩ := p.post (.appendCopies a j s)
  obtain ⟨v, hv, hg⟩ := g.includeWide (L := L) hD
  have out := (Rewire.copiesUnit s).comp (Rewire.unitCopies (s + j))
  refine ⟨v + m, ?_, ?_⟩
  · simp only [wd_copies] at hn
    ring_nf at hn ⊢
    omega
  · convert hg.comp (h.post out) using 1
    funext y r
    simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← eq_unitCopies _ (appendCopies .unit j s (unitCopies j, r)), power_append, hz, one_mul]

include hp in
theorem repeat_trim {N C e : ℕ} (hd : 1 ≤ d) (he : d ≤ 2 * e) (ha : wd a ≤ N)
    (h : Wide F D L (copies a d) (copies .unit d) (power U d) m) (hm : m ≤ C * N * d) :
    ∃ v ≤ (3 * C + 12) * N * e, Wide F (max D 3) L (copies a e) (copies .unit e) (power U e) v := by
  let k := e / d + 1
  have hcover : e ≤ d * k ∧ d * k ≤ 3 * e := by
    have := Nat.mod_lt e hd
    have := Nat.mod_add_div e d
    simp only [k, mul_add, mul_one]
    omega
  have hh := join (repeat_wide (h.mono (le_max_left D 3) (Set.Subset.refl _)) k)
  obtain ⟨v, hv, hnet⟩ := trim pad hp (le_max_right _ _) hcover.1 hh
  refine ⟨v, hv.trans ?_, hnet⟩
  calc
    _ ≤ k * (C * N * d) + 4 * (d * k) * N := by gcongr
    _ = (C + 4) * N * (d * k) := by ring
    _ ≤ (C + 4) * N * (3 * e) := Nat.mul_le_mul_left _ hcover.2
    _ = _ := by ring

theorem batch_floor (w n : ℕ) :
    let m := 2 ^ (w / (32 * n))
    let r := 2 ^ (w / (16 * n))
    0 < m ∧ m ^ 2 ≤ r ∧ ∀ d : ℕ, d ^ 2 ≤ r → d ≤ 2 * m := by
  have h : w / (32 * n) = w / (16 * n) / 2 := by
    rw [Nat.div_div_eq_div_mul, show 16 * n * 2 = 32 * n by ring]
  rw [h]
  generalize w / (16 * n) = j
  intro m r
  refine ⟨by unfold m; positivity, ?_, ?_⟩
  · unfold m r
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  · have hr : r ≤ 2 * m ^ 2 := by
      unfold m r
      rw [← pow_mul, ← pow_succ']
      exact Nat.pow_le_pow_right (by decide) (by omega)
    intro d hd
    nlinarith

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal
open Filter Machine

variable {F : Type} [Field F] {n h r d N l B : ℕ} {A : Expansion F n h}
  {hn : 2 ≤ n} {G : MachineDiagram F N l l d}

def Scheme.compact (S : Scheme A hn G r B) (C : ℕ) :=
  Fintype.card (Position n r S.layout.d h) ≤ 13 * C * N * d ∧
    ∀ z, multiplicity S.layout.color z * r ^ n ≤ 16 * C * N * d

def Scheme.fits (S : Scheme A hn G r B) :=
  Nat.clog 2 n + r ^ 3 * Fintype.card A.I * Nat.clog 2 (Fintype.card (Packet n r (B * S.layout.d)) + 1)
    + 1 ≤ l

theorem Scheme.fits_of_compact (S : Scheme A hn G r B) {C D : ℕ} (hh : 0 < h)
    (scale : Scales C n h (Fintype.card A.I) N r l l d D B) (hc : S.compact C) :
    S.fits := by
  have hp : Fintype.card (Packet n r (B * S.layout.d)) ≤ 52 * C * N * r := by
    calc
      _ = B * Fintype.card (Packet n r S.layout.d) := by
        simp only [Packet, Fintype.card_prod, Fintype.card_fin]; ring
      _ ≤ B * Fintype.card (Position n r S.layout.d h) := by
        gcongr
        rw [Fintype.card_prod (Packet n r S.layout.d)]
        have : Nonempty (Fin h) := ⟨⟨0, hh⟩⟩
        exact Nat.le_mul_of_pos_right _ Fintype.card_pos
      _ ≤ B * (13 * C * N * d) := Nat.mul_le_mul_left _ hc.1
      _ = 13 * C * N * (B * d) := by ring
      _ ≤ 13 * C * N * (4 * r) := Nat.mul_le_mul_left _ scale.copies
      _ = _ := by ring
  refine le_trans ?_ scale.broadcast
  gcongr

def Implements (L : Set (Table F)) (C k w : ℕ) (A : Expansion F n h) (hn : 2 ≤ n) : Prop :=
  let N := 2 ^ w
  let r := 2 ^ (w / (16 * n))
  let l := N / 2048
  ∀ fa : Ports N l l → Label n r,
    (∀ z, multiplicity fa z * r ^ n ≤ 4 * N) →
    (∀ i g, multiplicity (fun t : Fin l => fa (.inl t) i) g * r ≤ 2 * l) →
    ∃ (U : Val (tape N l l) → Val .unit → F) (pad : Val (tape N l l)) (v : ℕ),
      U pad () = 1 ∧ Net F (tape N l l) .unit U v ∧ v ≤ N * w ^ k ∧
      let d := 2 ^ (w / (32 * n))
      ∀ D : ℕ, D ^ 2 ≤ N →
        ∀ G : MachineDiagram F N l l d, G.cost ≤ C * N * d → G.Admits D L →
          ∀ S : Scheme A hn G r ((3 * r + d - 1) / d), S.colors = fa →
            S.layout.d = rounds n r h (12 * (C * N * d)) → S.compact C →
            ∀ hb : S.fits, S.Programs pad U (S.encodeReport hb)

def Programmable (F : Type) [Field F] (L : Set (Table F)) : Prop :=
  ∀ C : ℕ, 4 ≤ C → ∀ (n h : ℕ) (hn : 2 ≤ n), 0 < h → ∀ A : Expansion F n h,
    ∃ k : ℕ, ∀ᶠ w : ℕ in atTop, Implements L C k w A hn

theorem resists_of_programmable {L : Set (Table F)} (hU : Programmable F L) : Resists F L := by
  intro C₀ hC₀
  let C := 3 * C₀ + 12
  have hC : 4 ≤ C := by omega
  obtain ⟨n, hn, h, A, hh, ha⟩ := bounded_expansion F (52 * C)
  obtain ⟨k, hk⟩ := hU C hC n h hn hh A
  obtain ⟨δ, hδ, hscale⟩ := scales C n h (Fintype.card A.I) hC hn
  refine ⟨k, δ, hδ, ?_⟩
  filter_upwards [hk, hscale] with w impl scale
  let N := 2 ^ w
  let r := 2 ^ (w / (16 * n))
  let l := N / 2048
  have hN : 0 < N := by unfold N; positivity
  have hr : 0 < r := by unfold r; positivity
  obtain ⟨hδd, hs⟩ := scale
  have s := hs 1 0 (by decide) (by exact hr) (by exact hN.le)
  obtain ⟨fa, hfa, hfl⟩ := exterior s.pos s.labels s.tape
  obtain ⟨U, pad, v, hpad, hnet, hv, hp⟩ := impl fa hfa hfl
  have hwd : wd (tape N l l) ≤ N := by rw [wd_word]; exact s.tape
  refine ⟨tape N l l, U, v, hwd, hnet, hv, ?_⟩
  intro d D m hd hsmall hD hwide
  by_contra! hm
  let d₀ := 2 ^ (w / (32 * n))
  obtain ⟨hd₀, hsmall₀, hcmp⟩ := batch_floor w n
  have hmax : (max D 3) ^ 2 ≤ N := by
    rcases le_total 3 D with h | h
    · rw [max_eq_left h]; exact hD
    · rw [max_eq_right h]
      have hli : 64 * (3 * r) ^ 2 ≤ N := s.links
      have : 0 < (3 * r) ^ 2 := by positivity
      omega
  obtain ⟨v', hm', hfixed⟩ := repeat_trim pad hpad hd (hcmp d (hδd d hsmall)) hwd hwide hm
  obtain ⟨G, hG, had, hcost⟩ := hfixed.diagram
  have sc := hs d₀ (max D 3) hd₀ hsmall₀ hmax
  obtain ⟨S, hcolors, hshape, hcomp⟩ := prepare A hn hh hr hC (fun d' => ha r d' N hN)
    fa hfa hfl sc.literal sc.links sc.copies G (hcost.le.trans hm') (fun v => (had v).1)
    sc.degree sc.padding
  have hb := S.fits_of_compact hh sc hcomp
  have prog := hp (max D 3) hmax G (hcost.le.trans hm') had S hcolors hshape hcomp hb
  exact S.diagonal pad U (S.encodeReport hb) hr sc.cover hpad prog hG

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Diagonal

theorem manyList {F : Type} [Field F] {L : Set (Table F)}
    (hU : Programmable F L) (hD : Descent F L) : ManyList (Realizes F) :=
  Tagged.manyList_of_tag (hard_of_resists (resists_of_programmable hU) hD)

end OAI.LinearAlgebra.MatrixExponent.Diagonal
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Classical Finset
variable {F A B : Type} [Field F] (e : A ↪ B)

def unused (j : B) (x : Bool) : F :=
  if x = false ∨ ∃ i, e i = j then 1 else 0

variable [Fintype A] [Fintype B]

theorem prod_padded (g : B → F) (hone : ∀ j, (¬∃ i, e i = j) → g j = 1) :
    (∏ j, g j) = ∏ i, g (e i) := by
  rw [← prod_map univ e g]
  symm
  exact prod_subset (subset_univ _) (fun j _ hj => hone j (by simpa using hj))

theorem sum_padded [DecidableEq A] [DecidableEq B] (f : (A → Bool) → F) :
    (∑ y : B → Bool, f (y ∘ e) * ∏ j, unused e j (y j)) = ∑ x, f x := by
  let pad (x : A → Bool) := Function.extend e x (fun _ => false)
  have hp (x) : pad x ∘ e = x := funext fun i => e.injective.extend_apply x (fun _ => false) i
  have hi : Function.Injective pad := fun x y h => by rw [← hp x, h, hp]
  let S := univ.image pad
  have hz (y : B → Bool) (hy : y ∉ S) : (∏ j, unused e j (y j)) = (0 : F) := by
    have hne : pad (y ∘ e) ≠ y := fun h => hy (mem_image.mpr ⟨_, mem_univ _, h⟩)
    obtain ⟨j, hj⟩ := Function.ne_iff.mp hne
    apply prod_eq_zero (mem_univ j)
    have hn : ¬ ∃ i, e i = j := by
      rintro ⟨i, rfl⟩
      exact hj (congrFun (hp (y ∘ e)) i)
    have : y j ≠ false := fun h => hj ((Function.extend_apply' _ _ _ hn).trans h.symm)
    exact ite_eq_right (not_or.mpr ⟨this, hn⟩)
  calc
    _ = ∑ y ∈ S, f (y ∘ e) * ∏ j, unused e j (y j) :=
      (sum_subset (subset_univ _) (fun y _ hy => by rw [hz y hy, mul_zero])).symm
    _ = _ := by
      unfold S
      rw [sum_image hi.injOn]
      apply sum_congr rfl
      intro x _
      have h (j : B) : unused e j (pad x j) = (1 : F) := by
        by_cases hj : ∃ i, e i = j
        · exact ite_eq_left (.inr hj)
        · exact ite_eq_left (.inl (Function.extend_apply' _ _ _ hj))
      simp only [hp, h, prod_const_one, mul_one]

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Install.Weight

variable {F I J : Type} [Field F]

private theorem free (b : Wire) : Net F .unit b (fun _ _ => 1) (wd b) := by
  induction b with
  | unit => exact .empty
  | bit => exact .table .unit .bit _ (by decide)
  | pair a b ha hb => simpa only [one_mul, wd] using (ha.par hb).pre (.unit' .unit)

private theorem sum_layout [Fintype J] [DecidableEq J] (a b : Wire)
    (i : I ≃ slots a) (j : J ≃ slots b) (f : (I ⊕ J → Bool) → F) (x : Val a) :
    (∑ y, f (Sum.elim (bits a x ∘ i) y)) =
      ∑ z : Val b, f (bits (.pair a b) (x, z) ∘ i.sumCongr j) * 1 := by
  let e := (bits b).trans (j.symm.arrowCongr (Equiv.refl Bool))
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro z _
  rw [mul_one]
  congr 1
  funext t
  cases t <;> rfl

theorem sum_right [Fintype J] [DecidableEq J] {m : ℕ} {f : (I ⊕ J → Bool) → F}
    (h : Weight F f m) :
    Weight F (fun x => ∑ y : J → Bool, f (Sum.elim x y)) (m + Fintype.card J) := by
  intro a i
  let b := word (Fintype.card J)
  let j : J ≃ slots (word (Fintype.card J)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, h⟩ := h (.pair a b) (i.sumCongr j)
  have k := ((h.par (free b)).pre (.unit' _)).trace
  refine ⟨v + wd b, by simpa [b] using Nat.add_le_add_right hv (Fintype.card J), ?_⟩
  convert k using 1
  funext x y
  exact sum_layout a b i j f x

end OAI.LinearAlgebra.MatrixExponent.Install.Weight
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Finset
variable {w : ℕ}

def number (x : Fin w → Bool) := ∑ i, if x i then 2 ^ i.val else 0

theorem number_succ (x : Fin (w + 1) → Bool) :
    number x = (if x 0 then 1 else 0) + number (x ∘ Fin.succ) * 2 := by
  rw [number, Fin.sum_univ_succ]
  simp only [number, Fin.val_zero, pow_zero, Fin.val_succ, pow_succ, sum_mul,
    Function.comp_apply, ite_mul, zero_mul]

theorem number_test (x : ℕ) (hx : x < 2 ^ w) :
    number (fun i : Fin w => x.testBit i.val) = x := by
  induction w generalizing x with
  | zero => simp [number]; omega
  | succ w ih =>
    have h : x / 2 < 2 ^ w := (Nat.div_lt_iff_lt_mul (by decide)).mpr (by rwa [pow_succ] at hx)
    rw [number_succ]
    simp only [Function.comp_def, Fin.val_succ, Nat.testBit_add_one, Fin.val_zero,
      Nat.testBit_zero, decide_eq_true_eq, ih _ h]
    split_ifs <;> omega

private theorem exists_number (x : Fin w → Bool) :
    ∃ k : Fin (2 ^ w), (fun i : Fin w => k.val.testBit i.val) = x := by
  let f (k : Fin (2 ^ w)) (i : Fin w) := k.val.testBit i.val
  have hi : Function.Injective f := fun a b he => Fin.ext <|
    (number_test a.val a.isLt).symm.trans ((congrArg number he).trans (number_test b.val b.isLt))
  exact ((Fintype.bijective_iff_injective_and_card f).2 ⟨hi, by simp⟩).2 x

theorem number_lt (x : Fin w → Bool) : number x < 2 ^ w := by
  obtain ⟨k, rfl⟩ := exists_number x
  rw [number_test k.val k.isLt]
  exact k.isLt

theorem test_number (x : Fin w → Bool) (i : Fin w) : (number x).testBit i.val = x i := by
  obtain ⟨k, rfl⟩ := exists_number x
  rw [number_test k.val k.isLt]

variable {I : Type} [Fintype I]

def linear (a : I → ℕ) (x : I × Fin w → Bool) := ∑ j, number (fun i => x (j, i)) * a j

theorem linear_register (F : Type) [Field F] (a : I → ℕ) (v w : ℕ) :
    Register F v (linear (w := w) a) (20000 * (1 + Fintype.card I * w) * (1 + v)) := by
  have h := Register.weighted F v (fun j : I × Fin w => 2 ^ j.2.val * a j.1)
  rw [Fintype.card_prod, Fintype.card_fin] at h
  convert h using 1
  funext x
  rw [Fintype.sum_prod_type]
  simp only [linear, number, sum_mul, ite_mul, zero_mul]

theorem linear_le {a : I → ℕ} {M : ℕ} (ha : ∀ i, a i ≤ M) (x : I × Fin w → Bool) :
    linear a x ≤ Fintype.card I * (2 ^ w * M) := by
  unfold linear
  calc
    _ ≤ ∑ _ : I, 2 ^ w * M := sum_le_sum (fun i _ => Nat.mul_le_mul (number_lt _).le (ha i))
    _ = _ := by simp

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor
open Install Coloring
variable {F I J : Type} [Field F] [Fintype I] {m v w : ℕ}

theorem Register.offset {f : (I → Bool) → ℕ} (h : Register F v f m) (n : ℕ) :
    Register F v (fun x => f x + n) (m + 10100 * (1 + v)) := by
  have hp := (h.add_disjoint (Register.const (I := Empty) n)).rename (Equiv.sumEmpty I Empty)
  exact hp.mono (by simp; omega)

structure Form (I : Type) where
  factors : I → ℕ
  offset : ℕ

def Form.value (f : Form I) (x : I × Fin w → Bool) := linear f.factors x + f.offset

theorem Form.net (F : Type) [Field F] (f : Form I) (v w : ℕ) :
    Register F v (f.value (w := w)) (40000 * (1 + Fintype.card I * w) * (1 + v)) := by
  apply ((linear_register F f.factors v w).offset f.offset).mono
  ring_nf
  omega

theorem Form.compare (F : Type) [Field F] (f g : Form I) (v w : ℕ)
    (hf : ∀ x : I × Fin w → Bool, f.value x < 2 ^ v)
    (hg : ∀ x : I × Fin w → Bool, g.value x < 2 ^ v) :
    BNet F (fun x : I × Fin w → Bool => fun _ : Unit => decide (f.value x < g.value x))
      (90000 * (1 + Fintype.card I * w) * (1 + v)) := by
  apply ((f.net F v w).less (g.net F v w) hf hg).mono
  rw [Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

theorem checks_net (F : Type) [Field F] [Fintype J] (f g : J → Form I) (v w : ℕ)
    (hf : ∀ j (x : I × Fin w → Bool), (f j).value x < 2 ^ v)
    (hg : ∀ j (x : I × Fin w → Bool), (g j).value x < 2 ^ v) :
    Weight F (fun x : I × Fin w → Bool => if ∀ j, (f j).value x < (g j).value x then 1 else 0)
      (100000 * (1 + Fintype.card J) * (1 + Fintype.card I * w) * (1 + v)) := by
  classical
  let p (j : J) (x : I × Fin w → Bool) : F := if (f j).value x < (g j).value x then 1 else 0
  have hp (j : J) : Weight F (p j) (90000 * (1 + Fintype.card I * w) * (1 + v) + 16) := by
    have act := Weight.dense F Unit (fun x => if x () then 1 else 0)
    have h := ((f j).compare F (g j) v w (hf j) (hg j)).weight act
    simpa only [Function.comp_def, decide_eq_true_eq, Fintype.card_unit, pow_one, p] using h
  have k := Weight.finite_product p hp
  simp only [p, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_univ, forall_const] at k
  apply k.mono
  rw [Fintype.card_prod, Fintype.card_fin]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor.Register

open Coloring Install Finset
variable {F I J : Type} [Field F] [Fintype I] {m n w : ℕ}
  {f g : (I → Bool) → ℕ}

theorem add (h : Register F w f m) (k : Register F w g n) :
    Register F w (fun x => f x + g x) (5 * Fintype.card I + m + n + 10000 * (1 + w)) := by
  have t := (BNet.pull (h.add_disjoint k) (Sum.elim id id))
  exact t.mono (by rw [Fintype.card_sum]; omega)

theorem sum [Fintype J] (f : J → (I → Bool) → ℕ) (h : ∀ j, Register F w (f j) m) :
    Register F w (fun x => ∑ j, f j x)
      ((1 + Fintype.card J) * (m + 10000 * (Fintype.card I + w + 1))) := by
  classical
  let M := m + 10000 * (Fintype.card I + w + 1)
  suffices ∀ S : Finset J, Register F w (fun x => ∑ j ∈ S, f j x) ((1 + S.card) * M) from this univ
  intro S
  induction S using Finset.induction_on with
  | empty => simpa using (const (F := F) (I := I) (w := w) 0).mono (n := M) (by unfold M; omega)
  | insert a S ha ih =>
    simp only [sum_insert ha, card_insert_of_notMem ha, ← add_assoc, add_mul, one_mul]
    refine ((h a).add ih).mono ?_
    rw [add_mul, one_mul]
    omega

theorem mask {p : (I → Bool) → Bool} (hp : BNet F (fun x (_ : Unit) => p x) n)
    (h : Register F w f m) :
    Register F w (fun x => if p x then f x else 0)
      (5 * Fintype.card I + n + m + 100 * (w + 1)) := by
  let a (x : Unit ⊕ slots (word w) → Bool) (i : slots (word w)) :=
    if x (.inl ()) then x (.inr i) else digits w 0 i
  have ha : Depends a 2 := by
    intro i
    refine ⟨{.inl (), .inr i}, by simp, fun x y he => ?_⟩
    simp only [a, he (.inl ()) (by simp), he (.inr i) (by simp)]
  have t := (hp.pair h).comp (ha.bnet F)
  have he : (a ∘ (fun x => Sum.elim (fun _ : Unit => p x) (digits w (f x)))) =
      (fun x => digits w (if p x then f x else 0)) := by
    funext x i
    cases hc : p x <;> simp [a, hc]
  rw [he] at t
  apply t.mono
  simp only [Fintype.card_sum, Fintype.card_unit, card_slots, wd_word, localCost]
  omega

end OAI.LinearAlgebra.MatrixExponent.Processor.Register
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

structure Rule (F I : Type) where
  args : Fin 4 → I
  weight : (Fin 4 → Bool) → F

namespace Rule
open Classical

variable {F I J : Type}

def eval (p : Rule F I) (x : I → Bool) : F := p.weight (x ∘ p.args)

def reindex (p : Rule F I) (a : I → J) : Rule F J := ⟨a ∘ p.args, p.weight⟩

theorem of_local [Fintype J] [Nonempty I] (a : J → I) (h : Fintype.card J ≤ 4)
    (k : (J → Bool) → F) :
    ∃ p : Rule F I, ∀ x, p.eval x = k (x ∘ a) := by
  obtain ⟨e⟩ : Nonempty (J ↪ Fin 4) := Function.Embedding.nonempty_of_card_le (by simpa using h)
  let spare := fun _ : Fin 4 => Classical.choice (inferInstance : Nonempty I)
  refine ⟨⟨Function.extend e a spare, fun y => k (y ∘ e)⟩, fun x => ?_⟩
  unfold eval
  apply congrArg k
  funext t
  exact congrArg x (e.injective.extend_apply a spare t)

end Rule

open Classical
variable {F I : Type} {a b : Wire} (G : Diagram F a b)

theorem vertex_rule [Nonempty I] (h : G.Trivalent)
    (input : slots a → I) (output : slots b → I) (edge : G.E → I) (v : G.V) :
    ∃ p : Rule F I, ∀ x, p.eval x =
      G.vertex ((bits a).symm (x ∘ input)) ((bits b).symm (x ∘ output)) (x ∘ edge) v := by
  let f : G.Port v → I :=
    Sum.elim (fun i => Sum.elim input edge (G.src ⟨v, i⟩))
      (fun i => Sum.elim output edge (G.dst ⟨v, i⟩))
  let k (x : G.Port v → Bool) := (G.table v).2.2
    ((bits (G.table v).1).symm (x ∘ Sum.inl)) ((bits (G.table v).2.1).symm (x ∘ Sum.inr))
  have hc : Fintype.card (G.Port v) ≤ 4 := by
    rw [Fintype.card_sum, card_slots, card_slots]
    exact (h v).trans (by decide)
  obtain ⟨p, hp⟩ := Rule.of_local f hc k
  refine ⟨p, fun x => ?_⟩
  rw [hp, Diagram.vertex, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  unfold k f
  apply congrArg₂ (G.table v).2.2
  · apply congrArg (bits (G.table v).1).symm
    funext i
    simp only [Function.comp_apply, Sum.elim_inl]
    cases G.src ⟨v, i⟩ <;> rfl
  · apply congrArg (bits (G.table v).2.1).symm
    funext i
    simp only [Function.comp_apply, Sum.elim_inr]
    cases G.dst ⟨v, i⟩ <;> rfl

end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Classical Finset
variable {F J A B : Type} [Field F] [Fintype A] [Fintype B]

private theorem extra_rules [Nonempty J] (p : A → Rule F J) (h : Fintype.card A ≤ Fintype.card B) :
    ∃ q : B → Rule F J, ∀ x, ∏ i, (q i).eval x = ∏ i, (p i).eval x := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le h
  let one : Rule F J := ⟨fun _ => choice inferInstance, fun _ => 1⟩
  let q := Function.extend e p (fun _ => one)
  refine ⟨q, fun x => ?_⟩
  rw [prod_padded e _ (fun j hj => by rw [show q j = one from Function.extend_apply' _ _ _ hj]; rfl)]
  simp only [q, e.injective.extend_apply]

theorem compile {a b : Wire} (G : Diagram F a b) (h : G.Trivalent)
    [DecidableEq B] [Nonempty B] (src : slots a → B) (dst : slots b → B)
    (hv : Fintype.card G.V ≤ Fintype.card B) (he : Fintype.card G.E ≤ Fintype.card B) :
    ∃ p : B ⊕ B → Rule F (B ⊕ B), ∀ x : B → Bool,
      (∑ y : B → Bool, ∏ i, (p i).eval (Sum.elim x y)) =
        G.eval ((bits a).symm (x ∘ src)) ((bits b).symm (x ∘ dst)) := by
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le he
  choose p hp using vertex_rule (I := B ⊕ B) G h (Sum.inl ∘ src) (Sum.inl ∘ dst) (Sum.inr ∘ e)
  obtain ⟨q, hq⟩ := extra_rules p hv
  let pin (j : B) : Rule F (B ⊕ B) := ⟨fun _ => .inr j, fun v => unused e j (v 0)⟩
  refine ⟨Sum.elim q pin, fun x => ?_⟩
  have ht (y : B → Bool) :
      (∏ i, ((Sum.elim q pin) i).eval (Sum.elim x y)) =
        (∏ i, G.vertex ((bits a).symm (x ∘ src)) ((bits b).symm (x ∘ dst)) (y ∘ e) i) *
          ∏ j, unused e j (y j) := by
    rw [Fintype.prod_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, hq, hp]
    rfl
  simp_rw [ht]
  exact sum_padded e (fun z => ∏ i, G.vertex ((bits a).symm (x ∘ src)) ((bits b).symm (x ∘ dst)) z i)

end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
open Classical

private theorem prescribe {P I : Type} [Fintype P] [Fintype I] [DecidableEq I] (m : I → ℕ) :
    (∑ i, m i) = Fintype.card P ↔ ∃ s : P → I, ∀ i, multiplicity s i = m i := by
  constructor
  · intro h
    let e : P ≃ (Σ i, Fin (m i)) := Fintype.equivOfCardEq (by simp [h])
    refine ⟨fun p => (e p).1, fun i => ?_⟩
    let f : {v : (Σ i, Fin (m i)) // v.1 = i} ≃ Fin (m i) :=
      { toFun := fun v => v.property ▸ v.val.2
        invFun := fun j => ⟨⟨i, j⟩, rfl⟩
        left_inv := by rintro ⟨⟨j, x⟩, rfl⟩; rfl
        right_inv := fun _ => rfl }
    let e' : {p // (e p).1 = i} ≃ Fin (m i) :=
      (e.subtypeEquiv (fun _ => Iff.rfl)).trans f
    exact (Fintype.card_congr e').trans (Fintype.card_fin _)
  · rintro ⟨s, hs⟩
    simp only [← hs, multiplicity, ← Fintype.card_sigma]
    exact Fintype.card_congr (Equiv.sigmaFiberEquiv s)

variable {F : Type} [Field F] {n h d r : ℕ} (A : Expansion F n h)
  (hn : 2 ≤ n) (R : A.Report r d)

def feasible : Prop :=
  ∀ c, ∑ i, (R.2 (c, i)).val = Fintype.card (A.Members hn R c)

theorem feasible_selectors :
    A.feasible hn R ↔ ∀ c, Nonempty (A.Selectors hn R c) := by
  unfold feasible
  apply forall_congr'
  intro c
  rw [prescribe]
  exact ⟨fun ⟨s, hs⟩ => ⟨⟨s, hs⟩⟩, fun ⟨s⟩ => ⟨s.val, s.property⟩⟩

theorem feasible_valid : A.feasible hn R ∧ A.valid hn R ↔ ∃ s, R = A.report hn s := by
  rw [A.feasible_selectors]
  constructor
  · rintro ⟨hf, hv⟩
    let t := fun c => (hf c).some
    let e := ((Equiv.sigmaFiberEquiv (packetClass (d := d) (r := r) hn R.1)).symm.arrowCongr
      (Equiv.refl A.I)).trans (Equiv.piCurry (fun _ _ => A.I))
    obtain ⟨s, hs⟩ := e.surjective (fun c => (t c).val)
    refine ⟨s, (A.checks_iff hn R s).mp ⟨hv, (A.counts_match hn R s).mp ?_⟩⟩
    intro c z
    change multiplicity (e s c) z = _
    rw [hs]
    exact (t c).property z
  · rintro ⟨s, hs⟩
    obtain ⟨hv, hc⟩ := (A.checks_iff hn R s).mpr hs
    exact ⟨fun c => ⟨⟨fun p => s p.1, (A.counts_match hn R s).mpr hc c⟩⟩, hv⟩

theorem feasible_symbols (N : ℕ) {T : Type} :
    A.feasible hn R ↔ Nonempty ((e : T ⊕ Edge n r d h) → A.ExtraSymbol hn N R e) := by
  rw [A.feasible_selectors]
  constructor
  · intro hs
    refine ⟨?_⟩
    rintro (p|p|c)
    · exact false
    · exact false
    · exact ⟨(hs c).some, fun _ _ => false⟩
  · rintro ⟨x⟩ c
    exact ⟨(x (.inr (.inr c))).1⟩

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion

open Finset
variable {F : Type} [Field F] {n h r d : ℕ} (A : Expansion F n h) (hn : 2 ≤ n)

def cnt (x : A.CountBit r d → Bool) (z : Class r × A.I) :=
  Processor.number (fun j => x (z, j))

def guard (i : Fin n) (x : A.CountBit r d → Bool) : Prop :=
  (∀ c, ∑ z, A.cnt x (c, z) = Fintype.card {p : Packet n r d // packetClass hn i p = c}) ∧
    i = first hn (fun j => ∑ z, A.cnt x z * A.cross z.2 j)

@[simp] theorem cnt_countBits (R : A.Report r d) (z : Class r × A.I) :
    A.cnt (A.countBits R) z = (R.2 z).val :=
  Processor.number_test _ ((R.2 z).isLt.trans_le (Nat.le_pow_clog (by decide) _))

private theorem guard_report (R : A.Report r d) :
    A.guard hn R.1 (A.countBits R) ↔ A.feasible hn R ∧ A.valid hn R := by
  simp only [guard, cnt_countBits, feasible, valid, total, Members]

theorem guard_iff (N : ℕ)
    (hbudget : ∀ s : Packet n r d → A.I, A.budget hn N (A.report hn s))
    (i : Fin n) (x : A.CountBit r d → Bool) :
    A.guard hn i x ↔ ∃ R : A.Accepted (r := r) (d := d) hn (A.budget hn N),
      A.feasible hn R.val ∧ R.val.1 = i ∧ A.countBits R.val = x := by
  constructor
  · intro hx
    have small (z : Class r × A.I) : A.cnt x z < Fintype.card (Packet n r d) + 1 := by
      apply Nat.lt_succ_of_le
      calc
        A.cnt x z ≤ ∑ j, A.cnt x (z.1, j) :=
          single_le_sum (f := fun j => A.cnt x (z.1, j)) (fun _ _ => Nat.zero_le _) (mem_univ z.2)
        _ = _ := hx.1 z.1
        _ ≤ _ := Fintype.card_subtype_le _
    let R : A.Report r d := (i, fun z => ⟨A.cnt x z, small z⟩)
    have he : A.countBits R = x := by
      funext ⟨z, j⟩
      exact Processor.test_number (fun k => x (z, k)) j
    have hh := (A.guard_report hn R).mp (he.symm ▸ hx)
    obtain ⟨s, hs⟩ := (A.feasible_valid hn R).mp hh
    exact ⟨⟨R, hh.2, hs.symm ▸ hbudget s⟩, hh.1, rfl, he⟩
  · rintro ⟨R, hf, rfl, rfl⟩
    exact (A.guard_report hn R.val).mpr ⟨hf, R.property.1⟩

end OAI.LinearAlgebra.MatrixExponent.Diagonal.Expansion
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Install
variable {F C : Type} [Field F]

abbrev Ports (C : Type) (w : ℕ) :=
  Fin (2 ^ w) ⊕ (Fin 4 × Fin (2 ^ w) × slots (word w)) ⊕ (Fin (2 ^ w) × C)

def evaluate (g : (C → Bool) → (Fin 4 → Bool) → F) (w : ℕ) (x : Ports C w → Bool) : F :=
  ∏ i : Fin (2 ^ w), g (fun c => x (.inr (.inr (i, c))))
    (fun k => x (.inl (Control.decode w (fun j => x (.inr (.inl (k, i, j)))))))

def cost (C : Type) [Fintype C] := 50000 + 4 * Fintype.card C + 8 * 2 ^ (4 + Fintype.card C)

theorem evaluate_net [Fintype C] (g : (C → Bool) → (Fin 4 → Bool) → F) (w : ℕ) :
    Weight F (evaluate g w) (cost C * 2 ^ w * (w + 1) ^ 3) := by
  let I := Fin (2 ^ w)
  have reads := BNet.family 2 (fun _ => Control.read w) (fun _ => Control.read_net F w)
  let dup : (Fin 4 × (I ⊕ I × slots (word w))) ⊕ (I × C) → Ports C w
    | .inl (_, .inl i) => .inl i
    | .inl (k, .inr p) => .inr (.inl (k, p))
    | .inr p => .inr (.inr p)
  have gather := (reads.parallel (BNet.id F (I × C))).pull dup
  have table := Weight.dense F (Fin 4 ⊕ C) (fun x => g (x ∘ Sum.inr) (x ∘ Sum.inl))
  let e := (Equiv.prodSumDistrib I (Fin 4) C).trans
    ((Equiv.prodComm I (Fin 4)).sumCongr (.refl _))
  apply (gather.weight ((table.prod w).rename e)).mono
  simp only [I, Ports, cost, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    card_slots, wd_word]
  ring_nf
  omega

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor

abbrev Descriptor (F : Type) := (Fin 4 → Bool) × F

abbrev Script (F : Type) (w : ℕ) :=
  (Fin 4 × Fin (2 ^ w) × slots (word w)) ⊕ (Fin (2 ^ w) × Descriptor F)

theorem card_script (F : Type) [Fintype F] (w : ℕ) :
    Fintype.card (Script F w) = 2 ^ w * (4 * w + 16 * Fintype.card F) := by
  simp [Script, Descriptor]
  ring

def program (F : Type) [DecidableEq F] (w : ℕ) (P : Fin (2 ^ w) → Rule F (Fin (2 ^ w))) :
    Script F w → Bool
  | .inl (k, i, j) => (Control.decode w).symm ((P i).args k) j
  | .inr (i, t, z) => decide ((P i).weight t = z)

def run (F : Type) [Field F] [Fintype F] (w : ℕ) : (Fin (2 ^ w) ⊕ Script F w → Bool) → F :=
  evaluate (fun (d : Descriptor F → Bool) t => ∑ z, if d (t, z) then z else 0) w

theorem run_program {F : Type} [Field F] [Fintype F] [DecidableEq F] {w : ℕ}
    (P : Fin (2 ^ w) → Rule F (Fin (2 ^ w))) (x : Fin (2 ^ w) → Bool) :
    run F w (Sum.elim x (program F w P)) = ∏ j, (P j).eval x := by
  simp only [run, evaluate, Sum.elim_inl, Sum.elim_inr, program, Equiv.apply_symm_apply,
    decide_eq_true_eq, Finset.sum_ite_eq, Finset.mem_univ, ite_true, Rule.eval, Function.comp_def]

theorem run_net (F : Type) [Field F] [Fintype F] (w : ℕ) :
    Install.Weight F (run F w) (cost (Descriptor F) * 2 ^ w * (w + 1) ^ 3) :=
  evaluate_net _ w

end OAI.LinearAlgebra.MatrixExponent.Processor
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Install

def dataSlots (w : ℕ) : Fin (2 ^ w) ⊕ Fin (2 ^ w) ≃ Fin (2 ^ (w + 1)) :=
  finSumFinEquiv.trans (finCongr (by rw [pow_succ, mul_two]))

def data (w : ℕ) (x y : Fin (2 ^ w) → Bool) : Fin (2 ^ (w + 1)) → Bool :=
  Sum.elim x y ∘ (dataSlots w).symm

variable (F : Type) [Field F] [Fintype F]

def template (w : ℕ) (s : Fin (2 ^ w) ⊕ Script F (w + 1) → Bool) : F :=
  ∑ t : Fin (2 ^ w) → Bool, run F (w + 1) (Sum.elim (data w (s ∘ Sum.inl) t) (s ∘ Sum.inr))

private def reorder (X Y : Type) : (X ⊕ X) ⊕ Y ≃ (X ⊕ Y) ⊕ X :=
  (Equiv.sumAssoc _ _ _).trans
    (((Equiv.refl X).sumCongr (Equiv.sumComm _ _)).trans (Equiv.sumAssoc _ _ _).symm)

theorem template_net (w : ℕ) :
    Weight F (template F w) (cost (Descriptor F) * 2 ^ (w + 1) * (w + 2) ^ 3 + 2 ^ w) := by
  let e := ((dataSlots w).symm.sumCongr (.refl (Script F (w + 1)))).trans (reorder _ _)
  have h := ((run_net F (w + 1)).rename e).sum_right
  rw [Fintype.card_fin] at h
  convert h using 1
  funext s
  apply Finset.sum_congr rfl
  intro t _
  apply congrArg
  funext k
  rcases k with i | i
  · change Sum.elim (s ∘ Sum.inl) t ((dataSlots w).symm i) =
      Sum.elim s t (reorder _ _ (.inl ((dataSlots w).symm i)))
    cases (dataSlots w).symm i <;> rfl
  · rfl

def repeated (w j : ℕ) (x : (Fin (2 ^ j) × Fin (2 ^ w)) ⊕ Script F (w + 1) → Bool) : F :=
  ∏ i, template F w (Sum.elim (fun k => x (.inl (i, k))) (x ∘ Sum.inr))

def templateCost := 2 * cost (Descriptor F) + 128 * (1 + Fintype.card F)

theorem repeated_net (w j : ℕ) :
    Weight F (repeated F w j) (templateCost F * 2 ^ j * 2 ^ w * (w + 2) ^ 3) := by
  let A := Fin (2 ^ j)
  let X := Fin (2 ^ w)
  let Y := Script F (w + 1)
  let addr : A × (X ⊕ Y) → (A × X) ⊕ Y
    | (i, .inl k) => .inl (i, k)
    | (_, .inr k) => .inr k
  have h := ((template_net F w).prod j).pull addr
  have he (x : (A × X) ⊕ Y → Bool) (i : A) :
      (fun k => (x ∘ addr) (i, k)) = Sum.elim (fun k => x (.inl (i, k))) (x ∘ Sum.inr) := by
    funext k
    cases k <;> rfl
  rw [show repeated F w j = (fun x => ∏ i, template F w (fun k => (x ∘ addr) (i, k))) from
    funext fun x => Finset.prod_congr rfl (fun i _ => congrArg _ (he x i).symm)]
  apply h.mono
  dsimp only [A, X, Y]
  rw [Fintype.card_sum, Fintype.card_prod, card_script, Fintype.card_prod, Fintype.card_sum,
    card_script, Fintype.card_fin, Fintype.card_fin]
  have hp : 1 ≤ 2 ^ j := Nat.one_le_pow _ _ (by decide)
  let S := 2 ^ (w + 1) * (4 * (w + 1) + 16 * Fintype.card F)
  calc
    _ ≤ 3 * 2 ^ j * (2 ^ w + S) + 2 ^ j * (cost (Descriptor F) * 2 ^ (w + 1) * (w + 2) ^ 3 + 2 ^ w) := by
      have hs := Nat.le_mul_of_pos_left S hp
      unfold S at hs ⊢
      nlinarith only [hs]
    _ = (2 ^ j * 2 ^ w) * (4 + 24 * (w + 1) + 96 * Fintype.card F + 2 * cost (Descriptor F) * (w + 2) ^ 3) := by
      unfold S
      rw [pow_succ]
      ring
    _ ≤ (2 ^ j * 2 ^ w) * (templateCost F * (w + 2) ^ 3) := by
      apply Nat.mul_le_mul_left
      unfold templateCost
      have hw : w + 2 ≤ (w + 2) ^ 3 := Nat.le_pow (by decide)
      have hf := Nat.mul_le_mul_left (Fintype.card F) (by omega : 1 ≤ (w + 2) ^ 3)
      nlinarith only [hw, hf]
    _ = _ := by ring

end OAI.LinearAlgebra.MatrixExponent.Processor
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Processor

open Classical Finset
variable {F : Type} [Field F] [Fintype F] {a b : Wire} {w m : ℕ}

theorem template_program {k : Val a → Val b → F} (h : Net F a b k m)
    (hm : 2 * m ≤ 2 ^ w) (src : slots a → Fin (2 ^ w)) (dst : slots b → Fin (2 ^ w)) :
    ∃ code, ∀ x : Fin (2 ^ w) → Bool,
      template F w (Sum.elim x code) = k ((bits a).symm (x ∘ src)) ((bits b).symm (x ∘ dst)) := by
  obtain ⟨G, rfl, ht, hcard⟩ := h.diagram
  have hc := G.cost_trivalent ht
  rw [Diagram.cost_eq, hcard] at hc
  obtain ⟨p, hp⟩ := compile G ht src dst (by rw [Fintype.card_fin]; omega)
    (by rw [Fintype.card_fin]; omega)
  let e := dataSlots w
  let q i := (p (e.symm i)).reindex e
  refine ⟨program F (w + 1) q, fun x => ?_⟩
  rw [← hp]
  unfold template
  apply sum_congr rfl
  intro y _
  change run F (w + 1) (Sum.elim (data w x y) (program F (w + 1) q)) = _
  rw [run_program, ← e.prod_comp]
  apply prod_congr rfl
  intro i _
  simp only [q, Rule.reindex, Rule.eval, data, e, Function.comp_def, Equiv.symm_apply_apply]

theorem weight_program {I : Type} [Fintype I] {f : (I → Bool) → F}
    (hf : Install.Weight F f m) (hm : 2 * m ≤ 2 ^ w) (src : I → Fin (2 ^ w)) :
    ∃ code, ∀ x : Fin (2 ^ w) → Bool, template F w (Sum.elim x code) = f (x ∘ src) := by
  let e : I ≃ slots (word (Fintype.card I)) := Fintype.equivOfCardEq (by simp)
  obtain ⟨v, hv, net⟩ := hf _ e
  obtain ⟨code, hcode⟩ := template_program net ((Nat.mul_le_mul_left 2 hv).trans hm)
    (src ∘ e.symm) Empty.elim
  refine ⟨code, fun x => ?_⟩
  simpa only [Function.comp_def, Equiv.apply_symm_apply, Equiv.symm_apply_apply] using hcode x

end OAI.LinearAlgebra.MatrixExponent.Processor
end
end
