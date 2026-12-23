import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book092
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book094
import Mathlib.Analysis.Convex.StdSimplex
import Mathlib.Tactic.NormNum.Prime
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Coloring Assembly Packing Finset
open scoped Classical

variable {F : Type} {x y : Wire} (G : Diagram F x y) (m : ℕ)

structure Addresses where
  host : G.V × Bool ↪ B m
  link : ∀ v, ↥(adjacent G v) ↪ B 3
  localPort : ∀ v, G.Port v ↪ B 2

theorem addresses (ht : G.Trivalent) (hm : 2 * Fintype.card G.V ≤ 2 ^ m) :
    Nonempty (Addresses G m) := by
  obtain ⟨host⟩ : Nonempty (G.V × Bool ↪ B m) :=
    Function.Embedding.nonempty_of_card_le (by simpa [mul_comm] using hm)
  have link v : Nonempty (↥(adjacent G v) ↪ B 3) :=
    Function.Embedding.nonempty_of_card_le (by simpa using adj_size G ht v)
  have localPort v : Nonempty (G.Port v ↪ B 2) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [Diagram.Port, Diagram.arity] using (ht v).trans (by decide : 3 ≤ 4)
  exact ⟨⟨host, fun v => (link v).some, fun v => (localPort v).some⟩⟩

namespace Addresses
variable {G m} (A : Addresses G m)

def get (i : B m) (j : B 3) : Option (B m) :=
  if h : ∃ v, A.host v = i then
    if g : ∃ w, A.link h.choose w = j then some (A.host g.choose.val) else none
  else none

def nav (i : B m) (j : B 3) := (A.get i j).getD i

def mask (i : B m) (j : B 3) : Bool × Bool := ((A.get i j).isSome, (A.get i j).isSome)

def index (v z : G.V × Bool) := if h : z ∈ adjacent G v then A.link v ⟨z, h⟩ else 0

theorem get_iff (i : B m) (j : B 3) (w : B m) :
    A.get i j = some w ↔ ∃ v, A.host v = i ∧ ∃ t : ↥(adjacent G v),
      A.link v t = j ∧ A.host t.val = w := by
  unfold get
  split
  · rename_i h
    split
    · rename_i g
      refine ⟨fun he => ⟨_, h.choose_spec, _, g.choose_spec, Option.some.inj he⟩, ?_⟩
      rintro ⟨v, hv, t, ht, hw⟩
      have := A.host.injective (hv.trans h.choose_spec.symm)
      subst v
      rw [(A.link _).injective (g.choose_spec.trans ht.symm), hw]
    · rename_i g
      refine iff_of_false (by simp) ?_
      rintro ⟨v, hv, t, ht, _⟩
      have := A.host.injective (hv.trans h.choose_spec.symm)
      subst v
      exact g ⟨t, ht⟩
  · rename_i h
    exact iff_of_false (by simp) fun ⟨v, hv, _⟩ => h ⟨v, hv⟩

theorem get_link {v z : G.V × Bool} (hz : z ∈ adjacent G v) :
    A.get (A.host v) (A.index v z) = some (A.host z) :=
  (A.get_iff ..).mpr ⟨v, rfl, ⟨z, hz⟩, by simp [index, hz], rfl⟩

theorem nav_link {v z : G.V × Bool} (hz : z ∈ adjacent G v) :
    A.nav (A.host v) (A.index v z) = A.host z := by simp [nav, A.get_link hz]

theorem closed (v : G.V × Bool) (j : B 3) : A.nav (A.host v) j ∈ Set.range A.host := by
  unfold nav
  cases h : A.get _ _ with
  | none => exact ⟨v, rfl⟩
  | some w =>
    obtain ⟨_, _, q, _, hq⟩ := (A.get_iff ..).mp h
    exact ⟨q.val, hq⟩

theorem mask_eq (v z : G.V × Bool) : z ∈ adjacent G v ↔
    ∃ j, A.nav (A.host v) j = A.host z ∧ (A.mask (A.host v) j).1 = true := by
  refine ⟨fun h => ⟨A.index v z, A.nav_link h, by simp [mask, A.get_link h]⟩, ?_⟩
  rintro ⟨j, hj, ht⟩
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp ht
  obtain ⟨u, hu, t, _, he⟩ := (A.get_iff ..).mp ha
  have := A.host.injective hu
  subst u
  simp only [nav, ha, Option.getD_some] at hj
  exact A.host.injective (he.trans hj) ▸ t.property

private theorem occupiedFromAddresses {i j w} (hw : A.nav i j = w) (hne : w ≠ i) :
    A.get i j = some w := by
  unfold nav at hw
  cases he : A.get i j with
  | none => rw [he] at hw; exact (hne hw.symm).elim
  | some _ => simpa [he] using hw

theorem unique {i a b} (hne : A.nav i a ≠ i) (h : A.nav i a = A.nav i b) : a = b := by
  obtain ⟨v, hv, t, ht, he⟩ := (A.get_iff ..).mp (A.occupiedFromAddresses rfl hne)
  obtain ⟨v', hv', t', ht', he'⟩ := (A.get_iff ..).mp (A.occupiedFromAddresses h.symm hne)
  have := A.host.injective (hv'.trans hv.symm)
  subst v'
  have : t = t' := Subtype.ext (A.host.injective (he.trans he'.symm))
  rw [← ht, ← ht', this]

theorem reciprocal (i : B m) (j : B 3) (h : A.nav i j ≠ i) :
    ∃! k, A.nav (A.nav i j) k = i := by
  obtain ⟨v, hv, t, _, he⟩ := (A.get_iff ..).mp (A.occupiedFromAddresses rfl h)
  have hk : A.nav (A.nav i j) (A.index t.val v) = i := by
    rw [← he, A.nav_link (adj_symm G _ _ t.property), hv]
  exact ⟨_, hk, fun k hm => A.unique (fun e => h (e.symm.trans hm)) (hm.trans hk.symm)⟩

end Addresses
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Coloring Assembly Packing Transcript
open scoped Classical

abbrev PortInfo := Bool × Option (B 3 × B 0 × B 2)
abbrev Atom (F : Type) := (B 2 → Option PortInfo) × ((B 2 → Bool) → F)

variable {F : Type} [Field F] {a b : Wire} {m h u : ℕ} {G : Diagram F a b}

def width (u : ℕ) (i : Option PortInfo) := if i.isSome then u else 0

def pattern (u : ℕ) (a : Atom F) : Assembly.Pattern F 3 0 2 where
  width _ q := width u (a.1 q)
  direction _ q := ((a.1 q).map Prod.fst).getD false
  peer _ q := (a.1 q).bind Prod.snd
  value _ z := ∏ i : Fin u, a.2 fun q =>
    if h : i.val < width u (a.1 q) then z q ⟨i.val, h⟩ else false

namespace Addresses
variable (A : Addresses G m)

def stub (q : G.End) : B 2 :=
  A.localPort (G.portEquiv.symm q).1 (G.portEquiv.symm q).2

omit [Field F] in
@[simp] theorem stub_port (v : G.V) (t : G.Port v) :
    A.stub (G.portEquiv ⟨v, t⟩) = A.localPort v t :=
  congrArg (fun z : Σ i, G.Port i => A.localPort z.1 z.2) (G.portEquiv.symm_apply_apply ⟨v, t⟩)

def key (q : G.End) := (A.host (G.station q, false), A.stub q)

omit [Field F] in
theorem key_inj : Function.Injective A.key := by
  intro p q he
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective p
  obtain ⟨⟨w, j⟩, rfl⟩ := G.portEquiv.surjective q
  simp only [key, Diagram.station_port, stub_port, Prod.mk.injEq, A.host.injective.eq_iff, and_true] at he
  obtain ⟨rfl, h⟩ := he
  rw [(A.localPort _).injective h]

def linkAt (q : G.End) : PortInfo :=
  (q.isRight, match q with
    | .inl (.inr e) => some (A.index (G.source e, false) (G.target e, false), 0, A.stub (.inr (.inr e)))
    | .inr (.inr e) => some (A.index (G.target e, false) (G.source e, false), 0, A.stub (.inl (.inr e)))
    | _ => none)

def atom (v : B m) : Atom F :=
  (fun i => Function.extend A.key (fun q => some (A.linkAt q)) (fun _ => none) (v, i),
    if h : ∃ z, A.host (z, false) = v then
      fun x => sample (G.table h.choose) (x ∘ A.localPort h.choose)
    else fun _ => 1)

theorem info (q : G.End) : (A.atom (A.key q).1).1 (A.key q).2 = some (A.linkAt q) :=
  A.key_inj.extend_apply (fun q => some (A.linkAt q)) (fun _ => none) q

theorem info_of (v : B m) (i : B 2) (hi : (A.atom v).1 i ≠ none) :
    ∃ q, A.key q = (v, i) := by
  by_contra h
  exact hi (Function.extend_apply' (fun q => some (A.linkAt q)) (fun _ => none) _ h)

theorem scalar (v : G.V) : (A.atom (A.host (v, false))).2 =
    fun x => sample (G.table v) (x ∘ A.localPort v) := by
  have h : ∃ z, A.host (z, false) = A.host (v, false) := ⟨v, rfl⟩
  unfold atom
  rw [dite_eq_left h, (Prod.mk.inj (A.host.injective h.choose_spec)).1]

end Addresses

variable (F) [Fintype F]

def length := Nat.clog 2 (Nat.card (Atom F))

def label : Atom F ↪ B (length F) :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by
    rw [Fintype.card_fin, length, Nat.card_eq_fintype_card]
    exact Nat.le_pow_clog (by decide) _))

abbrev scheme (m h u : ℕ) : Scheme F where
  m := m
  h := h
  k := 0
  e := 2
  d := 3
  ℓ := length F
  decode := Function.extend (label F) (pattern u) (fun _ => pattern u (fun _ => none, fun _ => 1))

variable {F} (A : Addresses G m)

def records (h u : ℕ) : (scheme F m h u).format.obj :=
  fun i => (A.nav i, fun _ => (label F) (A.atom i))

theorem pattern_at (i : (scheme F m h u).Vtx) :
    (scheme F m h u).pattern (records A h u) i = pattern u (A.atom i.1) :=
  (label F).injective.extend_apply (pattern u) (fun _ => pattern u (fun _ => none, fun _ => 1)) (A.atom i.1)

theorem records_reciprocal (h u : ℕ) :
    Fmt.Reciprocal (.vec h (.addr (length F))) (records A h u) := A.reciprocal

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack.Addresses
open Coloring Assembly Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {a b : Wire} {m h u : ℕ} {G : Diagram F a b}
  (A : Addresses G m)

def vertex (h : ℕ) : Cell h × G.V ↪ B m × B h × B 0 where
  toFun x := (A.host (x.2, false), cellIndex h x.1, 0)
  inj' := by
    intro x y he
    obtain ⟨hv, hb, _⟩ := Prod.mk.inj he |>.imp_right Prod.mk.inj
    exact Prod.ext ((cellIndex h).injective hb) (Prod.mk.inj (A.host.injective hv)).1

def span (z : Cell h) (e : G.End) := (A.vertex h (z, G.station e), A.stub e)

theorem width_eq (p : ((scheme F m h u)).Span) : ((scheme F m h u)).width (records A h u) p = width u ((A.atom p.1.1).1 p.2) := by
  rw [Scheme.width, pattern_at]; rfl

theorem width_at (z : Cell h) (e : G.End) : ((scheme F m h u)).width (records A h u) (A.span z e) = u := by
  rw [width_eq]
  change width u ((A.atom (A.key e).1).1 (A.key e).2) = u
  rw [A.info]; rfl

theorem direction_at (z : Cell h) (e : G.End) : ((scheme F m h u)).direction (records A h u) (A.span z e) = e.isRight := by
  rw [Scheme.direction, pattern_at]
  change (((A.atom (A.key e).1).1 (A.key e).2).map Prod.fst).getD false = _
  rw [A.info]; rfl

theorem link_at (z : Cell h) (e : G.End) :
    (((scheme F m h u)).pattern (records A h u) (A.span z e).1).peer (A.span z e).1.2.2 (A.span z e).2 = (A.linkAt e).2 := by
  rw [pattern_at]
  change ((A.atom (A.key e).1).1 (A.key e).2).bind Prod.snd = _
  rw [A.info]; rfl

theorem represent (p : ((scheme F m h u)).Span) (hp : (A.atom p.1.1).1 p.2 ≠ none) :
    ∃ z e, p = A.span z e := by
  obtain ⟨e, h⟩ := A.info_of _ _ hp
  obtain ⟨hx, hy⟩ := Prod.mk.inj h
  refine ⟨(cellIndex _).symm p.1.2.1, e, Prod.ext ?_ hy.symm⟩
  exact Prod.ext hx.symm (Prod.ext ((cellIndex _).apply_symm_apply _).symm (Fin.eq_zero _))

theorem occupied (p : ((scheme F m h u)).Span) (hp : 0 < ((scheme F m h u)).width (records A h u) p) : ∃ z e, p = A.span z e := by
  refine A.represent p fun he => ?_
  simp [width_eq, he, width] at hp

def edgeEnd (e : G.E) (b : Bool) : G.End := cond b (.inr (.inr e)) (.inl (.inr e))

theorem peer_edge (z : Cell h) (e : G.E) (t : Bool) :
    ((scheme F m h u)).peer (records A h u) (A.span z (edgeEnd e t)) = some (A.span z (edgeEnd e (!t))) := by
  have hz : (G.target e, false) ∈ adjacent G (G.source e, false) :=
    Finset.mem_product.mpr ⟨target_mem G e, Finset.mem_univ _⟩
  rw [Scheme.peer, link_at]
  cases t
  · exact congrArg (fun x => some ((x, cellIndex h z, 0), A.stub (.inr (.inr e)))) (A.nav_link hz)
  · exact congrArg (fun x => some ((x, cellIndex h z, 0), A.stub (.inl (.inr e))))
      (A.nav_link (adj_symm G _ _ hz))

theorem peer_outer (z : Cell h) (i : Outer a b) :
    ((scheme F m h u)).peer (records A h u) (A.span z (boundaryEnd G i)) = none := by
  rw [Scheme.peer, link_at]
  cases i <;> rfl

theorem proper : ((scheme F m h u)).Proper (records A h u) := by
  intro p q hp
  have used : (A.atom p.1.1).1 p.2 ≠ none := by
    intro hh
    rw [Scheme.peer, pattern_at] at hp
    simp [pattern, hh] at hp
  obtain ⟨z, e, rfl⟩ := A.represent p used
  have internal (e : G.E) (t : Bool) (hp : ((scheme F m h u)).peer (records A h u) (A.span z (edgeEnd e t)) = some q) :
      ((scheme F m h u)).peer (records A h u) q = some (A.span z (edgeEnd e t)) ∧
        ((scheme F m h u)).width (records A h u) (A.span z (edgeEnd e t)) = ((scheme F m h u)).width (records A h u) q ∧
        ((scheme F m h u)).direction (records A h u) (A.span z (edgeEnd e t)) ≠ ((scheme F m h u)).direction (records A h u) q := by
    rw [peer_edge, Option.some.injEq] at hp
    subst q
    rw [peer_edge, Bool.not_not, width_at, width_at, direction_at, direction_at]
    exact ⟨rfl, rfl, by cases t <;> simp [edgeEnd]⟩
  rcases e with (i|e)|(j|e)
  · have := (A.peer_outer (u := u) z (.inl i)).symm.trans hp; cases this
  · exact internal e false hp
  · have := (A.peer_outer (u := u) z (.inr j)).symm.trans hp; cases this
  · exact internal e true hp

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack.Addresses
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack.Addresses
open Assembly Packing Coloring Transcript
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {a b : Wire} {m h u n : ℕ} {G : Diagram F a b}
  (A : Addresses G m)

theorem port_width (v : Cell h × G.V) (p : G.Port v.2) :
    ((scheme F m h u)).width (records A h u) (A.vertex h v, A.localPort v.2 p) = u := by
  simpa only [span, Diagram.station_port, stub_port] using A.width_at (u := u) v.1 (G.portEquiv ⟨v.2, p⟩)

def carrying (v : Cell h × G.V) (p : Fin u × G.Port v.2) :
    ((scheme F m h u)).LocalPin (records A h u) (A.vertex h v) := ⟨A.localPort v.2 p.2, p.1.cast (A.port_width v p.2).symm⟩

private theorem bijective (v : Cell h × G.V) : Function.Bijective (A.carrying (u := u) v) := by
  constructor
  · intro x y he
    have hi := congrArg (fun p => p.2.val) he
    have hs := congrArg Sigma.fst he
    exact Prod.ext (Fin.ext hi) ((A.localPort _).injective hs)
  · rintro ⟨s, j⟩
    obtain ⟨z, e, he⟩ := A.occupied (A.vertex h v, s) (Nat.zero_lt_of_lt j.isLt)
    obtain ⟨⟨a, i⟩, rfl⟩ := G.portEquiv.surjective e
    simp only [span, Diagram.station_port, stub_port, Prod.mk.injEq, (A.vertex h).injective.eq_iff] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨(j.cast (A.port_width (z, a) i), i), rfl⟩

def pins (v : Cell h × G.V) : Ports (tensor (G.table v.2) u) ≃ ((scheme F m h u)).LocalPin (records A h u) (A.vertex h v) :=
  (pin (G.table v.2) u).trans (Equiv.ofBijective _ (A.bijective v))

omit [Fintype F] in
private theorem eval_pattern (p : Assembly.Pattern F 3 0 2) (a : Atom F) (he : p = pattern u a)
    (k : B 0) (x : ∀ s, Fin (p.width k s) → Bool) :
    p.value k x = ∏ i : Fin u, a.2 (fun s => if h : i.val < p.width k s then x s ⟨i.val, h⟩ else false) := by
  subst p; rfl

theorem value_at (v : ((scheme F m h u)).Vtx) (x : ((scheme F m h u)).LocalPin (records A h u) v → Bool) :
    ((scheme F m h u)).table (records A h u) v x = ∏ i : Fin u, (A.atom v.1).2
      (fun q => if h : i.val < ((scheme F m h u)).width (records A h u) (v, q) then x ⟨q, ⟨i.val, h⟩⟩ else false) :=
  eval_pattern _ _ (pattern_at A v) v.2.2 (fun q i => x ⟨q, i⟩)

theorem sample_at (v : Cell h × G.V) (x : ((scheme F m h u)).LocalPin (records A h u) (A.vertex h v) → Bool) :
    ((scheme F m h u)).table (records A h u) (A.vertex h v) x = sample (tensor (G.table v.2) u) (x ∘ A.pins v) := by
  rw [value_at, sample_tensor, show (A.vertex h v).1 = A.host (v.2, false) from rfl, A.scalar]
  apply Finset.prod_congr rfl
  intro i _
  apply congrArg (sample (G.table v.2))
  funext q
  have lt : i.val < ((scheme F m h u)).width (records A h u) (A.vertex h v, A.localPort v.2 q) := by rw [port_width]; exact i.isLt
  simp only [Function.comp_apply, dite_eq_left lt, pins, Equiv.trans_apply, Equiv.apply_symm_apply]
  rfl

theorem vacant (v : ((scheme F m h u)).Vtx) (hv : v ∉ Set.range (A.vertex h)) (x : ((scheme F m h u)).LocalPin (records A h u) v → Bool) :
    ((scheme F m h u)).table (records A h u) v x = 1 := by
  have hn : ¬∃ z, A.host (z, false) = v.1 := by
    rintro ⟨z, hz⟩
    refine hv ⟨((cellIndex _).symm v.2.1, z), ?_⟩
    exact Prod.ext hz (Prod.ext ((cellIndex _).apply_symm_apply _) (Fin.eq_zero _).symm)
  rw [value_at]
  simp only [atom, dite_eq_right hn, Finset.prod_const_one]

def seating (c : Cell h × Fin u ≃ Fin n) : ((scheme F m h u)).Seating (records A h u) (gathered G c) where
  vertex := A.vertex h
  pin := A.pins
  cover p := by
    obtain ⟨z, e, he⟩ := A.occupied p.1 (Nat.zero_lt_of_lt p.2.isLt)
    exact ⟨(z, G.station e), congrArg Prod.fst he.symm⟩
  sample := A.sample_at
  vacant := A.vacant

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack.Addresses
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack.Addresses
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {m h u n : ℕ} {G : Diagram F x y}
  (A : Addresses G m) (c : Cell h × Fin u ≃ Fin n)

private def copyPort (t : Cell h × Fin u) (p : Σ v, G.Port v) : Σ j, (gathered G c).Port j :=
  ⟨(t.1, p.1), (pin (G.table p.1) u).symm (t.2, p.2)⟩

private theorem read (t : Cell h × Fin u) (p : G.End) (q : (gathered G c).End)
    (hp : (gathered G c).portEquiv.symm q = copyPort c t (G.portEquiv.symm p)) :
    ((A.seating c).ends q).1 = A.span t.1 p ∧ ((A.seating c).ends q).2.val = t.2.val := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective p
  rw [Equiv.symm_apply_apply] at hp
  rw [← (gathered G c).portEquiv.apply_symm_apply q, hp, copyPort, (A.seating c).ends_at]
  have eq : (A.seating c).pin (t.1, v) ((pin (G.table v) u).symm (t.2, i)) =
      A.carrying (t.1, v) (t.2, i) :=
    congrArg (A.carrying (t.1, v)) ((pin (G.table v) u).apply_symm_apply (t.2, i))
  rw [eq]
  simp only [span, stub_port, Diagram.station_port]
  exact ⟨rfl, rfl⟩

theorem read_edge (t : Cell h × Fin u) (e : G.E) (s : Bool) :
    let q := (A.seating c).ends (edgeEnd (t, e) s)
    q.1 = A.span t.1 (edgeEnd e s) ∧ q.2.val = t.2.val := by
  apply A.read c
  cases s <;> rfl

theorem read_input (i : slots (copies x n)) :
    let r := Diagonal.port x n i
    let t := c.symm r.1
    let q := (A.seating c).ends (.inl (.inl i))
    q.1 = A.span t.1 (.inl (.inl r.2)) ∧ q.2.val = t.2.val :=
  A.read c _ _ _ rfl

theorem read_output (i : slots (copies y n)) :
    let r := Diagonal.port y n i
    let t := c.symm r.1
    let q := (A.seating c).ends (.inr (.inl i))
    q.1 = A.span t.1 (.inr (.inl r.2)) ∧ q.2.val = t.2.val :=
  A.read c _ _ _ rfl

def presentation : ((scheme F m h u)).Presentation (records A h u) (gathered G c) where
  toSeating := A.seating c
  proper := A.proper
  internal e := by
    obtain ⟨t, e⟩ := e
    have a := A.read_edge c t e false
    have b := A.read_edge c t e true
    change ((scheme F m h u)).Joins (records A h u) ((A.seating c).ends (edgeEnd (t, e) false)) ((A.seating c).ends (edgeEnd (t, e) true))
    exact ⟨by rw [a.1, b.1, peer_edge]; rfl, a.2.trans b.2.symm⟩
  input i := by rw [(A.read_input c i).1]; exact A.peer_outer _ (.inl _)
  output i := by rw [(A.read_output c i).1]; exact A.peer_outer _ (.inr _)

def posting : ((scheme F m h u)).Posting (records A h u) (groups G c) where
  toPresentation := A.presentation c
  host := A.host
  block := (cellIndex h).toEmbedding
  stub i t := A.stub (edgeEnd i.1 t)
  index := A.index
  vertex_eq _ := rfl
  ordered i t j := by
    have h := A.read_edge c (i.2, j) i.1 t
    cases t <;> exact h
  length i t := by
    have h := A.width_at (u := u) i.2 (edgeEnd i.1 t)
    cases t <;> exact h
  dir i t := by
    have h := A.direction_at (u := u) i.2 (edgeEnd i.1 t)
    cases t <;> exact h
  link i t := by
    have h := A.link_at (u := u) i.2 (edgeEnd i.1 t)
    cases t <;> exact h

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack.Addresses
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Assembly Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {h u m : ℕ} {G : Diagram F x y}

theorem parked (v : G.V) (t : Bool) (z : Cell h) :
    push (start G h u).park (fun _ => 1) ((v, t), z) =
      if t then (exterior G id v : ℝ) * u else 0 := by
  rw [push, ← (bit h u x y).sum_comp, Fintype.sum_prod_type, sum_comm]
  simp_rw [Fintype.sum_prod_type, start_park]
  rw [port_load]
  change (∑ i : Outer x y, ∑ s : Cell h, ∑ _ : Fin u,
    @ite ℝ (((portEnd G i, true), s) = ((v, t), z)) (Classical.propDecidable _) 1 0) = _
  simp only [Prod.mk.injEq]
  cases t <;> simp [ite_and, push, add_mul, sum_mul, ite_mul, -sum_boole]

theorem load_initial (v : G.V) (t : Bool) (z : Cell h) (k l : ℕ) :
    ((start G h u).reserve k l).load (v, t) z =
      (if t then exterior G id v else G.arity v : ℕ) * (u : ℝ) := by
  let Q := (start G h u).reserve k l
  rw [Q.load_eq ((v, t), z)]
  simp only [show Q.past ((v, t), z) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero]
  change push (locate G (ordinal h u) false) (fun i => ((gathered G (ordinal h u)).arity i : ℝ)) _ +
      1 * push (start G h u).park (fun _ => 1) ((v, t), z) = _
  rw [parked, one_mul]
  have eq (i : Cell h × G.V) : (gathered G (ordinal h u)).arity i = u * G.arity i.2 := by
    simp only [Diagram.arity, wd_copies, mul_add]
  unfold push
  simp_rw [eq]
  change (∑ i : Cell h × G.V, @ite ℝ (((i.2, false), i.1) = ((v, t), z)) (Classical.propDecidable _)
    (↑(u * G.arity i.2)) 0) + _ = _
  simp only [Fintype.sum_prod_type, Prod.mk.injEq]
  cases t <;> simp [ite_and, mul_comm]

namespace Addresses
variable [Fintype F] (A : Addresses G m)

def initial (k l : ℕ) : ((scheme F m h u)).Posting (records A h u) ((start G h u).reserve k l) :=
  let p := A.posting (ordinal h u)
  ⟨p.toPresentation, p.host, p.block, p.stub, p.index, p.vertex_eq, p.ordered, p.length, p.dir, p.link⟩

theorem boundary (k l : ℕ) (i : Outer x y) (z : Cell h) (t : Fin u) :
    let q := ((A.initial (h := h) (u := u) k l).toPresentation.boundary (bit h u x y ((z, t), i))).val
    q.1 = A.span z (boundaryEnd G i) ∧ q.2.val = t.val := by
  let c := ordinal h u
  cases i with
  | inl i =>
    have hx := A.read_input c ((Diagonal.port x (2 ^ h * u)).symm (c (z, t), i))
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hx
    exact hx
  | inr i =>
    have hy := A.read_output c ((Diagonal.port y (2 ^ h * u)).symm (c (z, t), i))
    simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at hy
    exact hy

theorem history (ht : G.Trivalent) (k l : ℕ) (hu : 0 < u) {d e : ℕ} (hd : 3 ≤ d)
    (name : Outer x y ↪ (Fin e → Bool)) :
    ∃ a : Trail.Record (scheme F m h u) h d e,
      Trail.Tracks (A.initial (h := h) (u := u) k l).toPresentation name a := by
  let host : G.V ↪ B m := ⟨fun v => A.host (v, false), fun _ _ h => (Prod.mk.inj (A.host.injective h)).1⟩
  refine Trail.initial G ht _ host hu hd name fun i z => ?_
  refine ⟨A.span z (boundaryEnd G i), A.width_at z _, ?_, A.boundary k l i z⟩
  change A.host (G.station (boundaryEnd G i), false) = _
  rw [station_boundary]; rfl

end Addresses
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Assembly Coloring Packing Finset
open scoped Classical

private def counterCode : Bool × Fin 4 ≃ B 3 := Fintype.equivOfCardEq (by simp)

variable (F : Type) [Field F] [Fintype F]

abbrev template (m h u : ℕ) : Template F where
  scheme := scheme F m h u
  count := 3
  load i := (counterCode.symm i).2.val * (u : ℝ)
  park i := if (counterCode.symm i).1 then (counterCode.symm i).2.val * (u : ℝ) else 0
  past _ := 0
  order := Equiv.refl _
  full := false

theorem template_width (m h u : ℕ) :
    (template F m h u).format.width = 2 ^ m * (8 * (m + 2) + 2 + 2 ^ h * (length F + 3)) :=
  (template F m h u).width

namespace Addresses
variable {F} {a b : Wire} {h u m : ℕ} {G : Diagram F a b} (A : Addresses G m) (ht : G.Trivalent)

omit [Field F] [Fintype F] in
private theorem exterior_le (v : G.V) : exterior G id v ≤ G.arity v := by
  have := site_arity G id v
  simp only [push, id_eq, sum_ite_eq', mem_univ, ite_true] at this
  apply Nat.cast_le (α := ℝ) |>.mp
  rw [this]
  exact le_add_of_nonneg_right (Nat.cast_nonneg _)

private def meter (v : G.V × Bool) : B 3 :=
  counterCode (v.2, ⟨if v.2 then exterior G id v.1 else G.arity v.1, by
    have := ht v.1
    have := exterior_le v.1
    split_ifs <;> omega⟩)

private def header (h : ℕ) (v : G.V × Bool) : (Bool × Bool) × ((B 3 → Bool × Bool) × (B h → B 3)) :=
  ((true, v.2), A.mask (A.host v), fun _ => meter ht v)

private def idle (h : ℕ) : (Bool × Bool) × ((B 3 → Bool × Bool) × (B h → B 3)) :=
  ((false, false), fun _ => (false, false), fun _ => 0)

def snapshot (h u : ℕ) : (template F m h u).format.obj :=
  (records A h u, Function.extend A.host (A.header ht h)
    (fun _ => idle h))

private theorem header_at (v : G.V × Bool) :
    (A.snapshot ht h u).2 (A.host v) = A.header ht h v :=
  A.host.injective.extend_apply (A.header ht h) (fun _ => idle h) v

def encodes (h u k l : ℕ) :
    (template F m h u).Encodes (A.snapshot ht h u) ((start G h u).reserve k l) where
  post := A.initial k l
  block _ := rfl
  live i := by
    change ((A.snapshot ht h u).2 i).1.1 = true ↔ i ∈ Set.range A.host
    by_cases hi : i ∈ Set.range A.host
    · obtain ⟨v, rfl⟩ := hi
      rw [header_at]
      exact iff_of_true rfl ⟨v, rfl⟩
    · have he : ((A.snapshot ht h u).2 i).1.1 = false := by
        exact congrArg (fun x => x.1.1) (Function.extend_apply' (A.header ht h) (fun _ => idle h) i hi)
      simp [he, hi]
  frozen v := by
    change G.V × Bool at v
    change ((A.snapshot ht h u).2 (A.host v)).1.2 = true ↔ v.2 = true
    rw [header_at]; rfl
  closed := A.closed
  reciprocal := records_reciprocal A h u
  edge v z := by
    change G.V × Bool at v z
    change _ ↔ ∃ j, A.nav (A.host v) j = A.host z ∧ (((A.snapshot ht h u).2 (A.host v)).2.1 j).1 = true
    rw [header_at]
    exact A.mask_eq v z
  core v z := by
    change G.V × Bool at v z
    change _ ↔ ∃ j, A.nav (A.host v) j = A.host z ∧ (((A.snapshot ht h u).2 (A.host v)).2.1 j).2 = true
    rw [header_at]
    exact A.mask_eq v z
  load v i := by
    change G.V × Bool at v
    change (template F m h u).load (((A.snapshot ht h u).2 (A.host v)).2.2 _) = _
    rw [header_at]
    obtain ⟨v, b⟩ := v
    rw [load_initial]
    simp only [template, header, meter, Equiv.symm_apply_apply]
  park v i := by
    change G.V × Bool at v
    change (template F m h u).park (((A.snapshot ht h u).2 (A.host v)).2.2 _) =
      push (start G h u).park (fun _ => 1) (v, i)
    rw [header_at]
    obtain ⟨v, b⟩ := v
    rw [parked]
    cases b <;> simp [template, header, meter]
  past _ _ := rfl

end Addresses
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Assembly Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (S : Setup F x y)

private theorem incidence (v : S.G.V) (t : Bool) (b : Cell S.h) :
    S.first.tetherLoad ((v, t), b) + degree S.first.pair ((v, t), b) * S.U =
      (if t then 0 else S.G.arity v) * S.U := by
  have he := load_initial (G := S.G) (u := S.U) v t b S.cap S.discount
  change (S.first.tetherLoad ((v, t), b) : ℝ) + degree S.first.pair ((v, t), b) * (S.U : ℝ) +
    1 * push (start S.G S.h S.U).park (fun _ => 1) ((v, t), b) +
      S.first.rate * (0 : ℕ) = _ at he
  rw [parked] at he
  apply Nat.cast_injective (R := ℝ)
  push_cast
  cases t <;> simp at he ⊢ <;> linarith

private theorem first_tracks : S.first.Tracks S.first 1 := by
  have he (v : S.first.V) : (S.first.reach S.first v).card ≤ 1 := by
    refine (card_le_card (t := {v}) ?_).trans_eq (card_singleton v)
    intro i hi
    obtain ⟨_, h, h'⟩ := (HostNet.mem_reach _ _).mp hi
    exact mem_singleton.mpr (h'.symm.trans h)
  exact ⟨he, by simpa using he⟩

variable [Fintype F] (w M : ℕ)

abbrev initialTemplate := template F (max w (Nat.clog 2 (2 * M))) S.h S.U

def initialBudget (S : Setup F x y) (M : ℕ) : Budget :=
  ⟨6 * (S.U / S.z), length F + 1, 1, 3 * (M : ℝ) * S.count, 0⟩

private theorem first_ready (ht : S.G.Trivalent) (hn : Nonempty S.G.V)
    (hM : Fintype.card S.G.V ≤ M) (hu : 0 < S.U) (hz : S.z ∣ S.U) (hd : 3 ≤ S.d) :
    ∃ d : Snapshot.Data S (initialTemplate S w M) S.U, d.G.diagram.eval = power S.G.eval S.count ∧
      Ready 8 (initialBudget S M) d.sweep := by
  let m := max w (Nat.clog 2 (2 * M))
  have hm : 2 * Fintype.card S.G.V ≤ 2 ^ m :=
    (Nat.mul_le_mul_left _ hM).trans ((Nat.le_pow_clog (by decide : 1 < 2) _).trans
      (Nat.pow_le_pow_right (by decide) (le_max_right _ _)))
  obtain ⟨a⟩ := addresses S.G m ht hm
  obtain ⟨trail, htrail⟩ := a.history (h := S.h) ht S.cap S.discount hu hd S.name
  let d : Snapshot.Data S (initialTemplate S w M) S.U :=
    ⟨S.first, a.snapshot ht S.h S.U, trail, a.encodes ht S.h S.U S.cap S.discount,
      htrail, HostNet.Preserves.refl _⟩
  have empty : (start S.G S.h S.U).mass = 0 := by
    change ∑ _ : (start S.G S.h S.U).V × Cell S.h, (0 : ℕ) = 0
    simp
  refine ⟨d, start_exact _, ⟨⟨(hn.some, false)⟩, d.sweep_neutral, ?_, ?_, first_tracks S, ?_, ?_⟩⟩
  · apply (d.sweep_tagged _).mpr
    rintro ⟨v, t⟩ b hab
    have hl : S.z ≤ S.first.tetherLoad ((v, t), b) + degree S.first.pair ((v, t), b) * S.U := by
      change 0 < S.first.tetherLoad ((v, t), b) + degree S.first.pair ((v, t), b) * S.U at hab
      rw [incidence] at hab ⊢
      exact (Nat.le_of_dvd hu hz).trans (Nat.le_mul_of_pos_left S.U (Nat.pos_of_mul_pos_right hab))
    apply Nat.mul_le_mul
    · exact (History.Dense.used_le.mpr (Fin.isLt _)).trans (Nat.le_succ _)
    · exact hl.trans (by change _ ≤ 0 + S.first.tetherLoad _ + degree S.first.pair _ * S.U; omega)
  · have hb : S.first.Bounded 8 8 (3 * (S.U : ℝ)) :=
      (bounded S.G (ordinal S.h S.U) ht).start_budget _ empty S.cap S.discount
    have hb' : 8 ≤ degreeBound S ((initialTemplate S w M)).sweep 8 :=
      (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)
    refine ⟨hb.1, fun v => (hb.2.1 v).trans hb', ?_⟩
    intro v i
    refine (hb.2.2 v i).trans ?_
    change 3 * (S.U : ℝ) ≤ (6 * (S.U / S.z) : ℕ) * (S.z : ℝ)
    rw [← Nat.cast_mul, mul_assoc, Nat.div_mul_cancel hz, Nat.cast_mul]
    norm_num
    linarith [Nat.cast_nonneg (α := ℝ) S.U]
  · have hh := S.G.cost_trivalent ht
    rw [S.G.cost_eq] at hh
    have hE : Fintype.card S.G.E ≤ 3 * M := by omega
    change ((start S.G S.h S.U).X : ℝ) ≤ 3 * (M : ℝ) * S.count
    rw [start_width, Nat.cast_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hE) (by positivity)
  · change ((start S.G S.h S.U).mass : ℝ) ≤ 0
    rw [empty, Nat.cast_zero]

theorem begin_frame (ht : S.G.Trivalent) (hn : Nonempty S.G.V)
    (hM : Fintype.card S.G.V ≤ M) (hu : 0 < S.U) (hz : S.z ∣ S.U) (hd : 3 ≤ S.d) :
    ∃ (X : Assembly.Snapshot.{1} F S.input S.output) (i : X.state) (v : X.port.obj),
      X.port.width = (S.format (initialTemplate S w M)).width ∧ X.eval i = power S.G.eval S.count ∧
      (∀ a b, X.encode i a b = v) ∧
      Transforms F (3 + 2 * length F) {Snapshot.sweepTable (initialTemplate S w M)} X
        (frame S ((initialTemplate S w M)).sweep S.U 8 (initialBudget S M)) (Snapshot.sweepCost S (initialTemplate S w M)) := by
  obtain ⟨d, he, h⟩ := first_ready S w M ht hn hM hu hz hd
  let P := fun q : Snapshot.Data S (initialTemplate S w M) S.U => Ready 8 (initialBudget S M) q.sweep
  refine ⟨Snapshot.restrict P, ⟨d, h⟩, d.code, rfl, he, fun _ _ => rfl, ?_⟩
  exact Snapshot.sweep (fun _ h => h) (by omega)
    (show 2 * length F ≤ 3 + 2 * length F by omega) (Set.mem_singleton _)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
open Assembly Coloring

variable {F : Type} [Field F] [Fintype F] {x y : Wire}

omit [Field F] [Fintype F] in
private theorem sweep_cost (S : Setup F x y) (T : Template F) (hc : 1 ≤ T.count) :
    Snapshot.sweepCost S T + (S.format T).width ≤ 6 * (S.format T).width := by
  have he : (S.format T).width = T.scheme.format.width +
      (Format.vec T.scheme.m T.header).width + (Trail.format T.scheme S.h S.d S.e).width := by
    rw [Format.width_pair, Format.width_pair]
  have hw : 2 ^ T.scheme.m * 2 ^ T.scheme.h ≤ (S.format T).width := by
    rw [Format.width_pair, Template.width]
    apply le_trans _ (Nat.le_add_right _ _)
    apply Nat.mul_le_mul_left
    exact (Nat.le_mul_of_pos_right _ (by omega)).trans (Nat.le_add_left _ _)
  have hu : updateCost T.scheme.m T.scheme.d T.scheme.h (.addr T.scheme.ℓ) (.addr T.scheme.ℓ) ≤
      4 * T.scheme.format.width + 2 ^ T.scheme.m * 2 ^ T.scheme.h := by
    rw [updateCost, Fmt.width_rows, Format.width_addr]
    ring_nf
    omega
  unfold Snapshot.sweepCost
  omega

theorem start_bound {S : Setup F x y} {w M A L : ℕ} (hL : 8 ≤ L) (ha : L ≤ A) (hw : 1 ≤ w)
    (hm : max w (Nat.clog 2 (2 * M)) ≤ 3 * w) (he : S.e ≤ 3 * w)
    (hd : S.d ≤ L) (hh : S.h ≤ A) (ht : length F ≤ A) :
    let T := initialTemplate S w M
    Snapshot.sweepCost S T + (S.format T).width ≤
      600 * A ^ 3 * 2 ^ (T.scheme.m + S.h) + 600 * L * 2 ^ T.scheme.m * w := by
  let T := initialTemplate S w M
  have hv := Regroup.format_bound (T := T) (by omega : 2 ≤ L) ha hw rfl hm he hL hd hh ht
    (show 4 ≤ A by omega) (show 3 ≤ A by omega)
  calc
    _ ≤ 6 * (S.format T).width := sweep_cost S T (show 1 ≤ 3 by decide)
    _ ≤ 6 * (100 * A ^ 3 * 2 ^ (T.scheme.m + S.h) + 100 * L * 2 ^ T.scheme.m * w) := Nat.mul_le_mul_left 6 hv
    _ = _ := by ring

theorem first_inside (S : Setup F x y) (L : Limits) (M d : ℕ) (H : Enough S L) (hd : 3 ≤ d)
    (hp : L.start = initialBudget S M) (hm : L.m = max L.w (Nat.clog 2 (2 * M)))
    (hz : S.z ∣ S.U) (hlen : length F + 1 ≤ L.A) :
    Inside S L (initialTemplate S L.w M).sweep (initialBudget S M) S.U d 0 := by
  have hA : 4 ≤ L.A := by
    have := H.basic
    have := Nat.two_pow_pos L.r
    have := Nat.two_pow_pos S.discount
    omega
  have hw := Nat.pow_le_pow_right (by omega : 0 < L.A) H.positive
  have ha : L.A ≤ L.A ^ L.K := by simpa using hw
  have hc : L.A ≤ L.code := calc
    _ ≤ 3 * L.A ^ L.K := by omega
    _ ≤ L.extra := by
      simpa only [pow_one, Limits.extra] using
        Nat.pow_le_pow_right (by omega : 0 < 3 * L.A ^ L.K) H.positive
    _ ≤ L.code := Nat.le_mul_of_pos_left _ (by omega)
  refine ⟨?_, le_max_left _ _, ?_, hd, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change S.h + 0 * L.r = S.h
    omega
  · rw [hm, zero_mul, add_zero]
  · exact hA.trans ha
  · exact le_trans (by decide : 3 ≤ 4) (hA.trans ha)
  · exact (Nat.le_succ _).trans (hlen.trans hc)
  · simp [hp]
  · change S.U ≤ 6 * (S.U / S.z) * S.z
    rw [mul_assoc, Nat.div_mul_cancel hz]
    omega
  · simp [hp]
  · exact Nat.zero_lt_one
  · simp [hp]
  · exact mul_nonneg (by positivity) (by positivity)
  · exact le_rfl
  · simp [hp]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end
end

section
section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Filter

def allowance (C h J k M E : ℕ) : ℕ :=
  (C + 1) * (2 ^ (h - J) * k * M + 2 ^ h * k * E)

theorem allowance_value (C h J k M E : ℕ) (hj : J ≤ h) :
    (allowance C h J k M E : ℝ) =
      (C + 1) * (2 ^ h * k : ℕ) * ((1 / 2 : ℝ) ^ J * M + E) := by
  unfold allowance
  push_cast
  rw [pow_sub₀ (2 : ℝ) (by norm_num) hj, one_div, inv_pow]
  ring

theorem allowance_small (C : ℕ) :
    ∀ᶠ w : ℕ in atTop, ∀ h J k M E : ℕ, J ≤ h → E ≤ M →
      (M : ℝ) ≤ (2 ^ w : ℕ) ^ (21 / 20 : ℝ) → ((2 ^ h * k : ℕ) : ℝ) ≤ (2 ^ w : ℕ) ^ (1 / 20 : ℝ) →
      10 ^ 38 * allowance C h J k M E ≤ 2 ^ (5 * w / 4) := by
  have ht := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 10)).comp
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2))
  filter_upwards [eventually_ge_atTop 20, ht.eventually_ge_atTop (10 ^ 38 * (C + 1) * 2)]
    with w hw hc h J k M E hj hE hM hk
  let N := (2 : ℝ) ^ w
  have hp : 0 < N := pow_pos (by norm_num) _
  change 10 ^ 38 * ((C : ℝ) + 1) * 2 ≤ N ^ (1 / 10 : ℝ) at hc
  simp only [Nat.cast_pow, Nat.cast_ofNat] at hM hk
  have hs : (1 / 2 : ℝ) ^ J * M + E ≤ 2 * M := by
    have he : (E : ℝ) ≤ M := Nat.cast_le.mpr hE
    have hu : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith [mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α := ℝ) M)]
  have hf : (w : ℝ) * (6 / 5 : ℝ) ≤ (5 * w / 4 : ℕ) := by
    have he : 6 * w ≤ 5 * (5 * w / 4) := by omega
    have hr : 6 * (w : ℝ) ≤ 5 * (5 * w / 4 : ℕ) := by exact_mod_cast he
    linarith
  have hb : (10 : ℝ) ^ 38 * allowance C h J k M E ≤ (2 : ℝ) ^ (5 * w / 4) := calc
    _ ≤ 10 ^ 38 * (((C : ℝ) + 1) * (2 ^ h * k : ℕ) * (2 * M)) := by rw [allowance_value _ _ _ _ _ _ hj]; gcongr
    _ = (10 ^ 38 * ((C : ℝ) + 1) * 2) * (2 ^ h * k : ℕ) * M := by ring
    _ ≤ N ^ (1 / 10 : ℝ) * N ^ (1 / 20 : ℝ) * N ^ (21 / 20 : ℝ) := by gcongr
    _ = N ^ (6 / 5 : ℝ) := by rw [← Real.rpow_add hp, ← Real.rpow_add hp]; norm_num
    _ = (2 : ℝ) ^ ((w : ℝ) * (6 / 5 : ℝ)) := (Real.rpow_natCast_mul (by norm_num) _ _).symm
    _ ≤ _ := by rw [← Real.rpow_natCast]; exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hf
  exact_mod_cast hb

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

theorem Limits.polynomial (L : Limits) (ha : 100 ≤ L.A) (hk : 1 ≤ L.K)
    (hs : L.steps ≤ L.A) (ht : L.start.tag ≤ L.A) :
    1 + L.code + (1 + L.steps) * L.small ^ L.K ≤ L.A ^ ((L.K + 3) ^ 5) := by
  let X := L.A ^ ((L.K + 3) ^ 2)
  have ha' : 0 < L.A := by omega
  have hAX : L.A ≤ X := by
    simpa using Nat.pow_le_pow_right ha' (show 1 ≤ (L.K + 3) ^ 2 by nlinarith)
  have hx : 100 ≤ X := ha.trans hAX
  have mono {i j : ℕ} (he : i ≤ j) : X ^ i ≤ X ^ j := Nat.pow_le_pow_right (by omega) he
  have hpow : L.A ^ L.K ≤ X := Nat.pow_le_pow_right ha' (by nlinarith)
  have he : L.extra ≤ X := calc
    _ ≤ (L.A ^ (L.K + 1)) ^ L.K := Nat.pow_le_pow_left
      (by rw [pow_succ']; exact Nat.mul_le_mul_right _ (by omega)) _
    _ ≤ X := by rw [← pow_mul]; exact Nat.pow_le_pow_right ha' (by nlinarith)
  have htag : L.maxTag ≤ X ^ 3 := calc
    _ ≤ X + X * X := Nat.add_le_add (ht.trans hAX) (Nat.mul_le_mul (hs.trans hAX) he)
    _ ≤ X ^ 3 := by nlinarith [Nat.mul_le_mul_right (X ^ 2) hx]
  have hcode : L.code ≤ X ^ 5 := calc
    _ ≤ (1 + X ^ 3) * X := Nat.mul_le_mul (Nat.add_le_add_left htag 1) he
    _ ≤ (X ^ 3 + X ^ 3) * X := by gcongr; exact Nat.one_le_pow _ _ (by omega)
    _ = 2 * X ^ 4 := by ring
    _ ≤ X ^ 5 := by rw [show X ^ 5 = X * X ^ 4 by ring]; gcongr; omega
  have hsmall : L.small ≤ X ^ 6 := calc
    _ ≤ 4 * X + X ^ 5 + X ^ 3 := by unfold Limits.small; gcongr
    _ ≤ 6 * X ^ 5 := by
      have := mono (show 3 ≤ 5 by decide)
      have := mono (show 1 ≤ 5 by decide)
      simp only [pow_one] at this
      omega
    _ ≤ X ^ 6 := by rw [show X ^ 6 = X * X ^ 5 by ring]; gcongr; omega
  have hbig : L.small ^ L.K ≤ X ^ (6 * L.K) := by rw [pow_mul]; gcongr
  have hbig' : L.code ≤ X ^ (6 * L.K) := hcode.trans (mono (by omega))
  have hone := Nat.one_le_pow (6 * L.K) X (by omega)
  calc
    _ ≤ X ^ (6 * L.K) + X ^ (6 * L.K) + (1 + X) * X ^ (6 * L.K) := by
      have := hs.trans hAX
      gcongr
    _ = (3 + X) * X ^ (6 * L.K) := by ring
    _ ≤ X ^ 2 * X ^ (6 * L.K) := Nat.mul_le_mul_right _ (by nlinarith)
    _ = L.A ^ ((L.K + 3) ^ 2 * (2 + 6 * L.K)) := by unfold X; rw [← pow_add, ← pow_mul]
    _ ≤ _ := Nat.pow_le_pow_right ha' (by ring_nf; omega)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack

theorem hostCount {w M : ℕ} (hw : 100 ≤ w)
    (hl : 2 ^ w ≤ M) (hu : (M : ℝ) ≤ (2 ^ w : ℕ) ^ (21 / 20 : ℝ)) :
    let m := max w (Nat.clog 2 (2 * M))
    m ≤ 3 * w / 2 ∧ 2 ^ m ≤ 4 * M := by
  have hw' : (w : ℝ) * (21 / 20 : ℝ) + 1 ≤ (3 * w / 2 : ℕ) := by
    have hb : 21 * w + 20 ≤ 20 * (3 * w / 2) := by omega
    have : 21 * (w : ℝ) + 20 ≤ 20 * (3 * w / 2 : ℕ) := by exact_mod_cast hb
    linarith
  have hb : 2 * M ≤ 2 ^ (3 * w / 2) := by
    have hb' : (2 : ℝ) * M ≤ (2 : ℝ) ^ (3 * w / 2) := calc
      _ ≤ 2 * ((2 : ℝ) ^ w) ^ (21 / 20 : ℝ) := by
        simpa only [Nat.cast_pow, Nat.cast_ofNat] using (mul_le_mul_of_nonneg_left hu (by norm_num : (0 : ℝ) ≤ 2))
      _ = (2 : ℝ) ^ ((w : ℝ) * (21 / 20 : ℝ) + 1) := by
        rw [Real.rpow_add (by norm_num), Real.rpow_one, Real.rpow_natCast_mul (by norm_num), mul_comm]
      _ ≤ _ := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hw'
    exact_mod_cast hb'
  let m := Nat.clog 2 (2 * M)
  have hlo : w < m := (Nat.lt_clog_iff_pow_lt (by decide)).mpr (by have := Nat.two_pow_pos w; omega)
  have hhi : m ≤ 3 * w / 2 := (Nat.clog_le_iff_le_pow (by decide)).mpr hb
  change max w m ≤ _ ∧ 2 ^ (max w m) ≤ _
  rw [max_eq_right hlo.le]
  refine ⟨hhi, ?_⟩
  have hh : 2 ^ (m - 1) < 2 * M := (Nat.lt_clog_iff_pow_lt (by decide)).mp (by omega : m - 1 < m)
  rw [show m = (m - 1) + 1 by omega, pow_succ]
  omega

theorem name_exists {x y : Wire} {M w : ℕ}
    (size : wd x + wd y ≤ M) (bound : Nat.clog 2 (2 * M) ≤ 3 * w / 2) :
    Nonempty (Outer x y ↪ (Fin (2 * w) → Bool)) := by
  classical
  apply Function.Embedding.nonempty_of_card_le
  simp only [Outer, Fintype.card_sum, card_slots, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  exact size.trans ((by omega : M ≤ 2 * M).trans
    ((Nat.le_pow_clog (by decide : 1 < 2) (2 * M)).trans
      (Nat.pow_le_pow_right (by decide) (by omega))))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Stack
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup

theorem raised {a b J n : ℕ} (hn : n * a ≤ b) : (2 ^ (a * J) : ℕ) ^ n ≤ 2 ^ (b * J) := by
  rw [← pow_mul, show a * J * n = (n * a) * J by ring]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hn)

theorem capacities {M h m t R J k L : ℕ} (ht : t = k + R * J) (hh : t ≤ h)
    (hs : 2 ^ m ≤ M * 2 ^ (h - t) * L) :
    2 ^ (m + t) ≤ M * 2 ^ h * L ∧ 2 ^ (m + k) ≤ M * 2 ^ (h - R * J) * L := by
  have step (i : ℕ) : 2 ^ (m + i) ≤ M * 2 ^ (h - t + i) * L := by
    rw [pow_add, pow_add]
    calc
      _ ≤ (M * 2 ^ (h - t) * L) * 2 ^ i := Nat.mul_le_mul_right _ hs
      _ = _ := by ring
  constructor
  · simpa only [Nat.sub_add_cancel hh] using step t
  · simpa only [show h - t + k = h - R * J by omega] using step k

theorem expenses {M h m t R J k A L w n i f : ℕ}
    (hl : 1000000 ≤ L) (ha : L ≤ A) (ht : t = k + R * J) (hh : t ≤ h)
    (hs : 2 ^ m ≤ M * 2 ^ (h - t) * L)
    (hn : n ≤ M * 2 ^ h * A)
    (hi : i ≤ 100 * A ^ 3 * 2 ^ (m + t) + 100 * L * 2 ^ m * w)
    (hf : f ≤ 100 * A ^ 3 * 2 ^ (m + k + (t - k)) + 100 * L * 2 ^ (m + k) * w) :
    n + 1000 * (i + f) + f ≤ M * 2 ^ h * A ^ 5 + M * 2 ^ (h - R * J) * L ^ 3 * w := by
  obtain ⟨hb, hp⟩ := capacities ht hh hs
  have hp' := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right m k)).trans hp
  rw [show m + k + (t - k) = m + t by omega] at hf
  let X := M * 2 ^ h
  let Y := M * 2 ^ (h - R * J)
  let B := 100 * A ^ 3 * (X * A) + 100 * L * (Y * L) * w
  have hb' : 2 ^ (m + t) ≤ X * A := hb.trans (Nat.mul_le_mul_left _ ha)
  have cost (s : ℕ) (h : s ≤ Y * L) : 100 * A ^ 3 * 2 ^ (m + t) + 100 * L * s * w ≤ B := by
    exact Nat.add_le_add (Nat.mul_le_mul_left _ hb')
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))
  have hi' := hi.trans (cost _ hp')
  have hf' := hf.trans (cost _ hp)
  have hA : A ≤ A ^ 4 := by
    simpa only [pow_one] using Nat.pow_le_pow_right (show 0 < A by omega) (by decide : 1 ≤ 4)
  calc
    _ ≤ X * A ^ 4 + 2001 * B := by
      have hn' : n ≤ X * A ^ 4 := hn.trans (Nat.mul_le_mul_left _ hA)
      omega
    _ = X * A ^ 4 * 200101 + Y * L ^ 2 * 200100 * w := by unfold B; ring
    _ ≤ X * A ^ 4 * A + Y * L ^ 2 * L * w := by gcongr <;> omega
    _ = _ := by unfold X Y; ring

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Horizon
open Filter
variable {F : Type} [Field F] (P : Recipe F) (K d : ℕ)

def lane := 20 + P.b + P.n * K + P.H + d
def label := 2 * lane P K d * (K + 3) ^ 5
def result (R : ℕ) := R + label P K d + 10 * lane P K d

theorem lane_min : 20 ≤ lane P K d := by unfold lane; omega
theorem lane_label : lane P K d ≤ label P K d := by
  unfold label
  exact (by omega : _ ≤ 2 * lane P K d).trans (Nat.le_mul_of_pos_right _ (by positivity))

theorem dyad {i j : ℕ} (h : i ≤ j) : (2 : ℕ) ^ i ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) h

theorem mono (J : ℕ) {i j : ℕ} (h : i ≤ j) : (2 : ℕ) ^ (i * J) ≤ 2 ^ (j * J) :=
  dyad (Nat.mul_le_mul_right _ h)

theorem power (n k : ℕ) : k ^ n ≤ 2 ^ (k * n) := by
  rw [pow_mul]
  exact Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le _

private theorem quadratic (k : ℕ) : ∀ᶠ j : ℕ in atTop, k * j ^ 2 ≤ 2 ^ j := by
  filter_upwards [replication (κ := 1) zero_lt_one k] with j h
  have hh := h (2 ^ j) le_rfl
  rw [Real.rpow_one] at hh
  exact (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp hh

structure Large [Fintype F] (R B J : ℕ) : Prop where
  beats : 20 ≤ J
  spare : (2 * B + 3) * K ≤ J
  factors : 100 + Stack.length F + K + (P.n + label P K d + 2 * B) * J +
    P.n * J * K + (K + 1) * (P.blocks (R + J) J + 1) ≤ 2 ^ J

theorem large [Fintype F] (R B : ℕ) : ∀ᶠ J : ℕ in atTop, Large P K d R B J := by
  let c := 100 + Stack.length F + K + (P.n + label P K d + 2 * B) + P.n * K +
    (K + 1) * (R + 1 + P.n * (P.H + 5) + 1)
  filter_upwards [eventually_ge_atTop 20, eventually_ge_atTop ((2 * B + 3) * K), quadratic c] with j hj hr h
  refine ⟨hj, hr, le_trans ?_ h⟩
  have hj' : j ≤ j ^ 2 := by nlinarith
  have hj'' : 1 ≤ j ^ 2 := by omega
  have hblocks : P.blocks (R + j) j + 1 ≤ (R + 1 + P.n * (P.H + 5) + 1) * j ^ 2 := by
    unfold Recipe.blocks Recipe.group
    nlinarith only [Nat.mul_le_mul_left R hj', hj'']
  unfold c
  nlinarith only [Nat.mul_le_mul_left (K + 1) hblocks,
    Nat.mul_le_mul_left (100 + Stack.length F + K) hj'',
    Nat.mul_le_mul_left (P.n + label P K d + 2 * B + P.n * K) hj']

theorem growth {J : ℕ} (hj : 1 ≤ J) :
    6 * K ^ (P.n * J) * P.b ^ J ≤ 2 ^ (lane P K d * J) ∧
    4 * 2 ^ (P.n * J * K) ≤ 2 ^ (lane P K d * J) := by
  have hm : 3 + K * (P.n * J) + P.b * J ≤ lane P K d * J := by
    unfold lane
    nlinarith only [hj, Nat.zero_le (P.H * J), Nat.zero_le (d * J)]
  constructor
  · calc
      _ ≤ 2 ^ 3 * 2 ^ (K * (P.n * J)) * 2 ^ (P.b * J) :=
        Nat.mul_le_mul (Nat.mul_le_mul (by decide) (power _ _)) (power _ _)
      _ ≤ _ := by rw [← pow_add, ← pow_add]; exact dyad hm
  · rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_add]
    exact dyad (by nlinarith only [hm, Nat.zero_le (P.b * J)])

theorem tolerance {J : ℕ} (hj : 1 ≤ J) (hH : 4 ^ (P.n * (K + 2) + K + 2) ≤ P.H) :
    (24 * K * K ^ (P.n * J) * 2 ^ (P.n * J * K) : ℕ) ≤ (1 / 2 : ℝ) ^ J * (2 : ℝ) ^ P.group J := by
  have hp : 2 * K * K ^ (P.n * J) * 2 ^ (P.n * J * K) ≤ P.H ^ J := calc
    _ ≤ 2 ^ 1 * 2 ^ K * 2 ^ (K * (P.n * J)) * 2 ^ (P.n * J * K) :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.lt_two_pow_self (n := K)).le) (power _ _))
    _ ≤ (4 ^ (P.n * (K + 2) + K + 2)) ^ J := by
      rw [← pow_add, ← pow_add, ← pow_add, show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, ← pow_mul]
      apply dyad
      nlinarith only [hj, Nat.mul_le_mul_left K hj, Nat.zero_le (P.n * J)]
    _ ≤ _ := Nat.pow_le_pow_left hH _
  refine le_trans ?_ (P.group_room J hj)
  have ht : 24 * K * K ^ (P.n * J) * 2 ^ (P.n * J * K) ≤ 12 * P.H ^ J := by
    simpa only [← mul_assoc, show 12 * 2 = 24 from rfl] using Nat.mul_le_mul_left 12 hp
  exact_mod_cast ht

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Horizon
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Horizon
variable {F : Type} [Field F] [Fintype F] {x y : Wire}

def cap (P : Recipe F) (K J M copies : ℕ) := 6 * K ^ (P.n * J) * M * copies

def limits (P : Recipe F) (K d J M w : ℕ) (S : Setup F x y) : Limits :=
  ⟨max w (Nat.clog 2 (2 * M)), P.n * J, w, P.group J, K, 2 ^ ((2 * lane P K d) * J),
    Stack.initialBudget S M, (1 / 2 : ℝ) ^ J * M * S.count⟩

structure Fit (P : Recipe F) (K d R B J M w : ℕ) (S : Setup F x y) : Prop where
  large : Large P K d R B J
  pos : 1 ≤ K
  room : 4 ^ (P.n * (K + 2) + K + 2) ≤ P.H
  gain : label P K d + 10 ≤ B
  height : S.h = P.blocks (R + J) J
  size : S.U = P.b ^ J * S.z
  zpos : 0 < S.z
  unit : S.U ≤ w
  degree : S.d = 2 ^ (lane P K d * J)
  names : S.e ≤ 3 * w
  capacity : S.cap = cap P K J M S.count
  discount : S.discount = P.group J
  trivalent : S.G.Trivalent
  diagram : Fintype.card S.G.V + wd x + wd y ≤ M
  hosts : max w (Nat.clog 2 (2 * M)) ≤ 3 * w / 2
  padding : 2 ^ (max w (Nat.clog 2 (2 * M))) ≤ 4 * M
  lower : 2 ^ (B * J) ≤ w
  upper : w ≤ 2 ^ (2 * B * J)

variable {P : Recipe F} {K d R B J M w : ℕ} {S : Setup F x y}
variable (h : Fit P K d R B J M w S)
include h

theorem Fit.factors : 100 + Stack.length F + K + (P.n * J + (label P K d) * J + 2 * B * J) +
    P.n * J * K + (K * (S.h + 1) + (S.h + 1)) ≤ 2 ^ J := by
  simpa only [h.height, add_mul, one_mul] using h.large.factors

theorem Fit.unit_load : ((limits P K d J M w S)).start.load = 6 * P.b ^ J := by
  change 6 * (S.U / S.z) = _
  rw [h.size, Nat.mul_div_cancel _ h.zpos]

theorem Fit.lanes : 2 ^ J ≤ S.d ∧ S.d ≤ ((limits P K d J M w S)).A := by
  rw [h.degree]
  refine ⟨dyad (Nat.le_mul_of_pos_left _ (by have := lane_min P K d; omega)), ?_⟩
  exact mono _ (by omega)

theorem Fit.headroom : 4 * 2 ^ ((label P K d) * J) ≤ w := calc
  _ = 2 ^ (2 + (label P K d) * J) := by rw [pow_add]; rfl
  _ ≤ _ := (dyad (by
    have := Nat.mul_le_mul_right J h.gain
    rw [add_mul] at this
    have := h.large.beats
    omega)).trans h.lower

theorem Fit.poly : 1 + ((limits P K d J M w S)).code + (1 + ((limits P K d J M w S)).steps) * ((limits P K d J M w S)).small ^ K ≤ 2 ^ ((label P K d) * J) := by
  have hh := h.factors
  have hb := h.lanes.1.trans h.lanes.2
  have hp := ((limits P K d J M w S)).polynomial (by omega) h.pos (by change P.n * J ≤ _; omega)
    (by change Stack.length F + 1 ≤ _; omega)
  exact hp.trans (Regroup.raised (by unfold label; exact le_of_eq (mul_comm ..)))

theorem Fit.address :
    ((limits P K d J M w S)).host + K * (S.h + 1) ≤ 2 * w ∧ K ≤ 2 ^ ((limits P K d J M w S)).r ∧ ((limits P K d J M w S)).steps * ((limits P K d J M w S)).r ≤ S.h := by
  have ht : P.n * J * P.group J ≤ S.h := by rw [h.height]; exact Nat.le_add_left ..
  have hJ : 2 ^ J ≤ 2 ^ ((label P K d) * J) := dyad (Nat.le_mul_of_pos_left _
    ((lane_min P K d).trans (lane_label P K d) |>.trans' (by decide : 1 ≤ 20)))
  have hw := h.headroom
  have hh := h.factors
  have hhi := h.hosts
  have hK : 2 ^ J ≤ 2 ^ P.group J :=
    dyad (Nat.le_mul_of_pos_left _ (show 0 < P.H + 5 by omega))
  refine ⟨?_, (show K ≤ 2 ^ J by omega).trans hK, ht⟩
  change max w (Nat.clog 2 (2 * M)) + P.n * J * (P.group J + K) + K * (S.h + 1) ≤ 2 * w
  rw [mul_add]
  omega

theorem Fit.basic :
    100 + 2 ^ ((limits P K d J M w S)).r + S.h + Nat.clog 2 (1 + S.U) + 2 ^ S.discount +
      K ^ (P.n * J) * ((limits P K d J M w S)).start.load + S.d ≤ ((limits P K d J M w S)).A := by
  have hj := h.large.beats
  have hu : Nat.clog 2 (1 + S.U) ≤ 2 * B * J + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_succ]
    have := h.unit.trans h.upper
    have := Nat.two_pow_pos (2 * B * J)
    omega
  have hr : 2 ^ P.group J ≤ S.d := by
    rw [h.degree]
    exact mono _ (by unfold lane; omega)
  have hb : K ^ (P.n * J)* ((limits P K d J M w S)).start.load ≤ S.d := by
    rw [h.unit_load, h.degree, ← mul_assoc, mul_comm _ 6]
    exact (growth P K d (by omega)).1
  have hh := h.factors
  have hd := h.lanes.1
  have hs : 5 * S.d ≤ ((limits P K d J M w S)).A := by
    change 5 * S.d ≤ 2 ^ ((2 * (lane P K d)) * J)
    rw [show 2 * (lane P K d) * J = (lane P K d) * J + (lane P K d) * J by ring, pow_add, ← h.degree]
    exact Nat.mul_le_mul_right _ (by omega)
  change 100 + 2 ^ P.group J + _ + _ + _ + _ + _ ≤ _
  rw [h.discount]
  omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Horizon
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Horizon
variable {F : Type} [Field F] [Fintype F] {x y : Wire}
variable {P : Recipe F} {K d R B J M w : ℕ} {S : Setup F x y}
variable (h : Fit P K d R B J M w S)

include h

private theorem loss :
    ((24 * K * K ^ (P.n * J) * 2 ^ (P.n * J * K) * M * S.count : ℕ) : ℝ) ≤ ((limits P K d J M w S)).σ * (2 : ℝ) ^ P.group J := by
  have he := tolerance P K (J := J) (by have := h.large.beats; omega) h.room
  rw [Nat.cast_mul, Nat.cast_mul]
  calc
    _ ≤ ((1 / 2 : ℝ) ^ J * (2 : ℝ) ^ P.group J) * M * S.count := by gcongr
    _ = _ := by unfold limits; dsimp only; ring

theorem Fit.exterior :
    S.fringe.Z ≤ (S.count : ℝ) * (wd x + wd y : ℕ) + ((limits P K d J M w S)).σ := by
  have hc : S.cap ≤ 24 * K * K ^ (P.n * J) * 2 ^ (P.n * J * K) * M * S.count := by
    rw [h.capacity]
    unfold cap
    have hk := h.pos
    have hK : 6 * K ^ (P.n * J) ≤ 24 * K * K ^ (P.n * J) := Nat.mul_le_mul_right _ (by omega)
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
      (hK.trans (Nat.le_mul_of_pos_right _ (by positivity))))
  have hr : S.fringe.reserve ≤ ((limits P K d J M w S)).σ := by
    change (S.cap : ℝ) / (2 : ℝ) ^ S.discount ≤ _
    rw [h.discount, div_le_iff₀ (by positivity)]
    exact (Nat.cast_le.mpr hc).trans (loss h)
  change (∑ _ : Stack.Outer S.input S.output, (1 : ℝ)) + _ ≤ _
  refine add_le_add ?_ hr
  simp [Stack.Outer, Setup.input, Setup.output, wd_copies, mul_add]

private theorem history :
    (K ^ (P.n * J) : ℕ) * (((limits P K d J M w S)).start.mass + ((limits P K d J M w S)).start.width + (S.fringe.Z + ((limits P K d J M w S)).σ)) ≤ S.cap := by
  have he := h.exterior
  have hs : ((limits P K d J M w S)).σ ≤ (M : ℝ) * S.count := by
    have hb : (1 / 2 : ℝ) ^ J ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (Nat.cast_nonneg _) hb) (by positivity)
  have hm : wd x + wd y ≤ M := by have := h.diagram; omega
  have hE : (S.count : ℝ) * (wd x + wd y : ℕ) ≤ M * S.count := by rw [mul_comm]; gcongr
  have ht : ((limits P K d J M w S)).start.mass + ((limits P K d J M w S)).start.width + (S.fringe.Z + ((limits P K d J M w S)).σ) ≤ 6 * M * S.count := by
    change 0 + 3 * (M : ℝ) * S.count + _ ≤ _
    linarith only [he, hE, hs]
  rw [h.capacity]
  calc
    _ ≤ (K ^ (P.n * J) : ℕ) * (6 * (M : ℝ) * S.count) := mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by unfold cap; push_cast; ring

private theorem slack :
    ((K * (K ^ (P.n * J) * ((limits P K d J M w S)).start.load * S.z) * 2 ^ (((limits P K d J M w S)).seats S.h) : ℕ) : ℝ) ≤ ((limits P K d J M w S)).σ * (2 : ℝ) ^ P.group J := by
  refine le_trans (Nat.cast_le.mpr ?_) (loss h)
  rw [h.unit_load]
  have hm : 2 ^ (((limits P K d J M w S)).seats S.h) ≤ (4 * M) * 2 ^ S.h * 2 ^ (P.n * J * K) := by
    unfold Limits.seats
    rw [pow_add, pow_add]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.padding)
  calc
    _ ≤ K * (K ^ (P.n * J) * (6 * P.b ^ J) * S.z) * ((4 * M) * 2 ^ S.h * 2 ^ (P.n * J * K)) := Nat.mul_le_mul_left _ hm
    _ = _ := by unfold Setup.count; rw [h.size]; ring

theorem Fit.enough : Enough S (limits P K d J M w S) := by
  obtain ⟨hh, hk, ht⟩ := h.address
  have hp := h.poly
  have he := h.headroom
  have hj := h.large.beats
  have hb := h.factors
  have hu := h.lanes.1.trans h.lanes.2
  refine ⟨h.trivalent, h.zpos, h.names, h.pos, ht, hk, le_max_left .., hh, h.basic, ?_, ?_, ?_,
    history h, slack h⟩
  · have hz : Nat.clog 2 (1 + ((limits P K d J M w S)).code) ≤ (label P K d) * J :=
      (Nat.clog_le_iff_le_pow (by decide)).mpr (by omega)
    have hx := Nat.pow_le_pow_right (show 0 < ((limits P K d J M w S)).A by omega) h.pos
    rw [pow_one] at hx
    exact hz.trans ((show (label P K d) * J ≤ ((limits P K d J M w S)).A by omega).trans hx)
  · change ((limits P K d J M w S)).small ^ K ≤ w / 4
    have := Nat.le_mul_of_pos_left (((limits P K d J M w S)).small ^ K) (show 0 < 1 + ((limits P K d J M w S)).steps by omega)
    omega
  · change 3 * (K ^ (P.n * J) * 1) ≤ S.d
    rw [h.degree, mul_one]
    refine le_trans ?_ (growth P K d (J := J) (by omega)).1
    have hb' := P.b_pos
    exact (Nat.mul_le_mul_right _ (by decide : 3 ≤ 6)).trans (Nat.le_mul_of_pos_right _ (by positivity))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Horizon
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Horizon
variable {F : Type} [Field F] [Fintype F] {x y : Wire}
variable {P : Recipe F} {K d R B J M w : ℕ} {S : Setup F x y}
variable (h : Fit P K d R B J M w S)
include h

theorem Fit.dominate : 10000 ≤ ((2 ^ ((lane P K d) * J) : ℕ)) ∧ 2 ^ J ≤ ((2 ^ ((lane P K d) * J) : ℕ)) ∧ ((2 ^ ((lane P K d) * J) : ℕ)) ≤ ((2 ^ ((label P K d) * J) : ℕ)) ∧ ((limits P K d J M w S)).A ^ K ≤ ((2 ^ ((label P K d) * J) : ℕ)) := by
  have hx : 2 ^ J ≤ ((2 ^ ((lane P K d) * J) : ℕ)) := h.lanes.1.trans_eq h.degree
  have hi := dyad h.large.beats
  refine ⟨(by omega), hx, mono J (lane_label P K d), ?_⟩
  apply Regroup.raised
  unfold label
  rw [mul_comm K]
  gcongr
  exact (Nat.le_add_right _ _).trans (Nat.le_self_pow (by decide) _)

theorem Fit.terminalHeight : S.h = ((limits P K d J M w S)).steps * ((limits P K d J M w S)).r + (J ^ 2 + R * J) := by
  change S.h = P.n * J * P.group J + (J ^ 2 + R * J)
  rw [h.height, Recipe.blocks]
  ring

theorem Fit.reservePower : (100 + w + ((limits P K d J M w S)).small) ^ K ≤ 2 ^ (J ^ 2) ∧ w ≤ 2 ^ S.h := by
  obtain ⟨hx, hj, hxy, _⟩ := h.dominate
  have hw := h.headroom
  have hu := h.upper
  have hk := h.pos
  have hb : ((limits P K d J M w S)).small ≤ w := by
    have hsmall : ((limits P K d J M w S)).small ^ K ≤ w / 4 := h.enough.labels
    have hh := Nat.le_self_pow (by omega : K ≠ 0) ((limits P K d J M w S)).small
    omega
  have ht : 100 + w + ((limits P K d J M w S)).small ≤ 2 ^ (2 * B * J + 3) := by rw [pow_add]; omega
  have ha : (100 + w + ((limits P K d J M w S)).small) ^ K ≤ 2 ^ (J ^ 2) := calc
    _ ≤ (2 ^ (2 * B * J + 3)) ^ K := Nat.pow_le_pow_left ht _
    _ ≤ _ := by
      rw [← pow_mul]
      apply dyad
      have hJ := h.large.beats
      have hR := Nat.mul_le_mul_right J h.large.spare
      nlinarith only [hR, Nat.mul_le_mul_left K (show 1 ≤ J by omega)]
  refine ⟨ha, le_trans ?_ (ha.trans (dyad (by have := h.terminalHeight; omega)))⟩
  exact (by omega : w ≤ 100 + w + ((limits P K d J M w S)).small).trans (Nat.le_self_pow (by omega) _)

theorem Fit.hosts_bound : 2 ^ ((limits P K d J M w S)).host ≤ M * 2 ^ (((limits P K d J M w S)).steps * ((limits P K d J M w S)).r) * ((2 ^ ((lane P K d) * J) : ℕ)) ∧
    2 ^ (((limits P K d J M w S)).seats S.h) ≤ M * 2 ^ S.h * ((2 ^ ((lane P K d) * J) : ℕ)) := by
  have hj := h.large.beats
  have hs : 4 * 2 ^ (((limits P K d J M w S)).steps * ((limits P K d J M w S)).K) ≤ ((2 ^ ((lane P K d) * J) : ℕ)) := (growth P K d (by omega)).2
  have hm (t : ℕ) : 2 ^ (((limits P K d J M w S)).m + t + ((limits P K d J M w S)).steps * ((limits P K d J M w S)).K) ≤ M * 2 ^ t * ((2 ^ ((lane P K d) * J) : ℕ)) := calc
    _ = 2 ^ ((limits P K d J M w S)).m * 2 ^ t * 2 ^ (((limits P K d J M w S)).steps * ((limits P K d J M w S)).K) := by rw [pow_add, pow_add]
    _ ≤ (4 * M) * 2 ^ t * 2 ^ (((limits P K d J M w S)).steps * ((limits P K d J M w S)).K) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ h.padding)
    _ = M * 2 ^ t * (4 * 2 ^ (((limits P K d J M w S)).steps * ((limits P K d J M w S)).K)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ hs
  exact ⟨by rw [Limits.host, mul_add, ← add_assoc]; exact hm _, hm _⟩

private theorem phases : ((limits P K d J M w S)).steps * ((limits P K d J M w S)).cost S.h ≤ M * 2 ^ S.h * (2 * ((2 ^ ((lane P K d) * J) : ℕ)) * ((2 ^ ((label P K d) * J) : ℕ))) := by
  have hp := h.poly
  have hh : ((limits P K d J M w S)).steps * ((limits P K d J M w S)).small ^ K ≤ ((2 ^ ((label P K d) * J) : ℕ)) :=
    (Nat.mul_le_mul_right _ (Nat.le_add_left _ 1)).trans (by omega)
  have hi : ((limits P K d J M w S)).steps ≤ ((2 ^ ((label P K d) * J) : ℕ)) := by
    obtain ⟨_, hx, hy, _⟩ := h.dominate
    have := h.factors
    change P.n * J ≤ ((2 ^ ((label P K d) * J) : ℕ))
    omega
  have ht : ((limits P K d J M w S)).host + J ^ 2 ≤ ((limits P K d J M w S)).seats S.h := by
    have := h.terminalHeight
    unfold Limits.host Limits.seats
    rw [mul_add]
    omega
  have hw : 2 ^ ((limits P K d J M w S)).host * (100 + w + ((limits P K d J M w S)).small) ^ K ≤ 2 ^ (((limits P K d J M w S)).seats S.h) := calc
    _ ≤ 2 ^ ((limits P K d J M w S)).host * 2 ^ (J ^ 2) := Nat.mul_le_mul_left _ h.reservePower.1
    _ ≤ _ := by rw [← pow_add]; exact dyad ht
  have hs := h.hosts_bound.2
  change ((limits P K d J M w S)).steps * (2 ^ ((limits P K d J M w S)).host * (100 + w + ((limits P K d J M w S)).small) ^ K + 2 ^ (((limits P K d J M w S)).seats S.h) * ((limits P K d J M w S)).small ^ K) ≤ _
  calc
    _ = ((limits P K d J M w S)).steps * (2 ^ ((limits P K d J M w S)).host * (100 + w + ((limits P K d J M w S)).small) ^ K) + 2 ^ (((limits P K d J M w S)).seats S.h) * (((limits P K d J M w S)).steps * ((limits P K d J M w S)).small ^ K) := by ring
    _ ≤ ((2 ^ ((label P K d) * J) : ℕ)) * (M * 2 ^ S.h * ((2 ^ ((lane P K d) * J) : ℕ))) + (M * 2 ^ S.h * ((2 ^ ((lane P K d) * J) : ℕ))) * ((2 ^ ((label P K d) * J) : ℕ)) := Nat.add_le_add (Nat.mul_le_mul hi (hw.trans hs)) (Nat.mul_le_mul hs hh)
    _ = _ := by ring

theorem Fit.cost : Snapshot.sweepCost S (Stack.initialTemplate S w M) + ((limits P K d J M w S)).steps * ((limits P K d J M w S)).cost S.h + (S.format (Stack.initialTemplate S w M)).width ≤
    M * 2 ^ S.h * 2 ^ (result P K d R * J) := by
  obtain ⟨hx, hx', hy, _⟩ := h.dominate
  have hF := h.factors
  have hM := h.hosts
  have hw := h.headroom
  have hpre := Stack.start_bound (S := S) (w := w) (M := M)
    (by omega : 8 ≤ ((2 ^ ((lane P K d) * J) : ℕ))) le_rfl (by omega) (by omega) h.names h.degree.le (by omega) (by omega)
  have hinit : Snapshot.sweepCost S (Stack.initialTemplate S w M) + (S.format (Stack.initialTemplate S w M)).width ≤ M * 2 ^ S.h * (4800 * ((2 ^ ((lane P K d) * J) : ℕ)) ^ 3) := calc
    _ ≤ _ := hpre
    _ ≤ 600 * ((2 ^ ((lane P K d) * J) : ℕ)) ^ 3 * ((4 * M) * 2 ^ S.h) + 600 * ((2 ^ ((lane P K d) * J) : ℕ)) ^ 3 * (4 * M) * 2 ^ S.h := by
      have hm : 2 ^ ((Stack.initialTemplate S w M)).scheme.m ≤ 4 * M := h.padding
      have hd := h.reservePower.2
      have he : ((2 ^ ((lane P K d) * J) : ℕ)) ≤ ((2 ^ ((lane P K d) * J) : ℕ)) ^ 3 := Nat.le_self_pow (by decide) _
      rw [pow_add]
      exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hm))
        (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left _ he) hm) hd)
    _ = _ := by ring
  have hc : 4800 * ((2 ^ ((lane P K d) * J) : ℕ)) ^ 3 + 2 * ((2 ^ ((lane P K d) * J) : ℕ)) * ((2 ^ ((label P K d) * J) : ℕ)) ≤ ((2 ^ ((lane P K d) * J) : ℕ)) ^ 4 * ((2 ^ ((label P K d) * J) : ℕ)) := calc
    _ ≤ 4800 * ((2 ^ ((lane P K d) * J) : ℕ)) ^ 3 * ((2 ^ ((label P K d) * J) : ℕ)) + 2 * ((2 ^ ((lane P K d) * J) : ℕ)) ^ 3 * ((2 ^ ((label P K d) * J) : ℕ)) := Nat.add_le_add (Nat.le_mul_of_pos_right _ (by positivity))
      (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) _)))
    _ = 4802 * (((2 ^ ((lane P K d) * J) : ℕ)) ^ 3 * ((2 ^ ((label P K d) * J) : ℕ))) := by ring
    _ ≤ ((2 ^ ((lane P K d) * J) : ℕ)) * (((2 ^ ((lane P K d) * J) : ℕ)) ^ 3 * ((2 ^ ((label P K d) * J) : ℕ))) := Nat.mul_le_mul_right _ (by omega)
    _ = _ := by ring
  have hd : ((2 ^ ((lane P K d) * J) : ℕ)) ^ 4 * ((2 ^ ((label P K d) * J) : ℕ)) ≤ 2 ^ (result P K d R * J) := by
    rw [← pow_mul, ← pow_add, show (lane P K d) * J * 4 + (label P K d) * J = (4 * (lane P K d) + (label P K d)) * J by ring]
    exact mono _ (by unfold result; omega)
  rw [add_right_comm]
  exact (Nat.add_le_add hinit (phases h)).trans (by rw [← mul_add]; exact Nat.mul_le_mul_left _ (hc.trans hd))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Horizon
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
open Assembly

variable {F : Type} [Field F] {x y : Wire}
    {D : Dimensions} {G : Diagram F x y} {name : Stack.Outer x y ↪ (Fin D.e → Bool)}
    {cap discount k Δ : ℕ} {T : Template F}
    {P : Budget} {M C c e R J w a l : ℕ}

theorem transfer (hn : Nonempty G.V) (hj : 20 ≤ J) (hl : 1 ≤ l) (ha : l ≤ a)
    (hc : 3 * l ≤ c) (he : 5 * a ≤ e) (hr : R ≤ a) (hw : 1 ≤ w)
    (ht : T.scheme.h = k + R * J) (hh : T.scheme.h ≤ D.h)
    (hk : T.scheme.k = 0) (hm : T.scheme.m + k ≤ 3 * w) (hw' : D.e ≤ 3 * w)
    (hd : T.scheme.d ≤ l * J) (hd' : D.d ≤ ((2 ^ (l * J) : ℕ))) (hh' : D.h ≤ ((2 ^ (a * J) : ℕ)))
    (tag : T.scheme.ℓ ≤ ((2 ^ (a * J) : ℕ))) (spans : 2 ^ T.scheme.e ≤ ((2 ^ (a * J) : ℕ))) (cnt : T.count ≤ ((2 ^ (a * J) : ℕ)))
    (hosts : 2 ^ T.scheme.m ≤ M * 2 ^ (D.h - T.scheme.h) * ((2 ^ (l * J) : ℕ)))
    (reach : P.reach * D.q ≤ 2 ^ (R * J)) (load : P.load ≤ 2 ^ (c * J) * D.b)
    (width : P.width ≤ C * (D.copies : ℝ) * ((1 / 2 : ℝ) ^ J * M + (wd x + wd y : ℕ)))
    {X : Assembly.Snapshot.{1} F ((D.setup G name cap discount)).input ((D.setup G name cap discount)).output}
    {u n : ℕ} (labels : Finset (Table F)) (few : labels.card ≤ 2 ^ (w / 4))
    (small : ∀ v ∈ labels, Processor.arity v ≤ w / 4)
    (f : Transforms F u (Allowed F w ∪ (labels : Set (Table F))) X (frame (D.setup G name cap discount) T D.z Δ P) n)
    (first : X.state) (code : X.port.obj) (enc : ∀ i j, X.encode first i j = code)
    (eq : X.eval first = MatrixExponent.power G.eval D.copies)
    (hcost : n + X.port.width ≤ M * 2 ^ D.h * ((2 ^ (a * J) : ℕ))) :
    Nonempty (Transfer G D M C c e R J w) := by
  have hp {i j : ℕ} (h : i ≤ j) : (2 : ℕ) ^ (i * J) ≤ 2 ^ (j * J) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)
  have large : 1000000 ≤ ((2 ^ (l * J) : ℕ)) := calc
    _ ≤ 2 ^ 20 := by norm_num
    _ ≤ _ := Nat.pow_le_pow_right (by decide) (hj.trans (Nat.le_mul_of_pos_left _ hl))
  have ha' := hp ha
  have hf : ((target T.scheme k)).h = R * J := by change T.scheme.h - k = _; omega
  have hs := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  obtain ⟨Y, V, hy, net, ok⟩ := terminal (name := name) (k := k) hn (by omega) hh
    (Ready (S := (D.setup G name cap discount)) Δ P) (by change P.reach * D.q ≤ 2 ^ ((target T.scheme k)).h; rwa [hf]) (fun _ r => r.tracks) (le_max_left 3 u)
    (Allowed F w ∪ (labels : Set (Table F)))
  have f' := (f.widen (le_max_right 3 u) Set.Subset.rfl).comp net
  refine ⟨⟨X, Y, _, _, labels, few, small, f', first, code, enc, eq, ?_, (target T.scheme k), ?_, ?_, ?_, ?_, _, ?_, V, ?_⟩⟩
  · have hpre := format_bound (S := (D.setup G name cap discount)) (T := T) (by omega : 2 ≤ ((2 ^ (l * J) : ℕ))) ha' hw hk
      (by omega : T.scheme.m ≤ 3 * w) hw' hs hd' hh' tag spans cnt
    have hpost := tape_bound (S := (D.setup G name cap discount)) (N := (target T.scheme k)) (by omega : 2 ≤ ((2 ^ (l * J) : ℕ))) ha' hw hk
      hm hw' hs hd' hh' tag spans
    have bound := expenses large ha' ht hh hosts hcost hpre (hy.le.trans hpost)
    have hsmall := Nat.mul_le_mul_left (M * 2 ^ D.h) (raised (J := J) he)
    have hlong := Nat.mul_le_mul_right w (Nat.mul_le_mul_left (M * 2 ^ (D.h - R * J)) (raised (J := J) hc))
    exact (by omega : _ ≤ (n + X.port.width) + 1000 * ((((D.setup G name cap discount)).format T).width + Y.port.width) + Y.port.width).trans
      (bound.trans (Nat.add_le_add hsmall hlong))
  · change 2 ^ (T.scheme.m + k) * 2 ^ (R * J) ≤ _
    rw [← pow_add, add_assoc, ← ht]
    exact (capacities ht hh hosts).1.trans (Nat.mul_le_mul_left _ (hp (by omega)))
  · rw [hf]
    exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  · exact hd.trans (Nat.mul_le_mul_right J (by omega))
  · exact tag.trans (hp (by omega))
  · calc
      _ ≤ 100 * ((2 ^ (a * J) : ℕ)) ^ 3 * 2 ^ ((target T.scheme k)).h := meta_bound (S := (D.setup G name cap discount)) (N := (target T.scheme k)) (by omega) hk
        (hd'.trans ha') hh' tag spans
      _ ≤ ((2 ^ (a * J) : ℕ)) * ((2 ^ (a * J) : ℕ)) ^ 3 * ((2 ^ (a * J) : ℕ)) := by rw [hf]; exact Nat.mul_le_mul (Nat.mul_le_mul_right _ (by omega)) (hp hr)
      _ = ((2 ^ (a * J) : ℕ)) ^ 5 := by ring
      _ ≤ _ := raised he
  · intro i p q
    obtain ⟨v, t, ready, hx, load', heval, hv⟩ := ok i p q
    refine ⟨t, ?_, ?_, heval, hv⟩
    · rw [hx]
      exact ready.width.trans width
    · apply load'
      intro v b
      refine (ready.bounded.2.2 v b).trans ?_
      exact_mod_cast Nat.mul_le_mul_right D.z load

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Horizon
open Assembly
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire}
variable {P : Recipe F} {K d R B J M w C : ℕ} {S : Setup F x y}

private theorem width (h : Fit P K d R B J M w S) (hc : P.C ≤ C) :
    let L := limits P K d J M w S
    (1 / 2 : ℝ) ^ J * L.start.width + P.C * (S.fringe.Z + L.σ) ≤
      (3 + 2 * C : ℕ) * (S.count : ℝ) * ((1 / 2 : ℝ) ^ J * M + (wd x + wd y : ℕ)) := by
  let L := limits P K d J M w S
  have hz : 0 ≤ S.fringe.Z := add_nonneg (Finset.sum_nonneg (fun i _ => S.fringe.nonneg i)) S.fringe.reserve_nonneg
  have hσ : 0 ≤ L.σ := by change 0 ≤ (1 / 2 : ℝ) ^ J * M * S.count; positivity
  have hb : P.C * (S.fringe.Z + L.σ) ≤ C * ((S.count : ℝ) * (wd x + wd y : ℕ) + 2 * L.σ) :=
    mul_le_mul hc (by linarith only [h.exterior]) (by positivity) (by positivity)
  change (1 / 2 : ℝ) ^ J * (3 * (M : ℝ) * S.count) + P.C * (S.fringe.Z + L.σ) ≤ _
  refine (add_le_add_right hb _).trans ?_
  change _ + C * ((S.count : ℝ) * (wd x + wd y : ℕ) + 2 * ((1 / 2 : ℝ) ^ J * M * S.count)) ≤ _
  rw [show ((3 + 2 * C : ℕ) : ℝ) = 3 + 2 * C by norm_cast]
  nlinarith only [show 0 ≤ (3 + (C : ℝ)) * (S.count : ℝ) * (wd x + wd y : ℕ) by positivity]

variable {D : Dimensions} {G : Diagram F x y}
    {name : Stack.Outer x y ↪ (Fin D.e → Bool)} {budget discount : ℕ}

theorem collected (h : Fit P K d R B J M w (D.setup G name budget discount)) (hc : P.C ≤ C)
    (hn : Nonempty G.V) (hq : 2 ^ ((lane P K d) * J) * D.q ≤ 2 ^ (R * J))
    (z : Completion (D.setup G name budget discount) (limits P K d J M w (D.setup G name budget discount)) ((Stack.initialTemplate (D.setup G name budget discount) w M)).sweep (Stack.initialBudget (D.setup G name budget discount) M)
      ((D.setup G name budget discount)).U D.z 8 8 d 0 (P.n * J) ((1 / 2) ^ J) P.C) :
    Nonempty (Transfer G D M (3 + 2 * C) (3 * (lane P K d)) (5 * (result P K d R)) R J w) := by
  have hj := h.large.beats
  have hl := lane_min P K d
  obtain ⟨hx, hx', hy, hy'⟩ := h.dominate
  have hf := h.factors
  have hw := h.headroom
  have hz : ((D.setup G name budget discount)).z ∣ ((D.setup G name budget discount)).U := dvd_mul_left _ _
  have hU : 0 < ((D.setup G name budget discount)).U := Nat.mul_pos D.bpos D.zpos
  obtain ⟨X, i, b, hX, hi, hb, net⟩ := Stack.begin_frame (D.setup G name budget discount) w M h.trivalent hn
    (by have := h.diagram; omega) hU hz (by rw [h.degree]; omega)
  let L := insert (Snapshot.sweepTable (Stack.initialTemplate (D.setup G name budget discount) w M)) z.labels
  let allowed := Allowed F w ∪ (L : Set (Table F))
  let scale := max (3 + 2 * Stack.length F) z.scale
  have h₁ := net.widen (v := scale) (L' := allowed) (le_max_left ..)
    (Set.singleton_subset_iff.mpr (.inr (Finset.mem_insert_self ..)))
  have h₂ := z.transfer.widen (v := scale) (L' := allowed) (le_max_right ..)
    (Set.union_subset_union_right _ (Finset.subset_insert ..))
  have ht : Inside (D.setup G name budget discount) (limits P K d J M w (D.setup G name budget discount)) z.next z.budget D.z d ((limits P K d J M w (D.setup G name budget discount))).steps := by
    rw [show ((limits P K d J M w (D.setup G name budget discount))).steps = P.n * J from rfl]
    simpa only [zero_add] using z.inside
  have hh : z.next.scheme.h + ((limits P K d J M w (D.setup G name budget discount))).steps * ((limits P K d J M w (D.setup G name budget discount))).r = D.h := ht.height
  have hheight : D.h = ((limits P K d J M w (D.setup G name budget discount))).steps * ((limits P K d J M w (D.setup G name budget discount))).r + (J ^ 2 + R * J) := h.terminalHeight
  have hu : z.next.scheme.m ≤ ((limits P K d J M w (D.setup G name budget discount))).host := ht.upper
  have htop : ((limits P K d J M w (D.setup G name budget discount))).host + K * (D.h + 1) ≤ 2 * w := h.address.1
  have ha' : 2 ^ ((label P K d) * J) ≤ 2 ^ ((result P K d R) * J) := mono _ (by unfold result; omega)
  have hpoly := h.poly
  have hsize : D.h ≤ 2 ^ J := by
    have ht' : ((D.setup G name budget discount)).h ≤ 2 ^ J := by omega
    exact ht'
  refine Regroup.transfer (k := J ^ 2) (l := lane P K d) (a := result P K d R)
    (name := name) (cap := budget) (discount := discount)
    hn hj (by omega) (by unfold result; omega) le_rfl le_rfl (by unfold result; omega)
    (by omega) (by omega) (by omega) ht.single (by omega) h.names ?_ h.degree.le
    (hsize.trans (hx'.trans (hy.trans ha'))) ?_ (ht.spans.trans (hy'.trans ha'))
    (ht.counters.trans (hy'.trans ha')) ?_ ?_ ?_ (z.width.trans (width h hc))
    L ?_ ?_ (h₁.comp h₂) i b hb hi ?_
  · have hd : d ≤ (lane P K d) := by unfold lane; omega
    exact ht.degree.trans (hd.trans (Nat.le_mul_of_pos_right _ (by omega)))
  · exact ht.bits.trans ((by omega : ((limits P K d J M w (D.setup G name budget discount))).code ≤ 2 ^ ((label P K d) * J)).trans ha')
  · rw [show D.h - z.next.scheme.h = ((limits P K d J M w (D.setup G name budget discount))).steps * ((limits P K d J M w (D.setup G name budget discount))).r by omega]
    exact (dyad hu).trans h.hosts_bound.1
  · have ht' : z.budget.reach ≤ 2 ^ ((lane P K d) * J) :=
      (ht.origins.trans ((Nat.le_mul_of_pos_left _ (by decide : 0 < 3)).trans h.enough.origins)).trans_eq h.degree
    exact (Nat.mul_le_mul_right _ ht').trans hq
  · have hp : K ^ (P.n * J) * ((limits P K d J M w (D.setup G name budget discount))).start.load ≤ 2 ^ ((lane P K d) * J) := by
      rw [h.unit_load, ← mul_assoc, mul_comm _ 6]
      exact (growth P K d (by omega)).1
    exact (ht.load.trans hp).trans ((mono J (by omega)).trans (Nat.le_mul_of_pos_right _ D.bpos))
  · have sz := Finset.card_insert_le (Snapshot.sweepTable (Stack.initialTemplate (D.setup G name budget discount) w M)) z.labels
    have hh' : z.labels.card ≤ (1 + ((limits P K d J M w (D.setup G name budget discount))).steps) * ((limits P K d J M w (D.setup G name budget discount))).small ^ K :=
      z.few.trans (Nat.mul_le_mul_right _ (Nat.le_add_left _ 1))
    have hl' : L.card ≤ w / 4 := by unfold L; omega
    exact hl'.trans (Nat.lt_two_pow_self (n := w / 4)).le
  · intro q hq'
    rcases Finset.mem_insert.mp hq' with rfl|hq'
    · change wd (word (Coloring.Format.addr (Stack.length F)).width) +
        wd (word (Coloring.Format.addr (Stack.length F)).width) ≤ w / 4
      rw [wd_word, Coloring.Format.width_addr]
      have he := dyad (show J + 1 ≤ (lane P K d) * J by nlinarith only [hj, hl])
      rw [pow_succ] at he
      omega
    · exact (z.small _ hq').trans h.enough.labels
  · rw [hX]
    refine le_trans ?_ h.cost
    exact Nat.add_le_add_right (Nat.add_le_add_left z.cost _) _

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Horizon
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Filter Horizon

variable {F : Type} [Field F] [Fintype F]

private theorem complete {x y : Wire} {S : Setup F x y} {P : Recipe F}
    {K d R B J M w : ℕ} (h : Fit P K d R B J M w S) (hd : 3 ≤ d)
    (q : Sequence F K 8 8 d d (P.b ^ J) (P.n * J) ((1 / 2) ^ J) P.C) :
    Nonempty (Completion S (limits P K d J M w S) (Stack.initialTemplate S w M).sweep
      (Stack.initialBudget S M) S.U S.z 8 8 d 0 (P.n * J) ((1 / 2) ^ J) P.C) := by
  let L := limits P K d J M w S
  have hz : S.z ∣ S.U := by rw [h.size]; exact dvd_mul_left _ _
  have hl : Stack.length F + 1 ≤ L.A := by
    have := h.factors
    have hx : 2 ^ J ≤ L.A := h.lanes.1.trans h.lanes.2
    omega
  have ht := Stack.first_inside S L M d h.enough hd rfl rfl hz hl
  have hσ : 0 ≤ L.σ := by change 0 ≤ (1 / 2 : ℝ) ^ J * M * S.count; positivity
  exact q.run h.enough hσ ht (by rw [zero_add]; exact le_rfl) h.size h.zpos (dvd_refl _) (dvd_refl _) le_rfl

theorem encoded_of_rules (ht : ¬Tagged.Hard F) (hgroup : SubroundRule F) (hreset : ResetRule F) :
    Encoded F := by
  obtain ⟨P, K, d, hK, hd, hH, seq⟩ := sequence_recipe ht hgroup hreset
  obtain ⟨C, hC⟩ := exists_nat_gt P.C
  let l := lane P K d
  refine ⟨P, 3 + 2 * C, 3 * l, l, by omega, ?_⟩
  intro Q R V _ hR _
  refine ⟨5 * result P K d R, ?_⟩
  intro B hB
  have hg : label P K d + 10 ≤ B := by unfold result at hB; omega
  filter_upwards [large P K d R B] with J hJ
  intro w z T hQ hV hh hz hv hlo hhi hwidth _ x y G M hn htri hsize hM hM'
  let D := P.dimensions w J z (R + J) Q V (2 ^ (l * J)) T hQ hV hh hz hv
  have hj := hJ.beats
  have hw : 100 ≤ w := by
    have hb : J ≤ B * J := Nat.le_mul_of_pos_left _ (by omega)
    have := (dyad (hj.trans hb)).trans hlo
    omega
  obtain ⟨hm, hp⟩ := Stack.hostCount hw hM hM'
  obtain ⟨e⟩ := Stack.name_exists (x := x) (y := y)
    (by omega : wd x + wd y ≤ M) ((le_max_right _ _).trans hm)
  let S := D.setup G e (cap P K J M D.copies) (P.group J)
  have hu : S.U ≤ w := by
    change P.b ^ J * D.z ≤ w
    rw [Recipe.dimensions_z]
    refine le_trans ?_ hwidth
    rw [← mul_assoc 16, mul_assoc (16 * 2 ^ (Q * J))]
    exact Nat.le_mul_of_pos_left _ (by positivity)
  have h : Fit P K d R B J M w S :=
    ⟨hJ, hK, hH, hg, rfl, rfl, D.zpos, hu, rfl, by change 2 * w ≤ _; omega,
      rfl, rfl, htri, hsize, hm, hp, hlo, hhi⟩
  obtain ⟨t⟩ := complete h hd (seq J (by omega))
  have hr : 2 ^ (l * J) * D.q ≤ 2 ^ (R * J) := by
    change 2 ^ (l * J) * 2 ^ (Q * J) ≤ _
    rw [← pow_add, ← add_mul]
    exact mono J (by omega)
  exact collected h hC.le hn hr t

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end
end

section
universe u

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Filter Prices.Motion

variable {F : Type} [Field F] {q : ℕ} {K l : ℝ}

theorem pack (h : Folding.Folds K) (hK : 1 ≤ K) (hl : 1 ≤ l) (hq : (q : ℝ) = l * l) :
    ∀ᶠ d : ℕ in atTop, ∀ M : Matrix (Fin d) (Fin d) F,
      Packed (matPower (fun _ : Fin q => matPower (fun _ : Fin (2 ^ q) => M)))
        (((d : ℝ) ^ (2 ^ q : ℕ)) ^ ((q : ℝ) - 1 / 2)) (((d : ℝ) ^ (2 ^ q : ℕ)) ^ (4 * (K + 4) * l)) := by
  let C := K + 4
  have hC : 1 ≤ C := by unfold C; linarith
  have hq' : 0 < (q : ℝ) := by rw [hq]; positivity
  have ht : (q : ℝ) ≤ (2 : ℝ) ^ q := by exact_mod_cast (Nat.lt_pow_self (by decide : 1 < 2) (n := q)).le
  have hs (i : Fin q) := h.grid (F := F) hK q (r := (i.val + 1 : ℕ) / (q : ℝ)) (by positivity)
    ((div_le_one hq').mpr (by exact_mod_cast i.isLt)) (by
      rw [div_mul_eq_mul_div, le_div_iff₀ hq', one_mul]
      exact ht.trans (le_mul_of_one_le_left (by positivity) (by exact_mod_cast Nat.succ_pos i.val)))
  have hg := (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 1, eventually_all.mpr hs,
    hg.eventually_ge_atTop ((2 * ((q : ℝ) + 1)) ^ q)] with d hd hn hn' M
  let n := 2 ^ q
  let D := (d : ℝ) ^ n
  have hd' : 1 ≤ (d : ℝ) := by exact_mod_cast hd
  have hD : 1 ≤ D := one_le_pow₀ hd'
  have hfactor : (2 * ((q : ℝ) + 1)) ^ q ≤ D ^ (1 / 2 : ℝ) :=
    hn'.trans (Real.rpow_le_rpow (by positivity) (le_self_pow₀ hd' (by unfold n; positivity)) (by norm_num))
  have H := collect (M := matPower (fun _ : Fin n => M))
    hD (by simp [D]) hl hq hC (fun j hj hj' => by
      simpa only [Nat.sub_add_cancel hj] using hn ⟨j - 1, by omega⟩ M)
  have hh {a b : ℝ} (hab : 1 / 2 + a ≤ b) : (2 * ((q : ℝ) + 1)) ^ q * D ^ a ≤ D ^ b := by
    apply le_trans (mul_le_mul_of_nonneg_right hfactor (by positivity))
    change D ^ (1 / 2 : ℝ) * D ^ a ≤ D ^ b
    rw [← Real.rpow_add (by linarith)]
    exact Real.rpow_le_rpow_of_exponent_le hD hab
  obtain ⟨A, B, he, ha, hb⟩ := H
  have hp : (2 * ((q : ℝ) + 1)) ^ q * D ^ (3 * C * l) ≤ D ^ (4 * C * l) := hh (by nlinarith)
  exact ⟨A, B, he, ha.mono hp, hb.mono (hh (by linarith)) hp⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior

private theorem tile_seed {F : Type*} [Field F] {G A H E C : Type}
    [Fintype G] [Fintype A] [Fintype H] [Fintype E] [Fintype C]
    (S : Seed F G A H E C) {b a g n : ℕ}
    (hg : Fintype.card G = g * g) (ha : Fintype.card A = a)
    (hb : 0 < b) (hn : 0 < n)
    (hgap : 2 ^ b * Fintype.card G * Fintype.card H * 2 < Fintype.card H ^ b)
    (herr : 2 ^ (b + 1) * Fintype.card E ≤ Fintype.card (Out G A)) :
    let q := (g * a) ^ b
    ∃ r, 2 ^ n * r ≤ q ^ n * q ^ n ∧ PrivateProducts F (q ^ n) (q ^ n) (2 ^ n) r := by
  classical
  intro q
  obtain ⟨r, hsize, hpriv⟩ := S.amplify hb hgap herr hn
  let m := b * n
  have he : q ^ n = g ^ m * a ^ m := by unfold q m; rw [← pow_mul, mul_pow]
  have hG : Fintype.card (Pos (g ^ m) (g ^ m)) = Fintype.card (Fin (b * n) → G) := by
    simp [Pos, hg, m, mul_pow]
  have hA : Fintype.card (Fin (a ^ m)) = Fintype.card (Fin (b * n) → A) := by simp [ha, m]
  rw [he]
  refine ⟨r, hsize.trans_eq ?_, tile (Fintype.equivOfCardEq hG) (Fintype.equivOfCardEq hA)
    (Equiv.refl _) hpriv⟩
  simp only [Out, Fintype.card_prod, hg, ha, mul_pow, m]
  ring

theorem thin : ∃ S : ℕ, 2 ≤ S ∧ ∀ (F : Type u) [Field F] (n : ℕ), 0 < n →
    ∃ r : ℕ, 2 ^ n * r ≤ S ^ n * S ^ n ∧ PrivateProducts F (S ^ n) (S ^ n) (2 ^ n) r := by
  classical
  obtain ⟨l, hl⟩ : ∃ l : ℕ, l + 1 = 1024 * 1024 := ⟨1048575, by norm_num⟩
  have : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  let K := ZMod 17
  have hK : Fintype.card K = 17 := ZMod.card _
  have hH : Fintype.card Kˣ = 16 := by rw [Fintype.card_units, hK]
  let a := 17 ^ l
  have ha : 0 < a := by unfold a; positivity
  let S := (1024 * a) ^ 10
  have hS : 2 ≤ S := by
    apply le_trans (b := 1024 * a) (by omega)
    exact Nat.le_self_pow (by decide) _
  refine ⟨S, hS, ?_⟩
  intro F _ n hn
  apply tile_seed (blockSeed F K l) (b := 10) (g := 1024) (a := a)
    (by simpa using hl) (by simp [hK, a]) (by decide) hn
  · rw [Fintype.card_fin, hH, hl]
    norm_num
  · simp only [Out, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hK]
    rw [pow_succ (17 * 17), mul_pow, hl]
    have h : 2 ^ 11 * (17 * 17) ≤ 1024 * 1024 := by norm_num
    rw [mul_comm (17 ^ l * 17 ^ l), ← mul_assoc]
    exact Nat.mul_le_mul_right _ h

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Finset Prices.Motion Border
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {M : Matrix T T F} {i j k d : ℕ}

def Decoded (M : Matrix T T F) (i j k : ℕ) : Prop :=
  ∃ (row : Pos i j → T) (P : T → Product F (Pos i k) (Pos k j)),
    ∀ z x y, matrix F i j k z x y = ∑ t, M (row z) t * (P t).apply x y

theorem decoder (h : RankLE F i j k d) (ha : i * j ≤ d) :
    ∃ M : Matrix (Fin d) (Fin d) F, Decoded M i j k := by
  obtain ⟨a, b, c, he⟩ := h
  let row : Pos i j ↪ Fin d := finProdFinEquiv.toEmbedding.trans (Fin.castLEEmb ha)
  let M := Function.extend row (fun z t => c t z) (fun _ _ => 0)
  refine ⟨M, row, fun t => ⟨a t, b t⟩, fun z x y => ?_⟩
  simpa only [matrix, Product.apply, M, row.injective.extend_apply, mul_comm] using (he x y z).symm

theorem Decoded.pow (h : Decoded M i j k) (n : ℕ) :
    Decoded (matPower (fun _ : Fin n => M)) (i ^ n) (j ^ n) (k ^ n) := by
  obtain ⟨row, P, he⟩ := h
  refine ⟨fun z l => row (digit z l), fun t => ⟨fun x => ∏ l, (P (t l)).left (digit x l),
    fun y => ∏ l, (P (t l)).right (digit y l)⟩, fun z x y => ?_⟩
  have hm : matrix F (i ^ n) (j ^ n) (k ^ n) z x y =
      ∏ l, matrix F i j k (digit z l) (digit x l) (digit y l) := by
    simpa only [coefficients, WPower, prod_const_one, matrix] using
      (coefficients_pow (fun _ _ _ => (1 : F)) n x y z).symm
  rw [hm]
  simp only [he, matPower, Product.apply, Fintype.prod_sum, prod_mul_distrib]

private theorem Rows.short {Z X Y : Type} {A : Matrix Z T F} {p : ℝ} (h : Rows A p)
    (P : T → Product F X Y) (z : Z) : ∃ a : Fin ⌊p⌋₊ → Product F X Y, ∀ x y,
      ∑ t, A z t * (P t).apply x y = ∑ l, (a l).apply x y := by
  let s : Finset T := {t | A z t ≠ 0}
  have hs : s.card ≤ ⌊p⌋₊ := Nat.le_floor (h z)
  let e : Fin ⌊p⌋₊ ≃ ↥s ⊕ Fin (⌊p⌋₊-s.card) := Fintype.equivOfCardEq (by simp; omega)
  let Q : ↥s ⊕ Fin (⌊p⌋₊-s.card) → Product F X Y :=
    Sum.elim (fun t => ⟨fun x => A z t * (P t).left x, (P t).right⟩) (fun _ => ⟨0, 0⟩)
  refine ⟨Q ∘ e, fun x y => ?_⟩
  simp only [Function.comp_apply]
  rw [e.sum_comp (fun t => (Q t).apply x y), Fintype.sum_sum_type]
  simp only [Q, Sum.elim_inl, Sum.elim_inr, Product.apply, Pi.zero_apply, zero_mul, sum_const_zero, add_zero, mul_assoc]
  rw [sum_coe_sort s (fun t => A z t * ((P t).left x * (P t).right y))]
  symm
  apply sum_subset (subset_univ _)
  intro t _ ht
  have hz : A z t = 0 := by simpa [s] using ht
  simp [hz]

theorem Decoded.slots {r p : ℝ} (h : Decoded M i j k) (hp : Packed M r p) :
    ∃ e : ℕ, (e : ℝ) ≤ r ∧ Slots (matrix F i j k) e ⌊p⌋₊ := by
  obtain ⟨row, P, he⟩ := h
  obtain ⟨A, B, hM, ha, e, he', L, R, hB, hR⟩ := hp
  choose a h₁ using ha.short P
  choose b h₂ using hR.short P
  refine ⟨e, he', Sum.elim (a ∘ row) b, fun z => L (row z), fun z x y => ?_⟩
  rw [he, hM, hB]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.comp_apply, ← h₁, ← h₂, Matrix.add_apply,
    Matrix.mul_apply, add_mul, sum_add_distrib, sum_mul, mul_sum, mul_assoc]
  rw [sum_comm]

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
open Filter

variable {F : Type} [Field F] {m d q : ℕ} {x y C l : ℝ}

structure Signals (F : Type) [Field F] (T x y q p : ℝ) where
  i : ℕ
  j : ℕ
  k : ℕ
  r : ℕ
  s : ℕ
  size : T ^ q ≤ (i : ℝ) * j
  rows : (i : ℝ) ≤ T ^ (x * q + 1)
  cols : (j : ℝ) ≤ T ^ (y * q + 1)
  inner : T ^ (x * y * q) ≤ k
  count : (r : ℝ) ≤ T ^ (q - 1 / 4)
  width : (s : ℝ) ≤ T ^ p
  sums : Slots (matrix F i j k) r s

private theorem signals_of_packed (n : ℕ) (hC : 1 ≤ C) (hl : 1 ≤ l)
    (hq : (q : ℝ) = l * l) (hm : 2 ≤ m) (hxy : x + y = 1)
    (hr : RankLE F (side m x) (side m y) (side m (x * y)) d)
    (hs : (d : ℝ) ≤ (m : ℝ) ^ (1 + 1 / (8 * (q : ℝ))))
    (hp : ∀ M : Matrix (Fin d) (Fin d) F,
      Packed (Prices.Motion.matPower (fun _ : Fin q => Prices.Motion.matPower (fun _ : Fin n => M)))
        (((d : ℝ) ^ n) ^ ((q : ℝ) - 1 / 2)) (((d : ℝ) ^ n) ^ (4 * C * l))) :
    Nonempty (Signals F ((m : ℝ) ^ n) x y q (8 * C * l)) := by
  have hq' : 1 ≤ (q : ℝ) := by rw [hq]; nlinarith
  have hm' : 1 ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hm₀ : 0 < (m : ℝ) := zero_lt_one.trans_le hm'
  have ha := hr.area (side_pos (by omega) _)
  have ha' : (side m x : ℝ) * side m y ≤ d := by exact_mod_cast ha
  have harea : (m : ℝ) ≤ (side m x : ℝ) * side m y := by
    calc
      _ = (m : ℝ) ^ x * (m : ℝ) ^ y := by rw [← Real.rpow_add hm₀, hxy, Real.rpow_one]
      _ ≤ _ := mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
  let u : ℝ := 1 / (8 * q)
  have hu : u * q = 1 / 8 := by unfold u; field_simp
  have hu' : 0 ≤ u := by unfold u; positivity
  have hu'' : u ≤ 1 := by nlinarith
  have outer (a b : ℝ) (hab : a + b = 1) (hh : (side m a : ℝ) * side m b ≤ d) :
      (side m a : ℝ) ≤ (m : ℝ) ^ (a + u) := by
    apply le_of_mul_le_mul_right _ (show 0 < (m : ℝ) ^ b by positivity)
    rw [← Real.rpow_add hm₀, show a + u + b = 1 + u by linarith]
    exact (mul_le_mul_of_nonneg_left (Nat.le_ceil _) (by positivity)).trans (hh.trans hs)
  obtain ⟨M, hM⟩ := decoder hr ha
  have hn := hp M
  let T := (m : ℝ) ^ n
  have hT : 1 ≤ T := one_le_pow₀ hm'
  obtain ⟨e, he, hS⟩ := ((hM.pow n).pow q).slots hn
  have hs' {a b : ℝ} (ha : 0 ≤ a) (hab : (1 + u) * a ≤ b) : ((d : ℝ) ^ n) ^ a ≤ T ^ b := by
    calc
      _ ≤ (((m : ℝ) ^ (1 + u)) ^ n) ^ a := by gcongr
      _ = T ^ ((1 + u) * a) := by rw [Real.rpow_pow_comm hm₀.le, Real.rpow_mul (by positivity)]
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hT hab
  have eqn (a : ℝ) : T ^ (a * q) = (((m : ℝ) ^ a) ^ n) ^ q := by
    rw [Real.rpow_mul_natCast (by positivity), ← Real.rpow_pow_comm hm₀.le]
  have hside (a b : ℝ) (hab : a + b = 1) (hh : (side m a : ℝ) * side m b ≤ d) :
      (((side m a ^ n) ^ q : ℕ) : ℝ) ≤ T ^ (a * q + 1) := by
    apply le_trans (b := T ^ ((a + u) * q)) _ (Real.rpow_le_rpow_of_exponent_le hT (by linarith))
    rw [eqn, Nat.cast_pow, Nat.cast_pow]
    gcongr
    exact outer a b hab hh
  refine ⟨⟨_, _, _, e, _, ?_, hside x y hxy ha', hside y x (by linarith) (by rwa [mul_comm]), ?_, ?_, ?_, hS⟩⟩
  · rw [Real.rpow_natCast, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, ← mul_pow, ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ hm₀.le harea n) q
  · rw [eqn, Nat.cast_pow, Nat.cast_pow]
    gcongr
    exact Nat.le_ceil _
  · exact he.trans (hs' (by linarith) (by nlinarith))
  · refine (Nat.floor_le (by positivity)).trans (hs' (by positivity) ?_)
    nlinarith [mul_nonneg (sub_nonneg.mpr hu'') (mul_nonneg (by linarith : 0 ≤ C) (by linarith : 0 ≤ l))]

theorem signals {K : ℝ} (h : Folding.Folds K) (hK : 1 ≤ K) (hl : 1 ≤ l)
    (hq : (q : ℝ) = l * l) (hm : 2 ≤ m) (hxy : x + y = 1)
    (hr : RankLE F (side m x) (side m y) (side m (x * y)) d)
    (hs : (d : ℝ) ≤ (m : ℝ) ^ (1 + 1 / (8 * (q : ℝ)))) :
    ∃ b : ℝ, 1 < b ∧ ∀ᶠ n : ℕ in atTop, Nonempty (Signals F (b ^ n) x y q (8 * (K + 4) * l)) := by
  have hm' : 1 < (m : ℝ) := by exact_mod_cast hm
  have hd : 1 < d := by
    have ha := hr.area (side_pos (by omega) _)
    apply (Nat.cast_lt (α := ℝ)).mp
    calc
      ((1 : ℕ) : ℝ) < m := by simpa using hm'
      _ = (m : ℝ) ^ x * (m : ℝ) ^ y := by rw [← Real.rpow_add (by positivity), hxy, Real.rpow_one]
      _ ≤ (side m x : ℝ) * side m y :=
        mul_le_mul (Nat.le_ceil _) (Nat.le_ceil _) (by positivity) (by positivity)
      _ ≤ d := by exact_mod_cast ha
  have ht : Tendsto (fun n : ℕ => d ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt hd
  refine ⟨(m : ℝ) ^ (2 ^ q : ℕ), one_lt_pow₀ hm' (by positivity), ?_⟩
  filter_upwards [eventually_ge_atTop 1, ht.eventually (pack (F := F) h hK hl hq)] with n hn hp
  have hside (x : ℝ) : side (m ^ n) x ≤ (side m x) ^ n := side_pow le_rfl n
  rw [← pow_mul, Nat.mul_comm, pow_mul, ← Nat.cast_pow]
  refine signals_of_packed _ (by linarith) hl hq (hm.trans (Nat.le_self_pow (by omega) _)) hxy
    ((hr.pow n).cut (hside x) (hside y) (hside (x * y))) ?_ hp
  rw [Nat.cast_pow, Nat.cast_pow, ← Real.rpow_pow_comm (by positivity)]
  exact pow_le_pow_left₀ (by positivity) hs n

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior

variable {F : Type} [Field F] {T x y q p : ℝ} {S H : ℕ}

private theorem surplus {A B e r u : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (he : 0 ≤ e)
    (hu : 1 ≤ u) (ha : e * u ≤ A) (hb : r * u ≤ B) :
    ((A + e) * r + e * B) * u ≤ 3 * A * B := by
  have he' : e ≤ A := (le_mul_of_one_le_right he hu).trans ha
  calc
    _ = (A + e) * (r * u) + (e * u) * B := by ring
    _ ≤ (A + e) * B + A * B := by gcongr
    _ ≤ (A + A) * B + A * B := by gcongr
    _ = _ := by ring

theorem Signals.convert (v : Signals F T x y q p) (hT : 2 ≤ T) (hp : 1 ≤ p)
    (hS : 2 ≤ S) (hH : S ≤ 2 ^ H)
    (hthin : ∀ n : ℕ, 0 < n → ∃ r : ℕ, 2 ^ n * r ≤ S ^ n * S ^ n ∧
      PrivateProducts F (S ^ n) (S ^ n) (2 ^ n) r) :
    ∃ i j k r : ℕ, 0 < i ∧ 0 < j ∧ (i : ℝ) ≤ T ^ (x * q + 1 + (p + 1) * H) ∧
      (j : ℝ) ≤ T ^ (y * q + 1 + (p + 1) * H) ∧ T ^ (x * y * q) ≤ k ∧
      (r : ℝ) * T ^ (1 / 4 : ℝ) ≤ 3 * i * j ∧ PrivateProducts F i j k r := by
  have ht : 0 < T := by linarith
  have ht' : 1 ≤ T := by linarith
  obtain ⟨a, ha, ha'⟩ := exists_nat_pow_near (Real.one_le_rpow ht' (by linarith : 0 ≤ p))
    (by norm_num : (1 : ℝ) < 2)
  let n := a + 1
  obtain ⟨r, hr, hP⟩ := hthin n (by omega)
  have hcut : v.s ≤ 2 ^ n := by exact_mod_cast v.width.trans ha'.le
  have hn : (2 : ℝ) ^ n ≤ T ^ (p + 1) := by
    rw [Real.rpow_add ht, Real.rpow_one, show n = a + 1 from rfl, pow_succ]
    gcongr
  have hu : T ^ (1 / 4 : ℝ) ≤ (2 : ℝ) ^ n :=
    (Real.rpow_le_rpow_of_exponent_le ht' (by linarith)).trans ha'.le
  have hb : (S : ℝ) ^ n ≤ T ^ ((p + 1) * H) := by
    rw [Real.rpow_mul_natCast ht.le]
    calc
      _ ≤ ((2 : ℝ) ^ H) ^ n := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hH) n
      _ = ((2 : ℝ) ^ n) ^ H := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hn H
  have side {i : ℕ} {z : ℝ} (hi : (i : ℝ) ≤ T ^ z) : ((i * S ^ n : ℕ) : ℝ) ≤ T ^ (z + (p + 1) * H) := by
    rw [Nat.cast_mul, Nat.cast_pow, Real.rpow_add ht]
    exact mul_le_mul hi hb (by positivity) (by positivity)
  have hi : 0 < v.i := by
    by_contra! h
    have := v.size
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, zero_mul] at this
    exact this.not_gt (by positivity)
  have hj : 0 < v.j := by
    by_contra! h
    have := v.size
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at this
    exact this.not_gt (by positivity)
  refine ⟨_, _, _, _, by positivity, by positivity, side v.rows, side v.cols, v.inner, ?_,
    v.sums.enlarge (hP.cut le_rfl le_rfl hcut)⟩
  have he : (v.r : ℝ) * T ^ (1 / 4 : ℝ) ≤ (v.i : ℝ) * v.j := by
    apply le_trans _ v.size
    calc
      _ ≤ T ^ (q - 1 / 4) * T ^ (1 / 4 : ℝ) := mul_le_mul_of_nonneg_right v.count (by positivity)
      _ = _ := by rw [← Real.rpow_add ht, sub_add_cancel]
  have hr' : (r : ℝ) * T ^ (1 / 4 : ℝ) ≤ (S : ℝ) ^ n * S ^ n := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_right hu (by positivity)).trans (by exact_mod_cast hr)
  have hv := surplus (by positivity) (by positivity) (by positivity)
    (Real.one_le_rpow ht' (by norm_num)) he hr'
  push_cast
  convert hv using 1; ring

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Interior
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums
open Spectral Filter
open scoped Topology

variable {F : Type} [Field F] {A B : Three F}

theorem rank_spec (A : Three F) : A ≤ (rank A : Three F) :=
  Nat.sInf_mem (show {n : ℕ | A ≤ (n : Three F)}.Nonempty from Tensor.exists_bound A)

private theorem rank_le {r : ℕ} (h : A ≤ (r : Three F)) : rank A ≤ r := Nat.sInf_le h

private theorem rank_mul (A B : Three F) : rank (A * B) ≤ rank A * rank B := by
  apply rank_le
  rw [Nat.cast_mul]
  refine (Tensor.mul_le_mul_left _ _ A (rank_spec B)).trans ?_
  rw [mul_comm A, mul_comm (rank A : Three F)]
  exact Tensor.mul_le_mul_left _ _ _ (rank_spec A)

private theorem rank_pos (hA : A ≠ 0) (n : ℕ) : 0 < rank (A ^ n) := by
  obtain ⟨f, hf, _⟩ := maximum_score F 0 0 0
  have hf₁ : 1 ≤ f A := by simpa using hf (Tensor.one_le A hA)
  have hh := hf (rank_spec (A ^ n))
  rw [map_pow, map_natCast] at hh
  exact_mod_cast (pow_pos (zero_lt_one.trans_le hf₁) n).trans_le hh

theorem rate_spec (hA : A ≠ 0) :
    Tendsto (fun n : ℕ => (rank (A ^ n) : ℝ) ^ (n : ℝ)⁻¹) atTop (𝓝 (asymptotic A)) ∧
      ∀ n : ℕ, 0 < n → asymptotic A ≤ Real.exp (Real.log (rank (A ^ n)) / n) := by
  have hm (n m : ℕ) : rank (A ^ (n + m)) ≤ rank (A ^ n) * rank (A ^ m) := by rw [pow_add]; apply rank_mul
  obtain ⟨L, hl, hb⟩ := rank_rate (rank_pos hA) hm
  rw [asymptotic, hl.limUnder_eq]
  exact ⟨hl, hb⟩

theorem price_le {f : Point F} (hf : Monotone f) (hA : A ≠ 0) : (f A : ℝ) ≤ asymptotic A := by
  apply ge_of_tendsto (rate_spec hA).1
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hh := hf (rank_spec (A ^ n))
  rw [map_pow, map_natCast] at hh
  rw [← Real.pow_rpow_inv_natCast (NNReal.coe_nonneg (f A)) hn.ne']
  exact Real.rpow_le_rpow (by positivity) (by exact_mod_cast hh) (by positivity)

theorem asymptotic_pos (hA : A ≠ 0) : 0 < asymptotic A := by
  obtain ⟨f, hf, _⟩ := maximum_score F 0 0 0
  have hf₁ : 1 ≤ f A := by simpa using hf (Tensor.one_le A hA)
  exact (by positivity : 0 < (f A : ℝ)).trans_le (price_le hf hA)

theorem detected (hA : A ≠ 0) :
    ∃ f : Point F, Monotone f ∧ (f A : ℝ) = asymptotic A := by
  have h := asymptotic_pos hA
  obtain ⟨f, hf, hf'⟩ := detector (A := A) h (by
    intro n r hr
    rcases n.eq_zero_or_pos with rfl | hn
    · rw [pow_zero, ← Nat.cast_one] at hr
      rw [pow_zero]
      exact_mod_cast (Tensor.natCast_le_iff _ _).mp hr
    have he := (rate_spec hA).2 _ hn
    have hp : 0 < (rank (A ^ n) : ℝ) := by exact_mod_cast rank_pos hA n
    rw [div_eq_mul_inv, ← Real.rpow_def_of_pos hp] at he
    have hh := pow_le_pow_left₀ h.le he n
    rw [Real.rpow_inv_natCast_pow hp.le hn.ne'] at hh
    exact hh.trans (by exact_mod_cast rank_le hr))
  exact ⟨f, hf, le_antisymm (price_le hf hA) hf'⟩

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums
open Spectral OAI.LinearAlgebra.TensorSpectrum.TagWords

variable {F : Type} [Field F] {n : ℕ} {A B : Three F}

private theorem products {A B : Fin n → Three F} (hn : 0 < n) (h : ∀ i, Dominates (A i) (B i))
    (t : Fin n → ℕ) : Dominates (∏ i, A i ^ t i) (∏ i, B i ^ t i) := by
  suffices ∀ s : Finset (Fin n), Dominates (∏ i ∈ s, A i ^ t i) (∏ i ∈ s, B i ^ t i) from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using (h ⟨0, hn⟩).pow 0
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi]
    exact ((h i).pow _).mul ih

private theorem majorize {A B : Fin n → Three F} (hn : 0 < n) (h : ∀ i, Dominates (A i) (B i))
    (hA : (∑ i, A i) ≠ 0) (f : Point F) (hf : Monotone f) :
    ∑ i, (f (B i) : ℝ) ≤ asymptotic (∑ i, A i) := by
  let b i := (f (B i) : ℝ)
  apply TensorSpectrum.le_of_pow_le_polynomial_mul_pow _ _ 1 n (asymptotic_pos hA).le
    (by positivity) zero_lt_one (by positivity)
  intro N _
  obtain ⟨t, ht⟩ := exists_fiberMass_ge_average (N := N) b
  obtain ⟨g, hg, hv⟩ := (products hn h fun i => (t i).val).price hf
  let a i := (g (A i) : ℝ)
  have hh : countWeight b t ≤ countWeight a t := by
    simpa only [countWeight, map_prod, map_pow, NNReal.coe_prod, NNReal.coe_pow] using hv
  have hmass : fiberMass b t ≤ fiberMass a t := mul_le_mul_of_nonneg_left hh (by positivity)
  have hm : fiberMass a t ≤ (∑ i, a i) ^ N := by
    rw [← sum_fiberMass]
    apply Finset.single_le_sum _ (Finset.mem_univ t)
    intro i _
    unfold fiberMass countWeight a
    positivity
  have he : ∑ i, a i ≤ asymptotic (∑ i, A i) := by
    simpa only [a, map_sum, NNReal.coe_sum] using price_le hg hA
  rw [one_mul, Real.rpow_natCast, mul_comm]
  apply (div_le_iff₀ (by positivity)).mp
  exact ht.trans (hmass.trans (hm.trans (pow_le_pow_left₀ (by unfold a; positivity) he N)))

variable {v : Fin n → Shape} {w : ∀ t, Weights F (v t)}

theorem blocks_ne_zero (hn : 0 < n) (hw : ∀ t a b c, w t a b c ≠ 0) : blocks v w ≠ 0 := by
  let t : Fin n := ⟨0, hn⟩
  obtain ⟨f, _, h, _⟩ := weighted_maximizer (hw t) (v t).hi (v t).hj (v t).hk
  intro he
  have hh : f (weightedTensor (w t)) ≤ f (blocks v w) := by
    rw [blocks, map_sum]
    exact Finset.single_le_sum (fun i _ => (show 0 ≤ f (weightedTensor (w i)) from zero_le)) (Finset.mem_univ t)
  rw [he, map_zero] at hh
  exact (Real.exp_pos _).not_ge (h.trans (NNReal.coe_le_coe.mpr hh))

def price (f : Point F) (v : Shape) := Real.exp (score f (Real.log v.i) (Real.log v.j) (Real.log v.k))

theorem price_lower (hn : 0 < n) (hw : ∀ t a b c, w t a b c ≠ 0) (f : Point F) (hf : Monotone f) :
    ∑ i, price f (v i) ≤ asymptotic (blocks v w) := by
  have h (t) : Dominates (weightedTensor (w t)) (tensor F (v t).i (v t).j (v t).k) :=
    ⟨_, _, _, (v t).hi, (v t).hj, (v t).hk, ⟨w t, hw t, le_rfl⟩, rfl⟩
  have he := majorize hn h (blocks_ne_zero hn hw) f hf
  simp_rw [tensor_price hf (v _).hi (v _).hj (v _).hk] at he
  exact he

theorem price_upper (F : Type) [Field F] (v : Fin n → Shape) (hn : 0 < n) :
    ∃ f : Point F, Monotone f ∧ asymptotic (blocks v (unweighted F v)) ≤ ∑ t, price f (v t) := by
  have h : blocks v (unweighted F v) ≠ 0 := blocks_ne_zero hn fun _ _ _ _ => one_ne_zero
  obtain ⟨f, hf, he⟩ := detected h
  refine ⟨f, hf, ?_⟩
  rw [← he, blocks, map_sum, NNReal.coe_sum]
  apply Finset.sum_le_sum
  intro t _
  rw [price, ← tensor_price hf (v t).hi (v t).hj (v t).hk]
  exact NNReal.coe_le_coe.mpr (hf (ordinary_le_tensor F (v t).hi (v t).hj (v t).hk))

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums
open Set Filter
open scoped Topology

variable {F : Type} [Field F] {n : ℕ} (v : Fin n → Shape)

def simplex (n : ℕ) : Set (Fin n → ℝ) :=
  {p | (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1}

private theorem log_sum (hn : 0 < n) (t : Fin n → ℝ) :
    IsGreatest ((fun p => entropy p + ∑ i, p i * t i) '' simplex n)
      (Real.log (∑ i, Real.exp (t i))) := by
  let S := ∑ i, Real.exp (t i)
  have hS : 0 < S := Finset.sum_pos (fun i _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  let p i := Real.exp (t i) / S
  have hp i : 0 < p i := div_pos (Real.exp_pos _) hS
  have hs : ∑ i, p i = 1 := by
    unfold p
    rw [← Finset.sum_div, div_self hS.ne']
  have he (i) : Real.log (p i) = t i - Real.log S := by
    rw [show p i = _ from rfl, Real.log_div (Real.exp_ne_zero _) hS.ne', Real.log_exp]
  have hid (q) (hq : q ∈ simplex n) :
      entropy q + ∑ i, q i * t i = Real.log S + ∑ i, q i * (Real.log (p i) - Real.log (q i)) := by
    simp only [he, entropy, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hq.2, one_mul]
    ring
  have hp' : p ∈ simplex n := ⟨fun i => (hp i).le, hs⟩
  constructor
  · refine ⟨p, hp', ?_⟩
    change entropy p + _ = Real.log S
    rw [hid p hp']
    simp
  · rintro _ ⟨q, hq, rfl⟩
    have hh := gibbs hq.1 hq.2 (fun i => (hp i).le) hs.le (fun i _ => hp i)
    change entropy q + _ ≤ Real.log S
    rw [hid q hq]
    linarith

private theorem mean_nonneg {p : Fin n → ℝ} (hp : p ∈ simplex n)
    (q : Shape → ℕ) (hq : ∀ v, 0 < q v) : 0 ≤ mean v p q :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp.1 i) (Real.log_nonneg (by exact_mod_cast hq (v i)))

private theorem mean_score (p : Fin n → ℝ) (f : Point F) :
    score f (mean v p Shape.i) (mean v p Shape.j) (mean v p Shape.k) =
      ∑ i, p i * score f (Real.log (v i).i) (Real.log (v i).j) (Real.log (v i).k) := by
  unfold score mean
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem blocks_limit (hn : 0 < n) (w : ∀ i, Weights F (v i)) (hw : ∀ t a b c, w t a b c ≠ 0) :
    Tendsto (fun m : ℕ => (rank ((blocks v w) ^ m) : ℝ) ^ (m : ℝ)⁻¹) atTop
      (𝓝 (asymptotic (blocks v w))) :=
  (rate_spec (blocks_ne_zero hn hw)).1

private theorem maximum_le (hn : 0 < n) (w : ∀ i, Weights F (v i)) (hw : ∀ t a b c, w t a b c ≠ 0)
    {p : Fin n → ℝ} (hp : p ∈ simplex n) :
    objective (exponent F) v p ≤ Real.log (asymptotic (blocks v w)) := by
  obtain ⟨x, y, z, hP, he⟩ := (support F).attains (mean_nonneg v hp _ Shape.hi)
    (mean_nonneg v hp _ Shape.hj) (mean_nonneg v hp _ Shape.hk)
  obtain ⟨f, hf, hval⟩ := hP.score (a := mean v p Shape.i) (b := mean v p Shape.j) (c := mean v p Shape.k)
  have hl := (log_sum hn (fun i => score f (Real.log (v i).i) (Real.log (v i).j) (Real.log (v i).k))).2
    ⟨p, hp, rfl⟩
  unfold objective
  rw [← he, hval, mean_score]
  refine hl.trans (Real.log_le_log ?_ (price_lower hn hw f hf))
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨⟨0, hn⟩, Finset.mem_univ _⟩

theorem minimum (F : Type) [Field F] (v : Fin n → Shape) (hn : 0 < n) :
    IsLeast {s | ∃ w : ∀ t, Weights F (v t), (∀ t a b c, w t a b c ≠ 0) ∧
      asymptotic (blocks v w) = s} (asymptotic (blocks v (unweighted F v))) ∧
    IsGreatest (objective (exponent F) v '' simplex n)
      (Real.log (asymptotic (blocks v (unweighted F v)))) := by
  let w := unweighted F v
  have hw : ∀ t a b c, w t a b c ≠ 0 := fun _ _ _ _ => one_ne_zero
  obtain ⟨f, hf, hh⟩ := price_upper F v hn
  constructor
  · refine ⟨⟨w, hw, rfl⟩, ?_⟩
    rintro _ ⟨v', hv', rfl⟩
    exact hh.trans (price_lower hn hv' f hf)
  have hpos := asymptotic_pos (blocks_ne_zero hn hw)
  have he := Real.log_le_log hpos hh
  obtain ⟨p, hp, heq⟩ :=
    (log_sum hn (fun i => score f (Real.log (v i).i) (Real.log (v i).j) (Real.log (v i).k))).1
  have hscore := score_le_exponent hf (mean_nonneg v hp _ Shape.hi)
    (mean_nonneg v hp _ Shape.hj) (mean_nonneg v hp _ Shape.hk)
  rw [mean_score] at hscore
  have hle : Real.log (asymptotic (blocks v w)) ≤ objective (exponent F) v p :=
    he.trans (heq.ge.trans (add_le_add_right hscore _))
  refine ⟨⟨p, hp, le_antisymm (maximum_le v hn w hw hp) hle⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  exact maximum_le v hn w hw hq

theorem benchmark_maximum (v : Fin n → Shape) (hn : 0 < n)
    (hr : Rigidity F) (hs : MatrixExponent.omega F = 9 / 4) :
    IsGreatest (objective U v '' simplex n)
      (Real.log (asymptotic (blocks v (unweighted F v)))) := by
  have he : objective U v '' simplex n = objective (exponent F) v '' simplex n := by
    apply Set.image_congr
    intro p hp
    unfold objective
    rw [all_shapes hr hs (mean_nonneg v hp _ Shape.hi)
      (mean_nonneg v hp _ Shape.hj) (mean_nonneg v hp _ Shape.hk)]
  rw [he]
  exact (minimum F v hn).2

end OAI.LinearAlgebra.MatrixExponent.Rectangle.Sums
end
end
