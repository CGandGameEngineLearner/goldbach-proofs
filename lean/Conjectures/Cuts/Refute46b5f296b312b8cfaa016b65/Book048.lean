import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book045
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
open Finset Packing
open scoped Classical

private theorem loops {E V : Type} [Fintype E] (f : E → V × V) (v : V) :
    Fintype.card {e // f e = (v, v)} ≤ degree f v := by
  rw [Fintype.card_subtype, card_eq_sum_ones, sum_filter, degree_sum]
  apply sum_le_sum
  intro e _
  by_cases he : f e = (v, v) <;> simp [he, arityCost]

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
  (P : Gadget F) (G : HostNet F L h (P.b * z))
  {Δ D k : ℕ} {B : ℝ} (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  (v : Site G.V h)

private theorem degree_ends :
    degree (ends g m P i) v = 2 * degree (g.oldContact m (g.layout m P i)) v +
      degree (g.contact (b := P.b) (f := g.profile m i) m (g.layout m P i)) v := by
  let f := g.oldContact m (g.layout m P i)
  rw [degree_sum, degree_sum, degree_sum, Fintype.sum_sum_type, Fintype.sum_sum_type,
    ← add_assoc, ← sum_add_distrib, mul_sum]
  congr 1
  apply sum_congr rfl
  intro j _
  change arityCost v ((f j).1, (f j).1) + arityCost v ((f j).2, (f j).2) = 2 * arityCost v (f j)
  simp only [arityCost]
  omega

theorem hidden_bound (hB : 0 ≤ B) :
    Fintype.card (Hidden g m P i v) * (z : ℝ) ≤ 10 * (near G.C Δ v).card * ((2 : ℝ) ^ k * B) := by
  let col := g.layout m P i
  let n := degree (g.oldContact m col) v
  have hi : Fintype.card (Hidden g m P i v) ≤ 10 * P.b * n := calc
    _ ≤ degree (ends g m P i) v := by convert! loops (ends g m P i) v using 2
    _ = _ := degree_ends P G g m i v
    _ ≤ 2 * n + 8 * P.b * n := Nat.add_le_add_left
      (g.contact_degree m P.b (g.profile m i) (fun e => P.cost _ (i e).2.property) col v) _
    _ ≤ _ := by
      have ht := Nat.le_mul_of_pos_left n P.pos
      rw [mul_assoc 8, mul_assoc 10]
      omega
  let f (p : G.V × Cell h) := g.route m col p.1 p.2
  have hn : (n : ℝ) * (P.b * z : ℕ) ≤ (near G.C Δ v).card * ((2 : ℝ) ^ k * B) := by
    refine le_trans ?_ (g.route_load m G.cs G.sub G.edge G.load_nonneg hB col v)
    change degree (fun e => Prod.map f f (G.pair e)) v * ((P.b * z : ℕ) : ℝ) ≤ _
    rw [degree_map, Nat.cast_sum, sum_mul]
    apply sum_le_sum
    intro p _
    by_cases he : g.route m col p.1 p.2 = v
    · simp only [f, ite_eq_left he]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
    · simp [f, he]
  calc
    _ ≤ ((10 * P.b * n : ℕ) : ℝ) * z :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)
    _ = 10 * ((n : ℝ) * (P.b * z : ℕ)) := by push_cast; ring
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left hn (by norm_num)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring Packing
open scoped Classical

theorem menu_read {F L : Type} [Field F] {s l d : ℕ} (a : L → Atom F)
    (names : L ↪ B l) (index : ∀ i, (a i).Span ↪ B s) (len : B d → ℕ)
    (i : L) (x : Positions ((menu a names index len).width (names i)) → Bool) :
    (menu a names index len).value (names i) x = (a i).weight
      (fun j t => x ⟨index i j, t.cast (menu_width a names index len i j).symm⟩) := by
  let u j k := if h : k < (menu a names index len).width (names i) j then x ⟨j, ⟨k, h⟩⟩ else false
  have h := menu_value a names index len i u
  have he : (fun j => u j.1 j.2.val) = x := by
    funext j
    simp [u, j.2.isLt]
  rw [he] at h
  refine h.trans (congrArg _ (funext fun j => funext fun t => ?_))
  have hu : t.val < (menu a names index len).width (names i) (index i j) := by
    rw [menu_width]
    exact t.isLt
  exact dite_eq_left hu

namespace Subround

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
  (P : Gadget F) (G : HostNet F L h (P.b * z))
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram) (hz : 0 < z)
  (v : Site G.V h)

abbrev Receipt := ↥(G.receipts g m (g.layout m P i) v)

structure Bundle (c : ℕ) where
  label : Receipt P G g m i v → Kind S P c
  arg (t : Receipt P G g m i v) :
    AtomMap g m P G.units hz i p v (kind S P z hz (label t)) t.val

variable {P G g m i p hz v}

theorem anchor_eq (t : G.Atom g m) : G.anchor g m (g.layout m P i) t = ((cluster g m P G.units hz i)).owner t := by
  rcases t with a | (b | c) <;> rfl

def includeAtom (hz : 0 < z) : (Receipt P G g m i v) ↪ {u // (cluster g m P G.units hz i).owner u = v} where
  toFun t := ⟨t.val, (anchor_eq _).symm.trans (Finset.mem_filter.mp t.2).2.2⟩
  inj' _ _ h := Subtype.ext (Subtype.mk.inj h)

theorem idle_atoms
    (neutral : ∀ u, G.diagram.arity u = 0 → ∀ x, Transcript.sample (G.diagram.table u) x = 1)
    (t : {u // ((cluster g m P G.units hz i)).owner u = v}) (ht : t ∉ Set.range (includeAtom hz)) (w : Bit (cluster g m P G.units hz i) → Bool) :
    factor (cluster g m P G.units hz i) t.val w = 1 := by
  have hn : ¬ G.live g m t.val := by
    intro h
    have he : t.val ∈ G.receipts g m (g.layout m P i) v :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h, (anchor_eq _).trans t.property⟩
    exact ht ⟨⟨_, he⟩, rfl⟩
  rcases t with ⟨u | (e | r), _⟩
  · rw [old_factor]
    exact neutral u (Nat.eq_zero_of_not_pos hn) _
  · exact (hn trivial).elim
  · exact unpaired_idle g m P G.units hz i w r (fun e h => hn ⟨e, .inl h⟩) (fun e h => hn ⟨e, .inr h⟩)

namespace Bundle
variable {c e l s d : ℕ} (b : Bundle P G g m i p hz v c)
  (names : Kind S P c ↪ B l) (index : ∀ a : Kind S P c, (kind S P z hz a).Span ↪ B s)
  (seat : Visible g m P G.units i p v ↪ B e) (size : Hidden g m P i v → B d)

def ptr (t : (Receipt P G g m i v)) : B s → B e ⊕ (Hidden g m P i v) :=
  Function.extend (index (b.label t))
    (fun j => if h : 0 < (kind S P z hz (b.label t)).width j then
      ((b.arg t).slot j h).map seat id else .inl 0) (fun _ => .inl 0)

def packed : Packed (Receipt P G g m i v) (Hidden g m P i v) e l s d where
  tag t := names (b.label t)
  width := size
  ptr t j := (b.ptr index seat t j, 0)

theorem ptr_at (t : (Receipt P G g m i v)) (j : (kind S P z hz (b.label t)).Span) (h : 0 < (kind S P z hz (b.label t)).width j) :
    b.ptr index seat t (index (b.label t) j) = ((b.arg t).slot j h).map seat id := by
  rw [ptr, (index _).injective.extend_apply, dite_eq_left h]

variable (len : B d → ℕ) (w : B e → ℕ) (h₀ : len 0 = 0)
    (hi : ∀ q : Hidden g m P i v, len (size q) = segmentWidth g m P i z q.val)
    (ho : ∀ q : Visible g m P G.units i p v, w (seat q) = visibleWidth g m P i p z q.val)

include hi ho in
theorem capacity (q : (PortMap.Port g m P G.units i p v)) :
    ((b.packed names index seat size)).cap (menu (kind S P z hz) names index len) w (q.map seat id, 0) = PortMap.width g m P G.units i p v q := by
  cases q with
  | inl q => exact ho q
  | inr q => exact hi q

include h₀ hi ho in
theorem fits : ((b.packed names index seat size)).Fits (menu (kind S P z hz) names index len) w := by
  intro t j a
  have ha := a.isLt
  change a.val < ((menu (kind S P z hz) names index len)).width (names (b.label t)) j at ha
  have hj : j ∈ Set.range (index (b.label t)) := by
    by_contra h
    have h' := menu_empty (kind S P z hz) names index len (b.label t) j h
    omega
  obtain ⟨q, rfl⟩ := hj
  have hq := menu_width (kind S P z hz) names index len (b.label t) q
  have hp : 0 < (kind S P z hz (b.label t)).width q := by omega
  change len 0 + a.val < ((b.packed names index seat size)).cap (menu (kind S P z hz) names index len) w (b.ptr index seat t _, 0)
  rw [h₀, zero_add, ptr_at _ _ _ _ _ hp, capacity _ _ _ _ _ _ _ hi ho, (b.arg t).size]
  exact ha.trans_eq hq

end Bundle
end Subround
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u) {Δ D k : ℕ} {B : ℝ} (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix)
  (col : Bool) (w : Site G.V h)

theorem receipts_live (a : G.Atom g m) (h : a ∈ G.receipts g m col w) : G.live g m a :=
  (mem_filter.mp h).2.1

def previous (cost : G.V × Cell h → ℝ) : G.Atom g m → ℝ :=
  Sum.elim (cost ∘ G.units.place) (fun _ => 0)

theorem carried_size (one : Function.Injective G.units.place)
    (cost : G.V × Cell h → ℝ) (hc : ∀ t, 0 ≤ cost t)
    (sizes : ↥(G.receipts g m col w) → ℕ)
    (hsizes : ∀ i : ↥(G.receipts g m col w), (sizes i : ℝ) ≤ G.previous g m cost i) :
    (∑ i, sizes i : ℕ) ≤ push (fun t => g.route m col t.1 t.2) cost w := by
  let f (t : G.V × Cell h) := if g.route m col t.1 t.2 = w then cost t else 0
  have hf (t) : 0 ≤ f t := by unfold f; split <;> first | exact hc t | exact le_rfl
  have he (i : ↥(G.receipts g m col w)) : G.previous g m cost i = G.previous g m f i := by
    obtain ⟨a, h⟩ := i
    have hw := (mem_filter.mp h).2.2
    cases a with
    | inl v =>
      change cost _ = if _ then cost _ else 0
      exact (ite_eq_left hw).symm
    | inr q => rfl
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i : ↥(G.receipts g m col w), G.previous g m f i :=
      sum_le_sum fun i _ => (hsizes i).trans_eq (he i)
    _ ≤ ∑ i, G.previous g m f i := by
      rw [sum_coe_sort]
      apply sum_le_sum_of_subset_of_nonneg (subset_univ _)
      rintro (v|j) _ _
      · exact hf _
      · exact le_rfl
    _ = ∑ i, f (G.units.place i) := by
      rw [Fintype.sum_sum_type]
      simp only [previous, Sum.elim_inl, Sum.elim_inr, Function.comp_apply, sum_const_zero, add_zero]
    _ ≤ _ := by
      let e : G.diagram.V ↪ G.V × Cell h := ⟨_, one⟩
      have hh : push (fun t => g.route m col t.1 t.2) cost w = ∑ t, f t := by
        apply sum_congr rfl
        intro i _
        unfold f; congr
      rw [hh]
      change (∑ i, f (e i)) ≤ ∑ t, f t
      rw [← sum_map univ e]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Bundle
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram} {hz : 0 < z}
  {v : Site G.V h}
  {c e l s d : ℕ} (b : Bundle P G g m i p hz v c)
  (names : Kind S P c ↪ B l) (index : ∀ a : Kind S P c, (kind S P z hz a).Span ↪ B s)
  (seat : Visible g m P G.units i p v ↪ B e) (size : Hidden g m P i v → B d)
  (len : B d → ℕ) (w : B e → ℕ) (h₀ : len 0 = 0)
  (hi : ∀ q : Hidden g m P i v, len (size q) = segmentWidth g m P i z q.val)
  (ho : ∀ q : Visible g m P G.units i p v, w (seat q) = visibleWidth g m P i p z q.val)
  (p' : (g.contract m P G.units hz i).Port v ≃ Positions w)
  (hp : ∀ j : Visible g m P G.units i p v, ∀ t : Fin (visibleWidth g m P i p z j.val),
    p' (visibleBits g m P G.units hz i p v ⟨j, t⟩) = ⟨seat j, t.cast (ho j).symm⟩)

private def inner : ((b.packed names index seat size)).Inner (menu (kind S P z hz) names index len) ≃ ((cluster g m P G.units hz i)).hidden v :=
  (Equiv.sigmaCongrRight (fun j => finCongr (hi j))).trans (hiddenBits g m P G.units hz i v)

include hp in
private theorem resolve (q : PortMap.Port g m P G.units i p v)
    (t : Fin (PortMap.width g m P G.units i p v q))
    (r : (B e ⊕ Hidden g m P i v) × B d) (he : r = (q.map seat id, 0))
    (a : Fin (((b.packed names index seat size)).cap (menu (kind S P z hz) names index len) w r)) (ha : a.val = t.val) :
    Sum.map (fun u => named (g.contract m P G.units hz i) v (p'.symm u))
      (fun j => (⟨v, b.inner names index seat size len hi j⟩ : Σ u, ((cluster g m P G.units hz i)).hidden u)) (((b.packed names index seat size)).resolve (menu (kind S P z hz) names index len) w r a) =
        PortMap.bit g m P G.units i p v hz q t := by
  subst r
  cases q with
  | inl q =>
    have e : p' (visibleBits g m P G.units hz i p v ⟨q, t⟩) = ⟨seat q, a⟩ :=
      (hp q t).trans (congrArg (fun s : Fin (w (seat q)) => (⟨seat q, s⟩ : Positions w)) (Fin.ext ha.symm))
    change Sum.inl (named _ _ (p'.symm ⟨seat q, a⟩)) = _
    rw [← e, Equiv.symm_apply_apply, visible_pin]
    rfl
  | inr q =>
    have eq : (finCongr (hi q)) a = t := Fin.ext ha
    change Sum.inr (⟨v, hiddenBits g m P G.units hz i v ⟨q, (finCongr (hi q)) a⟩⟩ : Σ u, ((cluster g m P G.units hz i)).hidden u) = _
    rw [eq]
    rfl

variable (neutral : ∀ u, G.diagram.arity u = 0 → ∀ x, Transcript.sample (G.diagram.table u) x = 1)

include hp h₀ hi ho neutral in
theorem decode {t : ℕ} (atoms : Receipt P G g m i v ↪ B t) (hidden : Hidden g m P i v ↪ B e)
    (x : Positions w → Bool) :
    ((menu (kind S P z hz) names index len)).decode w (((b.packed names index seat size)).encode atoms hidden) x =
      Transcript.sample ((g.contract m P G.units hz i).table v) (x ∘ p') := by
  have ht := b.fits names index seat size len w h₀ hi ho
  rw [Packed.decode _ _ _ _ _ h₀ ht]
  let _ : Fintype ((before g m P G.units hz i).Between (Sum.elim (g.assign m P G.units i) (g.locate m (g.layout m P i)))) := ((g.contract m P G.units hz i)).fe
  refine Traces.correct (C := (cluster g m P G.units hz i)) (out := p') ?_ x
  refine ⟨includeAtom hz, b.inner names index seat size len hi, ?_, fun t ht w => idle_atoms neutral t ht w⟩
  intro j y
  let Y := ((b.packed names index seat size)).history (menu (kind S P z hz) names index len) w ht
  let e := b.inner names index seat size len hi
  let k := y ∘ embed (cluster g m P G.units hz i) Y v p' e ∘ Y.read j
  change ((menu (kind S P z hz) names index len)).value (names (b.label j)) k = _
  refine (menu_read (kind S P z hz) names index len (b.label j) k).trans ?_
  refine Eq.trans ?_ ((b.arg j).value y)
  refine congrArg _ (funext fun u => funext fun t => ?_)
  let q := (b.arg j).slot u (Nat.zero_lt_of_lt t.isLt)
  let a := index (b.label j) u
  let r := ((b.packed names index seat size)).ptr j a
  have hr : r = (q.map seat id, 0) := by
    change (b.ptr index seat j a, 0) = _
    rw [show a = index (b.label j) u from rfl, b.ptr_at index seat j u (Nat.zero_lt_of_lt t.isLt)]
  let t' : Fin (((menu (kind S P z hz) names index len)).width (names (b.label j)) a) :=
    t.cast (menu_width _ names index len _ u).symm
  let n : Fin (((b.packed names index seat size)).cap (menu (kind S P z hz) names index len) w r) := ⟨_, ht j a t'⟩
  have hn : n.val = t.val := by change len 0 + t.val = _; rw [h₀, zero_add]
  exact congrArg y (b.resolve names index seat size len w hi ho p' hp q
    (t.cast ((b.arg j).size u _).symm) r hr n hn)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Bundle
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing HostNet History.Subround Finset
open scoped Classical

variable {A A' K : Type} [Fintype A] [Fintype A'] [Encodable K] {H : ℕ}

def index (s : Finset K) (x : K) : ℕ :=
  (s.filter fun y => Encodable.encode y < Encodable.encode x).card

private theorem index_lt (s : Finset K) (x : K) (hx : x ∈ s) : index s x < s.card := by
  apply card_lt_card
  exact Finset.ssubset_iff_subset_ne.mpr ⟨filter_subset _ _, fun he => by
    have := congrArg (x ∈ ·) he
    simp [hx] at this⟩

private theorem index_strict (s : Finset K) (x y : K) (hx : x ∈ s)
    (he : Encodable.encode x < Encodable.encode y) : index s x < index s y := by
  apply card_lt_card
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro i hi
    obtain ⟨hi, h⟩ := mem_filter.mp hi
    exact mem_filter.mpr ⟨hi, h.trans he⟩
  · intro h
    have hh := congrArg (x ∈ ·) h
    simp [hx, he] at hh

def compact (key : A ↪ K) (bound : Fintype.card A ≤ 2 ^ H) : A ↪ B H where
  toFun x := ⟨index (univ.map key) (key x),
    (index_lt _ _ (mem_map_of_mem key (mem_univ x))).trans_le (by simpa using bound)⟩
  inj' x y he := by
    have h := congrArg Fin.val he
    rcases lt_trichotomy (Encodable.encode (key x)) (Encodable.encode (key y)) with hr | hr | hr
    · exact ((index_strict _ _ _ (mem_map_of_mem key (mem_univ x)) hr).ne h).elim
    · exact key.injective (Encodable.encode_injective hr)
    · exact ((index_strict _ _ _ (mem_map_of_mem key (mem_univ y)) hr).ne h.symm).elim

theorem compact_eq {f : A ↪ K} {g : A' ↪ K}
    {hf : Fintype.card A ≤ 2 ^ H} {hg : Fintype.card A' ≤ 2 ^ H}
    (hs : univ.map f = univ.map g) {x : A} {y : A'} (he : f x = g y) :
    compact f hf x = compact g hg y := by
  apply Fin.ext
  exact congrArg₂ index hs he

theorem compact_relabel (e : A ≃ A') {f : A ↪ K} {g : A' ↪ K}
    {hf : Fintype.card A ≤ 2 ^ H} {hg : Fintype.card A' ≤ 2 ^ H}
    (he : ∀ x, f x = g (e x)) (x : A) :
    compact f hf x = compact g hg (e x) := by
  refine compact_eq ?_ (he x)
  ext q
  simp only [mem_map, mem_univ, true_and]
  exact ⟨fun ⟨i, hi⟩ => ⟨e i, (he i).symm.trans hi⟩,
    fun ⟨i, hi⟩ => ⟨e.symm i, by rw [he, e.apply_symm_apply, hi]⟩⟩

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d w : ℕ}

structure Budget (P : Gadget F) (G : HostNet F L h (P.b * z)) (Δ k : ℕ) (B' : ℝ) (H : ℕ) : Prop where
  pos : 0 < z
  nonneg : 0 ≤ B'
  core : 0 < Δ
  deg : ∀ v, (G.C v).card ≤ Δ
  bound : (10 : ℝ) * (4 * Δ) ^ 300 * 2 ^ k * B' ≤ 2 ^ H * z

variable {P : Gadget F} {G : HostNet F L h (P.b * z)} {Δ D k : ℕ} {B' : ℝ}

omit [Fintype T] in
private theorem Budget.fit (b : Budget P G Δ k B' H) (v : Site G.V h) (n : ℕ) {c : ℝ}
    (hc : c ≤ 10) (hn : n * (z : ℝ) ≤ c * (near G.C Δ v).card * ((2 : ℝ) ^ k * B')) : n ≤ 2 ^ H := by
  have ha : ((near G.C Δ v).card : ℝ) ≤ (4 * Δ) ^ 300 := by
    exact_mod_cast near_card G.C Δ b.core b.deg v
  have hs : n * (z : ℝ) ≤ 2 ^ H * z := calc
    _ ≤ _ := hn
    _ ≤ 10 * (4 * Δ) ^ 300 * ((2 : ℝ) ^ k * B') := mul_le_mul_of_nonneg_right
      (mul_le_mul hc ha (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (by positivity) b.nonneg)
    _ ≤ _ := by simpa only [mul_assoc] using b.bound
  exact_mod_cast le_of_mul_le_mul_right hs (Nat.cast_pos.mpr b.pos)

variable (q : Navigation G d w) (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)

def atoms (b : Budget P G Δ k B' H) (contacts : ∀ t, P.b * z ≤ G.tetherLoad (G.far t))
    (v : Site G.V h) : ↥(G.receipts g m (g.layout m P i) v) ↪ B H :=
  compact (q.atomNames g m (g.layout m P i) v) (by
    rw [Fintype.card_coe]
    refine b.fit v _ (by norm_num : (8 : ℝ) ≤ 10) (le_trans ?_
      (G.receipts_bound g m contacts q.one b.nonneg (g.layout m P i) v))
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_mul_of_pos_left _ P.pos))
      (Nat.cast_nonneg _))

def hidden (b : Budget P G Δ k B' H) (v : Site G.V h) : Hidden g m P i v ↪ B H :=
  compact (q.hiddenNames g m P i v) (b.fit v _ le_rfl (hidden_bound P G g m i v b.nonneg))

variable {S : Scheme F} {r : S.format.obj}

def visible (q : Navigation G d S.e) (p : S.Presentation r G.diagram)
    (b : Budget P G Δ k B' H) (floor : ∀ t, z ≤ p.borderWidth t)
    (v : Site G.V h) : Visible g m P G.units i p v ↪ B H :=
  compact (visibleNames P G g m i p v q)
    (b.fit v _ (by norm_num : (9 : ℝ) ≤ 10) (visible_bound P G g m i p v b.pos b.nonneg floor))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
open Coloring Packing History History.Subround
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h z : ℕ} {P : Gadget F} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h (P.b * z)} (p : S.Posting r G)
  (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matching (g.ends (G.regroup a ha).src (G.regroup a ha).ix)
    (g.ends (G.regroup a ha).dst (G.regroup a ha).ix) (G.regroup a ha).ix)
  (i : g.Choice m P) (v : Site (G.V × Cell a) (h - a)) (w : G.diagram.V)
  (hw : g.assign m P (G.regroup a ha).units i w = v)

omit [Fintype T] in
private theorem span_end (j : S.Span) (hj : 0 < S.width r j) (hp : S.peer r j ≠ none) :
    ∃ e t, p.span e t = j := by
  obtain ⟨q, hq⟩ := p.toSeating.ends.surjective ⟨j, ⟨0, hj⟩⟩
  have he : (p.toSeating.ends q).1 = j := congrArg Sigma.fst hq
  rcases q with (t|e)|(t|e)
  · exact (hp (he ▸ p.input t)).elim
  · obtain ⟨⟨e, n⟩, rfl⟩ := G.units.bits.symm.surjective e
    exact ⟨e, false, (p.ordered e false n).1.symm.trans he⟩
  · exact (hp (he ▸ p.output t)).elim
  · obtain ⟨⟨e, n⟩, rfl⟩ := G.units.bits.symm.surjective e
    exact ⟨e, true, (p.ordered e true n).1.symm.trans he⟩

omit [Fintype T] in
theorem station_place {j : B S.e} {e : G.E} {t : Bool} (he : p.span e t = (p.vertex w, j)) :
    ((G.regroup a ha)).units.place w = (side (G.regroup a ha) e t, ((G.regroup a ha)).ix e) := by
  rw [p.vertex_eq] at he
  have h₁ := p.host.injective (congrArg (fun i : S.Span => i.1.1) he)
  have h₂ := p.block.injective (congrArg (fun i : S.Span => i.1.2.1) he)
  have h : G.units.place w = (side G e t, G.ix e) := Prod.ext h₁.symm h₂.symm
  change splitAddr G.V a ha (G.units.place w) = _
  rw [h]
  cases t <;> rfl

include hw in
private theorem station_location {j : B S.e} {e : G.E} {t : Bool} (he : p.span e t = (p.vertex w, j)) :
    g.route m (g.layout m P i) (side (G.regroup a ha) e t) (((G.regroup a ha)).ix e) = v := by
  unfold Grouping.assign at hw
  rw [p.station_place a ha w he] at hw
  exact hw

variable (j : B S.e) (hj : 0 < S.width r (p.vertex w, j))

inductive Origin : (PortMap.Port g m P (HostNet.units (G.regroup a ha)) i p.toPresentation v) → Prop
  | outside (q : p.toPresentation.BorderSpan) (hq : q.val = (w, j)) (he) :
    Origin (PortMap.exterior g m P ((G.regroup a ha)).units i p.toPresentation v q he)
  | inside (e : G.E) (t : Bool) (he : p.span e t = (p.vertex w, j)) (hs) :
    Origin (PortMap.demand g m P ((G.regroup a ha)).units i p.toPresentation v e t hs)

include hw hj in
private theorem exists_origin : ∃ q, p.Origin a ha g m i v w j q := by
  by_cases h : S.peer r (p.vertex w, j) = none
  · exact ⟨_, .outside ⟨(w, j), hj, h⟩ rfl hw⟩
  · obtain ⟨e, t, he⟩ := p.span_end _ hj h
    exact ⟨_, .inside e t he (p.station_location a ha g m i v w hw he)⟩

def stationPort : (PortMap.Port g m P (HostNet.units (G.regroup a ha)) i p.toPresentation v) := (p.exists_origin a ha g m i v w hw j hj).choose

theorem station_origin : p.Origin a ha g m i v w j (p.stationPort a ha g m i v w hw j hj) :=
  (p.exists_origin a ha g m i v w hw j hj).choose_spec

theorem origin_width {s : (PortMap.Port g m P (HostNet.units (G.regroup a ha)) i p.toPresentation v)} (hs : p.Origin a ha g m i v w j s) :
    (PortMap.width g m P (HostNet.units (G.regroup a ha)) i p.toPresentation v) s = S.width r (p.vertex w, j) := by
  cases hs with
  | outside q hq he =>
    erw [PortMap.width_exterior g m P ((G.regroup a ha)).units i p.toPresentation v q he, Presentation.borderWidth, hq]
    rfl
  | inside e t he hs =>
    erw [PortMap.width_demand g m P ((G.regroup a ha)).units i p.toPresentation v e t hs, ← he]
    exact (p.length e t).symm

variable (hz : 0 < z)

theorem origin_address {s : (PortMap.Port g m P (HostNet.units (G.regroup a ha)) i p.toPresentation v)} (hs : p.Origin a ha g m i v w j s)
    (b : Fin (S.width r (p.vertex w, j))) :
    address (cluster g m P ((G.regroup a ha)).units hz i) (old g m P ((G.regroup a ha)).units hz i
      (p.toSeating.ends.symm ⟨(p.vertex w, j), b⟩)) =
      PortMap.bit g m P ((G.regroup a ha)).units i p.toPresentation v hz s
        (b.cast (p.origin_width a ha g m i v w j hs).symm) := by
  cases hs with
  | outside q hq he =>
    rcases q with ⟨⟨u, l⟩, h⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj hq
    let q : p.toPresentation.BorderSpan := ⟨(u, l), h⟩
    have eq := p.toPresentation.border_pin (⟨q, b⟩ : p.toPresentation.BorderBit)
    have hh : p.toSeating.ends.symm ⟨(p.vertex u, l), b⟩ =
        boundaryEnd _ (p.toPresentation.exteriorBits ⟨q, b⟩) := p.toSeating.ends.symm_apply_eq.mpr eq.symm
    rw [hh]
    exact PortMap.address_exterior g m P ((G.regroup a ha)).units i p.toPresentation v hz q he b
  | inside e t he hm =>
    let c := b.cast ((congrArg (S.width r) he.symm).trans (p.length e t))
    have hh : p.toSeating.ends (endBit G e t c) = ⟨(p.vertex w, j), b⟩ := by
      have he' := (p.ordered e t c).1.trans he
      exact Sigma.ext he' ((Fin.heq_ext_iff (congrArg (S.width r) he')).mpr (p.ordered e t c).2)
    rw [p.toSeating.ends.symm_apply_eq.mpr hh.symm]
    exact PortMap.address_demand_old g m P ((G.regroup a ha)).units i p.toPresentation v hz e t hm c

abbrev oldLabel := ((r (p.vertex w).1).2 (p.vertex w).2.1, (p.vertex w).2.2)

def oldMap : AtomMap g m P ((G.regroup a ha)).units hz i p.toPresentation v (History.original S (p.oldLabel w)) (.inl w) where
  slot j h := p.stationPort a ha g m i v w hw j h
  size j h := p.origin_width a ha g m i v w j (p.station_origin a ha g m i v w hw j h)
  value b := by
    erw [old_factor g m P ((G.regroup a ha)).units hz i b w]
    change S.table r (p.vertex w) (fun u => b (PortMap.bit g m P ((G.regroup a ha)).units i p.toPresentation v hz
      (p.stationPort a ha g m i v w hw u.1 u.2.pos) (u.2.cast
        (p.origin_width a ha g m i v w u.1 (p.station_origin a ha g m i v w hw u.1 u.2.pos)).symm))) = _
    rw [p.sample]
    apply congrArg
    funext k
    let u := p.pin w k
    have ht := p.origin_address a ha g m i v w u.1 hz (p.station_origin a ha g m i v w hw u.1 u.2.pos) u.2
    have he : p.toSeating.ends.symm ⟨(p.vertex w, u.1), u.2⟩ = named G.diagram w k :=
      p.toSeating.ends.symm_apply_eq.mpr (p.toSeating.ends_at w k).symm
    rw [he] at ht
    exact congrArg b ht.symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing Finset
open scoped Classical

variable {T F : Type} {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (p : Navigation G d w)

def neighborhood (root : G.V) :=
  univ.image fun i : Option (B d) × Option (B d) => p.recover (p.recover root i.1) i.2

theorem neighborhood_card (v : G.V) : (p.neighborhood v).card ≤ (2 ^ d + 1) ^ 2 := by
  unfold neighborhood
  exact card_image_le.trans_eq (by simp [pow_two])

variable [Fintype T] {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

private theorem reachable (v : G.V) (b : Cell h) (j : Option (B d)) :
    p.recover v j ∈ p.neighborhood (g.route m col v b).1 := by
  let z := (g.route m col v b).1
  refine mem_image.mpr ⟨(p.reverse z v, j), mem_univ _, ?_⟩
  exact congrArg (fun u => p.recover u j) (p.recover_reverse g m col v b)

theorem window_move (v : G.V) (b : Cell h) :
    v ∈ p.neighborhood (g.route m col v b).1 :=
  p.reachable g m col v b none

theorem window_end (i : G.E) (b : Bool) :
    G.src i ∈ p.neighborhood (g.route m col (Scheme.side G i b) (G.ix i)).1 := by
  cases b
  · exact p.window_move g m col _ _
  · rw [← p.back i]
    exact p.reachable g m col (G.dst i) (G.ix i) (some _)

theorem window_party (i : m.items) (j : Fin 6) :
    G.src i.val ∈ p.neighborhood (g.party m col i j).1 := by
  let e := G.via g m col j i
  let b := (HostNet.roleCode col j).2
  have hs : G.src e = G.src i.val := by
    have he : G.src (m.mate i) = G.src i.val := congrArg Sigma.fst (m.spec i).2.1
    unfold e HostNet.via Matching.pairEdge
    change G.src (if (HostNet.roleCode col j).1 = 0 then m.mate i else i.val) = _
    split_ifs <;> first | exact he | rfl
  have he : g.rep m col i j = (Scheme.side G e b, G.ix e) := by
    rw [G.role]
    dsimp only [b, e]
    cases (HostNet.roleCode col j).2 <;> rfl
  rw [Grouping.party, he, ←hs]
  exact p.window_end g m col e b

variable [Field F] (P : Gadget F) (i : g.Choice m P)

def issuer : g.Supply m P i → G.V
  | .inl e => G.src e.1.val
  | .inr e => G.src e.1.val

theorem window_supply (e : g.Supply m P i) (b : Bool) :
    issuer g m P i e ∈ p.neighborhood
      (cond b (g.contact m col e).2 (g.contact m col e).1).1 := by
  rcases e with ⟨e, j, t⟩|⟨e, t⟩
  · cases b <;> exact p.window_party g m col e _
  · cases b
    · exact p.window_end g m col e.val false
    · exact p.window_end g m col e.val true

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] {x y : Wire} {L : Fringe x y T}
  {h u : ℕ} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h u} (p : S.Posting r G) (a : ℕ) (ha : a ≤ h)

def patternAt (v : G.V × Cell a) (b : B (h - a)) : Assembly.Pattern F S.d S.k S.e :=
  S.decode ((r (p.host v.1)).2 (p.block ((splitCell a ha).symm (v.2, (cellIndex _).symm b))))

private def addressAt (v : G.V × Cell a) (b : B (h - a)) : S.Vtx :=
  (p.host v.1, p.block ((splitCell a ha).symm (v.2, (cellIndex _).symm b)), 0)

private theorem addressAt_eq (v : G.V × Cell a) (b : B (h - a)) (w : G.diagram.V) :
    p.vertex w = p.addressAt a ha v b ↔ ((G.regroup a ha)).units.place w = (v, (cellIndex _).symm b) := by
  rw [p.vertex_eq]
  change _ ↔ splitAddr G.V a ha (G.units.place w) = (v, (cellIndex _).symm b)
  rw [← Equiv.eq_symm_apply]
  simp only [addressAt, Prod.mk.injEq, p.host.injective.eq_iff, p.block.injective.eq_iff, and_true]
  rw [Prod.ext_iff]
  rfl

theorem occupied_iff (v : G.V × Cell a) (b : B (h - a)) :
    (∃ j, 0 < (p.patternAt a ha v b).width 0 j) ↔
      ∃ w : G.diagram.V, 0 < G.diagram.arity w ∧ ((G.regroup a ha)).units.place w = (v, (cellIndex _).symm b) := by
  let q := p.addressAt a ha v b
  have size w : 0 < G.diagram.arity w ↔ Nonempty (S.LocalPin r (p.vertex w)) := by
    rw [← Fintype.card_pos_iff, ← Fintype.card_congr (p.pin w)]
    simp only [Diagram.Port, Fintype.card_sum, card_slots, Diagram.arity]
  change (∃ j, 0 < S.width r (q, j)) ↔ _
  constructor
  · rintro ⟨j, hj⟩
    obtain ⟨w, hw⟩ := p.cover ⟨(q, j), ⟨0, hj⟩⟩
    change p.vertex w = q at hw
    refine ⟨w, (size w).mpr ?_, (p.addressAt_eq _ _ _ _ _).mp hw⟩
    rw [hw]
    exact ⟨⟨j, ⟨0, hj⟩⟩⟩
  · rintro ⟨w, hw, ht⟩
    have h := (size w).mp hw
    rw [(p.addressAt_eq _ _ _ _ _).mpr ht] at h
    obtain ⟨⟨j, i⟩⟩ := h
    exact ⟨j, i.pos⟩

theorem border_iff (v : G.V × Cell a) (b : B (h - a)) (j : B S.e) :
    let t := (cellIndex _).symm b
    let M := p.patternAt a ha v b
    0 < M.width 0 j ∧ M.peer 0 j = none ↔
      ∃ e : p.toPresentation.BorderSpan, ((G.regroup a ha)).units.place e.val.1 = (v, t) ∧ e.val.2 = j := by
  intro t M
  let y : S.Vtx := (p.host v.1, p.block ((splitCell a ha).symm (v.2, t)), 0)
  have hv (w : G.diagram.V) : p.vertex w = y ↔ ((G.regroup a ha)).units.place w = (v, t) :=
    p.addressAt_eq a ha v b w
  have peer : M.peer 0 j = none ↔ S.peer r (y, j) = none := by
    simp [M, patternAt, t, Scheme.peer, Scheme.pattern, y]
  rw [peer]
  change 0 < S.width r (y, j) ∧ _ ↔ _
  constructor
  · rintro ⟨hw, hp⟩
    obtain ⟨w, he⟩ := p.cover ⟨(y, j), ⟨0, hw⟩⟩
    change p.vertex w = y at he
    exact ⟨⟨(w, j), by rw [he]; exact ⟨hw, hp⟩⟩, (hv w).mp he, rfl⟩
  · rintro ⟨⟨⟨w, s⟩, hs⟩, hw, rfl⟩
    rwa [← (hv w).mpr hw]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting

open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {u h : ℕ} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h u} (p : S.Posting r G) (hu : 0 < u)
  (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (col : Bool)
  (v : Site (G.V × Cell a) (h - a))

private theorem checker_at (e : ((G.regroup a ha)).E) (s : Bool) :
    let j := ((p.chart hu a ha g m ctl)).row e
    let ends := Match.localEnds (p.groupNav a) (p.records a ha g m.color) col j.1 j.2
    Match.readPath (p.groupNav a) j.1 (cond s ends.2 ends.1) =
      ((p.chart hu a ha g m ctl)).site (g.route m col (Scheme.side (G.regroup a ha) e s) (((G.regroup a ha)).ix e)) := by
  have he := ((p.chart hu a ha g m ctl)).endpoints col e
  cases s
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

private theorem checker_key (e : ((G.regroup a ha)).E) (s : Bool) :
    let j := ((p.chart hu a ha g m ctl)).row e
    ((p.navigation hu a ha)).atomKey g m col (Navigation.stubAtom g m e s) =
      checker (tipAt (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) col j.1 j.2 s).1 :=
  congrArg (fun t : Tip S.d S.e (h - a) => checker (w := S.e) t.1) (p.tip_eq hu a ha g m ctl col e s)

def Reported (j : (Navigation.AtomKey S.d S.e (h - a))) : Prop :=
  (∃ w ∈ ((p.navigation hu a ha)).neighborhood v.1, ∃ b,
    (∃ i, 0 < (p.patternAt a ha w b).width 0 i) ∧
    Match.follow (p.groupNav a) w (Match.action col ((p.records a ha g m.color) w) b) = ((p.chart hu a ha g m ctl)).site v ∧
    station (stampAt (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) col w b) = j) ∨
  (∃ t : ((G.V × Cell a) × B (h - a + S.e)), t.1 ∈ ((p.navigation hu a ha)).neighborhood v.1 ∧ ∃ i,
    (Match.rows ((p.records a ha g m.color) t.1)).control.1 t.2 = true ∧
    Match.readPath (p.groupNav a) t.1 (Match.localParties (p.groupNav a) (p.records a ha g m.color) col t.1 t.2 i) = ((p.chart hu a ha g m ctl)).site v ∧
    party col (partyTips (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) col t.1 t.2) i = j) ∨
  (∃ t : ((G.V × Cell a) × B (h - a + S.e)), t.1 ∈ ((p.navigation hu a ha)).neighborhood v.1 ∧ ∃ s : Bool,
    Match.untouched (p.records a ha g m.color) t = true ∧
    (let ends := Match.localEnds (p.groupNav a) (p.records a ha g m.color) col t.1 t.2
     Match.readPath (p.groupNav a) t.1 (cond s ends.2 ends.1) = ((p.chart hu a ha g m ctl)).site v) ∧
    checker (tipAt (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) col t.1 t.2 s).1 = j)

theorem atom_image (j : (Navigation.AtomKey S.d S.e (h - a))) :
    j ∈ univ.map (((p.navigation hu a ha)).atomNames g m col v) ↔ p.Reported hu a ha g m ctl col v j := by
  have mark (w : ((G.regroup a ha)).V) (b : Cell (h - a)) := p.stamp_eq hu a ha g m ctl col w b
  have role (t : m.items) (i : Fin 6) :
      ((p.navigation hu a ha)).atomKey g m col (.inr (.inl ⟨t, i⟩)) =
      party col (partyTips (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) col (((p.chart hu a ha g m ctl)).marked t).1 (((p.chart hu a ha g m ctl)).marked t).2) i :=
    (((p.navigation hu a ha)).atom_party g m col t i).trans
      (congrArg (fun y => party col y i) (p.tips_eq hu a ha g m ctl col t))
  constructor
  · intro he
    obtain ⟨⟨t, hv⟩, _, hj⟩ := mem_map.mp he
    simp only [HostNet.receipts, mem_filter, mem_univ, true_and] at hv
    obtain ⟨ht, hw⟩ := hv
    change ((p.navigation hu a ha)).atomKey g m col t = j at hj
    rcases t with t|⟨t, i⟩|t
    · let y := ((G.regroup a ha)).units.place t
      change g.route m col y.1 y.2 = v at hw
      refine .inl ⟨y.1, hw ▸ ((p.navigation hu a ha)).window_move g m col y.1 y.2, cellIndex _ y.2, ?_, ?_, ?_⟩
      · exact (p.occupied_iff a ha _ _).mpr ⟨t, ht, by rw [Equiv.symm_apply_apply]; rfl⟩
      · exact (((p.chart hu a ha g m ctl)).moved col _ _).trans (congrArg ((p.chart hu a ha g m ctl)).site hw)
      · exact (congrArg station (mark _ _)).symm.trans hj
    · change g.party m col t i = v at hw
      exact .inr (.inl ⟨((p.chart hu a ha g m ctl)).marked t, hw ▸ ((p.navigation hu a ha)).window_party g m col t i, i,
        (((p.chart hu a ha g m ctl)).marks _).mpr ⟨t, rfl⟩, (((p.chart hu a ha g m ctl)).gadget col t i).trans (congrArg _ hw),
        (role _ _).symm.trans hj⟩)
    · obtain ⟨e, he⟩ := ht
      obtain ⟨s, rfl⟩ : ∃ s, (Scheme.side (G.regroup a ha) e.val s, ((G.regroup a ha)).ix e.val) = t := by
        rcases he with he|he
        · exact ⟨false, he⟩
        · exact ⟨true, he⟩
      change g.route m col (Scheme.side (G.regroup a ha) e.val s) (((G.regroup a ha)).ix e.val) = v at hw
      exact .inr (.inr ⟨((p.chart hu a ha g m ctl)).row e.val, hw ▸ ((p.navigation hu a ha)).window_end g m col e.val s, s,
        (((p.chart hu a ha g m ctl)).untouched_iff _).mpr ⟨e, rfl⟩,
        (p.checker_at hu a ha g m ctl col e.val s).trans (congrArg _ hw),
        (p.checker_key hu a ha g m ctl col e.val s).symm.trans hj⟩)
  · have put (i : ((G.regroup a ha)).Atom g m) (hi : ((G.regroup a ha)).live g m i)
        (hv : ((G.regroup a ha)).anchor g m col i = v) (hk : ((p.navigation hu a ha)).atomKey g m col i = j) :
        j ∈ univ.map (((p.navigation hu a ha)).atomNames g m col v) :=
      mem_map.mpr ⟨⟨i, by simp only [HostNet.receipts, mem_filter, mem_univ, true_and]; exact ⟨hi, hv⟩⟩, mem_univ _, hk⟩
    rintro (⟨w, _, b, ht, hs, hk⟩|⟨t, _, i, ht, hs, hk⟩|⟨t, _, i, ht, hs, hk⟩)
    · obtain ⟨b, rfl⟩ := (cellIndex _).surjective b
      obtain ⟨u, hu', he⟩ := (p.occupied_iff _ _ _ _).mp ht
      rw [Equiv.symm_apply_apply] at he
      refine put (.inl u) hu' ?_ ?_
      · change g.route m col (((G.regroup a ha)).units.place u).1 (((G.regroup a ha)).units.place u).2 = v
        rw [he]
        exact ((p.chart hu a ha g m ctl)).site.injective ((((p.chart hu a ha g m ctl)).moved col w b).symm.trans hs)
      · exact (((p.navigation hu a ha)).atom_station g m col u).trans ((congrArg
          (fun t => station (((p.navigation hu a ha)).stamp g m col t)) he).trans ((congrArg station (mark w b)).trans hk))
    · obtain ⟨t, rfl⟩ := (((p.chart hu a ha g m ctl)).marks _).mp ht
      exact put (.inr (.inl ⟨t, i⟩)) trivial
        (((p.chart hu a ha g m ctl)).site.injective ((((p.chart hu a ha g m ctl)).gadget col t i).symm.trans hs)) ((role _ _).trans hk)
    · obtain ⟨e, rfl⟩ := (((p.chart hu a ha g m ctl)).untouched_iff _).mp ht
      refine put (Navigation.stubAtom (G := (G.regroup a ha)) g m e.val i) ?_
        (((p.chart hu a ha g m ctl)).site.injective ((p.checker_at hu a ha g m ctl col e.val i).symm.trans hs))
        ((p.checker_key hu a ha g m ctl col e.val i).trans hk)
      refine ⟨e, ?_⟩
      cases i
      · exact .inl rfl
      · exact .inr rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing History.Subround
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d : ℕ}
  (P : Gadget F) {G : HostNet F L h (P.b * z)} {S : Scheme F} {r : S.format.obj}
  (q : Navigation G d S.e)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
  (p : S.Presentation r G.diagram) (v : Site G.V h)

def portKey : PortMap.Port g m P G.units i p v → Bool × SpanKey d S.e h P.b
  | .inl u => (false, q.faceKey P G g m i p u.val)
  | .inr u => (true, q.hiddenKey g m P i u.val)

theorem portKey_exterior (e : p.BorderSpan) (he : g.assign m P G.units i e.val.1 = v) :
    q.portKey P g m i p v (PortMap.exterior g m P G.units i p v e he) =
      (false, Emission.exterior (q.stamp g m (g.layout m P i) (G.units.place e.val.1)) e.val.2) := rfl

theorem portKey_demand (e : G.E) (t : Bool)
    (he : g.route m (g.layout m P i) (cond t (G.dst e) (G.src e)) (G.ix e) = v) :
    q.portKey P g m i p v (PortMap.demand g m P G.units i p v e t he) =
      (true, Emission.demand (q.tip g m (g.layout m P i) e t) t) := by cases t <;> rfl

theorem portKey_supply (e : g.Supply m P i) (t : Bool)
    (he : PortMap.supplySite g m P i e t = v) :
    q.portKey P g m i p v (PortMap.supply g m P G.units i p v e t he) =
      Emission.pointer (g.layout m P i) (q.eventTips g m (g.layout m P i) P i e) (eventKind g m P i e)
        (decide ((g.contact m (g.layout m P i) e).1 = (g.contact m (g.layout m P i) e).2)) t := by
  by_cases h : (g.contact m (g.layout m P i) e).1 = (g.contact m (g.layout m P i) e).2
  · rw [PortMap.supply, dite_eq_left h, decide_eq_true h]
    exact q.hidden_new g m P i e t
  · rw [PortMap.supply, dite_eq_right h, decide_eq_false h]
    exact q.visible_new P G g m i p ⟨e, h⟩ t

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation.Emission
open Coloring

variable {V : Type} {d h w ℓ b : ℕ} (nav : V → B d → V)
  (data : V → (Match.Input d h w w ℓ).obj) (col : Bool)

def oldAt (j : V × B (h + w)) (s : Bool) : V × B ℓ :=
  let ends := Match.localEnds nav data col j.1 j.2
  Match.readPath nav j.1 (cond s ends.2 ends.1)

def newAt (j : Match.Candidate V (h + w) b) (s : Bool) : V × B ℓ :=
  let ends := Match.paths nav data col j
  Match.readPath nav j.1.1 (cond s ends.2 ends.1)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation.Emission

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
open Coloring Packing Navigation.Emission Finset
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h z : ℕ} {P : Gadget F} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h (P.b * z)} (p : S.Posting r G)
  (hu : 0 < P.b * z) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (i : g.Choice m P)

theorem oldAt_eq (t : ((G.regroup a ha)).E) (s : Bool) :
    oldAt (p.groupNav a) (p.records a ha g m.color) (g.layout m P i) (((p.chart hu a ha g m ctl)).row t) s =
      ((p.chart hu a ha g m ctl)).site (g.route m (g.layout m P i) (Scheme.side (G.regroup a ha) t s) (((G.regroup a ha)).ix t)) := by
  have he := ((p.chart hu a ha g m ctl)).endpoints (g.layout m P i) t
  cases s
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem newAt_eq (t : g.Supply m P i) (s : Bool) :
    newAt (p.groupNav a) (p.records a ha g m.color) (g.layout m P i) (((p.chart hu a ha g m ctl)).event P i t) s =
      ((p.chart hu a ha g m ctl)).site (cond s (g.contact m (g.layout m P i) t).2 (g.contact m (g.layout m P i) t).1) := by
  have he := ((p.chart hu a ha g m ctl)).read_event P i (g.layout m P i) t
  cases s
  · exact congrArg Prod.fst he
  · exact congrArg Prod.snd he

theorem old_key (t : ((G.regroup a ha)).E) (s : Bool) :
    let j := ((p.chart hu a ha g m ctl)).row t
    ((p.navigation hu a ha)).hiddenKey g m P i (cond s (.inr (.inl t)) (.inl t)) =
      demand (tipAt (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) (g.layout m P i) j.1 j.2 s) s :=
  (((p.navigation hu a ha)).hidden_old g m P i t s).trans
    (congrArg (fun x => demand x s) (p.tip_eq hu a ha g m ctl (g.layout m P i) t s))

theorem supply_key (t : g.Supply m P i) (s : Bool) :
    let j := ((p.chart hu a ha g m ctl)).event P i t
    ((p.navigation hu a ha)).supplyKey g m (g.layout m P i) P i t s =
      supply (g.layout m P i) (supplyTips (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) (g.layout m P i) j) j.2 s :=
  (((p.navigation hu a ha)).supply_eq g m (g.layout m P i) P i t s).trans (congrArg₂ (fun x y => supply (g.layout m P i) x y s)
    (p.eventTips_eq hu a ha g m ctl (g.layout m P i) P i t) (p.eventKind_eq hu a ha g m ctl P i t))

variable (shape : (G.V × Cell a) × B (h - a + S.e) → Fin 8 → ℕ)
  (code : ∀ t, shape ((p.chart hu a ha g m ctl).marked t) = g.profile m i t)
  (v : Site (G.V × Cell a) (h - a)) (j : Navigation.SpanKey S.d S.e (h - a) P.b)

private theorem in_window (t : g.Supply m P i) (s : Bool)
    (he : cond s (g.contact m (g.layout m P i) t).2 (g.contact m (g.layout m P i) t).1 = v) :
    (((p.chart hu a ha g m ctl)).event P i t).1.1 ∈ ((p.navigation hu a ha)).neighborhood v.1 := by
  have hs := ((p.navigation hu a ha)).window_supply g m (g.layout m P i) P i t s
  subst v
  rcases t with ⟨t, j, l⟩ | ⟨t, l⟩ <;> exact hs

include code in
theorem hidden_image :
    j ∈ univ.map (((p.navigation hu a ha)).hiddenNames g m P i v) ↔
      (∃ (t : (G.V × Cell a) × B (h - a + S.e)) (s : Bool),
        t.1 ∈ ((p.navigation hu a ha)).neighborhood v.1 ∧ (Match.rows ((p.records a ha g m.color) t.1)).active t.2 = true ∧ oldAt (p.groupNav a) (p.records a ha g m.color) (g.layout m P i) t s = ((p.chart hu a ha g m ctl)).site v ∧
        demand (tipAt (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) (g.layout m P i) t.1 t.2 s) s = j) ∨
      (∃ t : (Match.Candidate (G.V × Cell a) (h - a + S.e) P.b), t.1.1 ∈ ((p.navigation hu a ha)).neighborhood v.1 ∧ Match.enabled (p.records a ha g m.color) shape t = true ∧
        newAt (p.groupNav a) (p.records a ha g m.color) (g.layout m P i) t false = ((p.chart hu a ha g m ctl)).site v ∧ newAt (p.groupNav a) (p.records a ha g m.color) (g.layout m P i) t true = ((p.chart hu a ha g m ctl)).site v ∧
        .inr (supply (g.layout m P i) (supplyTips (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) (g.layout m P i) t) t.2 false) = j) := by
  have old := p.oldAt_eq hu a ha g m ctl i
  have new := p.newAt_eq hu a ha g m ctl i
  have first := p.old_key hu a ha g m ctl i
  have second := p.supply_key hu a ha g m ctl i
  have win (t : ((G.regroup a ha)).E) (s : Bool) (he : g.route m (g.layout m P i) (Scheme.side (G.regroup a ha) t s) (((G.regroup a ha)).ix t) = v) :
      (((p.chart hu a ha g m ctl)).row t).1 ∈ ((p.navigation hu a ha)).neighborhood v.1 := by
    rw [← he]
    exact ((p.navigation hu a ha)).window_end g m (g.layout m P i) t s
  constructor
  · intro hj
    obtain ⟨⟨t|t|t, ht⟩, _, he⟩ := mem_map.mp hj
    · exact .inl ⟨((p.chart hu a ha g m ctl)).row t, false, win t false (congrArg Prod.fst ht), (((p.chart hu a ha g m ctl)).active _).mpr ⟨t, rfl⟩,
        (old t false).trans (congrArg ((p.chart hu a ha g m ctl)).site (congrArg Prod.fst ht)), (first t false).symm.trans he⟩
    · exact .inl ⟨((p.chart hu a ha g m ctl)).row t, true, win t true (congrArg Prod.fst ht), (((p.chart hu a ha g m ctl)).active _).mpr ⟨t, rfl⟩,
        (old t true).trans (congrArg ((p.chart hu a ha g m ctl)).site (congrArg Prod.fst ht)), (first t true).symm.trans he⟩
    · exact .inr ⟨((p.chart hu a ha g m ctl)).event P i t, p.in_window hu a ha g m ctl i v t false (congrArg Prod.fst ht),
        (((p.chart hu a ha g m ctl)).enabled_iff P i shape code _).mpr ⟨t, rfl⟩,
        (new t false).trans (congrArg ((p.chart hu a ha g m ctl)).site (congrArg Prod.fst ht)),
        (new t true).trans (congrArg ((p.chart hu a ha g m ctl)).site (congrArg Prod.snd ht)),
        (congrArg Sum.inr (second t false).symm).trans he⟩
  · rintro (⟨j, s, _, hj, hv, he⟩|⟨j, _, hj, hv, hw, he⟩)
    · obtain ⟨t, rfl⟩ := (((p.chart hu a ha g m ctl)).active j).mp hj
      have hm := ((p.chart hu a ha g m ctl)).site.injective ((old t s).symm.trans hv)
      have hloc : History.Subround.ends g m P i (cond s (.inr (.inl t)) (.inl t)) = (v, v) := by
        cases s <;> exact Prod.ext hm hm
      exact mem_map.mpr ⟨⟨_, hloc⟩, mem_univ _, (first t s).trans he⟩
    · obtain ⟨t, rfl⟩ := (((p.chart hu a ha g m ctl)).enabled_iff P i shape code j).mp hj
      have hloc : g.contact m (g.layout m P i) t = (v, v) := Prod.ext
        (((p.chart hu a ha g m ctl)).site.injective ((new t false).symm.trans hv))
        (((p.chart hu a ha g m ctl)).site.injective ((new t true).symm.trans hw))
      exact mem_map.mpr ⟨⟨.inr (.inr t), hloc⟩, mem_univ _, (congrArg Sum.inr (second t false)).trans he⟩

include code in
theorem visible_image :
    j ∈ univ.map (((p.navigation hu a ha)).visibleNames P (G.regroup a ha) g m i p.toPresentation v) ↔
      (∃ (w : G.V × Cell a) (b : B (h - a)) (s : B S.e), w ∈ ((p.navigation hu a ha)).neighborhood v.1 ∧
        (0 < (p.patternAt a ha w b).width 0 s ∧ (p.patternAt a ha w b).peer 0 s = none) ∧
        Match.follow (p.groupNav a) w (Match.action (g.layout m P i) ((p.records a ha g m.color) w) b) = ((p.chart hu a ha g m ctl)).site v ∧
        exterior (stampAt (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) (g.layout m P i) w b) s = j) ∨
      (∃ (t : (Match.Candidate (G.V × Cell a) (h - a + S.e) P.b)) (s : Bool), t.1.1 ∈ ((p.navigation hu a ha)).neighborhood v.1 ∧
        Match.enabled (p.records a ha g m.color) shape t = true ∧ newAt (p.groupNav a) (p.records a ha g m.color) (g.layout m P i) t s = ((p.chart hu a ha g m ctl)).site v ∧
        newAt (p.groupNav a) (p.records a ha g m.color) (g.layout m P i) t false ≠ newAt (p.groupNav a) (p.records a ha g m.color) (g.layout m P i) t true ∧
        .inr (supply (g.layout m P i) (supplyTips (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) (g.layout m P i) t) t.2 s) = j) := by
  have new := p.newAt_eq hu a ha g m ctl i
  have key := p.supply_key hu a ha g m ctl i
  have border (t : p.toPresentation.BorderSpan) := ((p.navigation hu a ha)).visible_old P (G.regroup a ha) g m i p.toPresentation t
  have loc (w : G.V × Cell a) (b : Cell (h - a)) :
      Match.follow (p.groupNav a) w (Match.action (g.layout m P i) ((p.records a ha g m.color) w) (cellIndex _ b)) = ((p.chart hu a ha g m ctl)).site (g.route m (g.layout m P i) w b) :=
    ((p.chart hu a ha g m ctl)).moved (g.layout m P i) w b
  constructor
  · intro hj
    obtain ⟨⟨t|⟨t, s⟩, ht⟩, _, he⟩ := mem_map.mp hj
    · let w := ((G.regroup a ha)).units.place t.val.1
      change g.route m (g.layout m P i) w.1 w.2 = v at ht
      have win := ((p.navigation hu a ha)).window_move g m (g.layout m P i) w.1 w.2
      refine .inl ⟨w.1, cellIndex _ w.2, t.val.2, ?_, ?_, (loc _ _).trans (congrArg ((p.chart hu a ha g m ctl)).site ht), ?_⟩
      · rw [← ht]
        exact win
      · apply (p.border_iff a ha _ _ _).mpr
        exact ⟨t, by rw [Equiv.symm_apply_apply]; rfl, rfl⟩
      · exact (congrArg (fun z => exterior z t.val.2)
          (p.stamp_eq hu a ha g m ctl (g.layout m P i) w.1 w.2).symm).trans ((border t).symm.trans he)
    · refine .inr ⟨((p.chart hu a ha g m ctl)).event P i t.val, s, p.in_window hu a ha g m ctl i v t.val s ht,
        (((p.chart hu a ha g m ctl)).enabled_iff P i shape code _).mpr ⟨t.val, rfl⟩, (new t.val s).trans (congrArg ((p.chart hu a ha g m ctl)).site ht),
        ?_, (congrArg Sum.inr (key t.val s).symm).trans he⟩
      exact fun e => t.property (((p.chart hu a ha g m ctl)).site.injective ((new t.val false).symm.trans (e.trans (new t.val true))))
  · rintro (⟨w, b, s, _, hb, hv, he⟩|⟨t, s, _, ht, hv, hw, he⟩)
    · obtain ⟨b, rfl⟩ := (cellIndex (h - a)).surjective b
      obtain ⟨j, hj, rfl⟩ := (p.border_iff a ha w _ s).mp hb
      rw [Equiv.symm_apply_apply] at hj
      have hroute := ((p.chart hu a ha g m ctl)).site.injective ((loc w b).symm.trans hv)
      have hwhere : History.Subround.whereAt g m P ((G.regroup a ha)).units i p.toPresentation (.inl j) = v := by
        change g.route m (g.layout m P i) (((G.regroup a ha)).units.place j.val.1).1 (((G.regroup a ha)).units.place j.val.1).2 = v
        rw [hj]
        exact hroute
      refine mem_map.mpr ⟨⟨.inl j, hwhere⟩, mem_univ _, (border j).trans ?_⟩
      rw [hj]
      exact (congrArg (fun z => exterior z j.val.2) (p.stamp_eq hu a ha g m ctl (g.layout m P i) w b)).trans he
    · obtain ⟨t, rfl⟩ := (((p.chart hu a ha g m ctl)).enabled_iff P i shape code t).mp ht
      have hne : (g.contact m (g.layout m P i) t).1 ≠ (g.contact m (g.layout m P i) t).2 := fun e =>
        hw ((new t false).trans ((congrArg ((p.chart hu a ha g m ctl)).site e).trans (new t true).symm))
      have hwhere := ((p.chart hu a ha g m ctl)).site.injective ((new t s).symm.trans hv)
      exact mem_map.mpr ⟨⟨.inr (⟨t, hne⟩, s), hwhere⟩, mem_univ _, (congrArg Sum.inr (key t s)).trans he⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring Match Navigation.Emission
open scoped Classical

variable {V W X : Type} {d h e ℓ n : ℕ} {α : Env V X d h e ℓ} {β : Env W X d h e ℓ}

def Env.issuers (α : Env V X d h e ℓ) :=
  Finset.univ.image fun i : Option (B d) × Option (B d) =>
    let v := i.1.elim α.root (α.nav α.root)
    i.2.elim v (α.nav v)

theorem Related.issuers {v : V} (hv : v ∈ α.issuers) :
    ∃ w ∈ β.issuers, Related α β 2 v w := by
  obtain ⟨⟨i, j⟩, _, rfl⟩ := Finset.mem_image.mp hv
  refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)), ?_⟩
  have r : Related α β 0 α.root β.root := related_root
  cases i <;> cases j
  · exact r.widen (by decide)
  · exact (r.next _).widen (by decide)
  · exact (r.next _).widen (by decide)
  · exact (r.next _).next _

def Names (α : Env V X d h e ℓ) (β : Env W X d h e ℓ) (x : V × B ℓ) (y : W × B ℓ) :=
  Related α β 4 x.1 y.1 ∧ x.2 = y.2

theorem names_root (i : B ℓ) : Names α β (α.root, i) (β.root, i) :=
  ⟨related_root.widen (by decide), rfl⟩

variable (a : Agree α β 4) {v : V} {w : W} (r : Related α β 2 v w)

include a in
theorem Agree.identical {x x' : V × B ℓ} {y y' : W × B ℓ}
    (h₁ : Names α β x y) (h₂ : Names α β x' y') :
    x = x' ↔ y = y' := by
  rw [Prod.ext_iff, Prod.ext_iff, a.equal h₁.1 h₂.1, h₁.2, h₂.2]

include a r

theorem Agree.motion (c : Bool) (b : B h) :
    Names α β (follow α.nav v (action c (α.data v) b)) (follow β.nav w (action c (β.data w) b)) := by
  rw [(a.records r (by decide)).1]
  exact ⟨(r.follow _).widen (by decide), rfl⟩

omit a in
private theorem related_path (p : (Match.Path d ℓ).obj) :
    Names α β (readPath α.nav v p) (readPath β.nav w p) :=
  ⟨r.path p, rfl⟩

theorem Agree.gadget (c : Bool) (i : B (h + e)) (j : Fin 6) :
    Names α β (readPath α.nav v (localParties α.nav α.data c v i j))
      (readPath β.nav w (localParties β.nav β.data c w i j)) := by
  rw [a.parties r (by decide)]
  exact related_path r _

theorem Agree.oldAt (c : Bool) (i : B (h + e)) (s : Bool) :
    Names α β (oldAt α.nav α.data c (v, i) s) (oldAt β.nav β.data c (w, i) s) := by
  unfold Navigation.Emission.oldAt
  rw [a.ends r (by decide)]
  exact related_path r _

theorem Agree.newAt (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) (s : Bool) :
    Names α β (newAt α.nav α.data c ((v, i), j) s) (newAt β.nav β.data c ((w, i), j) s) := by
  unfold Navigation.Emission.newAt
  rw [a.paths r (by decide)]
  exact related_path r _

theorem Agree.untouched (i : B (h + e)) :
    Match.untouched α.data (v, i) = Match.untouched β.data (w, i) := by
  simp only [Match.untouched, (a.records r (by decide)).1]

theorem Agree.enabled (f : X → B (h + e) → Fin 8 → ℕ) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    Match.enabled α.data (fun t => f (α.extra t.1) t.2) ((v, i), j) =
      Match.enabled β.data (fun t => f (β.extra t.1) t.2) ((w, i), j) := by
  rcases j with ⟨j, k⟩|k
  · simp only [Match.enabled, (a.records r (by decide)).1, (a.records r (by decide)).2.2]
  · exact a.untouched r i

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring Navigation Navigation.Emission Match
open scoped Classical

variable {V W X F : Type} {d h e ℓ k b : ℕ} {α : Env V X d h e ℓ} {β : Env W X d h e ℓ}

private theorem issuer_exists {f : V → Prop} {g : W → Prop}
    (hh : ∀ v w, Related α β 2 v w → (f v ↔ g w)) :
    (∃ v ∈ α.issuers, f v) ↔ ∃ w ∈ β.issuers, g w := by
  constructor
  · rintro ⟨v, hv, hf⟩
    obtain ⟨w, hw, r⟩ := Related.issuers (β := β) hv
    exact ⟨w, hw, (hh v w r).mp hf⟩
  · rintro ⟨w, hw, hg⟩
    obtain ⟨v, hv, p, hp, e, f⟩ := Related.issuers (β := α) hw
    exact ⟨v, hv, (hh v w ⟨p, hp, f, e⟩).mpr hg⟩

private theorem row_exists {A : Type} {f : V × A → Prop} {g : W × A → Prop}
    (hh : ∀ v w, Related α β 2 v w → ∀ i, f (v, i) ↔ g (w, i)) :
    (∃ v, v.1 ∈ α.issuers ∧ f v) ↔ ∃ w, w.1 ∈ β.issuers ∧ g w := by
  simp only [Prod.exists, exists_and_left]
  exact issuer_exists fun v w r => exists_congr (hh v w r)

private theorem event_exists {A Z : Type} {f : (V × A) × Z → Prop} {g : (W × A) × Z → Prop}
    (hh : ∀ v w, Related α β 2 v w → ∀ i j, f ((v, i), j) ↔ g ((w, i), j)) :
    (∃ v, v.1.1 ∈ α.issuers ∧ f v) ↔ ∃ w, w.1.1 ∈ β.issuers ∧ g w := by
  simp only [Prod.exists, exists_and_left]
  exact issuer_exists fun v w r => exists_congr fun i => exists_congr (hh v w r i)

variable (pattern : X → B h → Assembly.Pattern F d k e) (shape : X → B (h + e) → Fin 8 → ℕ)

namespace Env
variable (α : Env V X d h e ℓ) (col : Bool) (u : B ℓ)

def atoms (j : AtomKey d e h) : Prop :=
  (∃ w ∈ α.issuers, ∃ i,
    (∃ k, 0 < (pattern (α.extra w) i).width 0 k) ∧
    follow α.nav w (action col (α.data w) i) = (α.root, u) ∧
    station (α.stamp col w i) = j) ∨
  (∃ t : V × B (h + e), t.1 ∈ α.issuers ∧ ∃ i,
    (rows (α.data t.1)).control.1 t.2 = true ∧
    readPath α.nav t.1 (localParties α.nav α.data col t.1 t.2 i) = (α.root, u) ∧
    party col (α.tips col t.1 t.2) i = j) ∨
  (∃ t : V × B (h + e), t.1 ∈ α.issuers ∧ ∃ s : Bool, untouched α.data t = true ∧
    oldAt α.nav α.data col t s = (α.root, u) ∧ checker (α.tip col t.1 t.2 s).1 = j)

def hidden (j : SpanKey d e h b) : Prop :=
  (∃ (t : V × B (h + e)) (s : Bool), t.1 ∈ α.issuers ∧ (rows (α.data t.1)).active t.2 = true ∧
    oldAt α.nav α.data col t s = (α.root, u) ∧ demand (α.tip col t.1 t.2 s) s = j) ∨
  (∃ t : Candidate V (h + e) b, t.1.1 ∈ α.issuers ∧
    enabled α.data (fun t => shape (α.extra t.1) t.2) t = true ∧
    newAt α.nav α.data col t false = (α.root, u) ∧ newAt α.nav α.data col t true = (α.root, u) ∧
    .inr (supply col (α.supplies col t) t.2 false) = j)

def visible (j : SpanKey d e h b) : Prop :=
  (∃ (w : V) (i : B h) (t : B e), w ∈ α.issuers ∧
    (0 < (pattern (α.extra w) i).width 0 t ∧ (pattern (α.extra w) i).peer 0 t = none) ∧
    follow α.nav w (action col (α.data w) i) = (α.root, u) ∧
    exterior (α.stamp col w i) t = j) ∨
  (∃ (t : Candidate V (h + e) b) (s : Bool), t.1.1 ∈ α.issuers ∧
    enabled α.data (fun t => shape (α.extra t.1) t.2) t = true ∧
    newAt α.nav α.data col t s = (α.root, u) ∧
    newAt α.nav α.data col t false ≠ newAt α.nav α.data col t true ∧
    .inr (supply col (α.supplies col t) t.2 s) = j)
end Env

variable (a : Agree α β 4) (col : Bool) (u : B ℓ)
include a

theorem Agree.atoms (j : AtomKey d e h) :
    α.atoms pattern col u j ↔ β.atoms pattern col u j := by
  unfold Env.atoms
  refine or_congr ?_ (or_congr ?_ ?_)
  · refine issuer_exists fun v w r => exists_congr fun i => ?_
    rw [a.identical (a.motion r col i) (names_root u), a.stamp r (by decide),
      (a.records r (by decide)).2.2]
  · refine row_exists fun v w r i => exists_congr fun t => ?_
    rw [a.identical (a.gadget r col i t) (names_root u), a.tips r (by decide),
      (a.records r (by decide)).1]
  · refine row_exists fun v w r i => exists_congr fun t => ?_
    rw [a.identical (a.oldAt r col i t) (names_root u), a.tip r (by decide), a.untouched r]

theorem Agree.hidden (j : SpanKey d e h b) :
    α.hidden shape col u j ↔ β.hidden shape col u j := by
  unfold Env.hidden
  refine or_congr ?_ ?_
  · simp only [exists_and_left]
    refine row_exists fun v w r i => and_congr (by rw [(a.records r (by decide)).1])
      (exists_congr fun t => ?_)
    rw [a.identical (a.oldAt r col i t) (names_root u), a.tip r (by decide)]
  · refine event_exists fun v w r i t => ?_
    rw [a.identical (a.newAt r col i t false) (names_root u),
      a.identical (a.newAt r col i t true) (names_root u), a.enabled r, a.supplies r (by decide)]

theorem Agree.visible (j : SpanKey d e h b) :
    α.visible pattern shape col u j ↔ β.visible pattern shape col u j := by
  unfold Env.visible
  refine or_congr ?_ ?_
  · simp only [exists_and_left]
    refine issuer_exists fun v w r => exists_congr fun i => exists_congr fun t => ?_
    rw [a.identical (a.motion r col i) (names_root u), a.stamp r (by decide),
      (a.records r (by decide)).2.2]
  · simp only [exists_and_left]
    refine event_exists fun v w r i t => and_congr (by rw [a.enabled r]) (exists_congr fun s => ?_)
    simp only [ne_eq]
    rw [a.identical (a.newAt r col i t s) (names_root u),
      not_congr (a.identical (a.newAt r col i t false) (a.newAt r col i t true)),
      a.supplies r (by decide)]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing Finset
open scoped Classical

namespace Window

abbrev Lists (d w h b : ℕ) := Finset (Navigation.AtomKey d w h) ×
  Finset (Navigation.SpanKey d w h b) × Finset (Navigation.SpanKey d w h b)

variable {V W X F : Type} {d h e ℓ k b : ℕ}
  (pattern : X → B h → Assembly.Pattern F d k e) (shape : X → B (h + e) → Fin 8 → ℕ)

def Env.lists (α : Env V X d h e ℓ) (col : Bool) (key : B ℓ) : Lists d e h b :=
  (univ.filter (α.atoms pattern col key), univ.filter (α.hidden shape col key),
    univ.filter (α.visible pattern shape col key))

theorem Agree.lists {α : Env V X d h e ℓ} {β : Env W X d h e ℓ} (ha : Agree α β 4)
    (col : Bool) (key : B ℓ) :
    α.lists (b := b) pattern shape col key = β.lists pattern shape col key := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext i
    simp only [Env.lists, mem_filter, mem_univ, true_and]
    exact ha.atoms pattern _ _ _
  · ext i
    simp only [Env.lists, mem_filter, mem_univ, true_and]
    exact ha.hidden shape _ _ _
  · ext i
    simp only [Env.lists, mem_filter, mem_univ, true_and]
    exact ha.visible pattern shape _ _ _

end Window

namespace Scheme.Posting

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T}
  {h z : ℕ} {P : Gadget F} {S : Scheme F} {r : S.format.obj}
  {G : HostNet F L h (P.b * z)} (p : S.Posting r G)
  (hu : 0 < P.b * z) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (i : g.Choice m P)

abbrev Detail (S : Scheme F) (J : Type) (n : ℕ) :=
  (B n → B S.ℓ) × (B (n + S.e) → J)

variable {J : Type} (selector : (G.V × Cell a) × B (h - a + S.e) → J)
  (profile : J → Fin 8 → ℕ) (v : Site (G.V × Cell a) (h - a))

def environment : Window.Env (G.V × Cell a) (Detail S J (h - a)) S.d (h - a) S.e (h - a + 1) where
  root := v.1
  nav := p.groupNav a
  data := p.records a ha g m.color
  recv := p.recv a ha
  extra w := (fun b => (r (p.host w.1)).2 (p.block ((splitCell a ha).symm (w.2, (cellIndex _).symm b))),
    fun j => selector (w, j))

def dictionaries : Window.Lists S.d S.e (h - a) P.b :=
  (univ.map (((p.navigation hu a ha)).atomNames g m (g.layout m P i) v), univ.map (((p.navigation hu a ha)).hiddenNames g m P i v),
    univ.map (((p.navigation hu a ha)).visibleNames P (G.regroup a ha) g m i p.toPresentation v))

theorem dictionaries_eq (code : ∀ t, profile (selector (((p.chart hu a ha g m ctl)).marked t)) = g.profile m i t) :
    p.dictionaries hu a ha g m i v =
      (p.environment a ha g m selector v).lists
        (fun t b => S.decode (t.1 b)) (fun t j => profile (t.2 j)) (g.layout m P i) (intervalCode _ v.2) := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · ext j
    simp only [dictionaries, Window.Env.lists, mem_filter, mem_univ, true_and]
    exact p.atom_image hu a ha g m ctl (g.layout m P i) v j
  · ext j
    simp only [dictionaries, Window.Env.lists, mem_filter, mem_univ, true_and]
    exact p.hidden_image hu a ha g m ctl i (profile ∘ selector) code v j
  · ext j
    simp only [dictionaries, Window.Env.lists, mem_filter, mem_univ, true_and]
    exact p.visible_image hu a ha g m ctl i (profile ∘ selector) code v j

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F]

abbrev ChoiceTag (P : Gadget F) := Option (Fin P.copies × ↥P.shapes)

def profileOf (P : Gadget F) : ChoiceTag P → Fin 8 → ℕ :=
  fun q => q.elim (fun _ => 0) (fun i => i.2.val)

structure State (S : Scheme F) (P : Gadget F) (a h z Δ D k : ℕ) (B' : ℝ) where
  T : Type
  [finite : Fintype T]
  x : Wire
  y : Wire
  L : Fringe x y T
  G : HostNet F L h (P.b * z)
  r : S.format.obj
  p : S.Posting r G
  ha : a ≤ h
  hz : 0 < z
  g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load
  m : Scheme.Posting.Matchings a ha g
  ctl : p.Controls (Nat.mul_pos P.pos hz) a ha g m
  i : g.Choice m P
  selector : (G.V × Cell a) × B (h - a + S.e) → ChoiceTag P
  selected : ∀ t, selector ((p.chart (Nat.mul_pos P.pos hz) a ha g m ctl).marked t) = some (i t)
  v : Site (G.V × Cell a) (h - a)

instance proofInstance048_1 : ProjectionType (@State.finite) := @State.finite

theorem Window.Agree.restrict {V W X : Type} {d h e ℓ m n : ℕ}
    {α : Window.Env V X d h e ℓ} {β : Window.Env W X d h e ℓ} (h : Window.Agree α β n)
    (hm : m ≤ n) : Window.Agree α β m :=
  ⟨fun _ _ hp hq => h.same _ _ (hp.trans hm) (hq.trans hm),
   fun _ hp => h.data _ (hp.trans hm), fun _ hp => h.recv _ (hp.trans hm),
   fun _ hp => h.extra _ (hp.trans hm)⟩

namespace State
variable {S : Scheme F} {P : Gadget F} {a h z Δ D k : ℕ} {B' : ℝ}
    (u v : State S P a h z Δ D k B')

include u in
theorem hu : 0 < P.b * z := Nat.mul_pos P.pos u.hz

abbrev H := u.G.regroup a u.ha
abbrev q := u.p.navigation u.hu a u.ha
abbrev c := u.p.chart u.hu a u.ha u.g u.m u.ctl
abbrev col := u.g.layout u.m P u.i
abbrev env := u.p.environment a u.ha u.g u.m u.selector u.v
abbrev lists := u.p.dictionaries u.hu a u.ha u.g u.m u.i u.v

theorem code (t : u.m.items) : profileOf P (u.selector (u.c.marked t)) = u.g.profile u.m u.i t := by
  rw [show u.selector (u.c.marked t) = some (u.i t) from u.selected t]
  rfl

structure Same (n : ℕ) : Prop where
  agree : Window.Agree u.env v.env n
  layout : u.col = v.col
  key : intervalCode _ u.v.2 = intervalCode _ v.v.2

variable {u v} {n : ℕ}

theorem Same.symm (h : u.Same v n) : v.Same u n := ⟨h.agree.symm, h.layout.symm, h.key.symm⟩

theorem Same.lists (e : u.Same v n) (hn : 4 ≤ n) : u.lists = v.lists := by
  have hu := u.p.dictionaries_eq u.hu a u.ha u.g u.m u.ctl u.i u.selector (profileOf P) u.v u.code
  have hv := v.p.dictionaries_eq v.hu a v.ha v.g v.m v.ctl v.i v.selector (profileOf P) v.v v.code
  refine hu.trans (Eq.trans ?_ hv.symm)
  rw [show u.g.layout u.m P u.i = v.g.layout v.m P v.i from e.layout, e.key]
  exact (e.agree.restrict hn).lists _ _ _ _

end State
end OAI.LinearAlgebra.MatrixExponent.Assembly
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule

open Classical
variable {K S E X Y : Type} [Field K] [Fintype S] [Fintype E] [Fintype X] [Fintype Y]

theorem series_eval {a b c : E → S} {W : X → S × S} {U : Y → S × S}
    (hf : Rule K (fun e => (a e, b e)) (fun _ : Unit => W))
    (hg : Rule K (fun e => (b e, c e)) (fun _ : Unit => U))
    (v : S) (x y : E → Bool) (u : X ⊕ Y → Bool) (k : E → Bool)
    (hp : ∀ t, hf.entry () v x t (u ∘ Sum.inl) ≠ 0 → hg.entry () v t y (u ∘ Sum.inr) ≠ 0 →
      ∀ e, b e = v → t e = k e) :
    (hf.series hg).entry () v x y u =
      hf.entry () v x k (u ∘ Sum.inl) * hg.entry () v k y (u ∘ Sum.inr) := by
  let T := {e // b e = v}
  let fill (t : T → Bool) (e : E) := if h : b e = v then t ⟨e, h⟩ else false
  let z (e : T) := k e.1
  change (∑ t, hf.entry () v x (fill t) (u ∘ Sum.inl) * hg.entry () v (fill t) y (u ∘ Sum.inr)) = _
  rw [Fintype.sum_eq_single z]
  · have he (e) (h : b e = v) : fill z e = k e := by simp [fill, h, z]
    apply congrArg₂ (· * ·)
    · exact hf.local' _ _ _ _ _ _ _ _ (fun _ _ => rfl) he (fun _ _ => rfl)
    · exact hg.local' _ _ _ _ _ _ _ _ he (fun _ _ => rfl) (fun _ _ => rfl)
  · intro t ht
    by_contra hn
    apply ht
    funext e
    have hh := hp (fill t) (left_ne_zero_of_mul hn) (right_ne_zero_of_mul hn) e.val e.property
    simpa only [fill, dite_eq_left e.property] using hh

theorem path_entry (D : ℕ → E → S) (n : ℕ) (v : S) (x y : E → Bool) (z : Fin n × E → Bool) :
    (Rule.path K D n).entry () v x y z =
      if ∀ (i : Fin (n + 1)) e, D i.val e = v →
        Fin.cons (α := fun _ => E → Bool) x (Function.curry z) i e =
          Fin.snoc (α := fun _ => E → Bool) (Function.curry z) y i e then 1 else 0 := rfl

theorem path_head (D : ℕ → E → S) {n : ℕ} (v : S) (x y : E → Bool) (z : Fin (n + 1) × E → Bool)
    (hn : (Rule.path K D (n + 1)).entry () v x y z ≠ 0) (e : E) (he : D 0 e = v) :
    x e = z (0, e) := by
  rw [path_entry] at hn
  split at hn
  · rename_i h
    simpa [Fin.snoc] using h 0 e he
  · contradiction

end OAI.LinearAlgebra.MatrixExponent.Spectral.Packet.Rule
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Classical Finset
variable (F J : Type) [Field F] [Fintype J]

abbrev Triple := Fin 3 → Option J
abbrev Tables := Triple J → (Fin 3 → Bool) → F
def readBit (x : J → Bool) (s : Option J) : Bool := s.elim false x

def evaluate (c : Tables F J) (x : J → Bool) := ∏ j, c j (readBit J x ∘ j)

def simple : Submonoid ((J → Bool) → F) where
  carrier := Set.range (evaluate F J)
  one_mem' := ⟨1, by ext; simp [evaluate]⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by ext; simp [evaluate, prod_mul_distrib]⟩

def tripleCost [Fintype F] := (Fintype.card J + 1) ^ 3 * 8 * Nat.clog 2 (Fintype.card F)

omit [Field F] in
theorem triple_bound [Fintype F] : Fintype.card (Tables F J) ≤ 2 ^ tripleCost F J := by
  simp only [Tables, Triple, Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_bool]
  unfold tripleCost
  rw [mul_comm _ (Nat.clog _ _), pow_mul (2 : ℕ), ← pow_mul]
  rw [mul_comm (2 ^ 3)]
  exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) _) _

variable {F J}

theorem one_table (j : Triple J) (g : (Fin 3 → Bool) → F) :
    (fun x => g (readBit J x ∘ j)) ∈ simple F J := by
  refine ⟨fun k z => if k = j then g z else 1, ?_⟩
  ext x
  simp [evaluate]

theorem local_table {I : Type} [Fintype I] (f : (J → Bool) → F) (a : I → Option J)
    (hb : Fintype.card I ≤ 3)
    (hf : ∀ x y, (∀ j, readBit J x (a j) = readBit J y (a j)) → f x = f y) :
    f ∈ simple F J := by
  obtain ⟨e⟩ : Nonempty (I ↪ Fin 3) := Function.Embedding.nonempty_of_card_le (by simpa using hb)
  let addr := Function.extend e a (fun _ => none)
  let pull (x : J → Bool) := readBit J x ∘ addr
  have he (x y : J → Bool) (h : pull x = pull y) : f x = f y := by
    apply hf
    intro i
    simpa only [pull, Function.comp_apply, addr, e.injective.extend_apply] using congrFun h (e i)
  let k (t : Fin 3 → Bool) := f (Function.invFun pull t)
  have h := one_table addr k
  convert h using 1
  funext x
  exact he _ _ (Function.invFun_eq ⟨x, rfl⟩).symm

theorem prod_simple {I : Type} (S : Finset I) (f : I → (J → Bool) → F)
    (hf : ∀ i ∈ S, f i ∈ simple F J) :
    (fun x => ∏ i ∈ S, f i x) ∈ simple F J := by
  convert (simple F J).prod_mem hf using 1
  ext
  exact (Finset.prod_apply ..).symm

theorem check_simple (a b : Option J) :
    (fun x => if readBit J x a = readBit J x b then (1 : F) else 0) ∈ simple F J :=
  one_table ![a, b, none] (fun t => if t 0 = t 1 then 1 else 0)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Coloring
open scoped Classical
variable {F : Type} [Field F]

abbrev Addr (e : ℕ) := B e ⊕ B e
abbrev Control (S : Scheme F) (e : ℕ) := Bool × B S.k × (B S.e → Addr e)
abbrev Shape (S : Scheme F) (e : ℕ) := Fin (2 ^ e + 1) × (B e → Control S e) × Tables F (Addr e)
abbrev Recipe (S : Scheme F) (e : ℕ) := Shape S e × (B e → B S.ℓ)

variable {S : Scheme F} {e : ℕ}

def fetch {n u : ℕ} (x : B e → ℕ → Bool) (y : Fin n × Fin u → Bool) : Addr e → ℕ → Bool
  | .inl i, j => x i j
  | .inr i, j => if h : i.val < n ∧ j < u then y (⟨i, h.1⟩, ⟨j, h.2⟩) else false

def prior (o : B S.ℓ ≃ B S.ℓ) (c : Control S e) (t : B S.ℓ) (f : Addr e → ℕ → Bool) : F :=
  if c.1 then (S.decode (o.symm t)).value c.2.1 (fun i j => f (c.2.2 i) j.val) else 1

def run (o : B S.ℓ ≃ B S.ℓ) (u : ℕ) (r : Recipe S e) (x : B e → ℕ → Bool) : F :=
  ∑ y : Fin r.1.1.val × Fin u → Bool,
    (∏ i : B e, prior o (r.1.2.1 i) (r.2 i) (fetch x y)) *
      ∏ j : Fin u, evaluate F (Addr e) r.1.2.2 (fun i => fetch x y i j.val)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Coloring
open scoped Classical

variable {F : Type} [Fintype F] (S : Scheme F) (e : ℕ)

def shapeWidth := e + 1 + 2 ^ e * (1 + S.k + 2 ^ S.e * (e + 1)) + tripleCost F (Addr e)
def overhead := shapeWidth S e + 2 ^ e * Dense.used S.ℓ

private theorem card_addr : Fintype.card (Addr e) = 2 ^ (e + 1) := by
  simp only [Addr, B, Fintype.card_sum, Fintype.card_fin, pow_succ, mul_two]

omit [Fintype F] in
private theorem card_control : Fintype.card (Control S e) = 2 ^ (1 + S.k + 2 ^ S.e * (e + 1)) := by
  simp only [Control, Fintype.card_prod, Fintype.card_bool, Fintype.card_fun, card_addr, B, Fintype.card_fin]
  rw [← pow_mul, mul_comm (e + 1), pow_add, pow_add, pow_one, mul_assoc]

omit [Fintype F] in
private theorem card_controls : Fintype.card (B e → Control S e) = 2 ^ (2 ^ e * (1 + S.k + 2 ^ S.e * (e + 1))) := by
  rw [Fintype.card_fun, card_control, ← pow_mul, mul_comm]
  simp only [B, Fintype.card_fin]

private theorem prod_bound (A B C : Type) [Fintype A] [Fintype B] [Fintype C] (a b c : ℕ)
    (ha : Fintype.card A ≤ 2 ^ a) (hb : Fintype.card B ≤ 2 ^ b) (hc : Fintype.card C ≤ 2 ^ c) :
    Fintype.card (A × B × C) ≤ 2 ^ (a + b + c) := by
  rw [Fintype.card_prod, Fintype.card_prod, pow_add, pow_add, mul_assoc]
  exact Nat.mul_le_mul ha (Nat.mul_le_mul hb hc)

private theorem tables_bound (J : Type) [Fintype J] (I : Fintype (Tables F J)) :
    @Fintype.card _ I ≤ 2 ^ tripleCost F J := by
  convert! triple_bound F J using 2

theorem shape_bound : Fintype.card (Shape S e) ≤ 2 ^ shapeWidth S e := by
  have hn : Fintype.card (Fin (2 ^ e + 1)) ≤ 2 ^ (e + 1) := by
    rw [Fintype.card_fin, pow_succ, mul_two]
    exact Nat.add_le_add_left (Nat.two_pow_pos _) _
  exact prod_bound _ _ _ _ _ _ hn (card_controls S e).le (tables_bound (Addr e) inferInstance)

private def shapeCode : Shape S e ↪ B (shapeWidth S e) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (shape_bound S e))

variable {S e}

def recipeCode (r : Recipe S e) := Dense.pack (shapeCode S e r.1, r.2)

private theorem recipeCode_inj : Function.Injective (recipeCode (S := S) (e := e)) := by
  intro r s h
  obtain ⟨ha, hb⟩ := Prod.mk.inj (Dense.injective h)
  exact Prod.ext ((shapeCode S e).injective ha) hb

theorem recipe_length (r : Recipe S e) :
    Dense.used (recipeCode r) ≤ overhead S e + Dense.cost r.2 := by
  simpa only [recipeCode, overhead, Dense.header, B, Fintype.card_fin] using
    Dense.length (shapeCode S e r.1, r.2)

variable [Field F] (o : B S.ℓ ≃ B S.ℓ) (u cap : ℕ)

def decoder (c : B cap) : (B e → ℕ → Bool) → F :=
  run o u (Function.invFun (recipeCode (S := S) (e := e)) c.val)

variable (target : (B e → ℕ → Bool) → F)

private def candidates := Finset.univ.filter (fun c : B cap => decoder o u cap c = target)

def canonical : B cap :=
  if h : (candidates o u cap target).Nonempty then (candidates o u cap target).min' h else 0

variable {o u cap target}

theorem canonical_spec (r : Recipe S e) (hr : run o u r = target)
    (hc : overhead S e + Dense.cost r.2 ≤ cap) :
    decoder o u cap (canonical o u cap target) = target ∧
      Dense.used (canonical o u cap target).val ≤ overhead S e + Dense.cost r.2 := by
  let c : B cap := ⟨recipeCode r, Dense.used_le.mp ((recipe_length r).trans hc)⟩
  let t := candidates o u cap target
  have ht : c ∈ t := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    change run o u (Function.invFun recipeCode (recipeCode r)) = target
    rw [Function.leftInverse_invFun recipeCode_inj r]
    exact hr
  have hn : t.Nonempty := ⟨c, ht⟩
  have he : canonical o u cap target = t.min' hn := dite_eq_left hn
  rw [he]
  refine ⟨(Finset.mem_filter.mp (t.min'_mem hn)).2, Dense.used_le.mpr ?_⟩
  exact lt_of_le_of_lt (t.min'_le c ht) (Dense.used_le.mp (recipe_length r))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring
open scoped Classical
variable {F A T : Type} {m e l s d : ℕ}

namespace Dense

def split (c : (code m e l s d).obj) : B (code m e 0 s d).width × (B m → B l) :=
  ((code m e 0 s d).serial (c.1, fun i => ((c.2 i).1, 0, (c.2 i).2.2)), fun i => (c.2 i).2.1)

private theorem split_inj : Function.Injective (split (m := m) (e := e) (l := l) (s := s) (d := d)) := by
  intro x y h
  obtain ⟨a, b⟩ := Prod.mk.inj h
  obtain ⟨u, v⟩ := Prod.mk.inj ((code m e 0 s d).serial.injective a)
  refine Prod.ext u (funext fun i => ?_)
  have he := congrFun v i
  exact Prod.ext (Prod.mk.inj he).1 (Prod.ext (congrFun b i) (Prod.mk.inj (Prod.mk.inj he).2).2)

def index (c : (code m e l s d).obj) := pack (split c)

theorem index_inj : Function.Injective (index (m := m) (e := e) (l := l) (s := s) (d := d)) :=
  injective.comp split_inj

def overhead (m e l s d : ℕ) := (code m e 0 s d).width + 2 ^ m * used l

theorem index_length (c : (code m e l s d).obj) :
    used (index c) ≤ overhead m e l s d + ∑ i, used ((c.2 i).2.1).val := by
  simpa only [index, overhead, header, cost, split, B, Fintype.card_fin] using length (split c)

def encode (q : ℕ) (c : (code m e l s d).obj) : B q :=
  if h : index c < 2 ^ q then ⟨index c, h⟩ else 0

def unpack (q : ℕ) (v : B q) : (code m e l s d).obj :=
  Function.invFun index v.val

theorem encode_val {q : ℕ} {c : (code m e l s d).obj} (h : used (index c) ≤ q) :
    (encode q c).val = index c := by simp [encode, used_le.mp h]

theorem unpack_encode {q : ℕ} {c : (code m e l s d).obj} (h : used (index c) ≤ q) :
    unpack q (encode q c) = c := by
  rw [unpack, encode_val h]
  exact Function.leftInverse_invFun index_inj c

end Dense

namespace Packed
variable [Fintype A] (p : Packed A T e l s d) (g : A ↪ B m) (f : T ↪ B e)

theorem index_length :
    Dense.used (Dense.index (p.encode g f)) ≤
      Dense.overhead m e l s d + ∑ i, Dense.used (p.tag i).val := by
  refine (Dense.index_length _).trans_eq (congrArg _ ?_)
  symm
  refine Fintype.sum_of_injective g g.injective _ _ ?_ ?_
  · intro j hj
    simp only [encode, Function.extend_apply' _ _ _ hj]
    exact Dense.used_zero
  · intro i
    rw [store]

theorem unpack_encode {q : ℕ} (h : Dense.overhead m e l s d + (∑ i, Dense.used (p.tag i).val) ≤ q) :
    Dense.unpack q (Dense.encode q (p.encode g f)) = p.encode g f :=
  Dense.unpack_encode ((p.index_length g f).trans h)

end Packed
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Post
open Coloring

abbrev field (d e ℓ : ℕ) : Format :=
  .pair (.addr ℓ) (.pair .bit (.pair .bit (.pair (.addr d) (.addr e))))

abbrev record (d e ℓ : ℕ) (Y : Format) : Format :=
  .pair .bit (.pair (.vec e (field d e ℓ)) Y)

theorem width_record (d e ℓ : ℕ) (Y : Format) :
    (record d e ℓ Y).width = 1 + (2 ^ e * (ℓ + (1 + (1 + (d + e)))) + Y.width) := by
  simp [record, field]

variable {F : Type} [Field F] {m d h e l s ℓ a : ℕ} {Y : Format}

abbrev unused : (field d e ℓ).obj := (0, false, false, 0, 0)

def vacant : (record d e ℓ Y).obj := (false, fun _ => unused, Y.serial.symm 0)

def pattern (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (r : (record d e ℓ Y).obj) : Assembly.Pattern F d 0 e where
  width _ t := M.length (r.2.1 t).1
  direction _ t := (r.2.1 t).2.1
  peer _ t := if (r.2.1 t).2.2.1 then some ((r.2.1 t).2.2.2.1, 0, (r.2.1 t).2.2.2.2) else none
  value _ x := if r.1 then M.decode (fun t => M.length (r.2.1 t).1) (unpack r.2.2) (fun i => x i.1 i.2) else 1

abbrev scheme (m d h e : ℕ) (Y : Format) (M : Menu F l s ℓ)
    (unpack : Y.obj → (code a e l s ℓ).obj) : Scheme F :=
  ⟨m, d, h, 0, e, (record d e ℓ Y).width, pattern M unpack ∘ (record d e ℓ Y).serial.symm⟩

def write (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (nav : B m → B d → B m) (R : B m → B h → (record d e ℓ Y).obj) :
    (scheme m d h e Y M unpack).format.obj :=
  fun v => (nav v, (record d e ℓ Y).serial ∘ R v)

theorem read_write (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (nav : B m → B d → B m) (R : B m → B h → (record d e ℓ Y).obj)
    (v : (scheme m d h e Y M unpack).Vtx) :
    (scheme m d h e Y M unpack).pattern (write M unpack nav R) v = pattern M unpack (R v.1 v.2.1) :=
  congrArg (pattern M unpack) ((record d e ℓ Y).serial.symm_apply_apply (R v.1 v.2.1))

theorem table_eq (M : Menu F l s ℓ) (unpack : Y.obj → (code a e l s ℓ).obj)
    (out : (scheme m d h e Y M unpack).format.obj)
    (v : (scheme m d h e Y M unpack).Vtx) (r : (record d e ℓ Y).obj)
    (hr : (scheme m d h e Y M unpack).pattern out v = pattern M unpack r)
    (x : (scheme m d h e Y M unpack).LocalPin out v → Bool) :
    (scheme m d h e Y M unpack).table out v x = if r.1 then
      M.decode (fun t => (scheme m d h e Y M unpack).width out (v, t)) (unpack r.2.2) x else 1 := by
  have eq (P : Assembly.Pattern F d 0 e) (he : P = pattern M unpack r) (j : B 0)
      (x : Positions (P.width j) → Bool) :
      P.value j (fun s i => x ⟨s, i⟩) =
        if r.1 then M.decode (P.width j) (unpack r.2.2) x else 1 := by
    subst P
    rfl
  exact eq _ hr _ x

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Post
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring
open scoped Classical

namespace Dense

def concat (h l : ℕ) : B h × B l ≃ B (h + l) :=
  finProdFinEquiv.trans (finCongr (pow_add 2 h l).symm)

theorem concat_length {h l : ℕ} (a : B h) (b : B l) :
    used (concat h l (a, b)).val ≤ used a.val + l := by
  rw [used_le, pow_add 2 (used a.val) l]
  change b.val + 2 ^ l * a.val < _
  calc
    _ < 2 ^ l + 2 ^ l * a.val := Nat.add_lt_add_right b.isLt _
    _ = (a.val + 1) * 2 ^ l := by rw [add_mul, one_mul, mul_comm a.val, add_comm]
    _ ≤ _ := Nat.mul_le_mul_right _ (used_le.mp le_rfl)

end Dense

namespace Post

abbrev headerFmt (d e n : ℕ) := Format.pair .bit (.vec e (field d e n))
abbrev width (d e n l : ℕ) := (record d e n (.addr l)).width

private theorem width_eq (d e n l : ℕ) : l + (headerFmt d e n).width = width d e n l := by
  simp only [width, headerFmt, record, Format.width_pair, Format.width_addr]
  omega

def order (d e n l : ℕ) : B (width d e n l) ≃ B (width d e n l) :=
  (record d e n (.addr l)).serial.symm |>.trans ((Equiv.prodAssoc _ _ _).symm.trans
    ((Equiv.prodComm _ _).trans (((Equiv.refl _).prodCongr (headerFmt d e n).serial).trans
      ((Dense.concat _ _).trans (finCongr (congrArg (2^·) (width_eq d e n l)))))))

theorem order_length {d e n l : ℕ} (c : (record d e n (.addr l)).obj) :
    Dense.used (order d e n l ((record d e n (.addr l)).serial c)).val ≤
      Dense.used c.2.2.val + (headerFmt d e n).width := by
  simp only [order, Equiv.trans_apply, Equiv.symm_apply_apply]
  exact Dense.concat_length c.2.2 ((headerFmt d e n).serial (c.1, c.2.1))

end Post

namespace Kind
variable {F : Type} [Field F] (S : Scheme F) (P : Packing.Gadget F) (c : ℕ)

abbrev Small := B S.k ⊕ Role P ⊕ B c

def width := Dense.used (Fintype.card (Small S P c))

private def tags : Small S P c ↪ B (width S P c) :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (le_of_lt (Dense.used_le.mp le_rfl)))

variable (o : B S.ℓ ≃ B S.ℓ)

private def parts : Kind S P c → B S.ℓ × Small S P c
  | .inl x => (o x.1, .inl x.2)
  | .inr x => (0, .inr x)

private theorem parts_inj : Function.Injective (parts S P c o) := by
  rintro (⟨x, i⟩|x) (⟨y, j⟩|y) h <;> simp [parts] at h ⊢ <;> exact h

def names : Kind S P c ↪ B (S.ℓ + width S P c) :=
  (⟨parts S P c o, parts_inj S P c o⟩ : Kind S P c ↪ _).trans
    (((Function.Embedding.refl _).prodMap (tags S P c)).trans (Dense.concat _ _).toEmbedding)

def carried (j : Kind S P c) := Dense.used (parts S P c o j).1.val

theorem names_length (j : Kind S P c) :
    Dense.used (names S P c o j).val ≤ carried S P c o j + width S P c :=
  Dense.concat_length _ _

@[simp] theorem carried_old (x : B S.ℓ) (i : B S.k) :
    carried S P c o (.inl (x, i)) = Dense.used (o x).val := rfl

@[simp] theorem carried_new (i : Role P ⊕ B c) : carried S P c o (.inr i) = 0 :=
  Dense.used_zero

end Kind

namespace Post

variable {F A T : Type} [Field F] [Fintype A]
    {m e d s n c : ℕ} (S : Scheme F) (P : Packing.Gadget F) (o : B S.ℓ ≃ B S.ℓ)
    (p : Packed A T e (S.ℓ + Kind.width S P c) s n)
    (g : A ↪ B m) (f : T ↪ B e)

def bookkeeping (m e s n old role : ℕ) :=
  Dense.overhead m e (old + role) s n + 2 ^ m * role

theorem packed_length (t : A → Kind S P c) (ht : p.tag = Kind.names S P c o ∘ t) :
    Dense.used (Dense.index (p.encode g f)) ≤
      bookkeeping m e s n S.ℓ (Kind.width S P c) + ∑ i, Kind.carried S P c o (t i) := by
  refine (p.index_length g f).trans ?_
  have ha : Fintype.card A ≤ 2 ^ m := by simpa using Fintype.card_le_of_injective g g.injective
  have h : (∑ i, Dense.used (p.tag i).val) ≤ ∑ i, (Kind.carried S P c o (t i) + Kind.width S P c) := by
    rw [ht]
    exact Finset.sum_le_sum fun i _ => Kind.names_length S P c o (t i)
  simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at h
  have h' := Nat.mul_le_mul_right (Kind.width S P c) ha
  unfold bookkeeping
  omega

theorem stored_length {l bound : ℕ} (t : A → Kind S P c)
    (ht : p.tag = Kind.names S P c o ∘ t)
    (hb : (∑ i, Kind.carried S P c o (t i)) ≤ bound)
    (hl : bookkeeping m e s n S.ℓ (Kind.width S P c) + bound ≤ l)
    (v : (record d e n (.addr l)).obj) (hv : v.2.2 = Dense.encode l (p.encode g f)) :
    Dense.unpack l v.2.2 = p.encode g f ∧
    Dense.used (order d e n l ((record d e n (.addr l)).serial v)).val ≤
      (headerFmt d e n).width + bookkeeping m e s n S.ℓ (Kind.width S P c) + bound := by
  have h := (packed_length S P o p g f t ht).trans (Nat.add_le_add_left hb _)
  refine ⟨by rw [hv]; exact Dense.unpack_encode (h.trans hl), ?_⟩
  have he := order_length v
  rw [hv, Dense.encode_val (h.trans hl)] at he
  omega

end Post
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a}
  {m' d h' e ℓ n l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
  {u : Y.obj → (code n e l s ℓ).obj}

variable (A : Allocation P G g m i p q (Post.scheme m' d h' e Y M u))

def header (A : Allocation P G g m i p q (Post.scheme m' d h' e Y M u)) (size : (Face g m P i p) → B ℓ) : (Face g m P i p) → (Post.field d e ℓ).obj
  | .inl j => (size (.inl j), S.direction r (p.vertex j.val.1, j.val.2), false, 0, 0)
  | .inr (b, t) =>
    (size (.inr (b, t)), t, true, A.index ((endHost (p := p) (q := q)) b t) ((endHost (p := p) (q := q)) b (!t)), A.unitSeat b (!t))

variable {nav : B m' → B d → B m'} {R : B m' → B h' → (Post.record d e ℓ Y).obj}
  {size : Face g m P i p → B ℓ}

structure Emitted (A : Allocation P G g m i p q (Post.scheme m' d h' e Y M u)) (size : (Face g m P i p) → B ℓ) (nav : B m' → B d → B m')
    (R : B m' → B h' → (Post.record d e ℓ Y).obj) : Prop where
  zero : M.length 0 = 0
  length : ∀ j, M.length (size j) = visibleWidth g m P i p z j
  active : ∀ v, (R (A.vertex v).1 (A.vertex v).2.1).1 = true
  vacant : ∀ v : ((Post.scheme m' d h' e Y M u)).Vtx, v ∉ Set.range A.vertex → (R v.1 v.2.1).1 = false
  used : ∀ j : (Face g m P i p), let t : ((Post.scheme m' d h' e Y M u)).Span := A.span j
    (R t.1.1 t.1.2.1).2.1 t.2 = A.header size j
  idle : ∀ t : ((Post.scheme m' d h' e Y M u)).Span, t ∉ Set.range A.span → (R t.1.1 t.1.2.1).2.1 t.2 = Post.unused
  hop : ∀ (b : g.Survivors m P i) t, let v := (endHost (p := p) (q := q)) b t
    let w := (endHost (p := p) (q := q)) b (!t)
    nav (A.host v) (A.index v w) = A.host w

namespace Emitted
variable {A} (H : A.Emitted size nav R)

include H in
theorem lengths : A.Lengths (Post.write M u nav R) where
  used j := by
    rw [Scheme.width, Post.read_write]
    change M.length ((R _ _).2.1 _).1 = _
    rw [H.used j]
    rcases j with j|⟨b, t⟩ <;> exact H.length _
  idle t ht := by
    rw [Scheme.width, Post.read_write]
    change M.length ((R _ _).2.1 _).1 = _
    rw [H.idle t ht]
    exact H.zero

include H in
theorem exposed_direction (j : p.BorderSpan) :
    ((Post.scheme m' d h' e Y M u)).direction (Post.write M u nav R) (A.span (.inl j)) = S.direction r (p.vertex j.val.1, j.val.2) := by
  rw [Scheme.direction, Post.read_write]
  change ((R _ _).2.1 _).2.1 = _
  rw [H.used]
  rfl

theorem agrees (hz : 0 < z)
    (hs : ∀ v t, M.decode (fun a => ((Post.scheme m' d h' e Y M u)).width (Post.write M u nav R) (A.vertex v, a))
        (u (R (A.vertex v).1 (A.vertex v).2.1).2.2) t =
      Transcript.sample ((g.contract m P G.units hz i).table v) (t ∘ A.pin H.lengths hz v)) :
    A.Agrees H.lengths hz where
  sample v t := by
    rw [Post.table_eq M u (Post.write M u nav R) _ _ (Post.read_write _ _ _ _ _), H.active]
    exact hs v t
  vacant v hv t := by
    rw [Post.table_eq M u (Post.write M u nav R) _ _ (Post.read_write _ _ _ _ _), H.vacant v hv]
    rfl
  outside j := by
    rw [Scheme.peer, Post.read_write]
    simp only [Post.pattern, H.used, header, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  idle t ht := by
    rw [Scheme.peer, Post.read_write]
    simp only [Post.pattern, H.idle t ht, Post.unused, Bool.false_eq_true, ↓reduceIte, Option.map_none]
  dir b t := by
    rw [Scheme.direction, Post.read_write]
    simp only [Post.pattern, H.used, header]
  link b t := by
    dsimp only
    rw [Post.read_write]
    simp only [Post.pattern, H.used, header, ↓reduceIte]
  nav b t := H.hop b t

theorem boundary (hz : 0 < z) (hA : A.Agrees H.lengths hz) (t : slots x ⊕ slots y) :
    let p' := A.presentation H.lengths hz hA
    let b := p.toSeating.ends (boundaryEnd _ t)
    let b' := p'.toSeating.ends (boundaryEnd _ t)
    ((Post.scheme m' d h' e Y M u)).width (Post.write M u nav R) b'.1 = S.width r b.1 ∧ ((Post.scheme m' d h' e Y M u)).direction (Post.write M u nav R) b'.1 = S.direction r b.1 ∧
      b'.2.val = b.2.val := by
  obtain ⟨j, rfl⟩ := p.exteriorBits.surjective t
  dsimp only [presentation]
  rw [p.border_pin, A.exposed_pin]
  exact ⟨H.lengths.used (.inl j.1), H.exposed_direction j.1, rfl⟩

theorem floor (hz : 0 < z) (hA : A.Agrees H.lengths hz) {w : ℕ}
    (hw : ∀ b, w ≤ p.borderWidth b) :
    ∀ b, w ≤ (A.presentation H.lengths hz hA).borderWidth b := by
  let p' := A.presentation H.lengths hz hA
  intro b
  let j : p'.BorderBit := ⟨b, ⟨0, b.property.1⟩⟩
  obtain ⟨t, ht⟩ := p.exteriorBits.surjective (p'.exteriorBits j)
  have h := (H.boundary hz hA (p'.exteriorBits j)).1
  rw [p'.border_pin, ← ht, p.border_pin] at h
  exact (hw _).trans_eq h.symm

end Emitted
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
open Coloring Packing
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z a : ℕ}
  {P : Gadget F} {G : HostNet F L h (P.b * z)}
  {Δ D k : ℕ} {B' : ℝ} {g : Grouping G.N G.C Δ D k B' G.load}
  {m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix} {i : g.Choice m P}
  {S : Scheme F} {r : S.format.obj} {p : S.Presentation r G.diagram}
  {q : G.Projection Δ D a}
  {m' d h' e ℓ n l s : ℕ} {Y : Format} {M : Menu F l s ℓ}
  {u : Y.obj → (code n e l s ℓ).obj}

variable (A : Allocation P G g m i p q (Post.scheme m' d h' e Y M u))

variable (size : Face g m P i p → B ℓ) (data : Site G.V h → Y.obj)

def fields (v : Site G.V h) : B e → (Post.field d e ℓ).obj :=
  Function.extend (A.seat v) (fun j => A.header size j.val) (fun _ => Post.unused)

def localRecord (v : Site G.V h) : (Post.record d e ℓ Y).obj :=
  (true, A.fields size v, data v)

def records (x : B m') (y : B h') : (Post.record d e ℓ Y).obj :=
  Function.extend A.vertex (A.localRecord size data) (fun _ => Post.vacant) (x, y, 0)

theorem record_at (v : Site G.V h) :
    A.records size data (A.vertex v).1 (A.vertex v).2.1 = A.localRecord size data v :=
  A.vertex.injective.extend_apply _ _ v

theorem record_vacant (v : ((Post.scheme m' d h' e Y M u)).Vtx) (hv : v ∉ Set.range A.vertex) :
    A.records size data v.1 v.2.1 = Post.vacant := by
  have he : (v.1, v.2.1, (0 : B 0)) = v := Prod.ext rfl (Prod.ext rfl (Fin.eq_zero _).symm)
  unfold records
  rw [he]
  exact Function.extend_apply' _ _ _ hv

variable (nav : B m' → B d → B m')

theorem emitted (h₀ : M.length 0 = 0) (hsize : ∀ j, M.length (size j) = visibleWidth g m P i p z j)
    (hop : ∀ (b : g.Survivors m P i) t, nav (A.host ((endHost (p := p) (q := q)) b t))
      (A.index ((endHost (p := p) (q := q)) b t) ((endHost (p := p) (q := q)) b (!t))) = A.host ((endHost (p := p) (q := q)) b (!t))) :
    A.Emitted size nav (A.records size data) where
  zero := h₀
  length := hsize
  active v := by rw [record_at]; rfl
  vacant v hv := by rw [record_vacant _ _ _ _ hv]; rfl
  used j := by
    let v := whereAt g m P G.units i p j
    change (A.records size data (A.vertex v).1 (A.vertex v).2.1).2.1 (A.slot j) = _
    rw [record_at]
    let e : Visible g m P G.units i p v := ⟨j, rfl⟩
    change A.fields size v (A.seat v e) = A.header size e.val
    rw [fields, (A.seat v).injective.extend_apply]
  idle t ht := by
    rcases t with ⟨v, j⟩
    by_cases hv : v ∈ Set.range A.vertex
    · obtain ⟨w, rfl⟩ := hv
      rw [record_at]
      have hn : j ∉ Set.range (A.seat w) := by
        rintro ⟨e, rfl⟩
        exact ht ⟨e.val, Prod.ext (congrArg A.vertex e.property) (A.slot_eq w e)⟩
      change A.fields size w j = _
      rw [fields, Function.extend_apply' _ _ _ hn]
    · rw [record_vacant _ _ _ _ hv]
      rfl
  hop := hop

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround.Allocation
end
end
