import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book032
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

def boundaryEnd (G : Diagram F x y) : slots x ⊕ slots y ↪ G.End where
  toFun := Sum.map Sum.inl Sum.inl
  inj' := by rintro (i|i) (j|j) h <;> cases h <;> rfl

omit [Field F] in
theorem station_boundary (G : Diagram F x y) (i : slots x ⊕ slots y) :
    G.station (boundaryEnd G i) = portEnd G i := by cases i <;> rfl

namespace Scheme.Presentation
variable {S : Scheme F} {r : S.format.obj} {G : Diagram F x y} (p : S.Presentation r G)

abbrev BorderSpan := {q : G.V × B S.e //
  0 < S.width r (p.vertex q.1, q.2) ∧ S.peer r (p.vertex q.1, q.2) = none}

def borderWidth (q : p.BorderSpan) := S.width r (p.vertex q.val.1, q.val.2)

abbrev BorderBit := Σ q : p.BorderSpan, Fin (p.borderWidth q)

def borderPin (b : p.BorderBit) : S.Pin r := ⟨(p.vertex b.1.val.1, b.1.val.2), b.2⟩

private theorem injective : Function.Injective p.borderPin := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  obtain ⟨hs, ht⟩ := Sigma.mk.inj he
  obtain ⟨hv, hi⟩ := Prod.mk.inj hs
  have h : i = j := Subtype.ext (Prod.ext (p.vertex.injective hv) hi)
  subst j
  exact Sigma.ext rfl ht

theorem no_peer (e : G.End) :
    S.peer r (p.toSeating.ends e).1 = none ↔ e ∈ Set.range (boundaryEnd G) := by
  rcases e with (i|j)|(i|j)
  · exact iff_of_true (p.input i) ⟨.inl i, rfl⟩
  · refine iff_of_false (by rw [(p.internal j).1]; simp) ?_
    rintro ⟨_|_, h⟩ <;> cases h
  · exact iff_of_true (p.output i) ⟨.inr i, rfl⟩
  · refine iff_of_false (by rw [(p.proper _ _ (p.internal j).1).1]; simp) ?_
    rintro ⟨_|_, h⟩ <;> cases h

private theorem side_bijection :
    ∃ e : p.BorderBit ≃ slots x ⊕ slots y, ∀ b,
      p.toSeating.ends (boundaryEnd G (e b)) = p.borderPin b := by
  have ex (b : p.BorderBit) : ∃ t, p.toSeating.ends (boundaryEnd G t) = p.borderPin b := by
    let i := p.toSeating.ends.symm (p.borderPin b)
    have hp : S.peer r (p.toSeating.ends i).1 = none := by
      rw [show p.toSeating.ends i = p.borderPin b from p.toSeating.ends.apply_symm_apply _]
      exact b.1.property.2
    obtain ⟨t, ht⟩ := (p.no_peer i).mp hp
    exact ⟨t, p.toSeating.ends.eq_symm_apply.mp ht⟩
  choose f hf using ex
  have bij : Function.Bijective f := by
    constructor
    · intro i j he
      apply p.injective
      rw [← hf, ← hf, he]
    · intro i
      have cover (a : S.Pin r) (ha : S.peer r a.1 = none) : ∃ b, p.borderPin b = a := by
        obtain ⟨⟨v, n⟩, j⟩ := a
        obtain ⟨w, rfl⟩ := p.cover ⟨(v, n), j⟩
        exact ⟨⟨⟨(w, n), j.pos, ha⟩, j⟩, rfl⟩
      obtain ⟨b, hb⟩ := cover _ ((p.no_peer _).mpr ⟨i, rfl⟩)
      exact ⟨b, (boundaryEnd G).injective (p.toSeating.ends.injective ((hf b).trans hb))⟩
  exact ⟨Equiv.ofBijective f bij, hf⟩

def exteriorBits : p.BorderBit ≃ slots x ⊕ slots y := p.side_bijection.choose

theorem border_pin (b : p.BorderBit) :
    p.toSeating.ends (boundaryEnd G (p.exteriorBits b)) = p.borderPin b :=
  p.side_bijection.choose_spec b

theorem border_station (b : p.BorderBit) : portEnd G (p.exteriorBits b) = b.1.val.1 := by
  have he (i : G.End) : p.vertex (G.station i) = (p.toSeating.ends i).1.1 := by
    obtain ⟨⟨v, j⟩, rfl⟩ := G.portEquiv.surjective i
    rw [G.station_port, p.toSeating.ends_at]
    rfl
  apply p.vertex.injective
  rw [← station_boundary, he, p.border_pin]
  rfl

end Scheme.Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
open Packing Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)

abbrev before := G.expanded (g.expansion m P s hz) i

abbrev cluster :=
  (before g m P s hz i).partition (Sum.elim (g.assign m P s i) (g.locate m (g.layout m P i)))

def old : G.End → (before g m P s hz i).End
  | .inl t => .inl (t.map id Sum.inl)
  | .inr t => .inr (t.map id (fun e => .inr (.inl e)))

def left (e : G.E) : (before g m P s hz i).End := .inr (.inr (.inl e))
def right (e : G.E) : (before g m P s hz i).End := .inl (.inr (.inr (.inl e)))

def supply (v : g.Parties m) (j : g.Supply m P i × Fin z) : (before g m P s hz i).End :=
  if (g.supplies m j.1).1 = v then .inl (.inr (.inr (.inr j))) else .inr (.inr (.inr (.inr j)))

variable (w : Bit (cluster g m P s hz i) → Bool)

abbrev read := w ∘ address (cluster g m P s hz i)

theorem old_factor (v : G.V) :
    factor (cluster g m P s hz i) (.inl v) w =
      Transcript.sample (G.table v) (read g m P s hz i w ∘ old g m P s hz i ∘ named G v) := by
  rw [factor, Diagram.weight_expanded]
  unfold Diagram.Expansion.entry Diagram.weight Transcript.sample
  apply congrArg₂ (G.table v).2.2 <;> apply congrArg <;> funext t
  · change Sum.elim _ _ (G.src ⟨v, t⟩) = read g m P s hz i w (old g m P s hz i (.inl (G.src ⟨v, t⟩)))
    cases G.src ⟨v, t⟩ <;> rfl
  · change Sum.elim _ _ (G.dst ⟨v, t⟩) = read g m P s hz i w (old g m P s hz i (.inr (G.dst ⟨v, t⟩)))
    cases G.dst ⟨v, t⟩ <;> rfl

theorem new_factor (v : g.Parties m) :
    factor (cluster g m P s hz i) (.inr v) w =
      (g.expansion m P s hz).entry i v (read g m P s hz i w ∘ left g m P s hz i)
        (read g m P s hz i w ∘ right g m P s hz i) (read g m P s hz i w ∘ supply g m P s hz i v) := by
  rw [factor, Diagram.weight_expanded]
  unfold Diagram.Expansion.entry
  apply congrArg ((g.expansion m P s hz).entry i v (read g m P s hz i w ∘ left g m P s hz i)
    (read g m P s hz i w ∘ right g m P s hz i))
  funext j
  unfold supply
  simp only [Function.comp_apply]
  split_ifs <;> rfl

def original (e : m.items) (q : Fin 2 × Fin (P.b * z)) :=
  s.bits.symm (m.pairEdge (e, q.1), q.2)

def inserted (e : m.items) (r : Σ j : Fin 8, Fin ((i e).2.1 j * z)) : g.Supply m P i × Fin z :=
  (.inl ⟨e, r.1, (finProdFinEquiv.symm r.2).1⟩, (finProdFinEquiv.symm r.2).2)

theorem paired_factor (e : m.items) (j : Fin 6) :
    factor (cluster g m P s hz i) (.inr (.inl ⟨e, j⟩)) w =
      (P.packet z hz).rule.entry (i e) j
        (read g m P s hz i w ∘ left g m P s hz i ∘ original g m P s e)
        (read g m P s hz i w ∘ right g m P s hz i ∘ original g m P s e)
        (read g m P s hz i w ∘ supply g m P s hz i (.inl ⟨e, j⟩) ∘ inserted g m P i e) := by
  rw [new_factor, g.expansion_pair]
  rfl

def carry (r : m.unpaired × Fin (P.b * z)) : g.Supply m P i × Fin z :=
  (.inr (r.1, (finProdFinEquiv.symm r.2).1), (finProdFinEquiv.symm r.2).2)

theorem unpaired_factor (v : V × Cell h) :
    factor (cluster g m P s hz i) (.inr (.inr v)) w =
      Spectral.Packet.checkAt F (fun r : m.unpaired × Fin (P.b * z) => (src r.1, ix r.1)) v
        (fun r => read g m P s hz i w (left g m P s hz i (s.bits.symm (r.1, r.2))))
        (read g m P s hz i w ∘ supply g m P s hz i (.inr v) ∘ carry g m P i) *
      Spectral.Packet.checkAt F (fun r : m.unpaired × Fin (P.b * z) => (dst r.1, ix r.1)) v
        (fun r => read g m P s hz i w (right g m P s hz i (s.bits.symm (r.1, r.2))))
        (read g m P s hz i w ∘ supply g m P s hz i (.inr v) ∘ carry g m P i) := by
  rw [new_factor, g.expansion_single]
  rfl

theorem unpaired_idle (v : V × Cell h) (hs : ∀ e : m.unpaired, (src e, ix e) ≠ v)
    (ht : ∀ e : m.unpaired, (dst e, ix e) ≠ v) :
    factor (cluster g m P s hz i) (.inr (.inr v)) w = 1 := by
  rw [unpaired_factor]
  simp [Spectral.Packet.checkAt, hs, ht]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround

open Packing
open scoped Classical

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)

abbrev Segment := E ⊕ E ⊕ g.Supply m P i

def segmentWidth (z : ℕ) : Segment g m P i → ℕ
  | .inl _ | .inr (.inl _) => P.b * z
  | .inr (.inr _) => z

def ends : Segment g m P i → Site V h × Site V h
  | .inl e => let v := g.route m (g.layout m P i) (src e) (ix e); (v, v)
  | .inr (.inl e) => let v := g.route m (g.layout m P i) (dst e) (ix e); (v, v)
  | .inr (.inr e) => g.contact m (g.layout m P i) e

def segmentBits : (Σ j, Fin (segmentWidth g m P i z j)) ≃ (before g m P s hz i).E :=
  let e := (Equiv.sigmaEquivProd E (Fin (P.b * z))).trans s.bits.symm
  (Equiv.sumSigmaDistrib _).trans (e.sumCongr
    ((Equiv.sumSigmaDistrib _).trans (e.sumCongr (Equiv.sigmaEquivProd _ (Fin z)))))

theorem endpoints (j : Σ q, Fin (segmentWidth g m P i z q)) :
    let D := before g m P s hz i
    let H := cluster g m P s hz i
    let e := segmentBits g m P s hz i j
    (H.owner (D.source e), H.owner (D.target e)) = ends g m P i j.1 := by
  let col := g.layout m P i
  have old (e : E × Fin (P.b * z)) :
      g.assign m P s i (G.source (s.bits.symm e)) = g.route m col (src e.1) (ix e.1) ∧
      g.assign m P s i (G.target (s.bits.symm e)) = g.route m col (dst e.1) (ix e.1) := by
    simp only [Grouping.assign, s.left, s.right, Equiv.apply_symm_apply, col, and_self]
  rcases j with ⟨j|j|j, t⟩
  · let e : E × Fin (P.b * z) := (j, t)
    change (g.assign m P s i (G.source (s.bits.symm e)),
      g.locate m col (g.demand m (s.bits (s.bits.symm e))).1) = _
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (old e).1 (congrArg Prod.fst (g.locate_demand m col e))
  · let e : E × Fin (P.b * z) := (j, t)
    change (g.locate m col (g.demand m (s.bits (s.bits.symm e))).2,
      g.assign m P s i (G.target (s.bits.symm e))) = _
    rw [Equiv.apply_symm_apply]
    exact Prod.ext (congrArg Prod.snd (g.locate_demand m col e)) (old e).2
  · exact g.locate_supply m col j

abbrev Hidden (v : Site V h) := {q : Segment g m P i // ends g m P i q = (v, v)}

def hiddenBits (v : Site V h) :
    (Σ j : Hidden g m P i v, Fin (segmentWidth g m P i z j.val)) ≃
      (cluster g m P s hz i).hidden v := by
  let D := before g m P s hz i
  let H := cluster g m P s hz i
  let E := segmentBits g m P s hz i
  let f (j : Σ j : Hidden g m P i v, Fin (segmentWidth g m P i z j.val)) := E ⟨j.1.val, j.2⟩
  have he (j : Σ j : Hidden g m P i v, Fin (segmentWidth g m P i z j.val)) :
      H.owner (D.source (f j)) = v ∧ H.owner (D.target (f j)) = v :=
    Prod.mk.inj ((endpoints g m P s hz i _).trans j.1.property)
  refine Equiv.ofBijective (fun j => ⟨⟨f j, (he j).1.trans (he j).2.symm⟩, (he j).1⟩) ⟨?_, ?_⟩
  · rintro ⟨⟨q, hq⟩, t⟩ ⟨⟨r, hr⟩, u⟩ hh
    have eq := E.injective (congrArg (fun x => x.val.val) hh)
    cases eq
    rfl
  · rintro ⟨⟨j, hj⟩, hv⟩
    obtain ⟨⟨q, t⟩, rfl⟩ := E.surjective j
    have ht : ends g m P i q = (v, v) :=
      (endpoints g m P s hz i ⟨q, t⟩).symm.trans (Prod.ext hv (hj.symm.trans hv))
    exact ⟨⟨⟨q, ht⟩, t⟩, rfl⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround

open Packing
open scoped Classical

def endIndex {F : Type} {a b : Wire} (G : Diagram F a b) :
    (slots a ⊕ slots b) ⊕ (G.E × Bool) ≃ G.End where
  toFun
    | .inl p => boundaryEnd G p
    | .inr (e, t) => cond t (.inr (.inr e)) (.inl (.inr e))
  invFun
    | .inl (.inl p) => .inl (.inl p)
    | .inr (.inl p) => .inl (.inr p)
    | .inl (.inr e) => .inr (e, false)
    | .inr (.inr e) => .inr (e, true)
  left_inv := by rintro ((_|_)|⟨_, _|_⟩) <;> rfl
  right_inv := by rintro ((_|_)|(_|_)) <;> rfl

variable {F V E : Type} [Field F] [Fintype V] [Fintype E] {a b : Wire}
  {N C : V → Finset V} {Δ D h k : ℕ} {B : ℝ} {l : V → Cell h → ℝ}
  (g : Grouping N C Δ D k B l) {src dst : E → V} {ix : E → Cell h}
  (m : Matching (g.ends src ix) (g.ends dst ix) ix)
  (P : Gadget F) {G : Diagram F a b} {z : ℕ}
  (s : Bundles G src dst ix (P.b * z)) (hz : 0 < z) (i : g.Choice m P)
  {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G)

abbrev Face := p.BorderSpan ⊕ (g.Survivors m P i × Bool)

def visibleWidth (z : ℕ) : Face g m P i p → ℕ := Sum.elim p.borderWidth (fun _ => z)

def whereAt : Face g m P i p → Site V h
  | .inl q => g.assign m P s i q.val.1
  | .inr (e, t) => cond t (g.ends' m P i e).2 (g.ends' m P i e).1

def faceBits : (Σ q, Fin (visibleWidth g m P i p z q)) ≃ (g.contract m P s hz i).End :=
  let swap : (g.Survivors m P i × Bool) × Fin z ≃ (g.Survivors m P i × Fin z) × Bool :=
    ⟨fun q => ((q.1.1, q.2), q.1.2), fun q => ((q.1.1, q.2), q.1.2), fun _ => rfl, fun _ => rfl⟩
  let cut := ((Equiv.sigmaEquivProd _ _).trans swap).trans
    ((g.remaining m P s hz i).prodCongr (Equiv.refl Bool))
  ((Equiv.sumSigmaDistrib _).trans (p.exteriorBits.sumCongr cut)).trans (endIndex _)

theorem face_location (q : Σ j, Fin (visibleWidth g m P i p z j)) :
    (g.contract m P s hz i).station (faceBits g m P s hz i p q) = whereAt g m P s i p q.1 := by
  rcases q with ⟨q|⟨e, t⟩, j⟩
  · let b : p.BorderBit := ⟨q, j⟩
    have he (b : slots a ⊕ slots _) :
        (g.contract m P s hz i).station (boundaryEnd _ b) = g.assign m P s i (portEnd G b) := by
      cases b <;> rfl
    exact (he (p.exteriorBits b)).trans (congrArg _ (p.border_station b))
  · have he := g.contact_contract m P s hz i (e, j)
    cases t
    · exact congrArg Prod.fst he
    · exact congrArg Prod.snd he

abbrev Visible (v : Site V h) := {q : Face g m P i p // whereAt g m P s i p q = v}

def visibleBits (v : Site V h) :
    (Σ q : Visible g m P s i p v, Fin (visibleWidth g m P i p z q.val)) ≃
      (g.contract m P s hz i).Port v := by
  let D := g.contract m P s hz i
  let e := faceBits g m P s hz i p
  let f (j : Σ q : Visible g m P s i p v, Fin (visibleWidth g m P i p z q.val)) :
      {q : D.End // D.station q = v} :=
    ⟨e ⟨j.1.val, j.2⟩, (face_location g m P s hz i p _).trans j.1.property⟩
  refine (Equiv.ofBijective f ⟨?_, ?_⟩).trans (D.incident v).symm
  · rintro ⟨⟨q, hq⟩, t⟩ ⟨⟨r, hr⟩, u⟩ hh
    have eq := e.injective (congrArg Subtype.val hh)
    cases eq
    rfl
  · rintro ⟨j, hj⟩
    obtain ⟨⟨q, t⟩, rfl⟩ := e.surjective j
    have hq := (face_location g m P s hz i p ⟨q, t⟩).symm.trans hj
    exact ⟨⟨⟨q, hq⟩, t⟩, rfl⟩

theorem visible_pin (v : Site V h) (j : Σ q : Visible g m P s i p v,
    Fin (visibleWidth g m P i p z q.val)) :
    named (g.contract m P s hz i) v (visibleBits g m P s hz i p v j) =
      faceBits g m P s hz i p ⟨j.1.val, j.2⟩ := by
  let D := g.contract m P s hz i
  change ((D.incident v) ((D.incident v).symm _)).val = _
  rw [Equiv.apply_symm_apply]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Subround
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

variable {T F : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u)

theorem parallel_le_tether (i : slots x ⊕ slots y) : G.parallelBits i ≤ G.tetherLoad (G.far i) := by
  let _ : DecidableEq (G.V × Cell h) := Classical.typeDecidableEq _
  apply (Nat.cast_le (α := ℝ)).mp
  rw [tetherLoad, port_load]
  change (G.parallelBits i : ℝ) ≤ push G.far (fun _ => 1) (G.far i)
  simp only [parallelBits, Fintype.card_subtype, push, sum_boole, Nat.cast_le]
  apply card_le_card
  intro j hj
  simp only [mem_filter, mem_univ, true_and] at hj ⊢
  exact hj.2

theorem incident_floor [Fintype T] (p : G.V × Cell h) (i : G.E)
    (hi : (G.pair i).1 = p ∨ (G.pair i).2 = p) : (u : ℝ) ≤ G.load p.1 p.2 := by
  have hd : 1 ≤ degree G.pair p := by
    rw [degree_sum]
    apply le_trans _ (single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ i))
    rcases hi with hi|hi <;> simp [arityCost, hi]
  have hh : (u : ℝ) ≤ (degree G.pair p : ℝ) * u :=
    le_mul_of_one_le_left (Nat.cast_nonneg _) (by exact_mod_cast hd)
  exact hh.trans ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _))

theorem station_floor [Fintype T] (contacts : ∀ i, u ≤ G.tetherLoad (G.far i))
    (v : G.diagram.V) (hv : 0 < G.diagram.arity v) :
    (u : ℝ) ≤ G.load (G.units.place v).1 (G.units.place v).2 := by
  let p := G.units.place v
  have port (i : slots x ⊕ slots y) (hi : portEnd G.diagram i = v) :
      (u : ℝ) ≤ G.load p.1 p.2 := by
    have hs : G.far i = p := congrArg G.units.place hi
    have hh := contacts i
    rw [hs] at hh
    exact (Nat.cast_le.mpr hh).trans
      ((le_add_of_nonneg_right (by positivity)).trans (G.core_le_load _ _))
  rw [← G.diagram.degree] at hv
  obtain ⟨⟨q, hq⟩⟩ := Fintype.card_pos_iff.mp hv
  rcases q with (i|e)|(i|e)
  · exact port (.inl i) hq
  · exact G.incident_floor p _ (.inl ((G.units.left e).symm.trans (congrArg G.units.place hq)))
  · exact port (.inr i) hq
  · exact G.incident_floor p _ (.inr ((G.units.right e).symm.trans (congrArg G.units.place hq)))

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
open Finset
open scoped Classical

private theorem sum_embedding {A B : Type} [Fintype A] [Fintype B]
    (e : A ↪ B) (f : B → ℝ) (hf : ∀ i, 0 ≤ f i) :
    ∑ i, f (e i) ≤ ∑ i, f i := by
  rw [← sum_map univ e]
  exact sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => hf i)

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u)
  {Δ D k : ℕ} {B : ℝ} (g : Grouping G.N G.C Δ D k B G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix)

abbrev Atom := G.diagram.V ⊕ g.Parties m

def live : G.Atom g m → Prop
  | .inl v => 0 < G.diagram.arity v
  | .inr (.inl _) => True
  | .inr (.inr p) => ∃ i : m.unpaired, (G.pair i.val).1 = p ∨ (G.pair i.val).2 = p

def receipt (col : Bool) : G.Atom g m → G.V × Cell h
  | .inl v => G.units.place v
  | .inr (.inl q) => g.rep m col q.1 q.2
  | .inr (.inr p) => p

def anchor (col : Bool) (i : G.Atom g m) :=
  let p := G.receipt g m col i
  g.route m col p.1 p.2

def roleCode (col : Bool) : Fin 6 → Fin 2 × Bool :=
  ![(0, false), (0, true), (1, false), (1, true),
    if col then (1, true) else (0, false), if col then (0, true) else (1, true)]

def via (col : Bool) (j : Fin 6) : m.items ↪ G.E where
  toFun i := m.pairEdge (i, (roleCode col j).1)
  inj' _ _ h := (Prod.mk.inj (m.pairEdge.injective h)).1

theorem role (col : Bool) (j : Fin 6) (i : m.items) :
    g.rep m col i j = cond (roleCode col j).2 (G.pair (G.via g m col j i)).2
      (G.pair (G.via g m col j i)).1 := by
  fin_cases j <;> cases col <;> rfl

def receipts (col : Bool) (z : Site G.V h) :=
  univ.filter fun i => G.live g m i ∧ G.anchor g m col i = z

theorem receipts_bound (contacts : ∀ i, u ≤ G.tetherLoad (G.far i))
    (one : Function.Injective G.units.place) (hB : 0 ≤ B) (col : Bool) (z : Site G.V h) :
    (G.receipts g m col z).card * (u : ℝ) ≤ 8 * (near G.C Δ z).card * ((2 : ℝ) ^ k * B) := by
  let f (t : G.V × Cell h) := g.route m col t.1 t.2
  let load t := if f t = z then G.load t.1 t.2 else 0
  let hit t := if f t = z then (u : ℝ) else 0
  let value (i : G.Atom g m) := if G.live g m i then hit (G.receipt g m col i) else 0
  have h₀ t : 0 ≤ load t := by unfold load; split_ifs <;> first | exact G.load_nonneg _ _ | rfl
  have h₁ t : 0 ≤ hit t := by unfold hit; split_ifs <;> positivity
  have hl t (ht : (u : ℝ) ≤ G.load t.1 t.2) : hit t ≤ load t := by
    unfold hit load; split_ifs <;> first | exact ht | rfl
  have old : ∑ v, value (.inl v) ≤ ∑ t, load t := by
    refine le_trans ?_ (sum_embedding ⟨G.units.place, one⟩ load h₀)
    apply sum_le_sum
    intro v _
    unfold value
    split_ifs with hv
    · exact hl _ (G.station_floor contacts v hv)
    · exact h₀ _
  have check : ∑ t, value (.inr (.inr t)) ≤ ∑ t, load t := by
    apply sum_le_sum
    intro t _
    unfold value
    split_ifs with ht
    · obtain ⟨e, he⟩ := ht
      exact hl _ (G.incident_floor _ _ he)
    · exact h₀ _
  let endpt (p : G.E × Bool) := cond p.2 (G.pair p.1).2 (G.pair p.1).1
  have all : ∑ i, hit (endpt i) ≤ ∑ t, load t := by
    have hb t : push endpt (fun _ => (u : ℝ)) t ≤ G.load t.1 t.2 := by
      rw [show push endpt _ t = degree G.pair t * (u : ℝ) from
        (degree_push (fun i s => endpt (i, s)) u t).symm]
      exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
    unfold hit load
    rw [← test_push endpt (fun _ => (u : ℝ)) (fun t => f t = z)]
    exact sum_le_sum fun t _ => by split_ifs <;> first | exact hb t | rfl
  have gadget (j : Fin 6) : ∑ i, value (.inr (.inl ⟨i, j⟩)) ≤ ∑ t, load t := by
    let e := G.via g m col j
    let s := (roleCode col j).2
    have he := G.role g m col j
    let q : m.items ↪ G.E × Bool := ⟨fun i => (e i, s), fun _ _ eq => e.injective (Prod.mk.inj eq).1⟩
    refine le_trans ?_ ((sum_embedding q (fun i => hit (endpt i)) (fun i => h₁ _)).trans all)
    exact sum_le_sum fun i _ => by simp only [value, live, ite_true, receipt, he]; exact le_rfl
  have hsum : (∑ i, value i) ≤ 8 * (∑ t, load t) := by
    rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sigma, sum_comm]
    have hh := sum_le_sum (s := univ) (fun j _ => gadget j)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat] at hh
    linarith only [old, check, hh]
  have eq : (G.receipts g m col z).card * (u : ℝ) = ∑ i, value i := by
    simp only [receipts, ← nsmul_eq_mul, ← sum_const, sum_filter, ite_and]
    rfl
  rw [eq, mul_assoc]
  exact hsum.trans (mul_le_mul_of_nonneg_left (g.route_load m G.cs G.sub G.edge G.load_nonneg hB col z)
    (by norm_num))

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ}

structure Navigation (G : HostNet F L h u) (d w : ℕ) where
  one : Function.Injective G.units.place
  stub : G.E → Bool → B w
  separate : ∀ i j b, Scheme.side G i b = Scheme.side G j b → G.ix i = G.ix j →
    stub i b = stub j b → i = j
  slot : G.V → G.V → B d
  nav : G.V → B d → G.V
  back : ∀ i, nav (G.dst i) (slot (G.dst i) (G.src i)) = G.src i

namespace Scheme.Posting
variable [Field F] {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u)

include hu

theorem return_target (i : G.E) :
    (r (p.host (G.dst i))).1 (p.index (G.dst i) (G.src i)) = p.host (G.src i) := by
  let t : Fin u := ⟨0, hu⟩
  have he := (p.internal (G.units.bits.symm (i, t))).1
  change S.peer r (p.toSeating.ends (endBit G i false t)).1 =
    some (p.toSeating.ends (endBit G i true t)).1 at he
  rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1] at he
  have ht := (p.proper _ _ he).1
  rw [peer, p.link] at ht
  exact congrArg (fun q : S.Span => q.1.1) (Option.some.inj ht)

theorem return_nav (i : G.E) : p.nav (G.dst i) (p.index (G.dst i) (G.src i)) = G.src i := by
  have hh : ∃ w, p.host w = (r (p.host (G.dst i))).1 (p.index (G.dst i) (G.src i)) :=
    ⟨G.src i, (p.return_target hu i).symm⟩
  rw [nav, dite_eq_left hh]
  exact p.host.injective (hh.choose_spec.trans (p.return_target hu i))

theorem stub_unique (i j : G.E) (b : Bool) (hs : side G i b = side G j b)
    (hb : G.ix i = G.ix j) (he : p.stub i b = p.stub j b) : i = j := by
  have eq : p.span i b = p.span j b := by simp only [span, spanAt, hs, hb, he]
  cases b
  · exact p.distinct hu eq
  · let t : Fin u := ⟨0, hu⟩
    have peer (i : G.E) : S.peer r (p.span i true) = some (p.span i false) := by
      have he := (p.internal (G.units.bits.symm (i, t))).1
      change S.peer r (p.toSeating.ends (endBit G i false t)).1 =
        some (p.toSeating.ends (endBit G i true t)).1 at he
      rw [(p.ordered _ _ _).1, (p.ordered _ _ _).1] at he
      exact (p.proper _ _ he).1
    exact p.distinct hu (Option.some.inj ((peer i).symm.trans ((congrArg _ eq).trans (peer j))))

def navigation (a : ℕ) (ha : a ≤ h) : Navigation (G.regroup a ha) S.d S.e where
  one v w eq := by
    have ht := (splitAddr G.V a ha).injective eq
    apply p.vertex.injective
    change G.diagram.V at v w
    rw [p.vertex_eq, p.vertex_eq, ht]
  stub := p.stub
  separate i j b hv hx he := by
    have ht : (side G i b, ancestor ha (G.ix i)) = (side G j b, ancestor ha (G.ix j)) := by
      cases b <;> exact hv
    exact p.stub_unique hu _ _ b (Prod.mk.inj ht).1
      ((splitCell a ha).injective (Prod.ext (Prod.mk.inj ht).2 hx)) he
  slot v w := p.index v.1 w.1
  nav := p.groupNav a
  back i := Prod.ext (p.return_nav hu i) rfl

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing HostNet
open scoped Classical

abbrev Role (w : ℕ) := Unit ⊕ (B w × Fin 6) ⊕ Unit
abbrev AtomKey (d w h : ℕ) := (Option (B d) × B h) × Role w

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (p : Navigation G d w)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

def reverse (v v' : G.V) : Option (B d) :=
  if v = v' then none else some (p.slot v v')

def recover (v : G.V) (i : Option (B d)) := i.elim v (p.nav v)

theorem recover_reverse (v : G.V) (b : Cell h) :
    let z := (g.route m col v b).1
    p.recover z (p.reverse z v) = v := by
  rcases g.route_cases m col v b with he | ⟨i, hi, _, hs, ht⟩
  · rw [he]
    change p.recover v (p.reverse v v) = v
    simp [reverse, recover]
  · have hh : G.src (m.mate i) = v := congrArg Prod.fst hs
    rw [ht, ← hh]
    change p.recover (G.dst (m.mate i)) (p.reverse (G.dst (m.mate i)) (G.src (m.mate i))) = _
    unfold reverse
    split_ifs with eq
    · exact eq
    · exact p.back _

def role : G.Atom g m → Role w
  | .inl _ => .inl ()
  | .inr (.inl i) => .inr (.inl (p.stub (G.via g m col i.2 i.1) (roleCode col i.2).2, i.2))
  | .inr (.inr _) => .inr (.inr ())

def atomKey (i : G.Atom g m) : AtomKey d w h :=
  let origin := G.receipt g m col i
  let toSite := G.anchor g m col i
  ((p.reverse toSite.1 origin.1, cellIndex h origin.2), p.role g m col i)

theorem atom_unique {i j : G.Atom g m} (ha : G.anchor g m col i = G.anchor g m col j)
    (hk : p.atomKey g m col i = p.atomKey g m col j) : i = j := by
  obtain ⟨hc, hr⟩ := Prod.mk.inj hk
  obtain ⟨hv, hb⟩ := Prod.mk.inj hc
  have hrec (i : G.Atom g m) : p.recover (G.anchor g m col i).1
      (p.reverse (G.anchor g m col i).1 (G.receipt g m col i).1) = (G.receipt g m col i).1 :=
    p.recover_reverse g m col _ _
  have hs : G.receipt g m col i = G.receipt g m col j := by
    refine Prod.ext ?_ ((cellIndex h).injective hb)
    rw [← hrec i, ← hrec j, hv, ha]
  rcases i with i|⟨i, a⟩|i <;> rcases j with j|⟨j, b⟩|j <;>
    simp only [role, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hr
  · exact congrArg Sum.inl (p.one hs)
  · obtain ⟨ht, rfl⟩ := hr
    have hd (t : m.items) : g.rep m col t a =
        (Scheme.side G (G.via g m col a t) (roleCode col a).2, G.ix (G.via g m col a t)) := by
      rw [G.role]
      cases (roleCode col a).2 <;> rfl
    change g.rep m col i a = g.rep m col j a at hs
    rw [hd, hd] at hs
    have he := p.separate _ _ _ (Prod.mk.inj hs).1 (Prod.mk.inj hs).2 ht
    rw [(G.via g m col a).injective he]
  · exact congrArg (fun v => Sum.inr (Sum.inr v)) hs

def atomNames (z : Site G.V h) : ↥(G.receipts g m col z) ↪ AtomKey d w h where
  toFun i := p.atomKey g m col i.val
  inj' i j he := Subtype.ext (p.atom_unique g m col
    ((Finset.mem_filter.mp i.property).2.2.trans (Finset.mem_filter.mp j.property).2.2.symm) he)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing HostNet History.Subround Spectral.Tensor

abbrev StubKey (d w h : ℕ) := (AtomKey d w h × Bool) × B w
abbrev SupplyKey (d w h b : ℕ) :=
  Bool × ((AtomKey d w h × Fin 8 × Fin (4 * b)) ⊕ (StubKey d w h × Fin b))
abbrev SpanKey (d w h b : ℕ) := StubKey d w h ⊕ SupplyKey d w h b

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (p : Navigation G d w)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

def stubAtom (e : G.E) (b : Bool) : G.Atom g m := .inr (.inr (Scheme.side G e b, G.ix e))

def stubKey (e : G.E) (b : Bool) : StubKey d w h :=
  ((p.atomKey g m col (stubAtom g m e b), b), p.stub e b)

theorem stub_unique {e f : G.E} {a b : Bool}
    (hs : G.anchor g m col (stubAtom g m e a) = G.anchor g m col (stubAtom g m f b))
    (he : p.stubKey g m col e a = p.stubKey g m col f b) : (e, a) = (f, b) := by
  obtain ⟨he, ht⟩ := Prod.mk.inj he
  obtain ⟨he, rfl⟩ := Prod.mk.inj he
  have hv := p.atom_unique g m col hs he
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj (Sum.inr.inj (Sum.inr.inj hv))
  rw [p.separate e f _ h₁ h₂ ht]

variable [Field F] (P : Gadget F) (i : g.Choice m P)

def supplyAtom (e : g.Supply m P i) (b : Bool) : G.Atom g m :=
  .inr (cond b (g.supplies m e).2 (g.supplies m e).1)

theorem supply_anchor (e : g.Supply m P i) (b : Bool) :
    G.anchor g m col (supplyAtom g m P i e b) =
      cond b (g.contact m col e).2 (g.contact m col e).1 := by
  cases b <;> rcases e with ⟨t, j, k⟩ | ⟨z, k⟩ <;> rfl

private theorem profile_bound (e : m.items) (j : Fin 8) : g.profile m i e j ≤ 4 * P.b :=
  (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
    (P.cost _ (i e).2.property).le

def supplyKey (e : g.Supply m P i) (b : Bool) : SupplyKey d w h P.b :=
  (b, match e with
    | .inl ⟨t, j, k⟩ => .inl (p.atomKey g m col (supplyAtom g m P i (.inl ⟨t, j, k⟩) b),
        j, k.castLE (profile_bound g m P i t j))
    | .inr (e, k) => .inr (p.stubKey g m col e.val b, k))

theorem supply_unique {e f : g.Supply m P i} {a b : Bool}
    (hs : G.anchor g m col (supplyAtom g m P i e a) =
      G.anchor g m col (supplyAtom g m P i f b))
    (he : p.supplyKey g m col P i e a = p.supplyKey g m col P i f b) : (e, a) = (f, b) := by
  obtain ⟨rfl, he⟩ := Prod.mk.inj he
  rcases e with ⟨r, j, k⟩ | ⟨r, k⟩ <;> rcases f with ⟨t, j', k'⟩ | ⟨t, k'⟩
  · obtain ⟨ha, hj⟩ := Prod.mk.inj (Sum.inl.inj he)
    have ht := p.atom_unique g m col hs ha
    have hrt : r = t := by
      cases a <;> exact congrArg Sigma.fst (Sum.inl.inj (Sum.inr.inj ht))
    subst t
    obtain ⟨rfl, hk⟩ := Prod.mk.inj hj
    have hkk : k = k' := Fin.ext (congrArg (fun j : Fin (4 * P.b) => j.val) hk)
    subst k'
    rfl
  · cases he
  · cases he
  · obtain ⟨ha, rfl⟩ := Prod.mk.inj (Sum.inr.inj he)
    have hh : G.anchor g m col (stubAtom g m r.val a) =
        G.anchor g m col (stubAtom g m t.val a) := by cases a <;> exact hs
    have hrt : r = t := Subtype.ext (Prod.mk.inj (p.stub_unique g m col hh ha)).1
    subst t
    rfl

def hiddenKey : Segment g m P i → SpanKey d w h P.b
  | .inl e => .inl (p.stubKey g m (g.layout m P i) e false)
  | .inr (.inl e) => .inl (p.stubKey g m (g.layout m P i) e true)
  | .inr (.inr e) => .inr (p.supplyKey g m (g.layout m P i) P i e false)

def hiddenNames (v : Site G.V h) : Hidden g m P i v ↪ SpanKey d w h P.b where
  toFun e := p.hiddenKey g m P i e.val
  inj' := by
    rintro ⟨e, he⟩ ⟨f, hf⟩ hk
    have hs := congrArg Prod.fst (he.trans hf.symm)
    apply Subtype.ext
    change e = f
    let col := g.layout m P i
    rcases e with e|e|e <;> rcases f with f|f|f
    · rw [(Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := false) (b := false) hs
        (Sum.inl.inj hk))).1]
    · have h := (Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := false) (b := true) hs
        (Sum.inl.inj hk))).2
      cases h
    · cases hk
    · have h := (Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := true) (b := false) hs
        (Sum.inl.inj hk))).2
      cases h
    · rw [(Prod.mk.inj (p.stub_unique g m col (e := e) (f := f) (a := true) (b := true) hs
        (Sum.inl.inj hk))).1]
    · cases hk
    · cases hk
    · cases hk
    · have hr : G.anchor g m col (supplyAtom g m P i e false) =
          G.anchor g m col (supplyAtom g m P i f false) := by
        rw [supply_anchor, supply_anchor]
        exact hs
      rw [(Prod.mk.inj (p.supply_unique g m col P i hr (Sum.inr.inj hk))).1]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing HostNet History.Subround
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d : ℕ}
    (P : Gadget F) (G : HostNet F L h (P.b * z))
    {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
    (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
    {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram)
    (v : Site G.V h)

namespace Navigation

variable (q : Navigation G d S.e)

def faceKey : Face g m P i p → SpanKey d S.e h P.b
  | .inl e => .inl ((q.atomKey g m (g.layout m P i) (.inl e.val.1), false), e.val.2)
  | .inr (e, t) => .inr (q.supplyKey g m (g.layout m P i) P i e.val t)

def visibleNames : Visible g m P G.units i p v ↪ SpanKey d S.e h P.b where
  toFun e := faceKey P G g m i p q e.val
  inj' := by
    rintro ⟨e, he⟩ ⟨f, hf⟩ hkey
    apply Subtype.ext
    change e = f
    let col := g.layout m P i
    rcases e with e|⟨e, a⟩ <;> rcases f with f|⟨f, b⟩
    · obtain ⟨hk, hl⟩ := Prod.mk.inj (Sum.inl.inj hkey)
      have ha : G.anchor g m col (.inl e.val.1) = G.anchor g m col (.inl f.val.1) := he.trans hf.symm
      have h := q.atom_unique g m col ha (Prod.mk.inj hk).1
      exact congrArg Sum.inl (Subtype.ext (Prod.ext (Sum.inl.inj h) hl))
    · cases hkey
    · cases hkey
    · have ha : G.anchor g m col (supplyAtom g m P i e.val a) =
          G.anchor g m col (supplyAtom g m P i f.val b) := by
        rw [supply_anchor, supply_anchor]
        exact he.trans hf.symm
      obtain ⟨hh, rfl⟩ := Prod.mk.inj (q.supply_unique g m col P i ha (Sum.inr.inj hkey))
      rw [Subtype.ext hh]

end Navigation

namespace History.Subround

theorem visible_bound (hz : 0 < z) (hB : 0 ≤ B') (hw : ∀ q, z ≤ p.borderWidth q) :
    Fintype.card (Visible g m P G.units i p v) * (z : ℝ) ≤ 9 * (near G.C Δ v).card * ((2 : ℝ) ^ k * B') := by
  let A := Visible g m P G.units i p v
  let C := g.contract m P G.units hz i
  have hlen (q : A) : z ≤ visibleWidth g m P i p z q.val := by
    rcases q with ⟨q|q, _⟩
    · exact hw q
    · exact le_rfl
  have he : Fintype.card A * z ≤ C.arity v := by
    have eq := Fintype.card_congr (visibleBits g m P G.units hz i p v)
    simp only [Fintype.card_sigma, Fintype.card_fin, Diagram.Port, Fintype.card_sum, card_slots] at eq
    have := Finset.sum_le_sum (s := Finset.univ) (fun q _ => hlen q)
    rw [Finset.sum_const, Finset.card_univ, Nat.nsmul_eq_mul] at this
    exact this.trans_eq eq
  have hi (t : G.V × Cell h) : (P.b * z : ℕ) * (degree G.pair t : ℝ) ≤ G.load t.1 t.2 := by
    rw [mul_comm]
    exact (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans (G.core_le_load _ _)
  have ho (t : G.V × Cell h) : (exterior G.diagram G.units.place t : ℝ) ≤ G.load t.1 t.2 :=
    (le_add_of_nonneg_right (by positivity)).trans (G.core_le_load _ _)
  refine le_trans ?_ (g.load_contract m P G.units hz G.cs G.sub G.edge G.load_nonneg hB hi ho i v)
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr he

end History.Subround
end OAI.LinearAlgebra.MatrixExponent.Assembly
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing HostNet History.Subround Spectral.Tensor
open scoped Classical

namespace Emission

abbrev Stamp (d h : ℕ) := Option (B d) × B h
abbrev Tip (d w h : ℕ) := Stamp d h × B w

variable {d w h b : ℕ}

def station (x : Stamp d h) : AtomKey d w h := (x, .inl ())
def checker (x : Stamp d h) : AtomKey d w h := (x, .inr (.inr ()))

def party (col : Bool) (tips : Fin 2 → Bool → Tip d w h) (j : Fin 6) : AtomKey d w h :=
  let c := roleCode col j
  let x := tips c.1 c.2
  (x.1, .inr (.inl (x.2, j)))

def stub (x : Tip d w h) (side : Bool) : StubKey d w h := ((checker x.1, side), x.2)

def exterior (x : Stamp d h) (j : B w) : SpanKey d w h b := .inl ((station x, false), j)

def demand (x : Tip d w h) (side : Bool) : SpanKey d w h b := .inl (stub x side)

def supply (col : Bool) (tips : Fin 2 → Bool → Tip d w h) (kind : Match.Kind b) (side : Bool) :
    SupplyKey d w h b :=
  (side, match kind with
    | .inl (j, k) => .inl (party col tips (cond side (sixPair j).2 (sixPair j).1), j, k)
    | .inr k => .inr (stub (tips 1 side) side, k))

def pointer (col : Bool) (tips : Fin 2 → Bool → Tip d w h)
    (kind : Match.Kind b) (loop side : Bool) : Bool × SpanKey d w h b :=
  (loop, .inr (supply col tips kind (if loop then false else side)))

def check (tips : Bool → Tip d w h) (loop side : Bool) :
    Option (Fin b) → Bool × SpanKey d w h b
  | none => (true, demand (tips side) side)
  | some k => pointer false (fun _ => tips) (.inr k) loop side

end Emission

variable {T F : Type} [Fintype T] {x y : Wire} {L : Fringe x y T} {h u d w : ℕ}
  {G : HostNet F L h u} (q : Navigation G d w)
  {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
  (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (col : Bool)

def stamp (v : G.V × Cell h) : Emission.Stamp d h :=
  (q.reverse (g.route m col v.1 v.2).1 v.1, cellIndex h v.2)

def tip (e : G.E) (side : Bool) : Emission.Tip d w h :=
  (q.stamp g m col (Scheme.side G e side, G.ix e), q.stub e side)

def tips (t : m.items) (j : Fin 2) := q.tip g m col (m.pairEdge (t, j))

theorem atom_station (v : G.diagram.V) :
    q.atomKey g m col (.inl v) = Emission.station (q.stamp g m col (G.units.place v)) := rfl

theorem atom_checker (v : G.V × Cell h) :
    q.atomKey g m col (.inr (.inr v)) = Emission.checker (q.stamp g m col v) := rfl

theorem atom_party (t : m.items) (j : Fin 6) :
    q.atomKey g m col (.inr (.inl ⟨t, j⟩)) = Emission.party col (q.tips g m col t) j := by
  have he : g.rep m col t j = (Scheme.side G (G.via g m col j t) (roleCode col j).2,
      G.ix (G.via g m col j t)) := by rw [G.role]; cases (roleCode col j).2 <;> rfl
  change (q.stamp g m col (g.rep m col t j), _) = _
  rw [he]
  rfl

theorem stub_eq (e : G.E) (s : Bool) :
    q.stubKey g m col e s = Emission.stub (q.tip g m col e s) s := rfl

variable [Field F] (P : Gadget F) (i : g.Choice m P)

def eventTips : g.Supply m P i → Fin 2 → Bool → Emission.Tip d w h
  | .inl ⟨t, _, _⟩ => q.tips g m col t
  | .inr (e, _) => fun _ => q.tip g m col e.val

def eventKind : g.Supply m P i → Match.Kind P.b
  | .inl ⟨t, j, k⟩ => .inl (j, k.castLE (by
      exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans
        (P.cost _ (i t).2.property).le))
  | .inr (_, j) => .inr j

theorem supply_eq (e : g.Supply m P i) (s : Bool) :
    q.supplyKey g m col P i e s =
      Emission.supply col (q.eventTips g m col P i e) (eventKind g m P i e) s := by
  rcases e with ⟨t, j, a⟩ | ⟨t, a⟩
  · cases s <;> simp only [supplyKey, supplyAtom, Grouping.supplies, eventKind, eventTips,
      Emission.supply, Bool.cond_false, Bool.cond_true, atom_party]
  · rfl

theorem hidden_old (e : G.E) (s : Bool) :
    q.hiddenKey g m P i (cond s (.inr (.inl e)) (.inl e)) =
      Emission.demand (q.tip g m (g.layout m P i) e s) s := by cases s <;> rfl

theorem hidden_new (e : g.Supply m P i) (s : Bool) :
    let c := g.layout m P i
    (true, q.hiddenKey g m P i (.inr (.inr e))) =
      Emission.pointer c (q.eventTips g m c P i e) (eventKind g m P i e) true s := by
  simp only [hiddenKey, Emission.pointer, ite_true, supply_eq]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation

namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
open Coloring Packing History.Subround
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h z d : ℕ}
    (P : Gadget F) (G : HostNet F L h (P.b * z))
    {Δ D k : ℕ} {B' : ℝ} (g : Grouping G.N G.C Δ D k B' G.load)
    (m : Matching (g.ends G.src G.ix) (g.ends G.dst G.ix) G.ix) (i : g.Choice m P)
    {S : Scheme F} {r : S.format.obj} (p : S.Presentation r G.diagram)
    (q : Navigation G d S.e)

theorem visible_old (e : p.BorderSpan) :
    q.faceKey P G g m i p (.inl e) =
      Emission.exterior (q.stamp g m (g.layout m P i) (G.units.place e.val.1)) e.val.2 := rfl

theorem visible_new (e : g.Survivors m P i) (s : Bool) :
    let c := g.layout m P i
    (false, q.faceKey P G g m i p (.inr (e, s))) =
      Emission.pointer c (q.eventTips g m c P i e.val) (eventKind g m P i e.val) false s := by
  simp only [faceKey, Emission.pointer, Bool.false_eq_true, ite_false, supply_eq]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Navigation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
open Coloring Packing
open scoped Classical

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)

theorem record_stub (c : Color (h - a)) (e : ((G.regroup a ha)).E) :
    (((p.records a ha g c (((G.regroup a ha)).src e)).2.1 (cellIndex _ (((G.regroup a ha)).ix e))).2 (((p.navigation hu a ha)).stub e false)).2 =
      (((p.navigation hu a ha)).slot (((G.regroup a ha)).src e) (((G.regroup a ha)).dst e), ((p.navigation hu a ha)).stub e true) := by
  change G.E at e
  change (p.localStub (G.src e) ((splitCell a ha).symm
    (ancestor ha (G.ix e), (cellIndex _).symm (cellIndex _ (suffix a (G.ix e)))))
    (p.stub e false)).2 = _
  rw [Equiv.symm_apply_apply, show (ancestor ha _, suffix a _) = splitCell a ha (G.ix e) from rfl,
    Equiv.symm_apply_apply]
  exact p.local_slot e

def receiving (v : G.V × Cell a) (b : B (h - a)) (s : B S.e) :=
  (S.decode ((r (p.host v.1)).2 (p.block ((splitCell a ha).symm
    (v.2, (cellIndex _).symm b))))).peer 0 s

omit [Fintype T] in
theorem receiving_eq (e : ((G.regroup a ha)).E) :
    p.receiving a ha (((G.regroup a ha)).dst e) (cellIndex _ (((G.regroup a ha)).ix e)) (((p.navigation hu a ha)).stub e true) =
      some (((p.navigation hu a ha)).slot (((G.regroup a ha)).dst e) (((G.regroup a ha)).src e), 0, ((p.navigation hu a ha)).stub e false) := by
  change G.E at e
  unfold receiving
  rw [Equiv.symm_apply_apply]
  change (S.decode ((r (p.host (G.dst e))).2
    (p.block ((splitCell a ha).symm (splitCell a ha (G.ix e)))))).peer 0 (p.stub e true) = _
  rw [Equiv.symm_apply_apply]
  exact p.link e true

omit [Fintype T] in
theorem reverse_eq (e : ((G.regroup a ha)).E) :
    ((p.navigation hu a ha)).reverse (((G.regroup a ha)).dst e) (((G.regroup a ha)).src e) =
      if ((G.regroup a ha)).dst e = ((G.regroup a ha)).src e then none else
        (p.receiving a ha (((G.regroup a ha)).dst e) (cellIndex _ (((G.regroup a ha)).ix e)) (((p.navigation hu a ha)).stub e true)).map Prod.fst := by
  rw [receiving_eq]
  rfl

variable (m : Matchings a ha g) (ctl : p.Controls hu a ha g m)

def mateAddress {d n e l : ℕ} (x : (Match.Input d n e e l).obj) (b : B n) : B n × B e :=
  let ctrl := (Match.rows x).control
  let i := Match.rowIndex n e (ctrl.2 (Match.sampleRow ctrl.1 b))
  (i.1, ((x.2.1 i.1).2 i.2).2.2)

include ctl in
theorem mateAddress_eq (col : Bool) (v : ((G.regroup a ha)).V) (b : Cell (h - a))
    (hm : (g.route m col v b).1 ≠ v) :
    ∃ e : ((G.regroup a ha)).E, ((G.regroup a ha)).src e = v ∧ ((G.regroup a ha)).dst e = (g.route m col v b).1 ∧
      mateAddress ((p.records a ha g m.color) v) (cellIndex _ b) = (cellIndex _ (((G.regroup a ha)).ix e), ((p.navigation hu a ha)).stub e true) := by
  cases col
  · exact (hm rfl).elim
  let chart := p.chart hu a ha g m ctl
  let row := Match.rows ((p.records a ha g m.color) v)
  let i := Match.sampleRow row.control.1 (cellIndex _ b)
  have hs : row.control.1 i = true := by
    have hh := (chart.stubs.motion_spec _ _ chart.records chart.controls
      (g.loc v b) b (chart.labels v b)).1
    change row.control.1 i = _ at hh
    rw [hh]
    cases he : m.plan (g.loc v b) b with
    | none =>
      exfalso
      apply hm
      change ((m.plan (g.loc v b) b).getD (g.loc v b)).1 = v
      rw [he]
      rfl
    | some _ => rfl
  obtain ⟨j, hj⟩ := (chart.marks (v, i)).mp hs
  have hjv : ((G.regroup a ha)).src j.val = v := congrArg Prod.fst hj
  have hji : chart.stubs.pos j.val = i := congrArg Prod.snd hj
  have hjb : ((G.regroup a ha)).ix j.val = b := by
    apply (cellIndex _).injective
    have hb := Match.sampleRow_block row.control.1 (cellIndex _ b)
    change (Match.rowIndex _ _ i).1 = _ at hb
    rw [← hji, Match.Stubs.pos, Equiv.apply_symm_apply] at hb
    exact hb
  let e := m.mate j
  have he : ((G.regroup a ha)).src e = v := (congrArg Sigma.fst (m.spec j).2.1).trans hjv
  have hd : ((G.regroup a ha)).dst e = (g.route m true v b).1 := by
    rw [← hjv, ← hjb, g.route_thin m true j]
    rfl
  refine ⟨e, he, hd, ?_⟩
  have hp := chart.controls.mate j
  change chart.stubs.pos e = (Match.rows ((p.records a ha g m.color) (((G.regroup a ha)).src j.val))).control.2 (chart.stubs.pos j.val) at hp
  rw [hjv, hji] at hp
  unfold mateAddress
  dsimp only
  rw [← hp, Match.Stubs.pos, Equiv.apply_symm_apply, ← he]
  have hr := congrArg Prod.snd (p.record_stub hu a ha g m.color e)
  exact Prod.ext rfl hr

include ctl in
theorem reverse_move (col : Bool) (v : ((G.regroup a ha)).V) (b : Cell (h - a)) :
    let t := (g.route m col v b).1
    let addr := mateAddress ((p.records a ha g m.color) v) (cellIndex _ b)
    ((p.navigation hu a ha)).reverse t v = if t = v then none else (p.receiving a ha t addr.1 addr.2).map Prod.fst := by
  dsimp only
  by_cases hm : (g.route m col v b).1 = v
  · rw [ite_eq_left hm]
    exact ite_eq_left hm
  obtain ⟨e, hs, hd, he⟩ := p.mateAddress_eq hu a ha g m ctl col v b hm
  rw [he, ← hd, ← hs]
  exact p.reverse_eq hu a ha e

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Posting
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring Packing
open scoped Classical

namespace Navigation.Emission

variable {V : Type} {d h w ℓ : ℕ}
    (nav : V → B d → V) (data : V → (Match.Input d h w w ℓ).obj)
    (recv : V → B h → B w → Option (B d)) (col : Bool)

def stampAt (v : V) (t : B h) : Stamp d h :=
  let dst := (Match.follow nav v (Match.action col (data v) t)).1
  let addr := Scheme.Posting.mateAddress (data v) t
  (if dst = v then none else recv dst addr.1 addr.2, t)

def tipAt (v : V) (i : B (h + w)) (side : Bool) : Tip d w h :=
  let (b, j) := Match.rowIndex h w i
  let dst := (((data v).2.1 b).2 j).2
  let host := cond side (nav v dst.1) v
  (stampAt nav data recv col host b, cond side dst.2 j)

def partyTips (v : V) (i : B (h + w)) (j : Fin 2) :=
  tipAt nav data recv col v (if j = 0 then (Match.rows (data v)).control.2 i else i)

def supplyTips {b : ℕ} (e : Match.Candidate V (h + w) b) : Fin 2 → Bool → Tip d w h :=
  match e.2 with
  | .inl _ => partyTips nav data recv col e.1.1 e.1.2
  | .inr _ => fun _ => tipAt nav data recv col e.1.1 e.1.2

end Navigation.Emission

namespace Scheme.Posting
open Navigation.Emission

variable {F T : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {u h : ℕ}
  {S : Scheme F} {r : S.format.obj} {G : HostNet F L h u}
  (p : S.Posting r G) (hu : 0 < u) (a : ℕ) (ha : a ≤ h) {Δ D k : ℕ} {B' : ℝ}
  (g : Grouping (inGroup a G.N) (inGroup a G.C) Δ D k B' (G.regroup a ha).load)
  (m : Matchings a ha g) (ctl : p.Controls hu a ha g m) (col : Bool)

def recv (v : ((G.regroup a ha)).V) (t : B (h - a)) (i : B S.e) : Option (B S.d) :=
  (p.receiving a ha v t i).map Prod.fst

include ctl in
theorem stamp_eq (v : ((G.regroup a ha)).V) (t : Cell (h - a)) :
    ((p.navigation hu a ha)).stamp g m col (v, t) =
      stampAt (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) col v (cellIndex _ t) := by
  have he := congrArg Prod.fst (((p.chart hu a ha g m ctl)).moved col v t)
  change (Match.follow _ v (Match.action col ((p.records a ha g m.color) v) (cellIndex _ t))).1 = (g.route m col v t).1 at he
  let addr := mateAddress ((p.records a ha g m.color) v) (cellIndex _ t)
  let f (w : ((G.regroup a ha)).V) := if w = v then none else p.recv a ha w addr.1 addr.2
  have hr : ((p.navigation hu a ha)).reverse (g.route m col v t).1 v = f (g.route m col v t).1 :=
    p.reverse_move hu a ha g m ctl col v t
  exact Prod.ext (hr.trans (congrArg f he.symm)) rfl

theorem tip_eq (e : ((G.regroup a ha)).E) (b : Bool) :
    ((p.navigation hu a ha)).tip g m col e b =
      tipAt (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) col (((G.regroup a ha)).src e) (((p.chart hu a ha g m ctl)).stubs.pos e) b := by
  have hpos : Match.rowIndex _ _ (((p.chart hu a ha g m ctl)).stubs.pos e) =
      (cellIndex _ (((G.regroup a ha)).ix e), ((p.navigation hu a ha)).stub e false) := Equiv.apply_symm_apply _ _
  have hdst : p.groupNav a (((G.regroup a ha)).src e) (((p.navigation hu a ha)).slot (((G.regroup a ha)).src e) (((G.regroup a ha)).dst e)) = ((G.regroup a ha)).dst e :=
    ((p.chart hu a ha g m ctl)).contacts e
  unfold tipAt
  rw [hpos]
  simp only [p.record_stub hu a ha g m.color e, hdst]
  cases b <;> simp only [Navigation.tip, Scheme.side, Bool.cond_false, Bool.cond_true,
    p.stamp_eq hu a ha g m ctl] <;> rfl

theorem tips_eq (t : m.items) :
    ((p.navigation hu a ha)).tips g m col t =
      partyTips (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) col (((G.regroup a ha)).src t.val) (((p.chart hu a ha g m ctl)).stubs.pos t.val) := by
  have hp : (Match.rows ((p.records a ha g m.color) (((G.regroup a ha)).src t.val))).control.2 (((p.chart hu a ha g m ctl)).stubs.pos t.val) =
      ((p.chart hu a ha g m ctl)).stubs.pos (m.mate t) := (((p.chart hu a ha g m ctl)).controls.mate t).symm
  have hs : ((G.regroup a ha)).src (m.mate t) = ((G.regroup a ha)).src t.val := congrArg Sigma.fst (m.spec t).2.1
  funext j b
  fin_cases j
  · change ((p.navigation hu a ha)).tip g m col (m.mate t) b = tipAt _ _ _ _ _ _ _
    rw [p.tip_eq hu a ha g m ctl, hs, ← hp]
    rfl
  · exact p.tip_eq hu a ha g m ctl col t.val b

variable (P : Gadget F) (i : g.Choice m P)

theorem eventTips_eq (e : g.Supply m P i) :
    ((p.navigation hu a ha)).eventTips g m col P i e =
      supplyTips (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) col (((p.chart hu a ha g m ctl)).event P i e) := by
  rcases e with ⟨t, j, s⟩ | ⟨t, s⟩
  · exact p.tips_eq hu a ha g m ctl col t
  · funext j b
    exact p.tip_eq hu a ha g m ctl col t.val b

theorem eventKind_eq (e : g.Supply m P i) :
    Navigation.eventKind (G := (G.regroup a ha)) g m P i e = (((p.chart hu a ha g m ctl)).event P i e).2 := by
  rcases e with ⟨t, j, s⟩ | ⟨t, s⟩ <;> rfl

theorem old_offset (e : ((G.regroup a ha)).E) (s : Bool) (t : Fin u) :
    let name := tipAt (p.groupNav a) (p.records a ha g m.color) (p.recv a ha) col (((G.regroup a ha)).src e) (((p.chart hu a ha g m ctl)).stubs.pos e) s
    let j := p.toSeating.ends (endBit G e s t)
    j.1.2 = name.2 ∧ j.2.val = t.val := by
  dsimp only
  rw [← p.tip_eq hu a ha g m ctl]
  obtain ⟨he, ht⟩ := p.ordered e s t
  exact ⟨congrArg Prod.snd he, ht⟩

theorem event_anchor (e : g.Supply m P i) (s : Bool) :
    let j := ((p.chart hu a ha g m ctl)).event P i e
    let path := Match.paths (p.groupNav a) (p.records a ha g m.color) col j
    ((p.chart hu a ha g m ctl)).site (((G.regroup a ha)).anchor g m col (Navigation.supplyAtom (G := (G.regroup a ha)) g m P i e s)) =
      Match.readPath (p.groupNav a) j.1.1 (cond s path.2 path.1) := by
  have he := ((p.chart hu a ha g m ctl)).read_event P i col e
  dsimp only
  rw [Navigation.supply_anchor (G := (G.regroup a ha)) g m col P i e s]
  cases s
  · exact (congrArg Prod.fst he).symm
  · exact (congrArg Prod.snd he).symm

end Scheme.Posting
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring Match Navigation.Emission
open scoped Classical

variable {V W X : Type} {d h e ℓ : ℕ}

def visit (nav : V → B d → V) (root : V) (path : List (B d)) :=
  path.foldr (fun i v => nav v i) root

structure Env (V X : Type) (d h e ℓ : ℕ) where
  nav : V → B d → V
  data : V → (Input d h e e ℓ).obj
  recv : V → B h → B e → Option (B d)
  extra : V → X
  root : V

namespace Env
variable (α : Env V X d h e ℓ)
def node := visit α.nav α.root
abbrev stamp := stampAt α.nav α.data α.recv
abbrev tip := tipAt α.nav α.data α.recv
abbrev tips := partyTips α.nav α.data α.recv
abbrev supplies {b : ℕ} := supplyTips (b := b) α.nav α.data α.recv
end Env

variable (α : Env V X d h e ℓ) (β : Env W X d h e ℓ)

def Related (n : ℕ) (v : V) (w : W) : Prop :=
  ∃ path, path.length ≤ n ∧ α.node path = v ∧ β.node path = w

structure Agree (n : ℕ) : Prop where
  same : ∀ p q, p.length ≤ n → q.length ≤ n →
    (α.node p = α.node q ↔ β.node p = β.node q)
  data : ∀ p, p.length ≤ n → α.data (α.node p) = β.data (β.node p)
  recv : ∀ p, p.length ≤ n → α.recv (α.node p) = β.recv (β.node p)
  extra : ∀ p, p.length ≤ n → α.extra (α.node p) = β.extra (β.node p)

variable {α β} {v v' : V} {w w' : W} {n k : ℕ}

theorem Agree.symm (a : Agree α β n) : Agree β α n :=
  ⟨fun p q h h' => (a.same p q h h').symm, fun p h => (a.data p h).symm,
    fun p h => (a.recv p h).symm, fun p h => (a.extra p h).symm⟩

theorem related_root : Related α β 0 α.root β.root := ⟨[], le_rfl, rfl, rfl⟩

variable (a : Agree α β n) (r : Related α β k v w)

theorem Related.widen (h : k ≤ n) (r : Related α β k v w) : Related α β n v w := by
  obtain ⟨p, hp, hv, hw⟩ := r
  exact ⟨p, hp.trans h, hv, hw⟩

include r in
theorem Related.next (j : B d) : Related α β (k + 1) (α.nav v j) (β.nav w j) := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  exact ⟨j::p, Nat.succ_le_succ hp, rfl, rfl⟩

include a in
theorem Agree.equal (r : Related α β n v w) (s : Related α β n v' w') :
    v = v' ↔ w = w' := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  obtain ⟨q, hq, rfl, rfl⟩ := s
  exact a.same p q hp hq

include a r

theorem Agree.records (hk : k ≤ n) :
    α.data v = β.data w ∧ α.recv v = β.recv w ∧ α.extra v = β.extra w := by
  obtain ⟨p, hp, rfl, rfl⟩ := r
  exact ⟨a.data p (hp.trans hk), a.recv p (hp.trans hk), a.extra p (hp.trans hk)⟩

omit a in
theorem Related.follow (x : (Move d ℓ).obj) :
    Related α β (k + 1) (follow α.nav v x).1 (follow β.nav w x).1 := by
  unfold Match.follow
  split_ifs
  · exact r.next _
  · exact r.widen (by omega)

omit a in
theorem Related.path (x : (Match.Path d ℓ).obj) :
    Related α β (k + 2) (readPath α.nav v x).1 (readPath β.nav w x).1 := by
  unfold readPath
  split_ifs
  · exact (r.next _).follow _
  · exact (r.follow _).widen (by omega)

theorem Agree.ends (hk : k + 1 ≤ n) (c : Bool) :
    localEnds α.nav α.data c v = localEnds β.nav β.data c w := by
  have remote : (fun i => action c (α.data (α.nav v i))) =
      (fun i => action c (β.data (β.nav w i))) := by
    funext i
    rw [(a.records (r.next i) hk).1]
  unfold localEnds
  rw [remote, (a.records r (by omega)).1]

theorem Agree.parties (hk : k + 1 ≤ n) (c : Bool) :
    localParties α.nav α.data c v = localParties β.nav β.data c w := by
  funext i
  unfold localParties
  rw [a.ends r hk c, (a.records r (by omega)).1]

theorem Agree.paths (hk : k + 1 ≤ n) (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    Match.paths α.nav α.data c ((v, i), j) = Match.paths β.nav β.data c ((w, i), j) := by
  rcases j with ⟨j, t⟩|t
  · simp only [Match.paths, a.parties r hk c]
  · exact congrFun (a.ends r hk c) i

theorem Agree.stamp (hk : k + 1 ≤ n) (c : Bool) (i : B h) :
    α.stamp c v i = β.stamp c w i := by
  have hd := (a.records r (by omega)).1
  let x := action c (β.data w) i
  have t := r.follow x
  unfold Env.stamp stampAt
  rw [hd]
  change (if (follow α.nav v x).1 = v then none else _, i) =
    (if (follow β.nav w x).1 = w then none else _, i)
  have hr := (a.records t hk).2.1
  have he := a.equal (t.widen hk) (r.widen (by omega))
  dsimp only [x] at *
  simp only [he, hr]

theorem Agree.tip (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) (s : Bool) :
    α.tip c v i s = β.tip c w i s := by
  have hd := (a.records r (by omega)).1
  unfold Env.tip tipAt
  rw [hd]
  cases s
  · exact Prod.ext (a.stamp r (by omega) c _) rfl
  · exact Prod.ext (a.stamp (r.next _) hk c _) rfl

theorem Agree.tips (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) :
    α.tips c v i = β.tips c w i := by
  funext j s
  unfold Env.tips partyTips
  rw [(a.records r (by omega)).1]
  exact a.tip r hk c _ s

theorem Agree.supplies (hk : k + 2 ≤ n) (c : Bool) (i : B (h + e)) {b : ℕ} (j : Kind b) :
    α.supplies c ((v, i), j) = β.supplies c ((w, i), j) := by
  cases j
  · exact a.tips r hk c _
  · exact funext fun _ => funext fun s => a.tip r hk c _ s

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Window
open Coloring Neighborhood

variable {m d a r : ℕ} {A : Format}

abbrev Walks (r d : ℕ) (A : Format) := Format.vec ((d + 1) * r) A

def reads (r : ℕ) (X : (Fmt.groups m d a A).obj) : (Fmt.groups m d a (Walks r d A)).obj :=
  fun i => ((X i).1, fun j k => (X (walks r (fun x => (X x).1) i k)).2 j)

private def previous (k : B ((d + 1) * (r + 1))) : B ((d + 1) * r) :=
  (path_surjective d r (path d (r + 1) k).2).choose

private def advance (d r : ℕ) (A : Format) (x : (Walks r d A).obj × (B d → (Walks r d A).obj)) :
    (Walks (r + 1) d A).obj :=
  fun k => ((path d (r + 1) k).1.elim x.1 x.2) (previous k)

private theorem continuation (X : (Fmt.groups m d a A).obj) :
    announce (A := Walks r d A) (H := Walks r d A) (O := Walks (r + 1) d A)
      id (advance d r A) (reads r X) = reads (r + 1) X := by
  funext i
  refine Prod.ext (show _ = _ from rfl) ?_
  funext j k
  have hk : path d r (previous k) = (path d (r + 1) k).2 :=
    (path_surjective d r (path d (r + 1) k).2).choose_spec
  simp only [announce, advance, id_eq, reads, walks, run]
  cases (path d (r + 1) k).1 <;> simp only [Option.elim_none, Option.elim_some, hk]

variable {F : Type} [Field F] {u v n : ℕ} {L : Set (Table F)}

private theorem advance_net :
    let Z := Walks r d A
    let W := Walks (r + 1) d A
    Circuit F (.pair Z (.vec d Z)) W (advance d r A)
      ((Format.pair Z (.vec d Z)).width + 2 * W.width) := by
  intro Z W
  let pin (q : W.pins) : (Format.pair Z (.vec d Z)).pins :=
    (path d (r + 1) q.1).1.elim (.inl (previous q.1, q.2)) (fun z => .inr (z, previous q.1, q.2))
  apply Circuit.project pin
  rintro x ⟨i, j⟩
  change A.code (advance d r A x i) j = _
  simp only [advance, pin]
  cases (path d (r + 1) i).1 <;> rfl

def readCost (m d v n : ℕ) := gatherCost m d v n + 1000 * (2 ^ m * (2 ^ d * (m + v) + v))

private theorem cost_bound (Z W : Format) (hz : 2 ^ a * Z.width ≤ v) (hw : 2 ^ a * W.width ≤ v) :
    announceCost m d a v n Z Z (4 * Z.width)
      (4 * ((Format.pair Z (.vec d Z)).width + 2 * W.width)) ≤ readCost m d v n := by
  have h₁ := Nat.mul_le_mul_left (2 ^ m) hz
  have h₂ := Nat.mul_le_mul_left (2 ^ m * 2 ^ d) hz
  have h₃ := Nat.mul_le_mul_left (2 ^ m) hw
  simp only [announceCost, readCost, Fmt.groups, Fmt.bank, Format.width_vec, Format.width_pair, Format.width_addr]
  ring_nf at h₁ h₂ h₃ ⊢
  omega

theorem reads_net {I : Type*} (hu : 3 ≤ u) (ht : Access F u L (m + d) v n)
    (X : I → (Fmt.groups m d a A).obj) (hx : ∀ i, Fmt.Reciprocal (.vec a A) (X i))
    (hr : 2 ^ a * (Walks r d A).width ≤ v) :
    Computes F u L (Fmt.groups m d a A) (Fmt.groups m d a (Walks r d A))
      X (fun i => reads r (X i)) (fun _ => 1) ((r + 1) * readCost m d v n) := by
  induction r with
  | zero =>
    let E := Fmt.groups m d a A
    let O := Fmt.groups m d a (Walks 0 d A)
    have c : Circuit F E O (reads 0) (E.width + 2 * O.width) := by
      let pin : O.pins → E.pins
        | (i, .inl j) => (i, .inl j)
        | (i, .inr (j, _, k)) => (i, .inr (j, k))
      apply Circuit.project pin
      rintro x ⟨i, j|⟨j, k, l⟩⟩ <;> rfl
    refine (Computes.of_map (Map.circuit hu c) (fun _ => rfl)).mono ?_
    simp only [E, O, Fmt.groups, Fmt.bank, Walks, Format.width_vec, Format.width_pair, Format.width_addr,
      mul_zero, pow_zero, one_mul, readCost, zero_add] at hr ⊢
    have hh := Nat.mul_le_mul_left (2 ^ m) hr
    ring_nf at hh ⊢
    omega
  | succ r ih =>
    let Z := Walks r d A
    let W := Walks (r + 1) d A
    have hz : 2 ^ a * Z.width ≤ v := le_trans (Nat.mul_le_mul_left _ (by
      unfold Z Walks
      simp only [Format.width_vec]
      gcongr; omega)) hr
    have h := computes_announce (L := L) hu ht (show (Format.vec a Z).width ≤ v by simpa using hz)
      (fun i => reads r (X i)) hx (Map.circuit hu (Circuit.id F Z))
      (Map.circuit hu (advance_net (r := r) (d := d) (A := A)))
    have hk := (ih hz).comp (h.mono (cost_bound Z W hz hr))
    rw [show (fun i => announce (fun x => x) (advance d r A) (reads r (X i))) = (fun i => reads (r + 1) (X i)) from funext (fun i => continuation (X i))] at hk
    simpa only [one_mul, Nat.succ_mul] using hk

end OAI.LinearAlgebra.MatrixExponent.Assembly.Window
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Diagram
open Finset Sphere.Layout
open scoped Classical

variable {F : Type} {x y : Wire} (G : Diagram F x y) (R : ℕ)

abbrev padSize (p : G.V × G.V) := padWidth R (G.width p.1 p.2) - G.width p.1 p.2
abbrev PadExtra := Σ p : G.V × G.V, Fin (G.padSize R p)

private abbrev wires (p : G.V × G.V) := {e // G.source e = p.1 ∧ G.target e = p.2}

private def splitPairs : G.E ≃ Σ p : G.V × G.V, G.wires p where
  toFun e := ⟨(G.source e, G.target e), e, rfl, rfl⟩
  invFun q := q.2.val
  left_inv _ := rfl
  right_inv := by rintro ⟨⟨v, w⟩, e, hv, hw⟩; cases hv; cases hw; rfl

private def ranges (p : G.V × G.V) : G.wires p ⊕ Fin (G.padSize R p) ≃ Fin (padWidth R (G.width p.1 p.2)) :=
  ((Fintype.equivFin _).sumCongr (Equiv.refl _)).trans
    (finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le (le_padWidth R _))))

variable [Field F]

def padBits : G.E ⊕ G.PadExtra R ≃ (G.pad R).E :=
  (G.splitPairs.sumCongr (Equiv.refl _)).trans
    ((Equiv.sigmaSumDistrib _ _).symm.trans (Equiv.sigmaCongrRight (G.ranges R)))

theorem padBits_old (e : G.E) : (G.padBits R (.inl e)).1 = (G.source e, G.target e) := rfl
theorem padBits_extra (i : G.PadExtra R) : (G.padBits R (.inr i)).1 = i.1 := rfl

variable (v : G.V) (t : (G.pad R).End → Bool)

def insertEnds : G.End → (G.pad R).End :=
  Sum.map (Sum.map id (fun e => G.padBits R (.inl e))) (Sum.map id (fun e => G.padBits R (.inl e)))

def legal : Prop :=
  (∀ i : G.PadExtra R, i.1.1 = v → t (.inl (.inr (G.padBits R (.inr i)))) = false) ∧
  (∀ i : G.PadExtra R, i.1.2 = v → t (.inr (.inr (G.padBits R (.inr i)))) = false)

private abbrev State := ∀ p, G.wires p → Bool

private def pack (s : G.State) (i : (G.pad R).E) :=
  if h : i.2.val < G.width i.1.1 i.1.2 then
    s i.1 ((Fintype.equivFin (G.wires i.1)).symm ⟨i.2.val, h⟩) else false

private theorem pack_old (s : G.State) (e : G.E) :
    G.pack R s (G.padBits R (.inl e)) = s (G.source e, G.target e) ⟨e, rfl, rfl⟩ := by
  let p := (G.source e, G.target e)
  let q : G.wires p := ⟨e, rfl, rfl⟩
  let i := Fintype.equivFin (G.wires p) q
  change (if h : i.val < G.width p.1 p.2 then
    s p ((Fintype.equivFin _).symm ⟨i.val, h⟩) else false) = s p q
  rw [dite_eq_left (show i.val < G.width p.1 p.2 from i.isLt)]
  exact congrArg _ ((Fintype.equivFin (G.wires p)).symm_apply_apply q)

private theorem pack_new (s : G.State) (i : G.PadExtra R) :
    G.pack R s (G.padBits R (.inr i)) = false := by
  unfold pack
  apply dite_eq_right
  exact Nat.not_lt_of_ge (Nat.le_add_right _ _)

private def valid (s : G.State) :=
  (∀ i : (G.pad R).E, i.1.1 = v → G.pack R s i = t (.inl (.inr i))) ∧
  (∀ i : (G.pad R).E, i.1.2 = v → G.pack R s i = t (.inr (.inr i)))

private theorem admissible (hn : ∀ e, G.source e ≠ G.target e) :
    (∃ s, G.valid R v t s) ↔ G.legal R v t := by
  constructor
  · rintro ⟨s, h₁, h₂⟩
    exact ⟨fun i h => (h₁ _ h).symm.trans (G.pack_new R s i),
      fun i h => (h₂ _ h).symm.trans (G.pack_new R s i)⟩
  intro h
  let s : G.State := fun p e => if p.1 = v then t (.inl (.inr (G.padBits R (.inl e.val))))
    else t (.inr (.inr (G.padBits R (.inl e.val))))
  refine ⟨s, ?_, ?_⟩
  · intro i hi
    obtain ⟨e|j, rfl⟩ := (G.padBits R).surjective i
    · rw [pack_old]
      exact ite_eq_left hi
    · exact (G.pack_new R s j).trans (h.1 j hi).symm
  · intro i hi
    obtain ⟨e|j, rfl⟩ := (G.padBits R).surjective i
    · rw [pack_old]
      exact ite_eq_right (fun h => hn e (h.trans hi.symm))
    · exact (G.pack_new R s j).trans (h.2 j hi).symm

private theorem weight_bundled (B : Bundled F x y) (v : B.V) (x y) :
    B.diagram.weight v x y = B.weight v x y :=
  weight_ofLocal _ _ _ B.local_weight _ _ _

private theorem pad_value :
    (G.pad R).weight v (t ∘ .inl) (t ∘ .inr) =
      if h : ∃ s, G.valid R v t s then
        G.vertex ((bits x).symm (t ∘ .inl ∘ .inl)) ((bits y).symm (t ∘ .inr ∘ .inl))
          (fun e => h.choose (G.source e, G.target e) ⟨e, rfl, rfl⟩) v
      else 0 := by
  unfold pad
  rw [weight_bundled]
  unfold Bundled.weight
  split
  · rename_i hs
    have h : ∃ s, G.valid R v t s := hs
    rw [dite_eq_left h]
    rfl
  · rename_i hs
    have h : ¬∃ s, G.valid R v t s := hs
    rw [dite_eq_right h]

theorem pad_weight (hn : ∀ e, G.source e ≠ G.target e) :
    (G.pad R).weight v (t ∘ .inl) (t ∘ .inr) =
      if G.legal R v t then G.weight v (t ∘ G.insertEnds R ∘ .inl) (t ∘ G.insertEnds R ∘ .inr) else 0 := by
  rw [pad_value]
  by_cases h : G.legal R v t
  · have hs := (G.admissible R v t hn).mpr h
    rw [dite_eq_left hs, ite_eq_left h]
    apply G.local_weight
    · rintro (i|e) he
      · simp only [Sum.elim_inl, Equiv.apply_symm_apply]; rfl
      · exact (G.pack_old R hs.choose e).symm.trans (hs.choose_spec.1 _ he)
    · rintro (i|e) he
      · simp only [Sum.elim_inl, Equiv.apply_symm_apply]; rfl
      · exact (G.pack_old R hs.choose e).symm.trans (hs.choose_spec.2 _ he)
  · rw [dite_eq_right ((G.admissible R v t hn).not.mpr h), ite_eq_right h]

end OAI.LinearAlgebra.MatrixExponent.Diagram
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Finset Coloring
open scoped Classical

variable {F : Type} {d k e : ℕ}

namespace Pattern
variable (A : Pattern F d k e) (j : B k) (s : B e)

def target := (A.peer j s).map fun u => (u.1, u.2.1)
def opposite := ((A.peer j s).map fun u => u.2.2).getD 0
def mark := if A.direction j s then (A.opposite j s, s) else (s, A.opposite j s)

abbrev Slice := {t : A.Pin j // A.target j t.1 = A.target j s ∧ A.direction j t.1 = A.direction j s}
def marks := univ.image (fun t : A.Slice j s => A.mark j t.val.1)

def pick (q : Finset (B e × B e)) := if h : q.Nonempty then h.choose else (0, 0)

def extra (R : ℕ) : ℕ :=
  if 0 < A.width j s ∧ (A.target j s).isSome ∧ A.mark j s = pick (A.marks j s)
  then let n := Fintype.card (A.Slice j s); Diagram.padWidth R n - n else 0

end Pattern

namespace Scheme
variable {S : Scheme F} {r : S.format.obj}
abbrev arc (S : Scheme F) (r : S.format.obj) (a : S.Span) := (S.pattern r a.1).target a.1.2.2 a.2
abbrev mark (S : Scheme F) (r : S.format.obj) (a : S.Span) := (S.pattern r a.1).mark a.1.2.2 a.2
abbrev extra (S : Scheme F) (r : S.format.obj) (R : ℕ) (a : S.Span) :=
  (S.pattern r a.1).extra a.1.2.2 a.2 R

def Resolved (S : Scheme F) (r : S.format.obj) : Prop :=
  ∀ u s t, 0 < S.width r (u, s) → 0 < S.width r (u, t) →
    (S.peer r (u, s)).map Prod.fst = (S.peer r (u, t)).map Prod.fst → S.arc r (u, s) = S.arc r (u, t)

theorem destination (a : S.Span) : (S.peer r a).map Prod.fst =
    (S.arc r a).map (fun v => ((r a.1.1).1 v.1, a.1.2.1, v.2)) := by
  unfold peer arc Pattern.target
  cases (S.pattern r a.1).peer a.1.2.2 a.2 <;> rfl

theorem mark_eq {a b : S.Span} (h : S.peer r a = some b) :
    S.mark r a = if S.direction r a then (b.2, a.2) else (a.2, b.2) := by
  have ht : (S.pattern r a.1).opposite a.1.2.2 a.2 = b.2 := by
    unfold peer at h
    unfold Pattern.opposite
    cases he : (S.pattern r a.1).peer a.1.2.2 a.2 <;> simp [he] at h ⊢
    exact congrArg Prod.snd h
  simp only [mark, Pattern.mark, ht, direction]
  congr! 2

namespace Presentation
variable [Field F] {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
    (hd : p.Directed) (hr : S.Resolved r)

theorem end_station (i : G.End) : (p.toSeating.ends i).1.1 = p.vertex (G.station i) := by
  obtain ⟨⟨v, j⟩, rfl⟩ := G.portEquiv.surjective i
  rw [G.station_port, p.toSeating.ends_at]
  rfl

def endOf (G : Diagram F x y) (z : G.E) : Bool → G.End
  | false => .inl (.inr z)
  | true => .inr (.inr z)

def node (a : G.V × G.V) (t : Bool) := cond t a.2 a.1
abbrev pair (G : Diagram F x y) (z : G.E) := (G.source z, G.target z)
def tip (z : G.E) (t : Bool) := p.toSeating.ends (endOf G z t)

theorem at_tip (z : G.E) (t : Bool) : (p.tip z t).1.1 = p.vertex (node (pair G z) t) := by
  unfold tip
  rw [p.end_station]
  cases t <;> rfl

theorem link_tip (z : G.E) (t : Bool) : S.Joins r (p.tip z t) (p.tip z (!t)) := by
  cases t
  · exact p.internal z
  · exact (p.internal z).symm p.proper

include hd in
theorem dir_tip (z : G.E) (t : Bool) : S.direction r (p.tip z t).1 = t := by
  unfold tip
  rw [hd]
  cases t <;> rfl

abbrev stamp (z : G.E) := ((p.tip z false).1.2, (p.tip z true).1.2)
abbrev PairEdges (G : Diagram F x y) (a : G.V × G.V) := {z // G.source z = a.1 ∧ G.target z = a.2}
def marks (a : G.V × G.V) := univ.image (fun z : PairEdges G a => p.stamp z.val)

include hd in
theorem stamp_tip (z : G.E) (t : Bool) : S.mark r (p.tip z t).1 = p.stamp z := by
  rw [mark_eq (p.link_tip z t).1, p.dir_tip hd]
  cases t <;> rfl

theorem linked {q : S.Pin r} (h : (S.peer r q.1).isSome) : ∃ z t, p.tip z t = q := by
  obtain ⟨(i|z)|(i|z), rfl⟩ := p.toSeating.ends.surjective q
  · simp [p.input] at h
  · exact ⟨z, false, rfl⟩
  · simp [p.output] at h
  · exact ⟨z, true, rfl⟩

include hd hr in
theorem same_pair (z : G.E) (t : Bool) (q : S.Pin r) :
    (q.1.1 = (p.tip z t).1.1 ∧ S.arc r q.1 = S.arc r (p.tip z t).1 ∧ S.direction r q.1 = t) ↔
    ∃ w, pair G w = pair G z ∧ p.tip w t = q := by
  constructor
  · rintro ⟨hv, ha, hd'⟩
    have he : (S.peer r q.1).map Prod.fst = some (p.tip z (!t)).1.1 := by
      rw [destination, ha, hv, ← destination, (p.link_tip z t).1]
      rfl
    have hq : (S.peer r q.1).isSome := by
      cases h : S.peer r q.1 <;> simp [h] at he ⊢
    obtain ⟨w, s, rfl⟩ := p.linked hq
    rw [p.dir_tip hd] at hd'
    subst s
    rw [(p.link_tip w t).1, Option.map_some, Option.some.injEq, p.at_tip, p.at_tip] at he
    rw [p.at_tip, p.at_tip] at hv
    have h₁ := p.vertex.injective hv
    have h₂ := p.vertex.injective he
    refine ⟨w, ?_, rfl⟩
    cases t
    · exact Prod.ext h₁ h₂
    · exact Prod.ext h₂ h₁
  · rintro ⟨w, hw, rfl⟩
    have he (s : Bool) : (p.tip w s).1.1 = (p.tip z s).1.1 := by rw [p.at_tip, p.at_tip, hw]
    refine ⟨he t, ?_, p.dir_tip hd w t⟩
    have hh : (S.peer r (p.tip w t).1).map Prod.fst = (S.peer r (p.tip z t).1).map Prod.fst := by
      rw [(p.link_tip w t).1, (p.link_tip z t).1, Option.map_some, Option.map_some, he]
    generalize hx : p.tip w t = i at *
    generalize hy : p.tip z t = j at *
    obtain ⟨⟨v, x⟩, l⟩ := i
    obtain ⟨⟨u, y⟩, k⟩ := j
    have hv : v = u := by simpa [hx, hy] using he t
    subst v
    exact hr _ _ _ l.pos k.pos hh

private abbrev Slice (s : S.Span) := (S.pattern r s.1).Slice s.1.2.2 s.2

omit [Field F] in
private theorem local_bit (q : S.Pin r) (v : S.Vtx) (h : q.1.1 = v) :
    ∃ i, S.port r v i = q := by
  rcases q with ⟨⟨u, s⟩, i⟩
  subst v
  exact ⟨⟨s, i⟩, rfl⟩

include hd hr in
private theorem slice (z : G.E) (t : Bool) :
    let s := (p.tip z t).1
    ∃ e : Slice (r := r) s ≃ PairEdges G (pair G z), ∀ i,
      p.tip (e i).val t = S.port r s.1 i.val := by
  intro s
  have exists' (i : Slice (r := r) s) :
      ∃ w : PairEdges G (pair G z), p.tip w.val t = S.port r s.1 i.val := by
    obtain ⟨w, hw, he⟩ := (p.same_pair hd hr z t (S.port r s.1 i.val)).mp
      ⟨rfl, i.property.1, i.property.2.trans (p.dir_tip hd z t)⟩
    exact ⟨⟨w, Prod.mk.inj hw⟩, he⟩
  choose f hf using exists'
  have inj : Function.Injective f := by
    intro i j he
    apply Subtype.ext
    have h := (hf i).symm.trans (he ▸ hf j)
    have h₁ : i.val.1 = j.val.1 := congrArg (fun t : S.Pin r => t.1.2) h
    exact Sigma.ext h₁ ((Fin.heq_ext_iff (congrArg (fun z => S.width r (s.1, z)) h₁)).mpr
      (congrArg (fun t : S.Pin r => t.2.val) h))
  have surj : Function.Surjective f := by
    intro w
    obtain ⟨h₁, h₂, h₃⟩ := (p.same_pair hd hr z t _).mpr ⟨w.val, Prod.ext w.2.1 w.2.2, rfl⟩
    obtain ⟨i, hi⟩ := local_bit (p.tip w.val t) s.1 h₁
    rw [← hi] at h₂ h₃
    let k : Slice (r := r) s := ⟨i, h₂, h₃.trans (p.dir_tip hd z t).symm⟩
    have he := p.toSeating.ends.injective ((hf k).trans hi)
    refine ⟨k, Subtype.ext ?_⟩
    cases t
    · exact Sum.inr.inj (Sum.inl.inj he)
    · exact Sum.inr.inj (Sum.inr.inj he)
  exact ⟨Equiv.ofBijective f ⟨inj, surj⟩, hf⟩

include hd hr in
theorem extra_tip (R : ℕ) (z : G.E) (t : Bool) :
    S.extra r R (p.tip z t).1 =
      if p.stamp z = Pattern.pick (p.marks (pair G z)) then G.padSize R (pair G z) else 0 := by
  let s := (p.tip z t).1
  let A := S.pattern r s.1
  let j := s.1.2.2
  obtain ⟨e, he⟩ := p.slice hd hr z t
  have hc : Fintype.card (A.Slice j s.2) = G.width (G.source z) (G.target z) :=
    Fintype.card_congr e
  have hv (i : A.Slice j s.2) : A.mark j i.val.1 = p.stamp (e i).val :=
    (congrArg (fun b : S.Pin r => S.mark r b.1) (he i).symm).trans (p.stamp_tip hd _ t)
  have hm : A.marks j s.2 = p.marks (pair G z) := by
    ext q
    simp only [Pattern.marks, marks, mem_image, mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨e i, (hv i).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨i, rfl⟩ := e.surjective w
      exact ⟨i, hv i⟩
  have ha : (A.target j s.2).isSome := by
    have he := destination (r := r) s
    rw [(p.link_tip z t).1] at he
    cases hh : A.target j s.2
    · change S.arc r s = none at hh
      simp [hh] at he
    · rfl
  have hp : 0 < A.width j s.2 := (p.tip z t).2.pos
  have hs : A.mark j s.2 = p.stamp z := p.stamp_tip hd z t
  change A.extra j s.2 R = _
  simp only [Pattern.extra, hp, ha, hs, hm, hc, true_and]

end Presentation
end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
open Coloring Finset
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {R : ℕ}

abbrev Extra (S : Scheme F) (r : S.format.obj) (R : ℕ) := Σ a : S.Span, Fin (S.extra r R a)

theorem extra_pos {a : S.Span} (h : 0 < S.extra r R a) :
    0 < S.width r a ∧ (S.peer r a).isSome := by
  unfold extra Pattern.extra at h
  split at h
  · rename_i hh
    refine ⟨hh.1, ?_⟩
    have he := congrArg Option.isSome (destination (r := r) a)
    simpa only [Option.isSome_map] using he.trans (by simpa only [Option.isSome_map] using hh.2.1)
  · exact (lt_irrefl _ h).elim

namespace Presentation
variable [Field F] {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
    (hd : p.Directed) (hr : S.Resolved r)

private theorem pick_exists (a : G.V × G.V) (ha : 0 < G.padSize R a) :
    ∃ z, pair G z = a ∧ p.stamp z = Pattern.pick (p.marks a) := by
  have h : 0 < G.width a.1 a.2 := by
    by_contra! hn
    simp [Diagram.padSize, Nat.eq_zero_of_le_zero hn] at ha
  have : Nonempty (PairEdges G a) := Fintype.card_pos_iff.mp h
  have hn : (p.marks a).Nonempty := univ_nonempty.image _
  have hp : Pattern.pick (p.marks a) ∈ p.marks a := by
    rw [Pattern.pick, dite_eq_left hn]; exact hn.choose_spec
  obtain ⟨z, _, hz⟩ := mem_image.mp hp
  exact ⟨z.val, Prod.ext z.property.1 z.property.2, hz⟩

def chosen (i : G.PadExtra R) := (p.pick_exists i.1 i.2.pos).choose

theorem chosen_spec (i : G.PadExtra R) : pair G (p.chosen i) = i.1 ∧
    p.stamp (p.chosen i) = Pattern.pick (p.marks i.1) := (p.pick_exists i.1 i.2.pos).choose_spec

abbrev dock (i : G.PadExtra R) (t : Bool) := (p.tip (p.chosen i) t).1

include hd hr in
theorem dock_size (i : G.PadExtra R) (t : Bool) : S.extra r R (p.dock i t) = G.padSize R i.1 := by
  rw [dock, p.extra_tip hd hr, (p.chosen_spec i).1, ite_eq_left (p.chosen_spec i).2]

theorem dock_at (i : G.PadExtra R) (t : Bool) : (p.dock i t).1 = p.vertex (node i.1 t) := by
  rw [dock, p.at_tip, (p.chosen_spec i).1]

def inserted (q : G.PadExtra R × Bool) : S.Extra r R :=
  ⟨p.dock q.1 q.2, q.1.2.cast (p.dock_size hd hr _ _).symm⟩

theorem inserted_inj : Function.Injective (p.inserted (R := R) hd hr) := by
  rintro ⟨i, t⟩ ⟨j, u⟩ h
  have e : p.dock i t = p.dock j u := congrArg (fun q : S.Extra r R => q.1) h
  have et : t = u := (p.dir_tip hd _ _).symm.trans ((congrArg (S.direction r) e).trans (p.dir_tip hd _ _))
  subst u
  have ho : p.dock i (!t) = p.dock j (!t) := Option.some.inj
    ((p.link_tip _ t).1.symm.trans ((congrArg (S.peer r) e).trans (p.link_tip _ t).1))
  have eq s (he : p.dock i s = p.dock j s) : node i.1 s = node j.1 s :=
    p.vertex.injective ((p.dock_at _ s).symm.trans ((congrArg Prod.fst he).trans (p.dock_at _ s)))
  have ha : i.1 = j.1 := by
    cases t
    · exact Prod.ext (eq _ e) (eq _ ho)
    · exact Prod.ext (eq _ ho) (eq _ e)
  have hb : i.2.val = j.2.val := congrArg (fun k => k.2.val) h
  exact Prod.ext (Sigma.ext ha ((Fin.heq_ext_iff (congrArg (G.padSize R) ha)).mpr hb)) rfl

theorem inserted_surj : Function.Surjective (p.inserted (R := R) hd hr) := by
  rintro ⟨a, j⟩
  obtain ⟨hw, hp⟩ := extra_pos j.pos
  obtain ⟨z, t, ht⟩ := p.linked (q := ⟨a, ⟨0, hw⟩⟩) hp
  have ha : (p.tip z t).1 = a := congrArg Sigma.fst ht
  have h := p.extra_tip hd hr R z t
  rw [ha] at h
  have hs : p.stamp z = Pattern.pick (p.marks (pair G z)) := by
    by_contra hn
    rw [ite_eq_right hn] at h
    exact Nat.ne_of_gt j.pos h
  rw [ite_eq_left hs] at h
  let i : G.PadExtra R := ⟨pair G z, j.cast h⟩
  have he : p.stamp (p.chosen i) = p.stamp z := (p.chosen_spec i).2.trans hs.symm
  have hc : p.dock i t = a := by
    refine (Prod.ext ((p.dock_at i t).trans (p.at_tip z t).symm) ?_).trans ha
    cases t
    · exact congrArg Prod.fst he
    · exact (Prod.mk.inj he).2
  refine ⟨(i, t), Sigma.ext hc ?_⟩
  exact (Fin.heq_ext_iff (congrArg (S.extra r R) hc)).mpr rfl

def adds (R : ℕ) : G.PadExtra R × Bool ≃ S.Extra r R :=
  Equiv.ofBijective (p.inserted hd hr) ⟨p.inserted_inj hd hr, p.inserted_surj hd hr⟩

include hd hr in
theorem extra_peer {a b : S.Span} (h : S.peer r a = some b) : S.extra r R a = S.extra r R b := by
  by_cases ha : 0 < S.width r a
  · obtain ⟨z, t, ht⟩ := p.linked (q := ⟨a, ⟨0, ha⟩⟩) (by simp [h])
    have he : (p.tip z t).1 = a := congrArg Sigma.fst ht
    have hb : (p.tip z (!t)).1 = b := Option.some.inj ((p.link_tip z t).1.symm.trans (he ▸ h))
    rw [← he, ← hb, p.extra_tip hd hr, p.extra_tip hd hr]
  have hb : ¬0 < S.width r b := by rwa [← (p.proper _ _ h).2.1]
  exact (Nat.eq_zero_of_not_pos (fun e => ha (extra_pos e).1)).trans
    (Nat.eq_zero_of_not_pos (fun e => hb (extra_pos e).1)).symm

end Presentation
end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly
open Coloring
open scoped Classical

variable {F : Type} {d k e : ℕ}

namespace Pattern
def tag (e : ℕ) : Bool × B e ≃ B (e + 1) := Fintype.equivOfCardEq (by simp [pow_succ'])

variable (A : Pattern F d k e) (R : ℕ)

def length (j : B k) (s : B (e + 1)) :=
  let u := (tag e).symm s
  cond u.1 (A.extra j u.2 R) (A.width j u.2)

theorem length_at (j : B k) (b : Bool) (s : B e) :
    A.length R j (tag e (b, s)) = cond b (A.extra j s R) (A.width j s) := by
  simp only [length, Equiv.symm_apply_apply]

def padded [Zero F] : Pattern F d k (e + 1) where
  width := A.length R
  direction j t := A.direction j ((tag e).symm t).2
  peer j t := (A.peer j ((tag e).symm t).2).map (fun u => (u.1, u.2.1, tag e (((tag e).symm t).1, u.2.2)))
  value j f :=
    if ∀ s (i : Fin (A.extra j s R)), f (tag e (true, s)) (i.cast (A.length_at R j true s).symm) = false
    then A.value j (fun s i => f (tag e (false, s)) (i.cast (A.length_at R j false s).symm))
    else 0

end Pattern
namespace Scheme
variable [Field F] (S : Scheme F) (r : S.format.obj) (R : ℕ)

abbrev padded : Scheme F := { S with e := S.e + 1, decode := fun i => (S.decode i).padded R }

def seatPad (b : Bool) (a : S.Span) : (S.padded R).Span := (a.1, Pattern.tag _ (b, a.2))

theorem width_pad (b : Bool) (a : S.Span) :
    (S.padded R).width r (S.seatPad R b a) = cond b (S.extra r R a) (S.width r a) :=
  (S.pattern r a.1).length_at R _ _ _

theorem direction_pad (b : Bool) (a : S.Span) :
    (S.padded R).direction r (S.seatPad R b a) = S.direction r a := by
  simp only [direction, pattern, padded, Pattern.padded, seatPad, Equiv.symm_apply_apply]

theorem peer_pad (b : Bool) (a : S.Span) :
    (S.padded R).peer r (S.seatPad R b a) = (S.peer r a).map (S.seatPad R b) := by
  simp only [peer, pattern, padded, Pattern.padded, seatPad, Equiv.symm_apply_apply, Option.map_map]
  rfl

theorem seatPad_surj (s : (S.padded R).Span) : ∃ b a, S.seatPad R b a = s := by
  obtain ⟨v, t⟩ := s
  obtain ⟨⟨b, u⟩, rfl⟩ := (Pattern.tag S.e).surjective t
  exact ⟨b, (v, u), rfl⟩

theorem seatPad_inj {b c : Bool} {a t : S.Span} (h : S.seatPad R b a = S.seatPad R c t) :
    b = c ∧ a = t := by
  obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
  obtain ⟨he, hs⟩ := Prod.mk.inj ((Pattern.tag S.e).injective h₂)
  exact ⟨he, Prod.ext h₁ hs⟩

theorem proper_pad {x y : Wire} {G : Diagram F x y} (p : S.Presentation r G)
    (hd : p.Directed) (hr : S.Resolved r) : (S.padded R).Proper r := by
  intro s t h
  obtain ⟨b, a, rfl⟩ := S.seatPad_surj R s
  rw [peer_pad] at h
  obtain ⟨u, hu, rfl⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨h₁, h₂, h₃⟩ := p.proper _ _ hu
  rw [peer_pad, h₁, Option.map_some, width_pad, width_pad, h₂, p.extra_peer hd hr hu, direction_pad, direction_pad]
  exact ⟨rfl, rfl, h₃⟩

abbrev padPin (b : Bool) := Σ a : S.Span, Fin (cond b (S.extra r R a) (S.width r a))

def liftPad (b : Bool) (i : S.padPin r R b) : (S.padded R).Pin r :=
  ⟨S.seatPad R b i.1, i.2.cast (S.width_pad r R b i.1).symm⟩

private theorem liftPad_inj (b : Bool) : Function.Injective (S.liftPad r R b) := by
  rintro ⟨a, i⟩ ⟨t, j⟩ h
  have ht : a = t := (S.seatPad_inj R (congrArg Sigma.fst h)).2
  subst t
  have he : i = j := Fin.ext (congrArg (fun t => t.2.val) h)
  rw [he]

def padPins : S.Pin r ⊕ S.Extra r R ≃ (S.padded R).Pin r :=
  Equiv.ofBijective (Sum.elim (S.liftPad r R false) (S.liftPad r R true)) (by
    constructor
    · rintro (i|i) (j|j) h
      · exact congrArg Sum.inl (S.liftPad_inj r R false h)
      · exact Bool.false_ne_true (S.seatPad_inj R (congrArg Sigma.fst h)).1 |>.elim
      · exact Bool.false_ne_true (S.seatPad_inj R (congrArg Sigma.fst h.symm)).1 |>.elim
      · exact congrArg Sum.inr (S.liftPad_inj r R true h)
    · rintro ⟨s, i⟩
      obtain ⟨b, a, rfl⟩ := S.seatPad_surj R s
      let q : S.padPin r R b := ⟨a, i.cast (S.width_pad r R b a)⟩
      cases b
      · exact ⟨.inl q, rfl⟩
      · exact ⟨.inr q, rfl⟩)

def clear (v : S.Vtx) (t : (S.padded R).Pin r → Bool) :=
  ∀ j : S.Extra r R, j.1.1 = v → t (S.liftPad r R true j) = false

theorem table_pad (v : S.Vtx) (t : (S.padded R).Pin r → Bool) :
    (S.padded R).table r v (t ∘ (S.padded R).port r v) =
      if S.clear r R v t then S.table r v (t ∘ S.liftPad r R false ∘ S.port r v) else 0 := by
  have h : S.clear r R v t ↔ ∀ s (i : Fin (S.extra r R (v, s))),
      t (S.liftPad r R true ⟨(v, s), i⟩) = false := by
    refine ⟨fun h s i => h ⟨(v, s), i⟩ rfl, ?_⟩
    rintro h ⟨⟨w, s⟩, i⟩ rfl
    exact h s i
  simp only [h]
  rfl

end Scheme
end OAI.LinearAlgebra.MatrixExponent.Assembly
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
open Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Scheme F} {r : S.format.obj} {G : Diagram F x y}
  (p : S.Presentation r G) (hd : p.Directed) (hr : S.Resolved r) (R : ℕ)

theorem weight_at (t : S.Pin r → Bool) (v : G.V) :
    S.table r (p.vertex v) (t ∘ S.port r (p.vertex v)) =
      G.weight v (t ∘ p.toSeating.ends ∘ .inl) (t ∘ p.toSeating.ends ∘ .inr) := by
  rw [p.sample]
  change Transcript.sample _ _ = Transcript.sample _ (fun j => t (p.toSeating.ends (G.portEquiv ⟨v, j⟩)))
  apply congrArg (Transcript.sample _)
  funext i
  exact congrArg t (p.toSeating.ends_at v i).symm

private def reorder (X Y E U : Type) :
    ((X ⊕ E) ⊕ (Y ⊕ E)) ⊕ (U × Bool) ≃ (X ⊕ E ⊕ U) ⊕ (Y ⊕ E ⊕ U) where
  toFun
    | .inl (.inl i) => .inl (i.map id .inl)
    | .inl (.inr i) => .inr (i.map id .inl)
    | .inr (i, false) => .inl (.inr (.inr i))
    | .inr (i, true) => .inr (.inr (.inr i))
  invFun
    | .inl (.inl i) => .inl (.inl (.inl i))
    | .inl (.inr (.inl i)) => .inl (.inl (.inr i))
    | .inl (.inr (.inr i)) => .inr (i, false)
    | .inr (.inl i) => .inl (.inr (.inl i))
    | .inr (.inr (.inl i)) => .inl (.inr (.inr i))
    | .inr (.inr (.inr i)) => .inr (i, true)
  left_inv := by rintro (((_|_)|(_|_))|⟨_, _|_⟩) <;> rfl
  right_inv := by rintro ((_|_|_)|(_|_|_)) <;> rfl

private def combine : G.End ⊕ (G.PadExtra R × Bool) ≃ (G.pad R).End :=
  (reorder _ _ _ _).trans (((Equiv.refl _).sumCongr (G.padBits R)).sumCongr
    ((Equiv.refl _).sumCongr (G.padBits R)))

def padEnds : (G.pad R).End ≃ (S.padded R).Pin r :=
  (combine R).symm.trans ((p.toSeating.ends.sumCongr (p.adds hd hr R)).trans (S.padPins r R))

theorem pad_old (i : G.End) :
    p.padEnds hd hr R (G.insertEnds R i) = S.liftPad r R false (p.toSeating.ends i) := by
  have h : G.insertEnds R i = combine R (.inl i) := by rcases i with (_|_)|(_|_) <;> rfl
  simp only [padEnds, h, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

theorem pad_extra (i : G.PadExtra R) (t : Bool) :
    p.padEnds hd hr R (endOf (G.pad R) (G.padBits R (.inr i)) t) =
      S.liftPad r R true (p.adds hd hr R (i, t)) := by
  have h : endOf (G.pad R) (G.padBits R (.inr i)) t = combine R (.inr (i, t)) := by cases t <;> rfl
  simp only [padEnds, h, Equiv.trans_apply, Equiv.symm_apply_apply]
  rfl

private theorem pad_cases (q : (G.pad R).End) :
    (∃ i, G.insertEnds R i = q) ∨ (∃ i t, endOf (G.pad R) (G.padBits R (.inr i)) t = q) := by
  obtain ⟨i|⟨i, t⟩, rfl⟩ := (combine R).surjective q
  · exact .inl ⟨i, by rcases i with (_|_)|(_|_) <;> rfl⟩
  · exact .inr ⟨i, t, by cases t <;> rfl⟩

theorem pad_station (i : (G.pad R).End) : (p.padEnds hd hr R i).1.1 = p.vertex ((G.pad R).station i) := by
  rcases pad_cases R i with ⟨q, rfl⟩|⟨q, t, rfl⟩
  · rw [pad_old]
    have he : (G.pad R).station (G.insertEnds R q) = G.station q := by
      rcases q with (_|_)|(_|_) <;> rfl
    rw [he]; exact p.end_station q
  · rw [pad_extra]
    have he : (G.pad R).station (endOf (G.pad R) (G.padBits R (.inr q)) t) = node q.1 t := by
      cases t <;> rfl
    rw [he]; exact p.dock_at q t

theorem pad_direction (i : (G.pad R).End) : (S.padded R).direction r (p.padEnds hd hr R i).1 = i.isRight := by
  rcases pad_cases R i with ⟨q, rfl⟩|⟨q, t, rfl⟩
  · rw [pad_old, liftPad, direction_pad, hd]
    cases q <;> rfl
  · rw [pad_extra, liftPad, direction_pad]
    change S.direction r (p.dock q t) = _
    rw [dock, p.dir_tip hd]
    cases t <;> rfl

private theorem clear_iff (v : G.V) (t : (S.padded R).Pin r → Bool) :
    S.clear r R (p.vertex v) t ↔ G.legal R v (t ∘ p.padEnds hd hr R) := by
  have eq (i : G.PadExtra R) (b : Bool) :
      (t ∘ p.padEnds hd hr R) (endOf (G.pad R) (G.padBits R (.inr i)) b) =
        t (S.liftPad r R true (p.adds hd hr R (i, b))) := congrArg t (p.pad_extra hd hr R i b)
  constructor
  · intro h
    have hu (i : G.PadExtra R) (b : Bool) (hi : node i.1 b = v) :=
      (eq i b).trans (h _ ((p.dock_at i b).trans (congrArg p.vertex hi)))
    exact ⟨fun i => hu i false, fun i => hu i true⟩
  · intro h j hj
    obtain ⟨⟨i, b⟩, rfl⟩ := (p.adds hd hr R).surjective j
    have he := p.vertex.injective ((p.dock_at i b).symm.trans hj)
    rw [← eq]
    cases b
    · exact h.1 i he
    · exact h.2 i he

variable (hn : ∀ i, G.source i ≠ G.target i)

def padSeat : Sphere.Print.Seating (S.padded R) r (G.pad R) where
  vertex := p.vertex
  ends := p.padEnds hd hr R
  station := p.pad_station hd hr R
  value t v := by
    rw [S.table_pad]
    change _ = (G.pad R).weight v ((t ∘ p.padEnds hd hr R) ∘ .inl) ((t ∘ p.padEnds hd hr R) ∘ .inr)
    rw [G.pad_weight R v _ hn, ← p.clear_iff hd hr R]
    split
    · have he : p.padEnds hd hr R ∘ G.insertEnds R = S.liftPad r R false ∘ p.toSeating.ends :=
        funext (p.pad_old hd hr R)
      simpa only [Function.comp_assoc, ← Function.comp_assoc (p.padEnds hd hr R), he] using
        p.weight_at (t ∘ S.liftPad r R false) v
    · rfl
  empty v hv t := by
    have hz (s : B S.e) : ¬0 < S.width r (v, s) := fun h => hv (p.cover ⟨(v, s), ⟨0, h⟩⟩)
    unfold table pattern padded Pattern.padded
    dsimp only
    split
    · exact p.vacant v hv (fun i => t ⟨Pattern.tag S.e (false, i.1), i.2.cast (S.width_pad r R false (v, i.1)).symm⟩)
    · rename_i h
      exact (h (fun s i => (hz s (extra_pos (S := S) (r := r) (R := R) (a := (v, s)) i.pos).1).elim)).elim

private theorem padded_outside (q : slots x ⊕ slots y) :
    (S.padded R).peer r (p.padEnds hd hr R (boundaryEnd (G.pad R) q)).1 = none := by
  have he : boundaryEnd (G.pad R) q = G.insertEnds R (boundaryEnd G q) := by cases q <;> rfl
  rw [he, pad_old, liftPad, peer_pad, (p.no_peer _).mpr ⟨q, rfl⟩]
  rfl

def pad : (S.padded R).Presentation r (G.pad R) where
  toSeating := (p.padSeat hd hr R hn).seat
  proper := S.proper_pad r R p hd hr
  input i := by rw [Sphere.Print.Seating.ends_eq]; exact p.padded_outside hd hr R (.inl i)
  output i := by rw [Sphere.Print.Seating.ends_eq]; exact p.padded_outside hd hr R (.inr i)
  internal i := by
    rw [Sphere.Print.Seating.ends_eq]
    obtain ⟨z|j, rfl⟩ := (G.padBits R).surjective i
    · change (S.padded R).Joins r (p.padEnds hd hr R (G.insertEnds R (.inl (.inr z))))
        (p.padEnds hd hr R (G.insertEnds R (.inr (.inr z))))
      rw [pad_old, pad_old]
      refine ⟨?_, (p.internal z).2⟩
      rw [liftPad, peer_pad, (p.internal z).1]
      rfl
    · change (S.padded R).Joins r (p.padEnds hd hr R (endOf _ (G.padBits R (.inr j)) false))
        (p.padEnds hd hr R (endOf _ (G.padBits R (.inr j)) true))
      rw [pad_extra, pad_extra]
      refine ⟨?_, rfl⟩
      change (S.padded R).peer r (S.seatPad R true (p.dock j false)) = some (S.seatPad R true (p.dock j true))
      rw [peer_pad, dock, (p.link_tip _ false).1]
      rfl

theorem pad_ends : (p.pad hd hr R hn).toSeating.ends = p.padEnds hd hr R :=
  (p.padSeat hd hr R hn).ends_eq

theorem pad_directed : (p.pad hd hr R hn).Directed := by
  intro t
  rw [p.pad_ends]
  exact p.pad_direction hd hr R t

end OAI.LinearAlgebra.MatrixExponent.Assembly.Scheme.Presentation
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
open Coloring
open scoped Classical

variable {F : Type} {m d h k e u : ℕ}

abbrev destination (d k u : ℕ) := Format.pair (.addr d) (.pair (.addr k) (.addr u))

abbrev entry (S : Scheme F) (d k u : ℕ) :=
  Format.pair (.addr k) (.pair (.addr S.ℓ) (.vec S.e (destination d k u)))

abbrev record (S : Scheme F) (d k u : ℕ) := Format.vec u (entry S d k u)

theorem width (S : Scheme F) (d k u : ℕ) :
    (record S d k u).width = 2 ^ u * (k + (S.ℓ + 2 ^ S.e * (d + (k + u)))) := by
  simp [record, entry, destination]

abbrev Index (u e : ℕ) := Bool × B u × B e

def index (u e : ℕ) : Index u e ≃ B (u + e + 1) := Fintype.equivOfCardEq (by simp [Index, pow_succ', pow_add])

variable (S : Scheme F) (w : (record S d k u).obj)

abbrev slot (i : B u) := (w i).1
abbrev label (i : B u) := S.decode (w i).2.1
abbrev exposed (i : B u) (s : B S.e) := (label S w i).peer 0 s = none

def accepts (j : B k) (b : Bool) (i : B u) (s : B S.e) : Prop :=
  slot S w i ≠ 0 ∧ ((j = 0 ∧ exposed S w i s) ∨ (j = slot S w i ∧ b = false))

def length (j : B k) (p : Index u S.e) :=
  if accepts S w j p.1 p.2.1 p.2.2 then (label S w p.2.1).width 0 p.2.2 else 0

def link (j : B k) (p : Index u S.e) : Option (B d × B k × B (u + S.e + 1)) :=
  if 0 < length S w j p then
    let i := p.2.1
    let s := p.2.2
    if j = 0 then
      if p.1 then some (0, slot S w i, index _ _ (false, i, s)) else none
    else match (label S w i).peer 0 s with
      | none => some (0, 0, index _ _ (true, i, s))
      | some t =>
        let v := (w i).2.2 s
        some (v.1, v.2.1, index _ _ (false, v.2.2, t.2.2))
  else none

def side (p : Index u S.e) :=
  let b := (label S w p.2.1).direction 0 p.2.2
  cond p.1 (!b) b

abbrev size (j : B k) (s : B (u + S.e + 1)) := length S w j ((index _ _).symm s)

def read (j : B k) (t : ∀ s, Fin (size S w j s) → Bool) (b : Bool) (i : B u) (s : B S.e) (l : ℕ) :=
  let a := index _ _ (b, i, s)
  if h : l < size S w j a then t a ⟨l, h⟩ else false

variable [Field F]

def factor (j : B k) (t : Bool → B u → B S.e → ℕ → Bool) (i : B u) : F :=
  if slot S w i = 0 then 1 else
  if j = 0 then
    if ∀ s, exposed S w i s → ∀ l : Fin ((label S w i).width 0 s), t false i s l = t true i s l
      then 1 else 0
  else if j = slot S w i then (label S w i).value 0 (fun s l => t false i s l) else 1

def pattern : Pattern F d k (u + S.e + 1) where
  width := size S w
  direction _ s := side S w ((index _ _).symm s)
  peer j s := link S w j ((index _ _).symm s)
  value j t := ∏ i, factor S w j (read S w j t) i

abbrev scheme (m d h k u : ℕ) : Scheme F where
  m := m
  d := d
  h := h
  k := k
  e := u + S.e + 1
  ℓ := (record S d k u).width
  decode i := pattern S ((record S d k u).serial.symm i)

abbrev Frame (S : Scheme F) (m d h k u : ℕ) := Fmt.rows m d h (record S d k u)

def encode (r : (Frame S m d h k u).obj) : (scheme S m d h k u).format.obj :=
  fun i => ((r i).1, fun j => (record S d k u).serial ((r i).2 j))

theorem pattern_encode (r : (Frame S m d h k u).obj) (v : (scheme S m d h k u).Vtx) :
    (scheme S m d h k u).pattern (encode S r) v = pattern S ((r v.1).2 v.2.1) := by
  simp only [Scheme.pattern, scheme, encode, Equiv.symm_apply_apply]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Parcel
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Classical Coloring

structure Packed (A T : Type) (e l s d : ℕ) where
  tag : A → B l
  width : T → B d
  ptr : A → B s → (B e ⊕ T) × B d

namespace Packed
variable {A T F : Type} {m e l s d : ℕ}
  (p : Packed A T e l s d) (g : A ↪ B m) (f : T ↪ B e)

def link (r : (B e ⊕ T) × B d) : (pointer e d).obj :=
  (r.1.isRight, Sum.elim id f r.1, r.2)

def encode : (code m e l s d).obj :=
  (Function.extend f p.width (fun _ => 0),
   Function.extend g (fun i => (true, p.tag i, link f ∘ p.ptr i))
     (fun _ => (false, 0, fun _ => (false, 0, 0))))

theorem store (i : A) :
    ((p.encode g f).2 (g i)) = (true, p.tag i, link f ∘ p.ptr i) :=
  by simp only [encode, g.injective.extend_apply]

def atoms : A ≃ Menu.Atom (p.encode g f) := Equiv.ofBijective
  (fun i => ⟨g i, by rw [store]⟩) ⟨fun _ _ h => g.injective (congrArg Subtype.val h), by
    rintro ⟨j, hj⟩
    by_cases he : j ∈ Set.range g
    · obtain ⟨i, rfl⟩ := he
      exact ⟨i, rfl⟩
    · simp only [encode] at hj
      rw [Function.extend_apply' _ _ _ he] at hj
      cases hj⟩

@[simp] theorem tag_eq (i : A) : Menu.label (p.encode g f) (p.atoms g f i) = p.tag i :=
  congrArg (fun a => a.2.1) (p.store g f i)

@[simp] theorem ref_eq (i : A) (j : B s) :
    Menu.ref (p.encode g f) (p.atoms g f i) j = link f (p.ptr i j) :=
  congrArg (fun a => a.2.2 j) (p.store g f i)

variable (M : Menu F l s d) (w : B e → ℕ)

abbrev Inner := Σ t : T, Fin (M.length (p.width t))

@[simp] theorem hidden_eq (t : T) :
    M.hidden (p.encode g f) (f t) = M.length (p.width t) :=
  by simp only [Menu.hidden, encode, f.injective.extend_apply]

def inner (h₀ : M.length 0 = 0) : p.Inner M ≃ Positions (M.hidden (p.encode g f)) :=
  Equiv.ofBijective (fun t => ⟨f t.1, (t.2.cast (p.hidden_eq g f M t.1).symm)⟩) ⟨by
    rintro ⟨i, n⟩ ⟨j, r⟩ h
    have hi : i = j := f.injective (congrArg Sigma.fst h)
    subst j
    have hr : n.val = r.val := congrArg (fun x => x.2.val) h
    rw [Fin.ext hr], by
    rintro ⟨j, r⟩
    by_cases he : j ∈ Set.range f
    · obtain ⟨i, rfl⟩ := he
      exact ⟨⟨i, r.cast (p.hidden_eq g f M i)⟩, rfl⟩
    · have ht : M.hidden (p.encode g f) j = 0 := by
        simp only [Menu.hidden, encode]
        rw [Function.extend_apply' _ _ _ he, h₀]
      exact (Fin.elim0 (r.cast ht))⟩

def cap (r : (B e ⊕ T) × B d) := Sum.elim w (M.length ∘ p.width) r.1

theorem cap_eq (r : (B e ⊕ T) × B d) :
    M.capacity w (p.encode g f) (link f r) = p.cap M w r := by
  rcases r with ⟨i|t, x⟩
  · rfl
  · exact p.hidden_eq g f M t

def Fits := ∀ i j (t : Fin (M.width (p.tag i) j)),
  M.length (p.ptr i j).2 + t.val < p.cap M w (p.ptr i j)

theorem fits_code (h : p.Fits M w) : M.Fits w (p.encode g f) := by
  intro i
  obtain ⟨t, rfl⟩ := (p.atoms g f).surjective i
  intro j
  rw [tag_eq, ref_eq, cap_eq]
  exact h t j

def resolve (r : (B e ⊕ T) × B d) (i : Fin (p.cap M w r)) : Positions w ⊕ p.Inner M :=
  match r with
  | (.inl b, _) => .inl ⟨b, i⟩
  | (.inr t, _) => .inr ⟨t, i⟩

theorem resolve_eq (h₀ : M.length 0 = 0) (r : (B e ⊕ T) × B d)
    (i : Fin (p.cap M w r)) :
    M.resolve w (p.encode g f) (link f r) (i.cast (p.cap_eq g f M w r).symm) =
      (p.resolve M w r i).map id (p.inner g f M h₀) := by
  rcases r with ⟨b|t, x⟩ <;> rfl

variable [Fintype A] [Fintype T]

def history (h : p.Fits M w) : History F (Positions w) where
  A := A
  E := p.Inner M
  I i := Positions (M.width (p.tag i))
  value i := M.value (p.tag i)
  read i t := p.resolve M w (p.ptr i t.1) ⟨_, h i t.1 t.2⟩

private theorem value_congr {a b : B l} (he : a = b)
    {x : Positions (M.width a) → Bool} {y : Positions (M.width b) → Bool}
    (h : ∀ j t, x ⟨j, t⟩ = y ⟨j, t.cast (congrArg (fun a => M.width a j) he)⟩) :
    M.value a x = M.value b y := by
  subst b
  exact congrArg _ (funext (fun ⟨j, t⟩ => h j t))

omit [Fintype A] [Fintype T] in
private theorem resolve_congr {i j : (pointer e d).obj} (he : i = j)
    {v : Fin (M.capacity w (p.encode g f) i)} {u : Fin (M.capacity w (p.encode g f) j)}
    (hv : v.val = u.val) :
    M.resolve w (p.encode g f) i v = M.resolve w (p.encode g f) j u := by
  subst j
  rw [Fin.ext hv]

private theorem eval_equiv [Field F] {X : Type} (U V : History F X)
    (a : U.A ≃ V.A) (t : U.E ≃ V.E) (x : X → Bool)
    (h : ∀ z i, U.value i (Sum.elim x z ∘ U.read i) =
      V.value (a i) (Sum.elim x (z ∘ t.symm) ∘ V.read (a i))) :
    U.eval x = V.eval x := by
  unfold eval
  apply Fintype.sum_equiv (t.arrowCongr (Equiv.refl Bool))
  intro z
  exact Fintype.prod_equiv a _ _ (h z)

theorem decode [Field F] (h₀ : M.length 0 = 0) (h : p.Fits M w) (x : Positions w → Bool) :
    M.decode w (p.encode g f) x = (p.history M w h).eval x := by
  let c := p.encode g f
  let e := p.inner g f M h₀
  let hc := p.fits_code g f M w h
  rw [Menu.decode, dite_eq_left hc]
  symm
  refine eval_equiv (p.history M w h) (M.history w c hc) (p.atoms g f) e x ?_
  intro z i
  apply value_congr M (p.tag_eq g f i).symm
  intro j t
  let r := p.ptr i j
  let q : Fin (p.cap M w r) := ⟨_, h i j t⟩
  let u := Menu.ref c (p.atoms g f i) j
  have hu : u = link f r := p.ref_eq g f i j
  let k := t.cast (congrArg (fun a => M.width a j) (p.tag_eq g f i).symm)
  let o : Fin (M.capacity w c u) := ⟨_, hc (p.atoms g f i) j k⟩
  have ho : M.resolve w c u o = (p.resolve M w r q).map id e := by
    rw [← p.resolve_eq g f M w h₀]
    apply p.resolve_congr g f M w hu
    change M.length u.2.2 + t.val = M.length r.2 + t.val
    rw [hu]; rfl
  change Sum.elim x z (p.resolve M w r q) =
    Sum.elim x (z ∘ e.symm) (M.resolve w c u o)
  rw [ho]
  cases p.resolve M w r q with
  | inl a => rfl
  | inr a => exact (congrArg z (e.symm_apply_apply a)).symm

end Packed
end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History
open Coloring Classical

structure Atom (F : Type) where
  Span : Type
  width : Span → ℕ
  weight : ((j : Span) → Fin (width j) → Bool) → F

variable {F : Type} {s l d : ℕ}

structure Entry (F : Type) (s : ℕ) where
  width : B s → ℕ
  weight : (Positions width → Bool) → F

def Atom.pack (a : Atom F) (index : a.Span ↪ B s) : Entry F s where
  width := Function.extend index a.width (fun _ => 0)
  weight x := a.weight fun j t => x ⟨index j, t.cast (index.injective.extend_apply _ _ _).symm⟩

def Entry.eval (e : Entry F s) (x : B s → ℕ → Bool) := e.weight fun j => x j.1 j.2.val

theorem Atom.eval_pack (a : Atom F) (index : a.Span ↪ B s) (x : B s → ℕ → Bool) :
    (a.pack index).eval x = a.weight (fun j t => x (index j) t.val) := rfl

variable {L : Type} [Field F] (a : L → Atom F)
    (names : L ↪ B l) (index : ∀ i, (a i).Span ↪ B s) (len : B d → ℕ)

private def entries := Function.extend names (fun i => (a i).pack (index i))
  (fun _ => (⟨fun _ => 0, fun _ => 1⟩ : Entry F s))

def menu : Menu F l s d where
  width i := (entries a names index i).width
  value i := (entries a names index i).weight
  length := len

theorem menu_width (i : L) (j : (a i).Span) :
    (menu a names index len).width (names i) (index i j) = (a i).width j := by
  simp only [menu, entries, names.injective.extend_apply, Atom.pack, (index i).injective.extend_apply]

theorem menu_empty (i : L) (j : B s) (hj : j ∉ Set.range (index i)) :
    (menu a names index len).width (names i) j = 0 := by
  simp only [menu, entries, names.injective.extend_apply, Atom.pack]
  exact Function.extend_apply' _ _ _ hj

theorem menu_value (i : L) (x : B s → ℕ → Bool) :
    (menu a names index len).value (names i) (fun j => x j.1 j.2.val) =
      (a i).weight (fun j t => x (index i j) t.val) := by
  change (entries a names index (names i)).eval x = _
  rw [entries, names.injective.extend_apply, Atom.eval_pack]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History
end
end
