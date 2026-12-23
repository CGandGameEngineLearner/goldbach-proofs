import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book085
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  (U V : Setup S h u a Δ D Y w B') {R : Rotor F Y w}
  {σ : Cell a} {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}

def Tags (σ : Cell a) (v : U.G.V) (z : V.G.V) :=
  ∀ j, U.Z.group j = σ → U.tag v j = V.tag z j

private theorem positive_arity (t : U.G.diagram.V) :
    0 < U.G.diagram.arity t ↔ ∃ j, 0 < S.width U.r (U.post.vertex t, j) := by
  have he : 0 < U.G.diagram.arity t ↔ Nonempty (S.LocalPin U.r (U.post.vertex t)) := by
    rw [← Fintype.card_pos_iff, ← Fintype.card_congr (U.post.pin t)]
    simp only [Diagram.Port, Fintype.card_sum, card_slots, Diagram.arity]
  rw [he]
  exact ⟨fun ⟨⟨j, i⟩⟩ => ⟨j, i.pos⟩, fun ⟨j, hj⟩ => ⟨⟨j, ⟨0, hj⟩⟩⟩⟩

private theorem exists_vertex (v : U.G.V) (j : Cell h) (t : B S.e) (ht : 0 < (U.pat v j).width 0 t) :
    ∃ x, 0 < U.G.diagram.arity x ∧ U.G.units.place x = (v, j) := by
  let b : S.Vtx := (U.post.host v, U.post.block j, 0)
  obtain ⟨x, hx⟩ := U.post.cover ⟨(b, t), ⟨0, ht⟩⟩
  change U.post.vertex x = b at hx
  refine ⟨x, (U.positive_arity x).mpr ⟨t, by rw [hx]; exact ht⟩, ?_⟩
  rw [U.post.vertex_eq] at hx
  exact Prod.ext (U.post.host.injective (Prod.mk.inj hx).1)
    (U.post.block.injective (Prod.mk.inj (Prod.mk.inj hx).2).1)

variable {U V} [NeZero Y] [NeZero w] {fit : U.Fits R c} {fit' : V.Fits R c}
  (p : Agree U V σ v z) (ht : U.Tags V σ v z)

include p ht in
omit [NeZero Y] [NeZero w] in
theorem Tags.symm : V.Tags U σ z v := fun j hj => (ht j ((p.group j).trans hj)).symm

theorem owner_here {s : U.G.V × Cell h} (he : (U.result R fit).owner s = U.station R fit σ v loc) :
    U.Z.group s.2 = σ ∧ s.1 = v := by
  have := (U.place R fit).eq_symm_apply.mp he
  simp only [owner_place, Prod.mk.injEq] at this
  exact ⟨this.1, this.2.1⟩

include p in
theorem Agree.owner_here {s : U.G.V × Cell h}
    (he : (U.result R fit).owner s = U.station R fit σ v loc) :
    (V.result R fit').owner (z, s.2) = V.station R fit' σ z loc := by
  obtain ⟨v', j⟩ := s
  obtain ⟨hg, hv⟩ := Setup.owner_here he
  change v' = v at hv
  subst v'
  have hdrop := congrArg (fun b => (Site.drop a ((), b)).2) (p.leaf j hg)
  change ((U.Z.leaf (v, j)).drop a).2 = ((V.Z.leaf (z, j)).drop a).2 at hdrop
  simp only [station, Equiv.eq_symm_apply, owner_place, Prod.mk.injEq, true_and] at he ⊢
  rwa [← p.group, ← hdrop, ← p.terminal j hg]

abbrev Actors (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
    (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ) :=
  Live (U.result R fit) (U.station R fit σ v loc)

def blockOf (t : U.Actors R fit σ v loc) : Cell h := (U.G.units.place t.val).2

theorem actor_label (t : U.Actors R fit σ v loc) :
    oldLabel U.post t.val = (U.tag v (blockOf t), 0) := by
  unfold oldLabel
  rw [U.post.vertex_eq, (Setup.owner_here t.2.2).2]
  rfl

private theorem block_inj : Function.Injective (blockOf (U := U) (fit := fit) (σ := σ) (v := v) (loc := loc)) := by
  intro i j he
  apply Subtype.ext
  apply U.post.vertex.injective
  rw [U.post.vertex_eq, U.post.vertex_eq, (owner_here i.2.2).2, (owner_here j.2.2).2]
  unfold blockOf at he
  rw [he]

include p ht in
private theorem Agree.actor_map (t : U.Actors R fit σ v loc) :
    ∃ t' : V.Actors R fit' σ z loc, blockOf t = blockOf t' := by
  obtain ⟨j, hj⟩ := (U.positive_arity t.val).mp t.2.1
  have htag := ht (blockOf t) (Setup.owner_here t.2.2).1
  rw [U.post.vertex_eq, (Setup.owner_here t.2.2).2] at hj
  change 0 < (S.decode (U.tag v (blockOf t))).width 0 j at hj
  rw [htag] at hj
  obtain ⟨x, hx, he⟩ := V.exists_vertex _ _ j hj
  refine ⟨⟨x, hx, by rw [he]; exact p.owner_here t.2.2⟩, (congrArg Prod.snd he).symm⟩

include p ht in
theorem Agree.actors :
    ∃ e : U.Actors R fit σ v loc ≃ V.Actors R fit' σ z loc, ∀ t, blockOf (e t) = blockOf t :=
  Dispatch.equivalent _ _ block_inj block_inj (p.actor_map ht) (p.symm.actor_map (ht.symm p))

include p ht in
theorem Agree.border_map (t : U.post.toPresentation.BorderSpan)
    (he : (U.result R fit).owner (U.G.units.place t.val.1) = U.station R fit σ v loc) :
    ∃ j : V.post.toPresentation.BorderSpan,
      (V.result R fit').owner (V.G.units.place j.val.1) = V.station R fit' σ z loc ∧
      (V.G.units.place j.val.1).2 = (U.G.units.place t.val.1).2 ∧ j.val.2 = t.val.2 ∧
      V.post.toPresentation.borderWidth j = U.post.toPresentation.borderWidth t := by
  let i := (U.G.units.place t.val.1).2
  have hl : U.pat v i = V.pat z i := congrArg S.decode (ht i (Setup.owner_here he).1)
  have hv : U.post.vertex t.val.1 = (U.post.host v, U.post.block i, 0) := by
    rw [U.post.vertex_eq, (Setup.owner_here he).2]
  have h := t.property
  rw [hv] at h
  have hm : 0 < (V.pat z i).width 0 t.val.2 := by rw [← hl]; exact h.1
  obtain ⟨x, _, hx⟩ := V.exists_vertex _ _ _ hm
  have hz : V.post.vertex x = (V.post.host z, V.post.block i, 0) := by rw [V.post.vertex_eq, hx]
  have hh : S.peer V.r (V.post.vertex x, t.val.2) = none := by
    rw [hz]
    have hs : (U.pat v i).peer 0 t.val.2 = none := by simpa [pat, tag, Scheme.peer, Scheme.pattern] using h.2
    rw [hl] at hs
    simpa [pat, tag, Scheme.peer, Scheme.pattern] using hs
  let j : V.post.toPresentation.BorderSpan := ⟨(x, t.val.2), by rw [hz]; exact hm, hh⟩
  refine ⟨j, ?_, congrArg Prod.snd hx, rfl, ?_⟩
  · change (V.result R fit').owner (V.G.units.place x) = _
    rw [hx]; exact p.owner_here he
  · change S.width V.r (V.post.vertex x, _) = S.width U.r (U.post.vertex t.val.1, _)
    rw [hz, hv]
    exact congrArg (fun p : Assembly.Pattern F S.d S.k S.e => p.width 0 t.val.2) hl.symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ)

abbrev Seen := Visible U.post (U.result R fit) (U.station R fit σ v loc)
abbrev Unseen := Hidden (U.result R fit) (U.station R fit σ v loc)

def visibleKey (t : U.Seen R fit σ v loc) := U.portKey R fit _ (.inl t)
def hiddenKey (t : U.Unseen R fit σ v loc) := U.portKey R fit _ (.inr t)

theorem visible_inj : Function.Injective (U.visibleKey R fit σ v loc) :=
  fun _ _ he => Sum.inl.inj (U.portKey_injective R fit _ he)

theorem hidden_inj : Function.Injective (U.hiddenKey R fit σ v loc) :=
  fun _ _ he => Sum.inr.inj (U.portKey_injective R fit _ he)

variable {U R fit σ v loc} {V : Setup S h u a Δ D Y w B'} {fit' : V.Fits R c}
  {z : V.G.V} {Q : Relation U V} {k n : ℕ}

theorem distinct_keys (j : U.Seen R fit σ v loc) (t : V.Unseen R fit' σ z loc) :
    U.visibleKey R fit σ v loc j ≠ V.hiddenKey R fit' σ z loc t := by
  rcases j with ⟨j | ⟨q, b⟩, hj⟩ <;> rcases t with ⟨e|e|e, he⟩ <;>
    simp [visibleKey, hiddenKey, portKey]

variable (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
  (ht : U.Tags V σ v z)

include p hk hr ht in
theorem Region.visible_map (t : U.Seen R fit σ v loc) :
    ∃ j : V.Seen R fit' σ z loc, U.visibleKey R fit σ v loc t = V.visibleKey R fit' σ z loc j ∧
      visibleWidth U.post (U.result R fit) t.val = visibleWidth V.post (V.result R fit') j.val := by
  rcases t with ⟨q | ⟨e, b⟩, he⟩
  · obtain ⟨j, hj, hb, hs, hw⟩ := (p.toSurvey.agree (by omega) hr).border_map (fit' := fit') ht q he
    refine ⟨⟨.inl j, hj⟩, ?_, hw.symm⟩
    exact congrArg₂ PortId.border hb.symm (congrArg Fin.val hs.symm)
  · obtain ⟨f, hf, r⟩ := p.raw_here (fit' := fit') hk hr (raw_at.mp he)
    let g : (V.result R fit').Survivors := ⟨f, mt (r.loop p (by omega)).mpr e.property⟩
    exact ⟨⟨.inr (g, b), raw_at.mpr hf⟩, congrArg (PortId.line true b) (r.key b), rfl⟩

include p hk hr ht in
theorem Region.visible :
    ∃ e : U.Seen R fit σ v loc ≃ V.Seen R fit' σ z loc, ∀ t,
      V.visibleKey R fit' σ z loc (e t) = U.visibleKey R fit σ v loc t ∧
      visibleWidth V.post (V.result R fit') (e t).val = visibleWidth U.post (U.result R fit) t.val := by
  have a := p.visible_map (fit := fit) (fit' := fit') (loc := loc) hk hr ht
  have b := p.symm.visible_map (fit := fit') (fit' := fit) (loc := loc) hk hr
    (ht.symm (p.toSurvey.agree (by omega) hr))
  obtain ⟨e, he⟩ := Dispatch.equivalent _ _ (U.visible_inj R fit σ v loc) (V.visible_inj R fit' σ z loc)
    (fun x => (a x).imp (fun _ h => h.1)) (fun x => (b x).imp (fun _ h => h.1))
  refine ⟨e, fun t => ⟨he t, ?_⟩⟩
  obtain ⟨q, hq, hw⟩ := b (e t)
  rw [U.visible_inj R fit σ v loc (hq.symm.trans (he t))] at hw
  exact hw

include p hk hr in
private theorem Region.hidden_map (t : U.Unseen R fit σ v loc) :
    ∃ j : V.Unseen R fit' σ z loc, U.hiddenKey R fit σ v loc t = V.hiddenKey R fit' σ z loc j := by
  rcases t with ⟨e|e|e, he⟩
  · have h : demandSite (U.result R fit) e false = U.station R fit σ v loc := congrArg Prod.fst he
    obtain ⟨f, hf, r⟩ := p.old_here (fit' := fit') hk hr (old_at.mp h)
    exact ⟨⟨.inl f, Prod.ext (old_at.mpr hf) (old_at.mpr hf)⟩, congrArg (PortId.demand false) (r.name false)⟩
  · have h : demandSite (U.result R fit) e true = U.station R fit σ v loc := congrArg Prod.fst he
    obtain ⟨f, hf, r⟩ := p.old_here (fit' := fit') hk hr (old_at.mp h)
    exact ⟨⟨.inr (.inl f), Prod.ext (old_at.mpr hf) (old_at.mpr hf)⟩,
      congrArg (PortId.demand true) (r.name true)⟩
  · have h : supplySite (U.result R fit) e false = U.station R fit σ v loc := congrArg Prod.fst he
    obtain ⟨f, hf, r⟩ := p.raw_here (fit' := fit') hk hr (raw_at.mp h)
    have hh := (r.loop p (by omega)).mp ((congrArg Prod.fst he).trans (congrArg Prod.snd he).symm)
    exact ⟨⟨.inr (.inr f), Prod.ext (raw_at.mpr hf) (hh.symm.trans (raw_at.mpr hf))⟩,
      congrArg (PortId.line false false) (r.key false)⟩

include p hk hr in
theorem Region.hidden :
    ∃ e : U.Unseen R fit σ v loc ≃ V.Unseen R fit' σ z loc, ∀ t,
      V.hiddenKey R fit' σ z loc (e t) = U.hiddenKey R fit σ v loc t :=
  Dispatch.equivalent _ _ (U.hidden_inj ..) (V.hidden_inj ..)
    (p.hidden_map hk hr) (p.symm.hidden_map hk hr)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ)

abbrev Pins := Port U.post (U.result R fit) (U.station R fit σ v loc)
abbrev Readings := Tape U.post (U.result R fit) (U.station R fit σ v loc)

def values (x : U.Readings R fit σ v loc) (j : Fin u) : U.Value R :=
  Sum.elim (fun i => inBits U.post _ _ x i.2 j i.1) (outBits U.post _ _ x j)

private theorem loop_port (e : U.Raw R) (h₁ : supplySite (U.result R fit) e false = U.station R fit σ v loc)
    (h₂ : supplySite (U.result R fit) e true = U.station R fit σ v loc) :
    supply U.post (U.result R fit) (U.station R fit σ v loc) e false h₁ = supply U.post (U.result R fit) (U.station R fit σ v loc) e true h₂ := by
  have he : ((U.result R fit).supply e).1 = ((U.result R fit).supply e).2 := h₁.trans h₂.symm
  simp only [supply, dite_eq_left he]

private theorem read_line (x : U.Readings R fit σ v loc) (j : Fin u) (e : U.Raw R) (t : Bool)
    (he : supplySite (U.result R fit) e t = U.station R fit σ v loc) :
    U.values R fit σ v loc x j (.inr e) = x (supply U.post (U.result R fit) (U.station R fit σ v loc) e t he)
      (j.cast (width_supply U.post (U.result R fit) (U.station R fit σ v loc) e t he).symm) := by
  change outBits U.post (U.result R fit) (U.station R fit σ v loc) x j e = _
  unfold outBits
  cases t
  · rw [dite_eq_left he]
  · by_cases hf : supplySite (U.result R fit) e false = U.station R fit σ v loc
    · rw [dite_eq_left hf]
      congr 1
      · exact U.loop_port R fit σ v loc e hf he
      · apply (Fin.heq_ext_iff ((width_supply ..).trans (width_supply ..).symm)).mpr
        rfl
    · rw [dite_eq_right hf, dite_eq_left he]

variable {U R fit σ v loc} {V : Setup S h u a Δ D Y w B'} {fit' : V.Fits R c}
  {z : V.G.V} {Q : Relation U V} {k n : ℕ}

def Reads (x : U.Readings R fit σ v loc) (y : V.Readings R fit' σ z loc) : Prop :=
  ∀ i j, U.portKey R fit _ i = V.portKey R fit' _ j →
    ∀ t t', t.val = t'.val → x i t = y j t'

variable (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
  {x : U.Readings R fit σ v loc} {y : V.Readings R fit' σ z loc} (hread : Reads x y)

include p hk hr hread in
theorem Region.alignment (j : Fin u) : Alignment R fit fit' σ v z loc
    (U.values R fit σ v loc x j) (V.values R fit' σ z loc y j) := by
  constructor
  · intro e f t he hf hn
    have he' := old_at.mpr he
    have hf' := old_at.mpr hf
    change inBits U.post _ _ x t j e = inBits V.post _ _ y t j f
    simp only [inBits, dite_eq_left he', dite_eq_left hf']
    refine hread _ _ ?_ _ _ rfl
    rw [demand_key, demand_key, hn]
  · intro e f t he hf hn
    have he' := raw_at.mpr he
    have hf' := raw_at.mpr hf
    have r := p.raw_pair hk hr he hf hn
    rw [U.read_line R fit σ v loc x j e t he', V.read_line R fit' σ z loc y j f t hf']
    refine hread _ _ ?_ _ _ rfl
    simp only [supply_key, r.loop p (by omega), r.key]

include p hk hr hread in
theorem Region.created : created U.post _ _ x = created V.post _ _ y := by
  apply Finset.prod_congr rfl
  intro j _
  exact (p.alignment hk hr hread j).value p hk hr

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R h a Δ)

def oldKey (S : Scheme F) (b : Cell h) (k : B S.ℓ × B S.k) (j : B S.e) : PortId R h :=
  let pat := S.decode k.1
  if pat.peer k.2 j = none then .border b j.val
  else .demand (pat.direction k.2 j) (Encodable.encode (cellIndex h b, j, pat.direction k.2 j))

theorem origin_key (x : U.Actors R fit σ v loc) (j : B S.e)
    {p : Port U.post (U.result R fit) (U.station R fit σ v loc)}
    (hp : Origin U.post (U.result R fit) (U.station R fit σ v loc) x.val j p) :
    U.portKey R fit _ p = oldKey R S (blockOf x) (oldLabel U.post x.val) j := by
  unfold oldKey
  dsimp only
  let t := U.post.vertex x.val
  change _ = if (S.pattern U.r t).peer t.2.2 j = none then PortId.border _ _ else _
  cases hp with
  | outside q hq he =>
    have h : (S.pattern U.r t).peer t.2.2 j = none := by
      have h := q.property.2
      rw [hq] at h
      simpa [t, Scheme.peer] using h
    rw [ite_eq_left h, exterior_key, hq]
    rfl
  | inside e b he hs =>
    have ht : (U.post.span e b).1 = t := congrArg Prod.fst he
    have hj : U.post.stub e b = j := congrArg Prod.snd he
    have hb : U.G.ix e = blockOf x := by
      unfold blockOf
      apply U.post.block.injective
      rw [U.post.vertex_eq] at he
      exact congrArg (fun p : S.Span => p.1.2.1) he
    have hi : (S.pattern U.r t).peer t.2.2 j ≠ none := by
      rw [← ht, ← hj]
      exact (U.post.link e b).trans_ne (by simp)
    rw [ite_eq_right hi, demand_key]
    change PortId.demand b (endName U.post e b) =
      .demand (S.direction U.r (t, j)) (Encodable.encode (cellIndex h (blockOf x), j, S.direction U.r (t, j)))
    have hd : S.direction U.r (t, j) = b := (congrArg (S.direction U.r) he).symm.trans (U.post.dir e b)
    rw [hd, endName, hb, hj]

variable {U R fit σ v loc} {V : Setup S h u a Δ D Y w B'} {fit' : V.Fits R c}
  {z : V.G.V}

omit [Field F] in
private theorem original_congr {m n : B S.ℓ × B S.k} (h : m = n)
    (x : ∀ j : B S.e, Fin ((History.original S m).width j) → Bool)
    (y : ∀ j : B S.e, Fin ((History.original S n).width j) → Bool)
    (he : ∀ j t t', t.val = t'.val → x j t = y j t') :
    (History.original S m).weight x = (History.original S n).weight y := by
  subst n
  exact congrArg _ (funext fun j => funext fun t => he j t t rfl)

theorem Reads.previous {x : U.Readings R fit σ v loc} {y : V.Readings R fit' σ z loc}
    (r : Reads x y) (ht : U.Tags V σ v z)
    (i : U.Actors R fit σ v loc) (j : V.Actors R fit' σ z loc) (hb : blockOf i = blockOf j) :
    previous U.post _ _ x i = previous V.post _ _ y j := by
  have hl : oldLabel U.post i.val = oldLabel V.post j.val := by
    rw [actor_label, actor_label, ← hb, ht (blockOf i) (owner_here i.2.2).1]
  unfold Reset.previous
  apply original_congr hl
  intro t a b he
  apply r _ _ _ _ _ he
  have h₁ := U.origin_key R fit σ v loc i t (station_origin U.post _ _ i.val i.property.2 t a.pos)
  have h₂ := V.origin_key R fit' σ z loc j t (station_origin V.post _ _ j.val j.property.2 t b.pos)
  exact h₁.trans ((congrArg₂ (fun q l => oldKey R S q l t) hb hl).trans h₂.symm)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {σ : Cell a} {v : U.G.V} {z : V.G.V}
  {loc : Coord R h a Δ} {Q : Relation U V} {k n e e' : ℕ}

private def renameBits (f : U.Unseen R fit σ v loc ≃ V.Unseen R fit' σ z loc) :
    (Inner (U.result R fit) (U.station R fit σ v loc) → Bool) ≃ (Inner (V.result R fit') (V.station R fit' σ z loc) → Bool) :=
  (f.prodCongr (.refl _)).arrowCongr (.refl _)

private theorem tape_eq (f : U.Unseen R fit σ v loc ≃ V.Unseen R fit' σ z loc)
    (hf : ∀ t, V.hiddenKey R fit' σ z loc (f t) = U.hiddenKey R fit σ v loc t)
    (s : U.Seen R fit σ v loc ↪ B e) (s' : V.Seen R fit' σ z loc ↪ B e')
    (x : B e → ℕ → Bool) (y : B e' → ℕ → Bool)
    (he : ∀ i j, U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j → ∀ l, x (s i) l = y (s' j) l)
    (t : Inner (U.result R fit) (U.station R fit σ v loc) → Bool) :
    Reads (tape U.post (U.result R fit) (U.station R fit σ v loc) s x t) (tape V.post (V.result R fit') (V.station R fit' σ z loc) s' y (renameBits f t)) := by
  rintro (i|i) (j|j) h a a' ha
  · exact (he i j h a.val).trans (congrArg (y (s' j)) ha)
  · exact (distinct_keys i j h).elim
  · exact (distinct_keys j i h.symm).elim
  · have hj := V.hidden_inj R fit' σ z loc ((hf i).trans h)
    change t (i, a) = t (f.symm j, a')
    rw [← hj, Equiv.symm_apply_apply, Fin.ext ha]

theorem Region.eval (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
    (ht : U.Tags V σ v z)
    (hu : ∀ t, U.G.diagram.arity t = 0 → ∀ x, Transcript.sample (U.G.diagram.table t) x = 1)
    (hv : ∀ t, V.G.diagram.arity t = 0 → ∀ x, Transcript.sample (V.G.diagram.table t) x = 1)
    (s : U.Seen R fit σ v loc ↪ B e) (s' : V.Seen R fit' σ z loc ↪ B e')
    (x : B e → ℕ → Bool) (y : B e' → ℕ → Bool)
    (he : ∀ i j, U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j → ∀ l, x (s i) l = y (s' j) l) :
    localEval U.post (U.result R fit) (U.station R fit σ v loc) s x = localEval V.post (V.result R fit') (V.station R fit' σ z loc) s' y := by
  obtain ⟨f, hf⟩ := p.hidden (fit := fit) (fit' := fit') (loc := loc) hk hr
  obtain ⟨g, hg⟩ := (p.toSurvey.agree (by omega) hr).actors (fit := fit) (fit' := fit') (loc := loc) ht
  rw [eval_formula _ _ _ hu, eval_formula _ _ _ hv]
  apply Fintype.sum_equiv (renameBits f)
  intro t
  have H := tape_eq f hf s s' x y he t
  apply congrArg₂ (· * ·) _ (p.created hk hr H)
  exact Fintype.prod_equiv g _ _ (fun i => H.previous ht i (g i) (hg i).symm)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U V : Setup S h u a Δ D Y w B') (R : Rotor F Y w) (fit : U.Fits R c)
  (Z : Scheme F)

def visibleName (v : U.At R fit) : Visible U.post (U.result R fit) v ↪ PortId R h :=
  ⟨fun j => U.portKey R fit v (.inl j), (U.portKey_injective R fit v).comp Sum.inl_injective⟩

def Room := ∀ v, Fintype.card (Visible U.post (U.result R fit) v) ≤ 2 ^ Z.e

def allocate (host : (U.result R fit).vertex ↪ B Z.m) (block : Cell a ↪ B Z.h)
    (index : (U.result R fit).vertex → (U.result R fit).vertex → B Z.d)
    (room : U.Room R fit Z) : Allocation U.post (U.result R fit) Z where
  host := host
  block := block
  index := index
  seat v := rank (U.visibleName R fit v) (room v)

variable {U V R fit Z}

def Ranked (A : Allocation U.post (U.result R fit) Z) :=
  ∀ v, A.seat v = rank (U.visibleName R fit v) (by simpa using Fintype.card_le_of_embedding (A.seat v))

variable {fit' : V.Fits R c} {Q : Relation U V} {σ : Cell a} {k n : ℕ}
  {v : U.G.V} {z : V.G.V} {loc : Coord R h a Δ}
  {A : Allocation U.post (U.result R fit) Z} {A' : Allocation V.post (V.result R fit') Z}
  (p : Region U V σ Q n) (hk : k + (h - a) + 3 ≤ n) (hr : Q k v z)
  (ht : U.Tags V σ v z) (ha : Ranked A) (hb : Ranked A')

include p hk hr ht ha hb in
theorem Region.seat {i : U.Seen R fit σ v loc} {j : V.Seen R fit' σ z loc}
    (he : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j) :
    A.seat _ i = A'.seat _ j := by
  obtain ⟨e, he'⟩ := p.visible (fit := fit) (fit' := fit') (loc := loc) hk hr ht
  rw [ha, hb]
  apply rank_eq _ _ he
  · exact fun i => ⟨e i, (he' i).1.symm⟩
  · intro j
    obtain ⟨i, rfl⟩ := e.surjective j
    exact ⟨i, (he' i).1⟩

variable {s : (U.result R fit).Survivors} {r : (V.result R fit').Survivors} {b : Bool}

theorem end_site (s : (U.result R fit).Survivors) (b : Bool) :
    (U.place R fit).symm (U.rawPlace R fit s.val b) = whereAt U.post (U.result R fit) (.inr (s, b)) :=
  (U.place R fit).symm_apply_apply _

include p hk hr ht ha hb in
theorem Region.unit_seat
    (hs : U.rawPlace R fit s.val b = (σ, v, loc)) (hr' : V.rawPlace R fit' r.val b = (σ, z, loc))
    (he : U.rawKey R s.val b = V.rawKey R r.val b) : A.unitSeat s b = A'.unitSeat r b := by
  let i : U.Seen R fit σ v loc := ⟨.inr (s, b), raw_at.mpr hs⟩
  let j : V.Seen R fit' σ z loc := ⟨.inr (r, b), raw_at.mpr hr'⟩
  have eq : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j :=
    congrArg (PortId.line true b) he
  exact (A.slot_eq _ i).trans ((p.seat hk hr ht ha hb eq).trans (A'.slot_eq _ j).symm)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {S Z : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} (A : Allocation U.post (U.result R fit) Z)
  (A' : Allocation V.post (V.result R fit') Z)
  (Q : Relation U V) (σ : Cell a) (v : U.G.V) (z : V.G.V)

def IndexAgrees : Prop :=
  ∀ v' z', Q 1 v' z' → ∀ loc loc',
    A.index (U.station R fit σ v loc).2 (U.station R fit σ v' loc').2 =
    A'.index (V.station R fit' σ z loc).2 (V.station R fit' σ z' loc').2

variable {A A' Q σ v z} {loc : Coord R h a Δ} {n : ℕ}
  (p : Region U V σ Q n) (hk : (h - a) + 4 ≤ n) (hr : Q 0 v z)
  (ht : ∀ i j, Q 1 i j → U.Tags V σ i j) (ha : Ranked A) (hb : Ranked A')
  (hi : IndexAgrees A A' Q σ v z)
  {s : (U.result R fit).Survivors} {r : (V.result R fit').Survivors} {b : Bool}

theorem station_end (hs : U.rawPlace R fit s.val b = (σ, v, loc)) :
    (U.station R fit σ v loc).2 = Allocation.endHost (q := U.result R fit) s b := by
  rw [station, ← hs, end_site]
  rfl

include p hk hr ht ha hb hi in
theorem Region.link
    (hs : U.rawPlace R fit s.val b = (σ, v, loc)) (hr' : V.rawPlace R fit' r.val b = (σ, z, loc))
    (he : U.rawKey R s.val b = V.rawKey R r.val b) :
    A.unitSeat s (!b) = A'.unitSeat r (!b) ∧
    A.index (Allocation.endHost (q := U.result R fit) s b) (Allocation.endHost (q := U.result R fit) s (!b)) =
    A'.index (Allocation.endHost (q := V.result R fit') r b) (Allocation.endHost (q := V.result R fit') r (!b)) := by
  have hh := p.raw_pair (k := 0) (by omega) hr hs hr' he
  let x := U.rawPlace R fit s.val (!b)
  let y := V.rawPlace R fit' r.val (!b)
  have hx : U.rawPlace R fit s.val (!b) = (σ, x.2.1, x.2.2) := Prod.ext (hh.group _) rfl
  have hy : V.rawPlace R fit' r.val (!b) = (σ, y.2.1, x.2.2) :=
    Prod.ext (hh.group' _) (Prod.ext rfl (hh.coord _).symm)
  have heq : Q 1 x.2.1 y.2.1 := hh.host (!b)
  refine ⟨p.unit_seat (by omega) heq (ht _ _ heq) ha hb hx hy (hh.key _), ?_⟩
  rw [← station_end hs, ← station_end hx, ← station_end hr', ← station_end hy]
  exact hi _ _ heq loc x.2.2

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {e cap m d : ℕ}
  {b : Book S u e cap}
  (A : Allocation U.post (U.result R fit) (b.scheme m d a))
  (A' : Allocation V.post (V.result R fit') (b.scheme m d a))
  (Q : Relation U V) (σ : Cell a) (v : U.G.V) (z : V.G.V) (n : ℕ)

structure Corresponds : Prop where
  region : Region U V σ Q n
  depth : h - a + 4 ≤ n
  root : Q 0 v z
  tags : ∀ i j, Q 1 i j → U.Tags V σ i j
  block : U.post.block = V.post.block
  left : Ranked A
  right : Ranked A'
  index : IndexAgrees A A' Q σ v z

namespace Corresponds
variable {A A' Q σ v z n} (p : Corresponds A A' Q σ v z n) {loc : Coord R h a Δ}
  {i : U.Seen R fit σ v loc} {j : V.Seen R fit' σ z loc}
include p

theorem at_root : U.Tags V σ v z := p.tags _ _ (p.region.widen (by omega) p.root)

theorem seat (he : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j) :
    A.seat _ i = A'.seat _ j :=
  p.region.seat (k := 0) (by have := p.depth; omega) p.root p.at_root p.left p.right he

theorem header (he : U.visibleKey R fit σ v loc i = V.visibleKey R fit' σ z loc j)
    (hw : visibleWidth U.post (U.result R fit) i.val = visibleWidth V.post (V.result R fit') j.val) :
    A.header (b.size U.post (U.result R fit)) i.val = A'.header (b.size V.post (V.result R fit')) j.val ∧
    facePointer U.post (U.result R fit) i.val = facePointer V.post (V.result R fit') j.val := by
  have hb := congrArg b.put hw
  change b.size _ _ i.val = b.size _ _ j.val at hb
  rcases i with ⟨s|⟨s, t⟩, hs⟩ <;> rcases j with ⟨r|⟨r, t'⟩, hr⟩
  · obtain ⟨hx, hy⟩ := PortId.border.inj he
    have hy := Fin.ext hy
    obtain ⟨hg, hv⟩ := owner_here hs
    obtain ⟨_, hz⟩ := owner_here hr
    have hdr : S.direction U.r (U.post.vertex s.val.1, s.val.2) =
        S.direction V.r (V.post.vertex r.val.1, r.val.2) := by
      rw [U.post.vertex_eq, V.post.vertex_eq]
      change (U.pat _ _).direction 0 _ = (V.pat _ _).direction 0 _
      rw [hv, hz, ← hx, hy]
      unfold pat
      rw [p.at_root _ hg]
    constructor
    · simp only [Allocation.header, hdr, hb]
    · simp only [facePointer, stub, U.post.vertex_eq, V.post.vertex_eq, p.block, hx, hy]
  · cases he
  · cases he
  · obtain ⟨_, rfl, hn⟩ := PortId.line.inj he
    obtain ⟨hseat, hindex⟩ := p.region.link p.depth p.root p.tags p.left p.right p.index
      (raw_at.mp hs) (raw_at.mp hr) hn
    exact ⟨by simp only [Allocation.header, hb, hseat, hindex], rfl⟩

end Corresponds
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {S : Scheme F} {h u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {e cap m d : ℕ}
  {b : Book S u e cap}
  (A : Allocation U.post (U.result R fit) (b.scheme m d a))
  (A' : Allocation V.post (V.result R fit') (b.scheme m d a))

private theorem span_at (x : U.At R fit) (j : Visible U.post (U.result R fit) x) :
    A.span j.val = (A.vertex x, A.seat x j) :=
  Prod.ext (congrArg A.vertex j.property) (A.slot_eq _ j)

private theorem unused_at (x : U.At R fit) {s : B e} (hs : s ∉ Set.range (A.seat x)) :
    (A.vertex x, s) ∉ Set.range A.span := by
  rintro ⟨j, he⟩
  have hv : whereAt U.post (U.result R fit) j = x := A.vertex.injective (Prod.mk.inj he).1
  exact hs ⟨⟨j, hv⟩, (A.slot_eq x ⟨j, hv⟩).symm.trans (Prod.mk.inj he).2⟩

variable (parent : B m → B S.m)

def localPointers (x : U.At R fit) := (A.move parent).commands (A.host x.2) (A.block x.1)

variable {A A'} {Q : Relation U V} {σ : Cell a} {v : U.G.V} {z : V.G.V} {n : ℕ}
  (p : Corresponds A A' Q σ v z n) (loc : Coord R h a Δ)

include p in
private theorem slot_value (s : B e) :
    A.fields (b.size _ _) (U.station R fit σ v loc) s = A'.fields (b.size _ _) (V.station R fit' σ z loc) s ∧
    (A.move parent).read (A.vertex (U.station R fit σ v loc), s) = (A'.move parent).read (A'.vertex (V.station R fit' σ z loc), s) := by
  obtain ⟨f, hf⟩ := p.region.visible (k := 0) (fit := fit) (fit' := fit') (loc := loc)
    (by have := p.depth; omega) p.root p.at_root
  have hs (i) : A.seat (U.station R fit σ v loc) i = A'.seat (V.station R fit' σ z loc) (f i) := p.seat (hf i).1.symm
  by_cases h : s ∈ Set.range (A.seat (U.station R fit σ v loc))
  · obtain ⟨i, rfl⟩ := h
    obtain ⟨hh, hp⟩ := p.header (hf i).1.symm (hf i).2.symm
    constructor
    · rw [Allocation.fields, Allocation.fields, (A.seat _).injective.extend_apply, hs,
        (A'.seat _).injective.extend_apply]
      exact hh
    · rw [← span_at, Allocation.read_span, hs, ← span_at, Allocation.read_span]
      exact hp
  have h' : s ∉ Set.range (A'.seat (V.station R fit' σ z loc)) := by
    rintro ⟨j, rfl⟩
    exact h ⟨f.symm j, by rw [hs, f.apply_symm_apply]⟩
  constructor
  · rw [Allocation.fields, Allocation.fields, Function.extend_apply' _ _ _ h, Function.extend_apply' _ _ _ h']
  · rw [A.read_idle _ _ (unused_at A _ h), A'.read_idle _ _ (unused_at A' _ h')]

include p in
theorem Corresponds.pointers : localPointers A parent (U.station R fit σ v loc) = localPointers A' parent (V.station R fit' σ z loc) := by
  funext j s
  have : j = 0 := Fin.eq_zero _
  subst j
  exact congrArg (point S) (slot_value parent p loc s).2

include p in
theorem Corresponds.tag (nav nav' : B m → B d → B m)
    (payload : b.data A (U.station R fit σ v loc) = b.data A' (V.station R fit' σ z loc)) :
    (b.output A nav (A.host ((U.station R fit σ v loc)).2)).2 (A.block ((U.station R fit σ v loc)).1) =
      (b.output A' nav' (A'.host ((V.station R fit' σ z loc)).2)).2 (A'.block ((V.station R fit' σ z loc)).1) := by
  change (Post.record d e b.d (.addr cap)).serial
    (A.records _ _ (A.vertex (U.station R fit σ v loc)).1 (A.vertex (U.station R fit σ v loc)).2.1) =
    (Post.record d e b.d (.addr cap)).serial (A'.records _ _ (A'.vertex (V.station R fit' σ z loc)).1 (A'.vertex (V.station R fit' σ z loc)).2.1)
  rw [Allocation.record_at, Allocation.record_at]
  have hh := funext fun s => (slot_value (fun _ => 0) p loc s).1
  simp only [Allocation.localRecord, hh, payload]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Template
open Packing History

variable {F : Type} [Field F] [Fintype F] {Y l u e cap : ℕ}

abbrev resetTarget (T : Template F) (b : Reset.Book T.scheme u e cap) (M : Meter)
    (m d a : ℕ) : Template F where
  scheme := b.scheme m d a
  count := M.count
  load := M.load
  park := M.park
  past := M.past
  order := Post.order d e b.d cap
  full := T.full

abbrev reset (T : Template F) (P : Rotor F Y l) (Δ D a : ℕ)
    (b : Reset.Book T.scheme u e cap) (M : Meter) : Template F :=
  T.resetTarget b M (T.scheme.m + Reset.Child.extra P Δ (T.scheme.h - a))
    (Reset.Child.width D Y T.full) a

end OAI.LinearAlgebra.MatrixExponent.Assembly.Template
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] (U : Setup A.scheme A.scheme.h u a Δ D Y w B') (R : Rotor F Y w)
  (fit : U.Fits R c) {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter)

variable {mx dx : ℕ}

abbrev Layout (mx dx : ℕ) := Allocation U.post (U.result R fit) (b.scheme mx dx a)

variable {U R fit b} (L : U.Layout R fit b mx dx) (g : (Child.Graph mx dx).obj)

theorem hop (h : Child.Describes (m := mx) (d := dx) A.full (U.graph R fit) L.host L.index g)
    (i : (U.result R fit).Survivors) (t : Bool) :
    let src := Allocation.endHost (q := U.result R fit) i t
    let dst := Allocation.endHost (q := U.result R fit) i (!t)
    g.1 (L.host src) (L.index src dst) = L.host dst := by
  apply h.hop
  cases t
  · exact (U.graph R fit).edge i
  · exact (U.graph R fit).cs _ _ ((U.graph R fit).edge i)

def counters (i : B mx) (j : B a) : B M.count :=
  Function.extend L.host (fun v => M.read (U.graph R fit) (v, (cellIndex a).symm j)) (fun _ => 0) i

def printed : (((A.resetTarget b M mx dx a))).format.obj :=
  (b.output (m := mx) (d := dx) (h' := a) L g.1, fun i => ((g.2 i).1, (g.2 i).2, counters M L i))

theorem printed_header : Tile.header ((A.resetTarget b M mx dx a)) (printed M L g) = g := rfl

theorem counter_at (v : (U.graph R fit).V) (i : Cell a) :
    (((A.resetTarget b M mx dx a))).counter (printed M L g) (L.host v) (cellIndex a i) = M.read (U.graph R fit) (v, i) := by
  change counters M L _ _ = _
  refine (L.host.injective.extend_apply _ _ _).trans ?_
  exact congrArg (fun j => M.read (U.graph R fit) (v, j)) ((cellIndex a).symm_apply_apply i)

def outputEncodes (H : b.Ready (m := mx) (d := dx) (h' := a) L g.1) (blk : L.block = (cellIndex a).toEmbedding)
    (head : Child.Describes (m := mx) (d := dx) A.full (U.graph R fit) L.host L.index g)
    (meter : M.Valid (U.graph R fit)) :
    (((A.resetTarget b M mx dx a))).Encodes (printed M L g) (U.graph R fit) where
  post := H.posting
  block i := congrArg (fun f => f i) blk
  live := head.live
  frozen := head.frozen
  closed := head.closed
  reciprocal := head.reciprocal
  edge := head.edge
  core := head.core
  load v i := by
    change M.load ((((A.resetTarget b M mx dx a))).counter _ (L.host v) (L.block i)) = _
    rw [blk, Equiv.toEmbedding_apply, counter_at]
    exact (meter (v, i)).1
  park v i := by
    change M.park ((((A.resetTarget b M mx dx a))).counter _ (L.host v) (L.block i)) = _
    rw [blk, Equiv.toEmbedding_apply, counter_at]
    exact (meter (v, i)).2.1
  past v i := by
    change M.past ((((A.resetTarget b M mx dx a))).counter _ (L.host v) (L.block i)) = _
    rw [blk, Equiv.toEmbedding_apply, counter_at]
    exact (meter (v, i)).2.2

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] (A : Template F) {u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U : Setup A.scheme A.scheme.h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {e cap t d : ℕ} {b : Book A.scheme u e cap}
  (L : U.Layout R fit b (A.scheme.m + t) d) (locate : Coord R A.scheme.h a Δ ↪ B t)

structure Placed : Prop where
  block : L.block = (cellIndex a).toEmbedding
  host : ∀ σ v loc, L.host (U.station R fit σ v loc).2 =
    (Match.rowIndex A.scheme.m t).symm (U.post.host v, locate loc)

abbrev parent (t : ℕ) (j : B (A.scheme.m + t)) := (Match.rowIndex A.scheme.m t j).1

variable {A L locate} (p : Placed A L locate)

omit [Fintype F] in
theorem station_owner (U : Setup A.scheme A.scheme.h u a Δ D Y w B') (R : Rotor F Y w)
    (fit : U.Fits R c) (σ : Cell a) (v : U.G.V) (loc : Coord R A.scheme.h a Δ) :
    (U.result R fit).origin (U.station R fit σ v loc).2 = v := by
  cases loc <;> rfl

include p in
theorem Placed.parent (w : (U.result R fit).vertex) :
    parent A t (L.host w) = U.post.host ((U.result R fit).origin w) := by
  obtain ⟨⟨σ, v, loc⟩, he⟩ := (U.place R fit).symm.surjective (0, w)
  have hw : (U.station R fit σ v loc).2 = w := congrArg Prod.snd he
  rw [← hw, p.host, station_owner]
  exact congrArg Prod.fst ((Match.rowIndex _ _).apply_symm_apply _)

include p in
theorem Placed.live (v : B A.scheme.m) (s : B t) :
    (Match.rowIndex _ _).symm (v, s) ∈ Set.range L.host ↔
      v ∈ Set.range U.post.host ∧ s ∈ Set.range locate := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨⟨σ, z, loc⟩, he⟩ := (U.place R fit).symm.surjective (0, w)
    have hz : (U.station R fit σ z loc).2 = w := congrArg Prod.snd he
    rw [← hz, p.host] at hw
    obtain ⟨hv, hs⟩ := Prod.mk.inj ((Match.rowIndex _ _).symm.injective hw)
    exact ⟨⟨z, hv⟩, ⟨loc, hs⟩⟩
  · rintro ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    exact ⟨(U.station R fit 0 i j).2, p.host ..⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Coloring Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] (U : Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : U.Fits R cost)
  {e cap d : ℕ} (b : Book A.scheme u e cap)
variable (index : (U.graph R fit).V → (U.graph R fit).V → B d)
    (room : U.Room R fit (b.scheme (A.scheme.m + Child.extra R Δ (A.scheme.h - a)) d a))

def arrange : U.Layout R fit b ((A.scheme.m + ((Child.extra R Δ (A.scheme.h - a))))) d :=
  U.allocate R fit (b.scheme ((A.scheme.m + ((Child.extra R Δ (A.scheme.h - a))))) d a) (U.host R fit) (cellIndex a).toEmbedding index room

omit [Fintype F] in
theorem station_parts (σ : Cell a) (v : U.G.V) (loc : Coord R A.scheme.h a Δ) :
    U.parts R fit (U.station R fit σ v loc).2 = (v, loc) :=
  (U.parts R fit).apply_symm_apply _

theorem arrange_placed : Placed A (U.arrange R fit b index room) (Child.code R Δ (A.scheme.h - a)) := by
  refine ⟨rfl, fun σ v loc => ?_⟩
  change U.host R fit _ = _
  exact congrArg (fun x => (Match.rowIndex _ _).symm
    (U.post.host x.1, Child.code R Δ (A.scheme.h - a) x.2)) (station_parts U R fit σ v loc)

theorem arrange_ranked : Ranked (U.arrange R fit b index room) := fun _ => rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {W c : ℝ}
  [NeZero Y] [NeZero w] (T : Attachment A) (U : Setup A.scheme A.scheme.h u a Δ D Y w W)
  {R : Rotor F Y w} {fit : U.Fits R c} {e cap t d : ℕ} {b : Book A.scheme u e cap}

def recover (i : B a) (j : B (A.scheme.h - a)) : Cell A.scheme.h :=
  U.Z.π.symm ((splitCell a U.groups).symm ((cellIndex a).symm i, (cellIndex _).symm j))

omit [Fintype F] [NeZero Y] [NeZero w] in
theorem recover_eq (i : B a) (j : B (A.scheme.h - a)) (s : Cell A.scheme.h) :
    U.recover i j = s ↔ i = cellIndex a (U.Z.group s) ∧
      j = cellIndex _ (suffix a (U.Z.π s)) := by
  unfold recover
  rw [LinearEquiv.symm_apply_eq, Equiv.symm_apply_eq]
  change (_, _) = (U.Z.group s, suffix a (U.Z.π s)) ↔ _
  rw [Prod.mk.injEq, Equiv.symm_apply_eq, Equiv.symm_apply_eq]

def resetSlot (slot : U.T → B T.k) (i : U.T) : B (A.scheme.h - a + T.k) :=
  (Match.rowIndex (A.scheme.h - a) T.k).symm (cellIndex _ (suffix a (U.Z.π (U.G.park i).2)), slot i)

omit [Fintype F] [NeZero Y] [NeZero w] in
theorem resetSlot_pos (slot : U.T → B T.k) (hs : ∀ i, slot i ≠ 0) (i : U.T) :
    resetSlot T U slot i ≠ 0 := by
  intro h
  have hz : (Match.rowIndex (A.scheme.h - a) T.k 0).2 = 0 := by apply Fin.ext; simp [Match.rowIndex]
  have h' := congrArg (fun z => (Match.rowIndex (A.scheme.h - a) T.k z).2) h
  rw [resetSlot, Equiv.apply_symm_apply, hz] at h'
  exact hs i h'

variable {U} (M : Template.Meter) (L : U.Layout R fit b (A.scheme.m + t) d)

def hosts (j : B (A.scheme.m + t)) (s : Cell A.scheme.h) :=
  ∃ v, L.host (((U.result R fit)).owner (v, s)).2 = j

def relocation : T.Relocation (A.resetTarget b M (A.scheme.m + t) d a) (A.scheme.h - a + T.k) where
  parent := Setup.parent A t
  prev v i j :=
    let y := Match.rowIndex (A.scheme.h - a) T.k j
    let s := U.recover i y.1
    if hosts L v s then some (cellIndex _ s, y.2) else none

variable {L} {locate : Coord R A.scheme.h a Δ ↪ B t} (pl : Placed A L locate)

include pl in
theorem Placed.owner_parent (v : U.G.V) (j : Cell A.scheme.h) :
    Setup.parent A t (L.host (((U.result R fit)).owner (v, j)).2) = U.post.host v := by
  rw [pl.parent, ((U.result R fit)).origin_owner]

include pl in
theorem Placed.back (slot : U.T → B T.k) (i : U.T) (v : B (A.scheme.m + t)) (j : B a) (s : B (A.scheme.h - a + T.k)) :
    (relocation T M L).back (v, j, s) =
      some (U.post.host (U.G.park i).1, cellIndex _ (U.G.park i).2, slot i) ↔
    (v, j, s) = (L.host ((U.graph R fit).park i).1, cellIndex a ((U.graph R fit).park i).2,
      resetSlot T U slot i) := by
  let p := U.G.park i
  let q := Match.rowIndex (A.scheme.h - a) T.k
  let block := U.recover j (q s).1
  let grp := cellIndex a (U.Z.group p.2)
  let suffixIdx := cellIndex _ (suffix a (U.Z.π p.2))
  let dest := L.host (((U.result R fit)).owner p).2
  change Option.map (Prod.mk (Setup.parent A t v))
    (if hosts L v block then some (cellIndex _ block, (q s).2) else none) =
    some (U.post.host p.1, cellIndex _ p.2, slot i) ↔ (v, j, s) = (dest, grp, q.symm (suffixIdx, slot i))
  constructor
  · intro he
    split at he <;> try contradiction
    rename_i h
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq, (cellIndex _).injective.eq_iff] at he
    obtain ⟨hv, hb, hs⟩ := he
    obtain ⟨hj, hq⟩ := (U.recover_eq ..).mp hb
    obtain ⟨u, hu⟩ := h
    have hu' : u = p.1 := U.post.host.injective ((pl.owner_parent u block).symm.trans (hu ▸ hv))
    rw [hu', hb] at hu
    exact Prod.ext hu.symm (Prod.ext hj (q.eq_symm_apply.mpr (Prod.ext hq hs)))
  · intro he
    obtain ⟨hv, hj, hs⟩ := (by simpa only [Prod.mk.injEq] using he)
    have eqn := q.eq_symm_apply.mp hs
    have hb : block = p.2 := (U.recover_eq ..).mpr ⟨hj, congrArg Prod.fst eqn⟩
    have ok : hosts L v block := ⟨p.1, by rw [hb]; exact hv.symm⟩
    rw [ite_eq_left ok, Option.map_some, hb, eqn, hv, show Setup.parent A t dest = U.post.host p.1 from pl.owner_parent ..]

include pl in
theorem Placed.moves {x y : Wire} {Z : Border F U.T x y U.x U.y} {s : ((A.resetTarget b M (A.scheme.m + t) d a)).format.obj}
    {r : T.format.obj} (q : T.Encloses r U.G Z) (p : ((A.resetTarget b M (A.scheme.m + t) d a)).Encodes s (U.graph R fit))
    (h : q.core.post.host = U.post.host) (h' : p.post.host = L.host) :
    (relocation T M L).Moves q p (resetSlot T U q.slot) where
  positive := resetSlot_pos T U q.slot q.positive
  iff := by
    rintro ⟨v, j, s⟩ i
    rw [q.frozen, q.core.block, p.block, h, h']
    exact pl.back T M q.slot i v j s

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring BatchDescent.Trail
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {B' c : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w B'} {R : Rotor F Y w}
  {fit : U.Fits R c} {fit' : V.Fits R c} {e cap mx dx : ℕ} {b : Book A.scheme u e cap}
  (M : Template.Meter) (L : U.Layout R fit b mx dx) (g : (Child.Graph mx dx).obj)
  (parent : B mx → B A.scheme.m)

def emitted : (Tile.whole A ((A.resetTarget b M mx dx a))).obj := (printed M L g, (L.move parent).commands)

def vacant : (Tile.output A ((A.resetTarget b M mx dx a))).obj :=
  (((Post.record dx e b.d (.addr cap)).serial Post.vacant, 0), fun _ _ => point A.scheme none)

theorem emitted_vacant {v : B mx} (hv : v ∉ Set.range L.host) (i : B a) :
    Tile.part A ((A.resetTarget b M mx dx a)) (emitted M L g parent) v i = vacant M := by
  have he : (v, i, 0) ∉ Set.range L.vertex := by
    rintro ⟨t, ht⟩
    exact hv ⟨t.2, congrArg Prod.fst ht⟩
  have hp (j : B 0) (t : B e) : ((v, i, j), t) ∉ Set.range L.span := by
    rintro ⟨x, hx⟩
    exact hv ⟨(whereAt _ _ x).2, congrArg (fun p => p.1.1) hx⟩
  apply Prod.ext
  · apply Prod.ext
    · exact congrArg (Post.record dx e b.d (.addr cap)).serial
        (L.record_vacant (b.size _ _) (b.data L) _ he)
    · change counters M L v i = 0
      unfold counters
      exact Function.extend_apply' _ _ _ hv
  · funext j t
    exact congrArg (point A.scheme) (L.read_idle parent _ (hp j t))

theorem emitted_at (blk : L.block = (cellIndex a).toEmbedding) (v : U.At R fit) :
    Tile.part A ((A.resetTarget b M mx dx a)) (emitted M L g parent) (L.host v.2) (L.block v.1) =
      (((b.output L g.1 (L.host v.2)).2 (L.block v.1), M.read (U.graph R fit) v.swap),
        localPointers L parent v) := by
  refine Prod.ext (Prod.ext rfl ?_) rfl
  change (((A.resetTarget b M mx dx a))).counter (printed M L g) (L.host v.2) (L.block v.1) = _
  rw [blk]
  exact counter_at M L g v.2 v.1

variable (L' : V.Layout R fit' b mx dx) (g' : (Child.Graph mx dx).obj)

theorem volume_eq (H : b.Ready L g.1) (H' : b.Ready L' g'.1)
    (v : U.At R fit) (z : V.At R fit')
    (eq : (b.output L g.1 (L.host v.2)).2 (L.block v.1) = (b.output L' g'.1 (L'.host z.2)).2 (L'.block z.1)) :
    (U.graph R fit).tetherLoad v.swap + degree (U.graph R fit).pair v.swap * u =
      (V.graph R fit').tetherLoad z.swap + degree (V.graph R fit').pair z.swap * u := by
  have he : H.posting.atBlock v.swap = H'.posting.atBlock z.swap := congrArg (b.scheme mx dx a).decode eq
  exact congrArg₂ (·+·)
    ((H.posting.exterior_volume v.swap).symm.trans
      ((congrArg (fun r => r.volume false) he).trans (H'.posting.exterior_volume z.swap)))
    ((H.posting.internal_volume v.swap).symm.trans
      ((congrArg (fun r => r.volume true) he).trans (H'.posting.internal_volume z.swap)))

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup

open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w : ℕ} {W c : ℝ}
  [NeZero Y] [NeZero w] (T : Attachment A) {U : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {R : Rotor F Y w} {fit : U.Fits R c} {e cap t d : ℕ} {b : Book A.scheme u e cap}
  (M : Template.Meter) (L : U.Layout R fit b (A.scheme.m + t) d)
  (g : (Child.Graph (A.scheme.m + t) d).obj) (old : T.format.obj)

def query : Attachment.Query T (A.resetTarget b M (A.scheme.m + t) d a) (A.scheme.h - a + T.k) 0 where
  R := relocation T M L
  M := L.move (parent A t)
  old := old
  fresh := printed M L g
  active j _ := decide (j ∈ Set.range L.host)

theorem query_active (p : ((A.resetTarget b M (A.scheme.m + t) d a)).Encodes (printed M L g) (U.graph R fit))
    (hp : p.post.host = L.host) : Attachment.Relocation.WriteActive p (query T M L g old).active := by
  intro i j
  change decide (i ∈ Set.range L.host) = true ↔ _
  rw [decide_eq_true_eq]
  constructor
  · rintro ⟨v, rfl⟩
    let q : (U.graph R fit).diagram.V := ((cellIndex a).symm j, v)
    refine ⟨q, ?_⟩
    rw [p.post.vertex_eq, hp, p.block]
    change (L.host v, cellIndex a ((cellIndex a).symm j), _) = _
    rw [Equiv.apply_symm_apply]
  · rintro ⟨q, hq⟩
    rw [p.post.vertex_eq, hp] at hq
    exact ⟨_, congrArg Prod.fst hq⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Coloring Packing Finset
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {u h a Δ D Y w : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] (U : Setup S h u a Δ D Y w W) (R : Rotor F Y w)
  (fit : U.Fits R cost) (full : Bool)

def vacantSuffix (z : B ((Child.extra R Δ (h - a)))) : (((Child.Suffix S.d ((Child.extra R Δ (h - a))) ((Child.width D Y full))))).obj := ((false, false), fun _ => ((false, false), ((BatchDescent.Trail.hop S.d)) none, z))

def liveSuffix (v : (HostNet.V (U.graph R fit))) : (((Child.Suffix S.d ((Child.extra R Δ (h - a))) ((Child.width D Y full))))).obj :=
  ((true, decide ((U.graph R fit).frozen v)), fun j =>
    if hj : ∃ x ∈ ((U.neighbors R fit full)) v, ((U.index R fit full)) v x = j then
      let x := hj.choose
      ((true, decide (x ∈ (U.graph R fit).C v)), ((BatchDescent.Trail.hop S.d)) (U.chart.label (((U.parts R fit)) v).1 (((U.parts R fit)) x).1), ((Child.code R Δ (h - a))) (((U.parts R fit)) x).2)
    else ((false, false), ((BatchDescent.Trail.hop S.d)) none, ((Child.code R Δ (h - a))) (((U.parts R fit)) v).2))

def desc : B (S.m + ((Child.extra R Δ (h - a)))) → (((Child.Suffix S.d ((Child.extra R Δ (h - a))) ((Child.width D Y full))))).obj :=
  Function.extend (U.host R fit) (U.liveSuffix R fit full)
    (fun i => vacantSuffix (S := S) (D := D) R full (Match.rowIndex _ _ i).2)

theorem desc_live (v : (HostNet.V (U.graph R fit))) : U.desc R fit full (U.host R fit v) = U.liveSuffix R fit full v :=
  (U.host R fit).injective.extend_apply _ _ v

theorem desc_vacant (i : B (S.m + ((Child.extra R Δ (h - a))))) (hi : i ∉ Set.range (U.host R fit)) :
    U.desc R fit full i = vacantSuffix (S := S) (D := D) R full (Match.rowIndex _ _ i).2 :=
  Function.extend_apply' _ _ _ hi

theorem suffix_used (P : U.Reading full) (v z : (HostNet.V (U.graph R fit))) (he : z ∈ ((U.neighbors R fit full)) v) :
    (U.liveSuffix R fit full v).2 (((U.index R fit full)) v z) =
      ((true, decide (z ∈ (U.graph R fit).C v)), ((BatchDescent.Trail.hop S.d)) (U.chart.label (((U.parts R fit)) v).1 (((U.parts R fit)) z).1), ((Child.code R Δ (h - a))) (((U.parts R fit)) z).2) := by
  have h : ∃ x ∈ ((U.neighbors R fit full)) v, ((U.index R fit full)) v x = ((U.index R fit full)) v z := ⟨z, he, rfl⟩
  have eq : h.choose = z := U.index_inj R fit full P v
    (mem_insert_of_mem h.choose_spec.1) (mem_insert_of_mem he) h.choose_spec.2
  simp only [liveSuffix, dite_eq_left h, eq]

theorem suffix_spare (v : (HostNet.V (U.graph R fit))) (j : B ((Child.width D Y full))) (he : ∀ z ∈ ((U.neighbors R fit full)) v, ((U.index R fit full)) v z ≠ j) :
    (U.liveSuffix R fit full v).2 j = ((false, false), ((BatchDescent.Trail.hop S.d)) none, ((Child.code R Δ (h - a))) (((U.parts R fit)) v).2) := by
  have hn : ¬∃ x ∈ ((U.neighbors R fit full)) v, ((U.index R fit full)) v x = j := by rintro ⟨x, hx, hh⟩; exact he x hx hh
  simp only [liveSuffix, dite_eq_right hn]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring Finset
open scoped Classical

variable {F : Type} [Field F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] (U : Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : U.Fits R cost) (b : Board A U k)

theorem describes : Child.Describes A.full (U.graph R fit) ((U.host R fit)) ((U.index R fit A.full))
      (Child.build _ _ _ _ (A.nav b.tape.1, ((U.desc R fit A.full)))) := by
  let src : (Child.Input A.scheme.m A.scheme.d ((Child.extra R Δ (A.scheme.h - a))) ((Child.width D Y A.full))).obj := (A.nav b.tape.1, ((U.desc R fit A.full)))
  apply Child.describes_of_columns
  · intro i
    change (((U.desc R fit A.full)) i).1.1 = true ↔ _
    by_cases hi : i ∈ Set.range ((U.host R fit))
    · obtain ⟨j, rfl⟩ := hi
      rw [desc_live]
      exact ⟨fun _ => ⟨j, rfl⟩, fun _ => rfl⟩
    · rw [desc_vacant _ _ _ _ _ hi]
      exact ⟨fun e => Bool.noConfusion e, fun he => (hi he).elim⟩
  · intro i
    change (((U.desc R fit A.full)) (((U.host R fit)) i)).1.2 = true ↔ _
    rw [desc_live]
    exact decide_eq_true_iff
  · intro i hi j
    apply Child.build_stay src i j
    change ((((U.desc R fit A.full)) i).2 j).2 = _
    rw [desc_vacant _ _ _ _ _ hi]
    rfl
  · intro i j he
    have hd := U.suffix_used R fit A.full b.read i j he
    rw [← desc_live] at hd
    refine ⟨?_, congrArg Prod.fst hd⟩
    have hx := Child.build_hop src (((U.host R fit)) i) (((U.index R fit A.full)) i j) _ _ (congrArg Prod.snd hd)
    rw [host_parts] at hx
    have hn := b.parent_hop _ _ (U.parent_mem R fit A.full he)
    refine hx.trans ?_
    change (Match.rowIndex _ ((Child.extra R Δ (A.scheme.h - a)))).symm ((U.chart.label (((U.parts R fit)) i).1 (((U.parts R fit)) j).1).elim _ (A.nav b.tape.1 _), _) = _
    rw [hn]
    rfl
  · intro i j he
    have hd := U.suffix_spare R fit A.full i j he
    rw [← desc_live] at hd
    refine ⟨Child.build_stay src (((U.host R fit)) i) j ?_, congrArg Prod.fst hd⟩
    rw [host_parts]
    exact congrArg Prod.snd hd

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup.Preview
open Coloring Packing Finset
open scoped Classical
variable {F : Type} [Field F] {S : Scheme F} {u h a Δ D Y w : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup S h u a Δ D Y w W} {full : Bool} {n k : ℕ}
  {P : U.Reading full} {Q : V.Reading full} {T : Relation U V}
  (p : Preview P Q T n) (R : Rotor F Y w) (fu : U.Fits R cost) (fv : V.Fits R cost)
  {x x' : (U.graph R fu).V} {y y' : (V.graph R fv).V} (hk : k + 4 ≤ n)
  (hr : T k (U.parts R fu x).1 (V.parts R fv y).1)
  (he : (U.parts R fu x).2 = (V.parts R fv y).2)

include p hk hr he
private theorem used_eq (i : B (Child.width D Y full))
    (hx : ∃ v ∈ U.neighbors R fu full x, U.index R fu full x v = i) :
    (U.liveSuffix R fu full x).2 i = (V.liveSuffix R fv full y).2 i := by
  obtain ⟨v, hv, rfl⟩ := hx
  obtain ⟨z, hz, ht, hv'⟩ := p.adjacent R fu fv full id hk hr he hv
  have hw := p.widen (by omega : k + 1 ≤ n) ht
  have hi := p.idx_match R fu fv hk hr he hw hv'
  have hc : v ∈ (U.graph R fu).C x ↔ z ∈ (V.graph R fv).C y :=
    p.neighbors_iff R fu fv hk hr he hw hv' false (by simp)
  rw [U.suffix_used R fu full P x v hv, hi, V.suffix_used R fv full Q y z hz]
  simp only [hc, p.labels (by omega : k < n) hr hw, hv']

theorem suffix_eq (hf : (U.graph R fu).frozen x ↔ (V.graph R fv).frozen y) :
    U.liveSuffix R fu full x = V.liveSuffix R fv full y := by
  apply Prod.ext
  · simp only [liveSuffix, hf]
  funext i
  by_cases hx : ∃ v ∈ U.neighbors R fu full x, U.index R fu full x v = i
  · exact p.used_eq R fu fv hk hr he i hx
  by_cases hy : ∃ v ∈ V.neighbors R fv full y, V.index R fv full y v = i
  · exact (p.symm.used_eq R fv fu hk hr he.symm i hy).symm
  push Not at hx hy
  rw [U.suffix_spare R fu full x i hx, V.suffix_spare R fv full y i hy, he]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup.Preview
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
open Coloring Packing
open scoped Classical
variable {F : Type} [Field F] {A : Template F} {u a Δ D Y w k n : ℕ} {W : ℝ}
  {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  (b : Board A U k) (c : Board A V k) (v : U.G.V) (z : V.G.V) (σ : Cell a)

def path : U.Relation V := fun n i j =>
  ∃ p : List (B A.scheme.d), p.length ≤ n ∧ node v p = i ∧ node z p = j

theorem start : path v z 0 v z := ⟨[], le_rfl, rfl, rfl⟩

structure Sample (n : ℕ) : Prop where
  mixer : b.tape.2.1 = c.tape.2.1
  mask : Tile.mask A n b.tape.1 (U.post.host v) = Tile.mask A n c.tape.1 (V.post.host z)
  rows : (Window.reads n (Tile.packet A a k U.groups b.tape) (U.post.host v)).2 (cellIndex a σ) =
    (Window.reads n (Tile.packet A a k V.groups c.tape) (V.post.host z)).2 (cellIndex a σ)

variable {b c v z σ}

theorem sample {t : ℕ} (i j : B t)
    (he : Tile.look A a k U.groups n t b.tape ((Match.rowIndex _ t).symm (U.post.host v, i)) (cellIndex a σ) =
      Tile.look A a k V.groups n t c.tape ((Match.rowIndex _ t).symm (V.post.host z, j)) (cellIndex a σ)) :
    Sample b c v z σ n := by
  simp only [Tile.look, Equiv.apply_symm_apply, Prod.mk.injEq] at he
  exact ⟨he.2.1.1, he.2.2.1, he.2.2.2⟩

namespace Sample
variable (e : Sample b c v z σ n) {i i' : U.G.V} {j j' : V.G.V}
include e

theorem mix : U.Z.π = V.Z.π := by rw [b.mix, c.mix, e.mixer]

theorem same (h : path v z n i j) (h' : path v z n i' j') : i = i' ↔ j = j' := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  obtain ⟨q, hq, rfl, rfl⟩ := h'
  obtain ⟨r, hr⟩ := Assembly.Child.visit_slot p hp
  obtain ⟨s, hs⟩ := Assembly.Child.visit_slot q hq
  have eq := congrFun (congrFun e.mask r) s
  simp only [Tile.mask, hr, hs, ← b.at_node, ← c.at_node, U.post.host.injective.eq_iff,
    V.post.host.injective.eq_iff, decide_eq_decide] at eq
  exact eq

theorem row (h : path v z n i j) : b.localRow i σ = c.localRow j σ := by
  obtain ⟨p, hp, rfl, rfl⟩ := h
  obtain ⟨r, hr⟩ := Assembly.Child.visit_slot p hp
  have eq := congrFun e.rows r
  change ((Tile.packet A a k U.groups b.tape) (Neighborhood.walks n (A.nav b.tape.1) _ r)).2 _ =
    ((Tile.packet A a k V.groups c.tape) (Neighborhood.walks n (A.nav c.tape.1) _ r)).2 _ at eq
  rw [hr, hr, ← b.at_node, ← c.at_node] at eq
  exact eq

theorem record (h : path v z n i j) (x : Cell A.scheme.h) (hx : U.Z.group x = σ) :
    U.tag i x = V.tag j x ∧ A.counter b.tape.1 (U.post.host i) (cellIndex _ x) =
      A.counter c.tape.1 (V.post.host j) (cellIndex _ x) := by
  let r := cellIndex _ (splitCell a U.groups (U.Z.π x)).2
  have hp : Mixing.original A.scheme.h a U.groups b.tape.2.1 (cellIndex a σ) r = x :=
    hx ▸ b.original x
  have hq : Mixing.original A.scheme.h a V.groups c.tape.2.1 (cellIndex a σ) r = x := by
    rw [← e.mixer]; exact hp
  have he := congrFun (congrArg (fun w => w.2.2) (e.row h)) r
  simp only [localRow, Tile.packet, hp, hq, Prod.mk.injEq] at he
  rw [b.tag, c.tag]
  exact he

theorem look : Setup.Look b.read c.read σ (path v z) n := by
  refine ⟨?_, e.same, ?_, b.margin.trans c.margin.symm, e.mix, ?_, ?_, ?_, ?_, ?_⟩
  · rintro l m i j hm ⟨p, hp, rfl, rfl⟩
    exact ⟨p, hp.trans hm, rfl, rfl⟩
  · rintro l i j ⟨p, hp, rfl, rfl⟩ q
    exact ⟨q::p, Nat.succ_le_succ hp, rfl, rfl⟩
  · intro i j h
    rw [b.flags, c.flags]
    exact congrArg (fun w => w.2.1) (e.row h)
  · intro i j h; funext s
    rw [b.counts, c.counts]
    exact congrArg (fun w => (w.1.2 s).val) (e.row h)
  · intro i j h
    rw [b.depth, c.depth]
    exact congrArg (fun w => w.1.1.val) (e.row h)
  · exact fun h x hx => (e.record h x hx).1
  · intro i j h x hx
    rw [b.load, c.load, (e.record h x hx).2]

end Sample
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {locate : Coord R A.scheme.h a Δ ↪ B t}

theorem matched (hL : Placed A L locate) (hL' : Placed A L' locate)
    {v z : B (A.scheme.m + t)} {i j : B a}
    (he : Tile.look A a k U.groups n t b.tape v i = Tile.look A a k V.groups n t c.tape z j) :
    (v ∉ Set.range L.host ∧ z ∉ Set.range L'.host) ∨
    ∃ σ s q loc, i = cellIndex _ σ ∧ j = cellIndex _ σ ∧
      v = L.host (U.station R fit σ s loc).2 ∧ z = L'.host (V.station R fit' σ q loc).2 ∧
      Sample b c s q σ n := by
  obtain ⟨⟨v, r⟩, rfl⟩ := (Match.rowIndex A.scheme.m t).symm.surjective v
  obtain ⟨⟨z, r'⟩, rfl⟩ := (Match.rowIndex A.scheme.m t).symm.surjective z
  have h := he
  simp only [Tile.look, Equiv.apply_symm_apply, Prod.mk.injEq] at h
  obtain ⟨⟨live, rfl⟩, ⟨_, rfl⟩, _⟩ := h
  have eqv : v ∈ Set.range U.post.host ↔ z ∈ Set.range V.post.host := by rw [← b.live, ← c.live, live]
  by_cases hv : v ∈ Set.range U.post.host ∧ r ∈ Set.range locate
  · obtain ⟨q, rfl⟩ := eqv.mp hv.1
    obtain ⟨⟨s, rfl⟩, ⟨loc, rfl⟩⟩ := hv
    obtain ⟨σ, rfl⟩ := (cellIndex a).surjective i
    exact .inr ⟨σ, s, q, loc, rfl, rfl, (hL.host ..).symm, (hL'.host ..).symm, sample _ _ he⟩
  · left
    rw [hL.live, hL'.live, ← eqv]
    exact ⟨hv, hv⟩

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Setup Coloring Packing
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {locate : Coord R A.scheme.h a Δ ↪ B t}

private theorem hosts_at (σ : Cell a) (v : U.G.V) (loc : Coord R A.scheme.h a Δ)
    (x : Cell A.scheme.h) (hx : U.Z.group x = σ) :
    hosts L (L.host (U.station R fit σ v loc).2) x ↔
      (U.result R fit).owner (v, x) = U.station R fit σ v loc := by
  constructor
  · rintro ⟨w, hw⟩
    have he := L.host.injective hw
    have hv := congrArg (U.result R fit).origin he
    rw [(U.result R fit).origin_owner, station_owner] at hv
    change w = v at hv
    subst w
    exact Prod.ext hx he
  · exact fun h => ⟨v, congrArg (fun p => L.host p.2) h⟩

private theorem no_host {v : B (A.scheme.m + t)} (hv : v ∉ Set.range L.host) (x : Cell A.scheme.h) :
    ¬ hosts L v x := fun ⟨_, h⟩ => hv ⟨_, h⟩

variable (T : Attachment A) (M : Template.Meter) (hL : Placed A L locate) (hL' : Placed A L' locate)
  (hn : A.scheme.h - a + 2 < n) (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
  {v z : B (A.scheme.m + t)} {i j : B a}
  (he : Tile.look A a k U.groups n t b.tape v i = Tile.look A a k V.groups n t c.tape z j)

include hL hL' hn hD delayed he in
theorem Board.relocate_eq :
    (relocation T M L).prev v i = (relocation T M L').prev z j := by
  rcases Board.matched hL hL' he with ⟨hv, hz⟩ | ⟨σ, s, q, loc, rfl, rfl, rfl, rfl, e⟩
  · funext k
    simp only [relocation, no_host hv, no_host hz, ite_false]
  · have ha := (e.look.region hn hD delayed).toSurvey.agree (k := 0) (by omega) (Board.start s q)
    have hx (y : B (A.scheme.h - a)) : U.recover (cellIndex a σ) y = V.recover (cellIndex a σ) y := by
      unfold recover
      rw [e.mix]
    funext k
    let y := (Match.rowIndex (A.scheme.h - a) T.k k).1
    let x := U.recover (cellIndex a σ) y
    have hu : U.Z.group x = σ :=
      (cellIndex a).injective ((U.recover_eq (cellIndex a σ) y x).mp rfl).1.symm
    have hv : V.Z.group x = σ := (ha.group x).symm.trans hu
    have eqn : hosts L (L.host (U.station R fit σ s loc).2) x ↔
        hosts L' (L'.host (V.station R fit' σ q loc).2) x := by
      rw [hosts_at _ _ _ _ hu, hosts_at _ _ _ _ hv]
      exact ⟨fun h => ha.owner_here h, fun h => ha.symm.owner_here h⟩
    simp only [relocation, ← hx]
    exact if_congr eqn rfl rfl

include hL hL' hn hD delayed he in
theorem Board.query_eq {g g' : (Child.Graph (A.scheme.m + t) d).obj} (old old' : T.format.obj)
    (hm : Tile.part A (A.resetTarget B' M _ d a) (emitted M L g (parent A t)) v i =
      Tile.part A (A.resetTarget B' M _ d a) (emitted M L' g' (parent A t)) z j) :
    ((query T M L g old).ticketAt v i).2 = ((query T M L' g' old').ticketAt z j).2 := by
  have hl : v ∈ Set.range L.host ↔ z ∈ Set.range L'.host := by
    rcases Board.matched hL hL' he with ⟨hv, hz⟩ | ⟨σ, s, q, loc, _, _, rfl, rfl, _⟩
    · exact iff_of_false hv hz
    · exact iff_of_true ⟨_, rfl⟩ ⟨_, rfl⟩
  have hprev := Board.relocate_eq T M hL hL' hn hD delayed he
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · exact decide_eq_decide.mpr hl
  · exact congrFun (congrArg Prod.snd hm) 0
  · exact funext fun k => congrArg T.tag (congrFun hprev k)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
open Packing
open scoped Classical

variable {F : Type} [Field F] {u a Δ D Y w : ℕ} {W cost : ℝ} [NeZero Y] [NeZero w]

namespace Setup

variable {S : Scheme F} {h : ℕ} {U V : Setup S h u a Δ D Y w W} {R : Rotor F Y w}
  {fit : U.Fits R cost} {fit' : V.Fits R cost} {v : U.G.V} {z : V.G.V}
  {σ : Cell a} {loc : Coord R h a Δ}

private theorem local_sum (x : U.G.V × Cell h → ℝ) :
    push (Prod.swap ∘ (U.result R fit).owner) x (U.station R fit σ v loc).swap =
      ∑ j, if (U.result R fit).owner (v, j) = U.station R fit σ v loc then x (v, j) else 0 := by
  unfold push
  rw [Fintype.sum_prod_type, Fintype.sum_eq_single v]
  · simp
  · intro t ht
    refine Finset.sum_eq_zero fun j _ => ite_eq_right ?_
    intro he
    exact ht (owner_here (Prod.swap_injective he)).2

private theorem Agree.push_eq (g : Agree U V σ v z) (x : U.G.V × Cell h → ℝ)
    (y : V.G.V × Cell h → ℝ) (eq : ∀ j, U.Z.group j = σ → x (v, j) = y (z, j)) :
    push (Prod.swap ∘ (U.result R fit).owner) x (U.station R fit σ v loc).swap =
      push (Prod.swap ∘ (V.result R fit').owner) y (V.station R fit' σ z loc).swap := by
  rw [local_sum, local_sum]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : (U.result R fit).owner (v, j) = U.station R fit σ v loc
  · rw [ite_eq_left hj, ite_eq_left (g.owner_here hj)]
    exact eq j (Setup.owner_here hj).1
  · exact (ite_eq_right hj).trans (ite_eq_right (fun h => hj (g.symm.owner_here h))).symm

private theorem after_past :
    ((U.graph R fit).past (U.station R fit σ v loc).swap : ℝ) =
      push (Prod.swap ∘ (U.result R fit).owner)
        (fun x => (U.G.past x + degree U.G.pair x * u : ℕ)) (U.station R fit σ v loc).swap := by
  change (U.G.carried _ _ : ℝ) = _
  simp only [HostNet.carried, push, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero]

private theorem after_park :
    push (U.graph R fit).park U.L.charge (U.station R fit σ v loc).swap =
      push (Prod.swap ∘ (U.result R fit).owner) (push U.G.park U.L.charge) (U.station R fit σ v loc).swap :=
  (push_comp U.G.park (Prod.swap ∘ (U.result R fit).owner) U.L.charge _).symm

end Setup

namespace Board

variable {A : Template F} {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {k n : ℕ} {b : Board A U k} {c : Board A V k} {v : U.G.V} {z : V.G.V} {σ : Cell a}

theorem Sample.meter (e : Sample b c v z σ n) (hn : A.scheme.h - a + 8 ≤ n)
    (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (M : Template.Meter) (R : Rotor F Y w) (fit : U.Fits R cost) (fit' : V.Fits R cost)
    (loc : Setup.Coord R A.scheme.h a Δ)
    (har : let p := (U.station R fit σ v loc).swap
           let q := (V.station R fit' σ z loc).swap
           (U.graph R fit).tetherLoad p + degree (U.graph R fit).pair p * u =
             (V.graph R fit').tetherLoad q + degree (V.graph R fit').pair q * u) :
    M.read (U.graph R fit) (U.station R fit σ v loc).swap =
      M.read (V.graph R fit') (V.station R fit' σ z loc).swap := by
  have region := e.look.region (show A.scheme.h - a + 2 < n by omega) hD delayed
  have g := region.toSurvey.agree (by omega) (start v z)
  have records := e.record (e.look.widen (Nat.zero_le n) (start v z))
  unfold Template.Meter.read
  dsimp only at har
  rw [har]
  refine congrArg₂ (M.encode _) ?_ ?_
  · rw [Setup.after_park, Setup.after_park]
    apply g.push_eq
    intro j hj
    rw [b.park, c.park, (records j hj).2]
  · apply Nat.cast_injective (R := ℝ)
    rw [Setup.after_past, Setup.after_past]
    apply g.push_eq
    intro j hj
    have hc := records j hj
    have htag : U.post.atBlock (v, j) = V.post.atBlock (z, j) := congrArg A.scheme.decode hc.1
    simp only [← U.post.internal_volume, ← V.post.internal_volume, htag, b.past, c.past, hc.2]

end Board
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k} {v : U.G.V} {z : V.G.V} {σ : Cell a}
  (p : Sample b c v z σ n) (hn : A.scheme.h - a + 8 ≤ n)
  (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap m d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' m d} {L' : V.Layout R fit' B' m d}
  (ha : Ranked L) (hb : Ranked L') (hi : IndexAgrees L L' (path v z) σ v z)
include p hn hD delayed ha hb hi

theorem Sample.corresponds : Corresponds L L' (path v z) σ v z (n - 1) := by
  refine ⟨p.look.region (by omega) hD delayed, by omega, start _ _, ?_, ?_, ha, hb, hi⟩
  · exact fun _ _ hr => p.look.tag (p.look.widen (by omega) hr)
  · ext x
    rw [b.block, c.block]

variable (hu : ∀ t, U.G.diagram.arity t = 0 → ∀ x, Transcript.sample (U.G.diagram.table t) x = 1)
  (hv : ∀ t, V.G.diagram.arity t = 0 → ∀ x, Transcript.sample (V.G.diagram.table t) x = 1)
  (loc : Coord R A.scheme.h a Δ)
include hu hv

theorem Sample.payload : B'.data L (U.station R fit σ v loc) = B'.data L' (V.station R fit' σ z loc) := by
  have h := p.corresponds hn hD delayed ha hb hi
  apply congrArg (canonical B'.ord u cap)
  funext w
  exact h.region.eval (k := 0) (by omega) h.root h.at_root hu hv (L.seat (U.station R fit σ v loc)) (L'.seat (V.station R fit' σ z loc)) w w
    (fun i j he t => congrArg (fun s => w s t) (h.seat he))

variable (M : Template.Meter) {g g' : (Child.Graph m d).obj}
  (hs : B'.Ready L g.1) (ht : B'.Ready L' g'.1)
  (blk : L.block = (cellIndex a).toEmbedding) (blk' : L'.block = (cellIndex a).toEmbedding)
  (parent : B m → B A.scheme.m)
include hs ht blk blk'

theorem Sample.cell :
    Tile.part A (A.resetTarget B' M m d a) (emitted M L g parent) (L.host ((U.station R fit σ v loc)).2) (cellIndex a σ) =
      Tile.part A (A.resetTarget B' M m d a) (emitted M L' g' parent) (L'.host ((V.station R fit' σ z loc)).2) (cellIndex a σ) := by
  have h := p.corresponds hn hD delayed ha hb hi
  have payload := p.payload hn hD delayed ha hb hi hu hv loc
  have tag := h.tag loc g.1 g'.1 payload
  have arity := volume_eq L g L' g' hs ht (U.station R fit σ v loc) (V.station R fit' σ z loc) tag
  have meter := p.meter hn hD delayed M R fit fit' loc arity
  have left := emitted_at M L g parent blk (U.station R fit σ v loc)
  have right := emitted_at M L' g' parent blk' (V.station R fit' σ z loc)
  have he := left.trans ((Prod.ext (Prod.ext tag meter) (h.pointers parent loc)).trans right.symm)
  rw [blk, blk'] at he
  exact he

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Coloring Packing Finset
open scoped Classical

variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  (v : Cell a × q.vertex)

theorem footprint_reset :
    push q.owner (fun t => (G.footprint t : ℝ)) v ≤ ((G.afterReset q)).footprint v.swap := by
  let f := Prod.swap ∘ q.owner
  have he : push q.owner (fun t => (G.footprint t : ℝ)) v =
      push f (fun t => (G.footprint t : ℝ)) v.swap := by
    apply sum_congr rfl
    intro i _
    simp [f]
  have ext : push f (fun t => (G.tetherLoad t : ℝ)) v.swap = ((G.afterReset q)).tetherLoad v.swap := by
    unfold HostNet.tetherLoad
    erw [← exterior_comp, port_load]
  have past : push f (fun t => (G.past t + degree G.pair t * u : ℕ)) v.swap =
      ((G.afterReset q)).past v.swap := by
    change _ = (G.carried f v.swap : ℝ)
    simp only [HostNet.carried, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, push]
  have add : push f (fun t => (G.footprint t : ℝ)) v.swap =
      push f (fun t => (G.past t + degree G.pair t * u : ℕ)) v.swap +
        push f (fun t => (G.tetherLoad t : ℝ)) v.swap := by
    unfold push
    rw [← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split_ifs
    · simp only [HostNet.footprint, Nat.cast_add]; exact add_right_comm _ _ _
    · exact (add_zero _).symm
  rw [he, add, ext, past]
  simp only [HostNet.footprint, Nat.cast_add]
  exact le_add_of_nonneg_right (Nat.cast_nonneg (α := ℝ) _)

def Charged (o : B S.ℓ ≃ B S.ℓ) (unit cost : ℕ) :=
  ∀ t : G.V × Cell h, 0 < G.tetherLoad t + degree G.pair t * u →
    Dense.used (o ((r (p.host t.1)).2 (p.block t.2))).val * unit ≤ cost * G.footprint t

variable {o : B S.ℓ ≃ B S.ℓ} {unit cost : ℕ}

theorem inherited_charge (tag : Charged p o unit cost) (hu : 0 < unit) :
    inherited p q v o * unit ≤ cost * ((G.afterReset q)).footprint v.swap := by
  let c : ℝ := (cost : ℝ) / unit
  have hc : 0 ≤ c := by unfold c; positivity
  have hu' : (0 : ℝ) < unit := Nat.cast_pos.mpr hu
  let mass (t : G.V × Cell h) := c * (G.footprint t : ℝ)
  have hh := inherited_le p q v o mass (fun t => mul_nonneg hc (Nat.cast_nonneg _)) (by
    intro w hw
    let t := G.units.place w
    have ht := tag t (G.arity_active w hw)
    rw [oldLabel, p.vertex_eq]
    change (Dense.used (o ((r (p.host t.1)).2 (p.block t.2))).val : ℝ) ≤
      (cost : ℝ) / unit * G.footprint t
    rw [div_mul_eq_mul_div, le_div_iff₀ hu']
    exact_mod_cast ht)
  have hm : push q.owner mass v ≤ c * ((G.afterReset q)).footprint v.swap := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (footprint_reset q v) hc)
    have ee := push_div q.owner (fun t => (G.footprint t : ℝ)) c⁻¹ v
    simp only [div_inv_eq_mul, mul_comm _ c] at ee
    exact ee.le
  have hh := hh.trans hm
  rw [show c = (cost : ℝ) / unit from rfl, div_mul_eq_mul_div, le_div_iff₀ hu'] at hh
  exact_mod_cast hh

theorem inherited_bound (tag : Charged p o unit cost) (hu : 0 < unit) (b : ℕ)
    (hm : ((G.afterReset q)).mass ≤ L.cap) (hl : 89 * B' ≤ (b : ℝ) * unit) :
    inherited p q v o ≤ cost * (2 ^ L.discount * b) := by
  have hp : ((G.afterReset q)).footprint v.swap ≤ 2 ^ L.discount * b * unit := by
    have hload := (G.reset_load q v.2 v.1).trans hl
    have he := (((G.afterReset q)).footprint_le hm v.swap).trans (mul_le_mul_of_nonneg_left hload (by positivity))
    rw [← mul_assoc] at he
    exact_mod_cast he
  apply Nat.le_of_mul_le_mul_right _ hu
  rw [mul_assoc]
  exact (inherited_charge p q v tag hu).trans (Nat.mul_le_mul_left _ hp)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Book.Ready
open Packing Coloring
open scoped Classical

variable {T F : Type} [Field F] [Fintype F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} {p : S.Posting r G}
  {B' W' : ℝ} {Hcap D : ℕ}
  {q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W' Hcap D}
  {m d h' e cap : ℕ} {b : Book S u e cap}
  {A : Allocation p q (b.scheme m d h')} {nav : B m → B d → B m} (H : b.Ready A nav)
  {unit cost : ℕ}

theorem charged (tag : Charged p b.ord unit cost) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) :
    Charged H.posting (Post.order d e b.d cap) unit (cost + (Post.headerFmt d e b.d).width + overhead S e) := by
  intro w active
  let Q := G.afterReset q
  let W := (Post.headerFmt d e b.d).width + overhead S e
  have hf := Q.active_floor (H.posting.toPresentation.contacts (H.floor hw)) w active
  have hl := H.stored w.swap
  have hi := inherited_charge p q w.swap tag hu
  have hh : W * unit ≤ W * Q.footprint w := Nat.mul_le_mul_left W (hle.trans hf)
  calc
    _ ≤ (W + inherited p q w.swap b.ord) * unit := Nat.mul_le_mul_right _ hl
    _ ≤ W * Q.footprint w + cost * Q.footprint w := by rw [Nat.add_mul]; exact Nat.add_le_add hh hi
    _ = _ := by rw [← Nat.add_mul, Nat.add_comm W, Nat.add_assoc]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Book.Ready
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset

open Packing Coloring
open scoped Classical
variable {T F : Type} [Field F] [Fintype T] {x y : Wire} {L : Fringe x y T} {h u a : ℕ}
  {G : HostNet F L h u} {S : Scheme F} {r : S.format.obj} (p : S.Posting r G)
  {B' W : ℝ} {Hcap D : ℕ}
  (q : ResetResult F a G.N G.src G.dst G.ix G.load u B' W Hcap D)
  {unit cost b : ℕ}

theorem seats_fit (v : Cell a × q.vertex) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) (hb : 89 * B' ≤ (b : ℝ) * unit) :
    Fintype.card (Hidden q v) ≤ b ∧ Fintype.card (Live q v) ≤ b ∧ Fintype.card (Visible p q v) ≤ b := by
  have fit (n : ℕ) (hn : (n : ℝ) * u ≤ 89 * B') : n ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ hu
    have hh : (n : ℝ) * unit ≤ (b : ℝ) * unit :=
      (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hle) (Nat.cast_nonneg _)).trans (hn.trans hb)
    exact_mod_cast hh
  exact ⟨fit _ (hidden_bound q v), fit _ (live_bound p q v hw), fit _ (visible_bound p q v hw)⟩

variable {p q} [Fintype F] {m d h' e cap : ℕ} (t : Book S u e cap)
    (A : Allocation p q (t.scheme m d h')) (nav : B m → B d → B m)

theorem Book.ready
    (sizes : ∀ j, t.len (t.put (p.toPresentation.borderWidth j)) = p.toPresentation.borderWidth j)
    (hop : ∀ (i : q.Survivors) z,
      nav (A.host ((Allocation.endHost (q := q)) i z)) (A.index ((Allocation.endHost (q := q)) i z) ((Allocation.endHost (q := q)) i (!z))) = A.host ((Allocation.endHost (q := q)) i (!z)))
    (hs : q.rule.Simple)
    (hn : ∀ w, G.diagram.arity w = 0 → ∀ z, Transcript.sample (G.diagram.table w) z = 1)
    (tag : Charged p t.ord unit cost) (hu : 0 < unit) (hle : unit ≤ u)
    (hw : ∀ j, u ≤ p.toPresentation.borderWidth j) (hm : (G.afterReset q).mass ≤ L.cap)
    (hb : 89 * B' ≤ (b : ℝ) * unit) (he : b ≤ 2 ^ e)
    (hc : overhead S e + cost * (2 ^ L.discount * b) ≤ cap) : t.Ready A nav where
  sizes := sizes
  hop := hop
  describe v := by
    obtain ⟨hi, hl, _⟩ := seats_fit p q v hu hle hw hb
    exact describe p q v (A.seat v) t.ord hs hn (hi.trans he) (hl.trans he)
  budget v := (Nat.add_le_add_left (inherited_bound p q v tag hu b hm hb) _).trans hc

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring Neighborhood
variable {F : Type} [Field F] (A : Template F) (n : ℕ)

def maskCost := A.format.width + 2 ^ (A.scheme.m) * (100 + ((A.scheme.m) + 2 ^ (((A.scheme.d) + 1) * n))) ^ 50

theorem mask_net (hn : 0 < n) : Circuit F A.format (.vec (A.scheme.m) (coincides (A.scheme.d) n)) (mask A n) (maskCost A n) := by
  have nav : Circuit F A.format (Neighborhood.Rows (A.scheme.m) (A.scheme.d)) A.nav (A.format.width + 2 * (Neighborhood.Rows (A.scheme.m) (A.scheme.d)).width) :=
    Circuit.project (A := A.format) (D := Neighborhood.Rows (A.scheme.m) (A.scheme.d)) (fun z => .inl (z.1, .inl z.2)) (fun _ _ => rfl)
  let t := (A.scheme.m) + 2 ^ (((A.scheme.d) + 1) * n)
  obtain ⟨s, net, hs⟩ := (cheap_walks F (A.scheme.m) (A.scheme.d) n hn).comp (cheap_equal F (Nat.le_add_right ..) (Nat.le_add_left ..))
  refine (nav.comp net).mono ?_
  have hq := Nat.two_pow_pos (((A.scheme.d) + 1) * n)
  have hc : 2 * (2 ^ (A.scheme.m) * (100 + t) ^ 26) ≤ 2 ^ (A.scheme.m) * (100 + t) ^ 50 := calc
    _ = 2 ^ (A.scheme.m) * (2 * (100 + t) ^ 26) := mul_left_comm ..
    _ ≤ 2 ^ (A.scheme.m) * (100 + t) ^ 27 := by rw [pow_succ' (100 + t) 26]; gcongr; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by decide))
  change (Neighborhood.Rows (A.scheme.m) (A.scheme.d)).width + _ + s ≤ 2 ^ (A.scheme.m) * (100 + t) ^ 26 at hs
  change _ ≤ A.format.width + 2 ^ (A.scheme.m) * (100 + t) ^ 50
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)

abbrev gathered := ((pair A k)).pair ((Format.vec (A.scheme.m) (coincides (A.scheme.d) n)).pair (Fmt.groups (A.scheme.m) (A.scheme.d) (D.scheme.h) (Window.Walks n A.scheme.d (row A D.scheme.h k))))
abbrev queries := Format.vec D.scheme.m (.vec (D.scheme.h) (sample A (D.scheme.h) k n t))
def volume := 2 ^ (D.scheme.h) * ((Window.Walks n A.scheme.d (row A D.scheme.h k))).width

def collect (r : ((pair A k)).obj) : (gathered A D k n).obj :=
  (r, mask A n r.1, Window.reads n (packet A (D.scheme.h) k ha r))

def distribute (r : (gathered A D k n).obj) : (queries A D k n t).obj :=
  fun v i =>
    let p := Match.rowIndex (A.scheme.m) t (Fin.cast (congrArg (2^·) hm) v)
    ((A.live r.1.1 p.1, p.2), (r.1.2.1, i), r.2.1 p.1, (r.2.2 p.1).2 i)

def lookupKey (r : ((pair A k)).obj) : (queries A D k n t).obj :=
  fun v i => look A (D.scheme.h) k ha n t r (Fin.cast (congrArg (2^·) hm) v) i

def windowCost (N : ℕ) :=
  100 * (((pair A k)).width + packetCost A (D.scheme.h) k + maskCost A n + (gathered A D k n).width) +
    136 * (queries A D k n t).width + (n + 1) * Window.readCost (A.scheme.m) (A.scheme.d) (volume A D k n) N

variable [Field F]

private theorem distribute_net :
    Circuit F (gathered A D k n) (queries A D k n t) (distribute A D k n t hm)
      ((gathered A D k n).width + 34 * (queries A D k n t).width) := by
  apply Window.Tile.project_const
  rintro ⟨v, i, j⟩
  let p := Match.rowIndex (A.scheme.m) t (Fin.cast (congrArg (2^·) hm) v)
  rcases j with (j|j)|(j|j)|j|j
  · exact .inl ⟨.inl (.inl (.inr (p.1, .inl (.inl j)))), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr t).code p.2 j, fun _ => rfl⟩
  · exact .inl ⟨.inl (.inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr (D.scheme.h)).code i j, fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl (p.1, j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (p.1, .inr (i, j))), fun _ => rfl⟩

theorem window_net {I : Type*} {u N : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (hn : 0 < n) (access : Access F u L ((A.scheme.m) + (A.scheme.d)) (volume A D k n) N)
    (x : I → ((pair A k)).obj)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) :
    Assembly.Computes F u L (pair A k) (queries A D k n t) x (lookupKey A D k n t ha hm ∘ x)
      (fun _ => 1) (windowCost A D k n t N) := by
  have send := Computes.of_map (L := L) (x := x) (Map.circuit hu (packet_net A (D.scheme.h) k ha)) (fun _ => rfl)
  have read := Window.reads_net (r := n) hu access (fun i => packet A (D.scheme.h) k ha (x i)) hr le_rfl
  have first : Circuit F (pair A k) A.format Prod.fst (((pair A k)).width + 2 * A.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have eqs := Computes.of_map (L := L) (x := x) (Map.circuit hu (first.comp (mask_net A n hn))) (fun _ => rfl)
  have copy := Computes.of_map (L := L) (x := x) (Map.circuit hu (Circuit.id F (pair A k))) (fun _ => rfl)
  have all := Computes.pair hu copy (Computes.pair hu eqs (send.comp read))
  have output := Computes.of_map (x := collect A D k n ha ∘ x) (L := L)
    (Map.circuit hu (distribute_net A D k n t hm)) (fun _ => rfl)
  have net := all.comp output
  simp only [one_mul] at net
  refine net.mono ?_
  have hv : A.format.width ≤ ((pair A k)).width := by rw [Format.width_pair A.format]; omega
  unfold windowCost
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)

abbrev vertexFormat := Format.pair .bit (sample A D.scheme.h k n t)

def vertexKey (x : ((pair A k)).obj) (v : B ((A.scheme.m) + t)) : (vertexFormat A D k n t).obj :=
  (A.frozen x.1 (Match.rowIndex (A.scheme.m) t v).1, look A D.scheme.h k ha n t x v 0)

abbrev headers := Format.vec ((A.scheme.m) + t) (Child.Suffix (A.scheme.d) t (D.scheme.d))

def HeaderLocal {I : Type*} (x : I → ((pair A k)).obj) (z : I → (headers A D t).obj) : Prop :=
  ∀ q q' v v', vertexKey A D k n t ha (x q) v = vertexKey A D k n t ha (x q') v' → z q v = z q' v'

abbrev request := Format.pair (Neighborhood.Rows (A.scheme.m) (A.scheme.d)) (.vec ((A.scheme.m) + t) (vertexFormat A D k n t))

private def take (r : (Format.pair (pair A k) (queries A D k n t)).obj) : (request A D k n t).obj :=
  (A.nav r.1.1, fun v =>
    (A.frozen r.1.1 (Match.rowIndex (A.scheme.m) t v).1, r.2 (Fin.cast (congrArg (2^·) hm.symm) v) 0))

def headerWidth := (vertexFormat A D k n t).width + (Child.Suffix (A.scheme.d) t (D.scheme.d)).width

def headerCost (N : ℕ) := 100 * (((pair A k)).width + ((queries A D k n t)).width + (request A D k n t).width) +
  windowCost A D k n t N + 2 ^ ((A.scheme.m) + t) * (1 + headerWidth A D k n t)

variable [Field F]

private theorem take_net :
    Circuit F (.pair (pair A k) (queries A D k n t)) (request A D k n t) (take A D k n t hm)
      ((Format.pair (pair A k) (queries A D k n t)).width + 2 * (request A D k n t).width) := by
  let idx : (request A D k n t).pins → (Format.pair (pair A k) (queries A D k n t)).pins
    | .inl (v, j) => .inl (.inl (.inl (v, .inl j)))
    | .inr (v, .inl j) => .inl (.inl (.inr ((Match.rowIndex (A.scheme.m) t v).1, .inl (.inr j))))
    | .inr (v, .inr j) => .inr (Fin.cast (congrArg (2^·) hm.symm) v, 0, j)
  exact Circuit.project idx (by rintro x (⟨v, j⟩|⟨v, j|j⟩) <;> rfl)

include hm in
theorem header_net {I : Type*} (x : I → (pair A k).obj) (z : I → (headers A D t).obj)
    (h : HeaderLocal A D k n t ha x z)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = headerWidth A D k n t ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → headerWidth A D k n t ≤ u → gate ∈ L →
      Access F u L ((A.scheme.m) + (A.scheme.d)) (volume A D k n) N →
      Assembly.Computes F u L (pair A k) (Child.Input (A.scheme.m) (A.scheme.d) t (D.scheme.d)) x (fun i => (A.nav (x i).1, z i))
        (fun _ => 1) (headerCost A D k n t N) := by
  let U := vertexFormat A D k n t
  let V := Child.Suffix (A.scheme.d) t (D.scheme.d)
  let gateKey (p : I × B ((A.scheme.m) + t)) := vertexKey A D k n t ha (x p.1) p.2
  let val (p : I × B ((A.scheme.m) + t)) := z p.1 p.2
  have hf : Function.FactorsThrough val gateKey := fun _ _ => h _ _ _ _
  let default' : U.obj → V.obj := fun _ => V.code.symm (fun _ => false)
  let f := Function.extend gateKey val default'
  refine ⟨lookup F U V (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, headerWidth, U, V]
  intro u N L hu hw hg access
  have one : Map F u L U V f (1 + headerWidth A D k n t) := by
    rw [headerWidth, ← add_assoc]
    exact Kernel.lookup hw hg
  have first := window_net A D k n t ha hm hu hn access x hr
  have cp := Computes.of_map (x := x) (L := L) (Map.circuit hu (Circuit.id F (pair A k))) (fun _ => rfl)
  let y (i : I) : (request A D k n t).obj := (A.nav (x i).1, vertexKey A D k n t ha (x i))
  have prep := (Computes.pair hu cp first).comp (Computes.of_map (y := y)
    (Map.circuit hu (take_net A D k n t hm)) (fun _ => rfl))
  have gate := (Map.circuit hu (Circuit.id F (Neighborhood.Rows (A.scheme.m) (A.scheme.d)))).par
    (Map.vec _ (fun _ : B ((A.scheme.m) + t) => one))
  have fields (i : I) : Prod.map id (fun x v => f (x v)) (y i) = (A.nav (x i).1, z i) :=
    Prod.ext rfl (funext fun v => hf.extend_apply default' (i, v))
  have end' := Computes.of_map (x := y) gate fields
  have net := prep.comp end'
  simp only [one_mul] at net
  refine net.mono ?_
  have hv : (Neighborhood.Rows (A.scheme.m) (A.scheme.d)).width ≤ (request A D k n t).width := by
    rw [Format.width_pair]; exact Nat.le_add_right ..
  rw [Format.width_pair (pair A k) (queries A D k n t), headerCost]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
open scoped Classical
variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
variable {I : Type*} (x : I → (pair A k).obj) (y : I → (whole A D).obj)

def Local : Prop :=
  ∀ q q' v v' i i',
    lookupKey A D k n t ha hm (x q) v i = lookupKey A D k n t ha hm (x q') v' i' →
    part A D (y q) v i = part A D (y q') v' i'

def printWidth := ((sample A D.scheme.h k n t)).width + ((output A D)).width
def printCost (N H : ℕ) := 20 * ((pair A k)).width + H + windowCost A D k n t N +
  2 ^ (D.scheme.m) * (2 ^ (D.scheme.h) * (1 + printWidth A D k n t)) + 4 * assembleCost A D

private theorem depends (h : Local A D k n t ha hm x y) :
    ∃ f : ((sample A D.scheme.h k n t)).obj → ((output A D)).obj, ∀ q v i, f (lookupKey A D k n t ha hm (x q) v i) = part A D (y q) v i := by
  have hx (z : ((sample A D.scheme.h k n t)).obj) : ∃ o : ((output A D)).obj,
      ∀ q v i, lookupKey A D k n t ha hm (x q) v i = z → o = part A D (y q) v i := by
    by_cases hs : ∃ q v i, lookupKey A D k n t ha hm (x q) v i = z
    · obtain ⟨q, v, i, hq⟩ := hs
      exact ⟨part A D (y q) v i, fun q' v' i' ht => h _ _ _ _ _ _ (hq.trans ht.symm)⟩
    · exact ⟨((output A D)).code.symm (fun _ => false), fun q v i he => (hs ⟨q, v, i, he⟩).elim⟩
  choose f hf using hx
  exact ⟨f, fun q v i => hf _ _ _ _ rfl⟩

theorem print_net [Field F] (h : Local A D k n t ha hm x y)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = printWidth A D k n t ∧
      ∀ {u N H : ℕ} {L : Set (Table F)}, 3 ≤ u → printWidth A D k n t ≤ u → gate ∈ L →
      Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Assembly.Computes F u L (pair A k) (graph D) x (fun i => header D (y i).1) (fun _ => 1) H →
      Assembly.Computes F u L (pair A k) (whole A D) x y (fun _ => 1) (printCost A D k n t N H) := by
  obtain ⟨f, hf⟩ := depends A D k n t ha hm x y h
  refine ⟨lookup F (sample A D.scheme.h k n t) (output A D) (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, printWidth]
  intro u N H L hu hw hg access heads
  have one : Map F u L (sample A D.scheme.h k n t) (output A D) f (1 + printWidth A D k n t) :=
    by rw [printWidth, ← add_assoc]; exact Kernel.lookup hw hg
  have rows := Map.vec _ (fun _ : B (D.scheme.m) => Map.vec _ (fun _ : B (D.scheme.h) => one))
  have fields : Assembly.Computes F u L (queries A D k n t) (body A D) (lookupKey A D k n t ha hm ∘ x)
      (fun i => part A D (y i)) (fun _ => 1) (2 ^ (D.scheme.m) * (2 ^ (D.scheme.h) * (1 + printWidth A D k n t))) := by
    refine Computes.of_map rows ?_
    intro q; funext v i; exact hf q v i
  have area := window_net A D k n t ha hm hu hn access x hr
  have all := Computes.pair hu heads (area.comp fields)
  have net := all.comp (Computes.of_map (y := y) (Map.circuit hu (assemble_net A D))
    (fun i => assemble_part A D (y i)))
  simp only [one_mul] at net
  exact net.mono (by unfold printCost; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile

open Coloring
open scoped Classical
variable {F : Type} (A D : Template F) (T : Attachment A) (k n t slots : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
variable {I : Type*} (x : I → (pair A k).obj) (qs : I → Attachment.Query T D slots 0)

def QueryLocal : Prop :=
  ∀ q q' v v' i i',
    lookupKey A D k n t ha hm (x q) v i = lookupKey A D k n t ha hm (x q') v' i' →
    ((qs q).ticketAt v i).2 = ((qs q').ticketAt v' i').2

def queryWidth := ((sample A D.scheme.h k n t)).width + ((Format.pair Format.bit (T.orders D slots 0))).width
def queryCost (N H : ℕ) :=
  4 * T.format.width + 20 * ((pair A k)).width + H + windowCost A D k n t N +
    2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + queryWidth A D T k n t slots))

private theorem ticket (h : QueryLocal A D T k n t slots ha hm x qs) :
    ∃ f : ((sample A D.scheme.h k n t)).obj → ((Format.pair Format.bit (T.orders D slots 0))).obj,
      ∀ q v i, f (lookupKey A D k n t ha hm (x q) v i) = ((qs q).ticketAt v i).2 := by
  have hx (z : ((sample A D.scheme.h k n t)).obj) : ∃ o : ((Format.pair Format.bit (T.orders D slots 0))).obj,
      ∀ q v i, lookupKey A D k n t ha hm (x q) v i = z → o = ((qs q).ticketAt v i).2 := by
    by_cases hs : ∃ q v i, lookupKey A D k n t ha hm (x q) v i = z
    · obtain ⟨q, v, i, hq⟩ := hs
      exact ⟨_, fun q' v' i' ht => h q q' v v' i i' (hq.trans ht.symm)⟩
    · exact ⟨((Format.pair Format.bit (T.orders D slots 0))).code.symm (fun _ => false), fun q v i he => (hs ⟨q, v, i, he⟩).elim⟩
  choose f hf using hx
  exact ⟨f, fun q v i => hf _ _ _ _ rfl⟩

theorem query_net [Field F] (h : QueryLocal A D T k n t slots ha hm x qs)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = queryWidth A D T k n t slots ∧
      ∀ {u N H : ℕ} {L : Set (Table F)}, 3 ≤ u → queryWidth A D T k n t slots ≤ u → gate ∈ L →
      Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Assembly.Computes F u L (pair A k) D.format x (fun i => (qs i).fresh) (fun _ => 1) H →
      Assembly.Computes F u L (T.format.pair (pair A k)) (T.Requests D slots 0)
        (fun i => ((qs i).old, x i)) (fun i => (qs i).requests) (fun _ => 1)
        (queryCost A D T k n t slots N H) := by
  obtain ⟨f, hf⟩ := ticket A D T k n t slots ha hm x qs h
  refine ⟨lookup F (sample A D.scheme.h k n t) (Format.pair Format.bit (T.orders D slots 0)) (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, queryWidth]
  intro u N H L hu hw hg access fresh
  have one : Map F u L (sample A D.scheme.h k n t) (Format.pair Format.bit (T.orders D slots 0)) f (1 + queryWidth A D T k n t slots) :=
    by rw [queryWidth, ← add_assoc]; exact Kernel.lookup hw hg
  have rows := Map.vec _ (fun _ : B D.scheme.m => Map.vec _ (fun _ : B D.scheme.h => one))
  have data : Assembly.Computes F u L (queries A D k n t) (.vec D.scheme.m (.vec D.scheme.h (Format.pair Format.bit (T.orders D slots 0))))
      (lookupKey A D k n t ha hm ∘ x) (fun i v j => ((qs i).ticketAt v j).2) (fun _ => 1)
      (2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + queryWidth A D T k n t slots))) := by
    refine Computes.of_map rows ?_
    intro i; funext v j; exact hf i v j
  have area := window_net A D k n t ha hm hu hn access x hr
  have keep := Computes.of_map (x := fun i => (qs i).old) (L := L) (Map.circuit hu (Circuit.id F T.format))
    (fun _ => rfl)
  have all := keep.par (Computes.pair hu fresh (area.comp data))
  simp only [one_mul] at all
  exact all.mono (by unfold queryCost; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {g g' : (Child.Graph (A.scheme.m + t) d).obj}
  {locate : Coord R A.scheme.h a Δ ↪ B t}
  (M : Template.Meter)

theorem part_eq (hn : A.scheme.h - a + 8 ≤ n) (hD : 0 < D)
    (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (hp : Placed A L locate) (hq : Placed A L' locate) (ha : Ranked L) (hb : Ranked L')
    (hi : ∀ v z σ, Sample b c v z σ n → IndexAgrees L L' (path v z) σ v z)
    (hu : ∀ t, U.G.diagram.arity t = 0 → ∀ x, Transcript.sample (U.G.diagram.table t) x = 1)
    (hv : ∀ t, V.G.diagram.arity t = 0 → ∀ x, Transcript.sample (V.G.diagram.table t) x = 1)
    (hs : B'.Ready L g.1) (ht : B'.Ready L' g'.1)
    {i j : B (A.scheme.m + t)} {x y : B a}
    (he : Tile.look A a k U.groups n t b.tape i x = Tile.look A a k V.groups n t c.tape j y) :
    Tile.part A (A.resetTarget B' M (A.scheme.m + t) d a) (emitted M L g (parent A t)) i x =
      Tile.part A (A.resetTarget B' M (A.scheme.m + t) d a) (emitted M L' g' (parent A t)) j y := by
  rcases matched hp hq he with ⟨hl, hr⟩|⟨σ, v, z, loc, rfl, rfl, rfl, rfl, h⟩
  · exact (emitted_vacant M L g (parent A t) hl x).trans (emitted_vacant M L' g' (parent A t) hr y).symm
  · exact h.cell hn hD delayed ha hb (hi v z σ h) hu hv loc M hs ht hp.block hq.block (parent A t)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {locate : Coord R A.scheme.h a Δ ↪ B t}
  (M : Template.Meter)

theorem vertex_eq (hp : Placed A L locate) (hq : Placed A L' locate)
    (f g : B (A.scheme.m + t) → (Child.Suffix A.scheme.d t d).obj)
    (idle : ∀ i j, i ∉ Set.range L.host → j ∉ Set.range L'.host →
      (Match.rowIndex _ t i).2 = (Match.rowIndex _ t j).2 → f i = g j)
    (active : ∀ v z σ loc, Preview b.read c.read (path v z) n → (U.G.frozen v ↔ V.G.frozen z) →
      f (L.host (U.station R fit σ v loc).2) = g (L'.host (V.station R fit' σ z loc).2))
    {i j : B (A.scheme.m + t)}
    (he : Tile.vertexKey A (A.resetTarget B' M (A.scheme.m + t) d a) k n t U.groups b.tape i = Tile.vertexKey A (A.resetTarget B' M (A.scheme.m + t) d a) k n t V.groups c.tape j) :
    f i = g j := by
  obtain ⟨hf, hl⟩ := Prod.mk.inj he
  change Tile.look A a k U.groups n t b.tape i 0 = Tile.look A a k V.groups n t c.tape j 0 at hl
  rcases matched hp hq hl with ⟨hs, ht⟩ | ⟨σ, v, z, loc, _, _, rfl, rfl, h⟩
  · exact idle _ _ hs ht (congrArg (fun x => x.1.2) hl)
  apply active v z σ loc h.look.preview
  rw [← b.frozen, ← c.frozen]
  simp only [hp.host, hq.host, Equiv.apply_symm_apply] at hf
  rw [hf]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {I : Type*} (U : I → Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : ∀ i, (U i).Fits R cost) (boards : ∀ i, Board A (U i) k)
  {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter) (ha : a ≤ A.scheme.h)

structure Selection where
  layout : ∀ i, (U i).Layout R (fit i) b ((A.scheme.m + ((Child.extra R Δ (A.scheme.h - a))))) ((Child.width D Y A.full))
  graph : I → (Child.Graph ((A.scheme.m + ((Child.extra R Δ (A.scheme.h - a))))) ((Child.width D Y A.full))).obj
  address : Coord R A.scheme.h a Δ ↪ B ((Child.extra R Δ (A.scheme.h - a)))
  placed : ∀ i, Placed A (layout i) address
  ranked : ∀ i, Ranked (layout i)
  agree : ∀ i j v z σ, Board.Sample (boards i) (boards j) v z σ ((A.scheme.h - a + 8)) →
    IndexAgrees (layout i) (layout j) (Board.path v z) σ v z
  describes : ∀ i, Child.Describes (m := ((A.scheme.m + ((Child.extra R Δ (A.scheme.h - a)))))) (d := ((Child.width D Y A.full))) A.full
    ((U i).graph R (fit i)) (layout i).host (layout i).index (graph i)
  headers : I → (Tile.headers A ((A.reset R Δ D a b M)) ((Child.extra R Δ (A.scheme.h - a)))).obj
  control : Tile.HeaderLocal A ((A.reset R Δ D a b M)) k ((A.scheme.h - a + 8)) ((Child.extra R Δ (A.scheme.h - a))) ha (fun i => (boards i).tape) headers
  build : ∀ i, Child.build A.scheme.m A.scheme.d ((Child.extra R Δ (A.scheme.h - a))) ((Child.width D Y A.full)) (A.nav (boards i).tape.1, headers i) = graph i

namespace Selection
variable {U R fit boards b M ha} (s : Selection U R fit boards b M ha)

abbrev output (i : I) : (Tile.whole A ((A.reset R Δ D a b M))).obj :=
  emitted M (s.layout i) (s.graph i) (parent A ((Child.extra R Δ (A.scheme.h - a))))

theorem fields (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (neutral : ∀ i v, (U i).G.diagram.arity v = 0 → ∀ x, Transcript.sample ((U i).G.diagram.table v) x = 1)
    (ready : ∀ i, b.Ready (s.layout i) (s.graph i).1) :
    Tile.Local A ((A.reset R Δ D a b M)) k ((A.scheme.h - a + 8)) ((Child.extra R Δ (A.scheme.h - a))) ha rfl (fun i => (boards i).tape) s.output := by
  intro i j _ _ _ _ eq
  exact Board.part_eq M le_rfl hD delayed (s.placed i) (s.placed j) (s.ranked i) (s.ranked j)
    (s.agree i j) (neutral i) (neutral j) (ready i) (ready j) eq

end Selection
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {I : Type*} (U : I → Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : ∀ i, (U i).Fits R cost) (boards : ∀ i, Board A (U i) k)
  {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter) (ha : a ≤ A.scheme.h)

def select (room : ∀ i, (U i).Room R (fit i) (((A.reset R Δ D a b M))).scheme) :
    Selection U R fit boards b M ha := by
  let idx i := (U i).index R (fit i) A.full
  let hd i := (U i).desc R (fit i) A.full
  let L i := (U i).arrange R (fit i) b (idx i) (room i)
  have place i := (U i).arrange_placed R (fit i) b (idx i) (room i)
  refine ⟨L, fun i => Child.build _ _ _ _ (A.nav (boards i).tape.1, hd i),
    Child.code R Δ (A.scheme.h - a), place, fun i => (U i).arrange_ranked R (fit i) b (idx i) (room i),
    ?_, fun i => (U i).describes R (fit i) (boards i), hd, ?_, fun _ => rfl⟩
  · intro i j v z σ h v' z' hr loc loc'
    apply h.look.preview.idx_match R (fit i) (fit j) (k := 0) (by omega)
    · rw [station_parts, station_parts]
      exact Board.start v z
    · rw [station_parts, station_parts]
    · rw [station_parts, station_parts]
      exact h.look.widen (by omega) hr
    · rw [station_parts, station_parts]
  · intro i j x y h
    apply Board.vertex_eq M (place i) (place j) (hd i) (hd j) _ _ h
    · intro v z hv hz he
      unfold hd
      rw [desc_vacant _ _ _ _ _ hv, desc_vacant _ _ _ _ _ hz, he]
    · intro v z σ loc p frozen
      change hd i ((U i).host R (fit i) _) = hd j ((U j).host R (fit j) _)
      unfold hd
      refine ((U i).desc_live R (fit i) A.full _).trans (Eq.trans ?_ ((U j).desc_live R (fit j) A.full _).symm)
      apply p.suffix_eq R (fit i) (fit j) (k := 0) (by omega)
      · rw [station_parts, station_parts]
        exact Board.start v z
      · rw [station_parts, station_parts]
      · change (U i).G.frozen (((U i).result R (fit i)).origin _) ↔
          (U j).G.frozen (((U j).result R (fit j)).origin _)
        rw [station_owner, station_owner]
        exact frozen

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} [Field F]

private theorem build_net {m d t l j u : ℕ} {L : Set (Table F)} (hm : j = m + t) (hu : 3 ≤ u) :
    Map F u L (Child.Input m d t l) (Child.Graph j l)
      (fun x => cast (congrArg (fun i => (Child.Graph i l).obj) hm.symm) (Child.build m d t l x))
      (4 * Child.buildCost m d t l) := by
  subst j
  exact Map.circuit hu (Child.build_net F m d t l)

variable (A D : Template F) (k n t : ℕ) (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)

theorem writer_net {I : Type*} (x : I → (pair A k).obj) (y : I → (whole A D).obj)
    (z : I → (headers A D t).obj) (fields : Local A D k n t ha hm x y)
    (control : HeaderLocal A D k n t ha x z)
    (build : ∀ i, cast (congrArg (fun v => (Child.Graph v (D.scheme.d)).obj) hm.symm)
      (Child.build (A.scheme.m) (A.scheme.d) t (D.scheme.d) (A.nav (x i).1, z i)) = header D (y i).1)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ f g : Table F, Processor.arity f = printWidth A D k n t ∧ Processor.arity g = headerWidth A D k n t ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → printWidth A D k n t ≤ u → headerWidth A D k n t ≤ u →
      f ∈ L → g ∈ L → Access F u L ((A.scheme.m) + (A.scheme.d)) (volume A D k n) N →
      Assembly.Computes F u L (pair A k) (whole A D) x y (fun _ => 1)
        (printCost A D k n t N (headerCost A D k n t N + 4 * Child.buildCost (A.scheme.m) (A.scheme.d) t (D.scheme.d))) := by
  obtain ⟨f, hf, body⟩ := print_net A D k n t ha hm x y fields hr hn
  obtain ⟨g, hg, head⟩ := header_net A D k n t ha hm x z control hr hn
  refine ⟨f, g, hf, hg, ?_⟩
  intro u N L hu hp hq h₁ h₂ access
  have next := (head hu hq h₂ access).comp (Computes.of_map
    (y := fun i => header D (y i).1) (build_net (L:=L) hm hu) build)
  simp only [one_mul] at next
  exact body hu hp h₁ access next

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} (A D : Template F) (T : Attachment A) (k n t slots : ℕ)
  (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)

def attachedWidth :=
  max (max (printWidth A D k n t) (headerWidth A D k n t)) (queryWidth A D T k n t slots)

def attachedCost (N : ℕ) :=
  queryCost A D T k n t slots N
    (printCost A D k n t N (headerCost A D k n t N +
      4 * Child.buildCost A.scheme.m A.scheme.d t D.scheme.d) +
      4 * ((whole A D).width + 2 * D.format.width))

theorem attached_net [Field F] {I : Type*} (x : I → (pair A k).obj)
    (qs : I → Attachment.Query T D slots 0) (z : I → (headers A D t).obj)
    (hloc : Local A D k n t ha hm x (fun i => ((qs i).fresh, (qs i).M.commands)))
    (hheader : HeaderLocal A D k n t ha x z)
    (hbuild : ∀ i, cast (congrArg (fun v => (Child.Graph v D.scheme.d).obj) hm.symm)
      (Child.build A.scheme.m A.scheme.d t D.scheme.d (A.nav (x i).1, z i)) = header D (qs i).fresh)
    (hquery : QueryLocal A D T k n t slots ha hm x qs)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gates : Finset (Table F), gates.card ≤ 3 ∧
      (∀ f ∈ gates, Processor.arity f ≤ attachedWidth A D T k n t slots) ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → attachedWidth A D T k n t slots ≤ u →
      (∀ f ∈ gates, f ∈ L) → Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Assembly.Computes F u L (T.format.pair (pair A k)) (T.Requests D slots 0)
        (fun i => ((qs i).old, x i)) (fun i => (qs i).requests) (fun _ => 1)
        (attachedCost A D T k n t slots N) := by
  let y (i : I) : (whole A D).obj := ((qs i).fresh, (qs i).M.commands)
  obtain ⟨f, g, hf, hg, write⟩ := writer_net A D k n t ha hm x y z hloc hheader hbuild hr hn
  obtain ⟨e, he, run⟩ := query_net A D T k n t slots ha hm x qs hquery hr hn
  refine ⟨{f, g, e}, Finset.card_le_three, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton]
    rintro _ (rfl|rfl|rfl) <;> unfold attachedWidth <;> omega
  intro u N L hu hw hl access
  unfold attachedWidth at hw
  have h := write hu (by omega) (by omega) (hl f (by simp)) (hl g (by simp)) access
  have proj : Circuit F (whole A D) D.format Prod.fst ((whole A D).width + 2 * D.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have fresh := h.comp (Computes.of_map (y := fun i => (qs i).fresh) (Map.circuit hu proj)
    (fun _ => rfl))
  simp only [one_mul] at fresh
  exact run hu (by omega) (hl e (by simp)) access fresh

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end
end
