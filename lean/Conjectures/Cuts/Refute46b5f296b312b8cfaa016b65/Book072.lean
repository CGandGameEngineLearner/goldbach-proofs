import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book063
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book069
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} (S : Scheme F) (r : S.format.obj)

def partner (s : S.Span) := if S.width r s = 0 then s else (S.peer r s).getD s

theorem partner_edge {s v : S.Span} (h : S.peer r s = some v) (hw : 0 < S.width r s) :
    partner S r s = v := by simp [partner, h, hw.ne']

theorem partner_cases (s : S.Span) : partner S r s = s ∨
    (S.peer r s = some (partner S r s) ∧ 0 < S.width r s) := by
  by_cases h : S.width r s = 0
  · exact .inl (ite_eq_left h)
  cases hs : S.peer r s with
  | none => simp [partner, h, hs]
  | some v => exact .inr ⟨by simp [partner, h, hs], Nat.pos_of_ne_zero h⟩

theorem partner_width (ok : S.Proper r) (s : S.Span) : S.width r (partner S r s) = S.width r s := by
  rcases partner_cases S r s with h|⟨h, _⟩
  · rw [h]
  · exact (ok _ _ h).2.1.symm

theorem partner_inv (ok : S.Proper r) : Function.Involutive (partner S r) := by
  intro s
  rcases partner_cases S r s with h|⟨h, hp⟩
  · rw [h, h]
  · exact partner_edge _ _ (ok _ _ h).1 ((partner_width S r ok s).symm ▸ hp)

theorem partner_live (ok : S.Proper r) (s : S.Span) (h : Active S r s.1) :
    Active S r (partner S r s).1 := by
  rcases partner_cases S r s with he|⟨_, hp⟩
  · rwa [he]
  · exact ⟨(partner S r s).2, 0, (partner_width S r ok s).symm ▸ hp⟩

theorem partner_chunk (ok : S.Proper r) (t : ℕ) (s : S.Span) :
    chunk S r t (partner S r s) = chunk S r t s := by
  have hi : Active S r (partner S r s).1 ↔ Active S r s.1 :=
    ⟨fun h => by simpa only [partner_inv S r ok s] using partner_live S r ok _ h, partner_live S r ok s⟩
  simp only [chunk, hi]

variable (t : ℕ) {w z : ℕ}

def Lengths (a : SpanPlan.Entries S.m w z S.spanRows) : Prop :=
  ∀ s, (a s.1.1 (S.spanIndex s)).2.1.val = chunk S r t s

def endpoint (a : SpanPlan.Entries S.m w z S.spanRows) (s : S.Span) :=
  (Match.rowIndex S.m z).symm (s.1.1, (a s.1.1 (S.spanIndex s)).1)

structure Inner (peer : B (S.m + z) → B (S.m + z)) (send take : SpanPlan.Entries S.m w z S.spanRows) : Prop where
  bij : Function.Bijective peer
  lengths : Lengths S r t send
  paired : ∀ s, send s.1.1 (S.spanIndex s) =
    ((take s.1.1 (S.spanIndex s)).1, (take s.1.1 (S.spanIndex s)).2.1, S.spanIndex (partner S r s))
  order : ∀ s, (take s.1.1 (S.spanIndex s)).2.2 = S.spanIndex s
  contacts : ∀ s, 0 < chunk S r t s → peer (endpoint S send s) = endpoint S take (partner S r s)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Inner
open Coloring

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t w z : ℕ}
  {peer : B (S.m + z) → B (S.m + z)} {send take : SpanPlan.Entries S.m w z S.spanRows}
  (h : Inner S r t peer send take) (ok : S.Proper r)

abbrev src (S : Scheme F) (z : ℕ) := Match.rowIndex S.m z
def dst := (Equiv.ofBijective peer h.bij).trans (src S z)

include h
theorem target_lengths : Lengths S r t take := by
  intro s
  have hh := h.lengths s
  rwa [h.paired] at hh

theorem send_order (s : S.Span) :
    (send s.1.1 (S.spanIndex s)).2.2 = S.spanIndex (partner S r s) := by rw [h.paired]

theorem taken (s : S.Span) (hs : 0 < chunk S r t s) :
    h.dst (endpoint S send s) =
      ((partner S r s).1.1, (take (partner S r s).1.1 (S.spanIndex (partner S r s))).1) := by
  change src S z (peer (endpoint S send s)) = _
  rw [h.contacts s hs]
  exact (src S z).apply_symm_apply _

theorem target_unique (v : B S.m) : SpanPlan.Unique (SpanPlan.offsets (take v)) := by
  have key (i : B S.spanRows) : (take v i).2.2 = i := by
    simpa only [Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan] using h.order (S.hostSpan (v, i))
  intro i j _ _ _ he
  exact (key i).symm.trans (he.trans (key j))

omit h in
private theorem source_endpoint (e : B (S.m + z)) (i : B S.spanRows)
    (hi : SpanPlan.port (((SpanPlan.offsets ∘ send)) (src S z e).1) i = (src S z e).2) :
    endpoint S send (S.hostSpan ((src S z e).1, i)) = e := by
  simp only [endpoint, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
  change (send _ _).1 = _ at hi
  rw [hi]
  exact (src S z).symm_apply_apply _

theorem is_pair {e : B (S.m + z)} {i j : B S.spanRows} (q : SpanPlan.Paired le_rfl (Equiv.toEmbedding (src S z)) (Equiv.toEmbedding (dst h)) ((SpanPlan.offsets ∘ send)) ((SpanPlan.offsets ∘ take)) e i j) :
    partner S r (S.hostSpan ((src S z e).1, i)) = S.hostSpan ((h.dst e).1, j) := by
  let s := S.hostSpan ((src S z e).1, i)
  have hp : 0 < chunk S r t s := by
    rw [← h.lengths s, S.spanIndex_hostSpan]
    exact q.left
  have he := h.taken s hp
  rw [source_endpoint (send := send) e i q.source] at he
  let v := S.hostSpan ((h.dst e).1, j)
  have ho : S.spanIndex (partner S r s) = S.spanIndex v := by
    rw [← h.send_order, ← h.order v]
    simp only [s, v, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
    exact q.order
  exact S.hostSpan.symm.injective (Prod.ext (congrArg Prod.fst he).symm ho)

include ok
theorem source_unique (v : B S.m) : SpanPlan.Unique (SpanPlan.offsets (send v)) := by
  intro i j hi hj hc ho
  let s := S.hostSpan (v, i)
  let u := S.hostSpan (v, j)
  have hs : 0 < chunk S r t s := by rw [← h.lengths s, S.spanIndex_hostSpan]; exact hi
  have hu : 0 < chunk S r t u := by rw [← h.lengths u, S.spanIndex_hostSpan]; exact hj
  have hh : endpoint S send s = endpoint S send u := by
    simp only [endpoint, s, u, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
    exact congrArg (fun a => (src S z).symm (v, a)) hc
  have ha := (h.taken s hs).symm.trans ((congrArg h.dst hh).trans (h.taken u hu))
  have hb : S.spanIndex (partner S r s) = S.spanIndex (partner S r u) := by
    rw [← h.send_order, ← h.send_order]
    simp only [s, u, Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan]
    exact ho
  have hv : (partner S r s).1.1 = (partner S r u).1.1 := by
    have eq := congrArg Prod.fst ha
    exact eq
  have eq : partner S r s = partner S r u :=
    S.hostSpan.symm.injective (Prod.ext hv hb)
  exact congrArg Prod.snd (S.hostSpan.injective ((partner_inv S r ok).injective eq))

theorem matched : SpanPlan.Match le_rfl (Equiv.toEmbedding (src S z)) (Equiv.toEmbedding (dst h)) ((SpanPlan.offsets ∘ send)) ((SpanPlan.offsets ∘ take)) := by
  intro e o
  let x := SpanPlan.offsets (send (src S z e).1)
  let y := SpanPlan.offsets (take (h.dst e).1)
  change SpanPlan.amount x (src S z e).2 o = SpanPlan.amount y (h.dst e).2 o
  have equal (s : S.Span) (hs : 0 < chunk S r t s)
      (he : endpoint S send s = e) (ho : S.spanIndex (partner S r s) = o) :
      SpanPlan.amount x (src S z e).2 o = SpanPlan.amount y (h.dst e).2 o := by
    have hv := h.taken s hs
    rw [he] at hv
    have hu : src S z e = (s.1.1, (send s.1.1 (S.spanIndex s)).1) := by
      rw [← he]; exact (src S z).apply_symm_apply _
    let a := partner S r s
    have A₁ := SpanPlan.amount_at _ (h.source_unique ok s.1.1) (S.spanIndex s) (hs.trans_eq (h.lengths s).symm)
    have A₂ := SpanPlan.amount_at _ (h.target_unique a.1.1) (S.spanIndex a)
      ((hs.trans_eq (partner_chunk S r ok t s).symm).trans_eq (h.target_lengths a).symm)
    unfold x y
    rw [hu, hv, ← ho]
    simp only [SpanPlan.port, SpanPlan.pos, SpanPlan.len, SpanPlan.offsets] at A₁ A₂
    rw [h.send_order s, h.lengths s] at A₁
    rw [h.order a, h.target_lengths a, partner_chunk S r ok] at A₂
    exact A₁.trans A₂.symm
  by_cases hs : 0 < SpanPlan.amount x (src S z e).2 o
  · obtain ⟨i, hi, hc, ho⟩ := SpanPlan.amount_pos _ _ _ hs
    let s := S.hostSpan ((src S z e).1, i)
    exact equal s (by rw [← h.lengths s, S.spanIndex_hostSpan]; exact hi)
      (source_endpoint (send := send) _ _ hc) (by rw [← h.send_order, S.spanIndex_hostSpan]; exact ho)
  by_cases ht : 0 < SpanPlan.amount y (h.dst e).2 o
  · obtain ⟨i, hi, hc, ho⟩ := SpanPlan.amount_pos _ _ _ ht
    let u := S.hostSpan ((h.dst e).1, i)
    let s := partner S r u
    have hp : 0 < chunk S r t s := by
      rw [partner_chunk S r ok, ← h.target_lengths u, S.spanIndex_hostSpan]
      exact hi
    have hv : partner S r s = u := partner_inv S r ok u
    apply equal s hp
    · apply h.dst.injective
      rw [h.taken s hp, hv, S.spanIndex_hostSpan]
      exact Prod.ext rfl hc
    · rw [hv, ← h.order u, S.spanIndex_hostSpan]
      exact ho
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Inner
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t V : ℕ}

def segment (i : Data S r t) : S.Span := (i.1.val, i.2.1)

def mate (ok : S.Proper r) (i : Data S r t) : Data S r t :=
  let u := partner S r (segment i)
  (⟨u.1, partner_live _ _ ok _ i.1.property⟩, u.2, i.2.2)

theorem data_ext {a b : Data S r t} (hs : segment a = segment b) (hi : a.2.2 = b.2.2) : a = b :=
  Prod.ext (Subtype.ext (congrArg Prod.fst hs)) (Prod.ext (congrArg Prod.snd hs) hi)

theorem mate_inv (ok : S.Proper r) : Function.Involutive (mate (t := t) ok) :=
  fun i => data_ext (partner_inv S r ok (segment i)) rfl

variable (h : Fits S r V t) (ok : S.Proper r)

theorem mate_join (i j : S.Pin r) (e : S.Joins r i j) : mate ok (pin S r h i) = pin S r h j :=
  data_ext (partner_edge S r e.1 (Nat.zero_lt_of_lt i.2.isLt)) (Fin.ext e.2)

theorem mate_iff (a : S.Pin r → Bool) :
    (∀ i, store S r h a (slot S r h i) = store S r h a (slot S r h (mate ok i))) ↔
      ∀ i j, S.Joins r i j → a i = a j := by
  constructor
  · intro eq i j he
    have e := eq (pin S r h i)
    rw [mate_join h ok i j he] at e
    exact (read_store S r h a i).symm.trans (e.trans (read_store S r h a j))
  · intro eq i
    by_cases hi : i ∈ Set.range (pin S r h)
    · obtain ⟨p, rfl⟩ := hi
      rcases partner_cases S r p.1 with he|⟨he, _⟩
      · rw [show mate ok (pin S r h p) = pin S r h p from data_ext he rfl]
      · let q : S.Pin r := ⟨partner S r p.1, p.2.cast (partner_width S r ok p.1).symm⟩
        have e : S.Joins r p q := ⟨he, rfl⟩
        rw [mate_join h ok p q e]
        exact (read_store S r h a p).trans ((eq p q e).trans (read_store S r h a q).symm)
    · have le : S.width r (segment i) ≤ i.2.2.val := le_of_not_gt (mt (pin_range S r h i).mpr hi)
      have le' : S.width r (partner S r (segment i)) ≤ i.2.2.val := (partner_width S r ok _).trans_le le
      exact ((padded h a).2 i le).trans ((padded h a).2 (mate ok i) le').symm

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t V w z : ℕ}

theorem segment_lt (i : Data S r t) : i.2.2.val < chunk S r t (segment i) := by
  rw [chunk, ite_eq_left (show Active S r (segment i).1 from i.1.property)]
  exact i.2.2.isLt

def cell (s : S.Span) (j : ℕ) (hj : j < chunk S r t s) : Data S r t :=
  let hp : Active S r s.1 := by by_contra he; simp [chunk, he] at hj
  (⟨s.1, hp⟩, s.2, ⟨j, by simpa only [chunk, ite_eq_left hp] using hj⟩)

namespace Lengths
variable {a : SpanPlan.Entries S.m w z S.spanRows} (hl : Lengths S r t a)
  (h : Fits S r V t) (hw : height S t < w)
include hl

theorem at_row (v : B S.m) (j : B S.spanRows) :
    (a v j).2.1.val = chunk S r t (S.hostSpan (v, j)) := by
  simpa only [Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan] using hl (S.hostSpan (v, j))

theorem sum (v : B S.m) : (∑ j, (a v j).2.1.val) = (bank S r h).length v := by
  simp_rw [hl.at_row]
  exact chunks_sum h v

include h hw

theorem small (v : B S.m) : (∑ j, (a v j).2.1.val) < 2 ^ w :=
  (hl.sum h v).trans_lt (((bank S r h).longest v).trans_lt (Nat.pow_lt_pow_right (by decide) hw))

theorem total (v : B S.m) : (SpanPlan.total (a v)).val = (bank S r h).length v :=
  (SpanPlan.total_val _ (hl.small h hw v)).trans (hl.sum h v)

theorem offset (s : S.Span) :
    SpanPlan.offset (SpanPlan.offsets (a s.1.1)) (S.spanIndex s) = chunkStart S r t s := by
  change ((SpanPlan.offsets (a s.1.1) (S.spanIndex s)).2.2.2).val = _
  rw [SpanPlan.offset_val _ (hl.small h hw _)]
  simp_rw [hl.at_row]
  rfl

theorem offset_row (v : B S.m) (j : B S.spanRows) :
    SpanPlan.offset ((SpanPlan.offsets ∘ a) v) j = chunkStart S r t (S.hostSpan (v, j)) := by
  simpa only [Scheme.hostSpan_owner, Scheme.spanIndex_hostSpan, Function.comp_apply] using
    hl.offset h hw (S.hostSpan (v, j))

theorem covers : SpanPlan.Covers (bank S r h) (SpanPlan.offsets ∘ a) := by
  intro v j hj
  obtain ⟨i, hi⟩ := (index S r h).surjective ⟨v, j, hj⟩
  have hv : (segment i).1.1 = v := congrArg Sigma.fst hi
  have ho : (index S r h i).2.val = j := congrArg (fun b => b.2.val) hi
  rw [← hv]
  refine ⟨S.spanIndex (segment i), i.2.2.val, ?_, ?_⟩
  · exact (segment_lt i).trans_eq (hl _).symm
  · rw [Function.comp_apply, hl.offset h hw]
    exact (index_val h i).symm.trans ho

theorem side (place : B (S.m + z) ≃ B S.m × B z) (hu : ∀ v, SpanPlan.Unique (SpanPlan.offsets (a v))) :
    SpanPlan.Side (bank S r h) le_rfl place.toEmbedding (SpanPlan.offsets ∘ a) := by
  let length (v : B S.m) (i : B S.spanRows) := (a v i).2.1.val
  have address (v i) : SpanPlan.offset ((SpanPlan.offsets ∘ a) v) i = Routing.offset (length v) Fin.val i :=
    SpanPlan.offset_val _ (hl.small h hw v) i
  refine ⟨?_, hu, ?_, ?_, ?_⟩
  · intro v c
    exact (Finset.sum_le_sum_of_subset (Finset.subset_univ _)).trans_lt (hl.small h hw v)
  · intro v i hi
    rw [address, ← hl.sum h v]
    change Routing.offset (length v) Fin.val i + length v i ≤ ∑ k, length v k
    have hp : 0 < length v i := hi
    have lt := (Routing.offsetIndex (length v) Fin.val ⟨i, _, Nat.sub_lt hp Nat.one_pos⟩).isLt
    change Routing.offset (length v) Fin.val i + (length v i - 1) < _ at lt
    omega
  · intro v i j k l hk hl' he
    rw [address, address] at he
    let order := Routing.pack (length v) Fin.val (fun _ _ _ _ eq => Fin.ext eq)
    have eq : order ⟨i, k, hk⟩ = order ⟨j, l, hl'⟩ := Fin.ext he
    exact congrArg Sigma.fst (order.injective eq)
  · intro v j _
    exact ⟨place.symm (v, (a v j).1), congrArg Prod.fst (place.apply_symm_apply _),
      congrArg Prod.snd (place.apply_symm_apply _)⟩

end Lengths
end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Inner
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj} {t V w z : ℕ}
  {peer : B (S.m + z) → B (S.m + z)} {send take : SpanPlan.Entries S.m w z S.spanRows}
  (h : Inner S r t peer send take) (ok : S.Proper r) (fit : Fits S r V t) (hw : height S t < w)

def traffic : Payload.Traffic (bank S r fit) (bank S r fit) (2 ^ z) :=
  SpanPlan.traffic (h.lengths.side fit hw (src S z) (h.source_unique ok))
    (h.target_lengths.side fit hw h.dst h.target_unique) (h.matched ok)
    (h.target_lengths.covers fit hw)

theorem valid : Payload.Script.Valid (h.traffic ok fit hw) le_rfl (SpanPlan.emit peer (send, take)) := by
  refine SpanPlan.valid _ _ _ _ _ _ _ (h.lengths.total fit hw) (h.target_lengths.total fit hw) ?_
  intro e _
  change peer ((src S z).symm (src S z e)) = (src S z).symm (src S z (peer e))
  simp

private theorem eq_bit {m V k : ℕ} (P : Payload m V k) {a b : P.Bit}
    (he : a.1 = b.1) (hb : a.2.val = b.2.val) : a = b :=
  Sigma.ext he ((Fin.heq_ext_iff (congrArg _ he)).mpr hb)

theorem carries_bit (e : B (S.m + z)) (i : Fin ((h.traffic ok fit hw).length e)) :
    ∃ a : Data S r t, (h.traffic ok fit hw).source e i = index S r fit a ∧
      (h.traffic ok fit hw).target e i = index S r fit (mate ok a) := by
  obtain ⟨u, v, j, q, hj, hs, hd⟩ := SpanPlan.transmission
    (h.lengths.side fit hw (src S z) (h.source_unique ok))
    (h.target_lengths.side fit hw h.dst h.target_unique) (h.matched ok)
    (h.target_lengths.covers fit hw) e i
  let s := S.hostSpan ((src S z e).1, u)
  let a := cell s j (hj.trans_eq (h.lengths.at_row _ _))
  have he : partner S r s = S.hostSpan ((h.dst e).1, v) := h.is_pair q
  refine ⟨a, ?_, ?_⟩
  · have hi := index_val fit a
    change _ = chunkStart S r t s + j at hi
    rw [h.lengths.offset_row fit hw] at hs
    exact eq_bit (bank S r fit) rfl (hs.trans hi.symm)
  · have hv : (h.dst e).1 = (index S r fit (mate ok a)).1 :=
      (congrArg (fun t : S.Span => t.1.1) he).symm
    have hi := index_val fit (mate ok a)
    change _ = chunkStart S r t (partner S r s) + j at hi
    rw [he] at hi
    rw [h.target_lengths.offset_row fit hw] at hd
    exact eq_bit (bank S r fit) hv (hd.trans hi.symm)

include h hw in
theorem carries (a : Tape S V t) :
    ((PeerLayout.S S.m V (height S t) S.m V (height S t) (2 ^ z))).Carries (Payload.Script.decode le_rfl (SpanPlan.emit peer (send, take))) a a ↔ outerZero fit a ∧ ∀ i, a (slot S r fit i) = a (slot S r fit (mate ok i)) := by
  let M := h.traffic ok fit hw
  rw [(h.valid ok fit hw).carries]
  change M.links.Matches a a ↔ _
  unfold Bank.Links.Matches
  simp only [show ∀ i, M.links.pad i = true ↔ i ∉ Set.range (bank S r fit).wire from
    fun _ => decide_eq_true_iff]
  apply and_congr_right
  intro _
  change (∀ e j, a ((bank S r fit).wire (M.source e j)) = a ((bank S r fit).wire (M.target e j))) ↔ _
  constructor
  · intro eq i
    obtain ⟨e, j, hj⟩ := M.covers (index S r fit (mate ok i))
    change M.target e j = _ at hj
    obtain ⟨b, hb, hb'⟩ := h.carries_bit ok fit hw e j
    have eq' := eq e j
    rw [hb, hb'] at eq'
    have he : b = i := (mate_inv ok).injective ((index S r fit).injective (hb'.symm.trans hj))
    rwa [he] at eq'
  · intro eq e j
    obtain ⟨i, hi, hi'⟩ := h.carries_bit ok fit hw e j
    rw [hi, hi']
    exact eq i

include h hw ok in
theorem carries_store (a : S.Pin r → Bool) :
    ((PeerLayout.S S.m V (height S t) S.m V (height S t) (2 ^ z))).Carries (Payload.Script.decode le_rfl (SpanPlan.emit peer (send, take))) (store S r fit a) (store S r fit a) ↔ ∀ i j, S.Joins r i j → a i = a j := by
  rw [h.carries ok fit hw, and_iff_right (padded fit a).1, mate_iff]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Inner
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
open Coloring
open scoped Classical

variable {F : Type} {S : Scheme F} {r : S.format.obj}
  {V t V' k' w z : ℕ} (h : Fits S r V t) (hx : S.Fits r V' k')

private def fromBank (i : (S.payload r hx).Bit) :=
  place S r h ((S.index r hx).symm i).val

private theorem from_host (i : (S.payload r hx).Bit) : (fromBank h hx i).1 = i.1 := by
  obtain ⟨i, rfl⟩ := (S.index r hx).surjective i
  rw [fromBank, Equiv.symm_apply_apply]
  rfl

private def send (v : B S.m) : Fin (S.load r v) ↪ Fin ((bank S r h).length v) where
  toFun i := ⟨(fromBank h hx ⟨v, i⟩).2.val, by
    have := (fromBank h hx ⟨v, i⟩).2.isLt
    exact this.trans_eq (congrArg _ (from_host h hx ⟨v, i⟩))⟩
  inj' i j he := by
    have eq : fromBank h hx ⟨v, i⟩ = fromBank h hx ⟨v, j⟩ := by
      have e := (from_host h hx ⟨v, i⟩).trans (from_host h hx ⟨v, j⟩).symm
      exact Sigma.ext e ((Fin.heq_ext_iff (congrArg _ e)).mpr (congrArg Fin.val he))
    have hv := (S.index r hx).symm.injective (Subtype.ext ((place S r h).injective eq))
    exact eq_of_heq (Sigma.mk.inj hv).2

private def post (m : ℕ) : B m ↪ B m × Fin 1 :=
  ⟨fun v => (v, 0), fun _ _ he => congrArg Prod.fst he⟩

private def traffic : Payload.Traffic (bank S r h) (S.payload r hx) 1 where
  E := B S.m
  src := post _
  dst := post _
  length := S.load r
  send := send h hx
  get _ := .refl _
  disjoint_send i j a b he hv := by
    change i = j at he
    subst j
    exact ⟨rfl, congrArg Fin.val ((send h hx i).injective (Fin.ext hv))⟩
  disjoint_get _ _ _ _ he hv := ⟨he, hv⟩
  covers i := ⟨i.1, i.2, rfl⟩

private theorem transfer (v : B S.m) (i : Fin (S.load r v)) :
    fromBank h hx ((traffic h hx).target v i) = (traffic h hx).source v i :=
  Sigma.ext (from_host h hx ⟨v, i⟩)
    ((Fin.heq_ext_iff (congrArg _ (from_host h hx ⟨v, i⟩))).mpr rfl)

private theorem matches_named (v : S.Pin r → Bool) (x : S.exposed r → Bool) :
    (traffic h hx).links.Matches (store S r h v) (S.store r hx x) ↔ ∀ i, v i.val = x i := by
  unfold store
  rw [(traffic h hx).matches_iff _ (transfer h hx)]
  have eq : Function.extend (place S r h) v (fun _ => false) ∘ fromBank h hx =
      (fun i : S.exposed r => v i.val) ∘ (S.index r hx).symm := by
    funext i
    exact (place S r h).injective.extend_apply _ _ _
  rw [eq]
  change S.store r hx x = S.store r hx _ ↔ _
  constructor
  · intro he i
    simpa using congrFun he.symm (S.wire r hx i)
  · intro he; rw [funext he]

variable (a : SpanPlan.Entries S.m w z S.spanRows) (b : SpanPlan.Entries S.m w 0 S.spanRows)
  (hw : height S t < w) (hw' : k' < w)
  (ha : Lengths S r t a) (hb : ∀ i j, (b i j).2.1.val = S.extent r i j)
  (ho : ∀ i j, (b i j).2.2 = j)
include hw hw' ha hb ho

private theorem valid : Payload.Script.Valid (traffic h hx) le_rfl (script (a, b)) := by
  let l := fun i => outgoing (a i) (b i)
  let u := SpanPlan.offsets ∘ b
  have hl : Aligned S r l := ⟨hb, ho⟩
  have hu : Aligned S r u := ⟨hb, ho⟩
  have total (v : B S.m) : (SpanPlan.total (b v)).val = S.load r v := by
    rw [SpanPlan.total_val _ (hu.small hx hw' v)]
    simp only [hb, S.load_eq]
  have src (i : S.exposed r) :
      Payload.Script.At (SpanPlan.pack (l (S.owner r i))).2 0 (S.index r hx i).2.val
        (place S r h i.val).2.val := by
    have H := hl.at_bit hx hw' i
    change Payload.Script.At _ _ _
      (SpanPlan.offset (SpanPlan.offsets (a i.val.1.1.1)) (S.spanIndex i.val.1) + i.val.2.val) at H
    rw [ha.offset h hw i.val.1] at H
    change Payload.Script.At _ _ _ (index S r h (pin S r h i.val)).2.val
    rw [index_val]
    exact H
  have dst (i : S.exposed r) : Payload.Script.At (SpanPlan.pack (u (S.owner r i))).2 0
      (S.index r hx i).2.val (S.index r hx i).2.val := by
    have he : SpanPlan.offset (u (S.owner r i)) (S.spanIndex i.val.1) =
        S.start r (S.owner r i) (S.spanIndex i.val.1) := by
      refine (SpanPlan.offset_val _ (hu.small hx hw' _) _).trans ?_
      simp only [hb, Scheme.start]
    have hh := hu.at_bit hx hw' i
    dsimp only at hh
    rwa [he, ← S.index_val r hx i] at hh
  refine ⟨?_, fun i => SpanPlan.bounds (l i) (hl.fits hx hw' _) (hl.unique _),
    fun i => SpanPlan.bounds (u i) (hu.fits hx hw' _) (hu.unique _), ?_, ?_⟩
  · exact ⟨ha.total h hw, total, hl.length hx hw', hu.length hx hw',
      fun i j _ => ⟨i, rfl, (zero j).symm⟩, fun i j _ => ⟨i, rfl, (zero j).symm⟩, fun _ _ => rfl⟩
  · intro v j
    let i := (S.index r hx).symm ⟨v, j⟩
    have hi : S.index r hx i = ⟨v, j⟩ := (S.index r hx).apply_symm_apply _
    have hv : S.owner r i = v := congrArg Sigma.fst hi
    have he := src i
    rw [hi, hv] at he
    exact he
  · intro v j
    let i := (S.index r hx).symm ⟨v, j⟩
    have hi : S.index r hx i = ⟨v, j⟩ := (S.index r hx).apply_symm_apply _
    have hv : S.owner r i = v := congrArg Sigma.fst hi
    have he := dst i
    rw [hi, hv] at he
    exact he

theorem correct (v : S.Pin r → Bool) (x : S.exposed r → Bool) :
    (PeerLayout.S S.m V (height S t) S.m V' k' 1).Carries
      (Payload.Script.decode le_rfl (script (a, b))) (store S r h v) (S.store r hx x) ↔
      ∀ i, v i.val = x i :=
  ((valid h hx a b hw hw' ha hb ho).carries _ _).trans (matches_named h hx v x)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Outer
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (r : S.format.obj)

def path (s : S.Span) : Option (B S.d) :=
  if (partner S r s).1.1 = s.1.1 then none else ((S.pattern r s.1).peer s.1.2.2 s.2).map Prod.fst

private theorem path_link {s q : S.Span} (h : partner S r s = q) (ne : s.1.1 ≠ q.1.1) :
    ∃ i, path S r s = some i ∧ (r s.1.1).1 i = q.1.1 := by
  rcases partner_cases S r s with e|⟨a, _⟩
  · exact (ne (congrArg (fun p => p.1.1) (e.symm.trans h))).elim
  rw [h, Scheme.peer] at a
  cases b : (S.pattern r s.1).peer s.1.2.2 s.2 with
  | none => simp [b] at a
  | some v =>
    rw [b, Option.map_some, Option.some.injEq] at a
    exact ⟨v.1, by simp only [path, h, ite_eq_right ne.symm, b, Option.map_some], congrArg (fun p => p.1.1) a⟩

private theorem route (proper : S.Proper r) (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r) (s : S.Span) :
    perm S r (contact S s.1.1 (path S r s)) =
      contact S (partner S r s).1.1 (path S r (partner S r s)) := by
  have inv := partner_inv S r proper s
  by_cases he : s.1.1 = (partner S r s).1.1
  · simp only [path, inv, ← he, ite_true, perm_self]
  · obtain ⟨i, hi, hi'⟩ := path_link S r rfl he
    obtain ⟨j, hj, hj'⟩ := path_link S r inv (Ne.symm he)
    rw [hi, hj]
    exact perm_link S r hr _ _ _ _ he hi' hj'

abbrev flanks (w : ℕ) := SpanPlan.Entries S.m w (S.d + 1) S.spanRows

def send (S : Scheme F) (t w : ℕ) (r : S.format.obj) : flanks S w := fun i j =>
  let s := S.hostSpan (i, j)
  (hop (path S r s), Fin.ofNat _ (chunk S r t s), S.spanIndex (partner S r s))

def take (S : Scheme F) (t w : ℕ) (r : S.format.obj) : flanks S w := fun i j =>
  let s := S.hostSpan (i, j)
  (hop (path S r s), Fin.ofNat _ (chunk S r t s), j)

def outer (S : Scheme F) (w : ℕ) (r : S.format.obj) : SpanPlan.Entries S.m w 0 S.spanRows :=
  fun i j => (0, Fin.ofNat _ (S.extent r i j), j)

theorem inner_plan (proper : S.Proper r) (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r)
    {t w : ℕ} (ht : t < w) : Inner S r t (perm S r) (send S t w r) (take S t w r) where
  bij := (perm_involutive S r hr).bijective
  lengths s := by
    simp only [send, Scheme.hostSpan_spanIndex]
    have le : chunk S r t s ≤ 2 ^ t := by unfold chunk; split <;> simp
    exact Nat.mod_eq_of_lt (le.trans_lt (Nat.pow_lt_pow_right (by decide) ht))
  paired s := by simp only [send, take, Scheme.hostSpan_spanIndex]
  order _ := rfl
  contacts s _ := by
    simp only [endpoint, send, take, Scheme.hostSpan_spanIndex]
    exact route S r proper hr s

theorem outer_length {V t w : ℕ} (h : Fits S r V t) (ht : t < w) (i : B S.m) (j : B S.spanRows) :
    (outer S w r i j).2.1.val = S.extent r i j := by
  have he : S.extent r i j ≤ 2 ^ t := by
    dsimp only [Scheme.extent]
    split
    · exact h.width _
    · exact Nat.zero_le _
  exact Nat.mod_eq_of_lt (he.trans_lt (Nat.pow_lt_pow_right (by decide) ht))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal

variable {F : Type} (S : Scheme F) (V t w : ℕ)

def orders (r : S.format.obj) : (instruction S V t (S.d + 1) w S.spanRows).obj :=
  ((SpanPlan.emit (perm S r) (send S t w r, take S t w r),
    Outer.script (send S t w r, outer S w r)), Header.eval S V t r)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
open Coloring
open scoped Classical
variable {F : Type} (S : Scheme F) (t w : ℕ)

abbrev key := Format.pair (.addr S.spanRows) (.pair (.addr S.ℓ) (.vec S.d .bit))
abbrev answer := Format.pair (SpanPlan.header w (S.d + 1) S.spanRows)
    (.pair (SpanPlan.header w (S.d + 1) S.spanRows) (SpanPlan.header w 0 S.spanRows))

def get (r : S.format.obj) (b : (Flags S).obj) (s : S.Span) : (key S).obj :=
  (S.spanIndex s, (r s.1.1).2 s.1.2.1, b s.1.1)

def read (x : (key S).obj) : (answer S w).obj :=
  let s := S.hostSpan (0, x.1)
  let p := S.decode x.2.1
  let v := s.1.2.2
  let L := p.width v s.2
  let R := p.peer v s.2
  let A := if L = 0 then none else R
  let c := hop (A.bind fun i => if x.2.2 i.1 then none else some i.1)
  let j := A.elim x.1 fun i => S.spanIndex ((0, s.1.2.1, i.2.1), i.2.2)
  let n := Fin.ofNat (2 ^ w) (if Nonempty (Σ i, Fin (p.width v i)) then 2 ^ t else 0)
  ((c, n, j), (c, n, x.1), (0, Fin.ofNat _ (if R = none then L else 0), x.1))

theorem read_get (r : S.format.obj) (s : S.Span) :
    read S t w (get S r (flags S r) s) =
    (send S t w r s.1.1 (S.spanIndex s), take S t w r s.1.1 (S.spanIndex s),
      outer S w r s.1.1 (S.spanIndex s)) := by
  have he : S.hostSpan (0, S.spanIndex s) = ((0, s.1.2), s.2) := by
    exact S.hostSpan_spanIndex ((0, s.1.2), s.2)
  let R := (S.pattern r s.1).peer s.1.2.2 s.2
  let A := if S.width r s = 0 then none else R
  have hp : (A.bind fun i => if flags S r s.1.1 i.1 then none else some i.1) = path S r s := by
    unfold path partner
    by_cases h : S.width r s = 0
    · simp [A, h]
    unfold Scheme.peer
    simp only [A, R, h, ite_false]
    cases (S.pattern r s.1).peer s.1.2.2 s.2 <;> simp [flags]
  have hj : (A.elim (S.spanIndex s) fun i => S.spanIndex ((0, s.1.2.1, i.2.1), i.2.2)) =
      S.spanIndex (partner S r s) := by
    unfold partner
    by_cases h : S.width r s = 0
    · simp [A, h]
    unfold Scheme.peer
    simp only [A, R, h, ite_false]
    cases (S.pattern r s.1).peer s.1.2.2 s.2 <;> rfl
  have hR : R = none ↔ S.peer r s = none := by simp [R, Scheme.peer]
  simp only [read, get, he, send, take, outer, Scheme.extent, Scheme.hostSpan_spanIndex]
  simp only [← hp, ← hj, ← hR]
  rfl

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
open Coloring
open scoped Classical
variable {F : Type} [Field F] (S : Scheme F) (t w : ℕ)

abbrev permFmt := Perm (S.m + (S.d + 1))
abbrev nav := (permFmt S).pair (Flags S)
abbrev input := S.format.pair (nav S)
abbrev grid (A : Format) := (permFmt S).pair (.vec S.m (.vec S.spanRows A))
abbrev source := grid S (key S)
abbrev target := grid S (answer S w)

def query (x : (input S).obj) : (source S).obj :=
  (x.2.1, fun i j => get S x.1 x.2.2 (S.hostSpan (i, j)))

def plan (r : S.format.obj) : (target S w).obj :=
  (perm S r, fun i j => (send S t w r i j, take S t w r i j, outer S w r i j))

def arity := (key S).width + (answer S w).width

def label : Table F := lookup F (key S) (answer S w) (fun x y => @ite F (read S t w x = y) (Classical.propDecidable _) 1 0)

def cost (n : ℕ) :=
  4 * (5 * S.format.width + S.format.width + n + ((input S).width + 34 * (source S).width)) +
    (4 * (permFmt S).width + 2 ^ S.m * (2 ^ S.spanRows * (1 + (key S).width + (answer S w).width)))

private theorem query_net : Circuit F (input S) (source S) (query S)
    ((input S).width + 34 * (source S).width) := by
  apply Window.Tile.project_const
  rintro (i | ⟨i, j, k|k|k⟩)
  · exact .inl ⟨.inr (.inl i), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr S.spanRows).code (S.spanIndex (S.hostSpan (i, j))) k, fun _ => rfl⟩
  · exact .inl ⟨.inl (i, .inr ((S.hostSpan (i, j)).1.2.1, k)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (i, k)), fun _ => rfl⟩

theorem realize {u n : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (ha : arity S w ≤ u) (hl : label S t w ∈ L)
    (hn : Circuit F S.format (nav S) (fun r => (perm S r, flags S r)) n) :
    Map F u L S.format (target S w) (plan S t w) (cost S w n) := by
  have a := ((Circuit.id F S.format).pair hn).comp (query_net S)
  have b : Map F u L (key S) (answer S w) (read S t w) (1 + (key S).width + (answer S w).width) :=
    Kernel.lookup ha hl
  have c := (Map.circuit (L:=L) hu (Circuit.id F (permFmt S))).par
    (Map.vec _ fun _ : B S.m => Map.vec _ fun _ : B S.spanRows => b)
  have h := (Map.circuit hu a).comp c
  have e : (fun r => (perm S r, fun i j => read S t w (get S r (flags S r) (S.hostSpan (i, j))))) =
      plan S t w := by
    funext r
    refine Prod.ext rfl ?_
    funext i j
    simpa only [plan, Scheme.spanIndex_hostSpan, Scheme.hostSpan_owner] using read_get S t w r (S.hostSpan (i, j))
  rw [← e]
  exact h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical
variable {F : Type} [Field F] (S : Scheme F) (t w : ℕ)

def labels : Finset (Table F) := {Dictionary.label S t, Header.label S, Prepare.label S t w}

theorem labels_card : (labels S t w).card ≤ 3 := by
  unfold labels
  have := Finset.card_insert_le (Header.label S) {Prepare.label S t w}
  have := Finset.card_insert_le (Dictionary.label S t) {Header.label S, Prepare.label S t w}
  simp only [Finset.card_singleton] at *
  omega

def arity := Dictionary.arity S t + Header.arity S + Prepare.arity S w

theorem arity_le (i : Rates.Size) : arity i.S i.t i.w ≤ 2 ^ (i.S.e + i.t) + 64 * i.T := by
  simp only [arity, Dictionary.arity, Dictionary.header, Header.arity, Header.key, Prepare.arity,
    Prepare.key, Prepare.answer, SpanPlan.header]
  repeat' rw [Format.width_pair]
  rw [Format.width_vec, Format.width_bit, mul_one]
  repeat' rw [Format.width_addr]
  unfold Scheme.spanRows Rates.Size.w Rates.Size.T Rates.Size.B Rates.Size.k height
  have := Nat.lt_two_pow_self (n := i.S.d)
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
open Coloring
variable {F : Type} (S : Scheme F) (t w : ℕ)

abbrev both := (Emit.source (S.m) (S.d + 1) w (S.spanRows)).pair (Outer.input (S.m) (S.d + 1) w (S.spanRows))
abbrev commands := (Payload.Script (S.m) (S.m) (S.d + 1) w (S.spanRows)).pair (Payload.Script (S.m) (S.m) 0 w (S.spanRows))

def separate (x : (target S w).obj) : (both S w).obj :=
  let a := fun i j => (x.2 i j).1
  ((x.1, a, fun i j => (x.2 i j).2.1), (a, fun i j => (x.2 i j).2.2))

def programs (r : S.format.obj) : (commands S w).obj :=
  (SpanPlan.emit (perm S r) (send S t w r, take S t w r), Outer.script (send S t w r, outer S w r))

def spending (c : ℕ) := cost S w c +
  4 * ((target S w).width + 2 * (both S w).width + (Emit.cost (S.m) (S.d + 1) w (S.spanRows) + Outer.cost (S.m) (S.d + 1) w (S.spanRows)))

variable [Field F]

private theorem divide : Circuit F (target S w) (both S w) (separate S w)
    ((target S w).width + 2 * (both S w).width) := by
  let e : (both S w).pins → (target S w).pins
    | .inl (.inl i) => .inl i
    | .inl (.inr (.inl (i, j, k))) => .inr (i, j, .inl k)
    | .inl (.inr (.inr (i, j, k))) => .inr (i, j, .inr (.inl k))
    | .inr (.inl (i, j, k)) => .inr (i, j, .inl k)
    | .inr (.inr (i, j, k)) => .inr (i, j, .inr (.inr k))
  exact Circuit.project e (by rintro _ ((i|i|i)|i|i) <;> rfl)

theorem scripts {u c : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (ha : arity S w ≤ u) (hl : label S t w ∈ L)
    (hn : Circuit F S.format (nav S) (fun r => (perm S r, flags S r)) c) :
    Map F u L S.format (commands S w) (programs S t w) (spending S w c) := by
  have send := (Emit.circuit (S.m) (S.d + 1) w (S.spanRows) F).par (Outer.circuit F (S.m) (S.d + 1) w (S.spanRows))
  exact (realize S t w hu ha hl hn).comp (Map.circuit hu ((divide S w).comp send))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Prepare
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical
variable (i : Rates.Size)

def orderCost := 20 * i.S.format.width + Prepare.spending i.S i.w (linkCost i.S) + i.header

theorem generate (hm : 1 ≤ i.S.m) (hi : i.S.m ≤ i.W.w) {u : ℕ} {L : Set (Table i.F)}
    (hu : 3 ≤ u) (ha : arity i.S i.t i.w ≤ u) (hl : (↑(labels i.S i.t i.w) : Set _) ⊆ L) :
    Map i.F u L i.S.format (instruction i.S i.V i.t i.p i.w i.n)
      (orders i.S i.V i.t i.w) (orderCost i) := by
  have hs : Prepare.arity i.S i.w ≤ u := by unfold arity at ha; omega
  have hh : Header.arity i.S ≤ u := by unfold arity at ha; omega
  obtain ⟨c, hc, tag⟩ := i.W.tag i.S.m i.v hm hi (Nat.le_add_left ..)
  have e : Header.cost i.S i.V i.t i.v c ≤ i.header := by
    unfold Rates.Size.header Rates.Size.c Header.cost Redistribute.cost
    gcongr
  have h₁ := Prepare.scripts i.S i.t i.w hu hs (hl (by simp [labels])) (links_net i.S)
  have h₂ := (Header.realize (V:=i.V) (t:=i.t) hu hh (hl (by simp [labels])) tag
    (Nat.le_add_right ..)).mono e
  exact Map.pair hu h₁ h₂

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Receive
open Coloring

abbrev Input (m d n l m' d' a p t : ℕ) (A : Format) :=
  Format.pair (Fmt.rows m d n (.addr l))
    (Fmt.bank m' d' (.vec a (A.pair (.vec t (.pair (.addr p) (.addr n))))))

abbrev Output (m d _n l m' d' a p t : ℕ) (A : Format) :=
  Fmt.bank m' d' (.pair (.vec p (.addr m))
    (.pair (.vec p (.vec d (.addr m))) (.vec a (A.pair (.vec t (.addr l))))))

def cost (m d n l m' d' a p t : ℕ) (A : Format) (v c : ℕ) :=
  gatherCost m d v c + 500 * ((Input m d n l m' d' a p t A).width +
    (Output m d n l m' d' a p t A).width + 2 ^ (m + d) * (2 ^ d * m + 2 ^ n * l) +
    2 ^ m' * (2 ^ p * (2 ^ n * l) + 2 ^ n * (100 + n + 2 ^ p + 2 ^ t + l) ^ 100))

variable {m d n l m' d' a p t : ℕ} {A : Format}
variable (parent : B m' → B m) (step : B p → Option (B d))

def nav (x : ((Input m d n l m' d' a p t A)).obj) (i : B m') (j : B p) : B m :=
  (step j).elim (parent i) (x.1 (parent i)).1

def receive (x : ((Input m d n l m' d' a p t A)).obj) : ((Output m d n l m' d' a p t A)).obj := fun i =>
  ((x.2 i).1, nav parent step x i, fun j => (x.1 (nav parent step x i j)).1,
   fun k => (((x.2 i).2 k).1, fun b =>
     let e := ((x.2 i).2 k).2 b
     (x.1 (nav parent step x i e.1)).2 e.2))




private def prep (x : ((Input m d n l m' d' a p t A)).obj) : (((Input m d n l m' d' a p t A)).pair (Fmt.bank m d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l))))).obj :=
  (x, fun i => ((x.1 i).1, x.1 i))

private def remote (x : (((Input m d n l m' d' a p t A)).pair (Format.vec m (Format.vec d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))))).obj) (i : B m') (j : B p) : ((Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))).obj :=
  (step j).elim (x.1.1 (parent i)) (x.2 (parent i))

private def spread (x : (((Input m d n l m' d' a p t A)).pair (Format.vec m (Format.vec d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))))).obj) : (((Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A))))).pair (Format.vec m' (Format.pair (Format.vec p (Format.vec n (Format.addr l))) (Format.vec a (Format.vec t (Format.pair (Format.addr p) (Format.addr n))))))).obj :=
  (fun i => ((x.1.2 i).1, nav parent step x.1 i, fun j => (remote parent step x i j).1,
     fun k => ((x.1.2 i).2 k).1),
   fun i => (fun j => (remote parent step x i j).2, fun k => ((x.1.2 i).2 k).2))

private def join (x : (((Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A))))).pair (Format.vec m' (Format.vec a (Format.vec t (Format.addr l))))).obj) : ((Output m d n l m' d' a p t A)).obj := fun i =>
  ((x.1 i).1, (x.1 i).2.1, (x.1 i).2.2.1, fun k => ((x.1 i).2.2.2 k, x.2 i k))

variable {F : Type} [Field F]

private theorem prep_net : Circuit F (Input m d n l m' d' a p t A) (((Input m d n l m' d' a p t A)).pair (Fmt.bank m d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l))))) prep
    (((Input m d n l m' d' a p t A)).width + 2 * (((Input m d n l m' d' a p t A)).pair (Fmt.bank m d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l))))).width) := by
  let tap : (((Input m d n l m' d' a p t A)).pair (Fmt.bank m d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l))))).pins → ((Input m d n l m' d' a p t A)).pins
    | .inl z => z
    | .inr (i, .inl z) => .inl (i, .inl z)
    | .inr (i, .inr z) => .inl (i, z)
  exact Circuit.project tap (by rintro x (z|⟨i, z|z⟩) <;> rfl)

private theorem spread_net : Circuit F (((Input m d n l m' d' a p t A)).pair (Format.vec m (Format.vec d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))))) (((Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A))))).pair (Format.vec m' (Format.pair (Format.vec p (Format.vec n (Format.addr l))) (Format.vec a (Format.vec t (Format.pair (Format.addr p) (Format.addr n))))))) (spread parent step)
    ((((Input m d n l m' d' a p t A)).pair (Format.vec m (Format.vec d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))))).width + 34 * (((Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A))))).pair (Format.vec m' (Format.pair (Format.vec p (Format.vec n (Format.addr l))) (Format.vec a (Format.vec t (Format.pair (Format.addr p) (Format.addr n))))))).width) := by
  have tap (i : B m') (j : B p) (z : ((Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))).pins) :
      ∃ w, ∀ x, ((Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))).code (remote parent step x i j) z = (((Input m d n l m' d' a p t A)).pair (Format.vec m (Format.vec d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))))).code x w := by
    cases h : step j with
    | none => exact ⟨.inl (.inl (parent i, z)), fun _ => by rw [remote, h]; rfl⟩
    | some k => exact ⟨.inr (parent i, k, z), fun _ => by rw [remote, h]; rfl⟩
  apply Window.Tile.project_const
  rintro (⟨i, z|⟨j, z⟩|⟨j, z⟩|⟨k, z⟩⟩|⟨i, ⟨j, z⟩|⟨k, z⟩⟩)
  · exact .inl ⟨.inl (.inr (i, .inl z)), fun _ => rfl⟩
  · change (∃ w, ∀ x, (Format.addr m).code (nav parent step x.1 i j) z = (((Input m d n l m' d' a p t A)).pair (Format.vec m (Format.vec d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))))).code x w) ∨
      ∃ b, ∀ x : (((Input m d n l m' d' a p t A)).pair (Format.vec m (Format.vec d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))))).obj, (Format.addr m).code (nav parent step x.1 i j) z = b
    cases h : step j with
    | none => exact .inr ⟨(Format.addr m).code (parent i) z, fun _ => by rw [nav, h]; rfl⟩
    | some k => exact .inl ⟨.inl (.inl (parent i, .inl (k, z))), fun _ => by rw [nav, h]; rfl⟩
  · exact .inl (tap i j (.inl z))
  · exact .inl ⟨.inl (.inr (i, .inr (k, .inl z))), fun _ => rfl⟩
  · exact .inl (tap i j (.inr z))
  · exact .inl ⟨.inl (.inr (i, .inr (k, .inr z))), fun _ => rfl⟩

private theorem join_net : Circuit F (((Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A))))).pair (Format.vec m' (Format.vec a (Format.vec t (Format.addr l))))) (Output m d n l m' d' a p t A) join
    ((((Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A))))).pair (Format.vec m' (Format.vec a (Format.vec t (Format.addr l))))).width + 2 * ((Output m d n l m' d' a p t A)).width) := by
  let tap : ((Output m d n l m' d' a p t A)).pins → (((Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A))))).pair (Format.vec m' (Format.vec a (Format.vec t (Format.addr l))))).pins
    | (i, .inl z) => .inl (i, .inl z)
    | (i, .inr (.inl z)) => .inl (i, .inr (.inl z))
    | (i, .inr (.inr (.inl z))) => .inl (i, .inr (.inr (.inl z)))
    | (i, .inr (.inr (.inr (k, .inl z)))) => .inl (i, .inr (.inr (.inr (k, z))))
    | (i, .inr (.inr (.inr (k, .inr z)))) => .inr (i, k, z)
  exact Circuit.project tap (by rintro x ⟨i, z|z|z|⟨k, z|z⟩⟩ <;> rfl)

variable {u v c : ℕ} {L : Set (Table F)} {I : Type*}

theorem run (hu : 3 ≤ u) (ha : a ≤ n) (ht : Access F u L (m + d) v c)
    (hv : 2 ^ d * m + 2 ^ n * l ≤ v) (x : I → ((Input m d n l m' d' a p t A)).obj)
    (hx : ∀ i, Fmt.Reciprocal (.vec n (.addr l)) (x i).1) :
    Assembly.Computes F u L (Input m d n l m' d' a p t A) (Output m d n l m' d' a p t A) x (fun i => receive parent step (x i)) (fun _ => 1)
      (cost m d n l m' d' a p t A v c) := by
  have start := Computes.of_map (L := L) (x := x) (Map.circuit hu (prep_net (F := F))) (fun _ => rfl)
  have keep := Computes.of_map (L := L) (x := x) (Map.circuit hu (Circuit.id F (Input m d n l m' d' a p t A))) (fun _ => rfl)
  have move := gather_neighbors (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l))) hu ht (by simpa using hv)
    (fun i => (prep (x i)).2) hx
  let y (i : I) : (((Input m d n l m' d' a p t A)).pair (Format.vec m (Format.vec d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))))).obj := (x i, Fmt.gather (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l))) (prep (x i)).2)
  have pick (i : I) (j : B m') (k : B p) :
      remote parent step (y i) j k = (x i).1 (nav parent step (x i) j k) := by
    unfold remote nav
    cases step k <;> rfl
  have read := Circuit.map (fun _ : B m' => _) (fun _ => local_read F n a p t l ha)
  have endNet := ((spread_net (F := F) (d' := d') (A := A) parent step).comp
    ((Circuit.id F (Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A))))).par read)).comp (join_net (n := n))
  have stop := Computes.of_map (L := L) (x := y) (y := fun i => receive parent step (x i))
    (Map.circuit hu endNet) (by
      intro i
      simp only [Function.comp_apply, Prod.map, spread, pick]
      rfl)
  have done := (start.comp (keep.par move)).comp stop
  simp only [mul_one] at done
  refine done.mono ?_
  have hb : (Fmt.bank m d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))).width ≤ 2 * ((Input m d n l m' d' a p t A)).width := by
    simp only [Input, Fmt.bank, Fmt.rows, Format.width_pair, Format.width_vec, mul_add]
    omega
  have hg : ((Format.vec m (Format.vec d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))))).width = 2 ^ (m + d) * (2 ^ d * m + 2 ^ n * l) := by
    simp only [Format.width_pair, Format.width_vec, Format.width_addr, pow_add, mul_assoc]
  have hs : ((Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A))))).width + ((Format.vec m' (Format.vec a (Format.vec t (Format.addr l))))).width = ((Output m d n l m' d' a p t A)).width := by
    simp only [Output, Fmt.bank, Format.width_pair, Format.width_vec, mul_add]
    omega
  have hq : ((Format.vec m' (Format.pair (Format.vec p (Format.vec n (Format.addr l))) (Format.vec a (Format.vec t (Format.pair (Format.addr p) (Format.addr n))))))).width ≤ 2 ^ m' * (2 ^ p * (2 ^ n * l)) + ((Input m d n l m' d' a p t A)).width := by
    simp only [Input, Fmt.bank, Format.width_pair, Format.width_vec, Format.width_addr, mul_add]
    omega
  unfold cost
  rw [Format.width_pair (Input m d n l m' d' a p t A) (Fmt.bank m d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l)))), Format.width_pair (Input m d n l m' d' a p t A) (Format.vec m (Format.vec d (Format.pair (Format.vec d (Format.addr m)) (Format.vec n (Format.addr l))))), Format.width_pair (Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A)))) (Format.vec m' (Format.pair (Format.vec p (Format.vec n (Format.addr l))) (Format.vec a (Format.vec t (Format.pair (Format.addr p) (Format.addr n)))))),
    Format.width_pair (Fmt.bank m' d' (Format.pair (Format.vec p (Format.addr m)) (Format.pair (Format.vec p (Format.vec d (Format.addr m))) (Format.vec a A)))) (Format.vec m' (Format.vec a (Format.vec t (Format.addr l)))), mul_add (2 ^ m')]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Receive
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open scoped Classical

variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

abbrev Requests := A.format.pair
  (Y.format.pair (.vec Y.scheme.m (.vec Y.scheme.h (.pair .bit (A.orders Y k p)))))

abbrev Inputs := Receive.Input D.scheme.m D.scheme.d D.scheme.h A.ℓ
  Y.scheme.m Y.scheme.d Y.scheme.h p (depth Y k) (A.ticket Y k p)

variable {A Y k p}

private theorem question_pin (self : B p) (b : (ask (D := D) Y k p).pins) :
    (∃ w, ∀ x, (ask (D := D) Y k p).code (A.question self x) b =
      (A.ticket Y k p).code x w) ∨
    ∃ c, ∀ x : (A.ticket Y k p).obj, (ask (D := D) Y k p).code (A.question self x) b = c := by
  let H := Format.pair (.addr p) (.addr D.scheme.h)
  obtain ⟨i, z⟩ := b
  change (∃ w, ∀ x, H.code (A.question self x i) z = (A.ticket Y k p).code x w) ∨
    ∃ c, ∀ x : (A.ticket Y k p).obj, H.code (A.question self x i) z = c
  by_cases hi : ∃ j, request Y k j = i
  · obtain ⟨l|l, rfl⟩ := hi
    · simp only [question, (request Y k).injective.extend_apply, Sum.elim_inl]
      rcases z with z|z
      · exact .inl ⟨.inr (.inr (.inl (l, .inr (.inl z)))), fun _ => rfl⟩
      · exact .inl ⟨.inr (.inr (.inl (l, .inr (.inr (.inl z))))), fun _ => rfl⟩
    · simp only [question, (request Y k).injective.extend_apply, Sum.elim_inr]
      rcases z with z|z
      · exact .inr ⟨(Format.addr p).code self z, fun _ => rfl⟩
      · exact .inl ⟨.inr (.inr (.inr (l, .inr (.inl z)))), fun _ => rfl⟩
  · exact .inr ⟨H.code (self, 0) z, fun _ => by rw [question, Function.extend_apply' _ _ _ hi]⟩

namespace Query
variable (q : Query A Y k p) (self : B p)

def requests : (A.Requests Y k p).obj := (q.old, q.fresh, fun i j => (q.ticketAt i j).2)

def inputs : (A.Inputs Y k p).obj :=
  (A.rows q.old, fun i => (Y.nav q.fresh i, fun j => (q.ticketAt i j, A.question self (q.ticketAt i j))))

theorem inputs_net [Field F] {u : ℕ} {L : Set (Table F)} {I : Type*}
    (hu : 3 ≤ u) (q : I → Query A Y k p) (self : B p) :
    Assembly.Computes F u L (A.Requests Y k p) (A.Inputs Y k p)
      (fun i => (q i).requests) (fun i => (q i).inputs self) (fun _ => 1)
      (4 * ((A.Requests Y k p).width + 34 * (A.Inputs Y k p).width)) := by
  let X := A.Requests Y k p
  let Z := A.Inputs Y k p
  let T := A.ticket Y k p
  let pull (i : B Y.scheme.m) (j : B Y.scheme.h) (x : X.obj) : T.obj :=
    ((x.2.1.1 i).2 j, x.2.2 i j)
  let f (x : X.obj) : Z.obj :=
    (A.rows x.1, fun i => (Y.nav x.2.1 i, fun j => (pull i j x, A.question self (pull i j x))))
  have ht (i : B Y.scheme.m) (j : B Y.scheme.h) (z : T.pins) :
      ∃ w, ∀ x, T.code (pull i j x) z = X.code x w := by
    rcases z with z|z
    · exact ⟨.inr (.inl (.inl (i, .inr (j, z)))), fun _ => rfl⟩
    · exact ⟨.inr (.inr (i, j, z)), fun _ => rfl⟩
  have net : Circuit F X Z f (X.width + 34 * Z.width) := by
    apply Window.Tile.project_const
    rintro (⟨i, z|z⟩ | ⟨i, z|⟨j, z|z⟩⟩)
    · exact .inl ⟨.inl (.inl (.inl (i, .inl z))), fun _ => rfl⟩
    · exact .inl ⟨.inl (.inr (i, z)), fun _ => rfl⟩
    · exact .inl ⟨.inr (.inl (.inl (i, .inl z))), fun _ => rfl⟩
    · exact .inl (ht i j z)
    · rcases question_pin (A := A) (Y := Y) (k := k) self z with ⟨w, hw⟩ | ⟨b, hb⟩
      · obtain ⟨l, hl⟩ := ht i j w
        exact .inl ⟨l, fun x => (hw (pull i j x)).trans (hl x)⟩
      · exact .inr ⟨b, fun x => hb (pull i j x)⟩
  exact Computes.of_map (Map.circuit hu net) (fun _ => rfl)

end Query
end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring

variable {F : Type} {D Y : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

def reviewCost (v c v' c' : ℕ) :=
  4 * ((A.Requests Y k p).width + 34 * (A.Inputs Y k p).width) +
  Receive.cost D.scheme.m D.scheme.d D.scheme.h A.ℓ Y.scheme.m Y.scheme.d Y.scheme.h p
    (depth Y k) (A.ticket Y k p) v c +
  Inspect.cost D.scheme.m D.scheme.d Y.scheme.m Y.scheme.d p Y.scheme.h (A.bundle Y k p) v' c'

variable {A Y k p} [Field F] {u v c v' c' : ℕ} {L : Set (Table F)} {I : Type*}

theorem Query.review_net (hu : 3 ≤ u) (ha : Y.scheme.h ≤ D.scheme.h)
    (ht : Access F u L (D.scheme.m + D.scheme.d) v c)
    (hv : 2 ^ D.scheme.d * D.scheme.m + 2 ^ D.scheme.h * A.ℓ ≤ v)
    (ht' : Access F u L (Y.scheme.m + Y.scheme.d) v' c')
    (hv' : (Inspect.Packet D.scheme.m D.scheme.d p Y.scheme.h (A.bundle Y k p)).width ≤ v')
    (parent : B Y.scheme.m → B D.scheme.m) (step : B p → Option (B D.scheme.d))
    (Q : I → Query A Y k p) (self : B p)
    (nav : ∀ i j l, (Q i).M.nav j l = (step l).elim (parent j) (D.nav (Q i).old.1 (parent j)))
    (oldRecip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (Q i).old.1.1)
    (newRecip : ∀ i, Fmt.Reciprocal (.vec Y.scheme.h (.addr Y.scheme.ℓ)) (Q i).fresh.1) :
    Assembly.Computes F u L (A.Requests Y k p) (.vec Y.scheme.m (.vec Y.scheme.h (A.Review Y k p)))
      (fun i => (Q i).requests) (fun i => (Q i).review self) (fun _ => 1)
      (A.reviewCost Y k p v c v' c') := by
  let X i := (Q i).inputs self
  let Z i := Receive.receive parent step (X i)
  have pre := Query.inputs_net (L := L) hu Q self
  have fetch := Receive.run parent step hu ha ht hv X oldRecip
  have post := Inspect.run hu ht' hv' Z newRecip
  have he (i : I) : Inspect.view (Z i) = (Q i).review self := by
    have hn : (Q i).M.nav = Receive.nav parent step (X i) :=
      funext fun j => funext fun l => nav i j l
    funext j l
    unfold Query.review Query.received
    rw [hn]
    rfl
  have done := (pre.comp fetch).comp post
  simp only [he, mul_one] at done
  exact done

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Coloring
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D) (Y : Template F) (k p : ℕ)

def rebuildWidth := (A.Review Y k p).width + (A.transport Y k).ℓ

def rebuildLabel (self : B p) (x : (A.Review Y k p).obj) : B (A.transport Y k).ℓ :=
  (A.record Y k).serial (rebuild self x)

def rebuildGate (self : B p) :=
  weightTable (A := A.Review Y k p) (D := .addr (A.transport Y k).ℓ)
    (A.rebuildLabel Y k p self) (fun _ => (1 : F))

def rebuildCost (v c v' c' : ℕ) :=
  24 * (A.Requests Y k p).width + 8 * Y.format.width + A.reviewCost Y k p v c v' c' +
    2 ^ Y.scheme.m * (2 ^ Y.scheme.h * (1 + A.rebuildWidth Y k p))

theorem rebuild_arity (self : B p) : wd (A.rebuildGate Y k p self).1 + wd (A.rebuildGate Y k p self).2.1 =
    A.rebuildWidth Y k p := by
  simp only [rebuildGate, weightTable, lookup, wd_word, rebuildWidth]
  rw [Format.width_addr]

variable {A Y k p}

abbrev Query.result (q : Query A Y k p) := q.R.write q.old q.fresh q.active (q.R.links q.old q.fresh q.M)

theorem Query.rebuild_net {u v c v' c' : ℕ} {L : Set (Table F)} {I : Type*}
    (hu : 3 ≤ u) (ha : Y.scheme.h ≤ D.scheme.h)
    (ht : Access F u L (D.scheme.m + D.scheme.d) v c)
    (hv : 2 ^ D.scheme.d * D.scheme.m + 2 ^ D.scheme.h * A.ℓ ≤ v)
    (ht' : Access F u L (Y.scheme.m + Y.scheme.d) v' c')
    (hv' : (Inspect.Packet D.scheme.m D.scheme.d p Y.scheme.h (A.bundle Y k p)).width ≤ v')
    (parent : B Y.scheme.m → B D.scheme.m) (step : B p → Option (B D.scheme.d))
    (Q : I → Query A Y k p) (self : B p)
    (nav : ∀ i j l, (Q i).M.nav j l = (step l).elim (parent j) (D.nav (Q i).old.1 (parent j)))
    (oldRecip : ∀ i, Fmt.Reciprocal (.vec D.scheme.h (.addr D.scheme.ℓ)) (Q i).old.1.1)
    (newRecip : ∀ i, Fmt.Reciprocal (.vec Y.scheme.h (.addr Y.scheme.ℓ)) (Q i).fresh.1)
    (back : ∀ i j, (Q i).M.nav j self = (Q i).R.parent j)
    (fit : A.rebuildWidth Y k p ≤ u) (allow : A.rebuildGate Y k p self ∈ L) :
    Assembly.Computes F u L (A.Requests Y k p) (A.transport Y k).format
      (fun i => (Q i).requests) (fun i => (Q i).result) (fun _ => 1)
      (A.rebuildCost Y k p v c v' c') := by
  let X := A.Requests Y k p
  let E := A.Review Y k p
  let H := Format.addr (A.transport Y k).ℓ
  let μ := A.rebuildLabel Y k p self
  have hwidth : E.width + H.width = A.rebuildWidth Y k p := by rw [show H.width = _ from Format.width_addr _]; rfl
  have localMap : Map F u L E H μ (1 + A.rebuildWidth Y k p) := by
    rw [← hwidth, ← add_assoc]
    exact Kernel.lookup (hwidth.le.trans fit) allow
  have inspect := review_net hu ha ht hv ht' hv' parent step Q self nav oldRecip newRecip
  have decode := Map.vec (t := Y.scheme.m) _ (fun _ =>
    Map.vec (t := Y.scheme.h) _ (fun _ => localMap))
  have codes := inspect.comp (Computes.of_map decode (y := fun i => (Q i).result.2) (by
    intro i
    funext j t
    exact congrArg (A.record Y k).serial ((Q i).rebuild_eq self (back i) j t)))
  have keep : Circuit F X Y.format (fun r => r.2.1) (X.width + 2 * Y.format.width) :=
    Circuit.project (Sum.inr ∘ Sum.inl) (fun _ _ => rfl)
  have view := Computes.of_map (x := fun i => (Q i).requests) (L := L) (Map.circuit hu keep) (fun _ => rfl)
  have h := view.pair hu codes
  simp only [mul_one] at h
  exact h.mono (by unfold rebuildCost; unfold X; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F]

namespace BatchDescent.Trail.Move
variable {S U : Scheme F} {k : ℕ}

abbrev sweep (M : Move S U k) : Move S U.sweep k := ⟨M.nav, M.read⟩

theorem Agrees.sweep {x y : Wire} {G H : Diagram F x y}
    {r : S.format.obj} {s : U.format.obj} {M : Move S U k}
    {p : S.Presentation r G} {q : U.Presentation s H}
    (h : M.Agrees p q) : M.sweep.Agrees p q.sweep := by
  have hb (j : slots x ⊕ slots y) : (q.sweep.boundary j).val = (q.boundary j).val := by
    cases j with
    | inl i => exact q.sweep_end (.inl (.inl i))
    | inr i => exact q.sweep_end (.inr (.inl i))
  constructor
  · intro j
    rw [hb]
    exact h.mapped j
  · intro w hw
    obtain ⟨j, hj⟩ := h.active w hw
    exact ⟨j, by rw [hb]; exact hj⟩

end BatchDescent.Trail.Move

namespace Assembly.Attachment
variable {D Y : Template F} {A : Attachment D} {k p : ℕ}

namespace Relocation

abbrev sweep (R : A.Relocation Y k) : A.Relocation Y.sweep k := ⟨R.parent, R.prev⟩

variable {T : Type} [Fintype T] {x y a b : Wire} {u v : ℕ} {L : Fringe x y T}
  {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v} {Z : Border F T a b x y}
  {r : A.format.obj} {s : Y.format.obj} {q : A.Encloses r G Z} {e : Y.Encodes s H}

theorem Moves.sweep {R : A.Relocation Y k} {slot : T → B k} (h : R.Moves q e slot) :
    R.sweep.Moves q e.sweep slot := ⟨h.positive, h.iff⟩

theorem WriteActive.sweep {live : B Y.scheme.m → B Y.scheme.h → Bool} (h : WriteActive e live) :
    WriteActive e.sweep live := h

end Relocation

abbrev Query.sweep (q : A.Query Y k p) : A.Query Y.sweep k p :=
  ⟨q.R.sweep, q.M.sweep, q.old, q.fresh, q.active⟩

def Query.sweep_weight (q : A.Query Y k p) : F := Fmt.weight Y.scheme.scalar q.fresh.1

def sweepCost (A : Attachment D) (Y : Template F) (k p : ℕ) :=
  4 * A.format.width +
    (updateCost Y.scheme.m Y.scheme.d Y.scheme.h (.addr Y.scheme.ℓ) (.addr Y.scheme.ℓ) +
      4 * (Format.vec Y.scheme.m Y.header).width +
      4 * (Format.vec Y.scheme.m (.vec Y.scheme.h (.pair .bit (A.orders Y k p)))).width)

theorem Query.sweep_net {u : ℕ} {L : Set (Table F)} {I : Type*}
    (q : I → A.Query Y k p) (hu : 3 ≤ u) (ha : 2 * Y.scheme.ℓ ≤ u)
    (hl : BatchDescent.Snapshot.sweepTable Y ∈ L) :
    Assembly.Computes F u L (A.Requests Y k p) (A.Requests Y.sweep k p)
      (fun i => (q i).requests) (fun i => (q i).sweep.requests)
      (fun i => (q i).sweep_weight) (A.sweepCost Y k p) := by
  let B := Format.addr Y.scheme.ℓ
  let V := Format.vec Y.scheme.m (.vec Y.scheme.h (.pair .bit (A.orders Y k p)))
  have step := update (m := Y.scheme.m) (d := Y.scheme.d) (h := Y.scheme.h) (A := B) (D := B)
    id Y.scheme.scalar hu (by simpa [B, two_mul] using ha) hl
  have keep (X : Format) := Action.of_map (Map.circuit (L := L) hu (Circuit.id F X))
  have run := (keep A.format).par ((step.par (keep (.vec Y.scheme.m Y.header))).par (keep V))
  simp only [one_mul, mul_one] at run
  exact Computes.of_action run (fun _ => rfl) (fun _ => rfl)

end Assembly.Attachment
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Query
open Packing Coloring BatchDescent
open scoped Classical

variable {F : Type} [Field F] {T : Type} [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D}
  {k m u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v}
  {Z : Border F T a b x y} (q : A.Query Y k m)
  {old : A.Encloses q.old G Z} {fresh : Y.Encodes q.fresh H} {slot : T → B k}
  (h : q.R.Moves old fresh slot) (ok : Relocation.WriteActive fresh q.active)
  (move : q.M.Agrees old.core.post.toPresentation fresh.post.toPresentation) (full : Y.full = true)

def apply : (A.transport Y.sweep k).Data a b v :=
  ⟨T, x, y, L, H.sweep, Z, q.sweep.result, h.sweep.enclose ok.sweep move.sweep full⟩

theorem fits {height : ℕ} (fit : A.scheme.Fits (A.rows q.old) (volume a b D.scheme.m) height) :
    (q.apply h ok move full).Fits height :=
  h.sweep.fits ok.sweep move.sweep full fit

theorem floor {w : ℕ} (low : ∀ j, w ≤ fresh.post.toPresentation.borderWidth j) :
    ∀ j, w ≤ (q.apply h ok move full).q.core.post.toPresentation.borderWidth j := low

theorem spare {δ : ℝ} {N : ℕ} (hd : 0 < δ) (charge : ∀ t, δ ≤ L.scale * L.charge t)
    (bound : ∀ v i, H.load v i ≤ (N : ℝ) * δ) :
    A.Sparse Y.sweep k N (q.apply h ok move full).raw :=
  q.sweep.R.sparse (q.apply h ok move full).q hd charge bound

theorem exterior (j : slots a ⊕ slots b) :
    let v := ((q.apply h ok move full).q.pres.boundary j).val
    let w := (old.pres.boundary j).val
    q.sweep.R.kept q.old v.1.1 = some w.1.1 ∧ v.1.2 = A.outer Y.sweep w.1.2 ∧ v.2.val = w.2.val :=
  h.sweep.exterior_pin ok.sweep move.sweep full j

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Query
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
open Coloring

private theorem localWidth : Short (fun i => Prepare.arity i.S i.w) := by
  have base : Short Size.T := BatchDescent.Phase.Poly.of_le Size.t_two fun _ => le_rfl
  refine ((num 64).short.mul base).mono fun i => ?_
  have h := arity_le i
  unfold arity Dictionary.arity at h
  omega

private theorem key : Short (fun i => (Prepare.key i.S).width) :=
  localWidth.mono fun _ => Nat.le_add_right ..
private theorem answer : Short (fun i => (Prepare.answer i.S i.w).width) :=
  localWidth.mono fun _ => Nat.le_add_left ..

private theorem pair {A D : Size → Format}
    (a : Work (fun i => (A i).width)) (b : Work (fun i => (D i).width)) :
    Work (fun i => ((A i).pair (D i)).width) :=
  (a.add b).mono fun _ => (Format.width_pair ..).le

private theorem grid {A : Size → Format} (h : Short (fun i => (A i).width)) :
    Work (fun i => (Format.vec i.S.m (.vec i.n (A i))).width) :=
  (Work.spans h).mono fun _ => by rw [Format.width_vec, Format.width_vec, Size.spans, mul_assoc]

private theorem bothWidths : Work (fun i => (Prepare.both i.S i.w).width) := by
  have split (A D : Format) : A.width ≤ (A.pair (A.pair D)).width ∧
      D.width ≤ (A.pair (A.pair D)).width := by simp only [Format.width_pair]; omega
  have left : Short (fun i => (SpanPlan.header i.w i.p i.n).width) :=
    answer.mono fun _ => (split _ _).1
  have right : Short (fun i => (SpanPlan.header i.w 0 i.n).width) :=
    answer.mono fun _ => (split _ _).2
  exact pair (pair names (pair (grid left) (grid left))) (pair (grid left) (grid right))

private theorem traffic : Work (fun i => linkCost i.S) := by
  have f := ((num 100).long.add (m.add links.long)).pow 24
  exact format.add ((Work.hosts f).scale (num 512))

private theorem prepare : Work (fun i => Prepare.cost i.S i.w (linkCost i.S)) := by
  have mask : Work (fun i => (Flags i.S).width) :=
    (Work.hosts neighbors.long).mono fun _ => by
      rw [Flags, Format.width_vec, Format.width_vec, Format.width_bit, mul_one]
  have src := (pair format (pair names mask)).add ((pair names (grid key)).scale (num 34))
  have q := (((format.scale (num 5)).add format).add traffic).add src
  have slot := Work.spans (((num 1).short.add key).add answer)
  refine ((q.scale (num 4)).add ((names.scale (num 4)).add slot)).mono fun i => ?_
  unfold Prepare.cost Size.spans
  rw [mul_assoc i.hosts]

theorem order : Work orderCost := by
  have stage := ((pair names (grid answer)).add (bothWidths.scale (num 2))).add (emit.add project)
  exact ((format.scale (num 20)).add (prepare.add (stage.scale (num 4)))).add header

theorem terminal : Work (fun i => 8 * i.S.format.width + orderCost i + i.price) :=
  ((format.scale (num 8)).add order).add price

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal.Rates
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open Coloring
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {t V V' k' w z : ℕ}
  {peer : B (S.m + z) → B (S.m + z)} {send take : SpanPlan.Entries S.m w z S.spanRows}
  {b : SpanPlan.Entries S.m w 0 S.spanRows}

theorem shipment (h : Fits S r V t) (hx : S.Fits r V' k') (ok : S.Proper r) (hn : Neutral S r)
    (hw : height S t < w) (hw' : k' < w) (inner : Inner S r t peer send take)
    (hb : ∀ i j, (b i j).2.1.val = S.extent r i j) (ho : ∀ i j, (b i j).2.2 = j)
    (x : S.exposed r → Bool) :
    ∑ a, (((PeerLayout.S S.m V (height S t) S.m V (height S t) (2 ^ z))).kernel F ((Payload.Script.decode le_rfl (SpanPlan.emit peer (send, take))), a) a * ((PeerLayout.S S.m V (height S t) S.m V' k' 1)).kernel F ((Payload.Script.decode le_rfl (Outer.script (send, b))), a) (S.store r hx x)) * localValue h a = S.eval r x := by
  apply contract h hn x
  · intro a ha
    have hh : ((PeerLayout.S S.m V (height S t) S.m V (height S t) (2 ^ z))).Carries (Payload.Script.decode le_rfl (SpanPlan.emit peer (send, take))) a a := by
      by_contra he
      simp only [Channels.kernel, ite_eq_right he, zero_mul, ne_eq, not_true_eq_false] at ha
    exact ((inner.carries ok h hw a).mp hh).1
  · intro v
    have hi := inner.carries_store ok h hw v
    have he := Outer.correct h hx send b hw hw' inner.lengths hb ho v x
    simp only [Channels.kernel, hi, he, Scheme.Agrees]
    by_cases hext : ∀ i : S.exposed r, v i.val = x i
    · simp [hext]
    · simp only [hext, false_and, ite_false, mul_zero]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
open scoped Classical

variable {F : Type} [Field F] {S : Scheme F} {r : S.format.obj} {V t w V' k : ℕ}

theorem value_orders (h : Fits S r V t) (hx : S.Fits r V' k)
    (hp : S.Proper r) (hr : Fmt.Reciprocal (.vec S.h (.addr S.ℓ)) r)
    (hn : Neutral S r) (hw : height S t < w) (hk : k < w) (x : S.exposed r → Bool) :
    value S V t V' k (S.d + 1) w S.spanRows (orders S V t w r) (S.store r hx x) = S.eval r x := by
  have ht : t < w := (by unfold height at hw; omega)
  have he := shipment h hx hp hn hw hk (inner_plan S r hp hr ht) (outer_length S r h ht)
    (fun _ _ => rfl) x
  unfold value orders
  simp only [Header.correct h, Dictionary.weight_encode]
  exact he

end OAI.LinearAlgebra.MatrixExponent.Assembly.Terminal
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring History
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h} {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ}
    {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (t : D.Branch P a ha b k cost Δ C z σ hu) (M : Book D.scheme P z hz) (e cap : ℕ) (K : Template.Meter)

def lookupSeat (g : B a) (iv : B (((D.scheme.h - a)) + 1)) (live : Bool) (tags : B ((D.scheme.h - a)) → B (((D.scheme.h - a)) + 1))
    (l : B (((D.scheme.h - a)) + A.k)) : Option (B D.scheme.h × B A.k) :=
  let p := Match.rowIndex ((D.scheme.h - a)) A.k l
  if live = true ∧ tags p.1 = iv then some (D.position a ha g p.1, p.2) else none

def grouped : A.Relocation (D.after a Δ C M e cap K) (((D.scheme.h - a)) + A.k) where
  parent := D.parent a
  prev i j := A.lookupSeat (ha := ha) j (Match.rowIndex _ _ i).2 (D.childLive a t.r i)
    (D.tags a ha k cost Δ C t.r (D.parent a i) j)

def newSlot (s : t.T → B A.k) (i : t.T) : B (((D.scheme.h - a)) + A.k) :=
  (Match.rowIndex ((D.scheme.h - a)) A.k).symm (cellIndex _ (suffix a (t.G.park i).2), s i)

theorem slot_pos (s : t.T → B A.k) (hs : ∀ i, s i ≠ 0) (i : t.T) : A.newSlot t s i ≠ 0 := by
  intro he
  have hf : (Match.rowIndex ((D.scheme.h - a)) A.k 0).2 = 0 := by apply Fin.ext; simp [Match.rowIndex]
  have hit := congrArg (fun w => (Match.rowIndex ((D.scheme.h - a)) A.k w).2) he
  rw [newSlot, Equiv.apply_symm_apply, hf] at hit
  exact hs i hit

omit [Field F] in
private theorem position_iff (i : B a) (j : B ((D.scheme.h - a))) (t : Cell D.scheme.h) :
    D.position a ha i j = cellIndex _ t ↔
      i = cellIndex _ (ancestor ha t) ∧ j = cellIndex _ (suffix a t) := by
  unfold Template.position
  rw [(cellIndex _).injective.eq_iff, Equiv.symm_apply_eq]
  change (_, _) = (ancestor ha t, suffix a t) ↔ _
  rw [Prod.mk.injEq, Equiv.symm_apply_eq, Equiv.symm_apply_eq]

private theorem sameHost (i : t.T) :
    let w := splitAddr t.G.V a ha (t.G.park i)
    t.s.group.route t.s.matching (t.s.group.layout t.s.matching P t.i) w.1 w.2 =
      t.s.group.here w.1 w.2 := by
  intro w
  rcases t.s.group.route_cases t.s.matching (t.s.group.layout t.s.matching P t.i) w.1 w.2 with h|⟨f, h, _⟩
  · exact h
  · have hfixed : (t.G.regroup a ha).frozen w.1 := t.G.kept i
    exact (((t.G.regroup a ha).core f.val).1 (h.symm ▸ hfixed)).elim

variable (hc : Δ ≤ C)

theorem frozen_address (i : t.T) :
    let w := t.G.park i
    let g := ancestor ha w.2
    let j := suffix a w.2
    (t.layout hc).park i = ((w.1, (t.s.group.here (w.1, g) j).2), g) := by
  intro w g j
  exact congrArg (t.G.project a ha Δ C hc).place (sameHost t i)

theorem back_iff (slot : t.T → B A.k) (i : t.T) (u : B (D.size a)) (g : B a) (l : B (((D.scheme.h - a)) + A.k)) :
    (A.grouped t M e cap K).back (u, g, l) =
      some (t.p.post.host (t.G.park i).1, t.p.post.block (t.G.park i).2, slot i) ↔
    (u, g, l) = (Child.host t.p.post.host ((D.scheme.h - a)) ((t.layout hc).park i).1,
      cellIndex a ((t.layout hc).park i).2, A.newSlot t slot i) := by
  let w := t.G.park i
  let host := t.p.post.host w.1
  let block := cellIndex _ (ancestor ha w.2)
  let suf := cellIndex _ (suffix a w.2)
  let iv := (t.s.group.here (w.1, ancestor ha w.2) (suffix a w.2)).2
  let dest := Child.host t.p.post.host ((D.scheme.h - a)) (w.1, iv)
  let s := Match.rowIndex ((D.scheme.h - a)) A.k
  let r := Match.rowIndex D.scheme.m (((D.scheme.h - a)) + 1)
  have he : r dest = (host, intervalCode ((D.scheme.h - a)) iv) := Child.host_parts _ _
  have ht : D.tags a ha k cost Δ C t.r host block suf = intervalCode ((D.scheme.h - a)) iv := t.s.tags _ _ _
  have hv : D.childLive a t.r dest = true := (D.child_live a t.p _).mpr ⟨_, rfl⟩
  rw [frozen_address t hc i, t.p.block]
  change Option.map (Prod.mk (r u).1)
    (if D.childLive a t.r u = true ∧ D.tags a ha k cost Δ C t.r (r u).1 g (s l).1 = (r u).2
     then some (D.position a ha g (s l).1, (s l).2) else none) =
      some (host, cellIndex _ w.2, slot i) ↔ (u, g, l) = (dest, block, s.symm (suf, slot i))
  constructor
  · intro h
    split_ifs at h with hh
    · obtain ⟨hu, hg, hslot⟩ := (by simpa only [Option.map_some, Option.some.injEq, Prod.mk.injEq] using h)
      obtain ⟨hg', hs'⟩ := (position_iff g _ _).mp hg
      have hi : (r u).2 = intervalCode ((D.scheme.h - a)) iv := by rw [← hh.2, hu, hg', hs']; exact ht
      exact Prod.ext (r.injective ((Prod.ext hu hi).trans he.symm))
        (Prod.ext hg' (s.eq_symm_apply.mpr (Prod.ext hs' hslot)))
    · cases h
  · intro eq
    simp only [Prod.mk.injEq] at eq
    rw [eq.1, eq.2.1, eq.2.2, he, Equiv.apply_symm_apply]
    simp only [ht, hv, and_self, ite_true, Option.map_some, Option.some.injEq, Prod.mk.injEq, true_and, and_true]
    exact (position_iff _ _ _).mpr ⟨rfl, rfl⟩

variable (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hd : 0 < Δ)
    (rm : (t.state hb).Room e) (ready : t.Ready hb hc M rm cap) (valid : K.Valid (t.layout hc))
    {x y : Wire} {Z : Border F t.T x y t.x t.y} {labels : A.label.obj}
    (q : A.Encloses (t.r, labels) t.G Z)

theorem grouped_moves (h : q.core = t.p) :
    (A.grouped t M e cap K).Moves q (t.encodes hb hc M rm cap K hd ready valid) (A.newSlot t q.slot) where
  positive := A.slot_pos t q.slot q.positive
  iff := by
    rintro ⟨u, g, l⟩ i
    rw [q.frozen, h]
    exact A.back_iff t M e cap K hc q.slot i u g l

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring History Window State.Board
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h} {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ}
    {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (M : Book D.scheme P z hz) (cap : ℕ) (K : Template.Meter)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)

abbrev Supplement (a e : ℕ) := (D.Pointers e).pair (.vec (D.scheme.h - a + A.k) A.pointer)

def supplement (t : (D.Branch P a ha b k cost Δ C z σ hu)) (rm : (t.state hb).Room e) :
    (Tile.output D.scheme.m a ((D.scheme.h - a)) (A.Supplement a e)).obj :=
  fun i j => ((t.move hb hc M rm cap).commands i j, (A.grouped t M e cap K).flags i j)

private theorem tag_eq (s t : (D.Branch P a ha b k cost Δ C z σ hu)) (v : Site (s.G.V × Cell a) ((D.scheme.h - a))) (w : Site (t.G.V × Cell a) ((D.scheme.h - a)))
    (he : ((s.board hb).recenter v).look = ((t.board hb).recenter w).look) :
    D.tags a ha k cost Δ C s.r (s.p.post.host v.1.1) (cellIndex a v.1.2) =
      D.tags a ha k cost Δ C t.r (t.p.post.host w.1.1) (cellIndex a w.1.2) := by
  have hh := source_eq he (related_root.widen (by decide : 0 ≤ 2))
  exact congrArg (fun z : (D.WithCount a b).obj => fun i => (z.1.2.2.2.1 i).1) hh

theorem flags_eq (s t : (D.Branch P a ha b k cost Δ C z σ hu)) (v : Site (s.G.V × Cell a) ((D.scheme.h - a))) (w : Site (t.G.V × Cell a) ((D.scheme.h - a)))
    (he : ((s.board hb).recenter v).look = ((t.board hb).recenter w).look) :
    (A.grouped s M e cap K).flags (Child.host s.p.post.host ((D.scheme.h - a)) (v.1.1, v.2)) (cellIndex a v.1.2) =
      (A.grouped t M e cap K).flags (Child.host t.p.post.host ((D.scheme.h - a)) (w.1.1, w.2)) (cellIndex a w.1.2) := by
  have hv := (D.child_live a s.p _).mpr ⟨(v.1.1, v.2), rfl⟩
  have hw := (D.child_live a t.p _).mpr ⟨(w.1.1, w.2), rfl⟩
  have hblock : v.1.2 = w.1.2 := (agrees he).2
  have hiv : intervalCode ((D.scheme.h - a)) v.2 = intervalCode ((D.scheme.h - a)) w.2 := (agrees he).1.key
  funext l
  simp only [Relocation.flags, grouped, Template.parent, Child.host_parts, hv, hw]
  rw [tag_eq hb s t v w he, hblock, hiv]

theorem flags_vacant (t : (D.Branch P a ha b k cost Δ C z σ hu)) (i : B (D.size a)) (j : B a) (hi : D.childLive a t.r i = false) :
    (A.grouped t M e cap K).flags i j = fun _ => A.tag none := by
  funext l
  simp [Relocation.flags, grouped, lookupSeat, hi]

variable {J : Type*} (ts : J → D.Branch P a ha b k cost Δ C z σ hu)
    (rm : ∀ i, ((ts i).state hb).Room e)

theorem issue (ready : ∀ i, (ts i).Ready hb hc M (rm i) cap) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = D.issueWidth a b Δ C M e cap K (A.Supplement a e) ∧
      ∀ {u v N l : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → D.issueWidth a b Δ C M e cap K (A.Supplement a e) ≤ u →
      Access F u L (D.scheme.m + D.scheme.d) v N → 2 ^ a * (Walks 8 D.scheme.d (D.WithCount a b)).width ≤ v →
      D.size a ≤ l → 2 ^ (Tile.radius D.scheme.d + ((D.scheme.h - a) + 1)) ≤ l → 2 ^ (D.degree a Δ C) ≤ l →
      Assembly.Computes F u L (D.Headed a b Δ C) (D.Issued a Δ C M e cap K (A.Supplement a e))
        (fun i => (ts i).head hb)
        (fun i => ((ts i).output hb hc M (rm i) cap K, A.supplement M cap K hb hc (ts i) (rm i)))
        (fun _ => 1) (D.issueCost a b Δ C M e cap K (A.Supplement a e) v N l) :=
  D.issue_net hb M cap K (A.Supplement a e) hc ts rm ready (fun i => A.supplement M cap K hb hc (ts i) (rm i))
    ((fun _ _ => BatchDescent.Trail.point D.scheme none), fun _ => A.tag none)
    (fun i j v w he => Prod.ext (Template.Branch.commands_eq (ready i) (ready j) he)
      (A.flags_eq M cap K hb _ _ v w he))
    (fun i x y hi => Prod.ext ((ts i).commands_vacant hb hc M (rm i) cap x y hi)
      (A.flags_vacant M cap K (ts i) x y hi))

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
open Packing Coloring History Window
open scoped Classical

variable {F : Type} [Field F] {D : Template F} (A : Attachment D)
    {P : Gadget F} {a : ℕ} {ha : a ≤ D.scheme.h} {b k : ℕ} {cost : ℝ} {Δ C z : ℕ} {σ : ℝ}
    {hu : 0 < P.b * z} {hz : 0 < z} {e : ℕ}
    (M : Book D.scheme P z hz) (cap : ℕ) (K : Template.Meter)
    (hb : Fintype.card (Branches.Tag P) ≤ 2 ^ b) (hc : Δ ≤ C)

def query (t : (D.Branch P a ha b k cost Δ C z σ hu)) (rm : (t.state hb).Room e) (labels : A.label.obj) :
    Query A (D.after a Δ C M e cap K) (D.scheme.h - a + A.k) (D.scheme.d + 1) where
  R := A.grouped t M e cap K
  M := t.move hb hc M rm cap
  old := (t.r, labels)
  fresh := t.output hb hc M rm cap K
  active i _ := D.childLive a t.r i

def groupedCost (a b Δ C : ℕ) (M : Book D.scheme P z hz) (e cap : ℕ)
    (K : Template.Meter) (v N l : ℕ) :=
  4 * A.format.width + D.issueCost a b Δ C M e cap K (A.Supplement a e) v N l +
    4 * ((A.format.pair (D.Issued a Δ C M e cap K (A.Supplement a e))).width +
      2 * (A.Requests (D.after a Δ C M e cap K) (D.scheme.h - a + A.k) (D.scheme.d + 1)).width)

theorem grouped_net {J : Type*} (ts : J → (D.Branch P a ha b k cost Δ C z σ hu)) (rm : ∀ i, ((ts i).state hb).Room e) (f : J → A.label.obj)
    (ready : ∀ i, (ts i).Ready hb hc M (rm i) cap) :
    ∃ table : Table F, wd table.1 + wd table.2.1 = D.issueWidth a b Δ C M e cap K (A.Supplement a e) ∧
      ∀ {u v N l : ℕ} {L : Set (Table F)},
      3 ≤ u → table ∈ L → D.issueWidth a b Δ C M e cap K (A.Supplement a e) ≤ u →
      Access F u L (D.scheme.m + D.scheme.d) v N → 2 ^ a * (Walks 8 D.scheme.d (D.WithCount a b)).width ≤ v →
      D.size a ≤ l → 2 ^ (Tile.radius D.scheme.d + ((D.scheme.h - a) + 1)) ≤ l → 2 ^ (D.degree a Δ C) ≤ l →
      Assembly.Computes F u L (A.format.pair (D.Headed a b Δ C)) (A.Requests (D.after a Δ C M e cap K) (D.scheme.h - a + A.k) (D.scheme.d + 1))
        (fun i => (((ts i).r, f i), (ts i).head hb))
        (fun i => (A.query M cap K hb hc (ts i) (rm i) (f i)).requests)
        (fun _ => 1) (A.groupedCost a b Δ C M e cap K v N l) := by
  obtain ⟨t, wt, run⟩ := A.issue M cap K hb hc ts rm ready
  refine ⟨t, wt, ?_⟩
  intro u v N l L h₃ ht hw access hv size radius degree
  have send := run h₃ ht hw access hv size radius degree
  let old (i : J) : A.format.obj := ((ts i).r, f i)
  have keep := Computes.of_map (x := old) (L := L) (Map.circuit h₃ (Circuit.id F A.format))
    (fun _ => rfl)
  let X := A.format.pair (D.Issued a Δ C M e cap K (A.Supplement a e))
  let wire (x : X.obj) : ((A.Requests (D.after a Δ C M e cap K) (D.scheme.h - a + A.k) (D.scheme.d + 1))).obj :=
    (x.1, x.2.1, fun i j => (((D.after a Δ C M e cap K)).live x.2.1 i, (x.2.2 i j).1 0, (x.2.2 i j).2))
  have pack : Circuit F X (A.Requests (D.after a Δ C M e cap K) (D.scheme.h - a + A.k) (D.scheme.d + 1)) wire (X.width + 2 * ((A.Requests (D.after a Δ C M e cap K) (D.scheme.h - a + A.k) (D.scheme.d + 1))).width) := by
    let pin : ((A.Requests (D.after a Δ C M e cap K) (D.scheme.h - a + A.k) (D.scheme.d + 1))).pins → X.pins
      | .inl w => .inl w
      | .inr (.inl w) => .inr (.inl w)
      | .inr (.inr (i, _, .inl w)) => .inr (.inl (.inr (i, .inl (.inl w))))
      | .inr (.inr (i, j, .inr (.inl w))) => .inr (.inr (i, j, .inl (0, w)))
      | .inr (.inr (i, j, .inr (.inr w))) => .inr (.inr (i, j, .inr w))
    exact Circuit.project pin (by rintro x (w|w|⟨i, j, w|w|w⟩) <;> rfl)
  have h := (keep.par send).comp (Computes.of_map (Map.circuit h₃ pack)
    (y := fun i => (A.query M cap K hb hc (ts i) (rm i) (f i)).requests) (fun _ => rfl))
  simp only [one_mul] at h
  exact h

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise

variable {G I : Type} [Group G] [MulAction G I]

abbrev Address (H : Finset G) (r : ℕ) := Σ b : Board H r, ↥b.1.2.edges
abbrev Socket (H : Finset G) (r R : ℕ) := Address H r × Bool × Fin R × ↥H

namespace Address
variable {H : Finset G} {r : ℕ} (e : Address H r)

def point (b : Bool) : e.1.Site := if b then e.2.val.2 else e.2.val.1

def word (b : Bool) : G := e.1.word (e.point b)

def test (x : Root G) (u : ↥H) : Prop :=
  x.see (u.val⁻¹ * e.word false) (e.word true) = true ∨
    x.see (u.val⁻¹ * e.word true) (e.word false) = true

def generator (hH : 1 ∈ H) (x : Root G) : ↥H :=
  if h : ∃ u, e.test x u then h.choose else ⟨1, hH⟩

theorem local_generator (hH : 1 ∈ H) : Root.Local (e.generator hH) := by
  have h (u : ↥H) : Root.Local (fun x => e.test x u) :=
    ((Root.local_see (u.val⁻¹ * e.word false) (e.word true)).pair
      (Root.local_see (u.val⁻¹ * e.word true) (e.word false))).map
        (fun p => p.1 = true ∨ p.2 = true)
  apply (Root.local_pi h).of_eq
  intro x y he
  unfold generator
  rw [he]

end Address

namespace Socket
variable {H : Finset G} {r R : ℕ}

def peer (a : Socket H r R) : Socket H r R := (a.1, !a.2.1, a.2.2)
def word (a : Socket H r R) : G := a.1.word a.2.1
def hop (a : Socket H r R) := a.peer.word * a.word⁻¹

@[simp] theorem peer_peer (a : Socket H r R) : a.peer.peer = a := by simp [peer]

end Socket

variable (H : Finset G) (hH : 1 ∈ H) (r : ℕ) (g : G) (hg : g ∈ H ^ r) {R : ℕ}

def address (e : (market (I := I) H hH r g hg).Edge) : Address H r :=
  ⟨board H hH r g hg e.1, e.2⟩

def attach (e : (market (I := I) H hH r g hg).Edge) (b : Bool) (j : Fin R) :
    I × Socket H r R :=
  let a := address H hH r g hg e
  (a.word b • e.1, a, b, j, a.generator hH ⟨I, e.1⟩)

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise

variable {G I : Type} [Group G] [MulAction G I]
    (H : Finset G) (hH : 1 ∈ H) (r : ℕ) (g : G) (hg : g ∈ H ^ r) {R : ℕ}
    (e : (market (I := I) H hH r g hg).Edge) (b : Bool) (j : Fin R)

theorem attach_owner :
    (attach H hH r g hg e b j).1 =
      if b then (market H hH r g hg).name e.1 e.2.val.2
      else (market H hH r g hg).name e.1 e.2.val.1 := by
  cases b <;> rfl

theorem attach_center :
    ((attach H hH r g hg e b j).2.word)⁻¹ • (attach H hH r g hg e b j).1 = e.1 :=
  inv_smul_smul _ _

theorem attach_peer :
    let t := attach H hH r g hg e b j
    attach H hH r g hg e (!b) j = (t.2.hop • t.1, t.2.peer) := by
  simp only [attach, Socket.hop, Socket.word, Socket.peer, mul_smul, inv_smul_smul]

theorem attach_inj (f : (market (I := I) H hH r g hg).Edge) (c : Bool) (k : Fin R)
    (he : attach H hH r g hg e b j = attach H hH r g hg f c k) :
    e = f ∧ b = c ∧ j = k := by
  have hc := attach_center H hH r g hg e b j
  rw [he, attach_center] at hc
  have ha := congrArg (fun i => i.2.1) he
  refine ⟨?_, congrArg (fun i => i.2.2.1) he, congrArg (fun i => i.2.2.2.1) he⟩
  rcases e with ⟨a, u⟩
  rcases f with ⟨a', u'⟩
  change a' = a at hc
  subst a'
  exact congrArg (Sigma.mk a) (eq_of_heq (Sigma.mk.inj ha).2)

theorem attach_link :
    let x := attach H hH r g hg e b j
    let y := attach H hH r g hg e (!b) j
    (x.2.2.2.2 : G) • x.1 = y.1 ∨ (x.2.2.2.2 : G) • y.1 = x.1 := by
  let q := address H hH r g hg e
  let c : Root G := ⟨I, e.1⟩
  have he : ∃ u, q.test c u :=
    ((Board.valid_choose H r hH g hg c).2.2.2.2 _ _).mp e.2.property
  have hu : q.test c (q.generator hH c) := by
    unfold Address.generator
    rw [dite_eq_left he]
    exact he.choose_spec
  simp only [Address.test, Root.see, Root.label, decide_eq_true_eq, mul_smul, inv_smul_eq_iff] at hu
  cases b
  · exact hu.symm.imp Eq.symm Eq.symm
  · exact hu.imp Eq.symm Eq.symm

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Socket
open scoped Classical Pointwise

variable {G I : Type} [Group G] [MulAction G I] {H : Finset G} {r R q : ℕ}
  (s : Socket H r R) (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r)
  (cnt : Decor G q → Address H r → ℕ)

def enabled (x : Decor G q) : Bool :=
  let y := x.shift s.word⁻¹
  decide (Board.choose H r hH g hg y.toRoot = s.1.1 ∧
    s.1.generator hH y.toRoot = s.2.2.2 ∧ s.2.2.1.val < cnt y s.1)

theorem local_enabled (hc : Decor.Local cnt) : Decor.Local (s.enabled hH g hg cnt) := by
  have hd := (Board.local_choose H r hH g hg).pair (s.1.local_generator hH)
  have hl := ((Decor.local_root hd).pair hc).map
    (fun p => decide (p.1.1 = s.1.1 ∧ p.1.2 = s.2.2.2 ∧ s.2.2.1.val < p.2 s.1))
  exact hl.shift s.word⁻¹

variable (mark : I → Fin (2 ^ q))

theorem enabled_at (i : I) :
    s.enabled hH g hg cnt ⟨⟨I, i⟩, mark⟩ = true ↔
      let c := s.word⁻¹ • i
      board H hH r g hg c = s.1.1 ∧ s.1.generator hH ⟨I, c⟩ = s.2.2.2 ∧
        s.2.2.1.val < cnt ⟨⟨I, c⟩, mark⟩ s.1 := by
  simp only [enabled, decide_eq_true_eq]
  rfl

theorem enabled_attach (e : (market (I := I) H hH r g hg).Edge) (b : Bool) (j : Fin R) :
    let a := attach H hH r g hg e b j
    a.2.enabled hH g hg cnt ⟨⟨I, a.1⟩, mark⟩ = true ↔
      j.val < cnt ⟨⟨I, e.1⟩, mark⟩ (address H hH r g hg e) := by
  dsimp only
  rw [enabled_at, attach_center]
  simp only [attach, address, true_and]

private theorem exists_edge (c : I) (hb : board H hH r g hg c = s.1.1) :
    ∃ e : (market (I := I) H hH r g hg).Edge, e.1 = c ∧ address H hH r g hg e = s.1 := by
  rcases s with ⟨⟨a, e⟩, b, j, u⟩
  change board H hH r g hg c = a at hb
  subst a
  exact ⟨⟨c, e⟩, rfl, rfl⟩

theorem of_enabled {i : I} (he : s.enabled hH g hg cnt ⟨⟨I, i⟩, mark⟩ = true) :
    ∃ e : (market (I := I) H hH r g hg).Edge,
      attach H hH r g hg e s.2.1 s.2.2.1 = (i, s) ∧
        s.2.2.1.val < cnt ⟨⟨I, e.1⟩, mark⟩ (address H hH r g hg e) := by
  obtain ⟨hb, hgen, hcount⟩ := (s.enabled_at hH g hg cnt mark i).mp he
  obtain ⟨e, hc, ha⟩ := exists_edge s hH g hg _ hb
  refine ⟨e, ?_, by rwa [hc, ha]⟩
  simp only [attach, ha, hc, hgen]
  exact Prod.ext (smul_inv_smul _ i) rfl

end OAI.LinearAlgebra.MatrixExponent.Routing.Socket
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open scoped Classical Pointwise
open Coloring

variable {G I : Type} [Group G] [MulAction G I] {H : Finset G} {r R p q : ℕ}

abbrev Bank (H : Finset G) (r R p : ℕ) := Socket H r R ↪ B p

namespace Bank
variable (bank : Bank H r R p)

def read (i : B p) : Option (Socket H r R) :=
  if h : ∃ s, bank s = i then some h.choose else none

@[simp] theorem read_slot (s : Socket H r R) : bank.read (bank s) = some s := by
  have h : ∃ t, bank t = bank s := ⟨s, rfl⟩
  rw [read, dite_eq_left h, bank.injective h.choose_spec]

theorem of_read {i : B p} {s : Socket H r R} (he : bank.read i = some s) : bank s = i := by
  unfold read at he
  split at he
  · rename_i h
    rw [← Option.some.inj he]
    exact h.choose_spec
  · cases he

def hop (j : B p) : G := (bank.read j).elim 1 Socket.hop

def generator (hH : 1 ∈ H) (j : B p) : ↥H :=
  (bank.read j).elim ⟨1, hH⟩ (fun s => s.2.2.2)

variable (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r) (cnt : Decor G q → Address H r → ℕ)

def program (x : Decor G q) (j : B p) : Bool × Bool × B p × B p :=
  match bank.read j with
  | none => (false, false, j, j)
  | some s => (s.enabled hH g hg cnt x, s.2.1, j, bank s.peer)

theorem program_local (hc : Decor.Local cnt) : Decor.Local (bank.program hH g hg cnt) := by
  apply Decor.local_pi
  intro j
  unfold program
  cases bank.read j with
  | none => exact ⟨∅, fun _ _ _ _ => rfl⟩
  | some s =>
    exact (s.local_enabled hH g hg cnt hc).map (fun b => (b, s.2.1, j, bank s.peer))

def orders (mark : I → B q) (a : I × B p) : Bool × Bool × I × B p :=
  let k := bank.program hH g hg cnt ⟨⟨I, a.1⟩, mark⟩ a.2
  (k.1, k.2.1, bank.hop k.2.2.1 • a.1, k.2.2.2)

def pin (e : (market (I := I) H hH r g hg).Edge) (b : Bool) (j : Fin R) : I × B p :=
  Prod.map id bank (attach H hH r g hg e b j)

theorem orders_pin (mark : I → B q) (e : (market (I := I) H hH r g hg).Edge)
    (b : Bool) (j : Fin R) (hj : j.val < cnt ⟨⟨I, e.1⟩, mark⟩ (address H hH r g hg e)) :
    bank.orders hH g hg cnt mark (bank.pin hH g hg e b j) =
      (true, b, bank.pin hH g hg e (!b) j) := by
  have he := (Socket.enabled_attach hH g hg cnt mark e b j).mpr hj
  simp only [orders, pin, Prod.map, id_eq, program, read_slot, hop, Option.elim_some, he]
  rw [attach_peer H hH r g hg e b j]
  rfl

theorem covered (mark : I → B q) (i : I × B p)
    (hi : (bank.orders hH g hg cnt mark i).1 = true) :
    ∃ (e : (market (I := I) H hH r g hg).Edge) (b : Bool) (j : Fin R),
      bank.pin hH g hg e b j = i ∧ j.val < cnt ⟨⟨I, e.1⟩, mark⟩ (address H hH r g hg e) := by
  rcases i with ⟨i, k⟩
  simp only [orders, program] at hi
  cases hr : bank.read k with
  | none => simp [hr] at hi
  | some s =>
    simp only [hr] at hi
    obtain ⟨e, he, hj⟩ := s.of_enabled hH g hg cnt mark hi
    exact ⟨e, s.2.1, s.2.2.1, by simp [pin, he, bank.of_read hr], hj⟩

end Bank
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Bank
open Coloring Transport
open scoped Classical Pointwise

variable {G I : Type} [Group G] [MulAction G I] {H : Finset G} {r R p q h : ℕ}
  (bank : Bank H r R p) (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r)

def endpoints (m : (market (I := I) H hH r g hg).Edge → ℕ) (hr : ∀ e, m e ≤ R) :
    Protocol.End m ↪ I × B p where
  toFun a := bank.pin hH g hg a.1.1 a.2 (a.1.2.castLE (hr _))
  inj' := by
    rintro ⟨⟨e, j⟩, b⟩ ⟨⟨f, k⟩, c⟩ he
    have hx := congrArg Prod.fst he
    have hh : attach H hH r g hg e b (j.castLE (hr e)) =
        attach H hH r g hg f c (k.castLE (hr f)) :=
      Prod.ext hx (bank.injective (congrArg Prod.snd he))
    obtain ⟨rfl, rfl, eq⟩ := attach_inj H hH r g hg e b _ f c _ hh
    have hk : j = k := Fin.ext (congrArg (fun x : Fin R => x.val) eq)
    subst k
    rfl

variable [MulAction G (Site h)] (cnt : Decor G q → Address H r → ℕ)
    (mark : Site h → B q) (m : (market (I := Site h) H hH r g hg).Edge → ℕ)

def placement (hr : ∀ e, m e ≤ R)
    (hc : ∀ e, cnt ⟨⟨Site h, e.1⟩, mark⟩ (address H hH r g hg e) = m e)
    (group : Port h p → ℕ)
    (same : ∀ x y i j, bank.generator hH i = bank.generator hH j →
      (bank.generator hH i).val • x = y → group (x, i) = group (y, j))
    (a : Orders h p) (ha : a = bank.orders hH g hg cnt mark) :
    Protocol.Placement
      (fun e => (market H hH r g hg).name e.1 e.2.val.1)
      (fun e => (market H hH r g hg).name e.1 e.2.val.2) m group a where
  embed := bank.endpoints hH g hg m hr
  owner i := attach_owner H hH r g hg _ _ (i.1.2.castLE (hr _))
  cmd i := by
    rw [ha]
    apply bank.orders_pin
    rw [hc]
    exact i.1.2.isLt
  cover i hi := by
    rw [ha] at hi
    obtain ⟨e, b, j, he, hj⟩ := bank.covered hH g hg cnt mark i (Finset.mem_filter.mp hi).2
    rw [hc] at hj
    exact ⟨⟨⟨e, ⟨j.val, hj⟩⟩, b⟩, he⟩
  group i := by
    let j := i.1.2.castLE (hr i.1.1)
    let x := attach H hH r g hg i.1.1 i.2 j
    let y := attach H hH r g hg i.1.1 (!i.2) j
    have hgen (k : Socket H r R) : bank.generator hH (bank k) = k.2.2.2 := by
      simp [generator]
    have he : bank.generator hH (bank x.2) = bank.generator hH (bank y.2) := by
      rw [hgen, hgen]; rfl
    change group (y.1, bank y.2) = group (x.1, bank x.2)
    rcases attach_link H hH r g hg i.1.1 i.2 j with h | h
    · exact (same _ _ _ _ he (by rw [hgen]; exact h)).symm
    · exact same _ _ _ _ he.symm (by rw [hgen]; exact h)

end OAI.LinearAlgebra.MatrixExponent.Routing.Bank
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S]
  [Fintype I] [DecidableEq I] {N M : ℕ} {ρ : ℝ} {A : Finset (Tensor K S)}
  (a : Atlas N A M ρ) (m R : ℕ)

namespace Atlas

abbrev Film (k : ℕ) := Σ s : Shape N, a.Timeline m R s k

instance (k : ℕ) : Fintype (a.Film m R k) := Fintype.ofFinite _

def frame {k : ℕ} (x : a.Film m R (k + 1)) : Σ s : Shape N, a.Cell m R s :=
  ⟨x.1, x.2.1, x.2.2.1, a.start m R _ _ x.2.2.2⟩

def tail {k : ℕ} (x : a.Film m R (k + 1)) : a.Film m R k := ⟨x.1, x.2.2.2⟩

def Watch (t μ d : ℕ) (v : Mask N t A) :
    (k : ℕ) → a.Film m R k → (Fin (2 ^ t) → a.Film m R k) → Prop
  | 0, _, _ => True
  | k + 1, x, y =>
    a.test m t R μ d (a.frame m R x, v) (fun j => (a.frame m R (y j), v)) ∧
      Watch t μ d v k (a.tail m R x) (fun j => a.tail m R (y j))

abbrev bits (k : ℕ) := Fintype.card (a.Film m R k)
abbrev Symbol (k : ℕ) := Fin (2 ^ a.bits m R k)

def write {k : ℕ} : a.Film m R k ↪ a.Symbol m R k := Coloring.encode _

def Accept (t μ d k : ℕ) (s : Shape N) (v : Mask N t A)
    (x : a.Symbol m R k) (y : Fin (2 ^ t) → a.Symbol m R k) : Prop :=
  ∃ (u : a.Timeline m R s k) (w : Fin (2 ^ t) → a.Film m R k),
    a.write m R ⟨s, u⟩ = x ∧ (∀ j, a.write m R (w j) = y j) ∧
      (∀ j, (a.start m R s k u j).val = 0) ∧ a.Watch m R t μ d v k ⟨s, u⟩ w

end Atlas

namespace Market
variable (b : Market I N) {t : ℕ} (g : b.Ports t) (μ d : ℕ)

def film {k : ℕ} (x : b.Logset a m R k) (i : I) : a.Film m R k := ⟨_, x i⟩

theorem watch_iff (k : ℕ) (x : b.Logset a m R k) :
    (∀ i, a.Watch m R t μ d (b.mask A g i) k (b.film a m R x i)
      (fun j => b.film a m R x (g.addr j i))) ↔ b.checkedLog a μ d m R k x := by
  induction k with
  | zero => simp [Atlas.Watch, checkedLog]
  | succ k ih =>
    let y (i : I) := (x i).2.2
    let c (i : I) : a.Cell m R (b.code i) := ((x i).1, (x i).2.1, a.start m R _ _ (y i))
    simp only [Atlas.Watch, checkedLog, forall_and]
    exact and_congr (b.checked a g c μ d) (ih y)

def selector (k : ℕ) (u : b.Path a μ d m k 0) : I → a.Symbol m R k :=
  a.write m R ∘ b.film a m R (b.encodeLog a μ d m R k 0 u)

theorem selector_injective (k : ℕ) : Function.Injective (b.selector a m R μ d k) := by
  intro u v h
  apply b.encodeLog_injective a μ d m R k 0
  exact funext fun i => eq_of_heq (Sigma.mk.inj ((a.write m R).injective (congrFun h i))).2

def Legal (k : ℕ) (z : I → a.Symbol m R k) :=
  ∀ i, a.Accept m R t μ d k (b.code i) (b.mask A g i) (z i) (fun j => z (g.addr j i))

variable [Nonempty S] (room : a.Room m) (hm : 1 ≤ M) (hd : d ≤ M) (k : ℕ)
  (hk : k * rateBound a m ≤ R)

include room hm hd hk in
theorem legal_iff (z : I → a.Symbol m R k) :
    b.Legal a m R g μ d k z ↔ ∃ u, b.selector a m R μ d k u = z := by
  have hbound : ∀ i : b.Request A, (0 : ℕ) + k * rateBound a m ≤ R := fun _ => by
    rw [zero_add]
    exact hk
  have h := b.encodeLog_spec a μ d m R room hm hd k 0 hbound
  constructor
  · intro hz
    choose x y hx hy h₀ hvalid using hz
    have he (i) : y i = fun j => b.film a m R x (g.addr j i) :=
      funext fun j => (a.write m R).injective ((hy i j).trans (hx _).symm)
    have hv : b.checkedLog a μ d m R k x := (b.watch_iff a m R g μ d k x).mp fun i => by
      rw [← he]
      exact hvalid i
    obtain ⟨u, hu⟩ := (h x).mp ⟨funext fun i => funext (h₀ i), hv⟩
    exact ⟨u, by unfold selector; rw [hu]; exact funext hx⟩
  · rintro ⟨u, rfl⟩
    let x := b.encodeLog a μ d m R k 0 u
    obtain ⟨h₀, hv⟩ := (h x).mpr ⟨u, rfl⟩
    exact fun i => ⟨x i, fun j => b.film a m R x (g.addr j i), rfl, fun _ => rfl,
      fun j => congrFun (congrFun h₀ i) j, (b.watch_iff a m R g μ d k x).mpr hv i⟩

def branches : b.Path a μ d m k 0 ≃ {z // b.Legal a m R g μ d k z} := by
  have h := b.legal_iff a m R g μ d room hm hd k hk
  exact Equiv.ofBijective (fun u => ⟨_, (h _).mpr ⟨u, rfl⟩⟩)
    ⟨fun _ _ e => b.selector_injective a m R μ d k (congrArg Subtype.val e),
      fun z => let ⟨u, hu⟩ := (h _).mp z.property; ⟨u, Subtype.ext hu⟩⟩

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral Finset
open scoped Classical

variable {K S I : Type} [Field K] [Fintype S] [DecidableEq S] [Nonempty S]
  [Fintype I] [DecidableEq I] {N t M : ℕ} {ρ : ℝ} (A : Finset (Tensor K S))

namespace Market
variable (b : Market I N) (g : b.Ports t) (d M : ℕ)

def here (i : I) (x : (b.code i).Req A) : Bool :=
  decide (b.depot A g (b.request A i x) = ⟨i, x⟩)

omit [Nonempty S] [Fintype I] [DecidableEq I] [DecidableEq S] in
theorem request_inj (i : I) : Function.Injective (b.request A i) :=
  fun x y h => Sum.inl.inj (b.assign_injective A i (a₁ := .inl x) (a₂ := .inl y) (congrArg Sum.inl h))

theorem tally_here (i : I) (x : (b.code i).Req A) (e : (b.shape i).edges) :
    b.tally A d M g (b.request A i x) ⟨i, e⟩ =
      if b.here A g i x then (b.code i).route A d M x e else 0 := by
  by_cases h : b.depot A g (b.request A i x) = ⟨i, x⟩
  · rw [tally, h, ite_eq_left (show b.here A g i x = true from decide_eq_true h)]
    exact Stock.collect_inj (g := fun e => (⟨i, e⟩ : b.Edge))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2) _ _
  · rw [ite_eq_right (show b.here A g i x ≠ true from fun he => h (of_decide_eq_true he))]
    by_contra! hz
    have hi := Protocol.tally_origin A d M b g _ _ hz
    have hu := (b.depot_spec A g (b.request A i x)).1
    generalize b.depot A g (b.request A i x) = u at hi hu h
    rcases u with ⟨j, y⟩
    change j = i at hi
    subst j
    exact h (congrArg (fun v => (⟨i, v⟩ : b.Source A)) (b.request_inj A i hu))

theorem tally_at (z : b.Request A → ℕ) (i : I) (e : (b.shape i).edges) :
    (∑ x, b.tally A d M g x ⟨i, e⟩ * z x) =
      ∑ x, (if b.here A g i x then (b.code i).route A d M x e else 0) * b.localStock A z i x := by
  let U := univ.image (b.request A i)
  have zero (x : b.Request A) (hx : x ∉ U) : b.tally A d M g x ⟨i, e⟩ = 0 := by
    by_contra hz
    have hi := Protocol.tally_origin A d M b g _ _ hz
    have hu := (b.depot_spec A g x).1
    generalize b.depot A g x = u at hi hu
    rcases u with ⟨j, v⟩
    change j = i at hi
    subst j
    exact hx (mem_image.mpr ⟨v, mem_univ _, hu⟩)
  rw [← sum_subset (subset_univ U) (fun x _ hx => by rw [zero x hx, zero_mul])]
  rw [show U = univ.image (b.request A i) from rfl, sum_image (b.request_inj A i).injOn]
  exact sum_congr rfl fun x _ => congrArg (· * z (b.request A i x)) (b.tally_here A g d M i x e)

end Market
variable {A} (a : Atlas N A M ρ) (μ d m R : ℕ)

def Atlas.edgeCount (s : Shape N) (owner : s.Req A → Bool) (e : s.2.edges) :
    (k : ℕ) → a.Timeline m R s k → ℕ
  | 0, x => ∑ j, (if owner j then s.route A d M j e else 0) * (x.down j).val
  | k + 1, x => a.changeAt s m x.2.1 true (.inr e) + edgeCount s owner e k x.2.2

namespace Market
variable (b : Market I N) (g : b.Ports t)

omit [Fintype I] [Nonempty S] [DecidableEq S] in
private theorem read_core {E J : Type} [Fintype J] [DecidableEq J] [DecidableEq E]
    {T : J → Tensor K S} {H : ℝ} (q : Proposal T H)
    (f : J → I ⊕ E) (hf : Function.Injective f) (U : Finset J) (j : J) (e : E)
    (he : f j = .inr e) (u : (q.flex f U m).choice) :
    (q.flex f U m).core u e =
      q.output U (m + Fintype.card q.move.letter) u.val j := by
  change Stock.collect f _ (.inr e) = _
  rw [← he, Stock.collect_inj hf]

omit [Nonempty S] in
theorem step_count (p : b.Request A → ℝ) (i : I) (e : (b.shape i).edges)
    (u : (b.policy a p m).choice) :
    (b.policy a p m).core u ⟨i, e⟩ = a.changeAt (b.code i) m (b.record a p m u i) true (.inr e) := by
  let F (j : b.active a p) := (b.localMove a p m j).core (u j) ⟨i, e⟩
  change (∑ j, F j) = _
  have he (j : b.active a p) (hj : j.val ≠ i) : F j = 0 := by
    by_contra hn
    exact hj (b.core_owner a p m j (u j) _ hn)
  by_cases hi : i ∈ b.active a p
  · let j : b.active a p := ⟨i, hi⟩
    rw [Fintype.sum_eq_single j (fun k hk => he k fun h => hk (Subtype.ext h))]
    have hh := b.record_active a p m u j
    change b.record a p m u i = _ at hh
    rw [hh]
    let q := b.moveAt a p j
    refine (read_core m q (b.assign A i) (b.assign_injective A i) ((b.shape i).links A)
      (.inr e) ⟨i, e⟩ rfl (u j)).trans ?_
    congr
  · rw [sum_eq_zero (fun j _ => he j fun h => hi (h ▸ j.property))]
    rw [show b.record a p m u i = none from dite_eq_right hi]
    rfl

theorem edge_count (room : a.Room m) (hm : 1 ≤ M) (hd : d ≤ M)
    (k : ℕ) (z : b.Request A → ℕ) (hz : ∀ i, z i + k * rateBound a m ≤ R)
    (u : b.Path a μ d m k z) (i : I) (e : (b.shape i).edges) :
    Protocol.edges (b.payload A) (b.decision a μ d m) (b.tally A d M g) k z u ⟨i, e⟩ =
      a.edgeCount d m R (b.code i) (b.here A g i) e k (b.encodeLog a μ d m R k z u i) := by
  induction k generalizing z with
  | zero =>
    refine (b.tally_at A g d M z i e).trans ?_
    refine sum_congr rfl fun j _ => congrArg _ (min_eq_left ?_).symm
    exact (Nat.le_add_right _ _).trans (hz (b.request A i j))
  | succ k ih =>
    have hb (x) : b.after a μ d m z u.1 x + k * rateBound a m ≤ R := by
      have h := b.after_bound a μ d m room hm hd z u.1 x
      have hh := hz x
      rw [Nat.succ_mul] at hh
      unfold rateBound at hh ⊢
      omega
    exact congrArg₂ (· + ·) (b.step_count a m (b.stockPrice (M := M) μ d z) i e u.1)
      (ih _ hb u.2)

end Market
end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
open scoped Classical Pointwise

variable {K G J : Type} [Field K] [Group G] {U : J → Subgroup G} {g : G}
  (p : Parameters K U g)

structure Clock where
  height : ℕ
  μ : ℕ
  width : ℕ
  room : p.offers.Room (2 ^ height)
  wide : 4 ≤ width
  runs : ∀ (I : Type) [Fintype I] [Nonempty I] [MulAction G I],
    let b := p.balls I
    Runs (b.payload p.table) (b.cap p.table p.path p.limit)
      (b.decision p.offers μ p.path (2 ^ height)) (1203 * Fintype.card I * width) width 0 0

theorem has_clock : Nonempty p.Clock := by
  let _ : Nonempty p.sites := ⟨⟨1, p.start⟩⟩
  obtain ⟨h, μ, W, hm, _, hw, h⟩ := p.offers.schedule (p.path_pos.trans_le p.pay) p.pos
  exact ⟨⟨_, μ, W, hm, hw, fun I _ _ _ => h I (p.balls I) _ p.pay (p.frequent I)⟩⟩

variable {p} (c : p.Clock)
namespace Clock

abbrev batch := 2 ^ c.height
abbrev bound := c.width * Market.rateBound p.offers c.batch
abbrev bits := p.offers.bits c.batch c.bound c.width
abbrev Input := Decor G c.bits

variable {t : ℕ} (w : Fin (2 ^ t) → G)

def guard (x : c.Input) : Bool :=
  decide (p.offers.Accept c.batch c.bound t c.μ p.path c.width
    (Board.choose p.core p.radius p.unit g p.reach x.toRoot).1
    (observations p.table p.core p.radius p.unit g p.reach w x.toRoot)
    (x.mark (x.label 1)) (fun j => x.mark (x.label (w j))))

theorem guard_local : Decor.Local (c.guard w) := by
  have ha := Board.local_choose p.core p.radius p.unit g p.reach
  have hb := local_observations p.table p.core p.radius p.unit g p.reach w
  have hm : Decor.Local (fun x : c.Input => fun j => x.mark (x.label (w j))) :=
    Decor.local_pi fun j => Decor.local_mark _
  exact ((Decor.local_root (ha.pair hb)).pair ((Decor.local_mark 1).pair hm)).map fun y =>
    decide (p.offers.Accept c.batch c.bound t c.μ p.path c.width y.1.1.1 y.1.2 y.2.1 y.2.2)

variable (hw : Set.range w = offsets p.core p.radius)
  {I : Type} [Fintype I] [MulAction G I] (z : I → Fin (2 ^ c.bits))

abbrev path (I : Type) [Fintype I] [MulAction G I] :=
  (p.balls I).Path p.offers c.μ p.path c.batch c.width 0

def selector (u : c.path I) : I → Fin (2 ^ c.bits) :=
  (p.balls I).selector p.offers c.batch c.bound c.μ p.path c.width u

include hw in
theorem guard_iff :
    (∀ i, c.guard w ⟨⟨I, i⟩, z⟩ = true) ↔ ∃! u : c.path I, c.selector u = z := by
  let _ : Nonempty p.sites := ⟨⟨1, p.start⟩⟩
  let b := p.balls I
  let a := marketPorts (I := I) p.core p.radius p.unit g p.reach w hw
  have he (i) := observations_eq p.table p.core p.radius p.unit g p.reach w hw (i : I)
  have h : (∀ i, c.guard w ⟨⟨I, i⟩, z⟩ = true) ↔
      b.Legal p.offers c.batch c.bound a c.μ p.path c.width z := by
    unfold guard
    simp only [decide_eq_true_eq, he, Root.label, one_smul]
    rfl
  rw [h, b.legal_iff p.offers c.batch c.bound a c.μ p.path c.room
    (p.path_pos.trans_le p.pay) p.pay _ le_rfl]
  exact ⟨fun ⟨u, hu⟩ => ⟨u, hu, fun _ he =>
    b.selector_injective p.offers c.batch c.bound c.μ p.path c.width (he.trans hu.symm)⟩,
    fun h => h.exists⟩

end Clock
end OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing
open Spectral
open scoped Classical Pointwise

variable {G K S : Type} [Group G] [Field K] [Fintype S] [Nonempty S]
  (A : Finset (Tensor K S)) (H : Finset G) (r : ℕ) (hH : 1 ∈ H) (g : G) (hg : g ∈ H ^ r)
  {t : ℕ} (w : Fin (2 ^ t) → G) (j₀ : Fin (2 ^ t))

def owns (x : Root G) (u : Key (H ^ r).card A) : Bool :=
  decide (∀ j v, observations A H r hH g hg w x j u v = true →
    keys H r w A hH g hg x j₀ u ≤ keys H r w A hH g hg x j u)

theorem owns_local : Root.Local (owns A H r hH g hg w j₀) :=
  ((local_observations A H r hH g hg w).pair (local_keys H r w A hH g hg)).map
    fun p u => decide (∀ j v, p.1 j u v = true → p.2 j₀ u ≤ p.2 j u)

variable {I : Type} [MulAction G I] [Fintype I] [DecidableEq I]
  (hw : Set.range w = offsets H r) (h₀ : w j₀ = 1)

include h₀ in
theorem owns_here (i : I) (u : ((market H hH r g hg).code i).Req A) :
    let b := market H hH r g hg
    owns A H r hH g hg w j₀ ⟨I, i⟩ ⟨b.code i, u⟩ =
      b.here A (marketPorts H r hH g hg w hw) i u := by
  let b := market (I := I) H hH r g hg
  let P := marketPorts (I := I) H r hH g hg w hw
  let x := b.home A (b.request A i u)
  apply Bool.eq_iff_iff.mpr
  simp only [owns, Market.here, decide_eq_true_eq]
  rw [observations_eq A H r hH g hg w hw i]
  simp only [keys_eq H r w A hH g hg hw, h₀, one_smul]
  change (∀ j v, b.mask A P i j ⟨_, u⟩ v = true → P.key x i ≤ P.key x (P.addr j i)) ↔
    b.depot A P (b.requestOf A ⟨i, u⟩) = ⟨i, u⟩
  rw [b.depot_iff]
  constructor
  · intro h j hj v hv
    change j ∈ b.neighbors i at hj
    rw [← P.image] at hj
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.mp hj
    exact h _ ⟨_, v⟩ ((b.mask_test A P i l u v).mpr ⟨hl, hv.symm⟩)
  · intro h j v hv
    rw [Market.mask, decide_eq_true_eq] at hv
    obtain ⟨hj, a, c, he, _, hreq⟩ := hv
    have he' : u = a := eq_of_heq (Sigma.mk.inj he).2
    subst a
    exact h _ (b.overlap_neighbor A _ _ _ _ hreq) c hreq.symm

end OAI.LinearAlgebra.MatrixExponent.Routing
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
open scoped Classical Pointwise

variable {K G J : Type} [Field K] [Group G] {U : J → Subgroup G} {g : G}
  {p : Parameters K U g}

instance inhabitedSites : Nonempty p.sites := ⟨⟨1, p.start⟩⟩

namespace Clock

variable (c : p.Clock)
abbrev Spot := Address p.core p.radius
abbrev Index := Key (p.core ^ p.radius).card p.table

def read (v : Fin (2 ^ c.bits)) (here : Index (p := p) → Bool) (e : Spot (p := p)) : ℕ :=
  if h : ∃ x, p.offers.write c.batch c.bound ⟨e.1.1, x⟩ = v then
    p.offers.edgeCount p.path c.batch c.bound e.1.1 (fun u => here ⟨_, u⟩) e.2 c.width h.choose
  else 0

theorem read_eq (here : Index (p := p) → Bool) (e : Spot (p := p))
    (u : p.offers.Timeline c.batch c.bound e.1.1 c.width) :
    c.read (p.offers.write c.batch c.bound ⟨e.1.1, u⟩) here e =
      p.offers.edgeCount p.path c.batch c.bound e.1.1 (fun j => here ⟨_, j⟩) e.2 c.width u := by
  have h : ∃ x, p.offers.write c.batch c.bound ⟨e.1.1, x⟩ = p.offers.write c.batch c.bound ⟨e.1.1, u⟩ :=
    ⟨u, rfl⟩
  have he := (p.offers.write c.batch c.bound).injective h.choose_spec
  rw [read, dite_eq_left h, eq_of_heq (Sigma.mk.inj he).2]

variable {t : ℕ} (w : Fin (2 ^ t) → G) (j₀ : Fin (2 ^ t))

def count (x : c.Input) := c.read (x.mark (x.label 1))
  (owns p.table p.core p.radius p.unit g p.reach w j₀ x.toRoot)

theorem count_local : Decor.Local (c.count w j₀) :=
  ((Decor.local_mark 1).pair (Decor.local_root
    (owns_local p.table p.core p.radius p.unit g p.reach w j₀))).map (fun x => c.read x.1 x.2)

theorem count_bound : ∃ B : ℕ, ∀ x e, c.count w j₀ x e ≤ B := by
  let T := Fin (2 ^ c.bits) × (Index (p := p) → Bool) × Spot (p := p)
  let _ : Fintype T := Fintype.ofFinite _
  let f (v : T) := c.read v.1 v.2.1 v.2.2
  refine ⟨Finset.univ.sup f, fun x e => ?_⟩
  exact Finset.le_sup (f := f) (Finset.mem_univ (x.mark (x.label 1),
    owns p.table p.core p.radius p.unit g p.reach w j₀ x.toRoot, e))

variable (hw : Set.range w = offsets p.core p.radius) (h₀ : w j₀ = 1)
  {I : Type} [Fintype I] [MulAction G I]

def widthAt (u : c.path I) : (p.balls I).Edge → ℕ :=
  let b := p.balls I
  let a := marketPorts (I := I) p.core p.radius p.unit g p.reach w hw
  Protocol.edges (b.payload p.table) (b.decision p.offers c.μ p.path c.batch)
    (b.tally p.table p.path p.limit a) c.width 0 u

include h₀ in
theorem count_branch (u : c.path I) (e : (p.balls I).Edge) :
    c.count w j₀ ⟨⟨I, e.1⟩, c.selector u⟩ (address p.core p.unit p.radius g p.reach e) =
      c.widthAt w hw u e := by
  rcases e with ⟨i, e⟩
  let b := p.balls I
  let a := marketPorts (I := I) p.core p.radius p.unit g p.reach w hw
  let v := b.encodeLog p.offers c.μ p.path c.batch c.bound c.width 0 u i
  let here := owns p.table p.core p.radius p.unit g p.reach w j₀ ⟨I, i⟩
  let o := address p.core p.unit p.radius g p.reach (⟨i, e⟩ : b.Edge)
  have he : (fun j => here ⟨b.code i, j⟩) = b.here p.table a i :=
    funext fun j => owns_here _ _ _ _ _ _ w j₀ hw h₀ i j
  simp only [count, Root.label, one_smul]
  refine (c.read_eq here o v).trans ?_
  change p.offers.edgeCount _ _ _ (b.code i) (fun j => here ⟨b.code i, j⟩) e _ v = _
  rw [he]
  exact (b.edge_count p.offers c.μ p.path c.batch c.bound a c.room
    (p.path_pos.trans_le p.pay) p.pay _ _ (fun _ => by simp [bound]) u i e).symm

theorem width_total [Nonempty I] (u : c.path I) :
    (∑ e, c.widthAt w hw u e) ≤ 1203 * Fintype.card I * c.width := by
  let b := p.balls I
  let a := marketPorts (I := I) p.core p.radius p.unit g p.reach w hw
  have h := Protocol.edges_cost (b.payload p.table) (b.decision p.offers c.μ p.path c.batch)
    (b.tally p.table p.path p.limit a) (b.tally_cost _ _ _ _ (p.ready I) p.local_supply) (c.runs I) u
  rw [zero_add] at h
  change (↑(∑ e, c.widthAt w hw u e) : ℝ) ≤ _ at h
  exact_mod_cast h

end Clock
end OAI.LinearAlgebra.MatrixExponent.Routing.Parameters
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Routing

open Coloring Transport
open scoped Classical Pointwise

variable {F G J : Type} [Field F] [Group G] {U : J → Subgroup G} {g : G}
    (a : Parameters F U g)

structure Rig where
  clock : a.Clock
  t : ℕ
  w : B t → G
  hw : Set.range w = offsets a.core a.radius
  j₀ : B t
  h₀ : w j₀ = 1
  R : ℕ
  bound : ∀ x e, clock.count w j₀ x e ≤ R
  p : ℕ
  bank : Bank a.core a.radius R p

theorem Parameters.rig : Nonempty (Rig a) := by
  obtain ⟨c⟩ := a.has_clock
  obtain ⟨t, w, hw⟩ := exists_offsets a.core a.radius a.unit
  have hx : (1 : G) ∈ Set.range w := by
    rw [hw]
    have h := Finset.one_mem_pow (n := a.radius) a.unit
    change 1 ∈ a.core ^ a.radius * (a.core ^ a.radius)⁻¹
    simpa only [inv_one, mul_one] using Finset.mul_mem_mul h (Finset.inv_mem_inv h)
  obtain ⟨j, hj⟩ := hx
  obtain ⟨R, hR⟩ := c.count_bound w j
  let V := Socket a.core a.radius R
  let _ : Fintype V := Fintype.ofFinite V
  exact ⟨⟨c, t, w, hw, j, hj, R, hR, _, Coloring.encode V⟩⟩

namespace Rig
variable {a} (s : Rig a) {I : Type} [Fintype I] [MulAction G I]

abbrev count := s.clock.count s.w s.j₀
abbrev widthAt (u : s.clock.path I) := s.clock.widthAt s.w s.hw u

theorem bounded (u : s.clock.path I) (e : (a.balls I).Edge) : s.widthAt u e ≤ s.R := by
  rw [widthAt, ← s.clock.count_branch s.w s.j₀ s.hw s.h₀]
  exact s.bound _ _

def endpoints (u : s.clock.path I) : Protocol.End (s.widthAt u) ↪ I × B s.p :=
  s.bank.endpoints a.unit g a.reach (s.widthAt u) (s.bounded u)

def program {l : ℕ} (f : s.clock.Input → B l) (x : s.clock.Input) : Decor.Plan l s.p s.p :=
  (f x, s.bank.program a.unit g a.reach s.count x)

theorem program_local {l : ℕ} {f : s.clock.Input → B l} (hf : Decor.Local f) :
    Decor.Local (s.program f) :=
  hf.pair (s.bank.program_local a.unit g a.reach s.count (s.clock.count_local s.w s.j₀))

end Rig
end OAI.LinearAlgebra.MatrixExponent.Routing
end
end
