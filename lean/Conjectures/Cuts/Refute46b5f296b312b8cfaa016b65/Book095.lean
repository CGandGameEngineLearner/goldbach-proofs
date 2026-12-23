import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book092
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case.Child
open Coloring Assembly Width BatchDescent

variable {κ : Type} [Field κ] {b d B : ℕ} {N : (i : Case κ b d B) → Template i.F}
  {δ j p : Case κ b d B → ℕ} (h : Child N δ) (hj : Short (fun i => 2 ^ j i)) (hp : Short (fun i => 2 ^ p i))

include h in
theorem payload : Total (fun i : (Case κ b d B) => (Attachment.payload i.x i.y i.payload (N i).scheme.m).width) := by
  have u := (h.cost (long_const 1).row).total
  have v : Total (fun i : (Case κ b d B) => (wd i.x + wd i.y) * 1) := (outer_const 1).total
  refine (((u.add v).scale 2).left (loads.add (outer_const 1))).mono fun i => ?_
  simpa only [mul_one, Attachment.payload, Attachment.volume, add_assoc] using Fmt.width_payload (N i).scheme.m
    (Attachment.volume i.x i.y (N i).scheme.m) i.payload

include h hj in
theorem transport : Short (fun i : (Case κ b d B) => (i.A.transport (N i) (j i)).ℓ) := by
  have t : Short (fun i : (Case κ b d B) => 2 ^ (i.A.spanBits (N i))) := expMax ports.short h.spans
  have member : Short (fun i : (Case κ b d B) => i.A.member.width) := pair bit (pair (addr labels) (addr stations.short.of_exp))
  have target := pair (addr h.neighbors.of_exp) (pair (addr hj.of_exp) (addr t.of_exp))
  exact pair (addr h.bits) (vec hj (pair member (vec t (pair bit (pair bit target)))))

include h hj in
theorem shrink (c : ℕ) : Short (fun i : (Case κ b d B) => (i.A.shrink (N i) (j i) c).ℓ) := by
  have t : Short (fun i : (Case κ b d B) => 2 ^ (i.A.spanBits (N i))) := expMax ports.short h.spans
  have endpt := (((short_const 2).add h.neighbors.of_exp).add hj.of_exp).add t.of_exp
  have extra := hj.mul (((short_const 1).add stations.short.of_exp).add (t.mul endpt))
  refine ((h.bits.add ((short_const c).mul labels)).add extra).mono fun i => ?_
  exact (i.A.short_width (N i) (j i) c).le

include h hj in
theorem shrinkWidth (c : ℕ) : Short (fun i : (Case κ b d B) => i.A.shrinkWidth (N i) (j i) c) :=
  (h.transport hj).add (h.shrink hj c)

include h hj in
theorem shrinkCost (c : ℕ) : Total (fun i : (Case κ b d B) => i.A.shrinkCost (N i) (j i) c i.x i.y i.payload) := by
  have labels := h.cost (h.layer ((block_const 1).add (h.shrinkWidth hj c).block))
  exact (Cost.total ((h.format.scale 4).add labels)).add (h.payload.scale 4)

include h hj hp in
theorem orders : Short (fun i : (Case κ b d B) => (i.A.orders (N i) (j i) (p i)).width) := by
  have a : Short (fun i : (Case κ b d B) => i.T.scheme.k) := (short_const 0).mono fun i => (i.h.single).le
  have p₁ := pair bit (pair (addr hp.of_exp) (pair (addr levels.short) (pair (addr a) (addr Case.spans.short.of_exp))))
  have p₂ : Short (fun i : (Case κ b d B) => i.A.pointer.width) := pair bit (pair (addr levels.short) (addr stations.short.of_exp))
  exact pair (vec h.spans p₁) (vec hj p₂)

include h hj hp in
theorem requests : Cost (fun i : (Case κ b d B) => (i.A.Requests (N i) (j i) (p i)).width) :=
  pack (parent.attached labels) (pack h.format (h.vector (h.stack (pair bit (h.orders hj hp)))))

include h hj hp in
theorem sweepCost : Cost (fun i : (Case κ b d B) => i.A.sweepCost (N i) (j i) (p i)) := by
  have tags := h.layer (((block_const 1).add h.bits.block).add h.bits.block)
  have graph := Long.row ((long_const 4).mul (h.neighbors.long.mul h.address))
  have aux : Cost (fun i : (Case κ b d B) => (Format.vec (N i).scheme.m (N i).header).width) := by
    refine h.format.mono fun i => ?_
    rw [Format.width_pair]
    exact Nat.le_add_left ..
  have orders := h.vector (h.stack (pair bit (h.orders hj hp)))
  have src : Cost (fun i : (Case κ b d B) => i.A.format.width) := parent.attached labels
  refine ((src.scale 4).add (((h.cost (graph.add tags)).add (aux.scale 4)).add (orders.scale 4))).mono fun i => ?_
  rw [Attachment.sweepCost, updateCost, Format.width_addr]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Packing Assembly.Attachment
open scoped Classical

variable {F : Type} [Field F] {D Y : Template F} {A : Attachment D} {x y : Wire}
  {k m u v z Δ C Δ' C' : ℕ} {L : BorderLimit F x y} {P P' : Bound}
  (X : A.Data x y u) (q : A.Query Y k m) (G : HostNet F X.L Y.scheme.h v)
  (old : A.Encloses q.old X.G X.Z) (fresh : Y.Encodes q.fresh G) (slot : X.T → Coloring.B k)
  (h : q.R.Moves old fresh slot) (ok : Relocation.WriteActive fresh q.active)
  (move : q.M.Agrees old.core.post.toPresentation fresh.post.toPresentation) (full : Y.full = true)

theorem moved_ready (hx : Ready A L z Δ C P X) (live : Nonempty G.V)
    (simple : Δ' ≤ 3 → ∀ e, G.src e ≠ G.dst e)
    (low : ∀ j, v ≤ fresh.post.toPresentation.borderWidth j)
    (stay : X.G.Preserves G) (hb : G.Bounded Δ' C' P'.load)
    (hw : (G.X : ℝ) ≤ P'.width) (hm : (G.mass : ℝ) ≤ P'.mass) :
    Ready (A.transport Y.sweep k) L z Δ' C' P' (q.apply h ok move full) where
  neutral := G.diagram.sweep_neutral
  live := live
  simple := simple
  span := q.floor h ok move full low
  parallel j := (hx.parallel j).trans (stay.parallelBits _ j)
  scale := hx.scale
  discount := hx.discount
  cap := hx.cap
  total := hx.total
  charge := hx.charge
  test := hx.test
  bounded := hb
  width := hw
  mass := hm

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Packing Assembly
open scoped Classical

export BatchDescent.Restore (gain tolerance Slice)

variable {F : Type} {x y : Wire}

def indices (T : Template F) (Δ z B : ℕ) :=
  4 * (Template.Encodes.margin Δ) ^ 2 + 4 + T.scheme.h + Nat.clog 2 (1 + B ^ 3 * z)

def e (t B : ℕ) := Nat.clog 2 (gain t * B)
def copies (t B : ℕ) := B * gain t * B
def c (t z B : ℕ) := Nat.clog 2 (copies t B * z + 1)

abbrev meter (L : BorderLimit F x y) (t z B : ℕ) :=
  Template.Meter.bounded (c t z B) (1 / (L.denom : ℝ)) (1 / (2 : ℝ) ^ L.discount)

abbrev cap [Fintype F] (T : Template F) (t B : ℕ) :=
  History.Reset.overhead T.scheme (e t B) + T.scheme.ℓ * copies t B
abbrev book [Fintype F] (T : Template F) (u t z B : ℕ) :=
  History.Reset.Book.make T.scheme u (e t B) (cap T t B) T.order (Finset.range (B * z + 1))

variable [Field F] [Fintype F] {Y w : ℕ} (R : Rotor F Y w)
  (T : Template F) (L : BorderLimit F x y) (u t z Δ C B r : ℕ)

abbrev raw := T.reset R Δ C (T.scheme.h - r) (book T u t z B) (meter L t z B)
abbrev next := (raw R T L u t z Δ C B r).sweep

def slots {T : Template F} (A : Attachment T) (r : ℕ) := T.scheme.h - (T.scheme.h - r) + A.k

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Packing Assembly Coloring Case

variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w) (Δ C t d B : ℕ)

abbrev child (i : (Case F 1 d B)) := raw (R.extend i.F) i.T i.L i.u t i.z Δ C B i.r
abbrev shift (i : (Case F 1 d B)) := History.Reset.Child.extra R Δ i.n
abbrev keyBits (i : (Case F 1 d B)) := Nat.clog 2 (i.height + 1)
abbrev depth (i : (Case F 1 d B)) := i.n + 8

theorem child_factor : Base (fun i : (Case F 1 d B) => 2 ^ shift R Δ d B i) :=
  tiles.exp_add (base_const (2 ^ Nat.clog 2 (resetPositions R Δ)))

def degree (C Y : ℕ) := Nat.clog 2 (4 + terminalWidth C Y)

theorem child_degree (i : (Case F 1 d B)) : (child R Δ C t d B i).scheme.d = degree C Y := by
  change History.Reset.Child.width C Y i.T.full = _
  rw [i.h.full]
  rfl

private theorem clog_mul (n z : ℕ) : Nat.clog 2 (n * z + 4) ≤ n + 4 + Nat.clog 2 (1 + z) := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  calc
    _ ≤ (n + 4) * (1 + z) := by simp only [mul_add, add_mul, mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.le_pow_clog (by decide) _)

theorem meter_bound : Base (fun i : (Case F 1 d B) => (meter i.L t i.z B).count) := by
  have h : Base (fun i : (Case F 1 d B) => c t i.z B) :=
    ((base_const (copies t B + 4)).add units).mono fun i =>
      (Nat.clog_mono_right _ (by omega : copies t B * i.z + 1 ≤ copies t B * i.z + 4)).trans (clog_mul ..)
  exact (base_const 3).mul h

theorem palette_bound : Base (fun i : (Case F 1 d B) => (book i.T i.u t i.z B).d) := by
  refine ((base_const (B + 4)).add units).mono fun i => ?_
  simp only [book, History.Reset.Book.make, History.Reset.Book.lenBits, Finset.card_range]
  exact clog_mul B i.z

theorem overhead_bound : Base (fun i : (Case F 1 d B) => History.Reset.overhead i.T.scheme (e t B)) := by
  have hl : Base (fun i : (Case F 1 d B) => History.Dense.used i.T.scheme.ℓ) := by
    refine lengths.mono fun i => ?_
    exact Nat.clog_mono_right _ (by omega)
  have hk : Base (fun i : (Case F 1 d B) => 1 + i.T.scheme.k) :=
    (base_const 1).mono fun i => by rw [i.h.single, Nat.add_zero]
  have hs : Base (fun i : (Case F 1 d B) => Nat.clog 2 (Fintype.card i.F)) := by
    refine blocks.mono fun i => ?_
    rw [← Nat.card_eq_fintype_card]
    exact i.h.alphabet
  have he : Base (fun _ : (Case F 1 d B) => 2 ^ (e t B)) := base_const _
  have hy := he.of_exp.add (base_const 1)
  have ht := (((he.add he).add (base_const 1)).pow 3).mul (base_const 8)
  have hh := (hy.add (he.mul (hk.add (spans.mul hy)))).add (ht.mul hs)
  refine (hh.add (he.mul hl)).mono fun i => ?_
  simp only [History.Reset.overhead, History.Reset.shapeWidth, History.Reset.tripleCost,
    History.Reset.Addr, Coloring.B, Fintype.card_sum, Fintype.card_fin]
  rfl

def added (i : (Case F 1 d B)) := (History.Post.headerFmt (child R Δ C t d B i).scheme.d (e t B)
  (book i.T i.u t i.z B).d).width + History.Reset.overhead i.T.scheme (e t B)

theorem added_bound : Base (added R Δ C t d B) := by
  have one := (base_const 1 : Base (fun _ : (Case F 1 d B) => _))
  have he : Base (fun _ : (Case F 1 d B) => 2 ^ (e t B)) := base_const _
  have hd : Base (fun i : (Case F 1 d B) => (child R Δ C t d B i).scheme.d) :=
    (base_const (degree C Y)).mono fun i => (child_degree R Δ C t d B i).le
  have hdr := one.add (he.mul ((palette_bound (F := F) t d B).add (one.add (one.add (hd.add he.of_exp)))))
  refine (hdr.add (overhead_bound t d B)).mono fun i => ?_
  simp only [added, History.Post.headerFmt, History.Post.field, Format.width_pair, Format.width_vec, Format.width_addr]
  rfl

theorem label_eq (i : (Case F 1 d B)) :
    (child R Δ C t d B i).scheme.ℓ = added R Δ C t d B i + i.T.scheme.ℓ * copies t B := by
  change (History.Post.record _ _ _ (.addr _)).width = _
  simp only [added, book, History.Reset.Book.make, cap, History.Post.record, History.Post.headerFmt,
    Format.width_pair, Format.width_addr, add_assoc]

theorem bits_bound : Short (fun i : (Case F 1 d B) => (child R Δ C t d B i).scheme.ℓ) :=
  ((added_bound R Δ C t d B).short.add (Case.bits.mul (short_const (copies t B)))).mono
    (fun i => (label_eq R Δ C t d B i).le)

theorem child_bound : Case.Child (child R Δ C t d B) (shift R Δ d B) := by
  refine ⟨fun _ => Nat.sub_le .., fun _ => le_rfl, (child_factor R Δ d B).short, fun _ => rfl,
    short_const (2 ^ e t B), ?_, bits_bound R Δ C t d B, (meter_bound t d B).short⟩
  exact (short_const (2 ^ degree C Y)).mono fun i => (congrArg (2^·) (child_degree R Δ C t d B i)).le

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C : ℕ} {σ : ℝ}

def denominator (L : BorderLimit F x y) := L.denom * 2 ^ L.discount

omit [Field F] in
theorem limits (T : Template F) (Δ z B : ℕ) :
    let b := indices T Δ z B
    4 * (Template.Encodes.margin Δ) ^ 2 < 2 ^ b ∧ 6 * 2 ^ T.scheme.h < 2 ^ b ∧ B ^ 3 * z < 2 ^ b := by
  dsimp only
  unfold indices
  constructor
  · exact (by omega : _ ≤ 4 * (Template.Encodes.margin Δ) ^ 2 + 4 + T.scheme.h+
      Nat.clog 2 (1 + B ^ 3 * z)).trans_lt Nat.lt_two_pow_self
  constructor
  · calc
      _ < 2 ^ 3 * 2 ^ T.scheme.h := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)
  · exact (Nat.lt_add_one _).trans_le (by
      rw [add_comm (B ^ 3 * z)]
      exact (Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (Nat.le_add_left ..)))

variable (h : Input A L P p r 1 u u z payload d B K H σ)
    (q : (frame A L u z payload Δ C P).state)

include h in
theorem integer (v : q.val.G.V) (i : Cell T.scheme.h) :
    ∃ n : Coloring.B (indices T Δ z B), q.val.G.load v i * denominator L = n.val := by
  let G := q.val.G
  let c := (v, i)
  have Hq := q.property.1
  have hm : G.mass ≤ q.val.L.cap := by
    rw [Hq.cap]
    exact Nat.cast_le.mp (Hq.mass.trans (le_trans (le_add_of_nonneg_right
      (mul_nonneg (by norm_num) h.width)) h.history))
  choose f _ hf using Hq.charge
  let park := ∑ j, if G.park j = c then f j else 0
  have hp : push G.park q.val.L.charge c = (park : ℝ) := by
    simp only [park, Nat.cast_sum, Nat.cast_ite, Nat.cast_zero, push, hf]
  let n := (G.tetherLoad c + Packing.degree G.pair c * u) * denominator L + park * 2 ^ L.discount + G.past c * L.denom
  have he : G.load v i * denominator L = (n : ℝ) := by
    rw [HostNet.load, hp, HostNet.rate, ite_eq_left hm, Hq.scale, Hq.discount]
    simp only [n, c, denominator, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    have hpos : (L.denom : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.denom.ne'
    field_simp
  have hn : n ≤ B ^ 3 * z := by
    have hd : denominator L ≤ B * B := Nat.mul_le_mul h.scale h.discount
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← he]
    calc
      _ ≤ ((B : ℝ) * z) * (B * B : ℕ) := mul_le_mul ((Hq.bounded.2.2 v i).trans h.ceiling)
        (Nat.cast_le.mpr hd) (by positivity) (by positivity)
      _ = _ := by push_cast; ring
  exact ⟨⟨n, hn.trans_lt (limits T Δ z B).2.2⟩, he⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ : ℝ}
    (h : Input A L P p r 1 u u z payload d B K H σ) (s : Slice Δ Y w t)
    (hC : Δ ≤ C) (hk : 2 ^ t ≤ K) (q : (frame A L u z payload Δ C P).state)

include h in
private theorem positive : 0 < P.load :=
  (Nat.cast_pos.mpr (h.zpos.trans_le h.vpos)).trans_le h.load

include h in
private theorem normalized (x : ℝ) (hb : x ≤ P.load) : x / (((2 : ℝ) ^ t * P.load)) ≤ 1 / (2 : ℝ) ^ t := by
  have := positive h
  rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul, mul_comm x]
  exact mul_le_mul_of_nonneg_left hb (by positivity)

include h in
theorem unit (_s : Slice Δ Y w t) : (u : ℝ) / (((2 : ℝ) ^ t * P.load)) ≤ 1 / (2 : ℝ) ^ t := normalized h u h.load

include h hk in
theorem slack : (((2 : ℝ) ^ t * P.load)) * (Fintype.card q.val.G.V * 2 ^ ((T.scheme.h - r)) : ℕ) ≤ σ := by
  have hv : Fintype.card q.val.G.V ≤ 2 ^ T.scheme.m := by
    simpa using Fintype.card_le_of_injective _ q.val.q.core.post.host.injective
  have := positive h
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ r by positivity)
  apply le_trans _ h.slack
  push_cast
  rw [mul_assoc, mul_assoc (Fintype.card q.val.G.V : ℝ), ← pow_add, Nat.sub_add_cancel h.group, pow_add]
  gcongr
  · exact_mod_cast hk
  · exact_mod_cast hv

include h hC s hk in
theorem ok : Template.Encodes.Fits (G := q.val.G) ((T.scheme.h - r)) t Δ C (Template.Encodes.margin Δ) (denominator L)
    (Nat.clog 2 (T.scheme.h + 1)) (indices T Δ z B) (((2 : ℝ) ^ t * P.load)) (tolerance Δ Y) where
  corePos := by have := s.core; omega
  full := hC
  late hf := by rw [h.full] at hf; cases hf
  gap := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hk.trans h.room)
    have := h.group
    omega
  depth := Nat.le_pow_clog (by decide : 1 < 2) _
  integer := integer h q
  denominator := Nat.mul_pos h.denom (Nat.two_pow_pos _)
  width := h.zpos.trans_le h.vpos
  margin := by unfold Template.Encodes.margin; have := s.core; positivity
  widthLimit := (limits T Δ z B).1
  weightLimit := (limits T Δ z B).2.1
  capacity := mul_pos (by positivity) (positive h)
  bound v i := normalized h _ (q.property.1.bounded.2.2 v i)
  cdeg := q.property.1.bounded.1
  ndeg := q.property.1.bounded.2.1
  small := s.small

abbrev poll := q.val.q.core.elected (ok h s hC hk q) s.enough s.space (unit h s)
abbrev board := History.Reset.electedBoard q.val.q.core (ok h s hC hk q) s.enough s.space (unit h s)

theorem fits (R : Rotor F Y w) {c : ℝ} (hc : 1 ≤ c) (cost : (Fintype.card R.E : ℝ) ≤ c * Y * w) :
    (poll h s hC hk q).Fits R c where
  upper := hC
  full := q.property.1.bounded.2.1
  nonneg := zero_le_one.trans hc
  cost := cost
  small := by
    change (Detour.steps (terminalWidth Δ Y) : ℝ) * tolerance Δ Y ≤ 1
    unfold tolerance
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_add_of_nonneg_right zero_le_one

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Packing Assembly Coloring Case

variable {F : Type} [Field F] {Y w : ℕ} (R : Rotor F Y w) (Δ C t d B : ℕ)

abbrev swept (i : (Case F 1 d B)) := ((child R Δ C t d B) i).sweep
abbrev seats (i : (Case F 1 d B)) := slots i.A i.r
abbrev target (i : (Case F 1 d B)) := i.A.shrink (swept R Δ C t d B i) (seats d B i) (copies t B)

theorem swept_bound : Case.Child (swept R Δ C t d B) (shift R Δ d B) := by
  obtain ⟨ha, hm, hg, hk, he, hd, hb, hc⟩ := child_bound R Δ C t d B
  exact ⟨ha, hm, hg, hk, he, hd, hb, hc⟩

theorem seats_bound : Base (fun i : (Case F 1 d B) => 2 ^ seats d B i) := tiles.exp_add stations

private def overhead (i : (Case F 1 d B)) :=
  2 * added R Δ C t d B i + 2 ^ seats d B i *
    (1 + i.A.k + 2 ^ (i.A.spanBits ((child R Δ C t d B) i)) * (2 + ((child R Δ C t d B) i).scheme.d + seats d B i + i.A.spanBits ((child R Δ C t d B) i)))

private theorem overhead_base : Base (overhead R Δ C t d B) := by
  have spans : Base (fun i : (Case F 1 d B) => 2 ^ i.A.spanBits ((child R Δ C t d B) i)) :=
    Width.expMax ports (base_const (2 ^ e t B))
  have slots := seats_bound (F := F) d B
  have hd : Base (fun i : (Case F 1 d B) => ((child R Δ C t d B) i).scheme.d) :=
    (base_const (degree C Y)).mono fun i => (child_degree R Δ C t d B i).le
  have len := (((base_const 2).add hd).add slots.of_exp).add spans.of_exp
  exact ((base_const 2).mul (added_bound R Δ C t d B)).add
    (slots.mul (((base_const 1).add stations.of_exp).add (spans.mul len)))

theorem labels_bound : ∃ J, ∀ i : (Case F 1 d B),
    ((child R Δ C t d B) i).scheme.ℓ + (target R Δ C t d B i).ℓ ≤ J * (i.T.scheme.ℓ + i.A.ℓ) + i.base ^ J := by
  obtain ⟨k, hk⟩ := (overhead_base R Δ C t d B).bound
  let J := max (2 * copies t B) k
  refine ⟨J, fun i => ?_⟩
  have hg : (target R Δ C t d B i).ℓ = ((child R Δ C t d B) i).scheme.ℓ + copies t B * i.A.ℓ+
      2 ^ seats d B i * (1 + i.A.k + 2 ^ (i.A.spanBits ((child R Δ C t d B) i)) * (2 + ((child R Δ C t d B) i).scheme.d + seats d B i + i.A.spanBits ((child R Δ C t d B) i))) :=
    i.A.short_width _ _ _
  calc
    _ = (2 * copies t B * i.T.scheme.ℓ + copies t B * i.A.ℓ) + overhead R Δ C t d B i := by
      rw [hg, label_eq]
      unfold overhead
      ring
    _ ≤ J * (i.T.scheme.ℓ + i.A.ℓ) + i.base ^ J := by
      have he := i.base_two
      have hc : 2 * copies t B ≤ J := le_max_left _ _
      rw [mul_add]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_right _ hc) (Nat.mul_le_mul_right _ (by omega)))
        ((hk i).trans (Nat.pow_le_pow_right (by omega) (le_max_right _ _)))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case.Child
open Coloring Assembly Width Attachment

variable {κ : Type} [Field κ] {b d B : ℕ} {N : (i : Case κ b d B) → Template i.F}
  {δ j p : Case κ b d B → ℕ} (h : Child N δ) (hj : Short (fun i => 2 ^ j i)) (hp : Short (fun i => 2 ^ p i))

include h hj in
theorem depth : Short (fun i : (Case κ b d B) => 2 ^ (Attachment.depth (N i) (j i))) :=
  (expMax h.spans hj).exp_add (short_const (2 ^ 1))

include h hp in
private theorem aliases : Short (fun i : (Case κ b d B) => (Alias.Output i.T.scheme.d (N i).scheme.d (p i)).width) :=
  vec hp (vec Case.slots.short (vec h.neighbors (vec hp bit)))

def incoming (i : (Case κ b d B)) := 2 ^ i.T.scheme.d * i.m + 2 ^ i.height * i.A.ℓ

def packet (N : (i : (Case κ b d B)) → Template i.F) (j p : (Case κ b d B) → ℕ) (i : (Case κ b d B)) :=
  Inspect.Packet i.m i.T.scheme.d (p i) (N i).scheme.h (i.A.bundle (N i) (j i) (p i))

include h hj hp

private theorem ticket_bound : Short (fun i : (Case κ b d B) => (i.A.ticket (N i) (j i) (p i)).width) :=
  pair (addr h.bits) (pair bit (h.orders hj hp))

theorem bundle_bound : Short (fun i : (Case κ b d B) => (i.A.bundle (N i) (j i) (p i)).width) :=
  pair (h.ticket_bound hj hp) (vec (h.depth hj) (addr labels))

theorem review : Short (fun i : (Case κ b d B) => (i.A.Review (N i) (j i) (p i)).width) :=
  pair (h.aliases hp) (pair (h.bundle_bound hj hp) (vec h.neighbors (h.bundle_bound hj hp)))

theorem rebuildWidth : Short (fun i : (Case κ b d B) => i.A.rebuildWidth (N i) (j i) (p i)) :=
  (h.review hj hp).add (h.transport hj)

theorem packet_bound : Row (fun i : (Case κ b d B) => (packet N j p i).width) := by
  have host : Row (fun i : (Case κ b d B) => (Format.addr i.m).width) := Long.row (addr hosts)
  exact pack (many hp host) (pack (many hp (many Case.slots.short host)) (h.stack (h.bundle_bound hj hp)))

theorem inputs : Cost (fun i : (Case κ b d B) => (i.A.Inputs (N i) (j i) (p i)).width) := by
  have ask := vec (h.depth hj) (pair (addr hp.of_exp) (addr levels.short))
  have fresh := h.bank (h.stack (pair (h.ticket_bound hj hp) ask))
  exact pack (parent.bank (parent.stack (addr labels))) fresh

private theorem receive_bound : Cost (fun i : (Case κ b d B) => Receive.cost i.m i.T.scheme.d i.height i.A.ℓ
    (N i).scheme.m (N i).scheme.d (N i).scheme.h (p i) (Attachment.depth (N i) (j i))
    (i.A.ticket (N i) (j i) (p i)) (incoming i) (i.p.fee (i.m + i.T.scheme.d) (incoming i))) := by
  have hd : Short (fun i : (Case κ b d B) => 2 ^ i.T.scheme.d) := Case.slots.short
  have hw : Row (fun i : (Case κ b d B) => incoming i) := (Long.row (hd.long.mul hosts)).add labels.block.blocks
  have send := parent.gather hd hw
  have rx := h.bank (h.packet_bound hj hp)
  have work := ((((block_const 100).add levels.short.block).add hp.block).add (h.depth hj).block).add labels.block
  have tail := h.cost ((labels.block.blocks.left hp.block).add (Block.blocks (work.pow 100)))
  exact send.add (((((h.inputs hj hp).add rx).add (hw.expand hd.block)).add tail).scale 500)

private theorem inspect_bound : Cost (fun i : (Case κ b d B) => Inspect.cost i.m i.T.scheme.d (N i).scheme.m
    (N i).scheme.d (p i) (N i).scheme.h (i.A.bundle (N i) (j i) (p i)) (packet N j p i).width
    (i.p.fee ((N i).scheme.m + (N i).scheme.d) (packet N j p i).width)) := by
  have hd : Short (fun i : (Case κ b d B) => 2 ^ i.T.scheme.d) := Case.slots.short
  have cv : Row (fun i : (Case κ b d B) => (Format.addr i.m).width) := Long.row (addr hosts)
  have hw := h.packet_bound hj hp
  have pre := (h.gather h.neighbors hw).add ((h.bank hw).scale 56)
  have rx := h.vector (many h.neighbors hw)
  have query := h.vector (pack (many hp (many hd cv)) (many h.neighbors (many hp cv)))
  have result := h.vector (h.aliases hp).long.row
  have out := h.vector (h.stack (h.review hj hp))
  have work := ((((long_const 100).add hosts).add hd.long).add h.neighbors.long).add hp.long
  exact ((((pre.add (rx.scale 32)).add (query.scale 8)).add (result.scale 4)).add (out.scale 8)).add
    ((h.cost (Long.row (work.pow 100))).scale 4)

theorem rebuildCost : Cost (fun i : (Case κ b d B) => i.A.rebuildCost (N i) (j i) (p i)
    (incoming i) (i.p.fee (i.m + i.T.scheme.d) (incoming i)) (packet N j p i).width
    (i.p.fee ((N i).scheme.m + (N i).scheme.d) (packet N j p i).width)) := by
  have req := h.requests hj hp
  have query := (req.add ((h.inputs hj hp).scale 34)).scale 4
  have run := (query.add (h.receive_bound hj hp)).add (h.inspect_bound hj hp)
  have print := h.cost (h.layer ((block_const 1).add (h.rebuildWidth hj hp).block))
  exact (((req.scale 24).add (h.format.scale 8)).add run).add print

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    (h : Input A L P p r 1 u u z payload d B K H σ) (s : Slice Δ Y w t)
    (hC : Δ ≤ C) (hk : 2 ^ t ≤ K) (q : (frame A L u z payload Δ C P).state)

include h in
theorem charged : History.Reset.Charged q.val.q.core.post T.order z T.scheme.ℓ := by
  intro j hj
  refine Nat.mul_le_mul (History.Dense.used_le.mpr (Fin.isLt _)) ?_
  let G := q.val.G
  change z ≤ G.past j + G.tetherLoad j + Packing.degree G.pair j * u
  change 0 < G.tetherLoad j + Packing.degree G.pair j * u at hj
  by_cases hd : 0 < Packing.degree G.pair j
  · have ht := h.vpos.trans (Nat.le_mul_of_pos_left u hd)
    omega
  have ht : 0 < G.tetherLoad j := by rw [show Packing.degree G.pair j = 0 by omega, zero_mul, add_zero] at hj; exact hj
  have witness : ∃ i, G.far i = j := by
    let _ : DecidableEq (G.V × Cell T.scheme.h) := Classical.typeDecidableEq _
    unfold HostNet.tetherLoad exterior at ht
    rcases Nat.add_pos_iff_pos_or_pos.mp ht with hx|hy
    · obtain ⟨i, hi⟩ := (Fintype.card_pos_iff.mp hx).some
      exact ⟨.inl i, hi⟩
    · obtain ⟨i, hi⟩ := (Fintype.card_pos_iff.mp hy).some
      exact ⟨.inr i, hi⟩
  obtain ⟨i, rfl⟩ := witness
  have hb := (q.property.1.parallel i).trans (G.parallel_le_tether i)
  omega

theorem gain_eq : 89 * (((2 : ℝ) ^ t * P.load)) = gain t * P.load := by
  simp only [gain, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

include h in
theorem gain_le : 89 * (((2 : ℝ) ^ t * P.load)) ≤ (gain t * B : ℕ) * (z : ℝ) := by
  rw [gain_eq, Nat.cast_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left h.ceiling (by positivity)

variable [NeZero Y] [NeZero w] (R : Rotor F Y w) (hc : 1 ≤ κ)
    (cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w)

theorem estimates :
    (∀ x y, ((History.Reset.Setup.graph (poll h s hC hk q) R (fits h s hC hk q R hc cost))).diagram.eval x y = q.val.G.diagram.eval x y) ∧
    ((History.Reset.Setup.graph (poll h s hC hk q) R (fits h s hC hk q R hc cost))).Bounded 3 (3 + terminalWidth C Y) (gain t * P.load) ∧
    (((History.Reset.Setup.graph (poll h s hC hk q) R (fits h s hC hk q R hc cost))).X : ℝ) ≤ 2 * resetWidth κ w * P.width + 2 * resetWidth κ w * (L.total + σ) ∧
    q.val.G.Preserves (History.Reset.Setup.graph (poll h s hC hk q) R (fits h s hC hk q R hc cost)) ∧ (((History.Reset.Setup.graph (poll h s hC hk q) R (fits h s hC hk q R hc cost))).mass : ℝ) ≤ P.mass + 2 * P.width := by
  obtain ⟨eval, _, bounds, width, preserve, mass, _⟩ := ((poll h s hC hk q)).bounds R (fits h s hC hk q R hc cost) (slack h hk q)
  refine ⟨eval, ?_, ?_, preserve, ?_⟩
  · rw [← gain_eq]; exact bounds
  · have hσ : 0 ≤ σ := by
      have hp : 0 ≤ P.load := (Nat.cast_nonneg _).trans h.load
      exact nonneg_of_mul_nonneg_left (le_trans (by positivity) h.slack) (by positivity)
    have hr : 0 ≤ resetWidth κ w := by unfold resetWidth; positivity
    refine width.trans ?_
    calc
      _ ≤ resetWidth κ w * (2 * σ + 2 * P.width + 2 * L.total) :=
        mul_le_mul_of_nonneg_left (add_le_add
          (add_le_add (by linarith only [hσ]) (mul_le_mul_of_nonneg_left q.property.1.width (by norm_num)))
          (mul_le_mul_of_nonneg_left q.property.1.total (by norm_num))) hr
      _ = _ := by ring
  · rw [mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add q.property.1.mass (mul_le_mul_of_nonneg_left q.property.1.width (by norm_num))

theorem mass : ((History.Reset.Setup.graph (poll h s hC hk q) R (fits h s hC hk q R hc cost))).mass ≤ q.val.L.cap := by
  rw [q.property.1.cap]
  exact Nat.cast_le.mp ((estimates h s hC hk q R hc cost).2.2.2.2.trans h.history)

theorem room (v : Cell ((T.scheme.h - r)) × ((History.Reset.Setup.result (poll h s hC hk q) R (fits h s hC hk q R hc cost))).vertex) :
    Fintype.card (History.Reset.Visible q.val.q.core.post (History.Reset.Setup.result (poll h s hC hk q) R (fits h s hC hk q R hc cost)) v) ≤ 2 ^ (e t B) :=
  (History.Reset.seats_fit q.val.q.core.post (History.Reset.Setup.result (poll h s hC hk q) R (fits h s hC hk q R hc cost)) v h.zpos h.vpos q.property.1.span (gain_le h)).2.2.trans
    (Nat.le_pow_clog (by decide) _)

theorem valid : (meter L t z B).Valid (History.Reset.Setup.graph (poll h s hC hk q) R (fits h s hC hk q R hc cost)) :=
  valid_of_charge h q (gain t) (History.Reset.Setup.graph (poll h s hC hk q) R (fits h s hC hk q R hc cost)) (mass h s hC hk q R hc cost)
    (estimates h s hC hk q R hc cost).2.1.2.2

variable [Fintype F]

theorem ready (S : History.Reset.Allocation q.val.q.core.post (History.Reset.Setup.result (poll h s hC hk q) R (fits h s hC hk q R hc cost)) ((raw R T L u t z Δ C B r)).scheme)
    (nav : Coloring.B ((raw R T L u t z Δ C B r)).scheme.m → Coloring.B ((raw R T L u t z Δ C B r)).scheme.d → Coloring.B ((raw R T L u t z Δ C B r)).scheme.m)
    (hop : ∀ (i : ((History.Reset.Setup.result (poll h s hC hk q) R (fits h s hC hk q R hc cost))).Survivors) j,
      let host := History.Reset.Allocation.endHost (q := (History.Reset.Setup.result (poll h s hC hk q) R (fits h s hC hk q R hc cost)))
      nav (S.host (host i j)) (S.index (host i j) (host i (!j))) = S.host (host i (!j))) :
    ((book T u t z B)).Ready S nav := by
  have hd : 2 ^ q.val.L.discount * (gain t * B) ≤ copies t B := by
    rw [q.property.1.discount, copies, mul_assoc]
    exact Nat.mul_le_mul_right _ h.discount
  apply ((book T u t z B)).ready S nav _ hop (((poll h s hC hk q)).result_simple R (fits h s hC hk q R hc cost)) q.property.1.neutral
    (charged h q) h.zpos h.vpos q.property.1.span (mass h s hC hk q R hc cost) (gain_le h)
    (Nat.le_pow_clog (by decide) _) (Nat.add_le_add_left (Nat.mul_le_mul_left _ hd) _)
  intro j
  exact History.Reset.Book.represent T.scheme u (e t B) (cap T t B) T.order (Finset.range (B * z + 1))
    (Finset.mem_range.mpr (Nat.lt_succ_of_le (size_bound h q j)))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    [NeZero Y] [NeZero w]
    (h : Input A L P p r 1 u u z payload d B K H σ) (s : Slice Δ Y w t)
    (hC : Δ ≤ C) (hk : 2 ^ t ≤ K) (R : Rotor F Y w) (hc : 1 ≤ κ)
    (cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w)

abbrev Choice := History.Reset.Setup.Selection (poll h s hC hk) R (fun q => fits h s hC hk q R hc cost)
  (board h s hC hk) (book T u t z B) (meter L t z B) (Nat.sub_le T.scheme.h r)

def choose : Choice h s hC hk R hc cost :=
  History.Reset.Setup.select (poll h s hC hk) R (fun q => fits h s hC hk q R hc cost)
    (board h s hC hk) (book T u t z B) (meter L t z B) (Nat.sub_le T.scheme.h r) (fun q => room h s hC hk q R hc cost)

namespace Choice
variable {h s hC hk R hc cost} (E : Choice h s hC hk R hc cost) (q : (frame A L u z payload Δ C P).state)

theorem valid : ((book T u t z B)).Ready (E.layout q) ((E.graph q)).1 :=
  ready h s hC hk q R hc cost (E.layout q) ((E.graph q)).1 (History.Reset.Setup.hop (E.layout q) (E.graph q) (E.describes q))

abbrev query : A.Query (raw R T L u t z Δ C B r) (slots A r) 0 := History.Reset.Setup.query A (meter L t z B) (E.layout q) (E.graph q) q.val.raw

abbrev posted : ((raw R T L u t z Δ C B r)).Encodes (E.query q).fresh (History.Reset.Setup.graph (poll h s hC hk q) R (fits h s hC hk q R hc cost)) := History.Reset.Setup.outputEncodes (meter L t z B) (E.layout q) (E.graph q) (E.valid q) (E.placed q).block (E.describes q)
  (Reset.valid h s hC hk q R hc cost)

end Choice
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Packing History.Reset
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y w : ℕ} {T : Template F}
    (R : Rotor F Y w) (A : Attachment T) (L : BorderLimit F x y)
    (u t z Δ C B r : ℕ) (p : Prices F)

def width := Template.Mix.arity T (Nat.clog 2 (T.scheme.h + 1)) (indices T Δ z B) + Tile.attachedWidth T (raw R T L u t z Δ C B r) A (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8)) (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))) (slots A r) +
  2 * ((raw R T L u t z Δ C B r)).scheme.ℓ + A.rebuildWidth (next R T L u t z Δ C B r) (slots A r) 0

def setupCost := 40 * A.format.width + Template.Mix.cost T (Nat.clog 2 (T.scheme.h + 1)) (indices T Δ z B) (T.scheme.h - t - ((T.scheme.h - r)))
def decideCost := Tile.attachedCost T (raw R T L u t z Δ C B r) A (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8)) (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))) (slots A r) (p.fee (T.scheme.m + T.scheme.d) (Tile.volume T (raw R T L u t z Δ C B r) (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8))))
def controlCost := setupCost A t z Δ B r + decideCost R A L u t z Δ C B r p + A.sweepCost (raw R T L u t z Δ C B r) (slots A r) 0

def rebuildCost :=
  let v := 2 ^ T.scheme.d * T.scheme.m + 2 ^ T.scheme.h * A.ℓ
  let v' := (Attachment.Inspect.Packet T.scheme.m T.scheme.d 0 ((T.scheme.h - r)) (A.bundle (next R T L u t z Δ C B r) (slots A r) 0)).width
  A.rebuildCost (next R T L u t z Δ C B r) (slots A r) 0 v (p.fee (T.scheme.m + T.scheme.d) v) v' (p.fee (((next R T L u t z Δ C B r)).scheme.m + ((next R T L u t z Δ C B r)).scheme.d) v')

def params (P : Bound) : Template.Mix.Params :=
  ⟨((T.scheme.h - r)), u, Δ, C, denominator L, Template.Encodes.margin Δ, (2 : ℝ) ^ t * P.load⟩

def labels (P : Bound) (gates : Finset (Table F)) :=
  insert (BatchDescent.Snapshot.sweepTable (raw R T L u t z Δ C B r)) (insert (A.rebuildGate (next R T L u t z Δ C B r) (slots A r) 0 0)
    (gates ∪ Template.Mix.keys T (Nat.clog 2 (T.scheme.h + 1)) (indices T Δ z B) (params (T := T) L u t Δ C r P)))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    [NeZero Y] [NeZero w]
    (h : Input A L P p r 1 u u z payload d B K H σ) (s : Slice Δ Y w t)
    (hC : Δ ≤ C) (hk : 2 ^ t ≤ K) (R : Rotor F Y w) (hc : 1 ≤ κ)
    (cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w)

namespace Choice
variable {h s hC hk R hc cost} (E : Choice h s hC hk R hc cost) (q : (frame A L u z payload Δ C P).state)

theorem active : Attachment.Relocation.WriteActive (E.posted q) ((E.query q)).active :=
  History.Reset.Setup.query_active A (meter L t z B) (E.layout q) (E.graph q) q.val.raw (E.posted q) rfl

theorem moves : ((E.query q)).R.Moves q.val.q (E.posted q) (History.Reset.Setup.resetSlot A (poll h s hC hk q) q.val.q.slot) :=
  (E.placed q).moves A (meter L t z B) q.val.q (E.posted q) rfl rfl

theorem agrees : ((E.query q)).M.Agrees q.val.q.core.post.toPresentation ((E.posted q)).post.toPresentation :=
  ((E.layout q)).move_agrees (E.valid q).lengths (E.valid q).agrees _ (E.placed q).parent

def result := ((E.query q)).apply (E.moves q) (E.active q) (E.agrees q) (show ((raw R T L u t z Δ C B r)).full = true from h.full)

theorem fits : (E.result q).Fits payload :=
  ((E.query q)).fits (E.moves q) (E.active q) (E.agrees q) (show ((raw R T L u t z Δ C B r)).full = true from h.full) q.property.2

theorem spare : A.Sparse ((raw R T L u t z Δ C B r)).sweep (slots A r) (copies t B) (E.result q).raw := by
  obtain ⟨δ, hδ, hl, hb⟩ := charges h q (gain t) (History.Reset.Setup.graph (poll h s hC hk q) R (Reset.fits h s hC hk q R hc cost)) (estimates h s hC hk q R hc cost).2.1.2.2
  exact ((E.query q)).spare (E.moves q) (E.active q) (E.agrees q) (show ((raw R T L u t z Δ C B r)).full = true from h.full) hδ hl hb

theorem exterior (l : MatrixExponent.slots x ⊕ MatrixExponent.slots y) :
    let j := ((E.result q).q.pres.boundary l).val
    let old := (q.val.q.pres.boundary l).val
    ((E.query q)).sweep.R.kept q.val.raw j.1.1 = some old.1.1 ∧ j.1.2 = A.outer ((raw R T L u t z Δ C B r)).sweep old.1.2 ∧ j.2.val = old.2.val :=
  by unfold result; apply Attachment.Query.exterior

end Choice
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset.Choice
open Assembly Packing History.Reset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    [NeZero Y] [NeZero w]
    {h : Input A L P p r 1 u u z payload d B K H σ} {s : Slice Δ Y w t}
    {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost)

theorem selected : Tile.Local T (raw R T L u t z Δ C B r) (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8)) (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))) (Nat.sub_le ..) rfl ((fun i : (frame A L u z payload Δ C P).state => Board.tape (board h s hC hk i)))
    (fun i => ((E.query i).fresh, (E.query i).M.commands)) := by
  exact E.fields (by have := s.core; omega) (by simp [h.full])
    (fun i => i.property.1.neutral) (fun i => E.valid i)

theorem attached : Tile.QueryLocal T (raw R T L u t z Δ C B r) A (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8)) (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))) (slots A r) (Nat.sub_le ..) rfl ((fun i : (frame A L u z payload Δ C P).state => Board.tape (board h s hC hk i))) E.query := by
  intro q q' v v' i i' eq
  exact Board.query_eq A (meter L t z B) (E.placed q) (E.placed q') (by omega)
    (by have := s.core; omega) (by simp [h.full]) eq q.val.raw q'.val.raw
    (E.selected q q' v v' i i' eq)

theorem local_net :
    ∃ gates : Finset (Table F), gates.card ≤ 3 ∧
      (∀ f ∈ gates, Processor.arity f ≤ Tile.attachedWidth T (raw R T L u t z Δ C B r) A (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8)) (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))) (slots A r)) ∧
      ∀ {v m : ℕ} {W : Set (Table F)}, 3 ≤ v → Tile.attachedWidth T (raw R T L u t z Δ C B r) A (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8)) (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))) (slots A r) ≤ v →
        (∀ f ∈ gates, f ∈ W) → Access F v W (T.scheme.m + T.scheme.d) (Tile.volume T (raw R T L u t z Δ C B r) (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8))) m →
        Assembly.Computes F v W (A.format.pair (Tile.pair T (Nat.clog 2 (T.scheme.h + 1)))) (A.Requests (raw R T L u t z Δ C B r) (slots A r) 0)
          (fun i : (((frame A L u z payload Δ C P))).state => (i.val.raw, (board h s hC hk i).tape))
          (fun i => (E.query i).requests) (fun _ => 1) (Tile.attachedCost T (raw R T L u t z Δ C B r) A (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8)) (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))) (slots A r) m) := by
  exact Tile.attached_net T (raw R T L u t z Δ C B r) A (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8)) (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))) (slots A r) (Nat.sub_le ..) rfl ((fun i : (frame A L u z payload Δ C P).state => Board.tape (board h s hC hk i))) E.query E.headers
    E.selected E.control (fun i => E.build i) E.attached (fun i => i.val.q.core.reciprocal) (by omega)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset.Choice
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Query
open Packing Coloring
variable {F T : Type} [Field F] [Fintype T] {x y a b : Wire} {D Y : Template F} {A : Attachment D}
  {k m u v : ℕ} {L : Fringe x y T} {G : HostNet F L D.scheme.h u} {H : HostNet F L Y.scheme.h v}
  {Z : Border F T a b x y} (q : A.Query Y k m)
  {old : A.Encloses q.old G Z} {fresh : Y.Encodes q.fresh H} {slot : T → B k}
  (h : q.R.Moves old fresh slot) (ok : Relocation.WriteActive fresh q.active)
  (move : q.M.Agrees old.core.post.toPresentation fresh.post.toPresentation) (full : Y.full = true)

theorem apply_eq (he : ∀ i j, H.diagram.eval i j = G.diagram.eval i j) (i : Val a) (j : Val b) :
    (Z.attach G.diagram).eval i j = q.sweep_weight * (q.apply h ok move full).diagram.eval i j := by
  refine Eq.trans ?_ (Z.attach_factor fresh.post.toPresentation i j)
  rw [Z.eval_attach, Z.eval_attach]
  simp only [he]

end OAI.LinearAlgebra.MatrixExponent.Assembly.Attachment.Query

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset.Choice
open Assembly Packing
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    [NeZero Y] [NeZero w]
    {h : Input A L P p r 1 u u z payload d B K H σ} {s : Slice Δ Y w t}
    {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost) (q : (frame A L u z payload Δ C P).state)

theorem eval (v : Val x) (j : Val y) :
    q.val.diagram.eval v j = (E.query q).sweep_weight * (E.result q).diagram.eval v j := by
  unfold result
  apply Attachment.Query.apply_eq
  exact (estimates h s hC hk q R hc cost).1

theorem preserved (hg : gain t ≤ K) :
    Ready (A.transport (Template.sweep (raw R T L u t z Δ C B r)) (slots A r)) L z 3 (C ^ (900 + Y + 1)) (after L P K (2 * resetWidth κ w) (2 * resetWidth κ w) σ) (E.result q) := by
  obtain ⟨_, bounds, width, moves, mass⟩ := estimates h s hC hk q R hc cost
  have ha := q.property.1
  unfold result
  refine moved_ready q.val (E.query q) (History.Reset.Setup.graph (poll h s hC hk q) R (Reset.fits h s hC hk q R hc cost)) q.val.q (E.posted q) _
    (E.moves q) (E.active q) (E.agrees q) (show ((raw R T L u t z Δ C B r)).full = true from h.full) ha
    ⟨(((History.Reset.Setup.result (poll h s hC hk q) R (Reset.fits h s hC hk q R hc cost))).owner (Classical.choice ha.live, 0)).2⟩ ?_ ?_ moves ⟨bounds.1, ?_, ?_⟩ width mass
  · intro _ j eq
    exact j.property (Prod.ext (((History.Reset.Setup.result (poll h s hC hk q) R (Reset.fits h s hC hk q R hc cost))).support j.val).1 eq)
  · exact (E.valid q).floor ha.span
  · exact fun j => (bounds.2.1 j).trans (Reduction.degree_reset (s.core.trans hC))
  · intro v j
    change ((History.Reset.Setup.graph (poll h s hC hk q) R (Reset.fits h s hC hk q R hc cost))).load v j ≤ (K : ℝ) * P.load
    exact (bounds.2.2 v j).trans
      (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hg) ((Nat.cast_nonneg _).trans h.load))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset.Choice
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ : ℝ}
    (h : Input A L P p r 1 u u z payload d B K H σ) (s : Slice Δ Y w t)
    (hC : Δ ≤ C) (hk : 2 ^ t ≤ K) (R : Rotor F Y w) (gates : Finset (Table F))

theorem few (hg : gates.card ≤ 3) : ((labels R A L u t z Δ C B r P gates)).card ≤ 17 := by
  unfold labels
  iterate 2
    apply (Finset.card_insert_le ..).trans
    apply Nat.add_le_add_right
  exact (Finset.card_union_le ..).trans (Nat.add_le_add hg (Template.Mix.few T (Nat.clog 2 (T.scheme.h + 1)) (indices T Δ z B) (params (T := T) L u t Δ C r P)))

theorem start {v : ℕ} (hu : 3 ≤ v) (hw : width R A L u t z Δ C B r ≤ v) :
    Assembly.Computes F v (labels R A L u t z Δ C B r P gates) A.format (A.format.pair (History.Reset.Tile.pair T (Nat.clog 2 (T.scheme.h + 1))))
      (fun i : (((frame A L u z payload Δ C P))).state => i.val.raw) (fun i => (i.val.raw, (board h s hC hk i).tape))
      (fun _ => 1) (setupCost A t z Δ B r) := by
  let L' : Set (Table F) := (labels R A L u t z Δ C B r P gates)
  have hk' : T.scheme.h < 2 ^ (Nat.clog 2 (T.scheme.h + 1)) := Nat.le_pow_clog (by decide : 1 < 2) _
  have hkeys : (Template.Mix.keys T (Nat.clog 2 (T.scheme.h + 1)) (indices T Δ z B) (params (T := T) L u t Δ C r P) : Set (Table F)) ⊆ L' :=
    fun _ hj => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj))
  have hf : Template.Mix.arity T (Nat.clog 2 (T.scheme.h + 1)) (indices T Δ z B) ≤ v := by unfold width at hw; omega
  have select : Circuit F A.format T.format Prod.fst (A.format.width + 2 * T.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have init := (Map.circuit hu select).comp (Template.Mix.prepare_net T (Nat.clog 2 (T.scheme.h + 1)) (indices T Δ z B) (params (T := T) L u t Δ C r P) hf hkeys t hk')
  let data := fun i : (((frame A L u z payload Δ C P))).state => i.val.raw
  have pre := Assembly.Computes.of_map (x := data) (y := fun i => (board h s hC hk i).tape) init (fun _ => rfl)
  have cp := Assembly.Computes.of_map (x := data) (y := data) (Map.circuit (L := L') hu (Circuit.id F A.format)) (fun _ => rfl)
  have net := cp.pair hu pre
  simp only [one_mul] at net
  refine net.mono ?_
  have ha : T.format.width ≤ A.format.width := by rw [Attachment.width]; exact Nat.le_add_right ..
  change _ + (_ + (_ + Template.Mix.cost T (Nat.clog 2 (T.scheme.h + 1)) (indices T Δ z B) (T.scheme.h - t - (T.scheme.h - r)))) ≤ _
  unfold setupCost
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset.Choice
open Assembly Packing Coloring History.Reset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}
    [NeZero Y] [NeZero w]
    {h : Input A L P p r 1 u u z payload d B K H σ} {s : Slice Δ Y w t}
    {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost)

theorem device {v : ℕ} (hu : 3 ≤ v) (hw : width R A L u t z Δ C B r ≤ v)
    (lo : 1 ≤ T.scheme.m) (hi : T.scheme.m + T.scheme.d ≤ p.w) :
    ∃ W : Finset (Table F), W.card ≤ 17 ∧ A.rebuildGate (next R T L u t z Δ C B r) (slots A r) 0 0 ∈ W ∧
      Assembly.Computes F v W A.format (A.Requests (next R T L u t z Δ C B r) (slots A r) 0)
        (fun i : (((frame A L u z payload Δ C P))).state => i.val.raw) (fun i => (E.query i).sweep.requests)
        (fun i => (E.query i).sweep_weight) (controlCost R A L u t z Δ C B r p) := by
  obtain ⟨gates, card, _, net⟩ := E.local_net
  let keys := labels R A L u t z Δ C B r P gates
  have hpre := start h s hC hk R gates hu hw
  have ha : Tile.attachedWidth T (raw R T L u t z Δ C B r) A (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - (T.scheme.h - r) + 8)) (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))) (slots A r) ≤ v := by unfold width at hw; omega
  have hs : 2 * ((raw R T L u t z Δ C B r)).scheme.ℓ ≤ v := by unfold width at hw; omega
  have small (f) (hf : f ∈ gates) : f ∈ (keys : Set _) :=
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_left _ hf))
  have ready := net hu ha small (p.access hu (lo.trans (Nat.le_add_right ..)) hi _)
  have sweep := Attachment.Query.sweep_net (L := (keys : Set (Table F))) E.query hu hs
    (Finset.mem_insert_self ..)
  have run := (hpre.comp ready).comp sweep
  simp only [one_mul] at run
  exact ⟨keys, few R gates card, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), run⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset.Choice
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Packing Coloring History.Reset
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}

def supplyCost (R : Rotor F Y w) (A : Attachment T) (L : BorderLimit F x y)
    (u t z Δ C B r : ℕ) (p : Prices F) :=
  let N := next R T L u t z Δ C B r
  controlCost R A L u t z Δ C B r p + 24 * (A.Requests N (slots A r) 0).width +
    rebuildCost R A L u t z Δ C B r p

namespace Choice
variable [NeZero Y] [NeZero w] {h : Input A L P p r 1 u u z payload d B K H σ}
    {s : Slice Δ Y w t} {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost)

abbrev swept (i : (((frame A L u z payload Δ C P))).state) := (E.query i).sweep

theorem rebuild {v : ℕ} {W : Set (Table F)}
    (hu : 3 ≤ v) (hw : width R A L u t z Δ C B r ≤ v)
    (lo : 1 ≤ T.scheme.m) (hi : T.scheme.m + T.scheme.d ≤ p.w) (end' : ((next R T L u t z Δ C B r)).scheme.m + ((next R T L u t z Δ C B r)).scheme.d ≤ p.w)
    (allow : A.rebuildGate (next R T L u t z Δ C B r) (slots A r) 0 0 ∈ W) :
    Assembly.Computes F v W (A.Requests (next R T L u t z Δ C B r) (slots A r) 0) ((A.transport (next R T L u t z Δ C B r) (slots A r))).format (fun i => (E.swept i).requests) (fun i => (E.swept i).result)
      (fun _ => 1) (rebuildCost R A L u t z Δ C B r p) := by
  have first := lo.trans (Nat.le_add_right _ T.scheme.d)
  have last : 1 ≤ ((next R T L u t z Δ C B r)).scheme.m + ((next R T L u t z Δ C B r)).scheme.d :=
    (lo.trans (Nat.le_add_right _ (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r))))).trans (Nat.le_add_right ..)
  exact Attachment.Query.rebuild_net hu (Nat.sub_le ..)
    (p.access hu first hi _) le_rfl (p.access hu last end' _) le_rfl
    (Setup.parent T (History.Reset.Child.extra R Δ (T.scheme.h - (T.scheme.h - r)))) (fun _ => none) E.swept 0 (fun _ _ _ => rfl)
    (fun i => i.val.q.core.reciprocal) (fun i => (E.posted i).reciprocal)
    (fun _ _ => rfl) ((Nat.le_add_left ..).trans hw) allow

def pending (i : (((frame A L u z payload Δ C P))).state) : ((Format.pair (A.Requests (next R T L u t z Δ C B r) (slots A r) 0) (Attachment.format (A.transport (next R T L u t z Δ C B r) (slots A r))))).obj := ((E.swept i).requests, (E.swept i).result)

set_option maxHeartbeats 500000 in
theorem supply {v : ℕ} (hu : 3 ≤ v) (hw : width R A L u t z Δ C B r ≤ v)
    (lo : 1 ≤ T.scheme.m) (hi : T.scheme.m + T.scheme.d ≤ p.w) (end' : ((next R T L u t z Δ C B r)).scheme.m + ((next R T L u t z Δ C B r)).scheme.d ≤ p.w) :
    ∃ W : Finset (Table F), W.card ≤ 17 ∧
      Assembly.Computes F v W A.format (Format.pair (A.Requests (next R T L u t z Δ C B r) (slots A r) 0) (Attachment.format (A.transport (next R T L u t z Δ C B r) (slots A r)))) (fun i : (((frame A L u z payload Δ C P))).state => i.val.raw) E.pending
        (fun i => (E.query i).sweep_weight) (supplyCost R A L u t z Δ C B r p) := by
  obtain ⟨W, hw', ok, net⟩ := E.device hu hw lo hi
  have decode := E.rebuild (W := ↑W) hu hw lo hi end' ok
  have keep := Assembly.Computes.of_map (L := (W : Set (Table F))) (x := fun i => (E.swept i).requests) (y := fun i => (E.swept i).requests)
    (Map.circuit hu (Circuit.id F (A.Requests (next R T L u t z Δ C B r) (slots A r) 0))) (fun _ => rfl)
  have run := net.comp (keep.pair hu decode)
  simp only [mul_one] at run
  refine ⟨W, hw', run.mono ?_⟩
  unfold supplyCost
  dsimp only
  omega

end Choice
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {T : Template F}
    {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
    {r u z payload d B K H Δ C Y w t : ℕ} {σ κ : ℝ}

omit [Fintype F] in
private theorem raise {I : Type*} {X Y : Format} {v n : ℕ} {W L : Set (Table F)}
    {x : I → X.obj} {y : I → Y.obj} {c : I → F}
    (h : Assembly.Computes F v L X Y x y c n) (hl : L ⊆ W) : Assembly.Computes F v W X Y x y c n :=
  let ⟨f, hf, he⟩ := h
  ⟨f, hf.widen le_rfl hl, he⟩

omit [Fintype F] in
private theorem send {X Y : Snapshot.{1} F x y} {v n : ℕ} {W : Set (Table F)}
    (dest : X.state → Y.state) (weight : X.state → F)
    (ev : ∀ i a b, X.eval i a b = weight i * Y.eval (dest i) a b)
    (net : Assembly.Computes F v W X.port Y.port
      (fun i : X.state × Val x × Val y => X.encode i.1 i.2.1 i.2.2)
      (fun i => Y.encode (dest i.1) i.2.1 i.2.2) (fun i => weight i.1) n) :
    Transforms F v W X Y n := by
  obtain ⟨f, hf, he⟩ := net
  refine ⟨f, hf, fun i => ⟨Unit, inferInstance, fun _ => dest i, fun _ => weight i, ?_, ?_⟩⟩
  · intro a b
    rw [Fintype.sum_unique]
    exact ev i a b
  · intro a b j
    rw [Fintype.sum_unique]
    exact he (i, a, b) j

def runCost (R : Rotor F Y w) (A : Attachment T) (L : BorderLimit F x y)
    (u t z Δ C B r payload : ℕ) (p : Prices F) :=
  supplyCost R A L u t z Δ C B r p + 4 * (Attachment.payload x y payload T.scheme.m).width +
    A.shrinkCost (next R T L u t z Δ C B r) (slots A r) (copies t B) x y payload

namespace Choice
variable [NeZero Y] [NeZero w] {h : Input A L P p r 1 u u z payload d B K H σ}
    {s : Slice Δ Y w t} {hC : Δ ≤ C} {hk : 2 ^ t ≤ K} {R : Rotor F Y w} {hc : 1 ≤ κ}
    {cost : (Fintype.card R.E : ℝ) ≤ κ * Y * w}
    (E : Choice h s hC hk R hc cost)



def oldBits (i : ((Assembly.Snapshot.state ((frame A L u z payload Δ C P)) × Val x × Val y))) := i.1.val.data i.1.property.2 i.2.1 i.2.2

def output (i : ((Assembly.Snapshot.state ((frame A L u z payload Δ C P)) × Val x × Val y))) :=
  ((E.result i.1).raw, (E.result i.1).data (E.fits i.1) i.2.1 i.2.2)

def Carries (v : ℕ) (L' : Set (Table F)) (n : ℕ) :=
  Assembly.Computes F v L' (((Format.pair (A.Requests (next R T L u t z Δ C B r) (slots A r) 0) (Attachment.format (A.transport (next R T L u t z Δ C B r) (slots A r))))).pair (Attachment.payload x y payload T.scheme.m)) (((A.transport (Template.sweep (raw R T L u t z Δ C B r)) (slots A r))).port x y payload)
    (fun i : ((Assembly.Snapshot.state ((frame A L u z payload Δ C P)) × Val x × Val y)) => (E.pending i.1, oldBits i)) E.output (fun _ => 1) n

private theorem transform {v n : ℕ} {W : Set (Table F)} (hg : gain t ≤ K)
    (net : Assembly.Computes F v W (((frame A L u z payload Δ C P))).port (((A.transport (Template.sweep (raw R T L u t z Δ C B r)) (slots A r))).port x y payload)
      (fun i : ((Assembly.Snapshot.state ((frame A L u z payload Δ C P)) × Val x × Val y)) => (((frame A L u z payload Δ C P))).encode i.1 i.2.1 i.2.2) E.output
      (fun i => (E.query i.1).sweep_weight) n) :
    Transforms F v W ((frame A L u z payload Δ C P)) (interim A (Template.sweep (raw R T L u t z Δ C B r)) (slots A r) (copies t B) L u z payload 3 ((C ^ (900 + Y + 1))) (after L P K (2 * resetWidth κ w) (2 * resetWidth κ w) σ)) n := by
  let Y' := interim A (raw R T L u t z Δ C B r).sweep (slots A r) (copies t B) L u z payload 3 ((C ^ (900 + Y + 1))) (after L P K (2 * resetWidth κ w) (2 * resetWidth κ w) σ)
  let dest (i : (((frame A L u z payload Δ C P))).state) : Y'.state :=
    Subtype.mk (E.result i) (And.intro (And.intro (E.preserved i hg) (E.spare i)) (E.fits i))
  refine send (X := ((frame A L u z payload Δ C P))) (Y := Y') dest (fun i => (E.query i).sweep_weight) ?_ ?_
  · intro i a b
    exact E.eval i a b
  · exact net

theorem controller {v : ℕ} (hu : 3 ≤ v) (hw : width R A L u t z Δ C B r ≤ v)
    (lo : 1 ≤ T.scheme.m) (hi : T.scheme.m + T.scheme.d ≤ p.w) (end' : ((Template.sweep (raw R T L u t z Δ C B r))).scheme.m + ((Template.sweep (raw R T L u t z Δ C B r))).scheme.d ≤ p.w)
    (hg : gain t ≤ K) (fit : A.shrinkWidth (Template.sweep (raw R T L u t z Δ C B r)) (slots A r) (copies t B) ≤ v) :
    ∃ labels : Finset (Table F), labels.card ≤ 18 ∧ ∀ {W : Set (Table F)} {n : ℕ},
      (labels : Set _) ⊆ W → E.Carries v W n →
      Transforms F v W ((frame A L u z payload Δ C P)) (frame (A.shrink (Template.sweep (raw R T L u t z Δ C B r)) (slots A r) (copies t B)) L u z payload 3 ((C ^ (900 + Y + 1))) (after L P K (2 * resetWidth κ w) (2 * resetWidth κ w) σ))
        (runCost R A L u t z Δ C B r payload p + n) := by
  obtain ⟨old, hcard, net⟩ := E.supply hu hw lo hi end'
  let gate := A.shrinkGate (Template.sweep (raw R T L u t z Δ C B r)) (slots A r) (copies t B)
  refine ⟨insert gate old, (Finset.card_insert_le ..).trans (by omega), ?_⟩
  intro W n include' ship
  have inc : (old : Set (Table F)) ⊆ W := fun _ hx => include' (Finset.mem_insert_of_mem hx)
  have first := raise net inc
  have keep := Assembly.Computes.of_map (x := fun i : ((Assembly.Snapshot.state ((frame A L u z payload Δ C P)) × Val x × Val y)) => oldBits i) (y := fun i : ((Assembly.Snapshot.state ((frame A L u z payload Δ C P)) × Val x × Val y)) => oldBits i) (L := W) (Map.circuit hu (Circuit.id F (Attachment.payload x y payload T.scheme.m)))
    (fun _ => rfl)
  have run := ((first.restrict Prod.fst).par keep).comp ship
  simp only [mul_one, Function.comp_apply] at run
  have lift := transform E hg run
  have all := lift.comp (Contraction.shrink hu fit (include' (Finset.mem_insert_self ..)))
  exact all.mono (by unfold runCost next; omega)

end Choice
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Packing Assembly Assembly.History.Reset Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ C t d B : ℕ)

theorem height_short : Short (fun i : (Case F 1 d B) => i.height) := levels.short

theorem data_short : Short (fun i : (Case F 1 d B) => (Tile.data i.T).width) := by
  refine (Case.bits.add counters).mono fun i => ?_
  rw [Format.width_pair, Format.width_addr, Format.width_addr]

theorem walks_bound : Short (fun i : (Case F 1 d B) => 2 ^ ((i.T.scheme.d + 1) * depth d B i)) := by
  have h : Short (fun i : (Case F 1 d B) => 2 ^ (i.n + 8)) := tiles.short.exp_add (short_const (2 ^ 8))
  refine (h.pow (d + 1)).mono fun i => ?_
  rw [← pow_mul, mul_comm (i.n + 8)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.add_le_add_right i.h.degree 1))

theorem mask_bound : Short (fun i : (Case F 1 d B) => (Tile.coincides i.T.scheme.d (depth d B i)).width) := by
  refine ((walks_bound (F := F) d B).mul (walks_bound d B)).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec, Format.width_bit, mul_one]

theorem stats_bound : Short (fun i : (Case F 1 d B) => (i.T.Statistics (keyBits d B i)).width) := by
  have hc : Short (fun i : (Case F 1 d B) => i.T.CountBits) :=
    (spans.short.of_exp.add (short_const 1)).add (height_short d B)
  refine ((((height_short d B).add (short_const 1)).clog).add (Case.slots.short.mul hc)).mono fun i => ?_
  rw [Format.width_pair, Format.width_vec, Format.width_addr, Format.width_addr]

theorem row_bound : Short (fun i : (Case F 1 d B) => (Tile.row i.T i.a (keyBits d B i)).width) := by
  have hf : Short (fun i : (Case F 1 d B) => (Group.Flags i.T.scheme.d).width) := by
    refine (Case.slots.short.mul (short_const 2)).mono fun i => ?_
    rw [Format.width_vec, Format.width_pair, Format.width_bit]
  refine ((stats_bound d B).add (hf.add (tiles.short.mul (data_short d B)))).mono fun i => ?_
  rw [Format.width_pair, Format.width_pair (Group.Flags _), Format.width_vec (i.T.scheme.h - i.a)]

theorem history_bound :
    Short (fun i : (Case F 1 d B) => (Window.Walks (depth d B i) i.T.scheme.d (Tile.row i.T i.a (keyBits d B i))).width) := by
  refine ((walks_bound d B).mul (row_bound d B)).mono fun i => ?_
  rw [Format.width_vec]

theorem sample_bound : Short (fun i : (Case F 1 d B) =>
    (Tile.sample i.T i.a (keyBits d B i) (depth d B i) (shift P Δ d B i)).width) := by
  have extra := (child_factor P Δ d B).short.of_exp
  have start := (short_const 1).add extra
  have end' := (mask_bound (F := F) d B).add (history_bound d B)
  refine (start.add (((height_short d B).add Case.groups.short).add end')).mono fun i => ?_
  simp only [Tile.sample, Format.width_pair, Format.width_addr]
  rfl

theorem answer_bound : Short (fun i : (Case F 1 d B) => (Tile.output i.T (child P Δ C t d B i)).width) := by
  have h := child_bound P Δ C t d B
  have s : Short (fun i : (Case F 1 d B) => (BatchDescent.Trail.pointer i.T.scheme 0).width) := by
    refine ((short_const 1).add ((height_short d B).add spans.short.of_exp)).mono fun i => ?_
    simp only [BatchDescent.Trail.pointer, Format.width_pair, Format.width_addr, i.h.single]
    rw [Format.width_bit, Format.width_addr 0, zero_add, zero_add]
  refine ((h.bits.add h.count).add (h.spans.mul s)).mono fun i => ?_
  rw [Format.width_pair, Format.width_pair, Format.width_addr, Format.width_addr,
    Format.width_vec, Format.width_vec, show (child P Δ C t d B i).scheme.k = 0 from rfl, pow_zero, one_mul]

theorem printWidth_bound : Short (fun i : (Case F 1 d B) =>
    Tile.printWidth i.T (child P Δ C t d B i) (keyBits d B i) (depth d B i) (shift P Δ d B i)) :=
  (sample_bound P Δ d B).add (answer_bound P Δ C t d B)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Coloring Template Case

variable {F : Type} [Field F] (Δ d B : ℕ)
abbrev digits (i : (Case F 1 d B)) := indices i.T Δ i.z B

theorem apply_bound : Cost (fun i : (Case F 1 d B) => Mixing.applyCost i.height (History.Reset.Tile.data i.T) i.m) := by
  have h := (height_short (F := F) d B).add (data_short d B)
  have p := ((short_const 100).mul (((short_const 1).add h).pow 2)).add (((short_const 100).add h).pow 8)
  refine (Mixed.short Case.m (Short.block p)).mono fun i => ?_
  have hm : i.height ≤ i.m := (Nat.le_mul_of_pos_left _ (by decide : 0 < 4)).trans i.h.four
  simpa only [add_assoc] using BatchDescent.Restore.application i.height i.m (History.Reset.Tile.data i.T) hm

theorem indices_bound : Short (fun i : (Case F 1 d B) => indices i.T Δ i.z B) := by
  let c := 4 * (Template.Encodes.margin Δ) ^ 2 + 4
  refine (((short_const c).add (height_short d B)).add
    ((short_const (B ^ 3)).add units.short)).mono fun i => ?_
  apply Nat.add_le_add_left
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  calc
    _ ≤ (B ^ 3 + 1) * (1 + i.z) := by simp only [add_mul, mul_add, one_mul, mul_one]; omega
    _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_pow_clog (by decide) _)

theorem keys_bound : Short (fun i : (Case F 1 d B) => 2 ^ ((keyBits d B) i)) :=
  ((height_short d B).add (short_const 1)).exp_clog

theorem cols_bound : Short (fun i : (Case F 1 d B) => 2 ^ i.T.widthCols) :=
  Case.slots.short.exp_add (short_const (2 ^ 1))

theorem precision_bound : Short (fun i : (Case F 1 d B) => Mixing.precision i.height ((digits Δ d B) i)) :=
  ((short_const 2).mul ((height_short d B).add (indices_bound Δ d B))).add (short_const 1)

theorem profile_arity : Short (fun i : (Case F 1 d B) =>
    Mixing.arity i.T.widthCols i.height ((keyBits d B) i) i.T.profileBits ((digits Δ d B) i)) := by
  have hh := indices_bound (F := F) Δ d B
  have hk := keys_bound (F := F) d B
  have a := (short_const 4).mul (precision_bound (F := F) Δ d B)
  have b := (Case.bits.add counters).add ((cols_bound d B).mul hh)
  have c := ((short_const 2).add hk.of_exp).add (hk.mul hh)
  refine (a.add (b.add c)).mono fun i => ?_
  unfold Mixing.arity profileBits digits
  omega

theorem counterBits : Short (fun i : (Case F 1 d B) => i.T.CounterBits) :=
  spans.short.of_exp.add (short_const 1)

theorem headWidth : Short (fun i : (Case F 1 d B) => (Mix.Heads i.T ((keyBits d B) i)).width) := by
  refine ((cols_bound d B).mul ((short_const 1).add ((short_const 1).add (keys_bound d B).of_exp))).mono
    fun i => ?_
  simp only [Mix.Heads, Mixing.Header, Format.width_vec, Format.width_pair, Format.width_addr]
  exact le_rfl

theorem windowWidth : Short (fun i : (Case F 1 d B) => (Mix.Window i.T ((keyBits d B) i)).width) := by
  have s : Short (fun i : (Case F 1 d B) => 2 ^ i.T.scheme.d) := Case.slots.short
  have k := (keys_bound (F := F) d B).of_exp
  refine ((short_const 1).add ((s.mul (short_const 2)).add (k.add (s.mul k)))).mono fun i => ?_
  simp only [Mix.Window, Group.Flags, Mixing.Num, Format.width_vec, Format.width_pair, Format.width_addr]
  exact le_rfl

theorem summandWidth : Short (fun i : (Case F 1 d B) => (i.T.Summand ((digits Δ d B) i)).width) := by
  refine ((indices_bound Δ d B).add (Case.slots.short.mul (counterBits d B))).mono fun i => ?_
  rw [Format.width_pair, Format.width_addr, Format.width_vec, Format.width_addr]

theorem summaryWidth : Short (fun i : (Case F 1 d B) => Mix.arity i.T ((keyBits d B) i) (indices i.T Δ i.z B)) := by
  have a := ((short_const 3).add (data_short (F := F) d B)).add (summandWidth Δ d B)
  have b := (a.add ((indices_bound Δ d B).add (height_short d B))).add (keys_bound d B).of_exp
  exact (((b.add (windowWidth d B)).add (headWidth d B)).add (Case.bits.add counters)).add
    (profile_arity Δ d B)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Assembly Coloring Case

variable {F : Type} [Field F] (Δ d B : ℕ)

private theorem twice {g : (Case F 1 d B) → ℕ} (hg : Long g) : Cost (fun i : (Case F 1 d B) => 2 ^ i.height * (2 ^ i.height * g i)) := by
  refine (Mixed.long Case.m hg).mono fun i => ?_
  rw [← mul_assoc, ← pow_add]
  have hf : 4 * i.height ≤ i.m := i.h.four
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega))

private theorem once {g : (Case F 1 d B) → ℕ} (hg : Long g) : Cost (fun i : (Case F 1 d B) => 2 ^ i.height * g i) :=
  (twice d B hg).mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

private theorem rowCost : Row (fun i : (Case F 1 d B) => Mixing.rowCost i.height ((keyBits d B) i) ((digits Δ d B) i)) := by
  have p := (precision_bound (F := F) Δ d B).block
  have a := (height_short (F := F) d B).block
  have k := (keys_bound (F := F) d B).block
  have g := (indices_bound (F := F) Δ d B).block
  let x (j) := block_const (k := F) (b := 1) (d := d) (B := B) j
  have hcorr : Row (fun i : (Case F 1 d B) => Mixing.corrCost i.height ((digits Δ d B) i)) :=
    Block.blocks ((((x 1).add g).add p).add ((((x 2).mul a).add (x 3)).mul
      ((x 1).add ((x 4).mul p))) |>.add (((x 1).add p).add p))
  have small := Long.row (Block.long (k.mul g))
  have hp : Row (fun i : (Case F 1 d B) => Mixing.pairCost i.height ((keyBits d B) i) (Mixing.precision i.height ((digits Δ d B) i)) ((digits Δ d B) i)) := by
    refine ((p.blocks.add small).add (((Block.blocks (p.add g)).left k).scale 2)).mono fun i => ?_
    simp only [Mixing.pairCost, pow_add, mul_assoc]
    exact le_rfl
  have hword := p.add g
  have last := (Block.blocks (((x 1).add hword).add hword)).left k
  refine (((hcorr.add (small.scale 4)).add (hp.scale 4)).add last).mono fun i => ?_
  simp only [Mixing.rowCost, Mixing.wordLength, pow_add, mul_assoc]
  exact le_rfl

private theorem testCost {g : (Case F 1 d B) → ℕ} (hg : Case.Block g) :
    Cost (fun i : (Case F 1 d B) => Mixing.testCost (i.m + i.T.widthCols) ((keyBits d B) i + i.height) (g i) i.height) := by
  have hk := (keys_bound (F := F) d B).block
  have he := (cols_bound (F := F) d B).block
  have l := hg.long.add (hosts.add he.long.of_exp)
  have hc : Cost (fun i : (Case F 1 d B) => Mixing.collectCost (i.m + i.T.widthCols) ((keyBits d B) i + i.height) (g i)) := by
    have a := ((block_const 3).mul hg).add (((block_const 100).add hg).pow 5)
    refine ((Block.blocks a).expand he |>.left hk).mono fun i => ?_
    unfold Mixing.collectCost
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  have hm : Cost (fun i : (Case F 1 d B) => Mixing.maskCost ((keyBits d B) i + i.height) i.height (g i + (i.m + i.T.widthCols))) := by
    refine (((once d B l).left hk).add (((twice d B l).left hk).scale (Install.localCost 1))).mono fun i => ?_
    unfold Mixing.maskCost
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  have t := (height_short (F := F) d B).long
  have h₁ := (twice d B (((long_const 100).add l).pow 5)).left hk
  have h₂ := once d B (((long_const 100).add (t.add (l.add (hk.long.of_exp.add t)))).pow 42)
  refine ((hc.add hm).add (h₁.add h₂)).mono fun i => ?_
  unfold Mixing.testCost
  rw [mul_add, pow_add]
  exact le_of_eq (by ac_rfl)

theorem profile_cost : Cost (fun i : (Case F 1 d B) =>
    Mixing.extractionCost i.m i.T.widthCols i.height ((keyBits d B) i) i.T.profileBits ((digits Δ d B) i)
      + Mixing.cost (i.m + i.T.widthCols) i.height ((keyBits d B) i) ((digits Δ d B) i)) := by
  have hk := (keys_bound (F := F) d B).block
  have he := (cols_bound (F := F) d B).block
  have hg := (indices_bound (F := F) Δ d B).block
  have w := (precision_bound (F := F) Δ d B).block.add hg
  have cost : Cost (fun i : (Case F 1 d B) => Mixing.cost (i.m + i.T.widthCols) i.height ((keyBits d B) i) ((digits Δ d B) i)) :=
    ((rowCost Δ d B).expand he).add ((testCost d B w).scale 4)
  refine Mixed.add ?_ cost
  have a := (block_const 1).add (profile_arity (F := F) Δ d B).block
  have hd := Long.row (Block.long (hk.mul hg))
  have h₁ := (he.long.row.add ((block_const 1).blocks)).mul a
  have h₂ := (hd.left he).add (Block.blocks (he.mul hg))
  have h₃ := Row.expand (hg.blocks.add hd) he
  refine ((Row.hosts h₁).add (((Row.hosts h₂).add (h₃.scale 2)).scale 4)).mono fun i => ?_
  change _ + 4 * ((Format.vec i.m (.pair (Mixing.Matrix i.T.widthCols ((keyBits d B) i) ((digits Δ d B) i))
    (Mixing.Matrix i.height i.T.widthCols ((digits Δ d B) i)))).width + 2 * (Mixing.Rows _ _ _ _).width) ≤ _
  simp only [Mixing.Matrix, Mixing.Rows, Mixing.Input, Mixing.Num, Format.width_vec, Format.width_pair,
    Format.width_addr, mul_one]
  exact le_rfl

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
open Packing Assembly Assembly.History.Reset Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ C t d B : ℕ)

theorem pair_budget {A Z : (Case F 1 d B) → Format}
    (h : Cost (fun i => (A i).width)) (k : Cost (fun i => (Z i).width)) :
    Cost (fun i => ((A i).pair (Z i)).width) :=
  (h.add k).mono fun _ => (Format.width_pair ..).le

private theorem vec_budget {A : (Case F 1 d B) → Format} (h : Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec i.m (A i)).width) :=
  h.hosts.mono fun _ => (Format.width_vec ..).le

private theorem height_budget : Cost (fun i : (Case F 1 d B) => (Format.addr i.height).width) := by
  refine (height_short (F := F) d B).long.row.cost.mono fun i => ?_
  rw [Format.width_addr]

theorem pair_bound : Cost (fun i : (Case F 1 d B) => (Tile.pair i.T ((keyBits d B) i)).width) :=
  pair_budget d B Case.Child.parent.format (pair_budget d B (height_budget d B) (vec_budget d B (stats_bound d B).long.row))

theorem window_groups {A : (Case F 1 d B) → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : (Case F 1 d B) => (Fmt.groups i.m i.T.scheme.d i.a (A i)).width) := by
  have hc : Long (fun i : (Case F 1 d B) => 2 ^ i.T.scheme.d * i.m) := Case.slots.short.long.mul hosts
  refine (Row.hosts (hc.row.add h.block.groups)).mono fun i => ?_
  exact (Fmt.width_rows ..).le

private theorem data_budget : Cost (fun i : (Case F 1 d B) => (Mixing.Data i.height (Tile.data i.T) i.m).width) := by
  refine ((data_short (F := F) d B).block.blocks.hosts).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

private theorem groups_budget : Cost (fun i : (Case F 1 d B) => (Mixing.Groups i.height i.a (Tile.data i.T) i.m).width) := by
  refine (Row.hosts (Block.groups (tiles.short.block.mul (data_short d B).block))).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec, Format.width_vec]

theorem packet_bound : Cost (fun i : (Case F 1 d B) => Tile.packetCost i.T i.a ((keyBits d B) i)) := by
  have h₁ := pair_budget d B (height_budget (F := F) d B) (data_budget d B)
  have h₂ := window_groups d B (row_bound (F := F) d B)
  exact (((((pair_bound d B).scale 10).add (h₁.scale 2)).add (groups_budget d B)).add (h₂.scale 2)).add (apply_bound d B)

theorem maskCost_bound : Cost (fun i : (Case F 1 d B) => Tile.maskCost i.T ((depth d B) i)) := by
  have h : Long (fun i : (Case F 1 d B) => (100 + (i.m + 2 ^ ((i.T.scheme.d + 1) * (depth d B) i))) ^ 50) :=
    ((long_const 100).add (hosts.add (walks_bound d B).long)).pow 50
  exact Case.Child.parent.format.add (Mixed.long Case.m h)

theorem carry_blocks {A : (Case F 1 d B) → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : (Case F 1 d B) => (Format.vec ((child P Δ C t d B) i).scheme.m (.vec ((child P Δ C t d B) i).scheme.h (A i))).width) := by
  have H := child_bound P Δ C t d B
  refine (H.cost (H.layer h.block)).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

def readCost (i : (Case F 1 d B)) := i.p.fee (i.m + i.T.scheme.d) (Tile.volume i.T ((child P Δ C t d B) i) ((keyBits d B) i) ((depth d B) i))

theorem windowCost_bound : Cost (fun i : (Case F 1 d B) =>
    Tile.windowCost i.T ((child P Δ C t d B) i) ((keyBits d B) i) ((depth d B) i) ((Reset.shift P Δ d B) i) (readCost P Δ C t d B i)) := by
  have hc : Cost (fun i : (Case F 1 d B) => (Tile.gathered i.T ((child P Δ C t d B) i) ((keyBits d B) i) ((depth d B) i)).width) :=
    pair_budget d B (pair_bound d B) (pair_budget d B (vec_budget d B (mask_bound d B).long.row)
      (window_groups d B (history_bound d B)))
  have hpre := (((pair_bound d B).add (packet_bound d B)).add (maskCost_bound d B)).add hc
  have hquery := carry_blocks P Δ C t d B (sample_bound P Δ d B)
  have hv : Row (fun i : (Case F 1 d B) => Tile.volume i.T ((child P Δ C t d B) i) ((keyBits d B) i) ((depth d B) i)) :=
    (history_bound d B).block.groups
  have hread := Case.Child.parent.read Case.slots.short hv
  have hsteps : Short (fun i : (Case F 1 d B) => (depth d B) i + 1) :=
    (tiles.short.of_exp.add (short_const 8)).add (short_const 1)
  exact ((hpre.scale 100).add (hquery.scale 136)).add (hread.left hsteps.block)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Reset
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case.Child
open Assembly Coloring Width
variable {κ : Type} [Field κ] {b d B : ℕ} {N : (i : Case κ b d B) → Template i.F}
  {δ j p z : Case κ b d B → ℕ} (h : Child N δ) (hj : Short (fun i => 2 ^ j i))
  (hp : Short (fun i => 2 ^ p i)) (hz : Short (fun i => 2 ^ z i))

private theorem loadsShort : Short (fun i : (Case κ b d B) => i.payload) :=
  (Poly.of_le base_two (fun i : (Case κ b d B) => by
    unfold base Contraction.base
    have := Nat.zero_le (2 ^ i.r)
    have := Nat.zero_le (2 ^ i.A.k)
    have := Nat.zero_le (2 ^ i.A.e)
    have := Nat.zero_le (2 ^ i.T.scheme.e)
    omega)).grow base_short

include h hj in
private theorem rowLog : Short (fun i : (Case κ b d B) => i.A.carryRows (N i) (j i)) := by
  have a : Short (fun i : (Case κ b d B) => i.height + (i.A.k + i.A.e)) := levels.short.add (stations.short.of_exp.add ports.short.of_exp)
  have v := ((levels.short.mono h.extent).add (hj.of_exp.add (expMax ports.short h.spans).of_exp))
  exact (a.add v).mono (fun _ => max_le (Nat.le_add_right ..) (Nat.le_add_left ..))

include h hj in
private theorem rowCount : Row (fun i : (Case κ b d B) => 2 ^ i.A.carryRows (N i) (j i)) := by
  have a : Row (fun i : (Case κ b d B) => 2 ^ i.height * 2 ^ (i.A.k + i.A.e)) :=
    (Short.block (stations.short.exp_add ports.short)).blocks
  have v := h.layer (Short.block (hj.exp_add (expMax ports.short h.spans)))
  refine (a.add v).mono fun i => ?_
  unfold Attachment.carryRows
  rw [← pow_add, ← pow_add]
  rcases le_total (i.height + (i.A.k + i.A.e)) ((N i).scheme.h + (j i + i.A.spanBits (N i))) with a|a
  · rw [max_eq_right a]; exact Nat.le_add_left ..
  · rw [max_eq_left a]; exact Nat.le_add_right ..

include h hj hz in
theorem carryWidth : Short (fun i : (Case κ b d B) => i.A.carryWidth (N i) (j i) (z i) i.payload) := by
  have ptr : Short (fun i : (Case κ b d B) => i.A.pointer.width) := pair bit (pair (addr levels.short) (addr stations.short.of_exp))
  have req := pair (addr (h.transport hj)) (vec hj ptr)
  have rep := pair (addr hz.of_exp) (pair (addr (loadsShort.add (short_const 1))) (addr (h.rowLog hj)))
  exact req.add (vec hj (vec (expMax ports.short h.spans) rep))

include h in
private theorem bothHosts {f : (Case κ b d B) → ℕ} (hf : Row f) :
    Cost (fun i => (2 ^ i.m + 2 ^ (N i).scheme.m) * f i) := by
  simpa only [add_mul] using hf.hosts.add (h.cost hf)

include h hj hz in
private theorem emit : Cost (fun i : (Case κ b d B) => SpanPlan.emitCost i.m (N i).scheme.m (i.payload + 1) (z i)
    (i.A.carryRows (N i) (j i))) := by
  have w : Short (fun i : (Case κ b d B) => i.payload + 1) := loadsShort.add (short_const 1)
  have rows := h.rowCount hj
  have exp := rows.mul hz.block
  have size := ((short_const 100).add (((((short_const 2).mul (h.rowLog hj)).add hz.of_exp).add w))).pow 140
  have work := h.bothHosts (exp.mul (Short.block size))
  have entry := pair (addr hz.of_exp) (pair (addr w) (pair (addr w) (addr w)))
  have records : Row (fun i : (Case κ b d B) => (Format.vec (i.A.carryRows (N i) (j i))
      (Fragments.Entry (i.payload + 1) (z i))).width) :=
    (rows.mul (Short.block entry)).mono fun _ => (Format.width_vec ..).le
  have unit := (Short.long (addr w)).row
  have lengths := (Short.long (vec hz (addr w))).row
  have tab := pack unit (pack lengths records)
  have grid := pack (parent.vector tab) (h.vector tab)
  have ll := pack (parent.vector unit) (parent.vector lengths)
  have lr := pack (h.vector unit) (h.vector lengths)
  have keys : Cost (fun i : (Case κ b d B) => (Format.vec (i.m + z i) (.addr ((N i).scheme.m + z i))).width) :=
    ((Long.row (addr (h.address.add hz.long.of_exp))).expand hz.block).mono fun _ => (Format.width_vec ..).le
  have cols := pack (pack (pack ll lr) keys) (pack (parent.vector records) (h.vector records))
  refine (work.add (grid.add (cols.scale 34))).mono fun i => ?_
  rw [SpanPlan.emitCost, pow_add]

include h hj hp hz in
private theorem prep : Cost (fun i : (Case κ b d B) => i.A.carryPrep (N i) (j i) (z i) i.payload (p i)) := by
  have input := pack (h.requests hj hp) (h.attached (h.transport hj))
  have act := h.cost (h.layer (Short.block ((short_const 1).add (h.carryWidth hj hz))))
  have size := ((short_const 110).add ((short_const 4).mul ((hz.of_exp.add (h.rowLog hj)).add loadsShort))).pow 200
  have rows := (h.rowCount hj).mul (Short.block size)
  have data := (h.cost rows).add (Row.hosts (rows.left hz.block))
  refine (((((input.add act).add data).add (h.emit hj hz)).scale 1000)).mono fun i => ?_
  unfold Attachment.carryPrep
  simp only [add_mul, mul_assoc]
  rfl

include h in
private theorem volume : Total (fun i : (Case κ b d B) => Attachment.volume i.x i.y (N i).scheme.m) := by
  simpa only [Attachment.volume, add_assoc, mul_one] using
    (h.cost (long_const 1).row).total.add (outer_const 1).total

include h hj hp hz in
theorem carryCost : Total (fun i : (Case κ b d B) =>
    i.A.carryCost (N i) (j i) (p i) (z i) i.x i.y i.payload i.p) := by
  obtain ⟨K, hK⟩ := Prices.shipment_le
  have small : Outer (fun i : (Case κ b d B) => 1000 + i.p.W + i.payload + i.payload) :=
    (((outer_const 1000).add price).add loads).add loads
  have medium := ((small.block.add hz.block.of_exp).add (loads.block.add (block_const 1))).add (h.rowLog hj).block
  have big := ((((Block.long medium).add hosts).add h.address).add world).add power
  have row := (Long.row (big.pow K)).add ((h.rowCount hj).mul (medium.pow K))
  have work := h.bothHosts (row.left hz.block)
  have traffic := (parent.volume.add h.volume).mul (small.pow K)
  have costs := (Cost.total (((h.attached (h.transport hj)).scale 4).add work)).add traffic
  refine ((h.prep hj hp hz).total.add costs).mono fun i => ?_
  unfold Attachment.carryCost
  apply Nat.add_le_add_left
  simpa only [mul_assoc] using hK i.F i.p (i.A.transport (N i) (j i)).format.width
    i.m (Attachment.volume i.x i.y i.m) i.payload
    (N i).scheme.m (Attachment.volume i.x i.y (N i).scheme.m) i.payload
    (z i) (i.payload + 1) (i.A.carryRows (N i) (j i))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case.Child
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire}
    (D : Template F) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ)

structure Publication where
  R : ℕ
  g : ℕ
  P : Rounds.Input F x y D.scheme.h s.D T R g (10000 * L)
  Q : LocalTerm F x y D.scheme.h (s.b * z)
  ready : Concentrated P Q s.C s.d 10
  live : Nonempty Q.V
  r : D.format.obj
  showing : D.Shows r Q
  fits : D.scheme.Fits r.1 (2 ^ D.scheme.m + wd x + wd y) payload

abbrev publicEncoding :
    Encoding (fun i : Publication (x := x) (y := y) D s T L z payload => i.Q.diagram) where
  scheme := D.scheme
  volume := 2 ^ D.scheme.m + wd x + wd y
  height := payload
  extra := .vec D.scheme.m D.header
  rows i := i.r.1
  data i := i.r.2
  presents i := i.showing.pres
  fits i := i.fits

abbrev publication : Snapshot.{1} F x y := (publicEncoding D s T L z payload).snapshot
abbrev border := D.sweep.border (s.b * z) (1 / (s.D : ℝ) ^ 4)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
variable {F : Type} [Field F] {x y : Wire}

namespace BoundaryScale
variable (D : Template F) (z payload r : ℕ) (p : Prices F)

def base := 100 + 2 ^ r + D.scheme.h + Nat.clog 2 (1 + z) + 2 ^ D.scheme.e + payload + Nat.clog 2 (1 + D.scheme.ℓ + D.count)
def metadata := base D z payload r + D.scheme.ℓ + D.count
def short := metadata D z payload r + p.W
def outer := 100 + p.W + D.scheme.h + payload + D.scheme.e + Nat.clog 2 (1 + z)
def long := 100 + p.w + p.w ^ p.power + short D z payload r p
def cost (K : ℕ) :=
    2 ^ D.scheme.m * (long D z payload r p) ^ K + 2 ^ (D.scheme.m + D.scheme.h) * (short D z payload r p) ^ K +
      (wd x + wd y) * (outer D z payload p) ^ K

end BoundaryScale

structure Requirements (D : Template F) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ) (p : Prices F)
    (r d K : ℕ) : Prop where
  positive : 1 ≤ L
  unit : 0 < z
  lower : (s.b * z) * s.D ^ s.c ≤ T
  upper : T ≤ z * s.M
  height : s.n * r ≤ D.scheme.h
  room : s.K ≤ 2 ^ r
  slack : (s.K : ℝ) * T * (2 ^ (D.scheme.m + D.scheme.h) : ℕ) ≤ L * (2 : ℝ) ^ r
  degree : D.scheme.d ≤ d
  single : D.scheme.k = 0
  alphabet : Nat.clog 2 (Nat.card F) ≤ 2 ^ r
  small : (BoundaryScale.metadata D z payload r) ^ K ≤ D.scheme.m
  address : 4 * D.scheme.m ≤ p.w

structure Restored (D : Template F) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ) (p : Prices F)
    (r K : ℕ) where
  next : Layer F x y
  ready : next.Ready s.D (2 ^ s.p * T) (L / (2 : ℝ) ^ s.v) s.floor
  loopless : next.Loopless
  lower : D.scheme.m ≤ next.template.scheme.m
  seats : next.template.scheme.m + next.template.scheme.h ≤ D.scheme.m + D.scheme.h + K
  blocks : next.template.scheme.h + s.n * r = D.scheme.h
  ports : next.template.scheme.e ≤ 5
  degree : next.template.scheme.d = 3
  volume : next.volume = 2 ^ next.template.scheme.m + wd x + wd y
  height : next.height ≤ next.template.scheme.h + s.d + s.p + Nat.clog 2 T
  labels : next.template.scheme.ℓ + next.template.count ≤
    K * (D.scheme.ℓ + D.count) + (BoundaryScale.base D z payload r) ^ K
  keys : Finset (Table F)
  few : keys.card ≤ (BoundaryScale.short D z payload r p) ^ K
  transfer : Transforms F ((BoundaryScale.short D z payload r p) ^ K) keys
    (publication D s T L z payload) next.snapshot (BoundaryScale.cost (x := x) (y := y) D z payload r p K)

def Restarts (k : Type) [Field k] (s : Plan) (d K : ℕ) : Prop :=
  ∀ (F : Type) [Field F] [Fintype F] [Algebra k F] {x y : Wire} (D : Template F)
    (T : ℕ) (L : ℝ) (z payload : ℕ) (p : Prices F) (r : ℕ),
    Requirements D s T L z payload p r d K → Nonempty (Restored (x := x) (y := y) D s T L z payload p r K)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Coloring

variable {F : Type} [Field F] (D : Template F) (s : Plan) (z payload r : ℕ)

theorem width_bits {s : Plan} {T z : ℕ} (h : T ≤ z * s.M) : Nat.clog 2 T ≤ Nat.clog 2 (1 + z) + s.M := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  exact h.trans (Nat.mul_le_mul ((Nat.le_add_left ..).trans (Nat.le_pow_clog (by decide) _))
    Nat.lt_two_pow_self.le)

abbrev inside := D.sweep.cut (s.b * z) (1 / (s.D : ℝ) ^ 4)

theorem cut_length :
    (inside D s z).scheme.ℓ = D.scheme.ℓ + 1 + 2 ^ D.scheme.d ∧
    (border D s z).ℓ = D.scheme.ℓ + 1 + 2 ^ D.scheme.d + D.count ∧
    (inside D s z).count = 1 + D.count := by
  refine ⟨D.sweep.scheme.cut_length, D.sweep.border_length .., ?_⟩
  change (Format.pair .bit (.addr D.count)).width = _
  rw [Format.width_pair, Format.width_bit, Format.width_addr]

namespace BoundaryScale

omit [Field F] in
theorem base_lower : 100 + 2 ^ r + D.scheme.h + Nat.clog 2 (1 + z) + 2 ^ D.scheme.e + payload ≤ base D z payload r :=
  Nat.le_add_right ..

omit [Field F] in
theorem two : 2 ≤ base D z payload r := by
  have := base_lower D z payload r
  have := Nat.zero_le (2 ^ r)
  have := Nat.zero_le (2 ^ D.scheme.e)
  omega

omit [Field F] in
theorem lower : base D z payload r ≤ metadata D z payload r := by unfold metadata; omega

private theorem logarithm (a b c : ℕ) :
    Nat.clog 2 (1 + (a + 1 + 2 ^ b) + (a + 1 + 2 ^ b + c)) ≤ Nat.clog 2 (1 + a + c) + b + 3 := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  have h := Nat.le_pow_clog (by decide : 1 < 2) (1 + a + c)
  have h₁ := Nat.le_mul_of_pos_right (2 ^ Nat.clog 2 (1 + a + c)) (Nat.two_pow_pos b)
  have h₂ := Nat.le_mul_of_pos_left (2 ^ b) (Nat.two_pow_pos (Nat.clog 2 (1 + a + c)))
  rw [pow_add, pow_add]
  omega

variable {d : ℕ} (hd : D.scheme.d ≤ d)
include hd

theorem cut_base : Contraction.base (border D s z) r z payload ≤ 3 * base D z payload r + d := by
  obtain ⟨h₁, h₂, _⟩ := cut_length D s z
  change 100 + 2 ^ r + D.scheme.h + Nat.clog 2 (1 + z) + 2 + 2 ^ D.scheme.e + 2 ^ D.scheme.e + payload+
    Nat.clog 2 (1 + (inside D s z).scheme.ℓ + (border D s z).ℓ) ≤ _
  rw [h₁, h₂]
  have h := logarithm D.scheme.ℓ D.scheme.d D.count
  have := Nat.zero_le (2 ^ r)
  have := Nat.zero_le (2 ^ D.scheme.e)
  unfold base
  omega

theorem cut_short : Contraction.short (border D s z) r z payload ≤
    4 * metadata D z payload r + (4 + d + 2 * 2 ^ d) := by
  have h := cut_base D s z payload r hd
  have hg := Nat.pow_le_pow_right (by decide : 0 < 2) hd
  change Contraction.base (border D s z) r z payload + (inside D s z).scheme.ℓ +
    (border D s z).ℓ + (inside D s z).count ≤ _
  obtain ⟨h₁, h₂, h₃⟩ := cut_length D s z
  rw [h₁, h₂, h₃]
  unfold metadata
  omega

end BoundaryScale

variable {D s z payload r} {T d K K' : ℕ} {L : ℝ} {p : Prices F}

theorem Requirements.shrink (h : Requirements D s T L z payload p r d K) (hk : K' ≤ K) :
    Requirements D s T L z payload p r d K' :=
  { h with small := (Nat.pow_le_pow_right
      ((show 0 < 2 by decide).trans_le ((BoundaryScale.two ..).trans (BoundaryScale.lower ..))) hk).trans h.small }

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
variable {F : Type} [Field F] {x y : Wire} {D : Template F} {s : Plan} {p : Prices F}
  {r d z payload T H K : ℕ} {L : ℝ}

namespace BoundaryScale

theorem linear {N : ℕ} (hn : 2 ≤ N) (a b : ℕ) : a * N + b ≤ N ^ (a + b + 1) := by
  have hf := Nat.lt_two_pow_self (n := a + b)
  have hb := Nat.le_mul_of_pos_right b (show 0 < N by omega)
  calc
    _ ≤ (a + b) * N := by rw [add_mul]; omega
    _ ≤ N ^ (a + b) * N := Nat.mul_le_mul_right _ (hf.le.trans (Nat.pow_le_pow_left hn _))
    _ = _ := (pow_succ ..).symm

def charge (d : ℕ) := 4 + (4 + d + 2 * 2 ^ d) + 1

theorem coded (hd : D.scheme.d ≤ d) :
    Contraction.short (border D s z) r z payload ≤ (metadata D z payload r) ^ (charge d) :=
  (cut_short D s z payload r hd).trans (linear ((two ..).trans (lower ..)) _ _)

theorem origin (hd : D.scheme.d ≤ d) :
    Contraction.base (border D s z) r z payload ≤ (base D z payload r) ^ (3 + d + 1) :=
  (cut_base D s z payload r hd).trans (linear (two ..) _ _)

theorem increasing (hj : H ≤ K) : cost (x := x) (y := y) D z payload r p H ≤
    cost (x := x) (y := y) D z payload r p K := by
  have hm := (two D z payload r).trans (lower ..)
  have hS : 0 < short D z payload r p := by unfold short; omega
  have hO : 0 < outer D z payload p := by unfold outer; omega
  have hL : 0 < long D z payload r p := by unfold long; positivity
  unfold cost
  gcongr

theorem plus : cost (x := x) (y := y) D z payload r p H + cost (x := x) (y := y) D z payload r p K ≤
    cost (x := x) (y := y) D z payload r p (max H K + 1) := by
  have hm := (two D z payload r).trans (lower ..)
  have hs : 2 ≤ short D z payload r p := by unfold short; omega
  have ho : 2 ≤ outer D z payload p := by unfold outer; omega
  have hl : 2 ≤ long D z payload r p := hs.trans (Nat.le_add_left ..)
  unfold cost
  rw [add_add_add_comm, add_add_add_comm (2 ^ D.scheme.m * _ ^ H), ← mul_add, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (BatchDescent.Phase.Poly.pow_sum hl ..))
    (Nat.mul_le_mul_left _ (BatchDescent.Phase.Poly.pow_sum hs ..)))
    (Nat.mul_le_mul_left _ (BatchDescent.Phase.Poly.pow_sum ho ..))

end BoundaryScale

theorem Requirements.pass (h : Requirements D s T L z payload p r d K)
    (hk : BoundaryScale.charge d * H + 5 ≤ K) :
    4 * D.scheme.h ≤ D.scheme.m ∧ (short (border D s z) r z payload) ^ H ≤ D.scheme.m ∧
      2 * (D.scheme.m + s.n * r + s.K) ≤ p.w := by
  let a := BoundaryScale.metadata D z payload r
  have hm : 2 ≤ a := (BoundaryScale.two ..).trans (BoundaryScale.lower ..)
  have hb := (BoundaryScale.base_lower D z payload r).trans (BoundaryScale.lower ..)
  have hx : 4 * a ≤ D.scheme.m := calc
    _ ≤ a ^ 5 := BoundaryScale.linear hm 4 0
    _ ≤ a ^ K := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := h.small
  have height := h.height
  have room := h.room
  have address := h.address
  have := Nat.zero_le (2 ^ D.scheme.e)
  have := Nat.zero_le (2 ^ r)
  refine ⟨by omega, ?_, by omega⟩
  calc
    _ ≤ (a ^ BoundaryScale.charge d) ^ H := Nat.pow_le_pow_left (BoundaryScale.coded h.degree) H
    _ ≤ a ^ K := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ _ := h.small

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Packing Rounds

variable {F : Type} [Field F] {x y : Wire} {h u : ℕ}

abbrev Rounds.LocalTerm.sweep (Q : LocalTerm F x y h u) : LocalTerm F x y h u :=
  { Q with diagram := Q.diagram.sweep
           freeze := ⟨Q.freeze.frozen, Q.freeze.exterior, Q.freeze.separate⟩
           frame := ⟨Q.frame.place, Q.frame.frozen, Q.frame.keep, Q.frame.N, Q.frame.C, Q.frame.ns,
             Q.frame.cs, Q.frame.sub, Q.frame.group, Q.frame.edge, Q.frame.full⟩ }

namespace Assembly.Template.Shows
variable {D : Template F} {r : D.format.obj} {Q : LocalTerm F x y D.scheme.h u} (p : D.Shows r Q)

def sweep : D.sweep.Shows r Q.sweep where
  pres := p.pres.sweep
  host := p.host
  vertex := p.vertex
  directed t := by
    change D.scheme.direction r.1 (p.pres.sweepSeats.ends t).1 = _
    rw [p.pres.sweep_end]; exact p.directed t
  uniform t := by
    change D.scheme.width r.1 (p.pres.sweepSeats.ends (.inl (.inr t))).1 = _
    rw [p.pres.sweep_end]; exact p.uniform t
  index := p.index
  neighbor := p.neighbor
  live := p.live
  frozen := p.frozen
  closed := p.closed
  reciprocal := p.reciprocal
  edge := p.edge
  core := p.core
  charge := p.charge
  amount := p.amount

end Assembly.Template.Shows

namespace Rounds.Contraction.Publication
variable {D : Template F} {s : Plan} {T z payload : ℕ} {L : ℝ}
  (X : Publication (x := x) (y := y) D s T L z payload)

def sweep : Publication (x := x) (y := y) D.sweep s T L z payload where
  R := X.R
  g := X.g
  P := X.P
  Q := X.Q.sweep
  ready := ⟨X.ready.cells, X.ready.coreDegree, X.ready.fullDegree, X.ready.frozenCount,
    X.ready.frozenMax, X.ready.frozenSquare, X.ready.coreMax, X.ready.coreSum⟩
  live := X.live
  r := X.r
  showing := X.showing.sweep
  fits := X.fits

def Neutral : Prop :=
  ∀ v, X.Q.diagram.arity v = 0 → ∀ t, Transcript.sample (X.Q.diagram.table v) t = 1

theorem neutral : X.sweep.Neutral := X.Q.diagram.sweep_neutral

end Rounds.Contraction.Publication
end OAI.LinearAlgebra.MatrixExponent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Publication
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {s : Plan} {T z payload : ℕ} {L : ℝ}
  (X : Publication (x := x) (y := y) D s T L z payload) (h : D.scheme.k = 0)
  (hs : s.Fits) (hz : 0 < s.b * z) (hL : 1 ≤ L) (hT : 0 < T)

abbrev packet := X.showing.encloses h hz (frozen hs L X.Q) rfl rfl

abbrev entry : Attachment.Data ((D.border (s.b * z) (1 / (s.D : ℝ) ^ 4))) x y (s.b * z) :=
  incoming hs L X.Q hz X.showing.packets (X.packet h hs hz)

include hL hT in
theorem ready_entry (hn : X.Neutral) :
    Ready ((D.border (s.b * z) (1 / (s.D : ℝ) ^ 4))) (fringe s T L) z s.c (s.D ^ s.c) (origin s T L) (X.entry h hs hz) := by
  refine incoming_ready hs (X.packet h hs hz) X.ready hL hT X.live (fun i => hn i.val) ?_ ?_
  · intro j
    exact (X.showing.span hz (frozen hs L X.Q) rfl rfl j).ge
  · intro i
    exact ⟨_, (X.showing.charge i.val).trans (Nat.cast_add ..).symm⟩

theorem fit_entry : (X.entry h hs hz).Fits payload := (X.showing.retag h (frozen hs L X.Q)).fits X.fits

theorem eval_entry : (X.entry h hs hz).diagram.eval = X.Q.diagram.eval :=
  funext fun i => funext fun j => X.Q.freeze.reconstruct i j

theorem store_entry (i : Val x) (j : Val y) :
    (X.entry h hs hz).data (X.fit_entry h hs hz) i j = D.scheme.store X.r.1 X.fits (X.showing.pres.exterior i j) :=
  eq_of_heq ((X.showing.retag h (frozen hs L X.Q)).store X.fits i j)

def out : (initial (x := x) (y := y) (border D s z) s T L z payload).state :=
  ⟨X.sweep.entry h hs hz, X.sweep.ready_entry h hs hz hL hT X.neutral, X.sweep.fit_entry h hs hz⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Publication
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} (D : Template F) (s : Plan) (z payload : ℕ)

abbrev admitLabel := weightTable (A := .addr D.scheme.ℓ) (D := .addr D.scheme.ℓ) id D.scheme.scalar

theorem admitLabel_arity : Processor.arity (admitLabel D) = 2 * D.scheme.ℓ := by
  simp only [admitLabel, weightTable, Processor.arity, lookup, wd_word, Format.width_addr, two_mul]

def admitCost (x y : Wire) : ℕ :=
  let width := (Attachment.payload x y payload D.scheme.m).width
  updateCost D.scheme.m D.scheme.d D.scheme.h (.addr D.scheme.ℓ) (.addr D.scheme.ℓ) +
    4 * (Format.vec D.scheme.m D.header).width + 4 * width +
    (D.sweep.encloseCost (s.b * z) (1 / (s.D : ℝ) ^ 4) + 4 * width)

variable {D s z payload} {L : ℝ} {T : ℕ}

theorem admit_transfer (hs : s.Fits) (hz : 0 < s.b * z) (hL : 1 ≤ L) (hT : 0 < T)
    (h : D.scheme.k = 0) : Transforms F (3 + 2 * D.scheme.ℓ) {admitLabel D}
      (publication (x := x) (y := y) D s T L z payload) (initial (border D s z) s T L z payload)
      (admitCost D s z payload x y) := by
  let u := 3 + 2 * D.scheme.ℓ
  let G : Set (Table F) := {admitLabel D}
  have hu : 3 ≤ u := Nat.le_add_right ..
  have hE := ((publicEncoding (x := x) (y := y) D s T L z payload)).sweep_stage (L := G) hu (Nat.le_add_left ..) (Set.mem_singleton _)
  let f := D.sweep.enclose (s.b * z) (1 / (s.D : ℝ) ^ 4)
  have build := D.sweep.enclose_net (s.b * z) (1 / (s.D : ℝ) ^ 4) (L := G) hu
  have keep := Map.circuit (L := G) hu (Circuit.id F ((publicEncoding (x := x) (y := y) D s T L z payload)).payload)
  have net := build.par keep
  let out := fun i : Publication (x := x) (y := y) D s T L z payload => i.out h hs hz hL hT
  have after := Transforms.of_map (X := ((publicEncoding (x := x) (y := y) D s T L z payload)).sweep.snapshot) (Y := initial (border D s z) s T L z payload)
    (Prod.map f id) out net
    (fun i => (Publication.eval_entry (Publication.sweep i) h hs hz).symm)
    (fun i a b => Prod.ext rfl (Publication.store_entry (Publication.sweep i) h hs hz a b).symm)
  exact hE.comp after

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Coloring

private theorem budget14 {n : ℕ} (hn : 100 ≤ n) :
    4 * n ^ 2 + 24 * n + 24 + n ^ 13 ≤ n ^ 14 := by
  have h₁ : n ≤ n ^ 13 := Nat.le_self_pow (by decide) n
  have h₂ : n ^ 2 ≤ n ^ 13 := Nat.pow_le_pow_right (by omega) (by decide)
  calc
    _ ≤ n ^ 13 * 100 := by omega
    _ ≤ n ^ 13 * n := Nat.mul_le_mul_left _ hn
    _ = _ := (pow_succ ..).symm

variable {F : Type} [Field F] (D : Template F) (s : Plan) (z payload : ℕ) (x y : Wire)

theorem admit_cost :
    let short := 10000 + ((2 ^ D.scheme.d)) + (D.scheme.ℓ) + D.count + payload
    admitCost D s z payload x y ≤ 2 ^ (D.scheme.m) * (short + (D.scheme.m)) ^ 14 + 2 ^ ((D.scheme.m) + (D.scheme.h)) * short ^ 14 +
      (wd x + wd y) * (100 + payload) ^ 14 := by
  intro short
  let t := short + (D.scheme.m)
  have hshort : 10000 + ((2 ^ D.scheme.d)) + (D.scheme.ℓ) + D.count ≤ short := Nat.le_add_right ..
  have hp : ((2 ^ D.scheme.d)) ≤ short := by unfold short; omega
  have hmin : 10000 ≤ short := by unfold short; generalize ((2 ^ D.scheme.d)) = n; omega
  have hlong : short ≤ t := Nat.le_add_right ..
  have hw : payload ≤ short := Nat.le_add_left ..
  have hm : (D.scheme.m) ≤ t := Nat.le_add_left ..
  have hcost : D.sweep.encloseCost (s.b * z) (1 / (s.D : ℝ) ^ 4) ≤ 2 ^ (D.scheme.m) * t ^ 13 + 2 ^ ((D.scheme.m) + (D.scheme.h)) * short ^ 2 :=
    D.sweep.enclose_bound _ _ hshort
  have hh : (Format.vec D.scheme.m D.header).width = 2 ^ (D.scheme.m) * (2 + ((2 ^ D.scheme.d)) * 2 + 2 ^ (D.scheme.h) * D.count) := by
    simp only [Template.header, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
    rw [Format.width_bit]
    ring
  have hwidth : (Attachment.payload x y payload (D.scheme.m)).width ≤ (payload + 1) * (2 * (2 ^ (D.scheme.m) + wd x + wd y)) :=
    Fmt.width_payload ..
  have main : 4 * (((2 ^ D.scheme.d)) * (D.scheme.m)) + 8 * ((2 ^ D.scheme.d)) + 16 * payload + 24 + t ^ 13 ≤ t ^ 14 := by
    have hu : ((2 ^ D.scheme.d)) * (D.scheme.m) ≤ t ^ 2 := (Nat.mul_le_mul (hp.trans hlong) hm).trans_eq (pow_two t).symm
    have hb := budget14 (show 100 ≤ t by omega)
    omega
  have cell : 1 + 2 * (D.scheme.ℓ) + 4 * D.count + short ^ 2 ≤ short ^ 14 := by
    have hb := budget14 (show 100 ≤ short by omega)
    generalize ((2 ^ D.scheme.d)) = n at hshort
    omega
  have bit : 16 * (payload + 1) ≤ (100 + payload) ^ 14 := by
    have hb := budget14 (show 100 ≤ 100 + payload by omega)
    omega
  unfold admitCost updateCost
  dsimp only
  rw [hh, Format.width_addr]
  calc
    _ ≤ 2 ^ (D.scheme.m) * (4 * (((2 ^ D.scheme.d)) * (D.scheme.m)) + 2 ^ (D.scheme.h) * (1 + (D.scheme.ℓ) + (D.scheme.ℓ))) + 4 * (2 ^ (D.scheme.m) * (2 + ((2 ^ D.scheme.d)) * 2 + 2 ^ (D.scheme.h) * D.count))
        + 4 * ((payload + 1) * (2 * (2 ^ (D.scheme.m) + wd x + wd y))) +
        (2 ^ (D.scheme.m) * t ^ 13 + 2 ^ ((D.scheme.m) + (D.scheme.h)) * short ^ 2 + 4 * ((payload + 1) * (2 * (2 ^ (D.scheme.m) + wd x + wd y)))) := by
      exact Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_left _ hwidth) _)
        (Nat.add_le_add hcost (Nat.mul_le_mul_left _ hwidth))
    _ = 2 ^ (D.scheme.m) * (4 * (((2 ^ D.scheme.d)) * (D.scheme.m)) + 8 * ((2 ^ D.scheme.d)) + 16 * payload + 24 + t ^ 13) +
        2 ^ ((D.scheme.m) + (D.scheme.h)) * (1 + 2 * (D.scheme.ℓ) + 4 * D.count + short ^ 2) + (wd x + wd y) * (16 * (payload + 1)) := by
      rw [pow_add]
      generalize t ^ 13 = T, short ^ 2 = S
      ring
    _ ≤ _ := Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ main)
      (Nat.mul_le_mul_left _ cell)) (Nat.mul_le_mul_left _ bit)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end
end
