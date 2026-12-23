import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book057
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book058
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book061
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book062
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
open Assembly
variable {F : Type} [Field F] {x y : Wire} {T : Template F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r b u v z payload d B K H : ℕ} {σ : ℝ}

private theorem bank_size (m n h w : ℕ) (hm : 2 * n + h + 4 ≤ m) (hw : 2 * m ≤ w) :
    2 ^ (n + 1) * ((h + 1) * (2 ^ m + 2 ^ (m + (n + 1)))) < 2 ^ w := by
  have hx : 2 ^ m + 2 ^ (m + (n + 1)) ≤ 2 ^ (m + (n + 1) + 1) := by
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_le_add_right (Nat.pow_le_pow_right (by decide) (Nat.le_add_right ..)) _
  calc
    _ ≤ 2 ^ (n + 1) * (2 ^ h * 2 ^ (m + (n + 1) + 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul Nat.lt_two_pow_self hx)
    _ = 2 ^ ((n + 1) + (h + (m + (n + 1) + 1))) := by rw [← pow_add, ← pow_add]
    _ < _ := Nat.pow_lt_pow_right (by decide) (by omega)

theorem fanout (h : Input A L P p r b u v z payload d B K H σ) :
    2 ^ (r + 1) * ((payload + 1) * (2 ^ T.scheme.m + 2 ^ (T.scheme.m + (r + 1)))) < 2 ^ p.w := by
  apply bank_size _ _ _ _ _ h.upper
  have hs : short A r z payload ≤ T.scheme.m :=
    (Nat.le_self_pow h.positive.ne' _).trans h.small
  have hj := h.group
  have ha := Nat.two_pow_pos A.k
  have hb := Nat.two_pow_pos A.e
  have hc := Nat.two_pow_pos T.scheme.e
  have hr : r < 2 ^ r := Nat.lt_two_pow_self
  unfold short base at hs
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Beat
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {T : Template F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r b u v z payload d B K H Δ C : ℕ} {σ : ℝ}
  (h : Input A L P p r b u v z payload d B K H σ)
  (q : (frame A L u z payload Δ C P).state)

include h in
theorem size_bound (j : q.val.q.core.post.toPresentation.BorderSpan) :
    q.val.q.core.post.toPresentation.borderWidth j ≤ B * z := by
  let s := q.val.q.core.post
  let t := q.val.G.units.place j.val.1
  have hu : (s.atBlock t).peer 0 j.val.2 = none := by
    have he := j.property.2
    rw [s.vertex_eq] at he
    exact Option.map_eq_none_iff.mp he
  have hh : s.toPresentation.borderWidth j = (s.atBlock t).width 0 j.val.2 := by
    rw [Scheme.Presentation.borderWidth, s.vertex_eq]
    rfl
  have hs : s.toPresentation.borderWidth j ≤ q.val.G.tetherLoad t := by
    rw [hh, ← s.exterior_volume]
    unfold Pattern.volume
    apply le_trans _ (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j.val.2))
    simp [hu]
  refine hs.trans ?_
  have hl := (q.val.G.core_le_load t.1 t.2).trans ((q.property.1.bounded.2.2 t.1 t.2).trans h.ceiling)
  have he : (q.val.G.tetherLoad t : ℝ) ≤ B * (z : ℝ) := (le_add_of_nonneg_right (by positivity)).trans hl
  exact_mod_cast he

def precision (z B g : ℕ) := Nat.clog 2 (B * g * B * z + 1)

variable (g : ℕ)

include h in
theorem count_bound {m : ℕ} (hb' : m ≤ B) :
    (m : ℝ) * (g * P.load) < 2 ^ (precision z B g) := by
  have hn : (B * g * B) * z < 2 ^ (precision z B g) := Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _)
  have hm : (m : ℝ) ≤ B := Nat.cast_le.mpr hb'
  calc
    _ ≤ (B : ℝ) * ((g : ℝ) * (B * z)) :=
      mul_le_mul hm (mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _))
        (mul_nonneg (Nat.cast_nonneg _) ((Nat.cast_nonneg _).trans h.load)) (Nat.cast_nonneg _)
    _ = ((B * g * B) * z : ℕ) := by simp only [Nat.cast_mul, mul_assoc]
    _ < _ := by exact_mod_cast hn

variable {a z' : ℕ} (G : HostNet F q.val.L a z')

include h in
theorem valid_of_charge (hmass : G.mass ≤ q.val.L.cap) (bound : ∀ v i, G.load v i ≤ g * P.load) :
    (Template.Meter.bounded (precision z B g) (1 / (L.denom : ℝ)) (1 / (2 : ℝ) ^ L.discount)).Valid G := by
  have he := q.property.1
  have hscale : g * P.load < q.val.L.scale * (2 : ℝ) ^ (precision z B g) := by
    rw [he.scale, one_div_mul_eq_div, lt_div_iff₀ (Nat.cast_pos.mpr h.denom)]
    exact (mul_comm _ _).trans_lt (count_bound h g h.scale)
  have hrate : (2 : ℝ) ^ q.val.L.discount * (g * P.load) < 2 ^ (precision z B g) := by
    simpa only [he.discount, Nat.cast_pow, Nat.cast_ofNat] using count_bound h g h.discount
  have hm := Template.Meter.valid_of_charge (G) (precision z B g) _ hmass bound hscale hrate (by
      intro j
      obtain ⟨u, _, hu⟩ := he.charge j
      exact ⟨u, hu⟩)
  change (Template.Meter.bounded _ q.val.L.scale (1 / (2 : ℝ) ^ q.val.L.discount)).Valid G at hm
  rw [he.scale, he.discount] at hm
  exact hm

include h in
theorem charges (bound : ∀ v i, G.load v i ≤ g * P.load) :
    ∃ δ : ℝ, 0 < δ ∧ (∀ t, δ ≤ q.val.L.scale * q.val.L.charge t) ∧
      ∀ v i, G.load v i ≤ (B * g * B : ℕ) * δ := by
  have hd : (0 : ℝ) < L.denom := Nat.cast_pos.mpr h.denom
  refine ⟨(z : ℝ) / L.denom, div_pos (Nat.cast_pos.mpr h.zpos) hd, ?_, ?_⟩
  · intro t
    obtain ⟨n, hn, hq⟩ := q.property.1.charge t
    rw [hq, q.property.1.scale, one_div_mul_eq_div]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr hn) hd.le
  · intro v i
    refine ((bound v i).trans (mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _))).trans ?_
    rw [← mul_div_assoc, le_div_iff₀ hd, Nat.cast_mul, Nat.cast_mul]
    have hpos : 0 ≤ (g : ℝ) * (B * z) := by positivity
    exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h.scale) hpos).trans_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Packing
export BatchDescent.Phase (Poly)
namespace Poly
export MatrixExponent.BatchDescent.Phase.Poly (const of_le pow_sum)
end Poly

structure Case (k : Type) [Field k] (b d B : ℕ) where
  F : Type
  [field : Field F]
  [finite : Fintype F]
  [alg : Algebra k F]
  x : Wire
  y : Wire
  T : Template F
  A : Attachment T
  L : BorderLimit F x y
  P : Bound
  p : Prices F
  r : ℕ
  u : ℕ
  v : ℕ
  z : ℕ
  payload : ℕ
  K : ℕ
  H : ℕ
  σ : ℝ
  h : Input A L P p r b u v z payload d B K H σ

instance proofInstance065_1 : ProjectionType (@Case.field) := @Case.field
instance proofInstance065_2 : ProjectionType (@Case.finite) := @Case.finite
instance proofInstance065_3 : ProjectionType (@Case.alg) := @Case.alg

namespace Case
variable {k : Type} [Field k] {b d B : ℕ} (i : Case k b d B)

abbrev m := i.T.scheme.m
abbrev height := i.T.scheme.h
abbrev a := i.height - i.r
abbrev n := i.height - i.a
abbrev base := Contraction.base i.A i.r i.z i.payload
abbrev short := Contraction.short i.A i.r i.z i.payload
abbrev block := i.short + i.p.W
abbrev outer := 100 + i.payload + i.p.W
abbrev long := 100 + i.p.w + i.p.w ^ i.p.power + i.p.W + i.short

theorem n_eq : i.n = i.r := Nat.sub_sub_self i.h.group
theorem positive : 0 < i.v := i.h.zpos.trans_le i.h.vpos

private theorem nonneg : 0 ≤ 2 ^ i.r ∧ 0 ≤ 2 ^ i.A.k ∧ 0 ≤ 2 ^ i.A.e ∧ 0 ≤ 2 ^ i.T.scheme.e :=
  ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩

theorem base_two : 2 ≤ i.base := by unfold base Contraction.base; have := i.nonneg; omega
theorem base_short : i.base ≤ i.short := by unfold short Contraction.short base; omega
theorem short_block : i.short ≤ i.block := Nat.le_add_right ..
theorem outer_block : i.outer ≤ i.block := by
  unfold outer block short Contraction.short Contraction.base
  have := i.nonneg
  omega
theorem block_long : i.block ≤ i.long := by unfold block long; have := Nat.zero_le (i.p.w ^ i.p.power); omega
theorem short_two : 2 ≤ i.short := i.base_two.trans i.base_short
theorem block_two : 2 ≤ i.block := i.short_two.trans i.short_block
theorem outer_two : 2 ≤ i.outer := by unfold outer; omega
theorem long_two : 2 ≤ i.long := i.block_two.trans i.block_long

abbrev Base (f : (Case k b d B) → ℕ) := Poly base f
abbrev Short (f : (Case k b d B) → ℕ) := Poly short f
abbrev Block (f : (Case k b d B) → ℕ) := Poly block f
abbrev Outer (f : (Case k b d B) → ℕ) := Poly outer f
abbrev Long (f : (Case k b d B) → ℕ) := Poly long f

variable {f : Case k b d B → ℕ}

theorem Base.short (h : Base f) : Short f := h.grow base_short
theorem Short.block (h : Short f) : Block f := h.grow short_block
theorem Outer.block (h : Outer f) : Block f := h.grow outer_block
theorem Block.long (h : Block f) : Long f := h.grow block_long
theorem Short.long (h : Short f) : Long f := h.block.long

theorem base_const (c : ℕ) : Base (fun _ : (Case k b d B) => c) := Poly.const base_two c
theorem short_const (c : ℕ) : Short (fun _ : (Case k b d B) => c) := Poly.const short_two c
theorem block_const (c : ℕ) : Block (fun _ : (Case k b d B) => c) := Poly.const block_two c
theorem outer_const (c : ℕ) : Outer (fun _ : (Case k b d B) => c) := Poly.const outer_two c
theorem long_const (c : ℕ) : Long (fun _ : (Case k b d B) => c) := Poly.const long_two c

theorem blocks : Base (fun i : (Case k b d B) => 2 ^ i.r) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem levels : Base (fun i : (Case k b d B) => i.height) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base height; have := i.nonneg; omega)
theorem units : Base (fun i : (Case k b d B) => Nat.clog 2 (1 + i.z)) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem stations : Base (fun i : (Case k b d B) => 2 ^ i.A.k) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem ports : Base (fun i : (Case k b d B) => 2 ^ i.A.e) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem spans : Base (fun i : (Case k b d B) => 2 ^ i.T.scheme.e) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem lengths : Base (fun i : (Case k b d B) => Nat.clog 2 (1 + i.T.scheme.ℓ + i.A.ℓ)) :=
  Poly.of_le base_two (fun i => by unfold base Contraction.base; have := i.nonneg; omega)
theorem counters : Short (fun i : (Case k b d B) => i.T.count) :=
  Poly.of_le short_two (fun i => by unfold short Contraction.short; omega)
theorem bits : Short (fun i : (Case k b d B) => i.T.scheme.ℓ) :=
  Poly.of_le short_two (fun i => by unfold short Contraction.short; omega)
theorem labels : Short (fun i : (Case k b d B) => i.A.ℓ) :=
  Poly.of_le short_two (fun i => by unfold short Contraction.short; omega)
theorem price : Outer (fun i : (Case k b d B) => i.p.W) := Poly.of_le outer_two (fun _ => Nat.le_add_left ..)
theorem loads : Outer (fun i : (Case k b d B) => i.payload) := Poly.of_le outer_two (fun i => by unfold outer; omega)
theorem world : Long (fun i : (Case k b d B) => i.p.w) :=
  Poly.of_le long_two (fun i => by unfold long; have := Nat.zero_le (i.p.w ^ i.p.power); omega)
theorem power : Long (fun i : (Case k b d B) => i.p.w ^ i.p.power) := Poly.of_le long_two (fun i => by unfold long; omega)
theorem hosts : Long (fun i : (Case k b d B) => i.m) := world.mono fun i => (Nat.le_mul_of_pos_left _ (by decide)).trans i.h.upper
theorem groups : Base (fun i : (Case k b d B) => i.a) := levels.mono fun _ => Nat.sub_le ..
theorem tiles : Base (fun i : (Case k b d B) => 2 ^ i.n) := by simpa only [n_eq] using (blocks : Base (fun i : (Case k b d B) => _))
theorem slots : Base (fun i : (Case k b d B) => 2 ^ i.T.scheme.d) :=
  (base_const (2 ^ d)).mono fun i => Nat.pow_le_pow_right (by decide) i.h.degree

end Case
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
variable {κ : Type} [Field κ] {b d B : ℕ}

def Mixed (j f : (Case κ b d B) → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ 2 ^ (j i) * i.long ^ k + 2 ^ (j i + i.height) * i.block ^ k

abbrev Cost (f : (Case κ b d B) → ℕ) := Mixed m f
abbrev Row (f : (Case κ b d B) → ℕ) := Mixed (fun _ => 0) f

variable {j f g n : Case κ b d B → ℕ}

namespace Mixed

theorem mono (h : Mixed j f) (hg : ∀ i, g i ≤ f i) : Mixed j g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem add (h : Mixed j f) (h' : Mixed j g) : Mixed j (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  rw [add_add_add_comm, ← mul_add, ← mul_add]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (Poly.pow_sum i.long_two ..))
    (Nat.mul_le_mul_left _ (Poly.pow_sum i.block_two ..))

theorem mul (h : Mixed j f) (h' : Block g) : Mixed j (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  simp only [add_mul, mul_assoc, pow_add]
  gcongr
  exact i.block_long

theorem left (h : Mixed j f) (h' : Block g) : Mixed j (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem scale (h : Mixed j f) (k : ℕ) : Mixed j (fun i => k * f i) := h.left (block_const k)

theorem long (j : (Case κ b d B) → ℕ) (h : Long f) : Mixed j (fun i => 2 ^ (j i) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_right ..)⟩

theorem short (j : (Case κ b d B) → ℕ) (h : Block f) : Mixed j (fun i => 2 ^ (j i + i.height) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩

end Mixed

theorem Long.row (h : Long f) : Row f := by
  simpa only [pow_zero, one_mul] using Mixed.long (fun _ => 0) h

theorem Block.blocks (h : Block f) : Row (fun i => 2 ^ i.height * f i) := by
  simpa only [zero_add] using Mixed.short (fun _ => 0) h

theorem Block.groups (h : Block f) : Row (fun i => 2 ^ i.a * f i) :=
  h.blocks.mono (fun i => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le ..)))

theorem Row.hosts (h : Row f) : Cost (fun i => 2 ^ i.m * f i) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun i => ?_⟩
  simpa only [pow_zero, one_mul, zero_add, mul_add, ← mul_assoc, ← pow_add] using Nat.mul_le_mul_left (2 ^ i.m) (hk i)

theorem Row.expand (h : Row f) (h' : Block (fun i => 2 ^ n i)) :
    Cost (fun i => 2 ^ (i.m + n i) * f i) := by
  simpa only [pow_add, mul_assoc] using Row.hosts (h.left h')

theorem Row.cost (h : Row f) : Cost f :=
  h.hosts.mono fun _ => Nat.le_mul_of_pos_left _ (by positivity)

def Total (f : (Case κ b d B) → ℕ) : Prop :=
  ∃ k : ℕ, ∀ i, f i ≤ size (x := i.x) (y := i.y) i.A i.p i.r i.z i.payload k

theorem Cost.total (h : Cost f) : Total f :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hk i).trans (Nat.le_add_right ..)⟩

theorem Outer.total (h : Outer f) : Total (fun i => (wd i.x + wd i.y) * f i) :=
  let ⟨k, hk⟩ := h.bound
  ⟨k, fun i => (Nat.mul_le_mul_left _ (hk i)).trans (Nat.le_add_left ..)⟩

theorem Total.mono (h : Total f) (hg : ∀ i, g i ≤ f i) : Total g :=
  let ⟨k, hk⟩ := h
  ⟨k, fun i => (hg i).trans (hk i)⟩

theorem Total.add (h : Total f) (h' : Total g) : Total (fun i => f i + g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'
  refine ⟨max l k + 1, fun i => (Nat.add_le_add (hl i) (hk i)).trans ?_⟩
  have aux (s a : ℕ) (hs : 2 ≤ s) := Nat.mul_le_mul_left a (Poly.pow_sum hs l k)
  have h₁ := aux _ (2 ^ i.m) i.long_two
  have h₂ := aux _ (2 ^ (i.m + i.height)) i.block_two
  have h₃ := aux _ (wd i.x + wd i.y) i.outer_two
  simp only [mul_add] at h₁ h₂ h₃
  change (2 ^ i.m * i.long ^ l + 2 ^ (i.m + i.height) * i.block ^ l + (wd i.x + wd i.y) * i.outer ^ l) +
    (2 ^ i.m * i.long ^ k + 2 ^ (i.m + i.height) * i.block ^ k + (wd i.x + wd i.y) * i.outer ^ k) ≤
    2 ^ i.m * i.long ^ _ + 2 ^ (i.m + i.height) * i.block ^ _ + (wd i.x + wd i.y) * i.outer ^ _
  omega

theorem Total.mul (h : Total f) (h' : Outer g) : Total (fun i => f i * g i) := by
  obtain ⟨l, hl⟩ := h
  obtain ⟨k, hk⟩ := h'.bound
  refine ⟨l + k, fun i => (Nat.mul_le_mul (hl i) (hk i)).trans ?_⟩
  change (2 ^ i.m * i.long ^ l + 2 ^ (i.m + i.height) * i.block ^ l + (wd i.x + wd i.y) * i.outer ^ l) * i.outer ^ k ≤
    2 ^ i.m * i.long ^ (l + k) + 2 ^ (i.m + i.height) * i.block ^ (l + k) + (wd i.x + wd i.y) * i.outer ^ (l + k)
  rw [add_mul, add_mul]
  simp only [pow_add, mul_assoc]
  gcongr
  · exact i.outer_block.trans i.block_long
  · exact i.outer_block

theorem Total.left (h : Total f) (h' : Outer g) : Total (fun i => g i * f i) :=
  (h.mul h').mono fun _ => le_of_eq (mul_comm ..)

theorem Total.scale (h : Total f) (k : ℕ) : Total (fun i => k * f i) := h.left (outer_const k)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
open Assembly Coloring
variable {κ : Type} [Field κ] {b d B : ℕ}

structure Child (N : (i : (Case κ b d B)) → Template i.F) (δ : (Case κ b d B) → ℕ) : Prop where
  extent : ∀ i, (N i).scheme.h ≤ i.height
  allocation : ∀ i, (N i).scheme.m ≤ i.m + δ i
  growth : Short (fun i : (Case κ b d B) => 2 ^ δ i)
  single : ∀ i, (N i).scheme.k = 0
  spans : Short (fun i : (Case κ b d B) => 2 ^ (N i).scheme.e)
  neighbors : Short (fun i : (Case κ b d B) => 2 ^ (N i).scheme.d)
  bits : Short (fun i : (Case κ b d B) => (N i).scheme.ℓ)
  count : Short (fun i : (Case κ b d B) => (N i).count)

namespace Child

theorem parent : Child (fun i : (Case κ b d B) => i.T) (fun _ => 0) :=
  ⟨fun _ => le_rfl, fun _ => le_rfl, short_const 1, fun i : (Case κ b d B) => i.h.single,
    Case.spans.short, Case.slots.short, Case.bits, counters⟩

variable {N : (i : Case κ b d B) → Template i.F} {δ f : Case κ b d B → ℕ} (H : Child N δ)
include H

theorem layer (h : Block f) : Row (fun i : (Case κ b d B) => 2 ^ (N i).scheme.h * f i) :=
  h.blocks.mono (fun i : (Case κ b d B) => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.extent i)))

theorem cost (h : Row f) : Cost (fun i : (Case κ b d B) => 2 ^ (N i).scheme.m * f i) :=
  (h.expand H.growth.block).mono
    (fun i : (Case κ b d B) => Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (H.allocation i)))

theorem address : Long (fun i : (Case κ b d B) => (N i).scheme.m) :=
  (hosts.add H.growth.long.of_exp).mono H.allocation

theorem format : Cost (fun i : (Case κ b d B) => (N i).format.width) := by
  have top := Long.row (((H.neighbors.long.mul (H.address.add (long_const 2))).add (long_const 2)))
  have body := H.layer (H.bits.block.add H.count.block)
  refine (H.cost (top.add body)).mono fun i : (Case κ b d B) => ?_
  rw [Template.width]

theorem scheme : Cost (fun i : (Case κ b d B) => (N i).scheme.format.width) := by
  refine H.format.mono fun i : (Case κ b d B) => ?_
  rw [Format.width_pair]
  exact Nat.le_add_right ..

variable {j v : Case κ b d B → ℕ} (hj : Short (fun i => 2 ^ j i)) (hv : Row v)

include hj hv

theorem expand : Cost (fun i : (Case κ b d B) => 2 ^ ((N i).scheme.m + j i) * v i) := by
  simpa only [pow_add, mul_assoc] using H.cost (hv.left hj.block)

theorem access : Cost (fun i : (Case κ b d B) => i.p.fee ((N i).scheme.m + j i) (v i)) := by
  have p : Block (fun i : (Case κ b d B) => 1000 * (1 + i.p.W)) := (block_const 1000).mul ((block_const 1).add price.block)
  have w : Row (fun i : (Case κ b d B) => v i + 1 + i.p.w ^ i.p.power) := (hv.add (long_const 1).row).add Case.power.row
  refine ((H.expand hj w).left p).mono fun i => ?_
  rw [Prices.fee, mul_assoc]

theorem gather : Cost (fun i : (Case κ b d B) =>
    gatherCost ((N i).scheme.m) (j i) (v i) (i.p.fee ((N i).scheme.m + j i) (v i))) := by
  have m := H.address
  have q := m.add hj.long.of_exp
  have hi := ((long_const 100).add ((q.add ((long_const 3).mul m)).add (long_const 1))).pow 200
  have w := ((Long.row q).add hv).add (long_const 1).row
  refine ((((H.access hj hv).scale 4).add ((H.expand hj (Long.row hi)).scale 4)).add
    ((H.expand hj w).scale 1100)).mono fun i => ?_
  rw [gatherCost, mul_assoc 1100]

theorem read : Cost (fun i : (Case κ b d B) =>
    Window.readCost ((N i).scheme.m) (j i) (v i) (i.p.fee ((N i).scheme.m + j i) (v i))) :=
  (H.gather hj hv).add ((H.cost (((H.address.row.add hv).left hj.block).add hv)).scale 1000)

end Child
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
open Coloring Assembly

variable {κ : Type} [Field κ] {b d B : ℕ}

namespace Width
variable {A E : Case κ b d B → Format} {t f g : Case κ b d B → ℕ}

theorem expMax (h : Poly t (fun i => 2 ^ f i)) (k : Poly t (fun i => 2 ^ g i)) :
    Poly t (fun i => 2 ^ max (f i) (g i)) := by
  refine (h.add k).mono fun i => ?_
  rcases le_total (f i) (g i) with h|h
  · rw [max_eq_right h]; exact Nat.le_add_left ..
  · rw [max_eq_left h]; exact Nat.le_add_right ..

theorem bit : Short (fun _ : (Case κ b d B) => Format.bit.width) := short_const _
theorem addr (h : Poly t f) : Poly t (fun i => (Format.addr (f i)).width) :=
  h.mono (fun _ => (Format.width_addr _).le)
theorem pair (h : Poly t (fun i => (A i).width)) (k : Poly t (fun i => (E i).width)) :
    Poly t (fun i => ((A i).pair (E i)).width) :=
  (h.add k).mono (fun _ => (Format.width_pair ..).le)
theorem vec (h : Poly t (fun i => 2 ^ f i)) (k : Poly t (fun i => (A i).width)) :
    Poly t (fun i => (Format.vec (f i) (A i)).width) :=
  (h.mul k).mono (fun _ => (Format.width_vec ..).le)
theorem pack {n : (Case κ b d B) → ℕ} (h : Mixed n (fun i => (A i).width)) (k : Mixed n (fun i => (E i).width)) :
    Mixed n (fun i => ((A i).pair (E i)).width) :=
  (h.add k).mono (fun _ => (Format.width_pair ..).le)
theorem many (h : Short (fun i => 2 ^ f i)) (k : Row (fun i => (A i).width)) :
    Row (fun i => (Format.vec (f i) (A i)).width) :=
  (k.left h.block).mono (fun _ => (Format.width_vec ..).le)
end Width

namespace Child
variable {N : (i : Case κ b d B) → Template i.F} {δ : Case κ b d B → ℕ}
  {A : Case κ b d B → Format} (h : Child N δ)
include h

theorem vector (a : Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec (N i).scheme.m (A i)).width) :=
  (h.cost a).mono (fun _ => (Format.width_vec ..).le)

theorem stack (a : Short (fun i => (A i).width)) :
    Row (fun i => (Format.vec (N i).scheme.h (A i)).width) :=
  (h.layer a.block).mono (fun _ => (Format.width_vec ..).le)

theorem bank (a : Row (fun i => (A i).width)) :
    Cost (fun i => (Fmt.bank (N i).scheme.m (N i).scheme.d (A i)).width) :=
  h.vector (Width.pack (Long.row (Width.vec h.neighbors.long (Width.addr h.address))) a)

theorem attached {Z : (i : (Case κ b d B)) → Attachment (N i)} (a : Short (fun i => (Z i).ℓ)) :
    Cost (fun i => (Z i).format.width) :=
  Width.pack h.format (h.vector (h.stack (Width.addr a)))

end Child
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Case
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Filter

variable {F : Type} [Field F]

def extend (p : Prices F) (K : Type) [Field K] [Algebra F K] : Prices K where
  w := p.w
  power := p.power
  W := p.W
  tag j v hj hw hv := by
    obtain ⟨m, hm, ht⟩ := p.tag j v hj hw hv
    exact ⟨m, hm, Assembly.tag_map ht⟩

private theorem pad (h A : ℕ) (hh : 16 ≤ h) :
    16 * h + (16 * h) ^ A ≤ h ^ (2 * (A + 1) + 1) := by
  have ha : 16 * h ≤ h ^ 2 := by rw [pow_two]; gcongr
  have hb : h ^ 2 ≤ h ^ (2 * (A + 1)) := Nat.pow_le_pow_right (by omega) (by omega)
  have hc : (16 * h) ^ A ≤ h ^ (2 * (A + 1)) := calc
    _ ≤ (h ^ 2) ^ A := Nat.pow_le_pow_left ha _
    _ ≤ _ := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  calc
    _ ≤ h ^ (2 * (A + 1)) + h ^ (2 * (A + 1)) := Nat.add_le_add (ha.trans hb) hc
    _ ≤ _ := by rw [pow_succ, ← mul_two]; gcongr; omega

theorem eventual (wide : Radix.WideTag F) {τ : ℝ} (hτ : 0 < τ) :
    ∃ R : ℕ, ∀ᶠ n : ℕ in atTop,
      let h := Nat.clog 2 n
      ∀ (K : Type) [Field K] [Algebra F K], ∃ p : Prices K,
        p.w = 16 * h ∧ p.w + p.w ^ p.power ≤ h ^ R ∧ (p.W : ℝ) ≤ (h : ℝ) ^ τ := by
  obtain ⟨A, C, hC, h⟩ := Assembly.wide_cost wide (half_pos hτ)
  refine ⟨2 * (A + 1) + 1, ?_⟩
  have grows := (tendsto_rpow_atTop (half_pos hτ)).comp Shaving.tendsto_height
  filter_upwards [Shaving.tendsto_height.eventually_ge_atTop 16,
    grows.eventually_ge_atTop (C * (16 : ℝ) ^ (τ / 2) + 1)] with n hn hg
  intro t K _ _
  let p : Prices F := ⟨16 * t, A, ⌈C * ((16 * t : ℕ) : ℝ) ^ (τ / 2)⌉₊, h (16 * t)⟩
  have ht : 16 ≤ t := by exact_mod_cast hn
  refine ⟨p.extend K, rfl, pad t A ht, ?_⟩
  have hn' : 1 ≤ (t : ℝ) := by exact_mod_cast (show 1 ≤ t by omega)
  calc
    _ ≤ C * ((16 * t : ℕ) : ℝ) ^ (τ / 2) + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ (C * (16 : ℝ) ^ (τ / 2) + 1) * (t : ℝ) ^ (τ / 2) := by
      rw [Nat.cast_mul, Nat.cast_ofNat, Real.mul_rpow (by norm_num) (by positivity), add_mul, one_mul, mul_assoc]
      exact add_le_add_right (Real.one_le_rpow hn' (half_pos hτ).le) _
    _ ≤ (t : ℝ) ^ (τ / 2) * (t : ℝ) ^ (τ / 2) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = _ := by rw [← Real.rpow_add (by positivity), add_halves]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing

def SubroundRule (k : Type) [Field k] : Prop :=
  ∀ (P : Gadget k) Δ, 3 ≤ Δ → ∃ K, 0 < K ∧ Phase k Δ (Δ ^ degreePower) P.b degreePower K P.ratio 1

def ResetRule (k : Type) [Field k] : Prop :=
  ∀ (y w Δ : ℕ) (R : Rotor k (2 ^ y) w) (c : ℝ), 0 < w → 3 ≤ Δ → 4 * coreBins Δ ≤ 2 ^ y →
    1 ≤ c → (Fintype.card R.E : ℝ) ≤ c * (2 : ℝ) ^ y * w →
    ∃ K, 0 < K ∧ Phase k Δ 3 1 (900 + 2 ^ y + 1) K (2 * resetWidth c w) (2 * resetWidth c w)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction

open Assembly
variable {F : Type} [Field F] {x y : Wire} {T Y : Template F}

structure Growth (A : Attachment T) (A' : Attachment Y) (r z payload n K H : ℕ) : Prop where
  height : Y.scheme.h + n * r = T.scheme.h
  lower : T.scheme.m ≤ Y.scheme.m
  upper : Y.scheme.m ≤ T.scheme.m + n * r + K
  degree : Y.scheme.d ≤ H
  full : Y.full = true
  single : Y.scheme.k = 0
  spans : 2 ^ Y.scheme.e ≤ H
  stations : A'.k ≤ A.k + n * r + K
  outer : 2 ^ A'.e ≤ 2 ^ A.e + H
  counters : Y.count ≤ (base A r z payload) ^ H
  labels : Y.scheme.ℓ + A'.ℓ ≤ H * (T.scheme.ℓ + A.ℓ) + (base A r z payload) ^ H

variable (A : Attachment T) (L : BorderLimit F x y)

def limit (P : Bound) (K : ℕ) (ρ c σ : ℝ) : Bound :=
  {after L P K ρ c σ with mass := P.mass + 2 * K * (P.width + (L.total + σ))}

structure Start (P : Bound) (p : Prices F) (r b u v z payload d B n K H : ℕ) (σ : ℝ) : Prop
    extends Input A L P p r b u v z payload d B K H σ where
  nonneg : 0 ≤ σ
  height : n * r ≤ T.scheme.h
  space : 2 * (T.scheme.m + n * r + K) ≤ p.w
  reserve : P.mass + 2 * K * (P.width + (L.total + σ)) ≤ L.cap

structure Stop (P : Bound) (p : Prices F) (r u v z payload Δ Δ' C C' n K H : ℕ)
    (ρ c σ : ℝ) where
  next : Template F
  pack : Attachment next
  growth : Growth A pack r z payload n K H
  keys : Finset (Table F)
  few : keys.card ≤ (short A r z payload) ^ H
  transfer : Transforms F ((short A r z payload) ^ H) keys
    (frame A L u z payload Δ C P) (frame pack L v z payload Δ' C' (limit L P K ρ c σ))
    (size (x := x) (y := y) A p r z payload H)

structure Block (k : Type) [Field k] (Δ Δ' b n e K : ℕ) (ρ c : ℝ) : Prop where
  unit : 0 < b
  steps : 0 < n
  overhead : 0 < K
  degree : ∀ C, Δ ≤ C → Δ' ≤ C ^ e
  factor : 0 ≤ ρ
  loss : 0 ≤ c
  run : ∀ C d B, Δ ≤ C → ∃ H, 0 < H ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra k F]
    {x y : Wire} {T : Template F} (A : Attachment T) (L : BorderLimit F x y)
    (P : Bound) (p : Prices F) (r u v z payload : ℕ) (σ : ℝ),
    Start A L P p r b u v z payload d B n K H σ →
    Nonempty (Stop A L P p r u v z payload Δ Δ' C (C ^ e) n K H ρ c σ)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
open Assembly

def rate (n K H : ℕ) := n + K + 2 * H + 100

variable {F : Type} {T Y : Template F} {A : Attachment T} {A' : Attachment Y}
  {r z payload n K H : ℕ} (g : Growth A A' r z payload n K H)

private theorem height_le_pow {X : ℕ} (h : 2 ≤ X) (k : ℕ) : k ≤ X ^ k :=
  (Nat.lt_two_pow_self (n := k)).le.trans (Nat.pow_le_pow_left h _)

include g in
private theorem base_bound :
    base A' r z payload ≤ 8 * (base A r z payload) ^ (n + K + H + 1) := by
  let X := base A r z payload
  let C := X ^ (n + K + H + 1)
  have hx : X = 100 + 2 ^ r + T.scheme.h + Nat.clog 2 (1 + z) + 2 ^ A.k + 2 ^ A.e +
      2 ^ T.scheme.e + payload + Nat.clog 2 (1 + T.scheme.ℓ + A.ℓ) := rfl
  have := Nat.two_pow_pos r
  have := Nat.two_pow_pos A.k
  have := Nat.two_pow_pos A.e
  have := Nat.two_pow_pos T.scheme.e
  have h2 : 2 ≤ X := by omega
  have hX : X ≤ C := Nat.le_pow (by omega)
  have hc : X ^ H ≤ C := Nat.pow_le_pow_right (by omega) (by omega)
  have hH := (height_le_pow h2 H).trans hc
  have hl : 1 + Y.scheme.ℓ + A'.ℓ ≤ (1 + T.scheme.ℓ + A.ℓ) * (C + 1) := by
    have h := g.labels
    change _ ≤ _ + X ^ H at h
    have ht := Nat.mul_le_mul_right (T.scheme.ℓ + A.ℓ) hH
    nlinarith only [h, ht, hc]
  have hlog : Nat.clog 2 (1 + Y.scheme.ℓ + A'.ℓ) ≤ X + C := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    apply hl.trans
    apply Nat.mul_le_mul
    · exact (Nat.le_pow_clog (by decide : 1 < 2) _).trans (Nat.pow_le_pow_right (by decide) (by omega))
    · exact Nat.lt_two_pow_self
  have hs : 2 ^ A'.k ≤ C := calc
    _ ≤ 2 ^ (A.k + n * r + K) := Nat.pow_le_pow_right (by decide) g.stations
    _ = 2 ^ A.k * (2 ^ r) ^ n * 2 ^ K := by rw [pow_add, pow_add, mul_comm n, pow_mul]
    _ ≤ X * X ^ n * X ^ K := by gcongr <;> omega
    _ ≤ _ := by rw [← pow_succ', ← pow_add]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have := g.height
  have := g.outer
  have := g.spans
  change base A' r z payload ≤ 8 * C
  unfold base
  omega

include g in
theorem base_le : base A' r z payload ≤ (base A r z payload) ^ (rate n K H) := by
  let X := base A r z payload
  have hx : 100 ≤ X := by unfold X base; grind
  apply g.base_bound.trans
  calc
    _ ≤ X * X ^ (n + K + H + 1) := Nat.mul_le_mul_right _ (by omega)
    _ ≤ _ := by rw [← pow_succ']; exact Nat.pow_le_pow_right (by omega) (by unfold rate; omega)

include g in
theorem short_le : short A' r z payload ≤ (short A r z payload) ^ (rate n K H) := by
  let X := short A r z payload
  let C := X ^ (n + K + H + 1)
  have hx : 100 ≤ X := by unfold X short base; grind
  have hB : base A r z payload ≤ X := by unfold X short; omega
  have hL : T.scheme.ℓ + A.ℓ ≤ X := by unfold X short; omega
  have hc : X ^ H ≤ C := Nat.pow_le_pow_right (by omega) (by omega)
  have hp := (Nat.pow_le_pow_left hB H).trans hc
  have hH := (height_le_pow (by omega : 2 ≤ X) H).trans hc
  have ht : base A' r z payload ≤ 8 * C :=
    g.base_bound.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hB _))
  have hl := g.labels.trans (Nat.add_le_add (Nat.mul_le_mul hH hL) hp)
  have hcnt := g.counters.trans hp
  calc
    _ ≤ 10 * C + C * X := by unfold short; omega
    _ ≤ C * X ^ 2 := by
      rw [mul_comm 10, ← mul_add]
      exact Nat.mul_le_mul_left _ (by nlinarith only [hx])
    _ ≤ _ := by unfold C; rw [← pow_add]; exact Nat.pow_le_pow_right (by omega) (by unfold rate; omega)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
open Assembly

variable {F : Type} {x y : Wire} {T Y Z : Template F}
  {A : Attachment T} {A' : Attachment Y} {A'' : Attachment Z}
  {r z payload n K H n' K' H' : ℕ}

def join (n K H J : ℕ) := rate n K H * (J + 1) + J + H + 2

theorem add_le (n K H J : ℕ) : H + J ≤ join n K H J := by unfold join; omega

private theorem absorb {X u v k : ℕ} (h : 2 ≤ X) (hu : u < k) (hv : v < k) :
    X ^ u + X ^ v ≤ X ^ k := by
  have hp : 0 < X := by omega
  calc
    _ ≤ X ^ (k - 1) + X ^ (k - 1) := Nat.add_le_add
      (Nat.pow_le_pow_right hp (by omega)) (Nat.pow_le_pow_right hp (by omega))
    _ = X ^ (k - 1) * 2 := by omega
    _ ≤ X ^ (k - 1) * X := Nat.mul_le_mul_left _ h
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]

private theorem first (n K H J : ℕ) : H < join n K H J := by unfold join; omega

private theorem second (n K H J : ℕ) :
    rate n K H + (rate n K H + 1) * J < join n K H J := by
  simp only [join, add_mul, mul_add, mul_one, one_mul]
  omega

private theorem raised {X k : ℕ} (h : 2 ≤ X) : k ≤ X ^ k :=
  Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h k)

private theorem base_room (A : Attachment T) (r z payload : ℕ) :
    2 ≤ base A r z payload ∧ 2 ^ r ≤ base A r z payload := by
  unfold base
  have hk := Nat.two_pow_pos A.k
  have hr := Nat.two_pow_pos r
  have he := Nat.two_pow_pos A.e
  have hd := Nat.two_pow_pos T.scheme.e
  omega

private theorem short_room (A : Attachment T) (r z payload : ℕ) :
    2 ≤ short A r z payload ∧ 2 ^ r ≤ short A r z payload := by
  have := base_room A r z payload
  unfold short
  omega

theorem keys (g : Growth A A' r z payload n K H) (J : ℕ) :
    (short A r z payload) ^ H + (short A' r z payload) ^ J ≤ (short A r z payload) ^ (join n K H J) := by
  refine (Nat.add_le_add_left (Nat.pow_le_pow_left g.short_le J) _).trans ?_
  rw [← pow_mul]
  apply absorb (short_room A r z payload).1 (first ..)
  unfold join
  rw [mul_add]
  omega

theorem comp (g : Growth A A' r z payload n K H) (g' : Growth A' A'' r z payload n' K' H') :
    Growth A A'' r z payload (n + n') (K + K') (join n K H H') := by
  let X := base A r z payload
  let j := join n K H H'
  let p := rate n K H
  have hp : 2 ≤ X := (base_room A r z payload).1
  have ht : H + H' < j := by unfold j join; omega
  have hu : p * H' < j := by unfold j join p; rw [mul_add]; omega
  have hv : H' * H ≤ j := by
    have : H ≤ p := by unfold p rate; omega
    exact (Nat.mul_le_mul_left H' this).trans ((mul_comm H' p).trans_le hu.le)
  have hm : (base A' r z payload) ^ H' ≤ X ^ (p * H') := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left g.base_le H'
  refine ⟨?_, g.lower.trans g'.lower, ?_, g'.degree.trans (by omega), g'.full, g'.single,
    g'.spans.trans (by omega), ?_, ?_, g'.counters.trans
      (hm.trans (Nat.pow_le_pow_right (by omega) hu.le)), ?_⟩
  · have := g.height; have := g'.height; rw [add_mul]; omega
  · have := g.upper; have := g'.upper; rw [add_mul]; omega
  · have := g.stations; have := g'.stations; rw [add_mul]; omega
  · have := g.outer; have := g'.outer; omega
  · calc
      _ ≤ H' * (H * (T.scheme.ℓ + A.ℓ) + X ^ H) + X ^ (p * H') :=
        g'.labels.trans (Nat.add_le_add (Nat.mul_le_mul_left _ g.labels) hm)
      _ = (H' * H) * (T.scheme.ℓ + A.ℓ) + (H' * X ^ H + X ^ (p * H')) := by ring
      _ ≤ j * (T.scheme.ℓ + A.ℓ) + (X ^ (H + H') + X ^ (p * H')) := by
        rw [pow_add, mul_comm (X ^ H)]
        exact Nat.add_le_add (Nat.mul_le_mul_right _ hv)
          (Nat.add_le_add_right (Nat.mul_le_mul_right _ (raised hp)) _)
      _ ≤ _ := Nat.add_le_add_left (absorb hp ht hu) _

private theorem sum_pow {X C j : ℕ} (hX : 2 ≤ X) (hj : 0 < j) :
    X ^ j + C ≤ (X + C) ^ (j + 1) :=
  (Nat.add_le_add (Nat.pow_le_pow_left (by omega) _) (show C ≤ (X + C) ^ 1 by simp)).trans
    (absorb (by omega) (by omega) (by omega))

private theorem site_count {a b X : ℕ} (h : b ≤ a + n * r + K) (hX : 2 ≤ X) (hr : 2 ^ r ≤ X) :
    2 ^ b ≤ 2 ^ a * X ^ (rate n K H) := by
  calc
    _ ≤ 2 ^ (a + n * r + K) := Nat.pow_le_pow_right (by decide) h
    _ = 2 ^ a * ((2 ^ r) ^ n * 2 ^ K) := by rw [pow_add, pow_add, mul_comm n, pow_mul, mul_assoc]
    _ ≤ 2 ^ a * (X ^ n * X ^ K) := by gcongr
    _ ≤ _ := by rw [← pow_add]; exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by unfold rate; omega))

private theorem pair_cost (g : Growth A A' r z payload n K H) (C J : ℕ) {a b : ℕ}
    (hab : b ≤ a + n * r + K) :
    2 ^ a * (short A r z payload + C) ^ H + 2 ^ b * (short A' r z payload + C) ^ J ≤
      2 ^ a * (short A r z payload + C) ^ (join n K H J) := by
  let X := short A r z payload + C
  let p := rate n K H
  obtain ⟨hh, ht⟩ := short_room A r z payload
  have hu : 2 ≤ X := by omega
  have hb : 2 ^ b ≤ 2 ^ a * X ^ p := site_count hab hu (by omega)
  have hs : short A' r z payload + C ≤ X ^ (p + 1) :=
    (Nat.add_le_add_right g.short_le _).trans (sum_pow hh (by unfold rate; omega))
  calc
    _ ≤ 2 ^ a * X ^ H + (2 ^ a * X ^ p) * (X ^ (p + 1)) ^ J :=
      Nat.add_le_add_left (Nat.mul_le_mul hb (Nat.pow_le_pow_left hs J)) _
    _ = 2 ^ a * (X ^ H + X ^ (p + (p + 1) * J)) := by rw [mul_add, pow_add X p ((p + 1) * J), pow_mul, mul_assoc]
    _ ≤ _ := Nat.mul_le_mul_left _ (absorb hu (first ..) (second ..))

theorem cost [Field F] (g : Growth A A' r z payload n K H) (J : ℕ) (p : Prices F) :
    size (x := x) (y := y) A p r z payload H + size (x := x) (y := y) A' p r z payload J ≤
      size (x := x) (y := y) A p r z payload (join n K H J) := by
  let C := 100 + p.w + p.w ^ p.power + p.W
  let X := 100 + payload + p.W
  have ha := pair_cost g C J g.upper
  have hb := pair_cost g p.W J (a := T.scheme.m + T.scheme.h) (b := Y.scheme.m + Y.scheme.h)
    (by have := g.height; have := g.upper; omega)
  have ht := absorb (show 2 ≤ X by omega) (first n K H J) (show J < join n K H J by unfold join; omega)
  have hc := Nat.mul_le_mul_left (wd x + wd y) ht
  rw [mul_add] at hc
  rw [add_comm (short A r z payload) C, add_comm (short A' r z payload) C] at ha
  dsimp only [X, C] at hc ha
  dsimp only [size]
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Growth
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction

open Assembly
variable {F k : Type} [Field F] [Field k] {x y : Wire} {T Y : Template F}
  {A : Attachment T} {A' : Attachment Y} {L : BorderLimit F x y}
  {r b u v z payload d B n e K K' H H' Δ Δ' Δ'' C C' : ℕ}
  {ρ c ρ' c' σ : ℝ} {P P' : Bound} {p : Prices F}

theorem relax_frame {X : Snapshot.{1} F x y} {G : Set (Table F)}
    (f : Transforms F H G X (frame A L u z payload Δ C P) n)
    (hd : Δ ≤ Δ') (hc : C ≤ C') (hb : P.load ≤ P'.load)
    (hw : P.width ≤ P'.width) (hm : P.mass ≤ P'.mass) :
    Transforms F H G X (frame A L u z payload Δ' C' P') n := by
  obtain ⟨q, hq, he⟩ := f
  refine ⟨q, hq, fun s => ?_⟩
  obtain ⟨I, _, a, l, ha, hl⟩ := he s
  have h (i : I) : Ready A L z Δ' C' P' (a i).val :=
    { (a i).property.1 with
      simple := fun h => (a i).property.1.simple (hd.trans h)
      bounded := (a i).property.1.bounded.mono hd hc hb
      width := (a i).property.1.width.trans hw
      mass := (a i).property.1.mass.trans hm }
  exact ⟨I, inferInstance, fun i => ⟨(a i).val, h i, (a i).property.2⟩, l, ha, hl⟩

omit [Field F] in
theorem Growth.overhead (g : Growth A A' r z payload n K H) (hk : K ≤ K') :
    Growth A A' r z payload n K' H :=
  { g with upper := g.upper.trans (Nat.add_le_add_left hk _)
           stations := g.stations.trans (Nat.add_le_add_left hk _) }

theorem Phase.block (q : Phase k Δ Δ' b e K ρ c) (hu : 0 < b) (hk : 0 < K)
    (hd : ∀ C, Δ ≤ C → Δ' ≤ C ^ e) (hf : 0 ≤ ρ) (hl : 0 ≤ c) :
    Block k Δ Δ' b 1 e K ρ c := by
  refine ⟨hu, by decide, hk, hd, hf, hl, fun C d B hC => ?_⟩
  obtain ⟨H, hH, run⟩ := q C d B hC
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨s⟩ := run F A L P p r u v z payload σ h.toInput
  have g : Growth A s.pack r z payload 1 K H :=
    ⟨by simpa only [one_mul] using s.height, s.lower, by simpa only [one_mul] using s.upper,
      s.degree, s.full, s.single, s.spans, by simpa only [one_mul] using s.stations, s.outer, s.counters, s.labels⟩
  refine ⟨⟨s.next, s.pack, g, s.keys, s.few, relax_frame s.transfer le_rfl le_rfl le_rfl le_rfl ?_⟩⟩
  have hx := h.width
  have hs := add_nonneg h.total h.nonneg
  change P.mass + 2 * P.width ≤ P.mass + 2 * K * (P.width + (L.total + σ))
  have hK : (1 : ℝ) ≤ K := by exact_mod_cast hk
  nlinarith only [mul_nonneg (sub_nonneg.mpr hK) hx, mul_nonneg (Nat.cast_nonneg (α := ℝ) K) hs]

theorem Start.shrink (h : Start A L P p r b u v z payload d B n K H σ) (hk : K' ≤ K)
    (hh : 0 < H') (hH : H' ≤ H) : Start A L P p r b u v z payload d B n K' H' σ := by
  have hw := h.width
  have hZ := add_nonneg h.total h.nonneg
  have hB := (Nat.cast_nonneg u).trans h.load
  have hs : 0 < short A r z payload := by unfold short base; positivity
  refine { h with
    room := hk.trans h.room
    positive := hh
    small := (Nat.pow_le_pow_right hs hH).trans h.small
    space := (by have := h.space; omega)
    slack := le_trans ?_ h.slack
    reserve := le_trans ?_ h.reserve } <;> gcongr

theorem Block.relax (q : Block k Δ Δ' b n e K ρ c) (hk : K ≤ K') (hρ : ρ ≤ ρ') (hc : c ≤ c') :
    Block k Δ Δ' b n e K' ρ' c' := by
  refine ⟨q.unit, q.steps, q.overhead.trans_le hk, q.degree, q.factor.trans hρ, q.loss.trans hc, fun C d B hC => ?_⟩
  obtain ⟨H, hH, run⟩ := q.run C d B hC
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨s⟩ := run F A L P p r u v z payload σ (h.shrink hk hH le_rfl)
  have hw := h.width
  have hZ := add_nonneg h.total h.nonneg
  have hb := (Nat.cast_nonneg u).trans h.load
  refine ⟨⟨s.next, s.pack, s.growth.overhead hk, s.keys, s.few,
    relax_frame s.transfer le_rfl le_rfl ?_ ?_ ?_⟩⟩ <;> dsimp only [limit, after] <;> gcongr

theorem Block.degree_mono (q : Block k Δ Δ' b n e K ρ c) (hd : Δ' ≤ Δ'')
    (hf : ∀ C, Δ ≤ C → Δ'' ≤ C ^ e) : Block k Δ Δ'' b n e K ρ c := by
  refine ⟨q.unit, q.steps, q.overhead, hf, q.factor, q.loss, fun C d B hC => ?_⟩
  obtain ⟨H, hH, run⟩ := q.run C d B hC
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨s⟩ := run F A L P p r u v z payload σ h
  exact ⟨⟨s.next, s.pack, s.growth, s.keys, s.few, relax_frame s.transfer hd le_rfl le_rfl le_rfl le_rfl⟩⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Block

open Assembly
variable {F : Type} {x y : Wire} {T Y : Template F}
  {A : Attachment T} {A' : Attachment Y} {L : BorderLimit F x y}
  {r z payload n K J H : ℕ} {ρ c τ b σ : ℝ} {P : Bound}

def fee (K : ℕ) (ρ c : ℝ) := K + K * 2 ^ K + ⌈ρ + c + 1⌉₊ + 1

theorem add_fee (hj : 0 < J) : K + J ≤ fee K ρ c * J := calc
  _ ≤ K * J + J := Nat.add_le_add_right (Nat.le_mul_of_pos_right K hj) J
  _ = (K + 1) * J := by ring
  _ ≤ _ := Nat.mul_le_mul_right _ (by unfold fee; omega)

private theorem load_fee : J * K ≤ fee K ρ c * J := by
  rw [mul_comm J]
  exact Nat.mul_le_mul_right _ (by unfold fee; omega)

theorem chain_load (hl : 0 ≤ P.load) :
    (limit L (limit L P K ρ c σ) J τ b σ).load ≤
      (limit L P (fee K ρ c * J) (τ * ρ) (τ * c + b) σ).load := by
  dsimp only [limit, after]
  rw [← mul_assoc, ← Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr load_fee) hl

theorem chain_width :
    (limit L (limit L P K ρ c σ) J τ b σ).width =
      (limit L P (fee K ρ c * J) (τ * ρ) (τ * c + b) σ).width := by
  dsimp only [limit, after]
  ring

theorem chain_mass (hj : 0 < J) (hw : 0 ≤ P.width) (ht : 0 ≤ L.total + σ) (hr : 0 ≤ ρ) (hc : 0 ≤ c) :
    (limit L (limit L P K ρ c σ) J τ b σ).mass ≤
      (limit L P (fee K ρ c * J) (τ * ρ) (τ * c + b) σ).mass := by
  let a := ⌈ρ + c + 1⌉₊
  have hs : ρ * P.width + c * (L.total + σ) + (L.total + σ) ≤ a * (P.width + (L.total + σ)) := calc
    _ ≤ (ρ + c + 1) * (P.width + (L.total + σ)) := by nlinarith only [mul_nonneg hr ht, mul_nonneg hc hw, hw]
    _ ≤ _ := mul_le_mul_of_nonneg_right (Nat.le_ceil _) (add_nonneg hw ht)
  have hf : K + J * a ≤ fee K ρ c * J := calc
    _ ≤ K * J + J * a := Nat.add_le_add_right (Nat.le_mul_of_pos_right K hj) _
    _ = (K + a) * J := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ (by unfold fee a; omega)
  dsimp only [limit, after]
  calc
    _ ≤ (P.mass + 2 * K * (P.width + (L.total + σ))) + 2 * J * ((a : ℝ) * (P.width + (L.total + σ))) := by gcongr
    _ = P.mass + 2 * (K + J * a : ℕ) * (P.width + (L.total + σ)) := by push_cast; ring
    _ ≤ _ := by gcongr

theorem chain_seats (g : Growth A A' r z payload n K H) (hl : 0 ≤ P.load) :
    (J : ℝ) * (limit L P K ρ c σ).load * (2 ^ (Y.scheme.m + Y.scheme.h) : ℕ) ≤
      (fee K ρ c * J : ℕ) * P.load * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) := by
  have h : 2 ^ (Y.scheme.m + Y.scheme.h) ≤ (2 ^ K : ℕ) * 2 ^ (T.scheme.m + T.scheme.h) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by have := g.upper; have := g.height; omega)
  have hf : K * 2 ^ K * J ≤ fee K ρ c * J := Nat.mul_le_mul_right _ (by unfold fee; omega)
  change (J : ℝ) * (K * P.load) * _ ≤ _
  calc
    _ ≤ (J : ℝ) * (K * P.load) * (2 ^ K * 2 ^ (T.scheme.m + T.scheme.h) : ℕ) := by gcongr
    _ = (K * 2 ^ K * J : ℕ) * P.load * (2 ^ (T.scheme.m + T.scheme.h) : ℕ) := by push_cast; ring
    _ ≤ _ := by gcongr

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Block
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
open Packing

namespace Contraction

private def allowance (s : Plan) := 2 * s.K * (s.A * (1 + s.d) ^ 2 + s.A + 1)

def reserve (s : Plan) (L : ℝ) : ℕ := ⌈(allowance s : ℝ) * L⌉₊

def discount (s : Plan) := Nat.clog 2 ((allowance s + 1) * s.D)

variable {s : Plan} {L : ℝ}

theorem le_reserve (hs : s.Fits) (hL : 1 ≤ L) :
    2 * s.K * (s.A * (1 + (s.d : ℝ)) ^ 2 * L + (s.A / Real.sqrt s.D * L + L / s.D)) ≤ reserve s L := by
  have hd : (1 : ℝ) ≤ s.D := Nat.one_le_cast.mpr (le_trans (by decide) (s.two hs))
  calc
    _ ≤ 2 * s.K * (s.A * (1 + (s.d : ℝ)) ^ 2 * L + (s.A * L + L)) := by
      gcongr
      · exact div_le_self (Nat.cast_nonneg _) (Real.one_le_sqrt.mpr hd)
      · exact div_le_self (by linarith) hd
    _ = (allowance s : ℝ) * L := by unfold allowance; push_cast; ring
    _ ≤ _ := Nat.le_ceil _

theorem discount_bound (hs : s.Fits) (hL : 1 ≤ L) :
    s.C * (10000 * L) / Real.sqrt s.D + (reserve s L : ℝ) / (2 : ℝ) ^ (discount s) ≤
      s.A / Real.sqrt s.D * L := by
  have hd : (1 : ℝ) ≤ s.D := Nat.one_le_cast.mpr (le_trans (by decide) (s.two hs))
  have hcap : (reserve s L : ℝ) ≤ (allowance s + 1) * L := calc
    _ ≤ (allowance s : ℝ) * L + 1 := (Nat.ceil_lt_add_one (by positivity)).le
    _ ≤ _ := by linarith
  have hsize : ((allowance s : ℝ) + 1) * s.D ≤ (2 : ℝ) ^ (discount s) := by
    exact_mod_cast Nat.le_pow_clog (by decide : 1 < 2) ((allowance s + 1) * s.D)
  have small : (reserve s L : ℝ) / (2 : ℝ) ^ (discount s) ≤ L / Real.sqrt s.D := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    calc
      _ ≤ ((allowance s : ℝ) + 1) * L * s.D :=
        mul_le_mul hcap (Real.sqrt_le_self_iff.mpr (.inr hd)) (by positivity) (by positivity)
      _ = L * (((allowance s : ℝ) + 1) * s.D) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hsize (by positivity)
  calc
    _ ≤ s.C * (10000 * L) / Real.sqrt s.D + L / Real.sqrt s.D := add_le_add_right small _
    _ = ((s.C : ℝ) * 10000 + 1) / Real.sqrt s.D * L := by ring
    _ ≤ _ := by gcongr; simp [Plan.A]; linarith

end Contraction

open scoped Classical

theorem Concentrated.reserve {F : Type} {x y : Wire} {h u : ℕ}
    {Q : LocalTerm F x y h u} {s : Plan} (hs : s.Fits) {L : ℝ} {T R g : ℕ}
    {P : Input F x y h s.D T R g (10000 * L)} (hq : Concentrated P Q s.C s.d 10)
    (hL : 1 ≤ L) (hT : 0 < T) (hu : 0 < u) :
    Fringe.Z { Q.fringe (s.two hs) with
      cap := Contraction.reserve s L, discount := Contraction.discount s } ≤ s.A / Real.sqrt s.D * L ∧
      ((Q.host (s.two hs) hu).X : ℝ) ≤ s.A * (1 + (s.d : ℝ)) ^ 2 * L := by
  refine ⟨?_, (hq.raw hs (by positivity) hT hu).2⟩
  refine le_trans ?_ (Contraction.discount_bound hs hL)
  apply add_le_add _ le_rfl
  exact (le_add_of_nonneg_right (Fringe.reserve_nonneg _)).trans (hq.frozen_mass (s.two hs) hT)

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Packing Finset

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
    (A : Attachment D) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ)

structure Protected {I : Type} [Fintype I] {a b : Wire}
    (G : Fringe a b I) (Z : Border F I x y a b) : Prop where
  cover : ∀ i, (wd (Z.table i).1 + wd (Z.table i).2.1 : ℕ) ≤ G.charge i
  square : (∑ i, G.charge i ^ 2) ≤ (s.A : ℝ) * L * T
  maximum : ∀ i, G.charge i ≤ (s.A : ℝ) * s.D * T
  fixed : ∀ i, G.charge i ≤ (s.C : ℝ) * s.D * T

abbrev fringe : BorderLimit F x y where
  denom := s.D ^ 4
  discount := discount s
  cap := reserve s L
  total := s.A / Real.sqrt s.D * L
  test _ _ _ _ G Z := Protected s T L G Z

abbrev origin : Bound := ⟨T / s.D, s.A * (1 + (s.d : ℝ)) ^ 2 * L, 0⟩

abbrev destination : Bound :=
  ⟨T, (s.ρ * s.A * (1 + (s.d : ℝ)) ^ 2 + s.loss * ((s.A + 1) / Real.sqrt s.D)) * L, reserve s L⟩

abbrev initial := frame (x := x) (y := y) A (fringe s T L) (s.b * z) z payload s.c (s.D ^ s.c) (origin s T L)
abbrev final := frame (x := x) (y := y) A (fringe s T L) z z payload 3 s.full (destination s T L)

variable {A s T L z payload}

theorem allocation (hs : s.Fits) (hz : 0 < z) (hunit : T ≤ z * s.M)
    (X : (final (x := x) (y := y) A s T L z payload).state) :
    Nonempty (X.val.G.Restore s.full s.slots s.slots) := by
  have h := X.property.1
  have hd : (1 : ℝ) ≤ s.D := by exact_mod_cast (show 1 ≤ s.D by have := s.two hs; omega)
  have hcap := s.slots_cover hs T z hunit
  have lower (i : X.val.T) : (z : ℝ) ≤ X.val.L.charge i := by
    obtain ⟨n, hn, he⟩ := h.charge i
    rw [he]
    exact Nat.cast_le.mpr hn
  have upper (i : X.val.T) : X.val.L.charge i ≤ (s.slots : ℝ) * z := calc
    _ ≤ (s.C : ℝ) * s.D * T := h.test.fixed i
    _ ≤ (s.D : ℝ) ^ 2 * T := by
      rw [pow_two]
      gcongr
      exact s.small.trans hs.degree
    _ ≤ (s.D : ℝ) ^ 4 * T := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hd (by decide)) (Nat.cast_nonneg _)
    _ ≤ _ := hcap
  have ha : (T : ℝ) ≤ X.val.L.scale * (s.slots * (z : ℝ)) := by
    rw [h.scale, show (fringe (F := F) (x := x) (y := y) s T L).denom = s.D ^ 4 from rfl,
      Nat.cast_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm (T : ℝ)]
    exact hcap
  exact X.val.G.restore s.full s.slots s.slots T z (Nat.cast_pos.mpr hz) h.bounded ha
    (fun i => ⟨lower i, upper i⟩) (fun i => Nat.cast_le.mpr (h.parallel i))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Packing
open scoped Classical

variable {F : Type} {x y : Wire} {h u : ℕ} {s : Plan} (hs : s.Fits)
    (L : ℝ) (Q : LocalTerm F x y h u)

abbrev frozen : Fringe Q.freeze.x Q.freeze.y Q.freeze.Fixed :=
  { Q.fringe (s.two hs) with cap := reserve s L, discount := discount s }

variable (hu : 0 < u) (E : Packets Q.freeze.core u)

abbrev hosted := Q.frame.hostOf hu (frozen hs L Q) rfl E

theorem hosted_load (v : Q.V) (i : Cell h) : ((hosted hs L Q hu E)).load v i = ((Q.host (s.two hs) hu)).load v i := by
  have hae := HostNet.load_eq ((hosted hs L Q hu E)) (v, i)
  have hbe := HostNet.load_eq ((Q.host (s.two hs) hu)) (v, i)
  rw [show ((hosted hs L Q hu E)).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero] at hae
  rw [show ((Q.host (s.two hs) hu)).past (v, i) = 0 from rfl, Nat.cast_zero, mul_zero, add_zero] at hbe
  exact hae.trans hbe.symm

theorem hosted_width : ((hosted hs L Q hu E)).X = ((Q.host (s.two hs) hu)).X := by
  have he := Fintype.card_congr (((hosted hs L Q hu E)).units.bits.symm.trans ((Q.host (s.two hs) hu)).units.bits)
  simpa only [HostNet.X, Fintype.card_prod, Fintype.card_fin] using he

variable {L Q} {R T g : ℕ} {P : Rounds.Input F x y h s.D T R g (10000 * L)}
    (hc : Concentrated P Q s.C s.d 10)

include hc in
theorem protected_charge (hL : 0 ≤ L) : Protected s T L (frozen hs L Q) Q.freeze.border where
  cover i := Q.cover i.val
  square := hc.frozenSquare.trans (mul_le_mul_of_nonneg_right (by
    rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right s.cost_le hL) (Nat.cast_nonneg T))
  maximum i := by
    refine (hc.frozenMax i).trans ?_
    gcongr
    unfold Plan.A
    omega
  fixed := hc.frozenMax

include hc in
theorem hosted_bounded : ((hosted hs L Q hu E)).Bounded s.c (s.D ^ s.c) (origin s T L).load := by
  have hd := s.two hs
  have t := (hc.bounded hd hu (s.small.trans hs.degree)).mono s.small
    (Nat.pow_le_pow_right (by omega) s.small) le_rfl
  exact ⟨t.1, t.2.1, fun v i => (hosted_load hs L Q hu E v i).le.trans (t.2.2 v i)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {D : Template F}
    {A : Attachment D} {s : Plan} {z : ℕ} (hs : s.Fits) (L : ℝ)
    (Q : LocalTerm F x y D.scheme.h (s.b * z)) (hu : 0 < s.b * z) (E : Packets Q.freeze.core (s.b * z))
    {rows : A.format.obj} (q : A.Encloses rows (hosted hs L Q hu E) Q.freeze.border)

abbrev incoming : Attachment.Data A x y (s.b * z) where
  T := Q.freeze.Fixed
  a := Q.freeze.x
  b := Q.freeze.y
  L := frozen hs L Q
  G := hosted hs L Q hu E
  Z := Q.freeze.border
  raw := rows
  q := q

variable {L Q hu E} {T R g : ℕ} {P : Rounds.Input F x y D.scheme.h s.D T R g (10000 * L)}

theorem incoming_ready (hc : Concentrated P Q s.C s.d 10) (hL : 1 ≤ L) (hT : 0 < T)
    (hv : Nonempty Q.V) (hn : ((incoming hs L Q hu E q)).Neutral)
    (hspan : ∀ j, s.b * z ≤ q.core.post.toPresentation.borderWidth j)
    (hi : ∀ i : Q.freeze.Fixed, ∃ n : ℕ, Q.charge i.val = n) :
    Ready A (fringe s T L) z s.c (s.D ^ s.c) (origin s T L) (incoming hs L Q hu E q) := by
  have hz : z ≤ s.b * z := Nat.le_mul_of_pos_left z (Nat.pos_of_mul_pos_right hu)
  have hr := hc.reserve hs hL hT hu
  refine ⟨hn, hv, (by intro h; unfold Plan.c at h; omega), hspan, ?_, ?_, rfl, rfl, hr.1, ?_,
    protected_charge hs hc (by positivity), hosted_bounded hs hu E hc, ?_, ?_⟩
  · intro i
    exact hz.trans (Q.parallel (s.two hs) hu i)
  · change 1 / (s.D : ℝ) ^ 4 = 1 / (s.D ^ 4 : ℕ)
    rw [Nat.cast_pow]
  · intro i
    obtain ⟨n, he⟩ := hi i
    refine ⟨n, hz.trans ?_, he⟩
    exact Nat.cast_le.mp ((Q.floor i.val).trans_eq he)
  · change ((hosted hs L Q hu E).X : ℝ) ≤ _
    rw [hosted_width]
    exact hr.2
  · change (↑(∑ _ : Q.V × Cell D.scheme.h, (0 : ℕ)) : ℝ) ≤ 0
    rw [Finset.sum_const_zero, Nat.cast_zero]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly

variable {F k : Type} [Field F] [Field k] {x y : Wire} {D : Template F}

structure Result (A : Attachment D) (s : Plan) (T : ℕ) (L : ℝ) (z payload : ℕ)
    (p : Prices F) (r H : ℕ) where
  next : Template F
  pack : Attachment next
  growth : Growth A pack r z payload s.n s.K H
  keys : Finset (Table F)
  few : keys.card ≤ (short A r z payload) ^ H
  transfer : Transforms F ((short A r z payload) ^ H) keys (initial (x := x) (y := y) A s T L z payload)
    (final pack s T L z payload) (size (x := x) (y := y) A p r z payload H)

private def ceiling (s : Plan) := s.M + s.D ^ 4 + 2 ^ discount s

theorem reduce {s : Plan} (hs : s.Fits)
    (q : Block k s.c 3 s.b s.n s.e s.K s.ρ s.loss) (d : ℕ) :
    ∃ H, 0 < H ∧ ∀ (F : Type) [Field F] [Fintype F] [Algebra k F]
      {x y : Wire} {D : Template F} (A : Attachment D) (T : ℕ) (L : ℝ)
      (z payload : ℕ) (p : Prices F) (r : ℕ),
      1 ≤ L → 0 < z → (s.b * z) * s.D ^ s.c ≤ T → T ≤ z * s.M → s.n * r ≤ D.scheme.h → s.K ≤ 2 ^ r →
      (s.K : ℝ) * T * (2 ^ (D.scheme.m + D.scheme.h) : ℕ) ≤ L * (2 : ℝ) ^ r →
      D.scheme.d ≤ d → D.full = true → D.scheme.k = 0 →
      Nat.clog 2 (Nat.card F) ≤ 2 ^ r → 4 * D.scheme.h ≤ D.scheme.m →
      (short A r z payload) ^ H ≤ D.scheme.m → 2 * (D.scheme.m + s.n * r + s.K) ≤ p.w →
      Nonempty (Result (x := x) (y := y) A s T L z payload p r H) := by
  have hd : (1 : ℝ) ≤ s.D := by exact_mod_cast (show 1 ≤ s.D by have := s.two hs; omega)
  have hd₀ : (0 : ℝ) < s.D := zero_lt_one.trans_le hd
  have hdeg := Nat.le_self_pow (show s.c ≠ 0 by unfold Plan.c; omega) s.D
  obtain ⟨H, hH, run⟩ := q.run (s.D ^ s.c) d (ceiling s) (hs.degree.trans hdeg)
  refine ⟨H, hH, ?_⟩
  intro F _ _ _ x y D A T L z payload p r hL hz hunit hunit' hlen hroom slack hc hf hk hal hfour hsmall hspace
  let X : BorderLimit F x y := fringe s T L
  let P := origin s T L
  have hu : (s.b * z : ℕ) ≤ P.load := (le_div_iff₀ hd₀).mpr (by
    exact_mod_cast (Nat.mul_le_mul_left (s.b * z) hdeg).trans hunit)
  have hmax : P.load ≤ ceiling s * (z : ℝ) := calc
    _ ≤ (T : ℝ) := div_le_self (by positivity) hd
    _ ≤ (z : ℝ) * s.M := by exact_mod_cast hunit'
    _ ≤ _ := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right
        (Nat.cast_le.mpr (by unfold ceiling; have := Nat.zero_le (2 ^ discount s); omega)) (by positivity)
  have ht : 0 ≤ X.total := by unfold X fringe; positivity
  have hw : 0 ≤ P.width := by unfold P origin; positivity
  have hσ : 0 ≤ L / s.D := by positivity
  have hK : (1 : ℝ) ≤ s.K := by exact_mod_cast q.overhead
  have hres : P.mass + 2 * s.K * (P.width + (X.total + L / s.D)) ≤ X.cap := by
    simpa only [P, origin, zero_add, X, fringe] using le_reserve hs hL
  have hhist : P.mass + 2 * P.width ≤ X.cap := by
    refine le_trans ?_ hres
    nlinarith only [mul_nonneg (sub_nonneg.mpr hK) hw,
      mul_nonneg (Nat.cast_nonneg (α := ℝ) s.K) (add_nonneg ht hσ)]
  have hsl : (s.K : ℝ) * P.load * (2 ^ (D.scheme.m + D.scheme.h) : ℕ) ≤ L / s.D * (2 : ℝ) ^ r := by
    change (s.K : ℝ) * (T / (s.D : ℝ)) * _ ≤ _
    rw [← mul_div_assoc, div_mul_eq_mul_div, div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right slack hd₀.le
  have pre : Start A X P p r s.b (s.b * z) z z payload d (ceiling s) s.n s.K H (L / s.D) :=
    ⟨⟨rfl, hz, le_rfl, hu, hmax, (by change 0 < s.D ^ 4; have := s.two hs; positivity),
      (Nat.le_add_left ..).trans (Nat.le_add_right ..), Nat.le_add_left .., ht,
      (Nat.le_mul_of_pos_left _ q.steps).trans hlen, hroom, hc, hf, hk, hH, hal, hfour,
      hsmall, (by omega), hw, le_rfl, hhist, hsl⟩, hσ, hlen, hspace, hres⟩
  obtain ⟨v⟩ := run F A X P p r (s.b * z) z z payload _ pre
  refine ⟨⟨v.next, v.pack, v.growth, v.keys, v.few, relax_frame v.transfer le_rfl (pow_mul ..).ge ?_ ?_ hres⟩⟩
  · change (s.K : ℝ) * (T / (s.D : ℝ)) ≤ T
    rw [← mul_div_assoc, div_le_iff₀ hd₀, mul_comm (T : ℝ)]
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hs.overhead) (by positivity)
  · have hh : L / (s.D : ℝ) ≤ L / Real.sqrt s.D :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (Real.sqrt_le_self_iff.mpr (.inr hd))
    calc
      _ ≤ s.ρ * P.width + s.loss * (X.total + L / Real.sqrt s.D) := add_le_add le_rfl (mul_le_mul_of_nonneg_left (add_le_add le_rfl hh) q.loss)
      _ = _ := by dsimp only [P, origin, X, fringe, destination]; ring

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
open Assembly Coloring

variable {F : Type} [Field F] (W : Prices F)

def transferCost (m V k m' V' k' p : ℕ) :=
  let q := max k k'
  500000 * ((102 + q) ^ 8 + W.W) * (q + 1) ^ 2 * (1 + (V + V') + 2 ^ p * (2 ^ m + 2 ^ m') * (W.w ^ W.power + W.w + 1))

def shipment (size m V k m' V' k' p l n : ℕ) :=
  let v := (Payload.Script.item l p n).width + W.w ^ W.power
  4 * size + (Payload.Script.cost m k m' k' p l v (W.W * (2 ^ m * v)) (W.W * (2 ^ m' * v)) +
    Payload.Script.commandCost m V k m' V' k' (2 ^ p) p l n) +
    W.transferCost m V k m' V' k' p

variable {I : Type*} {X Y : Format} {x : I → X.obj} {y : I → Y.obj} {weight : I → F}
  {u s : ℕ} {L : Set (Table F)} {m V k m' V' k' p l n : ℕ}

private theorem kernel (hu : 3 ≤ u) (ht : 2 ^ p * ((max k k' + 1) * (2 ^ m + 2 ^ m')) < 2 ^ W.w) :
    Kernel F u L (((PeerLayout.S m V k m' V' k' (2 ^ p))).control.pair (Fmt.payload m V k)) (Fmt.payload m' V' k')
      (((PeerLayout.S m V k m' V' k' (2 ^ p))).kernel F) (W.transferCost m V k m' V' k' p) := by
  have h := payload_kernel (K := F) (L := L) m V k m' V' k' (2 ^ p) hu ht W.tag
  simp only [payloadChannels] at h
  unfold PeerLayout.S PeerLayout.P transferCost
  exact h

theorem ship {cmd : I → ((Payload.Script m m' p l n)).obj} {f : I → (Fmt.payload m V k).obj} {g : I → (Fmt.payload m' V' k').obj}
    (hu : 3 ≤ u) (hm : 1 ≤ m) (hm' : 1 ≤ m') (ht : 2 ^ p * ((max k k' + 1) * (2 ^ m + 2 ^ m')) < 2 ^ W.w)
    (h : Assembly.Computes F u L X (.pair Y (Payload.Script m m' p l n)) x (fun i => (y i, cmd i)) weight s)
    (ok : ∀ i b, ((PeerLayout.S m V k m' V' k' (2 ^ p))).Carries (Payload.Script.decode le_rfl (cmd i)) (f i) b ↔ g i = b) :
    Assembly.Computes F u L (.pair X (Fmt.payload m V k)) (.pair Y (Fmt.payload m' V' k'))
      (fun i => (x i, f i)) (fun i => (y i, g i)) weight (s + W.shipment Y.width m V k m' V' k' p l n) := by
  let v := (Payload.Script.item l p n).width + W.w ^ W.power
  have width : 2 ^ m + 2 ^ m' < 2 ^ W.w :=
    ((Nat.le_mul_of_pos_left _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_left _ (by positivity))).trans_lt ht
  have a : m ≤ W.w := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_right _ _).trans_lt width)).le
  have b : m' ≤ W.w := ((Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
    ((Nat.le_add_left _ _).trans_lt width)).le
  obtain ⟨q, hq, h₁⟩ := W.tag m v hm a (Nat.le_add_left ..)
  obtain ⟨r, hr, h₂⟩ := W.tag m' v hm' b (Nat.le_add_left ..)
  have hh := h.shipped ok hu h₁ h₂ (Nat.le_add_right _ _) (W.kernel hu ht)
  refine hh.mono ?_
  have he : Payload.Script.cost m k m' k' p l v q r ≤
      Payload.Script.cost m k m' k' p l v (W.W * (2 ^ m * v)) (W.W * (2 ^ m' * v)) := by
    unfold Payload.Script.cost
    gcongr
  rw [add_assoc s]
  exact Nat.add_le_add_left (Nat.add_le_add_right
    (Nat.add_le_add_left (Nat.add_le_add_right he _) _) _) _

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Prices
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing Assembly
variable {F : Type} [Field F] {T Y : Template F} {A : Attachment T} {x y : Wire}
  {L : BorderLimit F x y} {k N u z payload Δ C : ℕ} {P : Bound}

theorem Ready.shrink {s : (A.transport Y k).Data x y u}
    (h : Ready (A.transport Y k) L z Δ C P s) (hs : A.Sparse Y k N s.raw) :
    Ready (A.shrink Y k N) L z Δ C P (s.shrink hs) where
  neutral := h.neutral
  live := h.live
  simple := h.simple
  span := by
    change ∀ j, u ≤ (s.q.shrink hs).core.post.toPresentation.borderWidth j
    rw [s.q.shrink_core hs]
    exact h.span
  parallel := h.parallel
  scale := h.scale
  discount := h.discount
  cap := h.cap
  total := h.total
  charge := h.charge
  test := h.test
  bounded := h.bounded
  width := h.width
  mass := h.mass

abbrev interim (A : Attachment T) (Y : Template F) (k N : ℕ) (L : BorderLimit F x y)
    (u z payload Δ C : ℕ) (P : Bound) :=
  (A.transport Y k).frame x y u payload
    (fun s => Ready (A.transport Y k) L z Δ C P s ∧ A.Sparse Y k N s.raw)

theorem shrink {n : ℕ} {W : Set (Table F)} (hu : 3 ≤ n)
    (fit : A.shrinkWidth Y k N ≤ n) (allow : A.shrinkGate Y k N ∈ W) :
    Transforms F n W (interim A Y k N L u z payload Δ C P)
      (frame (A.shrink Y k N) L u z payload Δ C P) (A.shrinkCost Y k N x y payload) :=
  Attachment.shrink_frames hu fit allow (fun _ h => h.2) (fun _ h => h.1.shrink h.2)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly Block
variable {F : Type} [Field F] {x y : Wire} {T Y : Template F}
  {A : Attachment T} {A' : Attachment Y} {L : BorderLimit F x y}
  {r b b' u v z payload d B n n' K J H G H' : ℕ}
  {ρ c σ : ℝ} {P : Bound} {p : Prices F}

variable (h : Start A L P p r (b * b') u v z payload d B (n + n') (fee K ρ c * J) G σ)

include h

theorem Start.first (hb : 0 < b') (hj : 0 < J) (hh : 0 < H) (hH : H ≤ G) :
    Start A L P p r b u (b' * v) z payload d B n K H σ := by
  have hk := (Nat.le_add_right K J).trans (add_fee (ρ := ρ) (c := c) hj)
  have f := h.shrink hk hh hH
  have hn := Nat.mul_le_mul_right r (Nat.le_add_right n n')
  exact { f with
    units := by rw [h.units, mul_assoc]
    vpos := h.vpos.trans (Nat.le_mul_of_pos_left _ hb)
    height := hn.trans f.height
    space := by have := f.space; omega }

theorem Start.second (hb : 0 < b) (hn : 0 < n') (hk : 0 < K) (hj : 0 < J)
    (hr : 0 ≤ ρ) (hc : 0 ≤ c) (hh : 0 < H') (g : Growth A A' r z payload n K H)
    (hs : (short A' r z payload) ^ H' ≤ (short A r z payload) ^ G) :
    Start A' L (limit L P K ρ c σ) p r b' (b' * v) v z payload H (K * B) n' J H' σ := by
  let Q := limit L P K ρ c σ
  have hfee := add_fee (K := K) (ρ := ρ) (c := c) hj
  have hw := h.width
  have ht := add_nonneg h.total h.nonneg
  have hl := (Nat.cast_nonneg u).trans h.load
  have hw' : 0 ≤ Q.width := add_nonneg (mul_nonneg hr hw) (mul_nonneg hc ht)
  have hm' : 0 ≤ Q.mass := by
    have := h.mass
    unfold Q limit
    positivity
  have hn' : n' * r ≤ Y.scheme.h := by
    have := g.height
    have ht := h.height
    rw [add_mul] at ht
    omega
  have hspace : 2 * (Y.scheme.m + n' * r + J) ≤ p.w := by
    have := g.upper
    have ht := h.space
    rw [add_mul] at ht
    omega
  have hreserve : Q.mass + 2 * J * (Q.width + (L.total + σ)) ≤ L.cap :=
    (chain_mass (τ := 0) (b := 0) hj hw ht hr hc).trans h.reserve
  have hKK : (1 : ℝ) ≤ K := by exact_mod_cast hk
  have hJJ : (1 : ℝ) ≤ J := by exact_mod_cast hj
  refine ⟨⟨rfl, h.zpos, h.vpos, ?_, ?_, h.denom, h.scale.trans (Nat.le_mul_of_pos_left _ hk),
    h.discount.trans (Nat.le_mul_of_pos_left _ hk), h.total, (Nat.le_mul_of_pos_left _ hn).trans hn',
    (Nat.le_add_left J K).trans (hfee.trans h.room), g.degree, g.full, g.single, hh, h.alphabet,
    (by have := h.four; have := g.height; have := g.lower; omega), hs.trans (h.small.trans g.lower),
    (by omega), hw', hm', ?_, (chain_seats g hl).trans h.slack⟩, h.nonneg, hn', hspace, hreserve⟩
  · have hv : b' * v ≤ u := by rw [h.units, mul_assoc]; exact Nat.le_mul_of_pos_left _ hb
    exact ((Nat.cast_le.mpr hv).trans h.load).trans (le_mul_of_one_le_left hl hKK)
  · change K * P.load ≤ (K * B : ℕ) * (z : ℝ)
    rw [Nat.cast_mul, mul_assoc]
    exact mul_le_mul_of_nonneg_left h.ceiling (Nat.cast_nonneg _)
  · change Q.mass + 2 * Q.width ≤ L.cap
    refine le_trans ?_ hreserve
    nlinarith only [mul_nonneg (sub_nonneg.mpr hJJ) hw', mul_nonneg (Nat.cast_nonneg (α := ℝ) J) ht]

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
open scoped Classical

variable {F k : Type} [Field F] [Field k] {x y : Wire} {T : Template F}
  {A : Attachment T} {L : BorderLimit F x y} {P : Bound} {p : Prices F}
  {r u v w z payload Δ Δ' Δ'' C C' C'' b b' n n' e e' K J H H' : ℕ} {ρ c τ a σ : ℝ}

private theorem Stop.chain (s : Stop A L P p r u v z payload Δ Δ' C C' n K H ρ c σ)
    (t : Stop s.pack L (limit L P K ρ c σ) p r v w z payload Δ' Δ'' C' C'' n' J H' τ a σ)
    (hj : 0 < J) (hl : 0 ≤ P.load) (hw : 0 ≤ P.width) (ht : 0 ≤ L.total + σ)
    (hr : 0 ≤ ρ) (hc : 0 ≤ c) :
    Nonempty (Stop A L P p r u w z payload Δ Δ'' C C'' (n + n') (Block.fee K ρ c * J)
      (Growth.join n K H H') (τ * ρ) (τ * c + a) σ) := by
  let U := s.keys ∪ t.keys
  let h := s.growth.keys H'
  have h₁ := (Nat.le_add_right ..).trans h
  have h₂ := (Nat.le_add_left ..).trans h
  have f := s.transfer.widen (L' := ↑U) h₁ (fun _ he => Finset.mem_union_left _ he)
  have g := t.transfer.widen (L' := ↑U) h₂ (fun _ he => Finset.mem_union_right _ he)
  refine ⟨⟨t.next, t.pack, (s.growth.comp t.growth).overhead (Block.add_fee hj), U,
    (Finset.card_union_le ..).trans ((Nat.add_le_add s.few t.few).trans h), ?_⟩⟩
  exact relax_frame ((f.comp g).mono (s.growth.cost H' p)) le_rfl le_rfl
    (Block.chain_load hl) Block.chain_width.le (Block.chain_mass hj hw ht hr hc)

theorem Block.comp (s : Block k Δ Δ' b n e K ρ c) (t : Block k Δ' Δ'' b' n' e' J τ a) :
    Block k Δ Δ'' (b * b') (n + n') (e * e') (Block.fee K ρ c * J) (τ * ρ) (τ * c + a) := by
  have hp := (Nat.add_pos_left s.overhead J).trans_le (Block.add_fee (ρ := ρ) (c := c) t.overhead)
  refine ⟨Nat.mul_pos s.unit t.unit, Nat.add_pos_left s.steps _, hp, ?_, mul_nonneg t.factor s.factor, add_nonneg (mul_nonneg t.factor s.loss) t.loss, fun C d B hC => ?_⟩
  · intro C hC
    rw [pow_mul]
    exact t.degree _ (s.degree C hC)
  obtain ⟨H, hH, step⟩ := s.run C d B hC
  obtain ⟨H', hH', next⟩ := t.run (C ^ e) H (K * B) (s.degree C hC)
  have hs := (Nat.le_add_right H H').trans (Growth.add_le n K H H')
  refine ⟨Growth.join n K H H', hH.trans_le hs, ?_⟩
  intro F _ _ _ x y T A L P p r u v z payload σ h
  obtain ⟨f⟩ := step F A L P p r u (b' * v) z payload σ (h.first t.unit t.overhead hH hs)
  have h' := h.second s.unit t.steps s.overhead t.overhead s.factor s.loss hH' f.growth
    ((Nat.le_add_left ..).trans (f.growth.keys H'))
  obtain ⟨g⟩ := next F f.pack L _ p r (b' * v) v z payload σ h'
  rw [pow_mul]
  exact f.chain g t.overhead ((Nat.cast_nonneg u).trans h.load) h.width
    (add_nonneg h.total h.nonneg) s.factor s.loss

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Packing

variable {k : Type} [Field k]

private theorem subrounds (sub : SubroundRule k) (P : Gadget k) (Δ : ℕ) (hΔ : 3 ≤ Δ)
    (t : ℕ) (ht : 0 < t) :
    ∃ K c, Block k Δ (Δ ^ (degreePower ^ t)) (P.b ^ t) t (degreePower ^ t) K (P.ratio ^ t) c := by
  have step (D : ℕ) (hd : 3 ≤ D) :
      ∃ K, Block k D (D ^ degreePower) P.b 1 degreePower K P.ratio 1 := by
    obtain ⟨K, hK, p⟩ := sub P D hd
    exact ⟨K, p.block P.pos hK (fun _ h => Nat.pow_le_pow_left h _) P.ratio_bounds.1 zero_le_one⟩
  have : 0 < degreePower := by decide
  induction t, ht using Nat.le_induction with
  | base =>
    obtain ⟨K, p⟩ := step Δ hΔ
    exact ⟨K, 1, by simpa only [pow_one] using p⟩
  | succ t _ ih =>
    obtain ⟨K, c, p⟩ := ih
    obtain ⟨K', q⟩ := step (Δ ^ (degreePower ^ t)) (hΔ.trans (Nat.le_self_pow (by positivity) _))
    have h := p.comp q
    rw [← pow_mul Δ (degreePower ^ t) degreePower, ← pow_succ degreePower,
      ← pow_succ P.b, ← pow_succ' P.ratio] at h
    exact ⟨_, _, h⟩

private theorem beat (sub : SubroundRule k) (reset : ResetRule k) (tag : Radix.WideTag k)
    (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ b n e K c, 0 < e ∧ Block k Δ 3 b n e K (1 / 2) c := by
  obtain ⟨P⟩ := gadget_exists k
  obtain ⟨t, y, w, R, c, ht, hw, hc, hsize, en, hdecay⟩ :=
    choose_rotor (.inl tag) Δ degreePower P.ratio 250 P.ratio_bounds.1 P.ratio_bounds.2 (by norm_num)
  obtain ⟨K, a, p⟩ := subrounds sub P Δ hΔ t ht
  have : 0 < degreePower := by decide
  let D := Δ ^ (degreePower ^ t)
  have hd : 3 ≤ D := hΔ.trans (Nat.le_self_pow (by positivity) _)
  have enough : 4 * coreBins D ≤ 2 ^ y := by
    simpa only [coreBins, mul_assoc] using en D le_rfl
  obtain ⟨K', hK', q⟩ := reset y w D R c hw hd enough hc
    ((le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsize)
  have hp : 0 ≤ 2 * resetWidth c w := by unfold resetWidth; positivity
  have q' := q.block (by decide) hK'
    (fun C hC => (hd.trans hC).trans (Nat.le_self_pow (by positivity) C)) hp hp
  have bound : 2 * resetWidth c w ≤ 250 * (1 + c + Nat.clog 2 w) := by
    unfold resetWidth
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 w)]
  have decrease := (mul_le_mul_of_nonneg_right bound (pow_nonneg P.ratio_bounds.1 t)).trans hdecay
  exact ⟨_, _, _, _, _, by positivity, (p.comp q').relax le_rfl decrease le_rfl⟩

theorem Block.iterate {Δ b n e K : ℕ} {c : ℝ} (p : Block k Δ 3 b n e K (1 / 2) c)
    (hΔ : 3 ≤ Δ) (he : 0 < e) (t : ℕ) (ht : 0 < t) :
    Block k Δ 3 (b ^ t) (n * t) (e ^ t) ((fee K (1 / 2) c) ^ t) ((1 / 2) ^ t) (2 * c) := by
  let H := Block.fee K (1 / 2) c
  have w := p.degree_mono hΔ (fun D hd => hd.trans (Nat.le_self_pow he.ne' D))
  have hk : K ≤ H := by unfold H Block.fee; omega
  have hit (t : ℕ) (ht : 0 < t) :
      Block k Δ 3 (b ^ t) (n * t) (e ^ t) (H ^ t) ((1 / 2) ^ t) (2 * c * (1 - (1 / 2) ^ t)) := by
    induction t, ht using Nat.le_induction with
    | base =>
      simp only [Nat.succ_eq_add_one, Nat.zero_add, pow_one, mul_one, show 2 * c * (1 - (1 / 2)) = c by ring]
      exact p.relax hk le_rfl le_rfl
    | succ t _ ih =>
      have h := w.comp ih
      rw [show Block.fee K (1 / 2) c = H from rfl,
        ← pow_succ' b, ← pow_succ' e, ← pow_succ' H, ← pow_succ (1 / 2 : ℝ),
        show n + n * t = n * (t + 1) by ring,
        show (1 / 2 : ℝ) ^ t * c + 2 * c * (1 - (1 / 2) ^ t) = 2 * c * (1 - (1 / 2) ^ (t + 1)) by rw [pow_succ]; ring] at h
      exact h
  refine (hit t ht).relax le_rfl le_rfl ?_
  exact mul_le_of_le_one_right (mul_nonneg (by norm_num) p.loss) (sub_le_self _ (by positivity))

theorem beats (sub : SubroundRule k) (reset : ResetRule k) (tag : Radix.WideTag k)
    (Δ : ℕ) (hΔ : 3 ≤ Δ) :
    ∃ (b n e H : ℕ) (C : ℝ), 0 < n ∧ 0 < e ∧ ∀ t : ℕ, 0 < t →
      Block k Δ 3 (b ^ t) (n * t) (e ^ t) (H ^ t) ((1 / 2) ^ t) C := by
  obtain ⟨b, n, e, K, c, he, p⟩ := beat sub reset tag Δ hΔ
  exact ⟨b, n, e, Block.fee K (1 / 2) c, 2 * c, p.steps, he, p.iterate hΔ he⟩

theorem plan (sub : SubroundRule k) (reset : ResetRule k) (tag : Radix.WideTag k)
    {δ : ℝ} (hδ : 0 < δ) (hd : δ ≤ 1) (C d₀ : ℕ) :
    ∃ s : Plan, s.C = C ∧ d₀ ≤ s.d ∧ s.Fits ∧ 0 < s.v ∧ 0 < s.p ∧
      (s.p : ℝ) ≤ s.v * (1 + δ / 3) ∧ Block k s.c 3 s.b s.n s.e s.K s.ρ s.loss := by
  obtain ⟨b, n, e, H, B, _, _, run⟩ := beats sub reset tag (C + 12) (by omega)
  obtain ⟨d, v, p, hlarge, hv, hp, hvp, hb, hK, hm, hq, ha⟩ :=
    choose_restart (C + 12) e b H (d₀ + C + 12) (↑(10000 * (C + 1) : ℕ)) B δ
      (by positivity) (run 1 (by decide)).loss hδ hd
  let s : Plan := ⟨C, d, v, p, b ^ (2 * v), n * (2 * v), e ^ (2 * v), H ^ (2 * v), B⟩
  have grow : d < s.D := Nat.lt_two_pow_self
  have fits : s.Fits := ⟨(show C + 12 ≤ s.D by omega), hK, hb, hm, hq, ha⟩
  exact ⟨s, rfl, show d₀ ≤ d by omega, fits, hv, hp, hvp, run (2 * v) (by omega)⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
open Assembly Coloring Packing

variable {F : Type}

abbrev target (S : Scheme F) (k : ℕ) : Scheme F := { S with m := S.m + k, h := S.h - k }

variable {S : Scheme F} (k : ℕ) (hk : k ≤ S.h)

def blocks : B S.h ≃ B k × B (S.h - k) :=
  (cellIndex _).symm.trans ((splitCell k hk).trans ((cellIndex _).prodCongr (cellIndex _)))

def room : S.Vtx ≃ (target S k).Vtx where
  toFun v := ((Match.rowIndex S.m k).symm (v.1, (blocks k hk v.2.1).1),
    (blocks k hk v.2.1).2, v.2.2)
  invFun v := ((Match.rowIndex S.m k v.1).1,
    (blocks k hk).symm ((Match.rowIndex S.m k v.1).2, v.2.1), v.2.2)
  left_inv v := by simp
  right_inv v := by simp

def span : S.Span ≃ (target S k).Span := (room k hk).prodCongr (.refl _)

def rows (r : S.format.obj) : (target S k).format.obj := fun i =>
  let a := Match.rowIndex S.m k i
  (fun j => (Match.rowIndex S.m k).symm ((r a.1).1 j, a.2),
   fun j => (r a.1).2 ((blocks k hk).symm (a.2, j)))

def trail {h d e : ℕ} (data : Trail.Record S h d e) : Trail.Record (target S k) h d e where
  short := data.short ∘ (span k hk).symm
  long := fun i => data.long (Match.rowIndex S.m k i).1

variable (r : S.format.obj)

theorem pattern (v : S.Vtx) :
    (target S k).pattern (rows k hk r) (room k hk v) = S.pattern r v := by
  simp [Scheme.pattern, rows, room, target]

theorem width (q : S.Span) :
    (target S k).width (rows k hk r) (span k hk q) = S.width r q := by
  exact congrArg (fun t => t.width q.1.2.2 q.2) (pattern k hk r q.1)

theorem direction (q : S.Span) :
    (target S k).direction (rows k hk r) (span k hk q) = S.direction r q := by
  exact congrArg (fun t => t.direction q.1.2.2 q.2) (pattern k hk r q.1)

theorem peer (q : S.Span) :
    (target S k).peer (rows k hk r) (span k hk q) = (S.peer r q).map (span k hk) := by
  unfold Scheme.peer
  change (((target S k).pattern (rows k hk r) (room k hk q.1)).peer q.1.2.2 q.2).map _ = _
  rw [pattern, Option.map_map]
  congr 1
  funext x
  simp [span, room, rows]

theorem proper (hp : S.Proper r) : (target S k).Proper (rows k hk r) := by
  intro a b h
  obtain ⟨q, rfl⟩ := (span k hk).surjective a
  obtain ⟨w, rfl⟩ := (span k hk).surjective b
  rw [peer, Option.map_eq_some_iff] at h
  obtain ⟨t, ht, he⟩ := h
  have := (span k hk).injective he
  subst t
  obtain ⟨hw, hl, hd⟩ := hp _ _ ht
  rw [peer, hw, width, width, direction, direction]
  exact ⟨rfl, hl, hd⟩

private abbrev Pins {d l e : ℕ} (P : Assembly.Pattern F d l e) (j : B l) :=
  Σ t, Fin (P.width j t)

private def pins {d l e : ℕ} {P Q : Assembly.Pattern F d l e} (he : Q = P) (j : B l) :
    Pins P j ≃ Pins Q j :=
  Equiv.sigmaCongrRight fun t => finCongr (congrArg (fun a => a.width j t) he.symm)

private theorem value {d l e : ℕ} {P Q : Assembly.Pattern F d l e} (he : Q = P) (j : B l)
    (t : Pins Q j → Bool) :
    Q.value j (fun s i => t ⟨s, i⟩) = P.value j (fun s i => t (pins he j ⟨s, i⟩)) := by
  cases he
  rfl

private def ports (v : S.Vtx) :
    S.LocalPin r v ≃ (target S k).LocalPin (rows k hk r) (room k hk v) :=
  pins (pattern k hk r v) v.2.2

private theorem table (v : S.Vtx)
    (t : (target S k).LocalPin (rows k hk r) (room k hk v) → Bool) :
    (target S k).table (rows k hk r) (room k hk v) t = S.table r v (t ∘ ports k hk r v) :=
  value (pattern k hk r v) v.2.2 t

variable {r} [Field F] {x y : Wire} {G : Diagram F x y}

def seat (p : S.Seating r G) : (target S k).Seating (rows k hk r) G where
  vertex := p.vertex.trans (room k hk).toEmbedding
  pin v := (p.pin v).trans (ports k hk r _)
  cover := by
    rintro ⟨q, i⟩
    obtain ⟨a, rfl⟩ := (span k hk).surjective q
    obtain ⟨v, hv⟩ := p.cover ⟨a, finCongr (width k hk r a) i⟩
    exact ⟨v, congrArg (room k hk) hv⟩
  sample v t := (table k hk r _ t).trans (p.sample v _)
  vacant := by
    intro v hv t
    obtain ⟨z, rfl⟩ := (room k hk).surjective v
    rw [table]
    apply p.vacant
    rintro ⟨i, rfl⟩
    exact hv ⟨i, rfl⟩

theorem seat_ends (p : S.Seating r G) (z : G.End) :
    ((seat k hk p).ends z).1 = span k hk (p.ends z).1 ∧
      ((seat k hk p).ends z).2.val = (p.ends z).2.val := by
  obtain ⟨⟨v, i⟩, rfl⟩ := G.portEquiv.surjective z
  rw [Scheme.Seating.ends_at, Scheme.Seating.ends_at]
  exact ⟨rfl, rfl⟩

def presentation (p : S.Presentation r G) : (target S k).Presentation (rows k hk r) G where
  toSeating := seat k hk p.toSeating
  proper := proper k hk r p.proper
  internal i := by
    obtain ⟨h, hi⟩ := p.internal i
    obtain ⟨hl, he⟩ := seat_ends k hk p.toSeating (.inl (.inr i))
    obtain ⟨hr, hf⟩ := seat_ends k hk p.toSeating (.inr (.inr i))
    exact ⟨by rw [hl, hr, peer, h]; rfl, he.trans (hi.trans hf.symm)⟩
  input i := by rw [(seat_ends k hk p.toSeating _).1, peer, p.input]; rfl
  output i := by rw [(seat_ends k hk p.toSeating _).1, peer, p.output]; rfl

theorem outer (p : S.Presentation r G) (z : slots x ⊕ slots y) :
    ((presentation k hk p).boundary z).val.1 = span k hk (p.boundary z).val.1 ∧
      ((presentation k hk p).boundary z).val.2.val = (p.boundary z).val.2.val := by
  cases z with
  | inl i => exact seat_ends k hk p.toSeating (.inl (.inl i))
  | inr i => exact seat_ends k hk p.toSeating (.inr (.inl i))

section
variable {T : Type} {L : Fringe x y T} {u : ℕ} {Q : HostNet F L S.h u}
    (p : S.Posting r Q) (hb : p.block = (cellIndex S.h).toEmbedding)

def host : (Q.regroup k hk).V ↪ B (S.m + k) :=
  (p.host.prodMap (cellIndex k).toEmbedding).trans (Match.rowIndex S.m k).symm.toEmbedding

include hb in
private theorem place (v : Q.V) (c : Cell S.h) :
    room k hk (p.host v, p.block c, 0) =
      (host k hk p (v, ancestor hk c), cellIndex _ (suffix k c), 0) := by
  rw [hb]
  simp [room, blocks, host, splitCell]
  rfl

include hb in
private theorem spanAt (i : Q.E) (t : Bool) :
    (target S k).spanAt (Q.regroup k hk) (host k hk p) (cellIndex _).toEmbedding p.stub i t =
      span k hk (p.span i t) := by
  cases t <;> exact Prod.ext (place k hk p hb _ _).symm rfl

def post : (target S k).Posting (rows k hk r) (Q.regroup k hk) where
  toPresentation := presentation k hk p.toPresentation
  host := host k hk p
  block := (cellIndex _).toEmbedding
  stub := p.stub
  index i j := p.index i.1 j.1
  vertex_eq v := by
    change room k hk (p.vertex v) = _
    rw [p.vertex_eq v]
    exact place k hk p hb _ _
  ordered i t j := by
    obtain ⟨hs, he⟩ := seat_ends k hk p.toSeating (Scheme.endBit Q i t j)
    obtain ⟨hp, hj⟩ := p.ordered i t j
    exact ⟨hs.trans ((congrArg (span k hk) hp).trans (spanAt k hk p hb i t).symm), he.trans hj⟩
  length i t := by rw [spanAt k hk p hb i t, width]; exact p.length i t
  dir i t := by rw [spanAt k hk p hb i t, direction]; exact p.dir i t
  link i t := by
    rw [spanAt k hk p hb i t]
    change ((target S k).pattern (rows k hk r) (room k hk (p.span i t).1)).peer
      (p.span i t).1.2.2 (p.span i t).2 = _
    rw [pattern]
    cases t
    · exact p.link i false
    · exact p.link i true

end

variable {h u d e : ℕ} {T : Type} {L : Fringe (copies x (2 ^ h * u)) (copies y (2 ^ h * u)) T}
    {z : ℕ} {Q : HostNet F L S.h z} (p : S.Posting r Q)
    (hb : p.block = (cellIndex S.h).toEmbedding)
    {name : Stack.Outer x y ↪ (Fin e → Bool)} {data : Trail.Record S h d e}

theorem marked {lane : B S.m → Stack.Outer x y → Fin d}
    (hp : Trail.Marked p.toPresentation name data lane) :
    Trail.Marked (post k hk p hb).toPresentation name (trail k hk data)
      (fun j => lane (Match.rowIndex S.m k j).1) := by
  intro i c
  obtain ⟨a, hw, hs, hl, he⟩ := hp i c
  have host_eq : (Match.rowIndex S.m k (span k hk a).1.1).1 = a.1.1 := by simp [span, room]
  refine ⟨span k hk a, (width k hk r a).trans hw, ?_, ?_, fun t => ?_⟩
  · simpa only [trail, Function.comp_apply, Equiv.symm_apply_apply, host_eq] using hs
  · simpa only [trail, host_eq] using hl
  · obtain ⟨h₁, h₂⟩ := outer k hk p.toPresentation (Stack.bit h u x y ((c, t), i))
    exact ⟨h₁.trans (congrArg (span k hk) (he t).1), h₂.trans (he t).2⟩

theorem tracks (hp : Trail.Tracks p.toPresentation name data) :
    Trail.Tracks (post k hk p hb).toPresentation name (trail k hk data) :=
  ⟨_, marked k hk p hb hp.choose_spec⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
open Assembly Coloring Packing

variable {F : Type} {S : Scheme F} (k : ℕ) (hk : k ≤ S.h) (h d e : ℕ)

abbrev tape (S : Scheme F) (h d e : ℕ) := S.format.pair (Trail.format S h d e)

def repack (x : (tape S h d e).obj) : (tape (target S k) h d e).obj :=
  (rows k hk x.1, trail k hk x.2)

private theorem wiring (q : ((tape (target S k) h d e)).pins) :
    (∃ p : ((tape S h d e)).pins, ∀ x, ((tape (target S k) h d e)).code (repack k hk h d e x) q = ((tape S h d e)).code x p) ∨
    (∃ b, ∀ x, ((tape (target S k) h d e)).code (repack k hk h d e x) q = b) := by
  rcases q with ⟨i, ⟨j, l⟩ | ⟨j, l⟩⟩ | (⟨v, t⟩ | ⟨i, j, t⟩)
  · obtain ⟨s | s, hs⟩ := Match.append_pin S.m k l
    · left
      exact ⟨.inl ((Match.rowIndex S.m k i).1, .inl (j, s)), fun x => hs _ _⟩
    · right
      exact ⟨(Format.addr k).code (Match.rowIndex S.m k i).2 s, fun x => hs _ _⟩
  · left
    let a := Match.rowIndex S.m k i
    exact ⟨.inl (a.1, .inr ((blocks k hk).symm (a.2, j), l)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl ((span k hk).symm v, t)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr ((Match.rowIndex S.m k i).1, j, t)), fun _ => rfl⟩

theorem circuit [Field F] : Circuit F (tape S h d e) (tape (target S k) h d e) (repack k hk h d e) (((tape S h d e)).width + 34 * ((tape (target S k) h d e)).width) := by
  classical
  have hd : Install.Depends (((tape (target S k) h d e)).code ∘ repack k hk h d e ∘ ((tape S h d e)).code.symm) 1 := by
    intro q
    rcases wiring k hk h d e q with ⟨p, hp⟩ | ⟨b, hb⟩
    · refine ⟨{p}, by simp, fun x y he => ?_⟩
      simpa only [Function.comp_apply, hp, Equiv.apply_symm_apply] using he p (by simp)
    · exact ⟨∅, by simp, fun _ _ _ => (hb _).trans (hb _).symm⟩
  exact hd.bnet F

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup

namespace OAI.LinearAlgebra.MatrixExponent.Packing.HostNet

variable {F T : Type} {x y : Wire} {L : Fringe x y T} {h u : ℕ}
  (G : HostNet F L h u) (k : ℕ) (hk : k ≤ h)

theorem regroup_preserves : G.Preserves (G.regroup k hk) := by
  let f : Cell h →ₗ[ZMod 2] Cell (h - k) :=
    { toFun := suffix k
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have onto : Function.Surjective f := by
    intro j
    obtain ⟨i, hi⟩ := (splitCell k hk).surjective (0, j)
    exact ⟨i, congrArg Prod.snd hi⟩
  exact ⟨splitAddr G.V k hk, rfl, fun _ => rfl, ⟨f, onto, fun _ => rfl⟩,
    Cell k, inferInstance, Equiv.refl _, fun _ => rfl⟩

theorem regroup_tracks : G.Tracks (G.regroup k hk) 1 := by
  classical
  apply tracks_of_slots (H := 1) (K := 1) (Q := G.regroup k hk) (A := Cell k)
    (Equiv.refl _) (fun v => {v})
  · simp [eq_comm]
  · simp
  · decide
  · change Fintype.card (G.V × Cell k) ≤ _
    rw [Fintype.card_prod, card_cell, one_mul, show h - (h - k) = k by omega, mul_comm]
  · exact fun _ => Finset.mem_singleton_self _

end OAI.LinearAlgebra.MatrixExponent.Packing.HostNet
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
open Coloring Assembly PackRows Classical

variable {F : Type} [Field F] {D : Dimensions} {S : Scheme F} {x y : Wire} {G : Diagram F x y}
    (t : Assignment D S G)

theorem inventory_total :
    (∑ i, total (t.inventory i)) * D.z = 2 * t.state.X + (wd x + wd y) * D.copies := by
  have he := Fintype.card_congr (Exterior.point t.loc t.lane D.b)
  simp only [Fintype.card_prod, Fintype.card_fin, Packing.card_cell, Fintype.card_sum,
    card_slots] at he
  unfold Endpoints Slots Blocks at he
  simp_rw [Fintype.card_sigma, Fintype.card_fin] at he
  have hc := t.inner.total_eq
  change (wd x + wd y) * 2 ^ D.h * D.b = ∑ i, total (t.outerCount i) at he
  have sum (i) : total (t.inventory i) = total (t.inner.inventory i) + total (t.outerCount i) := by
    simp [inventory, PackRows.total, Finset.sum_add_distrib]
  simp_rw [sum]
  rw [Finset.sum_add_distrib, hc, ← he]
  unfold Packing.HostNet.X Dimensions.copies
  ring

theorem room (hl : ∀ i j, t.state.load i j ≤ (D.u * D.z : ℕ)) :
    Pieces.Room (l := t.inventory) (u := D.u) := by
  intro i j
  rw [inventory, arity_append]
  by_cases h : ∃ a b, t.post.host a = i ∧ t.post.block b = j
  · obtain ⟨a, b, rfl, rfl⟩ := h
    rw [t.post.channels_arity]
    have hc := t.state.core_le_load a b
    have he := t.holders.load_eq t.post.host t.post.block t.lane rfl a b
    have hb := hl a b
    apply Nat.le_of_mul_le_mul_right _ D.zpos
    exact_mod_cast (show ((Packing.degree t.state.pair (a, b) : ℝ) +
      arity (t.outerCount (t.post.host a)) (t.post.block b)) * D.z ≤ (D.u * D.z : ℕ) by
        rw [add_mul, he, add_comm]
        exact hc.trans hb)
  · have hc (e : t.state.E) (d : Bool) : ¬(t.inner.host d e = i ∧ t.inner.block e = j) :=
      fun he => h ⟨_, _, he⟩
    have he (a : Stack.Outer x y × Packing.Cell D.h) : t.loc a.1 a.2 ≠ (i, j) :=
      fun he => h ⟨_, _, Prod.mk.inj he⟩
    rw [Channels.arity_eq, Exterior.arity]
    simp [hc, he]

theorem fits (hl : ∀ i j, t.state.load i j ≤ (D.u * D.z : ℕ))
    (hv : D.PortCount S + 2 + 2 * 2 ^ S.h ≤ D.v)
    (hr : 2 ^ S.m * ((D.PortCount S + 2) * D.u) * D.z + 2 * (2 * t.state.X + (wd x + wd y) * D.copies)
          + D.v * D.u * D.z ≤ D.K * D.v * D.u * D.z) : t.Fits := by
  have hm := t.room hl
  refine ⟨hm, fun i => ?_, ?_⟩
  · have ht : total (t.inventory i) ≤ 2 ^ S.h * D.u := by
      unfold PackRows.total
      simpa using Finset.sum_le_sum (s := Finset.univ) (fun j _ => hm i j)
    apply Nat.le_of_mul_le_mul_right _ D.upos
    calc
      _ ≤ (D.PortCount S + 2) * D.u + 2 * total (t.inventory i) := size_cost _ _
      _ ≤ (D.PortCount S + 2 + 2 * 2 ^ S.h) * D.u := by grw [ht]; exact le_of_eq (by ring)
      _ ≤ _ := Nat.mul_le_mul_right _ hv
  · apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < D.v)
    apply Nat.le_of_mul_le_mul_right _ D.upos
    apply Nat.le_of_mul_le_mul_right _ D.zpos
    refine (Nat.mul_le_mul_right _ (bins_cost t.inventory D.u D.v)).trans ?_
    rw [add_mul, add_mul, mul_assoc 2, t.inventory_total]
    exact hr

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Assignment
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Assembly Coloring Packing
open scoped Classical

structure Setup (F : Type) (x y : Wire) where
  G : Diagram F x y
  h : ℕ
  U : ℕ
  z : ℕ
  d : ℕ
  e : ℕ
  name : Stack.Outer x y ↪ (Fin e → Bool)
  cap : ℕ
  discount : ℕ

namespace Setup
variable {F : Type} {x y : Wire} (S : Setup F x y)

abbrev count := 2 ^ S.h * S.U
abbrev input := copies x S.count
abbrev output := copies y S.count
abbrev fringe := { Stack.fringe S.input S.output with cap := S.cap, discount := S.discount }
abbrev first [Field F] := (Stack.start S.G S.h S.U).reserve S.cap S.discount
abbrev format (T : Template F) := T.format.pair (Trail.format T.scheme S.h S.d S.e)
end Setup

namespace Snapshot
variable {F : Type} [Field F] {x y : Wire} (S : Setup F x y) (T : Template F) (u : ℕ)

structure Data where
  G : HostNet F S.fringe T.scheme.h u
  rows : T.format.obj
  trail : Trail.Record T.scheme S.h S.d S.e
  encodes : T.Encodes rows G
  tracks : Trail.Tracks encodes.post.toPresentation S.name trail
  preserved : S.first.Preserves G

variable {S T u}

def Data.code (x : Data S T u) : (S.format T).obj := (x.rows, x.trail)

def Data.Neutral (x : Data S T u) : Prop :=
  ∀ v, x.G.diagram.arity v = 0 → ∀ t, Transcript.sample (x.G.diagram.table v) t = 1

def Data.Tagged (x : Data S T u) (cost : ℕ) : Prop :=
  ∀ v b, 0 < x.G.tetherLoad (v, b) + degree x.G.pair (v, b) * u →
    T.tagLength x.rows (x.encodes.post.host v) (x.encodes.post.block b) * S.z ≤
      cost * (x.G.past (v, b) + x.G.tetherLoad (v, b) + degree x.G.pair (v, b) * u)

def restrict (P : Data S T u → Prop) : Assembly.Snapshot.{1} F S.input S.output where
  state := {x // P x}
  eval q := q.val.G.diagram.eval
  port := S.format T
  encode q _ _ := q.val.code

end Snapshot
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
open Assembly Coloring

variable {F : Type} {x y : Wire} {S : Setup F x y} {T : Template F} {N : Scheme F}
    {A L w : ℕ}

private theorem short_bound {c : ℕ} (hA : 2 ≤ A) (hd : S.d ≤ A) (hh : S.h ≤ A)
    (ht : N.ℓ ≤ A) (he : 2 ^ N.e ≤ A) (hc : c ≤ A) :
    N.ℓ + c + 2 ^ N.e * (S.d + S.h) ≤ 100 * A ^ 3 := by
  calc
    _ ≤ A + A + A * (A + A) := by gcongr
    _ ≤ 100 * A ^ 3 := by nlinarith [Nat.mul_le_mul_right (A ^ 2) hA]

private theorem long_bound (hL : 2 ≤ L) (hw : 1 ≤ w) (hm : N.m ≤ 3 * w) (he : S.e ≤ 3 * w)
    (hf : 2 ^ N.d ≤ L) (hd : S.d ≤ L) :
    2 ^ N.d * (N.m + 2) + 2 + S.d * S.e ≤ 100 * L * w := by
  calc
    _ ≤ L * (3 * w + 2) + 2 + L * (3 * w) := by gcongr
    _ ≤ _ := by nlinarith

theorem format_bound (hL : 2 ≤ L) (ha : L ≤ A) (hw : 1 ≤ w)
    (hk : T.scheme.k = 0) (hm : T.scheme.m ≤ 3 * w) (he : S.e ≤ 3 * w)
    (hf : 2 ^ T.scheme.d ≤ L) (hd : S.d ≤ L) (hh : S.h ≤ A) (ht : T.scheme.ℓ ≤ A)
    (hp : 2 ^ T.scheme.e ≤ A) (hc : T.count ≤ A) :
    (S.format T).width ≤ 100 * A ^ 3 * 2 ^ (T.scheme.m + T.scheme.h) + 100 * L * 2 ^ T.scheme.m * w := by
  have small := short_bound (hL.trans ha) (hd.trans ha) hh ht hp hc
  have large := long_bound hL hw hm he hf hd
  calc
    _ = (T.scheme.ℓ + T.count + 2 ^ T.scheme.e * (S.d + S.h)) * 2 ^ (T.scheme.m + T.scheme.h) +
        (2 ^ T.scheme.d * (T.scheme.m + 2) + 2 + S.d * S.e) * 2 ^ T.scheme.m := by
      rw [Format.width_pair, Template.width, Trail.width_format, Trail.width_row, hk, add_zero, pow_add, pow_add]
      ring
    _ ≤ 100 * A ^ 3 * 2 ^ (T.scheme.m + T.scheme.h) + (100 * L * w) * 2 ^ T.scheme.m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_right _ large)
    _ = _ := by ring

theorem tape_bound (hL : 2 ≤ L) (ha : L ≤ A) (hw : 1 ≤ w) (hk : N.k = 0)
    (hm : N.m ≤ 3 * w) (he : S.e ≤ 3 * w) (hf : 2 ^ N.d ≤ L) (hd : S.d ≤ L)
    (hh : S.h ≤ A) (ht : N.ℓ ≤ A) (hp : 2 ^ N.e ≤ A) :
    (tape N S.h S.d S.e).width ≤ 100 * A ^ 3 * 2 ^ (N.m + N.h) + 100 * L * 2 ^ N.m * w := by
  have small := short_bound (hL.trans ha) (hd.trans ha) hh ht hp (Nat.zero_le A)
  have large : 2 ^ N.d * N.m + S.d * S.e ≤ 100 * L * w :=
    le_trans (by rw [mul_add]; omega) (long_bound hL hw hm he hf hd)
  calc
    _ = (N.ℓ + 2 ^ N.e * (S.d + S.h)) * 2 ^ (N.m + N.h) + (2 ^ N.d * N.m + S.d * S.e) * 2 ^ N.m := by
      rw [Format.width_pair, Fmt.width_rows, Format.width_addr, Trail.width_format,
        Trail.width_row, hk, add_zero, pow_add, pow_add]
      ring
    _ ≤ 100 * A ^ 3 * 2 ^ (N.m + N.h) + (100 * L * w) * 2 ^ N.m :=
      Nat.add_le_add (Nat.mul_le_mul_right _ small) (Nat.mul_le_mul_right _ large)
    _ = _ := by ring

theorem meta_bound (hA : 2 ≤ A) (hk : N.k = 0) (hd : S.d ≤ A) (hh : S.h ≤ A)
    (ht : N.ℓ ≤ A) (hp : 2 ^ N.e ≤ A) :
    Fintype.card (Trail.TrailMetadata N S.h S.d) ≤ 100 * A ^ 3 * 2 ^ N.h := by
  rw [Trail.card_meta, hk, zero_add, mul_comm]
  exact Nat.mul_le_mul_right _ (short_bound hA hd hh ht hp (Nat.zero_le A))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent
open Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

namespace BatchDescent.Snapshot
variable {S : Setup F x y} {T : Template F} {u : ℕ} (d : Data S T u)

def recode (t : Trail.Record T.scheme S.h S.d S.e) : Trail.Record T.sweep.scheme S.h S.d S.e :=
  ⟨t.short, t.long⟩

def Data.sweep : Data S T.sweep u where
  G := d.G.sweep
  rows := d.rows
  trail := recode d.trail
  encodes := d.encodes.sweep
  tracks := d.tracks
  preserved := d.preserved

theorem Data.sweep_neutral : d.sweep.Neutral := d.G.diagram.sweep_neutral

theorem Data.sweep_tagged (n : ℕ) : d.sweep.Tagged n ↔ d.Tagged n := Iff.rfl

def sweepTable (T : Template F) := weightTable (A := .addr T.scheme.ℓ) (D := .addr T.scheme.ℓ)
  id T.scheme.scalar

def sweepCost (S : Setup F x y) (T : Template F) :=
  updateCost T.scheme.m T.scheme.d T.scheme.h (.addr T.scheme.ℓ) (.addr T.scheme.ℓ) +
  4 * (Format.vec T.scheme.m T.header).width + 4 * (Trail.format T.scheme S.h S.d S.e).width

theorem sweep {P : Data S T u → Prop} {Q : Data S T.sweep u → Prop}
    (h : ∀ d, P d → Q d.sweep) {cap : ℕ} {L : Set (Table F)} (hu : 3 ≤ cap)
    (ha : 2 * T.scheme.ℓ ≤ cap) (hl : sweepTable T ∈ L) :
    Transforms F cap L (restrict P) (restrict Q) (sweepCost S T) := by
  let A := Format.addr T.scheme.ℓ
  have update := Assembly.update (m := T.scheme.m) (d := T.scheme.d) (h := T.scheme.h)
    (A := A) (D := A) id T.scheme.scalar hu (by simpa [A, two_mul] using ha) hl
  have header := Map.circuit (L := L) hu (Circuit.id F (.vec T.scheme.m T.header))
  let left := Trail.format T.scheme S.h S.d S.e
  let right := Trail.format T.sweep.scheme S.h S.d S.e
  have trail : Circuit F left right (recode (S := S) (T := T)) left.width := by
    unfold Circuit
    convert Install.BNet.id F left.pins using 1
    funext k i
    rcases i with i | i <;> rfl
  have k := (update.par (Action.of_map header)).par (Action.of_map (Map.circuit (L := L) hu trail))
  simp only [mul_one] at k
  refine Transforms.of_action (X := restrict P) (Y := restrict Q)
    (fun i => ⟨i.val.sweep, h i.val i.property⟩)
    (fun i => Fmt.weight T.scheme.scalar i.val.rows.1) _ _ k ?_ ?_ ?_
  · exact fun i a b => i.val.encodes.post.toPresentation.sweep_eval a b
  · exact fun _ _ _ => rfl
  · exact fun _ _ _ => rfl

end BatchDescent.Snapshot
end OAI.LinearAlgebra.MatrixExponent
end

section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Snapshot.Data
open Assembly
variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F} {u : ℕ}
    (q : Data S T u)

theorem exterior_width (p : T.scheme.Span) (he : T.scheme.peer q.rows.1 p = none)
    (hw : 0 < T.scheme.width q.rows.1 p) : T.scheme.width q.rows.1 p = S.U := by
  let a : T.scheme.exposed q.rows.1 := ⟨⟨p, ⟨0, hw⟩⟩, he⟩
  obtain ⟨i, hi⟩ := q.encodes.post.toPresentation.boundary.surjective a
  obtain ⟨⟨⟨s, t⟩, b⟩, rfl⟩ := (Stack.bit S.h S.U x y).surjective i
  obtain ⟨_, hl⟩ := q.tracks
  obtain ⟨w, hz, _, _, hs⟩ := hl b s
  have h : w = p := (hs t).1.symm.trans (congrArg (fun j => j.val.1) hi)
  rwa [← h]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Snapshot.Data
end

section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

abbrev Dimensions.setup {F : Type} {x y : Wire} (D : Dimensions) (G : Diagram F x y)
    (name : Stack.Outer x y ↪ (Fin D.e → Bool)) (cap discount : ℕ) : Setup F x y :=
  ⟨G, D.h, D.b * D.z, D.z, D.d, D.e, name, cap, discount⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Coloring Packing Classical

variable {F : Type} [Field F] {x y : Wire}

def Regroup.unreserve {A : Type} {f : Fringe x y A} {h z : ℕ} {Q : HostNet F f h z}
    {S : Scheme F} {r : S.format.obj} (p : S.Posting r Q) :
    S.Posting r (Q.reserve 0 0) where
  toPresentation := p.toPresentation
  host := p.host
  block := p.block
  stub := p.stub
  index := p.index
  vertex_eq := p.vertex_eq
  ordered := p.ordered
  length := p.length
  dir := p.dir
  link := p.link

theorem Setup.origins (S : Setup F x y) {a u : ℕ} (H : HostNet F S.fringe a u)
    {T : Scheme F} {r : T.format.obj} (p : T.Posting r H) {k : ℕ}
    (hp : S.first.Preserves H) (hk : S.first.Tracks H k) (hu : 0 < S.U) (ht : S.G.Trivalent)
    (v : B T.m) : (Trail.origins p.toPresentation v).card ≤ 3 * k := by
  by_cases hn : Nonempty S.G.V
  · let Q : HostNet F (Stack.fringe S.input S.output) a u := H.reserve 0 0
    let G := Stack.start S.G S.h S.U
    have h : 0 < G.seats := by
      rw [Stack.start_seats]
      have := Fintype.card_pos_iff.mpr hn
      positivity
    obtain ⟨L⟩ := Stack.holders S.G Q hu hp (Nat.le_mul_of_pos_right Q.seats h)
    exact Trail.origins_bound (Regroup.unreserve p) L hu ht hk v
  · have he : Trail.origins p.toPresentation v = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun i _ => hn ⟨portEnd S.G i⟩
    rw [he, Finset.card_empty]
    omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
open Assembly Coloring Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire}

variable {D : Dimensions} {G : Diagram F x y} {name : Stack.Outer x y ↪ (Fin D.e → Bool)}
    {cap discount K k u : ℕ} {T : Template F}

private theorem assignment (hn : Nonempty G.V) (hk : k ≤ T.scheme.h) (ht : T.scheme.h ≤ D.h)
    (d : Snapshot.Data (D.setup G name cap discount) T D.z) (hq : K * D.q ≤ 2 ^ (T.scheme.h - k))
    (hc : ((D.setup G name cap discount)).first.Tracks d.G K) :
    ∃ t : Assignment D (target T.scheme k) G, t.state.X = d.G.X ∧
      (∀ B : ℝ, (∀ i j, d.G.load i j ≤ B) → ∀ i j, t.state.load i j ≤ B) ∧
      d.G.diagram.eval = t.state.diagram.eval ∧
      ∀ hw, (Trail.view D (target T.scheme k) name).Valid t hw (rows k hk d.rows.1, trail k hk d.trail) := by
  let R := d.G.regroup k hk
  let Q : HostNet F (Stack.fringe (copies x D.copies) (copies y D.copies)) (T.scheme.h - k) D.z :=
    R.reserve 0 0
  let H := Stack.start G D.h (D.b * D.z)
  have hpre : H.Preserves Q := d.preserved.trans (d.G.regroup_preserves k hk)
  have htracks : H.Tracks Q K := by
    have ht' := hc.trans (d.G.regroup_tracks k hk) ht (Nat.sub_le _ _)
    rw [one_mul] at ht'
    exact ht'
  have hpos : 0 < H.seats := by
    rw [Stack.start_seats]
    have := Fintype.card_pos_iff.mpr hn
    positivity
  have hseats := Nat.le_mul_of_pos_right Q.seats hpos
  have hp := Nat.mul_pos D.bpos D.zpos
  obtain ⟨L⟩ := Stack.holders G Q hp hpre hseats
  have reach (i) : (Finset.univ.image (L.core i)).card * D.q ≤ 2 ^ D.h := calc
    _ ≤ (K * 2 ^ (D.h - (T.scheme.h - k))) * D.q := Nat.mul_le_mul_right _ (L.reach hp htracks i)
    _ = (K * D.q) * 2 ^ (D.h - (T.scheme.h - k)) := by ring
    _ ≤ 2 ^ (T.scheme.h - k) * 2 ^ (D.h - (T.scheme.h - k)) := Nat.mul_le_mul_right _ hq
    _ = _ := by rw [← pow_add, Nat.add_sub_of_le (by omega)]
  have hb : d.encodes.post.block = (cellIndex T.scheme.h).toEmbedding :=
    DFunLike.ext _ _ d.encodes.block
  let q : ((target T.scheme k)).Posting (rows k hk d.rows.1) Q := unreserve (post k hk d.encodes.post hb)
  have marked' : Trail.Tracks q.toPresentation name (trail k hk d.trail) :=
    tracks k hk d.encodes.post hb d.tracks
  obtain ⟨lane, hl⟩ := marked'
  let t := Trail.Marked.assign (D := D) (p := q) hl L reach
  refine ⟨t, rfl, ?_, rfl, fun hw => Trail.view_valid t hw name (trail k hk d.trail) hl⟩
  intro B hB i j
  change Q.V at i
  change Cell (T.scheme.h - k) at j
  have hu : Q.load i j ≤ R.load i j := by
    rw [HostNet.load, HostNet.unpaid _ rfl, add_zero]
    exact le_add_of_nonneg_right (mul_nonneg R.rate_nonneg (Nat.cast_nonneg _))
  obtain ⟨p, he⟩ := (splitAddr d.G.V k hk).surjective (i, j)
  have hh := d.G.regroup_load k hk p
  rw [he] at hh
  exact hu.trans (hh.le.trans (hB ..))

theorem terminal (hn : Nonempty G.V) (hk : k ≤ T.scheme.h) (ht : T.scheme.h ≤ D.h)
    (P : Snapshot.Data (D.setup G name cap discount) T D.z → Prop) (hq : K * D.q ≤ 2 ^ (T.scheme.h - k))
    (bounds : ∀ d, P d → ((D.setup G name cap discount)).first.Tracks d.G K)
    (hu : 3 ≤ u) (L : Set (Table F)) :
    ∃ (Y : Assembly.Snapshot.{1} F ((D.setup G name cap discount)).input ((D.setup G name cap discount)).output)
      (V : View D (target T.scheme k) x y Y.port (Trail.TrailMetadata (target T.scheme k) D.h D.d)),
      Y.port.width = ((tape (target T.scheme k) D.h D.d D.e)).width ∧
      Transforms F u L (Snapshot.restrict P) Y (1000 * (((Setup.format (D.setup G name cap discount) T)).width + Y.port.width)) ∧
      ∀ i a b, ∃ (d : Snapshot.Data (D.setup G name cap discount) T D.z) (t : Assignment D (target T.scheme k) G),
        P d ∧ t.state.X = d.G.X ∧
        (∀ B : ℝ, (∀ i j, d.G.load i j ≤ B) → ∀ i j, t.state.load i j ≤ B) ∧
        Y.eval i a b = t.state.diagram.eval a b ∧ ∀ hw, V.Valid t hw (Y.encode i a b) := by
  let drop : ((Setup.format (D.setup G name cap discount) T)).obj → ((tape T.scheme D.h D.d D.e)).obj := fun x => (x.1.1, x.2)
  have drop_net : Circuit F (Setup.format (D.setup G name cap discount) T) (tape T.scheme D.h D.d D.e) drop (((Setup.format (D.setup G name cap discount) T)).width + 2 * ((tape T.scheme D.h D.d D.e)).width) :=
    Circuit.project (A := (Setup.format (D.setup G name cap discount) T)) (D := (tape T.scheme D.h D.d D.e)) (Sum.map Sum.inl id) (by rintro _ (i|i) <;> rfl)
  have small : ((tape T.scheme D.h D.d D.e)).width ≤ ((Setup.format (D.setup G name cap discount) T)).width := by
    rw [Format.width_pair, Format.width_pair, Format.width_pair]
    exact Nat.add_le_add_right (Nat.le_add_right _ _) _
  let f := repack k hk D.h D.d D.e ∘ drop
  have cost := Map.circuit (L := L) hu (drop_net.comp (circuit k hk D.h D.d D.e))
  have ctrl : Map F u L (Setup.format (D.setup G name cap discount) T) (tape (target T.scheme k) D.h D.d D.e) f (1000 * (((Setup.format (D.setup G name cap discount) T)).width + ((tape (target T.scheme k) D.h D.d D.e)).width)) := cost.mono (by omega)
  let X := Snapshot.restrict P
  let Y : Assembly.Snapshot.{1} F ((D.setup G name cap discount)).input ((D.setup G name cap discount)).output :=
    { X with port := (tape (target T.scheme k) D.h D.d D.e), encode := fun i a b => f (X.encode i a b) }
  refine ⟨Y, Trail.view D (target T.scheme k) name, rfl, Transforms.of_map f id ctrl (fun _ => rfl)
    (fun _ _ _ => rfl), ?_⟩
  rintro ⟨d, hd⟩ a b
  obtain ⟨t, hx, hl, he, hv⟩ := assignment hn hk ht d hq (bounds d hd)
  exact ⟨d, t, hd, hx, hl, congrFun (congrFun he a) b, hv⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Regroup
end
end
