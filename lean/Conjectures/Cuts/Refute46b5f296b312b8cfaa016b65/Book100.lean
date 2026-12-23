import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book082
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book095
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book097
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book098
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.

-- Recover the complete type of a projection, including its implicit parameters.
private abbrev ProjectionType {T : Sort _} (_ : T) := T

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly Contraction

variable {δ : ℝ} {p : Design δ} {M : ℕ} (v : Levels p M) {F : Type} [Field F] {x y : Wire}

structure FrameBound (Q : Layer F x y) (D : Template F) (payload K : ℕ) : Prop where
  ports : 2 ^ D.scheme.e ≤ v.box K
  height : payload ≤ v.box K
  labels : D.scheme.ℓ + D.count ≤ K * (Q.template.scheme.ℓ + Q.template.count) + v.box K

theorem pow_le_box (t : ℕ) : 2 ^ t ≤ v.box t :=
  Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ (by omega))

theorem box_sum {a b c : ℕ} (h : a ≤ v.box c) (h' : b ≤ v.box c) :
    a + b ≤ v.box (c + 1) := by
  rw [box_add]
  exact (Nat.add_le_add h h').trans (by rw [← Nat.mul_two]; exact Nat.mul_le_mul_left _ (v.pow_le_box 1))

theorem log_box {a k : ℕ} (ha : a ≤ v.box k) (hk : k ≤ 2 ^ v.j) :
    Nat.clog 2 (1 + a) ≤ v.box 2 := by
  have hn : Nat.clog 2 (1 + a) ≤ k * (v.j + 1) + 1 := by
    apply (Nat.clog_le_iff_le_pow (by decide)).mpr
    rw [pow_succ]
    have := Nat.two_pow_pos (k * (v.j + 1))
    unfold box at ha
    omega
  have hh := Nat.mul_le_mul hk (show v.j + 1 ≤ 2 ^ v.j from Nat.lt_two_pow_self)
  refine hn.trans ((Nat.add_le_add_right hh 1).trans ?_)
  rw [box, show 2 * (v.j + 1) = (v.j + v.j) + 2 by omega, ← pow_add, pow_add _ _ 2]
  have := Nat.two_pow_pos (v.j + v.j)
  omega

theorem log_width {i z : ℕ} (hi : i ≤ v.j) (hz : z ≤ v.width i) :
    Nat.clog 2 (1 + z) ≤ 1 + v.stack + p.growth * v.j := by
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [width_eq] at hz
  have hk : 2 ^ (v.stack + p.growth * i) ≤ (2 : ℕ) ^ (v.stack + p.growth * v.j) := by gcongr
  rw [add_assoc, pow_add, pow_one]
  have ht := Nat.two_pow_pos (v.stack + p.growth * v.j)
  omega

namespace FrameBound
variable {v} {s : Plan} {m i E z payload K n B C : ℕ}
  {Q : Layer F x y} {D : Template F} (f : v.FrameBound Q D payload K)
  (cur : v.Current s n m i E Q) (hi : i ≤ v.j)

include f cur hi

theorem bits : D.scheme.ℓ + D.count ≤ v.box (K + 2 * E + 1) := by
  refine f.labels.trans (v.box_sum ?_ (v.box_mono (Nat.le_add_right ..)))
  rw [v.box_add, two_mul]
  exact Nat.mul_le_mul (v.le_box _) (cur.bits hi)

variable (h : v.Fits n B C) (hh : D.scheme.h ≤ v.blocks) (hz : z ≤ v.width i)
  (hk : K + 2 * E + 1 ≤ 2 ^ v.j)
include h hh hz hk

theorem base_le : BoundaryScale.base D z payload v.group ≤ v.box (K + p.groupRate + 5) := by
  have hl := v.log_width hi hz
  have hd := v.log_box (f.bits cur hi) hk
  let N := v.box (K + p.groupRate + 2)
  have hN : 2 ^ v.group ≤ N := v.box_mono (by omega)
  have hK : v.box K ≤ N := v.box_mono (by omega)
  have hd' : v.box 2 ≤ N := v.box_mono (by omega)
  have hv : 4 * (100 + v.stack + p.growth * v.j + v.blocks + v.height) ≤ N := h.four_span.trans hN
  have h' : BoundaryScale.base D z payload v.group ≤ N * 8 := by
    have := f.ports.trans hK
    have := f.height.trans hK
    unfold BoundaryScale.base
    rw [add_assoc 1 D.scheme.ℓ]
    omega
  rw [show K + p.groupRate + 5 = (K + p.groupRate + 2) + 3 by omega, v.box_add]
  exact h'.trans (Nat.mul_le_mul_left _ (v.pow_le_box 3))

theorem metadata_le : BoundaryScale.metadata D z payload v.group ≤ v.box (K + 2 * E + p.groupRate + 6) := by
  have hb := f.base_le cur hi h hh hz hk
  have hl := f.bits cur hi
  rw [BoundaryScale.metadata, add_assoc, show K + 2 * E + p.groupRate + 6 = (K + 2 * E + p.groupRate + 5) + 1 by omega]
  exact v.box_sum (hb.trans (v.box_mono (by omega))) (hl.trans (v.box_mono (by omega)))

end FrameBound
end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly Contraction

variable {δ : ℝ} {p : Design δ} {M : ℕ} {v : Levels p M} {s : Plan}
  {F : Type} [Field F] {x y : Wire} {D : Template F} {Q : Layer F x y}
  {n m i B C E J K H d z payload : ℕ} {price : Prices F}

structure Admissible (p : Design δ) (s : Plan) (J K H E C : ℕ) : Prop where
  steps : p.steps = s.n + 1
  growth : p.growth = s.p
  gain : p.gain = s.v
  input : s.K * 2 ^ J ≤ p.overhead
  output : 2 ^ (J + H) ≤ p.overhead
  margin : K ≤ E
  factor : H * (K + 1) + 1 ≤ E
  additive : (K + p.groupRate + 5) * H ≤ E
  exponent : (K + 2 * E + p.groupRate + 6) * H ≤ C

namespace Current
variable (cur : v.Current s n m i E Q) (f : v.Passage Q D J)
  (data : v.FrameBound Q D payload K) (ok : Admissible p s J K H E C)
  (h : v.Fits n B C) (hi : i < v.j) (hk : K + 2 * E + 1 ≤ 2 ^ v.j)
include cur f data ok h hi hk

theorem requirements (hs : s.Fits) (unit : 0 < s.b) (overhead : 0 < s.K) (hm : n ≤ m) (hm' : m ≤ n ^ 2)
    (hz : 0 < z) (hsmall : (s.b * z) * s.D ^ s.c ≤ v.width i) (hbig : v.width i ≤ z * s.M)
    (hd : D.scheme.d ≤ d) (hslot : D.scheme.k = 0)
    (field : Nat.card F ≤ (Nat.clog 2 n) ^ B) (space : 16 * Nat.clog 2 n ≤ price.w) :
    Requirements D s (v.width i) (v.budget m i) z payload price v.group d H := by
  have axes : D.scheme.m + D.scheme.h ≤ Q.template.scheme.m + Q.template.scheme.h + J := by
    have := f.height
    have := f.upper
    omega
  have seats := cur.expand ok.input axes
  have addr := h.address hm' hi.le ((Nat.le_mul_of_pos_left _ overhead).trans seats)
  have small : s.K ≤ p.overhead := (Nat.le_mul_of_pos_right _ (by positivity)).trans ok.input
  have size : D.scheme.h ≤ v.blocks := by have := cur.height_le; have := f.height; omega
  have lower : z ≤ v.width i :=
    ((Nat.le_mul_of_pos_left _ unit).trans
      (Nat.le_mul_of_pos_right _ (pow_pos (by have := s.two hs; omega) _))).trans hsmall
  have hmeta := data.metadata_le cur hi.le h size lower hk
  refine ⟨h.one_le_budget hm hi.le, hz, hsmall, hbig, ?_,
    (small.trans v.overhead_le_group).trans Nat.lt_two_pow_self.le, ?_, hd, hslot, h.alphabet field, ?_, by omega⟩
  · have hh := cur.enough hi
    rw [ok.steps, add_mul, one_mul, ← f.height] at hh
    exact Nat.le_of_add_le_add_right hh
  · simpa only [Nat.cast_mul, mul_right_comm] using Levels.slack hi.le seats
  · refine (Nat.pow_le_pow_left hmeta H).trans ?_
    rw [← v.box_mul]
    exact ((v.box_mono ok.exponent).trans h.small).trans (cur.address.trans f.lower)

end Current
end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly Contraction

variable {δ : ℝ} {p : Design δ} {M : ℕ} {v : Levels p M} {s : Plan}
  {F : Type} [Field F] {x y : Wire} {D : Template F} {Q : Layer F x y}
  {n m i B C E J K H d z payload : ℕ} {price : Prices F}

namespace Current
variable (cur : v.Current s n m i E Q) (f : v.Passage Q D J) (data : v.FrameBound Q D payload K)
  (ok : Admissible p s J K H E C) (h : v.Fits n B C) (hi : i < v.j)
  (hk : K + 2 * E + 1 ≤ 2 ^ v.j) (hz : z ≤ v.width i)
  (result : Restored (x := x) (y := y) D s (v.width i) (v.budget m i) z payload price v.group H)

include cur f data ok h hi hk hz

private theorem restored_labels :
    result.next.template.scheme.ℓ + result.next.template.count ≤ E ^ (i + 1) * v.box E := by
  let a := E ^ i * v.box E
  have hE : 0 < E := by have := ok.factor; omega
  have hp : v.box E ≤ a := Nat.le_mul_of_pos_left _ (pow_pos hE _)
  have hf : D.scheme.h ≤ v.blocks := by have := f.height; have := cur.height_le; omega
  have hbase := data.base_le cur hi.le h hf hz hk
  have hb : BoundaryScale.base D z payload v.group ^ H ≤ a := by
    refine (Nat.pow_le_pow_left hbase H).trans ?_
    rw [← v.box_mul]
    exact (v.box_mono ok.additive).trans hp
  have hmeta : D.scheme.ℓ + D.count ≤ K * a + a :=
    data.labels.trans (Nat.add_le_add (Nat.mul_le_mul_left _ cur.labels) ((v.box_mono ok.margin).trans hp))
  calc
    _ ≤ H * (D.scheme.ℓ + D.count) + BoundaryScale.base D z payload v.group ^ H := result.labels
    _ ≤ H * (K * a + a) + a := Nat.add_le_add (Nat.mul_le_mul_left _ hmeta) hb
    _ = (H * (K + 1) + 1) * a := by ring
    _ ≤ E * a := Nat.mul_le_mul_right _ ok.factor
    _ = _ := by unfold a; rw [pow_succ]; ring

theorem advance : v.Current s n m (i + 1) E result.next where
  ready := by
    simpa only [budget, width, Design.width_succ, Design.budget_succ, ok.growth, ok.gain] using result.ready
  loopless := result.loopless
  address := (cur.address.trans f.lower).trans result.lower
  blocks := by
    have ht : p.steps * (i + 1) * v.group = p.steps * i * v.group + s.n * v.group + v.group := by rw [ok.steps]; ring
    have := cur.blocks
    have := f.height
    have := result.blocks
    omega
  seats := by
    have hw : result.next.template.scheme.m + result.next.template.scheme.h ≤
        Q.template.scheme.m + Q.template.scheme.h + (J + H) := by
      have := f.height
      have := f.upper
      have := result.seats
      omega
    simpa only [one_mul] using cur.expand (c := 1) (by rw [one_mul]; exact ok.output) hw
  ports := result.ports
  degree := result.degree
  volume := result.volume
  height := by
    have ht : Nat.clog 2 (v.width i) ≤ 1 + v.stack + p.growth * v.j :=
      (Nat.clog_mono_right _ (Nat.le_add_left _ 1)).trans (v.log_width hi.le le_rfl)
    have := cur.height_le
    have := f.height
    have := result.blocks
    have := result.height
    unfold span
    omega
  labels := cur.restored_labels f data ok h hi hk hz result

end Current
end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds
variable {δ : ℝ}

theorem Plan.choose_design (s : Plan) (J K H E₀ C₀ : ℕ) (hD : 8 ≤ s.D)
    (hv : 0 < s.v) (hp : 0 < s.p) (ratio : (s.p : ℝ) ≤ s.v * (1 + δ / 3)) :
    ∃ (p : Design δ) (E C : ℕ), Levels.Admissible p s J K H E C ∧ p.D = s.D ∧
      p.floor = s.floor ∧ E₀ ≤ E ∧ C₀ ≤ C ∧ s.D ≤ p.overhead := by
  have hm : 1 ≤ (s.M : ℝ) := by
    exact_mod_cast (show 1 ≤ s.M by unfold Plan.M; exact Nat.one_le_pow _ _ (by omega))
  have hden : 1 ≤ (s.M : ℝ) * (2 : ℝ) ^ s.p :=
    one_le_mul_of_one_le_of_one_le hm (one_le_pow₀ (by norm_num))
  let p : Design δ :=
    { D := s.D, steps := s.n + 1, gain := s.v, growth := s.p
      overhead := max s.D (max (s.K * 2 ^ J) (2 ^ (J + H))), floor := s.floor
      large := hD, steps_pos := by omega, gain_pos := hv, growth_pos := hp
      overhead_large := (show 2 ≤ s.D by omega).trans (le_max_left _ _), ratio := ratio
      floor_pos := by unfold Plan.floor; positivity
      floor_le := (one_div_le_one_div_of_le (by norm_num) hden).trans (by norm_num) }
  let E := max (max E₀ K) (max (H * (K + 1) + 1) ((K + p.groupRate + 5) * H))
  let C := max C₀ ((K + 2 * E + p.groupRate + 6) * H)
  refine ⟨p, E, C, ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, le_max_right _ _⟩, rfl, rfl, ?_, le_max_left _ _, le_max_left _ _⟩
  · exact (le_max_left _ _).trans (le_max_right _ _)
  · exact (le_max_right _ _).trans (le_max_right _ _)
  all_goals unfold E; omega

theorem Design.small_exponent (p : Design δ) {C q : ℕ} (hq : 2 * C + 1 ≤ q)
    {a β : ℝ} (ha : 0 < a) (hβ : β ≤ 1 / 2) (h : (p.groupRate + p.groupRate * q + 1 : ℕ) * a < β) :
    4 * a * (p.groupRate + C : ℕ) ≤ 1 := by
  have hg : 1 ≤ p.groupRate := by unfold Design.groupRate; have := p.overhead_large; omega
  have hn : 2 * (p.groupRate + C) ≤ p.groupRate + p.groupRate * q + 1 := by
    nlinarith only [Nat.mul_le_mul_left p.groupRate hq, Nat.mul_le_mul_right C hg]
  have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn : (_ : ℝ) ≤ _) ha.le
  push_cast at hh h ⊢
  linarith

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels

open Filter

variable {δ : ℝ} {p : Design δ}

theorem Admissible.enlarge {s : Plan} {J K H E C D : ℕ}
    (h : Admissible p s J K H E C) (hd : C ≤ D) :
    Admissible p s J K H E D :=
  ⟨h.steps, h.growth, h.gain, h.input, h.output, h.margin, h.factor, h.additive, h.exponent.trans hd⟩

theorem funded_levels (p : Design δ) (M B C T₀ extra margin : ℕ)
    {a b ξ : ℝ} (hδ : δ ≤ 1) (ha : 0 < a) (ha' : a ≤ 1)
    (hb : 0 < b) (hb' : b ≤ 1) (hξ : 0 < ξ)
    (small : 4 * a * (p.groupRate + C : ℕ) ≤ 1) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ᶠ n : ℕ in atTop,
      2 ≤ (Nat.clog 2 n : ℝ) ∧ 1 ≤ Real.log (Nat.clog 2 n) ∧
      ∃ v : Levels p M, v.Suits n T₀ a b ξ ∧ v.Fits n B C ∧
        margin ≤ 2 ^ v.j ∧ ((v.span + extra : ℕ) : ℝ) ≤ J * (Real.log (Nat.clog 2 n)) ^ 2 := by
  obtain ⟨J, hJ, span⟩ := eventual_span_log p M extra ha ha'
  refine ⟨J, hJ, ?_⟩
  filter_upwards [Design.levels p hδ T₀ M ha ha' hb hb' hξ,
      eventually_fits p M B C ha small, eventually_rounds p M ha margin, span,
      Shaving.tendsto_height.eventually_ge_atTop 2,
      (Real.tendsto_log_atTop.comp Shaving.tendsto_height).eventually_ge_atTop 1]
    with n ex fit big bound hh hl
  obtain ⟨v, ok⟩ := ex
  exact ⟨hh, hl, v, ok, fit v T₀ b ξ hb' ok,
    (big v T₀ b ξ ok).trans Nat.lt_two_pow_self.le, bound v T₀ b ξ hb' ok⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly

variable {δ : ℝ} {p : Design δ} {M : ℕ} (v : Levels p M) (s : Plan)

def precision (B : ℕ) := (B + 2) * v.span + s.d + s.p
def binBits := 2 ^ (Template.Presents.Plan.depth s.D s.floor + 5 + 2)
def binFactor :=
  let t := Template.Presents.Plan.depth s.D s.floor
  let c := Template.Sheet.slots s.D
  2 ^ t * (1 + c + 32 * (s.D ^ 10 + (c + t)))

variable {v s} {F : Type} [Field F] {x y : Wire} {Q : Layer F x y} {n m i E B C a R : ℕ}
  (cur : v.Current s n m i E Q) (fit : v.Fits n B C)

theorem Fits.precision (fit : v.Fits n B C) (hs : s.d + s.p ≤ 2 ^ v.j) : v.precision s B ≤ v.box 1 := by
  have h := (Nat.mul_le_mul_right v.span (show B + 2 ≤ B + 4 by omega)).trans fit.span
  unfold Levels.precision box
  rw [one_mul, pow_succ]
  omega

include cur in
theorem Current.precision : Q.height ≤ v.precision s B := by
  have hx : v.span ≤ (B + 2) * v.span := Nat.le_mul_of_pos_left _ (by omega)
  exact cur.height.trans (Nat.add_le_add_right (Nat.add_le_add_right hx _) _)

include fit in
theorem Fits.field {t : ℕ} (ht : t ≤ (Nat.clog 2 n) ^ B) : t ≤ 2 ^ (v.precision s B) := by
  have hx : v.height ≤ v.span := Nat.le_add_left ..
  refine (ht.trans (Nat.pow_le_pow_left fit.height _)).trans ?_
  rw [← pow_mul, mul_comm v.height]
  apply Nat.pow_le_pow_right (by decide)
  unfold Levels.precision
  have := Nat.mul_le_mul (show B ≤ B + 2 by omega) hx
  omega

theorem width_precision (hi : i ≤ v.j) : v.width i ≤ 2 ^ (v.precision s B) := by
  rw [v.width_eq]
  apply Nat.pow_le_pow_right (by decide)
  have hs : v.stack + p.growth * i ≤ v.span := by
    have := Nat.mul_le_mul_left p.growth hi
    unfold span
    omega
  unfold precision
  have := Nat.le_mul_of_pos_left v.span (show 0 < B + 2 by omega)
  omega

variable (b : Q.template.Binning a s.D (v.width i) R s.floor)

include cur in
theorem Current.binBits : 2 ^ b.target.e ≤ binBits s := by
  rw [b.shape.2.2.2.2]
  unfold Levels.binBits
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right (Nat.add_le_add_left cur.ports _) _)

include cur in
theorem Current.binLabel : b.target.ℓ ≤ binFactor s * (Q.template.scheme.ℓ + 1) := by
  have hd := b.nav_bound (by rw [cur.degree]; decide)
  have hn := (Nat.le_add_right b.target.d 1).trans (Nat.lt_two_pow_self.le.trans hd)
  have he : (2 : ℕ) ^ Q.template.scheme.e ≤ 32 := Nat.pow_le_pow_right (by decide) cur.ports
  let c := Template.Sheet.slots s.D
  let t := b.depth
  let a := 32 * (s.D ^ 10 + (c + t))
  rw [b.fields]
  calc
    _ ≤ 2 ^ t * (c + (Q.template.scheme.ℓ + a)) := by unfold a; gcongr
    _ ≤ 2 ^ t * ((1 + c + a) * (Q.template.scheme.ℓ + 1)) := by
      apply Nat.mul_le_mul_left
      simp only [add_mul, mul_add, one_mul, mul_one]
      omega
    _ = _ := by rw [← mul_assoc]; rfl

include cur fit in
theorem Current.binSpace (hi : i ≤ v.j) (hm : m ≤ n ^ 2) {J w : ℕ}
    (hk : J + s.d + s.p + 1 ≤ 2 ^ v.j) (hw : 16 * Nat.clog 2 n ≤ w) :
    b.target.m + Q.height + J ≤ w := by
  have hy := cur.long fit hi hm
  have hs := fit.four_span.trans fit.group
  have hd := hk.trans ((Nat.pow_le_pow_right (by decide) v.rounds_le_group).trans fit.group)
  have ht := cur.height
  rw [b.shape.1]
  omega

theorem Passage.fromBin {D : Template F} {J : ℕ} (ha : a + v.group = Q.template.scheme.h)
    (hh : D.scheme.h = a) (lo : b.target.m ≤ D.scheme.m) (up : D.scheme.m ≤ b.target.m + J) :
    v.Passage Q D (1 + J) := by
  rw [b.shape.1] at lo up
  exact ⟨by omega, by omega, by omega⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly

variable {δ : ℝ} {p : Design δ} {M : ℕ} {v : Levels p M} {s : Plan} {F : Type} [Field F] {x y : Wire}
  {Q : Layer F x y} {D : Template F} {n m i E B C a R J : ℕ}
  (cur : v.Current s n m i E Q) (fit : v.Fits n B C)
  (b : Q.template.Binning a s.D (v.width i) R s.floor)

def frameRate (s : Plan) (J : ℕ) := J * (binFactor s + 2) + 1

include cur fit in
theorem Current.fromBin (hs : s.d + s.p ≤ 2 ^ v.j) (ports : 2 ^ D.scheme.e ≤ J)
    (labels : D.scheme.ℓ + D.count ≤ J * (b.target.ℓ + 1 + v.precision s B)) :
    v.FrameBound Q D Q.height (frameRate s J) := by
  let k := binFactor s
  let r := J * (k + 2)
  let l := Q.template.scheme.ℓ + Q.template.count
  have hr : frameRate s J = r + 1 := rfl
  have ht := fit.precision hs
  have hJ : J ≤ r := Nat.le_mul_of_pos_right _ (by omega)
  have h₁ : 1 ≤ v.box 1 := v.le_box _
  have front : b.target.ℓ + 1 + v.precision s B ≤ (k + 2) * (l + v.box 1) := calc
    _ ≤ k * (Q.template.scheme.ℓ + 1) + 1 + v.box 1 := by gcongr; exact cur.binLabel b
    _ ≤ k * (l + v.box 1) + v.box 1 + v.box 1 := by gcongr; exact Nat.le_add_right ..
    _ ≤ _ := by rw [add_mul, two_mul]; omega
  rw [hr]
  refine ⟨(ports.trans (hJ.trans (Nat.le_succ _))).trans (v.le_box _),
    (cur.precision.trans ht).trans (v.box_mono (by omega)), ?_⟩
  calc
    _ ≤ J * (b.target.ℓ + 1 + v.precision s B) := labels
    _ ≤ J * ((k + 2) * (l + v.box 1)) := Nat.mul_le_mul_left _ front
    _ = r * l + r * v.box 1 := by rw [← mul_assoc, mul_add]
    _ ≤ (r + 1) * l + v.box r * v.box 1 :=
      Nat.add_le_add (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.mul_le_mul_right _ (v.le_box _))
    _ = _ := by rw [← box_add]

include cur in
theorem Current.terminal (hi : i = v.j) :
    Q.Ready s.D v.finalWidth (8 * v.finalBudget m) s.floor ∧
      Q.template.scheme.h = v.remaining ∧
      2 ^ Q.template.scheme.m * 2 ^ v.remaining ≤ p.overhead ^ v.j * v.allocation m ∧
      Q.template.scheme.ℓ + Q.template.count ≤ v.box (E + E) := by
  subst i
  have hh : Q.template.scheme.h = v.remaining := by
    simpa only [Nat.sub_self, mul_zero, zero_mul, add_zero] using cur.left le_rfl
  refine ⟨?_, hh, ?_, cur.bits le_rfl⟩
  · simpa only [budget_final, width_eq, finalWidth] using cur.ready
  · simpa only [hh, pow_add] using cur.seats

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds

theorem Plan.assembly_design {δ : ℝ} (s : Plan) (J G H L B : ℕ) (hD : 8 ≤ s.D)
    (hv : 0 < s.v) (hp : 0 < s.p) (ratio : (s.p : ℝ) ≤ s.v * (1 + δ / 3)) :
    ∃ (p : Design δ) (E C q : ℕ),
      Levels.Admissible p s (1 + J) (Levels.frameRate s J) H E C ∧
      p.D = s.D ∧ p.floor = s.floor ∧ s.D ≤ p.overhead ∧
      15 + 8 * B + Nat.clog 2 (Nat.card Stack.Device.Guide) ≤ E ∧ E ≤ C ∧
      (5 + 2 * E + p.groupRate + 6) * G ≤ C ∧ (E + E) * (L + 1) ≤ C ∧
      2 * C + 1 ≤ q ∧ C ≤ q * p.groupRate ∧ E ≤ q * p.groupRate := by
  obtain ⟨p, E, K, ok, degree, floor, start, _, overhead⟩ :=
    s.choose_design (1 + J) (Levels.frameRate s J) H
      (15 + 8 * B + Nat.clog 2 (Nat.card Stack.Device.Guide)) 0 hD hv hp ratio
  let C := max (max K E) (max ((5 + 2 * E + p.groupRate + 6) * G) ((E + E) * (L + 1)))
  have hK : K ≤ C := (le_max_left ..).trans (le_max_left ..)
  have hE : E ≤ C := (le_max_right ..).trans (le_max_left ..)
  let q := 2 * C + 1
  have positive : 0 < p.groupRate := by unfold Design.groupRate; have := p.overhead_large; omega
  have cover : C ≤ q * p.groupRate :=
    (show C ≤ q by unfold q; omega).trans (Nat.le_mul_of_pos_right _ positive)
  exact ⟨p, E, C, q, ok.enlarge hK, degree, floor, overhead, start, hE,
    (le_max_left ..).trans (le_max_right ..), (le_max_right ..).trans (le_max_right ..),
    le_rfl, cover, hE.trans cover⟩

end OAI.LinearAlgebra.MatrixExponent.Rounds
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly

def groupCoefficient (s : Plan) (J : ℕ) :=
  1000000 + s.D + 2 ^ Template.Presents.Plan.depth s.D s.floor + 2 * binBits s + binFactor s + J

variable {δ : ℝ} {p : Design δ} {M : ℕ} (v : Levels p M)

def groupPayload (s : Plan) (B J payload : ℕ) := groupCoefficient s J + v.precision s B + 2 * payload

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.BoundaryScale

open Assembly

variable {F : Type} [Field F] {x y : Wire} {δ : ℝ} {p : Design δ}

theorem budget {M : ℕ} (v : Levels p M) (D : Template F) (price : Prices F)
    {n m C q K R z payload : ℕ} {τ σ J : ℝ}
    (hK : 0 < K) (hh : 2 ≤ (Nat.clog 2 n : ℝ)) (hl : 1 ≤ Real.log (Nat.clog 2 n))
    (hJ : 1 ≤ J) (hτ : 0 ≤ τ) (hτσ : (K : ℝ) * τ ≤ σ) (hσ : σ ≤ 1)
    (hw : (price.W : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ τ)
    (wide : (price.w + price.w ^ price.power : ℕ) ≤ (Nat.clog 2 n) ^ R)
    (reserve : (7 + max R 1) * K ≤ M)
    (shortBase : (metadata D z payload v.group) ^ K ≤ v.box C)
    (hmeta : v.box C ≤ Nat.clog 2 n) (enough : C ≤ q * p.groupRate)
    (payloadBase : ((100 + D.scheme.h + payload + D.scheme.e + Nat.clog 2 (1 + z) : ℕ) : ℝ)
      ≤ J * (Real.log (Nat.clog 2 n)) ^ 2)
    (remain : v.remaining ≤ D.scheme.h)
    (seats : 2 ^ (D.scheme.m + D.scheme.h) ≤ p.overhead ^ v.j * v.allocation m) :
    let h : ℝ := Nat.clog 2 n
    let S := (short D z payload v.group price) ^ K
    let W := (2 * J) ^ K * (Real.log h) ^ (2 * K) * h ^ σ
    S ≤ 2 ^ K * (Nat.clog 2 n) ^ 2 ∧
      (S : ℝ) ≤ (2 : ℝ) ^ K * h ^ σ * (2 : ℝ) ^ (q * v.group) ∧
      (cost (x := copies x v.batch) (y := copies y v.batch) D z payload v.group price K : ℝ)
        ≤ W * v.expense h m (wd x + wd y) q := by
  let h : ℝ := Nat.clog 2 n
  let L := Real.log h
  let W := (2 * J) ^ K * L ^ (2 * K) * h ^ σ
  let S₀ := metadata D z payload v.group
  let E₀ := 100 + D.scheme.h + payload + D.scheme.e + Nat.clog 2 (1 + z)
  let S := short D z payload v.group price
  let A := long D z payload v.group price
  let E := outer D z payload price
  have h₁ : 1 ≤ h := (by norm_num : (1 : ℝ) ≤ 2).trans hh
  have hσ₀ : 0 ≤ σ := (mul_nonneg (by positivity) hτ).trans hτσ
  have hτ₁ : τ ≤ 1 :=
    (le_mul_of_one_le_left hτ (Nat.one_le_cast.mpr hK)).trans (hτσ.trans hσ)
  have hW₀ : 0 ≤ W := by unfold W; positivity
  have hW₁ : 1 ≤ W := by
    unfold W
    exact one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ hl))
      (Real.one_le_rpow h₁ hσ₀)
  have hS₀ : 1 ≤ S₀ := Nat.succ_le_of_lt (by unfold S₀ metadata base; positivity)
  have hE₀ : 1 ≤ E₀ := by unfold E₀; omega
  have powers : (S : ℝ) ^ K ≤ (2 : ℝ) ^ K * h ^ σ * (S₀ : ℝ) ^ K := calc
    _ = ((S₀ : ℝ) + (price.W : ℝ)) ^ K := by unfold S short; push_cast; rfl
    _ ≤ (2 * (S₀ : ℝ)) ^ K * h ^ σ := power_with_routing (by exact_mod_cast hS₀) (by positivity)
      h₁ hτ hw hτσ
    _ = _ := by rw [mul_pow]; ring
  have hS₁ : (S₀ : ℝ) ^ K ≤ h := by
    unfold h
    exact_mod_cast shortBase.trans hmeta
  have hsmall : (S : ℝ) ^ K ≤ (2 : ℝ) ^ K * h ^ 2 := calc
    _ ≤ (2 : ℝ) ^ K * h ^ σ * h := mul_le_mul_of_nonneg_left hS₁ (by positivity) |>.trans' powers
    _ ≤ (2 : ℝ) ^ K * h * h := by
      have hσh : h ^ σ ≤ h := (Real.rpow_le_rpow_of_exponent_le h₁ hσ).trans_eq (Real.rpow_one _)
      gcongr
    _ = _ := by ring
  have hshort : (S : ℝ) ^ K ≤ (2 : ℝ) ^ K * h ^ σ * (2 : ℝ) ^ (q * v.group) :=
    powers.trans (mul_le_mul_of_nonneg_left
      (by exact_mod_cast shortBase.trans (v.box_le_group_power enough)) (by positivity))
  have hσW : (2 : ℝ) ^ K * h ^ σ ≤ W := by
    unfold W
    have hfront : (2 : ℝ) ^ K ≤ (2 * J) ^ K := pow_le_pow_left₀ (by positivity) (by linarith) _
    have hfact := le_mul_of_one_le_right (by positivity : 0 ≤ (2 * J) ^ K) (one_le_pow₀ (n := 2 * K) hl)
    exact mul_le_mul_of_nonneg_right (hfront.trans hfact) (by positivity)
  have hA : (A : ℝ) ^ K ≤ h ^ M := by
    let r := max R 1
    have hp : h ≤ h ^ r := by
      simpa only [pow_one] using (pow_le_pow_right₀ h₁ (Nat.le_max_right R 1))
    have hq : h ^ R ≤ h ^ r := pow_le_pow_right₀ h₁ (Nat.le_max_left ..)
    have hs : (S₀ : ℝ) ≤ h :=
      (by exact_mod_cast Nat.le_self_pow (Nat.ne_of_gt hK) S₀ : (S₀ : ℝ) ≤ (S₀ : ℝ) ^ K).trans hS₁
    have hw' : (price.W : ℝ) ≤ h := hw.trans
      ((Real.rpow_le_rpow_of_exponent_le h₁ hτ₁).trans_eq (Real.rpow_one _))
    have ww : (price.w : ℝ) + (price.w : ℝ) ^ price.power ≤ h ^ R := by unfold h; exact_mod_cast wide
    have hl : (A : ℝ) ≤ 100 + h ^ r + 2 * h := by
      have w' := ww.trans hq
      change ((100 + price.w + price.w ^ price.power + (S₀ + price.W) : ℕ) : ℝ) ≤ _
      push_cast
      linarith only [w', hs, hw']
    have hr : 1 ≤ h ^ r := one_le_pow₀ h₁
    have hlong : (A : ℝ) ≤ h ^ (7 + r) := calc
      _ ≤ 103 * h ^ r := by nlinarith only [hl, hp, hr]
      _ ≤ h ^ 7 * h ^ r := mul_le_mul_of_nonneg_right
        ((by norm_num : (103 : ℝ) ≤ 2 ^ 7).trans (pow_le_pow_left₀ (by norm_num) hh _)) (by positivity)
      _ = _ := (pow_add ..).symm
    exact ((pow_le_pow_left₀ (by positivity) hlong K).trans_eq (pow_mul ..).symm).trans
      (pow_le_pow_right₀ h₁ reserve)
  have hEnd : (E : ℝ) ^ K ≤ W := calc
    _ = ((E₀ : ℝ) + (price.W : ℝ)) ^ K := by unfold E E₀ outer; push_cast; ring
    _ ≤ (2 * (E₀ : ℝ)) ^ K * h ^ σ := power_with_routing (by exact_mod_cast hE₀) (by positivity)
      h₁ hτ hw hτσ
    _ ≤ (2 * (J * L ^ 2)) ^ K * h ^ σ := by gcongr
    _ = _ := by unfold W; rw [← mul_assoc, mul_pow, ← pow_mul]
  have payment : cost (x := copies x v.batch) (y := copies y v.batch) D z payload v.group price K ≤
      2 ^ D.scheme.m * A ^ K + 2 ^ (D.scheme.m + D.scheme.h) * S ^ K + v.batch * (wd x + wd y) * E ^ K := by
    unfold cost
    rw [wd_copies, wd_copies, ← Nat.mul_add]
  refine ⟨by unfold h S at hsmall; exact_mod_cast hsmall, by exact_mod_cast hshort, ?_⟩
  apply v.phase_expense (h:=h) (W:=W) (by positivity) hW₀ remain seats payment
  · push_cast
    exact hA.trans (le_mul_of_one_le_left (by positivity) hW₁)
  · push_cast
    exact hshort.trans (mul_le_mul_of_nonneg_right hσW (by positivity))
  · exact_mod_cast hEnd

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.BoundaryScale
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels.Current
open Contraction

variable {F : Type} [Field F]
  {x y : Wire} {δ : ℝ} {p : Design δ} {M n m i E B C J K q T₀ R : ℕ}
  {v : Levels p M} {s : Plan} {Q : Layer F (copies x v.batch) (copies y v.batch)}
  {price : Prices F} {a b ξ τ σ J₀ : ℝ}

theorem paid_group (cur : v.Current s n m i E Q) (ready : v.Suits n T₀ a b ξ)
    (fit : v.Fits n B C) (hi : i ≤ v.j)
    (margin : groupCoefficient s J + s.d + s.p + 2 * E + 6 ≤ 2 ^ v.j)
    (hK : 0 < K) (exponent : (5 + 2 * E + p.groupRate + 6) * K ≤ C)
    (hh : 2 ≤ (Nat.clog 2 n : ℝ)) (hl : 1 ≤ Real.log (Nat.clog 2 n))
    (hτ : 0 ≤ τ) (hτσ : (K : ℝ) * τ ≤ σ) (hσ : σ ≤ 1)
    (hw : (price.W : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ τ)
    (wide : (price.w + price.w ^ price.power : ℕ) ≤ (Nat.clog 2 n) ^ R)
    (reserve : (7 + max R 1) * K ≤ M) (enough : C ≤ q * p.groupRate) (hq : (p.groupRate * q : ℕ) * a ≤ b)
    (hJ : 0 ≤ J₀)
    (logSpan : ((v.span + s.d + s.p + 1 : ℕ) : ℝ) ≤ J₀ * (Real.log (Nat.clog 2 n)) ^ 2) :
    let H := v.groupPayload s B J Q.height
    let h : ℝ := Nat.clog 2 n
    let W := (2 * ((groupCoefficient s J + B + 128 : ℕ) : ℝ) * (J₀ + 1)) ^ K * (Real.log h) ^ (2 * K) * h ^ σ
    (BoundaryScale.short Q.template 1 H v.group price) ^ K ≤ 2 ^ K * (Nat.clog 2 n) ^ 2 ∧
      (((BoundaryScale.short Q.template 1 H v.group price) ^ K : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (K + 2 * p.groupRate * q) * h ^ σ * (p.D * (v.finalWidth : ℝ)) ∧
      (BoundaryScale.cost (x := copies x v.batch) (y := copies y v.batch)
        Q.template 1 H v.group price K : ℝ) ≤ W * v.expense h m (wd x + wd y) q := by
  intro H h W
  have remain : v.remaining ≤ Q.template.scheme.h := by rw [cur.left hi]; exact Nat.le_add_right ..
  have seats : 2 ^ (Q.template.scheme.m + Q.template.scheme.h) ≤ p.overhead ^ v.j * v.allocation m :=
    cur.seats.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := p.overhead_large; omega) hi))
  have hm : v.FrameBound Q Q.template H 5 := by
    refine ⟨(Nat.pow_le_pow_right (by decide) cur.ports).trans (v.pow_le_box 5), ?_, by omega⟩
    have small : groupCoefficient s J ≤ v.box 1 := by unfold box; rw [one_mul, pow_succ]; omega
    have prec := fit.precision (s := s) (by omega)
    have old := (cur.precision (B := B)).trans prec
    have double : 2 * Q.height ≤ v.box 2 := by rw [two_mul]; exact v.box_sum old old
    exact (v.box_sum (v.box_sum small prec) double).trans (v.box_mono (by decide))
  have hz : 1 ≤ v.width i := by rw [v.width_eq]; exact Nat.one_le_pow _ _ (by decide)
  have metaPow : (BoundaryScale.metadata Q.template 1 H v.group) ^ K ≤ v.box C := calc
    _ ≤ (v.box (5 + 2 * E + p.groupRate + 6)) ^ K :=
      Nat.pow_le_pow_left (hm.metadata_le cur hi fit cur.height_le hz (by omega)) _
    _ ≤ _ := by rw [← v.box_mul]; exact v.box_mono exponent
  let c := groupCoefficient s J + B + 128
  have c₁ : 1 ≤ (c : ℝ) := by exact_mod_cast (show 1 ≤ c by unfold c; omega)
  have hc : 1 ≤ (c : ℝ) * (J₀ + 1) := one_le_mul_of_one_le_of_one_le c₁ (by linarith)
  have size : 100 + Q.template.scheme.h + H + Q.template.scheme.e + Nat.clog 2 (1 + 1) ≤ c * (v.span + s.d + s.p + 1) := by
    have hp := cur.ports
    have hq := cur.height
    have hx : Q.template.scheme.h ≤ v.span := cur.height_le.trans (by unfold span; omega)
    have ha := Nat.mul_le_mul_left B (show v.span ≤ v.span + s.d + s.p + 1 by omega)
    have hb := Nat.le_mul_of_pos_right (groupCoefficient s J) (show 0 < v.span + s.d + s.p + 1 by omega)
    rw [show Nat.clog 2 (1 + 1) = 1 by decide]
    unfold H groupPayload Levels.precision c
    simp only [add_mul]
    omega
  have outer : ((100 + Q.template.scheme.h + H + Q.template.scheme.e + Nat.clog 2 (1 + 1) : ℕ) : ℝ) ≤
      ((c : ℝ) * (J₀ + 1)) * (Real.log (Nat.clog 2 n)) ^ 2 := calc
    _ ≤ (c : ℝ) * ((v.span + s.d + s.p + 1 : ℕ) : ℝ) := by exact_mod_cast size
    _ ≤ (c : ℝ) * ((J₀ + 1) * (Real.log (Nat.clog 2 n)) ^ 2) := mul_le_mul_of_nonneg_left
      (logSpan.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))) (by positivity)
    _ = _ := (mul_assoc ..).symm
  obtain ⟨few, gate, paid⟩ := BoundaryScale.budget (x:=x) (y:=y) v Q.template price hK hh hl hc hτ hτσ hσ
    hw wide reserve metaPow fit.small enough outer remain seats
  refine ⟨few, ?_, ?_⟩
  · calc
      _ ≤ _ := gate
      _ ≤ (2 : ℝ) ^ K * h ^ σ * ((2 : ℝ) ^ (2 * p.groupRate * q) * (v.finalWidth : ℝ)) :=
        mul_le_mul_of_nonneg_left (ready.group_power_le_width hq) (by positivity)
      _ = (2 : ℝ) ^ (K + 2 * p.groupRate * q) * h ^ σ * (v.finalWidth : ℝ) := by rw [pow_add]; ring
      _ ≤ _ := by
        have hd : (1 : ℝ) ≤ p.D := by exact_mod_cast (show 1 ≤ p.D by have := p.large; omega)
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hd) (by positivity)
  · simpa only [W, h, c, mul_assoc] using paid

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels.Current
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels.Current

open Assembly Contraction

variable {F k : Type} [Field F] [Fintype F] [Field k] [Algebra k F]
  {x y : Wire} {δ : ℝ} {p : Design δ} {M n m i E B C J K H d q T₀ z R : ℕ}
  {v : Levels p M} {s : Plan} {Q : Layer F (copies x v.batch) (copies y v.batch)}
  {D : Template F} {price : Prices F} {a b ξ τ σ J₀ : ℝ}

theorem paid_restart (cur : v.Current s n m i E Q) (ready : v.Suits n T₀ a b ξ)
    (fit : v.Fits n B C) (f : v.Passage Q D J) (data : v.FrameBound Q D Q.height K)
    (ok : Admissible p s J K H E C) (hi : i < v.j) (hk : K + 2 * E + 1 ≤ 2 ^ v.j)
    (hK : 0 < H) (overhead : 0 < s.K) (hz : z ≤ v.width i)
    (hs : Requirements D s (v.width i) (v.budget m i) z Q.height price v.group d H)
    (restart : Restarts k s d H)
    (hh : 2 ≤ (Nat.clog 2 n : ℝ)) (hl : 1 ≤ Real.log (Nat.clog 2 n))
    (hτ : 0 ≤ τ) (hτσ : (H : ℝ) * τ ≤ σ) (hσ : σ ≤ 1)
    (hw : (price.W : ℝ) ≤ (Nat.clog 2 n : ℝ) ^ τ)
    (wide : (price.w + price.w ^ price.power : ℕ) ≤ (Nat.clog 2 n) ^ R)
    (reserve : (7 + max R 1) * H ≤ M) (enough : C ≤ q * p.groupRate) (hq : (p.groupRate * q : ℕ) * a ≤ b)
    (hJ : 0 ≤ J₀)
    (logSpan : ((v.span + s.d + s.p + 1 : ℕ) : ℝ) ≤ J₀ * (Real.log (Nat.clog 2 n)) ^ 2) :
    let h : ℝ := Nat.clog 2 n
    let W := (2 * ((K + 2 : ℕ) : ℝ) * (J₀ + 1)) ^ H * (Real.log h) ^ (2 * H) * h ^ σ
    ∃ result : Restored (x := copies x v.batch) (y := copies y v.batch)
        D s (v.width i) (v.budget m i) z Q.height price v.group H,
      v.Current s n m (i + 1) E result.next ∧
      result.keys.card ≤ 2 ^ H * (Nat.clog 2 n) ^ 2 ∧
      (((BoundaryScale.short D z Q.height v.group price) ^ H : ℕ) : ℝ) ≤
        (2 : ℝ) ^ (H + 2 * p.groupRate * q) * h ^ σ * (p.D * (v.finalWidth : ℝ)) ∧
      (BoundaryScale.cost (x := copies x v.batch) (y := copies y v.batch)
        D z Q.height v.group price H : ℝ) ≤ W * v.expense h m (wd x + wd y) q := by
  obtain ⟨result⟩ := restart F (x := copies x v.batch) (y := copies y v.batch)
    D (v.width i) (v.budget m i) z Q.height price v.group hs
  have hD : D.scheme.h ≤ v.blocks := by
    have := f.height
    have := cur.height_le
    omega
  have hremain : v.remaining ≤ D.scheme.h := by
    have hstep : v.group ≤ p.steps * (v.j - i) * v.group :=
      Nat.le_mul_of_pos_left _ (Nat.mul_pos p.steps_pos (Nat.sub_pos_of_lt hi))
    have left := cur.left hi.le
    have ht := f.height
    omega
  have axes : D.scheme.m + D.scheme.h ≤ Q.template.scheme.m + Q.template.scheme.h + J := by
    have := f.height
    have := f.upper
    omega
  have seats : 2 ^ (D.scheme.m + D.scheme.h) ≤ p.overhead ^ v.j * v.allocation m :=
    (Nat.le_mul_of_pos_left _ overhead).trans ((cur.expand ok.input axes).trans
      (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by have := p.overhead_large; omega) hi)))
  have metaPow : (BoundaryScale.metadata D z Q.height v.group) ^ H ≤ v.box C := calc
    _ ≤ (v.box (K + 2 * E + p.groupRate + 6)) ^ H := Nat.pow_le_pow_left (data.metadata_le cur hi.le fit hD hz hk) _
    _ ≤ _ := by rw [← v.box_mul]; exact v.box_mono ok.exponent
  let c : ℝ := ((K + 2 : ℕ) : ℝ) * (J₀ + 1)
  have hc : 1 ≤ c := by
    have hc₁ : (1 : ℝ) ≤ (K + 2 : ℕ) := by exact_mod_cast (show 1 ≤ K + 2 by omega)
    unfold c
    exact one_le_mul_of_one_le_of_one_le hc₁ (by linarith)
  have hlog := v.log_width hi.le hz
  have hsmall : 100 + D.scheme.h + Nat.clog 2 (1 + z) ≤ v.span + 1 := by
    unfold span
    omega
  have hsp : v.j + 1 ≤ v.span := by
    have ht : v.j ≤ p.growth * v.j := Nat.le_mul_of_pos_left _ p.growth_pos
    unfold span
    omega
  have hd : D.scheme.e ≤ K * v.span := by
    apply le_trans _ (Nat.mul_le_mul_left K hsp)
    exact (Nat.pow_le_pow_iff_right (by decide)).mp data.ports
  have hsize : 100 + D.scheme.h + Q.height + D.scheme.e + Nat.clog 2 (1 + z) ≤
    (K + 2) * (v.span + s.d + s.p + 1) := calc
    _ ≤ (v.span + 1) + (v.span + s.d + s.p) + K * v.span := by
      have := cur.height
      omega
    _ ≤ (v.span + s.d + s.p + 1) + (v.span + s.d + s.p + 1) + K * (v.span + s.d + s.p + 1) :=
      Nat.add_le_add (Nat.add_le_add (by omega) (by omega))
        (Nat.mul_le_mul_left _ (by omega))
    _ = _ := by ring
  have hExt : ((100 + D.scheme.h + Q.height + D.scheme.e + Nat.clog 2 (1 + z) : ℕ) : ℝ) ≤
      c * (Real.log (Nat.clog 2 n)) ^ 2 := calc
    _ ≤ ((K + 2 : ℕ) : ℝ) * ((v.span + s.d + s.p + 1 : ℕ) : ℝ) := by exact_mod_cast hsize
    _ ≤ ((K + 2 : ℕ) : ℝ) * ((J₀ + 1) * (Real.log (Nat.clog 2 n)) ^ 2) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact logSpan.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
    _ = _ := by unfold c; ring
  obtain ⟨few, gate, paid⟩ := BoundaryScale.budget (x:=x) (y:=y) v D price hK hh hl hc hτ hτσ hσ
    hw wide reserve metaPow fit.small enough hExt hremain seats
  refine ⟨result, cur.advance f data ok fit hi hk hz result, result.few.trans few, ?_, ?_⟩
  · calc
      _ ≤ _ := gate
      _ ≤ (2 : ℝ) ^ H * (Nat.clog 2 n : ℝ) ^ σ * ((2 : ℝ) ^ (2 * p.groupRate * q) * (v.finalWidth : ℝ)) :=
        mul_le_mul_of_nonneg_left (ready.group_power_le_width hq) (by positivity)
      _ = (2 : ℝ) ^ (H + 2 * p.groupRate * q) * (Nat.clog 2 n : ℝ) ^ σ * (v.finalWidth : ℝ) := by
        rw [pow_add]; ring
      _ ≤ _ := by
        have hd : (1 : ℝ) ≤ p.D := by exact_mod_cast (show 1 ≤ p.D by have := p.large; omega)
        exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hd) (by positivity)
  · simpa only [c, Nat.cast_add, Nat.cast_ofNat, mul_assoc] using paid

end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels.Current
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
open Assembly

variable {δ : ℝ} {p : Design δ} {M : ℕ} (v : Levels p M) (s : Plan)
  {F : Type} [Field F] {x y : Wire}

def depth := s.d + (v.stack + p.growth * v.j)
def capacity (m : ℕ) (Q : Layer F x y) :=
  2 ^ Q.template.scheme.m + ⌊8 * v.finalBudget m / (s.floor * v.finalWidth)⌋₊*2 ^ (Q.template.scheme.e + v.depth s)

theorem depth_eq : 2 ^ v.depth s = s.D * v.finalWidth := pow_add ..

namespace Current
variable {v s} {Q : Layer F x y} {n m E : ℕ} (h : v.Current s n m v.j E Q)
include h

theorem fits_terminal (i : Q.State) :
    Assembly.Terminal.Fits (Q.template.scheme) (Q.data i).1 (v.capacity s m Q) (v.depth s) ∧
    Assembly.Terminal.Neutral (Q.template.scheme) (Q.data i).1 :=
  (h.terminal rfl).1.terminal (by unfold Plan.floor Plan.M Plan.D; positivity)
    (by unfold finalWidth; positivity) (v.depth_eq s).ge le_rfl i

theorem capacity_le :
    (v.capacity s m Q : ℝ) ≤ (2 : ℝ) ^ Q.template.scheme.m + (256 * s.D / s.floor) * v.finalBudget m := by
  have hf : 0 < s.floor := by unfold Plan.floor Plan.M Plan.D; positivity
  have hT : 0 < (v.finalWidth : ℝ) := by unfold finalWidth; positivity
  have hL : 0 ≤ v.finalBudget m := by unfold finalBudget; positivity
  have he : (2 : ℝ) ^ Q.template.scheme.e ≤ 32 := by
    exact_mod_cast (show (2 : ℕ) ^ Q.template.scheme.e ≤ 32 from Nat.pow_le_pow_right (by decide) h.ports)
  rw [capacity, pow_add, v.depth_eq]
  simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
  apply add_le_add_right
  calc
    _ ≤ (8 * v.finalBudget m / (s.floor * v.finalWidth)) * (32 * ((s.D : ℝ) * v.finalWidth)) := by
      gcongr
      exact Nat.floor_le (by positivity)
    _ = _ := by field_simp; ring

theorem terminal_height :
    max Q.height (Assembly.Terminal.height (Q.template.scheme) (v.depth s)) ≤ v.span + s.d + s.p := by
  apply max_le h.height
  unfold Assembly.Terminal.height depth span
  have := h.ready.1
  have := h.ports
  have := h.height_le
  omega

theorem terminal_space {B C w : ℕ} (fit : v.Fits n B C) (hm : m ≤ n ^ 2)
    (hs : s.d + s.p ≤ 2 ^ v.j) (hw : 16 * Nat.clog 2 n ≤ w) :
    1 ≤ Q.template.scheme.m ∧ Q.template.scheme.m + (Q.template.scheme.d + 1) ≤ w ∧
      2 ^ (Q.template.scheme.d + 1) * ((max Q.height (Assembly.Terminal.height (Q.template.scheme) (v.depth s)) + 1)*
        (2 ^ Q.template.scheme.m + 2 ^ Q.template.scheme.m)) < 2 ^ w := by
  let t := max Q.height (Assembly.Terminal.height (Q.template.scheme) (v.depth s))
  have h₀ := h.long fit le_rfl hm
  have h₁ := fit.four_span.trans fit.group
  have h₂ := hs.trans ((Nat.pow_le_pow_right (by decide) v.rounds_le_group).trans fit.group)
  have hv : 100 ≤ v.span := by unfold span; omega
  have ht : t ≤ v.span + s.d + s.p := h.terminal_height
  have hd := h.degree
  have hm := h.address
  refine ⟨by omega, by omega, ?_⟩
  have key : Q.template.scheme.d + 1 + (t + (Q.template.scheme.m + 1)) < w := by omega
  refine lt_of_le_of_lt ?_ (Nat.pow_lt_pow_right (by decide : 1 < 2) key)
  rw [pow_add 2 (Q.template.scheme.d + 1), pow_add 2 t, pow_succ 2 Q.template.scheme.m, ← Nat.mul_two]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ Nat.lt_two_pow_self)

end Current
end OAI.LinearAlgebra.MatrixExponent.Rounds.Levels
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly

theorem admission (d : ℕ) : ∃ j, ∀ {F : Type} [Field F] (D : Template F) (s : Plan)
    (z payload : ℕ) (x y : Wire) (p : Prices F) (r : ℕ), D.scheme.d ≤ d → D.scheme.m ≤ p.w →
    3 + 2 * D.scheme.ℓ ≤ (BoundaryScale.short D z payload r p) ^ j ∧
    admitCost D s z payload x y ≤ BoundaryScale.cost (x := x) (y := y) D z payload r p j := by
  let b := 10000 + 2 ^ d
  let k := 2 + b + 1
  refine ⟨k * 14, ?_⟩
  intro F _ D s z payload x y p r hd hm
  let A := BoundaryScale.short D z payload r p
  let B := BoundaryScale.long D z payload r p
  let C := BoundaryScale.outer D z payload p
  let u := 10000 + 2 ^ D.scheme.d + D.scheme.ℓ + D.count + payload
  have hb : 3 ≤ b := by unfold b; generalize 2 ^ d = n; omega
  have ha : 100 + D.scheme.ℓ + D.count + payload ≤ A := by
    unfold A BoundaryScale.short BoundaryScale.metadata BoundaryScale.base
    generalize 2 ^ D.scheme.e = i, 2 ^ r = j
    omega
  have hB : A + D.scheme.m ≤ B := by unfold B BoundaryScale.long; change _ ≤ 100 + p.w + _ + A; omega
  have hC : 100 + payload ≤ C := by unfold C BoundaryScale.outer; omega
  have hu : u ≤ A + b := by
    have hh := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    unfold u b
    omega
  have powbound (N t : ℕ) (hN : 2 ≤ N) (ht : t ≤ 2 * N + b) : t ^ 14 ≤ N ^ (k * 14) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (ht.trans (BoundaryScale.linear hN 2 b)) 14
  refine ⟨?_, (admit_cost D s z payload x y).trans ?_⟩
  · exact (Nat.le_self_pow (by decide : 14 ≠ 0) _).trans (powbound A _ (by omega) (by omega))
  · exact Nat.add_le_add (Nat.add_le_add
      (Nat.mul_le_mul_left _ (powbound B (u + D.scheme.m) (by omega) (by omega)))
      (Nat.mul_le_mul_left _ (powbound A u (by omega) (by omega))))
      (Nat.mul_le_mul_left _ (powbound C (100 + payload) (by omega) (by omega)))

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly

private theorem power_room {M K : ℕ} (hm : 2 ≤ M) (hk : 2 ≤ K) : M + K ≤ M ^ K := by
  have hp : 0 < M := by omega
  have ha : M ≤ M ^ (K - 1) := Nat.le_pow (by omega)
  have hb : K ≤ M ^ (K - 1) := by
    have := (Nat.lt_two_pow_self (n := K - 1)).trans_le (Nat.pow_le_pow_left hm _)
    omega
  calc
    _ ≤ M ^ (K - 1) * 2 := by omega
    _ ≤ M ^ (K - 1) * M := Nat.mul_le_mul_left _ hm
    _ = _ := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]

private theorem capacity (l n m w : ℕ) (h : n + m + 2 * l + 1 ≤ w) :
    2 ^ l * (n * (2 ^ m + 2 ^ (m + l))) < 2 ^ w := by
  have hm : 2 ^ m ≤ 2 ^ (m + l) := Nat.pow_le_pow_right (by decide) (by omega)
  calc
    _ ≤ 2 ^ l * (n * (2 ^ (m + l) + 2 ^ (m + l))) := by gcongr
    _ = n * 2 ^ (l + (m + l) + 1) := by rw [pow_succ, pow_add 2 l]; ring
    _ < 2 ^ n * 2 ^ (l + (m + l) + 1) := Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.two_pow_pos _)
    _ ≤ _ := by rw [← pow_add]; exact Nat.pow_le_pow_right (by decide) (by omega)

variable {F : Type} [Field F] {x y : Wire} {D : Template F} {s : Plan} {T z payload r H d K l : ℕ}
  {p : Prices F} {L : ℝ}

theorem Result.address (q : Result (x := x) (y := y) (border D s z) s T L z payload p r H)
    (h : Requirements D s T L z payload p r d K) (hk : H + s.K + s.M + s.d + s.p + 2 * l + 10 ≤ K) :
    1 ≤ q.next.scheme.m ∧ q.next.scheme.m + q.next.scheme.d ≤ p.w ∧
    2 ^ l * ((max payload (q.next.scheme.h + Recovery.height s T) + 1)*
      (2 ^ q.next.scheme.m + 2 ^ (q.next.scheme.m + l))) < 2 ^ p.w := by
  have hv := (BoundaryScale.base_lower D z payload r).trans (BoundaryScale.lower D z payload r)
  have ht := (BoundaryScale.two D z payload r).trans (BoundaryScale.lower D z payload r)
  have hb := (power_room ht (show 2 ≤ K by omega)).trans h.small
  have hu := width_bits h.upper
  have hm : D.scheme.m ≤ q.next.scheme.m := q.growth.lower
  have hn : q.next.scheme.m ≤ D.scheme.m + s.n * r + s.K := q.growth.upper
  have hg : q.next.scheme.h + s.n * r = D.scheme.h := q.growth.height
  have hd := q.growth.degree
  have hw := h.address
  have := Nat.zero_le (2 ^ r)
  have := Nat.zero_le (2 ^ D.scheme.e)
  refine ⟨by omega, by omega, capacity _ _ _ _ ?_⟩
  unfold Recovery.height
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
variable {F : Type} [Field F] {x y : Wire} {D : Template F} {s : Plan}
  {T z payload r H : ℕ} {L : ℝ} {p : Prices F}

private theorem restored_size (q : Result (x:=x) (y:=y) (border D s z) s T L z payload p r H)
    (hs : s.Fits) (hz : 0 < z) (ht : T ≤ z * s.M) (hl : 0 ≤ L) :
    let X := Recovery.restored x y q.pack payload hs hz ht hl
    X.template.scheme.ℓ + X.template.count =
      2 * q.pack.ℓ + 2 * q.pack.k + 4 * 2 ^ q.pack.e * (6 + q.pack.e) + 26 := by
  let E := (Recovery.layer x y q.pack payload hs hz ht hl).template
  change (Merge.scheme E.scheme).ℓ + E.count = _
  rw [Merge.label_width]
  change (Restore.script q.pack.scheme).width + 2 ^ 3 * 3 + (Restore.script q.pack.scheme).width = _
  rw [Restore.script_width]
  simp only [pow_add, pow_one]
  ring

theorem restored_labels (s : Plan) (hs : s.Fits) (d H : ℕ) :
    ∃ j : ℕ, ∀ {F : Type} [Field F] {x y : Wire} {D : Template F} {T z payload r K : ℕ}
      {L : ℝ} {p : Prices F} (q : Result (x:=x) (y:=y) (border D s z) s T L z payload p r H)
      (h : Requirements D s T L z payload p r d K),
      let X := Recovery.restored x y q.pack payload hs h.unit h.upper (zero_le_one.trans h.positive)
      X.template.scheme.ℓ + X.template.count ≤
        j * (D.scheme.ℓ + D.count) + (BoundaryScale.base D z payload r) ^ j := by
  let C := 4 * H * (1 + 2 ^ d) + 2 + 2 * (2 + s.K) + 4 * (1 + H) * (7 + H) + 26
  let k := (3 + d + 1) * H + 2
  let j := 4 * H + k + C
  refine ⟨j, ?_⟩
  intro F _ x y D T z payload r K L p q h
  let X := BoundaryScale.base D z payload r
  let Y := D.scheme.ℓ + D.count
  have h2 : 2 ≤ X := BoundaryScale.two ..
  have hp : 0 < X := by omega
  have hK : 2 ≤ k := Nat.le_add_left ..
  have hx : 1 ≤ X ^ k := Nat.one_le_pow _ _ hp
  have hh := BoundaryScale.base_lower D z payload r
  have he := Nat.zero_le (2 ^ D.scheme.e)
  have hr := Nat.zero_le (2 ^ r)
  have hscale : ∀ c : ℕ, c ≤ c * X := fun c => Nat.le_mul_of_pos_right _ hp
  have hslots : q.pack.k ≤ (2 + s.K) * X := calc
    _ ≤ 1 + s.n * r + s.K := q.growth.stations
    _ ≤ 1 + X + s.K := by have := h.height; omega
    _ ≤ _ := by rw [add_mul]; have := hscale s.K; omega
  have hext : 2 ^ q.pack.e ≤ (1 + H) * X := calc
    _ ≤ 2 ^ D.scheme.e + H := q.growth.outer
    _ ≤ _ := by rw [add_mul]; have := hscale H; omega
  have hband : 6 + q.pack.e ≤ (7 + H) * X := by
    have := Nat.lt_two_pow_self (n:=q.pack.e)
    rw [add_mul] at hext ⊢
    omega
  have hprev : q.pack.ℓ ≤ H * (2 * Y + 2 * (1 + 2 ^ d)) + X ^ k := by
    have hl := (Nat.le_add_left q.pack.ℓ q.next.scheme.ℓ).trans q.growth.labels
    have hc := cut_length D s z
    change q.pack.ℓ ≤ H * ((inside D s z).scheme.ℓ + (border D s z).ℓ) + _ at hl
    rw [hc.1, hc.2.1] at hl
    refine hl.trans (Nat.add_le_add (Nat.mul_le_mul_left _ ?_) ?_)
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) h.degree
      omega
    · have := Nat.pow_le_pow_left (BoundaryScale.origin (r:=r) (z:=z) (payload:=payload) (s:=s) h.degree) H
      rw [← pow_mul] at this
      exact this.trans (Nat.pow_le_pow_right hp (by omega))
  have hcost : C * X ^ k ≤ X ^ j := calc
    _ ≤ X ^ C * X ^ k := Nat.mul_le_mul_right _ (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left h2 _))
    _ = X ^ (C + k) := (pow_add ..).symm
    _ ≤ _ := Nat.pow_le_pow_right hp (by omega)
  have hl : X ≤ X ^ k := Nat.le_pow (by omega)
  have hh' : X ^ 2 ≤ X ^ k := Nat.pow_le_pow_right hp hK
  dsimp only
  rw [restored_size q hs h.unit h.upper (zero_le_one.trans h.positive)]
  calc
    _ ≤ 2 * (H * (2 * Y + 2 * (1 + 2 ^ d)) + X ^ k) + 2 * ((2 + s.K) * X) + 4 * ((1 + H) * X) * ((7 + H) * X) + 26 := by gcongr
    _ = 4 * H * Y + (4 * H * (1 + 2 ^ d) * 1 + 2 * X ^ k + 2 * (2 + s.K) * X + 4 * (1 + H) * (7 + H) * X ^ 2 + 26 * 1) := by ring
    _ ≤ 4 * H * Y + (4 * H * (1 + 2 ^ d) * X ^ k + 2 * X ^ k + 2 * (2 + s.K) * X ^ k + 4 * (1 + H) * (7 + H) * X ^ k + 26 * X ^ k) := by gcongr
    _ = 4 * H * Y + C * X ^ k := by unfold C; ring
    _ ≤ _ := Nat.add_le_add (Nat.mul_le_mul_right _ (by omega)) hcost

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly BatchDescent.Phase

abbrev extra (s : Plan) := Restore.bits s.slots s.slots s.w

structure Sample (s : Plan) (d H : ℕ) where
  F : Type
  [field : Field F]
  x : Wire
  y : Wire
  D : Template F
  T : ℕ
  L : ℝ
  z : ℕ
  payload : ℕ
  p : Prices F
  r : ℕ
  K : ℕ
  h : Requirements D s T L z payload p r d K
  q : Result (x := x) (y := y) (border D s z) s T L z payload p r H

instance proofInstance100_1 : ProjectionType (@Sample.field) := @Sample.field

namespace Sample
variable {s : Plan} {d H : ℕ}
variable (i : Sample s d H)

abbrev data := BoundaryScale.metadata i.D i.z i.payload i.r
abbrev fast := BoundaryScale.short i.D i.z i.payload i.r i.p
abbrev slow := BoundaryScale.long i.D i.z i.payload i.r i.p
abbrev outer := BoundaryScale.outer i.D i.z i.payload i.p
abbrev measure := Recovery.measure i.q.pack s i.T i.payload i.p
abbrev core := border i.D s i.z

theorem two : 2 ≤ i.outer := by unfold outer BoundaryScale.outer; omega
theorem small : i.outer ≤ i.fast := by
  have h := Nat.lt_two_pow_self (n := i.D.scheme.e)
  have := Nat.zero_le (2 ^ i.r)
  unfold outer BoundaryScale.outer fast BoundaryScale.short BoundaryScale.metadata BoundaryScale.base
  omega
theorem large : i.fast ≤ i.slow := Nat.le_add_left ..
theorem two_fast : 2 ≤ i.fast := i.two.trans i.small
theorem two_slow : 2 ≤ i.slow := i.two_fast.trans i.large

abbrev Fast (f : (Sample s d H) → ℕ) := Poly fast f
abbrev Slow (f : (Sample s d H) → ℕ) := Poly slow f
abbrev Outer (f : (Sample s d H) → ℕ) := Poly outer f
variable {f : Sample s d H → ℕ}

theorem Fast.slow (h : Fast f) : Slow f := h.grow large
theorem Outer.fast (h : Outer f) : Fast f := h.grow small
theorem constant (j : ℕ) : Fast (fun _ : (Sample s d H) => j) := Poly.const two_fast j
theorem body : Fast (fun i : (Sample s d H) => i.fast) := Poly.of_le two_fast fun _ => le_rfl
theorem high : Slow (fun i : (Sample s d H) => i.slow) := Poly.of_le two_slow fun _ => le_rfl
theorem fields : Fast (fun i : (Sample s d H) => i.data) := body.mono fun _ => Nat.le_add_right ..

theorem old : Fast (fun i : (Sample s d H) => short i.core i.r i.z i.payload) :=
  (fields.pow (BoundaryScale.charge d)).mono fun i => BoundaryScale.coded i.h.degree

private theorem oldBase : Fast (fun i : (Sample s d H) => base i.core i.r i.z i.payload) :=
  old.mono fun i => by unfold short; omega

private theorem log_bound {a b c : ℕ} (h : 2 ^ a ≤ 2 ^ b + c) : a ≤ b + c := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  rw [pow_add]
  refine h.trans ((Nat.add_le_add_left (Nat.le_mul_of_pos_left c (Nat.two_pow_pos b)) _).trans ?_)
  simpa only [mul_add, mul_one] using Nat.mul_le_mul_left (2 ^ b) (show 1 + c ≤ 2 ^ c by
    have := Nat.lt_two_pow_self (n := c)
    omega)

theorem exterior : Outer (fun i : (Sample s d H) => i.measure.outer) := by
  let j := 1010 + 2 * s.d + 2 * s.p + 2 * s.M + extra s + s.K + H
  refine ⟨two, ⟨10 + j + 1, fun i => le_trans ?_ (BoundaryScale.linear i.two 10 j)⟩⟩
  have hh := i.q.growth.height
  have hw := width_bits i.h.upper
  have hk := i.q.growth.stations
  have he := log_bound i.q.growth.outer
  change i.q.next.scheme.h + s.n * i.r = i.D.scheme.h at hh
  change i.q.pack.k ≤ 1 + s.n * i.r + s.K at hk
  change i.q.pack.e ≤ i.D.scheme.e + H at he
  change 1000 + i.p.W + i.payload + (i.q.next.scheme.h + (s.d + s.p + Nat.clog 2 i.T)) + extra s +
    (max i.payload (i.q.next.scheme.h + (s.d + s.p + Nat.clog 2 i.T)) + 1) +
    (i.q.next.scheme.h + (i.q.pack.k + (1 + i.q.pack.e))) ≤ _
  unfold outer BoundaryScale.outer j
  omega

private theorem groups : Fast (fun i : (Sample s d H) => 2 ^ i.r) := by
  refine fields.mono fun i => ?_
  have h := (BoundaryScale.base_lower i.D i.z i.payload i.r).trans (BoundaryScale.lower ..)
  have := Nat.zero_le (2 ^ i.D.scheme.e)
  unfold data
  omega

theorem copies : Fast (fun i : (Sample s d H) => 2 ^ (s.n * i.r + s.K)) := by
  simpa only [pow_add, pow_mul'] using (groups.pow s.n).mul (constant (2 ^ s.K))

private theorem spans : Fast (fun i : (Sample s d H) => 2 ^ i.q.pack.e) := by
  have h : Fast (fun i : (Sample s d H) => 2 ^ i.D.scheme.e) := by
    refine fields.mono fun i => ?_
    have h := (BoundaryScale.base_lower i.D i.z i.payload i.r).trans (BoundaryScale.lower ..)
    have := Nat.zero_le (2 ^ i.r)
    unfold data
    omega
  exact (h.add (constant H)).mono (fun i => i.q.growth.outer)

private theorem stations : Fast (fun i : (Sample s d H) => 2 ^ i.q.pack.k) := by
  refine ((constant (2 ^ 1)).exp_add copies).mono fun i => ?_
  rw [← add_assoc]
  exact Nat.pow_le_pow_right (by decide) i.q.growth.stations

private theorem labels : Fast (fun i : (Sample s d H) => i.q.pack.ℓ + i.q.next.scheme.ℓ + i.q.next.count) := by
  have a : Fast (fun i : (Sample s d H) => (inside i.D s i.z).scheme.ℓ + i.core.ℓ) := by
    refine old.mono fun i => ?_
    change _ ≤ base i.core i.r i.z i.payload + (inside i.D s i.z).scheme.ℓ + i.core.ℓ + _
    omega
  have b := (oldBase (s := s) (d := d) (H := H)).pow H
  refine ((((constant H).mul a).add b).add b).mono fun i => ?_
  rw [add_comm i.q.pack.ℓ]
  exact Nat.add_le_add i.q.growth.labels i.q.growth.counters

theorem controls : Fast (fun i : (Sample s d H) => i.measure.short) := by
  have h : Fast (fun i : (Sample s d H) => 2 ^ i.q.next.scheme.d) :=
    (constant (2 ^ H)).mono fun i => Nat.pow_le_pow_right (by decide) i.q.growth.degree
  have n : Fast (fun i : (Sample s d H) => 2 ^ i.measure.n) := stations.exp_add ((constant (2 ^ 1)).exp_add spans)
  have c : Fast (fun i : (Sample s d H) => Install.localCost (2 ^ i.measure.d + (2 + i.measure.d + i.measure.l))) := by
    refine (constant (Install.localCost (2 ^ H + (2 + H + extra s)))).mono fun i => ?_
    have e := i.q.growth.degree
    change Install.localCost (2 ^ i.q.next.scheme.d + (2 + i.q.next.scheme.d + extra s)) ≤ _
    unfold Install.localCost
    gcongr
  exact (((((exterior.fast.add labels).add h).add n).add (constant (2 ^ extra s))).add c)

theorem addresses : Slow (fun i : (Sample s d H) => i.measure.long) := by
  have a : Slow (fun i : (Sample s d H) => i.p.w + i.p.w ^ i.p.power) :=
    high.mono fun i => by unfold slow BoundaryScale.long; omega
  have b : Slow (fun i : (Sample s d H) => i.measure.m) := by
    refine high.mono fun i => ?_
    have h := i.q.growth.upper
    change i.q.next.scheme.m ≤ i.D.scheme.m + s.n * i.r + s.K at h
    change i.q.next.scheme.m ≤ _
    have h₁ := i.h.address
    have h₂ := i.h.height
    have h₃ := i.h.room
    have h₄ := Nat.zero_le (i.p.w ^ i.p.power)
    unfold slow BoundaryScale.long BoundaryScale.short BoundaryScale.metadata BoundaryScale.base
    have h₅ := Nat.zero_le (2 ^ i.D.scheme.e)
    omega
  refine (((controls.slow.add b).add (b.add (constant (extra s)).slow)).add a).mono fun i => ?_
  unfold Restore.Measure.long
  rw [add_assoc _ i.measure.c.w]
  exact le_rfl

end Sample
end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Sample
open Assembly BatchDescent.Phase
variable {s : Plan} {d H : ℕ}

private theorem addr : Slow (fun i : (Sample s d H) => 100 + i.p.w + i.p.w ^ i.p.power + i.p.W + short i.core i.r i.z i.payload) := by
  refine (high.add old.slow).mono fun i => ?_
  unfold slow BoundaryScale.long BoundaryScale.short
  omega

private theorem volume : Fast (fun i : (Sample s d H) => short i.core i.r i.z i.payload + i.p.W) := by
  refine (old.add body).mono fun i => ?_
  unfold fast BoundaryScale.short
  omega

private theorem ports : Outer (fun i : (Sample s d H) => 100 + i.payload + i.p.W) :=
  Poly.of_le two fun i => by unfold outer BoundaryScale.outer; omega

private theorem hosts (i : (Sample s d H)) :
    2 ^ i.measure.m ≤ 2 ^ i.D.scheme.m * 2 ^ (s.n * i.r + s.K) ∧
      2 ^ (i.measure.m + i.measure.h) ≤ 2 ^ (i.D.scheme.m + i.D.scheme.h) * 2 ^ (s.n * i.r + s.K) := by
  have ha := i.q.growth.upper
  have hb := i.q.growth.height
  change i.measure.m ≤ i.D.scheme.m + s.n * i.r + s.K at ha
  change i.measure.h + s.n * i.r = i.D.scheme.h at hb
  constructor <;> rw [← pow_add] <;> exact Nat.pow_le_pow_right (by decide) (by omega)

theorem bounds (s : Plan) (d H J : ℕ) :
    ∃ j, ∀ i : Sample s d H,
      5 + (short i.core i.r i.z i.payload) ^ H + i.measure.short ^ J ≤ i.fast ^ j ∧
      size (x := i.x) (y := i.y) i.core i.p i.r i.z i.payload H + i.measure.budget i.x i.y J ≤
        BoundaryScale.cost (x := i.x) (y := i.y) i.D i.z i.payload i.r i.p j := by
  let g := copies (s := s) (d := d) (H := H)
  have c := controls (s := s) (d := d) (H := H)
  obtain ⟨a, ha⟩ := ((addr.pow H).add (g.slow.mul (addresses.pow J))).bound
  obtain ⟨b, hb⟩ := ((volume.pow H).add (g.mul (c.pow J))).bound
  obtain ⟨l, hl⟩ := (((ports (s := s) (d := d) (H := H)).pow H).add (exterior.pow J)).bound
  obtain ⟨k, hk⟩ := (((constant 5).add (old.pow H)).add (c.pow J)).bound
  let j := a + b + l + k
  refine ⟨j, fun i => ?_⟩
  have rr {X Y t : ℕ} (h : 2 ≤ Y) (f : X ≤ Y ^ t) (ht : t ≤ j) : X ≤ Y ^ j :=
    f.trans (Nat.pow_le_pow_right (by omega) ht)
  refine ⟨rr i.two_fast (hk i) (by unfold j; omega), ?_⟩
  have x := Nat.mul_le_mul_left (2 ^ i.D.scheme.m) (rr i.two_slow (ha i) (by unfold j; omega))
  have y := Nat.mul_le_mul_left (2 ^ (i.D.scheme.m + i.D.scheme.h)) (rr i.two_fast (hb i) (by unfold j; omega))
  have z := Nat.mul_le_mul_left (wd i.x + wd i.y) (rr i.two (hl i) (by unfold j; omega))
  have m := Nat.mul_le_mul_right (i.measure.long ^ J) i.hosts.1
  have b := Nat.mul_le_mul_right (i.measure.short ^ J) i.hosts.2
  rw [mul_add, ← mul_assoc] at x y
  rw [mul_add] at z
  change 2 ^ i.D.scheme.m * (100 + i.p.w + i.p.w ^ i.p.power + i.p.W + short i.core i.r i.z i.payload) ^ H +
    2 ^ (i.D.scheme.m + i.D.scheme.h) * (short i.core i.r i.z i.payload + i.p.W) ^ H +
    (wd i.x + wd i.y) * (100 + i.payload + i.p.W) ^ H + _ ≤
    2 ^ i.D.scheme.m * i.slow ^ j + 2 ^ (i.D.scheme.m + i.D.scheme.h) * i.fast ^ j + (wd i.x + wd i.y) * i.outer ^ j
  unfold Restore.Measure.budget
  omega

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction.Sample
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
open Assembly
open scoped Classical

theorem restarts {k : Type} [Field k] {s : Plan} (hs : s.Fits)
    (q : Block k s.c 3 s.b s.n s.e s.K s.ρ s.loss) (d : ℕ) : ∃ K, 0 < K ∧ Restarts k s d K := by
  obtain ⟨a, ha⟩ := admission d
  obtain ⟨H, _, red⟩ := reduce hs q d
  obtain ⟨J, hJ⟩ := Recovery.run
  obtain ⟨b, hb⟩ := Sample.bounds s d H J
  obtain ⟨c, hc⟩ := restored_labels s hs d H
  let K := a + b + c + BoundaryScale.charge d * H + H + s.K + s.M + s.d + s.p + 2 * extra s + 15
  refine ⟨K, by unfold K; omega, ?_⟩
  intro F _ _ _ x y D T L z payload p r h
  have hz : 0 < s.b * z := Nat.mul_pos q.unit h.unit
  have hT : 0 < T := (Nat.mul_pos hz (pow_pos (show 0 < s.D by have := s.two hs; omega) _)).trans_le h.lower
  have hL := zero_le_one.trans h.positive
  obtain ⟨hfour, hsmall, hupper⟩ := h.pass (H := H) (by unfold K; omega)
  let A := border D s z
  obtain ⟨v⟩ := red F (x := x) (y := y) A T L z payload p r
    h.positive h.unit h.lower h.upper h.height h.room h.slack h.degree rfl h.single h.alphabet hfour hsmall hupper
  obtain ⟨hpos, hdeg, hprice⟩ := v.address (l := extra s) h (by unfold K; omega)
  obtain ⟨E, he, endStage⟩ := hJ x y v.pack payload hs h.unit h.upper hL p hpos hdeg hprice
  let X := Recovery.restored x y v.pack payload hs h.unit h.upper hL
  let Y := Recovery.measure v.pack s T payload p
  let B := BoundaryScale.short D z payload r p
  let S := BoundaryScale.cost (x := x) (y := y) D z payload r p
  let M := short A r z payload
  let menu := insert (admitLabel D) (v.keys ∪ E)
  let i : Sample s d H := ⟨F, x, y, D, T, L, z, payload, p, r, K, h, v⟩
  have raised {j : ℕ} (hj : j ≤ K) : B ^ j ≤ B ^ K :=
    Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le i.two_fast) hj
  have h₁ := ha D s z payload x y p r h.degree (by have := h.address; omega)
  have h₂ := hb i
  have u₁ : 3 + 2 * D.scheme.ℓ ≤ B ^ K := h₁.1.trans (raised (by unfold K; omega))
  have u₂ : 5 + M ^ H + Y.short ^ J ≤ B ^ K := h₂.1.trans (raised (by unfold K; omega))
  have few : menu.card ≤ B ^ K := by
    have hs := Finset.card_insert_le (admitLabel D) (v.keys ∪ E)
    have hu := Finset.card_union_le v.keys E
    have hv : v.keys.card ≤ M ^ H := v.few
    unfold menu
    omega
  have f := (admit_transfer (x := x) (y := y) (payload := payload) hs hz h.positive hT h.single).widen
    (L' := ↑menu) u₁ (Set.singleton_subset_iff.mpr (Finset.mem_insert_self ..))
  have g := v.transfer.widen (L' := ↑menu) (show M ^ H ≤ B ^ K by omega)
    (fun _ ht => Finset.mem_insert_of_mem (Finset.mem_union_left _ ht))
  have e := endStage (C := ↑menu) (show 3 ≤ B ^ K by omega)
    (fun _ ht => Finset.mem_insert_of_mem (Finset.mem_union_right _ ht))
    (show Y.short ^ J ≤ B ^ K by omega)
  have cost : S a + S b ≤ S K :=
    BoundaryScale.plus.trans (BoundaryScale.increasing (by unfold K; omega))
  have net := (f.comp (g.comp e)).mono ((Nat.add_le_add h₁.2 h₂.2).trans cost)
  have st := Recovery.stable x y v.pack payload hs h.unit h.upper hL
  have low : D.scheme.m ≤ v.next.scheme.m := v.growth.lower
  have high : v.next.scheme.m ≤ D.scheme.m + s.n * r + s.K := v.growth.upper
  have height : v.next.scheme.h + s.n * r = D.scheme.h := v.growth.height
  refine ⟨⟨X, st.1, st.2, low.trans (Nat.le_add_right ..), ?_, height, le_rfl, rfl, rfl, ?_, ?_, menu, few, net⟩⟩
  · change v.next.scheme.m + extra s + v.next.scheme.h ≤ _
    unfold K
    omega
  · change v.next.scheme.h + (s.d + s.p + Nat.clog 2 T) ≤ v.next.scheme.h + s.d + s.p + Nat.clog 2 T
    omega
  · refine (hc v h).trans ?_
    have hk : c ≤ K := by unfold K; omega
    exact Nat.add_le_add (Nat.mul_le_mul_right _ hk)
      (Nat.pow_le_pow_right ((by decide : 0 < 2).trans_le (BoundaryScale.two ..)) hk)

end OAI.LinearAlgebra.MatrixExponent.Rounds.Contraction
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Finset Transcript Install Classical Processor Label

variable {F V : Type} [Field F] [Fintype V] {a b c : Wire} {w u s : ℕ}

private theorem batch_tape (hw : 64 ≤ w) (L : Finset (Table F))
    (hL : L.card ≤ 2 ^ (w / 4)) (ht : ∀ T ∈ L, arity T ≤ w / 4)
    (T : V → Table F) (hs : ∑ v, (1 + arity (T v)) ≤ s) (hs' : s ≤ 2 ^ (2 * w - 1))
    (hu : 3 ≤ u) (ha : 2 * 2 ^ (2 * w) * (4 * w) ≤ u)
    (hvalid : ∀ v, T v ∉ L → arity (T v) ≤ u ∧ (arity (T v) ≤ 3 ∨ T v ∈ Allowed F w))
    (r : ∀ v, slots (args (T v)) → slots (.pair (.pair a b) c))
    (htape : wd a + wd b + wd c ≤ s) :
    ∃ n, Wide F u (Allowed F w) a b
      (value (fun v => args (T v)) (fun v => applyTable (T v)) r) n ∧ n ≤ 10 ^ 8 * (s + w * 2 ^ w) := by
  let d := Wire.pair (.pair a b) c
  let J := Option {v // T v ∉ L}
  let A : J → Wire := fun i => i.elim d fun v => args (T v)
  let f (x : Val d) (v : V) := applyTable (T v) (project (r v) x)
  let k : (i : J) → Val (A i) → F
    | none, x => ∏ v : {v // T v ∈ L}, f x v
    | some v, x => applyTable (T v) x
  let read : (i : J) → slots (A i) → slots d
    | none => id
    | some v => r v
  let N := 4 * s + 440000 * (s + w * 2 ^ w)
  let cost : J → ℕ := fun i => i.elim N fun v => 9 * (1 + arity (T v))
  have ready (i : J) : ∃ t ≤ cost i, Wide F u (Allowed F w) (A i) .unit (fun x _ => k i x) t := by
    cases i with
    | some v => exact bend hu _ (hvalid v v.property).1 (hvalid v v.property).2
    | none =>
      obtain ⟨n, hn, hk⟩ := tape T L hw hu ha hL ht hs hs' r d (Equiv.refl _)
      rw [card_slots] at hn
      exact ⟨n, hn.trans (Nat.add_le_add_right (Nat.mul_le_mul_left 4 htape) _),
        hk.mono le_rfl sort_allowed⟩
  obtain ⟨n, hn, h⟩ := wide A k cost read hu ready
  refine ⟨n, ?_, ?_⟩
  · convert h using 1
    funext x y
    apply sum_congr rfl
    intro z _
    rw [Fintype.prod_option]
    have hp : project (a := d) id ((x, y), z) = ((x, y), z) := (bits d).symm_apply_apply _
    change (∏ v, f ((x, y), z) v) =
      (∏ v : {v // T v ∈ L}, f (project id ((x, y), z)) v) * ∏ v : {v // T v ∉ L}, f ((x, y), z) v
    rw [hp]
    exact (Fintype.prod_subtype_mul_prod_subtype (fun v => T v ∈ L) _).symm
  · have hc := Fintype.sum_subtype_add_sum_subtype (fun v => T v ∈ L) (fun v => 1 + arity (T v))
    have hc' : (∑ v : {v // T v ∉ L}, (1 + arity (T v))) ≤ s := (Nat.le_add_left _ _).trans (hc.le.trans hs)
    rw [Fintype.sum_option] at hn
    change n ≤ 8 * (wd a + wd b + wd c) + 9 * (N + ∑ v : {v // T v ∉ L}, 9 * (1 + arity (T v))) at hn
    rw [← mul_sum] at hn
    unfold N at hn
    omega

theorem batch_labels {k : Val a → Val b → F}
    (hw : 64 ≤ w) (L : Finset (Table F)) (hL : L.card ≤ 2 ^ (w / 4)) (ht : ∀ T ∈ L, arity T ≤ w / 4)
    (h : Wide F u (Allowed F w ∪ (L : Set (Table F))) a b k s) (hs : s ≤ 2 ^ (2 * w - 1)) :
    ∃ v n, Wide F v (Allowed F w) a b k n ∧ n ≤ 10 ^ 8 * (s + w * 2 ^ w) := by
  obtain ⟨G, rfl, hG, hcost⟩ := h.diagram
  let v := max (max u 3) (2 * 2 ^ (2 * w) * (4 * w))
  let c := word (Fintype.card G.E)
  let e : G.E ≃ slots (word (Fintype.card G.E)) := Fintype.equivOfCardEq (by simp)
  let read (i : G.V) : slots (args (G.table i)) → slots (.pair (.pair a b) c) := Sum.elim
    (fun j => Sum.elim (fun t => .inl (.inl t)) (fun t => .inr (e t)) (G.src ⟨i, j⟩))
    (fun j => Sum.elim (fun t => .inl (.inr t)) (fun t => .inr (e t)) (G.dst ⟨i, j⟩))
  have hvalid (i : G.V) (hi : G.table i ∉ L) :
      arity (G.table i) ≤ v ∧ (arity (G.table i) ≤ 3 ∨ G.table i ∈ Allowed F w) :=
    ⟨(hG i).1.trans (by unfold v; omega), (hG i).2.imp_right (fun t => t.resolve_right hi)⟩
  have hsize : wd a + wd b + wd c ≤ s := by
    rw [← hcost, Diagram.cost_eq, show wd c = Fintype.card G.E from wd_word _]
    omega
  obtain ⟨n, hn, hb⟩ := batch_tape (u := v) hw L hL ht G.table hcost.le hs (by unfold v; omega)
    (le_max_right _ _) hvalid read hsize
  refine ⟨v, n, ?_, hb⟩
  convert hn using 1
  funext x y
  let f := (bits c).trans (e.symm.arrowCongr (Equiv.refl Bool))
  symm
  unfold value Diagram.eval
  refine @Fintype.sum_equiv (Val c) (G.E → Bool) F (valFintype c) _ _ f _ _ ?_
  intro z
  apply prod_congr rfl
  intro i _
  apply congrArg₂ (G.table i).2.2
  · apply congrArg (bits (G.table i).1).symm
    funext j
    change bits (.pair (.pair a b) c) ((x, y), z) (read i (.inl j)) = _
    unfold read
    cases he : G.src ⟨i, j⟩ <;> simp only [Sum.elim_inl, he, Sum.elim_inr] <;> rfl
  · apply congrArg (bits (G.table i).2.1).symm
    funext j
    change bits (.pair (.pair a b) c) ((x, y), z) (read i (.inr j)) = _
    unfold read
    cases he : G.dst ⟨i, j⟩ <;> simp only [Sum.elim_inr, he, Sum.elim_inl] <;> rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Recipe
open Filter

variable {F : Type} [Field F] (P : Recipe F)

theorem reserve_height (R J : ℕ) : P.blocks (R + J) J = P.blocks R J + J ^ 2 := by
  unfold blocks
  ring

theorem reserve_width (R J : ℕ) :
    P.blocks (R + J) J ≤ (R + 1 + P.n * (P.H + 5)) * J ^ 2 := by
  unfold blocks group
  have := Nat.mul_le_mul_left R (show J ≤ J ^ 2 by nlinarith)
  nlinarith only [this]

theorem reserve_parameters (R Q V B J : ℕ) (hB : 5 + Q + P.b + V ≤ B)
    {κ : ℝ} (hk : 0 < κ) :
    ∀ᶠ w : ℕ in atTop, ∃ j z : ℕ, J ≤ j ∧ 1 ≤ j ∧ 2 ^ (B * j) ≤ w ∧ w ≤ 2 ^ (2 * B * j) ∧
      0 < z ∧ 2 ^ (V * j) ∣ z ∧ 16 * (2 ^ (Q * j) * P.b ^ j) * z ≤ w ∧ w ≤ 32 * (2 ^ (Q * j) * P.b ^ j) * z ∧
      0 < P.batch (R + j) j z ∧ (P.batch (R + j) j z : ℝ) ≤ ((2 : ℝ) ^ w : ℝ) ^ κ := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (replication (half_pos hk) 1)
  filter_upwards [P.parameters R Q V B (max J N) hB (half_pos hk)] with w hw
  obtain ⟨j, z, hj, hj', hl, hu, hz, hv, hn, he, hs, hp⟩ := hw
  have hh : 2 ^ j ≤ w := (Nat.pow_le_pow_right (by decide)
    (Nat.le_mul_of_pos_left _ (by omega : 0 < B))).trans hl
  have ht := hN j (by omega) w hh
  have hsize : P.batch (R + j) j z = 2 ^ (j ^ 2) * P.batch R j z := by
    unfold batch
    rw [P.reserve_height, pow_add]
    ring
  refine ⟨j, z, by omega, hj', hl, hu, hz, hv, hn, he, ?_, ?_⟩
  · rw [hsize]; positivity
  · rw [hsize, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
    rw [one_mul] at ht
    refine (mul_le_mul ht hp (by positivity) (by positivity)).trans_eq ?_
    rw [← Real.rpow_add (by positivity), add_halves]

theorem reserve_limits (R Q B : ℕ) (hB : 6 + Q ≤ B) :
    ∀ᶠ j : ℕ in atTop, ∀ z w : ℕ, 2 ^ (B * j) ≤ w → w ≤ 2 ^ (2 * B * j) →
      16 * (2 ^ (Q * j) * P.b ^ j) * z ≤ w → w ≤ 32 * (2 ^ (Q * j) * P.b ^ j) * z →
      let h := P.blocks (R + j) j
      let p := P.b ^ j * z
      h + 4 ≤ p ∧ 2 * 2 ^ (h + 2) * (h + 1 + p + 2) ≤ min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)) := by
  filter_upwards [eventually_ge_atTop 1, Exterior.limits (R + 1 + P.n * (P.H + 5)) B]
    with j hj ht z w hl hu hlo hup
  apply ht _ _ w (P.reserve_width R j) _ _ hu
  · have hd : 32 * 2 ^ (Q * j) * 2 ^ j ≤ 32 * 2 ^ (Q * j) * (P.b ^ j * z) := calc
      _ = 2 ^ (5 + Q * j + j) := by simp [pow_add]
      _ ≤ 2 ^ (B * j) := Nat.pow_le_pow_right (by decide) (by nlinarith)
      _ ≤ w := hl
      _ ≤ _ := by simpa [mul_assoc] using hup
    exact Nat.le_of_mul_le_mul_left hd (by positivity)
  · exact (Nat.le_mul_of_pos_left _ (by positivity : 0 < 16 * 2 ^ (Q * j))).trans
      (by simpa [mul_assoc] using hlo)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Recipe
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Coloring Assembly Transcript PackRows Classical

variable {F Z : Type} [Field F] [Fintype Z] {D : Dimensions} {S : Scheme F}
  {x y : Wire} {w j cap u v : ℕ} {A : Format}

omit [Field F] in
private theorem decisions_width (h : D.FitsControls S Z w j cap u v) :
    Fintype.card (D.Decisions S) ≤ 10 * 2 ^ j * (1 + w) := by
  have hb : Fintype.card (D.BinOutput S) ≤ 2 * w := by
    have := h.short
    have := h.upper
    omega
  have hc : D.a + 2 + D.e ≤ 8 * w := by have := h.head; have := h.names; omega
  have hd : D.K * (2 * D.v) ≤ 2 ^ j := (Nat.le_add_left _ _).trans h.slots
  have hK : D.K ≤ 2 ^ j := (Nat.le_mul_of_pos_right _ (by positivity)).trans hd
  change Fintype.card ((Fin D.K × D.BinOutput S) ⊕
    (D.Addr × (slots (word (D.a + 2)) ⊕ Fin D.e))) ≤ _
  rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    show Fintype.card (D.Addr × (slots (word (D.a + 2)) ⊕ Fin D.e)) =
      (D.K * (2 * D.v)) * (D.a + 2 + D.e) by simp; omega]
  exact (Nat.add_le_add (Nat.mul_le_mul hK hb) (Nat.mul_le_mul hd hc)).trans (by ring_nf; omega)

namespace View
variable (V : View D S x y A Z)

private theorem controls (h : D.FitsControls S Z w j cap u v) :
    ∃ f : ((form A D x y).pins ⊕ D.Decisions S → Bool) → F,
      WideWeight F cap (Allowed F w) f
        (10 ^ 16 * (Fintype.card ((form A D x y).pins ⊕ D.Decisions S) + 2 ^ j * (1 + w))) ∧
      ∀ (G : Diagram F x y) (t : Assignment D S G) (ht : t.Fits) (a : (form A D x y).obj),
        V.Valid t ht a.1 → ∀ z, f (Sum.elim ((form A D x y).code a) z) =
          if V.display t ht h.code a.1 = z then 1 else 0 := by
  let lift : A.pins ⊕ Bool → ((form A D x y).pins ⊕ D.Decisions S) ⊕ Bool :=
    Sum.map (fun i => .inl (.inl i)) id
  let dst : D.Decisions S → ((form A D x y).pins ⊕ D.Decisions S) ⊕ Bool := fun i => .inl (.inr i)
  obtain ⟨f, hf, he⟩ := D.controls_net S h (lift ∘ V.rows)
    (fun i j => lift ∘ V.long i j) (fun i => lift ∘ V.short i) dst V.code V.user
  refine ⟨f, fun a i => ?_, fun G t ht a ha z => ?_⟩
  · obtain ⟨n, hn, hnet⟩ := hf a i
    exact ⟨n, hn, hnet.mono le_rfl sort_allowed⟩
  · let x' := Sum.elim ((form A D x y).code a) z
    have taps {Y : Type} (g : Y → A.pins ⊕ Bool) :
        Sum.elim x' id ∘ lift ∘ g = Sum.elim (A.code a.1) id ∘ g := by
      funext b
      simp only [Function.comp_apply]
      cases g b <;> rfl
    have eq := he x' t.inventory ht.position ht.reserve (fun i => by
      rw [taps]; exact V.lengths t ht ha i)
    simp only [taps, ← ha.rows, Equiv.symm_apply_apply] at eq
    refine eq.trans ?_
    congr 1
    exact propext eq_comm

theorem evaluate (hc : D.FitsControls S Z w j cap u v) (hr : D.FitsScreen S x y w j cap) :
    ∃ f : ((form A D x y).pins → Bool) → F,
      WideWeight F cap (Allowed F w) f (10 ^ 20 * ((form A D x y).width + 2 ^ j * (1 + w))) ∧
      ∀ (G : Diagram F x y) (t : Assignment D S G) (ht : t.Fits) (a : (form A D x y).obj),
        V.Valid t ht a.1 → f ((form A D x y).code a) = t.state.diagram.eval a.2.1 a.2.2 := by
  obtain ⟨k, hk, ek⟩ := V.controls hc
  obtain ⟨f, hf, ef⟩ := V.screen.run hr
  obtain ⟨g, hg, eg⟩ := hide_unique hc.gates hk hf
  refine ⟨g, fun a i => ?_, fun G t ht a ha => ?_⟩
  · obtain ⟨n, hn, hn'⟩ := hg a i
    refine ⟨n, ?_, hn'⟩
    have ht := decisions_width hc
    rw [mul_assoc] at ht
    rw [show Fintype.card ((form A D x y).pins ⊕ D.Decisions S) =
      Fintype.card (form A D x y).pins + Fintype.card (D.Decisions S) from Fintype.card_sum] at hn
    unfold Format.width
    omega
  · rw [eg _ _ (ek G t ht a ha), ef _ _ _ _ (V.flags t ht hc.code a ha), V.supplied]
    exact t.post.toPresentation.eval ..

end View

universe v

theorem terminal (X : Snapshot.{v} F (copies x D.copies) (copies y D.copies)) (V : View D S x y X.port Z)
    (hc : D.FitsControls S Z w j cap u v) (hr : D.FitsScreen S x y w j cap)
    (hs : ∀ i a b, ∃ (G : Diagram F x y) (t : Assignment D S G) (hw : t.Fits),
      X.eval i a b = t.state.diagram.eval a b ∧ V.Valid t hw (X.encode i a b)) :
    Finishes F cap (Allowed F w) X.public (10 ^ 20 * (X.public.port.width + 2 ^ j * (1 + w))) := by
  obtain ⟨f, hf, he⟩ := V.evaluate hc hr
  refine ⟨fun a => f (X.public.port.code a), ?_, fun i a b => ?_⟩
  · intro a b i j
    obtain ⟨m, hm, H⟩ := hf a i
    refine ⟨m, hm, ?_⟩
    have H' := H.post (rewire_reindex (a := b) (b := .unit) j)
    simp only [view_apply, Equiv.apply_symm_apply]
    exact H'
  · obtain ⟨G, t, hw, hv, hk⟩ := hs i a b
    exact (he G t hw (X.encode i a b, a, b) hk).trans hv.symm

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
open Assembly Coloring PackRows

variable {F Z : Type} [Fintype Z] (D : Dimensions) (S : Scheme F)

def shortWidth (c : ℕ) : ℕ :=
  D.v * (1 + c) + (4 * D.v * D.u) ^ 2 +
    2 * D.v * (2 ^ S.h * (1 + S.ℓ + 2 * D.u ^ 2) + 2 * D.v + (D.r + 2) + 1 + D.q * (1 + D.h))

theorem controls_card : Fintype.card (BinKey D.v Z) + Fintype.card (D.BinOutput S) =
    D.shortWidth S (Fintype.card Z) := by
  simp only [shortWidth, Fintype.card_prod, Fintype.card_sum, Fintype.card_option, Fintype.card_fin,
    Fintype.card_unit, card_slots, wd_word]
  ring

theorem shortWidth_le {c t : ℕ} (hc : c ≤ t) (hb : 2 ^ S.h ≤ t) (he : S.ℓ ≤ t)
    (hr : D.r ≤ t) (hh : D.h ≤ t) (hq : D.q ≤ t) (hu : D.u ≤ t) (hv : D.v ≤ t) :
    8 * D.shortWidth S c ≤ (100 + t) ^ 8 := by
  unfold shortWidth
  calc
    _ ≤ 8 * (t * (1 + t) + (4 * t * t) ^ 2 + 2 * t * (t * (1 + t + 2 * t ^ 2) + 2 * t + (t + 2) + 1 + t * (1 + t))) := by gcongr
    _ ≤ _ := by ring_nf; omega

private theorem short_bounds (c : ℕ) :
    let k := D.shortWidth S c
    c ≤ k ∧ D.r ≤ k ∧ 4 * D.v ≤ k ∧ (2 * D.v) ^ 2 ≤ k ∧ (4 * D.v * D.u) ^ 2 ≤ k ∧
      2 ^ S.h * (1 + S.ℓ + 2 * D.u ^ 2) ≤ k := by
  let a := 2 ^ S.h * (1 + S.ℓ + 2 * D.u ^ 2)
  let b := a + 2 * D.v + (D.r + 2) + 1 + D.q * (1 + D.h)
  have hv := Nat.two_pow_pos D.r
  have h : b ≤ 2 * D.v * b := Nat.le_mul_of_pos_left _ (by positivity)
  have he : c ≤ D.v * (1 + c) := (Nat.le_add_left ..).trans (Nat.le_mul_of_pos_left _ hv)
  have hu := Nat.le_mul_of_pos_right (4 * D.v) D.upos
  have hp : (2 * D.v) ^ 2 ≤ (4 * D.v * D.u) ^ 2 := Nat.pow_le_pow_left (by omega) _
  have hq : 4 * D.v ≤ (2 * D.v) ^ 2 := by nlinarith only [show 0 < D.v from hv]
  change let k := D.v * (1 + c) + (4 * D.v * D.u) ^ 2 + 2 * D.v * b
    c ≤ k ∧ D.r ≤ k ∧ 4 * D.v ≤ k ∧ (2 * D.v) ^ 2 ≤ k ∧ (4 * D.v * D.u) ^ 2 ≤ k ∧ a ≤ k
  have : a ≤ b ∧ D.r ≤ b := by unfold b; omega
  dsimp only
  omega

def rows (x y : Wire) := 2 ^ S.m * D.PortCount S + 32 * D.K * D.v + (wd x + wd y) * D.n

theorem room {x y : Wire} {w j cap : ℕ} (hw : 64 ≤ w)
    (hj : w ≤ j) (hj' : 4 * j ≤ 5 * w) (hm : 4 * S.m ≤ 5 * w)
    (he : D.e = 2 * w) (ha : D.a = 3 * w)
    (hh : 8 * D.shortWidth S (Fintype.card Z) ≤ w)
    (ht : 16 * (D.q * D.b) * D.z ≤ w) (hext : D.h + 4 ≤ D.b * D.z)
    (hrows : D.rows S x y ≤ 2 ^ j) (hu : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hsmall : 2 * 2 ^ (D.h + 2) * (D.h + 1 + D.b * D.z + 2) ≤ min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2))) :
    FitsControls D S Z w j cap (32 * D.v) (w / (8 * D.v) + 1) ∧ FitsScreen D S x y w j cap := by
  obtain ⟨hz, hr, hv, hv', hmove, htag⟩ := D.short_bounds S (Fintype.card Z)
  have hcap : 2 ^ (w / 2) ≤ cap :=
    (Nat.pow_le_pow_right (by decide) (show w / 2 ≤ 2 * w by omega)).trans <|
      ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans
        (Nat.le_mul_of_pos_right _ (by omega : 0 < 4 * w))).trans hu
  have h3 : 3 ≤ cap := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ w / 2 by omega)
    omega
  have hu' : 16 * (2 * D.u * D.z) ≤ w := by rwa [← D.width, ← mul_assoc]
  have hd : 8 * (D.q * D.recordWidth) ≤ w := by
    calc
      _ ≤ 8 * (D.q * (2 * (D.b * D.z))) := by gcongr; unfold recordWidth; omega
      _ = 16 * (D.q * D.b) * D.z := by ring
      _ ≤ _ := ht
  have ht' : 2 ^ S.m * D.PortCount S + 32 * (D.K * D.v) + (wd x + wd y) * D.n ≤ 2 ^ j := by
    simpa only [rows, mul_assoc] using hrows
  have hr' : D.K * (2 * D.v) = 2 * (D.K * D.v) := by ring
  have hh' := D.controls_card S (Z := Z)
  let x' := w / (8 * D.v) + 1
  have hc : w < 8 * D.v * x' := Nat.lt_mul_div_succ _ (by positivity)
  have hs : 8 * D.v * x' ≤ w + 8 * D.v := by
    unfold x'
    rw [mul_add, mul_one]
    exact Nat.add_le_add_right (Nat.mul_div_le _ _) _
  have lift : 4 * w ≤ 32 * D.v * x' := by nlinarith only [hc]
  have fits : (2 * D.v) ^ 2 + 2 * (2 * D.v * x') < j := by nlinarith only [hs, hv, hv', hh, hj, hw]
  constructor
  · exact ⟨hj, by omega, h3, hu, by omega, by omega, by omega, by omega, by omega,
      by unfold CodeFits; omega, by omega, (by omega : 2 * S.m ≤ 4 * w).trans lift,
      (by omega : D.e ≤ 4 * w).trans lift, fits, by rw [mul_left_comm]; omega⟩
  · refine ⟨⟨hj, by omega, h3, hu, by omega, ?_, ?_, ?_, ?_⟩, by omega, by omega, by omega, by omega,
      by omega, ?_⟩
    · change (4 * D.v * D.u) ^ 2 + 2 * (2 * D.u * D.z) < j
      omega
    · change 2 ^ S.h * (1 + S.ℓ + 2 * D.u ^ 2) + 2 * D.u * D.z < j
      omega
    · change w ≤ D.a + 2 * D.u * D.z + 2
      omega
    · change D.a + 2 * D.u * D.z + 2 ≤ 4 * w
      omega
    · exact (Nat.mul_le_mul_left _ (show D.recordWidth + 1 ≤ D.h + 1 + D.b * D.z + 2 by
        unfold recordWidth; omega)).trans (le_min ((hsmall.trans (min_le_right ..)).trans hcap) hsmall)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
open Assembly PackRows

variable {F : Type} (D : Dimensions) (S : Scheme F) (x y : Wire) (w T : ℕ)

structure Budget : Prop where
  min : 64 ≤ w
  narrow : 16 * (D.q * D.b) * D.z ≤ w
  wide : w ≤ 32 * (D.q * D.b) * D.z
  bins : D.K = 512 * T / (D.v * w) + 1
  host : 2 ^ S.m * (D.PortCount S + 2) * w ≤ T
  exterior : (wd x + wd y) * D.copies ≤ T
  slack : D.v * w ≤ T
  base : 2 ^ w * w ≤ T
  upper : 50000 * T ≤ 2 ^ (5 * w / 4)

def height := max w (Nat.clog 2 (D.rows S x y))

namespace Budget
variable {D S x y w T} (B : D.Budget S x y w T)

include B

private theorem bin_budget : 512 * T ≤ D.K * (D.v * w) ∧ D.K * (D.v * w) ≤ 513 * T := by
  rw [B.bins]
  have hm := B.min
  have hv : 0 < D.v * w := Nat.mul_pos (by positivity) (by omega)
  refine ⟨?_, ?_⟩
  · exact (Nat.lt_mul_div_succ _ hv).le.trans_eq (mul_comm _ _)
  · rw [add_mul, one_mul]
    have := Nat.div_mul_le_self (512 * T) (D.v * w)
    have := B.slack
    omega

theorem fits [Field F] {G : Diagram F x y} (t : Assignment D S G)
    (hl : ∀ i j, t.state.load i j ≤ (D.u * D.z : ℕ)) (hc : t.state.X ≤ T)
    (hr : D.PortCount S + 2 + 2 * 2 ^ S.h ≤ D.v) : t.Fits := by
  apply t.fits hl hr
  have hs : D.u * D.z ≤ w := by
    have h := B.narrow
    rw [D.width] at h
    nlinarith only [h]
  have he : w ≤ 64 * (D.u * D.z) := by
    refine B.wide.trans_eq ?_
    rw [D.width]; ring
  have hk : 8 * T ≤ D.K * D.v * D.u * D.z := by
    have h := B.bin_budget.1.trans (Nat.mul_le_mul_left D.K (Nat.mul_le_mul_left D.v he))
    nlinarith only [h]
  have hh := (Nat.mul_le_mul_left (2 ^ S.m * (D.PortCount S + 2)) hs).trans B.host
  have hv := (Nat.mul_le_mul_left D.v hs).trans B.slack
  exact le_trans (by nlinarith only [hc, hh, hv, B.exterior]) hk

theorem row_count : D.rows S x y * w ≤ 16500 * T := by
  have h₁ := B.host
  have h₂ := B.bin_budget.2
  have h₃ : (wd x + wd y) * D.n * w ≤ 64 * T := by
    calc
      _ ≤ (wd x + wd y) * D.n * (32 * (D.q * D.b) * D.z) := Nat.mul_le_mul_left _ B.wide
      _ = 32 * (wd x + wd y) * (D.n * D.q) * (D.b * D.z) := by ring
      _ = 64 * ((wd x + wd y) * D.copies) := by rw [D.cover]; unfold copies; ring
      _ ≤ _ := Nat.mul_le_mul_left _ B.exterior
  unfold rows
  ring_nf at h₁ h₂ h₃ ⊢
  omega

private theorem height_bounds :
    4 * S.m ≤ 5 * w ∧ 4 * D.height S x y w ≤ 5 * w ∧ 2 ^ (D.height S x y w) * (1 + w) ≤ 100000 * T := by
  let u := D.rows S x y
  have hm := B.min
  have hu : 2 ^ S.m ≤ u := by
    unfold u rows
    have hd : 0 < D.PortCount S := by unfold PortCount; positivity
    have := Nat.le_mul_of_pos_right (2 ^ S.m) hd
    omega
  have hu' : 0 < u := lt_of_lt_of_le (by positivity) hu
  have ht : u ≤ 2 ^ (5 * w / 4) :=
    (Nat.le_mul_of_pos_right _ (by omega : 0 < w)).trans
      (B.row_count.trans ((by omega : 16500 * T ≤ 50000 * T).trans B.upper))
  have hH := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hu.trans ht)
  have hJ := Nat.clog_le_of_le_pow ht
  change 4 * S.m ≤ 5 * w ∧ 4 * max w (Nat.clog 2 u) ≤ 5 * w ∧ _
  refine ⟨by omega, by omega, ?_⟩
  have he : 2 ^ (Nat.clog 2 u) ≤ 2 * u := by
    cases eq : Nat.clog 2 u with
    | zero => simp; omega
    | succ k =>
      have h : 2 ^ k < u := Nat.pow_lt_of_lt_clog (by omega)
      rw [pow_succ']; omega
  have hk : 2 ^ (D.height S x y w) ≤ 2 * u + 2 ^ w := by
    change 2 ^ (max w (Nat.clog 2 u)) ≤ _
    rcases le_total w (Nat.clog 2 u) with ht | ht
    · rw [max_eq_right ht]; exact he.trans (Nat.le_add_right ..)
    · rw [max_eq_left ht]; exact Nat.le_add_left ..
  refine (Nat.mul_le_mul hk (show 1 + w ≤ 2 * w by omega)).trans ?_
  have hr : u * w ≤ 16500 * T := B.row_count
  nlinarith only [hr, B.base]

theorem charge : 2 ^ (D.height S x y w) * (1 + w) ≤ 100000 * T := B.height_bounds.2.2

theorem room {Z : Type} [Fintype Z] {cap : ℕ} (he : D.e = 2 * w) (ha : D.a = 3 * w)
    (hh : 8 * D.shortWidth S (Fintype.card Z) ≤ w) (hext : D.h + 4 ≤ D.b * D.z)
    (hu : 2 * 2 ^ (2 * w) * (4 * w) ≤ cap)
    (hsmall : 2 * 2 ^ (D.h + 2) * (D.h + 1 + D.b * D.z + 2) ≤ Min.min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2))) :
    let j := D.height S x y w
    FitsControls D S Z w j cap (32 * D.v) (w / (8 * D.v) + 1) ∧ FitsScreen D S x y w j cap :=
  D.room S B.min (le_max_left ..) B.height_bounds.2.1 B.height_bounds.1 he ha hh B.narrow hext
    ((Nat.le_pow_clog (by decide) _).trans (Nat.pow_le_pow_right (by decide) (le_max_right ..))) hu hsmall

end Budget
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Dimensions
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {D : Dimensions}
  {M C c e R J w : ℕ}

theorem Transfer.funded (b : Transfer G D M C c e R J w) (Q V B : ℕ)
    (hj : 1 ≤ J) (_hq : c + 2 ≤ Q) (hr : Q + 2 * c + 10 ≤ R) (hv : R + c + 5 ≤ V)
    (hb : 100 * (1 + V + e) ≤ B) (hrsv : R * J ≤ D.h) (hsize : 2 ^ w ≤ M)
    (hwidth : 2 ^ (B * J) ≤ w) (hn : 16 * (D.q * D.b) * D.z ≤ w) (hu : w ≤ 32 * (D.q * D.b) * D.z)
    (fq : D.q = 2 ^ (Q * J)) (fv : 2 * D.v = 2 ^ (V * J)) (fd : D.d ≤ 2 ^ (c * J))
    (T : ℕ) (hT : T = allowance C D.h J (D.b * D.z) M (wd x + wd y))
    (fk : D.K = 512 * T / (D.v * w) + 1) (ht : 10 ^ 38 * T ≤ 2 ^ (5 * w / 4)) :
    D.Budget b.scheme x y w T ∧ D.shortBudget M e J ≤ T ∧ D.longBudget M c R J w ≤ T ∧
      D.PortCount b.scheme + 2 + 2 * 2 ^ b.scheme.h ≤ D.v := by
  let p (a : ℕ) := 2 ^ (a * J)
  have add (a d : ℕ) : p (a + d) = p a * p d := by simp [p, add_mul, pow_add]
  have pos (a : ℕ) : 0 < p a := Nat.two_pow_pos _
  have le (a : ℕ) : 2 ^ a ≤ p a :=
    Nat.pow_le_pow_right (by decide) (Nat.le_mul_of_pos_right _ hj)
  have mono : Monotone p := fun _ _ h => Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ h)
  let N := 2 ^ (D.h - R * J)
  let L := 2 ^ (D.h - J)
  let k := D.b * D.z
  have hJ : J ≤ D.h := (Nat.le_mul_of_pos_left _ (by omega : 0 < R)).trans hrsv
  have sumR : N * p R = 2 ^ D.h := by unfold N p; rw [← pow_add, Nat.sub_add_cancel hrsv]
  have sumJ : L * p 1 = 2 ^ D.h := by unfold L p; rw [one_mul, ← pow_add, Nat.sub_add_cancel hJ]
  have core : L * k * M ≤ T := by
    rw [hT, allowance]
    exact (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have outer : (wd x + wd y) * D.copies ≤ T := by
    rw [hT, allowance, Dimensions.copies, mul_comm (wd x + wd y)]
    exact (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_left _ (by omega))
  have upper : w ≤ p (5 + Q) * k := calc
    _ ≤ 32 * (D.q * D.b) * D.z := hu
    _ = (2 ^ 5 * p Q) * k := by rw [fq]; unfold k p; ring
    _ ≤ _ := by rw [add]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (le 5))
  have stack : p (1 + e) ≤ k := by
    apply Nat.le_of_mul_le_mul_left _ (pos (5 + Q))
    rw [← add]
    exact (mono (by omega : 5 + Q + (1 + e) ≤ B)).trans (hwidth.trans upper)
  have short : D.shortBudget M e J ≤ T := calc
    _ = L * p (1 + e) * M := by
      change M * 2 ^ D.h * p e = _
      rw [add, ← sumJ]; ring
    _ ≤ L * k * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ stack)
    _ ≤ _ := core
  have ports : D.PortCount b.scheme + 2 ≤ 5 * p c := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) b.lanes
    have := pos c
    unfold Dimensions.PortCount p at *
    omega
  have port_exp : D.PortCount b.scheme + 2 ≤ p (3 + c) := by
    rw [add]
    exact ports.trans (Nat.mul_le_mul_right _ ((by decide : 5 ≤ 2 ^ 3).trans (le 3)))
  have hosts : 2 ^ b.scheme.m ≤ M * N * p c := by
    apply Nat.le_of_mul_le_mul_right _ (pos R)
    refine b.hosts.trans_eq ?_
    change M * 2 ^ D.h * p c = _
    rw [← sumR]; ring
  have allocation : N * p c * p (3 + c) * p (5 + Q) ≤ L := by
    apply Nat.le_of_mul_le_mul_right _ (pos 1)
    rw [sumJ, ← sumR]
    simp only [mul_assoc, ← add]
    exact Nat.mul_le_mul_left _ (mono (by omega))
  have paid : (M * N * p c) * p (3 + c) * w ≤ T := calc
    _ ≤ (M * N * p c) * p (3 + c) * (p (5 + Q) * k) := Nat.mul_le_mul_left _ upper
    _ = (N * p c * p (3 + c) * p (5 + Q)) * k * M := by ring
    _ ≤ L * k * M := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ allocation)
    _ ≤ _ := core
  have long : D.longBudget M c R J w ≤ T :=
    (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right _ (pos (3 + c)))).trans paid
  have host : 2 ^ b.scheme.m * (D.PortCount b.scheme + 2) * w ≤ T :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul hosts port_exp)).trans paid
  have base : 2 ^ w * w ≤ T := by
    have h := (Nat.le_mul_of_pos_right M (show 0 < N from Nat.two_pow_pos _)).trans
      (Nat.le_mul_of_pos_right _ (pos c))
    exact (Nat.mul_le_mul_right _ (hsize.trans h)).trans long
  have hv' : D.v ≤ 2 ^ w := calc
    _ ≤ 2 * D.v := by omega
    _ = p V := fv
    _ ≤ p B := mono (by omega)
    _ ≤ w := hwidth
    _ ≤ _ := Nat.lt_two_pow_self.le
  have hmin : 64 ≤ w := (le 6).trans ((mono (by omega : 6 ≤ B)).trans hwidth)
  refine ⟨⟨hmin, hn, hu, fk, host, outer, (Nat.mul_le_mul_right _ hv').trans base, base,
    (Nat.mul_le_mul_right _ (by norm_num : 50000 ≤ 10 ^ 38)).trans ht⟩, short, long, ?_⟩
  have hp := mono (show c ≤ R + c by omega)
  have hk : 2 ^ b.scheme.h ≤ p (R + c) := Nat.pow_le_pow_right (by decide) b.blocks
  have hh : 14 * p (R + c) ≤ 2 * D.v := calc
    _ ≤ p 5 * p (R + c) := Nat.mul_le_mul_right _ ((by decide : 14 ≤ 2 ^ 5).trans (le 5))
    _ ≤ p V := by rw [← add]; exact mono (by omega)
    _ = _ := fv.symm
  omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Transfer
open Assembly Coloring

variable {F : Type} [Field F] {x y : Wire} {G : Diagram F x y} {D : Dimensions}
    {M C c e R J w T : ℕ} (b : Transfer G D M C c e R J w)

private theorem endpoints (budget : D.Budget b.scheme x y w T)
    (hT : T = allowance C D.h J (D.b * D.z) M (wd x + wd y)) (hJ : J ≤ D.h)
    (hu : 2 ^ (c * J) * D.b ≤ D.u) (hv : D.PortCount b.scheme + 2 + 2 * 2 ^ b.scheme.h ≤ D.v) :
    ∀ i a v, ∃ (G : Diagram F x y) (t : Assignment D b.scheme G) (hw : t.Fits),
      b.stop.eval i a v = t.state.diagram.eval a v ∧ b.view.Valid t hw (b.stop.encode i a v) := by
  intro i a v
  obtain ⟨t, hw, hl, hv', hc⟩ := b.correct i a v
  have hx : t.state.X ≤ T := by
    apply Nat.cast_le (α := ℝ) |>.mp
    rw [hT, allowance_value _ _ _ _ _ _ hJ]
    refine hw.trans ?_
    unfold Dimensions.copies
    gcongr
    linarith
  have ht (u j) : t.state.load u j ≤ (D.u * D.z : ℕ) :=
    (hl u j).trans (Nat.cast_le.mpr (Nat.mul_le_mul_right D.z hu))
  exact ⟨G, t, budget.fits t ht hx hv, hv', hc _⟩

theorem build (budget : D.Budget b.scheme x y w T)
    (hT : T = allowance C D.h J (D.b * D.z) M (wd x + wd y)) (hJ : J ≤ D.h)
    (hu : 2 ^ (c * J) * D.b ≤ D.u) (hv : D.PortCount b.scheme + 2 + 2 * 2 ^ b.scheme.h ≤ D.v)
    (hs : D.shortBudget M e J ≤ T) (hl : D.longBudget M c R J w ≤ T)
    (he : D.e = 2 * w) (ha : D.a = 3 * w) (hh : 8 * D.shortWidth b.scheme (Fintype.card b.Z) ≤ w)
    (hext : D.h + 4 ≤ D.b * D.z)
    (hsmall : 2 * 2 ^ (D.h + 2) * (D.h + 1 + D.b * D.z + 2) ≤ min (2 ^ ((Nat.clog 2 w) ^ 3)) (2 ^ (w / 2)))
    (htop : 10 ^ 38 * T ≤ 2 ^ (5 * w / 4)) :
    ∃ u s, Wide F u (Allowed F w) (copies x D.copies) (copies y D.copies)
      (MatrixExponent.power G.eval D.copies) s ∧ s ≤ 10 ^ 35 * T := by
  let cap := max b.scale (2 * 2 ^ (2 * w) * (4 * w))
  let L := Allowed F w ∪ (b.labels : Set (Table F))
  let j := D.height b.scheme x y w
  obtain ⟨hc, hr⟩ := budget.room he ha hh hext (show 2 * 2 ^ (2 * w) * (4 * w) ≤ cap from le_max_right ..) hsmall
  have done := terminal b.stop b.view hc hr (b.endpoints budget hT hJ hu hv)
  have large : Allowed F w ⊆ L := Set.subset_union_left
  have prog := b.transfer.widen (le_max_left b.scale (2 * 2 ^ (2 * w) * (4 * w))) (Set.Subset.refl L)
  obtain ⟨n, hn, net⟩ := prog.public_end hc.gates (done.widen le_rfl large) b.first b.code b.encoded
  have hb := b.cost
  have hex : wd (copies x D.copies) + wd (copies y D.copies) ≤ T := by
    rw [wd_copies, wd_copies, ← mul_add, mul_comm]
    exact budget.exterior
  have width : b.stop.public.port.width = b.stop.port.width +
      (wd (copies x D.copies) + wd (copies y D.copies)) := by
    rw [show b.stop.public.port = b.stop.port.pair (.wire (.pair _ _)) from rfl, Format.width_pair]
    exact congrArg _ (card_slots (.pair _ _))
  have hcost := budget.charge
  rw [width] at hn
  have h₁ : n ≤ 10 ^ 26 * T := by omega
  have h₃ := budget.min
  have hn' : n ≤ 2 ^ (2 * w - 1) := (h₁.trans ((by omega : 10 ^ 26 * T ≤ 10 ^ 38 * T).trans htop)).trans
    (Nat.pow_le_pow_right (by decide) (by omega))
  rw [b.power] at net
  obtain ⟨u, s, hs, hsize⟩ := batch_labels h₃ b.labels b.few b.small net hn'
  have hw := budget.base
  rw [mul_comm (2 ^ w)] at hw
  exact ⟨u, s, hs, by omega⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Transfer
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Filter
variable {F : Type} [Field F]

theorem Recipe.shallow (P : Recipe F) (R : ℕ) :
    ∀ᶠ J : ℕ in atTop, P.blocks (R + J) J ≤ 2 ^ J := by
  filter_upwards [replication (by norm_num : (0 : ℝ) < 1) (R + 1 + P.n * (P.H + 5))] with j hj
  have hb := hj _ le_rfl
  rw [Real.rpow_one] at hb
  have he : (2 : ℕ) ^ ((R + 1 + P.n * (P.H + 5)) * j ^ 2) ≤ 2 ^ (2 ^ j) := by exact_mod_cast hb
  exact (P.reserve_width R j).trans ((Nat.pow_le_pow_iff_right (by decide)).mp he)

private theorem bound (e j B : ℕ) (he : 1 ≤ e) (hj : 1 ≤ j) (hB : 100 * e ≤ B) :
    (100 + 2 ^ (e * j)) ^ 8 ≤ 2 ^ (B * j) := by
  have hl := Nat.mul_pos he hj
  have ha : 100 + 2 ^ (e * j) ≤ 2 ^ (7 + e * j) := by
    rw [pow_add]; have := Nat.two_pow_pos (e * j); omega
  calc
    _ ≤ (2 ^ (7 + e * j)) ^ 8 := Nat.pow_le_pow_left ha _
    _ = 2 ^ ((7 + e * j) * 8) := (pow_mul ..).symm
    _ ≤ 2 ^ (B * j) := Nat.pow_le_pow_right (by decide) (by
      have := Nat.mul_le_mul_right j hB
      rw [mul_assoc] at this
      omega)

theorem Transfer.short {x y : Wire} {G : Diagram F x y} {D : Dimensions}
    {M C c e R J w Q V B b : ℕ} (t : Transfer G D M C c e R J w)
    (hj : 1 ≤ J) (hr : Q ≤ R) (hv : R + c + 5 ≤ V) (hb : 100 * (1 + b + V + e) ≤ B)
    (hh : D.h ≤ 2 ^ J) (hb' : D.b = b ^ J) (hq : D.q = 2 ^ (Q * J)) (hrow : D.r ≤ V * J)
    (hw : 2 ^ (B * J) ≤ w) : 8 * D.shortWidth t.scheme (Fintype.card t.Z) ≤ w := by
  let L := 1 + b + V + e
  have pow (n : ℕ) (hn : n ≤ L) : 2 ^ (n * J) ≤ 2 ^ (L * J) :=
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hn)
  have huge := bound L J B (by unfold L; omega) hj hb
  have unit : D.u ≤ 2 ^ (L * J) := by
    calc
      D.u ≤ D.q * D.b := by rw [D.width]; omega
      _ ≤ 2 ^ (Q * J) * (2 ^ b) ^ J := by rw [hq, hb']; gcongr; exact Nat.lt_two_pow_self.le
      _ = 2 ^ ((Q + b) * J) := by rw [add_mul, pow_add, pow_mul 2 b]
      _ ≤ _ := pow (Q + b) (by unfold L; omega)
  have hpow := pow V (by unfold L; omega)
  apply le_trans _ (huge.trans hw)
  apply D.shortWidth_le
  · exact t.bits.trans (pow _ (by unfold L; omega))
  · exact (Nat.pow_le_pow_right (by decide) t.blocks).trans (pow _ (by unfold L; omega))
  · exact t.tag.trans (pow _ (by unfold L; omega))
  · exact hrow.trans ((Nat.lt_two_pow_self.le).trans hpow)
  · exact hh.trans (by simpa using pow 1 (by unfold L; omega))
  · rw [hq]; exact pow _ (by unfold L; omega)
  · exact unit
  · exact (Nat.pow_le_pow_right (by decide) hrow).trans hpow

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Filter

variable {F : Type} [Field F]

private theorem final_cost (B J w C h k M E s : ℕ) (hB : 0 < B) (hw : 1 ≤ w)
    (hu : w ≤ 2 ^ (2 * B * J)) (hJ : J ≤ h) (hs : s ≤ 10 ^ 35 * allowance C h J k M E) :
    (s : ℝ) ≤ (10 ^ 35 * (C + 1) : ℕ) * (2 ^ h * k : ℕ) *
      ((M : ℝ) * (w : ℝ) ^ (-(1 / (2 * B : ℝ))) + E) := by
  have h := Nat.cast_le (α := ℝ) |>.mpr hs
  rw [Nat.cast_mul, allowance_value _ _ _ _ _ _ hJ] at h
  refine h.trans ?_
  push_cast
  rw [mul_comm (M : ℝ), ← mul_assoc, ← mul_assoc]
  gcongr
  exact saving hB hw hu

theorem compilation_of_encoded (h : Encoded F) : Compilation F := by
  obtain ⟨P, C, c, d, hd, h⟩ := h
  let Q := c + 2
  let R := Q + 2 * c + 10
  let V := R + c + 5
  obtain ⟨e, H⟩ := h Q R V le_rfl le_rfl le_rfl
  let B := 100 * (1 + P.b + V + e)
  have hQR : Q ≤ R := by unfold R; omega
  have hVQ : Q ≤ V := by unfold V; omega
  have hB : 5 + Q + P.b + V ≤ B := by unfold B; omega
  have hb : 0 < B := by omega
  obtain ⟨L, hL⟩ := eventually_atTop.mp <| (H B le_rfl).and <|
    (P.reserve_limits R Q B (by omega)).and (P.shallow R)
  refine ⟨10 ^ 35 * (C + 1), 1 / (2 * (B : ℝ)), by positivity, fun κ hk => ?_⟩
  let δ := min κ (1 / 20 : ℝ)
  filter_upwards [P.reserve_parameters R Q V B L hB (show 0 < δ by unfold δ; positivity),
    allowance_small C, eventually_ge_atTop 1] with w hw hall hw'
  obtain ⟨J, z, hL', hJ, hl, hu, hz, hdiv, hlo, hhi, hp, hdim⟩ := hw
  obtain ⟨run, limits, shallow⟩ := hL J hL'
  intro x y k v M net h₀ low high
  obtain ⟨G, rfl, hg, hcard⟩ := net.diagram
  by_cases hG : Nonempty G.V
  swap
  · let _ := not_nonempty_iff.mp hG
    have hv : v = 0 := hcard.symm.trans Fintype.card_of_isEmpty
    obtain ⟨n, hn, hnet⟩ := (net.power 1).includeWide (L := Allowed F w) (le_rfl : 3 ≤ 3)
    have hzero : n = 0 := by simpa [hv] using hn
    refine ⟨1, 3, n, le_rfl, ?_, hnet, ?_⟩
    · rw [Nat.cast_one]
      apply Real.one_le_rpow _ hk.le
      exact_mod_cast Nat.one_le_pow w 2 (by decide)
    · rw [hzero, Nat.cast_zero]
      positivity
  let b := P.blocks (R + J) J
  let T := allowance C b J (P.b ^ J * z) M (wd x + wd y)
  have hq : 0 < Q * J := Nat.mul_pos (by unfold Q; omega) hJ
  have hv : 0 < V * J := Nat.mul_pos (by unfold V; omega) hJ
  have hr : R * J ≤ b := by
    unfold b Recipe.blocks
    exact (Nat.mul_le_mul_right J (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  have hr' : J ≤ b := (Nat.le_mul_of_pos_left _ (by unfold R; omega)).trans hr
  have hh : Q * J ≤ b + 1 := (Nat.mul_le_mul_right _ hQR).trans (hr.trans (Nat.le_succ b))
  let D := P.dimensions w J z (R + J) Q V (2 ^ (d * J)) T hq hv hh hz hdiv
  have hZ : D.z = z := P.dimensions_z ..
  have copies : D.copies = P.batch (R + J) J z := P.dimensions_copies ..
  have hT : T = allowance C D.h J (D.b * D.z) M (wd x + wd y) := by rw [hZ]; rfl
  obtain ⟨a⟩ := run w z T hq hv hh hz hdiv hl hu hlo hhi x y G M hG hg (by omega) low high
  change Transfer G D M C c e R J w at a
  have hn : (D.copies : ℝ) ≤ (2 ^ w : ℕ) ^ δ := by
    simpa only [copies, Nat.cast_pow, Nat.cast_ofNat] using hdim
  have big : 1 ≤ (↑(2 ^ w : ℕ) : ℝ) := by exact_mod_cast Nat.one_le_pow w 2 (by decide)
  have top : 10 ^ 38 * T ≤ 2 ^ (5 * w / 4) := by
    rw [hT]
    exact hall _ _ _ _ _ hr' (by omega) high
      (hn.trans (Real.rpow_le_rpow_of_exponent_le big (min_le_right ..)))
  have hsmall : 8 * D.shortWidth a.scheme (Fintype.card a.Z) ≤ w :=
    a.short hJ hQR (le_rfl : R + c + 5 ≤ V) (le_rfl : 100 * (1 + P.b + V + e) ≤ B) shallow rfl rfl
      (Nat.sub_le ..) hl
  obtain ⟨budget, short, long, room⟩ := a.funded Q V B hJ le_rfl le_rfl le_rfl
    (by unfold B; omega) hr low hl (by rw [hZ]; exact hlo) (by rw [hZ]; exact hhi) rfl
    (P.dimensions_rows ..) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ hd))
    T hT rfl top
  have hunit : 2 ^ (c * J) * D.b ≤ D.u := by
    apply Nat.mul_le_mul_right
    apply Nat.pow_le_pow_right (by decide)
    unfold Q
    rw [add_mul]
    omega
  obtain ⟨hdepth, hsort⟩ := limits z w hl hu hlo hhi
  obtain ⟨u, s, hwide, hcost⟩ := a.build budget hT hr' hunit room short long rfl rfl hsmall
    (by rw [hZ]; exact hdepth) (by rw [hZ]; exact hsort) top
  refine ⟨D.copies, u, s, by rw [copies]; exact hp,
    hn.trans (Real.rpow_le_rpow_of_exponent_le big (min_le_left ..)), hwide, ?_⟩
  rw [hT] at hcost
  exact final_cost B J w C D.h (D.b * D.z) M (wd x + wd y) s hb hw' hu hr' hcost

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

theorem encoded {F : Type} [Field F] [Finite F] (h : ¬ Tagged.Hard F) : Encoded F := by
  let _ := Fintype.ofFinite F
  exact encoded_of_rules h (subroundRule F) (resetRule F)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end
end

section

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Filter

theorem hard (F : Type) [Field F] [Finite F] : Tagged.Hard F :=
  Processor.hard_of_descent (descent fun bad => compilation_of_encoded (encoded bad))

theorem manyList_full (F : Type) [Field F] [Finite F] :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ w : ℕ in atTop, ∀ t m : ℕ,
      1 ≤ t → (t : ℝ) ≤ (2 : ℝ) ^ ((w : ℝ) ^ (1 + η)) → Realizes F w t m →
      (t : ℝ) * listBits w * (w : ℝ) ^ η < m :=
  Tagged.manyList_full (hard F)

theorem manyList (F : Type) [Field F] [Finite F] : ManyList (Realizes F) :=
  Tagged.manyList_of_tag (hard F)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

section

namespace OAI.LinearAlgebra.MatrixExponent.Rectangle

variable {a b c : ℝ}

theorem upper (F : Type*) [Field F] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    exponent F a b c ≤ U a b c := by
  by_cases h : a = 0 ∨ b = 0 ∨ c = 0
  · rw [coordinate_plane F ha hb hc h, U_plane ha hb hc h]
  push Not at h
  obtain ⟨K, _, ⟨alg⟩⟩ := small_field F
  rw [exponent_extension K F ha hb hc]
  exact upper_of_diagonal (support K) (diagonal K)
    (ha.lt_of_ne' h.1) (hb.lt_of_ne' h.2.1) (hc.lt_of_ne' h.2.2)

theorem arithmetic_upper (F : Type*) [Field F] (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    Admissible F a b c (U a b c) := by
  intro ε hε
  have h := lt_add_of_le_of_pos (upper F ha hb hc) hε
  obtain ⟨s, hs, hlt⟩ := exists_lt_of_csInf_lt ⟨_, volume_admissible F ha hb hc⟩ h
  obtain ⟨C, hC, hprog⟩ := hs (U a b c + ε - s) (sub_pos.mpr hlt)
  refine ⟨C, hC, ?_⟩
  simpa only [show s + (U a b c + ε - s) = U a b c + ε by ring] using hprog

theorem flat (F : Type*) [Field F] (ha : 0 < a) (hb : 0 < b) (hc : 0 ≤ c)
    (hc' : c ≤ a * b / (a + b)) : exponent F a b c = a + b := by
  have h : (a + b) * c ≤ a * b := by
    rw [mul_comm]; exact (le_div_iff₀ (add_pos ha hb)).mp hc'
  have hmin : c ≤ min a b := by apply le_min <;> nlinarith
  have hu := upper F ha.le hb.le hc
  simp only [U, ite_eq_left hmin, benchmark, max_eq_right (sub_nonpos.mpr h), zero_pow
    (by decide : 2 ≠ 0), zero_div, add_zero] at hu
  exact le_antisymm hu ((le_max_left _ _).trans (bounds F ha.le hb.le hc).1)

theorem dual_lower (F : Type*) [Field F] (ha : 0 < a) (hb : 0 < b) :
    a * b / (a + b) ≤ dual F a b := by
  have h : 0 ≤ a * b / (a + b) := by positivity
  have h' : a * b / (a + b) ≤ min a b := by
    apply le_min <;> rw [div_le_iff₀ (add_pos ha hb)] <;> nlinarith
  exact le_csSup ⟨min a b, fun _ hc => hc.1.2⟩ ⟨⟨h, h'⟩, flat F ha hb h le_rfl⟩

theorem rigidity (h : ∀ (K : Type) [Field K], Propagation (Prices K))
    (F : Type*) [Field F] : Rigidity F := by
  obtain ⟨K, _, ⟨alg⟩⟩ := small_field F
  rcases rigidity_of_contact (support K) (diagonal K) (h K) with hK | hK
  · left
    intro a b c ha hb hc
    rw [exponent_extension K F ha.le hb.le hc.le]
    exact hK a b c ha hb hc
  · right
    intro a b c ha hb hc hactive
    rw [exponent_extension K F ha.le hb.le hc.le]
    exact hK a b c ha hb hc hactive

theorem prime_specialization {F : Type*} [Field F] {s : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (h : exponent F a b c < s) :
    ∃ (p : ℕ) (_ : Fact p.Prime), exponent (ZMod p) a b c < s := by
  obtain ⟨n, r, hn, hr, hs⟩ := (exponent_lt_iff_rank ha hb hc).mp h
  obtain ⟨K, _, _, hK⟩ := specializeRank hr
  let p := ringChar K
  have : Fact p.Prime := ⟨CharP.char_is_prime K p⟩
  let _ : Algebra (ZMod p) K := ZMod.algebra K p
  refine ⟨p, inferInstance, ?_⟩
  rw [← exponent_extension (ZMod p) K ha hb hc]
  exact exponent_lt_of_rank ha hb hc hn hK hs

theorem of_prime_fields
    (h : ∀ (p : ℕ) [Fact p.Prime], MatrixExponent.omega (ZMod p) = 9 / 4 ∧ Rigidity (ZMod p))
    (F : Type*) [Field F] : MatrixExponent.omega F = 9 / 4 ∧ Rigidity F := by
  have he (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
      exponent F a b c = U a b c := by
    refine le_antisymm (upper F ha.le hb.le hc.le) ?_
    by_contra! hlt
    obtain ⟨p, _, hp⟩ := prime_specialization ha.le hb.le hc.le hlt
    exact hp.ne (positive_shapes (h p).2 (h p).1 ha hb hc)
  have hs := he 1 1 1 zero_lt_one zero_lt_one zero_lt_one
  norm_num [square, U, benchmark] at hs
  exact ⟨hs, Or.inl he⟩

theorem of_finite_fields
    (h : ∀ (K : Type) [Field K] [Finite K], MatrixExponent.omega K = 9 / 4 ∧ Rigidity K)
    (F : Type*) [Field F] : MatrixExponent.omega F = 9 / 4 ∧ Rigidity F :=
  of_prime_fields (fun p _ => h (ZMod p)) F

end OAI.LinearAlgebra.MatrixExponent.Rectangle
end
