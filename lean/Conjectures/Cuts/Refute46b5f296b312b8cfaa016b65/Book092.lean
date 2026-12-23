import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book088
import Conjectures.Cuts.Refute46b5f296b312b8cfaa016b65.Book089
-- SPDX-License-Identifier: Apache-2.0
-- Adapted from OpenAI, openai/math, 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- Modules combined and proof scripts updated for version 4.36.0 and Mathlib.
section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore

open Packing Assembly Assembly.History
variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} (P : Rotor F Y l)
    (S : Setup F x y) (T : Template F) (u Δ t : ℕ) (R : Budget) (a : ℕ)

def gain := 89 * 2 ^ t
def e := Nat.clog 2 (gain t * R.load)
def c := Nat.clog 2 (2 ^ S.discount * (gain t * R.load) * S.U + 1)

abbrev meter := Template.Meter.bounded (c S t R) 1 (1 / (2 : ℝ) ^ S.discount)
abbrev cap := Reset.overhead T.scheme (e t R) + R.tag * (2 ^ S.discount * (gain t * R.load))
abbrev book := Reset.Book.make T.scheme u (e t R) (cap S T t R) T.order {S.U}
abbrev next := T.reset P Δ (degreeBound S T Δ) a (book S T u t R) (meter S t R)
abbrev added (Y : ℕ) := (Post.headerFmt (Reset.Child.width (degreeBound S T Δ) Y T.full) (e t R)
    (Reset.Book.lenBits {S.U})).width + Reset.overhead T.scheme (e t R)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Packing Assembly
open scoped Classical

def tolerance (Δ Y : ℕ) : ℝ := 1 / ((Detour.steps (terminalWidth Δ Y) : ℝ) + 1)

structure Slice (Δ Y l t : ℕ) : Prop where
  enough : 4 * coreBins Δ ≤ Y
  space : Y ^ 2 * l ≤ 2 ^ t
  small : 144 * resetWeight t / (2 : ℝ) ^ t + 4 * (Template.Encodes.margin Δ : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ tolerance Δ Y
  core : 3 ≤ Δ

theorem exists_slice (Δ Y l : ℕ) (he : 4 * coreBins Δ ≤ Y) (hd : 3 ≤ Δ) : ∃ t, Slice Δ Y l t := by
  obtain ⟨t, ht, hs⟩ := small_resetWeight (Template.Encodes.margin Δ) (tolerance Δ Y)
    (by unfold tolerance; positivity) (Nat.clog 2 (Y ^ 2 * l))
  exact ⟨t, he, (Nat.clog_le_iff_le_pow (by decide)).mp ht, hs, hd⟩

variable {F : Type} [Field F] {x y : Wire}

def indices (S : Setup F x y) (r : ℕ) (R : Budget) (Δ : ℕ) :=
  Phase.base S r R + 4 * (Template.Encodes.margin Δ) ^ 2

variable {S : Setup F x y} {T : Template F} {R : Budget}
  {w r u d K Δ Y l t : ℕ} {σ : ℝ} (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)

include h in
omit [Field F] in
private theorem capacity : 0 < (((2 : ℝ) ^ t * (R.load * S.z : ℕ))) := by
  have := h.vpos.trans_le h.load
  positivity

include h in
omit [Field F] in
private theorem normalized (v : ℝ) (hv : v ≤ (R.load * S.z : ℕ)) : v / (((2 : ℝ) ^ t * (R.load * S.z : ℕ))) ≤ 1 / (2 : ℝ) ^ t := by
  rw [div_le_div_iff₀ (capacity h) (by positivity), one_mul, mul_comm v]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

include h in
omit [Field F] in
theorem unit (_s : Slice Δ Y l t) : (u : ℝ) / (((2 : ℝ) ^ t * (R.load * S.z : ℕ))) ≤ 1 / (2 : ℝ) ^ t := normalized h u (Nat.cast_le.mpr h.load)

include h in
theorem slack (_s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state) : (((2 : ℝ) ^ t * (R.load * S.z : ℕ))) * (Fintype.card q.val.G.V * 2 ^ ((T.scheme.h - r)) : ℕ) ≤ σ := by
  have hv : Fintype.card q.val.G.V ≤ 2 ^ T.scheme.m := by
    simpa using Fintype.card_le_of_injective _ q.val.encodes.post.host.injective
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ r by positivity)
  apply le_trans _ h.slack
  push_cast
  rw [mul_assoc, mul_assoc (Fintype.card q.val.G.V : ℝ), ← pow_add, Nat.sub_add_cancel h.group, pow_add]
  gcongr
  · exact_mod_cast hk
  · exact_mod_cast hv

include h in
omit [Field F] in
private theorem limits :
    4 * (Template.Encodes.margin Δ) ^ 2 < 2 ^ (indices S r R Δ) ∧ 6 * 2 ^ T.scheme.h < 2 ^ (indices S r R Δ) ∧ R.load * S.z * 2 ^ S.discount < 2 ^ (indices S r R Δ) := by
  have hbase : 3 + S.h + Nat.clog 2 (1 + S.U) + S.discount + R.load ≤ (indices S r R Δ) := by
    unfold indices Phase.base
    have := Nat.two_pow_pos r
    have := Nat.lt_two_pow_self (n := S.discount)
    omega
  refine ⟨(Nat.le_add_left ..).trans_lt (Nat.lt_two_pow_self (n := (indices S r R Δ))), ?_, ?_⟩
  · calc
      _ < 2 ^ 3 * 2 ^ T.scheme.h := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2 ^ (3 + T.scheme.h) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := h.height; omega)
  · have hz := (Nat.le_of_dvd h.vpos h.divides).trans h.ceiling
    have hz' : S.z ≤ 2 ^ Nat.clog 2 (1 + S.U) :=
      (hz.trans (Nat.le_add_left ..)).trans (Nat.le_pow_clog (by decide) _)
    calc
      _ < 2 ^ R.load * S.z * 2 ^ S.discount := by gcongr; exact h.zpos; exact Nat.lt_two_pow_self
      _ ≤ 2 ^ R.load * 2 ^ Nat.clog 2 (1 + S.U) * 2 ^ S.discount := by gcongr
      _ = 2 ^ (R.load + Nat.clog 2 (1 + S.U) + S.discount) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

include h in
private theorem integer (v : q.val.G.V) (i : Cell T.scheme.h) :
    ∃ n : Coloring.B (indices S r R Δ), q.val.G.load v i * (2 ^ S.discount : ℕ) = n.val := by
  let G := q.val.G
  let c := (v, i)
  have hm : G.mass ≤ S.fringe.cap := by
    have hp := q.property.mass
    have := h.width
    exact_mod_cast (show (G.mass : ℝ) ≤ S.cap by linarith only [hp, h.history, this])
  let z := ∑ j, if G.park j = c then 1 else 0
  have hp : push G.park S.fringe.charge c = (z : ℝ) := by
    simp only [z, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, push]
    rfl
  let n := (G.tetherLoad c + degree G.pair c * u + z) * 2 ^ S.discount + G.past c
  have he : G.load v i * (2 ^ S.discount : ℕ) = (n : ℝ) := by
    rw [HostNet.load, hp, HostNet.rate, ite_eq_left hm]
    change (_ + 1 * (z : ℝ) + (1 / (2 : ℝ) ^ S.discount) * G.past c) * _ = _
    simp only [n, c, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul]
    field_simp
  have hn : n ≤ R.load * S.z * 2 ^ S.discount := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← he, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (q.property.bounded.2.2 v i) (Nat.cast_nonneg _)
  exact ⟨⟨n, hn.trans_lt (limits h).2.2⟩, he⟩

include h s hk in
theorem ok : Template.Encodes.Fits (G := q.val.G) ((T.scheme.h - r)) t Δ (degreeBound S T Δ) (Template.Encodes.margin Δ) (2 ^ S.discount)
    (Nat.clog 2 (T.scheme.h + 1)) (indices S r R Δ) (((2 : ℝ) ^ t * (R.load * S.z : ℕ))) (tolerance Δ Y) where
  corePos := by have := s.core; omega
  full := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  late _ := by
    have he : 2 ^ S.h ≤ 2 * (degreeBound S T Δ) := by
      unfold degreeBound
      have := Nat.two_pow_pos T.scheme.m
      have := Nat.two_pow_pos S.h
      omega
    have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (he.trans (Nat.le_pow_clog (by decide) _))
    have := h.height
    omega
  gap := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hk.trans h.room)
    have := h.group
    omega
  depth := Nat.le_pow_clog (by decide : 1 < 2) _
  integer := integer h q
  denominator := Nat.two_pow_pos _
  width := h.vpos
  margin := by unfold Template.Encodes.margin; have := s.core; positivity
  widthLimit := (limits h).1
  weightLimit := (limits h).2.1
  capacity := capacity h
  bound v i := normalized h _ (by rw [Nat.cast_mul]; exact q.property.bounded.2.2 v i)
  cdeg := q.property.bounded.1
  ndeg := q.property.bounded.2.1
  small := s.small

abbrev poll := q.val.encodes.elected (ok h s hk q) s.enough s.space (unit h s)

theorem fits (P : Rotor F Y l) {c : ℝ} (hc : 1 ≤ c) (cost : (Fintype.card P.E : ℝ) ≤ c * Y * l) :
    (poll h s hk q).Fits P c where
  upper := (ok h s hk q).full
  full := q.property.bounded.2.1
  nonneg := zero_le_one.trans hc
  cost := cost
  small := by
    change (Detour.steps (terminalWidth Δ Y) : ℝ) * tolerance Δ Y ≤ 1
    unfold tolerance
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_add_of_nonneg_right zero_le_one

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore

open Assembly Phase Phase.Case Coloring

variable {F : Type} [Field F] {d : ℕ}

theorem height_short : Short (fun i : (Case F 1 d) => i.height) :=
  levels.rate.short.mono fun i => i.h.height

theorem four_heights (i : (Case F 1 d)) : 4 * i.height ≤ i.m := by
  have ha : i.S.h ≤ i.base := by
    unfold Case.base Phase.base
    have := Nat.zero_le (2 ^ i.r)
    have := Nat.zero_le (2 ^ i.S.discount)
    omega
  have hb := (((i.h.height.trans ha).trans i.base_rate).trans i.rate_short).trans
    ((Nat.le_self_pow i.h.positive.ne' i.short).trans i.h.small)
  have hc := i.h.lower
  unfold Case.height Case.m
  omega

theorem data_short : Short (fun i : (Case F 1 d) => (History.Reset.Tile.data i.T).width) := by
  simpa only [History.Reset.Tile.data, Format.width_pair, Format.width_addr] using
    (Case.bits.add counters : Short (fun i : (Case F 1 d) => _))

theorem application (h m : ℕ) (A : Format) (hh : h ≤ m) :
    Mixing.applyCost h A m ≤
      2 ^ (m + h) * (100 * (1 + h + A.width) ^ 2 + (100 + (h + A.width)) ^ 8) := by
  let M := 2 ^ m
  let H := 2 ^ h
  let a := A.width
  let p := (100 + (h + a)) ^ 8
  have hM : 0 < M := by unfold M; positivity
  have hH : 0 < H := by unfold H; positivity
  have hm : H ≤ M := Nat.pow_le_pow_right (by decide) hh
  change h + Install.localCost h * (H * h) + (Mixing.Data h A m).width + (Perm h).width +
    (Mixing.Data h A m).width + 2 * (Format.vec m (.pair (.vec h A) (Perm h))).width +
    M * (H * p) + 3 * (Mixing.Data h A m).width ≤ _
  simp only [Mixing.Data, Perm, Format.width_vec, Format.width_pair, Format.width_addr, Install.localCost,
    pow_add, pow_one]
  change h + (2 * h + 8 * (H * 2)) * (H * h) + M * (H * a) + H * h + M * (H * a) + 2 * (M * (H * a + H * h)) +
    M * (H * p) + 3 * (M * (H * a)) ≤ M * H * (100 * (1 + h + a) ^ 2 + p)
  have h₁ := Nat.le_mul_of_pos_left (H * h) hM
  have h₂ := Nat.le_mul_of_pos_left (H * h * h) hM
  have h₃ := Nat.mul_le_mul_right (H * h) hm
  have h₄ := Nat.le_mul_of_pos_left h hH
  ring_nf at h₁ h₂ h₃ h₄ ⊢
  omega

theorem apply_bound (d : ℕ) : Cost (fun i : Case F 1 d =>
    Mixing.applyCost i.height (History.Reset.Tile.data i.T) i.m) := by
  let w (i : Case F 1 d) := (History.Reset.Tile.data i.T).width
  have a : Short (fun i : Case F 1 d => 100 * (1 + i.height + w i) ^ 2 + (100 + (i.height + w i)) ^ 8) :=
    ((short_const 100).mul ((((short_const 1).add height_short).add data_short).pow 2)).add
      (((short_const 100).add (height_short.add data_short)).pow 8)
  exact (Mixed.short Case.m a).mono (fun i => application _ _ _ (by have := four_heights i; omega))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Phase Phase.Case Coloring

variable {F : Type} [Field F] {d : ℕ}
variable {g e k s : Case F 1 d → ℕ}

private theorem once (hg : Long g) : Cost (fun i : (Case F 1 d) => 2 ^ i.height * g i) :=
  (Mixed.long Case.m hg).mono fun i : (Case F 1 d) => Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (by have := four_heights i; omega))

private theorem twice (hg : Long g) : Cost (fun i : (Case F 1 d) => 2 ^ i.height * (2 ^ i.height * g i)) := by
  refine (Mixed.long Case.m hg).mono fun i : (Case F 1 d) => ?_
  rw [← mul_assoc, ← pow_add]
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by have := four_heights i; omega))

private theorem precision (hg : Short g) : Short (fun i : (Case F 1 d) => Mixing.precision i.height (g i)) :=
  ((short_const 2).mul (height_short.add hg)).add (short_const 1)

variable (he : Short (fun i : Case F 1 d => 2 ^ (e i))) (hk : Short (fun i : Case F 1 d => 2 ^ (k i))) (hg : Short g)

include he hk hg in
theorem mixer_arity (hs : Short s) :
    Short (fun i : (Case F 1 d) => Mixing.arity (e i) i.height (k i) (s i) (g i)) := by
  have h₁ := (short_const 4).mul (precision hg)
  have h₂ := hs.add (he.mul hg)
  have h₃ := ((short_const 2).add hk.of_exp).add (hk.mul hg)
  refine (h₁.add (h₂.add h₃)).mono fun i : (Case F 1 d) => ?_
  unfold Mixing.arity
  omega

include hk hg in
private theorem row : Phase.Case.Row (fun i : (Case F 1 d) => Mixing.rowCost i.height (k i) (g i)) := by
  let p := precision hg
  let a := height_short (F := F) (d := d)
  let x (j) := short_const (F := F) (b := 1) (d := d) j
  have hcorr : Phase.Case.Row (fun i : (Case F 1 d) => Mixing.corrCost i.height (g i)) :=
    Short.blocks ((((x 1).add hg).add p).add ((((x 2).mul a).add (x 3)).mul
      ((x 1).add ((x 4).mul p))) |>.add (((x 1).add p).add p))
  have small := Long.row (Short.long (hk.mul hg))
  have hp : Phase.Case.Row (fun i : (Case F 1 d) => Mixing.pairCost i.height (k i) (Mixing.precision i.height (g i)) (g i)) := by
    refine (((p.blocks.add small).add (((Short.blocks (p.add hg)).left hk).scale 2))).mono fun i : (Case F 1 d) => ?_
    simp only [Mixing.pairCost, pow_add, mul_assoc]
    exact le_rfl
  have hword := p.add hg
  have last := (Short.blocks (((x 1).add hword).add hword)).left hk
  refine (((hcorr.add (small.scale 4)).add (hp.scale 4)).add last).mono fun i : (Case F 1 d) => ?_
  simp only [Mixing.rowCost, Mixing.wordLength, pow_add, mul_assoc]
  exact le_rfl

include he hk hg in
private theorem test : Cost (fun i : (Case F 1 d) => Mixing.testCost (i.m + e i) (k i + i.height) (g i) i.height) := by
  let M := hosts.add (Short.long he.of_exp)
  let l := (hg.long.add M)
  let c (n) := short_const (F := F) (b := 1) (d := d) n
  have hc : Cost (fun i : (Case F 1 d) => Mixing.collectCost (i.m + e i) (k i + i.height) (g i)) := by
    have a := ((c 3).mul hg).add (((c 100).add hg).pow 5)
    refine ((Short.blocks a).expand he |>.left hk).mono fun i : (Case F 1 d) => ?_
    unfold Mixing.collectCost
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  have hm : Cost (fun i : (Case F 1 d) => Mixing.maskCost (k i + i.height) i.height (g i + (i.m + e i))) := by
    refine (((once l).left hk).add (((twice l).left hk).scale (Install.localCost 1))).mono fun i : (Case F 1 d) => ?_
    unfold Mixing.maskCost
    rw [pow_add]
    exact le_of_eq (by ac_rfl)
  let t := height_short (F := F) (d := d)
  have h₁ := (twice (((long_const 100).add l).pow 5)).left hk
  have h₂ := once (((long_const 100).add (t.long.add (l.add (Short.long (hk.of_exp.add t))))).pow 42)
  refine ((hc.add hm).add (h₁.add h₂)).mono fun i : (Case F 1 d) => ?_
  unfold Mixing.testCost
  rw [mul_add, pow_add]
  exact le_of_eq (by ac_rfl)

include he hk hg in
theorem mixer_cost : Cost (fun i : (Case F 1 d) => Mixing.cost (i.m + e i) i.height (k i) (g i)) :=
  ((row hk hg).expand he).add ((test he hk ((precision hg).add hg)).scale 4)

include he hk hg in
theorem mixer_extract (hs : Short s) :
    Cost (fun i : (Case F 1 d) => Mixing.extractionCost i.m (e i) i.height (k i) (s i) (g i)) := by
  let a := (short_const 1).add (mixer_arity he hk hg hs)
  have hd := Long.row (Short.long (hk.mul hg))
  have h₁ := ((he.long.row.add ((short_const 1).blocks)).mul a)
  have h₂ := ((hd.left he).add (Short.blocks (he.mul hg)))
  have h₃ := Phase.Case.Row.expand (hg.blocks.add hd) he
  refine ((Phase.Case.Row.hosts h₁).add (((Phase.Case.Row.hosts h₂).add (h₃.scale 2)).scale 4)).mono fun i : (Case F 1 d) => ?_
  change _ + 4 * ((Format.vec i.m (.pair (Mixing.Matrix (e i) (k i) (g i))
    (Mixing.Matrix i.height (e i) (g i)))).width + 2 * (Mixing.Rows _ _ _ _).width) ≤ _
  simp only [Mixing.Matrix, Mixing.Rows, Mixing.Input, Mixing.Num, Format.width_vec, Format.width_pair,
    Format.width_addr, mul_one]
  exact le_rfl

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire}

inductive Sequence (F : Type) [Field F] (K : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop
  | one {Δ Δ' d d' b k ρ C} : Phase F Δ Δ' d d' b k ρ C →
      0 < b → 0 < k → k ≤ K → 0 ≤ ρ → 0 ≤ C → 4 + ρ + C ≤ K →
      Sequence F K Δ Δ' d d' b 1 ρ C
  | comp {Δ Δ' Δ'' d d' d'' b b' n n' ρ ρ' C C'} :
      Sequence F K Δ Δ' d d' b n ρ C → Sequence F K Δ' Δ'' d' d'' b' n' ρ' C' →
      Sequence F K Δ Δ'' d d'' (b * b') (n + n') (ρ' * ρ) (ρ' * C + C')
  | relax {Δ Δ' Δ'' d d' d'' b n ρ ρ' C C'} :
      Sequence F K Δ Δ' d d' b n ρ C → Δ' ≤ Δ'' → d' ≤ d'' → ρ ≤ ρ' → C ≤ C' →
      Sequence F K Δ Δ'' d d'' b n ρ' C'

structure Limits where
  m : ℕ
  steps : ℕ
  w : ℕ
  r : ℕ
  K : ℕ
  A : ℕ
  start : Budget
  σ : ℝ

namespace Limits
variable (L : Limits)
def extra := (3 * L.A ^ L.K) ^ L.K
def maxTag := L.start.tag + L.steps * L.extra
def code := (1 + L.maxTag) * L.extra
def small := 4 * L.A ^ L.K + L.code + L.maxTag
def host := L.m + L.steps * (L.r + L.K)
def seats (h : ℕ) := L.m + h + L.steps * L.K
def cost (h : ℕ) :=
  2 ^ L.host * (100 + L.w + L.small) ^ L.K + 2 ^ (L.seats h) * L.small ^ L.K
end Limits

variable (S : Setup F x y) (L : Limits)

structure Enough : Prop where
  trivalent : S.G.Trivalent
  zpos : 0 < S.z
  names : S.e ≤ 3 * L.w
  positive : 0 < L.K
  height : L.steps * L.r ≤ S.h
  room : L.K ≤ 2 ^ L.r
  lower : L.w ≤ L.m
  upper : L.host + L.K * (S.h + 1) ≤ 2 * L.w
  basic : 100 + 2 ^ L.r + S.h + Nat.clog 2 (1 + S.U) + 2 ^ S.discount +
    L.K ^ L.steps * L.start.load + S.d ≤ L.A
  logarithm : Nat.clog 2 (1 + L.code) ≤ L.A ^ L.K
  labels : L.small ^ L.K ≤ L.w / 4
  origins : 3 * (L.K ^ L.steps * L.start.reach) ≤ S.d
  history : (L.K ^ L.steps : ℕ) * (L.start.mass + L.start.width + (S.fringe.Z + L.σ)) ≤ S.cap
  slack : ((L.K * (L.K ^ L.steps * L.start.load * S.z) * 2 ^ (L.seats S.h) : ℕ) : ℝ) ≤ L.σ * (2 : ℝ) ^ L.r

structure Inside (T : Template F) (P : Budget) (u d i : ℕ) : Prop where
  height : T.scheme.h + i * L.r = S.h
  lower : L.w ≤ T.scheme.m
  upper : T.scheme.m ≤ L.m + i * (L.r + L.K)
  degree : T.scheme.d ≤ d
  core : T.full = false
  single : T.scheme.k = 0
  spans : 2 ^ T.scheme.e ≤ L.A ^ L.K
  counters : T.count ≤ L.A ^ L.K
  bits : T.scheme.ℓ ≤ L.code
  tag : P.tag ≤ L.start.tag + i * L.extra
  capacity : u ≤ P.load * S.z
  load : P.load ≤ L.K ^ i * L.start.load
  reach : 0 < P.reach
  origins : P.reach ≤ L.K ^ i * L.start.reach
  width : 0 ≤ P.width
  mass : 0 ≤ P.mass
  potential : P.mass + P.width + (S.fringe.Z + L.σ) ≤
    (L.K ^ i : ℕ) * (L.start.mass + L.start.width + (S.fringe.Z + L.σ))

structure Completion (T : Template F) (P : Budget) (u v Δ Δ' d' i n : ℕ) (ρ C : ℝ) where
  next : Template F
  budget : Budget
  inside : Inside S L next budget v d' (i + n)
  width : budget.width ≤ ρ * P.width + C * (S.fringe.Z + L.σ)
  labels : Finset (Table F)
  few : labels.card ≤ n * L.small ^ L.K
  small : ∀ k ∈ labels, Processor.arity k ≤ L.small ^ L.K
  scale : ℕ
  size : ℕ
  cost : size ≤ n * L.cost S.h
  transfer : Transforms F scale (Allowed F L.w ∪ (labels : Set (Table F)))
    (frame S T u Δ P) (frame S next v Δ' budget) size

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Packing

def SubroundRule (F : Type) [Field F] : Prop :=
  ∀ (P : Gadget F) Δ, 3 ≤ Δ → ∀ d, ∃ d' K, 0 < K ∧
    Phase F Δ (Δ ^ degreePower) d d' P.b K P.ratio 1

def ResetRule (F : Type) [Field F] : Prop :=
  ∀ (y w Δ : ℕ) (R : Rotor F (2 ^ y) w) (c : ℝ), 0 < w → 3 ≤ Δ → 4 * coreBins Δ ≤ 2 ^ y →
    1 ≤ c → (Fintype.card R.E : ℝ) ≤ c * (2 : ℝ) ^ y * w →
    ∃ d', ∀ d, ∃ K, 0 < K ∧ Phase F Δ 3 d d' 1 K (2 * resetWidth c w) (2 * resetWidth c w)

variable {F : Type} [Field F]
namespace Sequence

variable {Δ Δ' d d' b n K K' : ℕ} {ρ C : ℝ}

theorem enlarge (q : Sequence F K Δ Δ' d d' b n ρ C) (hk : K ≤ K') :
    Sequence F K' Δ Δ' d d' b n ρ C := by
  induction q with
  | one g hb hp hu hρ hc hm => exact .one g hb hp (hu.trans hk) hρ hc (hm.trans (Nat.cast_le.mpr hk))
  | comp _ _ ih ih' => exact ih.comp ih'
  | relax _ hΔ hd hρ hc ih => exact ih.relax hΔ hd hρ hc

private theorem single {k : ℕ} (q : Phase F Δ Δ' d d' b k ρ C) (hb : 0 < b) (hk : 0 < k)
    (hρ : 0 ≤ ρ) (hc : 0 ≤ C) : ∃ K, Sequence F K Δ Δ' d d' b 1 ρ C :=
  ⟨max k ⌈4 + ρ + C⌉₊, .one q hb hk (le_max_left _ _) hρ hc
    ((Nat.le_ceil _).trans (Nat.cast_le.mpr (le_max_right _ _)))⟩

private theorem contractions (φ : SubroundRule F) (P : Gadget F) (Δ d : ℕ)
    (hΔ : 3 ≤ Δ) (t : ℕ) (ht : 0 < t) :
    ∃ d' K, Sequence F K Δ (Δ ^ (degreePower ^ t)) d d' (P.b ^ t) t (P.ratio ^ t) t := by
  have hp : 0 < degreePower := by decide
  have group (Δ d : ℕ) (hΔ : 3 ≤ Δ) :
      ∃ d' K, Sequence F K Δ (Δ ^ degreePower) d d' P.b 1 P.ratio 1 := by
    obtain ⟨d', k, hk, hq⟩ := φ P Δ hΔ d
    exact ⟨d', single hq P.pos hk P.ratio_bounds.1 zero_le_one⟩
  induction t, ht using Nat.le_induction with
  | base => simpa only [pow_one, Nat.cast_one] using group Δ d hΔ
  | succ t _ ih =>
    obtain ⟨e, K, p⟩ := ih
    obtain ⟨d', K', q⟩ := group (Δ ^ (degreePower ^ t)) e (hΔ.trans (Nat.le_self_pow (by positivity) _))
    refine ⟨d', max K K', ?_⟩
    have h := (p.enlarge (le_max_left K K')).comp (q.enlarge (le_max_right K K'))
    rw [← pow_mul Δ (degreePower ^ t) degreePower, ← pow_succ degreePower, ← pow_succ P.b,
      ← pow_succ' P.ratio] at h
    refine h.relax le_rfl le_rfl le_rfl ?_
    rw [Nat.cast_add, Nat.cast_one]
    exact add_le_add_left (mul_le_of_le_one_left (Nat.cast_nonneg _) P.ratio_bounds.2.le) _

private theorem iterate (p : Sequence F K Δ Δ d d b n (1 / 2) C) (hC : 0 ≤ C)
    (j : ℕ) (hj : 0 < j) : Sequence F K Δ Δ d d (b ^ j) (n * j) ((1 / 2) ^ j) (2 * C) := by
  induction j, hj using Nat.le_induction with
  | base =>
    simp only [Nat.succ_eq_add_one, Nat.zero_add, pow_one, mul_one]
    exact p.relax le_rfl le_rfl le_rfl (by linarith)
  | succ j _ ih =>
    rw [pow_succ b, Nat.mul_succ, pow_succ' (1 / 2 : ℝ)]
    exact (ih.comp p).relax le_rfl le_rfl le_rfl (by linarith)

end Sequence

theorem sequence_recipe (ht : ¬Tagged.Hard F) (hgroup : SubroundRule F) (hreset : ResetRule F) :
    ∃ (P : Recipe F) (K d : ℕ), 0 < K ∧ 3 ≤ d ∧ 4 ^ (P.n * (K + 2) + K + 2) ≤ P.H ∧
      ∀ j : ℕ, 0 < j → Sequence F K 8 8 d d (P.b ^ j) (P.n * j) ((1 / 2) ^ j) P.C := by
  obtain ⟨P⟩ := gadget_exists F
  obtain ⟨t, y, w, R, c, ht, hw, hc, hsize, en, hdecay⟩ :=
    choose_rotor (.inr ht) 8 degreePower P.ratio 250 P.ratio_bounds.1 P.ratio_bounds.2 (by norm_num)
  let D := 8 ^ (degreePower ^ t)
  have : 0 < degreePower := by decide
  have hD : 3 ≤ D := (show 3 ≤ 8 by decide).trans (Nat.le_self_pow (by positivity) _)
  have enough : 4 * coreBins D ≤ 2 ^ y := by simpa only [coreBins, mul_assoc] using en D le_rfl
  have hR : (Fintype.card R.E : ℝ) ≤ c * (2 : ℝ) ^ y * w :=
    (le_add_of_nonneg_left (Nat.cast_nonneg _)).trans hsize
  let r := 2 * resetWidth c w
  have hr : 0 ≤ r := by unfold r resetWidth; positivity
  have bound : r ≤ 250 * (1 + c + Nat.clog 2 w) := by
    unfold r resetWidth
    linarith [Nat.cast_nonneg (α := ℝ) (Nat.clog 2 w)]
  have decrease := (mul_le_mul_of_nonneg_right bound (pow_nonneg P.ratio_bounds.1 t)).trans hdecay
  let b := P.b ^ t * 1
  let n := t + 1
  let e := degreePower ^ t * (900 + 2 ^ y + 1)
  let C := r * t + r
  obtain ⟨X, g⟩ := Reduction.subrounds P 8 (by decide) t ht
  obtain ⟨Y, q⟩ := Reduction.reset R (by positivity) hw hD enough c (by linarith) (by simpa using hR)
  let H₀ := Reduction.fee X (P.ratio ^ t) t * Y
  have step : Reduction F 8 3 b n e H₀ (1 / 2) C :=
    ((g F).comp (q F)).relax le_rfl decrease le_rfl
  obtain ⟨d', reset⟩ := hreset y w D R c hw hD enough hc hR
  let d := max 3 d'
  obtain ⟨v, k, hg⟩ := Sequence.contractions hgroup P 8 d (by decide) t ht
  obtain ⟨k', hk, hq⟩ := reset v
  obtain ⟨l, hl⟩ := Sequence.single hq (by decide) hk hr hr
  let K := max k l + 1
  have seq : Sequence F K 8 8 d d b n (1 / 2) C :=
    ((hg.enlarge (show k ≤ K by unfold K; omega)).comp (hl.enlarge (by unfold K; omega))).relax
      (by decide) (le_max_right _ _) decrease le_rfl
  let H := max (Reduction.fee H₀ (1 / 2) C) (4 ^ (n * (K + 2) + K + 2))
  let recipe : Recipe F := ⟨b, n, e, H, 2 * C, fun j hj =>
    (step.iterate (by decide) (by unfold e; positivity) j hj).relax
      (Nat.pow_le_pow_left (le_max_left _ _) j) le_rfl le_rfl⟩
  exact ⟨recipe, K, d, by unfold K; omega, le_max_left _ _, le_max_right _ _, seq.iterate step.loss⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent

open Assembly Packing

variable {F : Type} {x y : Wire} {S : Setup F x y} {T : Template F}
  {L : Limits} {P : Budget} {u d i k b v : ℕ}

theorem Enough.pos (H : Enough S L) : 0 < L.A := lt_of_lt_of_le (by positivity) H.basic

namespace Inside

variable (D : Inside S L T P u d i) (H : Enough S L) (h : i ≤ L.steps)
include D h

theorem hosts : T.scheme.m ≤ L.host :=
  D.upper.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

theorem seats : T.scheme.m + T.scheme.h ≤ L.seats S.h := by
  have ht := D.upper
  rw [mul_add] at ht
  have hh := D.height
  have hi := Nat.mul_le_mul_right L.K h
  unfold Limits.seats
  omega

theorem tags : P.tag ≤ L.maxTag :=
  D.tag.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _)

include H

theorem loads : P.load ≤ L.K ^ L.steps * L.start.load :=
  D.load.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right H.positive h))

theorem base : Phase.base S L.r P ≤ L.A := by
  have := D.loads H h
  have := H.basic
  unfold Phase.base
  omega

theorem rate : Phase.rate S T L.r P ≤ 3 * L.A ^ L.K := by
  have ha := (D.base H h).trans (Nat.le_self_pow H.positive.ne' L.A)
  have hs := D.spans
  have ht := (Nat.clog_mono_right 2 (Nat.add_le_add_left D.bits 1)).trans H.logarithm
  unfold Phase.rate
  omega

theorem short : Phase.short S T L.r P ≤ L.small := by
  have := D.rate H h
  have := D.tags h
  have := D.bits
  have := D.counters
  unfold Phase.short Limits.small
  omega

omit h
theorem speed (hn : i + 1 ≤ L.steps) (k : ℕ) (hk : k ≤ L.K) :
    k * P.reach ≤ L.K ^ L.steps * L.start.reach := calc
  _ ≤ L.K * (L.K ^ i * L.start.reach) := Nat.mul_le_mul hk D.origins
  _ = L.K ^ (i + 1) * L.start.reach := by rw [pow_succ', mul_assoc]
  _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_right H.positive hn)

theorem charge (hn : i + 1 ≤ L.steps) (hσ : 0 ≤ L.σ) (hk : 2 ≤ L.K) :
    P.mass + 2 * P.width ≤ S.cap := by
  let Z := S.fringe.Z + L.σ
  let A := L.start.mass + L.start.width + Z
  have hZ : 0 ≤ Z := add_nonneg S.fringe.total_nonneg hσ
  have hp : P.mass + P.width + Z ≤ (L.K ^ i : ℕ) * A := D.potential
  have ha : 0 ≤ A := by
    have ht : (0 : ℝ) < (L.K ^ i : ℕ) := Nat.cast_pos.mpr (pow_pos H.positive _)
    exact nonneg_of_mul_nonneg_right ((add_nonneg (add_nonneg D.mass D.width) hZ).trans hp) ht
  calc
    _ ≤ (L.K : ℝ) * (P.mass + P.width + Z) := by
      have hK : (2 : ℝ) ≤ L.K := by exact_mod_cast hk
      nlinarith only [mul_le_mul_of_nonneg_right hK (add_nonneg (add_nonneg D.mass D.width) hZ), D.mass, hZ]
    _ ≤ (L.K : ℝ) * ((L.K ^ i : ℕ) * A) := mul_le_mul_of_nonneg_left hp (Nat.cast_nonneg _)
    _ = (L.K ^ (i + 1) : ℕ) * A := by rw [pow_succ', Nat.cast_mul, mul_assoc]
    _ ≤ (L.K ^ L.steps : ℕ) * A :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.pow_le_pow_right H.positive hn)) ha
    _ ≤ _ := H.history

theorem input (hσ : 0 ≤ L.σ) (hn : i + 1 ≤ L.steps) (hk : k ≤ L.K) (hK : 2 ≤ L.K) (hpos : 0 < k)
    (hu : u = b * v) (hv : 0 < v) (hd : S.z ∣ v) (hU : u ∣ S.U) (hU' : u ≤ S.U) :
    Phase.Input S T P L.w L.r b u v d k L.σ := by
  have hi : i ≤ L.steps := by omega
  refine ⟨H.trivalent, H.zpos, hv, hd, hu, hU, hU', D.capacity, ?_, by have := D.height; omega,
    hk.trans H.room, hpos, D.degree, D.core, D.single, H.names, D.lower, ?_, ?_, ?_, D.reach, D.width, D.mass,
    D.charge H hn hσ hK, ?_⟩
  · have ht := (Nat.mul_le_mul_right L.r hn).trans H.height
    have hh := D.height
    rw [Nat.succ_mul] at ht
    omega
  · exact (Nat.add_le_add (D.hosts hi) (Nat.mul_le_mul_right _ hk)).trans H.upper
  · have hs : 0 < L.small := by unfold Limits.small; have := H.pos; positivity
    exact ((Nat.pow_le_pow_left (D.short H hi) k).trans (Nat.pow_le_pow_right hs hk)).trans H.labels
  · exact (Nat.mul_le_mul_left 3 (D.speed H hn k hk)).trans H.origins
  · refine le_trans ?_ H.slack
    have hh := Nat.mul_le_mul (Nat.mul_le_mul hk (Nat.mul_le_mul_right S.z (D.loads H hi)))
      (Nat.pow_le_pow_right (by decide : 0 < 2) (D.seats hi))
    exact_mod_cast hh

end Inside
end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F}
  {L : Limits} {P : Budget} {u d d' i k b v Δ Δ' : ℕ} {ρ C : ℝ}

private theorem exponent {a b i j : ℕ} (h : a ≤ b) (hb : 0 < b) (hk : i ≤ j) : a ^ i ≤ b ^ j :=
  (Nat.pow_le_pow_left h _).trans (Nat.pow_le_pow_right hb hk)

theorem Completion.one (D : Inside S L T P u d i) (H : Enough S L) (hσ : 0 ≤ L.σ)
    (hn : i + 1 ≤ L.steps) (hk : 0 < k) (hr : k ≤ L.K) (hv : v ≤ u)
    (hρ : 0 ≤ ρ) (hC : 0 ≤ C) (hl : 4 + ρ + C ≤ L.K)
    (q : Phase.Output S T P L.w L.r u v Δ Δ' d' k ρ C L.σ) :
    Nonempty (Completion S L T P u v Δ Δ' d' i 1 ρ C) := by
  have hi : i ≤ L.steps := by omega
  have hA := H.pos
  have hB := exponent (D.base H hi) hA hr
  have he : (Phase.rate S T L.r P) ^ k ≤ L.extra := exponent (D.rate H hi) (by positivity) hr
  have hs : (Phase.short S T L.r P) ^ k ≤ L.small ^ L.K :=
    exponent (D.short H hi) (by unfold Limits.small; positivity) hr
  have hz : 0 ≤ S.fringe.Z + L.σ := add_nonneg S.fringe.total_nonneg hσ
  let Q := Phase.after S T L.r P k ρ C L.σ
  have bound (a c : ℕ) (hb : a ≤ L.K ^ i * c) : k * a ≤ L.K ^ (i + 1) * c := by
    rw [pow_succ', mul_assoc]
    exact Nat.mul_le_mul hr hb
  have hp : Inside S L q.next Q v d' (i + 1) := by
    refine ⟨?_, D.lower.trans q.lower, ?_, q.degree, q.core, q.single,
      q.spans.trans hB, q.counters.trans hB, ?_, ?_, ?_, bound _ _ D.load,
      Nat.mul_pos hk D.reach, bound _ _ D.origins, ?_, ?_, ?_⟩
    · have := D.height
      have := q.height
      rw [Nat.succ_mul]
      omega
    · have := D.upper
      have := q.upper
      rw [Nat.succ_mul]
      omega
    · exact q.bits.trans (Nat.mul_le_mul (Nat.add_le_add_left (D.tags hi) 1) he)
    · change P.tag + _ ≤ _
      rw [Nat.succ_mul, ← Nat.add_assoc]
      exact Nat.add_le_add D.tag he
    · exact (hv.trans D.capacity).trans
        (Nat.mul_le_mul_right _ (Nat.le_mul_of_pos_left _ hk))
    · exact add_nonneg (mul_nonneg hρ D.width) (mul_nonneg hC hz)
    · exact add_nonneg D.mass (mul_nonneg (by norm_num) D.width)
    · let Z := S.fringe.Z + L.σ
      change 0 ≤ Z at hz
      change (P.mass + 2 * P.width) + (ρ * P.width + C * Z) + Z ≤ _
      calc
        _ ≤ (4 + ρ + C) * (P.mass + P.width + Z) := by
          nlinarith only [D.mass, D.width, hz, mul_nonneg hρ D.mass, mul_nonneg hC D.mass,
            mul_nonneg hρ hz, mul_nonneg hC D.width]
        _ ≤ (L.K : ℝ) * ((L.K ^ i : ℕ) * (L.start.mass + L.start.width + Z)) :=
          mul_le_mul hl D.potential (add_nonneg (add_nonneg D.mass D.width) hz) (Nat.cast_nonneg _)
        _ = _ := by rw [pow_succ', Nat.cast_mul, mul_assoc]
  refine ⟨⟨q.next, Q, hp, le_rfl, q.labels, by simpa using q.few.trans hs,
    fun t ht => (q.small t ht).trans hs, q.scale, q.size, ?_, q.transfer⟩⟩
  rw [one_mul]
  refine q.cost.trans (Nat.add_le_add (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (D.hosts hi)) ?_)
    (Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) (D.seats hi)) hs))
  exact exponent (Nat.add_le_add_left (D.short H hi) _) (by omega) hr

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Packing
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F}
  {L : Limits} {P : Budget} {u v w d d' d'' i k b n n' Δ Δ' Δ'' : ℕ} {ρ ρ' C C' : ℝ}

private theorem weaken {X : Assembly.Snapshot.{1} F S.input S.output}
    {A B : Snapshot.Data S T u → Prop} (h : ∀ i, A i → B i) {G : Set (Table F)}
    (ht : Transforms F k G X (Snapshot.restrict A) n) :
    Transforms F k G X (Snapshot.restrict B) n := by
  obtain ⟨f, hf, he⟩ := ht
  refine ⟨f, hf, fun s => ?_⟩
  obtain ⟨I, _, q, c, hw, hc⟩ := he s
  exact ⟨I, inferInstance, fun j => ⟨(q j).val, h _ (q j).property⟩, c, hw, hc⟩

private theorem Completion.relax (p : Completion S L T P u v Δ Δ' d' i n ρ C)
    (hd : d' ≤ d'') (hg : Δ' ≤ Δ'') (hρ : ρ ≤ ρ') (hc : C ≤ C')
    (hx : 0 ≤ P.width) (hs : 0 ≤ L.σ) :
    Nonempty (Completion S L T P u v Δ Δ'' d'' i n ρ' C') := by
  have hi : Inside S L p.next p.budget v d'' (i + n) :=
    { p.inside with degree := p.inside.degree.trans hd }
  have hZ := add_nonneg S.fringe.total_nonneg hs
  refine ⟨⟨p.next, p.budget, hi, p.width.trans (by gcongr), p.labels, p.few, p.small,
     p.scale, p.size, p.cost, ?_⟩⟩
  refine weaken ?_ p.transfer
  intro t ht
  exact { ht with bounded := ht.bounded.mono hg (by unfold degreeBound; omega) le_rfl }

private theorem Completion.chain (p : Completion S L T P u v Δ Δ' d' i n ρ C)
    (q : Completion S L p.next p.budget v w Δ' Δ'' d'' (i + n) n' ρ' C') (hp : 0 ≤ ρ') :
    Nonempty (Completion S L T P u w Δ Δ'' d'' i (n + n') (ρ' * ρ) (ρ' * C + C')) := by
  let A := p.labels ∪ q.labels
  let j := max p.scale q.scale
  have hi := q.inside
  rw [Nat.add_assoc] at hi
  refine ⟨⟨q.next, q.budget, hi, ?_, A, ?_, ?_, j, p.size + q.size, ?_, ?_⟩⟩
  · linarith only [q.width, mul_le_mul_of_nonneg_left p.width hp]
  · rw [add_mul]
    exact (Finset.card_union_le _ _).trans (Nat.add_le_add p.few q.few)
  · intro k hk
    exact (Finset.mem_union.mp hk).elim (p.small k) (q.small k)
  · rw [add_mul]
    exact Nat.add_le_add p.cost q.cost
  · have g := p.transfer.widen (v := j) (L' := Allowed F L.w ∪ ↑A)
      (le_max_left _ _) (fun _ h => h.imp_right (Finset.mem_union_left _))
    have g' := q.transfer.widen (v := j) (L' := Allowed F L.w ∪ ↑A)
      (le_max_right _ _) (fun _ h => h.imp_right (Finset.mem_union_right _))
    exact g.comp g'

private theorem Sequence.positive (q : Sequence F k Δ Δ' d d' b n ρ C) :
    0 < b ∧ 0 ≤ ρ := by
  induction q with
  | one _ hb _ _ hr _ _ => exact ⟨hb, hr⟩
  | comp _ _ ih ih' => exact ⟨Nat.mul_pos ih.1 ih'.1, mul_nonneg ih'.2 ih.2⟩
  | relax _ _ _ hr _ ih => exact ⟨ih.1, ih.2.trans hr⟩

theorem Sequence.run (q : Sequence F L.K Δ Δ' d d' b n ρ C)
    (H : Enough S L) (hσ : 0 ≤ L.σ) (t : Inside S L T P u d i) (hn : i + n ≤ L.steps)
    (hu : u = b * v) (hv : 0 < v) (hdiv : S.z ∣ v) (hU : u ∣ S.U) (hU' : u ≤ S.U) :
    Nonempty (Completion S L T P u v Δ Δ' d' i n ρ C) := by
  induction q generalizing T P u v i with
  | one q hb hp hr hρ hc hl =>
    have hk : 2 ≤ L.K := by exact_mod_cast (show (2 : ℝ) ≤ L.K by linarith)
    have h := t.input H hσ hn hr hk hp hu hv hdiv hU hU'
    obtain ⟨r⟩ := q _ _ _ _ _ _ _ _ h
    exact Completion.one t H hσ hn hp hr (by rw [hu]; exact Nat.le_mul_of_pos_left _ hb) hρ hc hl r
  | @comp Δ Δ' Δ'' d d' d'' b b' n n' ρ ρ' C C' p q ih ih' =>
    have hu' : u = b * (b' * v) := by rw [hu, mul_assoc]
    have hm : 0 < b' * v := Nat.mul_pos q.positive.1 hv
    have hmid : b' * v ≤ u := by rw [hu']; exact Nat.le_mul_of_pos_left _ p.positive.1
    have hd : b' * v ∣ u := by rw [hu']; exact dvd_mul_left _ _
    obtain ⟨a⟩ := ih t (by omega) hu' hm (hdiv.mul_left b') hU hU'
    obtain ⟨f⟩ := ih' a.inside (by omega) rfl hv hdiv (hd.trans hU) (hmid.trans hU')
    exact a.chain f q.positive.2
  | relax p hd hw hr hc ih =>
    obtain ⟨f⟩ := ih t hn hu hv hdiv hU hU'
    exact f.relax hw hd hr hc t.width hσ

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Beat Phase Phase.Case

theorem subroundRule (F : Type) [Field F] : SubroundRule F := by
  intro P Δ hd d
  apply rule_of_bounds P Δ d hd
  · exact (((prepareWidth_bound P d).add (markWidth_bound P d)).add
      (issueWidth_bound P Δ d)).add ((short_const 2).mul (next_bits P Δ d))
  · have h₁ := (((input_bound P d).scale 100).add (prepareCost_bound P d)).add (headedCost_bound P Δ d)
    exact (((h₁.add (secondCost_bound P Δ d)).add ((candidate_bound P d).scale 4)).add (sweepCost_bound P Δ d))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Coloring

variable {F : Type} {x y : Wire} (S : Setup F x y) (T N : Template F)

private abbrev mail := Trail.receipts T.scheme N.scheme 0 S.h S.d S.e

def applyCost := 8 * (S.format T).width + 8 * T.format.width + 8 * (mail S T N).width +
  Trail.carryCost T.scheme N.scheme 0 S.h S.d S.d S.e (S.format T) N.format

variable [Field F] {S T N} {I : Type*} {v u size : ℕ} {L : Set (Table F)}

private theorem copy_net (parent : B N.scheme.m → B T.scheme.m) :
    Circuit F (S.format T) (mail S T N) (fun x j _ => x.2.row (parent j))
      ((S.format T).width + 2 * (mail S T N).width) := by
  let idx : (mail S T N).pins → (S.format T).pins
    | (i, _, .inl (j, p)) => .inr (.inl (Trail.locate (parent i) j, p))
    | (i, _, .inr p) => .inr (.inr (parent i, p))
  apply Circuit.project idx
  rintro x ⟨i, k, ⟨j, p⟩|p⟩ <;> rfl

theorem apply_net (hv : 3 ≤ v) (X : I → Snapshot.Data S T u) (rows : I → N.format.obj)
    (move : I → Trail.Move T.scheme N.scheme 0) (parent : B N.scheme.m → B T.scheme.m)
    (hn : ∀ i, (move i).nav = fun j _ => parent j)
    (commands : Assembly.Computes F v L T.format (History.Reset.Tile.whole T N)
      (fun i => (X i).rows) (fun i => (rows i, (move i).commands)) (fun _ => 1) size) :
    Assembly.Computes F v L (S.format T) (S.format N) (fun i => (X i).code)
      (fun i => (rows i, (move i).update S.d (X i).trail)) (fun _ => 1)
      (size + applyCost S T N) := by
  have left : Circuit F (S.format T) T.format Prod.fst ((S.format T).width + 2 * T.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have cmd := (Assembly.Computes.of_map (L := L) (x := fun i => (X i).code) (y := fun i => (X i).rows)
    (Map.circuit hv left) (fun _ => rfl)).comp commands
  simp only [one_mul] at cmd
  have sent := Assembly.Computes.of_map (L := L) (x := fun i => (X i).code) (y := fun i => (move i).received (X i).trail)
    (Map.circuit hv (copy_net (S := S) (T := T) (N := N) parent)) (by
      intro i
      unfold Trail.Move.received
      rw [hn]
      rfl)
  refine (Trail.carry hv S.d move (fun i => (X i).trail) cmd sent).mono ?_
  unfold applyCost
  omega

open Phase.Case in
theorem applyCost_bound {b d : ℕ} {N : Phase.Case F b d → Template F} {δ : Phase.Case F b d → ℕ}
    (H : Child N δ) : Cost (fun i => applyCost i.S i.T (N i)) := by
  have hz : Short (fun _ : Phase.Case F b d => 2 ^ 0) := short_const 1
  have hm := H.receipts (k := fun _ => 0) hz
  have ht := H.carry (k := fun _ => 0) hz Child.parent.full
  exact (((Child.parent.full.scale 8).add (Child.parent.format.scale 8)).add (hm.scale 8)).add ht

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore

open Packing Assembly Assembly.History Phase Phase.Case Coloring
variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)

theorem spans_bound : Base (fun i : (Case F 1 d) => 2 ^ e t i.R) :=
  ((base_const (gain t)).mul load).exp_clog

theorem history_factor : Base (fun i : (Case F 1 d) => 2 ^ i.S.discount * (gain t * i.R.load)) :=
  discount.mul ((base_const (gain t)).mul load)

theorem meter_bound : Base (fun i : (Case F 1 d) => (meter i.S t i.R).count) := by
  refine (base_const 3).mul (((history_factor t d).add Phase.Case.units).mono fun i => ?_)
  apply (Nat.clog_le_iff_le_pow (by decide)).mpr
  rw [pow_add]
  let n := 2 ^ i.S.discount * (gain t * i.R.load)
  calc
    n * i.S.U + 1 ≤ (n + 1) * (1 + i.S.U) := by simp only [add_mul, mul_add, mul_one, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul Nat.lt_two_pow_self (Nat.le_pow_clog (by decide) _)

theorem child_degree (i : (Case F 1 d)) : Reset.Child.width (degreeBound i.S i.T Δ) Y i.T.full = 2 := by
  simp only [Reset.Child.width, i.h.core, Bool.false_eq_true, ↓reduceIte]

theorem child_factor : Base (fun i : (Case F 1 d) => 2 ^ Reset.Child.extra P Δ i.n) :=
  tiles.exp_add (base_const (2 ^ Nat.clog 2 (resetPositions P Δ)))

variable [Fintype F]

theorem added_bound (Y : ℕ) : Rate (fun i : (Case F 1 d) => added i.S i.T Δ t i.R Y) := by
  apply reset_added _ (spans_bound t d).rate
  · simpa only [Reset.Book.lenBits, Finset.card_singleton] using
      (rate_const (Nat.clog 2 (1 + 3)) : Rate (fun _ : (Case F 1 d) => _))
  · exact (rate_const 2).mono fun i => (child_degree Δ d i).le

theorem bits_bound : ∃ k : ℕ, ∀ i : (Case F 1 d),
    (next P i.S i.T i.u Δ t i.R i.a).scheme.ℓ ≤ (1 + i.R.tag) * i.rate ^ k := by
  obtain ⟨k, h⟩ := ((added_bound (F := F) Δ t d Y).add (history_factor t d).rate).bound
  refine ⟨k, fun i => ?_⟩
  let n := added i.S i.T Δ t i.R Y
  let f := 2 ^ i.S.discount * (gain t * i.R.load)
  calc
    _ = n + i.R.tag * f := by
      change (Post.record _ _ _ (.addr _)).width = _
      simp only [n, f, added, book, Reset.Book.make, cap, Post.record, Post.headerFmt, Format.width_pair,
        Format.width_addr, add_assoc]
    _ ≤ (1 + i.R.tag) * (n + f) := by simp only [add_mul, mul_add, one_mul]; omega
    _ ≤ _ := Nat.mul_le_mul_left _ (h i)

theorem child_bound : Case.Child (fun i : (Case F 1 d) => next P i.S i.T i.u Δ t i.R i.a)
    (fun i => Reset.Child.extra P Δ i.n) := by
  obtain ⟨k, h⟩ := bits_bound P Δ t d
  have hb := (((short_const 1).add tags).mul ((Poly.of_le short_two rate_short).pow k)).mono h
  refine ⟨fun _ => Nat.sub_le .., fun _ => le_rfl, (child_factor P Δ d).rate.short, fun _ => rfl,
    (spans_bound t d).rate.short, ?_, hb, (meter_bound t d).rate.short⟩
  exact (short_const (2 ^ 2)).mono fun i => (congrArg (2^·) (child_degree Δ d i)).le

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)

abbrev keyBits (i : (Case F 1 d)) := Nat.clog 2 (i.height + 1)
abbrev depth (i : (Case F 1 d)) := i.n + 8
abbrev expansion (i : (Case F 1 d)) := History.Reset.Child.extra P Δ i.n

theorem walks_bound : Short (fun i : (Case F 1 d) => 2 ^ ((i.T.scheme.d + 1) * depth d i)) := by
  have h : Short (fun i : (Case F 1 d) => 2 ^ (i.n + 8)) := tiles.rate.short.exp_add (short_const (2 ^ 8))
  refine (h.pow (d + 1)).mono fun i => ?_
  rw [← pow_mul, mul_comm (i.n + 8)]
  exact Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_right _ (Nat.add_le_add_right i.h.degree 1))

theorem mask_bound : Short (fun i : (Case F 1 d) => (Tile.coincides i.T.scheme.d (depth d i)).width) := by
  refine ((walks_bound (F := F) d).mul (walks_bound d)).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec, Format.width_bit, mul_one]

theorem stats_bound : Short (fun i : (Case F 1 d) => (i.T.Statistics (keyBits d i)).width) := by
  have hc : Short (fun i : (Case F 1 d) => i.T.CountBits) :=
    (spans.short.of_exp.add (short_const 1)).add height_short
  refine (((height_short.add (short_const 1)).clog).add (Case.slots.rate.short.mul hc)).mono fun i => ?_
  rw [Format.width_pair, Format.width_vec, Format.width_addr, Format.width_addr]

theorem row_bound : Short (fun i : (Case F 1 d) => (Tile.row i.T i.a (keyBits d i)).width) := by
  have hf : Short (fun i : (Case F 1 d) => (Group.Flags i.T.scheme.d).width) := by
    refine (Case.slots.rate.short.mul (short_const 2)).mono fun i => ?_
    rw [Format.width_vec, Format.width_pair, Format.width_bit]
  refine ((stats_bound d).add (hf.add (tiles.rate.short.mul data_short))).mono fun i => ?_
  rw [Format.width_pair, Format.width_pair (Group.Flags _), Format.width_vec (i.T.scheme.h - i.a)]

theorem history_bound :
    Short (fun i : (Case F 1 d) => (Window.Walks (depth d i) i.T.scheme.d (Tile.row i.T i.a (keyBits d i))).width) := by
  refine ((walks_bound d).mul (row_bound d)).mono fun i => ?_
  rw [Format.width_vec]

theorem sample_bound : Short (fun i : (Case F 1 d) =>
    (Tile.sample i.T i.a (keyBits d i) (depth d i) (expansion P Δ d i)).width) := by
  have extra := (child_factor P Δ d).rate.short.of_exp
  have start := (short_const 1).add extra
  have end' := (mask_bound (F := F) d).add (history_bound d)
  refine (start.add ((height_short.add Case.groups.rate.short).add end')).mono fun i => ?_
  simp only [Tile.sample, Format.width_pair, Format.width_addr]
  rfl

variable [Fintype F]

abbrev child (i : (Case F 1 d)) := next P i.S i.T i.u Δ t i.R i.a

theorem answer_bound : Short (fun i : (Case F 1 d) => (Tile.output i.T (child P Δ t d i)).width) := by
  have h := child_bound P Δ t d
  have s : Short (fun i : (Case F 1 d) => (Trail.pointer i.T.scheme 0).width) := by
    refine ((short_const 1).add (height_short.add spans.short.of_exp)).mono fun i => ?_
    simp only [Trail.pointer, Format.width_pair, Format.width_addr, i.h.single]
    rw [Format.width_bit, Format.width_addr 0, zero_add, zero_add]
  refine ((h.bits.add h.count).add (h.spans.mul s)).mono fun i => ?_
  rw [Format.width_pair, Format.width_pair, Format.width_addr, Format.width_addr,
    Format.width_vec, Format.width_vec, show (child P Δ t d i).scheme.k = 0 from rfl, pow_zero, one_mul]

theorem printWidth_bound : Short (fun i : (Case F 1 d) =>
    Tile.printWidth i.T (child P Δ t d i) (keyBits d i) (depth d i) (expansion P Δ d i)) :=
  (sample_bound P Δ d).add (answer_bound P Δ t d)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Phase Phase.Case Coloring

variable {F : Type} [Field F] (Δ d : ℕ)

theorem indices_bound : Short (fun i : (Case F 1 d) => indices i.S i.r i.R Δ) := by
  have h : Base (fun i : (Case F 1 d) => i.base) := Poly.of_le base_two (fun _ => le_rfl)
  exact h.rate.short.add (short_const (4 * (Template.Encodes.margin Δ) ^ 2))

theorem keys_bound : Short (fun i : (Case F 1 d) => 2 ^ ((keyBits d) i)) :=
  (height_short.add (short_const 1)).exp_clog

theorem cols_bound : Short (fun i : (Case F 1 d) => 2 ^ i.T.widthCols) :=
  Case.slots.rate.short.exp_add (short_const (2 ^ 1))

theorem profile_arity : Short (fun i : (Case F 1 d) =>
    Mixing.arity i.T.widthCols i.height ((keyBits d) i) i.T.profileBits (indices i.S i.r i.R Δ)) :=
  mixer_arity (cols_bound d) (keys_bound d) (indices_bound Δ d) (Case.bits.add counters)

theorem profile_cost : Cost (fun i : (Case F 1 d) =>
    Mixing.extractionCost i.m i.T.widthCols i.height ((keyBits d) i) i.T.profileBits (indices i.S i.r i.R Δ)
      + Mixing.cost (i.m + i.T.widthCols) i.height ((keyBits d) i) (indices i.S i.r i.R Δ)) :=
  (mixer_extract (cols_bound d) (keys_bound d) (indices_bound Δ d) (Case.bits.add counters)).add
    (mixer_cost (cols_bound d) (keys_bound d) (indices_bound Δ d))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type} [Field F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)

theorem pair_budget {A B : (Case F 1 d) → Format}
    (h : Cost (fun i => (A i).width)) (k : Cost (fun i => (B i).width)) :
    Cost (fun i => ((A i).pair (B i)).width) :=
  (h.add k).mono fun _ => (Format.width_pair ..).le

private theorem vec_budget {A : (Case F 1 d) → Format} (h : Phase.Case.Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec i.m (A i)).width) :=
  h.hosts.mono fun _ => (Format.width_vec ..).le

private theorem height_budget : Cost (fun i : (Case F 1 d) => (Format.addr i.height).width) := by
  refine height_short.long.row.cost.mono fun i => ?_
  rw [Format.width_addr]

theorem pair_bound : Cost (fun i : (Case F 1 d) => (Tile.pair i.T ((keyBits d) i)).width) :=
  pair_budget d Case.Child.parent.format (pair_budget d (height_budget d) (vec_budget d (stats_bound d).long.row))

theorem window_groups {A : (Case F 1 d) → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : (Case F 1 d) => (Fmt.groups i.m i.T.scheme.d i.a (A i)).width) := by
  have hc : Long (fun i : (Case F 1 d) => 2 ^ i.T.scheme.d * i.m) := Case.slots.rate.short.long.mul hosts
  refine (Phase.Case.Row.hosts (hc.row.add h.groups)).mono fun i => ?_
  exact (Fmt.width_rows ..).le

private theorem data_budget : Cost (fun i : (Case F 1 d) => (Mixing.Data i.height (Tile.data i.T) i.m).width) := by
  refine (data_short.blocks.hosts).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

private theorem groups_budget : Cost (fun i : (Case F 1 d) => (Mixing.Groups i.height i.a (Tile.data i.T) i.m).width) := by
  refine (Phase.Case.Row.hosts (Short.groups (tiles.rate.short.mul data_short))).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec, Format.width_vec]

theorem packet_bound : Cost (fun i : (Case F 1 d) => Tile.packetCost i.T i.a ((keyBits d) i)) := by
  have h₁ := pair_budget d (height_budget (F := F) d) (data_budget d)
  have h₂ := window_groups d (row_bound (F := F) d)
  exact (((((pair_bound d).scale 10).add (h₁.scale 2)).add (groups_budget d)).add (h₂.scale 2)).add (apply_bound d)

theorem maskCost_bound : Cost (fun i : (Case F 1 d) => Tile.maskCost i.T ((depth d) i)) := by
  have h : Long (fun i : (Case F 1 d) => (100 + (i.m + 2 ^ ((i.T.scheme.d + 1) * (depth d) i))) ^ 50) :=
    ((long_const 100).add (hosts.add (walks_bound d).long)).pow 50
  exact Case.Child.parent.format.add (Mixed.long Case.m h)

variable [Fintype F]

theorem carry_blocks {A : (Case F 1 d) → Format} (h : Short (fun i => (A i).width)) :
    Cost (fun i : (Case F 1 d) => (Format.vec ((child P Δ t d) i).scheme.m (.vec ((child P Δ t d) i).scheme.h (A i))).width) := by
  have H := child_bound P Δ t d
  refine (H.cost (H.layer h)).mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

def readCost (i : (Case F 1 d)) := Beat.accessCost (i.m + i.T.scheme.d) (Tile.volume i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i))

theorem windowCost_bound : Cost (fun i : (Case F 1 d) =>
    Tile.windowCost i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i) ((expansion P Δ d) i) (readCost P Δ t d i)) := by
  have hc : Cost (fun i : (Case F 1 d) => (Tile.gathered i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i)).width) :=
    pair_budget d (pair_bound d) (pair_budget d (vec_budget d (mask_bound d).long.row)
      (window_groups d (history_bound d)))
  have hpre := (((pair_bound d).add (packet_bound d)).add (maskCost_bound d)).add hc
  have hquery := carry_blocks P Δ t d (sample_bound P Δ d)
  have hv : Phase.Case.Row (fun i : (Case F 1 d) => Tile.volume i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i)) :=
    (history_bound d).groups
  have hread := Beat.read_bound 1 d Case.slots.rate.short hv
  have hsteps : Short (fun i : (Case F 1 d) => (depth d) i + 1) :=
    (tiles.rate.short.of_exp.add (short_const 8)).add (short_const 1)
  exact ((hpre.scale 100).add (hquery.scale 136)).add (hread.left hsteps)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Phase Phase.Case Coloring Template

variable {F : Type} [Field F] (Δ t d : ℕ)
private abbrev digits (Δ d : ℕ) (i : Case F 1 d) := indices i.S i.r i.R Δ

private theorem counterBits : Short (fun i : (Case F 1 d) => i.T.CounterBits) :=
  spans.short.of_exp.add (short_const 1)

private theorem headWidth : Short (fun i : (Case F 1 d) => (Mix.Heads i.T ((keyBits d) i)).width) := by
  refine ((cols_bound d).mul ((short_const 1).add ((short_const 1).add (keys_bound d).of_exp))).mono
    fun i => ?_
  simp only [Mix.Heads, Mixing.Header, Format.width_vec, Format.width_pair, Format.width_addr]
  exact le_rfl

private theorem windowWidth : Short (fun i : (Case F 1 d) => (Mix.Window i.T ((keyBits d) i)).width) := by
  have a : Short (fun i : (Case F 1 d) => 2 ^ i.T.scheme.d) := Case.slots.rate.short
  have k := (keys_bound (F := F) d).of_exp
  refine ((short_const 1).add ((a.mul (short_const 2)).add (k.add (a.mul k)))).mono fun i => ?_
  simp only [Mix.Window, Group.Flags, Mixing.Num, Format.width_vec, Format.width_pair, Format.width_addr]
  exact le_rfl

private theorem summandWidth : Short (fun i : (Case F 1 d) => (i.T.Summand ((digits Δ d) i)).width) := by
  refine ((indices_bound Δ d).add (Case.slots.rate.short.mul (counterBits d))).mono fun i => ?_
  rw [Format.width_pair, Format.width_addr, Format.width_vec, Format.width_addr]

theorem summaryWidth : Short (fun i : (Case F 1 d) => Mix.arity i.T ((keyBits d) i) (indices i.S i.r i.R Δ)) := by
  have a := ((short_const 3).add (data_short (F := F) (d := d))).add (summandWidth Δ d)
  have b := (a.add ((indices_bound Δ d).add height_short)).add (keys_bound d).of_exp
  exact ((((b.add (windowWidth d)).add (headWidth d)).add (Case.bits.add counters)).add (profile_arity Δ d))

private theorem vecSize {A : (Case F 1 d) → Format} (h : Phase.Case.Row (fun i => (A i).width)) :
    Cost (fun i => (Format.vec i.m (A i)).width) :=
  h.hosts.mono fun _ => (Format.width_vec ..).le

private theorem projectSize {A B : (Case F 1 d) → Format}
    (h : Cost (fun i => (A i).width)) (j : Cost (fun i => (B i).width)) :
    Cost (fun i => Mix.project (A i) (B i)) :=
  (h.add (j.scale 2)).scale 4

private theorem sourceSize : Cost (fun i : (Case F 1 d) => (Mix.Sources i.T).width) := by
  refine data_short.blocks.hosts.mono fun i => ?_
  rw [Format.width_vec, Format.width_vec]

private theorem callWidth : Short (fun i : (Case F 1 d) => 1 + Mix.arity i.T ((keyBits d) i) ((digits Δ d) i)) :=
  (short_const 1).add (summaryWidth Δ d)

private theorem tallySize : Cost (fun i : (Case F 1 d) => Mix.tallyCost i.T ((keyBits d) i) ((digits Δ d) i)) := by
  have hd := (summandWidth (F := F) Δ d).blocks
  have h₁ : Phase.Case.Row (fun i : (Case F 1 d) => (Mix.Digits i.T ((digits Δ d) i)).width) :=
    hd.mono fun _ => (Format.width_vec ..).le
  have h₂ : Phase.Case.Row (fun i : (Case F 1 d) => (Mix.Split i.T ((digits Δ d) i)).width) := by
    refine hd.mono fun i => ?_
    simp only [Mix.Split, Summand, Mixing.Matrix, Mixing.Num, Format.width_pair, Format.width_vec,
      Format.width_addr, mul_add, le_refl]
  have hp := (h₁.add (h₂.scale 2)).scale 4
  have c := counterBits (F := F) d
  have hs := Short.blocks (((short_const 3).mul c).add (((short_const 100).add c).pow 5))
  have ht : Phase.Case.Row (fun i : (Case F 1 d) => Mixing.collectCost i.height i.T.scheme.d i.T.CounterBits) := by
    refine (hs.left Case.slots.rate.short).mono fun i => ?_
    rw [Mixing.collectCost, mul_assoc]
  have hw := callWidth (F := F) Δ d
  have hb := Short.blocks (((short_const 100).add (indices_bound (F := F) Δ d)).pow 5)
  have hl : Phase.Case.Row (fun i : (Case F 1 d) => Mix.localCost i.T ((keyBits d) i) ((digits Δ d) i)) :=
    (hw.blocks.add hp).add (((hb.scale 4).add hw.long.row).add (ht.scale 4))
  exact (projectSize d Case.Child.parent.format (sourceSize d)).add hl.hosts

private theorem depthSize : Cost (fun i : (Case F 1 d) => (i.T.Depths ((keyBits d) i)).width) := by
  refine (Mixed.long Case.m (Short.long (keys_bound d).of_exp)).mono fun i => ?_
  rw [Format.width_vec, Format.width_addr]

private theorem netSize : Cost (fun i : (Case F 1 d) => (i.T.NetworkDepths ((keyBits d) i)).width) :=
  pair_budget d Case.Child.parent.format (depthSize d)

private theorem travelSize : Cost (fun i : (Case F 1 d) => (Mix.Travel i.T ((keyBits d) i)).width) :=
  pair_budget d (netSize d) (depthSize d)

private theorem nearSize : Cost (fun i : (Case F 1 d) => i.T.nearCost ((keyBits d) i)) := by
  have hq : Cost (fun i : (Case F 1 d) => (Format.vec i.T.scheme.d (Perm i.m)).width) := by
    refine ((Mixed.long Case.m hosts).left Case.slots.rate.short).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have h := projectSize d (netSize d) (pair_budget d (depthSize d) hq)
  have v := (hosts.add (keys_bound (F := F) d).long.of_exp).add Case.slots.rate.short.long
  exact h.add ((Mixed.long Case.m (((long_const 100).add v).pow 12)).scale 4)

private theorem gatherSize : Cost (fun i : (Case F 1 d) => Mix.gatherCost i.T ((keyBits d) i)) := by
  have hn : Cost (fun i : (Case F 1 d) => (i.T.Next ((keyBits d) i)).width) := by
    refine (Mixed.long Case.m (Case.slots.rate.short.long.mul (keys_bound d).long.of_exp)).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have h := travelSize (F := F) d
  exact (((h.scale 24).add (projectSize d h (netSize d))).add (nearSize d)).add
    (projectSize d (pair_budget d h hn) (vecSize d (windowWidth d).long.row))

private theorem waveSize : Cost (fun i : (Case F 1 d) => Mix.waveCost i.T ((keyBits d) i) ((digits Δ d) i) (i.height - t - i.a)) := by
  have hn : Short (fun i : (Case F 1 d) => i.height - t - i.a) :=
    height_short.mono (fun i => (Nat.sub_le ..).trans (Nat.sub_le ..))
  have h := (((netSize (F := F) d).scale 24).add (gatherSize d)).add (callWidth Δ d).long.row.hosts
  exact (projectSize d (netSize d) (depthSize d)).add (h.left hn)

private theorem profileSize : Cost (fun i : (Case F 1 d) => Mix.profileCost i.T ((keyBits d) i) ((digits Δ d) i)) := by
  have a := (headWidth (F := F) d).long.row
  have b : Phase.Case.Row (fun i : (Case F 1 d) => (Mixing.Num i.height i.T.profileBits).width) := by
    refine (Short.blocks (Case.bits.add counters)).mono fun i => ?_
    rw [Format.width_vec, Format.width_addr]
  have sides := pair_budget d (vecSize d a) (vecSize d b)
  have rows : Cost (fun i : (Case F 1 d) => (i.T.profileShape ((keyBits d) i)).width) :=
    vecSize d ((a.add b).mono (fun _ => (Format.width_pair ..).le))
  have w := callWidth (F := F) Δ d
  have n := netSize (F := F) d
  have h₁ := ((projectSize d n (travelSize d)).add (gatherSize d)).add w.long.row.hosts
  have h₂ := (projectSize d n (sourceSize d)).add w.blocks.hosts
  exact (((n.scale 20).add h₁).add h₂).add (projectSize d sides rows)

theorem summaryCost : Cost (fun i : (Case F 1 d) =>
    Mix.cost i.T ((keyBits d) i) (indices i.S i.r i.R Δ) (i.height - t - i.a)) := by
  have hs := vecSize d (stats_bound (F := F) d).long.row
  have hf := pair_budget d Case.Child.parent.format hs
  have hb := pair_budget d hf (depthSize d)
  have h := ((Case.Child.parent.format.scale 48).add (tallySize (F := F) Δ d)).add (hf.scale 24)
  have h' := ((h.add (projectSize d hf (netSize d))).add (waveSize Δ t d)).add (hb.scale 20)
  have h'' := (h'.add (projectSize d hb (netSize d))).add (profileSize Δ d)
  refine ((h''.add (profile_cost Δ d)).add (projectSize d hb hs)).mono fun i => ?_
  unfold Mix.cost
  rw [add_assoc _ (Mixing.extractionCost ..)]

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type}

private theorem graph_le (D : Template F) : (Tile.graph D).width ≤ D.format.width := by
  rw [Template.width]
  simp only [Tile.graph, Neighborhood.Rows, Group.Flags, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit, ← mul_add]
  apply Nat.mul_le_mul_left
  ring_nf
  omega

variable [Field F] [Fintype F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)

theorem graph_bound : Cost (fun i : (Case F 1 d) => (Tile.graph ((child P Δ t d) i)).width) :=
  (child_bound P Δ t d).format.mono (fun i => graph_le ((child P Δ t d) i))

theorem whole_bound : Cost (fun i : (Case F 1 d) => (Tile.whole i.T ((child P Δ t d) i)).width) := by
  have H := child_bound P Δ t d
  exact pair_budget d H.format (H.controls (k := fun _ => 0) (short_const 1))

theorem printCost_bound {H : (Case F 1 d) → ℕ} (hs : Cost H) : Cost (fun i : (Case F 1 d) =>
    Tile.printCost i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i) ((expansion P Δ d) i) (readCost P Δ t d i) (H i)) := by
  have hd := child_bound P Δ t d
  have hbody := carry_blocks P Δ t d (answer_bound P Δ t d)
  have hj := (pair_budget d (graph_bound P Δ t d) hbody).add ((whole_bound P Δ t d).scale 2)
  have hg := hd.cost (hd.layer ((short_const 1).add (printWidth_bound P Δ t d)))
  have hw := (((pair_bound d).scale 20).add hs).add (windowCost_bound P Δ t d)
  exact (hw.add hg).add (hj.scale 4)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Packing Assembly Assembly.History.Reset Phase Phase.Case Coloring

variable {F : Type} [Field F] [Fintype F] {Y l : ℕ} (P : Rotor F Y l) (Δ t d : ℕ)

theorem vertex_bound : Short (fun i : (Case F 1 d) => (Tile.vertexFormat i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i) ((expansion P Δ d) i)).width) := by
  refine ((short_const 1).add (sample_bound P Δ d)).mono fun i => ?_
  rw [Format.width_pair, Format.width_bit]

theorem suffix_bound : Short (fun i : (Case F 1 d) => (History.Reset.Child.Suffix i.T.scheme.d ((expansion P Δ d) i) ((child P Δ t d) i).scheme.d).width) := by
  have H := child_bound P Δ t d
  have addr := ((Case.slots.rate.short.of_exp.add (short_const 1)).add H.growth.of_exp)
  refine ((short_const 2).add (H.neighbors.mul ((short_const 2).add addr))).mono fun i => ?_
  simp only [History.Reset.Child.Suffix, Format.width_pair, Format.width_vec, Format.width_addr]
  rw [Format.width_bit]
  rw [Format.width_addr]

theorem headerWidth_bound : Short (fun i : (Case F 1 d) => Tile.headerWidth i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i) ((expansion P Δ d) i)) :=
  (vertex_bound P Δ t d).add (suffix_bound P Δ t d)

theorem request_bound : Cost (fun i : (Case F 1 d) => (Tile.request i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i) ((expansion P Δ d) i)).width) := by
  have nav : Cost (fun i : (Case F 1 d) => (Neighborhood.Rows i.m i.T.scheme.d).width) := by
    refine (Mixed.long Case.m (Case.slots.rate.short.long.mul hosts)).mono fun i => ?_
    rw [Format.width_vec, Format.width_vec, Format.width_addr]
  have keys' : Cost (fun i : (Case F 1 d) =>
      (Format.vec (i.m + (expansion P Δ d) i) (Tile.vertexFormat i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i) ((expansion P Δ d) i))).width) := by
    refine ((vertex_bound P Δ t d).long.row.expand (child_factor P Δ d).rate.short).mono fun i => ?_
    rw [Format.width_vec]
  exact pair_budget d nav keys'

theorem keyCost_bound : Cost (fun i : (Case F 1 d) =>
    Tile.headerCost i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i) ((expansion P Δ d) i) (readCost P Δ t d i)) := by
  have query := carry_blocks P Δ t d (sample_bound P Δ d)
  have init := (((pair_bound d).add query).add (request_bound P Δ t d)).scale 100
  have gate := ((short_const 1).add (headerWidth_bound P Δ t d))
  exact (init.add (windowCost_bound P Δ t d)).add
    ((Short.long gate).row.expand (child_factor P Δ d).rate.short)

theorem headerCost_bound : Cost (fun i : (Case F 1 d) =>
    Tile.headerCost i.T ((child P Δ t d) i) ((keyBits d) i) ((depth d) i) ((expansion P Δ d) i) (readCost P Δ t d i) +
      4 * History.Reset.Child.buildCost i.m i.T.scheme.d ((expansion P Δ d) i) ((child P Δ t d) i).scheme.d) := by
  have old : Long (fun i : (Case F 1 d) => 2 ^ i.T.scheme.d) := Case.slots.rate.short.long
  have H := child_bound P Δ t d
  have grow : Long (fun i : (Case F 1 d) => 2 ^ (expansion P Δ d) i) := H.growth.long
  have new : Long (fun i : (Case F 1 d) => 2 ^ ((child P Δ t d) i).scheme.d) := H.neighbors.long
  have head := ((long_const 1000).mul grow).mul new
  have tail' := ((long_const 4).add grow.of_exp).add hosts
  have h := Mixed.long Case.m (((head.mul old).mul ((long_const 2).add old.of_exp)).mul tail')
  refine ((keyCost_bound P Δ t d).add (h.scale 4)).mono fun i => ?_
  unfold History.Reset.Child.buildCost
  rw [pow_add, pow_add, pow_add]
  exact le_of_eq (by ring)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end
end

section

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

omit [NeZero Y] [NeZero l] in
theorem gain_eq (t : ℕ) (R : Budget) (z : ℕ) :
    89 * ((2 : ℝ) ^ t * (R.load * z : ℕ)) = (gain t * R.load : ℕ) * (z : ℝ) := by
  simp only [gain, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]

theorem estimates :
    (∀ x y, (((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost))))).diagram.eval x y = q.val.G.diagram.eval x y) ∧
    (((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost))))).Bounded 3 (3 + terminalWidth ((degreeBound S T Δ)) Y) ((((gain t * R.load)) : ℕ) * (S.z : ℝ)) ∧
    ((((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost))))).X : ℝ) ≤ 2 * resetWidth κ l * R.width + 2 * resetWidth κ l * (S.fringe.Z + σ) ∧
    S.first.Preserves ((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost)))) ∧ ((((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost))))).mass : ℝ) ≤ R.mass + 2 * R.width ∧
    S.first.Tracks ((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost)))) ((resetPositions P Δ + 1) * R.reach) := by
  obtain ⟨eval, _, bounds, width, preserve, mass, tracks⟩ := (((poll h s hk q))).bounds P ((fits h s hk q P hc cost)) (slack h s hk q)
  refine ⟨eval, ?_, ?_, q.val.preserved.trans preserve, ?_,
    q.property.tracks.trans tracks h.height (Nat.sub_le ..)⟩
  · rw [← gain_eq]; exact bounds
  · have hσ : 0 ≤ σ :=
      nonneg_of_mul_nonneg_left (le_trans (by positivity) h.slack) (by positivity)
    have hc' : 0 ≤ resetWidth κ l := by unfold resetWidth; positivity
    refine width.trans ?_
    calc
      _ ≤ resetWidth κ l * (2 * σ + 2 * R.width + 2 * S.fringe.Z) :=
        mul_le_mul_of_nonneg_left (add_le_add_left
          (add_le_add (by linarith only [hσ]) (mul_le_mul_of_nonneg_left q.property.width (by norm_num))) _) hc'
      _ = _ := by ring
  · rw [mass]
    change ((q.val.G.mass + 2 * q.val.G.X : ℕ) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add q.property.mass (mul_le_mul_of_nonneg_left q.property.width (by norm_num))

theorem mass : (((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost))))).mass ≤ S.cap :=
  Nat.cast_le.mp ((estimates h s hk q P hc cost).2.2.2.2.1.trans h.history)

theorem valid : (meter S t R).Valid ((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost)))) := by
  have hU := (Nat.le_of_dvd h.vpos h.divides).trans h.ceiling
  have hn : 2 ^ S.discount * ((gain t * R.load)) * S.z < 2 ^ (c S t R) :=
    (Nat.mul_le_mul_left _ hU).trans_lt (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))
  have ht : (2 : ℝ) ^ S.discount * ((((gain t * R.load)) : ℕ) * (S.z : ℝ)) < 2 ^ (c S t R) := by
    rw [← mul_assoc]
    exact_mod_cast hn
  have scale : (((gain t * R.load)) : ℕ) * (S.z : ℝ) < 1 * (2 : ℝ) ^ (c S t R) := by
    rw [one_mul]
    exact (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_lt ht
  exact Template.Meter.valid_of_charge ((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost)))) (c S t R) _ (mass h s hk q P hc cost)
    (estimates h s hk q P hc cost).2.1.2.2 scale ht (fun _ => ⟨1, Nat.cast_one.symm⟩)

omit [NeZero Y] [NeZero l] in
private theorem widths (j : q.val.encodes.post.toPresentation.BorderSpan) :
    q.val.encodes.post.toPresentation.borderWidth j = S.U :=
  q.val.exterior_width _ j.property.2 j.property.1

theorem room (v : Cell ((T.scheme.h - r)) × (((History.Reset.Setup.result ((poll h s hk q)) P ((fits h s hk q P hc cost))))).vertex) :
    Fintype.card (History.Reset.Visible q.val.encodes.post ((History.Reset.Setup.result ((poll h s hk q)) P ((fits h s hk q P hc cost)))) v) ≤ 2 ^ (e t R) := by
  have ht := History.Reset.seats_fit q.val.encodes.post ((History.Reset.Setup.result ((poll h s hk q)) P ((fits h s hk q P hc cost)))) v h.zpos (Nat.le_of_dvd h.vpos h.divides)
    (fun j => h.ceiling.trans_eq (widths q j).symm) (gain_eq t R S.z).le
  exact ht.2.2.trans (Nat.le_pow_clog (by decide) _)

theorem ready [Fintype F] (A : History.Reset.Allocation q.val.encodes.post ((History.Reset.Setup.result ((poll h s hk q)) P ((fits h s hk q P hc cost)))) (((next P S T u Δ t R ((T.scheme.h - r))))).scheme)
    (nav : B (((next P S T u Δ t R ((T.scheme.h - r))))).scheme.m → B (((next P S T u Δ t R ((T.scheme.h - r))))).scheme.d → B (((next P S T u Δ t R ((T.scheme.h - r))))).scheme.m)
    (hop : ∀ (i : (((History.Reset.Setup.result ((poll h s hk q)) P ((fits h s hk q P hc cost))))).Survivors) z,
      let host := History.Reset.Allocation.endHost (q := ((History.Reset.Setup.result ((poll h s hk q)) P ((fits h s hk q P hc cost)))))
      nav (A.host (host i z)) (A.index (host i z) (host i (!z))) = A.host (host i (!z))) :
    (((book S T u t R))).Ready A nav := by
  have tag : History.Reset.Charged q.val.encodes.post (((book S T u t R))).ord S.z R.tag :=
    fun v => q.property.tagged v.1 v.2
  apply (((book S T u t R))).ready A nav _ hop ((((poll h s hk q))).result_simple P ((fits h s hk q P hc cost))) q.property.neutral
    tag h.zpos (Nat.le_of_dvd h.vpos h.divides) (fun j => h.ceiling.trans_eq (widths q j).symm)
    (mass h s hk q P hc cost) (gain_eq t R S.z).le (Nat.le_pow_clog (by decide) _) le_rfl
  intro j
  exact History.Reset.Book.represent T.scheme u (e t R) (cap S T t R) T.order {S.U}
    (Finset.mem_singleton.mpr (widths q j))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

omit [Fintype F] in
private theorem swept (M : Snapshot.Data S T u) (B : Budget) {D c : ℕ} (ht : c ≤ B.tag)
    (live : Nonempty M.G.V) (tag : History.Reset.Charged M.encodes.post T.order S.z c)
    (bd : M.G.Bounded 3 D (B.load * S.z)) (tracks : S.first.Tracks M.G B.reach)
    (width : (M.G.X : ℝ) ≤ B.width) (mass : (M.G.mass : ℝ) ≤ B.mass) : Ready 3 B M.sweep := by
  refine ⟨live, M.sweep_neutral, ?_, ⟨bd.1, ?_, bd.2.2⟩, tracks, width, mass⟩
  · apply (M.sweep_tagged _).mpr
    intro v j hv
    exact (tag (v, j) hv).trans (Nat.mul_le_mul_right _ ht)
  · intro j
    have he : Fintype.card M.sweep.G.V ≤ 2 ^ T.scheme.m := by
      simpa using Fintype.card_le_of_injective _ M.sweep.encodes.post.host.injective
    exact (Finset.card_le_univ _).trans (he.trans (Nat.le_add_left _ _))

structure Print where
  rows : (((next P S T u Δ t R ((T.scheme.h - r))))).format.obj
  encodes : (((next P S T u Δ t R ((T.scheme.h - r))))).Encodes rows ((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost))))
  move : Trail.Move T.scheme (((next P S T u Δ t R ((T.scheme.h - r))))).scheme 0
  agrees : move.Agrees q.val.encodes.post.toPresentation encodes.post.toPresentation
  charged : History.Reset.Charged encodes.post (((next P S T u Δ t R ((T.scheme.h - r))))).order S.z (R.tag + added S T Δ t R Y)

namespace Print

variable {h s hk q P hc cost} (m : Print h s hk q P hc cost)
  (hr : resetPositions P Δ + 1 ≤ K)

def result : Snapshot.Data S ((next P S T u Δ t R ((T.scheme.h - r)))) u where
  rows := m.rows
  G := ((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost))))
  encodes := m.encodes
  trail := m.move.update S.d q.val.trail
  tracks := by
    obtain ⟨_, _, _, preserve, _, tracks⟩ := estimates h s hk q P hc cost
    have slots : 0 < S.d := by
      have hk' : 0 < K := (Nat.two_pow_pos _).trans_le hk
      exact (Nat.mul_pos (by norm_num) (Nat.mul_pos hk' h.reach)).trans_le h.origins
    have hu := h.vpos.trans_le h.ceiling
    refine q.val.tracks.update m.agrees hu slots ?_
    intro v
    exact (S.origins ((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost)))) m.encodes.post preserve (tracks.mono (Nat.mul_le_mul_right _ hr))
      hu h.trivalent v).trans h.origins
  preserved := (estimates h s hk q P hc cost).2.2.2.1

set_option maxHeartbeats 750000 in
theorem preserved (hg : gain t ≤ K) (ht : added S T Δ t R Y ≤ (Phase.rate S T r R) ^ K) :
    Ready 3 (Phase.after S T r R K (2 * resetWidth κ l) (2 * resetWidth κ l) σ) (m.result hr).sweep := by
  obtain ⟨_, bounds, width, _, mass, tracks⟩ := estimates h s hk q P hc cost
  let E := m.result hr
  have live : Nonempty (((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost))))).V := ⟨((((History.Reset.Setup.result ((poll h s hk q)) P ((fits h s hk q P hc cost))))).owner (Classical.choice q.property.live, 0)).2⟩
  have bd : (((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost))))).Bounded 3 (3 + terminalWidth (degreeBound S T Δ) Y) ((K * R.load : ℕ) * (S.z : ℝ)) :=
    ⟨bounds.1, bounds.2.1, fun v j => (bounds.2.2 v j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hg)) (Nat.cast_nonneg _))⟩
  exact swept E _ (Nat.add_le_add_left ht R.tag) live m.charged bd
    (tracks.mono (Nat.mul_le_mul_right R.reach hr)) width mass

end Print
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

def assemble (A : (((poll h s hk q))).Layout P ((fits h s hk q P hc cost)) ((book S T u t R)) (T.scheme.m + (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r))))) (History.Reset.Child.width ((degreeBound S T Δ)) Y T.full)) (g : (History.Reset.Child.Graph (T.scheme.m + (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r))))) (History.Reset.Child.width ((degreeBound S T Δ)) Y T.full)).obj)
    (blk : A.block = (cellIndex ((T.scheme.h - r))).toEmbedding)
    (parent : ∀ i, ((History.Reset.Setup.parent T (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r)))))) (A.host i) = q.val.encodes.post.host ((((History.Reset.Setup.result ((poll h s hk q)) P ((fits h s hk q P hc cost))))).origin i))
    (head : History.Reset.Child.Describes (m:=(T.scheme.m + (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r)))))) (d:=(History.Reset.Child.width ((degreeBound S T Δ)) Y T.full)) T.full ((History.Reset.Setup.graph ((poll h s hk q)) P ((fits h s hk q P hc cost)))) A.host A.index g) :
    Print h s hk q P hc cost := by
  have H := ready h s hk q P hc cost A g.1 (History.Reset.Setup.hop A g head)
  refine ⟨History.Reset.Setup.printed ((meter S t R)) A g,
    History.Reset.Setup.outputEncodes ((meter S t R)) A g H blk head (valid h s hk q P hc cost),
    A.move ((History.Reset.Setup.parent T (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r)))))), A.move_agrees H.lengths H.agrees ((History.Reset.Setup.parent T (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r)))))) parent, ?_⟩
  have tag : History.Reset.Charged q.val.encodes.post (((book S T u t R))).ord S.z R.tag :=
    fun v => q.property.tagged v.1 v.2
  have floor : ∀ j, u ≤ q.val.encodes.post.toPresentation.borderWidth j :=
    fun j => h.ceiling.trans_eq (q.val.exterior_width _ j.property.2 j.property.1).symm
  rw [added, ← add_assoc]
  exact H.charged tag h.zpos (Nat.le_of_dvd h.vpos h.divides) floor

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T N : Template F}
  {u Δ : ℕ} {R R' : Budget} {L : Set (Table F)} {k size : ℕ}

private theorem transfer (f : ((frame S T u Δ R)).state → Snapshot.Data S N u)
    (hr : ∀ i, Ready 3 R' (f i).sweep)
    (he : ∀ i x y, (f i).G.diagram.eval x y = i.val.G.diagram.eval x y)
    (net : Assembly.Computes F k L (S.format T) (S.format N) (fun i => i.val.code)
      (fun i => (f i).code) (fun _ => 1) size)
    (hk : 3 ≤ k) (hw : 2 * N.scheme.ℓ ≤ k) (hs : Snapshot.sweepTable N ∈ L) :
    Transforms F k L (frame S T u Δ R) (frame S N.sweep u 3 R') (size + Snapshot.sweepCost S N) := by
  let W := Snapshot.restrict (fun j : Snapshot.Data S N u => Ready 3 R' j.sweep)
  have hw' : Transforms F k L (frame S T u Δ R) W size := by
    obtain ⟨g, ng, hg⟩ := net
    refine ⟨g, ng, fun i => ⟨Unit, inferInstance, fun _ => ⟨f i, hr i⟩, fun _ => 1, ?_, ?_⟩⟩
    · intro x y
      rw [Fintype.sum_unique, one_mul]
      exact (he i x y).symm
    · intro x y r
      rw [Fintype.sum_unique]
      exact hg i r
  exact hw'.comp (Snapshot.sweep (fun _ h => h) hk hw hs)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

structure Writer (few arity size : ℕ) where
  emit : ∀ q, Print h s hk q P hc cost
  scale : ℕ
  labels : Finset (Table F)
  count : labels.card ≤ few
  bound : ∀ i ∈ labels, Processor.arity i ≤ arity
  net : Assembly.Computes F scale (Allowed F w ∪ (labels : Set (Table F))) (S.format T) (S.format ((next P S T u Δ t R (T.scheme.h - r))))
    (fun i => i.val.code) (fun i => ((emit i).rows, (emit i).move.update S.d i.val.trail)) (fun _ => 1) size

namespace Writer
variable {h s hk P hc cost} {few arity size : ℕ} (z : Writer h s hk P hc cost few arity size)

theorem finish (hr : resetPositions P Δ + 1 ≤ K) (hg : gain t ≤ K)
    (ht : added S T Δ t R Y ≤ (Phase.rate S T r R) ^ K) :
    Transforms F (3 + 2 * (((next P S T u Δ t R (T.scheme.h - r)))).scheme.ℓ + z.scale)
      (Allowed F w ∪ (↑(insert (Snapshot.sweepTable ((next P S T u Δ t R (T.scheme.h - r)))) z.labels) : Set (Table F)))
      (frame S T u Δ R) (frame S (((next P S T u Δ t R (T.scheme.h - r)))).sweep u 3 (Phase.after S T r R K (2 * resetWidth κ l) (2 * resetWidth κ l) σ)) (size + Snapshot.sweepCost S ((next P S T u Δ t R (T.scheme.h - r)))) := by
  let k := 3 + 2 * (((next P S T u Δ t R (T.scheme.h - r)))).scheme.ℓ + z.scale
  let L := Allowed F w ∪ (↑(insert (Snapshot.sweepTable ((next P S T u Δ t R (T.scheme.h - r)))) z.labels) : Set (Table F))
  let f (i : (frame S T u Δ R).state) := (z.emit i).result hr
  have net : Assembly.Computes F k L (S.format T) (S.format ((next P S T u Δ t R (T.scheme.h - r)))) (fun i => i.val.code)
      (fun i => (f i).code) (fun _ => 1) size := by
    obtain ⟨g, hg, eqn⟩ := z.net
    exact ⟨g, hg.widen (Nat.le_add_left ..) (Set.union_subset_union_right _ (fun _ ht =>
      Finset.mem_insert_of_mem ht)), eqn⟩
  exact transfer f (fun i => (z.emit i).preserved hr hg ht)
    (fun i => (estimates h s hk i P hc cost).1) net
    ((Nat.le_add_right ..).trans (Nat.le_add_right ..))
    ((Nat.le_add_left ..).trans (Nat.le_add_right ..)) (Or.inr (Finset.mem_insert_self ..))

end Writer
end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Phase Phase.Case Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {S : Setup F x y} {T : Template F}
  {u d : ℕ} {R : Budget} {w r K : ℕ} {σ : ℝ}

abbrev sample (h : Input S T R w r 1 u u d K σ) : Case F 1 d :=
  ⟨x, y, S, T, R, w, r, u, u, K, σ, h⟩

variable [Fintype F] {Y l : ℕ} [NeZero Y] [NeZero l] {Δ t : ℕ}
  (P : Rotor F Y l) (s : Slice Δ Y l t) {κ : ℝ}
  (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

theorem rule_of_bounds {few arity size : (Case F 1 d) → ℕ} (M : ℕ)
    (hcount : Short few) (hwidth : Short arity) (hsize : Cost size)
    (build : ∀ {x y : Wire} {S : Setup F x y} {T : Template F} {R : Budget}
      {w r u K : ℕ} {σ : ℝ} (h : Input S T R w r 1 u u d K σ) (hk : 2 ^ t ≤ K), M ≤ K →
      Nonempty (Writer h s hk P hc cost (few (sample h)) (arity (sample h)) (size (sample h)))) :
    ∃ K, 0 < K ∧ Phase F Δ 3 d 2 1 K (2 * resetWidth κ l) (2 * resetWidth κ l) := by
  have child := child_bound P Δ t d
  obtain ⟨j₁, h₁⟩ := (added_bound (F := F) Δ t d Y).bound
  obtain ⟨j₂, h₂⟩ := (spans_bound (F := F) t d).bound
  obtain ⟨j₃, h₃⟩ := (meter_bound (F := F) t d).bound
  obtain ⟨j₄, h₄⟩ := bits_bound P Δ t d
  obtain ⟨j₅, h₅⟩ := (hcount.add (short_const 1)).bound
  obtain ⟨j₆, h₆⟩ := (hwidth.add (child.bits.add child.bits)).bound
  obtain ⟨j₇, h₇⟩ := hsize.add child.sweep
  let K := M + (resetPositions P Δ + 1) + Nat.clog 2 (resetPositions P Δ)
    + gain t + 2 ^ t + j₁ + j₂ + j₃ + j₄ + j₅ + j₆ + j₇
  have hp := Nat.two_pow_pos t
  have hk : 2 ^ t ≤ K := by unfold K; omega
  refine ⟨K, hp.trans_le hk, ?_⟩
  intro x y S T R w r u v σ h
  have he : u = v := h.units.trans (one_mul _)
  subst v
  let i := sample h
  let N := next P S T u Δ t R (T.scheme.h - r)
  obtain ⟨z⟩ := build h hk (by unfold K; omega)
  have raised {n j : ℕ} (hn : 2 ≤ n) (hj : j ≤ K) : n ^ j ≤ n ^ K :=
    Nat.pow_le_pow_right (by omega) hj
  have ht := (h₁ i).trans (raised i.rate_two (by unfold K; omega))
  have run := z.finish (by unfold K; omega) (by unfold K; omega) ht
  refine ⟨⟨N.sweep, Nat.sub_add_cancel h.group, Nat.le_add_right .., ?_, (child_degree Δ d i).le,
    h.core, rfl, ?_, ?_, ?_, insert (Snapshot.sweepTable N) z.labels, ?_, ?_, _, _, ?_, run⟩⟩
  · change T.scheme.m + (T.scheme.h - (T.scheme.h - r) + Nat.clog 2 (resetPositions P Δ)) ≤ _
    rw [Nat.sub_sub_self h.group]
    unfold K
    omega
  · exact (h₂ i).trans (raised i.base_two (by unfold K; omega))
  · exact (h₃ i).trans (raised i.base_two (by unfold K; omega))
  · exact (h₄ i).trans (Nat.mul_le_mul_left _ (raised i.rate_two (by unfold K; omega)))
  · exact (Finset.card_insert_le ..).trans ((Nat.add_le_add_right z.count 1).trans
      ((h₅ i).trans (raised i.short_two (by unfold K; omega))))
  · intro k hmem
    refine le_trans ?_ ((h₆ i).trans (raised i.short_two (by unfold K; omega)))
    change Processor.arity k ≤ arity i + (N.scheme.ℓ + N.scheme.ℓ)
    rcases Finset.mem_insert.mp hmem with rfl | h'
    · simp only [Snapshot.sweepTable, Processor.arity, weightTable, Assembly.lookup, wd_word, Format.width_addr]
      exact Nat.le_add_left ..
    · exact (z.bound k h').trans (Nat.le_add_right ..)
  · exact (h₇ i).trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (raised i.long_two (by unfold K; omega)))
      (Nat.mul_le_mul_left _ (raised i.short_two (by unfold K; omega))))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

open History.Reset

abbrev board := History.Reset.electedBoard q.val.encodes (ok h s hk q) s.enough s.space (unit h s)

include h in
omit [Fintype F] in
theorem access (j v scale : ℕ) (hj : j ≤ K * (S.h + 1)) (L : Set (Table F))
    (hw : 2 * 2 ^ (2 * w) * (4 * w) ≤ scale) :
    Access F scale (Allowed F w ∪ L) (T.scheme.m + j) v (Beat.accessCost (T.scheme.m + j) v) := by
  have htop : T.scheme.m + j ≤ 2 * w := (Nat.add_le_add_left hj _).trans h.upper
  have pos : 0 < w := by
    have hh : 0 < K * (S.h + 1) := Nat.mul_pos h.positive (Nat.zero_lt_succ S.h)
    have := h.upper
    omega
  have big : 2 * 2 ^ (T.scheme.m + j) * (4 * w) ≤ scale :=
    (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) htop))).trans hw
  exact (exchange F v pos (h.lower.trans (Nat.le_add_right ..)) htop big).widen le_rfl
    (fun _ ht => Or.inl (sort_allowed ht))

abbrev issueWidth (i : Phase.Case F 1 d) :=
  Tile.printWidth i.T (next P i.S i.T i.u Δ t i.R i.a) (Nat.clog 2 (i.height + 1))
    (i.n + 8) (History.Reset.Child.extra P Δ i.n)

abbrev issueCost (i : Phase.Case F 1 d) (head : ℕ) :=
  let U := next P i.S i.T i.u Δ t i.R i.a
  let p := Nat.clog 2 (i.height + 1)
  Tile.printCost i.T U p (i.n + 8) (History.Reset.Child.extra P Δ i.n)
    (Beat.accessCost (i.m + i.T.scheme.d) (Tile.volume i.T U p (i.n + 8))) head

variable {h s hk q P hc cost}

abbrev Print.whole (z : Print h s hk q P hc cost) : (Tile.whole T ((next P S T u Δ t R ((T.scheme.h - r))))).obj :=
  (z.rows, z.move.commands)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

open History.Reset

structure LocalPrint where
  out : ∀ i : (((frame S T u Δ R))).state, Print h s hk i P hc cost
  nav : ∀ i : (((frame S T u Δ R))).state, (out i).move.nav = fun j _ => ((History.Reset.Setup.parent T (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r)))))) j
  fields : Tile.Local T ((next P S T u Δ t R ((T.scheme.h - r)))) (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - ((T.scheme.h - r)) + 8)) (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r)))) (Nat.sub_le ..) rfl
    (fun i : (((frame S T u Δ R))).state => (board h s hk i).tape) (fun i => (out i).whole)
  headers : (((frame S T u Δ R))).state → (Tile.headers T ((next P S T u Δ t R ((T.scheme.h - r)))) (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r))))).obj
  control : Tile.HeaderLocal T ((next P S T u Δ t R ((T.scheme.h - r)))) (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - ((T.scheme.h - r)) + 8)) (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r)))) (Nat.sub_le ..)
    (fun i : (((frame S T u Δ R))).state => (board h s hk i).tape) headers
  build : ∀ i : (((frame S T u Δ R))).state, Child.build T.scheme.m T.scheme.d (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r)))) (History.Reset.Child.width (degreeBound S T Δ) Y T.full)
    (T.nav i.val.rows, headers i) = Tile.header ((next P S T u Δ t R ((T.scheme.h - r)))) (out i).rows

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

open History.Reset

abbrev selection := History.Reset.Setup.Selection
  (poll h s hk) P (fun i => fits h s hk i P hc cost) (board h s hk)
  (book S T u t R) (meter S t R) (Nat.sub_le T.scheme.h r)

variable {h s hk P hc cost}

def arrange (A : selection h s hk P hc cost) : LocalPrint h s hk P hc cost where
  out i := assemble h s hk i P hc cost (A.layout i) (A.graph i)
    (A.placed i).block (A.placed i).parent (A.describes i)
  nav _ := rfl
  fields := by
    intro i
    have d := ok h s hk i
    exact A.fields (d.corePos.trans_le d.full) d.late (fun j => j.property.neutral)
      (fun j => ready h s hk j P hc cost (A.layout j) (A.graph j).1
        (History.Reset.Setup.hop _ _ (A.describes j))) i
  headers := A.headers
  control := A.control
  build := A.build

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

open History.Reset

abbrev setupWidth (i : Phase.Case F 1 d) := Template.Mix.arity i.T (keyBits d i) (indices i.S i.r i.R Δ)
abbrev setupCost (i : Phase.Case F 1 d) :=
  Template.Mix.cost i.T (keyBits d i) (indices i.S i.r i.R Δ) (i.height - t - i.a)
abbrev graphWidth (i : Phase.Case F 1 d) :=
  Tile.headerWidth i.T (child P Δ t d i) (keyBits d i) (depth d i) (expansion P Δ d i)
abbrev graphCost (i : Phase.Case F 1 d) :=
  Tile.headerCost i.T (child P Δ t d i) (keyBits d i) (depth d i) (expansion P Δ d i) (readCost P Δ t d i) +
    4 * Child.buildCost i.m i.T.scheme.d (expansion P Δ d i) (child P Δ t d i).scheme.d

abbrev width (i : Phase.Case F 1 d) := setupWidth (Δ:=Δ) i + graphWidth (Δ:=Δ) (t:=t) P i +
    issueWidth (Δ:=Δ) (t:=t) P i
abbrev total (i : Phase.Case F 1 d) := setupCost (Δ:=Δ) (t:=t) i +
    issueCost (Δ:=Δ) (t:=t) P i (graphCost (Δ:=Δ) (t:=t) P i) + applyCost i.S i.T (child P Δ t d i)

variable {h s hk P hc cost}

set_option maxHeartbeats 900000 in
theorem LocalPrint.write (L : LocalPrint h s hk P hc cost) (hd : d ≤ K) :
    Nonempty (Writer h s hk P hc cost 14 (width (Δ:=Δ) (t:=t) P (sample h)) (total (Δ:=Δ) (t:=t) P (sample h))) := by
  obtain ⟨body, gate, hbody, eqn, net⟩ := Tile.writer_net T ((next P S T u Δ t R ((T.scheme.h - r)))) (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - ((T.scheme.h - r)) + 8)) (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r)))) (Nat.sub_le ..) rfl
    (fun i : (((frame S T u Δ R))).state => (board h s hk i).tape) (fun i : (((frame S T u Δ R))).state => (L.out i).whole)
    L.headers L.fields L.control L.build (fun i => i.val.encodes.reciprocal) (by omega)
  let C : Template.Mix.Params :=
    ⟨((T.scheme.h - r)), u, Δ, degreeBound S T Δ, 2 ^ S.discount, Template.Encodes.margin Δ, (2 : ℝ) ^ t * (R.load * S.z : ℕ)⟩
  let keys := Template.Mix.keys T (Nat.clog 2 (T.scheme.h + 1)) (indices S r R Δ) C
  let labels := insert body (insert gate keys)
  let allow := Allowed F w ∪ (labels : Set (Table F))
  let g := Template.Mix.arity T (Nat.clog 2 (T.scheme.h + 1)) (indices S r R Δ)
  let f := Tile.headerWidth T ((next P S T u Δ t R ((T.scheme.h - r)))) (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - ((T.scheme.h - r)) + 8)) (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r))))
  let b := Tile.printWidth T ((next P S T u Δ t R ((T.scheme.h - r)))) (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - ((T.scheme.h - r)) + 8)) (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r))))
  let v := 3 + g + f + b + 2 * 2 ^ (2 * w) * (4 * w)
  have three : 3 ≤ v := by unfold v; omega
  have gf : g ≤ v := by unfold v; omega
  have ff : f ≤ v := by unfold v; omega
  have bf : b ≤ v := by unfold v; omega
  have acc := access h T.scheme.d (Tile.volume T ((next P S T u Δ t R ((T.scheme.h - r)))) (Nat.clog 2 (T.scheme.h + 1)) ((T.scheme.h - ((T.scheme.h - r)) + 8))) v
    (h.degree.trans (hd.trans (Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _))))
    (↑labels) (Nat.le_add_left ..)
  have pre : Assembly.Computes F v allow T.format (Tile.pair T (Nat.clog 2 (T.scheme.h + 1)))
      (fun i : (((frame S T u Δ R))).state => i.val.rows) (fun i => (board h s hk i).tape)
      (fun _ => 1) (setupCost (Δ:=Δ) (t:=t) (sample h)) := by
    have kernels : (keys : Set (Table F)) ⊆ allow :=
      fun _ ht => Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ht))
    have hkey : T.scheme.h < 2 ^ (Nat.clog 2 (T.scheme.h + 1)) := Nat.le_pow_clog (by decide : 1 < 2) _
    exact Assembly.Computes.of_map (Template.Mix.prepare_net T (Nat.clog 2 (T.scheme.h + 1)) (indices S r R Δ) C gf kernels t hkey) (fun _ => rfl)
  have both := net (L:=allow) three bf ff (Or.inr (Finset.mem_insert_self ..))
    (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))) acc
  have run := pre.comp both
  simp only [one_mul] at run
  have final := apply_net three (fun i : (((frame S T u Δ R))).state => i.val) (fun i => (L.out i).rows)
    (fun i => (L.out i).move) ((History.Reset.Setup.parent T (History.Reset.Child.extra P Δ (T.scheme.h - ((T.scheme.h - r)))))) L.nav run
  have count : labels.card ≤ 14 := by
    iterate 2
      apply (Finset.card_insert_le ..).trans
      apply Nat.add_le_add_right
    exact Template.Mix.few T (Nat.clog 2 (T.scheme.h + 1)) (indices S r R Δ) C
  have narrow : ∀ v ∈ labels, Processor.arity v ≤ g + f + b := by
    intro v hv
    simp only [labels, Finset.mem_insert] at hv
    rcases hv with rfl | rfl | hv
    · exact hbody.le.trans (Nat.le_add_left ..)
    · exact (eqn.le.trans (Nat.le_add_left ..)).trans (Nat.le_add_right ..)
    · exact ((Template.Mix.narrow T (Nat.clog 2 (T.scheme.h + 1)) (indices S r R Δ) C hv).trans (Nat.le_add_right ..)).trans (Nat.le_add_right ..)
  exact ⟨⟨L.out, v, labels, count, narrow, final⟩⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Phase Phase.Case
variable {F : Type} [Field F] [Fintype F]

theorem phase_of_local {Y l Δ t d : ℕ} [NeZero Y] [NeZero l] (P : Rotor F Y l)
    (s : Slice Δ Y l t) {κ : ℝ} (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)
    (build : ∀ {x y : Wire} {S : Setup F x y} {T : Template F} {R : Budget}
      {w r u K : ℕ} {σ : ℝ} (h : Input S T R w r 1 u u d K σ) (hk : 2 ^ t ≤ K),
      Nonempty (LocalPrint h s hk P hc cost)) :
    ∃ K, 0 < K ∧ Phase F Δ 3 d 2 1 K (2 * resetWidth κ l) (2 * resetWidth κ l) := by
  have hw : Short (width (Δ:=Δ) (t:=t) (d:=d) P) :=
    ((summaryWidth Δ d).add (headerWidth_bound P Δ t d)).add (printWidth_bound P Δ t d)
  have hm : Cost (total (Δ:=Δ) (t:=t) (d:=d) P) :=
    ((summaryCost Δ t d).add (printCost_bound P Δ t d (headerCost_bound P Δ t d))).add
      (applyCost_bound (child_bound P Δ t d))
  refine rule_of_bounds P s hc cost d (short_const 14) hw hm ?_
  intro x y S T R w r u K σ h hk hd
  obtain ⟨out⟩ := build h hk
  exact out.write hd

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Assembly Packing Coloring
open scoped Classical

variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} [NeZero Y] [NeZero l]
  {S : Setup F x y} {T : Template F} {u Δ t : ℕ} {R : Budget} {w r d K : ℕ} {σ κ : ℝ}
  (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K)
  (P : Rotor F Y l) (hc : 1 ≤ κ) (cost : (Fintype.card P.E : ℝ) ≤ κ * Y * l)

theorem choose_layout : Nonempty (LocalPrint h s hk P hc cost) := by
  have enough (i : (frame S T u Δ R).state) : (poll h s hk i).Room P (fits h s hk i P hc cost)
      (next P S T u Δ t R (T.scheme.h - r)).scheme := room h s hk i P hc cost
  let A : selection h s hk P hc cost := History.Reset.Setup.select
    (poll h s hk) P (fun i => fits h s hk i P hc cost) (board h s hk)
    (book S T u t R) (meter S t R) (Nat.sub_le T.scheme.h r) enough
  exact ⟨arrange A⟩

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore

namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Restore Packing

theorem resetRule (F : Type) [Field F] [Fintype F] : ResetRule F := by
  intro y w Δ P κ hw hΔ hy hc hcost
  let _ : NeZero w := ⟨hw.ne'⟩
  have cost : (Fintype.card P.E : ℝ) ≤ κ * (2 ^ y : ℕ) * w := by simpa only [Nat.cast_pow, Nat.cast_ofNat] using hcost
  obtain ⟨t, s⟩ := exists_slice Δ (2 ^ y) w hy hΔ
  refine ⟨2, fun d => phase_of_local P s hc cost ?_⟩
  intro x y S T R w r u K σ h hk
  exact choose_layout h s hk P hc cost

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end
end
