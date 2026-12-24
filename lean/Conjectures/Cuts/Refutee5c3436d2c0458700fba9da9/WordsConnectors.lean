import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.Params

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: connector blocks (Lemma 4.2)

A pair of letters at circular distance at most `H` has the form `{u, u + d}` with
`1 ≤ d ≤ H` (`exists_connRep`), and this representation is unique (`connRep_unique`).
For `1 ≤ k ≤ 20 H` put `s = s(d, k) = (4H + 1)(20H(d - 1) + k)` (`sConn`). The value `k` is
*admissible* (`Params.Admissible`) when both outer letters `u + 2s` and `u + 2s - d` lie in
`Y`. The block (`Params.connBlock`) is

  `(u + 2s, u, u + d, u + 2s - d)`,  with label `i = 2(u + s)` (`Params.connLabel`).

With the centre `c = u + s` the block is `(c + s, c - s, c - (s - d), c + (s - d))`
(`Params.connBlock_eq_radii`). Main results:

* `Params.cdist_outerA`, `Params.cdist_outerB` : both outer pairs are distant (`> H`);
* `Params.outerA_add`, `Params.add_outerB` : both outer pairs have sum `i`;
* `Params.cdist_mid` : the middle pair has circular distance `d`;
* `Params.card_admissible_ge` : at least `8H` values of `k` are admissible;
* `Params.card_connLabels_ge` : the admissible values give at least `8H` distinct labels;
* `Params.outer1_inj`, `Params.outer2_inj`, `Params.outer1_ne_outer2` : no distant pair is
  an outer pair of two different blocks (over all `u`, `d`, `k`);
* `sConn_sep` : inside one label, the radius intervals `[s - d, s]` of distinct blocks are
  separated by more than `3H`;
* `Params.connLabel_inj_left` : given the label, `d` and `k`, the letter `u` is determined.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

/-! ### The radius `s(d, k)` -/

/-- The index `20H(d - 1) + k` of the pair `(d, k)`. -/
def sIdx (d k : ℕ) : ℕ := 20 * constH * (d - 1) + k

/-- `s(d, k) = (4H + 1)(20H(d - 1) + k)`. -/
def sConn (d k : ℕ) : ℕ := (4 * constH + 1) * sIdx d k

theorem sConn_eq (d k : ℕ) :
    sConn d k = 400000000001 * (2000000000000 * (d - 1) + k) := by
  unfold sConn sIdx
  rw [constH_eq]

theorem sConn_dvd (d k : ℕ) : 4 * constH + 1 ∣ sConn d k := Dvd.intro _ rfl

/-- `4H + 1 ≤ s(d, k)` for `1 ≤ k`. -/
theorem sConn_ge {d k : ℕ} (hk1 : 1 ≤ k) : 4 * constH + 1 ≤ sConn d k := by
  rw [sConn_eq, constH_eq]
  omega

/-- `s(d, k) ≤ 10 ^ 35` in the parameter range. -/
theorem sConn_le {d k : ℕ} (hdH : d ≤ constH) (hk : k ≤ 20 * constH) :
    sConn d k ≤ 100000000000000000000000000000000000 := by
  rw [sConn_eq]
  rw [constH_eq] at hdH hk
  omega

/-- `2 s(d, k) ≡ 2k (mod 10)`. -/
theorem two_sConn_mod (d k : ℕ) : ∃ M, 2 * sConn d k = 2 * k + 10 * M :=
  ⟨80000000000 * k + 160000000000400000000000 * (d - 1), by rw [sConn_eq]; ring⟩

theorem sConn_mono {d k k' : ℕ} (h : k ≤ k') : sConn d k ≤ sConn d k' :=
  Nat.mul_le_mul_left _ (by unfold sIdx; omega)

/-- The index `20H(d - 1) + k` determines `(d, k)`. -/
theorem sIdx_inj {d d' k k' : ℕ} (hd1 : 1 ≤ d) (hd1' : 1 ≤ d') (hk1 : 1 ≤ k)
    (hk : k ≤ 20 * constH) (hk1' : 1 ≤ k') (hk' : k' ≤ 20 * constH) (h : sIdx d k = sIdx d' k') :
    d = d' ∧ k = k' := by
  unfold sIdx at h
  rw [constH_eq] at h hk hk'
  omega

/-- Distinct parameters give distinct radii. -/
theorem sConn_inj {d d' k k' : ℕ} (hk1 : 1 ≤ k) (hk : k ≤ 20 * constH) (hk1' : 1 ≤ k')
    (hk' : k' ≤ 20 * constH) (h : sConn d k = sConn d' k') (hd1 : 1 ≤ d) (hd1' : 1 ≤ d') :
    d = d' ∧ k = k' :=
  sIdx_inj hd1 hd1' hk1 hk hk1' hk' (Nat.eq_of_mul_eq_mul_left (by omega) h)

/-- `s(d, k) ≡ 0 (mod 4H + 1)`, so `s(d, k) ≠ s(d', k') - d'` for `1 ≤ d' ≤ H`. -/
theorem sConn_ne_sub {d d' k k' : ℕ} (hk1 : 1 ≤ k) (hd1' : 1 ≤ d') (hdH' : d' ≤ constH) :
    sConn d k ≠ sConn d' k' - d' := by
  intro h
  have hS := sConn_ge (d := d) hk1
  have e : sConn d' k' = sConn d k + d' := by omega
  have hdv : 4 * constH + 1 ∣ d' :=
    (Nat.dvd_add_right (sConn_dvd d k)).1 (by rw [← e]; exact sConn_dvd d' k')
  have := Nat.le_of_dvd (by omega) hdv
  omega

/-- Equal inner radii give equal parameters. -/
theorem sConn_sub_inj {d d' k k' : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ constH) (hd1' : 1 ≤ d')
    (hdH' : d' ≤ constH) (hk1 : 1 ≤ k) (hk : k ≤ 20 * constH) (hk1' : 1 ≤ k')
    (hk' : k' ≤ 20 * constH) (h : sConn d k - d = sConn d' k' - d') : d = d' ∧ k = k' := by
  have hS := sConn_ge (d := d) hk1
  have hS' := sConn_ge (d := d') hk1'
  have hdd : d = d' := by
    rcases le_total d d' with hle | hle
    · have e : sConn d' k' = sConn d k + (d' - d) := by omega
      have hdv : 4 * constH + 1 ∣ d' - d :=
        (Nat.dvd_add_right (sConn_dvd d k)).1 (by rw [← e]; exact sConn_dvd d' k')
      have := Nat.eq_zero_of_dvd_of_lt hdv (by omega)
      omega
    · have e : sConn d k = sConn d' k' + (d - d') := by omega
      have hdv : 4 * constH + 1 ∣ d - d' :=
        (Nat.dvd_add_right (sConn_dvd d' k')).1 (by rw [← e]; exact sConn_dvd d k)
      have := Nat.eq_zero_of_dvd_of_lt hdv (by omega)
      omega
  subst hdd
  exact sConn_inj hk1 hk hk1' hk' (by omega) hd1 hd1'

/-- Inside one label the radius intervals `[s - d, s]` of distinct blocks are separated by
more than `3H`. -/
theorem sConn_sep {d d' k k' : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ constH) (hd1' : 1 ≤ d')
    (hdH' : d' ≤ constH) (hk1 : 1 ≤ k) (hk : k ≤ 20 * constH) (hk1' : 1 ≤ k')
    (hk' : k' ≤ 20 * constH) (hne : (d, k) ≠ (d', k')) :
    sConn d k + 3 * constH < sConn d' k' - d' ∨ sConn d' k' + 3 * constH < sConn d k - d := by
  have hX : sIdx d k ≠ sIdx d' k' := by
    intro h
    obtain ⟨rfl, rfl⟩ := sIdx_inj hd1 hd1' hk1 hk hk1' hk' h
    exact hne rfl
  have hS := sConn_ge (d := d) hk1
  have hS' := sConn_ge (d := d') hk1'
  rcases Nat.lt_or_gt_of_ne hX with hlt | hlt
  · have := Nat.mul_le_mul_left (4 * constH + 1) (show sIdx d k + 1 ≤ sIdx d' k' by omega)
    have e1 : sConn d k = (4 * constH + 1) * sIdx d k := rfl
    have e2 : sConn d' k' = (4 * constH + 1) * sIdx d' k' := rfl
    rw [Nat.mul_add, Nat.mul_one] at this
    left
    omega
  · have := Nat.mul_le_mul_left (4 * constH + 1) (show sIdx d' k' + 1 ≤ sIdx d k by omega)
    have e1 : sConn d k = (4 * constH + 1) * sIdx d k := rfl
    have e2 : sConn d' k' = (4 * constH + 1) * sIdx d' k' := rfl
    rw [Nat.mul_add, Nat.mul_one] at this
    right
    omega

/-! ### Two counting facts -/

/-- Two runs of integers in `[1, M]`, each inside one residue class mod `5`, with the first
run entirely before the second, have at most `M / 5 + 2` elements together. -/
theorem card_add_card_le_of_runs {M : ℕ} {S T : Finset ℕ} (hS : S ⊆ Finset.Icc 1 M)
    (hT : T ⊆ Finset.Icc 1 M) (hS5 : ∀ a ∈ S, ∀ b ∈ S, a % 5 = b % 5)
    (hT5 : ∀ a ∈ T, ∀ b ∈ T, a % 5 = b % 5) (hST : ∀ a ∈ S, ∀ b ∈ T, a < b) :
    S.card + T.card ≤ M / 5 + 2 := by
  have hinjS : Set.InjOn (fun a : ℕ => a / 5) (S : Set ℕ) := by
    intro a ha b hb h
    have h' : a / 5 = b / 5 := h
    have := hS5 a ha b hb
    omega
  have hinjT : Set.InjOn (fun a : ℕ => a / 5) (T : Set ℕ) := by
    intro a ha b hb h
    have h' : a / 5 = b / 5 := h
    have := hT5 a ha b hb
    omega
  rw [← Finset.card_image_of_injOn hinjS, ← Finset.card_image_of_injOn hinjT,
    ← Finset.card_union_add_card_inter]
  have h1 : (S.image (fun a : ℕ => a / 5) ∪ T.image (fun a : ℕ => a / 5)).card ≤ M / 5 + 1 := by
    have hsub : S.image (fun a : ℕ => a / 5) ∪ T.image (fun a : ℕ => a / 5) ⊆
        Finset.range (M / 5 + 1) := by
      intro x hx
      rw [Finset.mem_union, Finset.mem_image, Finset.mem_image] at hx
      rw [Finset.mem_range]
      rcases hx with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩
      · have := Finset.mem_Icc.1 (hS ha)
        show a / 5 < M / 5 + 1
        omega
      · have := Finset.mem_Icc.1 (hT ha)
        show a / 5 < M / 5 + 1
        omega
    exact (Finset.card_le_card hsub).trans (by rw [Finset.card_range])
  have h2 : (S.image (fun a : ℕ => a / 5) ∩ T.image (fun a : ℕ => a / 5)).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro x hx y hy
    rw [Finset.mem_inter, Finset.mem_image, Finset.mem_image] at hx hy
    obtain ⟨⟨a1, ha1, hx1⟩, ⟨b1, hb1, hx2⟩⟩ := hx
    obtain ⟨⟨a2, ha2, hy1⟩, ⟨b2, hb2, hy2⟩⟩ := hy
    have e1 : a1 / 5 = x := hx1
    have e2 : b1 / 5 = x := hx2
    have e3 : a2 / 5 = y := hy1
    have e4 : b2 / 5 = y := hy2
    have := hST a1 ha1 b2 hb2
    have := hST a2 ha2 b1 hb1
    omega
  omega

/-! ### Small facts on `ZMod q` -/

theorem conn_natCast_eq_of_lt {q a b : ℕ} (hab : (a : ZMod q) = b) (ha : a < q) (hb : b < q) :
    a = b := by
  have := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

theorem cnorm_natCast_of_lt {q : ℕ} [NeZero q] {a : ℕ} (h0 : 0 < a) (h : a < q) :
    cnorm (a : ZMod q) = min a (q - a) := by
  unfold cnorm
  rw [ZMod.neg_val', ZMod.val_natCast_of_lt h, Nat.mod_eq_of_lt (by omega)]

namespace Params

variable (P : Params)

/-- Pairs `{c + a, c - a}` with `0 < a < q / 4` determine `c` and `a`. -/
theorem radial_eq {c c' : ZMod P.q} {a a' : ℕ} (ha : 0 < a) (ha' : 0 < a') (h4 : 4 * a < P.q)
    (h4' : 4 * a' < P.q)
    (h : s(c + (a : ZMod P.q), c - (a : ZMod P.q)) = s(c' + (a' : ZMod P.q), c' - (a' : ZMod P.q))) :
    c = c' ∧ a = a' := by
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have e : ((2 * a : ℕ) : ZMod P.q) = ((2 * a' : ℕ) : ZMod P.q) := by
      push_cast
      linear_combination h1 - h2
    have := conn_natCast_eq_of_lt e (by omega) (by omega)
    have haa : a = a' := by omega
    subst haa
    exact ⟨by linear_combination h1, rfl⟩
  · exfalso
    have e : ((2 * a + 2 * a' : ℕ) : ZMod P.q) = ((0 : ℕ) : ZMod P.q) := by
      push_cast
      linear_combination h1 - h2
    have := conn_natCast_eq_of_lt e (by omega) (by omega)
    omega

/-! ### Connector pairs -/

/-- Every pair of distinct letters at circular distance at most `H` is `{u, u + d}` with
`1 ≤ d ≤ H`. -/
theorem exists_connRep {y z : ZMod P.q} (hyz : y ≠ z) (hH : cdist y z ≤ constH) :
    ∃ u : ZMod P.q, ∃ d : ℕ, 1 ≤ d ∧ d ≤ constH ∧ s(y, z) = s(u, u + (d : ZMod P.q)) := by
  unfold cdist cnorm at hH
  rw [neg_sub] at hH
  rcases min_le_iff.1 hH with h | h
  · refine ⟨z, (y - z).val, ?_, h, ?_⟩
    · rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]
      exact hyz
    · rw [ZMod.natCast_zmod_val, show z + (y - z) = y by ring, Sym2.eq_swap]
  · refine ⟨y, (z - y).val, ?_, h, ?_⟩
    · rw [Nat.one_le_iff_ne_zero, Ne, ZMod.val_eq_zero, sub_eq_zero]
      exact hyz.symm
    · rw [ZMod.natCast_zmod_val, show y + (z - y) = z by ring]

/-- The representation `{u, u + d}`, `1 ≤ d ≤ H`, is unique. -/
theorem connRep_unique {u u' : ZMod P.q} {d d' : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ constH)
    (hd1' : 1 ≤ d') (hdH' : d' ≤ constH)
    (h : s(u, u + (d : ZMod P.q)) = s(u', u' + (d' : ZMod P.q))) : u = u' ∧ d = d' := by
  have hq := P.large_lit
  have hH := constH_eq
  rcases Sym2.eq_iff.1 h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · subst h1
    have e : (d : ZMod P.q) = d' := add_left_cancel h2
    exact ⟨rfl, conn_natCast_eq_of_lt e (by omega) (by omega)⟩
  · exfalso
    have e : ((d + d' : ℕ) : ZMod P.q) = ((0 : ℕ) : ZMod P.q) := by
      push_cast
      linear_combination h2 - h1
    have := conn_natCast_eq_of_lt e (by omega) (by omega)
    omega

/-! ### Blocks -/

/-- The first letter `u + 2s` of the block. -/
def outerA (u : ZMod P.q) (d k : ℕ) : ZMod P.q := u + 2 * (sConn d k : ZMod P.q)

/-- The last letter `u + 2s - d` of the block. -/
def outerB (u : ZMod P.q) (d k : ℕ) : ZMod P.q :=
  u + 2 * (sConn d k : ZMod P.q) - (d : ZMod P.q)

/-- The centre `c = u + s`; the label is `2c`. -/
def center (u : ZMod P.q) (d k : ℕ) : ZMod P.q := u + (sConn d k : ZMod P.q)

/-- The label `i = 2(u + s)` of the block. -/
def connLabel (u : ZMod P.q) (d k : ℕ) : ZMod P.q := 2 * (u + (sConn d k : ZMod P.q))

/-- The four-letter block `(u + 2s, u, u + d, u + 2s - d)`. -/
def connBlock (u : ZMod P.q) (d k : ℕ) : List (ZMod P.q) :=
  [P.outerA u d k, u, u + (d : ZMod P.q), P.outerB u d k]

/-- `k` is admissible when both outer letters are letters. -/
def Admissible (u : ZMod P.q) (d k : ℕ) : Prop :=
  P.outerA u d k ∈ P.Yset ∧ P.outerB u d k ∈ P.Yset

instance (u : ZMod P.q) (d : ℕ) : DecidablePred (P.Admissible u d) := fun k => by
  unfold Admissible
  infer_instance

/-- The first outer pair `{u + 2s, u}`. -/
def outer1 (u : ZMod P.q) (d k : ℕ) : Sym2 (ZMod P.q) := s(P.outerA u d k, u)

/-- The second outer pair `{u + d, u + 2s - d}`. -/
def outer2 (u : ZMod P.q) (d k : ℕ) : Sym2 (ZMod P.q) := s(u + (d : ZMod P.q), P.outerB u d k)

theorem connLabel_eq (u : ZMod P.q) (d k : ℕ) : P.connLabel u d k = 2 * P.center u d k := rfl

theorem connBlock_eq_radii (u : ZMod P.q) {d k : ℕ} (hle : d ≤ sConn d k) :
    P.connBlock u d k =
      [P.center u d k + (sConn d k : ZMod P.q), P.center u d k - (sConn d k : ZMod P.q),
        P.center u d k - ((sConn d k - d : ℕ) : ZMod P.q),
        P.center u d k + ((sConn d k - d : ℕ) : ZMod P.q)] := by
  unfold connBlock outerA outerB center
  rw [Nat.cast_sub hle]
  congr 1
  · ring
  congr 1
  · ring
  congr 1
  · ring
  congr 1
  ring

theorem outerA_add (u : ZMod P.q) (d k : ℕ) : P.outerA u d k + u = P.connLabel u d k := by
  unfold outerA connLabel
  ring

theorem add_outerB (u : ZMod P.q) (d k : ℕ) :
    u + (d : ZMod P.q) + P.outerB u d k = P.connLabel u d k := by
  unfold outerB connLabel
  ring

theorem outer1_eq (u : ZMod P.q) (d k : ℕ) :
    P.outer1 u d k = s(P.center u d k + (sConn d k : ZMod P.q),
      P.center u d k - (sConn d k : ZMod P.q)) := by
  unfold outer1 outerA center
  rw [show u + (sConn d k : ZMod P.q) + (sConn d k : ZMod P.q) = u + 2 * (sConn d k : ZMod P.q)
    by ring, show u + (sConn d k : ZMod P.q) - (sConn d k : ZMod P.q) = u by ring]

theorem outer2_eq (u : ZMod P.q) {d k : ℕ} (hle : d ≤ sConn d k) :
    P.outer2 u d k = s(P.center u d k + ((sConn d k - d : ℕ) : ZMod P.q),
      P.center u d k - ((sConn d k - d : ℕ) : ZMod P.q)) := by
  unfold outer2 outerB center
  rw [Nat.cast_sub hle,
    show u + (sConn d k : ZMod P.q) + ((sConn d k : ZMod P.q) - (d : ZMod P.q)) =
      u + 2 * (sConn d k : ZMod P.q) - (d : ZMod P.q) by ring,
    show u + (sConn d k : ZMod P.q) - ((sConn d k : ZMod P.q) - (d : ZMod P.q)) =
      u + (d : ZMod P.q) by ring, Sym2.eq_swap]

/-! ### Distances inside a block -/

theorem cdist_outerA (u : ZMod P.q) {d k : ℕ} (hdH : d ≤ constH) (hk1 : 1 ≤ k)
    (hk : k ≤ 20 * constH) : constH < cdist (P.outerA u d k) u := by
  have h1 := sConn_ge (d := d) hk1
  have h2 := sConn_le hdH hk
  have hq := P.large_lit
  have hH := constH_eq
  unfold cdist
  rw [show P.outerA u d k - u = ((2 * sConn d k : ℕ) : ZMod P.q) by
    unfold outerA
    push_cast
    ring]
  rw [cnorm_natCast_of_lt (by omega) (by omega)]
  omega

theorem cdist_outerB (u : ZMod P.q) {d k : ℕ} (hdH : d ≤ constH) (hk1 : 1 ≤ k)
    (hk : k ≤ 20 * constH) : constH < cdist (u + (d : ZMod P.q)) (P.outerB u d k) := by
  have h1 := sConn_ge (d := d) hk1
  have h2 := sConn_le hdH hk
  have hq := P.large_lit
  have hH := constH_eq
  have hle : d ≤ sConn d k := by omega
  unfold cdist
  rw [show u + (d : ZMod P.q) - P.outerB u d k = -((2 * (sConn d k - d) : ℕ) : ZMod P.q) by
    unfold outerB
    rw [Nat.cast_mul, Nat.cast_sub hle]
    push_cast
    ring]
  rw [cnorm_neg, cnorm_natCast_of_lt (by omega) (by omega)]
  omega

theorem cdist_mid (u : ZMod P.q) {d : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ constH) :
    cdist u (u + (d : ZMod P.q)) = d := by
  have hq := P.large_lit
  have hH := constH_eq
  unfold cdist
  rw [show u - (u + (d : ZMod P.q)) = -(d : ZMod P.q) by ring, cnorm_neg,
    cnorm_natCast_of_lt (by omega) (by omega)]
  omega

/-! ### Admissible values of `k` -/

/-- For a fixed start `u₀`, the letter `u₀ + 2 s(d, k)` fails to be a letter for at most
`4H + 2` values `1 ≤ k ≤ 20H`. -/
theorem card_bad_le (u₀ : ZMod P.q) {d : ℕ} (hdH : d ≤ constH) :
    ((Finset.Icc 1 (20 * constH)).filter
      (fun k => u₀ + 2 * (sConn d k : ZMod P.q) ∉ P.Yset)).card ≤ 4 * constH + 2 := by
  have hq := P.large_lit
  have hH := constH_eq
  have hu := ZMod.val_lt u₀
  have hval : ∀ k : ℕ, (u₀ + 2 * (sConn d k : ZMod P.q)).val = (u₀.val + 2 * sConn d k) % P.q := by
    intro k
    have e : ((u₀.val + 2 * sConn d k : ℕ) : ZMod P.q) = u₀ + 2 * (sConn d k : ZMod P.q) := by
      rw [Nat.cast_add, ZMod.natCast_zmod_val, Nat.cast_mul, Nat.cast_ofNat]
    rw [← e, ZMod.val_natCast]
  obtain ⟨bad, hbad⟩ : ∃ bad : Finset ℕ, bad = (Finset.Icc 1 (20 * constH)).filter
      (fun k => u₀ + 2 * (sConn d k : ZMod P.q) ∉ P.Yset) := ⟨_, rfl⟩
  rw [← hbad]
  have hmem : ∀ k ∈ bad, 1 ≤ k ∧ k ≤ 20 * constH ∧ (u₀.val + 2 * sConn d k) % P.q % 10 = 0 := by
    intro k hk
    rw [hbad, Finset.mem_filter, Finset.mem_Icc] at hk
    refine ⟨hk.1.1, hk.1.2, ?_⟩
    by_contra hc
    exact hk.2 (P.mem_Yset_of_mod _ (by rw [hval]; exact hc))
  have hsmall : ∀ k ∈ bad, u₀.val + 2 * sConn d k < 2 * P.q := by
    intro k hk
    have := sConn_le hdH (hmem k hk).2.1
    omega
  obtain ⟨S, hSdef⟩ : ∃ S : Finset ℕ, S = bad.filter (fun k => u₀.val + 2 * sConn d k < P.q) :=
    ⟨_, rfl⟩
  obtain ⟨T, hTdef⟩ : ∃ T : Finset ℕ, T = bad.filter (fun k => ¬ u₀.val + 2 * sConn d k < P.q) :=
    ⟨_, rfl⟩
  have hsplit : bad.card ≤ S.card + T.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le S T)
    intro k hk
    by_cases h : u₀.val + 2 * sConn d k < P.q
    · exact Finset.mem_union_left _ (by rw [hSdef]; exact Finset.mem_filter.2 ⟨hk, h⟩)
    · exact Finset.mem_union_right _ (by rw [hTdef]; exact Finset.mem_filter.2 ⟨hk, h⟩)
  have hS : ∀ k ∈ S, 1 ≤ k ∧ k ≤ 20 * constH ∧ (u₀.val + 2 * sConn d k) % 10 = 0 ∧
      u₀.val + 2 * sConn d k < P.q := by
    intro k hk
    rw [hSdef, Finset.mem_filter] at hk
    obtain ⟨h1, h2, h3⟩ := hmem k hk.1
    rw [Nat.mod_eq_of_lt hk.2] at h3
    exact ⟨h1, h2, h3, hk.2⟩
  have hT : ∀ k ∈ T, 1 ≤ k ∧ k ≤ 20 * constH ∧ (u₀.val + 2 * sConn d k - P.q) % 10 = 0 ∧
      P.q ≤ u₀.val + 2 * sConn d k := by
    intro k hk
    rw [hTdef, Finset.mem_filter] at hk
    obtain ⟨h1, h2, h3⟩ := hmem k hk.1
    have h4 := hsmall k hk.1
    have e : (u₀.val + 2 * sConn d k) % P.q = u₀.val + 2 * sConn d k - P.q := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [e] at h3
    exact ⟨h1, h2, h3, by omega⟩
  have key := card_add_card_le_of_runs (M := 20 * constH) (S := S) (T := T)
    (fun k hk => Finset.mem_Icc.2 ⟨(hS k hk).1, (hS k hk).2.1⟩)
    (fun k hk => Finset.mem_Icc.2 ⟨(hT k hk).1, (hT k hk).2.1⟩)
    (fun a ha b hb => by
      have h1 := (hS a ha).2.2.1
      have h2 := (hS b hb).2.2.1
      obtain ⟨Ma, hMa⟩ := two_sConn_mod d a
      obtain ⟨Mb, hMb⟩ := two_sConn_mod d b
      rw [hMa] at h1
      rw [hMb] at h2
      omega)
    (fun a ha b hb => by
      have h1 := (hT a ha).2.2.1
      have h2 := (hT b hb).2.2.1
      have h3 := (hT a ha).2.2.2
      have h4 := (hT b hb).2.2.2
      obtain ⟨Ma, hMa⟩ := two_sConn_mod d a
      obtain ⟨Mb, hMb⟩ := two_sConn_mod d b
      rw [hMa] at h1 h3
      rw [hMb] at h2 h4
      omega)
    (fun a ha b hb => by
      have h1 := (hS a ha).2.2.2
      have h2 := (hT b hb).2.2.2
      by_contra hc
      have := sConn_mono (d := d) (not_lt.1 hc)
      omega)
  omega

/-- At least `8H` values `1 ≤ k ≤ 20H` are admissible. -/
theorem card_admissible_ge (u : ZMod P.q) {d : ℕ} (hdH : d ≤ constH) :
    8 * constH ≤ ((Finset.Icc 1 (20 * constH)).filter (P.Admissible u d)).card := by
  have hH := constH_eq
  have hA := P.card_bad_le u hdH
  have hB := P.card_bad_le (u - (d : ZMod P.q)) hdH
  have hsub : Finset.Icc 1 (20 * constH) ⊆
      (Finset.Icc 1 (20 * constH)).filter (P.Admissible u d) ∪
        ((Finset.Icc 1 (20 * constH)).filter
            (fun k => u + 2 * (sConn d k : ZMod P.q) ∉ P.Yset) ∪
          (Finset.Icc 1 (20 * constH)).filter
            (fun k => u - (d : ZMod P.q) + 2 * (sConn d k : ZMod P.q) ∉ P.Yset)) := by
    intro k hk
    have hB' : P.outerB u d k = u - (d : ZMod P.q) + 2 * (sConn d k : ZMod P.q) := by
      unfold outerB
      ring
    by_cases h1 : P.outerA u d k ∈ P.Yset
    · by_cases h2 : P.outerB u d k ∈ P.Yset
      · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, (⟨h1, h2⟩ : P.Admissible u d k)⟩)
      · rw [hB'] at h2
        exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hk, h2⟩))
    · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hk, h1⟩))
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_union_le ((Finset.Icc 1 (20 * constH)).filter (P.Admissible u d))
    ((Finset.Icc 1 (20 * constH)).filter
        (fun k => u + 2 * (sConn d k : ZMod P.q) ∉ P.Yset) ∪
      (Finset.Icc 1 (20 * constH)).filter
        (fun k => u - (d : ZMod P.q) + 2 * (sConn d k : ZMod P.q) ∉ P.Yset))
  have h3 := Finset.card_union_le ((Finset.Icc 1 (20 * constH)).filter
        (fun k => u + 2 * (sConn d k : ZMod P.q) ∉ P.Yset))
      ((Finset.Icc 1 (20 * constH)).filter
        (fun k => u - (d : ZMod P.q) + 2 * (sConn d k : ZMod P.q) ∉ P.Yset))
  rw [Nat.card_Icc] at h1
  omega

/-! ### Labels -/

/-- Given the label, `d` and `k`, the letter `u` is determined. -/
theorem connLabel_inj_left {u u' : ZMod P.q} {d k : ℕ}
    (h : P.connLabel u d k = P.connLabel u' d k) : u = u' :=
  (add_right_cancel (mul_left_cancel₀ P.two_ne_zero_zmod h))

/-- For fixed `u` and `d`, distinct values of `k` give distinct labels. -/
theorem connLabel_injOn (u : ZMod P.q) {d : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ constH) :
    Set.InjOn (P.connLabel u d) (Finset.Icc 1 (20 * constH) : Set ℕ) := by
  intro k hk k' hk' h
  simp only [Finset.coe_Icc, Set.mem_Icc] at hk hk'
  have hq := P.large_lit
  have h2 : (sConn d k : ZMod P.q) = sConn d k' :=
    (add_left_cancel (mul_left_cancel₀ P.two_ne_zero_zmod h))
  have b1 := sConn_le hdH hk.2
  have b2 := sConn_le hdH hk'.2
  exact (sConn_inj hk.1 hk.2 hk'.1 hk'.2
    (conn_natCast_eq_of_lt h2 (by omega) (by omega)) hd1 hd1).2

/-- **Lemma 4.2 (labels).** Each connector pair `{u, u + d}` is placed under at least `8H`
distinct labels. -/
theorem card_connLabels_ge (u : ZMod P.q) {d : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ constH) :
    8 * constH ≤
      (((Finset.Icc 1 (20 * constH)).filter (P.Admissible u d)).image (P.connLabel u d)).card := by
  rw [Finset.card_image_of_injOn ((P.connLabel_injOn u hd1 hdH).mono (by
    intro k hk
    exact Finset.mem_coe.2 (Finset.mem_filter.1 (Finset.mem_coe.1 hk)).1))]
  exact P.card_admissible_ge u hdH

/-! ### No distant pair is used twice -/

/-- **Lemma 4.2 (first outer pairs).** -/
theorem outer1_inj {u u' : ZMod P.q} {d d' k k' : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ constH)
    (hd1' : 1 ≤ d') (hdH' : d' ≤ constH) (hk1 : 1 ≤ k) (hk : k ≤ 20 * constH) (hk1' : 1 ≤ k')
    (hk' : k' ≤ 20 * constH) (h : P.outer1 u d k = P.outer1 u' d' k') :
    u = u' ∧ d = d' ∧ k = k' := by
  have hq := P.large_lit
  have b1 := sConn_le hdH hk
  have b2 := sConn_le hdH' hk'
  have c1 := sConn_ge (d := d) hk1
  have c2 := sConn_ge (d := d') hk1'
  rw [P.outer1_eq, P.outer1_eq] at h
  obtain ⟨hc, hs⟩ := P.radial_eq (by omega) (by omega) (by omega) (by omega) h
  obtain ⟨rfl, rfl⟩ := sConn_inj hk1 hk hk1' hk' hs hd1 hd1'
  refine ⟨?_, rfl, rfl⟩
  unfold center at hc
  exact add_right_cancel hc

/-- **Lemma 4.2 (second outer pairs).** -/
theorem outer2_inj {u u' : ZMod P.q} {d d' k k' : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ constH)
    (hd1' : 1 ≤ d') (hdH' : d' ≤ constH) (hk1 : 1 ≤ k) (hk : k ≤ 20 * constH) (hk1' : 1 ≤ k')
    (hk' : k' ≤ 20 * constH) (h : P.outer2 u d k = P.outer2 u' d' k') :
    u = u' ∧ d = d' ∧ k = k' := by
  have hq := P.large_lit
  have hH := constH_eq
  have b1 := sConn_le hdH hk
  have b2 := sConn_le hdH' hk'
  have c1 := sConn_ge (d := d) hk1
  have c2 := sConn_ge (d := d') hk1'
  rw [P.outer2_eq u (by omega), P.outer2_eq u' (by omega)] at h
  obtain ⟨hc, hs⟩ := P.radial_eq (by omega) (by omega) (by omega) (by omega) h
  obtain ⟨rfl, rfl⟩ := sConn_sub_inj hd1 hdH hd1' hdH' hk1 hk hk1' hk' hs
  refine ⟨?_, rfl, rfl⟩
  unfold center at hc
  exact add_right_cancel hc

/-- **Lemma 4.2 (the two kinds of outer pairs never meet).** -/
theorem outer1_ne_outer2 (u u' : ZMod P.q) {d d' k k' : ℕ} (hdH : d ≤ constH)
    (hd1' : 1 ≤ d') (hdH' : d' ≤ constH) (hk1 : 1 ≤ k) (hk : k ≤ 20 * constH) (hk1' : 1 ≤ k')
    (hk' : k' ≤ 20 * constH) : P.outer1 u d k ≠ P.outer2 u' d' k' := by
  intro h
  have hq := P.large_lit
  have hH := constH_eq
  have b1 := sConn_le hdH hk
  have b2 := sConn_le hdH' hk'
  have c1 := sConn_ge (d := d) hk1
  have c2 := sConn_ge (d := d') hk1'
  rw [P.outer1_eq, P.outer2_eq u' (by omega)] at h
  obtain ⟨-, hs⟩ := P.radial_eq (by omega) (by omega) (by omega) (by omega) h
  exact sConn_ne_sub hk1 hd1' hdH' hs

/-- The two outer pairs of one block are different. -/
theorem outer1_ne_outer2_self (u : ZMod P.q) {d k : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ constH)
    (hk1 : 1 ≤ k) (hk : k ≤ 20 * constH) : P.outer1 u d k ≠ P.outer2 u d k :=
  P.outer1_ne_outer2 u u hdH hd1 hdH hk1 hk hk1 hk

end Params

end Conjectures.Mathoverflow.KriesellDegreeTwo
