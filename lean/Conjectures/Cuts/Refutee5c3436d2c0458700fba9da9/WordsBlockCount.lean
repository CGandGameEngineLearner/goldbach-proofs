import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordFamily
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordsCliques
import Conjectures.Cuts.Refutee5c3436d2c0458700fba9da9.WordsConnectors

/-
SPDX-License-Identifier: Apache-2.0
Adapted from Luo–Wu, arXiv:2612.38255 (2026).
-/

/-!
# Kriesell degree-two counterexample: the blocks and bins of one label (Lemma 4.3)

This file gives the concrete data of Lemma 4.3 of Luo–Wu for a fixed `C : CliqueSystem P`.
It does not do the exchange argument. Fix a label `i`, its centre `c = i / 2`
(`Params.ctr`) and `N = (q - 1) / 2` (`Params.halfQ`).

* Every pair of distinct letters with sum `i` is `M_a = {c + a, c - a}` for a unique radius
  `1 ≤ a ≤ N` (`Params.exists_radPair`, `Params.radPair_inj`). It is distant iff
  `a ∈ J = [H/2 + 1, N - H/2]` (`Params.distant_iff`).
* Blocks of label `i`:
  - ordinary blocks `[c + a, c - a]` for `a ∈ CliqueSystem.ordIdx C i`: radius in `J`, both
    letters in `Y`, not an outer pair of a four-letter block;
  - prescribed blocks `[y, z]` for `(y, z) ∈ CliqueSystem.prescIdx C i`: `C.Adj y z`,
    `C.lbl s(y, z) = i`, `y.val < z.val`;
  - four-letter blocks `P.connBlockOf i (d, k)` for `CliqueSystem.IsConn C i d k`:
    the block `(u + 2s, u, u + d, u + 2s - d)` of Lemma 4.2 with `u = c - s`, admissible,
    with letters `u, u + d` and a connector middle pair.
* Bins (`binStart`, `Params.binEnd`, `Params.binOf`): `J` is cut into `nBins`
  intervals of length `K` except the last, which has length in `[K, 2K)`.
* Counts: each bin has at least `0.79 K` ordinary radii (`CliqueSystem.ord_count`), at most
  `6400` prescribed blocks per label (`CliqueSystem.card_prescIdx_le`) and at most one
  four-letter block per bin (`CliqueSystem.conn_bin_unique`, `CliqueSystem.card_conn_le_one`).
* Signs and junctions: both letters of a prescribed block have the same sign
  (`CliqueSystem.presc_geom`); two same-sign letters whose radii are in the same or adjacent
  bins, or a special block end and an ordinary radius of its bin, are at circular distance
  `< H` (`Params.ord_junction`, `CliqueSystem.conn_junction`, `CliqueSystem.presc_junction`).
* Global uniqueness: the private pairs (ordinary pairs, prescribed pairs, the two outer pairs
  of each four-letter block) are pairwise different over all labels, every distant pair and
  every prescribed pair is one of them, and a connector pair is never one of them.
-/

namespace Conjectures.Mathoverflow.KriesellDegreeTwo

noncomputable section

open Classical

/-! ### Counting in residue classes -/

/-- An interval `[x, y)` meets one residue class mod `10` in at most `(y - x + 9) / 10` points. -/
theorem bc_card_class_le {S : Finset ℕ} {x y : ℕ} (hS : ∀ a ∈ S, x ≤ a ∧ a < y)
    (h10 : ∀ a ∈ S, ∀ b ∈ S, a % 10 = b % 10) : S.card ≤ (y - x + 9) / 10 := by
  have hsub : S.image (fun a => (a - x) / 10) ⊆ Finset.range ((y - x + 9) / 10) := by
    intro t ht
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 ht
    have h := hS a ha
    rw [Finset.mem_range]
    omega
  have hinj : Set.InjOn (fun a => (a - x) / 10) (S : Set ℕ) := by
    intro a ha b hb hab
    have hab' : (a - x) / 10 = (b - x) / 10 := hab
    have h1 := hS a (Finset.mem_coe.1 ha)
    have h2 := hS b (Finset.mem_coe.1 hb)
    have h3 := h10 a (Finset.mem_coe.1 ha) b (Finset.mem_coe.1 hb)
    omega
  rw [← Finset.card_image_of_injOn hinj]
  exact (Finset.card_le_card hsub).trans (Finset.card_range _).le

/-- Two runs, each inside one residue class mod `10`. -/
theorem bc_card_two_runs {S : Finset ℕ} {x y : ℕ} (m : ℕ) (hS : ∀ a ∈ S, x ≤ a ∧ a < y)
    (h1 : ∀ a ∈ S, ∀ b ∈ S, a < m → b < m → a % 10 = b % 10)
    (h2 : ∀ a ∈ S, ∀ b ∈ S, m ≤ a → m ≤ b → a % 10 = b % 10) :
    S.card ≤ (y - x + 18) / 10 := by
  obtain ⟨A, hA⟩ : ∃ A : Finset ℕ, A = S.filter (fun a => a < m) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Finset ℕ, B = S.filter (fun a => ¬ a < m) := ⟨_, rfl⟩
  have hsplit : S.card ≤ A.card + B.card := by
    refine (Finset.card_le_card ?_).trans (Finset.card_union_le A B)
    intro a ha
    by_cases h : a < m
    · exact Finset.mem_union_left _ (by rw [hA]; exact Finset.mem_filter.2 ⟨ha, h⟩)
    · exact Finset.mem_union_right _ (by rw [hB]; exact Finset.mem_filter.2 ⟨ha, h⟩)
  have hAc : A.card ≤ (max x (min m y) - x + 9) / 10 := by
    apply bc_card_class_le
    · intro a ha
      rw [hA, Finset.mem_filter] at ha
      have h := hS a ha.1
      exact ⟨by omega, by omega⟩
    · intro a ha b hb
      rw [hA, Finset.mem_filter] at ha hb
      exact h1 a ha.1 b hb.1 ha.2 hb.2
  have hBc : B.card ≤ (y - max x (min m y) + 9) / 10 := by
    apply bc_card_class_le
    · intro a ha
      rw [hB, Finset.mem_filter] at ha
      have h := hS a ha.1
      exact ⟨by omega, by omega⟩
    · intro a ha b hb
      rw [hB, Finset.mem_filter] at ha hb
      exact h2 a ha.1 b hb.1 (by omega) (by omega)
  omega

/-- `m / K = b` from `K b ≤ m < K b + K`. -/
theorem bc_div_eq {m K b : ℕ} (hK : 0 < K) (h1 : K * b ≤ m) (h2 : m < K * b + K) : m / K = b := by
  have hdm := Nat.div_add_mod m K
  have hmod := Nat.mod_lt m hK
  rcases lt_trichotomy (m / K) b with h | h | h
  · have h' := Nat.mul_le_mul (le_refl K) (show m / K + 1 ≤ b by omega)
    rw [mul_add_one] at h'
    omega
  · exact h
  · have h' := Nat.mul_le_mul (le_refl K) (show b + 1 ≤ m / K by omega)
    rw [mul_add_one] at h'
    omega

/-! ### Facts on `ZMod q` and `cnorm` -/

section ZModFacts

variable {q : ℕ}

theorem bc_val_add_natCast [NeZero q] (c : ZMod q) (a : ℕ) :
    (c + (a : ZMod q)).val = (c.val + a) % q := by
  rw [ZMod.val_add, ZMod.val_natCast, Nat.add_mod_mod]

theorem bc_val_sub_natCast [NeZero q] (c : ZMod q) {a : ℕ} (ha : a ≤ q) :
    (c - (a : ZMod q)).val = (c.val + (q - a)) % q := by
  rw [← bc_val_add_natCast, Nat.cast_sub ha, ZMod.natCast_self, zero_sub, sub_eq_add_neg]

theorem bc_add_eq_of_sym2_eq {x y x' y' : ZMod q} (h : s(x, y) = s(x', y')) :
    x + y = x' + y' := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact add_comm _ _

theorem bc_cdist_eq_of_sym2_eq {x y x' y' : ZMod q} (h : s(x, y) = s(x', y')) :
    cdist x y = cdist x' y' := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rfl
  · exact cdist_comm _ _

theorem bc_mem_pair_of_sym2_eq {u v x y : ZMod q} (h : s(x, y) = s(u, v)) :
    x ∈ ({u, v} : Finset (ZMod q)) ∧ y ∈ ({u, v} : Finset (ZMod q)) := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
  · exact ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self _), Finset.mem_insert_self _ _⟩

theorem bc_hits_pair {u v x y : ZMod q} (h : s(x, y) = s(u, v)) : Hits {u, v} [x, y] :=
  ⟨0, by simp, (bc_mem_pair_of_sym2_eq h).1, (bc_mem_pair_of_sym2_eq h).2⟩

theorem bc_mem_of_sym2_eq {S : Finset (ZMod q)} {u v x y : ZMod q} (h : s(x, y) = s(u, v))
    (hu : u ∈ S) (hv : v ∈ S) : x ∈ S ∧ y ∈ S := by
  rcases Sym2.eq_iff.1 h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact ⟨hu, hv⟩
  · exact ⟨hv, hu⟩

theorem bc_cnorm_natCast_sub [NeZero q] {a b : ℕ} (hb : b ≤ a) (h2 : 2 * (a - b) < q) :
    cnorm ((a : ZMod q) - (b : ZMod q)) = a - b := by
  rw [← Nat.cast_sub hb]
  rcases Nat.eq_zero_or_pos (a - b) with h | h
  · rw [h, Nat.cast_zero, cnorm_zero]
  · rw [cnorm_natCast_of_lt h (by omega)]
    omega

theorem bc_cnorm_natCast_half [NeZero q] {a : ℕ} (h2 : 2 * a < q) : cnorm (a : ZMod q) = a := by
  have h := bc_cnorm_natCast_sub (q := q) (Nat.zero_le a) (by omega)
  rwa [Nat.cast_zero, sub_zero, Nat.sub_zero] at h

theorem bc_lt_of_cnorm_sub [NeZero q] {a b D : ℕ} (ha : 2 * a < q) (hb : 2 * b < q)
    (h : cnorm ((a : ZMod q) - (b : ZMod q)) < D) : a < b + D ∧ b < a + D := by
  rcases le_total b a with hba | hab
  · rw [bc_cnorm_natCast_sub hba (by omega)] at h
    omega
  · rw [← cnorm_neg, neg_sub, bc_cnorm_natCast_sub hab (by omega)] at h
    omega

theorem bc_cnorm_natCast_add [NeZero q] {a b : ℕ} (h0 : 0 < a + b) (h : a + b < q) :
    cnorm ((a : ZMod q) + (b : ZMod q)) = min (a + b) (q - (a + b)) := by
  rw [← Nat.cast_add]
  exact cnorm_natCast_of_lt h0 h

/-- Two letters `c + a`, `c + a'` of the same sign: the circular distance is at most the
difference of the radii. -/
theorem bc_cdist_add_le (c : ZMod q) {a a' D : ℕ} (h1 : a ≤ a' + D) (h2 : a' ≤ a + D) :
    cdist (c + (a : ZMod q)) (c + (a' : ZMod q)) ≤ D := by
  rcases le_total a' a with h | h
  · unfold cdist
    rw [show c + (a : ZMod q) - (c + (a' : ZMod q)) = ((a - a' : ℕ) : ZMod q) by
      rw [Nat.cast_sub h]
      ring]
    refine (cnorm_le_val _).trans ?_
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)
  · rw [cdist_comm]
    unfold cdist
    rw [show c + (a' : ZMod q) - (c + (a : ZMod q)) = ((a' - a : ℕ) : ZMod q) by
      rw [Nat.cast_sub h]
      ring]
    refine (cnorm_le_val _).trans ?_
    rw [ZMod.val_natCast]
    exact (Nat.mod_le _ _).trans (by omega)

/-- Two letters `c - a`, `c - a'` of the same sign. -/
theorem bc_cdist_sub_le (c : ZMod q) {a a' D : ℕ} (h1 : a ≤ a' + D) (h2 : a' ≤ a + D) :
    cdist (c - (a : ZMod q)) (c - (a' : ZMod q)) ≤ D := by
  have h := bc_cdist_add_le c h1 h2
  unfold cdist at h ⊢
  rw [show c - (a : ZMod q) - (c - (a' : ZMod q)) = -(c + (a : ZMod q) - (c + (a' : ZMod q))) by
    ring, cnorm_neg]
  exact h

end ZModFacts

/-! ### Radii around the centre of a label -/

/-- The left end `H / 2 + 1` of the radius interval `J`. -/
def radLo : ℕ := constH / 2 + 1

/-- The first radius `radLo + K b` of bin `b`. -/
def binStart (b : ℕ) : ℕ := radLo + constK * b

theorem constK_pos : 0 < constK := by
  rw [constK_eq]
  omega

namespace Params

variable (P : Params)

/-- `N = (q - 1) / 2`. -/
def halfQ : ℕ := P.q / 2

/-- The centre `c = i / 2` of the label `i`. -/
def ctr (i : ZMod P.q) : ZMod P.q := (2 : ZMod P.q)⁻¹ * i

/-- The pair `M_a = {c + a, c - a}` of radius `a` and label `i`. -/
def radPair (i : ZMod P.q) (a : ℕ) : Sym2 (ZMod P.q) :=
  s(P.ctr i + (a : ZMod P.q), P.ctr i - (a : ZMod P.q))

/-- The radius `‖y - c‖` of the letter `y` with respect to the label `i`. -/
def rad (i y : ZMod P.q) : ℕ := cnorm (y - P.ctr i)

/-- The right end `N - H / 2` of the radius interval `J`. -/
def radHi : ℕ := P.halfQ - constH / 2

theorem two_halfQ : 2 * P.halfQ + 1 = P.q := by
  obtain ⟨m, hm⟩ := P.q_odd
  unfold halfQ
  omega

theorem halfQ_large : 1000000000000000000000000000000000000000 < P.halfQ := by
  have h1 := P.two_halfQ
  have h2 := P.large_lit
  omega

theorem two_mul_ctr (i : ZMod P.q) : 2 * P.ctr i = i := by
  unfold ctr
  rw [← mul_assoc, mul_inv_cancel₀ P.two_ne_zero_zmod, one_mul]

theorem ctr_two_mul (c : ZMod P.q) : P.ctr (2 * c) = c := by
  unfold ctr
  rw [← mul_assoc, inv_mul_cancel₀ P.two_ne_zero_zmod, one_mul]

theorem radPair_add (i : ZMod P.q) (a : ℕ) :
    P.ctr i + (a : ZMod P.q) + (P.ctr i - (a : ZMod P.q)) = i := by
  linear_combination P.two_mul_ctr i

/-- The radius of a pair with sum `i` is unique (and so is the label). -/
theorem radPair_inj {i i' : ZMod P.q} {a a' : ℕ} (ha : 1 ≤ a) (haN : a ≤ P.halfQ)
    (ha' : 1 ≤ a') (haN' : a' ≤ P.halfQ) (h : P.radPair i a = P.radPair i' a') :
    i = i' ∧ a = a' := by
  have hq := P.two_halfQ
  have hsum := bc_add_eq_of_sym2_eq h
  rw [P.radPair_add, P.radPair_add] at hsum
  subst hsum
  refine ⟨rfl, ?_⟩
  unfold radPair at h
  rcases Sym2.eq_iff.1 h with ⟨h1, -⟩ | ⟨h1, -⟩
  · have e : (a : ZMod P.q) = a' := add_left_cancel h1
    exact conn_natCast_eq_of_lt e (by omega) (by omega)
  · exfalso
    have e : ((a + a' : ℕ) : ZMod P.q) = ((0 : ℕ) : ZMod P.q) := by
      push_cast
      linear_combination h1
    have h0 := conn_natCast_eq_of_lt e (by omega) (by omega)
    omega

/-- Every pair of distinct letters is `M_a` for its sum, with `1 ≤ a ≤ N`. -/
theorem exists_radPair {y z : ZMod P.q} (hyz : y ≠ z) :
    ∃ a : ℕ, 1 ≤ a ∧ a ≤ P.halfQ ∧ s(y, z) = P.radPair (y + z) a := by
  have hq := P.two_halfQ
  obtain ⟨c, hc⟩ : ∃ c, c = P.ctr (y + z) := ⟨_, rfl⟩
  have h2c : 2 * c = y + z := by
    rw [hc]
    exact P.two_mul_ctr _
  obtain ⟨w, hw⟩ : ∃ w, w = y - c := ⟨_, rfl⟩
  have hy : y = c + w := by
    rw [hw]
    ring
  have hz : z = c - w := by linear_combination hw - h2c
  have hw0 : w ≠ 0 := by
    rintro rfl
    exact hyz (by rw [hy, hz]; ring)
  have hlt := ZMod.val_lt w
  have hpos : 0 < w.val := by
    rw [Nat.pos_iff_ne_zero, Ne, ZMod.val_eq_zero]
    exact hw0
  by_cases hle : w.val ≤ P.halfQ
  · refine ⟨w.val, hpos, hle, ?_⟩
    unfold radPair
    rw [← hc, ZMod.natCast_zmod_val, ← hy, ← hz]
  · refine ⟨P.q - w.val, by omega, by omega, ?_⟩
    have hcast : ((P.q - w.val : ℕ) : ZMod P.q) = -w := by
      rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]
    unfold radPair
    rw [← hc, hcast, show c + -w = z by rw [hz]; ring, show c - -w = y by rw [hy]; ring,
      Sym2.eq_swap]

theorem cdist_radPair (i : ZMod P.q) {a : ℕ} (ha : 1 ≤ a) (haN : a ≤ P.halfQ) :
    cdist (P.ctr i + (a : ZMod P.q)) (P.ctr i - (a : ZMod P.q)) = min (2 * a) (P.q - 2 * a) := by
  have hq := P.two_halfQ
  unfold cdist
  rw [show P.ctr i + (a : ZMod P.q) - (P.ctr i - (a : ZMod P.q)) = ((2 * a : ℕ) : ZMod P.q) by
    push_cast
    ring]
  exact cnorm_natCast_of_lt (by omega) (by omega)

/-- `M_a` is distant iff `a ∈ J = [H/2 + 1, N - H/2]`. -/
theorem distant_iff (i : ZMod P.q) {a : ℕ} (ha : 1 ≤ a) (haN : a ≤ P.halfQ) :
    constH < cdist (P.ctr i + (a : ZMod P.q)) (P.ctr i - (a : ZMod P.q)) ↔
      radLo ≤ a ∧ a ≤ P.radHi := by
  have hq := P.two_halfQ
  have hH := constH_eq
  rw [P.cdist_radPair i ha haN]
  unfold radLo radHi
  constructor
  · intro h
    exact ⟨by omega, by omega⟩
  · intro h
    omega

/-- The two letters of `M_a` are different. -/
theorem radPair_ne (i : ZMod P.q) {a : ℕ} (ha : 1 ≤ a) (haN : a ≤ P.halfQ) :
    P.ctr i + (a : ZMod P.q) ≠ P.ctr i - (a : ZMod P.q) := by
  have hq := P.two_halfQ
  intro h
  have e : ((2 * a : ℕ) : ZMod P.q) = ((0 : ℕ) : ZMod P.q) := by
    push_cast
    linear_combination h
  have h0 := conn_natCast_eq_of_lt e (by omega) (by omega)
  omega

/-- Every letter is `c + a` or `c - a` with `a ≤ N`. -/
theorem rad_cases (i y : ZMod P.q) :
    ∃ a : ℕ, a ≤ P.halfQ ∧ (y = P.ctr i + (a : ZMod P.q) ∨ y = P.ctr i - (a : ZMod P.q)) := by
  have hq := P.two_halfQ
  obtain ⟨w, hw⟩ : ∃ w, w = y - P.ctr i := ⟨_, rfl⟩
  have hlt := ZMod.val_lt w
  by_cases hle : w.val ≤ P.halfQ
  · refine ⟨w.val, hle, Or.inl ?_⟩
    rw [ZMod.natCast_zmod_val, hw]
    ring
  · refine ⟨P.q - w.val, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub hlt.le, ZMod.natCast_self, ZMod.natCast_zmod_val, hw]
    ring

theorem rad_add (i : ZMod P.q) {a : ℕ} (ha : a ≤ P.halfQ) :
    P.rad i (P.ctr i + (a : ZMod P.q)) = a := by
  have hq := P.two_halfQ
  unfold rad
  rw [add_sub_cancel_left]
  exact bc_cnorm_natCast_half (by omega)

theorem rad_sub (i : ZMod P.q) {a : ℕ} (ha : a ≤ P.halfQ) :
    P.rad i (P.ctr i - (a : ZMod P.q)) = a := by
  have hq := P.two_halfQ
  unfold rad
  rw [sub_sub_cancel_left, cnorm_neg]
  exact bc_cnorm_natCast_half (by omega)

/-- Lemma 4.1 (iii) in radius form: `‖2y - i‖ > 4H` puts the radius of `y` in `(2H, N - 2H]`. -/
theorem far_rad {i y : ZMod P.q} (h : 4 * constH < cdist (2 * y) i) :
    ∃ a : ℕ, 2 * constH < a ∧ a + 2 * constH ≤ P.halfQ ∧
      (y = P.ctr i + (a : ZMod P.q) ∨ y = P.ctr i - (a : ZMod P.q)) := by
  have hq := P.two_halfQ
  obtain ⟨a, haN, hy⟩ := P.rad_cases i y
  have hc := P.two_mul_ctr i
  have key : cdist (2 * y) i = cnorm ((2 * a : ℕ) : ZMod P.q) := by
    unfold cdist
    rcases hy with hy | hy
    · rw [show 2 * y - i = ((2 * a : ℕ) : ZMod P.q) by
        push_cast
        linear_combination 2 * hy + hc]
    · rw [show 2 * y - i = -((2 * a : ℕ) : ZMod P.q) by
        push_cast
        linear_combination 2 * hy + hc, cnorm_neg]
  rw [key] at h
  rcases Nat.eq_zero_or_pos a with ha0 | ha0
  · rw [show 2 * a = 0 by omega, Nat.cast_zero, cnorm_zero] at h
    omega
  · rw [cnorm_natCast_of_lt (by omega) (by omega)] at h
    exact ⟨a, by omega, by omega, hy⟩

/-- A pair with both letters far from `c` in the sense of Lemma 4.1 (iii) and at circular
distance `< B` has two letters of the same sign, with radii in `(2H, N - 2H]` that differ by
less than `B`. -/
theorem presc_side {i y z : ZMod P.q} (hy : 4 * constH < cdist (2 * y) i)
    (hz : 4 * constH < cdist (2 * z) i) (hyz : cdist y z < constB) :
    ∃ a b : ℕ, 2 * constH < a ∧ a + 2 * constH ≤ P.halfQ ∧ 2 * constH < b ∧
      b + 2 * constH ≤ P.halfQ ∧ a < b + constB ∧ b < a + constB ∧
      ((y = P.ctr i + (a : ZMod P.q) ∧ z = P.ctr i + (b : ZMod P.q)) ∨
        (y = P.ctr i - (a : ZMod P.q) ∧ z = P.ctr i - (b : ZMod P.q))) := by
  obtain ⟨a, ha1, ha2, hya⟩ := P.far_rad hy
  obtain ⟨b, hb1, hb2, hzb⟩ := P.far_rad hz
  have hq := P.two_halfQ
  have hB : constB < 4 * constH := by
    rw [constB_eq, constH_eq]
    omega
  unfold cdist at hyz
  rcases hya with hya | hya <;> rcases hzb with hzb | hzb
  · rw [show y - z = (a : ZMod P.q) - (b : ZMod P.q) by rw [hya, hzb]; ring] at hyz
    have h := bc_lt_of_cnorm_sub (by omega) (by omega) hyz
    exact ⟨a, b, ha1, ha2, hb1, hb2, h.1, h.2, Or.inl ⟨hya, hzb⟩⟩
  · exfalso
    rw [show y - z = (a : ZMod P.q) + (b : ZMod P.q) by rw [hya, hzb]; ring,
      bc_cnorm_natCast_add (by omega) (by omega)] at hyz
    omega
  · exfalso
    rw [show y - z = -((a : ZMod P.q) + (b : ZMod P.q)) by rw [hya, hzb]; ring, cnorm_neg,
      bc_cnorm_natCast_add (by omega) (by omega)] at hyz
    omega
  · rw [show y - z = (b : ZMod P.q) - (a : ZMod P.q) by rw [hya, hzb]; ring] at hyz
    have h := bc_lt_of_cnorm_sub (by omega) (by omega) hyz
    exact ⟨a, b, ha1, ha2, hb1, hb2, h.2, h.1, Or.inr ⟨hya, hzb⟩⟩

/-! ### Bins -/

/-- The number of bins: `|J| / K`. -/
def nBins : ℕ := (P.radHi + 1 - radLo) / constK

/-- One past the last radius of bin `b`; the last bin absorbs the remainder. -/
def binEnd (b : ℕ) : ℕ := if b + 1 < P.nBins then radLo + constK * (b + 1) else P.radHi + 1

/-- The bin of a radius in `J`. -/
def binOf (a : ℕ) : ℕ := min ((a - radLo) / constK) (P.nBins - 1)

theorem radHi_lt_q : P.radHi + 1 < P.q := by
  have h1 := P.two_halfQ
  have h2 := P.halfQ_large
  unfold radHi
  omega

theorem nBins_spec : constK * P.nBins ≤ P.radHi + 1 - radLo ∧
    P.radHi + 1 - radLo < constK * P.nBins + constK ∧ 1 ≤ P.nBins := by
  have hK := constK_pos
  have hdm := Nat.div_add_mod (P.radHi + 1 - radLo) constK
  have hmod := Nat.mod_lt (P.radHi + 1 - radLo) hK
  have hM : constK ≤ P.radHi + 1 - radLo := by
    have h1 := P.halfQ_large
    have h2 := constK_eq
    have h3 := constH_eq
    unfold radHi radLo
    omega
  have hpos := Nat.div_pos hM hK
  unfold nBins
  exact ⟨by omega, by omega, by omega⟩

theorem binOf_lt (a : ℕ) : P.binOf a < P.nBins := by
  have h := P.nBins_spec
  unfold binOf
  omega

/-- A radius of `J` lies in its bin. -/
theorem binOf_spec {a : ℕ} (h1 : radLo ≤ a) (h2 : a ≤ P.radHi) :
    P.binOf a < P.nBins ∧ binStart (P.binOf a) ≤ a ∧ a < P.binEnd (P.binOf a) := by
  have hK := constK_pos
  obtain ⟨t, ht⟩ : ∃ t, t = (a - radLo) / constK := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (a - radLo) constK
  have hmod := Nat.mod_lt (a - radLo) hK
  rw [← ht] at hdm
  refine ⟨P.binOf_lt a, ?_⟩
  unfold binOf binStart binEnd
  rw [← ht]
  rcases le_or_gt t (P.nBins - 1) with htn | htn
  · rw [min_eq_left htn]
    split_ifs with hif
    · rw [mul_add_one]
      exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  · rw [min_eq_right htn.le]
    have hm := Nat.mul_le_mul (le_refl constK) htn.le
    split_ifs with hif
    · exfalso
      omega
    · exact ⟨by omega, by omega⟩

/-- Every bin has length between `K` and `2K` and lies in `J`. -/
theorem bin_bounds {b : ℕ} (hb : b < P.nBins) :
    radLo ≤ binStart b ∧ binStart b + constK ≤ P.binEnd b ∧
      P.binEnd b ≤ binStart b + 2 * constK ∧ P.binEnd b ≤ P.radHi + 1 := by
  obtain ⟨hlo, hhi, -⟩ := P.nBins_spec
  have hK := constK_pos
  unfold binStart binEnd
  split_ifs with h
  · have hm := Nat.mul_le_mul (le_refl constK) (show b + 1 ≤ P.nBins by omega)
    rw [mul_add_one] at hm ⊢
    exact ⟨by omega, by omega, by omega, by omega⟩
  · have hm : constK * P.nBins = constK * b + constK := by
      rw [show P.nBins = b + 1 by omega, mul_add_one]
    exact ⟨by omega, by omega, by omega, by omega⟩

/-- The bins are disjoint: a radius of bin `b` has `binOf a = b`. -/
theorem binOf_eq {a b : ℕ} (hb : b < P.nBins) (h1 : binStart b ≤ a) (h2 : a < P.binEnd b) :
    P.binOf a = b := by
  have hK := constK_pos
  unfold binStart at h1
  unfold binEnd at h2
  obtain ⟨t, ht⟩ : ∃ t, t = (a - radLo) / constK := ⟨_, rfl⟩
  have hdm := Nat.div_add_mod (a - radLo) constK
  have hmod := Nat.mod_lt (a - radLo) hK
  rw [← ht] at hdm
  unfold binOf
  rw [← ht]
  split_ifs at h2 with h
  · have htb : t = b := by
      rw [ht]
      exact bc_div_eq (m := a - radLo) (b := b) hK (by omega)
        (by rw [mul_add_one] at h2; omega)
    rw [htb]
    exact min_eq_left (by omega)
  · have hge : b ≤ t := by
      by_contra hlt
      have h' := Nat.mul_le_mul (le_refl constK) (show t + 1 ≤ b by omega)
      rw [mul_add_one] at h'
      omega
    rw [show P.nBins - 1 = b by omega]
    exact min_eq_right hge

/-- Radii in the same or adjacent bins differ by less than `3K`. -/
theorem bin_close {a a' b b' : ℕ} (hb' : b' < P.nBins)
    (ha : binStart b ≤ a ∧ a < P.binEnd b) (ha' : binStart b' ≤ a' ∧ a' < P.binEnd b')
    (hbb : b' ≤ b + 1) : a' < a + 3 * constK := by
  have h1 := P.bin_bounds hb'
  have hm := Nat.mul_le_mul (le_refl constK) hbb
  rw [mul_add_one] at hm
  unfold binStart at h1 ha ha'
  omega

/-- Junctions of ordinary blocks: same-sign letters whose radii lie in the same or adjacent
bins are at circular distance `< H` (in fact `< 3K`). -/
theorem ord_junction (c : ZMod P.q) {a a' b b' : ℕ} (hb : b < P.nBins) (hb' : b' < P.nBins)
    (ha : binStart b ≤ a ∧ a < P.binEnd b) (ha' : binStart b' ≤ a' ∧ a' < P.binEnd b')
    (h1 : b' ≤ b + 1) (h2 : b ≤ b' + 1) :
    cdist (c + (a : ZMod P.q)) (c + (a' : ZMod P.q)) < constH ∧
      cdist (c - (a : ZMod P.q)) (c - (a' : ZMod P.q)) < constH := by
  have e1 := P.bin_close hb' ha ha' h1
  have e2 := P.bin_close hb ha' ha h2
  have hK := constK_mul_ten
  have d1 := bc_cdist_add_le c (show a ≤ a' + 3 * constK by omega)
    (show a' ≤ a + 3 * constK by omega)
  have d2 := bc_cdist_sub_le c (show a ≤ a' + 3 * constK by omega)
    (show a' ≤ a + 3 * constK by omega)
  have hK0 := constK_pos
  exact ⟨by omega, by omega⟩

/-! ### Bad radii in an interval -/

/-- In an interval of radii `[x, y)`, `y ≤ q`, at most `(y - x + 18) / 10` radii give a
positive letter `c + a` outside `Y`. -/
theorem card_bad_plus_le (c : ZMod P.q) {x y : ℕ} (hy : y ≤ P.q) :
    ((Finset.Ico x y).filter fun a : ℕ => c + (a : ZMod P.q) ∉ P.Yset).card ≤ (y - x + 18) / 10 := by
  have hc := ZMod.val_lt c
  have key : ∀ a ∈ (Finset.Ico x y).filter (fun a : ℕ => c + (a : ZMod P.q) ∉ P.Yset),
      x ≤ a ∧ a < y ∧ (c.val + a) % P.q % 10 = 0 := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Ico] at ha
    refine ⟨ha.1.1, ha.1.2, ?_⟩
    by_contra h
    exact ha.2 (P.mem_Yset_of_mod _ (by rw [bc_val_add_natCast]; exact h))
  apply bc_card_two_runs (P.q - c.val)
  · intro a ha
    exact ⟨(key a ha).1, (key a ha).2.1⟩
  · intro a ha b hb ham hbm
    have ha' := (key a ha).2.2
    have hb' := (key b hb).2.2
    rw [Nat.mod_eq_of_lt (show c.val + a < P.q by omega)] at ha'
    rw [Nat.mod_eq_of_lt (show c.val + b < P.q by omega)] at hb'
    omega
  · intro a ha b hb ham hbm
    obtain ⟨-, hay, ha'⟩ := key a ha
    obtain ⟨-, hby, hb'⟩ := key b hb
    rw [Nat.mod_eq_sub_mod (show P.q ≤ c.val + a by omega),
      Nat.mod_eq_of_lt (show c.val + a - P.q < P.q by omega)] at ha'
    rw [Nat.mod_eq_sub_mod (show P.q ≤ c.val + b by omega),
      Nat.mod_eq_of_lt (show c.val + b - P.q < P.q by omega)] at hb'
    omega

/-- The same bound for the negative letter `c - a`. -/
theorem card_bad_minus_le (c : ZMod P.q) {x y : ℕ} (hy : y ≤ P.q) :
    ((Finset.Ico x y).filter fun a : ℕ => c - (a : ZMod P.q) ∉ P.Yset).card ≤ (y - x + 18) / 10 := by
  have hc := ZMod.val_lt c
  have key : ∀ a ∈ (Finset.Ico x y).filter (fun a : ℕ => c - (a : ZMod P.q) ∉ P.Yset),
      x ≤ a ∧ a < y ∧ (c.val + (P.q - a)) % P.q % 10 = 0 := by
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Ico] at ha
    refine ⟨ha.1.1, ha.1.2, ?_⟩
    by_contra h
    exact ha.2 (P.mem_Yset_of_mod _
      (by rw [bc_val_sub_natCast c (show a ≤ P.q by omega)]; exact h))
  apply bc_card_two_runs (c.val + 1)
  · intro a ha
    exact ⟨(key a ha).1, (key a ha).2.1⟩
  · intro a ha b hb ham hbm
    obtain ⟨-, hay, ha'⟩ := key a ha
    obtain ⟨-, hby, hb'⟩ := key b hb
    rw [Nat.mod_eq_sub_mod (show P.q ≤ c.val + (P.q - a) by omega),
      Nat.mod_eq_of_lt (show c.val + (P.q - a) - P.q < P.q by omega)] at ha'
    rw [Nat.mod_eq_sub_mod (show P.q ≤ c.val + (P.q - b) by omega),
      Nat.mod_eq_of_lt (show c.val + (P.q - b) - P.q < P.q by omega)] at hb'
    omega
  · intro a ha b hb ham hbm
    obtain ⟨-, hay, ha'⟩ := key a ha
    obtain ⟨-, hby, hb'⟩ := key b hb
    rw [Nat.mod_eq_of_lt (show c.val + (P.q - a) < P.q by omega)] at ha'
    rw [Nat.mod_eq_of_lt (show c.val + (P.q - b) < P.q by omega)] at hb'
    omega

/-! ### Four-letter blocks seen from their label -/

/-- The first letter `u = c - s` of the middle pair of the block `(d, k)` of label `i`. -/
def connU (i : ZMod P.q) (d k : ℕ) : ZMod P.q := P.ctr i - (sConn d k : ZMod P.q)

/-- The four-letter block `(d, k)` of label `i`. -/
def connBlockOf (i : ZMod P.q) (dk : ℕ × ℕ) : List (ZMod P.q) :=
  P.connBlock (P.connU i dk.1 dk.2) dk.1 dk.2

/-- The ordinary block of radius `a` and label `i`. -/
def ordBlock (i : ZMod P.q) (a : ℕ) : List (ZMod P.q) :=
  [P.ctr i + (a : ZMod P.q), P.ctr i - (a : ZMod P.q)]

theorem center_connU (i : ZMod P.q) (d k : ℕ) : P.center (P.connU i d k) d k = P.ctr i := by
  unfold center connU
  ring

theorem connLabel_connU (i : ZMod P.q) (d k : ℕ) : P.connLabel (P.connU i d k) d k = i := by
  rw [P.connLabel_eq, P.center_connU, P.two_mul_ctr]

theorem connU_connLabel (u : ZMod P.q) (d k : ℕ) : P.connU (P.connLabel u d k) d k = u := by
  unfold connU
  rw [P.connLabel_eq, P.ctr_two_mul]
  unfold center
  ring

theorem outer1_connU (i : ZMod P.q) (d k : ℕ) :
    P.outer1 (P.connU i d k) d k = P.radPair i (sConn d k) := by
  unfold radPair
  rw [P.outer1_eq, P.center_connU]

theorem outer2_connU (i : ZMod P.q) {d k : ℕ} (hle : d ≤ sConn d k) :
    P.outer2 (P.connU i d k) d k = P.radPair i (sConn d k - d) := by
  unfold radPair
  rw [P.outer2_eq _ hle, P.center_connU]

/-- The radius form `(c + s, c - s, c - (s - d), c + (s - d))`: first and last sign `+`. -/
theorem connBlockOf_eq (i : ZMod P.q) {d k : ℕ} (hle : d ≤ sConn d k) :
    P.connBlockOf i (d, k) =
      [P.ctr i + (sConn d k : ZMod P.q), P.ctr i - (sConn d k : ZMod P.q),
        P.ctr i - ((sConn d k - d : ℕ) : ZMod P.q),
        P.ctr i + ((sConn d k - d : ℕ) : ZMod P.q)] := by
  show P.connBlock (P.connU i d k) d k = _
  rw [P.connBlock_eq_radii _ hle, P.center_connU]

/-- The position `⌊(s + (s - d)) / 2⌋` of the four-letter block `(d, k)`. -/
def connMid (d k : ℕ) : ℕ := (sConn d k + (sConn d k - d)) / 2

theorem conn_ranges {d k : ℕ} (hd1 : 1 ≤ d) (hdH : d ≤ constH) (hk1 : 1 ≤ k)
    (hk : k ≤ 20 * constH) :
    d ≤ sConn d k ∧ 1 ≤ sConn d k - d ∧ sConn d k ≤ P.halfQ ∧ radLo ≤ connMid d k ∧
      connMid d k ≤ P.radHi ∧ sConn d k ≤ connMid d k + constH / 2 + 1 ∧
      connMid d k ≤ sConn d k - d + constH / 2 + 1 := by
  have h1 := sConn_ge (d := d) hk1
  have h2 := sConn_le hdH hk
  have h3 := P.halfQ_large
  have hH := constH_eq
  unfold connMid radLo radHi
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, by omega⟩

end Params

/-! ### The blocks of a label -/

namespace CliqueSystem

variable {P : Params} (C : CliqueSystem P)

/-- The four-letter block `(d, k)` of label `i` is used: `(d, k)` in range, admissible, with
letters `u, u + d` (`u = c - s`) and a connector middle pair (not prescribed).
(A predicate, not a `Finset` over `Icc 1 H ×ˢ Icc 1 (20 H)`: membership in that product made
`isDefEq` unfold it and hit the recursion limit.) -/
def IsConn (i : ZMod P.q) (d k : ℕ) : Prop :=
  (1 ≤ d ∧ d ≤ constH) ∧ (1 ≤ k ∧ k ≤ 20 * constH) ∧
    P.Admissible (P.connU i d k) d k ∧ P.connU i d k ∈ P.Yset ∧
    P.connU i d k + (d : ZMod P.q) ∈ P.Yset ∧
    ¬ C.Adj (P.connU i d k) (P.connU i d k + (d : ZMod P.q))

/-- The radius `a` is an outer radius `s` or `s - d` of a used four-letter block of label `i`. -/
def UsedRad (i : ZMod P.q) (a : ℕ) : Prop :=
  ∃ d k, C.IsConn i d k ∧ (a = sConn d k ∨ a = sConn d k - d)

/-- The radius `a` gives an ordinary block of label `i`. -/
def IsOrd (i : ZMod P.q) (a : ℕ) : Prop :=
  P.ctr i + (a : ZMod P.q) ∈ P.Yset ∧ P.ctr i - (a : ZMod P.q) ∈ P.Yset ∧ ¬ C.UsedRad i a

/-- Radii of the ordinary blocks of label `i`. -/
noncomputable def ordIdx (i : ZMod P.q) : Finset ℕ :=
  (Finset.Icc radLo P.radHi).filter (C.IsOrd i)

/-- Radii of the ordinary blocks of label `i` in bin `b`. -/
noncomputable def ordInBin (i : ZMod P.q) (b : ℕ) : Finset ℕ :=
  (Finset.Ico (binStart b) (P.binEnd b)).filter (C.IsOrd i)

/-- Prescribed blocks `[y, z]` of label `i` (`y.val < z.val`). -/
noncomputable def prescIdx (i : ZMod P.q) : Finset (ZMod P.q × ZMod P.q) :=
  Finset.univ.filter fun yz => yz.1.val < yz.2.val ∧ C.Adj yz.1 yz.2 ∧ C.lbl s(yz.1, yz.2) = i

/-- The position `⌊(rad y + rad z) / 2⌋` of a prescribed block. -/
def prescPos (i : ZMod P.q) (yz : ZMod P.q × ZMod P.q) : ℕ := (P.rad i yz.1 + P.rad i yz.2) / 2

/-- Prescribed blocks of label `i` assigned to bin `b`. -/
noncomputable def prescInBin (i : ZMod P.q) (b : ℕ) : Finset (ZMod P.q × ZMod P.q) :=
  (C.prescIdx i).filter fun yz => P.binOf (prescPos i yz) = b

theorem mem_ordIdx {i : ZMod P.q} {a : ℕ} :
    a ∈ C.ordIdx i ↔ (radLo ≤ a ∧ a ≤ P.radHi) ∧ C.IsOrd i a := by
  unfold ordIdx
  rw [Finset.mem_filter, Finset.mem_Icc]

theorem mem_ordInBin {i : ZMod P.q} {a b : ℕ} :
    a ∈ C.ordInBin i b ↔ (binStart b ≤ a ∧ a < P.binEnd b) ∧ C.IsOrd i a := by
  unfold ordInBin
  rw [Finset.mem_filter, Finset.mem_Ico]

theorem mem_prescIdx {i y z : ZMod P.q} :
    (y, z) ∈ C.prescIdx i ↔ y.val < z.val ∧ C.Adj y z ∧ C.lbl s(y, z) = i := by
  unfold prescIdx
  rw [Finset.mem_filter]
  exact and_iff_right (Finset.mem_univ _)

theorem ordIdx_range {i : ZMod P.q} {a : ℕ} (ha : a ∈ C.ordIdx i) : 1 ≤ a ∧ a ≤ P.halfQ := by
  have h := (C.mem_ordIdx.1 ha).1
  unfold radLo Params.radHi at h
  exact ⟨by omega, by omega⟩

/-! #### Bins of ordinary blocks -/

theorem ordInBin_subset {i : ZMod P.q} {b : ℕ} (hb : b < P.nBins) :
    C.ordInBin i b ⊆ C.ordIdx i := by
  intro a ha
  obtain ⟨h1, h2⟩ := C.mem_ordInBin.1 ha
  obtain ⟨b1, -, -, b4⟩ := P.bin_bounds hb
  exact C.mem_ordIdx.2 ⟨⟨by omega, by omega⟩, h2⟩

theorem mem_ordInBin_binOf {i : ZMod P.q} {a : ℕ} (ha : a ∈ C.ordIdx i) :
    a ∈ C.ordInBin i (P.binOf a) := by
  obtain ⟨⟨h1, h2⟩, h3⟩ := C.mem_ordIdx.1 ha
  obtain ⟨-, h4, h5⟩ := P.binOf_spec h1 h2
  exact C.mem_ordInBin.2 ⟨⟨h4, h5⟩, h3⟩

theorem binOf_of_mem_ordInBin {i : ZMod P.q} {a b : ℕ} (hb : b < P.nBins)
    (ha : a ∈ C.ordInBin i b) : P.binOf a = b := by
  obtain ⟨⟨h1, h2⟩, -⟩ := C.mem_ordInBin.1 ha
  exact P.binOf_eq hb h1 h2

/-! #### Counts in a bin -/

/-- A window of length at most `2K` meets the outer radii of at most one four-letter block,
so it contains at most two used radii. -/
theorem card_used_le_two (i : ZMod P.q) {lo hi : ℕ} (hhi : hi ≤ lo + 2 * constK) :
    ((Finset.Ico lo hi).filter fun a => C.UsedRad i a).card ≤ 2 := by
  have hK := constK_mul_ten
  by_cases hne : ((Finset.Ico lo hi).filter fun a => C.UsedRad i a).Nonempty
  · obtain ⟨a0, ha0⟩ := hne
    rw [Finset.mem_filter, Finset.mem_Ico] at ha0
    obtain ⟨⟨hlo0, hhi0⟩, hu0⟩ := ha0
    obtain ⟨d0, k0, hdk0, hr0⟩ := hu0
    have hr0' : a0 = sConn d0 k0 ∨ a0 = sConn d0 k0 - d0 := hr0
    obtain ⟨⟨hd01, hd0H⟩, ⟨hk01, hk0⟩, -⟩ := hdk0
    have hs0 := sConn_ge (d := d0) hk01
    refine (Finset.card_le_card (t := {sConn d0 k0, sConn d0 k0 - d0}) ?_).trans
      ((Finset.card_insert_le _ _).trans (by simp))
    intro a ha
    rw [Finset.mem_filter, Finset.mem_Ico] at ha
    obtain ⟨⟨hlo, hhi'⟩, hu⟩ := ha
    obtain ⟨d, k, hdk, hr⟩ := hu
    have hr' : a = sConn d k ∨ a = sConn d k - d := hr
    obtain ⟨⟨hd1, hdH⟩, ⟨hk1, hk⟩, -⟩ := id hdk
    have hs := sConn_ge (d := d) hk1
    rw [Finset.mem_insert, Finset.mem_singleton]
    by_cases hdd : (d, k) = (d0, k0)
    · simp only [Prod.mk.injEq] at hdd
      obtain ⟨rfl, rfl⟩ := hdd
      exact hr'
    · exfalso
      have hsep := sConn_sep hd1 hdH hd01 hd0H hk1 hk hk01 hk0 hdd
      omega
  · rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    omega

/-- **Ordinary blocks per bin** (Lemma 4.3): `v - 2⌈v/10⌉ - 2 > 0.79 K`. -/
theorem ord_count (i : ZMod P.q) {b : ℕ} (hb : b < P.nBins) :
    79 * constK ≤ 100 * (C.ordInBin i b).card := by
  obtain ⟨-, h2, h3, h4⟩ := P.bin_bounds hb
  have hK := constK_eq
  have hjq := P.radHi_lt_q
  obtain ⟨Bp, hBp⟩ : ∃ S : Finset ℕ, S = (Finset.Ico (binStart b) (P.binEnd b)).filter
      (fun a : ℕ => P.ctr i + (a : ZMod P.q) ∉ P.Yset) := ⟨_, rfl⟩
  obtain ⟨Bm, hBm⟩ : ∃ S : Finset ℕ, S = (Finset.Ico (binStart b) (P.binEnd b)).filter
      (fun a : ℕ => P.ctr i - (a : ZMod P.q) ∉ P.Yset) := ⟨_, rfl⟩
  obtain ⟨U, hU⟩ : ∃ S : Finset ℕ, S = (Finset.Ico (binStart b) (P.binEnd b)).filter
      (fun a => C.UsedRad i a) := ⟨_, rfl⟩
  have hbp := P.card_bad_plus_le (P.ctr i) (x := binStart b) (y := P.binEnd b) (by omega)
  have hbm := P.card_bad_minus_le (P.ctr i) (x := binStart b) (y := P.binEnd b) (by omega)
  have hus := C.card_used_le_two i (lo := binStart b) (hi := P.binEnd b) h3
  rw [← hBp] at hbp
  rw [← hBm] at hbm
  rw [← hU] at hus
  have hcov : Finset.Ico (binStart b) (P.binEnd b) ⊆ C.ordInBin i b ∪ (Bp ∪ (Bm ∪ U)) := by
    intro a ha
    by_cases hp : P.ctr i + (a : ZMod P.q) ∈ P.Yset
    · by_cases hm : P.ctr i - (a : ZMod P.q) ∈ P.Yset
      · by_cases hu : C.UsedRad i a
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_right _ ?_))
          rw [hU]
          exact Finset.mem_filter.2 ⟨ha, hu⟩
        · exact Finset.mem_union_left _ (C.mem_ordInBin.2 ⟨Finset.mem_Ico.1 ha, hp, hm, hu⟩)
      · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
        rw [hBm]
        exact Finset.mem_filter.2 ⟨ha, hm⟩
    · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
      rw [hBp]
      exact Finset.mem_filter.2 ⟨ha, hp⟩
  have hc := Finset.card_le_card hcov
  have u1 := Finset.card_union_le (C.ordInBin i b) (Bp ∪ (Bm ∪ U))
  have u2 := Finset.card_union_le Bp (Bm ∪ U)
  have u3 := Finset.card_union_le Bm U
  rw [Nat.card_Ico] at hc
  omega

/-- The exchange inequality of Lemma 4.3: `3 + 2·6401 + 6 D* < 0.79 K ≤ count of ordinary`. -/
theorem exchange_lt_ord (i : ZMod P.q) {b : ℕ} (hb : b < P.nBins) :
    3 + 2 * 6401 + 6 * (1 + 16000) < (C.ordInBin i b).card := by
  have h := C.ord_count i hb
  have hK := constK_eq
  omega

/-- At most `6400` prescribed blocks have label `i` (Lemma 4.1 (ii)). -/
theorem card_prescIdx_le (i : ZMod P.q) : (C.prescIdx i).card ≤ 6400 := by
  have hinj : Set.InjOn (fun yz : ZMod P.q × ZMod P.q => s(yz.1, yz.2))
      (C.prescIdx i : Set (ZMod P.q × ZMod P.q)) := by
    rintro ⟨y, z⟩ h1 ⟨y', z'⟩ h2 h
    have h1' := (C.mem_prescIdx.1 (Finset.mem_coe.1 h1)).1
    have h2' := (C.mem_prescIdx.1 (Finset.mem_coe.1 h2)).1
    have h' : s(y, z) = s(y', z') := h
    rcases Sym2.eq_iff.1 h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exfalso
      omega
  rw [← Finset.card_image_of_injOn hinj]
  apply C.card_lbl_le i
  intro e he
  obtain ⟨⟨y, z⟩, hyz, rfl⟩ := Finset.mem_image.1 he
  obtain ⟨-, ⟨hne, x, j, hj, hy, hz⟩, hl⟩ := C.mem_prescIdx.1 hyz
  exact ⟨⟨x, j, hj, y, hy, z, hz, hne, rfl⟩, hl⟩

/-- Distinct four-letter blocks of one label are assigned to distinct bins. -/
theorem conn_bin_unique {i : ZMod P.q} {d k d' k' : ℕ} (h : C.IsConn i d k)
    (h' : C.IsConn i d' k')
    (hb : P.binOf (Params.connMid d k) = P.binOf (Params.connMid d' k')) : d = d' ∧ k = k' := by
  obtain ⟨⟨hd1, hdH⟩, ⟨hk1, hk⟩, -⟩ := h
  obtain ⟨⟨hd1', hdH'⟩, ⟨hk1', hk'⟩, -⟩ := h'
  by_contra hne
  have hne' : (d, k) ≠ (d', k') := fun he => hne (by simp only [Prod.mk.injEq] at he; exact he)
  have hsep := sConn_sep hd1 hdH hd1' hdH' hk1 hk hk1' hk' hne'
  obtain ⟨-, -, -, m1, m2, m3, m4⟩ := P.conn_ranges hd1 hdH hk1 hk
  obtain ⟨-, -, -, m1', m2', m3', m4'⟩ := P.conn_ranges hd1' hdH' hk1' hk'
  obtain ⟨hlt, hs, he⟩ := P.binOf_spec m1 m2
  obtain ⟨-, hs', he'⟩ := P.binOf_spec m1' m2'
  rw [hb] at hlt hs he
  obtain ⟨-, -, hlen, -⟩ := P.bin_bounds hlt
  have hK := constK_mul_ten
  have hH := constH_eq
  omega

/-- At most one four-letter block of label `i` is assigned to bin `b`: any finset of used
blocks `(d, k)` with `binOf (connMid d k) = b` has at most one element. -/
theorem card_conn_le_one {i : ZMod P.q} {b : ℕ} (T : Finset (ℕ × ℕ))
    (hT : ∀ dk ∈ T, C.IsConn i dk.1 dk.2 ∧ P.binOf (Params.connMid dk.1 dk.2) = b) :
    T.card ≤ 1 := by
  rw [Finset.card_le_one]
  rintro ⟨d, k⟩ h ⟨d', k'⟩ h'
  have h1 : C.IsConn i d k := (hT _ h).1
  have h2 : C.IsConn i d' k' := (hT _ h').1
  have hb1 : P.binOf (Params.connMid d k) = b := (hT _ h).2
  have hb2 : P.binOf (Params.connMid d' k') = b := (hT _ h').2
  obtain ⟨rfl, rfl⟩ := C.conn_bin_unique h1 h2 (hb1.trans hb2.symm)
  rfl

/-- **Special blocks per bin**: at most `6400 + 1 = 6401`. -/
theorem card_special_le (i : ZMod P.q) (b : ℕ) (T : Finset (ℕ × ℕ))
    (hT : ∀ dk ∈ T, C.IsConn i dk.1 dk.2 ∧ P.binOf (Params.connMid dk.1 dk.2) = b) :
    (C.prescInBin i b).card + T.card ≤ 6401 := by
  have h1 : (C.prescInBin i b).card ≤ 6400 :=
    (Finset.card_filter_le _ _).trans (C.card_prescIdx_le i)
  have h2 := C.card_conn_le_one T hT
  omega

/-! #### Signs, radii and junctions of special blocks -/

/-- Both letters of a prescribed block of label `i` have the same sign; their radii lie in
`(2H, N - 2H]` and differ by less than `B` (proof of Lemma 4.3). -/
theorem presc_geom {i y z : ZMod P.q} (h : (y, z) ∈ C.prescIdx i) :
    ∃ a b : ℕ, 2 * constH < a ∧ a + 2 * constH ≤ P.halfQ ∧ 2 * constH < b ∧
      b + 2 * constH ≤ P.halfQ ∧ a < b + constB ∧ b < a + constB ∧ P.rad i y = a ∧
      P.rad i z = b ∧
      ((y = P.ctr i + (a : ZMod P.q) ∧ z = P.ctr i + (b : ZMod P.q)) ∨
        (y = P.ctr i - (a : ZMod P.q) ∧ z = P.ctr i - (b : ZMod P.q))) := by
  obtain ⟨-, hadj, hl⟩ := C.mem_prescIdx.1 h
  obtain ⟨hne, x, j, hj, hy, hz⟩ := hadj
  have hf := C.far_two_lbl hj hy hz hne
  rw [hl] at hf
  have hd := C.cdist_lt_constB hj hy hz
  obtain ⟨a, b, ha1, ha2, hb1, hb2, hab, hba, hs⟩ := P.presc_side hf.1 hf.2 hd
  refine ⟨a, b, ha1, ha2, hb1, hb2, hab, hba, ?_, ?_, hs⟩
  · rcases hs with ⟨hya, -⟩ | ⟨hya, -⟩
    · rw [hya]
      exact P.rad_add i (by omega)
    · rw [hya]
      exact P.rad_sub i (by omega)
  · rcases hs with ⟨-, hzb⟩ | ⟨-, hzb⟩
    · rw [hzb]
      exact P.rad_add i (by omega)
    · rw [hzb]
      exact P.rad_sub i (by omega)

/-- Junction at a prescribed block: an ordinary radius `a` of the bin of the block gives a
letter of the block's sign at circular distance `< H` from both letters of the block. -/
theorem presc_junction {i y z : ZMod P.q} (h : (y, z) ∈ C.prescIdx i) {a : ℕ}
    (ha : binStart (P.binOf (prescPos i (y, z))) ≤ a ∧
      a < P.binEnd (P.binOf (prescPos i (y, z)))) :
    (y = P.ctr i + (P.rad i y : ZMod P.q) ∧ z = P.ctr i + (P.rad i z : ZMod P.q) ∧
        cdist (P.ctr i + (a : ZMod P.q)) y < constH ∧
        cdist (P.ctr i + (a : ZMod P.q)) z < constH) ∨
      (y = P.ctr i - (P.rad i y : ZMod P.q) ∧ z = P.ctr i - (P.rad i z : ZMod P.q) ∧
        cdist (P.ctr i - (a : ZMod P.q)) y < constH ∧
        cdist (P.ctr i - (a : ZMod P.q)) z < constH) := by
  obtain ⟨a1, b1, ha1, ha2, hb1, hb2, hab, hba, hr1, hr2, hs⟩ := C.presc_geom h
  have hpos : prescPos i (y, z) = (a1 + b1) / 2 := by
    show (P.rad i y + P.rad i z) / 2 = (a1 + b1) / 2
    rw [hr1, hr2]
  rw [hpos] at ha
  have hH := constH_eq
  have hB := constB_eq
  have hK := constK_eq
  have hm1 : radLo ≤ (a1 + b1) / 2 := by
    unfold radLo
    omega
  have hm2 : (a1 + b1) / 2 ≤ P.radHi := by
    unfold Params.radHi
    omega
  obtain ⟨hlt, hs1, he1⟩ := P.binOf_spec hm1 hm2
  obtain ⟨-, -, hlen, -⟩ := P.bin_bounds hlt
  have d1 : a ≤ a1 + (2 * constK + constB) := by omega
  have d2 : a1 ≤ a + (2 * constK + constB) := by omega
  have d3 : a ≤ b1 + (2 * constK + constB) := by omega
  have d4 : b1 ≤ a + (2 * constK + constB) := by omega
  rw [hr1, hr2]
  rcases hs with ⟨hya, hzb⟩ | ⟨hya, hzb⟩
  · refine Or.inl ⟨hya, hzb, ?_, ?_⟩
    · rw [hya]
      have := bc_cdist_add_le (P.ctr i) d1 d2
      omega
    · rw [hzb]
      have := bc_cdist_add_le (P.ctr i) d3 d4
      omega
  · refine Or.inr ⟨hya, hzb, ?_, ?_⟩
    · rw [hya]
      have := bc_cdist_sub_le (P.ctr i) d1 d2
      omega
    · rw [hzb]
      have := bc_cdist_sub_le (P.ctr i) d3 d4
      omega

/-- Junction at a four-letter block: both end letters `c + s` and `c + (s - d)` (sign `+`)
are at circular distance `< H` from `c + a` for every radius `a` of the block's bin. -/
theorem conn_junction {i : ZMod P.q} {d k : ℕ} (h : C.IsConn i d k) {a : ℕ}
    (ha : binStart (P.binOf (Params.connMid d k)) ≤ a ∧
      a < P.binEnd (P.binOf (Params.connMid d k))) :
    cdist (P.ctr i + (a : ZMod P.q)) (P.ctr i + (sConn d k : ZMod P.q)) < constH ∧
      cdist (P.ctr i + (a : ZMod P.q)) (P.ctr i + ((sConn d k - d : ℕ) : ZMod P.q)) <
        constH := by
  obtain ⟨⟨hd1, hdH⟩, ⟨hk1, hk⟩, -⟩ := h
  obtain ⟨-, -, -, m1, m2, m3, m4⟩ := P.conn_ranges hd1 hdH hk1 hk
  obtain ⟨hlt, hs1, he1⟩ := P.binOf_spec m1 m2
  obtain ⟨-, -, hlen, -⟩ := P.bin_bounds hlt
  have hH := constH_eq
  have hK := constK_eq
  have e1 := bc_cdist_add_le (P.ctr i) (a := a) (a' := sConn d k) (D := 2 * constK + constH / 2 + 1)
    (by omega) (by omega)
  have e2 := bc_cdist_add_le (P.ctr i) (a := a) (a' := sConn d k - d)
    (D := 2 * constK + constH / 2 + 1) (by omega) (by omega)
  exact ⟨by omega, by omega⟩

/-! #### Letters of the blocks -/

theorem ordBlock_ok {i : ZMod P.q} {a : ℕ} (ha : a ∈ C.ordIdx i) :
    (∀ y ∈ P.ordBlock i a, y ∈ P.Yset) ∧ P.ctr i + (a : ZMod P.q) ≠ P.ctr i - (a : ZMod P.q) := by
  obtain ⟨-, hp, hm, -⟩ := (C.mem_ordIdx.1 ha)
  obtain ⟨h1, h2⟩ := C.ordIdx_range ha
  refine ⟨?_, P.radPair_ne i h1 h2⟩
  intro y hy
  unfold Params.ordBlock at hy
  rw [List.mem_cons, List.mem_singleton] at hy
  rcases hy with rfl | rfl
  · exact hp
  · exact hm

theorem prescBlock_ok {i y z : ZMod P.q} (h : (y, z) ∈ C.prescIdx i) :
    y ∈ P.Yset ∧ z ∈ P.Yset ∧ y ≠ z := by
  obtain ⟨-, ⟨hne, x, j, hj, hy, hz⟩, -⟩ := C.mem_prescIdx.1 h
  exact ⟨C.Lc_subset x j hj hy, C.Lc_subset x j hj hz, hne⟩

theorem connBlock_ok {i : ZMod P.q} {d k : ℕ} (h : C.IsConn i d k) :
    (∀ y ∈ P.connBlockOf i (d, k), y ∈ P.Yset) ∧
      P.outerA (P.connU i d k) d k ≠ P.connU i d k ∧
      P.connU i d k ≠ P.connU i d k + (d : ZMod P.q) ∧
      P.connU i d k + (d : ZMod P.q) ≠ P.outerB (P.connU i d k) d k := by
  obtain ⟨⟨hd1, hdH⟩, ⟨hk1, hk⟩, ⟨hA, hB⟩, hu, hud, -⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y hy
    change y ∈ [P.outerA (P.connU i d k) d k, P.connU i d k, P.connU i d k + (d : ZMod P.q),
      P.outerB (P.connU i d k) d k] at hy
    rw [List.mem_cons, List.mem_cons, List.mem_cons, List.mem_singleton] at hy
    rcases hy with rfl | rfl | rfl | rfl
    · exact hA
    · exact hu
    · exact hud
    · exact hB
  · intro he
    have h' := P.cdist_outerA (P.connU i d k) hdH hk1 hk
    rw [he, cdist_self] at h'
    omega
  · intro he
    have h' := P.cdist_mid (P.connU i d k) hd1 hdH
    rw [← he, cdist_self] at h'
    omega
  · intro he
    have h' := P.cdist_outerB (P.connU i d k) hdH hk1 hk
    rw [he, cdist_self] at h'
    omega

/-- The middle pair of a four-letter block is a connector pair. -/
theorem mid_connector {i : ZMod P.q} {d k : ℕ} (h : C.IsConn i d k) :
    cdist (P.connU i d k) (P.connU i d k + (d : ZMod P.q)) ≤ constH ∧
      ¬ C.Adj (P.connU i d k) (P.connU i d k + (d : ZMod P.q)) := by
  obtain ⟨⟨hd1, hdH⟩, -, -, -, -, hna⟩ := h
  rw [P.cdist_mid _ hd1 hdH]
  exact ⟨hdH, hna⟩

/-! #### Private pairs: distance -/

theorem ordPair_distant {i : ZMod P.q} {a : ℕ} (ha : a ∈ C.ordIdx i) :
    constH < cdist (P.ctr i + (a : ZMod P.q)) (P.ctr i - (a : ZMod P.q)) := by
  obtain ⟨h1, h2⟩ := C.ordIdx_range ha
  exact (P.distant_iff i h1 h2).2 (C.mem_ordIdx.1 ha).1

theorem outer1_distant {i : ZMod P.q} {d k : ℕ} (h : C.IsConn i d k) :
    constH < cdist (P.outerA (P.connU i d k) d k) (P.connU i d k) := by
  obtain ⟨⟨-, hdH⟩, ⟨hk1, hk⟩, -⟩ := h
  exact P.cdist_outerA _ hdH hk1 hk

theorem outer2_distant {i : ZMod P.q} {d k : ℕ} (h : C.IsConn i d k) :
    constH < cdist (P.connU i d k + (d : ZMod P.q)) (P.outerB (P.connU i d k) d k) := by
  obtain ⟨⟨-, hdH⟩, ⟨hk1, hk⟩, -⟩ := h
  exact P.cdist_outerB _ hdH hk1 hk

theorem presc_close {i y z : ZMod P.q} (h : (y, z) ∈ C.prescIdx i) : cdist y z < constH := by
  obtain ⟨-, hadj, -⟩ := C.mem_prescIdx.1 h
  have h1 := C.cdist_lt_of_adj hadj
  have h2 := constB_eq
  have h3 := constH_eq
  omega

/-! #### Private pairs: global uniqueness -/

/-- An ordinary pair determines its label and its radius. -/
theorem ordPair_inj {i i' : ZMod P.q} {a a' : ℕ} (ha : a ∈ C.ordIdx i) (ha' : a' ∈ C.ordIdx i')
    (h : P.radPair i a = P.radPair i' a') : i = i' ∧ a = a' := by
  obtain ⟨h1, h2⟩ := C.ordIdx_range ha
  obtain ⟨h1', h2'⟩ := C.ordIdx_range ha'
  exact P.radPair_inj h1 h2 h1' h2' h

/-- A prescribed pair determines its label and its block. -/
theorem prescPair_inj {i i' y z y' z' : ZMod P.q} (h : (y, z) ∈ C.prescIdx i)
    (h' : (y', z') ∈ C.prescIdx i') (he : s(y, z) = s(y', z')) : i = i' ∧ y = y' ∧ z = z' := by
  obtain ⟨hv, -, hl⟩ := C.mem_prescIdx.1 h
  obtain ⟨hv', -, hl'⟩ := C.mem_prescIdx.1 h'
  rw [← hl, ← hl', he]
  refine ⟨rfl, ?_⟩
  rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact ⟨h1, h2⟩
  · exfalso
    rw [h1, h2] at hv
    omega

/-- The first outer pair determines the label and the block. -/
theorem outer1_inj' {i i' : ZMod P.q} {d k d' k' : ℕ} (h : C.IsConn i d k)
    (h' : C.IsConn i' d' k')
    (he : P.outer1 (P.connU i d k) d k = P.outer1 (P.connU i' d' k') d' k') :
    i = i' ∧ d = d' ∧ k = k' := by
  obtain ⟨⟨hd1, hdH⟩, ⟨hk1, hk⟩, -⟩ := h
  obtain ⟨⟨hd1', hdH'⟩, ⟨hk1', hk'⟩, -⟩ := h'
  obtain ⟨hu, hdd, hkk⟩ := P.outer1_inj hd1 hdH hd1' hdH' hk1 hk hk1' hk' he
  refine ⟨?_, hdd, hkk⟩
  have e1 := P.connLabel_connU i d k
  rw [hu, hdd, hkk] at e1
  exact e1.symm.trans (P.connLabel_connU i' d' k')

/-- The second outer pair determines the label and the block. -/
theorem outer2_inj' {i i' : ZMod P.q} {d k d' k' : ℕ} (h : C.IsConn i d k)
    (h' : C.IsConn i' d' k')
    (he : P.outer2 (P.connU i d k) d k = P.outer2 (P.connU i' d' k') d' k') :
    i = i' ∧ d = d' ∧ k = k' := by
  obtain ⟨⟨hd1, hdH⟩, ⟨hk1, hk⟩, -⟩ := h
  obtain ⟨⟨hd1', hdH'⟩, ⟨hk1', hk'⟩, -⟩ := h'
  obtain ⟨hu, hdd, hkk⟩ := P.outer2_inj hd1 hdH hd1' hdH' hk1 hk hk1' hk' he
  refine ⟨?_, hdd, hkk⟩
  have e1 := P.connLabel_connU i d k
  rw [hu, hdd, hkk] at e1
  exact e1.symm.trans (P.connLabel_connU i' d' k')

/-- A first outer pair is never a second outer pair. -/
theorem outer1_ne_outer2' {i i' : ZMod P.q} {d k d' k' : ℕ} (h : C.IsConn i d k)
    (h' : C.IsConn i' d' k') :
    P.outer1 (P.connU i d k) d k ≠ P.outer2 (P.connU i' d' k') d' k' := by
  obtain ⟨⟨-, hdH⟩, ⟨hk1, hk⟩, -⟩ := h
  obtain ⟨⟨hd1', hdH'⟩, ⟨hk1', hk'⟩, -⟩ := h'
  exact P.outer1_ne_outer2 _ _ hdH hd1' hdH' hk1 hk hk1' hk'

theorem ordPair_ne_presc {i i' y z : ZMod P.q} {a : ℕ} (ha : a ∈ C.ordIdx i)
    (h : (y, z) ∈ C.prescIdx i') : P.radPair i a ≠ s(y, z) := by
  intro he
  have h1 := bc_cdist_eq_of_sym2_eq he
  have h2 := C.ordPair_distant ha
  have h3 := C.presc_close h
  omega

theorem ordPair_ne_outer1 {i i' : ZMod P.q} {a d k : ℕ} (ha : a ∈ C.ordIdx i)
    (h : C.IsConn i' d k) : P.radPair i a ≠ P.outer1 (P.connU i' d k) d k := by
  intro he
  obtain ⟨⟨hd1, hdH⟩, ⟨hk1, hk⟩, -⟩ := id h
  obtain ⟨-, -, hsN, -⟩ := P.conn_ranges hd1 hdH hk1 hk
  have hs := sConn_ge (d := d) hk1
  obtain ⟨h1, h2⟩ := C.ordIdx_range ha
  rw [P.outer1_connU] at he
  obtain ⟨rfl, rfl⟩ := P.radPair_inj h1 h2 (by omega) hsN he
  exact (C.mem_ordIdx.1 ha).2.2.2 ⟨d, k, h, Or.inl rfl⟩

theorem ordPair_ne_outer2 {i i' : ZMod P.q} {a d k : ℕ} (ha : a ∈ C.ordIdx i)
    (h : C.IsConn i' d k) : P.radPair i a ≠ P.outer2 (P.connU i' d k) d k := by
  intro he
  obtain ⟨⟨hd1, hdH⟩, ⟨hk1, hk⟩, -⟩ := id h
  obtain ⟨hle, hs1, hsN, -⟩ := P.conn_ranges hd1 hdH hk1 hk
  obtain ⟨h1, h2⟩ := C.ordIdx_range ha
  rw [P.outer2_connU _ hle] at he
  obtain ⟨rfl, rfl⟩ := P.radPair_inj h1 h2 hs1 (by omega) he
  exact (C.mem_ordIdx.1 ha).2.2.2 ⟨d, k, h, Or.inr rfl⟩

theorem presc_ne_outer1 {i i' y z : ZMod P.q} {d k : ℕ} (h : (y, z) ∈ C.prescIdx i)
    (h' : C.IsConn i' d k) : s(y, z) ≠ P.outer1 (P.connU i' d k) d k := by
  intro he
  have h1 := bc_cdist_eq_of_sym2_eq he
  have h2 := C.outer1_distant (i := i') (d := d) (k := k) h'
  have h3 := C.presc_close h
  omega

theorem presc_ne_outer2 {i i' y z : ZMod P.q} {d k : ℕ} (h : (y, z) ∈ C.prescIdx i)
    (h' : C.IsConn i' d k) : s(y, z) ≠ P.outer2 (P.connU i' d k) d k := by
  intro he
  have h1 := bc_cdist_eq_of_sym2_eq he
  have h2 := C.outer2_distant h'
  have h3 := C.presc_close h
  omega

/-- A connector pair (distance `≤ H`, not prescribed) is never a private pair. -/
theorem connector_ne_private {y z : ZMod P.q} (hH : cdist y z ≤ constH) (hA : ¬ C.Adj y z)
    (i : ZMod P.q) :
    (∀ a ∈ C.ordIdx i, s(y, z) ≠ P.radPair i a) ∧
      (∀ y' z', (y', z') ∈ C.prescIdx i → s(y, z) ≠ s(y', z')) ∧
      (∀ d k, C.IsConn i d k →
        s(y, z) ≠ P.outer1 (P.connU i d k) d k ∧ s(y, z) ≠ P.outer2 (P.connU i d k) d k) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a ha he
    have h1 := bc_cdist_eq_of_sym2_eq he
    have h2 := C.ordPair_distant ha
    omega
  · intro y' z' h he
    obtain ⟨-, hadj, -⟩ := C.mem_prescIdx.1 h
    rcases Sym2.eq_iff.1 he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hA hadj
    · exact hA (C.adj_symm hadj)
  · intro d k h
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have h1 := bc_cdist_eq_of_sym2_eq he
      have h2 := C.outer1_distant h
      omega
    · have h1 := bc_cdist_eq_of_sym2_eq he
      have h2 := C.outer2_distant h
      omega

/-! #### Private pairs: coverage -/

/-- **Distant pairs.** A distant pair of letters `{u, v}` is the pair of an ordinary block of
label `u + v` or an outer pair of a four-letter block of label `u + v`. -/
theorem distant_cover {u v : ZMod P.q} (hu : u ∈ P.Yset) (hv : v ∈ P.Yset)
    (hd : constH < cdist u v) :
    (∃ a ∈ C.ordIdx (u + v), s(u, v) = P.radPair (u + v) a) ∨
      ∃ d k, C.IsConn (u + v) d k ∧
        (s(u, v) = P.outer1 (P.connU (u + v) d k) d k ∨
          s(u, v) = P.outer2 (P.connU (u + v) d k) d k) := by
  have huv : u ≠ v := by
    rintro rfl
    rw [cdist_self] at hd
    omega
  obtain ⟨a, ha1, haN, he⟩ := P.exists_radPair huv
  have hcd := bc_cdist_eq_of_sym2_eq he
  rw [hcd] at hd
  have hJ := (P.distant_iff (u + v) ha1 haN).1 hd
  obtain ⟨hp, hm⟩ := bc_mem_of_sym2_eq he.symm hu hv
  by_cases hused : C.UsedRad (u + v) a
  · obtain ⟨d, k, hdk, hr⟩ := hused
    have hr' : a = sConn d k ∨ a = sConn d k - d := hr
    obtain ⟨⟨hd1, hdH⟩, ⟨hk1, hk⟩, -⟩ := id hdk
    obtain ⟨hle, -, -, -⟩ := P.conn_ranges hd1 hdH hk1 hk
    refine Or.inr ⟨d, k, hdk, ?_⟩
    rcases hr' with hr | hr
    · left
      rw [P.outer1_connU, he, hr]
    · right
      rw [P.outer2_connU _ hle, he, hr]
  · exact Or.inl ⟨a, C.mem_ordIdx.2 ⟨hJ, hp, hm, hused⟩, he⟩

/-- **Prescribed pairs.** A prescribed pair is the pair of a prescribed block of its label. -/
theorem presc_cover {y z : ZMod P.q} (h : C.Adj y z) :
    ∃ y' z', (y', z') ∈ C.prescIdx (C.lbl s(y, z)) ∧ s(y, z) = s(y', z') := by
  have hne : y.val ≠ z.val := fun hv => h.1 (ZMod.val_injective _ hv)
  rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · exact ⟨y, z, C.mem_prescIdx.2 ⟨hlt, h, rfl⟩, rfl⟩
  · refine ⟨z, y, C.mem_prescIdx.2 ⟨hgt, C.adj_symm h, by rw [Sym2.eq_swap]⟩, Sym2.eq_swap⟩

/-! #### Hits -/

/-- Every distant pair `{u, v}` is hit by a block of label `u + v`. -/
theorem hits_distant {u v : ZMod P.q} (hu : u ∈ P.Yset) (hv : v ∈ P.Yset)
    (hd : constH < cdist u v) :
    (∃ a ∈ C.ordIdx (u + v), Hits {u, v} (P.ordBlock (u + v) a)) ∨
      ∃ d k, C.IsConn (u + v) d k ∧ Hits {u, v} (P.connBlockOf (u + v) (d, k)) := by
  rcases C.distant_cover hu hv hd with ⟨a, ha, he⟩ | ⟨d, k, hdk, he | he⟩
  · exact Or.inl ⟨a, ha, bc_hits_pair he.symm⟩
  · have hm := bc_mem_pair_of_sym2_eq he.symm
    exact Or.inr ⟨d, k, hdk, 0, by simp [Params.connBlockOf, Params.connBlock], hm.1, hm.2⟩
  · have hm := bc_mem_pair_of_sym2_eq he.symm
    exact Or.inr ⟨d, k, hdk, 2, by simp [Params.connBlockOf, Params.connBlock], hm.1, hm.2⟩

/-- Every prescribed pair `{y, z}` is hit by a prescribed block of its label. -/
theorem hits_presc {y z : ZMod P.q} (h : C.Adj y z) :
    ∃ y' z', (y', z') ∈ C.prescIdx (C.lbl s(y, z)) ∧ Hits {y, z} [y', z'] := by
  obtain ⟨y', z', h', he⟩ := C.presc_cover h
  exact ⟨y', z', h', bc_hits_pair he.symm⟩

/-- **Connector pairs.** A connector pair of letters is the middle pair of four-letter blocks
of at least `8H` distinct labels (Lemma 4.2). -/
theorem card_connLabels {u v : ZMod P.q} (hu : u ∈ P.Yset) (hv : v ∈ P.Yset) (huv : u ≠ v)
    (hH : cdist u v ≤ constH) (hA : ¬ C.Adj u v) :
    8 * constH ≤ (Finset.univ.filter fun i =>
      ∃ d k, C.IsConn i d k ∧ Hits {u, v} (P.connBlockOf i (d, k))).card := by
  obtain ⟨u0, d, hd1, hdH, he⟩ := P.exists_connRep huv hH
  obtain ⟨hu0, hud0⟩ := bc_mem_of_sym2_eq he.symm hu hv
  have hna : ¬ C.Adj u0 (u0 + (d : ZMod P.q)) := by
    intro h
    rcases Sym2.eq_iff.1 he with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2] at hA
      exact hA h
    · rw [h1, h2] at hA
      exact hA (C.adj_symm h)
  have hm := bc_mem_pair_of_sym2_eq he.symm
  refine (P.card_connLabels_ge u0 hd1 hdH).trans (Finset.card_le_card ?_)
  intro i hi
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.1 hi
  rw [Finset.mem_filter, Finset.mem_Icc] at hk
  refine Finset.mem_filter.2 ⟨Finset.mem_univ _, d, k, ?_, ?_⟩
  · unfold IsConn
    rw [P.connU_connLabel]
    exact ⟨⟨hd1, hdH⟩, hk.1, hk.2, hu0, hud0, hna⟩
  · refine ⟨1, by simp [Params.connBlockOf, Params.connBlock], ?_, ?_⟩
    · show P.connU (P.connLabel u0 d k) d k ∈ ({u, v} : Finset (ZMod P.q))
      rw [P.connU_connLabel]
      exact hm.1
    · show P.connU (P.connLabel u0 d k) d k + (d : ZMod P.q) ∈ ({u, v} : Finset (ZMod P.q))
      rw [P.connU_connLabel]
      exact hm.2

end CliqueSystem

end

end Conjectures.Mathoverflow.KriesellDegreeTwo
