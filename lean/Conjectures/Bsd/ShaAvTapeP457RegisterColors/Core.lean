import Conjectures.Bsd.ClosureShaAvTapeV1

/-!
Copyright (c) 2026 Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
SPDX-License-Identifier: Apache-2.0

Proof of `L-bsd-sha-av-tape-p457-register-colors`
(`Conjectures.Bsd.ShaAvTapeP457RegisterColors : Conjectures.Bsd.ShaAvTapeV1.BlockTape1RegisterColors`).

Ported from openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/ShaFiniteness/Op/{Exponent,Power,Cost}.lean
- OAI/NumberTheory/ShaFiniteness/Direct/{Blocks,Ortho,Project}.lean
- OAI/NumberTheory/ShaFiniteness/Bundle/WC/{Neutral,NeutralLattice}.lean
- OAI/NumberTheory/ShaFiniteness/FoldedSq/Send.lean
- OAI/NumberTheory/ShaFiniteness/Tape/{Low,LowAct,Module,Section,Generic,SatAction,Sample,Recovery,Defect}.lean
- OAI/NumberTheory/ShaFiniteness/Tape/Register/{Construction,Pile,Train,Band,Palette,Color}.lean
-/

noncomputable section

open Filter Topology
open scoped BigOperators
open Conjectures.Bsd.ShaAvArenaV2
open Conjectures.Bsd.ShaAvArenaV2.NSA
open Conjectures.Bsd.ShaAvArenaV2.NSA.GermKit
open Conjectures.Bsd.ShaAvArenaV2.Growth
open Conjectures.Bsd.ShaAvImpossibleV1
open Conjectures.Bsd.ShaAvImpossibleV1.AR
open Conjectures.Bsd.ShaAvCoarseV1
open Conjectures.Bsd.ShaAvTapeV1

namespace Conjectures.Bsd.ShaAvTapeP457RegColors

/-! ## Part 1: Hyperreal `HasSt` / `Op` / `Script` Calculus -/

section NsaCalc
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel

theorem base_nonempty (j : ShelfModel.Stage) : (base j).NeBot :=
  Ultrafilter.neBot _

theorem hy_real_eq_germ (x : Hy ℝ) :
    ∃ (j : ShelfModel.Stage) (xv : Sample → ℝ), x = germ j xv :=
  let ⟨j, xv, h⟩ := hy_single_germ x; ⟨j, xv, h.symm⟩

theorem hy_nat_eq_germ (x : Hy ℕ) :
    ∃ (j : ShelfModel.Stage) (xv : Sample → ℕ), x = germ j xv :=
  let ⟨j, xv, h⟩ := hy_single_germ x; ⟨j, xv, h.symm⟩

theorem hy_int_eq_germ (x : Hy ℤ) :
    ∃ (j : ShelfModel.Stage) (xv : Sample → ℤ), x = germ j xv :=
  let ⟨j, xv, h⟩ := hy_single_germ x; ⟨j, xv, h.symm⟩

theorem hy_lt_iff_ev {α : Type} [LT α] {j : ShelfModel.Stage} {x y : Sample → α} :
    (germ j x : Hy α) < germ j y ↔ ∀ᶠ i in base j, x i < y i :=
  hyPred₂_iff (· < ·)

theorem hy_le_iff_ev {α : Type} [LE α] {j : ShelfModel.Stage} {x y : Sample → α} :
    (germ j x : Hy α) ≤ germ j y ↔ ∀ᶠ i in base j, x i ≤ y i :=
  hyPred₂_iff (· ≤ ·)

theorem hy_eq_iff_ev {α : Type} {j : ShelfModel.Stage} {x y : Sample → α} :
    (germ j x : Hy α) = germ j y ↔ ∀ᶠ i in base j, x i = y i :=
  germ_eq

theorem hy_reidx {α : Type} {j : ShelfModel.Stage} (r : Reidx j) (x : Sample → α) :
    (germ r.stage (fun i => x (r i)) : Hy α) = germ j x := by
  have h1 : (germEquiv α) (germ r.stage (fun i => x (r i))) = g r.stage (fun i => x (r i)) := by
    simp [germ]
  have h2 : (germEquiv α) (germ j x) = g j x := by
    simp [germ]
  exact (germEquiv α).injective (h1.trans ((g_reidx r x).trans h2.symm))

theorem hy_add_germ {j : ShelfModel.Stage} (x y : Sample → ℝ) :
    (germ j x : Hy ℝ) + germ j y = germ j (fun i => x i + y i) := hyMap₂_germ (· + ·) j x y

theorem hy_sub_germ {j : ShelfModel.Stage} (x y : Sample → ℝ) :
    (germ j x : Hy ℝ) - germ j y = germ j (fun i => x i - y i) := hyMap₂_germ (· - ·) j x y

theorem hy_mul_germ {α : Type} [Mul α] {j : ShelfModel.Stage} (x y : Sample → α) :
    (germ j x : Hy α) * germ j y = germ j (fun i => x i * y i) := hyMap₂_germ (· * ·) j x y

theorem hy_div_germ {j : ShelfModel.Stage} (x y : Sample → ℝ) :
    (germ j x : Hy ℝ) / germ j y = germ j (fun i => x i / y i) := hyMap₂_germ (· / ·) j x y

theorem hy_abs_germ {j : ShelfModel.Stage} (x : Sample → ℝ) :
    |(germ j x : Hy ℝ)| = germ j (fun i => |x i|) := by
  unfold abs
  change max (germ j x) (-germ j x) = germ j (fun i => max (x i) (-x i))
  have hneg : -(germ j x : Hy ℝ) = germ j (fun i => -x i) := hyMap_germ Neg.neg j x
  rw [hneg]
  exact hyMap₂_germ max j x (fun i => -x i)

theorem hy_int_add_germ {j : ShelfModel.Stage} (x y : Sample → ℤ) :
    (germ j x : Hy ℤ) + germ j y = germ j (fun i => x i + y i) := hyMap₂_germ (· + ·) j x y

theorem hy_map_germ {α β : Type} (f : α → β) {j : ShelfModel.Stage} (x : Sample → α) :
    hyMap f (germ j x) = germ j (fun i => f (x i)) :=
  hyMap_germ f j x

theorem hy_map2_germ {α β γ : Type} (f : α → β → γ) {j : ShelfModel.Stage}
    (x : Sample → α) (y : Sample → β) :
    hyMap₂ f (germ j x) (germ j y) = germ j (fun i => f (x i) (y i)) :=
  hyMap₂_germ f j x y

theorem hnat_to_real_germ {j : ShelfModel.Stage} (x : Sample → ℕ) :
    hnatToReal (germ j x) = germ j (fun i => (x i : ℝ)) :=
  hyMap_germ (fun k : ℕ => (k : ℝ)) j x

theorem hint_to_real_germ {j : ShelfModel.Stage} (x : Sample → ℤ) :
    hintToReal (germ j x) = germ j (fun i => (x i : ℝ)) :=
  hyMap_germ (fun z : ℤ => (z : ℝ)) j x

theorem std_eq_germ (j : ShelfModel.Stage) {α : Type} (a : α) :
    (std a : Hy α) = germ j (fun _ => a) :=
  (germ_const j a).symm

theorem std_zero_eq : (std 0 : Hy ℝ) = 0 := rfl
theorem std_one_eq : (std 1 : Hy ℝ) = 1 := rfl

theorem two_pow_eq_std (k : ℕ) : (2 : Hy ℝ) ^ k = std ((2 : ℝ) ^ k) := by
  induction k with
  | zero => simp [std_one_eq]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih, std_mul]
    rfl

theorem grow2_iff (x y : Hy ℝ) :
    Grow 2 x y ↔ ∃ k : ℕ, |x| ≤ (2 : Hy ℝ) ^ k * |y| := by
  unfold Grow
  have hmax : max (2 : Hy ℝ) |(2 : Hy ℝ)| = 2 := by
    rw [abs_of_pos (by norm_num : (0 : Hy ℝ) < 2), max_self]
  simp_rw [hmax]

theorem much2_one_iff (x : Hy ℝ) :
    Much 2 (1 : Hy ℝ) x ↔ ∀ m : ℕ, (std (m : ℝ) : Hy ℝ) < |x| := by
  unfold Much
  rw [grow2_iff]
  push Not
  constructor
  · intro h m
    obtain ⟨k, hk⟩ := exists_nat_gt (Real.log (max m 1) / Real.log 2)
    have hpow : (m : ℝ) ≤ (2 : ℝ) ^ k := by
      have hm1 : (1 : ℝ) ≤ max (m : ℝ) 1 := le_max_right _ _
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have := (div_lt_iff₀ hlog2).mp hk
      have hle : max (m : ℝ) 1 ≤ Real.exp ((k : ℝ) * Real.log 2) := by
        rw [← Real.log_le_iff_le_exp (by positivity)]
        exact this.le
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)] at hle
      exact (le_max_left _ _).trans hle
    have hs : (std (m : ℝ) : Hy ℝ) ≤ (2 : Hy ℝ) ^ k * |1| := by
      rw [abs_one, mul_one, two_pow_eq_std]
      exact std_strictMono.monotone hpow
    exact lt_of_le_of_lt hs (h k)
  · intro h k
    rw [abs_one, mul_one, two_pow_eq_std, show (2 : ℝ) ^ k = (((2 : ℕ) ^ k : ℕ) : ℝ) by push_cast; rfl]
    exact h (2 ^ k)

theorem much2_small_iff (x : Hy ℝ) :
    Much 2 x 1 ↔ ∀ ε : ℝ, 0 < ε → |x| < std ε := by
  unfold Much
  rw [grow2_iff]
  push Not
  constructor
  · intro h ε hε
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / ε)
    have hpow : (1 : ℝ) / ((2 : ℝ) ^ k) < ε := by
      have h2k : (k : ℝ) < (2 : ℝ) ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      have hlt : 1 / ε < (2 : ℝ) ^ k := hk.trans h2k
      have hε' : 0 < (2 : ℝ) ^ k := by positivity
      exact (div_lt_iff₀ hε').mpr (by linarith [(div_lt_iff₀ hε).mp hlt])
    have hk' := h k
    rw [abs_one] at hk'
    have h2pos : (0 : Hy ℝ) < (2 : Hy ℝ) ^ k := by positivity
    have h3 : |x| < ((2 : Hy ℝ) ^ k)⁻¹ := by
      exact lt_of_mul_lt_mul_left (by rwa [mul_inv_cancel₀ h2pos.ne']) h2pos.le
    have hinv : ((2 : Hy ℝ) ^ k)⁻¹ = std ((1 : ℝ) / (2 : ℝ) ^ k) := by
      rw [two_pow_eq_std, one_div]
      exact inv_eq_of_mul_eq_one_left (by
        rw [← std_mul, inv_mul_cancel₀ (by positivity : (2 : ℝ) ^ k ≠ 0)]; exact std_one_eq)
    exact lt_trans (hinv ▸ h3) (std_strictMono hpow)
  · intro h k
    have h1 : |x| < std ((1 : ℝ) / (2 : ℝ) ^ k) := h _ (by positivity)
    have h2pos : (0 : Hy ℝ) < (2 : Hy ℝ) ^ k := by positivity
    have hmul : (2 : Hy ℝ) ^ k * |x| < 1 := by
      calc
        (2 : Hy ℝ) ^ k * |x| < std ((2 : ℝ) ^ k) * std ((1 : ℝ) / (2 : ℝ) ^ k) := by
          rw [← two_pow_eq_std]; exact mul_lt_mul_of_pos_left h1 h2pos
        _ = std ((2 : ℝ) ^ k * (1 / (2 : ℝ) ^ k)) := (std_mul _ _).symm
        _ = 1 := by rw [mul_one_div_cancel (by positivity : (2 : ℝ) ^ k ≠ 0)]; rfl
    rw [abs_one]
    exact hmul

theorem hasSt_iff (x : Hy ℝ) (a : ℝ) :
    HasSt x a ↔ ∀ ε : ℝ, 0 < ε → |x - std a| < std ε :=
  much2_small_iff (x - std a)

theorem hasSt_of_std (a : ℝ) : HasSt (std a : Hy ℝ) a := by
  rw [hasSt_iff]
  intro ε hε
  rw [sub_self, abs_zero]
  exact std_strictMono hε

theorem hasSt_zero : HasSt (0 : Hy ℝ) 0 := hasSt_of_std 0

theorem hasSt_add {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (x + y) (a + b) := by
  rw [hasSt_iff] at hx hy ⊢
  intro ε hε
  rw [std_add]
  have htri : |x + y - (std a + std b)| ≤ |x - std a| + |y - std b| := by
    rw [show x + y - (std a + std b) = (x - std a) + (y - std b) by ring]
    exact abs_add_le _ _
  calc
    |x + y - (std a + std b)| ≤ |x - std a| + |y - std b| := htri
    _ < std (ε / 2) + std (ε / 2) := add_lt_add (hx _ (half_pos hε)) (hy _ (half_pos hε))
    _ = std ε := by rw [← std_add, add_halves]

theorem std_neg_eq (a : ℝ) : (std (-a) : Hy ℝ) = -std a :=
  eq_neg_of_add_eq_zero_left (by rw [← std_add, neg_add_cancel]; exact std_zero_eq)

theorem abs_std_eq (a : ℝ) : |(std a : Hy ℝ)| = std |a| := by
  rcases le_total 0 a with ha | ha
  · have hnn : (0 : Hy ℝ) ≤ std a := by rw [← std_zero_eq]; exact std_strictMono.monotone ha
    rw [abs_of_nonneg ha, abs_of_nonneg hnn]
  · have hnp : (std a : Hy ℝ) ≤ 0 := by rw [← std_zero_eq]; exact std_strictMono.monotone ha
    rw [abs_of_nonpos ha, abs_of_nonpos hnp, std_neg_eq]

theorem hasSt_mul {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (x * y) (a * b) := by
  rw [hasSt_iff] at hx hy ⊢
  intro ε hε
  rw [std_mul]
  let M : ℝ := |a| + |b| + 2
  have hM : 0 < M := by positivity
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ : 0 < δ := lt_min one_pos (by positivity)
  have hdx := hx δ hδ
  have hdy := hy δ hδ
  have hby : |y| ≤ std (|b| + 1) := by
    have htri : |y| ≤ |y - std b| + |std b| := by
      simpa using abs_add_le (y - std b) (std b)
    have h1 : |y - std b| ≤ std 1 := hdy.le.trans (std_strictMono.monotone (min_le_left _ _))
    calc
      |y| ≤ |y - std b| + |std b| := htri
      _ = |y - std b| + std |b| := by rw [abs_std_eq]
      _ ≤ std 1 + std |b| := add_le_add_left h1 _
      _ = std (|b| + 1) := by rw [← std_add, add_comm]
  have h1 : |(x - std a) * y| < std (ε / 2) := by
    rw [abs_mul]
    have hle1 : |x - std a| * |y| ≤ |x - std a| * std (|b| + 1) :=
      mul_le_mul_of_nonneg_left hby (abs_nonneg _)
    have hpos : (0 : Hy ℝ) < std (|b| + 1) := by rw [← std_zero_eq]; exact std_strictMono (by positivity)
    have hle2 : |x - std a| * std (|b| + 1) < std δ * std (|b| + 1) :=
      mul_lt_mul_of_pos_right hdx hpos
    have hle3 : δ * (|b| + 1) ≤ ε / 2 := by
      have hd : δ ≤ ε / (2 * M) := min_le_right _ _
      have : (|b| + 1) ≤ M := by dsimp [M]; linarith [abs_nonneg a]
      calc
        δ * (|b| + 1) ≤ (ε / (2 * M)) * M :=
          mul_le_mul hd this (by positivity) (by positivity)
        _ = ε / 2 := by field_simp [hM.ne']
    exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hle2 (by rw [← std_mul]; exact std_strictMono.monotone hle3))
  have h2 : |std a * (y - std b)| < std (ε / 2) := by
    rw [abs_mul, abs_std_eq]
    have ha : (std |a| : Hy ℝ) ≤ std (|a| + 1) := std_strictMono.monotone (by linarith)
    have hle1 : std |a| * |y - std b| ≤ std (|a| + 1) * |y - std b| :=
      mul_le_mul_of_nonneg_right ha (abs_nonneg _)
    have hpos : (0 : Hy ℝ) < std (|a| + 1) := by rw [← std_zero_eq]; exact std_strictMono (by positivity)
    have hle2 : std (|a| + 1) * |y - std b| < std (|a| + 1) * std δ :=
      mul_lt_mul_of_pos_left hdy hpos
    have hle3 : (|a| + 1) * δ ≤ ε / 2 := by
      have hd : δ ≤ ε / (2 * M) := min_le_right _ _
      have : (|a| + 1) ≤ M := by dsimp [M]; linarith [abs_nonneg b]
      calc
        (|a| + 1) * δ ≤ M * (ε / (2 * M)) :=
          mul_le_mul this hd hδ.le hM.le
        _ = ε / 2 := by field_simp [hM.ne']
    exact lt_of_le_of_lt hle1 (lt_of_lt_of_le hle2 (by rw [← std_mul]; exact std_strictMono.monotone hle3))
  calc
    |x * y - std a * std b|
        = |(x - std a) * y + std a * (y - std b)| := by ring_nf
    _ ≤ |(x - std a) * y| + |std a * (y - std b)| := abs_add_le _ _
    _ < std (ε / 2) + std (ε / 2) := add_lt_add h1 h2
    _ = std ε := by rw [← std_add, add_halves]

theorem hasSt_ratCast (q : ℚ) : HasSt (std (q : ℝ) : Hy ℝ) (q : ℝ) := hasSt_of_std q

theorem hasSt_le_iff {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    a ≤ b ↔ x ≤ y ∨ HasSt (x - y) 0 := by
  rw [hasSt_iff] at hx hy
  constructor
  · intro hab
    by_cases h : a = b
    · right; subst h; rw [hasSt_iff]; intro ε hε
      rw [show x - y - std 0 = (x - std a) - (y - std a) by simp [std_zero_eq]]
      calc
        |(x - std a) - (y - std a)| ≤ |x - std a| + |y - std a| := abs_sub _ _
        _ < std (ε / 2) + std (ε / 2) := add_lt_add (hx _ (half_pos hε)) (hy _ (half_pos hε))
        _ = std ε := by rw [← std_add, add_halves]
    · left
      have hlt : a < b := lt_of_le_of_ne hab h
      let ε := (b - a) / 2
      have hε : 0 < ε := by dsimp [ε]; linarith
      have h1 := (abs_lt.mp (hx ε hε)).2
      have h2 := (abs_lt.mp (hy ε hε)).1
      have : std a + std ε = std b - std ε := by
        apply eq_sub_of_add_eq
        rw [← std_add, ← std_add]
        congr 1; dsimp [ε]; ring
      linarith
  · intro h
    by_contra hba
    push Not at hba
    let ε := (a - b) / 3
    have hε : 0 < ε := by dsimp [ε]; linarith
    have h1 := (abs_lt.mp (hx ε hε)).1
    have h2 := (abs_lt.mp (hy ε hε)).2
    have hgap : std ε < x - y := by
      have : std b + std ε + std ε + std ε = std a := by
        rw [← std_add, ← std_add, ← std_add]; congr 1; dsimp [ε]; ring
      linarith
    rcases h with hle | h0
    · have : (0 : Hy ℝ) < std ε := std_strictMono hε
      linarith
    · rw [hasSt_iff] at h0
      have := (abs_lt.mp (h0 ε hε)).2
      have h0eq : (std 0 : Hy ℝ) = 0 := rfl
      rw [h0eq, sub_zero] at this
      linarith

theorem hasSt_sts_eq {x : Hy ℝ} {a : ℝ} (hx : HasSt x a) : sts x = a := by
  unfold sts
  rw [hasSt_iff] at hx
  apply le_antisymm
  · refine csSup_le ⟨a - 1, ?_⟩ ?_
    · change (std (a - 1) : Hy ℝ) ≤ x
      have h1 := (abs_lt.mp (hx 1 one_pos)).1
      have hsub : (std (a - 1) : Hy ℝ) = std a - std 1 := by
        apply eq_sub_of_add_eq; rw [← std_add]; ring_nf
      linarith
    · intro b hb
      change (std b : Hy ℝ) ≤ x at hb
      by_contra hba
      push Not at hba
      let ε := b - a
      have hε : 0 < ε := sub_pos.mpr hba
      have h1 := (abs_lt.mp (hx ε hε)).2
      have hsum : (std a : Hy ℝ) + std ε = std b := by
        rw [← std_add]; congr 1; dsimp [ε]; ring
      linarith
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hmem : a - ε ∈ {b : ℝ | (std b : Hy ℝ) ≤ x} := by
      change (std (a - ε) : Hy ℝ) ≤ x
      have h1 := (abs_lt.mp (hx ε hε)).1
      have hsub : (std (a - ε) : Hy ℝ) = std a - std ε := by
        apply eq_sub_of_add_eq; rw [← std_add]; ring_nf
      linarith
    have hbd : BddAbove {b : ℝ | (std b : Hy ℝ) ≤ x} := by
      refine ⟨a + 1, fun b hb => ?_⟩
      by_contra hba
      push Not at hba
      change (std b : Hy ℝ) ≤ x at hb
      have h1 := (abs_lt.mp (hx 1 one_pos)).2
      have h2 : (std (a + 1) : Hy ℝ) < std b := std_strictMono hba
      have hsum : (std (a + 1) : Hy ℝ) = std a + std 1 := std_add a 1
      linarith
    have hsup : a - ε ≤ sSup {b : ℝ | (std b : Hy ℝ) ≤ x} := le_csSup hbd hmem
    change a ≤ sSup {b : ℝ | (std b : Hy ℝ) ≤ x} + ε
    linarith

theorem hasSt_max {x y : Hy ℝ} {a b : ℝ} (hx : HasSt x a) (hy : HasSt y b) :
    HasSt (max x y) (max a b) := by
  rw [hasSt_iff] at hx hy ⊢
  intro ε hε
  have h1 := hx ε hε
  have h2 := hy ε hε
  rw [abs_lt] at h1 h2 ⊢
  constructor
  · rcases le_total a b with hab | hba
    · rw [max_eq_right hab]; exact lt_of_lt_of_le h2.1 (sub_le_sub_right (le_max_right x y) _)
    · rw [max_eq_left hba]; exact lt_of_lt_of_le h1.1 (sub_le_sub_right (le_max_left x y) _)
  · rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy]
      have : (std b : Hy ℝ) ≤ std (max a b) := std_strictMono.monotone (le_max_right a b)
      linarith
    · rw [max_eq_left hyx]
      have : (std a : Hy ℝ) ≤ std (max a b) := std_strictMono.monotone (le_max_left a b)
      linarith

theorem hasSt_of_fits_large {S : Obj.{0}} {n : Hy ℕ} [Fits S n] :
    ∀ m : ℕ, (std (m : ℝ) : Hy ℝ) < hnatToReal n := by
  have h := (much2_one_iff (hnatToReal n)).mp (Fits.large (S := S) (n := n))
  intro m
  have hnn : (0 : Hy ℝ) ≤ hnatToReal n := by
    obtain ⟨j, nv, rfl⟩ := hy_nat_eq_germ n
    rw [hnat_to_real_germ, ← std_zero_eq, std_eq_germ j 0]
    exact hy_le_iff_ev.mpr (Eventually.of_forall fun i => by exact_mod_cast Nat.zero_le (nv i))
  simpa [abs_of_nonneg hnn] using h m

theorem exists_qExponent_spec {n : Hy ℕ} (hn : ∀ m : ℕ, (std (m : ℝ) : Hy ℝ) < hnatToReal n)
    (p : Nat.Primes) :
    ∃ f : ℝ →+ Hy ℤ, ∀ d : ℝ, HasSt (hintToReal (f d) / hnatToReal n) (d / Real.log p.val) := by
  obtain ⟨j, nv, rfl⟩ := hy_nat_eq_germ n
  let kv : Sample → ℕ := fun i => Nat.findGreatest (fun m => m.factorial ^ 2 ≤ nv i) (nv i)
  have hfact_ev : ∀ m : ℕ, ∀ᶠ i in base j, m ≤ kv i := by
    intro m
    have hbig : ∀ᶠ i in base j, ((m.factorial ^ 2 : ℕ) : ℝ) < (nv i : ℝ) := by
      have := hn (m.factorial ^ 2)
      rw [std_eq_germ j, hnat_to_real_germ] at this
      exact hy_lt_iff_ev.mp this
    refine hbig.mono fun i hi => ?_
    have hiN : m.factorial ^ 2 ≤ nv i := by exact_mod_cast hi.le
    have hm_le : m ≤ nv i := by
      have h1 : m ≤ m.factorial := Nat.self_le_factorial m
      have h2 : m.factorial ≤ m.factorial ^ 2 := Nat.le_self_pow (by decide) _
      exact (h1.trans h2).trans hiN
    exact Nat.le_findGreatest hm_le hiN
  have hpos_ev : ∀ᶠ i in base j, 0 < nv i := by
    have := hn 0
    rw [std_eq_germ j, hnat_to_real_germ] at this
    exact this |> hy_lt_iff_ev.mp |> (Eventually.mono · fun i hi => by exact_mod_cast hi)
  have hsq_ev : ∀ᶠ i in base j, ((kv i).factorial : ℝ) ^ 2 ≤ (nv i : ℝ) := by
    refine hpos_ev.mono fun i hpos => ?_
    have h0 : (0 : ℕ).factorial ^ 2 ≤ nv i := by simpa using Nat.succ_le_of_lt hpos
    have := Nat.findGreatest_spec (P := fun m => m.factorial ^ 2 ≤ nv i) (Nat.zero_le (nv i)) h0
    exact_mod_cast this
  have hfact_small : ∀ ε : ℝ, 0 < ε →
      ∀ᶠ i in base j, ((kv i).factorial : ℝ) / (nv i : ℝ) < ε := by
    intro ε hε
    obtain ⟨m, hm⟩ := exists_nat_gt (1 / ε)
    have hm_ev := hfact_ev m
    refine (hm_ev.and (hsq_ev.and hpos_ev)).mono fun i ⟨hmk, hsq, hpos⟩ => ?_
    have hfk_pos : (0 : ℝ) < ((kv i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (kv i)
    have hfk_ge : (m : ℝ) ≤ ((kv i).factorial : ℝ) := by
      exact_mod_cast (Nat.self_le_factorial m).trans (Nat.factorial_le hmk)
    have hnv_pos : (0 : ℝ) < (nv i : ℝ) := by exact_mod_cast hpos
    have hdiv : ((kv i).factorial : ℝ) / (nv i : ℝ) ≤ 1 / ((kv i).factorial : ℝ) := by
      rw [div_le_div_iff₀ hnv_pos hfk_pos]
      linarith [hsq]
    have hlt : 1 / ((kv i).factorial : ℝ) < ε := by
      have hm_pos : (0 : ℝ) < m := lt_trans (by positivity) hm
      have h1 : 1 / ((kv i).factorial : ℝ) ≤ 1 / (m : ℝ) := one_div_le_one_div_of_le hm_pos hfk_ge
      have h2 : 1 / (m : ℝ) < ε := (div_lt_iff₀ hm_pos).mpr (by linarith [(div_lt_iff₀ hε).mp hm])
      exact lt_of_le_of_lt h1 h2
    exact lt_of_le_of_lt hdiv hlt
  have approx_exp : ∀ a : ℝ, ∃ y : Hy ℝ,
      HasSt (y / hnatToReal (germ j nv)) a ∧ ∀ q : ℚ, ∃ z : Hy ℤ, hintToReal z = std (q : ℝ) * y := by
    intro a
    let zv : Sample → ℤ := fun i => ⌊(a * (nv i : ℝ)) / ((kv i).factorial : ℝ)⌋
    let y : Hy ℝ := germ j (fun i => (zv i : ℝ) * ((kv i).factorial : ℝ))
    refine ⟨y, ?_, ?_⟩
    · rw [hasSt_iff]
      intro ε hε
      rw [std_eq_germ j ε, std_eq_germ j a, hnat_to_real_germ]
      change |germ j (fun i => (zv i : ℝ) * ((kv i).factorial : ℝ)) /
          germ j (fun i => (nv i : ℝ)) - germ j (fun _ => a)| < germ j (fun _ => ε)
      have hdiv_eq : germ j (fun i => (zv i : ℝ) * ((kv i).factorial : ℝ)) /
          germ j (fun i => (nv i : ℝ)) - germ j (fun _ => a) =
          germ j (fun i => ((zv i : ℝ) * ((kv i).factorial : ℝ)) / (nv i : ℝ) - a) := by
        rw [hy_div_germ, hy_sub_germ]
      rw [hdiv_eq, hy_abs_germ]
      refine hy_lt_iff_ev.mpr ?_
      refine ((hfact_small ε hε).and hpos_ev).mono fun i ⟨hfs, hpos⟩ => ?_
      have hfp : (0 : ℝ) < ((kv i).factorial : ℝ) := by exact_mod_cast Nat.factorial_pos (kv i)
      have hnp : (0 : ℝ) < (nv i : ℝ) := by exact_mod_cast hpos
      have hlo : (zv i : ℝ) * ((kv i).factorial : ℝ) ≤ a * (nv i : ℝ) :=
        (le_div_iff₀ hfp).mp (Int.floor_le _)
      have hhi : a * (nv i : ℝ) < ((zv i : ℝ) + 1) * ((kv i).factorial : ℝ) :=
        (div_lt_iff₀ hfp).mp (Int.lt_floor_add_one _)
      have habs : |(zv i : ℝ) * ((kv i).factorial : ℝ) - a * (nv i : ℝ)| ≤ ((kv i).factorial : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      have heq : ((zv i : ℝ) * ((kv i).factorial : ℝ)) / (nv i : ℝ) - a =
          ((zv i : ℝ) * ((kv i).factorial : ℝ) - a * (nv i : ℝ)) / (nv i : ℝ) := by
        field_simp [hnp.ne']
      rw [heq, abs_div, abs_of_pos hnp]
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right habs hnp.le) hfs
    · intro q
      let zq : Sample → ℤ := fun i => zv i * ((kv i).factorial / q.den : ℕ) * q.num
      refine ⟨germ j zq, ?_⟩
      rw [hint_to_real_germ, std_eq_germ j (q : ℝ), show y = germ j (fun i => (zv i : ℝ) * ((kv i).factorial : ℝ)) from rfl,
        hy_mul_germ]
      refine hy_eq_iff_ev.mpr ?_
      refine (hfact_ev q.den).mono fun i hqd => ?_
      obtain ⟨d, hd⟩ := Nat.dvd_factorial q.den_pos hqd
      have hdiv : (kv i).factorial / q.den = d := by
        rw [hd, Nat.mul_div_cancel_left _ q.den_pos]
      dsimp only [zq]
      rw [hdiv, Rat.cast_def, hd]
      push_cast
      have hqd_ne : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_pos.ne'
      field_simp [hqd_ne]
  let b := Module.Free.chooseBasis ℚ ℝ
  choose y hy he using fun idx => approx_exp (b idx)
  let f : ℝ →ₗ[ℚ] Hy ℝ := b.constr ℚ y
  have hf_all : ∀ d : ℝ, HasSt (f d / hnatToReal (germ j nv)) d ∧
      ∀ q : ℚ, ∃ z : Hy ℤ, hintToReal z = std (q : ℝ) * f d := by
    intro d
    have hmem : d ∈ Submodule.span ℚ (Set.range b) := by rw [b.span_eq]; trivial
    induction hmem using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨idx, rfl⟩ := hx
      rw [show f (b idx) = y idx from b.constr_basis ..]
      exact ⟨hy idx, he idx⟩
    | zero =>
      rw [map_zero, zero_div]
      refine ⟨hasSt_zero, fun _ => ⟨0, ?_⟩⟩
      rw [mul_zero]
      have h0 : (0 : Hy ℤ) = germ ShelfModel.Stage.first (fun _ => (0 : ℤ)) := (germ_const _ _).symm
      rw [h0, hint_to_real_germ, ← std_zero_eq, std_eq_germ ShelfModel.Stage.first 0]
      exact hy_eq_iff_ev.mpr (Eventually.of_forall fun _ => by simp)
    | add x₁ x₂ _ _ hx₁ hx₂ =>
      rw [map_add, add_div]
      refine ⟨hasSt_add hx₁.1 hx₂.1, fun q => ?_⟩
      obtain ⟨z₁, hz₁⟩ := hx₁.2 q
      obtain ⟨z₂, hz₂⟩ := hx₂.2 q
      refine ⟨z₁ + z₂, ?_⟩
      obtain ⟨j₁, v₁, hv₁⟩ := hy_int_eq_germ z₁
      obtain ⟨j₂, v₂, hv₂⟩ := hy_int_eq_germ z₂
      have hcast : hintToReal (germ j₁ v₁ + germ j₂ v₂) =
          hintToReal (germ j₁ v₁) + hintToReal (germ j₂ v₂) := by
        let jj := j₁.joint j₂
        let r₁ := Reidx.grow (ShelfModel.Stage.le_joint_left j₁ j₂)
        let r₂ := Reidx.grow (ShelfModel.Stage.le_joint_right j₁ j₂)
        have e₁ : germ j₁ v₁ = germ jj (fun i => v₁ (r₁ i)) := (hy_reidx r₁ v₁).symm
        have e₂ : germ j₂ v₂ = germ jj (fun i => v₂ (r₂ i)) := (hy_reidx r₂ v₂).symm
        rw [e₁, e₂, hy_int_add_germ,
          hint_to_real_germ, hint_to_real_germ, hint_to_real_germ, hy_add_germ]
        exact hy_eq_iff_ev.mpr (Eventually.of_forall fun _ => by push_cast; ring)
      rw [hv₁, hv₂, hcast, ← hv₁, ← hv₂, hz₁, hz₂, mul_add]
    | smul q x _ hx =>
      rw [map_smul]
      have hsmul_eq : (q • f x : Hy ℝ) = std (q : ℝ) * f x := by
        obtain ⟨jx, vx, hvx⟩ := hy_real_eq_germ (f x)
        rw [hvx, std_eq_germ jx (q : ℝ), hy_mul_germ]
        change hyMap (fun t => q • t) (germ jx vx) = _
        rw [hy_map_germ]
        exact hy_eq_iff_ev.mpr (Eventually.of_forall fun i => Rat.smul_def q (vx i))
      refine ⟨?_, fun r => ?_⟩
      · rw [hsmul_eq, mul_div_assoc]
        have := hasSt_mul (hasSt_ratCast q) hx.1
        simpa [Rat.smul_def] using this
      · rw [hsmul_eq, ← mul_assoc, ← std_mul, show (r : ℝ) * (q : ℝ) = ((r * q : ℚ) : ℝ) by push_cast; ring]
        exact hx.2 (r * q)
  have hlift : ∀ d : ℝ, ∃ z : Hy ℤ, hintToReal z = f (d / Real.log p.val) := by
    intro d
    obtain ⟨z, hz⟩ := (hf_all (d / Real.log p.val)).2 1
    exact ⟨z, by simpa [Rat.cast_one, std_one_eq] using hz⟩
  choose z hz using hlift
  have hinj : Function.Injective (hintToReal : Hy ℤ → Hy ℝ) := by
    intro a b hab
    obtain ⟨ja, va, rfl⟩ := hy_int_eq_germ a
    obtain ⟨jb, vb, rfl⟩ := hy_int_eq_germ b
    let jj := ja.joint jb
    let ra := Reidx.grow (ShelfModel.Stage.le_joint_left ja jb)
    let rb := Reidx.grow (ShelfModel.Stage.le_joint_right ja jb)
    rw [← hy_reidx ra va, ← hy_reidx rb vb] at hab ⊢
    rw [hint_to_real_germ, hint_to_real_germ] at hab
    exact hy_eq_iff_ev.mpr ((hy_eq_iff_ev.mp hab).mono fun i h => by exact_mod_cast h)
  let g : ℝ →+ Hy ℤ :=
    { toFun := z
      map_zero' := by
        apply hinj
        rw [hz, zero_div, map_zero]
        have h0 : (0 : Hy ℤ) = germ ShelfModel.Stage.first (fun _ => (0 : ℤ)) := (germ_const _ _).symm
        rw [h0, hint_to_real_germ, ← std_zero_eq, std_eq_germ ShelfModel.Stage.first 0]
        exact hy_eq_iff_ev.mpr (Eventually.of_forall fun _ => by simp)
      map_add' := fun x y => by
        apply hinj
        rw [hz, add_div, map_add, ← hz, ← hz]
        obtain ⟨jx, vx, hvx⟩ := hy_int_eq_germ (z x)
        obtain ⟨jy, vy, hvy⟩ := hy_int_eq_germ (z y)
        let jj := jx.joint jy
        let rx := Reidx.grow (ShelfModel.Stage.le_joint_left jx jy)
        let ry := Reidx.grow (ShelfModel.Stage.le_joint_right jx jy)
        have ex : germ jx vx = germ jj (fun i => vx (rx i)) := (hy_reidx rx vx).symm
        have ey : germ jy vy = germ jj (fun i => vy (ry i)) := (hy_reidx ry vy).symm
        rw [hvx, hvy, ex, ey, hy_int_add_germ,
          hint_to_real_germ, hint_to_real_germ, hint_to_real_germ, hy_add_germ]
        exact hy_eq_iff_ev.mpr (Eventually.of_forall fun _ => by push_cast; ring) }
  exact ⟨g, fun d => by change HasSt (hintToReal (z d) / _) _; rw [hz]; exact (hf_all _).1⟩

theorem qExponent_hasSt {D : Script} (p : Nat.Primes) (d : ℝ) :
    HasSt (hintToReal (Op.qExponent D.n p d) / hnatToReal D.n) (d / Real.log p.val) :=
  Classical.epsilon_spec (p := fun f : ℝ →+ Hy ℤ =>
    ∀ d, HasSt (hintToReal (f d) / hnatToReal D.n) (d / Real.log p.val))
    (exists_qExponent_spec (hasSt_of_fits_large (S := D.S) (n := D.n)) p) d

theorem prime_log_pos (p : Nat.Primes) : 0 < Real.log p.val :=
  Real.log_pos (by exact_mod_cast p.property.one_lt)

theorem qExponent_nonneg {D : Script} (p : Nat.Primes) {d : ℝ} (hd : 0 ≤ d) :
    (0 : Hy ℤ) ≤ Op.qExponent D.n p d := by
  by_cases h0 : d = 0
  · subst h0; rw [map_zero]
  · have hpos : 0 < d := lt_of_le_of_ne hd (Ne.symm h0)
    have hst := qExponent_hasSt (D := D) p d
    have hlt_real : 0 < d / Real.log p.val := div_pos hpos (prime_log_pos p)
    have hdiv_pos : (0 : Hy ℝ) < hintToReal (Op.qExponent D.n p d) / hnatToReal D.n := by
      have h := (abs_lt.mp ((hasSt_iff _ _).mp hst ((d / Real.log p.val) / 2) (half_pos hlt_real))).1
      have hhalf : (std ((d / Real.log p.val) / 2) : Hy ℝ) < std (d / Real.log p.val) :=
        std_strictMono (half_lt_self hlt_real)
      have hp : (0 : Hy ℝ) < std ((d / Real.log p.val) / 2) := by
        rw [← std_zero_eq]; exact std_strictMono (half_pos hlt_real)
      have hsum : (std ((d / Real.log p.val) / 2) : Hy ℝ) + std ((d / Real.log p.val) / 2) =
          std (d / Real.log p.val) := by rw [← std_add, add_halves]
      linarith
    have hn_pos' : (0 : Hy ℝ) < hnatToReal D.n := by
      have := hasSt_of_fits_large (S := D.S) (n := D.n) 0
      simpa [std_zero_eq] using this
    have hnum_pos : (0 : Hy ℝ) < hintToReal (Op.qExponent D.n p d) := by
      have := mul_pos hdiv_pos hn_pos'
      rwa [div_mul_cancel₀ _ hn_pos'.ne'] at this
    obtain ⟨j, zv, hz⟩ := hy_int_eq_germ (Op.qExponent D.n p d)
    rw [hz] at hnum_pos ⊢
    rw [hint_to_real_germ, ← std_zero_eq, std_eq_germ j 0] at hnum_pos
    rw [show (0 : Hy ℤ) = germ j (fun _ => 0) from (germ_const j (0 : ℤ)).symm]
    exact hy_le_iff_ev.mpr ((hy_lt_iff_ev.mp hnum_pos).mono fun i h => by exact_mod_cast h.le)

theorem qScalar_ne_zero {D : Script} (p : Nat.Primes) (d : ℝ) :
    (Op.qScalar (K := D.K) D.n p d) ≠ 0 := by
  unfold Op.qScalar
  obtain ⟨j, kv, hkv⟩ := hy_int_eq_germ (Op.qExponent D.n p d)
  rw [hkv, std_eq_germ j p.val, hy_map2_germ]
  intro h
  rw [show (0 : Hy D.K) = germ j (fun _ => 0) from (germ_const j (0 : D.K)).symm] at h
  obtain ⟨i, hi⟩ := (hy_eq_iff_ev.mp h).exists
  exact zpow_ne_zero (kv i) (by exact_mod_cast p.property.ne_zero) hi

theorem qScalar_zero {D : Script} (p : Nat.Primes) :
    (Op.qScalar (K := D.K) D.n p 0) = 1 := by
  unfold Op.qScalar
  rw [map_zero, std_eq_germ ShelfModel.Stage.first p.val,
    show (0 : Hy ℤ) = germ ShelfModel.Stage.first (fun _ => (0 : ℤ)) from (germ_const _ _).symm,
    hy_map2_germ]
  rw [show (1 : Hy D.K) = germ ShelfModel.Stage.first (fun _ => (1 : D.K)) from (germ_const _ _).symm]
  exact hy_eq_iff_ev.mpr (Eventually.of_forall fun _ => zpow_zero _)

theorem qScalar_add {D : Script} (p : Nat.Primes) (d e : ℝ) :
    (Op.qScalar (K := D.K) D.n p (d + e)) =
      Op.qScalar D.n p d * Op.qScalar D.n p e := by
  unfold Op.qScalar
  rw [map_add]
  obtain ⟨jd, kd, hkd⟩ := hy_int_eq_germ (Op.qExponent D.n p d)
  obtain ⟨je, ke, hke⟩ := hy_int_eq_germ (Op.qExponent D.n p e)
  let jj := jd.joint je
  let rd := Reidx.grow (ShelfModel.Stage.le_joint_left jd je)
  let re := Reidx.grow (ShelfModel.Stage.le_joint_right jd je)
  have ed : germ jd kd = germ jj (fun i => kd (rd i)) := (hy_reidx rd kd).symm
  have ee : germ je ke = germ jj (fun i => ke (re i)) := (hy_reidx re ke).symm
  rw [hkd, hke, ed, ee, hy_int_add_germ, std_eq_germ jj p.val,
    hy_map2_germ, hy_map2_germ, hy_map2_germ, hy_mul_germ]
  exact hy_eq_iff_ev.mpr (Eventually.of_forall fun _ =>
    zpow_add₀ (by exact_mod_cast p.property.ne_zero) _ _)

theorem qScalar_neg {D : Script} (p : Nat.Primes) (d : ℝ) :
    (Op.qScalar (K := D.K) D.n p (-d)) = (Op.qScalar D.n p d)⁻¹ := by
  apply eq_inv_of_mul_eq_one_left
  rw [← qScalar_add, neg_add_cancel, qScalar_zero]

theorem scriptPow_ne_zero_of_mul {D : Script} {q : Nat.Primes} {d : ℝ}
    (hne : (0 : D.R) ≠ 1) (hmul : scriptPow D q d * scriptPow D q (-d) = 1) : scriptPow D q d ≠ 0 := by
  intro h; rw [h, zero_mul] at hmul; exact hne hmul

end NsaCalc

/-! ## Part 2: `Blocks`, `Ortho`, and Canonical Projectors -/

def arRedundancy {L : Type*} [RankLat L] {ι : Type*} (s : Finset ι) (f : ι → L) : ℝ :=
  (∑ i ∈ s, len (f i)) - len (s.sup f)

theorem arRedundancy_nonneg {L : Type*} [RankLat L] {ι : Type*}
    (s : Finset ι) (f : ι → L) : 0 ≤ arRedundancy s f := by
  classical
  unfold arRedundancy
  refine sub_nonneg.mpr ?_
  induction s using Finset.induction_on with
  | empty => simp [len_bot]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    have hv := len_val (f a) (s.sup f)
    linarith [len_nonneg (f a ⊓ s.sup f)]

theorem arRedundancy_mono {L : Type*} [RankLat L] {ι : Type*}
    {s : Finset ι} {f g : ι → L} (h : ∀ i ∈ s, f i ≤ g i) :
    arRedundancy s f ≤ arRedundancy s g := by
  classical
  unfold arRedundancy
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha' : f a ≤ g a := h a (Finset.mem_insert_self a s)
    have hs' : ∀ i ∈ s, f i ≤ g i := fun i hi => h i (Finset.mem_insert_of_mem hi)
    have ih' := ih hs'
    have hfa : f a ⊓ s.sup f ≤ g a ⊓ s.sup g :=
      inf_le_inf ha' (Finset.sup_mono_fun hs')
    have h1 := len_val (f a) (s.sup f)
    have h2 := len_val (g a) (s.sup g)
    have h3 : len (f a ⊓ s.sup f) ≤ len (g a ⊓ s.sup g) := len_mono hfa
    rw [Finset.sum_insert ha, Finset.sum_insert ha, Finset.sup_insert, Finset.sup_insert]
    linarith

private structure Blocks (L : Type*) [RankLat L] (ι : Type*) [Fintype ι] where
  block : ι → L
  cover : ⨆ i, block i = ⊤
  mass : ∑ i, len (block i) = total L

namespace Blocks
variable {L : Type*} [RankLat L] {ι : Type*} [Fintype ι] (b : Blocks L ι)

def glue (A : ι → L) : L := ⨆ i, b.block i ⊓ A i
def Split (A : L) : Prop := b.glue (fun _ => A) = A

lemma len_iSup {A : ι → L} (h : ∀ i, A i ≤ b.block i) :
    len (⨆ i, A i) = ∑ i, len (A i) := by
  have hb : arRedundancy Finset.univ b.block = 0 := by
    unfold arRedundancy
    have hs : Finset.univ.sup b.block = ⊤ := by
      rw [Finset.sup_eq_iSup]
      simpa only [Finset.mem_univ, iSup_pos] using b.cover
    rw [hs, b.mass, len_top, sub_self]
  have ha : arRedundancy Finset.univ A = 0 :=
    le_antisymm ((arRedundancy_mono (fun i _ => h i)).trans_eq hb) (arRedundancy_nonneg ..)
  symm
  simpa [arRedundancy, sub_eq_zero, Finset.sup_eq_iSup] using ha

lemma len_glue (A : ι → L) : len (b.glue A) = ∑ i, len (b.block i ⊓ A i) :=
  b.len_iSup (fun _ => inf_le_left)

lemma iSup_inf {A B : ι → L} (ha : ∀ i, A i ≤ b.block i) (hb : ∀ i, B i ≤ b.block i) :
    (⨆ i, A i) ⊓ (⨆ i, B i) = ⨆ i, A i ⊓ B i := by
  symm
  apply eq_of_len_eq (iSup_le (fun i => inf_le_inf (le_iSup _ i) (le_iSup _ i)))
  have hs : (⨆ i, A i) ⊔ (⨆ i, B i) = ⨆ i, A i ⊔ B i := by rw [iSup_sup_eq]
  have h := len_val (⨆ i, A i) (⨆ i, B i)
  rw [hs, b.len_iSup (fun i => sup_le (ha i) (hb i)), b.len_iSup ha, b.len_iSup hb] at h
  rw [b.len_iSup (fun i => inf_le_of_left_le (ha i))]
  apply add_right_cancel (b := ∑ i, len (A i ⊔ B i))
  rw [h, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  simp_rw [len_val]

lemma block_inf_glue (A : ι → L) (i : ι) :
    b.block i ⊓ b.glue A = b.block i ⊓ A i := by
  classical
  let B (j : ι) := if j = i then b.block j else ⊥
  have hj (j : ι) : B j ≤ b.block j := by dsimp [B]; split <;> simp
  have hi : B i = b.block i := ite_eq_left rfl
  have hs : (⨆ j, B j) = b.block i := by
    refine le_antisymm (iSup_le fun j => ?_) (le_trans hi.symm.le (le_iSup _ i))
    by_cases j = i <;> simp [B, *]
  unfold glue
  conv_lhs => lhs; rw [← hs]
  rw [b.iSup_inf hj (fun _ => inf_le_left)]
  refine le_antisymm (iSup_le fun j => ?_) (le_iSup_of_le i ?_)
  · by_cases j = i <;> simp [B, *]
  · simp [hi]

lemma glue_le {A : ι → L} {X : L} (h : ∀ i, b.block i ⊓ A i ≤ X) : b.glue A ≤ X :=
  iSup_le h

def mask (s : Set ι) : L := ⨆ i ∈ s, b.block i

lemma block_le_mask {s : Set ι} {i : ι} (h : i ∈ s) : b.block i ≤ b.mask s :=
  le_iSup₂_of_le i h le_rfl

lemma mask_eq_glue (s : Set ι) [DecidablePred (· ∈ s)] :
    b.mask s = b.glue (fun i => if i ∈ s then ⊤ else ⊥) := by
  unfold mask glue
  apply iSup_congr; intro i
  by_cases h : i ∈ s <;> simp [h]

lemma mask_empty : b.mask ∅ = ⊥ := by simp [mask]
lemma mask_univ : b.mask Set.univ = ⊤ := by simp [mask, b.cover]
lemma mask_singleton (i : ι) : b.mask {i} = b.block i := by simp [mask]

lemma mask_union (s t : Set ι) : b.mask (s ∪ t) = b.mask s ⊔ b.mask t :=
  le_antisymm
    (iSup₂_le fun _ h => h.elim (fun hs => le_sup_of_le_left (b.block_le_mask hs))
      (fun ht => le_sup_of_le_right (b.block_le_mask ht)))
    (sup_le (iSup₂_le fun _ h => b.block_le_mask (Or.inl h))
      (iSup₂_le fun _ h => b.block_le_mask (Or.inr h)))

lemma mask_inter (s t : Set ι) : b.mask (s ∩ t) = b.mask s ⊓ b.mask t := by
  classical
  simp_rw [b.mask_eq_glue, glue]
  rw [b.iSup_inf (fun _ => inf_le_left) (fun _ => inf_le_left)]
  refine iSup_congr fun i => ?_
  by_cases hi : i ∈ s <;> by_cases hj : i ∈ t <;> simp [hi, hj]

end Blocks

theorem rank_eq {L : Type*} [RankLat L] {X Y : L} (h : X ≤ Y) (k : len Y ≤ len X) : X = Y :=
  eq_of_len_eq h ((len_mono h).antisymm k)

def cutAlong {C : Stage} {X : C.Obj} {U V : X.Cut} (h : IsCompl U V) :
    Stage.Obj.Iso U.sub V.quot :=
  ⟨V.proj.comp U.incl, by
    constructor
    · intro x y e
      apply U.incl_injective
      have hv : U.incl x - U.incl y ∈ V := (V.proj_eq_proj ..).mp e
      apply sub_eq_zero.mp
      rw [← Stage.Obj.Cut.mem_bot, ← h.inf_eq_bot]
      exact Stage.Obj.Cut.mem_inf.mpr ⟨U.sub_mem (U.incl_mem x) (U.incl_mem y), hv⟩
    · intro x
      obtain ⟨a, rfl⟩ := V.proj_surjective x
      have : a ∈ U ⊔ V := by rw [h.sup_eq_top]; exact Stage.Obj.Cut.mem_top
      obtain ⟨u, hu, v, hv, rfl⟩ := Stage.Obj.Cut.mem_sup.mp this
      refine ⟨⟨u, hu⟩, ?_⟩
      rw [map_add, (V.proj_eq_zero v).mpr hv, add_zero]
      rfl⟩

lemma block_compl {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : Blocks X.Cut ι) (i : ι) : IsCompl (b.block i) (b.mask {i}ᶜ) := by
  rw [← b.mask_singleton i]
  exact IsCompl.of_eq
    (by rw [← b.mask_inter, Set.inter_compl_self, b.mask_empty])
    (by rw [← b.mask_union, Set.union_compl_self, b.mask_univ])

def blockProj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : Blocks X.Cut ι) (i : ι) : Stage.Obj.Hom X X :=
  (b.block i).incl.comp
    ((cutAlong (block_compl b i)).symm.hom.comp (b.mask {i}ᶜ).proj)

lemma blockProj_mem {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : Blocks X.Cut ι) (i : ι) (x : X) : blockProj b i x ∈ b.block i :=
  (b.block i).incl_mem _

lemma blockProj_on {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : Blocks X.Cut ι) {x : X} {i : ι} (h : x ∈ b.block i) : blockProj b i x = x :=
  congrArg (b.block i).incl ((cutAlong (block_compl b i)).symm_apply_apply ⟨x, h⟩)

lemma blockProj_off {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : Blocks X.Cut ι) {x : X} {i j : ι} (h : x ∈ b.block i) (hne : i ≠ j) :
    blockProj b j x = 0 := by
  have hm : x ∈ b.mask {j}ᶜ := b.block_le_mask (show i ∈ ({j} : Set ι)ᶜ from hne) h
  rw [blockProj, Stage.Obj.Hom.comp_apply, Stage.Obj.Hom.comp_apply,
    (Stage.Obj.Cut.proj_eq_zero _ _).mpr hm, map_zero, map_zero]

lemma range_blockProj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : Blocks X.Cut ι) (i : ι) : (blockProj b i).range = b.block i :=
  le_antisymm
    (fun _ hx => let ⟨y, hy⟩ := Stage.Obj.Hom.mem_range.mp hx; hy ▸ blockProj_mem b i y)
    (fun x hx => Stage.Obj.Hom.mem_range.mpr ⟨x, blockProj_on b hx⟩)

lemma blockProj_mul_proj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Blocks X.Cut ι) (i j : ι) :
    blockProj b i * blockProj b j = if i = j then blockProj b i else 0 := by
  split_ifs with h
  · subst h; exact Stage.Obj.Hom.ext fun _ => blockProj_on b (blockProj_mem b i _)
  · exact Stage.Obj.Hom.ext fun _ => blockProj_off b (blockProj_mem b j _) (Ne.symm h)

lemma blocks_hom_ext {C : Stage} [C.Full] {X Y : C.Obj} {ι : Type*} [Fintype ι]
    (b : Blocks X.Cut ι) {f g : Stage.Obj.Hom X Y}
    (h : ∀ i, ∀ x ∈ b.block i, f x = g x) : f = g := by
  have k : ⊤ ≤ (f - g).ker := by
    rw [← b.cover]
    exact iSup_le fun i x hx => Stage.Obj.Hom.mem_ker.mpr (sub_eq_zero.mpr (h i x hx))
  exact Stage.Obj.Hom.ext fun _ => sub_eq_zero.mp (Stage.Obj.Hom.mem_ker.mp (k Stage.Obj.Cut.mem_top))

lemma sum_blockProj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : Blocks X.Cut ι) : ∑ i, blockProj b i = 1 :=
  blocks_hom_ext b fun i x hx => by
    rw [Stage.Obj.Hom.sum_apply, Fintype.sum_eq_single i, blockProj_on b hx]
    · rfl
    · exact fun j h => blockProj_off b hx h.symm

lemma commute_blockProj {C : Stage} [C.Full] {X : C.Obj} {ι : Type*} [Fintype ι]
    (b : Blocks X.Cut ι) (τ : ι → ι) (hτ : Function.Injective τ) {f : Stage.Obj.Hom X X}
    (h : ∀ i, f.map (b.block i) ≤ b.block (τ i)) (i : ι) :
    f * blockProj b i = blockProj b (τ i) * f :=
  blocks_hom_ext b fun j x hx => by
    have hy := h j (f.map_mem hx)
    change f (blockProj b i x) = blockProj b (τ i) (f x)
    rcases eq_or_ne j i with rfl | hne
    · rw [blockProj_on b hx, blockProj_on b hy]
    · rw [blockProj_off b hx hne, blockProj_off b hy (hτ.ne hne), map_zero]

/-! ## Part 3: `WC.Bundle` Semistable & Neutral Lattice Helpers -/

section WcNeutral
open Conjectures.Bsd.ShaAvImpossibleV1.WC

variable {V : Type} {wt : V → ℝ} {W : WC wt} [W.Sound]

theorem wc_neutral_bot (A : W.Bundle) : A.Neutral ⊥ := WC.Sound.deg_bot A

theorem wc_deg_top (A : W.Bundle) : A.deg ⊤ = ↑A.mass := by
  exact (WC.Sound.good_top A).price

theorem wc_integral_id (A : W.Bundle) : A.Integral A (Stage.Obj.id A.obj) :=
  WC.Sound.integral_id A

theorem wc_integral_comp {A B C : W.Bundle} {g : Stage.Obj.Hom B.obj C.obj}
    {f : Stage.Obj.Hom A.obj B.obj} (hg : B.Integral C g) (hf : A.Integral B f) :
    A.Integral C (g.comp f) := by
  have := WC.Sound.compFee hg hf
  rwa [add_zero] at this

theorem wc_integral_add {A B : W.Bundle} {f g : Stage.Obj.Hom A.obj B.obj}
    (hf : A.Integral B f) (hg : A.Integral B g) : A.Integral B (f + g) := by
  have := WC.Sound.addFee hf hg
  rwa [add_zero] at this

theorem wc_integral_zero (A B : W.Bundle) : A.Integral B 0 :=
  WC.Sound.integral_zero A B

theorem wc_integral_fst (A B : W.Bundle) :
    (A.prod B).Integral A (A.obj.fst B.obj) :=
  WC.Sound.integral_fst A B

theorem wc_integral_snd (A B : W.Bundle) :
    (A.prod B).Integral B (A.obj.snd B.obj) :=
  WC.Sound.integral_snd A B

theorem wc_deg_le_split (A B : W.Bundle) (Z : (Stage.Obj.prod A.obj B.obj).Cut) :
    (A.prod B).deg Z ≤
      A.deg ((Stage.Obj.inl A.obj B.obj).comap Z) + B.deg ((Stage.Obj.snd A.obj B.obj).map Z) := by
  have e : Z ⊓ (Stage.Obj.snd A.obj B.obj).ker =
      Stage.Obj.Cut.prod ((Stage.Obj.inl A.obj B.obj).comap Z) ⊥ := by
    apply Stage.Obj.Cut.ext; rintro ⟨x, y⟩
    change ((x, y) ∈ Z ∧ y = 0) ↔ ((x, 0) ∈ Z ∧ y = 0)
    constructor <;> rintro ⟨h, rfl⟩ <;> exact ⟨h, rfl⟩
  have t := WC.Sound.rebate (wc_integral_snd A B) Z ⊥ ∅ (fun _ => 0) (by simp)
  simp only [Finset.sum_empty, WithBot.coe_zero, add_zero, sup_bot_eq, WC.Sound.deg_bot] at t
  have heq : (A.prod B).deg (Z ⊓ (Stage.Obj.snd A.obj B.obj).comap ⊥) =
      A.deg ((Stage.Obj.inl A.obj B.obj).comap Z) := by
    have h1 : (Z ⊓ (Stage.Obj.snd A.obj B.obj).comap ⊥ : (Stage.Obj.prod A.obj B.obj).Cut) =
        Stage.Obj.Cut.prod ((Stage.Obj.inl A.obj B.obj).comap Z) ⊥ := e
    calc
      (A.prod B).deg (Z ⊓ (Stage.Obj.snd A.obj B.obj).comap ⊥)
          = (A.prod B).deg (Stage.Obj.Cut.prod ((Stage.Obj.inl A.obj B.obj).comap Z) ⊥) :=
            congrArg (A.prod B).deg h1
      _ = A.deg ((Stage.Obj.inl A.obj B.obj).comap Z) + B.deg ⊥ :=
            WC.Sound.deg_prod A B _ _
      _ = A.deg ((Stage.Obj.inl A.obj B.obj).comap Z) := by rw [WC.Sound.deg_bot, add_zero]
  exact t.trans (le_of_eq (congrArg (· + B.deg ((Stage.Obj.snd A.obj B.obj).map Z)) heq))

theorem wc_semistable_prod {A B : W.Bundle} (ha : A.Semistable) (hb : B.Semistable) :
    (A.prod B).Semistable where
  top := by
    have ht : (⊤ : (Stage.Obj.prod A.obj B.obj).Cut) =
        Stage.Obj.Cut.prod (⊤ : A.obj.Cut) (⊤ : B.obj.Cut) := Stage.Obj.Cut.prod_top_top.symm
    calc
      (A.prod B).deg ⊤ = (A.prod B).deg (Stage.Obj.Cut.prod (⊤ : A.obj.Cut) (⊤ : B.obj.Cut)) :=
        congrArg (A.prod B).deg ht
      _ = A.deg ⊤ + B.deg ⊤ := WC.Sound.deg_prod A B _ _
      _ = 0 := by rw [ha.top, hb.top, add_zero]
  le Z := (wc_deg_le_split A B Z).trans (by
    calc A.deg _ + B.deg _ ≤ 0 + 0 := add_le_add (ha.le _) (hb.le _)
      _ = 0 := add_zero _)

theorem wc_semistable_grade {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (ha : A.Semistable) (hb : B.Semistable) (hf : A.Integral B f)
    {X : A.obj.Cut} {Y : B.obj.Cut} (hx : A.Neutral X) (hy : B.Neutral Y) :
    A.Neutral (X ⊓ f.comap Y) ∧ B.Neutral (f.map X ⊔ Y) := by
  have t := WC.Sound.rebate hf X Y ∅ (fun _ => 0) (by simp)
  simp only [Finset.sum_empty, WithBot.coe_zero, add_zero] at t
  rw [hx, hy, add_zero] at t
  have h1 : A.deg (X ⊓ f.comap Y) ≤ 0 := ha.le _
  have h2 : B.deg (f.map X ⊔ Y) ≤ 0 := hb.le _
  constructor
  · exact le_antisymm h1 (t.trans (by
      calc A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y)
          ≤ A.deg (X ⊓ f.comap Y) + 0 := add_le_add_right h2 _
        _ = A.deg (X ⊓ f.comap Y) := add_zero _))
  · exact le_antisymm h2 (t.trans (by
      calc A.deg (X ⊓ f.comap Y) + B.deg (f.map X ⊔ Y)
          ≤ 0 + B.deg (f.map X ⊔ Y) := add_le_add_left h1 _
        _ = B.deg (f.map X ⊔ Y) := zero_add _))

theorem wc_semistable_map {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (ha : A.Semistable) (hb : B.Semistable) (hf : A.Integral B f)
    {X : A.obj.Cut} (hx : A.Neutral X) : B.Neutral (f.map X) := by
  simpa using (wc_semistable_grade ha hb hf hx (wc_neutral_bot B)).2

theorem wc_semistable_comap {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    (ha : A.Semistable) (hb : B.Semistable) (hf : A.Integral B f)
    {Y : B.obj.Cut} (hy : B.Neutral Y) : A.Neutral (f.comap Y) := by
  simpa using (wc_semistable_grade ha hb hf ha.top hy).1

theorem wc_semistable_inf {A : W.Bundle} (ha : A.Semistable)
    {X Y : A.obj.Cut} (hx : A.Neutral X) (hy : A.Neutral Y) : A.Neutral (X ⊓ Y) := by
  simpa [Stage.Obj.Hom.id_comap] using
    (wc_semistable_grade ha ha (wc_integral_id A) hx hy).1

theorem wc_semistable_sup {A : W.Bundle} (ha : A.Semistable)
    {X Y : A.obj.Cut} (hx : A.Neutral X) (hy : A.Neutral Y) : A.Neutral (X ⊔ Y) := by
  simpa [Stage.Obj.Hom.id_map] using
    (wc_semistable_grade ha ha (wc_integral_id A) hx hy).2

theorem wc_semistable_isClosed_neutral {A : W.Bundle} (ha : A.Semistable) :
    IsClosed {X : A.obj.Cut | A.Neutral X} := by
  have e : {X : A.obj.Cut | A.Neutral X} = {X | (0 : WithBot ℝ) ≤ A.deg X} :=
    Set.ext fun X => ⟨fun hx => hx.symm.le, le_antisymm (ha.le X)⟩
  rw [e]
  exact WC.Sound.usc A 0

theorem wc_semistable_iSup_type {A : W.Bundle} (ha : A.Semistable)
    {ι : Type*} {F : ι → A.obj.Cut} (hF : ∀ i, A.Neutral (F i)) :
    A.Neutral (⨆ i, F i) := by
  classical
  have hfin : ∀ s : Finset ι, A.Neutral (s.sup F) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using wc_neutral_bot A
    | insert a s _ ih => rw [Finset.sup_insert]; exact wc_semistable_sup ha (hF a) ih
  have hcl := wc_semistable_isClosed_neutral ha
  have ht : Tendsto (fun s : Finset ι => s.sup F) atTop (𝓝 (⨆ i, F i)) := by
    rw [show (⨆ i, F i) = ⨆ s : Finset ι, s.sup F from
      le_antisymm (iSup_le fun i => le_iSup_of_le {i} (by simp))
        (iSup_le fun s => Finset.sup_le fun i _ => le_iSup F i)]
    exact tendsto_atTop_iSup (fun s t hst => Finset.sup_mono hst)
  exact hcl.mem_of_tendsto ht (Eventually.of_forall hfin)

theorem wc_semistable_iSup {A : W.Bundle} (ha : A.Semistable)
    {ι : Sort*} {F : ι → A.obj.Cut} (hF : ∀ i, A.Neutral (F i)) :
    A.Neutral (⨆ i, F i) := by
  have heq : (⨆ i : ι, F i) = ⨆ x : PLift ι, F x.down :=
    le_antisymm (iSup_le fun i => le_iSup (fun x : PLift ι => F x.down) ⟨i⟩)
      (iSup_le fun x => le_iSup F x.down)
  rw [heq]
  exact wc_semistable_iSup_type ha (fun x => hF x.down)

theorem wc_semistable_iInf_type {A : W.Bundle} (ha : A.Semistable)
    {ι : Type*} {F : ι → A.obj.Cut} (hF : ∀ i, A.Neutral (F i)) :
    A.Neutral (⨅ i, F i) := by
  classical
  have hfin : ∀ s : Finset ι, A.Neutral (s.inf F) := fun s => by
    induction s using Finset.induction_on with
    | empty => simpa using ha.top
    | insert a s _ ih => rw [Finset.inf_insert]; exact wc_semistable_inf ha (hF a) ih
  have hcl := wc_semistable_isClosed_neutral ha
  have ht : Tendsto (fun s : Finset ι => s.inf F) atTop (𝓝 (⨅ i, F i)) := by
    rw [show (⨅ i, F i) = ⨅ s : Finset ι, s.inf F from
      le_antisymm (le_iInf fun s => Finset.le_inf fun i _ => iInf_le F i)
        (le_iInf fun i => iInf_le_of_le {i} (by simp))]
    exact tendsto_atTop_iInf (fun s t hst => Finset.inf_mono hst)
  exact hcl.mem_of_tendsto ht (Eventually.of_forall hfin)

theorem wc_semistable_iInf {A : W.Bundle} (ha : A.Semistable)
    {ι : Sort*} {F : ι → A.obj.Cut} (hF : ∀ i, A.Neutral (F i)) :
    A.Neutral (⨅ i, F i) := by
  have heq : (⨅ i : ι, F i) = ⨅ x : PLift ι, F x.down :=
    le_antisymm (le_iInf fun x => iInf_le F x.down)
      (le_iInf fun i => iInf_le (fun x : PLift ι => F x.down) ⟨i⟩)
  rw [heq]
  exact wc_semistable_iInf_type ha (fun x => hF x.down)

theorem wc_integral_inverse {A B : W.Bundle} {f : Stage.Obj.Hom A.obj B.obj}
    {g : Stage.Obj.Hom B.obj A.obj} (hf : A.Integral B f)
    (h1 : ∀ x, g (f x) = x) (h2 : ∀ y, f (g y) = y) (hm : A.mass = B.mass) :
    B.Integral A g := by
  unfold WC.Bundle.Integral WC.Bundle.Fee at hf ⊢
  simp only [WithBot.coe_zero, add_zero] at hf ⊢
  have htop : B.deg ⊤ = A.deg ⊤ := by
    rw [wc_deg_top, wc_deg_top, hm]
  rw [htop]
  refine hf.trans ?_
  let swapHom : Stage.Obj.Hom (Stage.Obj.prod A.obj B.obj) (Stage.Obj.prod B.obj A.obj) :=
    (Stage.Obj.snd A.obj B.obj).prod (Stage.Obj.fst A.obj B.obj)
  have hswap : g.graph = swapHom.map f.graph := by
    apply Stage.Obj.Cut.ext; rintro ⟨y, x⟩
    constructor
    · intro hy
      refine Stage.Obj.Hom.mem_map.mpr ⟨(x, y), ?_, rfl⟩
      show f x = y
      have hgy : g y = x := hy
      rw [← hgy, h2]
    · rintro ⟨⟨a, b⟩, hab, he⟩
      have ha : b = y := congrArg Prod.fst he
      have hb : a = x := congrArg Prod.snd he
      subst ha; subst hb
      show g b = a
      have hfa : f a = b := hab
      rw [← hfa, h1]
  have hpi : (A.prod B).Integral (B.prod A) swapHom := by
    have hadd := wc_integral_add
      (wc_integral_comp (WC.Sound.integral_inl B A) (wc_integral_snd A B))
      (wc_integral_comp (WC.Sound.integral_inr B A) (wc_integral_fst A B))
    have heq : (Stage.Obj.inl B.obj A.obj).comp (Stage.Obj.snd A.obj B.obj) +
        (Stage.Obj.inr B.obj A.obj).comp (Stage.Obj.fst A.obj B.obj) = swapHom := by
      apply Stage.Obj.Hom.ext; rintro ⟨a, b⟩
      exact Prod.ext (add_zero b) (zero_add a)
    exact heq ▸ hadd
  have ht := WC.Sound.rebate hpi f.graph ⊥ ∅ (fun _ => 0) (by simp)
  simp only [Finset.sum_empty, WithBot.coe_zero, add_zero, sup_bot_eq, WC.Sound.deg_bot] at ht
  have hker : swapHom.comap ⊥ = ⊥ := by
    apply Stage.Obj.Hom.ker_eq_bot.mpr
    rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
  have hzero : (A.prod B).deg (f.graph ⊓ swapHom.comap ⊥) = 0 :=
    (congrArg (A.prod B).deg (show (f.graph ⊓ swapHom.comap ⊥ : (Stage.Obj.prod A.obj B.obj).Cut) = ⊥ from by
      rw [hker, inf_bot_eq])).trans (WC.Sound.deg_bot (A.prod B))
  have hrhs : (B.prod A).deg (swapHom.map f.graph) = (B.prod A).deg g.graph :=
    congrArg (B.prod A).deg hswap.symm
  exact ht.trans (le_of_eq ((congrArg₂ (· + ·) hzero hrhs).trans (zero_add _)))

end WcNeutral

/-! ## Part 4: `Op` Scalar / `qpow` / `Good` / `cost` Lemmas -/

section OpCalc
open Classical
open Conjectures.Bsd.ShaAvArenaV2.ShelfModel

theorem payload_fromPayload_eq {I : NSA.Obj.{0}} (d : G GermKit.D.{0}) (hd : tok d = I.token) :
    payload (fromPayload I d hd) = d :=
  congrArg Subtype.val (I.store.apply_symm_apply ⟨d, hd⟩)

theorem op_scalar_rep {D : Script} (x : Hy D.K) :
    ∃ (j : ShelfModel.Stage) (α : Sample → Type) (dv : Sample → GermKit.D.{0}) (xv : Sample → D.K),
      D.S.token = g j α ∧
      payload D.idx.idxDec = g j dv ∧
      (∀ᶠ k in base j, (dv k).type = DecidableEq (α k)) ∧
      x = germ j xv ∧
      payload (Op.scalar (S := D.S) (G := Gate) x) =
        g j (fun k =>
          if h : (dv k).type = DecidableEq (α k) then
            letI := cast h (dv k).val
            (⟨Matrix (α k) (α k) (MonoidAlgebra D.K Gate),
              Matrix.diagonal (fun _ : α k => MonoidAlgebra.single (1 : Gate) (xv k))⟩ : GermKit.D.{0})
          else ⟨Matrix (α k) (α k) (MonoidAlgebra D.K Gate), 0⟩) := by
  classical
  let ps := obj_single_tok D.S
  let s := ps.choose
  let α₀ := ps.choose_spec.choose
  have hS₀ : D.S.token = g s α₀ := ps.choose_spec.choose_spec
  have hD₀ : (DecEqObj D.S).token = g s (fun k => DecidableEq (α₀ k)) := by
    rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hS₀]; rfl
  let pd := exists_pay ((tok_payload D.idx.idxDec).trans hD₀)
  let rd := pd.choose
  let dval := pd.choose_spec.choose
  let px := g_surj D.K (germEquiv D.K x)
  let sx := px.choose
  let xval := px.choose_spec.choose
  let rtot := rd.stage.joint sx
  let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left rd.stage sx)
  let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right rd.stage sx)
  let j := rtot.joint (support (payload D.idx.idxDec))
  let rj1 := Reidx.grow (ShelfModel.Stage.le_joint_left rtot (support (payload D.idx.idxDec)))
  let rj2 := Reidx.grow (ShelfModel.Stage.le_joint_right rtot (support (payload D.idx.idxDec)))
  obtain ⟨dv, hdv⟩ := support_le (d := payload D.idx.idxDec) (j := j)
    (ShelfModel.Stage.le_joint_right rtot _)
  have hα : D.S.token = g j (fun k => α₀ (rd (r1 (rj1 k)))) := by
    have e1 : g r1.stage (fun k => α₀ (rd (r1 k))) = g rd.stage (fun k => α₀ (rd k)) :=
      g_reidx r1 (fun k => α₀ (rd k))
    have e2 : g rd.stage (fun k => α₀ (rd k)) = g s α₀ := g_reidx rd α₀
    have e3 : g rj1.stage (fun k => α₀ (rd (r1 (rj1 k)))) = g rtot (fun k => α₀ (rd (r1 k))) :=
      g_reidx rj1 (fun k => α₀ (rd (r1 k)))
    exact hS₀.trans (e2.symm.trans (e1.symm.trans e3.symm))
  have hD_ev : ∀ᶠ k in base j, (dv k).type = DecidableEq (α₀ (rd (r1 (rj1 k)))) := by
    have := (tok_payload D.idx.idxDec).trans (by rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hα])
    rw [← hdv] at this; exact geq.mp this
  have hpay_orig : payload (Op.scalar (S := D.S) (G := Gate) x) =
      g rtot (fun k => (⟨Matrix (α₀ (rd (r1 k))) (α₀ (rd (r1 k))) (MonoidAlgebra D.K Gate),
        letI := dval (r1 k)
        Matrix.diagonal (fun _ : α₀ (rd (r1 k)) => MonoidAlgebra.single (1 : Gate) (xval (r2 k)))⟩ : GermKit.D.{0})) := by
    change payload (fromPayload _ _ _) = _
    rw [payload_fromPayload_eq]; rfl
  have hpay_dval : payload D.idx.idxDec =
      g rtot (fun k => (⟨DecidableEq (α₀ (rd (r1 k))), dval (r1 k)⟩ : GermKit.D.{0})) := by
    have e0 : g rd.stage (fun k => (⟨DecidableEq (α₀ (rd k)), dval k⟩ : GermKit.D.{0})) =
        payload D.idx.idxDec := pd.choose_spec.choose_spec
    have e1 : g r1.stage (fun k => (⟨DecidableEq (α₀ (rd (r1 k))), dval (r1 k)⟩ : GermKit.D.{0})) =
        g rd.stage (fun k => (⟨DecidableEq (α₀ (rd k)), dval k⟩ : GermKit.D.{0})) :=
      g_reidx r1 (fun k => (⟨DecidableEq (α₀ (rd k)), dval k⟩ : GermKit.D.{0}))
    exact e0.symm.trans e1.symm
  have hdval_eq : ∀ᶠ k in base j,
      (dv k) = (⟨DecidableEq (α₀ (rd (r1 (rj1 k)))), dval (r1 (rj1 k))⟩ : GermKit.D.{0}) := by
    have e := hdv.trans hpay_dval
    rw [← g_reidx rj1 (fun k => (⟨DecidableEq (α₀ (rd (r1 k))), dval (r1 k)⟩ : GermKit.D.{0}))] at e
    exact geq.mp e
  refine ⟨j, fun k => α₀ (rd (r1 (rj1 k))), dv, fun k => xval (r2 (rj1 k)),
    hα, hdv.symm, hD_ev, ?_, ?_⟩
  · apply (germEquiv D.K).injective
    have hx0 : germEquiv D.K x = g sx xval := px.choose_spec.choose_spec.symm
    have hx1 : g sx xval = g rtot (fun k => xval (r2 k)) := (g_reidx r2 xval).symm
    have hx2 : g rtot (fun k => xval (r2 k)) = g j (fun k => xval (r2 (rj1 k))) := (g_reidx rj1 _).symm
    have hx3 : germEquiv D.K (germ j (fun k => xval (r2 (rj1 k)))) = g j (fun k => xval (r2 (rj1 k))) := by
      simp [germ]
    exact hx0.trans (hx1.trans (hx2.trans hx3.symm))
  · rw [hpay_orig, ← g_reidx rj1 _]
    refine geq.mpr (hdval_eq.mono fun k hk => ?_)
    dsimp only
    have ht : (dv k).type = DecidableEq (α₀ (rd (r1 (rj1 k)))) := by rw [hk]
    rw [dite_eq_left ht]
    have hcast_lem : ∀ {a : GermKit.D.{0}} {T : Type} {v : T}
        (heq : a = ⟨T, v⟩) (ht' : a.type = T), cast ht' a.val = v := by
      rintro _ _ _ rfl _; rfl
    rw [hcast_lem hk ht]

theorem payload_op_mul {D : Script} (P Q : D.R) :
    payload (P * Q) =
      G.map₂ (fun (p : Σ α : Type, Fintype α × DecidableEq α) (ab : GermKit.D.{0} × GermKit.D.{0}) =>
        letI := p.2.1; letI := p.2.2
        (⟨Matrix p.1 p.1 (MonoidAlgebra D.K Gate),
          dToMat p.1 (MonoidAlgebra D.K Gate) ab.1 * dToMat p.1 (MonoidAlgebra D.K Gate) ab.2⟩ : GermKit.D.{0}))
        (hidxTok D.S (instScriptHIdx D)) (G.map₂ Prod.mk (payload P) (payload Q)) :=
  payload_fromPayload_eq (I := HMatrix D.S D.S (MonoidAlgebra D.K Gate)) _ _

theorem op_scalar_one {D : Script} :
    Op.scalar (S := D.S) (G := Gate) (1 : Hy D.K) = (1 : D.R) := by
  obtain ⟨j, α, dv, xv, hα, hdv, hD_ev, hx, hpay⟩ := op_scalar_rep (D := D) 1
  have hxv : ∀ᶠ k in base j, xv k = 1 := by
    rw [show (1 : Hy D.K) = germ j (fun _ => (1 : D.K)) from (germ_const j (1 : D.K)).symm] at hx
    exact hy_eq_iff_ev.mp hx.symm
  apply payload_inj
  rw [hpay]
  have hp1 : payload (1 : D.R) =
      G.map₂ (fun (α : Type) (ed : GermKit.D.{0}) =>
        if h : ed.type = DecidableEq α then
          letI := cast h ed.val
          (⟨Matrix α α (MonoidAlgebra D.K Gate), (1 : Matrix α α (MonoidAlgebra D.K Gate))⟩ : GermKit.D.{0})
        else ⟨Matrix α α (MonoidAlgebra D.K Gate), 0⟩) D.S.token (payload D.idx.idxDec) :=
    payload_fromPayload_eq (I := HMatrix D.S D.S (MonoidAlgebra D.K Gate)) _ _
  rw [hp1, hα, hdv, G.map₂_g]
  refine geq.mpr ((hD_ev.and hxv).mono fun k ⟨hd, hv⟩ => ?_)
  dsimp only
  rw [dite_eq_left hd, dite_eq_left hd, hv]
  congr 1

theorem op_scalar_mul {D : Script} (x y : Hy D.K) :
    Op.scalar (S := D.S) (G := Gate) (x * y) =
      Op.scalar (S := D.S) (G := Gate) x * Op.scalar (S := D.S) (G := Gate) y := by
  obtain ⟨jx, αx, dx, vx, hαx, hdx, hDx, hx, hpx⟩ := op_scalar_rep (D := D) x
  obtain ⟨jy, αy, dy, vy, hαy, hdy, hDy, hy, hpy⟩ := op_scalar_rep (D := D) y
  let j0 := jx.joint jy
  let rx := Reidx.grow (ShelfModel.Stage.le_joint_left jx jy)
  let ry := Reidx.grow (ShelfModel.Stage.le_joint_right jx jy)
  let j := j0.joint (support (payload D.idx.idxFin))
  let r0 := Reidx.grow (ShelfModel.Stage.le_joint_left j0 (support (payload D.idx.idxFin)))
  let rf := Reidx.grow (ShelfModel.Stage.le_joint_right j0 (support (payload D.idx.idxFin)))
  obtain ⟨fv, hfv⟩ := support_le (d := payload D.idx.idxFin) (j := j)
    (ShelfModel.Stage.le_joint_right j0 (support (payload D.idx.idxFin)))
  let r1 := rx.comp r0
  let r2 := ry.comp r0
  have hα1 : D.S.token = g j (fun k => αx (r1 k)) := by
    rw [hαx, ← g_reidx r1 αx]; rfl
  have hα2 : D.S.token = g j (fun k => αy (r2 k)) := by
    rw [hαy, ← g_reidx r2 αy]; rfl
  have hαeq : ∀ᶠ k in base j, αx (r1 k) = αy (r2 k) := geq.mp (hα1.symm.trans hα2)
  have hdeq : ∀ᶠ k in base j, dx (r1 k) = dy (r2 k) := by
    have e1 : payload D.idx.idxDec = g j (fun k => dx (r1 k)) := by rw [hdx, ← g_reidx r1 dx]; rfl
    have e2 : payload D.idx.idxDec = g j (fun k => dy (r2 k)) := by rw [hdy, ← g_reidx r2 dy]; rfl
    exact geq.mp (e1.symm.trans e2)
  have hF_ev : ∀ᶠ k in base j, (fv k).type = Fintype (αx (r1 k)) := by
    have := (tok_payload D.idx.idxFin).trans (by rw [FintObj, obj₁, NSA.Obj.token_ofToken, hα1])
    rw [← hfv] at this; exact geq.mp this
  have hD_ev : ∀ᶠ k in base j, (dx (r1 k)).type = DecidableEq (αx (r1 k)) := by
    have := (tok_payload D.idx.idxDec).trans (by rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hα1])
    rw [show payload D.idx.idxDec = g j (fun k => dx (r1 k)) by rw [hdx, ← g_reidx r1 dx]; rfl] at this
    exact geq.mp this
  obtain ⟨jxy, αxy, dxy, vxy, hαxy, hdxy, hDxy, hxy, hpxy⟩ := op_scalar_rep (D := D) (x * y)
  let jj := j.joint jxy
  let ra := Reidx.grow (ShelfModel.Stage.le_joint_left j jxy)
  let rb := Reidx.grow (ShelfModel.Stage.le_joint_right j jxy)
  apply payload_inj
  have hα_ab : ∀ᶠ k in base jj, αxy (rb k) = αx (r1 (ra k)) := by
    have e1 : D.S.token = g jj (fun k => αxy (rb k)) := by rw [hαxy, ← g_reidx rb αxy]; rfl
    have e2 : D.S.token = g jj (fun k => αx (r1 (ra k))) := by rw [hα1, ← g_reidx ra _]; rfl
    exact geq.mp (e1.symm.trans e2)
  have hd_ab : ∀ᶠ k in base jj, dxy (rb k) = dx (r1 (ra k)) := by
    have e1 : payload D.idx.idxDec = g jj (fun k => dxy (rb k)) := by rw [hdxy, ← g_reidx rb dxy]; rfl
    have e2 : payload D.idx.idxDec = g jj (fun k => dx (r1 (ra k))) := by
      rw [hdx, ← g_reidx (r1.comp ra) dx]; rfl
    exact geq.mp (e1.symm.trans e2)
  have hv_ab : ∀ᶠ k in base jj, vxy (rb k) = vx (r1 (ra k)) * vy (r2 (ra k)) := by
    have e1 : x * y = germ jj (fun k => vxy (rb k)) := by rw [hxy, ← hy_reidx rb vxy]; rfl
    have e2 : x * y = germ jj (fun k => vx (r1 (ra k)) * vy (r2 (ra k))) := by
      rw [hx, hy, ← hy_reidx (r1.comp ra) vx, ← hy_reidx (r2.comp ra) vy]
      exact hy_mul_germ (j := jj) _ _
    exact hy_eq_iff_ev.mp (e1.symm.trans e2)
  have hpx_jj : payload (Op.scalar (S := D.S) (G := Gate) x) =
      g jj (fun k =>
        if h : (dx (r1 (ra k))).type = DecidableEq (αx (r1 (ra k))) then
          letI := cast h (dx (r1 (ra k))).val
          (⟨Matrix (αx (r1 (ra k))) (αx (r1 (ra k))) (MonoidAlgebra D.K Gate),
            Matrix.diagonal (fun _ : αx (r1 (ra k)) => MonoidAlgebra.single (1 : Gate) (vx (r1 (ra k))))⟩ : GermKit.D.{0})
        else ⟨Matrix (αx (r1 (ra k))) (αx (r1 (ra k))) (MonoidAlgebra D.K Gate), 0⟩) := by
    rw [hpx, ← g_reidx (r1.comp ra) _]; rfl
  have hpy_jj : payload (Op.scalar (S := D.S) (G := Gate) y) =
      g jj (fun k =>
        if h : (dy (r2 (ra k))).type = DecidableEq (αy (r2 (ra k))) then
          letI := cast h (dy (r2 (ra k))).val
          (⟨Matrix (αy (r2 (ra k))) (αy (r2 (ra k))) (MonoidAlgebra D.K Gate),
            Matrix.diagonal (fun _ : αy (r2 (ra k)) => MonoidAlgebra.single (1 : Gate) (vy (r2 (ra k))))⟩ : GermKit.D.{0})
        else ⟨Matrix (αy (r2 (ra k))) (αy (r2 (ra k))) (MonoidAlgebra D.K Gate), 0⟩) := by
    rw [hpy, ← g_reidx (r2.comp ra) _]; rfl
  have hpxy_jj : payload (Op.scalar (S := D.S) (G := Gate) (x * y)) =
      g jj (fun k =>
        if h : (dxy (rb k)).type = DecidableEq (αxy (rb k)) then
          letI := cast h (dxy (rb k)).val
          (⟨Matrix (αxy (rb k)) (αxy (rb k)) (MonoidAlgebra D.K Gate),
            Matrix.diagonal (fun _ : αxy (rb k) => MonoidAlgebra.single (1 : Gate) (vxy (rb k)))⟩ : GermKit.D.{0})
        else ⟨Matrix (αxy (rb k)) (αxy (rb k)) (MonoidAlgebra D.K Gate), 0⟩) := by
    rw [hpxy, ← g_reidx rb _]; rfl
  have hα_jj : D.S.token = g jj (fun k => αx (r1 (ra k))) := by rw [hα1, ← g_reidx ra _]; rfl
  have hf_jj : payload D.idx.idxFin = g jj (fun k => fv (ra k)) := by rw [hfv.symm, ← g_reidx ra _]; rfl
  have hd_jj : payload D.idx.idxDec = g jj (fun k => dx (r1 (ra k))) := by
    rw [hdx, ← g_reidx (r1.comp ra) dx]; rfl
  have hF_jj : ∀ᶠ k in base jj, (fv (ra k)).type = Fintype (αx (r1 (ra k))) := by
    have := (tok_payload D.idx.idxFin).trans (by rw [FintObj, obj₁, NSA.Obj.token_ofToken, hα_jj])
    rw [hf_jj] at this; exact geq.mp this
  have hD_jj : ∀ᶠ k in base jj, (dx (r1 (ra k))).type = DecidableEq (αx (r1 (ra k))) := by
    have := (tok_payload D.idx.idxDec).trans (by rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hα_jj])
    rw [hd_jj] at this; exact geq.mp this
  have hαeq_jj : ∀ᶠ k in base jj, αx (r1 (ra k)) = αy (r2 (ra k)) :=
    geq.mp (hα_jj.symm.trans (by rw [hα2, ← g_reidx ra _]; rfl))
  have hdeq_jj : ∀ᶠ k in base jj, dx (r1 (ra k)) = dy (r2 (ra k)) :=
    geq.mp (hd_jj.symm.trans (by rw [hdy, ← g_reidx (r2.comp ra) dy]; rfl))
  rw [hpxy_jj, payload_op_mul (D := D) (Op.scalar (S := D.S) (G := Gate) x) (Op.scalar (S := D.S) (G := Gate) y)]
  rw [show instScriptHIdx D = D.idx from rfl]
  rw [hidxTok, hα_jj, hf_jj, hd_jj, hpx_jj, hpy_jj]
  simp only [G.map₂_g, G.map₃_g]
  refine geq.mpr ((hF_jj.and (hD_jj.and (hαeq_jj.and (hdeq_jj.and (hα_ab.and (hd_ab.and hv_ab)))))).mono
    fun k ⟨hF, hD, hαe, hde, hαb, hdb, hvb⟩ => ?_)
  have hFD : (fv (ra k)).type = Fintype (αx (r1 (ra k))) ∧ (dx (r1 (ra k))).type = DecidableEq (αx (r1 (ra k))) :=
    ⟨hF, hD⟩
  dsimp only
  rw [dite_eq_left hFD]
  have hDy' : (dy (r2 (ra k))).type = DecidableEq (αy (r2 (ra k))) := by rw [← hde, ← hαe]; exact hD
  have hDb' : (dxy (rb k)).type = DecidableEq (αxy (rb k)) := by rw [hdb, hαb]; exact hD
  rw [dite_eq_left hDb', dite_eq_left hD, dite_eq_left hDy']
  have hmat_eq : ∀ (α' : Type) (d' : GermKit.D.{0}) (h1 : α' = αx (r1 (ra k))) (h2 : d' = dx (r1 (ra k)))
      (hd' : d'.type = DecidableEq α') (c : D.K),
      (⟨Matrix α' α' (MonoidAlgebra D.K Gate),
        letI := cast hd' d'.val
        Matrix.diagonal (fun _ : α' => MonoidAlgebra.single (1 : Gate) c)⟩ : GermKit.D.{0}) =
      ⟨Matrix (αx (r1 (ra k))) (αx (r1 (ra k))) (MonoidAlgebra D.K Gate),
        letI := cast hD (dx (r1 (ra k))).val
        Matrix.diagonal (fun _ : αx (r1 (ra k)) => MonoidAlgebra.single (1 : Gate) c)⟩ := by
    intro α' d' h1 h2 hd' c; subst h1; subst h2; rfl
  rw [hmat_eq (αxy (rb k)) (dxy (rb k)) hαb hdb hDb' (vxy (rb k))]
  rw [hmat_eq (αy (r2 (ra k))) (dy (r2 (ra k))) hαe.symm hde.symm hDy' (vy (r2 (ra k)))]
  simp only [dToMat_mk, hvb]
  congr 1
  let _ := cast hF (fv (ra k)).val
  let _ := cast hD (dx (r1 (ra k))).val
  rw [Matrix.diagonal_mul_diagonal]
  congr 1; funext i
  rw [MonoidAlgebra.single_mul_single, one_mul]

theorem op_scalar_commute {D : Script} (x : Hy D.K) (A : D.R) :
    Commute (Op.scalar (S := D.S) (G := Gate) x) A := by
  unfold Commute SemiconjBy
  obtain ⟨jx, αx, dx, vx, hαx, hdx, _, _, hpx⟩ := op_scalar_rep (D := D) x
  let j := jx.joint ((support (payload D.idx.idxFin)).joint (support (payload A)))
  let rx := Reidx.grow (ShelfModel.Stage.le_joint_left jx ((support (payload D.idx.idxFin)).joint (support (payload A))))
  obtain ⟨fv, hfv⟩ := support_le (d := payload D.idx.idxFin) (j := j)
    ((ShelfModel.Stage.le_joint_left (support (payload D.idx.idxFin)) (support (payload A))).trans
      (ShelfModel.Stage.le_joint_right jx _))
  obtain ⟨av, hav⟩ := support_le (d := payload A) (j := j)
    ((ShelfModel.Stage.le_joint_right (support (payload D.idx.idxFin)) (support (payload A))).trans
      (ShelfModel.Stage.le_joint_right jx _))
  have hα : D.S.token = g j (fun k => αx (rx k)) := by rw [hαx, ← g_reidx rx αx]; rfl
  have hd : payload D.idx.idxDec = g j (fun k => dx (rx k)) := by rw [hdx, ← g_reidx rx dx]; rfl
  have hpx_j : payload (Op.scalar (S := D.S) (G := Gate) x) =
      g j (fun k =>
        if h : (dx (rx k)).type = DecidableEq (αx (rx k)) then
          letI := cast h (dx (rx k)).val
          (⟨Matrix (αx (rx k)) (αx (rx k)) (MonoidAlgebra D.K Gate),
            Matrix.diagonal (fun _ : αx (rx k) => MonoidAlgebra.single (1 : Gate) (vx (rx k)))⟩ : GermKit.D.{0})
        else ⟨Matrix (αx (rx k)) (αx (rx k)) (MonoidAlgebra D.K Gate), 0⟩) := by
    rw [hpx, ← g_reidx rx _]; rfl
  have hF_ev : ∀ᶠ k in base j, (fv k).type = Fintype (αx (rx k)) := by
    have := (tok_payload D.idx.idxFin).trans (by rw [FintObj, obj₁, NSA.Obj.token_ofToken, hα])
    rw [← hfv] at this; exact geq.mp this
  have hD_ev : ∀ᶠ k in base j, (dx (rx k)).type = DecidableEq (αx (rx k)) := by
    have := (tok_payload D.idx.idxDec).trans (by rw [DecEqObj, obj₁, NSA.Obj.token_ofToken, hα])
    rw [hd] at this; exact geq.mp this
  apply payload_inj
  rw [payload_op_mul, payload_op_mul, show instScriptHIdx D = D.idx from rfl]
  rw [hidxTok, hα, hfv.symm, hd, hpx_j, hav.symm]
  simp only [G.map₂_g, G.map₃_g]
  refine geq.mpr ((hF_ev.and hD_ev).mono fun k ⟨hF, hD⟩ => ?_)
  have hFD : (fv k).type = Fintype (αx (rx k)) ∧ (dx (rx k)).type = DecidableEq (αx (rx k)) :=
    ⟨hF, hD⟩
  dsimp only
  rw [dite_eq_left hFD, dite_eq_left hD]
  simp only [dToMat_mk]
  congr 1
  let _ : Fintype (αx (rx k)) := cast hF (fv k).val
  let _ : DecidableEq (αx (rx k)) := cast hD (dx (rx k)).val
  ext i j' g'
  rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
  rw [MonoidAlgebra.coeff_single_mul_apply, MonoidAlgebra.coeff_mul_single_apply,
    inv_one, one_mul, mul_one, mul_comm]

theorem scriptPow_zero_eq {D : Script} (q : Nat.Primes) :
    scriptPow D q 0 = (1 : D.R) := by
  unfold scriptPow Op.qpow
  rw [qScalar_zero, op_scalar_one]

theorem scriptPow_add_eq {D : Script} (q : Nat.Primes) (d e : ℝ) :
    scriptPow D q (d + e) = scriptPow D q d * scriptPow D q e := by
  unfold scriptPow Op.qpow
  rw [qScalar_add, op_scalar_mul]

theorem scriptPow_commute_eq {D : Script} (q : Nat.Primes) (d : ℝ) (A : D.R) :
    Commute (scriptPow D q d) A :=
  op_scalar_commute _ A

theorem scriptPow_ne_zero_eq {D : Script} (q : Nat.Primes) (d : ℝ) :
    scriptPow D q d ≠ 0 := by
  have h1 : (0 : D.R) ≠ 1 := by
    intro h
    have h0 := congrArg payload h
    obtain ⟨j, α, dv, xv, hα, hdv, hD_ev, hx, hpay⟩ := op_scalar_rep (D := D) (1 : Hy D.K)
    rw [op_scalar_one] at hpay
    have hZ : payload (0 : D.R) =
        g j (fun k => (⟨Matrix (α k) (α k) (MonoidAlgebra D.K Gate), 0⟩ : GermKit.D.{0})) := by
      have hpz : payload (0 : D.R) =
          G.map (fun α => (⟨Matrix α α (MonoidAlgebra D.K Gate), 0⟩ : GermKit.D.{0})) D.S.token := by
        change payload (fromPayload (HMatrix D.S D.S (MonoidAlgebra D.K Gate)) _ _) = _
        exact payload_fromPayload_eq _ _
      rw [hpz, hα]; rfl
    have hxv : ∀ᶠ k in base j, xv k = 1 := by
      rw [show (1 : Hy D.K) = germ j (fun _ => (1 : D.K)) from (germ_const j (1 : D.K)).symm] at hx
      exact hy_eq_iff_ev.mp hx.symm
    obtain ⟨s₀⟩ := D.ne
    obtain ⟨ps, vs, hvs⟩ := exists_pay ((tok_payload s₀).trans hα)
    let jj := j.joint ps.stage
    let r1 := Reidx.grow (ShelfModel.Stage.le_joint_left j ps.stage)
    let r2 := Reidx.grow (ShelfModel.Stage.le_joint_right j ps.stage)
    have hα_eq : ∀ᶠ k in base jj, α (r1 k) = α (ps (r2 k)) :=
      geq.mp ((by rw [hα, ← g_reidx r1 α]; rfl : D.S.token = g jj (fun k => α (r1 k))).symm.trans
        (by rw [hα, ← g_reidx (ps.comp r2) α]; rfl))
    have hZ_jj : payload (0 : D.R) =
        g jj (fun k => (⟨Matrix (α (r1 k)) (α (r1 k)) (MonoidAlgebra D.K Gate), 0⟩ : GermKit.D.{0})) := by
      rw [hZ, ← g_reidx r1 _]; rfl
    have hpay_jj : payload (1 : D.R) =
        g jj (fun k =>
          if h : (dv (r1 k)).type = DecidableEq (α (r1 k)) then
            letI := cast h (dv (r1 k)).val
            (⟨Matrix (α (r1 k)) (α (r1 k)) (MonoidAlgebra D.K Gate),
              Matrix.diagonal (fun _ : α (r1 k) => MonoidAlgebra.single (1 : Gate) (xv (r1 k)))⟩ : GermKit.D.{0})
          else ⟨Matrix (α (r1 k)) (α (r1 k)) (MonoidAlgebra D.K Gate), 0⟩) := by
      rw [hpay, ← g_reidx r1 _]; rfl
    have heq := geq.mp (hZ_jj.symm.trans (h0.trans hpay_jj))
    have hD_jj : ∀ᶠ k in base jj, (dv (r1 k)).type = DecidableEq (α (r1 k)) :=
      (r1.eqv.and hD_ev).mono fun w ⟨he, hp⟩ => by
        change r1 (trim jj w) = trim j w at he
        change (dv (r1 (trim jj w))).type = DecidableEq (α (r1 (trim jj w)))
        rw [he]; exact hp
    have hxv_jj : ∀ᶠ k in base jj, xv (r1 k) = 1 :=
      (r1.eqv.and hxv).mono fun w ⟨he, hp⟩ => by
        change r1 (trim jj w) = trim j w at he
        change xv (r1 (trim jj w)) = 1
        rw [he]; exact hp
    obtain ⟨k, hd, hv, hαe, hk⟩ := (hD_jj.and (hxv_jj.and (hα_eq.and heq))).exists
    have a : α (r1 k) := cast hαe.symm (vs (r2 k))
    dsimp only at hk
    rw [dite_eq_left hd] at hk
    have hmat : (0 : Matrix (α (r1 k)) (α (r1 k)) (MonoidAlgebra D.K Gate)) =
        letI := cast hd (dv (r1 k)).val
        Matrix.diagonal (fun _ : α (r1 k) => MonoidAlgebra.single (1 : Gate) (xv (r1 k))) := by
      simpa only [dToMat_mk] using congrArg (dToMat (α (r1 k)) (MonoidAlgebra D.K Gate)) hk
    let _ := cast hd (dv (r1 k)).val
    have hent := congrArg (fun M : Matrix (α (r1 k)) (α (r1 k)) (MonoidAlgebra D.K Gate) => (M a a).coeff 1) hmat
    simp [hv] at hent
  apply scriptPow_ne_zero_of_mul h1
  rw [← scriptPow_add_eq, add_neg_cancel, scriptPow_zero_eq]

end OpCalc

/-! ## Part 5: Final Theorem Assembly (in progress) -/

end Conjectures.Bsd.ShaAvTapeP457RegColors
