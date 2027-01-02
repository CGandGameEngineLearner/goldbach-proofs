import Mathlib
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.Defs
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBCert
import Conjectures.EdgePublic.GeoHardJunctionSharpWettingLaw.DBCert2

/-!
  Soundness of the DB2 interval certificates (`DBCert`, `DBCert2`), the small-box
  analytic proof, charge-transfer nonnegativity (`C_i ≥ 0`), `price_nonneg`,
  `sigma < 42/1000`, `cap` bounds, and compactness-based bad-edge lower bound (`B3`).
-/

namespace GeoHardJunction

open Filter Topology

noncomputable def deficit (x u : ℤ → ℝ) (i : ℤ) : ℝ := max (-edgeR x u i) 0

noncomputable def share (a b : ℝ) : ℝ := 1 / 2 - 17 / 10 * (a - b)

noncomputable def nuR (x u : ℤ → ℝ) (i : ℤ) : ℝ := share |u i| |u (i + 1)| * deficit x u i

noncomputable def nuL (x u : ℤ → ℝ) (i : ℤ) : ℝ := share |u (i + 1)| |u i| * deficit x u i

noncomputable def chargeJ (x u : ℤ → ℝ) (i : ℤ) : ℝ := nuR x u i - nuL x u (i + 1)

noncomputable def chargeC (x u : ℤ → ℝ) (i : ℤ) : ℝ :=
  edgeR x u i + deficit x u i - nuR x u (i - 1) - nuL x u (i + 1)

lemma nu_add_eq_deficit (x u : ℤ → ℝ) (i : ℤ) :
    nuL x u i + nuR x u i = deficit x u i := by
  unfold nuL nuR share; ring

lemma chargeC_eq_telescope (x u : ℤ → ℝ) (i : ℤ) :
    chargeC x u i = edgeR x u i + chargeJ x u i - chargeJ x u (i - 1) := by
  unfold chargeC chargeJ
  have h1 : i - 1 + 1 = i := by omega
  rw [h1]
  linarith only [nu_add_eq_deficit x u i]

lemma sum_chargeC_eq (x u : ℤ → ℝ) {a b : ℤ} (hab : a ≤ b) :
    ∑ i ∈ Finset.Ico a b, chargeC x u i =
      (∑ i ∈ Finset.Ico a b, edgeR x u i) + chargeJ x u (b - 1) - chargeJ x u (a - 1) := by
  have : ∀ n : ℕ, ∑ i ∈ Finset.Ico a (a + n), chargeC x u i =
      (∑ i ∈ Finset.Ico a (a + n), edgeR x u i) + chargeJ x u (a + n - 1) - chargeJ x u (a - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : a + ((n + 1 : ℕ) : ℤ) = (a + n) + 1 := by omega
      rw [h1, sum_Ico_int_succ_top (by omega), sum_Ico_int_succ_top (by omega), ih,
        chargeC_eq_telescope]
      have h2 : a + n + 1 - 1 = a + n := by omega
      rw [h2]; ring
  have hk := this (b - a).toNat
  have heq : a + ((b - a).toNat : ℤ) = b := by omega
  rwa [heq] at hk

/-! ### Basic single-edge bounds under `|u| ≤ √(3/8)` -/

lemma u_sq_le_three_eighths {u : ℝ} (hu : |u| ≤ Real.sqrt (3 / 8)) : u ^ 2 ≤ 3 / 8 := by
  have h1 := pow_le_pow_left₀ (abs_nonneg u) hu 2
  rw [sq_abs, Real.sq_sqrt (by norm_num)] at h1
  exact h1

lemma u_abs_le_613 {u : ℝ} (hu : |u| ≤ Real.sqrt (3 / 8)) : |u| ≤ 613 / 1000 := by
  refine hu.trans ?_
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma u_abs_le_614 {u : ℝ} (hu : |u| ≤ Real.sqrt (3 / 8)) : |u| ≤ 614 / 1000 :=
  (u_abs_le_613 hu).trans (by norm_num)

lemma edgeR_ge_of_gap_ge_half {g u v : ℝ} (_hg : 1 / 2 ≤ g)
    (hsep : g ≤ 1 → 1 ≤ g ^ 2 + (u + v) ^ 2) :
    (if g ≤ 1 then (g - 1 / 2) * (1 - g) + (u - v) ^ 2
     else (3 / 2) * (g - 1) + 2 * (u ^ 2 + v ^ 2)) ≤
      4 * ((3 : ℝ) / 8 * (g - 1) + (u ^ 2 + v ^ 2) / 2) := by
  split_ifs with h1
  · have hs := hsep h1; nlinarith only [hs]
  · linarith

lemma edgeR_nonneg_of_gap_ge_half {g u v : ℝ} (hg : 1 / 2 ≤ g)
    (hsep : g ≤ 1 → 1 ≤ g ^ 2 + (u + v) ^ 2) :
    0 ≤ (3 : ℝ) / 8 * (g - 1) + (u ^ 2 + v ^ 2) / 2 := by
  have h := edgeR_ge_of_gap_ge_half hg hsep
  split_ifs at h with h1
  · nlinarith only [hg, h1, h, sq_nonneg (u - v)]
  · nlinarith only [h1, h, sq_nonneg u, sq_nonneg v]

lemma edgeR_eq_zero_of_gap_ge_half {g u v : ℝ} (hg : 1 / 2 ≤ g)
    (hsep : 1 ≤ g ^ 2 + (u + v) ^ 2)
    (h0 : (3 : ℝ) / 8 * (g - 1) + (u ^ 2 + v ^ 2) / 2 = 0) :
    (g = 1 ∧ u = 0 ∧ v = 0) ∨ (g = 1 / 2 ∧ |u| = hVal ∧ |v| = hVal ∧ 0 < u * v) := by
  have h := edgeR_ge_of_gap_ge_half hg (fun _ => hsep)
  rw [h0] at h
  by_cases h1 : g ≤ 1
  · simp only [h1, ↓reduceIte] at h
    have huv : u = v := by nlinarith only [hg, h1, h, sq_nonneg (u - v)]
    have hgprod : (g - 1 / 2) * (1 - g) = 0 := by nlinarith only [hg, h1, h, sq_nonneg (u - v)]
    rcases mul_eq_zero.mp hgprod with hg1 | hg2
    · right
      have hgh : g = 1 / 2 := by linarith
      have hu2 : u ^ 2 = 3 / 16 := by rw [hgh, huv] at h0; rw [huv]; linarith
      have habsu : |u| = hVal := by
        have hs : |u| ^ 2 = hVal ^ 2 := by rw [sq_abs, hu2, hVal_sq]
        nlinarith only [hs, hVal_pos, abs_nonneg u]
      exact ⟨hgh, habsu, by rwa [← huv], by rw [← huv]; nlinarith only [hu2]⟩
    · left
      have hg1' : g = 1 := by linarith
      have hu0 : u = 0 := by nlinarith only [hg1', huv, h0]
      exact ⟨hg1', hu0, by linarith⟩
  · simp only [h1, ↓reduceIte] at h
    nlinarith only [h1, h, sq_nonneg u, sq_nonneg v]

lemma u_abs_le_6124 {u : ℝ} (hu : |u| ≤ Real.sqrt (3 / 8)) : |u| ≤ 6124 / 10000 := by
  refine hu.trans ?_
  rw [Real.sqrt_le_left (by norm_num)]; norm_num

lemma edgeR_nonpos_short_props {g u v : ℝ} (hg0 : 0 ≤ g) (hg : g < 1 / 2)
    (hu : |u| ≤ Real.sqrt (3 / 8)) (hv : |v| ≤ Real.sqrt (3 / 8))
    (hsep : 1 ≤ g ^ 2 + (u + v) ^ 2)
    (hr : (3 : ℝ) / 8 * (g - 1) + (u ^ 2 + v ^ 2) / 2 ≤ 0) :
    0 < u * v ∧ 3183 / 10000 ≤ |u| ∧ 3183 / 10000 ≤ |v| ∧ |(|u| - |v|)| ≤ 2941 / 10000 ∧
      0 ≤ share |u| |v| ∧ share |u| |v| ≤ 1 := by
  have hu2 := u_sq_le_three_eighths hu
  have hv2 := u_sq_le_three_eighths hv
  have hsum_sq : 3 / 4 ≤ (u + v) ^ 2 := by nlinarith only [hg0, hg, hsep]
  have hprod : 0 < u * v := by nlinarith only [hu2, hv2, hsum_sq]
  have h613u := u_abs_le_6124 hu
  have h613v := u_abs_le_6124 hv
  have hsp_abs : 1 ≤ g ^ 2 + (|u| + |v|) ^ 2 := by
    have heq : (|u| + |v|) ^ 2 = (u + v) ^ 2 := by
      rcases lt_or_gt_of_ne (show u ≠ 0 by intro h; subst h; simp at hprod) with hnu | hpu
      · rw [abs_of_neg hnu, abs_of_neg (by nlinarith only [hnu, hprod] : v < 0)]; ring
      · rw [abs_of_pos hpu, abs_of_pos (by nlinarith only [hpu, hprod] : 0 < v)]
    linarith
  have habs_min : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a ≤ 6124 / 10000 → b ≤ 6124 / 10000 →
      1 ≤ g ^ 2 + (a + b) ^ 2 → (3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2 ≤ 0 →
      3183 / 10000 ≤ a := by
    intro a b ha hb _ha1 hb1 hsp hre
    by_contra hlt
    push Not at hlt
    have hab_lt : a + b < 9307 / 10000 := by linarith
    have hg_lb : (365 : ℝ) / 1000 < g := by
      have hab_sq : (a + b) ^ 2 < (9307 / 10000 : ℝ) ^ 2 := by nlinarith only [ha, hb, hab_lt]
      nlinarith only [hg0, hsp, hab_sq]
    have hprod2 : (1 - g) * (1 / 4 + g) ≤ 2 * a * b := by nlinarith only [hsp, hre]
    have hlhs_pos : 0 ≤ (1 - g) * (1 / 4 + g) := by nlinarith only [hg0, hg]
    have hsq2 : ((1 - g) * (1 / 4 + g)) ^ 2 ≤ 4 * a ^ 2 * b ^ 2 := by
      nlinarith only [hlhs_pos, hprod2]
    have hb2_ub : b ^ 2 ≤ (6124 / 10000 : ℝ) ^ 2 := by nlinarith only [hb, hb1]
    have ha2_le : a ^ 2 ≤ (3183 / 10000 : ℝ) ^ 2 := by nlinarith only [ha, hlt]
    have hstep1 : 4 * a ^ 2 * b ^ 2 ≤ 4 * (3183 / 10000 : ℝ) ^ 2 * (6124 / 10000 : ℝ) ^ 2 := by
      nlinarith only [ha2_le, hb2_ub, sq_nonneg a, sq_nonneg b]
    have hdg : 3905 / 10000 - (12 / 100) * (g - 365 / 1000) ≤ (1 - g) * (1 / 4 + g) := by
      have : (1 - g) * (1 / 4 + g) - (3905 / 10000 - (12 / 100) * (g - 365 / 1000)) =
          (g - 365 / 1000) * (505 / 1000 - g) + 25 / 1000000 := by ring
      nlinarith only [this, hg_lb, hg]
    have hdg_pos : 0 ≤ 3905 / 10000 - (12 / 100) * (g - 365 / 1000) := by linarith
    have hdg2 : (3905 / 10000 - (12 / 100) * (g - 365 / 1000)) ^ 2 ≤ ((1 - g) * (1 / 4 + g)) ^ 2 := by
      nlinarith only [hdg, hdg_pos]
    by_cases hg37 : g ≤ 37 / 100
    · have : 4 * (3183 / 10000 : ℝ) ^ 2 * (6124 / 10000 : ℝ) ^ 2 <
          (3905 / 10000 - (12 / 100) * (37 / 100 - 365 / 1000)) ^ 2 := by norm_num
      have : (3905 / 10000 - (12 / 100) * (37 / 100 - 365 / 1000)) ^ 2 ≤
          (3905 / 10000 - (12 / 100) * (g - 365 / 1000)) ^ 2 := by nlinarith only [hg37, hdg_pos]
      linarith
    · push Not at hg37
      have hb2_ub' : b ^ 2 ≤ (3 / 4 : ℝ) * (1 - g) - a ^ 2 := by linarith
      have hmid_le : a ^ 2 + (3183 / 10000 : ℝ) ^ 2 ≤ (3 / 4 : ℝ) * (1 - g) := by
        nlinarith only [ha2_le, hg]
      have hstep2 : 4 * a ^ 2 * b ^ 2 ≤
          4 * (3183 / 10000 : ℝ) ^ 2 * ((3 / 4 : ℝ) * (1 - g) - (3183 / 10000 : ℝ) ^ 2) := by
        have h1 : 4 * a ^ 2 * b ^ 2 ≤ 4 * a ^ 2 * ((3 / 4 : ℝ) * (1 - g) - a ^ 2) := by
          nlinarith only [hb2_ub', sq_nonneg a]
        nlinarith only [h1, ha2_le, hmid_le]
      have hdg' : 3906 / 10000 - (12 / 100) * (g - 37 / 100) ≤ (1 - g) * (1 / 4 + g) := by
        have hid : (1 - g) * (1 / 4 + g) - (3906 / 10000 - (12 / 100) * (g - 37 / 100)) =
            (g - 37 / 100) * (1 / 2 - g) := by ring
        nlinarith only [hid, hg37, hg]
      have hdg_pos' : 0 ≤ 3906 / 10000 - (12 / 100) * (g - 37 / 100) := by linarith only [hg37, hg]
      have hdg2' : (3906 / 10000 - (12 / 100) * (g - 37 / 100)) ^ 2 ≤ ((1 - g) * (1 / 4 + g)) ^ 2 := by
        nlinarith only [hdg', hdg_pos']
      have hnum' : 4 * (3183 / 10000 : ℝ) ^ 2 * ((3 / 4 : ℝ) * (1 - g) - (3183 / 10000 : ℝ) ^ 2) <
          (3906 / 10000 - (12 / 100) * (g - 37 / 100)) ^ 2 := by nlinarith only [hg37, hg]
      linarith
  have hru : (3 : ℝ) / 8 * (g - 1) + (|u| ^ 2 + |v| ^ 2) / 2 ≤ 0 := by simpa [sq_abs] using hr
  have hrv : (3 : ℝ) / 8 * (g - 1) + (|v| ^ 2 + |u| ^ 2) / 2 ≤ 0 := by linarith
  have hmu := habs_min |u| |v| (abs_nonneg u) (abs_nonneg v) h613u h613v hsp_abs hru
  have hmv := habs_min |v| |u| (abs_nonneg v) (abs_nonneg u) h613v h613u (by linarith) hrv
  have hdiff : |(|u| - |v|)| ≤ 2941 / 10000 := by rw [abs_le]; constructor <;> linarith
  refine ⟨hprod, hmu, hmv, hdiff, ?_, ?_⟩
  · unfold share; rw [abs_le] at hdiff; linarith
  · unfold share; rw [abs_le] at hdiff; linarith

/-! ### Opposite-sign neighbor (`c ≤ 0` case) -/

lemma share_deficit_le_28 {g a b : ℝ} (hg0 : 0 ≤ g) (hg1 : g < 1 / 2)
    (ha0 : 3183 / 10000 ≤ a) (ha1 : a ≤ 6124 / 10000)
    (hb0 : 3183 / 10000 ≤ b) (hb1 : b ≤ 6124 / 10000)
    (hsep : 1 ≤ g ^ 2 + (a + b) ^ 2)
    (hneg : (3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2 ≤ 0) :
    share a b * (-(3 : ℝ) / 8 * (g - 1) - (a ^ 2 + b ^ 2) / 2) ≤ (28 / 100) * b ^ 2 := by
  have h12 : 4 * (-(3 : ℝ) / 8 * (g - 1) - (a ^ 2 + b ^ 2) / 2) =
      3 / 2 * (1 - g) - 2 * (a ^ 2 + b ^ 2) := by ring
  have hD0 : 0 ≤ 3 / 2 * (1 - g) - 2 * (a ^ 2 + b ^ 2) := by linarith
  have hsh_eq : share a b = 1 / 2 - 17 / 10 * (a - b) := rfl
  have hsh_nn : 0 ≤ 1 / 2 - 17 / 10 * (a - b) := by linarith
  have hRHS : (1 / 2 - 17 / 10 * (a - b)) * (3 / 2 * (1 - g) - 2 * (a ^ 2 + b ^ 2)) ≤
      112 / 100 * b ^ 2 := by
    have hd1 : 3 / 2 * (1 - g) - 2 * (a ^ 2 + b ^ 2) ≤ (1 / 2 - g) * (1 - g) - (a - b) ^ 2 := by
      nlinarith only [hsep]
    by_cases hgq : g ≤ 1 / 4
    · have hab_ge : 1 - 13 / 100 * g ≤ a + b := by
        have h1 : (1 - 13 / 100 * g) ^ 2 ≤ 1 - g ^ 2 := by nlinarith only [hg0, hgq]
        nlinarith only [h1, hsep, ha0, hb0, hgq]
      have hd_g : (1 / 2 - g) * (1 - g) - (a - b) ^ 2 ≤ 1 / 2 - 5 / 4 * g - (a - b) ^ 2 := by
        nlinarith only [hg0, hgq]
      have hD_le : 3 / 2 * (1 - g) - 2 * (a ^ 2 + b ^ 2) ≤ 1 / 2 - 5 / 4 * g - (a - b) ^ 2 :=
        hd1.trans hd_g
      by_cases hab : a ≤ b
      · set s0 := b - a
        have hs0_nn : 0 ≤ s0 := by dsimp [s0]; linarith
        have hs0_hi : s0 ≤ 2941 / 10000 := by dsimp [s0]; linarith
        have hblb : (1 - 13 / 100 * g + s0) / 2 ≤ b := by dsimp [s0]; linarith
        have hsh_s : 1 / 2 - 17 / 10 * (a - b) = 1 / 2 + 17 / 10 * s0 := by dsimp [s0]; ring
        have hD_s : 1 / 2 - 5 / 4 * g - (a - b) ^ 2 = 1 / 2 - 5 / 4 * g - s0 ^ 2 := by dsimp [s0]; ring
        rw [hsh_s] at hsh_nn ⊢; rw [hD_s] at hD_le
        have hstep1 : (1 / 2 + 17 / 10 * s0) * (3 / 2 * (1 - g) - 2 * (a ^ 2 + b ^ 2)) ≤
            (1 / 2 + 17 / 10 * s0) * (1 / 2 - 5 / 4 * g - s0 ^ 2) :=
          mul_le_mul_of_nonneg_left hD_le hsh_nn
        have hblb2 : ((1 - 13 / 100 * g + s0) / 2) ^ 2 ≤ b ^ 2 := by
          nlinarith only [hblb, hs0_nn, hgq]
        have hpoly : (1 / 2 + 17 / 10 * s0) * (1 / 2 - 5 / 4 * g - s0 ^ 2) ≤
            112 / 100 * ((1 - 13 / 100 * g + s0) / 2) ^ 2 := by
          have hg_term : 0 ≤ g * (5 / 4 * (1 / 2 + 17 / 10 * s0) - 112 / 100 * (13 / 200) * (1 + s0)) :=
            mul_nonneg hg0 (by nlinarith only [hs0_nn])
          have hs_term : 0 ≤ 3 / 100 - 29 / 100 * s0 + 78 / 100 * s0 ^ 2 := by
            nlinarith only [sq_nonneg (s0 - 29 / 156)]
          nlinarith only [hg_term, hs_term, hs0_nn, sq_nonneg g, sq_nonneg s0]
        nlinarith only [hstep1, hblb2, hpoly]
      · push Not at hab
        set s0 := a - b
        have hs0_nn : 0 ≤ s0 := by dsimp [s0]; linarith
        have hs0_hi : s0 ≤ 2941 / 10000 := by dsimp [s0]; linarith
        by_cases hs2 : s0 ≤ 2 / 10
        · have hblb : (1 - 13 / 100 * g - s0) / 2 ≤ b := by dsimp [s0]; linarith
          have hstep1 : (1 / 2 - 17 / 10 * s0) * (3 / 2 * (1 - g) - 2 * (a ^ 2 + b ^ 2)) ≤
              (1 / 2 - 17 / 10 * s0) * (1 / 2 - 5 / 4 * g - s0 ^ 2) :=
            mul_le_mul_of_nonneg_left hD_le hsh_nn
          have hblb2 : ((1 - 13 / 100 * g - s0) / 2) ^ 2 ≤ b ^ 2 := by
            nlinarith only [hblb, hs2, hgq]
          have hpoly : (1 / 2 - 17 / 10 * s0) * (1 / 2 - 5 / 4 * g - s0 ^ 2) ≤
              112 / 100 * ((1 - 13 / 100 * g - s0) / 2) ^ 2 := by
            have hg_term : 0 ≤ g * (5 / 4 * (1 / 2 - 17 / 10 * s0) - 112 / 100 * (13 / 200) * (1 - s0)) :=
              mul_nonneg hg0 (by nlinarith only [hs0_nn, hs2])
            have hs_term : 0 ≤ 3 / 100 + 29 / 100 * s0 + 78 / 100 * s0 ^ 2 - 17 / 10 * s0 ^ 3 := by
              nlinarith only [hs0_nn, hs2, sq_nonneg s0]
            nlinarith only [hg_term, hs_term, hs0_nn, hs2, sq_nonneg g]
          nlinarith only [hstep1, hblb2, hpoly]
        · push Not at hs2
          have hsh_le : 1 / 2 - 17 / 10 * s0 ≤ 16 / 100 := by linarith
          have hD_ub : 3 / 2 * (1 - g) - 2 * (a ^ 2 + b ^ 2) ≤ 1 / 2 := by
            nlinarith only [hD_le, hg0, sq_nonneg (a - b)]
          have hb2 : (3183 / 10000 : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith only [hb0]
          nlinarith only [hsh_nn, hD0, hsh_le, hD_ub, hb2]
    · push Not at hgq
      by_cases hle : a ≤ b
      · have hb2_lb : 1 - g ^ 2 ≤ 4 * b ^ 2 := by nlinarith only [ha0, hb0, hle, hsep]
        have hd_le : (1 / 2 - g) * (1 - g) - (a - b) ^ 2 ≤ (1 / 2 - g) * (1 - g) := by
          nlinarith only [sq_nonneg (a - b)]
        have hsh_le : 1 / 2 - 17 / 10 * (a - b) ≤ 1002 / 1000 := by linarith
        have h1 : (1 / 2 - 17 / 10 * (a - b)) * (3 / 2 * (1 - g) - 2 * (a ^ 2 + b ^ 2)) ≤
            1002 / 1000 * ((1 / 2 - g) * (1 - g)) := by
          nlinarith only [hsh_nn, hD0, hd1, hd_le, hsh_le]
        have h2 : 1002 / 1000 * ((1 / 2 - g) * (1 - g)) ≤ 28 / 100 * (1 - g ^ 2) := by
          nlinarith only [hgq, hg1]
        linarith
      · push Not at hle
        have hd_le : (1 / 2 - g) * (1 - g) - (a - b) ^ 2 ≤ 3 / 16 := by
          nlinarith only [hgq, hg1, sq_nonneg (a - b)]
        have hsh_le : 1 / 2 - 17 / 10 * (a - b) ≤ 1 / 2 := by linarith
        have hb2_lb : (3183 / 10000 : ℝ) ^ 2 ≤ b ^ 2 := by nlinarith only [hb0]
        nlinarith only [hsh_nn, hD0, hd1, hd_le, hsh_le, hb2_lb]
  rw [hsh_eq]; linarith

lemma edgeR_opp_sign_ge_29 {g b c : ℝ} (hg0 : 0 ≤ g)
    (hb : 0 ≤ b) (hc : 0 ≤ c) (hb1 : b ≤ 613 / 1000) (hc1 : c ≤ 613 / 1000)
    (hsep : 1 ≤ g ^ 2 + (b - c) ^ 2) :
    29 / 100 * (b ^ 2 + c ^ 2) ≤ (3 : ℝ) / 8 * (g - 1) + (b ^ 2 + c ^ 2) / 2 := by
  by_cases h1 : 1 ≤ g
  · nlinarith only [h1, sq_nonneg b, sq_nonneg c]
  · push Not at h1
    have hbc : |b - c| ≤ 613 / 1000 := by rw [abs_le]; constructor <;> linarith
    have hbc_sq : (b - c) ^ 2 ≤ (613 / 1000 : ℝ) ^ 2 := by
      nlinarith only [hbc, sq_abs (b - c), abs_nonneg (b - c)]
    have hg_lb : 79 / 100 ≤ g := by nlinarith only [hg0, hsep, hbc_sq]
    have hdiff : (1 - g) * (1 + g) ≤ (b - c) ^ 2 := by nlinarith only [hsep]
    have h1g : (3 : ℝ) / 8 * (1 - g) ≤ 21 / 100 * (b - c) ^ 2 := by nlinarith only [hg_lb, hdiff]
    nlinarith only [h1g, mul_nonneg hb hc]

/-! ### Small-box analytic proof for `DB2` (`two_sided`, strict `>` when `g < 1/2`) -/

lemma small_box_eta_lb {m s t k η1 : ℝ}
    (hm_lo : 0 ≤ m) (hm_hi : m ≤ 202 / 1000)
    (hs_lo : -(1 / 10) ≤ s) (hs_hi : s ≤ 1 / 10)
    (ht_lo : -(1 / 10) ≤ t) (ht_hi : t ≤ 1 / 10)
    (hk_lo : 151 / 100 ≤ k) (hk_hi : k ≤ 178 / 100)
    (hη_eq : η1 = m - k * (s + t)) :
    (48 / 100) * |η1| ≤
      (-(1 / 2) * η1 ^ 2 + η1 * (-k * (s + t) + (85 / 100) * s + (115 / 100) * t)) +
      (if 0 ≤ η1 then (89 / 100) * η1 else (64 / 100) * (-η1)) := by
  by_cases hη : 0 ≤ η1
  · rw [ite_eq_left hη, abs_of_nonneg hη]
    have hs1 : -(1 / 100 : ℝ) ≤ (85 / 100 - k / 2) * s := by
      have habs : |(85 / 100 - k / 2) * s| ≤ 1 / 100 := by
        rw [abs_mul]
        exact (mul_le_mul (show |85 / 100 - k / 2| ≤ 1 / 10 from
          abs_le.mpr ⟨by linarith only [hk_hi], by linarith only [hk_lo]⟩)
          (abs_le.mpr ⟨hs_lo, hs_hi⟩) (abs_nonneg s) (by norm_num)).trans (by norm_num)
      exact (abs_le.mp habs).1
    have ht1 : -(4 / 100 : ℝ) ≤ (115 / 100 - k / 2) * t := by
      have habs : |(115 / 100 - k / 2) * t| ≤ 4 / 100 := by
        rw [abs_mul]
        exact (mul_le_mul (show |115 / 100 - k / 2| ≤ 2 / 5 from
          abs_le.mpr ⟨by linarith only [hk_hi], by linarith only [hk_lo]⟩)
          (abs_le.mpr ⟨ht_lo, ht_hi⟩) (abs_nonneg t) (by norm_num)).trans (by norm_num)
      exact (abs_le.mp habs).1
    have hcf : 48 / 100 ≤ -(1 / 2) * η1 - k * (s + t) + (85 / 100) * s + (115 / 100) * t + 89 / 100 := by
      rw [hη_eq]; linarith only [hm_hi, hs1, ht1]
    exact by nlinarith only [hη, hcf]
  · push Not at hη
    rw [ite_eq_right hη.not_ge, abs_of_neg hη]
    have hs1 : -(1 / 100 : ℝ) ≤ (k / 2 - 85 / 100) * s := by
      have habs : |(k / 2 - 85 / 100) * s| ≤ 1 / 100 := by
        rw [abs_mul]
        exact (mul_le_mul (show |k / 2 - 85 / 100| ≤ 1 / 10 from
          abs_le.mpr ⟨by linarith only [hk_lo], by linarith only [hk_hi]⟩)
          (abs_le.mpr ⟨hs_lo, hs_hi⟩) (abs_nonneg s) (by norm_num)).trans (by norm_num)
      exact (abs_le.mp habs).1
    have ht1 : -(4 / 100 : ℝ) ≤ (k / 2 - 115 / 100) * t := by
      have habs : |(k / 2 - 115 / 100) * t| ≤ 4 / 100 := by
        rw [abs_mul]
        exact (mul_le_mul (show |k / 2 - 115 / 100| ≤ 2 / 5 from
          abs_le.mpr ⟨by linarith only [hk_lo], by linarith only [hk_hi]⟩)
          (abs_le.mpr ⟨ht_lo, ht_hi⟩) (abs_nonneg t) (by norm_num)).trans (by norm_num)
      exact (abs_le.mp habs).1
    have hcf : 48 / 100 ≤ (1 / 2) * η1 + k * (s + t) - (85 / 100) * s - (115 / 100) * t + 64 / 100 := by
      rw [hη_eq]; linarith only [hm_lo, hs1, ht1]
    exact by nlinarith only [hη, hcf]

private lemma leafOk_coupled_sound (two : Bool) (g0 g1 b0e c0 c1 re sLo d4Hi fac10 nu : Int)
    {g a b c h : ℝ}
    (hS : 0 < (DBCert.S : ℝ)) (hS_eq : (DBCert.S : ℝ) = 2048)
    (hg0 : (g0 : ℝ) / DBCert.S ≤ g) (hg1 : g ≤ (g1 : ℝ) / DBCert.S)
    (hb0e : (b0e : ℝ) / DBCert.S ≤ b) (hb0e_nn : 0 ≤ b0e)
    (hc0 : (c0 : ℝ) / DBCert.S ≤ c) (hc1 : c ≤ (c1 : ℝ) / DBCert.S) (hc0_nn : 0 ≤ c0) (hc1_le : c1 ≤ 1256)
    (hsep1 : 1 ≤ g ^ 2 + (a + b) ^ 2) (hskip : rr (a - c) ≤ g + h)
    (hre_le : (re : ℝ) / DBCert.S ≤ rr (a - c))
    (hsLo_le : (sLo : ℝ) / DBCert.S ≤ |a - b|) (hsLo_nn : 0 ≤ sLo)
    (hD4_nn : 0 ≤ -(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)))
    (hd0_def : d4Hi = max 0 ((1024 - g0) * (DBCert.S - g0) - sLo * sLo))
    (hfac_le : share a b ≤ (fac10 : ℝ) / (10 * DBCert.S))
    (hfac_nn : 0 ≤ (fac10 : ℝ) / (10 * DBCert.S))
    (hnu_def : nu = fac10 * d4Hi)
    (hnu_ub : share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) ≤
        (nu : ℝ) / (10 * (DBCert.S : ℝ) ^ 3))
    (hreg : re - g1 ≥ 1024)
    (hv0 : 5 * DBCert.S * (3 * DBCert.S * (re - g0 - DBCert.S) + 4 * (b0e * b0e + c0 * c0)) +
          (if two = true then 23 * DBCert.S * (re - g0 - 1024) * (b0e - c1) else 0) -
          (if two = true then 2 * nu else nu) > 0)
    (hv1 : 5 * DBCert.S * (3 * DBCert.S * (re - g1 - DBCert.S) + 4 * (b0e * b0e + c0 * c0)) +
          (if two = true then 23 * DBCert.S * (re - g1 - 1024) * (b0e - c1) else 0) -
          (if two = true then 2 * fac10 * (d4Hi - (3072 - g0 - g1) * (g1 - g0))
           else fac10 * (d4Hi - (3072 - g0 - g1) * (g1 - g0))) > 0) :
    (if two then
      share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) * 2
     else
      share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)))) <
      4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) +
        (if two then (23 / 10) * (h - 1 / 2) * (b - c) else 0) := by
  set d4_1 : Int := d4Hi - (3072 - g0 - g1) * (g1 - g0)
  have hd_aff : -(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)) ≤
      ((d4Hi : ℝ) - (3072 - (g0 : ℝ) - (g1 : ℝ)) * ((g - (g0 : ℝ) / DBCert.S) * DBCert.S)) /
        (DBCert.S : ℝ) ^ 2 := by
    have hd_alg : -(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)) ≤
        (1 / 2 - g) * (1 - g) - (a - b) ^ 2 := by nlinarith only [hsep1]
    have hs_nn0 : ((0 : Int) : ℝ) ≤ (sLo : ℝ) := by exact_mod_cast hsLo_nn
    push_cast at hs_nn0
    have hs_sq : ((sLo : ℝ) / DBCert.S) ^ 2 ≤ (a - b) ^ 2 := by
      nlinarith only [div_nonneg hs_nn0 hS.le, hsLo_le, sq_abs (a - b)]
    have hd0_le : (((1024 - g0) * (DBCert.S - g0) - sLo * sLo : Int) : ℝ) ≤ (d4Hi : ℝ) := by
      rw [hd0_def]; exact_mod_cast le_max_right (0 : Int) ((1024 - g0) * (DBCert.S - g0) - sLo * sLo)
    have hconv : (1 / 2 - g) * (1 - g) ≤ (1 / 2 - (g0 : ℝ) / DBCert.S) * (1 - (g0 : ℝ) / DBCert.S) -
        (3 / 2 - (g0 : ℝ) / DBCert.S - (g1 : ℝ) / DBCert.S) * (g - (g0 : ℝ) / DBCert.S) := by
      nlinarith only [hg0, hg1]
    have hnum_eq : ((1024 - (g0 : ℝ)) * (2048 - (g0 : ℝ)) - (sLo : ℝ) * (sLo : ℝ)) / 2048 ^ 2 =
        (1 / 2 - (g0 : ℝ) / 2048) * (1 - (g0 : ℝ) / 2048) - ((sLo : ℝ) / 2048) ^ 2 := by ring
    have hsub_eq : ((d4Hi : ℝ) - (3072 - (g0 : ℝ) - (g1 : ℝ)) * ((g - (g0 : ℝ) / 2048) * 2048)) / 2048 ^ 2 =
        (d4Hi : ℝ) / 2048 ^ 2 - (3 / 2 - (g0 : ℝ) / 2048 - (g1 : ℝ) / 2048) * (g - (g0 : ℝ) / 2048) := by ring
    have hd0_div : (1 / 2 - (g0 : ℝ) / 2048) * (1 - (g0 : ℝ) / 2048) - ((sLo : ℝ) / 2048) ^ 2 ≤
        (d4Hi : ℝ) / 2048 ^ 2 := by
      push_cast at hd0_le; rw [hS_eq] at hd0_le
      have := div_le_div_of_nonneg_right hd0_le (show (0 : ℝ) ≤ 2048 ^ 2 by norm_num)
      linarith only [this, hnum_eq]
    rw [hS_eq] at hs_sq hconv ⊢
    linarith only [hd_alg, hs_sq, hconv, hd0_div, hsub_eq]
  have hreg_h : (re : ℝ) / DBCert.S - g ≤ h := by linarith only [hre_le, hg1, hskip]
  have hre_g_nn : 0 ≤ (re : ℝ) / DBCert.S - g - 1 / 2 := by
    have hre_r : (1024 : ℝ) ≤ (re : ℝ) - g1 := by exact_mod_cast hreg
    rw [hS_eq] at hg1 ⊢; linarith only [hre_r, hg1]
  have hb2 : ((b0e : ℝ) / DBCert.S) ^ 2 ≤ b ^ 2 := by
    have hnn : ((0 : Int) : ℝ) ≤ (b0e : ℝ) := by exact_mod_cast hb0e_nn
    push_cast at hnn; nlinarith only [hb0e, div_nonneg hnn hS.le]
  have hc2 : ((c0 : ℝ) / DBCert.S) ^ 2 ≤ c ^ 2 := by
    have hnn : ((0 : Int) : ℝ) ≤ (c0 : ℝ) := by exact_mod_cast hc0_nn
    push_cast at hnn; nlinarith only [hc0, div_nonneg hnn hS.le]
  have hbc_lb : -(62 / 100 : ℝ) ≤ b - c := by
    have hb_nn : 0 ≤ b := by
      have hnn : ((0 : Int) : ℝ) ≤ (b0e : ℝ) := by exact_mod_cast hb0e_nn
      push_cast at hnn; exact (div_nonneg hnn hS.le).trans hb0e
    have hc_ub : c ≤ 62 / 100 := by
      have hc_r : (c1 : ℝ) ≤ 1256 := by exact_mod_cast hc1_le
      rw [hS_eq] at hc1; linarith only [hc1, hc_r]
    linarith only [hb_nn, hc_ub]
  have h0_le : 0 ≤ g * DBCert.S - (g0 : ℝ) := by
    linarith only [(div_le_iff₀ hS).mp hg0]
  have h1_le : 0 ≤ (g1 : ℝ) - g * DBCert.S := by
    linarith only [(le_div_iff₀ hS).mp hg1]
  have hden_pos : (0 : ℝ) < 10 * (DBCert.S : ℝ) ^ 3 := by rw [hS_eq]; norm_num
  have hlt_aff : ∀ (A0 B0 A1 B1 : ℝ), A0 < B0 → A1 < B1 →
      ∀ t : ℝ, 0 ≤ t → t ≤ 1 → (1 - t) * A0 + t * A1 < (1 - t) * B0 + t * B1 := by
    intro A0 B0 A1 B1 hA hB t ht0 ht1
    by_cases ht : t = 0
    · subst ht; simpa using hA
    · have htp : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
      nlinarith only [hA, hB, ht0, ht1, htp]
  by_cases h01 : (g1 : ℝ) = (g0 : ℝ)
  · have hgg : g * DBCert.S = (g0 : ℝ) := by linarith only [h0_le, h1_le, h01]
    have hg_eq : g = (g0 : ℝ) / DBCert.S := by rw [← hgg]; field_simp [hS.ne']
    rw [hg_eq] at hreg_h hre_g_nn
    cases two
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hv0 ⊢
      have hv0R : (nu : ℝ) < 5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) := by
        have h' : ((0 : Int) : ℝ) < ((5 * DBCert.S * (3 * DBCert.S * (re - g0 - DBCert.S) +
            4 * (b0e * b0e + c0 * c0)) - nu : Int) : ℝ) := by exact_mod_cast hv0
        push_cast at h'; linarith only [h']
      have hdiv := div_lt_div_of_pos_right hv0R hden_pos
      have hrew : (5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0))) / (10 * (DBCert.S : ℝ) ^ 3) =
          (3 / 2) * ((re : ℝ) / DBCert.S - (g0 : ℝ) / DBCert.S - 1) +
          2 * (((b0e : ℝ) / DBCert.S) ^ 2 + ((c0 : ℝ) / DBCert.S) ^ 2) := by rw [hS_eq]; ring
      linarith only [hnu_ub, hdiv, hrew, hreg_h, hb2, hc2]
    · simp only [↓reduceIte] at hv0 ⊢
      have hv0R : 2 * (nu : ℝ) < 5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) +
          23 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - 1024) * ((b0e : ℝ) - c1) := by
        have h' : ((0 : Int) : ℝ) < ((5 * DBCert.S * (3 * DBCert.S * (re - g0 - DBCert.S) +
            4 * (b0e * b0e + c0 * c0)) + 23 * DBCert.S * (re - g0 - 1024) * (b0e - c1) - 2 * nu : Int) : ℝ) := by
          exact_mod_cast hv0
        push_cast at h'; linarith only [h']
      have hdiv := div_lt_div_of_pos_right hv0R hden_pos
      have hrew : (5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) +
          23 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - 1024) * ((b0e : ℝ) - c1)) / (10 * (DBCert.S : ℝ) ^ 3) =
          (3 / 2) * ((re : ℝ) / DBCert.S - (g0 : ℝ) / DBCert.S - 1) +
          2 * (((b0e : ℝ) / DBCert.S) ^ 2 + ((c0 : ℝ) / DBCert.S) ^ 2) +
          (23 / 10) * ((re : ℝ) / DBCert.S - (g0 : ℝ) / DBCert.S - 1 / 2) *
            ((b0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S) := by rw [hS_eq]; ring
      have hslope : 0 ≤ (3 / 2 : ℝ) + (23 / 10) * (b - c) := by linarith only [hbc_lb]
      have hterm1 := mul_le_mul_of_nonneg_left (show (b0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S ≤ b - c by
        linarith only [hb0e, hc1]) hre_g_nn
      have hterm2 := mul_le_mul_of_nonneg_left hreg_h hslope
      have hnu2 : share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) * 2 ≤
          2 * (nu : ℝ) / (10 * (DBCert.S : ℝ) ^ 3) := by
        have hrew2 : 2 * ((nu : ℝ) / (10 * (DBCert.S : ℝ) ^ 3)) = 2 * (nu : ℝ) / (10 * (DBCert.S : ℝ) ^ 3) := by ring
        linarith only [hnu_ub, hrew2]
      have hlin_eq : (3 / 2 : ℝ) * ((re : ℝ) / DBCert.S - (g0 : ℝ) / DBCert.S - 1) +
          (23 / 10) * ((re : ℝ) / DBCert.S - (g0 : ℝ) / DBCert.S - 1 / 2) * (b - c) =
          ((3 / 2) + (23 / 10) * (b - c)) * ((re : ℝ) / DBCert.S - (g0 : ℝ) / DBCert.S) -
            (3 / 2 + (23 / 20) * (b - c)) := by ring
      have hlin_eq2 : (3 / 2 : ℝ) * (h - 1) + (23 / 10) * (h - 1 / 2) * (b - c) =
          ((3 / 2) + (23 / 10) * (b - c)) * h - (3 / 2 + (23 / 20) * (b - c)) := by ring
      linarith only [hnu2, hdiv, hrew, hb2, hc2, hterm1, hterm2, hlin_eq, hlin_eq2]
  · set t : ℝ := (g * DBCert.S - (g0 : ℝ)) / ((g1 : ℝ) - (g0 : ℝ))
    have hg_pos : 0 < (g1 : ℝ) - (g0 : ℝ) :=
      lt_of_le_of_ne (by linarith only [h0_le, h1_le]) (sub_ne_zero.mpr h01).symm
    have ht0 : 0 ≤ t := div_nonneg h0_le hg_pos.le
    have ht1 : t ≤ 1 := by dsimp [t]; rw [div_le_one hg_pos]; linarith only [h0_le, h1_le]
    have hg_interp : g * DBCert.S = (1 - t) * (g0 : ℝ) + t * (g1 : ℝ) := by
      dsimp [t]; field_simp [hg_pos.ne']; ring
    have hdt : (d4Hi : ℝ) - (3072 - (g0 : ℝ) - (g1 : ℝ)) * ((g - (g0 : ℝ) / DBCert.S) * DBCert.S) =
        (1 - t) * (d4Hi : ℝ) + t * (d4_1 : ℝ) := by
      dsimp [d4_1]; push_cast
      rw [show (g - (g0 : ℝ) / DBCert.S) * DBCert.S = g * DBCert.S - g0 by field_simp [hS.ne'], hg_interp]; ring
    have hsh_g := mul_le_mul hfac_le hd_aff hD4_nn hfac_nn
    have hsh_rew : (fac10 : ℝ) / (10 * DBCert.S) *
        (((d4Hi : ℝ) - (3072 - (g0 : ℝ) - (g1 : ℝ)) * ((g - (g0 : ℝ) / DBCert.S) * DBCert.S)) /
          (DBCert.S : ℝ) ^ 2) =
        ((fac10 : ℝ) * ((1 - t) * (d4Hi : ℝ) + t * (d4_1 : ℝ))) / (10 * (DBCert.S : ℝ) ^ 3) := by
      rw [hdt]; ring
    rw [hsh_rew] at hsh_g
    cases two
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hv0 hv1 ⊢
      have hv0R : (nu : ℝ) < 5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) := by
        have h' : ((0 : Int) : ℝ) < ((5 * DBCert.S * (3 * DBCert.S * (re - g0 - DBCert.S) +
            4 * (b0e * b0e + c0 * c0)) - nu : Int) : ℝ) := by exact_mod_cast hv0
        push_cast at h'; linarith only [h']
      have hv1R : (fac10 : ℝ) * (d4_1 : ℝ) < 5 * (DBCert.S : ℝ) *
          (3 * (DBCert.S : ℝ) * ((re : ℝ) - g1 - DBCert.S) + 4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) := by
        have h' : ((0 : Int) : ℝ) < ((5 * DBCert.S * (3 * DBCert.S * (re - g1 - DBCert.S) +
            4 * (b0e * b0e + c0 * c0)) - fac10 * d4_1 : Int) : ℝ) := by exact_mod_cast hv1
        push_cast at h'; linarith only [h']
      have hc := hlt_aff _ _ _ _ hv0R hv1R t ht0 ht1
      have hL : (1 - t) * (nu : ℝ) + t * ((fac10 : ℝ) * (d4_1 : ℝ)) =
          (fac10 : ℝ) * ((1 - t) * (d4Hi : ℝ) + t * (d4_1 : ℝ)) := by rw [hnu_def]; push_cast; ring
      have hR : (1 - t) * (5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0))) +
          t * (5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g1 - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0))) =
          5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g * DBCert.S - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) := by rw [hg_interp]; ring
      rw [hL, hR] at hc
      have hdiv := div_lt_div_of_pos_right hc hden_pos
      have hrew : (5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g * DBCert.S - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0))) / (10 * (DBCert.S : ℝ) ^ 3) =
          (3 / 2) * ((re : ℝ) / DBCert.S - g - 1) + 2 * (((b0e : ℝ) / DBCert.S) ^ 2 + ((c0 : ℝ) / DBCert.S) ^ 2) := by
        rw [hS_eq]; ring
      rw [hrew] at hdiv; linarith only [hsh_g, hdiv, hreg_h, hb2, hc2]
    · simp only [↓reduceIte] at hv0 hv1 ⊢
      have hv0R : 2 * (nu : ℝ) < 5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) +
          23 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - 1024) * ((b0e : ℝ) - c1) := by
        have h' : ((0 : Int) : ℝ) < ((5 * DBCert.S * (3 * DBCert.S * (re - g0 - DBCert.S) +
            4 * (b0e * b0e + c0 * c0)) + 23 * DBCert.S * (re - g0 - 1024) * (b0e - c1) - 2 * nu : Int) : ℝ) := by
          exact_mod_cast hv0
        push_cast at h'; linarith only [h']
      have hv1R : 2 * ((fac10 : ℝ) * (d4_1 : ℝ)) < 5 * (DBCert.S : ℝ) *
          (3 * (DBCert.S : ℝ) * ((re : ℝ) - g1 - DBCert.S) + 4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) +
          23 * (DBCert.S : ℝ) * ((re : ℝ) - g1 - 1024) * ((b0e : ℝ) - c1) := by
        have h' : ((0 : Int) : ℝ) < ((5 * DBCert.S * (3 * DBCert.S * (re - g1 - DBCert.S) +
            4 * (b0e * b0e + c0 * c0)) + 23 * DBCert.S * (re - g1 - 1024) * (b0e - c1) -
            2 * fac10 * d4_1 : Int) : ℝ) := by exact_mod_cast hv1
        push_cast at h'; linarith only [h']
      have hc := hlt_aff _ _ _ _ hv0R hv1R t ht0 ht1
      have hL : (1 - t) * (2 * (nu : ℝ)) + t * (2 * ((fac10 : ℝ) * (d4_1 : ℝ))) =
          2 * ((fac10 : ℝ) * ((1 - t) * (d4Hi : ℝ) + t * (d4_1 : ℝ))) := by rw [hnu_def]; push_cast; ring
      have hR : (1 - t) * (5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - DBCert.S) +
            4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) +
            23 * (DBCert.S : ℝ) * ((re : ℝ) - g0 - 1024) * ((b0e : ℝ) - c1)) +
          t * (5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g1 - DBCert.S) +
            4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) +
            23 * (DBCert.S : ℝ) * ((re : ℝ) - g1 - 1024) * ((b0e : ℝ) - c1)) =
          5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g * DBCert.S - DBCert.S) +
            4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) +
          23 * (DBCert.S : ℝ) * ((re : ℝ) - g * DBCert.S - 1024) * ((b0e : ℝ) - c1) := by
        rw [hg_interp]; ring
      rw [hL, hR] at hc
      have hdiv := div_lt_div_of_pos_right hc hden_pos
      have hrew : (5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((re : ℝ) - g * DBCert.S - DBCert.S) +
            4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) +
          23 * (DBCert.S : ℝ) * ((re : ℝ) - g * DBCert.S - 1024) * ((b0e : ℝ) - c1)) /
          (10 * (DBCert.S : ℝ) ^ 3) =
          (3 / 2) * ((re : ℝ) / DBCert.S - g - 1) +
          2 * (((b0e : ℝ) / DBCert.S) ^ 2 + ((c0 : ℝ) / DBCert.S) ^ 2) +
          (23 / 10) * ((re : ℝ) / DBCert.S - g - 1 / 2) * ((b0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S) := by
        rw [hS_eq]; ring
      rw [hrew] at hdiv
      have hslope : 0 ≤ (3 / 2 : ℝ) + (23 / 10) * (b - c) := by linarith only [hbc_lb]
      have hterm1 := mul_le_mul_of_nonneg_left (show (b0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S ≤ b - c by
        linarith only [hb0e, hc1]) hre_g_nn
      have hterm2 := mul_le_mul_of_nonneg_left hreg_h hslope
      have hsh2 : share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) * 2 ≤
          2 * ((fac10 : ℝ) * ((1 - t) * (d4Hi : ℝ) + t * (d4_1 : ℝ))) / (10 * (DBCert.S : ℝ) ^ 3) := by
        have hrew2 : 2 * (((fac10 : ℝ) * ((1 - t) * (d4Hi : ℝ) + t * (d4_1 : ℝ))) / (10 * (DBCert.S : ℝ) ^ 3)) =
            2 * ((fac10 : ℝ) * ((1 - t) * (d4Hi : ℝ) + t * (d4_1 : ℝ))) / (10 * (DBCert.S : ℝ) ^ 3) := by ring
        linarith only [hsh_g, hrew2]
      have hlin_eq : (3 / 2 : ℝ) * ((re : ℝ) / DBCert.S - g - 1) +
          (23 / 10) * ((re : ℝ) / DBCert.S - g - 1 / 2) * (b - c) =
          ((3 / 2) + (23 / 10) * (b - c)) * ((re : ℝ) / DBCert.S - g) -
            (3 / 2 + (23 / 20) * (b - c)) := by ring
      have hlin_eq2 : (3 / 2 : ℝ) * (h - 1) + (23 / 10) * (h - 1 / 2) * (b - c) =
          ((3 / 2) + (23 / 10) * (b - c)) * h - (3 / 2 + (23 / 20) * (b - c)) := by ring
      linarith only [hsh2, hdiv, hb2, hc2, hterm1, hterm2, hlin_eq, hlin_eq2]

private lemma quad_nonneg {a b c s t : ℝ} (ha : 0 < a) (hd : b ^ 2 ≤ 4 * a * c) :
    0 ≤ a * s ^ 2 + b * s * t + c * t ^ 2 := by
  have h1 : 0 ≤ (2 * a * s + b * t) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (4 * a * c - b ^ 2) * t ^ 2 := mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _)
  have hid : 4 * a * (a * s ^ 2 + b * s * t + c * t ^ 2) =
      (2 * a * s + b * t) ^ 2 + (4 * a * c - b ^ 2) * t ^ 2 := by ring
  nlinarith only [h1, h2, hid, ha]

lemma small_box_core {u v s t e k m p η1 : ℝ}
    (hu0 : 0 ≤ u) (hu1 : u ≤ 101 / 1000) (hv0 : 0 ≤ v) (hv1 : v ≤ 101 / 1000)
    (hs_lo : -(1 / 10) ≤ s) (hs_hi : s ≤ 1 / 10)
    (he_eq : e = s + t) (he_le : |e| ≤ 1 / 5)
    (hk_lo : 151 / 100 ≤ k) (hk_hi : k ≤ 178 / 100)
    (hm_def : m = u + v) (hp_def : p = v - u) (hη_def : η1 = m - k * e)
    (hvu : -(506 / 1000) * e ^ 2 ≤ v - u)
    (hp_lo : 249 / 1000 ≤ 1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s)
    (hp_hi : 1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s ≤ 711 / 1000) :
    (1 / 100) * (s ^ 2 + t ^ 2) + (30 / 100) * |η1| ≤
      (s ^ 2 + t ^ 2 - (1 / 2) * k ^ 2 * e ^ 2 + k * e * ((85 / 100) * s + (115 / 100) * t)) +
      (p * (1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s)) +
      ((17 / 5) * s * (u ^ 2 - s ^ 2)) + (48 / 100) * |η1| := by
  have hconc : ∀ c2 b d : ℝ, 0 ≤ c2 →
      0 ≤ -c2 * (151 / 100 : ℝ) ^ 2 + b * (151 / 100) + d →
      0 ≤ -c2 * (178 / 100 : ℝ) ^ 2 + b * (178 / 100) + d →
      0 ≤ -c2 * k ^ 2 + b * k + d := by
    intro c2 b d hc2 hL hR
    have hid : (27 / 100 : ℝ) * (-c2 * k ^ 2 + b * k + d) =
        (178 / 100 - k) * (-c2 * (151 / 100) ^ 2 + b * (151 / 100) + d) +
        (k - 151 / 100) * (-c2 * (178 / 100) ^ 2 + b * (178 / 100) + d) +
        (27 / 100) * c2 * (178 / 100 - k) * (k - 151 / 100) := by ring
    have ht1 : 0 ≤ (178 / 100 - k) * (-c2 * (151 / 100) ^ 2 + b * (151 / 100) + d) :=
      mul_nonneg (sub_nonneg.mpr hk_hi) hL
    have ht2 : 0 ≤ (k - 151 / 100) * (-c2 * (178 / 100) ^ 2 + b * (178 / 100) + d) :=
      mul_nonneg (sub_nonneg.mpr hk_lo) hR
    have ht3 : 0 ≤ (27 / 100 : ℝ) * c2 * (178 / 100 - k) * (k - 151 / 100) :=
      mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hc2) (sub_nonneg.mpr hk_hi)) (sub_nonneg.mpr hk_lo)
    linarith only [hid, ht1, ht2, ht3]
  have hp_term : -(37 / 100) * e ^ 2 ≤ p * (1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s) := by
    by_cases hp0 : 0 ≤ p
    · nlinarith only [hp0, hp_lo, sq_nonneg e]
    · nlinarith only [hp0, hp_hi, hvu, hp_def]
  by_cases hsp : 0 ≤ s
  · have hsu : -(34 / 100) * s ^ 2 ≤ (17 / 5) * s * (u ^ 2 - s ^ 2) := by
      nlinarith only [hsp, hs_hi, sq_nonneg u, sq_nonneg s]
    have hQ : 0 ≤ -(1 / 2) * e ^ 2 * k ^ 2 + (e * ((85 / 100) * s + (115 / 100) * t)) * k +
        ((65 / 100) * s ^ 2 + (99 / 100) * t ^ 2 - (37 / 100) * e ^ 2) := by
      rw [show -(1 / 2 : ℝ) * e ^ 2 * k ^ 2 = -((1 / 2) * e ^ 2) * k ^ 2 by ring]
      refine hconc ((1 / 2) * e ^ 2) _ _ (mul_nonneg (by norm_num) (sq_nonneg e)) ?_ ?_
      · rw [he_eq]
        have hid : -((1 / 2 : ℝ) * (s + t) ^ 2) * (151 / 100) ^ 2 +
            (s + t) * (85 / 100 * s + 115 / 100 * t) * (151 / 100) +
            (65 / 100 * s ^ 2 + 99 / 100 * t ^ 2 - 37 / 100 * (s + t) ^ 2) =
            (42345 / 100000) * s ^ 2 + (121645 / 100000) * t ^ 2 - (1 / 10000) * s * t := by ring
        rw [hid]
        have hsq : 0 ≤ (1 / 20000 : ℝ) * (s - t) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        linarith only [hsq, sq_nonneg s, sq_nonneg t]
      · rw [he_eq]
        have hid : -((1 / 2 : ℝ) * (s + t) ^ 2) * (178 / 100) ^ 2 +
            (s + t) * (85 / 100 * s + 115 / 100 * t) * (178 / 100) +
            (65 / 100 * s ^ 2 + 99 / 100 * t ^ 2 - 37 / 100 * (s + t) ^ 2) =
            (2 / 10) * (s - 871 / 1000 * t) ^ 2 + (88 / 10000) * s ^ 2 +
            (10828 / 10000 - 2 / 10 * (871 / 1000) ^ 2) * t ^ 2 := by ring
        rw [hid]
        have h1 : 0 ≤ (2 / 10 : ℝ) * (s - 871 / 1000 * t) ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        have h2 : 0 ≤ (88 / 10000 : ℝ) * s ^ 2 := mul_nonneg (by norm_num) (sq_nonneg _)
        have h3 : 0 ≤ (10828 / 10000 - 2 / 10 * (871 / 1000) ^ 2 : ℝ) * t ^ 2 :=
          mul_nonneg (by norm_num) (sq_nonneg _)
        linarith only [h1, h2, h3]
    nlinarith only [hsu, hQ, hp_term, abs_nonneg η1]
  · push Not at hsp
    have hsu : -(34 / 100) * u ^ 2 ≤ (17 / 5) * s * (u ^ 2 - s ^ 2) := by
      nlinarith only [hsp, hs_lo, sq_nonneg u, sq_nonneg s]
    have hu_id : u = (k * e - p + η1) / 2 := by linarith only [hm_def, hp_def, hη_def]
    have hu_sq_bnd : u ^ 2 ≤ (k * e) ^ 2 / 4 + (1 / 2) * |p| * (k * |e| + |p| / 2) +
        (1 / 2) * |η1| * (k * |e| + |p| + |η1| / 2) := by
      have hke_abs : |k * e| = k * |e| := by rw [abs_mul, abs_of_pos (by linarith only [hk_lo] : 0 < k)]
      have h1 : (k * e - p + η1) ^ 2 =
          (k * e) ^ 2 + (-2 * k * e * p + p ^ 2) + (2 * (k * e - p) * η1 + η1 ^ 2) := by ring
      have h2 : -2 * k * e * p ≤ 2 * (k * |e|) * |p| := by
        have := le_abs_self (-2 * k * e * p)
        rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
          abs_of_pos (by linarith only [hk_lo] : 0 < k)] at this
        linarith only [this]
      have h3 : 2 * (k * e - p) * η1 ≤ 2 * (k * |e| + |p|) * |η1| := by
        have := le_abs_self (2 * (k * e - p) * η1)
        have h4 : |k * e - p| ≤ k * |e| + |p| := (abs_sub _ _).trans (by rw [hke_abs])
        rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at this
        nlinarith only [this, h4, abs_nonneg η1]
      have h5 : (k * e - p + η1) ^ 2 = 4 * u ^ 2 := by rw [hu_id]; ring
      nlinarith only [h1, h2, h3, h5, sq_abs p, sq_abs η1]
    have hm_hi : m ≤ 202 / 1000 := by linarith only [hm_def, hu1, hv1]
    have hm_lo : 0 ≤ m := by linarith only [hm_def, hu0, hv0]
    have hke_le : k * |e| ≤ 356 / 1000 := by nlinarith only [hk_hi, he_le, abs_nonneg e]
    have hp_abs_le : |p| ≤ 101 / 1000 := abs_le.mpr ⟨by linarith only [hp_def, hu1, hv0], by linarith only [hp_def, hu0, hv1]⟩
    have hη_abs_le : |η1| ≤ 558 / 1000 := by
      rw [hη_def]
      calc |m - k * e| ≤ |m| + |k * e| := abs_sub _ _
        _ = m + k * |e| := by rw [abs_of_nonneg hm_lo, abs_mul, abs_of_pos (by linarith only [hk_lo] : 0 < k)]
        _ ≤ 202 / 1000 + 356 / 1000 := add_le_add hm_hi hke_le
        _ = 558 / 1000 := by norm_num
    have hη_part : (34 / 100) * ((1 / 2) * |η1| * (k * |e| + |p| + |η1| / 2)) ≤ (18 / 100) * |η1| := by
      nlinarith only [hke_le, hp_abs_le, hη_abs_le, abs_nonneg η1]
    have hp_comb : -(40 / 100) * e ^ 2 ≤
        p * (1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s) -
        (34 / 100) * ((1 / 2) * |p| * (k * |e| + |p| / 2)) := by
      by_cases hp0 : 0 ≤ p
      · rw [abs_of_nonneg hp0]
        have hcf : 0 ≤ (1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s) -
            (17 / 100) * (k * |e| + p / 2) := by
          linarith only [hp_lo, (abs_le.mp hp_abs_le).2, hke_le]
        have hprod : 0 ≤ p * ((1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s) -
            (17 / 100) * (k * |e| + p / 2)) := mul_nonneg hp0 hcf
        linarith only [hprod, sq_nonneg e]
      · push Not at hp0; rw [abs_of_neg hp0]
        have hp_neg_le : -p ≤ 21 / 1000 := by
          have : e ^ 2 ≤ 1 / 25 := by nlinarith only [he_le, sq_abs e, abs_nonneg e]
          linarith only [hp_def, hvu, this]
        have hcf : (1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s) +
            (17 / 100) * (k * |e| + (-p) / 2) ≤ 79 / 100 := by
          linarith only [hp_hi, hke_le, hp_neg_le]
        have hmul := mul_le_mul_of_nonneg_left hcf (by linarith only [hp0] : 0 ≤ -p)
        have hrew : -p * (79 / 100) ≤ (40 / 100) * e ^ 2 := by
          have : -p ≤ (506 / 1000) * e ^ 2 := by linarith only [hp_def, hvu]
          linarith only [this, sq_nonneg e]
        linarith only [hmul, hrew]
    have hQ_comb : 0 ≤ (17 / 5) * s * (u ^ 2 - s ^ 2) +
        (34 / 100) * ((1 / 2) * |p| * (k * |e| + |p| / 2)) + (18 / 100) * |η1| +
        ((99 / 100) * s ^ 2 + (99 / 100) * t ^ 2 - (40 / 100) * e ^ 2) +
        (-(1 / 2) * k ^ 2 * e ^ 2 + k * e * ((85 / 100) * s + (115 / 100) * t)) := by
      by_cases hs5 : -(1 / 20 : ℝ) ≤ s
      · have hsu' : -(17 / 100) * u ^ 2 ≤ (17 / 5) * s * (u ^ 2 - s ^ 2) := by
          nlinarith only [hsp, hs5, sq_nonneg u, sq_nonneg s]
        have hQ : 0 ≤ -(5425 / 10000) * e ^ 2 * k ^ 2 + (e * ((85 / 100) * s + (115 / 100) * t)) * k +
            ((99 / 100) * s ^ 2 + (99 / 100) * t ^ 2 - (40 / 100) * e ^ 2) := by
          rw [show -(5425 / 10000 : ℝ) * e ^ 2 * k ^ 2 = -((5425 / 10000) * e ^ 2) * k ^ 2 by ring]
          refine hconc ((5425 / 10000) * e ^ 2) _ _ (mul_nonneg (by norm_num) (sq_nonneg e)) ?_ ?_
          · rw [he_eq]
            have hid : -((5425 / 10000 : ℝ) * (s + t) ^ 2) * (151 / 100) ^ 2 +
                (s + t) * (85 / 100 * s + 115 / 100 * t) * (151 / 100) +
                (99 / 100 * s ^ 2 + 99 / 100 * t ^ 2 - 40 / 100 * (s + t) ^ 2) =
                (2546183 / 4000000) * s ^ 2 + (-(507817 / 2000000)) * s * t +
                (4358183 / 4000000) * t ^ 2 := by ring
            rw [hid]; exact quad_nonneg (by norm_num) (by norm_num)
          · rw [he_eq]
            have hid : -((5425 / 10000 : ℝ) * (s + t) ^ 2) * (178 / 100) ^ 2 +
                (s + t) * (85 / 100 * s + 115 / 100 * t) * (178 / 100) +
                (99 / 100 * s ^ 2 + 99 / 100 * t ^ 2 - 40 / 100 * (s + t) ^ 2) =
                (384143 / 1000000) * s ^ 2 + (-(338857 / 500000)) * s * t +
                (918143 / 1000000) * t ^ 2 := by ring
            rw [hid]; exact quad_nonneg (by norm_num) (by norm_num)
        have hdrop : -(17 / 100 : ℝ) * ((k * e) ^ 2 / 4) -
            (17 / 100) * ((1 / 2) * |p| * (k * |e| + |p| / 2)) - (18 / 100) * |η1| ≤
            (17 / 5) * s * (u ^ 2 - s ^ 2) := by
          linarith only [hsu', hu_sq_bnd, hη_part, abs_nonneg η1]
        have hnn_p : 0 ≤ (17 / 100 : ℝ) * ((1 / 2) * |p| * (k * |e| + |p| / 2)) := by
          exact mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by norm_num) (abs_nonneg p))
            (add_nonneg (mul_nonneg (by linarith only [hk_lo]) (abs_nonneg e)) (by linarith only [abs_nonneg p])))
        linarith only [hdrop, hQ, hnn_p]
      · push Not at hs5
        have hsu' : -(34 / 100) * u ^ 2 + (17 / 100) * s ^ 2 ≤ (17 / 5) * s * (u ^ 2 - s ^ 2) := by
          nlinarith only [hs5, hs_lo, sq_nonneg u, sq_nonneg s]
        have hQ : 0 ≤ -(585 / 1000) * e ^ 2 * k ^ 2 + (e * ((85 / 100) * s + (115 / 100) * t)) * k +
            ((116 / 100) * s ^ 2 + (99 / 100) * t ^ 2 - (40 / 100) * e ^ 2) := by
          rw [show -(585 / 1000 : ℝ) * e ^ 2 * k ^ 2 = -((585 / 1000) * e ^ 2) * k ^ 2 by ring]
          refine hconc ((585 / 1000) * e ^ 2) _ _ (mul_nonneg (by norm_num) (sq_nonneg e)) ?_ ?_
          · rw [he_eq]
            have hid : -((585 / 1000 : ℝ) * (s + t) ^ 2) * (151 / 100) ^ 2 +
                (s + t) * (85 / 100 * s + 115 / 100 * t) * (151 / 100) +
                (116 / 100 * s ^ 2 + 99 / 100 * t ^ 2 - 40 / 100 * (s + t) ^ 2) =
                (1419283 / 2000000) * s ^ 2 + (-(447717 / 1000000)) * s * t +
                (1985283 / 2000000) * t ^ 2 := by ring
            rw [hid]; exact quad_nonneg (by norm_num) (by norm_num)
          · rw [he_eq]
            have hid : -((585 / 1000 : ℝ) * (s + t) ^ 2) * (178 / 100) ^ 2 +
                (s + t) * (85 / 100 * s + 115 / 100 * t) * (178 / 100) +
                (116 / 100 * s ^ 2 + 99 / 100 * t ^ 2 - 40 / 100 * (s + t) ^ 2) =
                (209743 / 500000) * s ^ 2 + (-(236757 / 250000)) * s * t +
                (391743 / 500000) * t ^ 2 := by ring
            rw [hid]; exact quad_nonneg (by norm_num) (by norm_num)
        linarith only [hsu', hu_sq_bnd, hη_part, hQ]
    linarith only [hQ_comb, hp_comb, abs_nonneg η1]

lemma small_box_two_sided {g a b c h : ℝ}
    (hg0 : 819 / 2048 ≤ g) (hg1 : g ≤ 1 / 2)
    (ha0 : 0 ≤ a) (hb0 : 0 ≤ b) (_hc0 : 0 ≤ c)
    (hs : |a - b| ≤ 204 / 2048) (ht : |b - c| ≤ 204 / 2048)
    (hh0 : 1 / 2 ≤ h) (hh1 : h ≤ 1229 / 2048)
    (hsep1 : 1 ≤ g ^ 2 + (a + b) ^ 2)
    (hsep2 : rr h ≤ b + c)
    (hskip : rr (a - c) ≤ g + h) :
    if g < 1 / 2 then
      0 < 4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) +
          (23 / 10) * (h - 1 / 2) * (b - c) -
          2 * share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)))
    else
      0 ≤ 4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) +
          (23 / 10) * (h - 1 / 2) * (b - c) -
          2 * share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) := by
  set u := 1 / 2 - g
  set v := h - 1 / 2
  set s := a - b
  set t := b - c
  set e := a - c
  set X := rr g
  set Y := rr h
  have hu0 : 0 ≤ u := by dsimp [u]; linarith
  have hu1 : u ≤ 101 / 1000 := by dsimp [u]; linarith
  have hv0 : 0 ≤ v := by dsimp [v]; linarith
  have hv1 : v ≤ 101 / 1000 := by dsimp [v]; linarith
  have hs_le : |s| ≤ 1 / 10 := hs.trans (by norm_num)
  have ht_le : |t| ≤ 1 / 10 := ht.trans (by norm_num)
  have hs_lo : -(1 / 10) ≤ s := (abs_le.mp hs_le).1
  have hs_hi : s ≤ 1 / 10 := (abs_le.mp hs_le).2
  have ht_lo : -(1 / 10) ≤ t := (abs_le.mp ht_le).1
  have ht_hi : t ≤ 1 / 10 := (abs_le.mp ht_le).2
  have he_eq : e = s + t := by dsimp [e, s, t]; ring
  have he_le : |e| ≤ 1 / 5 := by rw [he_eq]; linarith [abs_add_le s t]
  have he_sq_le : e ^ 2 ≤ 1 / 25 := by nlinarith only [he_le, sq_abs e, abs_nonneg e]
  have hX2 : X ^ 2 = 1 - g ^ 2 := rr_sq (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hY2 : Y ^ 2 = 1 - h ^ 2 := rr_sq (by rw [abs_of_nonneg (by linarith)]; linarith)
  have hX_lo : 866 / 1000 ≤ X := by nlinarith only [rr_nonneg g, hX2, hg0, hg1]
  have hX_hi : X ≤ 917 / 1000 := by nlinarith only [rr_nonneg g, hX2, hg0, hg1]
  have hY_lo : 799 / 1000 ≤ Y := by nlinarith only [rr_nonneg h, hY2, hh0, hh1]
  have hY_hi : Y ≤ 867 / 1000 := by nlinarith only [rr_nonneg h, hY2, hh0, hh1]
  have hrre_lo : 979 / 1000 ≤ rr e := by
    have hre2 : rr e ^ 2 = 1 - e ^ 2 := rr_sq (he_le.trans (by norm_num))
    nlinarith only [rr_nonneg e, hre2, he_sq_le]
  have hvu : -(506 / 1000) * e ^ 2 ≤ v - u := by
    have h1 : rr e - 1 ≤ v - u := by dsimp [u, v]; linarith
    have h2 : (1 - rr e) * (1 + rr e) = e ^ 2 := by nlinarith only [rr_sq (he_le.trans (by norm_num))]
    nlinarith only [h1, h2, hrre_lo, sq_nonneg e]
  have hvu_lo : -(2024 / 100000) ≤ v - u := by nlinarith only [hvu, he_sq_le]
  have hvu_hi : v - u ≤ 101 / 1000 := by linarith
  have hab_ge_X : X ≤ a + b := by nlinarith only [rr_nonneg g, hX2, hsep1, ha0, hb0]
  have hfac_lo : 66 / 100 ≤ 1 - 17 / 5 * s := by linarith
  have hR4_eq : 4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) =
      v * (1 / 2 - v) + t ^ 2 + ((b + c) ^ 2 - Y ^ 2) := by
    rw [hY2]; dsimp [v, t]; ring
  have hD4_eq : -(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)) =
      u * (1 / 2 + u) - s ^ 2 - ((a + b) ^ 2 - X ^ 2) := by
    rw [hX2]; dsimp [u, s]; ring
  have hsh_eq : 2 * share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) =
      (1 - 17 / 5 * s) * (u * (1 / 2 + u) - s ^ 2 - ((a + b) ^ 2 - X ^ 2)) := by
    rw [hD4_eq]; unfold share; dsimp [s]; ring
  set w := X - Y - e
  have hbc_ge : 0 ≤ (b + c) ^ 2 - Y ^ 2 := by nlinarith only [rr_nonneg h, hsep2]
  have hab_ge : 0 ≤ (a + b) ^ 2 - X ^ 2 := by nlinarith only [rr_nonneg g, hab_ge_X]
  have hXY_diff : X - Y = (u + v) * (1 + v - u) / (X + Y) := by
    have hne : X + Y ≠ 0 := by linarith
    field_simp [hne]
    have hdiff : X ^ 2 - Y ^ 2 = (u + v) * (1 + v - u) := by rw [hX2, hY2]; dsimp [u, v]; ring
    linarith
  set k := (X + Y) / (1 + v - u)
  have h1vu_lo : 97976 / 100000 ≤ 1 + v - u := by linarith only [hvu_lo]
  have hk_lo : 151 / 100 ≤ k := by
    dsimp [k]; rw [le_div_iff₀ (by linarith only [h1vu_lo])]
    linarith only [hX_lo, hY_lo, hvu_hi]
  have hk_hi : k ≤ 178 / 100 := by
    dsimp [k]; rw [div_le_iff₀ (by linarith only [h1vu_lo])]
    have hX_lin : X ≤ 86603 / 100000 + 5774 / 10000 * u := by
      have hsq : X ^ 2 ≤ (86603 / 100000 + 5774 / 10000 * u) ^ 2 := by
        have hdiff : (86603 / 100000 + 5774 / 10000 * u) ^ 2 - (1 - g ^ 2) =
            (86603 / 100000) ^ 2 - 3 / 4 + (2 * (86603 / 100000) * (5774 / 10000) - 1) * u +
            ((5774 / 10000) ^ 2 + 1) * u ^ 2 := by dsimp [u]; ring
        rw [hX2]; linarith only [hdiff, hu0, sq_nonneg u]
      nlinarith only [rr_nonneg g, hsq, hu0]
    have hY_lin : Y ≤ 86603 / 100000 - 5773 / 10000 * v := by
      have hsq : Y ^ 2 ≤ (86603 / 100000 - 5773 / 10000 * v) ^ 2 := by
        have hdiff : (86603 / 100000 - 5773 / 10000 * v) ^ 2 - (1 - h ^ 2) =
            (86603 / 100000) ^ 2 - 3 / 4 + (1 - 2 * (86603 / 100000) * (5773 / 10000)) * v +
            ((5773 / 10000) ^ 2 + 1) * v ^ 2 := by dsimp [v]; ring
        rw [hY2]; linarith only [hdiff, hv0, sq_nonneg v]
      nlinarith only [rr_nonneg h, hsq, hv1]
    linarith only [hX_lin, hY_lin, hu0, hu1, hv0, hvu_lo]
  set m := u + v
  set p := v - u
  set η1 := m - k * e
  have hη1_eq : η1 = k * w := by
    dsimp [η1, w, k, m]; rw [hXY_diff]
    have hne1 : X + Y ≠ 0 := by linarith
    have hne2 : 1 + v - u ≠ 0 := by linarith
    field_simp [hne1, hne2]; ring
  have hsep_eta : (if 0 ≤ η1 then (89 / 100) * η1 else (64 / 100) * (-η1)) ≤
      ((b + c) ^ 2 - Y ^ 2) + (1 - 17 / 5 * s) * ((a + b) ^ 2 - X ^ 2) := by
    have hrel : b + c - Y = (a + b - X) + w := by dsimp [w, e]; ring
    split_ifs with hη
    · have hw : 0 ≤ w := by nlinarith only [hη, hη1_eq, hk_lo]
      have hw2 : 2 * Y * w ≤ (b + c) ^ 2 - Y ^ 2 := by
        nlinarith only [hrel, hw, hab_ge_X, hsep2, rr_nonneg h]
      have hη_le : (89 / 100) * η1 ≤ 2 * Y * w := by
        rw [hη1_eq]; nlinarith only [hw, hk_hi, hY_lo]
      nlinarith only [hw2, hη_le, hfac_lo, hab_ge]
    · push Not at hη
      have hw : w < 0 := by nlinarith only [hη, hη1_eq, hk_lo]
      have hw2 : 2 * X * (-w) ≤ (a + b) ^ 2 - X ^ 2 := by
        nlinarith only [hrel, hw, hab_ge_X, hsep2, rr_nonneg g, rr_nonneg h]
      have hη_le : (64 / 100) * (-η1) ≤ (1 - 17 / 5 * s) * (2 * X * (-w)) := by
        rw [hη1_eq]
        have hwnn : 0 ≤ -w := by linarith
        have hc1 : (64 / 100 : ℝ) * k ≤ (1 - 17 / 5 * s) * (2 * X) := by
          have h1 : (64 / 100 : ℝ) * k ≤ 64 / 100 * (178 / 100) := by linarith [hk_hi]
          have h2 : (66 / 100 : ℝ) * (2 * (866 / 1000)) ≤ (1 - 17 / 5 * s) * (2 * X) :=
            mul_le_mul hfac_lo (by linarith [hX_lo]) (by norm_num) (by linarith [hfac_lo])
          linarith
        have hmul := mul_le_mul_of_nonneg_right hc1 hwnn
        linarith
      nlinarith only [hw2, hη_le, hfac_lo, hbc_ge]
  have hmain_id :
      v * (1 / 2 - v) + t ^ 2 + (23 / 10) * v * t -
        (1 - 17 / 5 * s) * (u * (1 / 2 + u) - s ^ 2) =
      (s ^ 2 + t ^ 2 - (1 / 2) * k ^ 2 * e ^ 2 + k * e * ((85 / 100) * s + (115 / 100) * t)) +
      (p * (1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s)) +
      ((17 / 5) * s * (u ^ 2 - s ^ 2)) +
      (-(1 / 2) * η1 ^ 2 + η1 * (-k * e + (85 / 100) * s + (115 / 100) * t)) := by
    have hu_eq : u = (m - p) / 2 := by dsimp [m, p]; ring
    have hv_eq : v = (m + p) / 2 := by dsimp [m, p]; ring
    have hm_eq : m = k * e + η1 := by dsimp [η1]; ring
    rw [show v = (m + p) / 2 from hv_eq, show u = (m - p) / 2 from hu_eq, hm_eq]
    ring
  have hη_lb : (48 / 100) * |η1| ≤
      (-(1 / 2) * η1 ^ 2 + η1 * (-k * e + (85 / 100) * s + (115 / 100) * t)) +
      (if 0 ≤ η1 then (89 / 100) * η1 else (64 / 100) * (-η1)) := by
    rw [he_eq]
    exact small_box_eta_lb (add_nonneg hu0 hv0) (by linarith only [hu1, hv1])
      hs_lo hs_hi ht_lo ht_hi hk_lo hk_hi (by dsimp [η1]; rw [he_eq])
  have hp_lo : 249 / 1000 ≤ 1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s := by
    dsimp [p]; linarith only [hu0, hv1, hs_hi, ht_lo]
  have hp_hi : 1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s ≤ 711 / 1000 := by
    linarith only [hvu_lo, hs_lo, ht_hi]
  have hcore_all : (1 / 100) * (s ^ 2 + t ^ 2) + (30 / 100) * |η1| ≤
      (s ^ 2 + t ^ 2 - (1 / 2) * k ^ 2 * e ^ 2 + k * e * ((85 / 100) * s + (115 / 100) * t)) +
      (p * (1 / 2 - p / 2 + (115 / 100) * t - (85 / 100) * s)) +
      ((17 / 5) * s * (u ^ 2 - s ^ 2)) + (48 / 100) * |η1| :=
    small_box_core hu0 hu1 hv0 hv1 hs_lo hs_hi he_eq he_le hk_lo hk_hi rfl rfl rfl hvu hp_lo hp_hi
  have hmain_id' :
      v * (1 / 2 - v) + t ^ 2 + ((b + c) ^ 2 - Y ^ 2) + (23 / 10) * v * t -
        (1 - 17 / 5 * s) * (u * (1 / 2 + u) - s ^ 2 - ((a + b) ^ 2 - X ^ 2)) =
      (v * (1 / 2 - v) + t ^ 2 + (23 / 10) * v * t - (1 - 17 / 5 * s) * (u * (1 / 2 + u) - s ^ 2)) +
      (((b + c) ^ 2 - Y ^ 2) + (1 - 17 / 5 * s) * ((a + b) ^ 2 - X ^ 2)) := by ring
  rw [hR4_eq, hsh_eq, hmain_id', hmain_id]
  split_ifs with hlt
  · have hu_pos : 0 < u := by dsimp [u]; linarith only [hlt]
    have hs_or_t : 0 < s ^ 2 + t ^ 2 + |η1| := by
      by_contra h0; push Not at h0
      have hs0 : s = 0 := by nlinarith only [h0, sq_nonneg s, sq_nonneg t, abs_nonneg η1]
      have ht0 : t = 0 := by nlinarith only [h0, sq_nonneg s, sq_nonneg t, abs_nonneg η1]
      have hη0 : η1 = 0 := abs_eq_zero.mp (le_antisymm (by linarith only [h0, sq_nonneg s, sq_nonneg t]) (abs_nonneg η1))
      have he0 : e = 0 := by rw [he_eq, hs0, ht0]; ring
      have hm0 : m = 0 := by dsimp [η1] at hη0; rw [he0] at hη0; linarith only [hη0]
      dsimp [m] at hm0; linarith only [hm0, hu_pos, hv0]
    have hpos : 0 < (1 / 100 : ℝ) * (s ^ 2 + t ^ 2) + (30 / 100) * |η1| := by
      linarith only [hs_or_t, abs_nonneg η1]
    linarith only [hsep_eta, hη_lb, hcore_all, hpos]
  · linarith only [hsep_eta, hη_lb, hcore_all, sq_nonneg s, sq_nonneg t, abs_nonneg η1]

/-! ### Soundness of `DBCert.okPair`, `DBCert.leafOk`, `DBCert.checkCert` -/

private lemma rr_nn_le_int_sqrt {x : ℝ} {n m : Int} (hn : 0 ≤ n) (hx0 : 0 ≤ x)
    (hx : x ≤ (m : ℝ) / DBCert.S) (hsq : n * n ≤ max 0 (DBCert.S2 - m * m)) :
    (n : ℝ) / DBCert.S ≤ rr x := by
  have hS : (0 : ℝ) < DBCert.S := by unfold DBCert.S; norm_num
  have hS2 : (DBCert.S : ℝ) ^ 2 = (DBCert.S2 : ℝ) := by unfold DBCert.S DBCert.S2; norm_num
  by_cases hpos : 0 ≤ (DBCert.S2 : ℝ) - (m : ℝ) ^ 2
  · have h1 : (n : ℝ) ^ 2 ≤ (DBCert.S2 : ℝ) - (m : ℝ) ^ 2 := by
      have : ((n * n : Int) : ℝ) ≤ ((max 0 (DBCert.S2 - m * m) : Int) : ℝ) := by exact_mod_cast hsq
      push_cast at this
      have hsq_eq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := by ring
      have hm_eq : (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 := by ring
      rw [hsq_eq, hm_eq] at this
      rwa [max_eq_right hpos] at this
    rw [rr, ← Real.sqrt_sq (div_nonneg (by exact_mod_cast hn) hS.le)]
    apply Real.sqrt_le_sqrt
    have hxm : x ^ 2 ≤ ((m : ℝ) / DBCert.S) ^ 2 := by nlinarith only [hx0, hx]
    rw [div_pow, hS2] at hxm ⊢
    have : ((n : ℝ) ^ 2 + (m : ℝ) ^ 2) / (DBCert.S2 : ℝ) ≤ 1 := by
      rw [div_le_one (by unfold DBCert.S2; norm_num)]; linarith
    rw [add_div] at this; linarith
  · have h1 : (n : ℝ) ^ 2 ≤ 0 := by
      have : ((n * n : Int) : ℝ) ≤ ((max 0 (DBCert.S2 - m * m) : Int) : ℝ) := by exact_mod_cast hsq
      push_cast at this
      have hsq_eq : (n : ℝ) * (n : ℝ) = (n : ℝ) ^ 2 := by ring
      have hm_eq : (m : ℝ) * (m : ℝ) = (m : ℝ) ^ 2 := by ring
      rw [hsq_eq, hm_eq] at this
      rwa [max_eq_left (by linarith)] at this
    have hn0 : (n : ℝ) = 0 := by nlinarith only [h1, (show (0 : ℝ) ≤ n by exact_mod_cast hn)]
    rw [hn0, zero_div]; exact rr_nonneg x

private lemma okPair_sound (two : Bool) (hLo b0e b1 c0 c1 nu : Int)
    (hok : DBCert.okPair two hLo b0e b1 c0 c1 nu = true)
    {b c h target : ℝ}
    (hhLo1 : 1024 ≤ hLo) (hhLo2 : (hLo : ℝ) / DBCert.S ≤ h) (hh1 : h ≤ 1)
    (hb0 : (b0e : ℝ) / DBCert.S ≤ b) (hb1 : b ≤ (b1 : ℝ) / DBCert.S) (hb0_nn : 0 ≤ b0e)
    (hc0 : (c0 : ℝ) / DBCert.S ≤ c) (hc1 : c ≤ (c1 : ℝ) / DBCert.S) (hc0_nn : 0 ≤ c0)
    (hc1_le : c1 ≤ 1256)
    (hsep2 : rr h ≤ b + c)
    (htarg : target ≤ ((if two then 2 * nu else nu : Int) : ℝ) / (10 * (DBCert.S : ℝ) ^ 3)) :
    target < 4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) +
      (if two then (23 / 10) * (h - 1 / 2) * (b - c) else 0) := by
  have hS : (0 : ℝ) < DBCert.S := by unfold DBCert.S; norm_num
  have hS_eq : (DBCert.S : ℝ) = 2048 := by unfold DBCert.S; norm_num
  have hb_nn : 0 ≤ b := le_trans (div_nonneg (by exact_mod_cast hb0_nn) hS.le) hb0
  have hc_nn : 0 ≤ c := le_trans (div_nonneg (by exact_mod_cast hc0_nn) hS.le) hc0
  have hb2 : ((b0e : ℝ) / DBCert.S) ^ 2 ≤ b ^ 2 := by
    nlinarith only [hb0, div_nonneg (by exact_mod_cast hb0_nn : (0 : ℝ) ≤ b0e) hS.le]
  have hc2 : ((c0 : ℝ) / DBCert.S) ^ 2 ≤ c ^ 2 := by
    nlinarith only [hc0, div_nonneg (by exact_mod_cast hc0_nn : (0 : ℝ) ≤ c0) hS.le]
  have hbc_lb : -(62 / 100 : ℝ) ≤ b - c := by
    have : (c1 : ℝ) / DBCert.S ≤ 62 / 100 := by
      rw [hS_eq]; have hc1R : (c1 : ℝ) ≤ 1256 := by exact_mod_cast hc1_le
      linarith
    linarith
  have hbr1_ok : ∀ hv : Int, 1024 ≤ hv → (hv : ℝ) / DBCert.S ≤ h →
      (if two then 2 * nu else nu) <
        5 * DBCert.S * (3 * DBCert.S * (hv - DBCert.S) + 4 * (b0e * b0e + c0 * c0)) +
          (if two then 23 * DBCert.S * (hv - 1024) * (b0e - c1) else 0) →
      target < 4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) +
        (if two then (23 / 10) * (h - 1 / 2) * (b - c) else 0) := by
    intro hv hhv1 hhv2 hgt
    have hgtR : (((if two then 2 * nu else nu : Int) : ℝ)) / (10 * (DBCert.S : ℝ) ^ 3) <
        ((5 * DBCert.S * (3 * DBCert.S * (hv - DBCert.S) + 4 * (b0e * b0e + c0 * c0)) +
          (if two then 23 * DBCert.S * (hv - 1024) * (b0e - c1) else 0) : Int) : ℝ) / (10 * (DBCert.S : ℝ) ^ 3) :=
      div_lt_div_of_pos_right (by exact_mod_cast hgt) (by positivity)
    have hhv_nn : 0 ≤ (hv : ℝ) / DBCert.S - 1 / 2 := by
      rw [hS_eq]; have hvR : (1024 : ℝ) ≤ hv := by exact_mod_cast hhv1
      linarith
    cases two
    · simp only [Bool.false_eq_true, ↓reduceIte, Int.cast_mul, Int.cast_add, Int.cast_sub,
        Int.cast_ofNat, add_zero] at hgtR ⊢
      have hrew : (5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((hv : ℝ) - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0))) / (10 * (DBCert.S : ℝ) ^ 3) =
          (3 / 2) * ((hv : ℝ) / DBCert.S - 1) + 2 * (((b0e : ℝ) / DBCert.S) ^ 2 + ((c0 : ℝ) / DBCert.S) ^ 2) := by
        rw [hS_eq]; ring
      simp only [Bool.false_eq_true, ↓reduceIte] at htarg
      rw [hrew] at hgtR; linarith
    · simp only [↓reduceIte, Int.cast_mul, Int.cast_add, Int.cast_sub, Int.cast_ofNat] at hgtR htarg ⊢
      have hrew : (5 * (DBCert.S : ℝ) * (3 * (DBCert.S : ℝ) * ((hv : ℝ) - DBCert.S) +
          4 * ((b0e : ℝ) * b0e + (c0 : ℝ) * c0)) +
          23 * (DBCert.S : ℝ) * ((hv : ℝ) - 1024) * ((b0e : ℝ) - c1)) / (10 * (DBCert.S : ℝ) ^ 3) =
          (3 / 2) * ((hv : ℝ) / DBCert.S - 1) + 2 * (((b0e : ℝ) / DBCert.S) ^ 2 + ((c0 : ℝ) / DBCert.S) ^ 2) +
          (23 / 10) * ((hv : ℝ) / DBCert.S - 1 / 2) * ((b0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S) := by
        rw [hS_eq]; ring
      rw [hrew] at hgtR
      have hslope : 0 ≤ (3 / 2 : ℝ) + (23 / 10) * (b - c) := by linarith
      have hbc_ge : (b0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S ≤ b - c := by linarith
      have hstep1 : (23 / 10 : ℝ) * ((hv : ℝ) / DBCert.S - 1 / 2) * ((b0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S) ≤
          (23 / 10 : ℝ) * ((hv : ℝ) / DBCert.S - 1 / 2) * (b - c) :=
        mul_le_mul_of_nonneg_left hbc_ge (mul_nonneg (by norm_num) hhv_nn)
      have hstep2 : ((3 / 2 : ℝ) + (23 / 10) * (b - c)) * ((hv : ℝ) / DBCert.S) ≤
          ((3 / 2 : ℝ) + (23 / 10) * (b - c)) * h :=
        mul_le_mul_of_nonneg_left hhv2 hslope
      have hR_eq : 4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) + (23 / 10) * (h - 1 / 2) * (b - c) =
          ((3 / 2 : ℝ) + (23 / 10) * (b - c)) * h + 2 * (b ^ 2 + c ^ 2) - (3 / 2 + 23 / 20 * (b - c)) := by ring
      have hL_eq : (3 / 2 : ℝ) * ((hv : ℝ) / DBCert.S - 1) + 2 * (((b0e : ℝ) / DBCert.S) ^ 2 + ((c0 : ℝ) / DBCert.S) ^ 2) +
          (23 / 10) * ((hv : ℝ) / DBCert.S - 1 / 2) * (b - c) =
          ((3 / 2 : ℝ) + (23 / 10) * (b - c)) * ((hv : ℝ) / DBCert.S) +
          2 * (((b0e : ℝ) / DBCert.S) ^ 2 + ((c0 : ℝ) / DBCert.S) ^ 2) - (3 / 2 + 23 / 20 * (b - c)) := by ring
      linarith only [htarg, hgtR, hstep1, hstep2, hR_eq, hL_eq, hb2, hc2]
  unfold DBCert.okPair at hok; dsimp only at hok
  by_cases h1 : (5 * DBCert.S * (3 * DBCert.S * (hLo - DBCert.S) + 4 * (b0e * b0e + c0 * c0)) +
      (if two = true then 23 * DBCert.S * (hLo - 1024) * (b0e - c1) else 0) >
      if two = true then 2 * nu else nu)
  · exact hbr1_ok hLo hhLo1 hhLo2 h1
  · rw [ite_eq_right (by simp [h1])] at hok
    set hcut : Int := if two then 1536 else 1638
    have hhcut_ge : 1024 ≤ hcut := by dsimp [hcut]; cases two <;> decide
    by_cases h2 : (5 * DBCert.S * (3 * DBCert.S * (max hLo hcut - DBCert.S) + 4 * (b0e * b0e + c0 * c0)) +
        (if two = true then 23 * DBCert.S * (max hLo hcut - 1024) * (b0e - c1) else 0) >
        if two = true then 2 * nu else nu)
    · rw [ite_eq_left h2] at hok
      by_cases h3 : hcut ≤ hLo
      · exact hbr1_ok (max hLo hcut) (le_trans hhLo1 (le_max_left _ _))
          (by rw [max_eq_left h3]; exact hhLo2) h2
      · rw [ite_eq_right h3] at hok
        by_cases hh_hi : (hcut : ℝ) / DBCert.S ≤ h
        · exact hbr1_ok (max hLo hcut) (le_trans hhLo1 (le_max_left _ _))
            (by
              have hcm : ((max hLo hcut : Int) : ℝ) = max (hLo : ℝ) (hcut : ℝ) := Int.cast_max
              rw [hcm, ← max_div_div_right hS.le]; exact max_le hhLo2 hh_hi) h2
        · push Not at hh_hi
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
          obtain ⟨hfL, hfR⟩ := hok
          set tLo : Int := max 0 (max (b0e - c1) (c0 - b1))
          have htLo_le : (tLo : ℝ) / DBCert.S ≤ |b - c| := by
            have h1' : (tLo : ℝ) = max 0 (max ((b0e : ℝ) - (c1 : ℝ)) ((c0 : ℝ) - (b1 : ℝ))) := by simp [tLo]
            rw [h1', ← max_div_div_right hS.le, ← max_div_div_right hS.le]
            simp only [zero_div, sub_div]
            refine max_le (abs_nonneg _) (max_le ?_ ?_)
            · exact (show (b0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S ≤ b - c by linarith).trans (le_abs_self _)
            · exact (show (c0 : ℝ) / DBCert.S - (b1 : ℝ) / DBCert.S ≤ -(b - c) by linarith).trans (neg_le_abs _)
          have ht_sq : ((tLo : ℝ) / DBCert.S) ^ 2 ≤ (b - c) ^ 2 := by
            have htnn : (0 : ℝ) ≤ (tLo : ℝ) / DBCert.S := div_nonneg (by exact_mod_cast le_max_left 0 _) hS.le
            nlinarith only [htnn, htLo_le, sq_abs (b - c)]
          have hh_nn0 : 0 ≤ h := by
            have hhLoR : (1024 : ℝ) ≤ hLo := by exact_mod_cast hhLo1
            rw [hS_eq] at hhLo2; linarith
          have hh_sq : 1 - h ^ 2 ≤ (b + c) ^ 2 := by
            have := pow_le_pow_left₀ (rr_nonneg h) hsep2 2
            rwa [rr_sq (by rw [abs_of_nonneg hh_nn0]; exact hh1)] at this
          have hstep : (h - 1 / 2) * (1 - h) + ((tLo : ℝ) / DBCert.S) ^ 2 ≤
              4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) := by
            nlinarith only [hh_sq, ht_sq]
          let f : ℝ → ℝ := fun z => (z - 1 / 2) * (1 - z) + ((tLo : ℝ) / DBCert.S) ^ 2 +
            (if two then (23 / 10) * (z - 1 / 2) * ((b0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S) else 0)
          have hf_eq : ∀ hv : Int,
              ((5 * DBCert.S * (2 * (hv - 1024) * (DBCert.S - hv) + 2 * tLo * tLo) +
                (if two then 23 * DBCert.S * (hv - 1024) * (b0e - c1) else 0) : Int) : ℝ) /
                (10 * (DBCert.S : ℝ) ^ 3) = f ((hv : ℝ) / DBCert.S) := by
            intro hv; cases two <;> simp only [f, ↓reduceIte, Bool.false_eq_true, Int.cast_add, Int.cast_mul,
              Int.cast_sub, Int.cast_ofNat, add_zero] <;> (rw [hS_eq]; ring)
          have hfL' : target < f ((hLo : ℝ) / DBCert.S) := by
            have hlt : (((if two then 2 * nu else nu : Int) : ℝ)) <
                ((5 * DBCert.S * (2 * (hLo - 1024) * (DBCert.S - hLo) + 2 * tLo * tLo) +
                  (if two then 23 * DBCert.S * (hLo - 1024) * (b0e - c1) else 0) : Int) : ℝ) := by
              cases two <;> exact_mod_cast hfL
            have hdiv := div_lt_div_of_pos_right hlt (show (0 : ℝ) < 10 * (DBCert.S : ℝ) ^ 3 by rw [hS_eq]; norm_num)
            rw [hf_eq] at hdiv; linarith only [htarg, hdiv]
          have hfR' : target < f ((hcut : ℝ) / DBCert.S) := by
            have hlt : (((if two then 2 * nu else nu : Int) : ℝ)) <
                ((5 * DBCert.S * (2 * (hcut - 1024) * (DBCert.S - hcut) + 2 * tLo * tLo) +
                  (if two then 23 * DBCert.S * (hcut - 1024) * (b0e - c1) else 0) : Int) : ℝ) := by
              cases two <;> exact_mod_cast hfR
            have hdiv := div_lt_div_of_pos_right hlt (show (0 : ℝ) < 10 * (DBCert.S : ℝ) ^ 3 by rw [hS_eq]; norm_num)
            rw [hf_eq] at hdiv; linarith only [htarg, hdiv]
          have hf_conc : target < f h := by
            have h1' : 0 ≤ (hcut : ℝ) / DBCert.S - h := by linarith
            have h2' : 0 ≤ h - (hLo : ℝ) / DBCert.S := by linarith
            have hgap : 0 < (hcut : ℝ) / DBCert.S - (hLo : ℝ) / DBCert.S := by linarith
            have halg : f h * ((hcut : ℝ) / DBCert.S - (hLo : ℝ) / DBCert.S) =
                ((hcut : ℝ) / DBCert.S - h) * f ((hLo : ℝ) / DBCert.S) +
                (h - (hLo : ℝ) / DBCert.S) * f ((hcut : ℝ) / DBCert.S) +
                (h - (hLo : ℝ) / DBCert.S) * ((hcut : ℝ) / DBCert.S - h) *
                  ((hcut : ℝ) / DBCert.S - (hLo : ℝ) / DBCert.S) := by
              dsimp [f]; cases two <;> simp <;> ring
            have hp1 : target * ((hcut : ℝ) / DBCert.S - h) ≤ ((hcut : ℝ) / DBCert.S - h) * f ((hLo : ℝ) / DBCert.S) := by
              nlinarith only [h1', hfL']
            have hp2 : target * (h - (hLo : ℝ) / DBCert.S) ≤ (h - (hLo : ℝ) / DBCert.S) * f ((hcut : ℝ) / DBCert.S) := by
              nlinarith only [h2', hfR']
            have hp3 : 0 ≤ (h - (hLo : ℝ) / DBCert.S) * ((hcut : ℝ) / DBCert.S - h) *
                ((hcut : ℝ) / DBCert.S - (hLo : ℝ) / DBCert.S) :=
              mul_nonneg (mul_nonneg h2' h1') hgap.le
            have hsum_gt : target * ((hcut : ℝ) / DBCert.S - (hLo : ℝ) / DBCert.S) <
                f h * ((hcut : ℝ) / DBCert.S - (hLo : ℝ) / DBCert.S) := by
              by_cases hz : h = (hLo : ℝ) / DBCert.S
              · subst hz; nlinarith only [hgap, hfL']
              · have hp2' : target * (h - (hLo : ℝ) / DBCert.S) < (h - (hLo : ℝ) / DBCert.S) * f ((hcut : ℝ) / DBCert.S) := by
                  have hpos2 : 0 < h - (hLo : ℝ) / DBCert.S := lt_of_le_of_ne h2' (Ne.symm (sub_ne_zero.mpr hz))
                  have := mul_lt_mul_of_pos_left hfR' hpos2
                  linarith
                linarith
            exact lt_of_mul_lt_mul_right hsum_gt hgap.le
          have hf_le : f h ≤ 4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) +
              (if two then (23 / 10) * (h - 1 / 2) * (b - c) else 0) := by
            dsimp [f]; cases two
            · simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hstep ⊢; exact hstep
            · simp only [↓reduceIte]
              have hh_nn : 0 ≤ h - 1 / 2 := by
                have : (1 / 2 : ℝ) ≤ (hLo : ℝ) / DBCert.S := by
                  rw [hS_eq]; have hhLoR : (1024 : ℝ) ≤ hLo := by exact_mod_cast hhLo1
                  linarith
                linarith
              have hbc_ge : (b0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S ≤ b - c := by linarith
              have := mul_le_mul_of_nonneg_left hbc_ge (mul_nonneg (by norm_num : (0 : ℝ) ≤ 23 / 10) hh_nn)
              linarith
          linarith
    · rw [ite_eq_right h2] at hok
      exact absurd hok (by decide)

private lemma leafOk_branches (two' : Bool) (g0' g1' a0e' a1' b0e' b1' c0' c1' re' hLo' d4Hi' fac10' nu' : Int)
    (hok' : (if DBCert.okPair two' hLo' b0e' b1' c0' c1' nu' then true
     else if re' - g1' ≥ 1024 &&
       (let d4_1 := d4Hi' - (3072 - g0' - g1') * (g1' - g0')
        let kt0 := if two' then 23 * DBCert.S * (re' - g0' - 1024) * (b0e' - c1') else 0
        let kt1 := if two' then 23 * DBCert.S * (re' - g1' - 1024) * (b0e' - c1') else 0
        let targ := if two' then 2 * nu' else nu'
        let targ1 := if two' then 2 * fac10' * d4_1 else fac10' * d4_1
        let v0 := 5 * DBCert.S * (3 * DBCert.S * (re' - g0' - DBCert.S) + 4 * (b0e' * b0e' + c0' * c0')) + kt0 - targ
        let v1 := 5 * DBCert.S * (3 * DBCert.S * (re' - g1' - DBCert.S) + 4 * (b0e' * b0e' + c0' * c0')) + kt1 - targ1
        v0 > 0 && v1 > 0) then true
     else if two' && g0' ≥ 819 && a1' - b0e' ≤ 204 && b1' - a0e' ≤ 204 && b1' - c0' ≤ 204 && c1' - b0e' ≤ 204 then
       DBCert.okPair true (max hLo' 1229) b0e' b1' c0' c1' nu'
     else false) = true) :
    DBCert.okPair two' hLo' b0e' b1' c0' c1' nu' = true ∨
    (re' - g1' ≥ 1024 ∧
      5 * DBCert.S * (3 * DBCert.S * (re' - g0' - DBCert.S) + 4 * (b0e' * b0e' + c0' * c0')) +
        (if two' = true then 23 * DBCert.S * (re' - g0' - 1024) * (b0e' - c1') else 0) -
        (if two' = true then 2 * nu' else nu') > 0 ∧
      5 * DBCert.S * (3 * DBCert.S * (re' - g1' - DBCert.S) + 4 * (b0e' * b0e' + c0' * c0')) +
        (if two' = true then 23 * DBCert.S * (re' - g1' - 1024) * (b0e' - c1') else 0) -
        (if two' = true then 2 * fac10' * (d4Hi' - (3072 - g0' - g1') * (g1' - g0'))
         else fac10' * (d4Hi' - (3072 - g0' - g1') * (g1' - g0'))) > 0) ∨
    (two' = true ∧ 819 ≤ g0' ∧ a1' - b0e' ≤ 204 ∧ b1' - a0e' ≤ 204 ∧ b1' - c0' ≤ 204 ∧ c1' - b0e' ≤ 204 ∧
      DBCert.okPair true (max hLo' 1229) b0e' b1' c0' c1' nu' = true) := by
  by_cases h1 : DBCert.okPair two' hLo' b0e' b1' c0' c1' nu' = true
  · exact Or.inl h1
  rw [ite_eq_right h1] at hok'
  dsimp only at hok'
  by_cases h2 : (re' - g1' ≥ 1024 &&
    ((5 * DBCert.S * (3 * DBCert.S * (re' - g0' - DBCert.S) + 4 * (b0e' * b0e' + c0' * c0')) +
        (if two' = true then 23 * DBCert.S * (re' - g0' - 1024) * (b0e' - c1') else 0) -
        (if two' = true then 2 * nu' else nu') > 0) &&
      (5 * DBCert.S * (3 * DBCert.S * (re' - g1' - DBCert.S) + 4 * (b0e' * b0e' + c0' * c0')) +
        (if two' = true then 23 * DBCert.S * (re' - g1' - 1024) * (b0e' - c1') else 0) -
        (if two' = true then 2 * fac10' * (d4Hi' - (3072 - g0' - g1') * (g1' - g0'))
         else fac10' * (d4Hi' - (3072 - g0' - g1') * (g1' - g0'))) > 0))) = true
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
    exact Or.inr (Or.inl ⟨h2.1, h2.2.1, h2.2.2⟩)
  rw [ite_eq_right h2] at hok'
  by_cases h3 : (two' && g0' ≥ 819 && a1' - b0e' ≤ 204 && b1' - a0e' ≤ 204 && b1' - c0' ≤ 204 && c1' - b0e' ≤ 204) = true
  · rw [ite_eq_left h3] at hok'
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h3
    exact Or.inr (Or.inr ⟨h3.1.1.1.1.1, h3.1.1.1.1.2, h3.1.1.1.2, h3.1.1.2, h3.1.2, h3.2, hok'⟩)
  · rw [ite_eq_right h3] at hok'; exact absurd hok' (by decide)

private lemma leafOk_sound_main (two : Bool) (g0 g1 a0e a1 b0e b1 c0 c1 re ry : Int)
    {g a b c h : ℝ}
    (hS : 0 < (DBCert.S : ℝ)) (hS_eq : (DBCert.S : ℝ) = 2048)
    (hg0 : (g0 : ℝ) / DBCert.S ≤ g) (hg1 : g ≤ (g1 : ℝ) / DBCert.S)
    (ha0e : (a0e : ℝ) / DBCert.S ≤ a) (ha1 : a ≤ (a1 : ℝ) / DBCert.S) (ha0e_nn : 0 ≤ a0e)
    (hb0e : (b0e : ℝ) / DBCert.S ≤ b) (hb1 : b ≤ (b1 : ℝ) / DBCert.S) (hb0e_nn : 0 ≤ b0e)
    (hc0 : (c0 : ℝ) / DBCert.S ≤ c) (hc1 : c ≤ (c1 : ℝ) / DBCert.S) (hc0_nn : 0 ≤ c0) (hc1_le : c1 ≤ 1256)
    (hsep1 : 1 ≤ g ^ 2 + (a + b) ^ 2) (hneg : (3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2 < 0)
    (hglt : g < 1 / 2) (hh0 : 1 / 2 ≤ h) (hh1 : h ≤ 1)
    (hsep2 : rr h ≤ b + c) (hskip : rr (a - c) ≤ g + h)
    (hre_nn : 0 ≤ re) (hry_nn : 0 ≤ ry)
    (hre_bad : re * re ≤ max 0 (DBCert.S2 - max (|a0e - c1|) (|a1 - c0|) * max (|a0e - c1|) (|a1 - c0|)))
    (hry_bad : ry * ry ≤ max 0 (DBCert.S2 - (b1 + c1) * (b1 + c1)))
    (hl : (let sLo := max 0 (max (a0e - b1) (b0e - a1))
      let d4Hi := max 0 ((1024 - g0) * (DBCert.S - g0) - sLo * sLo)
      let hLo := max 1024 (max ry (re - g1))
      let fac10 := max 0 (5 * DBCert.S - 17 * (a0e - b1))
      let nu := fac10 * d4Hi
      if DBCert.okPair two hLo b0e b1 c0 c1 nu then true
      else if re - g1 ≥ 1024 &&
        (let d4_1 := d4Hi - (3072 - g0 - g1) * (g1 - g0)
         let kt0 := if two then 23 * DBCert.S * (re - g0 - 1024) * (b0e - c1) else 0
         let kt1 := if two then 23 * DBCert.S * (re - g1 - 1024) * (b0e - c1) else 0
         let targ := if two then 2 * nu else nu
         let targ1 := if two then 2 * fac10 * d4_1 else fac10 * d4_1
         let v0 := 5 * DBCert.S * (3 * DBCert.S * (re - g0 - DBCert.S) + 4 * (b0e * b0e + c0 * c0)) + kt0 - targ
         let v1 := 5 * DBCert.S * (3 * DBCert.S * (re - g1 - DBCert.S) + 4 * (b0e * b0e + c0 * c0)) + kt1 - targ1
         v0 > 0 && v1 > 0) then true
      else if two && g0 ≥ 819 && a1 - b0e ≤ 204 && b1 - a0e ≤ 204 && b1 - c0 ≤ 204 && c1 - b0e ≤ 204 then
        DBCert.okPair true (max hLo 1229) b0e b1 c0 c1 nu
      else false) = true) :
    (if two then
      share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) * 2
     else
      share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)))) <
      4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) +
        (if two then (23 / 10) * (h - 1 / 2) * (b - c) else 0) := by
  have ha_nn : 0 ≤ a := le_trans (div_nonneg (by exact_mod_cast ha0e_nn) hS.le) ha0e
  have hb_nn : 0 ≤ b := le_trans (div_nonneg (by exact_mod_cast hb0e_nn) hS.le) hb0e
  have hc_nn : 0 ≤ c := le_trans (div_nonneg (by exact_mod_cast hc0_nn) hS.le) hc0
  set eHi : Int := max (|a0e - c1|) (|a1 - c0|)
  set sLo : Int := max 0 (max (a0e - b1) (b0e - a1))
  set d4Hi : Int := max 0 ((1024 - g0) * (DBCert.S - g0) - sLo * sLo)
  set hLo : Int := max 1024 (max ry (re - g1))
  set fac10 : Int := max 0 (5 * DBCert.S - 17 * (a0e - b1))
  set nu : Int := fac10 * d4Hi
  have hre_le : (re : ℝ) / DBCert.S ≤ rr (a - c) := by
    refine rr_nn_le_int_sqrt hre_nn (abs_nonneg (a - c)) ?_ hre_bad |> fun h1 => by rwa [rr_abs] at h1
    have he_eq : (eHi : ℝ) = max (|(a0e : ℝ) - (c1 : ℝ)|) (|(a1 : ℝ) - (c0 : ℝ)|) := by simp [eHi]
    rw [he_eq, ← max_div_div_right hS.le, abs_le]
    constructor
    · have : -((a0e : ℝ) / DBCert.S - (c1 : ℝ) / DBCert.S) ≤ |(a0e : ℝ) - (c1 : ℝ)| / DBCert.S := by
        rw [← sub_div, show |(a0e : ℝ) - (c1 : ℝ)| / (DBCert.S : ℝ) = |((a0e : ℝ) - (c1 : ℝ)) / (DBCert.S : ℝ)| by
          rw [abs_div, abs_of_pos hS]]
        exact neg_le_abs _
      linarith only [this, ha0e, hc1, le_max_left (|(a0e : ℝ) - (c1 : ℝ)| / DBCert.S) (|(a1 : ℝ) - (c0 : ℝ)| / DBCert.S)]
    · have : (a1 : ℝ) / DBCert.S - (c0 : ℝ) / DBCert.S ≤ |(a1 : ℝ) - (c0 : ℝ)| / DBCert.S := by
        rw [← sub_div, show |(a1 : ℝ) - (c0 : ℝ)| / (DBCert.S : ℝ) = |((a1 : ℝ) - (c0 : ℝ)) / (DBCert.S : ℝ)| by
          rw [abs_div, abs_of_pos hS]]
        exact le_abs_self _
      linarith only [this, ha1, hc0, le_max_right (|(a0e : ℝ) - (c1 : ℝ)| / DBCert.S) (|(a1 : ℝ) - (c0 : ℝ)| / DBCert.S)]
  have hry_le : (ry : ℝ) / DBCert.S ≤ rr (b + c) :=
    rr_nn_le_int_sqrt hry_nn (add_nonneg hb_nn hc_nn) (by push_cast; rw [add_div]; linarith only [hb1, hc1]) hry_bad
  have hbc_ge_ry : rr (b + c) ≤ h := by
    have hh_sq : 1 - (b + c) ^ 2 ≤ h ^ 2 := by
      have h1 := pow_le_pow_left₀ (rr_nonneg h) hsep2 2
      rw [rr_sq (by rw [abs_of_nonneg (by linarith only [hh0])]; exact hh1)] at h1; linarith only [h1]
    rw [rr, ← Real.sqrt_sq (by linarith only [hh0] : 0 ≤ h)]; exact Real.sqrt_le_sqrt hh_sq
  have hhLo_le : (hLo : ℝ) / DBCert.S ≤ h := by
    have h1 : (hLo : ℝ) = max 1024 (max (ry : ℝ) ((re : ℝ) - (g1 : ℝ))) := by simp [hLo]
    rw [h1, ← max_div_div_right hS.le, ← max_div_div_right hS.le]
    exact max_le (by rw [hS_eq]; linarith only [hh0])
      (max_le (hry_le.trans hbc_ge_ry) (by rw [sub_div]; linarith only [hre_le, hg1, hskip]))
  have hsLo_le : (sLo : ℝ) / DBCert.S ≤ |a - b| := by
    have h1 : (sLo : ℝ) = max 0 (max ((a0e : ℝ) - (b1 : ℝ)) ((b0e : ℝ) - (a1 : ℝ))) := by simp [sLo]
    rw [h1, ← max_div_div_right hS.le, ← max_div_div_right hS.le]
    simp only [zero_div, sub_div]
    refine max_le (abs_nonneg _) (max_le ?_ ?_)
    · exact (show (a0e : ℝ) / DBCert.S - (b1 : ℝ) / DBCert.S ≤ a - b by linarith only [ha0e, hb1]).trans (le_abs_self _)
    · exact (show (b0e : ℝ) / DBCert.S - (a1 : ℝ) / DBCert.S ≤ -(a - b) by linarith only [hb0e, ha1]).trans (neg_le_abs _)
  have hD4_nn : 0 ≤ -(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)) := by linarith only [hneg]
  have hD4_ub : -(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)) ≤ (d4Hi : ℝ) / (DBCert.S : ℝ) ^ 2 := by
    have hd_alg : -(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)) ≤
        (1 / 2 - g) * (1 - g) - (a - b) ^ 2 := by nlinarith only [hsep1]
    have hs_sq : ((sLo : ℝ) / DBCert.S) ^ 2 ≤ (a - b) ^ 2 := by
      have hsnn : (0 : ℝ) ≤ (sLo : ℝ) / DBCert.S := div_nonneg (by exact_mod_cast le_max_left 0 _) hS.le
      nlinarith only [hsnn, hsLo_le, sq_abs (a - b)]
    have hg_prod : (1 / 2 - g) * (1 - g) ≤ (1 / 2 - (g0 : ℝ) / DBCert.S) * (1 - (g0 : ℝ) / DBCert.S) := by
      nlinarith only [hg0, hglt]
    have hcalc : (1 / 2 - (g0 : ℝ) / DBCert.S) * (1 - (g0 : ℝ) / DBCert.S) - ((sLo : ℝ) / DBCert.S) ^ 2 =
        (((1024 - g0) * (DBCert.S - g0) - sLo * sLo : Int) : ℝ) / (DBCert.S : ℝ) ^ 2 := by
      push_cast; rw [hS_eq]; ring
    have hmax : ((((1024 - g0) * (DBCert.S - g0) - sLo * sLo : Int) : ℝ)) ≤ (d4Hi : ℝ) := by
      exact_mod_cast le_max_right (0 : Int) ((1024 - g0) * (DBCert.S - g0) - sLo * sLo)
    have hfin := div_le_div_of_nonneg_right hmax (sq_nonneg (DBCert.S : ℝ))
    linarith only [hd_alg, hs_sq, hg_prod, hcalc, hfin]
  have hfac_le : share a b ≤ (fac10 : ℝ) / (10 * DBCert.S) := by
    have h1 : share a b ≤ 1 / 2 - 17 / 10 * ((a0e : ℝ) / DBCert.S - (b1 : ℝ) / DBCert.S) := by
      unfold share; linarith only [ha0e, hb1]
    have h2 : 1 / 2 - 17 / 10 * ((a0e : ℝ) / DBCert.S - (b1 : ℝ) / DBCert.S) =
        ((5 * DBCert.S - 17 * (a0e - b1) : Int) : ℝ) / (10 * DBCert.S) := by
      push_cast; rw [hS_eq]; ring
    have h3 : ((5 * DBCert.S - 17 * (a0e - b1) : Int) : ℝ) ≤ (fac10 : ℝ) := by
      exact_mod_cast le_max_right (0 : Int) (5 * DBCert.S - 17 * (a0e - b1))
    have h4 := div_le_div_of_nonneg_right h3 (show (0 : ℝ) ≤ 10 * DBCert.S by linarith only [hS])
    linarith only [h1, h2, h4]
  have hfac_nn : 0 ≤ (fac10 : ℝ) / (10 * DBCert.S) := by
    have h1 : ((0 : Int) : ℝ) ≤ (fac10 : ℝ) := by
      exact_mod_cast le_max_left (0 : Int) (5 * DBCert.S - 17 * (a0e - b1))
    push_cast at h1; exact div_nonneg h1 (by linarith only [hS])
  have hnu_ub : share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) ≤
      (nu : ℝ) / (10 * (DBCert.S : ℝ) ^ 3) := by
    have hprod := mul_le_mul hfac_le hD4_ub hD4_nn hfac_nn
    have hrew : (fac10 : ℝ) / (10 * DBCert.S) * ((d4Hi : ℝ) / (DBCert.S : ℝ) ^ 2) =
        (nu : ℝ) / (10 * (DBCert.S : ℝ) ^ 3) := by dsimp [nu]; push_cast; ring
    exact hprod.trans_eq hrew
  have htarg : (if two then
      share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) * 2
      else share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)))) ≤
      ((if two then 2 * nu else nu : Int) : ℝ) / (10 * (DBCert.S : ℝ) ^ 3) := by
    cases two
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact hnu_ub
    · simp only [↓reduceIte, Int.cast_mul, Int.cast_ofNat]
      have hrew : (2 : ℝ) * ((nu : ℝ) / (10 * (DBCert.S : ℝ) ^ 3)) =
          2 * (nu : ℝ) / (10 * (DBCert.S : ℝ) ^ 3) := by ring
      linarith only [hnu_ub, hrew]
  have hres_br := leafOk_branches two g0 g1 a0e a1 b0e b1 c0 c1 re hLo d4Hi fac10 nu hl
  rcases hres_br with
    hp1 | ⟨hreg, hv0, hv1⟩ | ⟨htwo, hg8, hab1, hba1, hbc1, hcb1, hok2⟩
  · exact okPair_sound two hLo b0e b1 c0 c1 nu hp1 (le_max_left (1024 : Int) _) hhLo_le hh1 hb0e hb1
      hb0e_nn hc0 hc1 hc0_nn hc1_le hsep2 htarg
  · exact leafOk_coupled_sound two g0 g1 b0e c0 c1 re sLo d4Hi fac10 nu
      hS hS_eq hg0 hg1 hb0e hb0e_nn hc0 hc1 hc0_nn hc1_le hsep1 hskip hre_le
      hsLo_le (le_max_left 0 _) hD4_nn rfl hfac_le hfac_nn rfl hnu_ub hreg hv0 hv1
  · subst htwo
    simp only [↓reduceIte]
    by_cases hh_sm : h ≤ 1229 / 2048
    · have hsm_res := small_box_two_sided (g := g) (a := a) (b := b) (c := c) (h := h)
        (by have hg8r : (819 : ℝ) ≤ g0 := by exact_mod_cast hg8
            rw [hS_eq] at hg0; linarith only [hg8r, hg0])
        hglt.le ha_nn hb_nn hc_nn
        (by rw [abs_le]; constructor
            · have hr : (b1 : ℝ) - a0e ≤ 204 := by exact_mod_cast hba1
              rw [hS_eq] at ha0e hb1; linarith only [hr, ha0e, hb1]
            · have hr : (a1 : ℝ) - b0e ≤ 204 := by exact_mod_cast hab1
              rw [hS_eq] at ha1 hb0e; linarith only [hr, ha1, hb0e])
        (by rw [abs_le]; constructor
            · have hr : (c1 : ℝ) - b0e ≤ 204 := by exact_mod_cast hcb1
              rw [hS_eq] at hb0e hc1; linarith only [hr, hb0e, hc1]
            · have hr : (b1 : ℝ) - c0 ≤ 204 := by exact_mod_cast hbc1
              rw [hS_eq] at hb1 hc0; linarith only [hr, hb1, hc0])
        hh0 hh_sm hsep1 hsep2 hskip
      simp only [hglt, ↓reduceIte] at hsm_res
      linarith only [hsm_res]
    · push Not at hh_sm
      exact okPair_sound true (max hLo 1229) b0e b1 c0 c1 nu hok2
        (le_trans (by decide : (1024 : Int) ≤ 1229) (le_max_right _ _))
        (by
          have hcm : ((max hLo 1229 : Int) : ℝ) = max (hLo : ℝ) 1229 := by simp
          rw [hcm, ← max_div_div_right hS.le]; exact max_le hhLo_le (by rw [hS_eq]; linarith only [hh_sm]))
        hh1 hb0e hb1 hb0e_nn hc0 hc1 hc0_nn hc1_le hsep2 htarg

private lemma leafOk_sound (two : Bool) (g0 g1 a0 a1 b0 b1 c0 c1 rg1 re ry : Int)
    (hl : DBCert.leafOk two g0 g1 a0 a1 b0 b1 c0 c1 rg1 re ry = true)
    {g a b c h : ℝ}
    (hg0 : (g0 : ℝ) / DBCert.S ≤ g) (hg1 : g ≤ (g1 : ℝ) / DBCert.S)
    (hg0_nn : 0 ≤ g0) (_hg1_le : g1 ≤ 1024)
    (ha0 : (a0 : ℝ) / DBCert.S ≤ a) (ha1 : a ≤ (a1 : ℝ) / DBCert.S) (ha0_nn : 0 ≤ a0)
    (hb0 : (b0 : ℝ) / DBCert.S ≤ b) (hb1 : b ≤ (b1 : ℝ) / DBCert.S) (hb0_nn : 0 ≤ b0)
    (hc0 : (c0 : ℝ) / DBCert.S ≤ c) (hc1 : c ≤ (c1 : ℝ) / DBCert.S) (hc0_nn : 0 ≤ c0)
    (hc1_le : c1 ≤ 1256)
    (hsep1 : 1 ≤ g ^ 2 + (a + b) ^ 2)
    (hneg : (3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2 < 0)
    (hglt : g < 1 / 2)
    (hh0 : 1 / 2 ≤ h) (hh1 : h ≤ 1)
    (hsep2 : rr h ≤ b + c)
    (hskip : rr (a - c) ≤ g + h) :
    (if two then
      share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) * 2
     else
      share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)))) <
      4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) +
        (if two then (23 / 10) * (h - 1 / 2) * (b - c) else 0) := by
  have hS : (0 : ℝ) < DBCert.S := by unfold DBCert.S; norm_num
  have hS_eq : (DBCert.S : ℝ) = 2048 := by unfold DBCert.S; norm_num
  have hS2_eq : (DBCert.S : ℝ) ^ 2 = (DBCert.S2 : ℝ) := by unfold DBCert.S DBCert.S2; norm_num
  have hg_nn : 0 ≤ g := le_trans (div_nonneg (by exact_mod_cast hg0_nn) hS.le) hg0
  have ha_nn : 0 ≤ a := le_trans (div_nonneg (by exact_mod_cast ha0_nn) hS.le) ha0
  have hb_nn : 0 ≤ b := le_trans (div_nonneg (by exact_mod_cast hb0_nn) hS.le) hb0
  have hc_nn : 0 ≤ c := le_trans (div_nonneg (by exact_mod_cast hc0_nn) hS.le) hc0
  unfold DBCert.leafOk at hl; dsimp only at hl
  by_cases hbad1 : rg1 < 0 ∨ re < 0 ∨ ry < 0
  · have htb : (rg1 < 0 || re < 0 || ry < 0) = true := by
      simp only [Bool.or_eq_true, decide_eq_true_eq]; rcases hbad1 with h | h | h <;> tauto
    rw [ite_eq_left htb] at hl; exact absurd hl (by decide)
  have hfb : ¬((rg1 < 0 || re < 0 || ry < 0) = true) := by
    simp only [Bool.or_eq_true, decide_eq_true_eq]; tauto
  rw [ite_eq_right hfb] at hl
  by_cases hbad2 : rg1 * rg1 > DBCert.S2 - g1 * g1
  · rw [ite_eq_left (by simp [hbad2])] at hl; exact absurd hl (by decide)
  rw [ite_eq_right (by simp [hbad2])] at hl
  push Not at hbad1 hbad2
  obtain ⟨hrg_nn, hre_nn, hry_nn⟩ := hbad1
  have hrg_le : (rg1 : ℝ) / DBCert.S ≤ rr g := by
    have h1 : (rg1 : ℝ) ^ 2 ≤ (DBCert.S2 : ℝ) - (g1 : ℝ) ^ 2 := by
      have : ((rg1 * rg1 : Int) : ℝ) ≤ ((DBCert.S2 - g1 * g1 : Int) : ℝ) := by exact_mod_cast hbad2
      push_cast at this; linarith
    rw [rr, ← Real.sqrt_sq (div_nonneg (by exact_mod_cast hrg_nn) hS.le)]
    apply Real.sqrt_le_sqrt
    have hg_sq : g ^ 2 ≤ ((g1 : ℝ) / DBCert.S) ^ 2 := by nlinarith only [hg_nn, hg1]
    rw [div_pow, hS2_eq] at hg_sq ⊢
    have : ((rg1 : ℝ) ^ 2 + (g1 : ℝ) ^ 2) / (DBCert.S2 : ℝ) ≤ 1 := by
      rw [div_le_one (by unfold DBCert.S2; norm_num)]; linarith
    rw [add_div] at this; linarith
  have hrg_ab : rr g ≤ a + b := by
    rw [rr, ← Real.sqrt_sq (add_nonneg ha_nn hb_nn)]
    exact Real.sqrt_le_sqrt (by linarith)
  set a0e : Int := max a0 (rg1 - b1)
  set b0e : Int := max b0 (rg1 - a1)
  have ha0e : (a0e : ℝ) / DBCert.S ≤ a := by
    have h1 : (a0e : ℝ) = max (a0 : ℝ) ((rg1 : ℝ) - (b1 : ℝ)) := by simp [a0e]
    rw [h1, ← max_div_div_right hS.le]; exact max_le ha0 (by rw [sub_div]; linarith)
  have hb0e : (b0e : ℝ) / DBCert.S ≤ b := by
    have h1 : (b0e : ℝ) = max (b0 : ℝ) ((rg1 : ℝ) - (a1 : ℝ)) := by simp [b0e]
    rw [h1, ← max_div_div_right hS.le]; exact max_le hb0 (by rw [sub_div]; linarith)
  have ha0e_nn : 0 ≤ a0e := le_trans ha0_nn (le_max_left _ _)
  have hb0e_nn : 0 ≤ b0e := le_trans hb0_nn (le_max_left _ _)
  split at hl
  · rename_i hemp
    exfalso
    simp only [Bool.or_eq_true, decide_eq_true_eq] at hemp
    rcases hemp with h | h
    · have : (a0e : ℝ) ≤ (a1 : ℝ) := by
        have := ha0e.trans ha1; rwa [div_le_div_iff_of_pos_right hS] at this
      exact absurd (by exact_mod_cast this : a0e ≤ a1) (not_le.mpr h)
    · have : (b0e : ℝ) ≤ (b1 : ℝ) := by
        have := hb0e.trans hb1; rwa [div_le_div_iff_of_pos_right hS] at this
      exact absurd (by exact_mod_cast this : b0e ≤ b1) (not_le.mpr h)
  split at hl
  · exact absurd hl (by decide)
  rename_i hre_bad
  split at hl
  · exact absurd hl (by decide)
  rename_i hry_bad
  simp only [not_lt] at hre_bad hry_bad
  split at hl
  · rename_i hd0
    exfalso
    simp only [Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq] at hd0
    set sLo : Int := max 0 (max (a0e - b1) (b0e - a1))
    set d4Hi : Int := max 0 ((1024 - g0) * (DBCert.S - g0) - sLo * sLo)
    rcases hd0 with hd | hr
    · have hsLo_le : (sLo : ℝ) / DBCert.S ≤ |a - b| := by
        have h1 : (sLo : ℝ) = max 0 (max ((a0e : ℝ) - (b1 : ℝ)) ((b0e : ℝ) - (a1 : ℝ))) := by simp [sLo]
        rw [h1, ← max_div_div_right hS.le, ← max_div_div_right hS.le]
        simp only [zero_div, sub_div]
        refine max_le (abs_nonneg _) (max_le ?_ ?_)
        · exact (show (a0e : ℝ) / DBCert.S - (b1 : ℝ) / DBCert.S ≤ a - b by linarith).trans (le_abs_self _)
        · exact (show (b0e : ℝ) / DBCert.S - (a1 : ℝ) / DBCert.S ≤ -(a - b) by linarith).trans (neg_le_abs _)
      have hs_sq : ((sLo : ℝ) / DBCert.S) ^ 2 ≤ (a - b) ^ 2 := by
        have hsnn : (0 : ℝ) ≤ (sLo : ℝ) / DBCert.S := div_nonneg (by exact_mod_cast le_max_left 0 _) hS.le
        nlinarith only [hsnn, hsLo_le, sq_abs (a - b)]
      have hd_alg : 0 < (1 / 2 - g) * (1 - g) - (a - b) ^ 2 := by nlinarith only [hsep1, hneg]
      have hg_prod : (1 / 2 - g) * (1 - g) ≤ (1 / 2 - (g0 : ℝ) / DBCert.S) * (1 - (g0 : ℝ) / DBCert.S) := by
        nlinarith only [hg0, hglt]
      have hcalc : (1 / 2 - (g0 : ℝ) / DBCert.S) * (1 - (g0 : ℝ) / DBCert.S) - ((sLo : ℝ) / DBCert.S) ^ 2 =
          (((1024 - g0) * (DBCert.S - g0) - sLo * sLo : Int) : ℝ) / (DBCert.S : ℝ) ^ 2 := by
        push_cast; rw [hS_eq]; ring
      have hpos : (0 : ℝ) < (((1024 - g0) * (DBCert.S - g0) - sLo * sLo : Int) : ℝ) := by
        have hdiv_pos : (0 : ℝ) < (((1024 - g0) * (DBCert.S - g0) - sLo * sLo : Int) : ℝ) / (DBCert.S : ℝ) ^ 2 := by
          linarith
        exact (div_pos_iff_of_pos_right (pow_pos hS 2)).mp hdiv_pos
      have hmax : (0 : ℝ) < (d4Hi : ℝ) := by
        have hle' : (((1024 - g0) * (DBCert.S - g0) - sLo * sLo : Int) : ℝ) ≤ (d4Hi : ℝ) := by
          have := le_max_right (0 : Int) ((1024 - g0) * (DBCert.S - g0) - sLo * sLo)
          exact_mod_cast this
        linarith
      have : (d4Hi : ℝ) = 0 := by exact_mod_cast hd
      linarith
    · have hrR : 0 ≤ 3 * (DBCert.S : ℝ) * ((g0 : ℝ) - (DBCert.S : ℝ)) + 4 * ((a0e : ℝ) ^ 2 + (b0e : ℝ) ^ 2) := by
        have h' : ((0 : Int) : ℝ) ≤ ((3 * DBCert.S * (g0 - DBCert.S) + 4 * (a0e * a0e + b0e * b0e) : Int) : ℝ) := by
          exact_mod_cast hr
        push_cast at h'; linarith
      have ha2 : ((a0e : ℝ) / DBCert.S) ^ 2 ≤ a ^ 2 := by
        nlinarith only [ha0e, div_nonneg (by exact_mod_cast ha0e_nn : (0 : ℝ) ≤ a0e) hS.le]
      have hb2 : ((b0e : ℝ) / DBCert.S) ^ 2 ≤ b ^ 2 := by
        nlinarith only [hb0e, div_nonneg (by exact_mod_cast hb0e_nn : (0 : ℝ) ≤ b0e) hS.le]
      rw [div_pow] at ha2 hb2
      have hstep : 3 * (DBCert.S : ℝ) * ((g0 : ℝ) - DBCert.S) + 4 * ((a0e : ℝ) ^ 2 + (b0e : ℝ) ^ 2) =
          8 * (DBCert.S : ℝ) ^ 2 * ((3 : ℝ) / 8 * ((g0 : ℝ) / DBCert.S - 1) +
            (((a0e : ℝ) ^ 2 + (b0e : ℝ) ^ 2) / (DBCert.S : ℝ) ^ 2) / 2) := by rw [hS_eq]; ring
      have hpos8 : 0 < 8 * (DBCert.S : ℝ) ^ 2 := by positivity
      have hnn : 0 ≤ (3 : ℝ) / 8 * ((g0 : ℝ) / DBCert.S - 1) +
          (((a0e : ℝ) ^ 2 + (b0e : ℝ) ^ 2) / (DBCert.S : ℝ) ^ 2) / 2 := by
        nlinarith only [hrR, hstep, hpos8]
      rw [add_div] at hnn; linarith
  · exact leafOk_sound_main two g0 g1 a0e a1 b0e b1 c0 c1 re ry hS hS_eq hg0 hg1
      ha0e ha1 ha0e_nn hb0e hb1 hb0e_nn hc0 hc1 hc0_nn hc1_le hsep1 hneg hglt hh0 hh1 hsep2 hskip
      hre_nn hry_nn hre_bad hry_bad hl

private lemma checkCert_sound (two : Bool) (ct : DBCert.Cert) :
    ∀ (g0 g1 a0 a1 b0 b1 c0 c1 : Int),
    DBCert.checkCert two g0 g1 a0 a1 b0 b1 c0 c1 ct = true →
    0 ≤ g0 → g1 ≤ 1024 → 0 ≤ a0 → 0 ≤ b0 → 0 ≤ c0 → c1 ≤ 1256 →
    ∀ {g a b c h : ℝ},
    (g0 : ℝ) / DBCert.S ≤ g → g ≤ (g1 : ℝ) / DBCert.S →
    (a0 : ℝ) / DBCert.S ≤ a → a ≤ (a1 : ℝ) / DBCert.S →
    (b0 : ℝ) / DBCert.S ≤ b → b ≤ (b1 : ℝ) / DBCert.S →
    (c0 : ℝ) / DBCert.S ≤ c → c ≤ (c1 : ℝ) / DBCert.S →
    1 ≤ g ^ 2 + (a + b) ^ 2 →
    (3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2 < 0 →
    g < 1 / 2 → 1 / 2 ≤ h → h ≤ 1 → rr h ≤ b + c → rr (a - c) ≤ g + h →
    (if two then
      share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2))) * 2
     else
      share a b * (-(4 * ((3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2)))) <
      4 * ((3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2) +
        (if two then (23 / 10) * (h - 1 / 2) * (b - c) else 0) := by
  have hS : (0 : ℝ) < DBCert.S := by unfold DBCert.S; norm_num
  induction ct with
  | l rg re ry =>
    intro g0 g1 a0 a1 b0 b1 c0 c1 hok hg0n hg1l ha0n hb0n hc0n hc1l g a b c h
      hg0 hg1 ha0 ha1 hb0 hb1 hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
    exact leafOk_sound two g0 g1 a0 a1 b0 b1 c0 c1 rg re ry hok hg0 hg1 hg0n hg1l
      ha0 ha1 ha0n hb0 hb1 hb0n hc0 hc1 hc0n hc1l hsep1 hneg hglt hh0 hh1 hsep2 hskip
  | s0 lo hi ihl ihr =>
    intro g0 g1 a0 a1 b0 b1 c0 c1 hok hg0n hg1l ha0n hb0n hc0n hc1l g a b c h
      hg0 hg1 ha0 ha1 hb0 hb1 hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
    simp only [DBCert.checkCert, Bool.and_eq_true] at hok
    set m : Int := (g0 + g1) / 2
    have hg01 : g0 ≤ g1 := by
      have h : (g0 : ℝ) ≤ g1 := by nlinarith only [hS, hg0, hg1, div_le_div_iff_of_pos_right hS |>.mp (hg0.trans hg1)]
      exact_mod_cast h
    by_cases hm : g ≤ (m : ℝ) / DBCert.S
    · exact ihl g0 m a0 a1 b0 b1 c0 c1 hok.1 hg0n (by omega) ha0n hb0n hc0n hc1l
        hg0 hm ha0 ha1 hb0 hb1 hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
    · exact ihr m g1 a0 a1 b0 b1 c0 c1 hok.2 (by omega) hg1l ha0n hb0n hc0n hc1l
        (le_of_not_ge hm) hg1 ha0 ha1 hb0 hb1 hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
  | s1 lo hi ihl ihr =>
    intro g0 g1 a0 a1 b0 b1 c0 c1 hok hg0n hg1l ha0n hb0n hc0n hc1l g a b c h
      hg0 hg1 ha0 ha1 hb0 hb1 hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
    simp only [DBCert.checkCert, Bool.and_eq_true] at hok
    set m : Int := (a0 + a1) / 2
    have ha01 : a0 ≤ a1 := by
      have h : (a0 : ℝ) ≤ a1 := (div_le_div_iff_of_pos_right hS).mp (ha0.trans ha1)
      exact_mod_cast h
    by_cases hm : a ≤ (m : ℝ) / DBCert.S
    · exact ihl g0 g1 a0 m b0 b1 c0 c1 hok.1 hg0n hg1l ha0n hb0n hc0n hc1l
        hg0 hg1 ha0 hm hb0 hb1 hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
    · exact ihr g0 g1 m a1 b0 b1 c0 c1 hok.2 hg0n hg1l (by omega) hb0n hc0n hc1l
        hg0 hg1 (le_of_not_ge hm) ha1 hb0 hb1 hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
  | s2 lo hi ihl ihr =>
    intro g0 g1 a0 a1 b0 b1 c0 c1 hok hg0n hg1l ha0n hb0n hc0n hc1l g a b c h
      hg0 hg1 ha0 ha1 hb0 hb1 hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
    simp only [DBCert.checkCert, Bool.and_eq_true] at hok
    set m : Int := (b0 + b1) / 2
    have hb01 : b0 ≤ b1 := by
      have h : (b0 : ℝ) ≤ b1 := (div_le_div_iff_of_pos_right hS).mp (hb0.trans hb1)
      exact_mod_cast h
    by_cases hm : b ≤ (m : ℝ) / DBCert.S
    · exact ihl g0 g1 a0 a1 b0 m c0 c1 hok.1 hg0n hg1l ha0n hb0n hc0n hc1l
        hg0 hg1 ha0 ha1 hb0 hm hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
    · exact ihr g0 g1 a0 a1 m b1 c0 c1 hok.2 hg0n hg1l ha0n (by omega) hc0n hc1l
        hg0 hg1 ha0 ha1 (le_of_not_ge hm) hb1 hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
  | s3 lo hi ihl ihr =>
    intro g0 g1 a0 a1 b0 b1 c0 c1 hok hg0n hg1l ha0n hb0n hc0n hc1l g a b c h
      hg0 hg1 ha0 ha1 hb0 hb1 hc0 hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip
    simp only [DBCert.checkCert, Bool.and_eq_true] at hok
    set m : Int := (c0 + c1) / 2
    have hc01 : c0 ≤ c1 := by
      have h : (c0 : ℝ) ≤ c1 := (div_le_div_iff_of_pos_right hS).mp (hc0.trans hc1)
      exact_mod_cast h
    by_cases hm : c ≤ (m : ℝ) / DBCert.S
    · exact ihl g0 g1 a0 a1 b0 b1 c0 m hok.1 hg0n hg1l ha0n hb0n hc0n (by omega)
        hg0 hg1 ha0 ha1 hb0 hb1 hc0 hm hsep1 hneg hglt hh0 hh1 hsep2 hskip
    · exact ihr g0 g1 a0 a1 b0 b1 m c1 hok.2 hg0n hg1l ha0n hb0n (by omega) hc1l
        hg0 hg1 ha0 ha1 hb0 hb1 (le_of_not_ge hm) hc1 hsep1 hneg hglt hh0 hh1 hsep2 hskip

/-! ### Top-level DB2 theorems -/

lemma db2_one_sided {g a b c h : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1 / 2)
    (ha0 : 3183 / 10000 ≤ a) (ha1 : a ≤ 6124 / 10000)
    (hb0 : 3183 / 10000 ≤ b) (hb1 : b ≤ 6124 / 10000)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 31 / 100)
    (hsep1 : 1 ≤ g ^ 2 + (a + b) ^ 2)
    (hneg : (3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2 < 0)
    (hh0 : 1 / 2 ≤ h) (hsep2 : rr h ≤ b + c) (hskip : rr (a - c) ≤ g + h) :
    share a b * (-(3 : ℝ) / 8 * (g - 1) - (a ^ 2 + b ^ 2) / 2) <
      (3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2 := by
  by_cases hh1 : h ≤ 1
  · have hres := checkCert_sound false DBCert.c1All 0 1024 651 1256 651 1256 0 635 DBCert.c1All_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (g := g) (a := a) (b := b) (c := c) (h := h)
      (by unfold DBCert.S; norm_num; exact hg0)
      (by unfold DBCert.S; norm_num; exact hg1.le)
      (by unfold DBCert.S; norm_num; linarith)
      (by unfold DBCert.S; norm_num; linarith)
      (by unfold DBCert.S; norm_num; linarith)
      (by unfold DBCert.S; norm_num; linarith)
      (by unfold DBCert.S; norm_num; exact hc0)
      (by unfold DBCert.S; norm_num; linarith)
      hsep1 hneg hg1 hh0 hh1 hsep2 hskip
    simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at hres
    linarith
  · push Not at hh1
    have hD : share a b * (-(3 : ℝ) / 8 * (g - 1) - (a ^ 2 + b ^ 2) / 2) ≤ (28 / 100) * b ^ 2 :=
      share_deficit_le_28 hg0 hg1 ha0 ha1 hb0 hb1 hsep1 hneg.le
    have hR : b ^ 2 / 2 < (3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2 := by
      nlinarith only [hh1, sq_nonneg c]
    nlinarith only [hD, hR, sq_nonneg b]

lemma db2_two_sided {g a b c h : ℝ}
    (hg0 : 0 ≤ g) (hg1 : g < 1 / 2)
    (ha0 : 3183 / 10000 ≤ a) (ha1 : a ≤ 6124 / 10000)
    (hb0 : 3183 / 10000 ≤ b) (hb1 : b ≤ 6124 / 10000)
    (hc0 : 31 / 100 ≤ c) (hc1 : c ≤ 6124 / 10000)
    (hsep1 : 1 ≤ g ^ 2 + (a + b) ^ 2)
    (hneg : (3 : ℝ) / 8 * (g - 1) + (a ^ 2 + b ^ 2) / 2 < 0)
    (hh0 : 1 / 2 ≤ h) (hsep2 : rr h ≤ b + c) (hskip : rr (a - c) ≤ g + h) :
    2 * (share a b * (-(3 : ℝ) / 8 * (g - 1) - (a ^ 2 + b ^ 2) / 2)) <
      (3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2 + (23 / 40) * (h - 1 / 2) * (b - c) := by
  by_cases hh1 : h ≤ 1
  · have hres := checkCert_sound true DBCert.c2All 0 1024 651 1256 651 1256 634 1256 DBCert.c2All_ok
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (g := g) (a := a) (b := b) (c := c) (h := h)
      (by unfold DBCert.S; norm_num; exact hg0)
      (by unfold DBCert.S; norm_num; exact hg1.le)
      (by unfold DBCert.S; norm_num; linarith)
      (by unfold DBCert.S; norm_num; linarith)
      (by unfold DBCert.S; norm_num; linarith)
      (by unfold DBCert.S; norm_num; linarith)
      (by unfold DBCert.S; norm_num; linarith)
      (by unfold DBCert.S; norm_num; linarith)
      hsep1 hneg hg1 hh0 hh1 hsep2 hskip
    simp only [↓reduceIte] at hres
    linarith
  · push Not at hh1
    have hD : share a b * (-(3 : ℝ) / 8 * (g - 1) - (a ^ 2 + b ^ 2) / 2) ≤ (28 / 100) * b ^ 2 :=
      share_deficit_le_28 hg0 hg1 ha0 ha1 hb0 hb1 hsep1 hneg.le
    have hbc_lb : -(62 / 100 : ℝ) ≤ b - c := by linarith
    have hslope : 0 ≤ (3 / 8 : ℝ) + (23 / 40) * (b - c) := by linarith
    have hR1 : (3 : ℝ) / 8 * (1 - 1) + (b ^ 2 + c ^ 2) / 2 + (23 / 40) * (1 - 1 / 2) * (b - c) <
        (3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2 + (23 / 40) * (h - 1 / 2) * (b - c) := by
      have hpos : 0 < (3 / 8 : ℝ) + (23 / 40) * (b - c) := by linarith
      nlinarith only [hh1, hpos]
    have hR2 : 2 * ((28 / 100) * b ^ 2) ≤
        (b ^ 2 + c ^ 2) / 2 + (23 / 40) * (1 / 2) * (b - c) := by
      nlinarith only [hb0, hb1, hc0, hc1, sq_nonneg (c - 31 / 100), sq_nonneg (b - 3183 / 10000)]
    linarith

lemma db2_two_sided_zero {b c h : ℝ}
    (hb0 : 31 / 100 ≤ b) (_hb1 : b ≤ 613 / 1000)
    (hc0 : 31 / 100 ≤ c) (hc1 : c ≤ 613 / 1000)
    (hh0 : 1 / 2 ≤ h) (hsep2 : rr h ≤ b + c)
    (hne : ¬(h = 1 / 2 ∧ b = hVal ∧ c = hVal)) :
    0 < (3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2 + (23 / 40) * (h - 1 / 2) * (b - c) := by
  by_cases hh1 : h = 1 / 2
  · subst hh1
    have hsq : 3 / 4 ≤ (b + c) ^ 2 := by
      have := pow_le_pow_left₀ (rr_nonneg (1 / 2)) hsep2 2
      rw [rr_sq (by norm_num)] at this; linarith
    have hge : 0 ≤ (3 : ℝ) / 8 * (1 / 2 - 1) + (b ^ 2 + c ^ 2) / 2 := by
      nlinarith only [hsq, sq_nonneg (b - c)]
    simp only [sub_self, zero_mul, mul_zero, add_zero]
    refine lt_of_le_of_ne hge fun h0 => hne ⟨rfl, ?_, ?_⟩
    · have h0' : (3 : ℝ) / 8 * (1 / 2 - 1) + (b ^ 2 + c ^ 2) / 2 = 0 := h0.symm
      have hbc : b = c := by nlinarith only [h0', hsq, sq_nonneg (b - c)]
      have hb2 : b ^ 2 = hVal ^ 2 := by rw [hVal_sq]; rw [hbc] at h0'; linarith
      nlinarith only [hb0, hVal_pos, hb2]
    · have h0' : (3 : ℝ) / 8 * (1 / 2 - 1) + (b ^ 2 + c ^ 2) / 2 = 0 := h0.symm
      have hbc : b = c := by nlinarith only [h0', hsq, sq_nonneg (b - c)]
      have hc2 : c ^ 2 = hVal ^ 2 := by rw [hVal_sq]; rw [← hbc] at h0'; linarith
      nlinarith only [hc0, hVal_pos, hc2]
  · have hhp : 1 / 2 < h := lt_of_le_of_ne hh0 (Ne.symm hh1)
    by_cases h71 : h ≤ 71 / 100
    · have hsq : 1 - h ^ 2 ≤ (b + c) ^ 2 := by
        have := pow_le_pow_left₀ (rr_nonneg h) hsep2 2
        rw [rr_sq (by rw [abs_of_nonneg (by linarith)]; linarith)] at this; exact this
      nlinarith only [hhp, h71, hsq, sq_nonneg ((b - c) + (23 / 20) * (h - 1 / 2))]
    · push Not at h71
      by_cases h73 : h ≤ 73 / 100
      · have hsq : 1 - h ^ 2 ≤ (b + c) ^ 2 := by
          have := pow_le_pow_left₀ (rr_nonneg h) hsep2 2
          rw [rr_sq (by rw [abs_of_nonneg (by linarith)]; linarith)] at this; exact this
        have hbc_ge : 683 / 1000 ≤ b + c := by
          have hnn : 0 ≤ b + c := by linarith
          nlinarith only [hsq, hhp, h73, hnn]
        have hslope : 0 < (3 : ℝ) / 8 + (23 / 40) * (b - c) := by linarith
        have hlow : (3 : ℝ) / 8 * (71 / 100 - 1) + (b ^ 2 + c ^ 2) / 2 +
            (23 / 40) * (71 / 100 - 1 / 2) * (b - c) <
            (3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2 + (23 / 40) * (h - 1 / 2) * (b - c) := by
          nlinarith only [h71, hslope]
        nlinarith only [hlow, hb0, hbc_ge, sq_nonneg (b - 31 / 100), sq_nonneg (c - 373 / 1000)]
      · push Not at h73
        by_cases h75 : h ≤ 75 / 100
        · have hsq : 1 - h ^ 2 ≤ (b + c) ^ 2 := by
            have := pow_le_pow_left₀ (rr_nonneg h) hsep2 2
            rw [rr_sq (by rw [abs_of_nonneg (by linarith)]; linarith)] at this; exact this
          have hbc_ge : 661 / 1000 ≤ b + c := by
            have hnn : 0 ≤ b + c := by linarith
            nlinarith only [hsq, h73, h75, hnn]
          have hslope : 0 < (3 : ℝ) / 8 + (23 / 40) * (b - c) := by linarith
          have hlow : (3 : ℝ) / 8 * (73 / 100 - 1) + (b ^ 2 + c ^ 2) / 2 +
              (23 / 40) * (73 / 100 - 1 / 2) * (b - c) <
              (3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2 + (23 / 40) * (h - 1 / 2) * (b - c) := by
            nlinarith only [h73, hslope]
          nlinarith only [hlow, hb0, hbc_ge, sq_nonneg (b - 31 / 100), sq_nonneg (c - 351 / 1000)]
        · push Not at h75
          have hslope : 0 < (3 : ℝ) / 8 + (23 / 40) * (b - c) := by linarith
          have hlow : (3 : ℝ) / 8 * (75 / 100 - 1) + (b ^ 2 + c ^ 2) / 2 +
              (23 / 40) * (75 / 100 - 1 / 2) * (b - c) <
              (3 : ℝ) / 8 * (h - 1) + (b ^ 2 + c ^ 2) / 2 + (23 / 40) * (h - 1 / 2) * (b - c) := by
            nlinarith only [h75, hslope]
          nlinarith only [hlow, hb0, hc0, sq_nonneg (b - 31 / 100), sq_nonneg (c - 31 / 100)]


end GeoHardJunction
