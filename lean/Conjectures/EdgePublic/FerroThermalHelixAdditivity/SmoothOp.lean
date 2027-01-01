import Mathlib
import Conjectures.EdgePublic.FerroPermutationComparison
import Conjectures.EdgePublic.FerroSingleDeficitEntropy.SpinSpace
import Conjectures.EdgePublic.FerroSpinGapUniformSectors

open scoped BigOperators Real Matrix Classical
open Filter Topology
open Conjectures.EdgePublic.FerroSingleDeficitEntropy

/-!
Smoothed Laplacian operator `V` and box-partitioned upper/lower operator inequalities
for the thermal helicity additivity proof, following Chapter 30 of
LUOLINGc325/EDGE-Public papers/quantum-ferromagnets-cycles-diffusion/V08/paper.md.
-/

namespace FerroHelix

section StepDist

open FerroPermCmp

/-- Support `±{n, n+1, ..., 2n}` of the symmetric smoothing step `Z`. -/
def stepSupp (n : ℕ) : Finset ℤ :=
  Finset.Icc (n : ℤ) (2 * n) ∪ Finset.Icc (-(2 * n : ℤ)) (-(n : ℤ))

lemma stepSupp_disjoint {n : ℕ} (hn : 1 ≤ n) :
    Disjoint (Finset.Icc (n : ℤ) (2 * n)) (Finset.Icc (-(2 * n : ℤ)) (-(n : ℤ))) := by
  rw [Finset.disjoint_left]
  intro z h1 h2
  simp only [Finset.mem_Icc] at h1 h2
  omega

lemma stepSupp_card {n : ℕ} (hn : 1 ≤ n) : (stepSupp n).card = 2 * (n + 1) := by
  rw [stepSupp, Finset.card_union_of_disjoint (stepSupp_disjoint hn), Int.card_Icc, Int.card_Icc]
  omega

lemma stepSupp_neg {n : ℕ} {z : ℤ} : -z ∈ stepSupp n ↔ z ∈ stepSupp n := by
  simp only [stepSupp, Finset.mem_union, Finset.mem_Icc]
  constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
  · right; omega
  · left; omega
  · right; omega
  · left; omega

lemma stepSupp_abs_bounds {n : ℕ} {z : ℤ} (hz : z ∈ stepSupp n) :
    (n : ℝ) ≤ |(z : ℝ)| ∧ |(z : ℝ)| ≤ 2 * (n : ℝ) := by
  simp only [stepSupp, Finset.mem_union, Finset.mem_Icc] at hz
  rcases hz with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have h1r : (n : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
    have h2r : (z : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast h2
    rw [abs_of_nonneg (by linarith only [h1r, Nat.cast_nonneg (α := ℝ) n])]
    exact ⟨h1r, h2r⟩
  · have h1r : -2 * (n : ℝ) ≤ (z : ℝ) := by exact_mod_cast h1
    have h2r : (z : ℝ) ≤ -(n : ℝ) := by exact_mod_cast h2
    rw [abs_of_nonpos (by linarith only [h2r, Nat.cast_nonneg (α := ℝ) n])]
    exact ⟨by linarith only [h2r], by linarith only [h1r]⟩

/-- Uniform probability distribution on `stepSupp n`. -/
noncomputable def stepProb (n : ℕ) (z : ℤ) : ℝ :=
  if z ∈ stepSupp n then ((2 * (n + 1) : ℕ) : ℝ)⁻¹ else 0

lemma stepProb_nonneg (n : ℕ) (z : ℤ) : 0 ≤ stepProb n z := by
  unfold stepProb; split_ifs <;> positivity

lemma stepProb_neg (n : ℕ) (z : ℤ) : stepProb n (-z) = stepProb n z := by
  unfold stepProb; simp [stepSupp_neg]

lemma stepProb_sum_one {n : ℕ} (hn : 1 ≤ n) : ∑ z ∈ stepSupp n, stepProb n z = 1 := by
  have h1 : ∀ z ∈ stepSupp n, stepProb n z = ((2 * (n + 1) : ℕ) : ℝ)⁻¹ :=
    fun z hz => by simp [stepProb, hz]
  rw [Finset.sum_congr rfl h1, Finset.sum_const, stepSupp_card hn, nsmul_eq_mul]
  exact mul_inv_cancel₀ (by positivity)

lemma stepProb_sum_even {n : ℕ} (hn : 1 ≤ n) (f : ℤ → ℝ) (hf : ∀ z, f (-z) = f z) :
    ∑ z ∈ stepSupp n, stepProb n z * f z =
      ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc (n : ℤ) (2 * n), f k := by
  rw [stepSupp, Finset.sum_union (stepSupp_disjoint hn)]
  have hneg : ∑ z ∈ Finset.Icc (-(2 * n : ℤ)) (-(n : ℤ)), stepProb n z * f z =
      ∑ z ∈ Finset.Icc (n : ℤ) (2 * n), stepProb n z * f z := by
    refine Finset.sum_bij (fun z _ => -z) ?_ ?_ ?_ ?_
    · intro z hz; simp only [Finset.mem_Icc] at hz ⊢; omega
    · intro _ _ _ _ h; omega
    · intro z hz; exact ⟨-z, by simp only [Finset.mem_Icc] at hz ⊢; omega, neg_neg z⟩
    · intro z _; rw [stepProb_neg, hf]
  rw [hneg, ← two_mul, Finset.mul_sum]
  have hpt : ∀ k ∈ Finset.Icc (n : ℤ) (2 * n),
      2 * (stepProb n k * f k) = ((n + 1 : ℕ) : ℝ)⁻¹ * f k := by
    intro k hk
    have hmem : k ∈ stepSupp n := Finset.mem_union_left _ hk
    simp only [stepProb, hmem, ite_true]
    have hne : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast; field_simp
  rw [Finset.sum_congr rfl hpt, ← Finset.mul_sum]

/-- Second moment `s^2 = E[Z^2]`. -/
noncomputable def stepVar (n : ℕ) : ℝ :=
  ∑ z ∈ stepSupp n, stepProb n z * (z : ℝ) ^ 2

lemma stepVar_bounds {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) ^ 2 ≤ stepVar n ∧ stepVar n ≤ 4 * (n : ℝ) ^ 2 := by
  have h1 : ∀ z ∈ stepSupp n, (n : ℝ) ^ 2 ≤ (z : ℝ) ^ 2 ∧ (z : ℝ) ^ 2 ≤ 4 * (n : ℝ) ^ 2 := by
    intro z hz
    have ⟨hl, hu⟩ := stepSupp_abs_bounds hz
    have hsq : |(z : ℝ)| ^ 2 = (z : ℝ) ^ 2 := sq_abs _
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    constructor
    · have := pow_le_pow_left₀ hn0 hl 2; linarith only [this, hsq]
    · have := pow_le_pow_left₀ (abs_nonneg _) hu 2; linarith only [this, hsq]
  constructor
  · calc (n : ℝ) ^ 2 = (∑ z ∈ stepSupp n, stepProb n z) * (n : ℝ) ^ 2 := by
          rw [stepProb_sum_one hn, one_mul]
      _ = ∑ z ∈ stepSupp n, stepProb n z * (n : ℝ) ^ 2 := Finset.sum_mul _ _ _
      _ ≤ stepVar n := Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left (h1 z hz).1 (stepProb_nonneg n z)
  · calc stepVar n ≤ ∑ z ∈ stepSupp n, stepProb n z * (4 * (n : ℝ) ^ 2) :=
          Finset.sum_le_sum fun z hz =>
            mul_le_mul_of_nonneg_left (h1 z hz).2 (stepProb_nonneg n z)
      _ = (∑ z ∈ stepSupp n, stepProb n z) * (4 * (n : ℝ) ^ 2) := (Finset.sum_mul _ _ _).symm
      _ = 4 * (n : ℝ) ^ 2 := by rw [stepProb_sum_one hn, one_mul]

lemma stepFirst_le {n : ℕ} (hn : 1 ≤ n) :
    ∑ z ∈ stepSupp n, stepProb n z * |(z : ℝ)| ≤ 2 * (n : ℝ) := by
  calc ∑ z ∈ stepSupp n, stepProb n z * |(z : ℝ)|
      ≤ ∑ z ∈ stepSupp n, stepProb n z * (2 * (n : ℝ)) :=
        Finset.sum_le_sum fun z hz =>
          mul_le_mul_of_nonneg_left (stepSupp_abs_bounds hz).2 (stepProb_nonneg n z)
    _ = (∑ z ∈ stepSupp n, stepProb n z) * (2 * (n : ℝ)) := (Finset.sum_mul _ _ _).symm
    _ = 2 * (n : ℝ) := by rw [stepProb_sum_one hn, one_mul]

private lemma one_sub_cos_le_half_sq' (u : ℝ) : 1 - Real.cos u ≤ u ^ 2 / 2 := by
  have h1 : 1 - Real.cos u = 2 * Real.sin (u / 2) ^ 2 := by
    have hc : Real.cos u = Real.cos (2 * (u / 2)) := by congr 1; ring
    rw [hc, Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq (u / 2)]
  have h2 : Real.sin (u / 2) ^ 2 ≤ (u / 2) ^ 2 := by
    rw [← sq_abs (Real.sin (u / 2)), ← sq_abs (u / 2)]
    exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
  linarith only [h1, h2]

private lemma one_sub_cos_ge_quartic {u : ℝ} (hu : 0 ≤ u) :
    u ^ 2 / 2 - u ^ 4 / 24 ≤ 1 - Real.cos u := by
  have hg1_d : ∀ x : ℝ, HasDerivAt (fun t => Real.sin t - t + t ^ 3 / 6)
      (Real.cos x - 1 + x ^ 2 / 2) x := fun x =>
    (((Real.hasDerivAt_sin x).sub (hasDerivAt_id x)).add
      ((hasDerivAt_pow 3 x).div_const 6)).congr_deriv (by push_cast; ring)
  have hg1_nn : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.sin x - x + x ^ 3 / 6 := fun x hx => by
    have hmono : Monotone (fun t => Real.sin t - t + t ^ 3 / 6) :=
      monotone_of_deriv_nonneg (fun y => (hg1_d y).differentiableAt)
        (fun y => by rw [(hg1_d y).deriv]; linarith only [one_sub_cos_le_half_sq' y])
    have := hmono hx; norm_num at this; exact this
  have hg2_d : ∀ x : ℝ, HasDerivAt (fun t => 1 - Real.cos t - t ^ 2 / 2 + t ^ 4 / 24)
      (Real.sin x - x + x ^ 3 / 6) x := fun x =>
    ((((hasDerivAt_const x (1 : ℝ)).sub (Real.hasDerivAt_cos x)).sub
      ((hasDerivAt_pow 2 x).div_const 2)).add
      ((hasDerivAt_pow 4 x).div_const 24)).congr_deriv (by push_cast; ring)
  have hg2_mono : MonotoneOn (fun t => 1 - Real.cos t - t ^ 2 / 2 + t ^ 4 / 24) (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y _ => (hg2_d y).continuousAt.continuousWithinAt)
      (fun y _ => (hg2_d y).differentiableAt.differentiableWithinAt)
      (fun y hy => by rw [(hg2_d y).deriv]; exact hg1_nn y (interior_subset hy))
  have := hg2_mono (show (0 : ℝ) ∈ Set.Ici 0 from Set.mem_Ici.mpr le_rfl) hu hu
  norm_num at this; linarith only [this]

private lemma sum_cos_arith_bound {t : ℝ} (ht0 : 0 < t) (htpi : t ≤ Real.pi) (n : ℕ) :
    |∑ k ∈ Finset.Icc (n : ℤ) (2 * n), Real.cos (t * (k : ℝ))| ≤ Real.pi / t := by
  have hsin_pos : 0 < Real.sin (t / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith only [ht0]) (by linarith only [htpi, Real.pi_pos])
  have hsin_lb : t / Real.pi ≤ Real.sin (t / 2) := by
    have h1 := Real.mul_le_sin (show 0 ≤ t / 2 by linarith only [ht0])
      (show t / 2 ≤ Real.pi / 2 by linarith only [htpi])
    have he : 2 / Real.pi * (t / 2) = t / Real.pi := by field_simp
    linarith only [h1, he]
  have htele : 2 * Real.sin (t / 2) * ∑ k ∈ Finset.Icc (n : ℤ) (2 * n), Real.cos (t * (k : ℝ)) =
      Real.sin (t * (2 * (n : ℝ) + 1 / 2)) - Real.sin (t * ((n : ℝ) - 1 / 2)) := by
    have hpt : ∀ k : ℤ, 2 * Real.sin (t / 2) * Real.cos (t * (k : ℝ)) =
        Real.sin (t * ((k : ℝ) + 1 / 2)) - Real.sin (t * ((k : ℝ) - 1 / 2)) := by
      intro k
      have h1 : t * ((k : ℝ) + 1 / 2) = t * (k : ℝ) + t / 2 := by ring
      have h2 : t * ((k : ℝ) - 1 / 2) = t * (k : ℝ) - t / 2 := by ring
      rw [h1, h2, Real.sin_add, Real.sin_sub]; ring
    rw [Finset.mul_sum, Finset.sum_congr rfl fun k _ => hpt k]
    have hbij : ∑ k ∈ Finset.Icc (n : ℤ) (2 * n),
        (Real.sin (t * ((k : ℝ) + 1 / 2)) - Real.sin (t * ((k : ℝ) - 1 / 2))) =
        ∑ j ∈ Finset.range (n + 1),
          (Real.sin (t * ((n : ℝ) - 1 / 2 + ((j + 1 : ℕ) : ℝ))) -
           Real.sin (t * ((n : ℝ) - 1 / 2 + (j : ℝ)))) := by
      refine Finset.sum_bij (fun k _ => (k - (n : ℤ)).toNat) ?_ ?_ ?_ ?_
      · intro k hk; simp only [Finset.mem_Icc] at hk; rw [Finset.mem_range]; omega
      · intro k1 hk1 k2 hk2 h; simp only [Finset.mem_Icc] at hk1 hk2; omega
      · intro j hj; rw [Finset.mem_range] at hj
        exact ⟨(n : ℤ) + j, by simp only [Finset.mem_Icc]; omega, by omega⟩
      · intro k hk; simp only [Finset.mem_Icc] at hk
        have hcast : ((k - (n : ℤ)).toNat : ℝ) = (k : ℝ) - (n : ℝ) := by
          have : ((k - (n : ℤ)).toNat : ℤ) = k - (n : ℤ) := by omega
          exact_mod_cast this
        have h1 : (n : ℝ) - 1 / 2 + (((k - (n : ℤ)).toNat + 1 : ℕ) : ℝ) = (k : ℝ) + 1 / 2 := by
          push_cast; rw [hcast]; ring
        have h2 : (n : ℝ) - 1 / 2 + ((k - (n : ℤ)).toNat : ℝ) = (k : ℝ) - 1 / 2 := by
          rw [hcast]; ring
        rw [h1, h2]
    rw [hbij, Finset.sum_range_sub (fun j => Real.sin (t * ((n : ℝ) - 1 / 2 + (j : ℝ)))) (n + 1)]
    push_cast; ring_nf
  have habs : 2 * Real.sin (t / 2) * |∑ k ∈ Finset.Icc (n : ℤ) (2 * n), Real.cos (t * (k : ℝ))| ≤ 2 := by
    have h2s : 0 < 2 * Real.sin (t / 2) := by linarith only [hsin_pos]
    have heq : 2 * Real.sin (t / 2) * |∑ k ∈ Finset.Icc (n : ℤ) (2 * n), Real.cos (t * (k : ℝ))| =
        |2 * Real.sin (t / 2) * ∑ k ∈ Finset.Icc (n : ℤ) (2 * n), Real.cos (t * (k : ℝ))| := by
      conv_rhs => rw [abs_mul, abs_of_pos h2s]
    rw [heq, htele]
    calc |Real.sin (t * (2 * (n : ℝ) + 1 / 2)) - Real.sin (t * ((n : ℝ) - 1 / 2))|
        ≤ |Real.sin (t * (2 * (n : ℝ) + 1 / 2))| + |Real.sin (t * ((n : ℝ) - 1 / 2))| := abs_sub _ _
      _ ≤ 1 + 1 := by linarith only [Real.abs_sin_le_one (t * (2 * (n : ℝ) + 1 / 2)),
          Real.abs_sin_le_one (t * ((n : ℝ) - 1 / 2))]
      _ = 2 := by norm_num
  have h1 : |∑ k ∈ Finset.Icc (n : ℤ) (2 * n), Real.cos (t * (k : ℝ))| ≤ 1 / Real.sin (t / 2) := by
    rw [le_div_iff₀ hsin_pos]; linarith only [habs]
  exact h1.trans ((one_div_le_one_div_of_le (div_pos ht0 Real.pi_pos) hsin_lb).trans_eq (one_div_div _ _))

private lemma exists_subinterval_away_two_pi {a0 b0 δ : ℝ} (hδ : 0 < δ)
    (hδ_lt : 4 * δ < Real.pi) (hlen : a0 + 4 * δ ≤ b0) :
    ∃ a : ℝ, a0 ≤ a ∧ a + δ ≤ b0 ∧ ∀ u ∈ Set.Icc a (a + δ), (δ / 4) ^ 2 ≤ 1 - Real.cos u := by
  have hbad : ∀ u : ℝ, 1 - Real.cos u < (δ / 4) ^ 2 → ∃ m : ℤ, |u - m * (2 * Real.pi)| < δ := by
    intro u hu
    let m : ℤ := round (u / (2 * Real.pi))
    refine ⟨m, ?_⟩
    set d : ℝ := u - m * (2 * Real.pi)
    have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
    have hd_le : |d| ≤ Real.pi := by
      have h1 := abs_sub_round (u / (2 * Real.pi))
      have h2 : |d| = 2 * Real.pi * |u / (2 * Real.pi) - m| := by
        calc |d| = |2 * Real.pi * (u / (2 * Real.pi) - m)| := by congr 1; dsimp [d]; field_simp
          _ = 2 * Real.pi * |u / (2 * Real.pi) - m| := by rw [abs_mul, abs_of_pos h2pi]
      rw [h2]
      calc 2 * Real.pi * |u / (2 * Real.pi) - m| ≤ 2 * Real.pi * (1 / 2) :=
            mul_le_mul_of_nonneg_left h1 h2pi.le
        _ = Real.pi := by ring
    have hcos_d : Real.cos u = Real.cos d := by
      rw [show u = d + (m : ℤ) * (2 * Real.pi) by dsimp [d]; ring, Real.cos_add_int_mul_two_pi]
    have hd_half : |d| / 2 ≤ Real.pi / 2 := by linarith only [hd_le]
    have hsin_lb : |d| / Real.pi ≤ |Real.sin (d / 2)| := by
      have h1 := Real.mul_le_sin (show 0 ≤ |d| / 2 by positivity) hd_half
      have h2 : |Real.sin (d / 2)| = Real.sin (|d| / 2) := by
        rcases le_or_gt 0 d with h | h
        · rw [abs_of_nonneg h] at hd_half ⊢
          exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith only [h])
            (by linarith only [hd_half, Real.pi_pos]))
        · rw [abs_of_neg h] at hd_half ⊢
          have hsn : 0 ≤ Real.sin (-d / 2) := Real.sin_nonneg_of_nonneg_of_le_pi
            (by linarith only [h]) (by linarith only [hd_half, Real.pi_pos])
          rw [show -d / 2 = -(d / 2) by ring, Real.sin_neg] at hsn ⊢
          exact abs_of_nonpos (by linarith only [hsn])
      have he : 2 / Real.pi * (|d| / 2) = |d| / Real.pi := by field_simp
      rw [h2]; linarith only [h1, he]
    have hlb : 2 * (|d| / Real.pi) ^ 2 ≤ 1 - Real.cos d := by
      have h1 : 1 - Real.cos d = 2 * Real.sin (d / 2) ^ 2 := by
        have hc : Real.cos d = Real.cos (2 * (d / 2)) := by congr 1; ring
        rw [hc, Real.cos_two_mul]; linarith only [Real.sin_sq_add_cos_sq (d / 2)]
      have h2 : (|d| / Real.pi) ^ 2 ≤ |Real.sin (d / 2)| ^ 2 :=
        pow_le_pow_left₀ (by positivity) hsin_lb 2
      rw [sq_abs] at h2; linarith only [h1, h2]
    have h1 : (|d| / Real.pi) ^ 2 < (δ / 4) ^ 2 / 2 := by linarith only [hlb, hcos_d, hu]
    have hpi_lt : Real.pi ^ 2 < 32 := by
      have := mul_lt_mul Real.pi_lt_four (le_of_lt Real.pi_lt_four) Real.pi_pos (by norm_num)
      linarith only [this]
    have hsq : |d| ^ 2 < δ ^ 2 := by
      calc |d| ^ 2 = (|d| / Real.pi) ^ 2 * Real.pi ^ 2 := by field_simp
        _ < ((δ / 4) ^ 2 / 2) * 32 := mul_lt_mul h1 hpi_lt.le (by positivity) (by positivity)
        _ = δ ^ 2 := by ring
    exact lt_of_pow_lt_pow_left₀ 2 hδ.le hsq
  by_contra hnone
  push Not at hnone
  obtain ⟨u1, hu1, hb1⟩ := hnone a0 le_rfl (by linarith only [hδ, hlen])
  obtain ⟨u2, hu2, hb2⟩ := hnone (a0 + 3 * δ) (by linarith only [hδ]) (by linarith only [hlen])
  obtain ⟨m1, hm1⟩ := hbad u1 hb1
  obtain ⟨m2, hm2⟩ := hbad u2 hb2
  have hu1' := Set.mem_Icc.mp hu1
  have hu2' := Set.mem_Icc.mp hu2
  have hd_lo : 2 * δ ≤ u2 - u1 := by linarith only [hu1'.2, hu2'.1]
  have hd_hi : u2 - u1 ≤ 4 * δ := by linarith only [hu1'.1, hu2'.2]
  have h2pi : (0 : ℝ) < 2 * Real.pi := by positivity
  have hm_eq : m1 = m2 := by
    have habs : |((m2 - m1 : ℤ) : ℝ) * (2 * Real.pi)| < 6 * δ := by
      have heq : ((m2 - m1 : ℤ) : ℝ) * (2 * Real.pi) =
          (u2 - u1) - (u2 - m2 * (2 * Real.pi)) + (u1 - m1 * (2 * Real.pi)) := by
        push_cast; ring
      rw [heq]
      have htri1 := abs_add_le ((u2 - u1) - (u2 - m2 * (2 * Real.pi))) (u1 - m1 * (2 * Real.pi))
      have htri2 := abs_sub (u2 - u1) (u2 - m2 * (2 * Real.pi))
      have hdu : |u2 - u1| = u2 - u1 := abs_of_nonneg (by linarith only [hd_lo, hδ])
      linarith only [htri1, htri2, hdu, hd_hi, hm1, hm2]
    rw [abs_mul, abs_of_pos h2pi] at habs
    have hlt1r : |((m2 - m1 : ℤ) : ℝ)| < 1 := by
      have h6 : 6 * δ < 2 * Real.pi := by linarith only [hδ_lt, hδ]
      have hlt2 : |((m2 - m1 : ℤ) : ℝ)| * (2 * Real.pi) < 1 * (2 * Real.pi) := by linarith only [habs, h6]
      exact lt_of_mul_lt_mul_right hlt2 h2pi.le
    have hlt1 : |m2 - m1| < 1 := by exact_mod_cast hlt1r
    have h0 : m2 - m1 = 0 := Int.abs_lt_one_iff.mp hlt1
    omega
  subst hm_eq
  have hdiff : |u2 - u1| < 2 * δ := by
    have heq : u2 - u1 = (u2 - m1 * (2 * Real.pi)) - (u1 - m1 * (2 * Real.pi)) := by ring
    rw [heq]; linarith only [abs_sub (u2 - m1 * (2 * Real.pi)) (u1 - m1 * (2 * Real.pi)), hm1, hm2]
  rw [abs_of_nonneg (by linarith only [hd_lo, hδ])] at hdiff
  linarith only [hdiff, hd_lo]

/-- **Exact 3-case discrete Fourier lower bound** for `stepProb n`. -/
theorem stepProb_fourier_lb {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    {n : ℕ} {R : ℝ} (hR : 3 ≤ R)
    (hn_big : 300 ≤ (n : ℝ) * Real.sqrt (12 * η))
    (hsmall : 8 * Real.pi ^ 2 * ((n : ℝ) / R) ^ 2 ≤
      min ((Real.sqrt (12 * η) / 32) ^ 2 * (Real.sqrt (12 * η) / (128 * Real.pi))) (1 / 2))
    {t : ℝ} (ht_lo : 2 * Real.pi / R ≤ t) (ht_hi : t ≤ Real.pi) :
    (1 - η) * stepVar n * (1 - Real.cos (2 * Real.pi / R)) ≤
      ∑ z ∈ stepSupp n, stepProb n z * (1 - Real.cos (t * (z : ℝ))) := by
  set η1 : ℝ := Real.sqrt (12 * η)
  have hη1_pos : 0 < η1 := Real.sqrt_pos.mpr (by linarith only [hη])
  have hη1_sq : η1 ^ 2 = 12 * η := Real.sq_sqrt (by linarith only [hη])
  have hη1_lt_3 : η1 < 3 := by
    have h1 : η1 ^ 2 < 3 ^ 2 := by linarith only [hη1_sq, hη1]
    exact lt_of_pow_lt_pow_left₀ 2 (by norm_num) h1
  have hη1_lt_pi : η1 < Real.pi := lt_trans hη1_lt_3 Real.pi_gt_three
  have hn1 : 1 ≤ n := by
    have h1r : (1 : ℝ) ≤ (n : ℝ) := by
      have : (1 : ℝ) * η1 < 300 := by linarith only [hη1_lt_3]
      by_contra hlt; push Not at hlt
      have := mul_lt_mul_of_pos_right hlt hη1_pos
      linarith only [this, hn_big, hη1_lt_3]
    exact_mod_cast h1r
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn1
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) ht_lo
  have hvar_nn : 0 ≤ stepVar n := le_trans (sq_nonneg _) (stepVar_bounds hn1).1
  have hcos_nn : 0 ≤ 1 - Real.cos (2 * Real.pi / R) := by
    linarith only [Real.cos_le_one (2 * Real.pi / R)]
  have hlam_ub : stepVar n * (1 - Real.cos (2 * Real.pi / R)) ≤ 8 * Real.pi ^ 2 * ((n : ℝ) / R) ^ 2 := by
    calc stepVar n * (1 - Real.cos (2 * Real.pi / R))
        ≤ 4 * (n : ℝ) ^ 2 * ((2 * Real.pi / R) ^ 2 / 2) :=
          mul_le_mul (stepVar_bounds hn1).2 (one_sub_cos_le_half_sq' _) hcos_nn (by positivity)
      _ = 8 * Real.pi ^ 2 * ((n : ℝ) / R) ^ 2 := by ring
  by_cases hc1 : 2 * (n : ℝ) * t ≤ η1
  · have hpt : ∀ z ∈ stepSupp n,
        (1 - η) * (z : ℝ) ^ 2 * (t ^ 2 / 2) ≤ 1 - Real.cos (t * (z : ℝ)) := by
      intro z hz
      have hu : |t * (z : ℝ)| ≤ η1 := by
        rw [abs_mul, abs_of_pos ht0]
        exact (mul_le_mul_of_nonneg_left (stepSupp_abs_bounds hz).2 ht0.le).trans
          (by linarith only [hc1])
      have hc_eq : Real.cos (t * (z : ℝ)) = Real.cos |t * (z : ℝ)| := by
        rcases le_or_gt 0 (t * (z : ℝ)) with h | h
        · rw [abs_of_nonneg h]
        · rw [abs_of_neg h, Real.cos_neg]
      rw [hc_eq]
      have hq := one_sub_cos_ge_quartic (abs_nonneg (t * (z : ℝ)))
      have hu2 : |t * (z : ℝ)| ^ 2 = t ^ 2 * (z : ℝ) ^ 2 := by rw [sq_abs]; ring
      have hsq_le : |t * (z : ℝ)| ^ 2 ≤ η1 ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu 2
      have hu4 : |t * (z : ℝ)| ^ 4 ≤ 12 * η * |t * (z : ℝ)| ^ 2 := by
        rw [show |t * (z : ℝ)| ^ 4 = |t * (z : ℝ)| ^ 2 * |t * (z : ℝ)| ^ 2 by ring, ← hη1_sq]
        exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
      have h1 : (1 - η) * |t * (z : ℝ)| ^ 2 / 2 ≤ |t * (z : ℝ)| ^ 2 / 2 - |t * (z : ℝ)| ^ 4 / 24 := by
        linarith only [hu4]
      rw [hu2] at h1 hq
      linarith only [h1, hq]
    have hsum : (1 - η) * stepVar n * (t ^ 2 / 2) ≤
        ∑ z ∈ stepSupp n, stepProb n z * (1 - Real.cos (t * (z : ℝ))) := by
      calc (1 - η) * stepVar n * (t ^ 2 / 2)
          = ∑ z ∈ stepSupp n, stepProb n z * ((1 - η) * (z : ℝ) ^ 2 * (t ^ 2 / 2)) := by
              unfold stepVar; rw [Finset.mul_sum, Finset.sum_mul]
              exact Finset.sum_congr rfl fun _ _ => by ring
        _ ≤ _ := Finset.sum_le_sum fun z hz =>
              mul_le_mul_of_nonneg_left (hpt z hz) (stepProb_nonneg n z)
    have hlam_le_t : 1 - Real.cos (2 * Real.pi / R) ≤ t ^ 2 / 2 :=
      (one_sub_cos_le_half_sq' _).trans
        (div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ht_lo 2) (by norm_num))
    exact (mul_le_mul_of_nonneg_left hlam_le_t (mul_nonneg (by linarith only [hη1]) hvar_nn)).trans hsum
  · push Not at hc1
    rw [stepProb_sum_even hn1 (fun z => 1 - Real.cos (t * (z : ℝ)))
      (fun z => by push_cast; rw [mul_neg, Real.cos_neg])]
    by_cases hc2 : 2 * (n : ℝ) * t ≤ 8 * Real.pi
    · set δ : ℝ := η1 / 8
      have hδ_pos : 0 < δ := by positivity
      obtain ⟨a, ha1, ha2, ha_lb⟩ := exists_subinterval_away_two_pi
        (a0 := (n : ℝ) * t) (b0 := 2 * (n : ℝ) * t) hδ_pos
        (by dsimp [δ]; linarith only [hη1_lt_pi, hη1_pos])
        (by dsimp [δ]; linarith only [hc1, hη1_pos])
      let k0 : ℤ := ⌈a / t⌉
      let M : ℕ := Nat.floor (δ / t)
      have hcard_ge : (M : ℝ) * (δ / 4) ^ 2 ≤
          ∑ k ∈ Finset.Icc (n : ℤ) (2 * n), (1 - Real.cos (t * (k : ℝ))) := by
        let sub : Finset ℤ := Finset.Icc k0 (k0 + (M : ℤ) - 1)
        have hsub : sub ⊆ Finset.Icc (n : ℤ) (2 * n) := by
          intro k hk; simp only [sub, Finset.mem_Icc] at hk ⊢
          have hk0_ge : a / t ≤ (k0 : ℝ) := Int.le_ceil _
          have hk0_lt : (k0 : ℝ) < a / t + 1 := Int.ceil_lt_add_one _
          have hM_le : (M : ℝ) ≤ δ / t := Nat.floor_le (by positivity)
          have hlo : (n : ℝ) ≤ (k : ℝ) := by
            have h1 : (n : ℝ) ≤ a / t := (le_div_iff₀ ht0).mpr ha1
            have h2 : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            linarith only [h1, hk0_ge, h2]
          have hhi : (k : ℝ) ≤ 2 * (n : ℝ) := by
            have h1 : (k : ℝ) ≤ (k0 : ℝ) + (M : ℝ) - 1 := by exact_mod_cast hk.2
            have h2 : a / t + δ / t ≤ 2 * (n : ℝ) := by rw [← add_div, div_le_iff₀ ht0]; exact ha2
            linarith only [h1, hk0_lt, hM_le, h2]
          exact ⟨by exact_mod_cast hlo, by exact_mod_cast hhi⟩
        have hpt : ∀ k ∈ sub, (δ / 4) ^ 2 ≤ 1 - Real.cos (t * (k : ℝ)) := by
          intro k hk; simp only [sub, Finset.mem_Icc] at hk
          apply ha_lb
          have hk0_ge : a / t ≤ (k0 : ℝ) := Int.le_ceil _
          have hk0_lt : (k0 : ℝ) < a / t + 1 := Int.ceil_lt_add_one _
          have hM_le : (M : ℝ) ≤ δ / t := Nat.floor_le (by positivity)
          constructor
          · have h1 : (k0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk.1
            have := mul_le_mul_of_nonneg_left (hk0_ge.trans h1) ht0.le
            rwa [mul_div_cancel₀ _ ht0.ne'] at this
          · have h1 : (k : ℝ) ≤ (k0 : ℝ) + (M : ℝ) - 1 := by exact_mod_cast hk.2
            have := mul_le_mul_of_nonneg_left (show (k : ℝ) ≤ a / t + δ / t by
              linarith only [h1, hk0_lt, hM_le]) ht0.le
            rw [mul_add, mul_div_cancel₀ _ ht0.ne', mul_div_cancel₀ _ ht0.ne'] at this
            exact this
        have hcs : sub.card = M := by simp [sub, Int.card_Icc]
        calc (M : ℝ) * (δ / 4) ^ 2 = ∑ _k ∈ sub, (δ / 4) ^ 2 := by
              rw [Finset.sum_const, hcs, nsmul_eq_mul]
          _ ≤ ∑ k ∈ sub, (1 - Real.cos (t * (k : ℝ))) := Finset.sum_le_sum hpt
          _ ≤ ∑ k ∈ Finset.Icc (n : ℤ) (2 * n), (1 - Real.cos (t * (k : ℝ))) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sub_nonneg.mpr (Real.cos_le_one _)
      have hM_lb : (η1 / (128 * Real.pi)) * ((n + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by
        have hdt : η1 * (n : ℝ) / (32 * Real.pi) ≤ δ / t := by
          dsimp [δ]; rw [div_le_div_iff₀ (by positivity) ht0]
          have h1 : η1 * (n : ℝ) * t ≤ η1 * (4 * Real.pi) := by
            have := mul_le_mul_of_nonneg_left (show (n : ℝ) * t ≤ 4 * Real.pi by linarith only [hc2]) hη1_pos.le
            linarith only [this]
          linarith only [h1]
        have hfl : δ / t - 1 < (M : ℝ) := by linarith only [Nat.lt_floor_add_one (δ / t)]
        have h1_le : 1 ≤ η1 * (n : ℝ) / (64 * Real.pi) := by
          have hpi := Real.pi_pos
          have hpi4 := Real.pi_lt_four
          rw [le_div_iff₀ (by positivity)]
          linarith only [hn_big, hpi4]
        have hhalf : η1 * (n : ℝ) / (64 * Real.pi) ≤ δ / t - 1 := by
          have he2 : η1 * (n : ℝ) / (32 * Real.pi) = 2 * (η1 * (n : ℝ) / (64 * Real.pi)) := by ring
          linarith only [hdt, h1_le, he2]
        have hn2 : ((n + 1 : ℕ) : ℝ) ≤ 2 * (n : ℝ) := by
          have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
          push_cast; linarith only [this]
        have hmul := mul_le_mul_of_nonneg_left hn2 (show 0 ≤ η1 / (128 * Real.pi) by positivity)
        have he : η1 / (128 * Real.pi) * (2 * (n : ℝ)) = η1 * (n : ℝ) / (64 * Real.pi) := by ring
        linarith only [hmul, he, hhalf, hfl]
      have hfin : (η1 / 32) ^ 2 * (η1 / (128 * Real.pi)) ≤
          ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc (n : ℤ) (2 * n), (1 - Real.cos (t * (k : ℝ))) := by
        have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
        rw [inv_mul_eq_div, le_div_iff₀ hpos]
        have h1 : (δ / 4) ^ 2 = (η1 / 32) ^ 2 := by dsimp [δ]; ring
        have hmul := mul_le_mul_of_nonneg_right hM_lb (sq_nonneg (δ / 4))
        rw [h1] at hmul hcard_ge
        linarith only [hmul, hcard_ge]
      have hLHS_le : (1 - η) * stepVar n * (1 - Real.cos (2 * Real.pi / R)) ≤
          stepVar n * (1 - Real.cos (2 * Real.pi / R)) := by
        rw [mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg hvar_nn hcos_nn) (by linarith only [hη])
      exact hLHS_le.trans (hlam_ub.trans ((le_trans hsmall (min_le_left _ _)).trans hfin))
    · push Not at hc2
      have hsum_bd := sum_cos_arith_bound ht0 ht_hi n
      have hcos_avg : |((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc (n : ℤ) (2 * n), Real.cos (t * (k : ℝ))| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_pos (by positivity)]
        have h1 : Real.pi / t ≤ (n : ℝ) / 4 := by
          rw [div_le_div_iff₀ ht0 (by norm_num : (0 : ℝ) < 4)]; linarith only [hc2]
        have h2 : ((n + 1 : ℕ) : ℝ)⁻¹ * (Real.pi / t) ≤ 1 / 4 := by
          have hnle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by push_cast; linarith only []
          have hpos : (0 : ℝ) < (n + 1 : ℕ) := by positivity
          calc ((n + 1 : ℕ) : ℝ)⁻¹ * (Real.pi / t)
              ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ((n : ℝ) / 4) := mul_le_mul_of_nonneg_left h1 (by positivity)
            _ ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * (((n + 1 : ℕ) : ℝ) / 4) :=
                mul_le_mul_of_nonneg_left (by linarith only [hnle]) (by positivity)
            _ = 1 / 4 := by field_simp
        exact (mul_le_mul_of_nonneg_left hsum_bd (by positivity)).trans (by linarith only [h2])
      have hlhs : 1 / 2 ≤ ((n + 1 : ℕ) : ℝ)⁻¹ * ∑ k ∈ Finset.Icc (n : ℤ) (2 * n), (1 - Real.cos (t * (k : ℝ))) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Int.card_Icc, nsmul_eq_mul, mul_one, mul_sub]
        have hcard : ((2 * (n : ℤ) + 1 - (n : ℤ)).toNat : ℝ) = ((n + 1 : ℕ) : ℝ) := by
          have : (2 * (n : ℤ) + 1 - (n : ℤ)).toNat = n + 1 := by omega
          exact_mod_cast this
        rw [hcard, inv_mul_cancel₀ (by positivity)]
        linarith only [(abs_le.mp hcos_avg).2]
      have hLHS_le : (1 - η) * stepVar n * (1 - Real.cos (2 * Real.pi / R)) ≤
          stepVar n * (1 - Real.cos (2 * Real.pi / R)) := by
        rw [mul_assoc]
        exact mul_le_of_le_one_left (mul_nonneg hvar_nn hcos_nn) (by linarith only [hη])
      exact hLHS_le.trans (hlam_ub.trans ((le_trans hsmall (min_le_right _ _)).trans hlhs))

end StepDist

section SmoothOperator

open FerroPermCmp

private lemma int_natAbs_cast_eq_abs (δ : ℤ) : (δ.natAbs : ℝ) = |(δ : ℝ)| := by
  by_cases hδ : 0 ≤ δ
  · rw [abs_of_nonneg (by exact_mod_cast hδ)]
    have h : (δ.natAbs : ℤ) = δ := Int.natAbs_of_nonneg hδ
    rw [← Int.cast_natCast, h]
  · rw [abs_of_neg (by exact_mod_cast (show δ < 0 by omega))]
    have h : (δ.natAbs : ℤ) = -δ := by omega
    rw [← Int.cast_natCast, h, Int.cast_neg]

private lemma int_sub_natAbs_lt {a b m : ℕ} (ha : a < m) (hb : b < m) :
    ((a : ℤ) - (b : ℤ)).natAbs < m := by omega

private lemma int_sub_abs_le {a b m : ℕ} (ha : a < m) (hb : b < m) :
    |(((a : ℤ) - (b : ℤ) : ℤ) : ℝ)| ≤ (m : ℝ) := by
  have h1 : |((a : ℤ) - (b : ℤ))| ≤ (m : ℤ) := by
    rw [← Int.natCast_natAbs]; exact_mod_cast (int_sub_natAbs_lt ha hb).le
  exact_mod_cast h1

private lemma torus_cos_zsmul {l : ℕ} (k : Torus l) (d : Fin 3) (n : ℤ) :
    Real.cos (2 * Real.pi * torusDot k (n • unitVec l d) / ((l : ℝ) + 3)) =
      Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (n : ℝ)) := by
  have hstep_pos : ∀ m : ℕ,
      Real.cos (2 * Real.pi * torusDot k (m • unitVec l d) / ((l : ℝ) + 3)) =
        Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (m : ℝ)) ∧
      Real.sin (2 * Real.pi * torusDot k (m • unitVec l d) / ((l : ℝ) + 3)) =
        Real.sin (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (m : ℝ)) := by
    intro m
    induction m with
    | zero => simp [torusDot]
    | succ m' ih =>
      rw [succ_nsmul, (torusDot_angle_add k _ _).1, (torusDot_angle_add k _ _).2]
      have hu : torusDot k (unitVec l d) = ((k d).val : ℝ) := by
        have h1val : ((1 : ZMod (l + 3)).val : ℕ) = 1 := by
          simpa using ZMod.val_natCast_of_lt (show 1 < l + 3 by omega)
        fin_cases d <;> simp [torusDot, unitVec, h1val]
      have harg : 2 * Real.pi * (torusDot k (m' • unitVec l d) + torusDot k (unitVec l d)) / ((l : ℝ) + 3) =
          2 * Real.pi * torusDot k (m' • unitVec l d) / ((l : ℝ) + 3) +
          2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) := by rw [hu]; ring
      have hargR : 2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * ((m' + 1 : ℕ) : ℝ) =
          2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (m' : ℝ) +
          2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) := by push_cast; ring
      rw [harg, hargR, Real.cos_add, Real.sin_add, Real.cos_add, Real.sin_add, ih.1, ih.2]
      exact ⟨rfl, rfl⟩
  cases n with
  | ofNat m => exact (hstep_pos m).1
  | negSucc m =>
    have hneg : (Int.negSucc m) • unitVec l d = -(((m + 1 : ℕ) : ℤ) • unitVec l d) := by
      rw [Int.negSucc_eq, neg_zsmul]; push_cast; rfl
    rw [hneg, natCast_zsmul, (torusDot_angle_neg k _).1, (hstep_pos (m + 1)).1]
    have hcast : 2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * ((Int.negSucc m : ℤ) : ℝ) =
        -(2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * ((m + 1 : ℕ) : ℝ)) := by
      rw [Int.cast_negSucc]; push_cast; ring
    rw [hcast, Real.cos_neg]

/-- Pairwise swap operator `(1/2)(1 - τ_{xy})` on `HSec (torus l) p`. -/
noncomputable def hSwapMat (l p : ℕ) (x y : X (torus l)) :
    Matrix (HSec (torus l) p) (HSec (torus l) p) ℝ :=
  (1 / 2 : ℝ) • ((1 : Matrix (HSec (torus l) p) (HSec (torus l) p) ℝ) - permMat (Equiv.swap x y))

lemma hSwapMat_isHermitian (l p : ℕ) (x y : X (torus l)) :
    (hSwapMat l p x y).IsHermitian := by
  unfold hSwapMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial,
    Matrix.conjTranspose_sub, Matrix.conjTranspose_one, (permMat_swap_isHermitian x y).eq]

lemma hSwapMat_quad (l p : ℕ) (x y : X (torus l)) (v : HSec (torus l) p → ℝ) :
    dotProduct v (hSwapMat l p x y *ᵥ v) =
      (1 / 4 : ℝ) * ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := by
  have h1 : dotProduct v (hSwapMat l p x y *ᵥ v) =
      (1 / 2 : ℝ) * ∑ A : HSec (torus l) p, v A * (v A - v (permAction (Equiv.swap x y) A)) := by
    rw [dotProduct, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ => ?_
    simp only [hSwapMat, Matrix.smul_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec,
      Pi.smul_apply, Pi.sub_apply, smul_eq_mul, permMat_swap_mulVec]
    ring
  have h2 : ∑ A : HSec (torus l) p, v (permAction (Equiv.swap x y) A) *
      (v (permAction (Equiv.swap x y) A) - v A) =
      ∑ A : HSec (torus l) p, v A * (v A - v (permAction (Equiv.swap x y) A)) := by
    refine Fintype.sum_equiv (permAction (Equiv.swap x y)) _ _ fun A => ?_
    simp [permAction_swap_invol]
  have h3 : ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
      ∑ A : HSec (torus l) p, v A * (v A - v (permAction (Equiv.swap x y) A)) +
      ∑ A : HSec (torus l) p, v (permAction (Equiv.swap x y) A) *
        (v (permAction (Equiv.swap x y) A) - v A) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun A _ => by ring
  linarith only [h1, h2, h3]

lemma hSwapMat_quad_nonneg (l p : ℕ) (x y : X (torus l)) (v : HSec (torus l) p → ℝ) :
    0 ≤ dotProduct v (hSwapMat l p x y *ᵥ v) := by
  rw [hSwapMat_quad]; exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _)

lemma hSwapMat_quad_symm (l p : ℕ) (x y : X (torus l)) (v : HSec (torus l) p → ℝ) :
    dotProduct v (hSwapMat l p x y *ᵥ v) = dotProduct v (hSwapMat l p y x *ᵥ v) := by
  simp only [hSwapMat, Equiv.swap_comm]

lemma HMat_quad (l p : ℕ) (v : HSec (torus l) p → ℝ) :
    dotProduct v (HMat (torus l) p *ᵥ v) =
      ∑ e : E (torus l), dotProduct v (hSwapMat l p e.1 (tip e) *ᵥ v) := by
  rw [HMat_eq_sum]
  simp only [hSwapMat, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec,
    dotProduct_sum, Finset.mul_sum]

/-- Smoothed operator `V = s^{-2} ∑_{i, z, u, x} p(z) μ(u) h_{x, x + z e_i + u}` on `HSec (torus l) p`. -/
noncomputable def VMat (l l0 n p : ℕ) : Matrix (HSec (torus l) p) (HSec (torus l) p) ℝ :=
  (stepVar n)⁻¹ • ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z •
    ∑ u : Torus l, muKernel l l0 u • ∑ x : Torus l, hSwapMat l p x (x + z • unitVec l i + u)

lemma VMat_isHermitian (l l0 n p : ℕ) : (VMat l l0 n p).IsHermitian := by
  unfold VMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
  congr 1; apply Finset.sum_congr rfl; intro i _
  rw [Matrix.conjTranspose_sum]; apply Finset.sum_congr rfl; intro z _
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
  congr 1; apply Finset.sum_congr rfl; intro u _
  rw [Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
  congr 1; apply Finset.sum_congr rfl; intro x _
  exact (hSwapMat_isHermitian l p x _).eq

/-- Embedding `HSec (torus l) p` into the `2`-color `WeightSpace` of `FerroPermCmp`. -/
noncomputable def sectorNu (l p : ℕ) : Fin ((l + 3) ^ 3) → ℕ :=
  fun c => if c.val = 0 then (l + 3) ^ 3 - p else if c.val = 1 then p else 0

lemma sectorNu_dweight (l p : ℕ) : d_weight (sectorNu l p) = (p : ℝ) := by
  unfold d_weight sectorNu
  have h1lt : 1 < (l + 3) ^ 3 := by
    have : 27 ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega : 3 ≤ l + 3) 3
    omega
  rw [Finset.sum_eq_single ⟨1, h1lt⟩]
  · simp
  · intro a _ hne
    by_cases h0 : a.val = 0
    · simp [h0]
    · have h1 : a.val ≠ 1 := fun h => hne (Fin.ext h)
      simp [h0, h1]
  · intro h; exact absurd (Finset.mem_univ _) h

private lemma one_lt_vol (l : ℕ) : 1 < (l + 3) ^ 3 := by
  have : 27 ≤ (l + 3) ^ 3 := Nat.pow_le_pow_left (by omega : 3 ≤ l + 3) 3; omega

abbrev setOfHSec {l p : ℕ} (A : HSec (torus l) p) : Finset (Torus l) := A.1

noncomputable def wordOfSet (l p : ℕ) (A : HSec (torus l) p) : Word (Torus l) ((l + 3) ^ 3) :=
  fun x => if x ∈ setOfHSec A then ⟨1, one_lt_vol l⟩ else ⟨0, Nat.lt_trans Nat.zero_lt_one (one_lt_vol l)⟩

lemma wordOfSet_apply (l p : ℕ) (A : HSec (torus l) p) (x : Torus l) :
    wordOfSet l p A x =
      if x ∈ setOfHSec A then ⟨1, one_lt_vol l⟩ else ⟨0, Nat.lt_trans Nat.zero_lt_one (one_lt_vol l)⟩ :=
  rfl

lemma wordOfSet_injective (l p : ℕ) : Function.Injective (wordOfSet l p) := by
  intro A B h
  apply Subtype.ext; ext (x : Torus l)
  have hx : wordOfSet l p A x = wordOfSet l p B x := congr_fun h x
  rw [wordOfSet_apply, wordOfSet_apply] at hx
  change x ∈ setOfHSec A ↔ x ∈ setOfHSec B
  by_cases hA : x ∈ setOfHSec A <;> by_cases hB : x ∈ setOfHSec B
  · exact iff_of_true hA hB
  · rw [ite_eq_left hA, ite_eq_right hB] at hx; have := congrArg Fin.val hx; simp at this
  · rw [ite_eq_right hA, ite_eq_left hB] at hx; have := congrArg Fin.val hx; simp at this
  · exact iff_of_false hA hB

lemma wordOfSet_colorCount {l p : ℕ} (_hp : p ≤ (l + 3) ^ 3) (A : HSec (torus l) p) :
    colorCount (wordOfSet l p A) = sectorNu l p := by
  have h1lt := one_lt_vol l
  have h0lt : 0 < (l + 3) ^ 3 := Nat.lt_trans Nat.zero_lt_one h1lt
  funext c
  unfold colorCount sectorNu
  have h1ne0 : (⟨1, h1lt⟩ : Fin ((l + 3) ^ 3)) ≠ ⟨0, h0lt⟩ := by
    intro he; have := congrArg Fin.val he; simp at this
  by_cases h0 : c.val = 0
  · have hc0 : c = ⟨0, h0lt⟩ := Fin.ext h0
    rw [ite_eq_left h0, hc0]
    have hfilt : (Finset.univ.filter fun x : Torus l => wordOfSet l p A x = ⟨0, h0lt⟩) =
        (setOfHSec A)ᶜ := by
      ext x; rw [Finset.mem_filter, Finset.mem_compl, wordOfSet_apply]
      by_cases hx : x ∈ setOfHSec A
      · rw [ite_eq_left hx]; exact iff_of_false (fun h => h1ne0 h.2) (not_not.mpr hx)
      · rw [ite_eq_right hx]; exact iff_of_true ⟨Finset.mem_univ _, rfl⟩ hx
    have hcard_s : (setOfHSec A).card = p := A.2
    rw [hfilt, Finset.card_compl, show Fintype.card (Torus l) = (l + 3) ^ 3 by simp [Torus], hcard_s]
  · rw [ite_eq_right h0]
    by_cases h1 : c.val = 1
    · have hc1 : c = ⟨1, h1lt⟩ := Fin.ext h1
      rw [ite_eq_left h1, hc1]
      have hfilt : (Finset.univ.filter fun x : Torus l => wordOfSet l p A x = ⟨1, h1lt⟩) =
          setOfHSec A := by
        ext x; rw [Finset.mem_filter, wordOfSet_apply]
        by_cases hx : x ∈ setOfHSec A
        · rw [ite_eq_left hx]; exact iff_of_true ⟨Finset.mem_univ _, rfl⟩ hx
        · rw [ite_eq_right hx]; exact iff_of_false (fun h => h1ne0.symm h.2) hx
      have hcard_s : (setOfHSec A).card = p := A.2
      rw [hfilt, hcard_s]
    · rw [ite_eq_right h1, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro x _
      rw [wordOfSet_apply]
      by_cases hx : x ∈ setOfHSec A
      · rw [ite_eq_left hx]; intro he; exact h1 (congrArg Fin.val he).symm
      · rw [ite_eq_right hx]; intro he; exact h0 (congrArg Fin.val he).symm

lemma wordOfSet_comp_swap (l p : ℕ) (x y : Torus l) (A : HSec (torus l) p) :
    wordOfSet l p A ∘ ⇑(Equiv.swap x y) = wordOfSet l p (permAction (Equiv.swap x y) A) := by
  have hiff : ∀ t : Torus l, Equiv.swap x y t ∈ setOfHSec A ↔
      t ∈ setOfHSec (permAction (Equiv.swap x y) A) := fun t => by
    change Equiv.swap x y t ∈ setOfHSec A ↔ t ∈ (setOfHSec A).image (Equiv.swap x y)
    rw [Finset.mem_image]
    constructor
    · intro h; exact ⟨Equiv.swap x y t, h, Equiv.swap_apply_self x y t⟩
    · rintro ⟨w, hw, rfl⟩; simpa [Equiv.swap_apply_self] using hw
  funext t
  change wordOfSet l p A (Equiv.swap x y t) = wordOfSet l p (permAction (Equiv.swap x y) A) t
  rw [wordOfSet_apply, wordOfSet_apply]
  by_cases ht : Equiv.swap x y t ∈ setOfHSec A
  · rw [ite_eq_left ht, ite_eq_left ((hiff t).mp ht)]
  · rw [ite_eq_right ht, ite_eq_right (mt (hiff t).mpr ht)]

noncomputable def toWordVec (l p : ℕ) (v : HSec (torus l) p → ℝ) :
    ESpace (Word (Torus l) ((l + 3) ^ 3)) :=
  toE fun w => if h : ∃ A : HSec (torus l) p, wordOfSet l p A = w then v h.choose else 0

lemma toWordVec_apply (l p : ℕ) (v : HSec (torus l) p → ℝ) (A : HSec (torus l) p) :
    (toWordVec l p v).ofLp (wordOfSet l p A) = v A := by
  dsimp [toWordVec, toE]
  have hex : ∃ B : HSec (torus l) p, wordOfSet l p B = wordOfSet l p A := ⟨A, rfl⟩
  rw [dite_eq_left hex]
  congr 1; exact wordOfSet_injective l p hex.choose_spec

lemma toWordVec_mem_weightSpace {l p : ℕ} (hp : p ≤ (l + 3) ^ 3) (v : HSec (torus l) p → ℝ) :
    toWordVec l p v ∈ WeightSpace (Torus l) ((l + 3) ^ 3) (sectorNu l p) := by
  intro w hw
  dsimp [toWordVec, toE]
  refine dite_eq_right fun ⟨A, hA⟩ => hw ?_
  rw [← hA]; exact wordOfSet_colorCount hp A

lemma toWordVec_norm_sq (l p : ℕ) (v : HSec (torus l) p → ℝ) :
    ‖toWordVec l p v‖ ^ 2 = dotProduct v v := by
  rw [EuclideanSpace.norm_sq_eq]
  have h1 : ∑ w : Word (Torus l) ((l + 3) ^ 3), ‖(toWordVec l p v).ofLp w‖ ^ 2 =
      ∑ w ∈ Finset.univ.image (wordOfSet l p), ((toWordVec l p v).ofLp w) ^ 2 := by
    rw [← Finset.sum_subset (Finset.subset_univ _)]
    · exact Finset.sum_congr rfl fun _ _ => Real.norm_eq_abs _ ▸ sq_abs _
    · intro w _ hnot
      have h0 : (toWordVec l p v).ofLp w = 0 := by
        dsimp [toWordVec, toE]
        exact dite_eq_right fun ⟨A, hA⟩ => hnot (Finset.mem_image.mpr ⟨A, Finset.mem_univ _, hA⟩)
      rw [h0, norm_zero, zero_pow (by norm_num)]
  rw [h1, Finset.sum_image (fun A _ B _ h => wordOfSet_injective l p h)]
  exact Finset.sum_congr rfl fun A _ => by rw [toWordVec_apply, sq]

lemma toWordVec_hForm (l p : ℕ) (x y : Torus l) (v : HSec (torus l) p → ℝ) :
    hForm (wordAction (Torus l) ((l + 3) ^ 3)) x y (toWordVec l p v).ofLp =
      dotProduct v (hSwapMat l p x y *ᵥ v) := by
  have hq := hSwapMat_quad l p x y v
  rw [hq]; unfold hForm wordAction; dsimp only; rw [Equiv.swap_inv]
  congr 1
  have h1 : ∑ w : Word (Torus l) ((l + 3) ^ 3),
      ((toWordVec l p v).ofLp (fun t => w (Equiv.swap x y t)) - (toWordVec l p v).ofLp w) ^ 2 =
      ∑ w ∈ Finset.univ.image (wordOfSet l p),
        ((toWordVec l p v).ofLp (w ∘ ⇑(Equiv.swap x y)) - (toWordVec l p v).ofLp w) ^ 2 := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun w _ hnot => ?_
    have h0 : (toWordVec l p v).ofLp w = 0 := by
      dsimp [toWordVec, toE]
      exact dite_eq_right fun ⟨A, hA⟩ => hnot (Finset.mem_image.mpr ⟨A, Finset.mem_univ _, hA⟩)
    have h0' : (toWordVec l p v).ofLp (w ∘ ⇑(Equiv.swap x y)) = 0 := by
      dsimp [toWordVec, toE]
      refine dite_eq_right fun ⟨A, hA⟩ => hnot ?_
      refine Finset.mem_image.mpr ⟨permAction (Equiv.swap x y) A, Finset.mem_univ _, ?_⟩
      rw [← wordOfSet_comp_swap, hA]; funext t; simp [Function.comp_apply]
    change ((toWordVec l p v).ofLp (w ∘ ⇑(Equiv.swap x y)) - (toWordVec l p v).ofLp w) ^ 2 = 0
    rw [h0, h0', sub_self, zero_pow (by norm_num)]
  rw [h1, Finset.sum_image (fun A _ B _ h => wordOfSet_injective l p h)]
  exact Finset.sum_congr rfl fun A _ => by rw [wordOfSet_comp_swap, toWordVec_apply, toWordVec_apply]

/-- 2-step triangle inequality for `hSwapMat` via `FerroPermCmp.three_site_resistance`. -/
private lemma hSwapMat_tri2 (l p : ℕ) (v : HSec (torus l) p → ℝ)
    (u1 u2 u3 : Torus l) (t1 t2 q1 q2 : ℝ)
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hA : dotProduct v (hSwapMat l p u1 u2 *ᵥ v) ≤ t1 * q1)
    (hB : dotProduct v (hSwapMat l p u2 u3 *ᵥ v) ≤ t2 * q2) :
    dotProduct v (hSwapMat l p u1 u3 *ᵥ v) ≤ (t1 + t2) * (q1 + q2) := by
  have hsqrt_tri : ∀ r1 r2 : ℝ, 0 ≤ r1 → 0 ≤ r2 →
      dotProduct v (hSwapMat l p u1 u2 *ᵥ v) ≤ r1 ^ 2 →
      dotProduct v (hSwapMat l p u2 u3 *ᵥ v) ≤ r2 ^ 2 →
      dotProduct v (hSwapMat l p u1 u3 *ᵥ v) ≤ (r1 + r2) ^ 2 := by
    intro r1 r2 hr1 hr2 hA' hB'
    have hlim : ∀ ε : ℝ, 0 < ε →
        dotProduct v (hSwapMat l p u1 u3 *ᵥ v) ≤ ((r1 + ε) + (r2 + ε)) ^ 2 := fun ε hε => by
      let wA := toWordVec l p v
      have ht := three_site_resistance (wordAction (Torus l) ((l + 3) ^ 3)) u1 u2 u3
        (show 0 < (r1 + ε)⁻¹ by positivity) (show 0 < (r2 + ε)⁻¹ by positivity) wA.ofLp
      rw [toWordVec_hForm, toWordVec_hForm, toWordVec_hForm] at ht
      have hpos1 : 0 < r1 + ε := by linarith only [hr1, hε]
      have hpos2 : 0 < r2 + ε := by linarith only [hr2, hε]
      have hpos12 : 0 < (r1 + ε) + (r2 + ε) := by linarith only [hpos1, hpos2]
      have hc : (r1 + ε)⁻¹ * (r2 + ε)⁻¹ / ((r1 + ε)⁻¹ + (r2 + ε)⁻¹) = ((r1 + ε) + (r2 + ε))⁻¹ := by
        field_simp [hpos1.ne', hpos2.ne', hpos12.ne']; ring
      rw [hc] at ht
      have h1' : (r1 + ε)⁻¹ * dotProduct v (hSwapMat l p u1 u2 *ᵥ v) ≤ r1 + ε := by
        rw [inv_mul_le_iff₀ hpos1]
        have : r1 ^ 2 ≤ (r1 + ε) ^ 2 := pow_le_pow_left₀ hr1 (by linarith only [hε]) 2
        linarith only [hA', this, sq (r1 + ε)]
      have h2' : (r2 + ε)⁻¹ * dotProduct v (hSwapMat l p u2 u3 *ᵥ v) ≤ r2 + ε := by
        rw [inv_mul_le_iff₀ hpos2]
        have : r2 ^ 2 ≤ (r2 + ε) ^ 2 := pow_le_pow_left₀ hr2 (by linarith only [hε]) 2
        linarith only [hB', this, sq (r2 + ε)]
      have hm := mul_le_mul_of_nonneg_left ht hpos12.le
      rw [← mul_assoc, mul_inv_cancel₀ hpos12.ne', one_mul] at hm
      have hsum : (r1 + ε)⁻¹ * dotProduct v (hSwapMat l p u1 u2 *ᵥ v) +
          (r2 + ε)⁻¹ * dotProduct v (hSwapMat l p u2 u3 *ᵥ v) ≤ (r1 + ε) + (r2 + ε) := by
        linarith only [h1', h2']
      have hm2 := mul_le_mul_of_nonneg_left hsum hpos12.le
      linarith only [hm, hm2, sq ((r1 + ε) + (r2 + ε))]
    by_contra hgt; push Not at hgt
    set X := dotProduct v (hSwapMat l p u1 u3 *ᵥ v)
    set ε := min 1 ((X - (r1 + r2) ^ 2) / (4 * (r1 + r2 + 1) + 1))
    have hε : 0 < ε := lt_min one_pos (div_pos (by linarith only [hgt]) (by positivity))
    have hbd := hlim ε hε
    have hε1 : ε ≤ 1 := min_le_left _ _
    have hε2 : ε * (4 * (r1 + r2 + 1) + 1) ≤ X - (r1 + r2) ^ 2 :=
      (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
    have hexp : ((r1 + ε) + (r2 + ε)) ^ 2 = (r1 + r2) ^ 2 + 4 * ε * (r1 + r2 + ε) := by ring
    have hεr : 4 * ε * (r1 + r2 + ε) < ε * (4 * (r1 + r2 + 1) + 1) := by
      have : 4 * (r1 + r2 + ε) < 4 * (r1 + r2 + 1) + 1 := by linarith only [hε1]
      have := mul_lt_mul_of_pos_left this hε
      linarith only [this]
    linarith only [hbd, hexp, hεr, hε2]
  have hsq := hsqrt_tri (Real.sqrt (t1 * q1)) (Real.sqrt (t2 * q2))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (hA.trans_eq (Real.sq_sqrt (mul_nonneg ht1 hq1)).symm)
    (hB.trans_eq (Real.sq_sqrt (mul_nonneg ht2 hq2)).symm)
  refine hsq.trans ?_
  have hprod : Real.sqrt (t1 * q1) * Real.sqrt (t2 * q2) =
      Real.sqrt (t1 * q2) * Real.sqrt (t2 * q1) := by
    rw [← Real.sqrt_mul (mul_nonneg ht1 hq1), ← Real.sqrt_mul (mul_nonneg ht1 hq2)]; congr 1; ring
  have hamgm : 2 * (Real.sqrt (t1 * q2) * Real.sqrt (t2 * q1)) ≤ t1 * q2 + t2 * q1 := by
    have h0 := sq_nonneg (Real.sqrt (t1 * q2) - Real.sqrt (t2 * q1))
    rw [sub_sq, Real.sq_sqrt (mul_nonneg ht1 hq2), Real.sq_sqrt (mul_nonneg ht2 hq1)] at h0
    linarith only [h0]
  rw [add_sq, Real.sq_sqrt (mul_nonneg ht1 hq1), Real.sq_sqrt (mul_nonneg ht2 hq2)]
  linarith only [hprod, hamgm]

/-- Exact 1D path inequality for `hSwapMat` along a coordinate step `δ : ℤ`. -/
private lemma hSwapMat_coord_chain (l p : ℕ) (v : HSec (torus l) p → ℝ) (i : Fin 3)
    (x : Torus l) (δ : ℤ) :
    let y : Torus l := x + δ • unitVec l i
    dotProduct v (hSwapMat l p x y *ᵥ v) ≤
      |(δ : ℝ)| * ∑ k ∈ Finset.range δ.natAbs,
        let w := x + ((if 0 ≤ δ then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i)
        dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) := by
  intro y
  let Q : Torus l → Torus l → ℝ := fun a b => dotProduct v (hSwapMat l p a b *ᵥ v)
  have hQ_nn : ∀ a b, 0 ≤ Q a b := fun a b => hSwapMat_quad_nonneg l p a b v
  have hQ_self : ∀ a : X (torus l), Q a a = 0 := fun a => by
    change dotProduct v (hSwapMat l p a a *ᵥ v) = 0
    rw [hSwapMat_quad]
    have hfix : ∀ A : HSec (torus l) p, permAction (Equiv.swap a a) A = A := fun A => by
      rw [Equiv.swap_self]
      have h1 : permAction (1 : Equiv.Perm (X (torus l))) A = A := by
        rw [permAction_one]; rfl
      exact h1
    simp_rw [hfix, sub_self, zero_pow (by norm_num : 2 ≠ 0), Finset.sum_const_zero, mul_zero]
  have hQ_symm : ∀ a b, Q a b = Q b a := fun a b => hSwapMat_quad_symm l p a b v
  have htri : ∀ (m : ℕ) (f : ℕ → Torus l),
      Q (f 0) (f m) ≤ (m : ℝ) * ∑ k ∈ Finset.range m, Q (f k) (f (k + 1)) := by
    intro m f
    induction m with
    | zero => simpa only [Nat.cast_zero, Finset.range_zero, Finset.sum_empty, mul_zero] using (hQ_self (f 0)).le
    | succ m' ih =>
      rw [Finset.sum_range_succ]
      have h1 := hSwapMat_tri2 l p v (f 0) (f m') (f (m' + 1)) (m' : ℝ) 1
        (∑ k ∈ Finset.range m', Q (f k) (f (k + 1))) (Q (f m') (f (m' + 1)))
        (Nat.cast_nonneg _) zero_le_one
        (Finset.sum_nonneg fun _ _ => hQ_nn _ _) (hQ_nn _ _) ih (by rw [one_mul])
      simpa only [Nat.cast_add, Nat.cast_one] using h1
  change Q x y ≤ |(δ : ℝ)| * ∑ k ∈ Finset.range δ.natAbs,
    Q (x + (if 0 ≤ δ then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i)
      (x + (if 0 ≤ δ then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i + unitVec l i)
  have hna : (δ.natAbs : ℝ) = |(δ : ℝ)| := int_natAbs_cast_eq_abs δ
  by_cases hδ : 0 ≤ δ
  · let f : ℕ → Torus l := fun k => x + (k : ℤ) • unitVec l i
    have hf0 : f 0 = x := by simp [f]
    have hfm : f δ.natAbs = y := by
      have hz : ((δ.natAbs : ℕ) : ℤ) = δ := Int.natAbs_of_nonneg hδ
      show x + ((δ.natAbs : ℕ) : ℤ) • unitVec l i = x + δ • unitVec l i
      rw [hz]
    have h := htri δ.natAbs f
    rw [hf0, hfm, hna] at h
    refine h.trans_eq (congrArg (|(δ : ℝ)| * ·) (Finset.sum_congr rfl fun k _ => ?_))
    have hite : (if 0 ≤ δ then (k : ℤ) else -(k : ℤ) - 1) = (k : ℤ) := ite_eq_left hδ
    rw [hite]
    have hstep : x + ((k + 1 : ℕ) : ℤ) • unitVec l i = x + (k : ℤ) • unitVec l i + unitVec l i := by
      rw [Nat.cast_add, Nat.cast_one, add_zsmul, one_zsmul, add_assoc]
    change Q (x + (k : ℤ) • unitVec l i) (x + ((k + 1 : ℕ) : ℤ) • unitVec l i) = _
    rw [hstep]
  · let f : ℕ → Torus l := fun k => x + (-(k : ℤ)) • unitVec l i
    have hf0 : f 0 = x := by simp [f]
    have hfm : f δ.natAbs = y := by
      have hz : -((δ.natAbs : ℕ) : ℤ) = δ := by omega
      change x + (-((δ.natAbs : ℕ) : ℤ)) • unitVec l i = x + δ • unitVec l i
      rw [hz]
    have h := htri δ.natAbs f
    rw [hf0, hfm, hna] at h
    refine h.trans_eq (congrArg (|(δ : ℝ)| * ·) (Finset.sum_congr rfl fun k _ => ?_))
    have he1 : f (k + 1) = x + (if 0 ≤ δ then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i := by
      have hz : -(((k + 1 : ℕ) : ℤ)) = -(k : ℤ) - 1 := by omega
      change x + (-(((k + 1 : ℕ) : ℤ))) • unitVec l i =
        x + (if 0 ≤ δ then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i
      rw [ite_eq_right hδ, hz]
    have he2 : f k = x + (if 0 ≤ δ then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i + unitVec l i := by
      simp only [f, hδ, ite_false, add_assoc]
      congr 1; rw [sub_zsmul, one_zsmul]; abel
    rw [hQ_symm (f k) (f (k + 1)), he1, he2]

/-- Displacement energy bound on any rectangular sub-box `P` (or the whole torus!). -/
lemma hSwapMat_disp_sum_le (l p : ℕ) (v : HSec (torus l) p → ℝ)
    (P : Torus l → Prop) [DecidablePred P] (δ : Fin 3 → ℤ)
    (hconv : ∀ (x : Torus l),
      P x → P (x + fun i => (δ i : ZMod (l + 3))) →
      ∀ (i : Fin 3) (k : ℕ), k ≤ (δ i).natAbs →
        let x' := x + (fun j => if j < i then (δ j : ZMod (l + 3)) else 0)
        P (x' + (if 0 ≤ δ i then (k : ℤ) else -(k : ℤ)) • unitVec l i)) :
    let dvec : Torus l := fun i => (δ i : ZMod (l + 3))
    let Edir : Fin 3 → ℝ := fun i =>
      ∑ w ∈ Finset.univ.filter (fun w => P w ∧ P (w + unitVec l i)),
        dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v)
    ∑ x ∈ Finset.univ.filter (fun x => P x ∧ P (x + dvec)),
      dotProduct v (hSwapMat l p x (x + dvec) *ᵥ v) ≤
      (∑ i : Fin 3, |(δ i : ℝ)|) * ∑ i : Fin 3, |(δ i : ℝ)| * Edir i := by
  intro dvec Edir
  have hseg : ∀ x : Torus l,
      dotProduct v (hSwapMat l p x (x + dvec) *ᵥ v) ≤
        (∑ i : Fin 3, |(δ i : ℝ)|) * ∑ i : Fin 3,
          let x' := x + (fun j => if j < i then (δ j : ZMod (l + 3)) else 0)
          ∑ k ∈ Finset.range (δ i).natAbs,
            let w := x' + ((if 0 ≤ δ i then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i)
            dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) := by
    intro x
    let p0 := x
    let p1 := x + (fun j => if j < (1 : Fin 3) then (δ j : ZMod (l + 3)) else 0)
    let p2 := x + (fun j => if j < (2 : Fin 3) then (δ j : ZMod (l + 3)) else 0)
    let p3 := x + dvec
    let s : Fin 3 → ℝ := fun i => |(δ i : ℝ)|
    let g : Fin 3 → ℝ := fun i =>
      let x' := x + (fun j => if j < i then (δ j : ZMod (l + 3)) else 0)
      ∑ k ∈ Finset.range (δ i).natAbs,
        let w := x' + ((if 0 ≤ δ i then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i)
        dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v)
    have h01 : p1 = p0 + δ 0 • unitVec l 0 := by
      funext j; fin_cases j <;> simp [p0, p1, unitVec]
    have h12 : p2 = p1 + δ 1 • unitVec l 1 := by
      funext j; fin_cases j <;> simp [p1, p2, unitVec]
    have h23 : p3 = p2 + δ 2 • unitVec l 2 := by
      funext j; fin_cases j <;> simp [p2, p3, dvec, unitVec]
    have heq0 : p0 = x + fun j => if j < (0 : Fin 3) then (δ j : ZMod (l + 3)) else 0 := by
      funext j; simp [p0]
    let Q : Torus l → Torus l → ℝ := fun a b => dotProduct v (hSwapMat l p a b *ᵥ v)
    have hs0 : Q p0 p1 ≤ s 0 * g 0 := by
      have h : Q (x + fun j => if j < (0 : Fin 3) then (δ j : ZMod (l + 3)) else 0)
          ((x + fun j => if j < (0 : Fin 3) then (δ j : ZMod (l + 3)) else 0) + δ 0 • unitVec l 0) ≤
          s 0 * g 0 := hSwapMat_coord_chain l p v 0 _ (δ 0)
      rwa [← heq0, ← h01] at h
    have hs1 : Q p1 p2 ≤ s 1 * g 1 := by
      have h : Q p1 (p1 + δ 1 • unitVec l 1) ≤ s 1 * g 1 := hSwapMat_coord_chain l p v 1 p1 (δ 1)
      rwa [← h12] at h
    have hs2 : Q p2 p3 ≤ s 2 * g 2 := by
      have h : Q p2 (p2 + δ 2 • unitVec l 2) ≤ s 2 * g 2 := hSwapMat_coord_chain l p v 2 p2 (δ 2)
      rwa [← h23] at h
    have hgnn : ∀ i : Fin 3, 0 ≤ g i := fun i => Finset.sum_nonneg fun _ _ => hSwapMat_quad_nonneg _ _ _ _ _
    have h02 := hSwapMat_tri2 l p v p0 p1 p2 (s 0) (s 1) (g 0) (g 1)
      (abs_nonneg _) (abs_nonneg _) (hgnn 0) (hgnn 1) hs0 hs1
    have h03 := hSwapMat_tri2 l p v p0 p2 p3 (s 0 + s 1) (s 2) (g 0 + g 1) (g 2)
      (by linarith only [abs_nonneg (δ 0 : ℝ), abs_nonneg (δ 1 : ℝ)]) (abs_nonneg _)
      (by linarith only [hgnn 0, hgnn 1]) (hgnn 2) h02 hs2
    simpa only [Fin.sum_univ_three, p0, p3, s, g] using h03
  calc ∑ x ∈ Finset.univ.filter (fun x => P x ∧ P (x + dvec)),
          dotProduct v (hSwapMat l p x (x + dvec) *ᵥ v)
      ≤ (∑ i : Fin 3, |(δ i : ℝ)|) * ∑ i : Fin 3,
          ∑ x ∈ Finset.univ.filter (fun x => P x ∧ P (x + dvec)),
            let x' := x + (fun j => if j < i then (δ j : ZMod (l + 3)) else 0)
            ∑ k ∈ Finset.range (δ i).natAbs,
              let w := x' + ((if 0 ≤ δ i then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i)
              dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) := by
        calc _ ≤ ∑ x ∈ Finset.univ.filter (fun x => P x ∧ P (x + dvec)),
                  (∑ i : Fin 3, |(δ i : ℝ)|) * ∑ i : Fin 3,
                    let x' := x + (fun j => if j < i then (δ j : ZMod (l + 3)) else 0)
                    ∑ k ∈ Finset.range (δ i).natAbs,
                      let w := x' + ((if 0 ≤ δ i then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i)
                      dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) :=
              Finset.sum_le_sum fun x _ => hseg x
          _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]
    _ ≤ (∑ i : Fin 3, |(δ i : ℝ)|) * ∑ i : Fin 3, |(δ i : ℝ)| * Edir i := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ => ?_)
          (Finset.sum_nonneg fun _ _ => abs_nonneg _)
        rw [Finset.sum_comm]
        calc ∑ k ∈ Finset.range (δ i).natAbs,
                ∑ x ∈ Finset.univ.filter (fun x => P x ∧ P (x + dvec)),
                  dotProduct v (hSwapMat l p
                    ((x + fun j => if j < i then (δ j : ZMod (l + 3)) else 0) +
                      (if 0 ≤ δ i then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i)
                    (((x + fun j => if j < i then (δ j : ZMod (l + 3)) else 0) +
                      (if 0 ≤ δ i then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i) + unitVec l i) *ᵥ v)
            ≤ ∑ _k ∈ Finset.range (δ i).natAbs, Edir i := by
              refine Finset.sum_le_sum fun k hk => ?_
              rw [Finset.mem_range] at hk
              let shift : Torus l :=
                (fun j => if j < i then (δ j : ZMod (l + 3)) else 0) +
                (if 0 ≤ δ i then (k : ℤ) else -(k : ℤ) - 1) • unitVec l i
              have hsub : ∑ w ∈ (Finset.univ.filter (fun x => P x ∧ P (x + dvec))).image (· + shift),
                  dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) ≤ Edir i := by
                refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => hSwapMat_quad_nonneg _ _ _ _ _)
                intro w hw; obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hw
                obtain ⟨hPx, hPy⟩ := (Finset.mem_filter.mp hx).2
                refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
                · by_cases hδi : 0 ≤ δ i
                  · simpa only [shift, hδi, ite_true, add_assoc] using hconv x hPx hPy i k (by omega)
                  · have h := hconv x hPx hPy i (k + 1) (by omega)
                    have heq : x + shift =
                        (x + fun j => if j < i then (δ j : ZMod (l + 3)) else 0) +
                        (-((k + 1 : ℕ) : ℤ)) • unitVec l i := by
                      dsimp [shift]; simp only [hδi, ite_false]
                      have : -(k : ℤ) - 1 = -((k + 1 : ℕ) : ℤ) := by omega
                      rw [this]; abel
                    rw [heq]; simpa only [hδi, ite_false] using h
                · by_cases hδi : 0 ≤ δ i
                  · have h := hconv x hPx hPy i (k + 1) (by omega)
                    have heq : x + shift + unitVec l i =
                        (x + fun j => if j < i then (δ j : ZMod (l + 3)) else 0) +
                        ((k + 1 : ℕ) : ℤ) • unitVec l i := by
                      dsimp [shift]; simp only [hδi, ite_true, add_zsmul, one_zsmul]; abel
                    rw [heq]; simpa only [hδi, ite_true] using h
                  · have h := hconv x hPx hPy i k (by omega)
                    have heq : x + shift + unitVec l i =
                        (x + fun j => if j < i then (δ j : ZMod (l + 3)) else 0) +
                        (-(k : ℤ)) • unitVec l i := by
                      dsimp [shift]; simp only [hδi, ite_false]
                      have : (-(k : ℤ) - 1) • unitVec l i + unitVec l i = (-(k : ℤ)) • unitVec l i := by
                        rw [sub_zsmul, one_zsmul]; abel
                      calc x + ((fun j => if j < i then (δ j : ZMod (l + 3)) else 0) + (-(k : ℤ) - 1) • unitVec l i) + unitVec l i
                          = (x + fun j => if j < i then (δ j : ZMod (l + 3)) else 0) + ((-(k : ℤ) - 1) • unitVec l i + unitVec l i) := by abel
                        _ = _ := by rw [this]
                    rw [heq]; simpa only [hδi, ite_false] using h
              rw [Finset.sum_image (fun x1 _ x2 _ h => add_right_cancel h)] at hsub
              simpa only [shift, add_assoc] using hsub
          _ = |(δ i : ℝ)| * Edir i := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, int_natAbs_cast_eq_abs]

/-- Whole-torus displacement bound (trivial `P := fun _ => True`). -/
lemma hSwapMat_torus_disp_le (l p : ℕ) (v : HSec (torus l) p → ℝ) (δ : Fin 3 → ℤ) :
    ∑ x : Torus l, dotProduct v (hSwapMat l p x (x + fun i => (δ i : ZMod (l + 3))) *ᵥ v) ≤
      (∑ i : Fin 3, |(δ i : ℝ)|) * ∑ i : Fin 3, |(δ i : ℝ)| *
        ∑ w : Torus l, dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) := by
  have h := hSwapMat_disp_sum_le l p v (fun _ => True) δ (fun _ _ _ _ _ _ => trivial)
  simpa only [and_self, Finset.filter_true] using h

/-- Exact `Hmu 0 ≤ 3 * l0^2 * e` from `hSwapMat_torus_disp_le`! -/
lemma hAvg_muKernel_zero_le {l l0 p : ℕ} (hl0 : 1 ≤ l0) (_hl0R : l0 < l + 3)
    (v : HSec (torus l) p → ℝ) :
    ∑ u : Torus l, muKernel l l0 u * hAvg (wordAction (Torus l) ((l + 3) ^ 3)) u (toWordVec l p v).ofLp ≤
      3 * (l0 : ℝ) ^ 2 * (dotProduct v (HMat (torus l) p *ᵥ v) / (((l + 3) ^ 3 : ℕ) : ℝ)) := by
  set N : ℝ := (((l + 3) ^ 3 : ℕ) : ℝ)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  have hE_sum : ∑ i : Fin 3, ∑ w : Torus l, dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) =
      dotProduct v (HMat (torus l) p *ᵥ v) := by
    conv_rhs => rw [HMat_quad, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun w _ => ?_
    have ht : tip (l := torus l) (w, i) = w + unitVec l i := by
      funext j; change (torus l).neighbor (w, i) j = w j + unitVec l i j
      by_cases hji : j = i
      · subst hji; simp [torus, unitVec]
      · simp [torus, unitVec, hji]
    rw [ht]
  have hbox : ∀ a b : BoxPt l0 l0 l0,
      hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b)
        (toWordVec l p v).ofLp ≤
      3 * (l0 : ℝ) ^ 2 * (dotProduct v (HMat (torus l) p *ᵥ v) / N) := by
    intro a b
    let δ : Fin 3 → ℤ := fun
      | 0 => (a.1.val : ℤ) - (b.1.val : ℤ)
      | 1 => (a.2.1.val : ℤ) - (b.2.1.val : ℤ)
      | 2 => (a.2.2.val : ℤ) - (b.2.2.val : ℤ)
    have hδ_le : ∀ i : Fin 3, |(δ i : ℝ)| ≤ (l0 : ℝ) := fun i => by
      fin_cases i
      · exact int_sub_abs_le a.1.isLt b.1.isLt
      · exact int_sub_abs_le a.2.1.isLt b.2.1.isLt
      · exact int_sub_abs_le a.2.2.isLt b.2.2.isLt
    have hvec : (fun i : Fin 3 => (δ i : ZMod (l + 3))) =
        boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b := by
      funext i; fin_cases i <;> simp [δ, boxEmb]
    have hdisp := hSwapMat_torus_disp_le l p v δ
    rw [hvec] at hdisp
    have hsum_d : ∑ i : Fin 3, |(δ i : ℝ)| ≤ 3 * (l0 : ℝ) := by
      rw [Fin.sum_univ_three]; linarith only [hδ_le 0, hδ_le 1, hδ_le 2]
    have hinner : ∑ i : Fin 3, |(δ i : ℝ)| *
          ∑ w : Torus l, dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) ≤
        (l0 : ℝ) * dotProduct v (HMat (torus l) p *ᵥ v) := by
      rw [← hE_sum, Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (hδ_le i)
        (Finset.sum_nonneg fun _ _ => hSwapMat_quad_nonneg _ _ _ _ _)
    unfold hAvg; simp_rw [toWordVec_hForm]
    calc N⁻¹ * ∑ x : Torus l, dotProduct v (hSwapMat l p x (x + (boxEmb 0 a - boxEmb 0 b)) *ᵥ v)
        ≤ N⁻¹ * ((3 * (l0 : ℝ)) * ((l0 : ℝ) * dotProduct v (HMat (torus l) p *ᵥ v))) :=
          mul_le_mul_of_nonneg_left (hdisp.trans (mul_le_mul hsum_d hinner
            (Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _)
              (Finset.sum_nonneg fun _ _ => hSwapMat_quad_nonneg _ _ _ _ _))
            (by positivity))) (by positivity)
      _ = 3 * (l0 : ℝ) ^ 2 * (dotProduct v (HMat (torus l) p *ᵥ v) / N) := by ring
  unfold muKernel
  have hl0_pos : (0 : ℝ) < l0 := by exact_mod_cast hl0
  have h1 : ∑ u : Torus l, (((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
        if boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b = u then (1 : ℝ) else 0) *
      hAvg (wordAction (Torus l) ((l + 3) ^ 3)) u (toWordVec l p v).ofLp =
      ((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
        hAvg (wordAction (Torus l) ((l + 3) ^ 3)) (boxEmb 0 a - boxEmb 0 b) (toWordVec l p v).ofLp := by
    simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]; congr 1
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
    rw [Finset.sum_eq_single (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b)]
    · simp
    · intro u _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [h1]
  calc _ ≤ ((l0 : ℝ) ^ 6)⁻¹ * ∑ _a : BoxPt l0 l0 l0, ∑ _b : BoxPt l0 l0 l0,
          (3 * (l0 : ℝ) ^ 2 * (dotProduct v (HMat (torus l) p *ᵥ v) / N)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hbox a b) (by positivity)
    _ = 3 * (l0 : ℝ) ^ 2 * (dotProduct v (HMat (torus l) p *ᵥ v) / N) := by
        simp [BoxPt, Fintype.card_prod, Fintype.card_fin]; field_simp

lemma sum_muKernel_mul {l l0 : ℕ} (F : Torus l → ℝ) :
    ∑ u : Torus l, muKernel l l0 u * F u =
      ((l0 : ℝ) ^ 6)⁻¹ * ∑ a : BoxPt l0 l0 l0, ∑ b : BoxPt l0 l0 l0,
        F (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b) := by
  unfold muKernel
  simp_rw [mul_assoc, Finset.sum_mul, ← Finset.mul_sum]; congr 1
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_eq_single (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b)]
  · simp only [ite_true, one_mul]
  · intro u _ hne; simp [Ne.symm hne]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- **Exact lower bound for `VMat` on the highest-weight kernel `ker Sp`!** -/
theorem VMat_ker_lb {l l0 n p : ℕ} {η : ℝ}
    (hl0 : 1 ≤ l0) (hl0R : l0 < l + 3) (hn : 1 ≤ n) (hp2 : 2 * p ≤ V (torus l))
    (hη : 0 < η) (hη1 : η ≤ 1 / 2)
    (hn_big : 300 ≤ (n : ℝ) * Real.sqrt (12 * η))
    (hsmall : 8 * Real.pi ^ 2 * ((n : ℝ) / R l) ^ 2 ≤
      min ((Real.sqrt (12 * η) / 32) ^ 2 * (Real.sqrt (12 * η) / (128 * Real.pi))) (1 / 2))
    (v : HSec (torus l) p → ℝ)
    (hker : ∀ (q : ℕ) (hq : p = q + 1), Sp (torus l) q (hq ▸ v) = 0) :
    (1 - η) * FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ)) * dotProduct v v -
      3 * FerroSpinGap.gap l * (l0 : ℝ) ^ 2 * dotProduct v (HMat (torus l) p *ᵥ v) -
      3 * (p : ℝ) / (stepVar n * (l0 : ℝ) ^ 3) * dotProduct v v ≤
      dotProduct v (VMat l l0 n p *ᵥ v) := by
  let N : ℕ := (l + 3) ^ 3
  have hN_pos : (0 : ℝ) < N := by dsimp [N]; positivity
  have hs_pos : 0 < stepVar n := lt_of_lt_of_le (by positivity) (stepVar_bounds hn).1
  let w := toWordVec l p v
  have hw_W : w ∈ WeightSpace (Torus l) N (sectorNu l p) := toWordVec_mem_weightSpace (by
    have : V (torus l) = (l + 3) ^ 3 := rfl; omega) v
  obtain ⟨c, hc_nn, hty6⟩ := ty6_fourier_decomp l hw_W
  have hV_eq : dotProduct v (VMat l l0 n p *ᵥ v) =
      (stepVar n)⁻¹ * (N : ℝ) * ∑ d : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        (∑ u : Torus l, muKernel l l0 u * hAvg (wordAction (Torus l) N) (z • unitVec l d + u) w.ofLp) := by
    unfold VMat
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    rw [mul_assoc]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ => ?_
    rw [← mul_assoc, mul_comm (N : ℝ), mul_assoc]; congr 1
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun u _ => ?_
    rw [← mul_assoc, mul_comm (N : ℝ), mul_assoc]; congr 1
    unfold hAvg
    rw [← mul_assoc, show (N : ℝ) * (((l + 3 : ℕ) ^ 3 : ℕ) : ℝ)⁻¹ = 1 from mul_inv_cancel₀ hN_pos.ne', one_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := toWordVec_hForm l p x (x + (z • unitVec l d + u)) v
    rw [show x + z • unitVec l d + u = x + (z • unitVec l d + u) from add_assoc _ _ _]
    exact this.symm
  let Hmu : Torus l → ℝ := fun z =>
    ∑ u : Torus l, muKernel l l0 u * hAvg (wordAction (Torus l) N) (z + u) w.ofLp
  set m0 : ℝ := (((N - sectorNu l p ⟨0, by positivity⟩ : ℕ) : ℝ) / (N : ℝ)) * ‖w‖ ^ 2
  set d0 : ℝ := (d_weight (sectorNu l p) / (N : ℝ)) * ‖w‖ ^ 2
  set a_raw : ℝ := inner ℝ w (KFullOp l w) / ((N : ℝ) ^ 2)
  have hHmu_eq : ∀ z : Torus l, Hmu z =
      m0 - (∑ k : Torus l, c k * hatMu l l0 k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3))) +
      d0 * muKernel l l0 (-z) := fun z => by
    have hpt : ∀ u : Torus l,
        muKernel l l0 u * hAvg (wordAction (Torus l) N) (z + u) w.ofLp =
        muKernel l l0 u * m0 -
        muKernel l l0 u * (∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k (z + u) / ((l : ℝ) + 3))) +
        muKernel l l0 u * (if z + u = 0 then d0 else 0) := fun u => by rw [hty6 (z + u)]; ring
    dsimp [Hmu]
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      muKernel_sum_one hl0, one_mul]
    congr 1
    · congr 1
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      have h1 : ∀ u : Torus l, muKernel l l0 u * (c k * Real.cos (2 * Real.pi * torusDot k (z + u) / ((l : ℝ) + 3))) =
          c k * (muKernel l l0 u * Real.cos (2 * Real.pi * torusDot k (z + u) / ((l : ℝ) + 3))) := fun _ => by ring
      simp_rw [h1, ← Finset.mul_sum, muKernel_conv_cos]; ring
    · rw [Finset.sum_eq_single (-z)]
      · simp [mul_comm]
      · intro u _ hne; simp [show z + u ≠ 0 from fun h => hne (eq_neg_of_add_eq_zero_right h)]
      · intro h; exact absurd (Finset.mem_univ (-z)) h
  have hd0_eq : d0 = ((p : ℝ) / (N : ℝ)) * dotProduct v v := by
    dsimp [d0]; rw [sectorNu_dweight, toWordVec_norm_sq]
  have hd0_nn : 0 ≤ d0 := by
    rw [hd0_eq]; exact mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have hm0_sub_c0 : m0 - c 0 = a_raw - d0 / (N : ℝ) := by
    have ha_eq : a_raw = (N : ℝ)⁻¹ * ∑ z : Torus l, hAvg (wordAction (Torus l) N) z w.ofLp := by
      dsimp [a_raw]; rw [inner_KFullOp_eq_sum_hForm]
      have hsz : ∑ z : Torus l, ∑ x : Torus l, hForm (wordAction (Torus l) N) x (x + z) w.ofLp =
          ∑ x : Torus l, ∑ y : Torus l, hForm (wordAction (Torus l) N) x y w.ofLp := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ => Fintype.sum_equiv (Equiv.addLeft x) _ _ fun _ => rfl
      unfold hAvg; rw [← Finset.mul_sum, hsz]; dsimp [N]; field_simp
    have hsum : ∑ z : Torus l, hAvg (wordAction (Torus l) N) z w.ofLp = (N : ℝ) * m0 - (N : ℝ) * c 0 + d0 := by
      have hty6' : ∀ z : Torus l, hAvg (wordAction (Torus l) N) z w.ofLp =
          m0 - ∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) +
            if z = 0 then d0 else 0 := hty6
      simp_rw [hty6', Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have h1 : ∑ z : Torus l, m0 = (N : ℝ) * m0 := by simp [Torus, N]
      have h2 : ∑ z : Torus l, ∑ k : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
          (N : ℝ) * c 0 := by
        rw [Finset.sum_comm]
        have ht : ∀ k : Torus l, c k * ∑ z : Torus l, Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
            if k = 0 then (N : ℝ) * c 0 else 0 := fun k => by
          have hs : ∀ z : Torus l, torusDot k z = torusDot z k := fun z => by unfold torusDot; congr 1; ring
          simp_rw [hs]; rw [torus_cos_orth l k]; split_ifs with hk
          · subst hk; dsimp [N]; ring
          · ring
        have heq_s : ∑ k : Torus l, ∑ z : Torus l, c k * Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) =
            ∑ k : Torus l, c k * ∑ z : Torus l, Real.cos (2 * Real.pi * torusDot k z / ((l : ℝ) + 3)) :=
          Finset.sum_congr rfl fun k _ => (Finset.mul_sum _ _ _).symm
        rw [heq_s]; simp_rw [ht]; simp
      have h3 : ∑ z : Torus l, (if z = 0 then d0 else 0) = d0 := by
        rw [Finset.sum_eq_single 0]
        · simp
        · intro z _ hz; exact ite_eq_right hz
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [h1, h2, h3]
    rw [ha_eq, hsum]; field_simp; ring
  have hNa_raw : (p : ℝ) * (1 - (p : ℝ) / (N : ℝ)) * dotProduct v v ≤ (N : ℝ) * a_raw := by
    dsimp [a_raw]; rw [inner_KFullOp_eq_sum_hForm]
    have hsum_eq : ∑ x : Torus l, ∑ y : Torus l, hForm (wordAction (Torus l) N) x y w.ofLp =
        (1 / 4 : ℝ) * ∑ x : X (torus l), ∑ y : X (torus l), ∑ A : HSec (torus l) p,
          (v (permAction (Equiv.swap x y) A) - v A) ^ 2 := by
      have hpt : ∀ x y : Torus l, hForm (wordAction (Torus l) N) x y w.ofLp =
          (1 / 4 : ℝ) * ∑ A : HSec (torus l) p, (v (permAction (Equiv.swap x y) A) - v A) ^ 2 :=
        fun x y => (toWordVec_hForm l p x y v).trans (hSwapMat_quad l p x y v)
      simp_rw [hpt, ← Finset.mul_sum]; rfl
    rw [hsum_eq]
    have hcomplete : ∑ x : X (torus l), ∑ y : X (torus l), ∑ A : HSec (torus l) p,
        (v (permAction (Equiv.swap x y) A) - v A) ^ 2 =
        4 * (p : ℝ) * ((N : ℝ) - (p : ℝ) + 1) * dotProduct v v := by
      cases p with
      | zero =>
        simp only [Nat.cast_zero, mul_zero, zero_mul]
        refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => Finset.sum_eq_zero fun A _ => ?_
        have hA : A.1 = ∅ := Finset.card_eq_zero.mp A.2
        have hfix : permAction (Equiv.swap x y) A = A := by ext z; simp [permAction, hA]
        rw [hfix, sub_self, zero_pow (by norm_num)]
      | succ q =>
        have hcomp := sum_swap_complete_eq (l := torus l) (p := q) v
        have hsp : Sp (torus l) q v = 0 := hker q rfl
        rw [hsp, dotProduct_zero, sub_zero] at hcomp
        have hVN : (V (torus l) : ℝ) = (N : ℝ) := rfl
        rw [hVN] at hcomp; push_cast at hcomp ⊢; linarith only [hcomp]
    rw [hcomplete]
    have hlhs : (N : ℝ) * (((1 / 4 : ℝ) * (4 * (p : ℝ) * ((N : ℝ) - (p : ℝ) + 1) * dotProduct v v)) / (N : ℝ) ^ 2) =
        (p : ℝ) * (1 - (p : ℝ) / (N : ℝ) + 1 / (N : ℝ)) * dotProduct v v := by
      field_simp
    rw [hlhs]
    have hv_nn : 0 ≤ dotProduct v v := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (by linarith only [show (0 : ℝ) ≤ 1 / (N : ℝ) by positivity]) (Nat.cast_nonneg _)) hv_nn
  set e : ℝ := dotProduct v (HMat (torus l) p *ᵥ v) / (N : ℝ)
  have hNe : (N : ℝ) * e = dotProduct v (HMat (torus l) p *ᵥ v) := mul_div_cancel₀ _ hN_pos.ne'
  have hHmu0_le : Hmu 0 ≤ 3 * (l0 : ℝ) ^ 2 * e := by
    have h0 := hAvg_muKernel_zero_le hl0 hl0R v
    simpa only [Hmu, zero_add] using h0
  have hfreq : a_raw - Hmu 0 ≤ ∑ k ∈ Finset.univ.erase (0 : Torus l), c k * hatMu l l0 k := by
    have h1 := hHmu_eq 0
    have hcos0 : ∀ k : Torus l, Real.cos (2 * Real.pi * torusDot k 0 / ((l : ℝ) + 3)) = 1 :=
      fun k => by simp [torusDot]
    simp_rw [hcos0, mul_one] at h1
    set Ser : ℝ := ∑ k ∈ Finset.univ.erase (0 : Torus l), c k * hatMu l l0 k
    have hsplit : ∑ k : Torus l, c k * hatMu l l0 k = c 0 * hatMu l l0 0 + Ser :=
      (Finset.add_sum_erase Finset.univ (fun k : Torus l => c k * hatMu l l0 k) (Finset.mem_univ (0 : Torus l))).symm
    rw [hsplit, hatMu_zero hl0, mul_one] at h1
    have hmu_0 : d0 * muKernel l l0 (-0) = d0 * ((l0 : ℝ) ^ 3)⁻¹ := by
      rw [neg_zero, muKernel_zero hl0 hl0R.le]
    have hl0N : ((l0 : ℝ) ^ 3) ≤ (N : ℝ) := by
      dsimp [N]; exact_mod_cast Nat.pow_le_pow_left hl0R.le 3
    have hd_cmp : d0 / (N : ℝ) ≤ d0 * ((l0 : ℝ) ^ 3)⁻¹ := by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hl0N) hd0_nn
    calc a_raw - Hmu 0
        = Ser + (d0 / (N : ℝ) - d0 * ((l0 : ℝ) ^ 3)⁻¹) := by
          rw [h1, hmu_0]; linarith only [hm0_sub_c0]
      _ ≤ Ser := by linarith only [hd_cmp]
  have hdiff : ∀ d : Fin 3,
      (∑ k ∈ Finset.univ.erase (0 : Torus l),
        c k * hatMu l l0 k * (∑ z ∈ stepSupp n, stepProb n z *
          (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (z : ℝ))))) -
      d0 * ((l0 : ℝ) ^ 3)⁻¹ ≤
      ∑ z ∈ stepSupp n, stepProb n z * Hmu (z • unitVec l d) := by
    intro d
    have hHmu0_nn : 0 ≤ Hmu 0 := Finset.sum_nonneg fun u _ =>
      mul_nonneg (muKernel_nonneg l l0 u) (hAvg_nonneg _ _ _)
    have hterm : ∀ z ∈ stepSupp n,
        (∑ k ∈ Finset.univ.erase (0 : Torus l),
          c k * hatMu l l0 k * (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (z : ℝ)))) -
        d0 * ((l0 : ℝ) ^ 3)⁻¹ ≤ Hmu (z • unitVec l d) := by
      intro z _
      have hz_eq := hHmu_eq (z • unitVec l d)
      have h0_eq := hHmu_eq 0
      simp_rw [torus_cos_zsmul] at hz_eq
      have hcos0 : ∀ k : Torus l, Real.cos (2 * Real.pi * torusDot k 0 / ((l : ℝ) + 3)) = 1 :=
        fun k => by simp [torusDot]
      simp_rw [hcos0, mul_one] at h0_eq
      set Sz : ℝ := ∑ k ∈ Finset.univ.erase (0 : Torus l),
        c k * hatMu l l0 k * (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (z : ℝ)))
      have hsub : (∑ k : Torus l, c k * hatMu l l0 k) -
          (∑ k : Torus l, c k * hatMu l l0 k *
            Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (z : ℝ))) = Sz := by
        rw [← Finset.sum_sub_distrib,
          ← Finset.add_sum_erase Finset.univ
            (fun k : Torus l => c k * hatMu l l0 k -
              c k * hatMu l l0 k * Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (z : ℝ)))
            (Finset.mem_univ (0 : Torus l))]
        have h0t : c 0 * hatMu l l0 0 - c 0 * hatMu l l0 0 *
            Real.cos (2 * Real.pi * (((0 : Torus l) d).val : ℝ) / ((l : ℝ) + 3) * (z : ℝ)) = 0 := by
          simp [ZMod.val_zero]
        rw [h0t, zero_add]; exact Finset.sum_congr rfl fun _ _ => by ring
      have hmu_nn : 0 ≤ d0 * muKernel l l0 (-(z • unitVec l d)) := mul_nonneg hd0_nn (muKernel_nonneg _ _ _)
      have hmu_0 : d0 * muKernel l l0 (-0) = d0 * ((l0 : ℝ) ^ 3)⁻¹ := by
        rw [neg_zero, muKernel_zero hl0 hl0R.le]
      have hrel : Hmu (z • unitVec l d) = Hmu 0 + Sz + d0 * muKernel l l0 (-(z • unitVec l d)) - d0 * muKernel l l0 (-0) := by
        rw [hz_eq, h0_eq, ← hsub]; ring
      rw [hrel, hmu_0]
      linarith only [hmu_nn, hHmu0_nn]
    have hsum := Finset.sum_le_sum fun z hz =>
      mul_le_mul_of_nonneg_left (hterm z hz) (stepProb_nonneg n z)
    refine le_trans (le_of_eq ?_) hsum
    rw [Finset.sum_congr rfl fun z _ => mul_sub _ _ _, Finset.sum_sub_distrib,
      ← Finset.sum_mul, stepProb_sum_one hn, one_mul]
    congr 1; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun z _ => by ring
  have hsum3 : (1 - η) * stepVar n * FerroSpinGap.gap l * (a_raw - 3 * (l0 : ℝ) ^ 2 * e) -
      3 * d0 * ((l0 : ℝ) ^ 3)⁻¹ ≤
      ∑ d : Fin 3, ∑ z ∈ stepSupp n, stepProb n z * Hmu (z • unitVec l d) := by
    refine le_trans ?_ (Finset.sum_le_sum fun d _ => hdiff d)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hpt_k : ∀ k ∈ Finset.univ.erase (0 : Torus l),
        (1 - η) * stepVar n * FerroSpinGap.gap l * (c k * hatMu l l0 k) ≤
        ∑ d : Fin 3, c k * hatMu l l0 k * (∑ z ∈ stepSupp n, stepProb n z *
          (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (z : ℝ)))) := by
      intro k hk
      have hkne : k ≠ 0 := (Finset.mem_erase.mp hk).1
      obtain ⟨d0, hd0⟩ : ∃ d0 : Fin 3, k d0 ≠ 0 := by
        by_contra h0; push Not at h0; exact hkne (funext h0)
      have hterm_nn : ∀ d : Fin 3, 0 ≤ c k * hatMu l l0 k * (∑ z ∈ stepSupp n, stepProb n z *
          (1 - Real.cos (2 * Real.pi * ((k d).val : ℝ) / ((l : ℝ) + 3) * (z : ℝ)))) := fun d =>
        mul_nonneg (mul_nonneg (hc_nn k) (hatMu_nonneg l l0 k))
          (Finset.sum_nonneg fun z _ => mul_nonneg (stepProb_nonneg n z)
            (sub_nonneg.mpr (Real.cos_le_one _)))
      refine le_trans ?_ (Finset.single_le_sum (fun d _ => hterm_nn d) (Finset.mem_univ d0))
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hc_nn k) (hatMu_nonneg l l0 k))
      set tf : ℝ := 2 * Real.pi * ((k d0).val : ℝ) / R l
      set t : ℝ := if tf ≤ Real.pi then tf else 2 * Real.pi - tf
      have hcos_eq : ∀ z : ℤ, Real.cos (tf * (z : ℝ)) = Real.cos (t * (z : ℝ)) := by
        intro z; dsimp [t]; split_ifs
        · rfl
        · have hsin0 : Real.sin ((z : ℝ) * (2 * Real.pi)) = 0 := by
            rw [show (z : ℝ) * (2 * Real.pi) = ((2 * z : ℤ) : ℝ) * Real.pi by push_cast; ring]
            exact Real.sin_int_mul_pi (2 * z)
          rw [show (2 * Real.pi - tf) * (z : ℝ) = (z : ℝ) * (2 * Real.pi) - tf * (z : ℝ) by ring,
            Real.cos_sub, Real.cos_int_mul_two_pi, hsin0]
          ring
      have ha1 : 1 ≤ (k d0).val := Nat.pos_of_ne_zero fun h0 =>
        hd0 (ZMod.val_injective (l + 3) (h0.trans ZMod.val_zero.symm))
      have ha2 : (k d0).val ≤ l + 2 := Nat.le_of_lt_succ (ZMod.val_lt (k d0))
      have ht_lo : 2 * Real.pi / R l ≤ t := by
        dsimp [t, tf]; split_ifs
        · have h1r : (1 : ℝ) ≤ (k d0).val := by exact_mod_cast ha1
          refine div_le_div_of_nonneg_right ?_ (R_pos l).le
          calc 2 * Real.pi = 2 * Real.pi * 1 := (mul_one _).symm
            _ ≤ 2 * Real.pi * (k d0).val := mul_le_mul_of_nonneg_left h1r (by positivity)
        · have h2r : ((k d0).val : ℝ) ≤ (l : ℝ) + 2 := by exact_mod_cast ha2
          have hR_eq : R l = (l : ℝ) + 3 := rfl
          have hR_pos : 0 < R l := R_pos l
          have hdiff_eq : 2 * Real.pi - 2 * Real.pi * ((k d0).val : ℝ) / R l =
              2 * Real.pi * (R l - (k d0).val) / R l := by field_simp
          rw [hdiff_eq]
          refine div_le_div_of_nonneg_right ?_ hR_pos.le
          have h1 : (1 : ℝ) ≤ R l - (k d0).val := by rw [hR_eq]; linarith only [h2r]
          calc 2 * Real.pi = 2 * Real.pi * 1 := (mul_one _).symm
            _ ≤ 2 * Real.pi * (R l - (k d0).val) := mul_le_mul_of_nonneg_left h1 (by positivity)
      have ht_hi : t ≤ Real.pi := by
        dsimp [t, tf]; split_ifs with h
        · exact h
        · push Not at h; linarith only [h]
      have hstep := stepProb_fourier_lb hη hη1 (R_ge_three l) hn_big hsmall ht_lo ht_hi
      have hR_eq : R l = (l : ℝ) + 3 := rfl
      have hgap_eq : FerroSpinGap.gap l = 1 - Real.cos (2 * Real.pi / R l) := rfl
      rw [hgap_eq]
      refine hstep.trans_eq (Finset.sum_congr rfl fun z _ => ?_)
      rw [← hcos_eq z]; dsimp [tf]; rw [hR_eq]
    have hk_sum := Finset.sum_le_sum hpt_k
    rw [← Finset.mul_sum, Finset.sum_comm] at hk_sum
    have hcoeff_nn : 0 ≤ (1 - η) * stepVar n * FerroSpinGap.gap l :=
      mul_nonneg (mul_nonneg (by linarith only [hη1]) hs_pos.le) (FerroSpinGap.gap_pos l).le
    have h1 := mul_le_mul_of_nonneg_left
      (show a_raw - 3 * (l0 : ℝ) ^ 2 * e ≤ ∑ k ∈ Finset.univ.erase (0 : Torus l), c k * hatMu l l0 k by
        linarith only [hfreq, hHmu0_le]) hcoeff_nn
    have h3 : (((3 : ℕ) : ℝ) * (d0 * ((l0 : ℝ) ^ 3)⁻¹)) = 3 * d0 * ((l0 : ℝ) ^ 3)⁻¹ := by push_cast; ring
    linarith only [h1, hk_sum, h3]
  rw [hV_eq]
  have hmul := mul_le_mul_of_nonneg_left hsum3 (show 0 ≤ (stepVar n)⁻¹ * (N : ℝ) by positivity)
  have hL : (stepVar n)⁻¹ * (N : ℝ) *
      ((1 - η) * stepVar n * FerroSpinGap.gap l * (a_raw - 3 * (l0 : ℝ) ^ 2 * e) -
        3 * d0 * ((l0 : ℝ) ^ 3)⁻¹) =
      (1 - η) * FerroSpinGap.gap l * ((N : ℝ) * a_raw) -
      3 * (1 - η) * FerroSpinGap.gap l * (l0 : ℝ) ^ 2 * ((N : ℝ) * e) -
      3 * (p : ℝ) / (stepVar n * (l0 : ℝ) ^ 3) * dotProduct v v := by
    rw [hd0_eq]; field_simp
  rw [hL, hNe] at hmul
  have hH_nn : 0 ≤ dotProduct v (HMat (torus l) p *ᵥ v) := by
    rw [HMat_quad]; exact Finset.sum_nonneg fun _ _ => hSwapMat_quad_nonneg _ _ _ _ _
  have h1 := mul_le_mul_of_nonneg_left hNa_raw
    (mul_nonneg (show 0 ≤ 1 - η by linarith only [hη1]) (FerroSpinGap.gap_pos l).le)
  have h1' : (1 - η) * FerroSpinGap.gap l * (p : ℝ) * (1 - (p : ℝ) / (V (torus l) : ℝ)) * dotProduct v v ≤
      (1 - η) * FerroSpinGap.gap l * ((N : ℝ) * a_raw) := by
    calc _ = (1 - η) * FerroSpinGap.gap l * ((p : ℝ) * (1 - (p : ℝ) / (N : ℝ)) * dotProduct v v) := by
            have hN_eq : (N : ℝ) = (V (torus l) : ℝ) := rfl; rw [hN_eq]; ring
      _ ≤ _ := h1
  have h2 : 3 * (1 - η) * FerroSpinGap.gap l * (l0 : ℝ) ^ 2 * dotProduct v (HMat (torus l) p *ᵥ v) ≤
      3 * FerroSpinGap.gap l * (l0 : ℝ) ^ 2 * dotProduct v (HMat (torus l) p *ᵥ v) := by
    refine mul_le_mul_of_nonneg_right ?_ hH_nn
    have hcoeff : 0 ≤ 3 * FerroSpinGap.gap l * (l0 : ℝ) ^ 2 :=
      mul_nonneg (mul_nonneg (by norm_num) (FerroSpinGap.gap_pos l).le) (sq_nonneg _)
    calc 3 * (1 - η) * FerroSpinGap.gap l * (l0 : ℝ) ^ 2
        = (1 - η) * (3 * FerroSpinGap.gap l * (l0 : ℝ) ^ 2) := by ring
      _ ≤ 3 * FerroSpinGap.gap l * (l0 : ℝ) ^ 2 := mul_le_of_le_one_left hcoeff (by linarith only [hη])
  linarith only [hmul, h1', h2]

/-- **Upper bound on ANY rectangular sub-box (or torus)** for bounded displacements `|δ j| ≤ 2n + l0`. -/
lemma VBox_quad_le {l l0 n p : ℕ} (hl0 : 1 ≤ l0) (hn : 1 ≤ n)
    (v : HSec (torus l) p → ℝ)
    (P : Torus l → Prop) [DecidablePred P]
    (hconv : ∀ (x : Torus l) (δ : Fin 3 → ℤ),
      (∀ j : Fin 3, (δ j).natAbs ≤ 2 * n + l0) →
      P x → P (x + fun i => (δ i : ZMod (l + 3))) →
      ∀ (i : Fin 3) (k : ℕ), k ≤ (δ i).natAbs →
        let x' := x + (fun j => if j < i then (δ j : ZMod (l + 3)) else 0)
        P (x' + (if 0 ≤ δ i then (k : ℤ) else -(k : ℤ)) • unitVec l i)) :
    (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
      ∑ u : Torus l, muKernel l l0 u *
        ∑ x ∈ Finset.univ.filter (fun x => P x ∧ P (x + z • unitVec l i + u)),
          dotProduct v (hSwapMat l p x (x + z • unitVec l i + u) *ᵥ v) ≤
      (1 + 12 * ((l0 : ℝ) / (n : ℝ)) + 9 * ((l0 : ℝ) / (n : ℝ)) ^ 2) *
        ∑ i : Fin 3, ∑ w ∈ Finset.univ.filter (fun w => P w ∧ P (w + unitVec l i)),
          dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) := by
  let Edir : Fin 3 → ℝ := fun i =>
    ∑ w ∈ Finset.univ.filter (fun w => P w ∧ P (w + unitVec l i)),
      dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v)
  have hEdir_nn : ∀ i, 0 ≤ Edir i := fun i => Finset.sum_nonneg fun _ _ => hSwapMat_quad_nonneg _ _ _ _ _
  have hs_pos : 0 < stepVar n := lt_of_lt_of_le (by positivity) (stepVar_bounds hn).1
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn
  have hterm : ∀ (i : Fin 3) (z : ℤ), z ∈ stepSupp n →
      ∑ u : Torus l, muKernel l l0 u *
        ∑ x ∈ Finset.univ.filter (fun x => P x ∧ P (x + z • unitVec l i + u)),
          dotProduct v (hSwapMat l p x (x + z • unitVec l i + u) *ᵥ v) ≤
      (|(z : ℝ)| + 3 * (l0 : ℝ)) *
        (|(z : ℝ)| * Edir i + (l0 : ℝ) * ∑ j : Fin 3, Edir j) := by
    intro i z hz
    have hza : |(z : ℝ)| ≤ 2 * (n : ℝ) := (stepSupp_abs_bounds hz).2
    have hz_nat : z.natAbs ≤ 2 * n := by
      have h1 : |z| ≤ ((2 * n : ℕ) : ℤ) := by
        exact_mod_cast (by push_cast; exact hza : |(z : ℝ)| ≤ ((2 * n : ℕ) : ℝ))
      rw [← Int.natCast_natAbs] at h1; exact_mod_cast h1
    let F : Torus l → ℝ := fun u =>
      ∑ x ∈ Finset.univ.filter (fun x => P x ∧ P (x + z • unitVec l i + u)),
        dotProduct v (hSwapMat l p x (x + z • unitVec l i + u) *ᵥ v)
    have hbox : ∀ a b : BoxPt l0 l0 l0,
        F (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b) ≤
        (|(z : ℝ)| + 3 * (l0 : ℝ)) *
          (|(z : ℝ)| * Edir i + (l0 : ℝ) * ∑ j : Fin 3, Edir j) := by
      intro a b
      let du : Fin 3 → ℤ := fun
        | 0 => (a.1.val : ℤ) - (b.1.val : ℤ)
        | 1 => (a.2.1.val : ℤ) - (b.2.1.val : ℤ)
        | 2 => (a.2.2.val : ℤ) - (b.2.2.val : ℤ)
      let δ : Fin 3 → ℤ := fun j => (if j = i then z else 0) + du j
      have hdu_le : ∀ j : Fin 3, |(du j : ℝ)| ≤ (l0 : ℝ) := fun j => by
        fin_cases j
        · exact int_sub_abs_le a.1.isLt b.1.isLt
        · exact int_sub_abs_le a.2.1.isLt b.2.1.isLt
        · exact int_sub_abs_le a.2.2.isLt b.2.2.isLt
      have hδ_le : ∀ j : Fin 3, |(δ j : ℝ)| ≤ (if j = i then |(z : ℝ)| else 0) + (l0 : ℝ) := fun j => by
        dsimp [δ]; push_cast
        have htri := abs_add_le (if j = i then (z : ℝ) else 0) (du j : ℝ)
        have hdu_j := hdu_le j
        split_ifs at htri ⊢
        · linarith only [htri, hdu_j]
        · rw [abs_zero] at htri; linarith only [htri, hdu_j]
      have hδ_nat : ∀ j : Fin 3, (δ j).natAbs ≤ 2 * n + l0 := fun j => by
        have hdu_n : (du j).natAbs < l0 := by
          fin_cases j
          · exact int_sub_natAbs_lt a.1.isLt b.1.isLt
          · exact int_sub_natAbs_lt a.2.1.isLt b.2.1.isLt
          · exact int_sub_natAbs_lt a.2.2.isLt b.2.2.isLt
        have h1 : (δ j).natAbs ≤ (if j = i then z else 0).natAbs + (du j).natAbs :=
          Int.natAbs_add_le (if j = i then z else 0) (du j)
        by_cases hji : j = i
        · rw [ite_eq_left hji] at h1; omega
        · rw [ite_eq_right hji, Int.natAbs_zero, zero_add] at h1; omega
      have hvec : (fun j : Fin 3 => (δ j : ZMod (l + 3))) =
          z • unitVec l i + (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b) := by
        funext j; fin_cases j <;> fin_cases i <;> simp [δ, du, unitVec, boxEmb]
      have hdisp := hSwapMat_disp_sum_le l p v P δ
        (fun x' hx' hy' i' k' hk' => hconv x' δ hδ_nat hx' hy' i' k' hk')
      rw [hvec] at hdisp
      have hsum1 : ∑ j : Fin 3, |(δ j : ℝ)| ≤ |(z : ℝ)| + 3 * (l0 : ℝ) := by
        have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hδ_le j
        rw [Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ i] at h
        simp only [Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul] at h
        push_cast at h; exact h
      have hsum2 : ∑ j : Fin 3, |(δ j : ℝ)| * Edir j ≤
          |(z : ℝ)| * Edir i + (l0 : ℝ) * ∑ j : Fin 3, Edir j := by
        have h := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) =>
          mul_le_mul_of_nonneg_right (hδ_le j) (hEdir_nn j)
        simp_rw [add_mul, Finset.sum_add_distrib, ite_mul, zero_mul, ← Finset.mul_sum] at h
        simpa only [Finset.sum_ite_eq' Finset.univ i, Finset.mem_univ, ite_true] using h
      have hdisp' : F (boxEmb (0 : Torus l) a - boxEmb (0 : Torus l) b) ≤
          (∑ j : Fin 3, |(δ j : ℝ)|) * ∑ j : Fin 3, |(δ j : ℝ)| * Edir j := by
        dsimp [F]; simpa only [add_assoc] using hdisp
      exact hdisp'.trans (mul_le_mul hsum1 hsum2
        (Finset.sum_nonneg fun j _ => mul_nonneg (abs_nonneg _) (hEdir_nn j)) (by positivity))
    have hl0_pos : (0 : ℝ) < l0 := by exact_mod_cast hl0
    change ∑ u : Torus l, muKernel l l0 u * F u ≤ _
    rw [sum_muKernel_mul F]
    calc _ ≤ ((l0 : ℝ) ^ 6)⁻¹ * ∑ _a : BoxPt l0 l0 l0, ∑ _b : BoxPt l0 l0 l0,
            ((|(z : ℝ)| + 3 * (l0 : ℝ)) * (|(z : ℝ)| * Edir i + (l0 : ℝ) * ∑ j : Fin 3, Edir j)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hbox a b) (by positivity)
      _ = _ := by simp [BoxPt, Fintype.card_prod, Fintype.card_fin]; field_simp
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) =>
    Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left (hterm i z hz) (stepProb_nonneg n z)
  have hrhs : ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        ((|(z : ℝ)| + 3 * (l0 : ℝ)) * (|(z : ℝ)| * Edir i + (l0 : ℝ) * ∑ j : Fin 3, Edir j)) =
      (stepVar n + 6 * (l0 : ℝ) * ∑ z ∈ stepSupp n, stepProb n z * |(z : ℝ)| + 9 * (l0 : ℝ) ^ 2) *
        ∑ j : Fin 3, Edir j := by
    rw [Finset.sum_comm]
    have hpt : ∀ z ∈ stepSupp n,
        ∑ i : Fin 3, stepProb n z *
          ((|(z : ℝ)| + 3 * (l0 : ℝ)) * (|(z : ℝ)| * Edir i + (l0 : ℝ) * ∑ j : Fin 3, Edir j)) =
        (stepProb n z * (z : ℝ) ^ 2 + 6 * (l0 : ℝ) * (stepProb n z * |(z : ℝ)|) +
          9 * (l0 : ℝ) ^ 2 * stepProb n z) * ∑ j : Fin 3, Edir j := by
      intro z _
      rw [← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hz2 : |(z : ℝ)| ^ 2 = (z : ℝ) ^ 2 := sq_abs _
      push_cast; rw [← hz2]; ring
    rw [Finset.sum_congr rfl hpt, ← Finset.sum_mul]
    congr 1
    simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, stepProb_sum_one hn, mul_one]
    rfl
  rw [hrhs] at hsum
  refine (mul_le_mul_of_nonneg_left hsum (by positivity)).trans ?_
  rw [← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => hEdir_nn j)
  have h1 := stepFirst_le hn
  have hs_lo := (stepVar_bounds hn).1
  rw [inv_mul_le_iff₀ hs_pos]
  have hmul_l0 := mul_le_mul_of_nonneg_left hs_lo (show 0 ≤ 12 * ((l0 : ℝ) / (n : ℝ)) by positivity)
  have hmul_l02 := mul_le_mul_of_nonneg_left hs_lo (show 0 ≤ 9 * ((l0 : ℝ) / (n : ℝ)) ^ 2 by positivity)
  have hs1 : 12 * ((l0 : ℝ) / (n : ℝ)) * (n : ℝ) ^ 2 = 12 * (l0 : ℝ) * (n : ℝ) := by field_simp
  have hs2 : 9 * ((l0 : ℝ) / (n : ℝ)) ^ 2 * (n : ℝ) ^ 2 = 9 * (l0 : ℝ) ^ 2 := by field_simp
  have hstep1 : 6 * (l0 : ℝ) * ∑ z ∈ stepSupp n, stepProb n z * |(z : ℝ)| ≤ 12 * (l0 : ℝ) * (n : ℝ) := by
    have := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 6 * (l0 : ℝ) by positivity)
    linarith only [this]
  linarith only [hstep1, hmul_l0, hmul_l02, hs1, hs2]

/-- Whole-torus upper bound `VMat ≤ (1 + 12 l0/n + 9 (l0/n)^2) HMat`. -/
lemma VMat_le_HMat {l l0 n p : ℕ} (hl0 : 1 ≤ l0) (hn : 1 ≤ n)
    (v : HSec (torus l) p → ℝ) :
    dotProduct v (VMat l l0 n p *ᵥ v) ≤
      (1 + 12 * ((l0 : ℝ) / (n : ℝ)) + 9 * ((l0 : ℝ) / (n : ℝ)) ^ 2) *
        dotProduct v (HMat (torus l) p *ᵥ v) := by
  have h := VBox_quad_le hl0 hn v (fun _ => True) (fun _ _ _ _ _ _ _ _ => trivial)
  have hL : dotProduct v (VMat l l0 n p *ᵥ v) =
      (stepVar n)⁻¹ * ∑ i : Fin 3, ∑ z ∈ stepSupp n, stepProb n z *
        ∑ u : Torus l, muKernel l l0 u * ∑ x : Torus l,
          dotProduct v (hSwapMat l p x (x + z • unitVec l i + u) *ᵥ v) := by
    unfold VMat
    simp only [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
  have hR : dotProduct v (HMat (torus l) p *ᵥ v) =
      ∑ i : Fin 3, ∑ w : Torus l, dotProduct v (hSwapMat l p w (w + unitVec l i) *ᵥ v) := by
    rw [HMat_quad, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun (w : Torus l) _ => ?_
    have ht : tip (l := torus l) (w, i) = w + unitVec l i := by
      funext j; change (torus l).neighbor (w, i) j = w j + unitVec l i j
      by_cases hji : j = i
      · subst hji; simp [torus, unitVec]
      · simp [torus, unitVec, hji]
    rw [ht]
  rw [hL, hR]; simpa only [and_self, Finset.filter_true] using h

end SmoothOperator

end FerroHelix
