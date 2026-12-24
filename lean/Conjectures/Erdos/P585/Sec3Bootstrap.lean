import Mathlib
import Conjectures.Erdos.P585.K44
import Conjectures.Erdos.P585.Spec
import Conjectures.Erdos.P585.CyclesSwitches
import Conjectures.Erdos.P585.Sec3BlockAux
import Conjectures.Erdos.P585.Sec3Claim31

/-!
# Section 3 Moderate-Degree Regular Subgraph Elimination

This module builds on `Sec3Claim31` to prove `rule_out_bipartite_regular`:
for `L = log₂ log₂ n ≥ L₀(hE3, hE4, h21)`, no nonempty `⌊L^{θ / 6}⌋`-regular bipartite
graph on at most `n` vertices can avoid two edge-disjoint cycles on a common vertex set.

The proof uses a clean 3-step descent:
- Step 1: `r₀ = ⌊L^{θ / 6}⌋`, `T = log n` → Claim 3.1 + `h21` or ball subgraph → `r₁ = ⌊L^{θ^2 / 150}⌋`-regular on `≤ exp (L^2)` vertices.
- Step 2: `r₁`, `T = L^2` → Claim 3.1 + `h21` or ball subgraph → `r₂ = ⌊L^{θ^3 / 3000}⌋`-regular on `≤ exp ((log L)^3)` vertices.
- Step 3: `r₂`, `T = (log L)^3` → `trivial_high_girth_regular` + `h21` directly (no degeneracy hypothesis needed!).
-/

namespace Conjectures.Erdos.P585

open scoped BigOperators
open SimpleGraph

/-! ## Section 1: Pure-Real Asymptotic Threshold Helpers -/

/-- For any `A > 0` and `α > 0`, `A * log y ≤ y ^ α` for sufficiently large `y`. -/
lemma mul_log_le_rpow_of_ge {A α y : ℝ} (hA : 0 < A) (hα : 0 < α)
    (hy : max 1 ((2 * A / α) ^ (2 / α)) ≤ y) :
    A * Real.log y ≤ y ^ α := by
  have hy1 : 1 ≤ y := le_trans (le_max_left _ _) hy
  have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one hy1
  have hlog : Real.log y ≤ y ^ (α / 2) / (α / 2) := s3_log_le_rpow_div (by positivity) hy_pos
  have hy_pow : 2 * A / α ≤ y ^ (α / 2) := by
    have hbase : (2 * A / α) ^ (2 / α) ≤ y := le_trans (le_max_right _ _) hy
    have hpow := Real.rpow_le_rpow (Real.rpow_nonneg (by positivity) _) hbase (by positivity : 0 ≤ α / 2)
    rw [← Real.rpow_mul (by positivity)] at hpow
    have hmul : (2 / α) * (α / 2) = 1 := by field_simp [ne_of_gt hα]
    rw [hmul, Real.rpow_one] at hpow
    exact hpow
  have hprod : y ^ (α / 2) * y ^ (α / 2) = y ^ α := by
    rw [← Real.rpow_add hy_pos]
    congr 1; ring
  calc
    A * Real.log y ≤ A * (y ^ (α / 2) / (α / 2)) := mul_le_mul_of_nonneg_left hlog hA.le
    _ = (2 * A / α) * y ^ (α / 2) := by ring
    _ ≤ y ^ (α / 2) * y ^ (α / 2) := mul_le_mul_of_nonneg_right hy_pow (Real.rpow_nonneg hy_pos.le _)
    _ = y ^ α := hprod

/-- If `C ≤ y ^ ε` and `0 < ε`, then `C ≤ L ^ ε` for `L ≥ max 1 (C ^ (1 / ε))`. -/
lemma le_rpow_of_ge_rpow_inv {C ε L : ℝ} (hC : 0 < C) (hε : 0 < ε)
    (hL : max 1 (C ^ (1 / ε)) ≤ L) : C ≤ L ^ ε := by
  have h1 : C ^ (1 / ε) ≤ L := le_trans (le_max_right _ _) hL
  have hp := Real.rpow_le_rpow (Real.rpow_nonneg hC.le _) h1 hε.le
  rw [← Real.rpow_mul hC.le, one_div_mul_cancel (ne_of_gt hε), Real.rpow_one] at hp
  exact hp

/-- Generic parameter threshold for one `Prop_E3` + `Prop_E4` descent step:
given `0 < α_in ≤ 1`, `0 < α_R`, `0 < α_out` with `2 * α_R < α_in / 8` and `α_out < α_R * θ`,
there exists `L_step ≥ 16` such that all `L ≥ L_step` satisfy every numerical hypothesis of
`regular_ball_descent_step`. -/
lemma exists_L_for_descent_step
    {C_in c_out c_out4 d₀_out4 R₀ θ α_in α_R α_out : ℝ}
    (hCin : 0 < C_in) (hcout : 0 < c_out) (hc4 : 0 < c_out4) (hd₀ : 1 ≤ d₀_out4)
    (hR₀ : 2 ≤ R₀) (hθ0 : 0 < θ) (_hθ1 : θ ≤ 1)
    (hα_in0 : 0 < α_in) (hα_in1 : α_in ≤ 1)
    (hα_R0 : 0 < α_R) (hα_out0 : 0 < α_out)
    (hgap1 : 2 * α_R < α_in / 8) (hgap2 : α_out < α_R * θ)
    (r₀_31 : ℕ) :
    ∃ L_step : ℝ, 16 ≤ L_step ∧ ∀ L : ℝ, L_step ≤ L →
      let r : ℕ := Nat.floor (L ^ α_in)
      let R : ℝ := L ^ α_R
      let r' : ℕ := Nat.floor (L ^ α_out)
      r₀_31 ≤ r ∧ 4 ≤ r ∧ (r : ℝ) ≤ L ∧
      R₀ ≤ R ∧
      C_in * R ^ 2 * Real.log (Real.log (r : ℝ) + 2) ≤ (r : ℝ) ^ ((1 : ℝ) / 8) ∧
      d₀_out4 ≤ c_out * R / Real.log R ∧
      1 ≤ r' ∧
      (r' : ℝ) ≤ c_out4 * (c_out * R / Real.log R) ^ θ := by
  let δ₁ : ℝ := (α_in / 8 - 2 * α_R) / 2
  have hδ₁ : 0 < δ₁ := by dsimp only [δ₁]; linarith
  let δ₂ : ℝ := (α_R - α_out / θ) / 2
  have hδ₂ : 0 < δ₂ := by
    dsimp only [δ₂]
    have hlt : α_out / θ < α_R := (div_lt_iff₀ hθ0).mpr (by linarith)
    linarith
  let K_r : ℝ := 2 * (r₀_31 : ℝ) + 16
  let B₁ : ℝ := max 1 (K_r ^ (1 / α_in))
  let B₂ : ℝ := max 1 (R₀ ^ (1 / α_R))
  let B₃ : ℝ := max 1 ((2 : ℝ) ^ (1 / α_out))
  let A_d : ℝ := 2 * C_in * (1 / δ₁ + 1)
  let B₄ : ℝ := max 1 (A_d ^ (1 / δ₁))
  let A_e : ℝ := (d₀_out4 + 1 / c_out4 ^ (1 / θ) + 1) / c_out / δ₂
  let B₅ : ℝ := max 1 (A_e ^ (1 / δ₂))
  let L_step : ℝ := max 16 (max B₁ (max B₂ (max B₃ (max B₄ B₅))))
  refine ⟨L_step, le_max_left _ _, ?_⟩
  intro L hL
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < L := by linarith
  have hL_B1 : B₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_B2 : B₂ ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_B3 : B₃ ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
  have hL_B4 : B₄ ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
  have hL_B5 : B₅ ≤ L :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _)))) |> fun h => le_trans h hL
  dsimp only
  let r : ℕ := Nat.floor (L ^ α_in)
  let R : ℝ := L ^ α_R
  let r' : ℕ := Nat.floor (L ^ α_out)
  have hL_αin : K_r ≤ L ^ α_in := le_rpow_of_ge_rpow_inv (by positivity) hα_in0 hL_B1
  have hr_lo : L ^ α_in / 2 ≤ (r : ℝ) := half_le_floor_of_two_le (by dsimp only [K_r] at hL_αin; linarith)
  have hr_hi : (r : ℝ) ≤ L ^ α_in := Nat.floor_le (by positivity)
  have hr_le_L : (r : ℝ) ≤ L := le_trans hr_hi (by
    calc L ^ α_in ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) hα_in1
    _ = L := Real.rpow_one L)
  have hr_ge_r₀ : r₀_31 ≤ r := by
    have : (r₀_31 : ℝ) ≤ (r : ℝ) := by dsimp only [K_r] at hL_αin; linarith
    exact_mod_cast this
  have hr_ge4 : 4 ≤ r := by
    have : (4 : ℝ) ≤ (r : ℝ) := by dsimp only [K_r] at hL_αin; linarith
    exact_mod_cast this
  have hR_ge : R₀ ≤ R := le_rpow_of_ge_rpow_inv (by linarith) hα_R0 hL_B2
  have hL_αout : (2 : ℝ) ≤ L ^ α_out := le_rpow_of_ge_rpow_inv (by norm_num) hα_out0 hL_B3
  have hr'_pos : 1 ≤ r' := Nat.le_floor (by push_cast; linarith)
  have hE3_dens : C_in * R ^ 2 * Real.log (Real.log (r : ℝ) + 2) ≤ (r : ℝ) ^ ((1 : ℝ) / 8) := by
    have hr_rpow : (1 / 2 : ℝ) * L ^ (α_in / 8) ≤ (r : ℝ) ^ ((1 : ℝ) / 8) := by
      have h1 := Real.rpow_le_rpow (by positivity) hr_lo (by norm_num : (0 : ℝ) ≤ 1 / 8)
      rw [Real.div_rpow (by positivity) (by norm_num), ← Real.rpow_mul hL_pos.le] at h1
      have h2_18 : (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ 2 := by
        calc (2 : ℝ) ^ ((1 : ℝ) / 8) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
      have hdiv : L ^ (α_in / 8) / 2 ≤ L ^ (α_in * (1 / 8)) / (2 : ℝ) ^ ((1 : ℝ) / 8) := by
        rw [show α_in * (1 / 8) = α_in / 8 by ring]
        exact div_le_div_of_nonneg_left (by positivity) (by positivity) h2_18
      linarith
    have hlog_le : Real.log (Real.log (r : ℝ) + 2) ≤ (1 / δ₁ + 1) * L ^ δ₁ := by
      have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (show 0 < r by omega)
      have hlogr_nn : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ r by omega))
      have h1 : Real.log (Real.log (r : ℝ) + 2) ≤ Real.log (r : ℝ) + 1 := by
        linarith [Real.log_le_sub_one_of_pos (show 0 < Real.log (r : ℝ) + 2 by linarith)]
      have h2 : Real.log (r : ℝ) ≤ Real.log L := Real.log_le_log hr_pos hr_le_L
      have h3 : Real.log L ≤ L ^ δ₁ / δ₁ := s3_log_le_rpow_div hδ₁ hL_pos
      have h4 : (1 : ℝ) ≤ L ^ δ₁ := Real.one_le_rpow (by linarith) hδ₁.le
      rw [div_eq_mul_inv] at h3
      have h3' : Real.log L ≤ (1 / δ₁) * L ^ δ₁ := by rw [one_div]; linarith
      nlinarith
    have hA_le : A_d ≤ L ^ δ₁ := le_rpow_of_ge_rpow_inv (by positivity) hδ₁ hL_B4
    have hRsq : R ^ 2 = L ^ (2 * α_R) := by
      dsimp only [R]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL_pos.le]
      congr 1; ring
    have hexp_sum : L ^ (2 * α_R) * L ^ δ₁ * L ^ δ₁ = L ^ (α_in / 8) := by
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      congr 1; dsimp only [δ₁]; ring
    calc
      C_in * R ^ 2 * Real.log (Real.log (r : ℝ) + 2)
          ≤ C_in * L ^ (2 * α_R) * ((1 / δ₁ + 1) * L ^ δ₁) := by
            rw [hRsq]
            exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
      _ = (1 / 2 : ℝ) * A_d * (L ^ (2 * α_R) * L ^ δ₁) := by dsimp only [A_d]; ring
      _ ≤ (1 / 2 : ℝ) * L ^ δ₁ * (L ^ (2 * α_R) * L ^ δ₁) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hA_le (by norm_num)) (by positivity)
      _ = (1 / 2 : ℝ) * (L ^ (2 * α_R) * L ^ δ₁ * L ^ δ₁) := by ring
      _ = (1 / 2 : ℝ) * L ^ (α_in / 8) := by rw [hexp_sum]
      _ ≤ (r : ℝ) ^ ((1 : ℝ) / 8) := hr_rpow
  have hlogR_pos : 0 < Real.log R := Real.log_pos (by linarith)
  have hd_lower : (d₀_out4 + 1 / c_out4 ^ (1 / θ) + 1) * L ^ (α_out / θ) ≤ c_out * R / Real.log R := by
    have hlogR_le : Real.log R ≤ (1 / δ₂) * L ^ δ₂ := by
      have hR_le : R ≤ L := by
        calc R = L ^ α_R := rfl
        _ ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
        _ = L := Real.rpow_one L
      have h1 : Real.log R ≤ Real.log L := Real.log_le_log (by linarith) hR_le
      have h2 : Real.log L ≤ L ^ δ₂ / δ₂ := s3_log_le_rpow_div hδ₂ hL_pos
      rw [one_div, div_eq_mul_inv] at *
      linarith
    have hAe_le : A_e ≤ L ^ δ₂ := le_rpow_of_ge_rpow_inv (by positivity) hδ₂ hL_B5
    have hprod : L ^ (α_out / θ) * L ^ δ₂ * L ^ δ₂ = R := by
      dsimp only [R]
      rw [← Real.rpow_add hL_pos, ← Real.rpow_add hL_pos]
      congr 1; dsimp only [δ₂]; ring
    rw [le_div_iff₀ hlogR_pos]
    calc
      (d₀_out4 + 1 / c_out4 ^ (1 / θ) + 1) * L ^ (α_out / θ) * Real.log R
          ≤ (d₀_out4 + 1 / c_out4 ^ (1 / θ) + 1) * L ^ (α_out / θ) * ((1 / δ₂) * L ^ δ₂) :=
            mul_le_mul_of_nonneg_left hlogR_le (by positivity)
      _ = c_out * A_e * (L ^ (α_out / θ) * L ^ δ₂) := by
            dsimp only [A_e]; field_simp [ne_of_gt hcout, ne_of_gt hδ₂]
      _ ≤ c_out * L ^ δ₂ * (L ^ (α_out / θ) * L ^ δ₂) :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAe_le hcout.le) (by positivity)
      _ = c_out * (L ^ (α_out / θ) * L ^ δ₂ * L ^ δ₂) := by ring
      _ = c_out * R := by rw [hprod]
  have hd₀_ok : d₀_out4 ≤ c_out * R / Real.log R := by
    have h1 : (1 : ℝ) ≤ L ^ (α_out / θ) := Real.one_le_rpow (by linarith) (by positivity)
    nlinarith [show 0 < 1 / c_out4 ^ (1 / θ) by positivity]
  have hr'_le : (r' : ℝ) ≤ c_out4 * (c_out * R / Real.log R) ^ θ := by
    have h1 : (r' : ℝ) ≤ L ^ α_out := Nat.floor_le (by positivity)
    have h2 : (1 / c_out4 ^ (1 / θ)) * L ^ (α_out / θ) ≤ c_out * R / Real.log R := by
      have hpos : 0 ≤ L ^ (α_out / θ) := by positivity
      nlinarith [show 0 < d₀_out4 by linarith, show 0 < 1 / c_out4 ^ (1 / θ) by positivity]
    have h3 := Real.rpow_le_rpow (by positivity) h2 hθ0.le
    rw [Real.mul_rpow (by positivity) (by positivity), Real.div_rpow (by norm_num) (by positivity),
      Real.one_rpow, ← Real.rpow_mul hc4.le, one_div_mul_cancel (ne_of_gt hθ0), Real.rpow_one,
      ← Real.rpow_mul hL_pos.le, div_mul_cancel₀ α_out (ne_of_gt hθ0)] at h3
    have h4 : L ^ α_out ≤ c_out4 * (c_out * R / Real.log R) ^ θ := by
      have hm := mul_le_mul_of_nonneg_left h3 hc4.le
      field_simp [ne_of_gt hc4] at hm
      linarith
    exact le_trans h1 h4
  exact ⟨hr_ge_r₀, hr_ge4, hr_le_L, hR_ge, hE3_dens, hd₀_ok, hr'_pos, hr'_le⟩

/-- Parameter threshold for Step 3 (`trivial_high_girth_regular` at `T₂ = (log L)^3` and `r₂ = ⌊L ^ α₃⌋`). -/
lemma exists_L_for_trivial_step
    {M_g T₀ α₃ : ℝ} (hMg : 0 < M_g) (_hT₀ : 2 ≤ T₀) (hα₃ : 0 < α₃)
    (K_triv : ℕ) (hK4 : 4 ≤ K_triv) :
    ∃ L_triv : ℝ, 16 ≤ L_triv ∧ ∀ L : ℝ, L_triv ≤ L →
      let T₂ : ℝ := (Real.log L) ^ 3
      let u₂ : ℕ := Nat.ceil (M_g * Real.log T₂)
      T₀ ≤ T₂ ∧ 16 * K_triv ^ (u₂ + 1) ≤ Nat.floor (L ^ α₃) := by
  have hK_pos : (0 : ℝ) < (K_triv : ℝ) := by exact_mod_cast (show 0 < K_triv by omega)
  have hK_log_nn : 0 ≤ Real.log (K_triv : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ K_triv by omega))
  have h32_nn : 0 ≤ Real.log 32 := Real.log_nonneg (by norm_num)
  let C_triv : ℝ := (3 * M_g + 4) * Real.log (K_triv : ℝ) + Real.log 32 + 4
  have hC_pos : 0 < C_triv := by positivity
  let B_log : ℝ := max 16 (max (2 * T₀) ((16 * C_triv / α₃) ^ 2))
  let B_r : ℝ := max 1 ((2 : ℝ) ^ (1 / α₃))
  let L_triv : ℝ := max 16 (max B_r (Real.exp B_log))
  refine ⟨L_triv, le_max_left _ _, ?_⟩
  intro L hL
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < L := by linarith
  have hL_Br : B_r ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hlogL_big : B_log ≤ Real.log L := by
    have h1 : Real.exp B_log ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hL
    have h2 := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at h2
  have hlogL16 : 16 ≤ Real.log L := le_trans (le_max_left _ _) hlogL_big
  have hlogL_T₀ : 2 * T₀ ≤ Real.log L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hlogL_big
  let T₂ : ℝ := (Real.log L) ^ 3
  let u₂ : ℕ := Nat.ceil (M_g * Real.log T₂)
  refine ⟨?_, ?_⟩
  · nlinarith [sq_nonneg (Real.log L)]
  · have hr₂_lo : L ^ α₃ / 2 ≤ (Nat.floor (L ^ α₃) : ℝ) :=
      half_le_floor_of_two_le (le_rpow_of_ge_rpow_inv (by norm_num) hα₃ hL_Br)
    have hu₂_le : (u₂ + 1 : ℝ) ≤ 3 * M_g * Real.log (Real.log L) + 2 := by
      have hT₂_log : Real.log T₂ = 3 * Real.log (Real.log L) := by
        dsimp only [T₂]; rw [Real.log_pow]; push_cast; ring
      have hll_nn : 0 ≤ Real.log (Real.log L) := Real.log_nonneg (by linarith)
      have hceil : (u₂ : ℝ) < M_g * Real.log T₂ + 1 :=
        Nat.ceil_lt_add_one (by rw [hT₂_log]; positivity)
      rw [hT₂_log] at hceil
      linarith
    have hll_le : Real.log (Real.log L) ≤ 2 * (Real.log L) ^ ((1 : ℝ) / 2) := by
      have h1 := s3_log_le_rpow_div (ε := (1 : ℝ) / 2) (y := Real.log L) (by norm_num) (by linarith)
      linarith
    have hsqrt_big : 16 * C_triv / α₃ ≤ (Real.log L) ^ ((1 : ℝ) / 2) := by
      have hbase : (16 * C_triv / α₃) ^ 2 ≤ Real.log L :=
        le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hlogL_big
      have hp := Real.rpow_le_rpow (by positivity) hbase (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at hp
      norm_num at hp
      exact hp
    have hlog_lhs_le : Real.log (32 * (K_triv : ℝ) ^ (u₂ + 1)) ≤ α₃ * Real.log L := by
      rw [Real.log_mul (by norm_num) (pow_ne_zero _ (ne_of_gt hK_pos)), Real.log_pow]
      have h1 : ((u₂ + 1 : ℕ) : ℝ) * Real.log (K_triv : ℝ) ≤
          (3 * M_g * Real.log (Real.log L) + 2) * Real.log (K_triv : ℝ) := by
        push_cast
        exact mul_le_mul_of_nonneg_right hu₂_le hK_log_nn
      have hsqrt_ge1 : (1 : ℝ) ≤ (Real.log L) ^ ((1 : ℝ) / 2) :=
        Real.one_le_rpow (by linarith) (by norm_num)
      have h2 : Real.log 32 + (3 * M_g * Real.log (Real.log L) + 2) * Real.log (K_triv : ℝ) ≤
          2 * C_triv * (Real.log L) ^ ((1 : ℝ) / 2) := by
        have hsq_nn : 0 ≤ (Real.log L) ^ ((1 : ℝ) / 2) := by positivity
        have hpart1 : 3 * M_g * Real.log (Real.log L) + 2 ≤ (6 * M_g + 2) * (Real.log L) ^ ((1 : ℝ) / 2) := by
          nlinarith
        have hpart2 : (3 * M_g * Real.log (Real.log L) + 2) * Real.log (K_triv : ℝ) ≤
            (6 * M_g + 2) * (Real.log L) ^ ((1 : ℝ) / 2) * Real.log (K_triv : ℝ) :=
          mul_le_mul_of_nonneg_right hpart1 hK_log_nn
        have hpart3 : Real.log 32 ≤ Real.log 32 * (Real.log L) ^ ((1 : ℝ) / 2) := by
          nlinarith
        have hpart4 : (6 * M_g + 2) * (Real.log L) ^ ((1 : ℝ) / 2) * Real.log (K_triv : ℝ) +
            Real.log 32 * (Real.log L) ^ ((1 : ℝ) / 2) ≤
            2 * C_triv * (Real.log L) ^ ((1 : ℝ) / 2) := by
          dsimp only [C_triv]
          have hcoeff : (6 * M_g + 2) * Real.log (K_triv : ℝ) + Real.log 32 ≤
              2 * ((3 * M_g + 4) * Real.log (K_triv : ℝ) + Real.log 32 + 4) := by linarith
          have hmul := mul_le_mul_of_nonneg_right hcoeff hsq_nn
          linarith
        linarith
      have h3 : 2 * C_triv ≤ α₃ * (Real.log L) ^ ((1 : ℝ) / 2) := by
        have h4 := (div_le_iff₀ hα₃).mp hsqrt_big
        nlinarith
      have hsq : (Real.log L) ^ ((1 : ℝ) / 2) * (Real.log L) ^ ((1 : ℝ) / 2) = Real.log L := by
        rw [← Real.rpow_add (by linarith)]
        norm_num
      calc
        Real.log 32 + ((u₂ + 1 : ℕ) : ℝ) * Real.log (K_triv : ℝ)
            ≤ Real.log 32 + (3 * M_g * Real.log (Real.log L) + 2) * Real.log (K_triv : ℝ) := by linarith
        _ ≤ 2 * C_triv * (Real.log L) ^ ((1 : ℝ) / 2) := h2
        _ ≤ (α₃ * (Real.log L) ^ ((1 : ℝ) / 2)) * (Real.log L) ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg (by linarith) _)
        _ = α₃ * ((Real.log L) ^ ((1 : ℝ) / 2) * (Real.log L) ^ ((1 : ℝ) / 2)) := by ring
        _ = α₃ * Real.log L := by rw [hsq]
    have hexp_le : 32 * (K_triv : ℝ) ^ (u₂ + 1) ≤ L ^ α₃ := by
      have h1 := Real.exp_le_exp.mpr hlog_lhs_le
      rw [Real.exp_log (by positivity), mul_comm α₃, ← Real.rpow_def_of_pos hL_pos] at h1
      exact h1
    have hreal : (16 * K_triv ^ (u₂ + 1) : ℝ) ≤ (Nat.floor (L ^ α₃) : ℝ) := by linarith
    exact_mod_cast hreal

/-- Elementary log-base-2 identities for `L = log₂ (log₂ n)`. -/
lemma log_n_bounds_of_logb2 {n : ℕ} (hn : 16 ≤ n) {T₀ : ℝ}
    (hL : max 16 T₀ ≤ Real.logb 2 (Real.logb 2 (n : ℝ))) :
    T₀ ≤ Real.log (n : ℝ) ∧ Real.log (Real.log (n : ℝ)) ≤ Real.logb 2 (Real.logb 2 (n : ℝ)) := by
  set L : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL
  have hLT₀ : T₀ ≤ L := le_trans (le_max_right _ _) hL
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_half : (1 / 2 : ℝ) < Real.log 2 := half_lt_log_two
  have hlog2_le1 : Real.log 2 ≤ 1 := log_two_lt_one.le
  have hlogb2_pos : 0 < Real.logb 2 (n : ℝ) := by
    rw [Real.logb]
    exact div_pos (Real.log_pos (by exact_mod_cast (show 1 < n by omega))) hlog2_pos
  have hlog_n_eq : Real.log (n : ℝ) = Real.log 2 * (2 : ℝ) ^ L := by
    have h1 : (2 : ℝ) ^ L = Real.logb 2 (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hlogb2_pos
    rw [h1, Real.logb, mul_div_cancel₀ _ (ne_of_gt hlog2_pos)]
  constructor
  · rw [hlog_n_eq]
    have h2L : 2 * L ≤ (2 : ℝ) ^ L := by
      have h2eq : (2 : ℝ) ^ L = Real.exp (L * Real.log 2) := by
        rw [Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), mul_comm]
      have hsq : (L * Real.log 2) ^ 2 / 2 ≤ Real.exp (L * Real.log 2) := by
        have hsum := Real.sum_le_exp_of_nonneg (mul_nonneg (show 0 ≤ L by linarith) hlog2_pos.le) 3
        have hsingle : (L * Real.log 2) ^ 2 / (Nat.factorial 2 : ℝ) ≤
            ∑ i ∈ Finset.range 3, (L * Real.log 2) ^ i / (Nat.factorial i : ℝ) :=
          Finset.single_le_sum
            (f := fun i : ℕ => (L * Real.log 2) ^ i / (Nat.factorial i : ℝ))
            (fun i _ => by positivity) (by decide : 2 ∈ Finset.range 3)
        have hfac2 : (Nat.factorial 2 : ℝ) = 2 := by norm_num
        rw [hfac2] at hsingle
        exact le_trans hsingle hsum
      have hprod_ge : 8 ≤ L * Real.log 2 := by nlinarith
      have hquad : 2 * L ≤ (L * Real.log 2) ^ 2 / 2 := by nlinarith
      rw [h2eq]
      linarith
    nlinarith
  · rw [hlog_n_eq]
    have h1 : Real.log 2 * (2 : ℝ) ^ L ≤ (2 : ℝ) ^ L := by
      nlinarith [Real.rpow_pos_of_pos (by norm_num : (0 : ℝ) < 2) L]
    have h2 : Real.log (Real.log 2 * (2 : ℝ) ^ L) ≤ Real.log ((2 : ℝ) ^ L) :=
      Real.log_le_log (mul_pos hlog2_pos (Real.rpow_pos_of_pos (by norm_num) L)) h1
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)] at h2
    nlinarith

/-! ## Section 2: One Ball-Descent Step and the 3-Step Ruling-Out Theorem -/

/-- One reduction step via Claim 3.1 + `Prop_Prop21` + `Prop_E3` + `Prop_E4`:
if a nonempty `r`-regular bipartite graph `G` on `≤ exp T` vertices has no two edge-disjoint
cycles, then some radius-`u` ball contains a nonempty `r'`-regular bipartite subgraph of
order at most `(r + 1) ^ u` (where `u = ⌈M_g * log T⌉`). -/
lemma regular_ball_descent_step
    {C_in c_out lam_out R₀ : ℝ}
    (hE3_body : ∀ (R Δ : ℝ), R₀ ≤ R → 4 ≤ Δ →
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj],
        Spec.IsK44Free G →
        (∀ v : V, (G.degree v : ℝ) ≤ Δ) →
        C_in * R ^ 2 * Real.log (Real.log Δ + 2) * (Fintype.card V : ℝ) ≤
          2 * (G.edgeFinset.card : ℝ) →
        ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
          (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
          S.Nonempty ∧
          (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
          BipartiteParts H Ls Rs ∧
          let dH : ℝ := (2 * (H.edgeFinset.card : ℝ)) / (S.card : ℝ)
          c_out * R / Real.log R ≤ dH ∧
          ∀ u : S, (H.degree u : ℝ) ≤ lam_out * dH)
    {θ c_out4 d₀_out4 : ℝ} (hc_out4 : 0 < c_out4) (hd₀_out4 : 1 ≤ d₀_out4) (hθ0 : 0 < θ)
    (hE4_out : ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)] (d : ℝ) (j : ℕ),
      BipartiteParts G L R →
      d₀_out4 ≤ d →
      d * (Fintype.card V : ℝ) ≤ 2 * (G.edgeFinset.card : ℝ) →
      (∀ v : V, (G.degree v : ℝ) ≤ lam_out * d) →
      1 ≤ j →
      (j : ℝ) ≤ c_out4 * d ^ θ →
      ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
        (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
        S.Nonempty ∧
        (∀ u v : S, H.Adj u v → G.Adj u.1 v.1) ∧
        BipartiteParts H Ls Rs ∧
        H.IsRegularOfDegree j)
    {Dstar r₀_31 : ℕ} {M_g T₀ : ℝ}
    (hC31 : ∀ (r u : ℕ), r₀_31 ≤ r →
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)],
        BipartiteParts G L R →
        G.IsRegularOfDegree r →
        (∀ (x : V) (S : Finset V), S.Nonempty → S ⊆ ballEdist G x u →
          ∃ v ∈ S, ((S.filter (fun w => G.Adj v w)).card : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 8)) →
        ∃ (S : Finset V) (H : SimpleGraph S) (_ : DecidableRel H.Adj)
          (Ls Rs : Set S) (_ : DecidablePred (· ∈ Ls)) (_ : DecidablePred (· ∈ Rs)),
          S.Nonempty ∧
          (∀ x y : S, H.Adj x y → G.Adj x.1 y.1) ∧
          BipartiteParts H Ls Rs ∧
          H.IsRegularOfDegree Dstar ∧
          Spec.girthGt H u)
    (h21_body : ∀ (T : ℝ), T₀ ≤ T →
      ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
        (G : SimpleGraph V) [DecidableRel G.Adj]
        (L R : Set V) [DecidablePred (· ∈ L)] [DecidablePred (· ∈ R)]
        (bp : BlockPartition G L R 3),
        (Fintype.card V : ℝ) ≤ Real.exp T →
        G.IsRegularOfDegree Dstar →
        bp.SatisfiesCycleCond (Nat.ceil (M_g * Real.log T)) →
        HasTwoEdgeDisjointCycles G)
    {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (L_p R_p : Set V) [DecidablePred (· ∈ L_p)] [DecidablePred (· ∈ R_p)]
    {r r' : ℕ} {T R_val : ℝ}
    (hno : ¬ HasTwoEdgeDisjointCycles G)
    (hbip : BipartiteParts G L_p R_p)
    (hreg : G.IsRegularOfDegree r)
    (hcard : (Fintype.card V : ℝ) ≤ Real.exp T)
    (hT : T₀ ≤ T)
    (hr31 : r₀_31 ≤ r) (hr4 : 4 ≤ r)
    (hR₀ : R₀ ≤ R_val)
    (hE3_dens : C_in * R_val ^ 2 * Real.log (Real.log (r : ℝ) + 2) ≤ (r : ℝ) ^ ((1 : ℝ) / 8))
    (hd₀_ok : d₀_out4 ≤ c_out * R_val / Real.log R_val)
    (hr'_pos : 1 ≤ r')
    (hr'_le : (r' : ℝ) ≤ c_out4 * (c_out * R_val / Real.log R_val) ^ θ) :
    ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W) (_ : Nonempty W)
      (G' : SimpleGraph W) (_ : DecidableRel G'.Adj)
      (L' R' : Set W) (_ : DecidablePred (· ∈ L')) (_ : DecidablePred (· ∈ R')),
      Fintype.card W ≤ (r + 1) ^ (Nat.ceil (M_g * Real.log T)) ∧
      BipartiteParts G' L' R' ∧
      G'.IsRegularOfDegree r' ∧
      ¬ HasTwoEdgeDisjointCycles G' := by
  classical
  let u : ℕ := Nat.ceil (M_g * Real.log T)
  by_cases hdeg : ∀ (x : V) (S : Finset V), S.Nonempty → S ⊆ ballEdist G x u →
      ∃ v ∈ S, ((S.filter (fun w => G.Adj v w)).card : ℝ) ≤ (r : ℝ) ^ ((1 : ℝ) / 8)
  · rcases hC31 r u hr31 G L_p R_p hbip hreg hdeg with
      ⟨S, H, instH, Ls, Rs, instLs, instRs, hSne, hHle, hHbip, hHreg, hHgirth⟩
    have hSnonempty : Nonempty S := hSne.to_subtype
    have hScard : (Fintype.card S : ℝ) ≤ Real.exp T := by
      have h1 : Fintype.card S ≤ Fintype.card V := by
        rw [Fintype.card_coe]
        exact Finset.card_le_univ S
      exact le_trans (by exact_mod_cast h1) hcard
    have hcycH := hasTwoEdgeDisjointCycles_of_girthGt h21_body hT H Ls Rs hHbip hScard hHreg hHgirth
    exact False.elim (not_hasTwoEdgeDisjointCycles_of_map Subtype.val Subtype.val_injective hHle hno hcycH)
  · push Not at hdeg
    rcases hdeg with ⟨x, S₁, hS₁ne, hS₁sub, hS₁deg⟩
    have hS₁nonempty : Nonempty S₁ := hS₁ne.to_subtype
    let F₁ : SimpleGraph S₁ := G.induce (S₁ : Set V)
    have hF₁_no : ¬ HasTwoEdgeDisjointCycles F₁ :=
      not_hasTwoEdgeDisjointCycles_of_map Subtype.val Subtype.val_injective (fun _ _ h => h) hno
    have hF₁_k44 : Spec.IsK44Free F₁ := spec_isK44Free_of_not_hasTwoEdgeDisjointCycles hF₁_no
    have hF₁_max : ∀ v : S₁, (F₁.degree v : ℝ) ≤ (r : ℝ) := by
      intro v
      have hle : F₁.degree v ≤ G.degree v.1 := by
        rw [induce_degree_eq_card_filter G S₁ v, ← G.card_neighborFinset_eq_degree]
        exact Finset.card_le_card fun w hw =>
          (G.mem_neighborFinset v.1 w).2 (Finset.mem_filter.mp hw).2
      rw [hreg.degree_eq v.1] at hle
      exact_mod_cast hle
    have hF₁_edges : (r : ℝ) ^ ((1 : ℝ) / 8) * (Fintype.card S₁ : ℝ) ≤ 2 * (F₁.edgeFinset.card : ℝ) := by
      have hsum_deg : (∑ v : S₁, (F₁.degree v : ℝ)) = 2 * (F₁.edgeFinset.card : ℝ) := by
        exact_mod_cast F₁.sum_degrees_eq_twice_card_edges
      rw [← hsum_deg]
      have hle : ∑ _v : S₁, (r : ℝ) ^ ((1 : ℝ) / 8) ≤ ∑ v : S₁, (F₁.degree v : ℝ) := by
        refine Finset.sum_le_sum fun v _ => ?_
        rw [induce_degree_eq_card_filter G S₁ v]
        exact le_of_lt (hS₁deg v.1 v.2)
      simpa [Finset.sum_const, nsmul_eq_mul, mul_comm] using hle
    have hE3_hyp : C_in * R_val ^ 2 * Real.log (Real.log (r : ℝ) + 2) * (Fintype.card S₁ : ℝ) ≤
        2 * (F₁.edgeFinset.card : ℝ) :=
      le_trans (mul_le_mul_of_nonneg_right hE3_dens (Nat.cast_nonneg _)) hF₁_edges
    rcases hE3_body R_val (r : ℝ) hR₀ (by exact_mod_cast hr4) F₁ hF₁_k44 hF₁_max hE3_hyp with
      ⟨S₂, H₁, instH₁, Ls₁, Rs₁, instLs₁, instRs₁, hS₂ne, hH₁le, hH₁bip, hH₁avg, hH₁max⟩
    have hS₂nonempty : Nonempty S₂ := hS₂ne.to_subtype
    let dH : ℝ := (2 * (H₁.edgeFinset.card : ℝ)) / (S₂.card : ℝ)
    have hS₂pos : (0 : ℝ) < (S₂.card : ℝ) := by exact_mod_cast hS₂ne.card_pos
    have hdH_mul : dH * (Fintype.card S₂ : ℝ) ≤ 2 * (H₁.edgeFinset.card : ℝ) := by
      rw [Fintype.card_coe]
      dsimp only [dH]
      rw [div_mul_cancel₀ _ (ne_of_gt hS₂pos)]
    have hdH_ge : d₀_out4 ≤ dH := le_trans hd₀_ok hH₁avg
    have hcoutR_nn : 0 ≤ c_out * R_val / Real.log R_val := by linarith
    have hdH_rpow : (c_out * R_val / Real.log R_val) ^ θ ≤ dH ^ θ :=
      Real.rpow_le_rpow hcoutR_nn hH₁avg hθ0.le
    have hr'_le_dH : (r' : ℝ) ≤ c_out4 * dH ^ θ :=
      le_trans hr'_le (mul_le_mul_of_nonneg_left hdH_rpow hc_out4.le)
    rcases hE4_out H₁ Ls₁ Rs₁ dH r' hH₁bip hdH_ge hdH_mul hH₁max hr'_pos hr'_le_dH with
      ⟨S₃, G', instG', L', R', instL', instR', hS₃ne, hG'le, hG'bip, hG'reg⟩
    have hS₃nonempty : Nonempty S₃ := hS₃ne.to_subtype
    have hcardS₃ : Fintype.card S₃ ≤ (r + 1) ^ u := by
      have h1 : Fintype.card S₃ ≤ Fintype.card S₂ := by
        rw [Fintype.card_coe]
        exact Finset.card_le_univ S₃
      have h2 : Fintype.card S₂ ≤ Fintype.card S₁ := by
        rw [Fintype.card_coe]
        exact Finset.card_le_univ S₂
      have h3 : Fintype.card S₁ ≤ (ballEdist G x u).card := by
        rw [Fintype.card_coe]
        exact Finset.card_le_card hS₁sub
      have h4 : (ballEdist G x u).card ≤ (r + 1) ^ u :=
        bfs_ball_card_le G r (fun v => le_of_eq (hreg.degree_eq v)) x u
      omega
    have hG'no : ¬ HasTwoEdgeDisjointCycles G' :=
      not_hasTwoEdgeDisjointCycles_of_map (fun z : S₃ => z.1.1)
        (Subtype.val_injective.comp Subtype.val_injective)
        (fun a b hab => hH₁le a.1 b.1 (hG'le a b hab)) hF₁_no
    exact ⟨S₃, inferInstance, inferInstance, hS₃nonempty, G', instG', L', R', instL', instR',
      hcardS₃, hG'bip, hG'reg, hG'no⟩

set_option maxHeartbeats 800000 in
/-- Section 3 moderate-degree elimination: for `L = log₂ log₂ n ≥ L₀(hE3, hE4, h21)`,
no `⌊L^{θ / 6}⌋`-regular bipartite graph on at most `n` vertices can avoid two
edge-disjoint cycles on a common vertex set. -/
theorem rule_out_bipartite_regular
    (hE3 : Spec.Prop_E3)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ ≤ 1)
    (hE4_θ : PropE4At θ)
    (h21 : Spec.Prop_Prop21) :
    ∃ L₀ : ℝ, 16 ≤ L₀ ∧
      ∀ (n : ℕ), 16 ≤ n →
        let L : ℝ := Real.logb 2 (Real.logb 2 (n : ℝ))
        L₀ ≤ L →
        ∀ {V : Type} [Fintype V] [DecidableEq V] [Nonempty V]
          (G : SimpleGraph V) [DecidableRel G.Adj]
          (L_p R_p : Set V) [DecidablePred (· ∈ L_p)] [DecidablePred (· ∈ R_p)],
          Fintype.card V ≤ n →
          BipartiteParts G L_p R_p →
          G.IsRegularOfDegree (Nat.floor (L ^ (θ / 6))) →
          HasTwoEdgeDisjointCycles G := by
  rcases hE3 with ⟨C_in, c_out, lam_out, R₀, hCin, hcout, hlam_out, hR₀_2, hE3_body⟩
  rcases hE4_θ lam_out hlam_out with ⟨c_out4, d₀_out4, hc_out4, hd₀_out4, hE4_out⟩
  rcases h21 with ⟨Dstar, hDstar64, M_g, T₀, hMg, hT₀, h21_body⟩
  rcases claim31_high_girth_regular hθ0 hE4_θ Dstar (by omega) with ⟨r₀_31, _, hC31⟩
  rcases trivial_high_girth_regular hθ0 hE4_θ Dstar (by omega) with ⟨K_triv, hK_triv4, hTriv⟩
  rcases exists_L_for_descent_step hCin hcout hc_out4 hd₀_out4 hR₀_2 hθ0 hθ1
      (α_in := θ / 6) (α_R := θ / 100) (α_out := θ ^ 2 / 150)
      (by positivity) (by linarith) (by positivity) (by positivity)
      (by linarith) (by nlinarith [sq_pos_of_pos hθ0]) r₀_31 with ⟨L_s1, hL_s1, hs1⟩
  rcases exists_L_for_descent_step hCin hcout hc_out4 hd₀_out4 hR₀_2 hθ0 hθ1
      (α_in := θ ^ 2 / 150) (α_R := θ ^ 2 / 2500) (α_out := θ ^ 3 / 3000)
      (by positivity) (by nlinarith) (by positivity) (by positivity)
      (by nlinarith [sq_pos_of_pos hθ0]) (by nlinarith [pow_pos hθ0 3]) r₀_31 with ⟨L_s2, hL_s2, hs2⟩
  rcases exists_L_for_trivial_step hMg hT₀ (by positivity : 0 < θ ^ 3 / 3000) K_triv hK_triv4 with
    ⟨L_s3, hL_s3, hs3⟩
  let B_vol1 : ℝ := max 1 ((2 * (2 * M_g + 4) / ((1 : ℝ) / 2)) ^ ((2 : ℝ) / ((1 : ℝ) / 2)))
  let B_vol2 : ℝ := Real.exp (4 * M_g + 16)
  let L₀ : ℝ := max 16 (max T₀ (max L_s1 (max L_s2 (max L_s3 (max B_vol1 B_vol2)))))
  refine ⟨L₀, le_max_left _ _, ?_⟩
  intro n hn L hL V _ _ _ G _ L_p R_p _ _ hcardV hbip hreg
  by_contra hno
  have hL16 : 16 ≤ L := le_trans (le_max_left _ _) hL
  have hL_pos : 0 < L := by linarith
  have hL_T₀ : T₀ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hL
  have hL_ge_s1 : L_s1 ≤ L :=
    le_trans (le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hL
  have hL_ge_s2 : L_s2 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))) hL
  have hL_ge_s3 : L_s3 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_max_right _ _))))) hL
  have hL_vol1 : B_vol1 ≤ L :=
    le_trans (le_trans (le_max_left _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _)))))) hL
  have hL_vol2 : B_vol2 ≤ L :=
    le_trans (le_max_right _ _)
      (le_trans (le_max_right _ _) (le_trans (le_max_right _ _)
        (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))) |>
      fun h => le_trans h hL
  rcases log_n_bounds_of_logb2 hn (max_le hL16 hL_T₀) with ⟨hlog_n_ge_T₀, hlog_log_n_le_L⟩
  -- Step 1
  rcases hs1 L hL_ge_s1 with ⟨hr₀_31, hr₀_4, hr₀_le_L, hR₁_ge, hE3_d1, hd₀_1, hr₁_pos, hr₁_le⟩
  have hcard_exp_n : (Fintype.card V : ℝ) ≤ Real.exp (Real.log (n : ℝ)) := by
    rw [Real.exp_log (by exact_mod_cast (show 0 < n by omega))]
    exact_mod_cast hcardV
  rcases regular_ball_descent_step hE3_body hc_out4 hd₀_out4 hθ0 hE4_out hC31 h21_body
      G L_p R_p hno hbip hreg hcard_exp_n hlog_n_ge_T₀ hr₀_31 hr₀_4 hR₁_ge hE3_d1 hd₀_1
      hr₁_pos hr₁_le with
    ⟨W₁, _, _, _, G₁, _, L₁, R₁p, _, _, hW₁_card, hG₁bip, hG₁reg, hG₁no⟩
  have hW₁_exp : (Fintype.card W₁ : ℝ) ≤ Real.exp (L ^ 2) := by
    let u₀ : ℕ := Nat.ceil (M_g * Real.log (Real.log (n : ℝ)))
    have hu₀_le : (u₀ : ℝ) ≤ M_g * L + 1 := by
      have h1 : M_g * Real.log (Real.log (n : ℝ)) ≤ M_g * L :=
        mul_le_mul_of_nonneg_left hlog_log_n_le_L hMg.le
      have h2 : (u₀ : ℝ) < M_g * Real.log (Real.log (n : ℝ)) + 1 :=
        Nat.ceil_lt_add_one (mul_nonneg hMg.le (Real.log_nonneg (by linarith)))
      linarith
    have hlog2L : Real.log (2 * L) ≤ 2 * Real.log L := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hL_pos)]
      linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ L by linarith)]
    have hml : (2 * M_g + 4) * Real.log L ≤ L ^ ((1 : ℝ) / 2) :=
      mul_log_le_rpow_of_ge (by positivity) (by norm_num) hL_vol1
    have hsqrt_le : L ^ ((1 : ℝ) / 2) ≤ L := by
      calc L ^ ((1 : ℝ) / 2) ≤ L ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = L := Real.rpow_one L
    have hlog_step : (u₀ : ℝ) * Real.log (2 * L) ≤ L ^ 2 := by
      have hu_le2 : (u₀ : ℝ) ≤ (M_g + 1) * L := by
        have hM1 : M_g * L + 1 ≤ (M_g + 1) * L := by linarith
        linarith
      have h1 : (u₀ : ℝ) * Real.log (2 * L) ≤ ((M_g + 1) * L) * (2 * Real.log L) :=
        mul_le_mul hu_le2 hlog2L (Real.log_nonneg (by linarith)) (by positivity)
      have h2 : ((M_g + 1) * L) * (2 * Real.log L) = L * ((2 * M_g + 2) * Real.log L) := by ring
      have h3 : (2 * M_g + 2) * Real.log L ≤ L := by
        have hlogL_nn : 0 ≤ Real.log L := Real.log_nonneg (by linarith)
        have hle : (2 * M_g + 2) * Real.log L ≤ (2 * M_g + 4) * Real.log L :=
          mul_le_mul_of_nonneg_right (by linarith) hlogL_nn
        exact le_trans hle (le_trans hml hsqrt_le)
      calc
        (u₀ : ℝ) * Real.log (2 * L) ≤ ((M_g + 1) * L) * (2 * Real.log L) := h1
        _ = L * ((2 * M_g + 2) * Real.log L) := h2
        _ ≤ L * L := mul_le_mul_of_nonneg_left h3 hL_pos.le
        _ = L ^ 2 := (sq L).symm
    have hpow_le : (((Nat.floor (L ^ (θ / 6)) + 1 : ℕ) : ℝ) ^ u₀) ≤ Real.exp (L ^ 2) := by
      have hbase : ((Nat.floor (L ^ (θ / 6)) + 1 : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
      have h1 : (((Nat.floor (L ^ (θ / 6)) + 1 : ℕ) : ℝ) ^ u₀) ≤ (2 * L) ^ u₀ :=
        pow_le_pow_left₀ (by positivity) hbase u₀
      have h2 : (2 * L) ^ u₀ = Real.exp ((u₀ : ℝ) * Real.log (2 * L)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
      rw [h2] at h1
      exact le_trans h1 (Real.exp_le_exp.mpr hlog_step)
    exact le_trans (by exact_mod_cast hW₁_card) hpow_le
  -- Step 2
  rcases hs2 L hL_ge_s2 with ⟨hr₁_31, hr₁_4, hr₁_le_L, hR₂_ge, hE3_d2, hd₀_2, hr₂_pos, hr₂_le⟩
  have hT₁_ge : T₀ ≤ L ^ 2 := by
    have hL_le_sq : L ≤ L ^ 2 := by
      calc L = L * 1 := (mul_one L).symm
        _ ≤ L * L := mul_le_mul_of_nonneg_left (by linarith) hL_pos.le
        _ = L ^ 2 := (sq L).symm
    exact le_trans hL_T₀ hL_le_sq
  rcases regular_ball_descent_step hE3_body hc_out4 hd₀_out4 hθ0 hE4_out hC31 h21_body
      G₁ L₁ R₁p hG₁no hG₁bip hG₁reg hW₁_exp hT₁_ge hr₁_31 hr₁_4 hR₂_ge hE3_d2 hd₀_2
      hr₂_pos hr₂_le with
    ⟨W₂, _, _, _, G₂, _, L₂, R₂p, _, _, hW₂_card, hG₂bip, hG₂reg, hG₂no⟩
  have hW₂_exp : (Fintype.card W₂ : ℝ) ≤ Real.exp ((Real.log L) ^ 3) := by
    let u₁ : ℕ := Nat.ceil (M_g * Real.log (L ^ 2))
    have hlogL_big : 4 * M_g + 16 ≤ Real.log L := by
      have h1 := Real.log_le_log (Real.exp_pos _) hL_vol2
      rwa [Real.log_exp] at h1
    have hlogL_pos : 0 < Real.log L := by linarith
    have hu₁_le : (u₁ : ℝ) ≤ 2 * M_g * Real.log L + 1 := by
      have h1 : M_g * Real.log (L ^ 2) = 2 * M_g * Real.log L := by
        rw [Real.log_pow]; push_cast; ring
      have h2 : (u₁ : ℝ) < M_g * Real.log (L ^ 2) + 1 :=
        Nat.ceil_lt_add_one (by rw [h1]; positivity)
      linarith
    have hlog2L : Real.log (2 * L) ≤ 2 * Real.log L := by
      rw [Real.log_mul (by norm_num) (ne_of_gt hL_pos)]
      linarith [Real.log_le_log (by norm_num) (show (2 : ℝ) ≤ L by linarith)]
    have hlog_step : (u₁ : ℝ) * Real.log (2 * L) ≤ (Real.log L) ^ 3 := by
      have h1 : (u₁ : ℝ) * Real.log (2 * L) ≤ (2 * M_g * Real.log L + 1) * (2 * Real.log L) :=
        mul_le_mul hu₁_le hlog2L (Real.log_nonneg (by linarith)) (by positivity)
      have h2 : 2 * M_g * Real.log L + 1 ≤ (2 * M_g + 1) * Real.log L := by linarith
      have h3 : (2 * M_g + 1) * 2 ≤ Real.log L := by linarith
      calc
        (u₁ : ℝ) * Real.log (2 * L) ≤ (2 * M_g * Real.log L + 1) * (2 * Real.log L) := h1
        _ ≤ ((2 * M_g + 1) * Real.log L) * (2 * Real.log L) :=
            mul_le_mul_of_nonneg_right h2 (by positivity)
        _ = ((2 * M_g + 1) * 2) * (Real.log L) ^ 2 := by ring
        _ ≤ Real.log L * (Real.log L) ^ 2 := mul_le_mul_of_nonneg_right h3 (by positivity)
        _ = (Real.log L) ^ 3 := by ring
    have hpow_le : (((Nat.floor (L ^ (θ ^ 2 / 150)) + 1 : ℕ) : ℝ) ^ u₁) ≤ Real.exp ((Real.log L) ^ 3) := by
      have hbase : ((Nat.floor (L ^ (θ ^ 2 / 150)) + 1 : ℕ) : ℝ) ≤ 2 * L := by push_cast; linarith
      have h1 : (((Nat.floor (L ^ (θ ^ 2 / 150)) + 1 : ℕ) : ℝ) ^ u₁) ≤ (2 * L) ^ u₁ :=
        pow_le_pow_left₀ (by positivity) hbase u₁
      have h2 : (2 * L) ^ u₁ = Real.exp ((u₁ : ℝ) * Real.log (2 * L)) := by
        rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by positivity), mul_comm]
      rw [h2] at h1
      exact le_trans h1 (Real.exp_le_exp.mpr hlog_step)
    exact le_trans (by exact_mod_cast hW₂_card) hpow_le
  -- Step 3
  rcases hs3 L hL_ge_s3 with ⟨hT₂_ge, htriv_cond⟩
  let T₂ : ℝ := (Real.log L) ^ 3
  let u₂ : ℕ := Nat.ceil (M_g * Real.log T₂)
  rcases hTriv (Nat.floor (L ^ (θ ^ 3 / 3000))) u₂ htriv_cond G₂ L₂ R₂p hG₂bip hG₂reg with
    ⟨S_fin, H_fin, instHfin, Ls_fin, Rs_fin, instLsfin, instRsfin, hSfin_ne, hHfin_le, hHfin_bip, hHfin_reg, hHfin_girth⟩
  have hSfin_nonempty : Nonempty S_fin := hSfin_ne.to_subtype
  have hSfin_card : (Fintype.card S_fin : ℝ) ≤ Real.exp T₂ := by
    have h1 : Fintype.card S_fin ≤ Fintype.card W₂ := by
      rw [Fintype.card_coe]
      exact Finset.card_le_univ S_fin
    exact le_trans (by exact_mod_cast h1) hW₂_exp
  have hcyc_fin := hasTwoEdgeDisjointCycles_of_girthGt h21_body hT₂_ge H_fin Ls_fin Rs_fin
    hHfin_bip hSfin_card hHfin_reg hHfin_girth
  exact not_hasTwoEdgeDisjointCycles_of_map Subtype.val Subtype.val_injective hHfin_le hG₂no hcyc_fin

end Conjectures.Erdos.P585
