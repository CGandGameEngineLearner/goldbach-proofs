import Mathlib
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.DomainAndBessel
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.RadialSolution
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.AnalyticExt
import Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21.Uniqueness

theorem Conjectures.Cuts.Refute9f775ca96fe3438e834dfc21 : ¬ (by
  classical
  exact (let Field := (ℂ → ℂ) × (ℂ → ℝ) × (ℂ → ℝ)
let dx := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+(t:ℂ))) 0
let dy := fun (f : ℂ → ℝ) (z : ℂ) => deriv (fun t : ℝ => f (z+Complex.I*(t:ℂ))) 0
let B := fun (U : Field) z => dx U.2.2 z-dy U.2.1 z
let X := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+(t:ℂ))) 0-Complex.I*(U.2.1 z:ℂ)*U.1 z
let Y := fun (U : Field) (z : ℂ) => deriv (fun t : ℝ => U.1 (z+Complex.I*(t:ℂ))) 0-Complex.I*(U.2.2 z:ℂ)*U.1 z
let ok := fun U : Field => ContDiff ℝ ⊤ U.1 ∧ ContDiff ℝ ⊤ U.2.1 ∧ ContDiff ℝ ⊤ U.2.2
let jac := fun (U : Field) z => dx (fun w => (U.1 w).re) z * dy (fun w => (U.1 w).im) z -
 dy (fun w => (U.1 w).re) z * dx (fun w => (U.1 w).im) z

∀ Ω : Set ℂ, IsOpen Ω → IsConnected Ω → IsCompact (closure Ω) →
 (∀ z ∈ frontier Ω, ∃ (f : ℂ → ℝ) (r : ℝ), 0 < r ∧ ContDiff ℝ ⊤ f ∧
 f z = 0 ∧ (dx f z ≠ 0 ∨ dy f z ≠ 0) ∧ ∀ w ∈ Metric.ball z r, (w ∈ Ω ↔ f w < 0)) →
let avg := fun (D : Set ℂ) (f : ℂ → ℝ) => ∫ z in D, f z

let G := fun (K h : ℝ) (U : Field) z =>
 (‖X U z‖^2 + ‖Y U z‖^2 + (B U z-h)^2 + K^2*(1-‖U.1 z‖^2)^2/4)/2
let minim := fun K h U => ok U ∧ ∀ W, ok W → avg Ω (G K h U) ≤ avg Ω (G K h W)
let Z := fun (U : Field) => {z ∈ closure Ω | U.1 z = 0}

∀ (b : ℂ → ℝ) (z : ℂ), ContDiff ℝ ⊤ b → (∀ x ∈ Ω, dx (dx b) x + dy (dy b) x = b x) →
 (∀ x ∈ frontier Ω, b x = 1) → z ∈ Ω → 0 < b z → b z < 1 →
 (∀ x ∈ closure Ω, x ≠ z → b z < b x) →
 dx (dx b) z * dy (dy b) z > (dx (dy b) z)^2 →
 let lam := 1/(2*(1-b z))
 let has := fun (K h : ℝ) (n : ℕ) => ∃ U, minim K h U ∧ (Z U).Finite ∧ (Z U).ncard = n

 ∃ δ c M : ℝ, 0 < δ ∧ 0 < c ∧ 1 < M ∧ ∀ K : ℝ, M ≤ K →
 let I := Set.Ioc 0 ((lam+δ)*Real.log K)
 (∀ h ∈ I, ∀ U, minim K h U → (Z U).Finite) ∧
 (∀ h ∈ I, ∀ g ∈ I, ∀ n m, has K h n → has K g m →
 (h < g → n ≤ m) ∧ (h = g → n ≤ m+1)) ∧
 ∃ t : ℕ → ℝ, ∀ n : ℕ, (n:ℝ)+1 ≤ c*Real.log K →
 t n ∈ I ∧ has K (t n) n ∧ has K (t n) (n+1) ∧
 ∀ j < n, t j < t n)) := by
  classical
  intro H
  obtain ⟨hb_fr, h0_in, hb0_pos, hb0_lt1, hb_min, hb_hess⟩ := SingleWellRefute.wellB_props
  obtain ⟨δ, c, M, hδ, hc, _, hM_all⟩ :=
    H SingleWellRefute.unitDisk SingleWellRefute.unitDisk_isOpen SingleWellRefute.unitDisk_isConnected
      SingleWellRefute.unitDisk_isCompact_closure SingleWellRefute.unitDisk_smooth_boundary
      SingleWellRefute.wellB 0 SingleWellRefute.wellB_contDiff
      (fun x _ => SingleWellRefute.wellB_laplacian x) hb_fr h0_in hb0_pos hb0_lt1 hb_min hb_hess
  set lam : ℝ := 1 / (2 * (1 - SingleWellRefute.wellB 0))
  have hlam_pos : 0 < lam := div_pos (by norm_num) (by linarith only [hb0_lt1])
  obtain ⟨K, hK_M, hK_big, hK_exp, hK_pow⟩ :
      ∃ K : ℝ, M ≤ K ∧ (10 : ℝ) ^ 140 ≤ K ∧ Real.exp (1 / c) ≤ K ∧ (8 * (lam + δ)) ^ 8 + 1 ≤ K :=
    ⟨max M (max ((10 : ℝ) ^ 140) (max (Real.exp (1 / c)) ((8 * (lam + δ)) ^ 8 + 1))),
      le_max_left _ _,
      (le_max_left _ _).trans (le_max_right _ _),
      ((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _),
      ((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _)⟩
  have hK_16 : (10 : ℝ) ^ 16 ≤ K :=
    le_trans (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 10) (by norm_num : 16 ≤ 140)) hK_big
  have hK_100 : (100 : ℝ) ≤ K :=
    le_trans (show (100 : ℝ) ≤ (10 : ℝ) ^ 16 by
      have h2 : (10 : ℝ) ^ 2 ≤ (10 : ℝ) ^ 16 := pow_le_pow_right₀ (by norm_num) (by norm_num)
      have h100 : (100 : ℝ) = (10 : ℝ) ^ 2 := by norm_num
      rwa [h100]) hK_16
  have hK_pos : 0 < K := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 100) hK_100
  obtain ⟨_, _, t, ht⟩ := hM_all K hK_M
  have hc_log : (0 : ℕ) + 1 ≤ c * Real.log K := by
    have hlog : 1 / c ≤ Real.log K := by
      have := Real.log_le_log (Real.exp_pos (1 / c)) hK_exp
      rwa [Real.log_exp] at this
    have : 1 ≤ c * Real.log K := by
      have := mul_le_mul_of_nonneg_left hlog hc.le
      rwa [mul_one_div_cancel hc.ne'] at this
    simpa using this
  obtain ⟨ht0_mem, ⟨U, hmin_raw, hfin_Z, hncard_Z⟩, _, _⟩ := ht 0 hc_log
  set h : ℝ := t 0
  have hh_pos : 0 < h := ht0_mem.1
  have hh_le : h ≤ (lam + δ) * Real.log K := ht0_mem.2
  have hhK : h ^ 4 ≤ K := by
    have hld : 0 ≤ lam + δ := by linarith only [hlam_pos, hδ]
    have hrpow_pos : 0 < K ^ ((1 : ℝ) / 8) := Real.rpow_pos_of_pos hK_pos _
    have hlog_le : Real.log K ≤ 8 * K ^ ((1 : ℝ) / 8) := by
      have h1 : Real.log (K ^ ((1 : ℝ) / 8)) ≤ K ^ ((1 : ℝ) / 8) - 1 := Real.log_le_sub_one_of_pos hrpow_pos
      rw [Real.log_rpow hK_pos] at h1; linarith only [h1]
    have hh_ub : h ≤ 8 * (lam + δ) * K ^ ((1 : ℝ) / 8) := by
      calc h ≤ (lam + δ) * Real.log K := hh_le
        _ ≤ (lam + δ) * (8 * K ^ ((1 : ℝ) / 8)) := mul_le_mul_of_nonneg_left hlog_le hld
        _ = 8 * (lam + δ) * K ^ ((1 : ℝ) / 8) := by ring
    have hh4 : h ^ 4 ≤ (8 * (lam + δ)) ^ 4 * K ^ ((1 : ℝ) / 2) := by
      have hp := pow_le_pow_left₀ hh_pos.le hh_ub 4
      rw [mul_pow, ← Real.rpow_natCast (K ^ ((1 : ℝ) / 8)) 4, ← Real.rpow_mul hK_pos.le] at hp
      norm_num at hp; exact hp
    have hcoef : (8 * (lam + δ)) ^ 4 ≤ K ^ ((1 : ℝ) / 2) := by
      have hsq : ((8 * (lam + δ)) ^ 4) ^ 2 ≤ (K ^ ((1 : ℝ) / 2)) ^ 2 := by
        rw [← Real.rpow_natCast (K ^ ((1 : ℝ) / 2)) 2, ← Real.rpow_mul hK_pos.le]
        norm_num
        have heq : ((8 * (lam + δ)) ^ 4) ^ 2 = (8 * (lam + δ)) ^ 8 := by ring
        linarith only [heq, hK_pow]
      have hA : 0 ≤ (8 * (lam + δ)) ^ 4 := pow_nonneg (by linarith only [hld]) 4
      have hB : 0 ≤ K ^ ((1 : ℝ) / 2) := (Real.rpow_pos_of_pos hK_pos _).le
      nlinarith only [hsq, hA, hB]
    calc h ^ 4 ≤ (8 * (lam + δ)) ^ 4 * K ^ ((1 : ℝ) / 2) := hh4
      _ ≤ K ^ ((1 : ℝ) / 2) * K ^ ((1 : ℝ) / 2) :=
            mul_le_mul_of_nonneg_right hcoef (Real.rpow_pos_of_pos hK_pos _).le
      _ = K := by rw [← Real.rpow_add hK_pos]; norm_num
  have h8 : 8 * h ≤ K := by
    by_contra hgt; push Not at hgt
    have hpow4 : (K / 8) ^ 4 < h ^ 4 :=
      pow_lt_pow_left₀ (by linarith only [hgt]) (div_nonneg hK_pos.le (by norm_num)) (by norm_num)
    have hK_gt : K < (K / 8) ^ 4 := by
      have hK3 : (8 : ℝ) ^ 4 * 2 ≤ K ^ 3 := by
        have h1 : (8 : ℝ) ^ 4 * 2 ≤ K := le_trans (show (8 : ℝ) ^ 4 * 2 ≤ (10 : ℝ) ^ 16 by
          have h5 : (10 : ℝ) ^ 5 ≤ (10 : ℝ) ^ 16 := pow_le_pow_right₀ (by norm_num) (by norm_num)
          exact le_trans (by norm_num) h5) hK_16
        have hK1 : 1 ≤ K := by linarith only [hK_100]
        have h2 : K ≤ K ^ 3 := by
          have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ K ^ 2 by nlinarith only [hK1]) hK_pos.le
          linarith only [this]
        exact le_trans h1 h2
      have h4 : (8 : ℝ) ^ 4 * (2 * K) ≤ K ^ 4 := by
        have := mul_le_mul_of_nonneg_right hK3 hK_pos.le
        linarith only [this]
      rw [div_pow]
      rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 8 ^ 4)]
      linarith only [h4, hK_pos]
    linarith only [hpow4, hK_gt, hhK]
  have hmin : SingleWellRefute.minimF K h U := hmin_raw
  have hzero : ∀ z ∈ closure SingleWellRefute.unitDisk, U.1 z ≠ 0 := fun z hz h0 => by
    have hmem : z ∈ SingleWellRefute.zeroSet U := ⟨hz, h0⟩
    have hempty : SingleWellRefute.zeroSet U = ∅ := (Set.ncard_eq_zero hfin_Z).1 hncard_Z
    rw [hempty] at hmem; exact hmem
  obtain ⟨sol⟩ := SingleWellRefute.radialFG_exists hK_100 h8 hh_pos
  obtain ⟨hs_eq, hB_eq⟩ := SingleWellRefute.minim_eq_radial_of_no_zeros sol hK_big hh_pos hhK hmin hzero
  exact SingleWellRefute.false_of_minim_eq_radial sol hK_100 h8 hh_pos hmin hs_eq hB_eq
