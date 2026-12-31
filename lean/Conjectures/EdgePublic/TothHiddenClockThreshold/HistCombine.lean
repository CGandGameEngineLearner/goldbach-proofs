import Conjectures.EdgePublic.TothEarlyWindowSharpCovariance
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistBase
import Conjectures.EdgePublic.TothHiddenClockThreshold.HistScaling

namespace History726
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.TorusModel
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.CycleWindowQ14
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BoxVarianceQ5
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.LocalRateAndBoxQ3
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.BallDecouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowParamsQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.WindowCouplingQ31
open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.SymRankBasics

open Conjectures.EdgePublic.TothEarlyWindowSharpCovariance.EarlyWindowQ42

def Approx {d : ℕ} (hd : 3 ≤ d) : Prop :=
    ∃ b_0 : ℝ, β₀_Q5 d + 1 ≤ b_0 ∧ ∀ {M : ℝ}, b_0 < M →
      ∃ C_Q31 c_lam_lo : ℝ, ∃ N_Q31 : ℕ, 0 < C_Q31 ∧ 0 < c_lam_lo ∧ c_lam_lo ≤ 1 ∧
        ∀ (l : ℕ) (a t : ℝ), N_Q31 ≤ l → b_0 ≤ a → a ≤ t → t ≤ M →
          let k := k_param d l
          let lam := lambda_ball d l (by omega) (R_ball_param l) (a_loc l) a
          let η := eta_L d l a
          let u := (d : ℝ) * (V d l : ℝ) * (t - a)
          16 ≤ k ∧ c_lam_lo ≤ lam ∧ lam ≤ 1 ∧ (1 / 4 : ℝ) ≤ η ∧ η ≤ 1 ∧
          1 / Real.sqrt (k : ℝ) ≤ C_Q31 * (Z_fn (V d l : ℝ)) ^ (-chi_exp d) ∧
          Real.sqrt (k : ℝ) ≤ (Z_fn (V d l : ℝ)) ^ (chi_exp d) ∧
          ∀ g : (ℕ → ℝ) → ℝ, bl g →
            |var d l a t g - covK k (lam * (u + u)) η g| ≤
              C_Q31 * (1 + u) * (Z_fn (V d l : ℝ)) ^ (-chi_exp d)

/-- Compare the two-branch variance to the published one-branch covariance
at twice the elapsed time.  Both use the same torus at the branching time. -/
theorem earlyVar {d : ℕ} (hd : 3 ≤ d) (ap : Approx hd) :
    ∃ b : ℝ, 1 < b ∧ ∀ M : ℝ, b < M → ∃ K c : ℝ, ∃ N : ℕ,
      0 < K ∧ 0 < c ∧ c ≤ 1 ∧ ∀ (l : ℕ) (a t : ℝ), N ≤ l → b ≤ a → a ≤ t → t ≤ M →
        let v := (d:ℝ) * (V d l : ℝ) * (t-a)
        v ≤ c * (Z_fn (V d l : ℝ)) ^ (chi_exp d / 3) →
        ∀ g, bl g → var d l a t g ≤ K / (1+v)^2 := by
  obtain ⟨b₁, hb₁, H₁⟩ := ap
  obtain ⟨b₂, hb₂, H₂⟩ := cov_approx_covK_Q31 hd
  obtain ⟨b₃, hb₃, H₃⟩ := early_window_sharp_covariance_Q42 d hd
  let b := max (max b₁ b₂) b₃
  have h1 : b₁ ≤ b := (le_max_left ..).trans (le_max_left ..)
  have h2 : b₂ ≤ b := (le_max_right ..).trans (le_max_left ..)
  have h3 : b₃ ≤ b := le_max_right _ _
  have hb := hb₃.trans_le h3
  refine ⟨b, hb, ?_⟩
  intro M hM
  obtain ⟨A, _, N₁, hA, _, _, H₁'⟩ := H₁ (M := M) (by linarith)
  obtain ⟨B, _, N₂, hB, _, _, H₂'⟩ := H₂ (M := M+M) (by linarith)
  obtain ⟨K, _, c₀, N₃, hK, _, hc₀, H₃'⟩ := H₃ (M+M) (by linarith)
  obtain ⟨N₄, H₄⟩ := exists_N_Z_fn_ge d hd 1
  let c := min 1 (c₀/2)
  have hc1 : c ≤ 1 := min_le_left .. 
  have hc2 : c ≤ c₀/2 := min_le_right ..
  have hc : 0 < c := lt_min zero_lt_one (by positivity)
  refine ⟨K + 8 * (A + 2 * B), c, max (max N₁ N₂) (max N₃ N₄), by positivity, hc, hc1, ?_⟩
  intro l a t hl ha hat ht v hv g hg
  let Z := Z_fn (V d l : ℝ)
  have hZ : 1 ≤ Z := H₄ l (by omega)
  have hp : 0 < Z := zero_lt_one.trans_le hZ
  have hz : 1 ≤ Z ^ (chi_exp d / 3) :=
    Real.one_le_rpow hZ (by have := chi_exp_pos hd; positivity)
  have hv0 : 0 ≤ v := mul_nonneg (by positivity) (sub_nonneg.mpr hat)
  have hvz : v ≤ Z ^ (chi_exp d / 3) := hv.trans (mul_le_of_le_one_left (by positivity) hc1)
  let t' := t + (t-a)
  have ht' : t' ≤ M+M := by dsimp [t']; linarith
  have hat' : a ≤ t' := by dsimp [t']; linarith
  have hv2 : (d:ℝ) * (V d l:ℝ) * (t'-a) = v + v := by dsimp only [t', v]; ring
  have hu2 : (d:ℝ) * (V d l:ℝ) * (t'-a) ≤ c₀ * Z ^ (chi_exp d / 3) := by
    rw [hv2]
    have h' := mul_le_mul_of_nonneg_right hc2 (show 0 ≤ Z ^ (chi_exp d / 3) by positivity)
    change v ≤ c * Z ^ (chi_exp d / 3) at hv
    linarith
  obtain ⟨_, _, _, _, _, _, _, D₁⟩ := H₁' l a t (by omega) (h1.trans ha) hat ht
  obtain ⟨_, _, _, _, _, _, _, D₂⟩ := H₂' l a t' (by omega) (h2.trans ha) hat' ht'
  have D₃ := (H₃' l a t' (by omega) (h3.trans ha) hat' ht' hu2).1 g hg
  specialize D₁ g hg
  specialize D₂ g hg
  rw [hv2] at D₂ D₃
  dsimp only [Z] at hp
  rw [decayCube hp] at D₁ D₂
  exact scaledLoss hz hv0 hvz hA hB D₁ D₂ hK D₃

end History726
