import Conjectures.Goldbach.SurplusAffineHingeSize.SampleSquare
import Conjectures.Goldbach.SurplusAffineHingeSize.SampleBandL2

/-!
# Moving sampling for one frequency band

The energy of the derivative is controlled by orthogonality, and its mixed
integral with the original polynomial therefore costs one power of T.
-/
noncomputable section
open Finset MeasureTheory
open scoped Classical
namespace SASH
namespace BandWave

def poly (T : ℕ) (c : ℕ → ℂ) (t : ℝ) := ∑ m ∈ Ico T (2*T), c m * wave m t

private def mass (T : ℕ) (c : ℕ → ℂ) := ∑ m ∈ Ico T (2*T), ‖c m‖^2

private lemma mass_nn (T : ℕ) (c : ℕ → ℂ) : 0 ≤ mass T c :=
  sum_nonneg (fun _ _ => sq_nonneg _)

private lemma diff_poly (T : ℕ) (c : ℕ → ℂ) : Differentiable ℝ (poly T c) :=
  fun t => (band_deriv (Ico T (2*T)) c t).differentiableAt

private lemma derivative_poly (T : ℕ) (c : ℕ → ℂ) :
    deriv (poly T c) = poly T (fun m => c m * rate m) :=
  funext fun t => (band_deriv (Ico T (2*T)) c t).deriv

private lemma cont_deriv (T : ℕ) (c : ℕ → ℂ) : Continuous (deriv (poly T c)) := by
  rw [derivative_poly]
  exact band_cont _ _

set_option maxHeartbeats 2500000 in
private lemma poly_upper (T : ℕ) (c : ℕ → ℂ) (z : ℝ) :
    (∫ t in (z-2)..(z+1), ‖poly T c t‖^2) ≤ 4 * mass T c := by
  refine le_trans ?_ (wave_L2 (Ico T (2*T)) c z).le
  have hc : Continuous (fun t => ‖poly T c t‖^2) := (diff_poly T c).continuous.norm.pow _
  exact intervalIntegral.integral_mono_interval le_rfl (by linarith) (by linarith)
    (Filter.Eventually.of_forall fun t => sq_nonneg _) (hc.intervalIntegrable _ _)

set_option maxHeartbeats 2500000 in
private lemma deriv_upper (T : ℕ) (c : ℕ → ℂ) (z : ℝ) :
    (∫ t in (z-2)..(z+1), ‖deriv (poly T c) t‖^2) ≤ 4 * ((4*(T:ℝ))^2 * mass T c) := by
  rw [derivative_poly]
  apply (poly_upper _ _ _).trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  unfold mass
  rw [mul_sum]
  apply sum_le_sum
  intro m hm
  rw [norm_mul,mul_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) (rate_norm hm) _)
    (sq_nonneg _)

set_option maxHeartbeats 2500000 in
private lemma mixed_upper (T : ℕ) (hT : 1 ≤ T) (c : ℕ → ℂ) (z : ℝ) :
    (∫ t in (z-2)..(z+1), ‖poly T c t‖ * ‖deriv (poly T c) t‖) ≤
      68 * T * mass T c := by
  have hT0 : (0:ℝ) < T := by exact_mod_cast hT
  let f := fun t => ‖poly T c t‖
  let g := fun t => ‖deriv (poly T c) t‖
  have hf : Continuous f := (diff_poly T c).continuous.norm
  have hg : Continuous g := (cont_deriv T c).norm
  have hL : Continuous (fun t => T * (f t*g t)) := continuous_const.mul (hf.mul hg)
  have hR : Continuous (fun t => (T:ℝ)^2 * f t^2) := continuous_const.mul (hf.pow 2)
  have hR' : Continuous (fun t => (T:ℝ)^2 * f t^2 + g t^2) := hR.add (hg.pow 2)
  have h := intervalIntegral.integral_mono_on (μ := volume) (show z-2 ≤ z+1 by linarith)
    (hL.intervalIntegrable _ _) (hR'.intervalIntegrable _ _) (by
      intro t _
      nlinarith [sq_nonneg ((T:ℝ)*f t - g t),sq_nonneg ((T:ℝ)*f t),sq_nonneg (g t)])
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add
      (hR.intervalIntegrable _ _) ((show Continuous (fun t => g t^2) from hg.pow 2).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul] at h
  apply le_of_mul_le_mul_left _ hT0
  refine h.trans ?_
  refine (add_le_add (mul_le_mul_of_nonneg_left (poly_upper T c z) (sq_nonneg _))
    (deriv_upper T c z)).trans_eq ?_
  ring

set_option maxHeartbeats 2500000 in
private lemma weight :
    ∃ W : ℝ, 0 < W ∧ ∀ N : ℕ, 1 ≤ Real.log N →
      ∑ p ∈ Nat.primesLE N, Real.log p / p / Real.log N ≤ W := by
  obtain ⟨K,hK,hM⟩ := WeightedTorusJets.Mertens.prime_log_div_bounded_error
  refine ⟨1+K,by positivity,?_⟩
  intro N hl
  have hn : (1:ℝ) ≤ N := by
    by_cases h : N = 0
    · norm_num [h] at hl
    exact_mod_cast (show 1 ≤ N by omega)
  have h := (abs_le.mp (hM N hn)).2
  rw [Nat.floor_natCast] at h
  rw [← sum_div,div_le_iff₀ (by linarith)]
  linarith only [h,mul_le_mul_of_nonneg_left hl hK.le]

set_option maxHeartbeats 2500000 in
private lemma conclude {s E W C h t : ℝ} (hE : 0 ≤ E)
    (hw : 0 < W) (hc : 0 < C) (hh : 0 ≤ h) (ht : 0 ≤ t)
    (hs : s^2 ≤ W * (C * (4 * E + h * (68 * t * E)))) :
    s ≤ Real.sqrt (W*C*68) * (1 + Real.sqrt (h*t)) * Real.sqrt E := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hE]
  have haux : 4 + 68*(h*t) ≤ 68*(1+Real.sqrt (h*t))^2 := by
    nlinarith only [Real.sq_sqrt (mul_nonneg hh ht), Real.sqrt_nonneg (h*t)]
  refine hs.trans ?_
  calc
    _ = (W*C) * (4 + 68*(h*t)) * E := by ring
    _ ≤ (W*C) * (68*(1+Real.sqrt (h*t))^2) * E :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left haux (by positivity)) hE
    _ = _ := by ring

end BandWave
open BandWave

set_option maxHeartbeats 2500000 in
theorem sample_band :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ Real.log N → ∀ h : ℝ,
      1/Real.log N ≤ h → h ≤ 1/2 → ∀ (z : ℝ) (a : ℕ → ℝ),
      (∀ p ∈ Nat.primesLE N, |a p - z| ≤ h) →
      ∀ T : ℕ, 1 ≤ T → ∀ c : ℕ → ℂ,
      let F := fun t => ∑ m ∈ Ico T (2*T), c m * wave m t
      (∑ p ∈ Nat.primesLE N, Real.log p / p / Real.log N *
        ‖F (a p - Real.log p / Real.log N)‖) ≤
      C * (1 + Real.sqrt (h*T)) * Real.sqrt (∑ m ∈ Ico T (2*T), ‖c m‖^2) := by
  obtain ⟨W,hw,hw'⟩ := weight
  obtain ⟨C,hc,hs⟩ := sample_square
  refine ⟨Real.sqrt (W*C*68),by positivity,?_⟩
  intro N hl h hh hh' z a ha T hT c F
  have hl0 : 0 < Real.log N := by linarith
  have hh0 := le_trans (by positivity : 0 ≤ 1/Real.log N) hh
  have h1 := hs N hl h hh hh' z a ha F (diff_poly T c) (cont_deriv T c)
  apply conclude (mass_nn T c) hw hc hh0 (Nat.cast_nonneg T)
  let w := fun p : ℕ => Real.log p / p / Real.log N
  let f := fun p : ℕ => ‖F (a p - Real.log p / Real.log N)‖
  have hnn (p : ℕ) (hp : p ∈ Nat.primesLE N) : 0 ≤ w p := div_nonneg
    (div_nonneg (Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.pos))
      (Nat.cast_nonneg _)) hl0.le
  have hn (p : ℕ) (hp : p ∈ Nat.primesLE N) : 0 ≤ w p * f p^2 :=
    mul_nonneg (hnn p hp) (sq_nonneg _)
  refine (sum_sq_le_sum_mul_sum_of_sq_le_mul (r := fun p => w p * f p)
    (Nat.primesLE N) hnn hn (fun p _ => by exact le_of_eq (by ring))).trans ?_
  exact mul_le_mul (hw' N hl) (h1.trans (mul_le_mul_of_nonneg_left
    (add_le_add (poly_upper T c z) (mul_le_mul_of_nonneg_left (mixed_upper T hT c z) hh0)) hc.le))
    (sum_nonneg hn) hw.le

end SASH
