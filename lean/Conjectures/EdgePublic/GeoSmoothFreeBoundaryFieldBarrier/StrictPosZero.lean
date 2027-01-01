import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.EulerLagrange
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.CarlemanUCP
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.IntegerProjDir1Aux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosBarrier
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosCone
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroAux
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroTaylor
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroWinding
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroLead
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.StrictPosZeroCone

open MeasureTheory Filter Topology BigOperators
open scoped Classical

namespace GeoFreeBdy
namespace StrictPos

open EL IntProj

/-! ### Part 1: Finite vanishing order from Carleman UCP & harmonic leading term -/
private lemma dxy_eq_zero_of_dirPow_eq_zero {f : ℂ → ℝ} {z₀ : ℂ} {n i₀ j₀ : ℕ}
    (hij₀ : i₀ + j₀ = n) (hdp : ∀ w : ℂ, dirPow n f w z₀ = 0) :
    dxy i₀ j₀ f z₀ = 0 := by
  let P : Polynomial ℝ := ∑ i ∈ Finset.range (n + 1), Polynomial.monomial i ((Nat.choose n i : ℝ) * dxy i (n - i) f z₀)
  have hP0 : P = 0 := Polynomial.funext fun x => by
    dsimp only [P]
    rw [show Polynomial.eval x _ = ∑ i ∈ Finset.range (n + 1), Polynomial.eval x _ from map_sum (Polynomial.evalRingHom x) _ _, Polynomial.eval_zero]
    have heq := hdp ⟨x, 1⟩; dsimp [dirPow] at heq
    simpa [Polynomial.eval_monomial, mul_assoc, mul_left_comm, mul_comm] using heq
  have hc0 : P.coeff i₀ = 0 := by rw [hP0, Polynomial.coeff_zero]
  rw [show P.coeff i₀ = ∑ i ∈ Finset.range (n + 1), _ from map_sum (Polynomial.lcoeff ℝ i₀) _ _, Finset.sum_eq_single i₀] at hc0
  · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply] at hc0
    exact by simpa [show n - i₀ = j₀ by omega] using (mul_eq_zero.mp hc0).resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  · intro i _ hij; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hij]
  · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh

private lemma equal_mod_ray_err {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    {z₀ : ℂ}
    (hA1_rad : ∀ z, U.2.1 z = -(z - z₀).im * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀)))
    (hA2_rad : ∀ z, U.2.2 z = (z - z₀).re * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀)))
    {m l p : ℕ} (hm : 1 ≤ m) (hm_lt_p : m < p) (hmp_le_l : m + p ≤ l)
    {c c' φ₀ φ₁ θ_s R K_B Ku Kv Kru Krv Krux Kruy Krvx Krvy M_k : ℝ}
    (hc_pos : 0 < c) (hc'_pos : 0 < c') (hR : 0 < R) (hKB_nn : 0 ≤ K_B)
    (_hKu : 0 ≤ Ku) (_hKv : 0 ≤ Kv) (hKru : 0 ≤ Kru) (hKrv : 0 ≤ Krv)
    (hKrux : 0 ≤ Krux) (hKruy : 0 ≤ Kruy) (hKrvx : 0 ≤ Krvx) (hKrvy : 0 ≤ Krvy) (hMk_nn : 0 ≤ M_k)
    (hcl_sub : Metric.closedBall z₀ R ⊆ Ω)
    (huc : ∀ w : ℂ, dirPow m (fun z => (U.1 z).re) w z₀ / (Nat.factorial m : ℝ) =
      ((c : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) * w ^ m).re)
    (hvc : ∀ w : ℂ, dirPow p (fun z => (U.1 z).im) w z₀ / (Nat.factorial p : ℝ) =
      ((c' : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)) * w ^ p).re)
    (hI_bd : ∀ w : ℂ, ‖w‖ ≤ R → |∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * w)| ≤ K_B * ‖w‖ ^ l)
    (hO_u : ∀ w : ℂ, ‖w‖ ≤ R → |(U.1 (z₀ + w)).re| ≤ Ku * ‖w‖ ^ m)
    (hO_v : ∀ w : ℂ, ‖w‖ ≤ R → |(U.1 (z₀ + w)).im| ≤ Kv * ‖w‖ ^ p)
    (hru : ∀ w : ℂ, ‖w‖ ≤ R → |(U.1 (z₀ + w)).re - dirPow m (fun z => (U.1 z).re) w z₀ / (Nat.factorial m : ℝ)| ≤ Kru * ‖w‖ ^ (m + 1))
    (hrv : ∀ w : ℂ, ‖w‖ ≤ R → |(U.1 (z₀ + w)).im - dirPow p (fun z => (U.1 z).im) w z₀ / (Nat.factorial p : ℝ)| ≤ Krv * ‖w‖ ^ (p + 1))
    (hrux : ∀ w : ℂ, ‖w‖ ≤ R → |dx (fun z => (U.1 z).re) (z₀ + w) - dirPow (m - 1) (dx (fun z => (U.1 z).re)) w z₀ / (Nat.factorial (m - 1) : ℝ)| ≤ Krux * ‖w‖ ^ (m - 1 + 1))
    (hruy : ∀ w : ℂ, ‖w‖ ≤ R → |dy (fun z => (U.1 z).re) (z₀ + w) - dirPow (m - 1) (dy (fun z => (U.1 z).re)) w z₀ / (Nat.factorial (m - 1) : ℝ)| ≤ Kruy * ‖w‖ ^ (m - 1 + 1))
    (hrvx : ∀ w : ℂ, ‖w‖ ≤ R → |dx (fun z => (U.1 z).im) (z₀ + w) - dirPow (p - 1) (dx (fun z => (U.1 z).im)) w z₀ / (Nat.factorial (p - 1) : ℝ)| ≤ Krvx * ‖w‖ ^ (p - 1 + 1))
    (hrvy : ∀ w : ℂ, ‖w‖ ≤ R → |dy (fun z => (U.1 z).im) (z₀ + w) - dirPow (p - 1) (dy (fun z => (U.1 z).im)) w z₀ / (Nat.factorial (p - 1) : ℝ)| ≤ Krvy * ‖w‖ ^ (p - 1 + 1))
    (hMk0 : ∀ x ∈ Metric.closedBall z₀ R, ‖k x‖ ≤ M_k)
    (hpolar_u : ∀ s : ℝ, ((c : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) * (Complex.exp (Complex.I * (θ_s : ℂ)) * (s : ℂ)) ^ m).re = c * s ^ m * Real.cos ((m : ℝ) * θ_s + φ₀))
    (hpolar_v : ∀ s : ℝ, ((c' : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)) * (Complex.exp (Complex.I * (θ_s : ℂ)) * (s : ℂ)) ^ p).re = c' * s ^ p * Real.cos ((p : ℝ) * θ_s + φ₁))
    (hpolar_du : ∀ s : ℝ, (m : ℝ) * ((c : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.I * (Complex.exp (Complex.I * (θ_s : ℂ)) * (s : ℂ)) ^ m).re = -(m : ℝ) * c * s ^ m * Real.sin ((m : ℝ) * θ_s + φ₀))
    (hpolar_dv : ∀ s : ℝ, (p : ℝ) * ((c' : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)) * Complex.I * (Complex.exp (Complex.I * (θ_s : ℂ)) * (s : ℂ)) ^ p).re = -(p : ℝ) * c' * s ^ p * Real.sin ((p : ℝ) * θ_s + φ₁)) :
    let e_s : ℂ := Complex.exp (Complex.I * (θ_s : ℂ))
    let b : ℂ → ℝ := fun z => a z * B U z
    let W_val : ℝ := -(m : ℝ) * Real.cos ((p : ℝ) * θ_s + φ₁) * Real.sin ((m : ℝ) * θ_s + φ₀) +
      (p : ℝ) * Real.cos ((m : ℝ) * θ_s + φ₀) * Real.sin ((p : ℝ) * θ_s + φ₁)
    ∃ K_w : ℝ, 0 ≤ K_w ∧ ∀ s : ℝ, 0 < s → s ≤ R →
      let w := e_s * (s : ℂ)
      |(w.re * dx b (z₀ + w) + w.im * dy b (z₀ + w)) - k (z₀ + w) * (c * c' * W_val * s ^ (m + p))| ≤
      K_w * s ^ (m + p + 1) := by
  intro e_s b W_val
  let u : ℂ → ℝ := fun z => (U.1 z).re
  let v : ℂ → ℝ := fun z => (U.1 z).im
  let Irad : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀))
  have hu := contDiff_re hU.1; have hv := contDiff_im hU.1
  have hes_n : ‖e_s‖ = 1 := by dsimp [e_s]; rw [Complex.norm_exp]; simp
  have hI_bd' : ∀ w : ℂ, ‖w‖ ≤ R → |Irad (z₀ + w)| ≤ K_B * ‖w‖ ^ l := fun w hw => by
    dsimp [Irad]; simp only [add_sub_cancel_left]; exact hI_bd w hw
  let K_u1 : ℝ := (m : ℝ) * c + (Kruy + Krux) * R
  let K_v1 : ℝ := (p : ℝ) * c' + (Krvy + Krvx) * R
  let K_th : ℝ := Krv * K_u1 + c' * (Kruy + Krux) + Kru * K_v1 + c * (Krvy + Krvx)
  let K_w : ℝ := M_k * (K_th + (Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * K_B * R ^ (l + m - p + 1))
  refine ⟨K_w, by positivity, fun s hs0 hsR => ?_⟩
  let w : ℂ := e_s * (s : ℂ)
  have hwn : ‖w‖ = s := by dsimp [w]; rw [norm_mul, hes_n, one_mul, Complex.norm_real, Real.norm_of_nonneg hs0.le]
  have hmem : z₀ + w ∈ Metric.closedBall z₀ R := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, hwn]
  have hid := b_radial_deriv_id hΩ hc hH hU hel hA1_rad hA2_rad (hcl_sub hmem)
  dsimp only at hid
  rw [add_sub_cancel_left] at hid
  let Ival : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * w)
  have hIval : |Ival| ≤ K_B * s ^ l := by
    have := hI_bd w (by rwa [hwn]); rwa [hwn] at this
  have hgoal_eq : (w.re * dx b (z₀ + w) + w.im * dy b (z₀ + w)) =
      k (z₀ + w) * (v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
        u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w))) +
      k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival := hid
  dsimp only; rw [hgoal_eq]
  let pu := c * s ^ m * Real.cos ((m : ℝ) * θ_s + φ₀)
  let pv := c' * s ^ p * Real.cos ((p : ℝ) * θ_s + φ₁)
  let dpu := -(m : ℝ) * c * s ^ m * Real.sin ((m : ℝ) * θ_s + φ₀)
  let dpv := -(p : ℝ) * c' * s ^ p * Real.sin ((p : ℝ) * θ_s + φ₁)
  let duθ := w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)
  let dvθ := w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w)
  have hru' : |u (z₀ + w) - pu| ≤ Kru * s ^ (m + 1) := by have := hru w (by rwa [hwn]); rwa [huc w, hpolar_u s, hwn] at this
  have hrv' : |v (z₀ + w) - pv| ≤ Krv * s ^ (p + 1) := by have := hrv w (by rwa [hwn]); rwa [hvc w, hpolar_v s, hwn] at this
  have hdu_e : |duθ - dpu| ≤ (Kruy + Krux) * s ^ (m + 1) := by
    have hang := dirPow_ang_eq hm hu huc w
    have hx := hrux w (by rwa [hwn]); have hy := hruy w (by rwa [hwn])
    rw [hwn] at hx hy
    dsimp only [dpu]; rw [← hpolar_du s, ← hang]
    have heq : duθ - (w.re * dirPow (m - 1) (dy u) w z₀ - w.im * dirPow (m - 1) (dx u) w z₀) / (Nat.factorial (m - 1) : ℝ) =
        w.re * (dy u (z₀ + w) - dirPow (m - 1) (dy u) w z₀ / (Nat.factorial (m - 1) : ℝ)) -
        w.im * (dx u (z₀ + w) - dirPow (m - 1) (dx u) w z₀ / (Nat.factorial (m - 1) : ℝ)) := by ring
    rw [heq]
    calc _ ≤ |w.re| * |dy u (z₀ + w) - _| + |w.im| * |dx u (z₀ + w) - _| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ s * (Kruy * s ^ (m - 1 + 1)) + s * (Krux * s ^ (m - 1 + 1)) := add_le_add (mul_le_mul ((Complex.abs_re_le_norm w).trans hwn.le) hy (abs_nonneg _) hs0.le)
            (mul_le_mul ((Complex.abs_im_le_norm w).trans hwn.le) hx (abs_nonneg _) hs0.le)
      _ = _ := by rw [show m - 1 + 1 = m by omega]; ring
  have hdv_e : |dvθ - dpv| ≤ (Krvy + Krvx) * s ^ (p + 1) := by
    have hang := dirPow_ang_eq (by omega : 1 ≤ p) hv hvc w
    have hx := hrvx w (by rwa [hwn]); have hy := hrvy w (by rwa [hwn])
    rw [hwn] at hx hy
    dsimp only [dpv]; rw [← hpolar_dv s, ← hang]
    have heq : dvθ - (w.re * dirPow (p - 1) (dy v) w z₀ - w.im * dirPow (p - 1) (dx v) w z₀) / (Nat.factorial (p - 1) : ℝ) =
        w.re * (dy v (z₀ + w) - dirPow (p - 1) (dy v) w z₀ / (Nat.factorial (p - 1) : ℝ)) -
        w.im * (dx v (z₀ + w) - dirPow (p - 1) (dx v) w z₀ / (Nat.factorial (p - 1) : ℝ)) := by ring
    rw [heq]
    calc _ ≤ |w.re| * |dy v (z₀ + w) - _| + |w.im| * |dx v (z₀ + w) - _| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
      _ ≤ s * (Krvy * s ^ (p - 1 + 1)) + s * (Krvx * s ^ (p - 1 + 1)) := add_le_add (mul_le_mul ((Complex.abs_re_le_norm w).trans hwn.le) hy (abs_nonneg _) hs0.le)
            (mul_le_mul ((Complex.abs_im_le_norm w).trans hwn.le) hx (abs_nonneg _) hs0.le)
      _ = _ := by rw [show p - 1 + 1 = p by omega]; ring
  have hdu_bd : |duθ| ≤ K_u1 * s ^ m := by
    have h1 : |dpu| ≤ (m : ℝ) * c * s ^ m := by
      dsimp [dpu]; rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < m), abs_of_pos hc_pos, abs_of_pos (pow_pos hs0 m)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have h2 := abs_sub_abs_le_abs_sub duθ dpu
    have h3 : (Kruy + Krux) * s ^ (m + 1) ≤ (Kruy + Krux) * R * s ^ m := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsR (add_nonneg hKruy hKrux)) (pow_nonneg hs0.le m)
    dsimp [K_u1]; linarith only [h1, h2, hdu_e, h3]
  have hdv_bd : |dvθ| ≤ K_v1 * s ^ p := by
    have h1 : |dpv| ≤ (p : ℝ) * c' * s ^ p := by
      dsimp [dpv]; rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_pos (Nat.cast_pos.mpr (by omega) : (0 : ℝ) < p), abs_of_pos hc'_pos, abs_of_pos (pow_pos hs0 p)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)
    have h2 := abs_sub_abs_le_abs_sub dvθ dpv
    have h3 : (Krvy + Krvx) * s ^ (p + 1) ≤ (Krvy + Krvx) * R * s ^ p := by
      rw [pow_succ', ← mul_assoc]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsR (add_nonneg hKrvy hKrvx)) (pow_nonneg hs0.le p)
    dsimp [K_v1]; linarith only [h1, h2, hdv_e, h3]
  have hpu_bd : |pu| ≤ c * s ^ m := by
    dsimp [pu]; rw [abs_mul, abs_mul, abs_of_pos hc_pos, abs_of_pos (pow_pos hs0 m)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hpv_bd : |pv| ≤ c' * s ^ p := by
    dsimp [pv]; rw [abs_mul, abs_mul, abs_of_pos hc'_pos, abs_of_pos (pow_pos hs0 p)]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)
  have hW_id : pv * dpu - pu * dpv = c * c' * W_val * s ^ (m + p) := by
    dsimp [pu, pv, dpu, dpv, W_val]; rw [pow_add]; ring
  have hcross : |(v (z₀ + w) * duθ - u (z₀ + w) * dvθ) - c * c' * W_val * s ^ (m + p)| ≤ K_th * s ^ (m + p + 1) := by
    rw [← hW_id]
    have hid2 : (v (z₀ + w) * duθ - u (z₀ + w) * dvθ) - (pv * dpu - pu * dpv) =
        (v (z₀ + w) - pv) * duθ + pv * (duθ - dpu) - ((u (z₀ + w) - pu) * dvθ + pu * (dvθ - dpv)) := by ring
    rw [hid2]
    have ht := (abs_sub ((v (z₀ + w) - pv) * duθ + pv * (duθ - dpu))
      ((u (z₀ + w) - pu) * dvθ + pu * (dvθ - dpv))).trans
      (add_le_add (abs_add_le ((v (z₀ + w) - pv) * duθ) (pv * (duθ - dpu)))
        (abs_add_le ((u (z₀ + w) - pu) * dvθ) (pu * (dvθ - dpv))))
    simp only [abs_mul] at ht
    have h1 := mul_le_mul hrv' hdu_bd (abs_nonneg _) (mul_nonneg hKrv (pow_nonneg hs0.le _))
    have h2 := mul_le_mul hpv_bd hdu_e (abs_nonneg _) (mul_nonneg hc'_pos.le (pow_nonneg hs0.le _))
    have h3 := mul_le_mul hru' hdv_bd (abs_nonneg _) (mul_nonneg hKru (pow_nonneg hs0.le _))
    have h4 := mul_le_mul hpu_bd hdv_e (abs_nonneg _) (mul_nonneg hc_pos.le (pow_nonneg hs0.le _))
    have hp1 : s ^ (p + 1) * s ^ m = s ^ (m + p + 1) := by rw [← pow_add]; congr 1; omega
    have hp2 : s ^ p * s ^ (m + 1) = s ^ (m + p + 1) := by rw [← pow_add]; congr 1; omega
    have hp3 : s ^ (m + 1) * s ^ p = s ^ (m + p + 1) := by rw [← pow_add]; congr 1; omega
    have hp4 : s ^ m * s ^ (p + 1) = s ^ (m + p + 1) := by rw [← pow_add, add_assoc]
    have he1 : (Krv * s ^ (p + 1)) * (K_u1 * s ^ m) = Krv * K_u1 * s ^ (m + p + 1) := by rw [← hp1]; ring
    have he2 : (c' * s ^ p) * ((Kruy + Krux) * s ^ (m + 1)) = c' * (Kruy + Krux) * s ^ (m + p + 1) := by rw [← hp2]; ring
    have he3 : (Kru * s ^ (m + 1)) * (K_v1 * s ^ p) = Kru * K_v1 * s ^ (m + p + 1) := by rw [← hp3]; ring
    have he4 : (c * s ^ m) * ((Krvy + Krvx) * s ^ (p + 1)) = c * (Krvy + Krvx) * s ^ (m + p + 1) := by rw [← hp4]; ring
    dsimp [K_th]; linarith only [ht, h1, h2, h3, h4, he1, he2, he3, he4]
  have hP2_bd : ‖U.1 (z₀ + w)‖ ^ 2 ≤ (Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * s ^ (2 * m) := by
    have hns : ‖U.1 (z₀ + w)‖ ^ 2 = u (z₀ + w) ^ 2 + v (z₀ + w) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [u, v]; ring
    rw [hns]
    have hu2 : u (z₀ + w) ^ 2 ≤ Ku ^ 2 * s ^ (2 * m) := by
      have h_u := hO_u w (by rwa [hwn]); rw [hwn] at h_u
      have hsq := mul_self_le_mul_self (abs_nonneg (u (z₀ + w))) h_u
      calc u (z₀ + w) ^ 2 = |u (z₀ + w)| * |u (z₀ + w)| := by rw [← sq, sq_abs]
        _ ≤ (Ku * s ^ m) * (Ku * s ^ m) := hsq
        _ = Ku ^ 2 * s ^ (2 * m) := by rw [← sq, mul_pow, ← pow_mul, mul_comm m 2]
    have hv2 : v (z₀ + w) ^ 2 ≤ Kv ^ 2 * R ^ (2 * p - 2 * m) * s ^ (2 * m) := by
      have h_v := hO_v w (by rwa [hwn]); rw [hwn] at h_v
      have hsq := mul_self_le_mul_self (abs_nonneg (v (z₀ + w))) h_v
      calc v (z₀ + w) ^ 2 = |v (z₀ + w)| * |v (z₀ + w)| := by rw [← sq, sq_abs]
        _ ≤ (Kv * s ^ p) * (Kv * s ^ p) := hsq
        _ = Kv ^ 2 * (s ^ (2 * p - 2 * m) * s ^ (2 * m)) := by rw [← sq, mul_pow, ← pow_mul, mul_comm p 2, ← pow_add]; congr 2; omega
        _ ≤ Kv ^ 2 * (R ^ (2 * p - 2 * m) * s ^ (2 * m)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0.le hsR (2 * p - 2 * m)) (pow_nonneg hs0.le (2 * m))) (sq_nonneg Kv)
        _ = Kv ^ 2 * R ^ (2 * p - 2 * m) * s ^ (2 * m) := by ring
    linarith only [hu2, hv2]
  have hkr : |k (z₀ + w)| ≤ M_k := by simpa [Real.norm_eq_abs] using hMk0 (z₀ + w) hmem
  have hBt : |k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival| ≤
      M_k * ((Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * K_B * R ^ (l + m - p + 1)) * s ^ (m + p + 1) := by
    have hw2 : w.re ^ 2 + w.im ^ 2 = s ^ 2 := by rw [← hwn, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [hw2, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖U.1 (z₀ + w)‖), abs_of_nonneg (sq_nonneg s)]
    have hpow_b : s ^ (2 * m) * s ^ 2 * s ^ l ≤ R ^ (l + m - p + 1) * s ^ (m + p + 1) := by
      have hle_exp : l + 2 * m + 2 = (l + m - p + 1) + (m + p + 1) := by omega
      calc s ^ (2 * m) * s ^ 2 * s ^ l = s ^ (l + 2 * m + 2) := by rw [← pow_add, ← pow_add]; congr 1; omega
        _ = s ^ (l + m - p + 1) * s ^ (m + p + 1) := by rw [hle_exp, pow_add]
        _ ≤ R ^ (l + m - p + 1) * s ^ (m + p + 1) := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs0.le hsR _) (pow_nonneg hs0.le _)
    have hC_Bt_nn : 0 ≤ M_k * (Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * K_B :=
      mul_nonneg (mul_nonneg hMk_nn (add_nonneg (sq_nonneg Ku) (mul_nonneg (sq_nonneg Kv) (pow_nonneg hR.le _)))) hKB_nn
    have hBt_mul1 : |k (z₀ + w)| * ‖U.1 (z₀ + w)‖ ^ 2 ≤ M_k * ((Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * s ^ (2 * m)) :=
      mul_le_mul hkr hP2_bd (sq_nonneg _) hMk_nn
    have hBt_mul2 : |k (z₀ + w)| * ‖U.1 (z₀ + w)‖ ^ 2 * s ^ 2 ≤ M_k * ((Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * s ^ (2 * m)) * s ^ 2 :=
      mul_le_mul_of_nonneg_right hBt_mul1 (sq_nonneg _)
    have hKuv_nn : 0 ≤ Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m) := add_nonneg (sq_nonneg Ku) (mul_nonneg (sq_nonneg Kv) (pow_nonneg hR.le _))
    have hBt_mul3 : |k (z₀ + w)| * ‖U.1 (z₀ + w)‖ ^ 2 * s ^ 2 * |Ival| ≤
        M_k * ((Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * s ^ (2 * m)) * s ^ 2 * (K_B * s ^ l) :=
      mul_le_mul hBt_mul2 hIval (abs_nonneg Ival)
        (mul_nonneg (mul_nonneg hMk_nn (mul_nonneg hKuv_nn (pow_nonneg hs0.le (2 * m)))) (sq_nonneg s))
    have hBt_step := mul_le_mul_of_nonneg_left hpow_b hC_Bt_nn
    calc |k (z₀ + w)| * ‖U.1 (z₀ + w)‖ ^ 2 * s ^ 2 * |Ival|
        ≤ M_k * ((Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * s ^ (2 * m)) * s ^ 2 * (K_B * s ^ l) := hBt_mul3
      _ = M_k * (Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * K_B * (s ^ (2 * m) * s ^ 2 * s ^ l) := by ring
      _ ≤ M_k * (Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * K_B * (R ^ (l + m - p + 1) * s ^ (m + p + 1)) := hBt_step
      _ = M_k * ((Ku ^ 2 + Kv ^ 2 * R ^ (2 * p - 2 * m)) * K_B * R ^ (l + m - p + 1)) * s ^ (m + p + 1) := by ring
  have ht := abs_add_le (k (z₀ + w) * ((v (z₀ + w) * duθ - u (z₀ + w) * dvθ) - c * c' * W_val * s ^ (m + p)))
    (k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival)
  rw [abs_mul] at ht
  have hre_eq : k (z₀ + w) * (v (z₀ + w) * duθ - u (z₀ + w) * dvθ) +
      k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival -
      k (z₀ + w) * (c * c' * W_val * s ^ (m + p)) =
      k (z₀ + w) * ((v (z₀ + w) * duθ - u (z₀ + w) * dvθ) - c * c' * W_val * s ^ (m + p)) +
      k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival := by ring
  rw [show k (z₀ + w) * (v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
      u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w))) =
      k (z₀ + w) * (v (z₀ + w) * duθ - u (z₀ + w) * dvθ) from rfl, hre_eq]
  dsimp [K_w]
  linarith only [ht, mul_le_mul hkr hcross (abs_nonneg _) hMk_nn, hBt]

private lemma rule_out_equal_mod_finish {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    (hb_nn : ∀ z ∈ Ω, 0 ≤ a z * B U z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hb₀ : a z₀ * B U z₀ = 0)
    (hA1_rad : ∀ z, U.2.1 z = -(z - z₀).im * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀)))
    (hA2_rad : ∀ z, U.2.2 z = (z - z₀).re * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀)))
    {m l p : ℕ} (hm : 1 ≤ m) {c φ₀ : ℝ} (hc_pos : 0 < c)
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j (fun z => (U.1 z).re) z₀ = 0 ∧
      dxy i j (fun z => (U.1 z).im) z₀ = 0)
    (huc : ∀ w : ℂ, dirPow m (fun z => (U.1 z).re) w z₀ / (Nat.factorial m : ℝ) =
      ((c : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) * w ^ m).re)
    {R K_B K_Bg Ku Kux Kuy : ℝ} (hR : 0 < R) (hcl_sub : Metric.closedBall z₀ R ⊆ Ω)
    (_hl_ge1 : 1 ≤ l) (hmp_le_l : m + p ≤ l) (hm_lt_p : m < p)
    (hv_van : ∀ i j : ℕ, i + j < p → dxy i j (fun z => (U.1 z).im) z₀ = 0)
    (hv_nvan : ∃ i j : ℕ, i + j = p ∧ dxy i j (fun z => (U.1 z).im) z₀ ≠ 0)
    (hKB_nn : 0 ≤ K_B) (hO_B : ∀ w : ℂ, ‖w‖ ≤ R → |B U (z₀ + w)| ≤ K_B * ‖w‖ ^ l)
    (hKBg_nn : 0 ≤ K_Bg) (hO_Bg : ∀ w : ℂ, ‖w‖ ≤ R → |dx (B U) (z₀ + w)| ≤ K_Bg * ‖w‖ ^ (l - 1) ∧ |dy (B U) (z₀ + w)| ≤ K_Bg * ‖w‖ ^ (l - 1))
    (hI_bd : ∀ w : ℂ, ‖w‖ ≤ R → |∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * w)| ≤ K_B * ‖w‖ ^ l)
    (hA_O : ∀ w : ℂ, ‖w‖ ≤ R →
      |U.2.1 (z₀ + w)| ≤ K_B * ‖w‖ ^ (l + 1) ∧ |U.2.2 (z₀ + w)| ≤ K_B * ‖w‖ ^ (l + 1) ∧
      |dx U.2.1 (z₀ + w)| ≤ (K_B + K_Bg) * ‖w‖ ^ l ∧ |dy U.2.1 (z₀ + w)| ≤ (K_B + K_Bg) * ‖w‖ ^ l ∧
      |dx U.2.2 (z₀ + w)| ≤ (K_B + K_Bg) * ‖w‖ ^ l ∧ |dy U.2.2 (z₀ + w)| ≤ (K_B + K_Bg) * ‖w‖ ^ l)
    (hKu : 0 ≤ Ku) (hO_u : ∀ w : ℂ, ‖w‖ ≤ R → |(U.1 (z₀ + w)).re| ≤ Ku * ‖w‖ ^ m)
    (hKux : 0 ≤ Kux) (hO_ux : ∀ w : ℂ, ‖w‖ ≤ R → |dx (fun z => (U.1 z).re) (z₀ + w)| ≤ Kux * ‖w‖ ^ (m - 1))
    (hKuy : 0 ≤ Kuy) (hO_uy : ∀ w : ℂ, ‖w‖ ≤ R → |dy (fun z => (U.1 z).re) (z₀ + w)| ≤ Kuy * ‖w‖ ^ (m - 1)) :
    False := by
  let u : ℂ → ℝ := fun z => (U.1 z).re
  let v : ℂ → ℝ := fun z => (U.1 z).im
  let b : ℂ → ℝ := fun z => a z * B U z
  let Irad : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀))
  have hu := contDiff_re hU.1; have hv := contDiff_im hU.1
  have hb_cd : ContDiff ℝ smTop b := hc.2.1.mul (contDiff_B hU)
  have hbd_on : ∀ {g : ℂ → ℝ}, ContinuousOn g (Metric.closedBall z₀ R) →
      ∃ M ≥ 0, ∀ w ∈ Metric.closedBall z₀ R, |g w| ≤ M := fun {g} hg => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hg
    exact ⟨max M 0, le_max_right _ _, fun w hw =>
      (by simpa [Real.norm_eq_abs] using hM w hw : |g w| ≤ M).trans (le_max_left _ _)⟩
  have hI_bd' : ∀ w : ℂ, ‖w‖ ≤ R → |Irad (z₀ + w)| ≤ K_B * ‖w‖ ^ l := fun w hw => by
    dsimp [Irad]; simp only [add_sub_cancel_left]; exact hI_bd w hw
  have hvan_u : ∀ k < m, ∀ w : ℂ, dirPow k u w z₀ = 0 := dirPow_van_all fun i j hij => (hvan i j hij).1
  have _ := hI_bd'; have _ := hvan_u; have _ := hO_B; have _ := hO_Bg; have _ := hKB_nn; have _ := hKBg_nn
  -- `Δ v = O(‖w‖^{p-1})` from `strong_el_P_expanded`!
  obtain ⟨Kv, hKv, hO_v⟩ := taylor_big_O p hv z₀ hR (dirPow_van_all hv_van)
  obtain ⟨hdvx_v, hdvy_v⟩ := dxy_van_shift hv hv_van
  obtain ⟨Kvx, hKvx, hO_vx⟩ := taylor_big_O (p - 1) (contDiff_dx hv) z₀ hR hdvx_v
  obtain ⟨Kvy, hKvy, hO_vy⟩ := taylor_big_O (p - 1) (contDiff_dy hv) z₀ hR hdvy_v
  have hkc : ∀ w ∈ Metric.closedBall z₀ R, k w ≠ 0 := fun w hw => (hc.2.2.2.2.2 w (subset_closure (hcl_sub hw))).1.ne'
  obtain ⟨Mkx, hMkx_nn, hMkx⟩ := hbd_on ((contDiff_dx hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hkc)
  obtain ⟨Mky, hMky_nn, hMky⟩ := hbd_on ((contDiff_dy hc.1).continuous.continuousOn.div hc.1.continuous.continuousOn hkc)
  obtain ⟨Mc, hMc_nn, hMc⟩ := hbd_on (((hc.2.2.1.continuous.continuousOn.div
    (continuousOn_const.mul hc.1.continuous.continuousOn) fun w hw => mul_ne_zero two_ne_zero (hkc w hw)).mul
    (hc.2.2.2.1.continuous.continuousOn.sub (hU.1.continuous.norm.pow 2).continuousOn)).sub
    ((hU.2.1.continuous.pow 2).add (hU.2.2.continuous.pow 2)).continuousOn)
  have hlap_v : ∃ K R' : ℝ, 0 ≤ K ∧ 0 < R' ∧ ∀ w : ℂ, ‖w‖ ≤ R' →
      |dx (dx v) (z₀ + w) + dy (dy v) (z₀ + w)| ≤ K * ‖w‖ ^ (p - 1) := by
    let K_lv : ℝ := Mkx * Kvx + Mky * Kvy + 2 * K_B * (Kux + Kuy) * R ^ (l + m - (p - 1)) +
      ((Mkx + Mky) * K_B * R + 2 * (K_B + K_Bg)) * Ku * R ^ (l + m - (p - 1)) + Mc * Kv * R
    refine ⟨K_lv, R, by positivity, hR, fun w hw => ?_⟩
    have hmem : z₀ + w ∈ Metric.closedBall z₀ R := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have h1 := (strong_el_P_expanded hΩ hc hU hel (z₀ + w) (hcl_sub hmem)).2
    rw [h1, abs_neg]
    obtain ⟨hA1b, hA2b, hA1xb, _, _, hA2yb⟩ := hA_O w hw
    have hpow_lm : ‖w‖ ^ (l + m) ≤ R ^ (l + m - (p - 1)) * ‖w‖ ^ (p - 1) := by
      have heq_p : l + m = (l + m - (p - 1)) + (p - 1) := by omega
      calc ‖w‖ ^ (l + m) = ‖w‖ ^ (l + m - (p - 1)) * ‖w‖ ^ (p - 1) := by rw [← pow_add, ← heq_p]
        _ ≤ R ^ (l + m - (p - 1)) * ‖w‖ ^ (p - 1) :=
            mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw _) (pow_nonneg (norm_nonneg w) _)
    have hpow_p : ‖w‖ ^ p ≤ R * ‖w‖ ^ (p - 1) := by
      conv_lhs => rw [show p = (p - 1) + 1 by omega, pow_succ']
      exact mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg w) _)
    have hp_A1 : ‖w‖ ^ (l + 1) * ‖w‖ ^ (m - 1) = ‖w‖ ^ (l + m) := by rw [← pow_add]; congr 1; omega
    have h1' : |dx k (z₀ + w) / k (z₀ + w) * dx v (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy v (z₀ + w)| ≤
        (Mkx * Kvx + Mky * Kvy) * ‖w‖ ^ (p - 1) := by
      have ht := abs_add_le (dx k (z₀ + w) / k (z₀ + w) * dx v (z₀ + w)) (dy k (z₀ + w) / k (z₀ + w) * dy v (z₀ + w))
      simp only [abs_mul] at ht
      have ha := mul_le_mul (show |dx k (z₀ + w) / k (z₀ + w)| ≤ Mkx from hMkx _ hmem) (hO_vx w hw) (abs_nonneg _) hMkx_nn
      have hb := mul_le_mul (show |dy k (z₀ + w) / k (z₀ + w)| ≤ Mky from hMky _ hmem) (hO_vy w hw) (abs_nonneg _) hMky_nn
      calc _ ≤ Mkx * (Kvx * ‖w‖ ^ (p - 1)) + Mky * (Kvy * ‖w‖ ^ (p - 1)) := by linarith only [ht, ha, hb]
        _ = (Mkx * Kvx + Mky * Kvy) * ‖w‖ ^ (p - 1) := by ring
    have h2' : |2 * (U.2.1 (z₀ + w) * dx u (z₀ + w) + U.2.2 (z₀ + w) * dy u (z₀ + w))| ≤
        2 * K_B * (Kux + Kuy) * R ^ (l + m - (p - 1)) * ‖w‖ ^ (p - 1) := by
      rw [abs_mul (2 : ℝ), abs_of_pos two_pos]
      have ht := abs_add_le (U.2.1 (z₀ + w) * dx u (z₀ + w)) (U.2.2 (z₀ + w) * dy u (z₀ + w))
      simp only [abs_mul] at ht
      have ha := mul_le_mul hA1b (hO_ux w hw) (abs_nonneg _) (by positivity)
      have hb := mul_le_mul hA2b (hO_uy w hw) (abs_nonneg _) (by positivity)
      calc _ ≤ 2 * (K_B * (Kux + Kuy) * (‖w‖ ^ (l + 1) * ‖w‖ ^ (m - 1))) := by linarith only [ht, ha, hb]
        _ = 2 * K_B * (Kux + Kuy) * ‖w‖ ^ (l + m) := by rw [hp_A1]; ring
        _ ≤ _ := by have := mul_le_mul_of_nonneg_left hpow_lm (by positivity : 0 ≤ 2 * K_B * (Kux + Kuy)); linarith only [this]
    have h3' : |((dx k (z₀ + w) * U.2.1 (z₀ + w) + dy k (z₀ + w) * U.2.2 (z₀ + w)) / k (z₀ + w) + dx U.2.1 (z₀ + w) + dy U.2.2 (z₀ + w)) * u (z₀ + w)| ≤
        ((Mkx + Mky) * K_B * R + 2 * (K_B + K_Bg)) * Ku * R ^ (l + m - (p - 1)) * ‖w‖ ^ (p - 1) := by
      rw [abs_mul]
      have hdiv_eq : (dx k (z₀ + w) * U.2.1 (z₀ + w) + dy k (z₀ + w) * U.2.2 (z₀ + w)) / k (z₀ + w) =
          (dx k (z₀ + w) / k (z₀ + w)) * U.2.1 (z₀ + w) + (dy k (z₀ + w) / k (z₀ + w)) * U.2.2 (z₀ + w) := by ring
      have hpow_l1 : ‖w‖ ^ (l + 1) ≤ R * ‖w‖ ^ l := by rw [pow_succ']; exact mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg w) _)
      have hcoef_bd : |(dx k (z₀ + w) * U.2.1 (z₀ + w) + dy k (z₀ + w) * U.2.2 (z₀ + w)) / k (z₀ + w) + dx U.2.1 (z₀ + w) + dy U.2.2 (z₀ + w)| ≤
          ((Mkx + Mky) * K_B * R + 2 * (K_B + K_Bg)) * ‖w‖ ^ l := by
        rw [hdiv_eq]
        have ht1 := abs_add_le ((dx k (z₀ + w) / k (z₀ + w)) * U.2.1 (z₀ + w) + (dy k (z₀ + w) / k (z₀ + w)) * U.2.2 (z₀ + w) + dx U.2.1 (z₀ + w)) (dy U.2.2 (z₀ + w))
        have ht2 := abs_add_le ((dx k (z₀ + w) / k (z₀ + w)) * U.2.1 (z₀ + w) + (dy k (z₀ + w) / k (z₀ + w)) * U.2.2 (z₀ + w)) (dx U.2.1 (z₀ + w))
        have ht3 := abs_add_le ((dx k (z₀ + w) / k (z₀ + w)) * U.2.1 (z₀ + w)) ((dy k (z₀ + w) / k (z₀ + w)) * U.2.2 (z₀ + w))
        simp only [abs_mul] at ht3
        have ha := mul_le_mul (show |dx k (z₀ + w) / k (z₀ + w)| ≤ Mkx from hMkx _ hmem) (hA1b.trans (mul_le_mul_of_nonneg_left hpow_l1 (by positivity))) (abs_nonneg _) hMkx_nn
        have hb := mul_le_mul (show |dy k (z₀ + w) / k (z₀ + w)| ≤ Mky from hMky _ hmem) (hA2b.trans (mul_le_mul_of_nonneg_left hpow_l1 (by positivity))) (abs_nonneg _) hMky_nn
        calc _ ≤ Mkx * (K_B * (R * ‖w‖ ^ l)) + Mky * (K_B * (R * ‖w‖ ^ l)) +
              (K_B + K_Bg) * ‖w‖ ^ l + (K_B + K_Bg) * ‖w‖ ^ l := by linarith only [ht1, ht2, ht3, ha, hb, hA1xb, hA2yb]
          _ = ((Mkx + Mky) * K_B * R + 2 * (K_B + K_Bg)) * ‖w‖ ^ l := by ring
      calc _ ≤ (((Mkx + Mky) * K_B * R + 2 * (K_B + K_Bg)) * ‖w‖ ^ l) * (Ku * ‖w‖ ^ m) :=
            mul_le_mul hcoef_bd (hO_u w hw) (abs_nonneg _) (by positivity)
        _ = ((Mkx + Mky) * K_B * R + 2 * (K_B + K_Bg)) * Ku * ‖w‖ ^ (l + m) := by rw [pow_add]; ring
        _ ≤ _ := by have := mul_le_mul_of_nonneg_left hpow_lm (by positivity : 0 ≤ ((Mkx + Mky) * K_B * R + 2 * (K_B + K_Bg)) * Ku); linarith only [this]
    have h4' : |(s (z₀ + w) / (2 * k (z₀ + w)) * (q (z₀ + w) - ‖U.1 (z₀ + w)‖ ^ 2) - (U.2.1 (z₀ + w) ^ 2 + U.2.2 (z₀ + w) ^ 2)) * v (z₀ + w)| ≤
        Mc * Kv * R * ‖w‖ ^ (p - 1) := by
      rw [abs_mul]
      calc _ ≤ Mc * (Kv * ‖w‖ ^ p) := mul_le_mul (hMc _ hmem) (hO_v w hw) (abs_nonneg _) hMc_nn
        _ ≤ Mc * (Kv * (R * ‖w‖ ^ (p - 1))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_p hKv) hMc_nn
        _ = _ := by ring
    have ht1 := abs_add_le (dx k (z₀ + w) / k (z₀ + w) * dx v (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy v (z₀ + w) -
      2 * (U.2.1 (z₀ + w) * dx u (z₀ + w) + U.2.2 (z₀ + w) * dy u (z₀ + w)) -
      ((dx k (z₀ + w) * U.2.1 (z₀ + w) + dy k (z₀ + w) * U.2.2 (z₀ + w)) / k (z₀ + w) + dx U.2.1 (z₀ + w) + dy U.2.2 (z₀ + w)) * u (z₀ + w))
      ((s (z₀ + w) / (2 * k (z₀ + w)) * (q (z₀ + w) - ‖U.1 (z₀ + w)‖ ^ 2) - (U.2.1 (z₀ + w) ^ 2 + U.2.2 (z₀ + w) ^ 2)) * v (z₀ + w))
    have ht2 := abs_sub (dx k (z₀ + w) / k (z₀ + w) * dx v (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy v (z₀ + w) -
      2 * (U.2.1 (z₀ + w) * dx u (z₀ + w) + U.2.2 (z₀ + w) * dy u (z₀ + w)))
      (((dx k (z₀ + w) * U.2.1 (z₀ + w) + dy k (z₀ + w) * U.2.2 (z₀ + w)) / k (z₀ + w) + dx U.2.1 (z₀ + w) + dy U.2.2 (z₀ + w)) * u (z₀ + w))
    have ht3 := abs_sub (dx k (z₀ + w) / k (z₀ + w) * dx v (z₀ + w) + dy k (z₀ + w) / k (z₀ + w) * dy v (z₀ + w))
      (2 * (U.2.1 (z₀ + w) * dx u (z₀ + w) + U.2.2 (z₀ + w) * dy u (z₀ + w)))
    dsimp [K_lv]; linarith only [ht1, ht2, ht3, h1', h2', h3', h4']
  -- Step 4: `harmonic_leading_complex` for `v` + `trig_cross_sign_change` gives `b(z₀ + r e^{i θ*}) < 0`!
  obtain ⟨v_c, hvc⟩ := harmonic_leading_complex hv hv_van hlap_v
  have hvc_ne : v_c ≠ 0 := fun h0 => by
    obtain ⟨i₀, j₀, hij₀, hne₀⟩ := hv_nvan
    have hdv0 : ∀ w : ℂ, dirPow p v w z₀ = 0 := fun w => by
      have := hvc w; rw [h0, zero_mul, Complex.zero_re] at this
      exact (div_eq_zero_iff.mp this).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p))
    let P : Polynomial ℝ := ∑ i ∈ Finset.range (p + 1), Polynomial.monomial i ((Nat.choose p i : ℝ) * dxy i (p - i) v z₀)
    have hP0 : P = 0 := Polynomial.funext fun x => by
      dsimp only [P]
      rw [show Polynomial.eval x _ = ∑ i ∈ Finset.range (p + 1), Polynomial.eval x _ from map_sum (Polynomial.evalRingHom x) _ _, Polynomial.eval_zero]
      have heq' := hdv0 ⟨x, 1⟩; dsimp [dirPow] at heq'
      simpa [Polynomial.eval_monomial, mul_assoc, mul_left_comm, mul_comm] using heq'
    have hc0 : P.coeff i₀ = 0 := by rw [hP0, Polynomial.coeff_zero]
    rw [show P.coeff i₀ = ∑ i ∈ Finset.range (p + 1), _ from map_sum (Polynomial.lcoeff ℝ i₀) _ _,
        Finset.sum_eq_single i₀] at hc0
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply] at hc0
      exact hne₀ (by simpa [show p - i₀ = j₀ by omega] using (mul_eq_zero.mp hc0).resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))
    · intro i _ hij; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hij]
    · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh
  let c' : ℝ := ‖v_c‖
  let φ₁ : ℝ := Complex.arg v_c
  have hc'_pos : 0 < c' := norm_pos_iff.mpr hvc_ne
  have hvc_eq : v_c = (c' : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)) := by
    have := Complex.norm_mul_exp_arg_mul_I v_c
    rw [mul_comm Complex.I]; exact this.symm
  obtain ⟨θ_s, hW_neg⟩ := trig_cross_sign_change hm hm_lt_p φ₀ φ₁
  let W_val : ℝ := -(m : ℝ) * Real.cos ((p : ℝ) * θ_s + φ₁) * Real.sin ((m : ℝ) * θ_s + φ₀) +
    (p : ℝ) * Real.cos ((m : ℝ) * θ_s + φ₀) * Real.sin ((p : ℝ) * θ_s + φ₁)
  -- Along the ray `w(t) = t * r * e^{i θ_s}`, `w · ∇b = k₀ * c * c' * W_val * ‖w‖^{m+p} + O(‖w‖^{m+p+1}) < 0`!
  let u_c : ℂ := (c : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))
  let e_s : ℂ := Complex.exp (Complex.I * (θ_s : ℂ))
  have hes_n : ‖e_s‖ = 1 := by dsimp [e_s]; rw [Complex.norm_exp]; simp
  obtain ⟨Kru, hKru, hru⟩ := taylor_leading_bound m hu z₀ hR hvan_u
  obtain ⟨Krv, hKrv, hrv⟩ := taylor_leading_bound p hv z₀ hR (dirPow_van_all hv_van)
  obtain ⟨hdux_van, hduy_van⟩ := dxy_van_shift hu fun i j hij => (hvan i j hij).1
  obtain ⟨Krux, hKrux, hrux⟩ := taylor_leading_bound (m - 1) (contDiff_dx hu) z₀ hR hdux_van
  obtain ⟨Kruy, hKruy, hruy⟩ := taylor_leading_bound (m - 1) (contDiff_dy hu) z₀ hR hduy_van
  obtain ⟨Krvx, hKrvx, hrvx⟩ := taylor_leading_bound (p - 1) (contDiff_dx hv) z₀ hR hdvx_v
  obtain ⟨Krvy, hKrvy, hrvy⟩ := taylor_leading_bound (p - 1) (contDiff_dy hv) z₀ hR hdvy_v
  obtain ⟨Mk0, hMk0⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hc.1.continuous.continuousOn
  let M_k : ℝ := max Mk0 0
  have hMk_nn : 0 ≤ M_k := le_max_right _ _
  have hpolar_u : ∀ s : ℝ, (u_c * (e_s * (s : ℂ)) ^ m).re = c * s ^ m * Real.cos ((m : ℝ) * θ_s + φ₀) := fun s => by
    have he : u_c * (e_s * (s : ℂ)) ^ m = ((c * s ^ m : ℝ) : ℂ) * Complex.exp ((((m : ℝ) * θ_s + φ₀ : ℝ) : ℂ) * Complex.I) := by
      dsimp [u_c, e_s]; rw [mul_pow, ← Complex.exp_nat_mul]
      have : Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp ((m : ℂ) * (Complex.I * (θ_s : ℂ))) =
          Complex.exp ((((m : ℝ) * θ_s + φ₀ : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [show ((c * s ^ m : ℝ) : ℂ) = (c : ℂ) * (s : ℂ) ^ m by push_cast; rfl, ← this]; ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hpolar_v : ∀ s : ℝ, (v_c * (e_s * (s : ℂ)) ^ p).re = c' * s ^ p * Real.cos ((p : ℝ) * θ_s + φ₁) := fun s => by
    have he : v_c * (e_s * (s : ℂ)) ^ p = ((c' * s ^ p : ℝ) : ℂ) * Complex.exp ((((p : ℝ) * θ_s + φ₁ : ℝ) : ℂ) * Complex.I) := by
      rw [hvc_eq]; dsimp [e_s]; rw [mul_pow, ← Complex.exp_nat_mul]
      have : Complex.exp (Complex.I * (φ₁ : ℂ)) * Complex.exp ((p : ℂ) * (Complex.I * (θ_s : ℂ))) =
          Complex.exp ((((p : ℝ) * θ_s + φ₁ : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [show ((c' * s ^ p : ℝ) : ℂ) = (c' : ℂ) * (s : ℂ) ^ p by push_cast; rfl, ← this]; ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.exp_ofReal_mul_I_re]
  have hpolar_du : ∀ s : ℝ, (m : ℝ) * (u_c * Complex.I * (e_s * (s : ℂ)) ^ m).re =
      -(m : ℝ) * c * s ^ m * Real.sin ((m : ℝ) * θ_s + φ₀) := fun s => by
    have he : u_c * Complex.I * (e_s * (s : ℂ)) ^ m =
        ((c * s ^ m : ℝ) : ℂ) * (Complex.exp ((((m : ℝ) * θ_s + φ₀ : ℝ) : ℂ) * Complex.I) * Complex.I) := by
      dsimp [u_c, e_s]; rw [mul_pow, ← Complex.exp_nat_mul]
      have : Complex.exp (Complex.I * (φ₀ : ℂ)) * Complex.exp ((m : ℂ) * (Complex.I * (θ_s : ℂ))) =
          Complex.exp ((((m : ℝ) * θ_s + φ₀ : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [show ((c * s ^ m : ℝ) : ℂ) = (c : ℂ) * (s : ℂ) ^ m by push_cast; rfl, ← this]; ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub, mul_one, Complex.exp_ofReal_mul_I_im]; ring
  have hpolar_dv : ∀ s : ℝ, (p : ℝ) * (v_c * Complex.I * (e_s * (s : ℂ)) ^ p).re =
      -(p : ℝ) * c' * s ^ p * Real.sin ((p : ℝ) * θ_s + φ₁) := fun s => by
    have he : v_c * Complex.I * (e_s * (s : ℂ)) ^ p =
        ((c' * s ^ p : ℝ) : ℂ) * (Complex.exp ((((p : ℝ) * θ_s + φ₁ : ℝ) : ℂ) * Complex.I) * Complex.I) := by
      rw [hvc_eq]; dsimp [e_s]; rw [mul_pow, ← Complex.exp_nat_mul]
      have : Complex.exp (Complex.I * (φ₁ : ℂ)) * Complex.exp ((p : ℂ) * (Complex.I * (θ_s : ℂ))) =
          Complex.exp ((((p : ℝ) * θ_s + φ₁ : ℝ) : ℂ) * Complex.I) := by rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [show ((c' * s ^ p : ℝ) : ℂ) = (c' : ℂ) * (s : ℂ) ^ p by push_cast; rfl, ← this]; ring
    rw [he, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.mul_re, Complex.I_re, Complex.I_im, mul_zero, zero_sub, mul_one, Complex.exp_ofReal_mul_I_im]; ring
  have hW_err := equal_mod_ray_err hΩ hc hH hU hel hA1_rad hA2_rad hm hm_lt_p hmp_le_l
    hc_pos hc'_pos hR hKB_nn hKu hKv hKru hKrv hKrux hKruy hKrvx hKrvy hMk_nn hcl_sub
    huc (fun w => by rw [← hvc_eq]; exact hvc w) hI_bd hO_u hO_v hru hrv hrux hruy hrvx hrvy
    (fun x hx => (by simpa [Real.norm_eq_abs] using hMk0 x hx : |k x| ≤ Mk0).trans (le_max_left _ _))
    hpolar_u (fun s => by rw [← hvc_eq]; exact hpolar_v s) hpolar_du (fun s => by rw [← hvc_eq]; exact hpolar_dv s)
  obtain ⟨K_w, hKw_nn, hKw⟩ := hW_err
  have hk0_pos : 0 < k z₀ := (hc.2.2.2.2.2 z₀ (subset_closure hz₀)).1
  obtain ⟨r₁, hr₁_pos, hr₁_k⟩ := Metric.continuousAt_iff.mp (hc.1.continuous.continuousAt (x := z₀)) (k z₀ / 2) (half_pos hk0_pos)
  have hneg_c : 0 < k z₀ / 2 * (c * c' * (-W_val)) := mul_pos (half_pos hk0_pos) (mul_pos (mul_pos hc_pos hc'_pos) (by linarith only [hW_neg]))
  let r : ℝ := min (min R (r₁ / 2)) ((k z₀ / 2 * (c * c' * (-W_val))) / (2 * (K_w + 1)))
  have hr_pos : 0 < r := lt_min (lt_min hR (half_pos hr₁_pos)) (by positivity)
  have hr_le_R : r ≤ R := (min_le_left _ _).trans (min_le_left _ _)
  have hr_lt_r1 : r < r₁ := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (half_lt_self hr₁_pos)
  have hKw_r : K_w * r < k z₀ / 2 * (c * c' * (-W_val)) := by
    have hle : r ≤ (k z₀ / 2 * (c * c' * (-W_val))) / (2 * (K_w + 1)) := min_le_right _ _
    calc K_w * r < (K_w + 1) * r := mul_lt_mul_of_pos_right (by linarith only []) hr_pos
      _ ≤ (K_w + 1) * ((k z₀ / 2 * (c * c' * (-W_val))) / (2 * (K_w + 1))) := mul_le_mul_of_nonneg_left hle (by positivity)
      _ = _ / 2 := by field_simp [(by positivity : K_w + 1 ≠ 0)]
      _ < _ := half_lt_self hneg_c
  let w₀ : ℂ := e_s * (r : ℂ)
  have hder_neg : ∀ t ∈ Set.Ioc (0 : ℝ) 1, deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t < 0 := fun t ht => by
    let s : ℝ := t * r
    have hs_pos : 0 < s := mul_pos ht.1 hr_pos
    have hs_le_r : s ≤ r := mul_le_of_le_one_left hr_pos.le ht.2
    have hw_eq : (t : ℂ) * w₀ = e_s * (s : ℂ) := by dsimp [w₀, s]; push_cast; ring
    have hdir := dir_deriv_line hb_cd z₀ w₀ t
    have hdp1 : dirPow 1 b w₀ (z₀ + (t : ℂ) * w₀) = w₀.re * dx b (z₀ + (t : ℂ) * w₀) + w₀.im * dy b (z₀ + (t : ℂ) * w₀) := by
      dsimp [dirPow]; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [dxy]; ring
    rw [hdir.deriv]
    have hmul_t : t * (w₀.re * dx b (z₀ + (t : ℂ) * w₀) + w₀.im * dy b (z₀ + (t : ℂ) * w₀)) =
        (e_s * (s : ℂ)).re * dx b (z₀ + e_s * (s : ℂ)) + (e_s * (s : ℂ)).im * dy b (z₀ + e_s * (s : ℂ)) := by
      rw [← hw_eq]; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
    have herr := (abs_le.mp (hKw s hs_pos (hs_le_r.trans hr_le_R))).2
    have hk_lo : k z₀ / 2 ≤ k (z₀ + e_s * (s : ℂ)) := by
      have hd : |k (z₀ + e_s * (s : ℂ)) - k z₀| < k z₀ / 2 := by
        simpa [Real.dist_eq] using hr₁_k (by
          rw [dist_eq_norm, add_sub_cancel_left, norm_mul, hes_n, one_mul, Complex.norm_real, Real.norm_of_nonneg hs_pos.le]
          exact lt_of_le_of_lt hs_le_r hr_lt_r1)
      linarith only [(abs_lt.mp hd).1]
    have hneg_w : (e_s * (s : ℂ)).re * dx b (z₀ + e_s * (s : ℂ)) + (e_s * (s : ℂ)).im * dy b (z₀ + e_s * (s : ℂ)) < 0 := by
      have hmain : k (z₀ + e_s * (s : ℂ)) * (c * c' * W_val * s ^ (m + p)) ≤
          -(k z₀ / 2 * (c * c' * (-W_val))) * s ^ (m + p) := by
        have hpos_f : 0 ≤ c * c' * (-W_val) * s ^ (m + p) := by
          have hWn : 0 ≤ -W_val := by linarith only [hW_neg]
          positivity
        nlinarith only [hk_lo, hpos_f]
      have hrem_lt : K_w * s ^ (m + p + 1) < (k z₀ / 2 * (c * c' * (-W_val))) * s ^ (m + p) := by
        rw [pow_succ']
        calc K_w * (s * s ^ (m + p)) = (K_w * s) * s ^ (m + p) := by ring
          _ ≤ (K_w * r) * s ^ (m + p) := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hs_le_r hKw_nn) (by positivity)
          _ < _ := mul_lt_mul_of_pos_right hKw_r (pow_pos hs_pos _)
      linarith only [herr, hmain, hrem_lt]
    rw [← hmul_t] at hneg_w
    exact (mul_neg_iff.mp hneg_w).resolve_right (fun h => by linarith only [h.1, ht.1]) |>.2
  have hmem_end : z₀ + w₀ ∈ Ω := hcl_sub (by
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]; dsimp [w₀]
    rw [norm_mul, hes_n, one_mul, Complex.norm_real, Real.norm_of_nonneg hr_pos.le]; exact hr_le_R)
  have hftc : b (z₀ + w₀) - b z₀ = ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t := by
    have hdp1_w : ∀ z : ℂ, dirPow 1 b w₀ z = w₀.re * dx b z + w₀.im * dy b z := fun z => by
      dsimp [dirPow]; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [dxy]; ring
    have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) (dirPow 1 b w₀ (z₀ + (t : ℂ) * w₀)) t :=
      fun t _ => by rw [hdp1_w]; exact dir_deriv_line hb_cd z₀ w₀ t
    have hdeq : ∀ t : ℝ, deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t = dirPow 1 b w₀ (z₀ + (t : ℂ) * w₀) :=
      fun t => by rw [hdp1_w]; exact (dir_deriv_line hb_cd z₀ w₀ t).deriv
    simp_rw [hdeq]
    have hc_d : Continuous (fun t : ℝ => dirPow 1 b w₀ (z₀ + (t : ℂ) * w₀)) :=
      (contDiff_dirPow 1 hb_cd w₀).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    simpa using (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_d.intervalIntegrable 0 1)).symm
  have hint_neg : ∫ t in (0 : ℝ)..1, deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t < 0 := by
    have hdp1_w : ∀ z : ℂ, dirPow 1 b w₀ z = w₀.re * dx b z + w₀.im * dy b z := fun z => by
      dsimp [dirPow]; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [dxy]; ring
    have hcont_d : Continuous (fun t : ℝ => deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t) := by
      have heq_d : (fun t : ℝ => deriv (fun s : ℝ => b (z₀ + (s : ℂ) * w₀)) t) =
          fun t : ℝ => dirPow 1 b w₀ (z₀ + (t : ℂ) * w₀) := funext fun t => by
        rw [hdp1_w]; exact (dir_deriv_line hb_cd z₀ w₀ t).deriv
      rw [heq_d]
      exact (contDiff_dirPow 1 hb_cd w₀).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
    have hlt_int := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      zero_lt_one hcont_d.continuousOn continuousOn_const
      (fun t ht => by
        by_cases ht0 : t = 0
        · subst ht0
          exact (isClosed_le hcont_d continuous_const).closure_subset_iff.mpr
            (fun s (hs : s ∈ Set.Ioc (0 : ℝ) 1) => (hder_neg s hs).le)
            (by rw [closure_Ioc zero_ne_one]; exact ⟨le_rfl, zero_le_one⟩)
        · exact (hder_neg t ⟨ht.1, ht.2.elim le_of_lt le_of_eq⟩).le)
      ⟨1 / 2, ⟨by norm_num, by norm_num⟩, hder_neg (1 / 2) ⟨by norm_num, by norm_num⟩⟩
    simpa using hlt_int
  linarith only [hftc, hint_neg, hb₀, hb_nn _ hmem_end]


private lemma equal_mod_l_ge_2m {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    {z₀ : ℂ} (hb₀ : a z₀ * B U z₀ = 0)
    (hA1_rad : ∀ z, U.2.1 z = -(z - z₀).im * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀)))
    (hA2_rad : ∀ z, U.2.2 z = (z - z₀).re * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀)))
    {m l : ℕ} (hm : 1 ≤ m) (hl_ge1 : 1 ≤ l)
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j (fun z => (U.1 z).re) z₀ = 0 ∧ dxy i j (fun z => (U.1 z).im) z₀ = 0)
    (hb_van : ∀ i j : ℕ, i + j < l → dxy i j (fun z => a z * B U z) z₀ = 0)
    (hb_nvan : ∃ i j : ℕ, i + j = l ∧ dxy i j (fun z => a z * B U z) z₀ ≠ 0)
    {R K_B Ku Kux Kuy : ℝ} (hR : 0 < R) (hKB_nn : 0 ≤ K_B) (hKu : 0 ≤ Ku) (hKux : 0 ≤ Kux) (hKuy : 0 ≤ Kuy)
    (hcl_sub : Metric.closedBall z₀ R ⊆ Ω)
    (hI_bd : ∀ w : ℂ, ‖w‖ ≤ R → |∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * w)| ≤ K_B * ‖w‖ ^ l)
    (hO_u : ∀ w : ℂ, ‖w‖ ≤ R → |(U.1 (z₀ + w)).re| ≤ Ku * ‖w‖ ^ m)
    (hO_ux : ∀ w : ℂ, ‖w‖ ≤ R → |dx (fun z => (U.1 z).re) (z₀ + w)| ≤ Kux * ‖w‖ ^ (m - 1))
    (hO_uy : ∀ w : ℂ, ‖w‖ ≤ R → |dy (fun z => (U.1 z).re) (z₀ + w)| ≤ Kuy * ‖w‖ ^ (m - 1)) :
    2 * m ≤ l := by
  let u : ℂ → ℝ := fun z => (U.1 z).re
  let v : ℂ → ℝ := fun z => (U.1 z).im
  let b : ℂ → ℝ := fun z => a z * B U z
  let Irad : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀))
  have hv := contDiff_im hU.1
  have hb_cd : ContDiff ℝ smTop b := hc.2.1.mul (contDiff_B hU)
  have hvan_v : ∀ k < m, ∀ w : ℂ, dirPow k v w z₀ = 0 := dirPow_van_all fun i j hij => (hvan i j hij).2
  have hdp1_eq : ∀ (w z : ℂ), dirPow 1 b w z = w.re * dx b z + w.im * dy b z := fun w z => by
    dsimp [dirPow]; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [dxy]; ring
  have hI_bd' : ∀ w : ℂ, ‖w‖ ≤ R → |Irad (z₀ + w)| ≤ K_B * ‖w‖ ^ l := fun w hw => by
    dsimp [Irad]; simp only [add_sub_cancel_left]; exact hI_bd w hw
  by_contra hlt2; push Not at hlt2
  obtain ⟨Mk0, hMk0⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hc.1.continuous.continuousOn
  let M_k : ℝ := max Mk0 0
  have hMk_nn : 0 ≤ M_k := le_max_right _ _
  obtain ⟨Kv0, hKv0, hO_v0⟩ := taylor_big_O m hv z₀ hR hvan_v
  obtain ⟨hdvx0, hdvy0⟩ := dxy_van_shift hv fun i j hij => (hvan i j hij).2
  obtain ⟨Kvx0, hKvx0, hO_vx0⟩ := taylor_big_O (m - 1) (contDiff_dx hv) z₀ hR hdvx0
  obtain ⟨Kvy0, hKvy0, hO_vy0⟩ := taylor_big_O (m - 1) (contDiff_dy hv) z₀ hR hdvy0
  let K_b2 : ℝ := M_k * ((Kv0 * (Kux + Kuy) + Ku * (Kvx0 + Kvy0)) + (Ku ^ 2 + Kv0 ^ 2) * K_B * R ^ (l + 2))
  have hrb : ∀ w : ℂ, ‖w‖ ≤ R → |w.re * dx b (z₀ + w) + w.im * dy b (z₀ + w)| ≤ K_b2 * ‖w‖ ^ (2 * m) := fun w hw => by
    have hmem : z₀ + w ∈ Metric.closedBall z₀ R := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have hid := b_radial_deriv_id hΩ hc hH hU hel hA1_rad hA2_rad (hcl_sub hmem)
    dsimp only at hid
    rw [add_sub_cancel_left] at hid
    let Ival : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * w)
    have hIval : |Ival| ≤ K_B * ‖w‖ ^ l := hI_bd w hw
    have hgoal_eq : w.re * dx b (z₀ + w) + w.im * dy b (z₀ + w) =
        k (z₀ + w) * (v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
          u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w))) +
        k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival := hid
    rw [hgoal_eq]
    have hkr : |k (z₀ + w)| ≤ M_k := (by simpa [Real.norm_eq_abs] using hMk0 (z₀ + w) hmem : |k (z₀ + w)| ≤ Mk0).trans (le_max_left _ _)
    have hpm : ‖w‖ * ‖w‖ ^ (m - 1) = ‖w‖ ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
    have hdu' : |w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)| ≤ (Kuy + Kux) * ‖w‖ ^ m := by
      calc _ ≤ |w.re| * |dy u (z₀ + w)| + |w.im| * |dx u (z₀ + w)| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖w‖ * (Kuy * ‖w‖ ^ (m - 1)) + ‖w‖ * (Kux * ‖w‖ ^ (m - 1)) := add_le_add (mul_le_mul (Complex.abs_re_le_norm w) (hO_uy w hw) (abs_nonneg _) (norm_nonneg w))
              (mul_le_mul (Complex.abs_im_le_norm w) (hO_ux w hw) (abs_nonneg _) (norm_nonneg w))
        _ = _ := by rw [← hpm]; ring
    have hdv' : |w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w)| ≤ (Kvy0 + Kvx0) * ‖w‖ ^ m := by
      calc _ ≤ |w.re| * |dy v (z₀ + w)| + |w.im| * |dx v (z₀ + w)| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
        _ ≤ ‖w‖ * (Kvy0 * ‖w‖ ^ (m - 1)) + ‖w‖ * (Kvx0 * ‖w‖ ^ (m - 1)) := add_le_add (mul_le_mul (Complex.abs_re_le_norm w) (hO_vy0 w hw) (abs_nonneg _) (norm_nonneg w))
              (mul_le_mul (Complex.abs_im_le_norm w) (hO_vx0 w hw) (abs_nonneg _) (norm_nonneg w))
        _ = _ := by rw [← hpm]; ring
    have hcr' : |v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
        u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w))| ≤ (Kv0 * (Kux + Kuy) + Ku * (Kvx0 + Kvy0)) * ‖w‖ ^ (2 * m) := by
      have ht := abs_sub (v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)))
        (u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w)))
      simp only [abs_mul] at ht
      have h1 := mul_le_mul (hO_v0 w hw) hdu' (abs_nonneg _) (by positivity)
      have h2 := mul_le_mul (hO_u w hw) hdv' (abs_nonneg _) (by positivity)
      rw [show 2 * m = m + m by omega, pow_add]; linarith only [ht, h1, h2]
    have hP2' : ‖U.1 (z₀ + w)‖ ^ 2 ≤ (Ku ^ 2 + Kv0 ^ 2) * ‖w‖ ^ (2 * m) := by
      have hns : ‖U.1 (z₀ + w)‖ ^ 2 = u (z₀ + w) ^ 2 + v (z₀ + w) ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [u, v]; ring
      rw [hns]
      have hu_nn : 0 ≤ Ku * ‖w‖ ^ m := mul_nonneg hKu (pow_nonneg (norm_nonneg w) m)
      have hv_nn : 0 ≤ Kv0 * ‖w‖ ^ m := mul_nonneg hKv0 (pow_nonneg (norm_nonneg w) m)
      have h1 : u (z₀ + w) ^ 2 ≤ Ku ^ 2 * ‖w‖ ^ (2 * m) := by
        have hs := mul_self_le_mul_self (abs_nonneg (u (z₀ + w))) (hO_u w hw)
        calc u (z₀ + w) ^ 2 = |u (z₀ + w)| * |u (z₀ + w)| := by rw [← sq, sq_abs]
          _ ≤ (Ku * ‖w‖ ^ m) * (Ku * ‖w‖ ^ m) := hs
          _ = Ku ^ 2 * ‖w‖ ^ (2 * m) := by rw [← sq, mul_pow, ← pow_mul, mul_comm m 2]
      have h2 : v (z₀ + w) ^ 2 ≤ Kv0 ^ 2 * ‖w‖ ^ (2 * m) := by
        have hs := mul_self_le_mul_self (abs_nonneg (v (z₀ + w))) (hO_v0 w hw)
        calc v (z₀ + w) ^ 2 = |v (z₀ + w)| * |v (z₀ + w)| := by rw [← sq, sq_abs]
          _ ≤ (Kv0 * ‖w‖ ^ m) * (Kv0 * ‖w‖ ^ m) := hs
          _ = Kv0 ^ 2 * ‖w‖ ^ (2 * m) := by rw [← sq, mul_pow, ← pow_mul, mul_comm m 2]
      linarith only [h1, h2]
    have hBt' : |k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival| ≤
        M_k * ((Ku ^ 2 + Kv0 ^ 2) * K_B * R ^ (l + 2)) * ‖w‖ ^ (2 * m) := by
      have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [hw2, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖U.1 (z₀ + w)‖), abs_of_nonneg (sq_nonneg ‖w‖)]
      have hpb : ‖w‖ ^ 2 * ‖w‖ ^ l ≤ R ^ (l + 2) := by
        rw [← pow_add, add_comm 2 l]; exact pow_le_pow_left₀ (norm_nonneg w) hw _
      have hstep := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hpb (by positivity : 0 ≤ M_k * (Ku ^ 2 + Kv0 ^ 2) * K_B))
        (pow_nonneg (norm_nonneg w) (2 * m))
      calc |k (z₀ + w)| * ‖U.1 (z₀ + w)‖ ^ 2 * ‖w‖ ^ 2 * |Ival|
          ≤ M_k * ((Ku ^ 2 + Kv0 ^ 2) * ‖w‖ ^ (2 * m)) * ‖w‖ ^ 2 * (K_B * ‖w‖ ^ l) :=
            mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hkr hP2' (sq_nonneg _) hMk_nn) (sq_nonneg _)) hIval (abs_nonneg Ival) (by positivity)
        _ = M_k * (Ku ^ 2 + Kv0 ^ 2) * K_B * (‖w‖ ^ 2 * ‖w‖ ^ l) * ‖w‖ ^ (2 * m) := by ring
        _ ≤ M_k * (Ku ^ 2 + Kv0 ^ 2) * K_B * R ^ (l + 2) * ‖w‖ ^ (2 * m) := hstep
        _ = M_k * ((Ku ^ 2 + Kv0 ^ 2) * K_B * R ^ (l + 2)) * ‖w‖ ^ (2 * m) := by ring
    have ht := abs_add_le
      (k (z₀ + w) * (v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
        u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w))))
      (k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival)
    rw [abs_mul] at ht
    have hterm1 := mul_le_mul hkr hcr' (abs_nonneg _) hMk_nn
    calc |k (z₀ + w) * (v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
          u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w))) +
          k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival|
        ≤ M_k * ((Kv0 * (Kux + Kuy) + Ku * (Kvx0 + Kvy0)) * ‖w‖ ^ (2 * m)) +
          M_k * ((Ku ^ 2 + Kv0 ^ 2) * K_B * R ^ (l + 2)) * ‖w‖ ^ (2 * m) := by linarith only [ht, hterm1, hBt']
      _ = K_b2 * ‖w‖ ^ (2 * m) := by dsimp [K_b2]; ring
  have hb_big2 : ∀ w : ℂ, ‖w‖ ≤ R → |b (z₀ + w)| ≤ K_b2 * ‖w‖ ^ (2 * m) := fun w hw => by
    have hftc : b (z₀ + w) = ∫ t in (0 : ℝ)..1, dirPow 1 b w (z₀ + (t : ℂ) * w) := by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => b (z₀ + (s : ℂ) * w)) (dirPow 1 b w (z₀ + (t : ℂ) * w)) t :=
        fun t _ => by rw [hdp1_eq]; exact dir_deriv_line hb_cd z₀ w t
      have hc_d : Continuous (fun t : ℝ => dirPow 1 b w (z₀ + (t : ℂ) * w)) :=
        (contDiff_dirPow 1 hb_cd w).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
      have hi := (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_d.intervalIntegrable 0 1)).symm
      have hb_z : b z₀ = 0 := hb₀
      simpa [hb_z] using hi
    rw [hftc, intervalIntegral.integral_of_le zero_le_one]
    have h1 := abs_integral_le_integral_abs (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (f := fun t : ℝ => dirPow 1 b w (z₀ + (t : ℂ) * w))
    have h2 : ∫ t in Set.Ioc (0 : ℝ) 1, |dirPow 1 b w (z₀ + (t : ℂ) * w)| ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, K_b2 * ‖w‖ ^ (2 * m) :=
      setIntegral_mono_on
        (((contDiff_dirPow 1 hb_cd w).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => by
          have htw : ‖(t : ℂ) * w‖ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          have hsc : t * dirPow 1 b w (z₀ + (t : ℂ) * w) =
              ((t : ℂ) * w).re * dx b (z₀ + (t : ℂ) * w) + ((t : ℂ) * w).im * dy b (z₀ + (t : ℂ) * w) := by
            rw [hdp1_eq]; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
          have hbd := hrb ((t : ℂ) * w) (by rw [htw]; exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw)
          rw [← hsc, abs_mul, abs_of_pos ht.1, htw, mul_pow] at hbd
          have htp : t ^ (2 * m) = t * t ^ (2 * m - 1) := by conv_lhs => rw [show 2 * m = (2 * m - 1) + 1 by omega, pow_succ']
          rw [htp, show K_b2 * (t * t ^ (2 * m - 1) * ‖w‖ ^ (2 * m)) = t * (K_b2 * t ^ (2 * m - 1) * ‖w‖ ^ (2 * m)) by ring] at hbd
          have hcancel : |dirPow 1 b w (z₀ + (t : ℂ) * w)| ≤ K_b2 * t ^ (2 * m - 1) * ‖w‖ ^ (2 * m) :=
            (mul_le_mul_iff_right₀ ht.1).mp hbd
          have ht1 : t ^ (2 * m - 1) ≤ 1 := pow_le_one₀ ht.1.le ht.2
          exact hcancel.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ht1) (pow_nonneg (norm_nonneg w) (2 * m)))
    simpa [Real.volume_Ioc] using h1.trans h2
  obtain ⟨Klb2, hKlb2, hlb2⟩ := taylor_leading_bound l hb_cd z₀ hR (dirPow_van_all hb_van)
  have hdp0 : ∀ w : ℂ, dirPow l b w z₀ = 0 := fun w => by
    by_contra hne
    have hw_ne : w ≠ 0 := fun h0 => by
      subst h0; exact hne (Finset.sum_eq_zero fun j _ => by by_cases hj0 : j = 0; subst hj0; simp [show l ≠ 0 by omega]; simp [hj0])
    let t₀ : ℝ := min (R / (2 * ‖w‖)) (min 1 (|dirPow l b w z₀ / (Nat.factorial l : ℝ)| / (2 * (K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1) + 1))))
    have hwp : 0 < ‖w‖ := norm_pos_iff.mpr hw_ne
    have hap : 0 < |dirPow l b w z₀ / (Nat.factorial l : ℝ)| := abs_pos.mpr (div_ne_zero hne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)))
    have ht₀_pos : 0 < t₀ := lt_min (by positivity) (lt_min one_pos (by positivity))
    have ht₀_le1 : t₀ ≤ 1 := (min_le_right _ _).trans (min_le_left _ _)
    have htw_le : ‖(t₀ : ℂ) * w‖ ≤ R := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
      calc t₀ * ‖w‖ ≤ R / (2 * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right (min_le_left _ _) hwp.le
        _ = R / 2 := by field_simp [hwp.ne']
        _ ≤ R := by linarith only [hR]
    have h1 := hb_big2 ((t₀ : ℂ) * w) htw_le
    have h2 := hlb2 ((t₀ : ℂ) * w) htw_le
    rw [dirPow_homog l b t₀ w z₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le] at h2
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le] at h1
    have ht_pow : t₀ ^ (2 * m) ≤ t₀ ^ (l + 1) := pow_le_pow_of_le_one ht₀_pos.le ht₀_le1 (by omega)
    have htri : t₀ ^ l * |dirPow l b w z₀ / (Nat.factorial l : ℝ)| ≤ (K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1)) * t₀ ^ (l + 1) := by
      have h3 := abs_sub_abs_le_abs_sub (t₀ ^ l * (dirPow l b w z₀ / (Nat.factorial l : ℝ))) (b (z₀ + (t₀ : ℂ) * w))
      rw [abs_sub_comm, abs_mul, abs_of_pos (pow_pos ht₀_pos l)] at h3
      rw [show t₀ ^ l * dirPow l b w z₀ / (Nat.factorial l : ℝ) = t₀ ^ l * (dirPow l b w z₀ / (Nat.factorial l : ℝ)) by ring] at h2
      rw [mul_pow] at h1 h2
      have h1' : K_b2 * (t₀ ^ (2 * m) * ‖w‖ ^ (2 * m)) ≤ K_b2 * ‖w‖ ^ (2 * m) * t₀ ^ (l + 1) := by
        have hs := mul_le_mul_of_nonneg_left ht_pow (mul_nonneg (by positivity : 0 ≤ K_b2) (pow_nonneg hwp.le (2 * m)))
        linarith only [hs]
      linarith only [h3, h1, h2, h1']
    rw [pow_succ' t₀ l] at htri
    have hcanc : |dirPow l b w z₀ / (Nat.factorial l : ℝ)| ≤ (K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1)) * t₀ :=
      (mul_le_mul_iff_right₀ (pow_pos ht₀_pos l)).mp (by linarith only [htri])
    have hle2 : t₀ ≤ |dirPow l b w z₀ / (Nat.factorial l : ℝ)| / (2 * (K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1) + 1)) :=
      (min_le_right _ _).trans (min_le_right _ _)
    have hlt2 : (K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1)) * t₀ < |dirPow l b w z₀ / (Nat.factorial l : ℝ)| := by
      have hsum_nn : 0 ≤ K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1) + 1 := by positivity
      calc (K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1)) * t₀
          < (K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1) + 1) * t₀ :=
            mul_lt_mul_of_pos_right (lt_add_one _) ht₀_pos
        _ ≤ (K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1) + 1) *
            (|dirPow l b w z₀ / (Nat.factorial l : ℝ)| / (2 * (K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1) + 1))) :=
            mul_le_mul_of_nonneg_left hle2 hsum_nn
        _ = |dirPow l b w z₀ / (Nat.factorial l : ℝ)| / 2 := by field_simp [(by positivity : K_b2 * ‖w‖ ^ (2 * m) + Klb2 * ‖w‖ ^ (l + 1) + 1 ≠ 0)]
        _ < _ := half_lt_self hap
    exact not_lt_of_ge hcanc hlt2
  obtain ⟨i₀, j₀, hij₀, hne₀⟩ := hb_nvan
  exact hne₀ (dxy_eq_zero_of_dirPow_eq_zero hij₀ hdp0)

private lemma rule_out_equal_mod {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    (hb_nn : ∀ z ∈ Ω, 0 ≤ a z * B U z)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hz₀_fr : z₀ ∈ frontier {z ∈ Ω | a z * B U z = 0})
    (hb₀ : a z₀ * B U z₀ = 0)
    (hA1_rad : ∀ z, U.2.1 z = -(z - z₀).im * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀)))
    (hA2_rad : ∀ z, U.2.2 z = (z - z₀).re * ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀)))
    {m : ℕ} (hm : 1 ≤ m) {c φ₀ : ℝ} (hc_pos : 0 < c)
    (hvan : ∀ i j : ℕ, i + j < m → dxy i j (fun z => (U.1 z).re) z₀ = 0 ∧
      dxy i j (fun z => (U.1 z).im) z₀ = 0)
    (huc : ∀ w : ℂ, dirPow m (fun z => (U.1 z).re) w z₀ / (Nat.factorial m : ℝ) =
      ((c : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)) * w ^ m).re)
    (hvc0 : ∀ w : ℂ, dirPow m (fun z => (U.1 z).im) w z₀ = 0) : False := by
  let u : ℂ → ℝ := fun z => (U.1 z).re
  let v : ℂ → ℝ := fun z => (U.1 z).im
  let b : ℂ → ℝ := fun z => a z * B U z
  have hu := contDiff_re hU.1; have hv := contDiff_im hU.1
  have hb_cd : ContDiff ℝ smTop b := hc.2.1.mul (contDiff_B hU)
  have hB_cd : ContDiff ℝ smTop (B U) := contDiff_B hU
  obtain ⟨R₀, hR₀, hR₀_sub⟩ := Metric.isOpen_iff.mp hΩ.1 z₀ hz₀
  let R : ℝ := R₀ / 2
  have hR : 0 < R := half_pos hR₀
  have hcl_sub : Metric.closedBall z₀ R ⊆ Ω :=
    (Metric.closedBall_subset_ball (half_lt_self hR₀)).trans hR₀_sub
  -- Step 1: Finite vanishing order `l` of `b` (and hence `B U`) from `cone_lower_bound_equal_mod`
  obtain ⟨θ_mid, r₂, c_v, L, hr₂_pos, hcv_pos, _, hcv⟩ :=
    cone_lower_bound_equal_mod hΩ hc hH hU hel hb_nn hz₀ hz₀_fr hm hc_pos hvan huc
  have hb_not_inf : ∃ n : ℕ, ∃ i j : ℕ, i + j = n ∧ dxy i j b z₀ ≠ 0 := by
    by_contra hall; push Not at hall
    obtain ⟨K, hK, hbd⟩ := taylor_big_O (L + 1) hb_cd z₀ hR
      (fun k _ w => dirPow_van_all (fun i j _ => hall (i + j) i j rfl) k (by omega) w)
    let ρ : ℝ := min (min R r₂) (c_v / (2 * (K + 1)))
    have hρ_pos : 0 < ρ := lt_min (lt_min hR hr₂_pos) (by positivity)
    have hlo := hcv ρ hρ_pos ((min_le_left _ _).trans (min_le_right _ _))
    have hnorm_e : ‖Complex.exp (Complex.I * (θ_mid : ℂ)) * (ρ : ℂ)‖ = ρ := by
      rw [norm_mul, Complex.norm_exp]; simp [Real.norm_of_nonneg hρ_pos.le]
    have hhi := hbd (Complex.exp (Complex.I * (θ_mid : ℂ)) * (ρ : ℂ)) (by
      rw [hnorm_e]; exact (min_le_left _ _).trans (min_le_left _ _))
    rw [hnorm_e] at hhi
    have hKρ : K * ρ < c_v := by
      have hle : ρ ≤ c_v / (2 * (K + 1)) := min_le_right _ _
      calc K * ρ < (K + 1) * ρ := mul_lt_mul_of_pos_right (by linarith only []) hρ_pos
        _ ≤ (K + 1) * (c_v / (2 * (K + 1))) := mul_le_mul_of_nonneg_left hle (by positivity)
        _ = c_v / 2 := by field_simp [(by positivity : K + 1 ≠ 0)]
        _ < c_v := half_lt_self hcv_pos
    have hlt : K * ρ ^ (L + 1) < c_v * ρ ^ L := by
      rw [pow_succ']; calc K * (ρ * ρ ^ L) = (K * ρ) * ρ ^ L := by ring
        _ < c_v * ρ ^ L := mul_lt_mul_of_pos_right hKρ (pow_pos hρ_pos L)
    linarith only [hlo, (le_abs_self _).trans hhi, hlt]
  let l : ℕ := Nat.find hb_not_inf
  have hb_van : ∀ i j : ℕ, i + j < l → dxy i j b z₀ = 0 := fun i j hij => by
    by_contra hne; exact Nat.find_min hb_not_inf hij ⟨i, j, rfl, hne⟩
  have hb_nvan : ∃ i j : ℕ, i + j = l ∧ dxy i j b z₀ ≠ 0 := Nat.find_spec hb_not_inf
  have hl_ge1 : 1 ≤ l := by
    by_contra h0
    have hl0 : l = 0 := by omega
    obtain ⟨i, j, hij, hne⟩ := hb_nvan
    have hi0 : i = 0 := by omega
    have hj0 : j = 0 := by omega
    subst hi0; subst hj0; simp [dxy, b, hb₀] at hne
  -- Deduce `B U(z₀ + w) = O(‖w‖^l)` and `dx (B U), dy (B U) = O(‖w‖^{l-1})`, hence `A = O(‖w‖^{l+1})`, `∇A = O(‖w‖^l)`!
  obtain ⟨Kb, hKb, hO_b⟩ := taylor_big_O l hb_cd z₀ hR (dirPow_van_all hb_van)
  have hB_eq_b : ∀ z ∈ Metric.closedBall z₀ R, B U z = b z / a z := fun z hz => by
    have ha_ne : a z ≠ 0 := (hc.2.2.2.2.2 z (subset_closure (hcl_sub hz))).2.1.ne'
    dsimp [b]; field_simp [ha_ne]
  have hbd_on : ∀ {g : ℂ → ℝ}, ContinuousOn g (Metric.closedBall z₀ R) →
      ∃ M ≥ 0, ∀ w ∈ Metric.closedBall z₀ R, |g w| ≤ M := fun {g} hg => by
    obtain ⟨M, hM⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hg
    exact ⟨max M 0, le_max_right _ _, fun w hw =>
      (by simpa [Real.norm_eq_abs] using hM w hw : |g w| ≤ M).trans (le_max_left _ _)⟩
  have hac : ∀ w ∈ Metric.closedBall z₀ R, a w ≠ 0 := fun w hw => (hc.2.2.2.2.2 w (subset_closure (hcl_sub hw))).2.1.ne'
  obtain ⟨c_a_pt, hc_a_pt, hc_a_min⟩ := (isCompact_closedBall z₀ R).exists_isMinOn
    ⟨z₀, Metric.mem_closedBall_self hR.le⟩ hc.2.1.continuous.continuousOn
  let c_a : ℝ := a c_a_pt
  have hca_pos : 0 < c_a := (hc.2.2.2.2.2 c_a_pt (subset_closure (hcl_sub hc_a_pt))).2.1
  let K_B : ℝ := Kb / c_a
  have hO_B : ∀ w : ℂ, ‖w‖ ≤ R → |B U (z₀ + w)| ≤ K_B * ‖w‖ ^ l := fun w hw => by
    have hmem : z₀ + w ∈ Metric.closedBall z₀ R := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    rw [hB_eq_b _ hmem, abs_div, abs_of_pos ((hc.2.2.2.2.2 _ (subset_closure (hcl_sub hmem))).2.1)]
    calc |b (z₀ + w)| / a (z₀ + w) ≤ (Kb * ‖w‖ ^ l) / c_a :=
          div_le_div₀ (by positivity) (hO_b w hw) hca_pos (hc_a_min hmem)
      _ = K_B * ‖w‖ ^ l := by dsimp [K_B]; ring
  have hB_grad_O : ∃ K_Bg : ℝ, 0 ≤ K_Bg ∧ ∀ w : ℂ, ‖w‖ ≤ R →
      |dx (B U) (z₀ + w)| ≤ K_Bg * ‖w‖ ^ (l - 1) ∧ |dy (B U) (z₀ + w)| ≤ K_Bg * ‖w‖ ^ (l - 1) := by
    obtain ⟨hdbx_v, hdby_v⟩ := dxy_van_shift hb_cd hb_van
    obtain ⟨Kbx, hKbx, hO_bx⟩ := taylor_big_O (l - 1) (contDiff_dx hb_cd) z₀ hR hdbx_v
    obtain ⟨Kby, hKby, hO_by⟩ := taylor_big_O (l - 1) (contDiff_dy hb_cd) z₀ hR hdby_v
    obtain ⟨Max, hMax_nn, hMax⟩ := hbd_on ((contDiff_dx hc.2.1).continuous.continuousOn.div hc.2.1.continuous.continuousOn hac)
    obtain ⟨May, hMay_nn, hMay⟩ := hbd_on ((contDiff_dy hc.2.1).continuous.continuousOn.div hc.2.1.continuous.continuousOn hac)
    refine ⟨max (Kbx / c_a + Max * K_B * R) (Kby / c_a + May * K_B * R), by positivity, fun w hw => ?_⟩
    have hmem : z₀ + w ∈ Metric.closedBall z₀ R := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
    have ha_ne := hac _ hmem
    have ha_pos := (hc.2.2.2.2.2 _ (subset_closure (hcl_sub hmem))).2.1
    have hpow_le : ‖w‖ ^ l ≤ R * ‖w‖ ^ (l - 1) := by
      cases hl : l with
      | zero => rw [hl] at hl_ge1; omega
      | succ l' => rw [pow_succ']; exact mul_le_mul_of_nonneg_right hw (pow_nonneg (norm_nonneg w) _)
    constructor
    · have hdx_eq : dx (B U) (z₀ + w) = dx b (z₀ + w) / a (z₀ + w) - dx a (z₀ + w) / a (z₀ + w) * B U (z₀ + w) := by
        have hfd := (hc.2.1.differentiable smTop_ne_zero (z₀ + w)).hasFDerivAt.mul (hB_cd.differentiable smTop_ne_zero (z₀ + w)).hasFDerivAt
        have h1 : dx b (z₀ + w) = dx a (z₀ + w) * B U (z₀ + w) + a (z₀ + w) * dx (B U) (z₀ + w) := by
          rw [show dx b (z₀ + w) = fderiv ℝ (a * B U) (z₀ + w) 1 from dx_eq_fderiv hfd.differentiableAt,
              hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
              ← dx_eq_fderiv (hc.2.1.differentiable smTop_ne_zero _), ← dx_eq_fderiv (hB_cd.differentiable smTop_ne_zero _)]; ring
        field_simp [ha_ne]; linarith only [h1]
      rw [hdx_eq]
      have ht := abs_sub (dx b (z₀ + w) / a (z₀ + w)) (dx a (z₀ + w) / a (z₀ + w) * B U (z₀ + w))
      rw [abs_div, abs_of_pos ha_pos, abs_mul] at ht
      have h1 : |dx b (z₀ + w)| / a (z₀ + w) ≤ (Kbx / c_a) * ‖w‖ ^ (l - 1) := by
        calc _ ≤ (Kbx * ‖w‖ ^ (l - 1)) / c_a := div_le_div₀ (by positivity) (hO_bx w hw) hca_pos (hc_a_min hmem)
          _ = _ := by ring
      have h2 : |dx a (z₀ + w) / a (z₀ + w)| * |B U (z₀ + w)| ≤ Max * K_B * R * ‖w‖ ^ (l - 1) := by
        calc _ ≤ Max * (K_B * ‖w‖ ^ l) := mul_le_mul (hMax _ hmem) (hO_B w hw) (abs_nonneg _) hMax_nn
          _ ≤ Max * (K_B * (R * ‖w‖ ^ (l - 1))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hMax_nn
          _ = _ := by ring
      calc _ ≤ (Kbx / c_a + Max * K_B * R) * ‖w‖ ^ (l - 1) := by linarith only [ht, h1, h2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg (norm_nonneg w) _)
    · have hdy_eq : dy (B U) (z₀ + w) = dy b (z₀ + w) / a (z₀ + w) - dy a (z₀ + w) / a (z₀ + w) * B U (z₀ + w) := by
        have hfd := (hc.2.1.differentiable smTop_ne_zero (z₀ + w)).hasFDerivAt.mul (hB_cd.differentiable smTop_ne_zero (z₀ + w)).hasFDerivAt
        have h1 : dy b (z₀ + w) = dy a (z₀ + w) * B U (z₀ + w) + a (z₀ + w) * dy (B U) (z₀ + w) := by
          rw [show dy b (z₀ + w) = fderiv ℝ (a * B U) (z₀ + w) Complex.I from dy_eq_fderiv hfd.differentiableAt,
              hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul,
              ← dy_eq_fderiv (hc.2.1.differentiable smTop_ne_zero _), ← dy_eq_fderiv (hB_cd.differentiable smTop_ne_zero _)]; ring
        field_simp [ha_ne]; linarith only [h1]
      rw [hdy_eq]
      have ht := abs_sub (dy b (z₀ + w) / a (z₀ + w)) (dy a (z₀ + w) / a (z₀ + w) * B U (z₀ + w))
      rw [abs_div, abs_of_pos ha_pos, abs_mul] at ht
      have h1 : |dy b (z₀ + w)| / a (z₀ + w) ≤ (Kby / c_a) * ‖w‖ ^ (l - 1) := by
        calc _ ≤ (Kby * ‖w‖ ^ (l - 1)) / c_a := div_le_div₀ (by positivity) (hO_by w hw) hca_pos (hc_a_min hmem)
          _ = _ := by ring
      have h2 : |dy a (z₀ + w) / a (z₀ + w)| * |B U (z₀ + w)| ≤ May * K_B * R * ‖w‖ ^ (l - 1) := by
        calc _ ≤ May * (K_B * ‖w‖ ^ l) := mul_le_mul (hMay _ hmem) (hO_B w hw) (abs_nonneg _) hMay_nn
          _ ≤ May * (K_B * (R * ‖w‖ ^ (l - 1))) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hpow_le (by positivity)) hMay_nn
          _ = _ := by ring
      calc _ ≤ (Kby / c_a + May * K_B * R) * ‖w‖ ^ (l - 1) := by linarith only [ht, h1, h2]
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (pow_nonneg (norm_nonneg w) _)
  obtain ⟨K_Bg, hKBg_nn, hO_Bg⟩ := hB_grad_O
  -- Bounds on `I(w) = ∫ t B(z₀ + t w)` and its derivatives
  let Irad : ℂ → ℝ := fun z => ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * (z - z₀))
  have hI_bd : ∀ w : ℂ, ‖w‖ ≤ R → |Irad (z₀ + w)| ≤ K_B * ‖w‖ ^ l := fun w hw => by
    dsimp [Irad]; simp only [add_sub_cancel_left]
    have h1 := abs_integral_le_integral_abs (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (f := fun t : ℝ => t * B U (z₀ + (t : ℂ) * w))
    have h2 : ∫ t in Set.Ioc (0 : ℝ) 1, |t * B U (z₀ + (t : ℂ) * w)| ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, K_B * ‖w‖ ^ l :=
      setIntegral_mono_on
        ((continuous_id.mul (hB_cd.continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
        (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => by
          rw [abs_mul, abs_of_pos ht.1]
          have htw : ‖(t : ℂ) * w‖ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
          have hle_t : ‖(t : ℂ) * w‖ ≤ R := by rw [htw]; exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw
          have hp_le : ‖(t : ℂ) * w‖ ^ l ≤ ‖w‖ ^ l := pow_le_pow_left₀ (norm_nonneg _) (by rw [htw]; exact mul_le_of_le_one_left (norm_nonneg w) ht.2) l
          calc t * |B U (z₀ + (t : ℂ) * w)| ≤ 1 * (K_B * ‖(t : ℂ) * w‖ ^ l) := mul_le_mul ht.2 (hO_B _ hle_t) (abs_nonneg _) zero_le_one
            _ ≤ K_B * ‖w‖ ^ l := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hp_le (by positivity)
    simpa [Real.volume_Ioc] using h1.trans h2
  have hI_grad : ∀ w : ℂ, ‖w‖ ≤ R → |dx Irad (z₀ + w)| ≤ K_Bg * ‖w‖ ^ (l - 1) ∧ |dy Irad (z₀ + w)| ≤ K_Bg * ‖w‖ ^ (l - 1) := by
    intro w hw
    have hrad := radial_int_smooth_deriv z₀ (g := id) continuous_id.continuousOn hB_cd
    have hdx_I := hrad.2.1 (z₀ + w)
    have hdy_I := hrad.2.2 (z₀ + w)
    have hbd_g : ∀ {G : ℂ → ℝ}, Continuous G → (∀ u : ℂ, ‖u‖ ≤ R → |G (z₀ + u)| ≤ K_Bg * ‖u‖ ^ (l - 1)) →
        |∫ t in Set.Ioc (0 : ℝ) 1, t * t * G (z₀ + (t : ℂ) * w)| ≤ K_Bg * ‖w‖ ^ (l - 1) := fun {G} hGc hGb => by
      have h1 := abs_integral_le_integral_abs (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (f := fun t : ℝ => t * t * G (z₀ + (t : ℂ) * w))
      have h2 : ∫ t in Set.Ioc (0 : ℝ) 1, |t * t * G (z₀ + (t : ℂ) * w)| ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, K_Bg * ‖w‖ ^ (l - 1) :=
        setIntegral_mono_on
          (((continuous_id.mul continuous_id).mul (hGc.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))).abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => by
            rw [abs_mul, abs_of_pos (mul_pos ht.1 ht.1)]
            have htw : ‖(t : ℂ) * w‖ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
            have hle_t : ‖(t : ℂ) * w‖ ≤ R := by rw [htw]; exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw
            have hp_le : ‖(t : ℂ) * w‖ ^ (l - 1) ≤ ‖w‖ ^ (l - 1) := pow_le_pow_left₀ (norm_nonneg _) (by rw [htw]; exact mul_le_of_le_one_left (norm_nonneg w) ht.2) _
            calc t * t * |G (z₀ + (t : ℂ) * w)| ≤ 1 * (K_Bg * ‖(t : ℂ) * w‖ ^ (l - 1)) :=
                  mul_le_mul (by nlinarith only [ht.1, ht.2]) (hGb _ hle_t) (abs_nonneg _) zero_le_one
              _ ≤ K_Bg * ‖w‖ ^ (l - 1) := by rw [one_mul]; exact mul_le_mul_of_nonneg_left hp_le hKBg_nn
      simpa [Real.volume_Ioc] using h1.trans h2
    exact ⟨by rw [show Irad = fun z => ∫ t in Set.Ioc (0 : ℝ) 1, id t * B U (z₀ + (t : ℂ) * (z - z₀)) from rfl, hdx_I]; simp only [id, add_sub_cancel_left]; exact hbd_g (contDiff_dx hB_cd).continuous (fun u hu => (hO_Bg u hu).1),
           by rw [show Irad = fun z => ∫ t in Set.Ioc (0 : ℝ) 1, id t * B U (z₀ + (t : ℂ) * (z - z₀)) from rfl, hdy_I]; simp only [id, add_sub_cancel_left]; exact hbd_g (contDiff_dy hB_cd).continuous (fun u hu => (hO_Bg u hu).2)⟩
  have hI_cd : ContDiff ℝ smTop Irad := (radial_int_smooth_deriv z₀ (g := id) continuous_id.continuousOn hB_cd).1
  have hA_O : ∀ w : ℂ, ‖w‖ ≤ R →
      |U.2.1 (z₀ + w)| ≤ K_B * ‖w‖ ^ (l + 1) ∧ |U.2.2 (z₀ + w)| ≤ K_B * ‖w‖ ^ (l + 1) ∧
      |dx U.2.1 (z₀ + w)| ≤ (K_B + K_Bg) * ‖w‖ ^ l ∧ |dy U.2.1 (z₀ + w)| ≤ (K_B + K_Bg) * ‖w‖ ^ l ∧
      |dx U.2.2 (z₀ + w)| ≤ (K_B + K_Bg) * ‖w‖ ^ l ∧ |dy U.2.2 (z₀ + w)| ≤ (K_B + K_Bg) * ‖w‖ ^ l := by
    intro w hw
    have hpow_l : ‖w‖ * ‖w‖ ^ (l - 1) = ‖w‖ ^ l := by conv_rhs => rw [show l = (l - 1) + 1 by omega, pow_succ']
    have hA1_eq : U.2.1 = fun z => -(z - z₀).im * Irad z := funext hA1_rad
    have hA2_eq : U.2.2 = fun z => (z - z₀).re * Irad z := funext hA2_rad
    have hdI := hI_cd.differentiable smTop_ne_zero (z₀ + w)
    have hdx_r : dx (fun z : ℂ => (z - z₀).re) (z₀ + w) = 1 := by
      have hd : HasFDerivAt (fun z : ℂ => z.re - z₀.re) Complex.reCLM (z₀ + w) := (Complex.reCLM.hasFDerivAt).sub_const _
      rw [show (fun z : ℂ => (z - z₀).re) = fun z => z.re - z₀.re from funext fun _ => rfl, dx_eq_fderiv hd.differentiableAt, hd.fderiv]; rfl
    have hdy_r : dy (fun z : ℂ => (z - z₀).re) (z₀ + w) = 0 := by
      have hd : HasFDerivAt (fun z : ℂ => z.re - z₀.re) Complex.reCLM (z₀ + w) := (Complex.reCLM.hasFDerivAt).sub_const _
      rw [show (fun z : ℂ => (z - z₀).re) = fun z => z.re - z₀.re from funext fun _ => rfl, dy_eq_fderiv hd.differentiableAt, hd.fderiv]; simp
    have hdx_i : dx (fun z : ℂ => -(z - z₀).im) (z₀ + w) = 0 := by
      have hd : HasFDerivAt (fun z : ℂ => -(z.im - z₀.im)) (-Complex.imCLM) (z₀ + w) := ((Complex.imCLM.hasFDerivAt).sub_const _).neg
      rw [show (fun z : ℂ => -(z - z₀).im) = fun z => -(z.im - z₀.im) from funext fun _ => rfl, dx_eq_fderiv hd.differentiableAt, hd.fderiv]; simp
    have hdy_i : dy (fun z : ℂ => -(z - z₀).im) (z₀ + w) = -1 := by
      have hd : HasFDerivAt (fun z : ℂ => -(z.im - z₀.im)) (-Complex.imCLM) (z₀ + w) := ((Complex.imCLM.hasFDerivAt).sub_const _).neg
      rw [show (fun z : ℂ => -(z - z₀).im) = fun z => -(z.im - z₀.im) from funext fun _ => rfl, dy_eq_fderiv hd.differentiableAt, hd.fderiv]; simp
    have hprod_x : ∀ {f : ℂ → ℝ}, DifferentiableAt ℝ f (z₀ + w) →
        dx (fun z => f z * Irad z) (z₀ + w) = dx f (z₀ + w) * Irad (z₀ + w) + f (z₀ + w) * dx Irad (z₀ + w) := fun {f} hf => by
      have hfd := hf.hasFDerivAt.mul hdI.hasFDerivAt
      rw [show dx (fun z => f z * Irad z) (z₀ + w) = fderiv ℝ (f * Irad) (z₀ + w) 1 from dx_eq_fderiv hfd.differentiableAt,
          hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← dx_eq_fderiv hf, ← dx_eq_fderiv hdI]; ring
    have hprod_y : ∀ {f : ℂ → ℝ}, DifferentiableAt ℝ f (z₀ + w) →
        dy (fun z => f z * Irad z) (z₀ + w) = dy f (z₀ + w) * Irad (z₀ + w) + f (z₀ + w) * dy Irad (z₀ + w) := fun {f} hf => by
      have hfd := hf.hasFDerivAt.mul hdI.hasFDerivAt
      rw [show dy (fun z => f z * Irad z) (z₀ + w) = fderiv ℝ (f * Irad) (z₀ + w) Complex.I from dy_eq_fderiv hfd.differentiableAt,
          hfd.fderiv, add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul, ← dy_eq_fderiv hf, ← dy_eq_fderiv hdI]; ring
    have hdr : DifferentiableAt ℝ (fun z : ℂ => (z - z₀).re) (z₀ + w) :=
      (Complex.reCLM.hasFDerivAt.sub_const z₀.re).differentiableAt
    have hdi : DifferentiableAt ℝ (fun z : ℂ => -(z - z₀).im) (z₀ + w) :=
      ((Complex.imCLM.hasFDerivAt.sub_const z₀.im).neg).differentiableAt
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hA1_rad (z₀ + w), add_sub_cancel_left, abs_mul, abs_neg]
      calc |w.im| * |∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * w)|
          = |w.im| * |Irad (z₀ + w)| := by dsimp only [Irad]; simp only [add_sub_cancel_left]
        _ ≤ ‖w‖ * (K_B * ‖w‖ ^ l) := mul_le_mul (Complex.abs_im_le_norm w) (hI_bd w hw) (abs_nonneg _) (norm_nonneg w)
        _ = K_B * ‖w‖ ^ (l + 1) := by rw [pow_succ']; ring
    · rw [hA2_rad (z₀ + w), add_sub_cancel_left, abs_mul]
      calc |w.re| * |∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * w)|
          = |w.re| * |Irad (z₀ + w)| := by dsimp only [Irad]; simp only [add_sub_cancel_left]
        _ ≤ ‖w‖ * (K_B * ‖w‖ ^ l) := mul_le_mul (Complex.abs_re_le_norm w) (hI_bd w hw) (abs_nonneg _) (norm_nonneg w)
        _ = K_B * ‖w‖ ^ (l + 1) := by rw [pow_succ']; ring
    · rw [hA1_eq, hprod_x hdi, hdx_i, zero_mul, zero_add, add_sub_cancel_left, abs_mul, abs_neg]
      have hK_B_nn : 0 ≤ K_B := div_nonneg hKb hca_pos.le
      calc |w.im| * |dx Irad (z₀ + w)| ≤ ‖w‖ * (K_Bg * ‖w‖ ^ (l - 1)) := mul_le_mul (Complex.abs_im_le_norm w) (hI_grad w hw).1 (abs_nonneg _) (norm_nonneg w)
        _ = K_Bg * ‖w‖ ^ l := by rw [← mul_assoc, mul_comm ‖w‖ K_Bg, mul_assoc, hpow_l]
        _ ≤ (K_B + K_Bg) * ‖w‖ ^ l := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK_B_nn) (pow_nonneg (norm_nonneg w) l)
    · rw [hA1_eq, hprod_y hdi, hdy_i, add_sub_cancel_left]
      have ht := abs_add_le ((-1 : ℝ) * Irad (z₀ + w)) (-w.im * dy Irad (z₀ + w))
      simp only [abs_mul, abs_neg, abs_one, one_mul] at ht
      have h2 : |w.im| * |dy Irad (z₀ + w)| ≤ K_Bg * ‖w‖ ^ l := by
        calc |w.im| * |dy Irad (z₀ + w)| ≤ ‖w‖ * (K_Bg * ‖w‖ ^ (l - 1)) := mul_le_mul (Complex.abs_im_le_norm w) (hI_grad w hw).2 (abs_nonneg _) (norm_nonneg w)
          _ = K_Bg * ‖w‖ ^ l := by rw [← mul_assoc, mul_comm ‖w‖ K_Bg, mul_assoc, hpow_l]
      linarith only [ht, hI_bd w hw, h2]
    · rw [hA2_eq, hprod_x hdr, hdx_r, one_mul, add_sub_cancel_left]
      have ht := abs_add_le (Irad (z₀ + w)) (w.re * dx Irad (z₀ + w))
      rw [abs_mul] at ht
      have h2 : |w.re| * |dx Irad (z₀ + w)| ≤ K_Bg * ‖w‖ ^ l := by
        calc |w.re| * |dx Irad (z₀ + w)| ≤ ‖w‖ * (K_Bg * ‖w‖ ^ (l - 1)) := mul_le_mul (Complex.abs_re_le_norm w) (hI_grad w hw).1 (abs_nonneg _) (norm_nonneg w)
          _ = K_Bg * ‖w‖ ^ l := by rw [← mul_assoc, mul_comm ‖w‖ K_Bg, mul_assoc, hpow_l]
      linarith only [ht, hI_bd w hw, h2]
    · rw [hA2_eq, hprod_y hdr, hdy_r, zero_mul, zero_add, add_sub_cancel_left, abs_mul]
      have hK_B_nn : 0 ≤ K_B := div_nonneg hKb hca_pos.le
      calc |w.re| * |dy Irad (z₀ + w)| ≤ ‖w‖ * (K_Bg * ‖w‖ ^ (l - 1)) := mul_le_mul (Complex.abs_re_le_norm w) (hI_grad w hw).2 (abs_nonneg _) (norm_nonneg w)
        _ = K_Bg * ‖w‖ ^ l := by rw [← mul_assoc, mul_comm ‖w‖ K_Bg, mul_assoc, hpow_l]
        _ ≤ (K_B + K_Bg) * ‖w‖ ^ l := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK_B_nn) (pow_nonneg (norm_nonneg w) l)
  -- Step 2: `v` cannot vanish to order `l + 1`, so `v` has finite vanishing order `p` with `m < p` and `m + p ≤ l`!
  have hvan_u : ∀ k < m, ∀ w : ℂ, dirPow k u w z₀ = 0 := dirPow_van_all fun i j hij => (hvan i j hij).1
  have hvan_v : ∀ k < m, ∀ w : ℂ, dirPow k v w z₀ = 0 := dirPow_van_all fun i j hij => (hvan i j hij).2
  obtain ⟨Ku, hKu, hO_u⟩ := taylor_big_O m hu z₀ hR hvan_u
  obtain ⟨hdux_van, hduy_van⟩ := dxy_van_shift hu fun i j hij => (hvan i j hij).1
  obtain ⟨Kux, hKux, hO_ux⟩ := taylor_big_O (m - 1) (contDiff_dx hu) z₀ hR hdux_van
  obtain ⟨Kuy, hKuy, hO_uy⟩ := taylor_big_O (m - 1) (contDiff_dy hu) z₀ hR hduy_van
  have hdp1_eq : ∀ (w z : ℂ), dirPow 1 b w z = w.re * dx b z + w.im * dy b z := fun w z => by
    dsimp [dirPow]; rw [Finset.sum_range_succ, Finset.sum_range_one]; simp [dxy]; ring
  have hl_ge_2m : 2 * m ≤ l := equal_mod_l_ge_2m hΩ hc hH hU hel hb₀ hA1_rad hA2_rad
    hm hl_ge1 hvan hb_van hb_nvan hR (div_nonneg hKb hca_pos.le) hKu hKux hKuy hcl_sub
    (fun w hw => by have := hI_bd w hw; dsimp only [Irad] at this; simp only [add_sub_cancel_left] at this; exact this)
    hO_u hO_ux hO_uy
  have hv_not_big : ∃ p : ℕ, (∃ i j : ℕ, i + j = p ∧ dxy i j v z₀ ≠ 0) ∧ m + p ≤ l := by
    by_contra hall; push Not at hall
    let q_v : ℕ := l - m + 1
    have hv_q : ∀ i j : ℕ, i + j < q_v → dxy i j v z₀ = 0 := fun i j hij => by
      by_contra hne
      have := hall (i + j) ⟨i, j, rfl, hne⟩; omega
    have hv_qv : ∀ k < q_v, ∀ w : ℂ, dirPow k v w z₀ = 0 := dirPow_van_all hv_q
    obtain ⟨Kv, hKv, hO_v⟩ := taylor_big_O q_v hv z₀ hR hv_qv
    obtain ⟨hdvx_v, hdvy_v⟩ := dxy_van_shift hv hv_q
    obtain ⟨Kvx, hKvx, hO_vx⟩ := taylor_big_O (q_v - 1) (contDiff_dx hv) z₀ hR hdvx_v
    obtain ⟨Kvy, hKvy, hO_vy⟩ := taylor_big_O (q_v - 1) (contDiff_dy hv) z₀ hR hdvy_v
    obtain ⟨Mk0, hMk0⟩ := (isCompact_closedBall z₀ R).exists_bound_of_continuousOn hc.1.continuous.continuousOn
    let M_k : ℝ := max Mk0 0
    have hMk_nn : 0 ≤ M_k := le_max_right _ _
    have hmq_ge : l + 1 ≤ m + q_v := by omega
    have hrad_O : ∃ K_r : ℝ, 0 ≤ K_r ∧ ∀ w : ℂ, ‖w‖ ≤ R →
        |w.re * dx b (z₀ + w) + w.im * dy b (z₀ + w)| ≤ K_r * ‖w‖ ^ (l + 1) := by
      let K_r : ℝ := M_k * ((Kv * (Kux + Kuy) + Ku * (Kvx + Kvy)) * R ^ (m + q_v - (l + 1)) +
        (Ku ^ 2 + Kv ^ 2 * R ^ (2 * q_v - 2 * m)) * K_B * R ^ (2 * m + 1))
      refine ⟨K_r, by positivity, fun w hw => ?_⟩
      have hmem : z₀ + w ∈ Metric.closedBall z₀ R := by rwa [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hid := b_radial_deriv_id hΩ hc hH hU hel hA1_rad hA2_rad (hcl_sub hmem)
      dsimp only at hid
      rw [add_sub_cancel_left] at hid
      let Ival : ℝ := ∫ t in Set.Ioc (0 : ℝ) 1, t * B U (z₀ + (t : ℂ) * w)
      have hIval : |Ival| ≤ K_B * ‖w‖ ^ l := by
        have := hI_bd w hw; dsimp only [Irad] at this; rwa [add_sub_cancel_left] at this
      have hgoal_eq : w.re * dx b (z₀ + w) + w.im * dy b (z₀ + w) =
          k (z₀ + w) * (v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
            u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w))) +
          k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival := hid
      rw [hgoal_eq]
      have hkr : |k (z₀ + w)| ≤ M_k := (by simpa [Real.norm_eq_abs] using hMk0 (z₀ + w) hmem : |k (z₀ + w)| ≤ Mk0).trans (le_max_left _ _)
      have hpow_mq : ‖w‖ ^ (m + q_v) ≤ R ^ (m + q_v - (l + 1)) * ‖w‖ ^ (l + 1) := by
        have heq_p : m + q_v = (m + q_v - (l + 1)) + (l + 1) := by omega
        calc ‖w‖ ^ (m + q_v) = ‖w‖ ^ (m + q_v - (l + 1)) * ‖w‖ ^ (l + 1) := by rw [← pow_add, ← heq_p]
          _ ≤ R ^ (m + q_v - (l + 1)) * ‖w‖ ^ (l + 1) :=
              mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw _) (pow_nonneg (norm_nonneg w) _)
      have hdu_bd : |w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)| ≤ (Kuy + Kux) * ‖w‖ ^ m := by
        have hpm : ‖w‖ * ‖w‖ ^ (m - 1) = ‖w‖ ^ m := by conv_rhs => rw [show m = (m - 1) + 1 by omega, pow_succ']
        calc _ ≤ |w.re| * |dy u (z₀ + w)| + |w.im| * |dx u (z₀ + w)| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ ‖w‖ * (Kuy * ‖w‖ ^ (m - 1)) + ‖w‖ * (Kux * ‖w‖ ^ (m - 1)) := add_le_add (mul_le_mul (Complex.abs_re_le_norm w) (hO_uy w hw) (abs_nonneg _) (norm_nonneg w))
                (mul_le_mul (Complex.abs_im_le_norm w) (hO_ux w hw) (abs_nonneg _) (norm_nonneg w))
          _ = (Kuy + Kux) * (‖w‖ * ‖w‖ ^ (m - 1)) := by ring
          _ = _ := by rw [hpm]
      have hdv_bd : |w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w)| ≤ (Kvy + Kvx) * ‖w‖ ^ q_v := by
        have hpq : ‖w‖ * ‖w‖ ^ (q_v - 1) = ‖w‖ ^ q_v := by conv_rhs => rw [show q_v = (q_v - 1) + 1 by omega, pow_succ']
        calc _ ≤ |w.re| * |dy v (z₀ + w)| + |w.im| * |dx v (z₀ + w)| := (abs_sub _ _).trans (by rw [abs_mul, abs_mul])
          _ ≤ ‖w‖ * (Kvy * ‖w‖ ^ (q_v - 1)) + ‖w‖ * (Kvx * ‖w‖ ^ (q_v - 1)) := add_le_add (mul_le_mul (Complex.abs_re_le_norm w) (hO_vy w hw) (abs_nonneg _) (norm_nonneg w))
                (mul_le_mul (Complex.abs_im_le_norm w) (hO_vx w hw) (abs_nonneg _) (norm_nonneg w))
          _ = (Kvy + Kvx) * (‖w‖ * ‖w‖ ^ (q_v - 1)) := by ring
          _ = _ := by rw [hpq]
      have hcr : |v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
          u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w))| ≤
          (Kv * (Kux + Kuy) + Ku * (Kvx + Kvy)) * R ^ (m + q_v - (l + 1)) * ‖w‖ ^ (l + 1) := by
        have h1 := mul_le_mul (hO_v w hw) hdu_bd (abs_nonneg _) (by positivity)
        have h2 := mul_le_mul (hO_u w hw) hdv_bd (abs_nonneg _) (by positivity)
        have ht := abs_sub (v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)))
          (u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w)))
        simp only [abs_mul] at ht
        calc _ ≤ (Kv * (Kux + Kuy) + Ku * (Kvx + Kvy)) * ‖w‖ ^ (m + q_v) := by
              rw [pow_add]; linarith only [ht, h1, h2]
          _ ≤ _ := by
              have := mul_le_mul_of_nonneg_left hpow_mq (by positivity : 0 ≤ Kv * (Kux + Kuy) + Ku * (Kvx + Kvy))
              linarith only [this]
      have hP2_bd : ‖U.1 (z₀ + w)‖ ^ 2 ≤ (Ku ^ 2 + Kv ^ 2 * R ^ (2 * q_v - 2 * m)) * ‖w‖ ^ (2 * m) := by
        have hns : ‖U.1 (z₀ + w)‖ ^ 2 = u (z₀ + w) ^ 2 + v (z₀ + w) ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; dsimp [u, v]; ring
        rw [hns]
        have hu2 : u (z₀ + w) ^ 2 ≤ Ku ^ 2 * ‖w‖ ^ (2 * m) := by
          have hs := mul_self_le_mul_self (abs_nonneg (u (z₀ + w))) (hO_u w hw)
          calc u (z₀ + w) ^ 2 = |u (z₀ + w)| * |u (z₀ + w)| := by rw [← sq, sq_abs]
            _ ≤ (Ku * ‖w‖ ^ m) * (Ku * ‖w‖ ^ m) := hs
            _ = Ku ^ 2 * ‖w‖ ^ (2 * m) := by rw [← sq, mul_pow, ← pow_mul, mul_comm m 2]
        have hqv_ge : m ≤ q_v := by omega
        have hv2 : v (z₀ + w) ^ 2 ≤ Kv ^ 2 * R ^ (2 * q_v - 2 * m) * ‖w‖ ^ (2 * m) := by
          have hs := mul_self_le_mul_self (abs_nonneg (v (z₀ + w))) (hO_v w hw)
          calc v (z₀ + w) ^ 2 = |v (z₀ + w)| * |v (z₀ + w)| := by rw [← sq, sq_abs]
            _ ≤ (Kv * ‖w‖ ^ q_v) * (Kv * ‖w‖ ^ q_v) := hs
            _ = Kv ^ 2 * ‖w‖ ^ (2 * q_v) := by rw [← sq, mul_pow, ← pow_mul, mul_comm q_v 2]
            _ = Kv ^ 2 * (‖w‖ ^ (2 * q_v - 2 * m) * ‖w‖ ^ (2 * m)) := by rw [← pow_add]; congr 2; omega
            _ ≤ _ := by
                have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw (2 * q_v - 2 * m)) (pow_nonneg (norm_nonneg w) (2 * m))
                nlinarith only [this, sq_nonneg Kv]
        linarith only [hu2, hv2]
      have hBt : |k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival| ≤
          M_k * ((Ku ^ 2 + Kv ^ 2 * R ^ (2 * q_v - 2 * m)) * K_B * R ^ (2 * m + 1)) * ‖w‖ ^ (l + 1) := by
        have hw2 : w.re ^ 2 + w.im ^ 2 = ‖w‖ ^ 2 := by rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
        rw [hw2, abs_mul, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖U.1 (z₀ + w)‖), abs_of_nonneg (sq_nonneg ‖w‖)]
        have hpow_b : ‖w‖ ^ (2 * m) * ‖w‖ ^ 2 * ‖w‖ ^ l ≤ R ^ (2 * m + 1) * ‖w‖ ^ (l + 1) := by
          have hpe : ‖w‖ ^ (2 * m) * ‖w‖ ^ 2 * ‖w‖ ^ l = ‖w‖ ^ (2 * m + 1) * ‖w‖ ^ (l + 1) := by
            rw [← pow_add, ← pow_add, ← pow_add]; congr 1; omega
          rw [hpe]
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg w) hw _) (pow_nonneg (norm_nonneg w) _)
        calc |k (z₀ + w)| * ‖U.1 (z₀ + w)‖ ^ 2 * ‖w‖ ^ 2 * |Ival|
            ≤ M_k * ((Ku ^ 2 + Kv ^ 2 * R ^ (2 * q_v - 2 * m)) * ‖w‖ ^ (2 * m)) * ‖w‖ ^ 2 * (K_B * ‖w‖ ^ l) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (mul_le_mul hkr hP2_bd (sq_nonneg _) hMk_nn) (sq_nonneg _)) hIval (abs_nonneg Ival) (by positivity)
          _ = M_k * (Ku ^ 2 + Kv ^ 2 * R ^ (2 * q_v - 2 * m)) * K_B * (‖w‖ ^ (2 * m) * ‖w‖ ^ 2 * ‖w‖ ^ l) := by ring
          _ ≤ M_k * (Ku ^ 2 + Kv ^ 2 * R ^ (2 * q_v - 2 * m)) * K_B * (R ^ (2 * m + 1) * ‖w‖ ^ (l + 1)) :=
              mul_le_mul_of_nonneg_left hpow_b (by positivity)
          _ = _ := by ring
      have ht := abs_add_le
        (k (z₀ + w) * (v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
          u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w))))
        (k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival)
      rw [abs_mul] at ht
      have hterm1 := mul_le_mul hkr hcr (abs_nonneg _) hMk_nn
      calc |k (z₀ + w) * (v (z₀ + w) * (w.re * dy u (z₀ + w) - w.im * dx u (z₀ + w)) -
            u (z₀ + w) * (w.re * dy v (z₀ + w) - w.im * dx v (z₀ + w))) +
            k (z₀ + w) * ‖U.1 (z₀ + w)‖ ^ 2 * (w.re ^ 2 + w.im ^ 2) * Ival|
          ≤ M_k * ((Kv * (Kux + Kuy) + Ku * (Kvx + Kvy)) * R ^ (m + q_v - (l + 1)) * ‖w‖ ^ (l + 1)) +
            M_k * ((Ku ^ 2 + Kv ^ 2 * R ^ (2 * q_v - 2 * m)) * K_B * R ^ (2 * m + 1)) * ‖w‖ ^ (l + 1) := by
              linarith only [ht, hterm1, hBt]
        _ = K_r * ‖w‖ ^ (l + 1) := by dsimp [K_r]; ring
    obtain ⟨K_r, hKr_nn, hKr⟩ := hrad_O
    have hb_big : ∀ w : ℂ, ‖w‖ ≤ R → |b (z₀ + w)| ≤ K_r * ‖w‖ ^ (l + 1) := fun w hw => by
      have hftc : b (z₀ + w) = ∫ t in (0 : ℝ)..1, dirPow 1 b w (z₀ + (t : ℂ) * w) := by
        have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
            HasDerivAt (fun s : ℝ => b (z₀ + (s : ℂ) * w)) (dirPow 1 b w (z₀ + (t : ℂ) * w)) t :=
          fun t _ => by rw [hdp1_eq]; exact dir_deriv_line hb_cd z₀ w t
        have hc_d : Continuous (fun t : ℝ => dirPow 1 b w (z₀ + (t : ℂ) * w)) :=
          (contDiff_dirPow 1 hb_cd w).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))
        have hi := (intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc_d.intervalIntegrable 0 1)).symm
        have hb_z : b z₀ = 0 := hb₀
        simpa [hb_z] using hi
      rw [hftc, intervalIntegral.integral_of_le zero_le_one]
      have h1 := abs_integral_le_integral_abs (μ := volume.restrict (Set.Ioc (0 : ℝ) 1)) (f := fun t : ℝ => dirPow 1 b w (z₀ + (t : ℂ) * w))
      have h2 : ∫ t in Set.Ioc (0 : ℝ) 1, |dirPow 1 b w (z₀ + (t : ℂ) * w)| ≤ ∫ _ in Set.Ioc (0 : ℝ) 1, K_r * ‖w‖ ^ (l + 1) :=
        setIntegral_mono_on
          (((contDiff_dirPow 1 hb_cd w).continuous.comp (continuous_const.add (Complex.continuous_ofReal.mul continuous_const))).abs.continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self)
          (integrableOn_const (by simp)) measurableSet_Ioc fun t ht => by
            have htw : ‖(t : ℂ) * w‖ = t * ‖w‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht.1.le]
            have hsc : t * dirPow 1 b w (z₀ + (t : ℂ) * w) =
                ((t : ℂ) * w).re * dx b (z₀ + (t : ℂ) * w) + ((t : ℂ) * w).im * dy b (z₀ + (t : ℂ) * w) := by
              rw [hdp1_eq]; simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]; ring
            have hbd := hKr ((t : ℂ) * w) (by rw [htw]; exact (mul_le_of_le_one_left (norm_nonneg w) ht.2).trans hw)
            rw [← hsc, abs_mul, abs_of_pos ht.1, htw, mul_pow, pow_succ' t l,
                show K_r * (t * t ^ l * ‖w‖ ^ (l + 1)) = t * (K_r * t ^ l * ‖w‖ ^ (l + 1)) by ring] at hbd
            have hcancel : |dirPow 1 b w (z₀ + (t : ℂ) * w)| ≤ K_r * t ^ l * ‖w‖ ^ (l + 1) :=
              (mul_le_mul_iff_right₀ ht.1).mp hbd
            have ht1 : t ^ l ≤ 1 := pow_le_one₀ ht.1.le ht.2
            exact hcancel.trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hKr_nn ht1) (pow_nonneg (norm_nonneg w) (l + 1)))
      simpa [Real.volume_Ioc] using h1.trans h2
    obtain ⟨Klb, hKlb, hlb⟩ := taylor_leading_bound l hb_cd z₀ hR (dirPow_van_all hb_van)
    have hdp_zero : ∀ w : ℂ, dirPow l b w z₀ = 0 := fun w => by
      by_contra hne
      have hw_ne : w ≠ 0 := fun h0 => by
        subst h0; exact hne (Finset.sum_eq_zero fun j _ => by
          by_cases hj0 : j = 0
          · subst hj0; simp [show l ≠ 0 by omega]
          · simp [hj0])
      let t₀ : ℝ := min (R / (2 * ‖w‖)) (|dirPow l b w z₀ / (Nat.factorial l : ℝ)| / (2 * (K_r + Klb + 1) * ‖w‖ ^ (l + 1)))
      have ht₀_pos : 0 < t₀ := lt_min (by positivity) (by
        have : 0 < |dirPow l b w z₀ / (Nat.factorial l : ℝ)| := abs_pos.mpr (div_ne_zero hne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)))
        positivity)
      have htw_le : ‖(t₀ : ℂ) * w‖ ≤ R := by
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le]
        have hle := min_le_left (R / (2 * ‖w‖)) (|dirPow l b w z₀ / (Nat.factorial l : ℝ)| / (2 * (K_r + Klb + 1) * ‖w‖ ^ (l + 1)))
        calc t₀ * ‖w‖ ≤ R / (2 * ‖w‖) * ‖w‖ := mul_le_mul_of_nonneg_right hle (norm_nonneg w)
          _ = R / 2 := by field_simp [(norm_pos_iff.mpr hw_ne).ne']
          _ ≤ R := by linarith only [hR]
      have h1 := hb_big ((t₀ : ℂ) * w) htw_le
      have h2 := hlb ((t₀ : ℂ) * w) htw_le
      rw [dirPow_homog l b t₀ w z₀, norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le] at h2
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht₀_pos.le] at h1
      have htri : t₀ ^ l * |dirPow l b w z₀ / (Nat.factorial l : ℝ)| ≤ (K_r + Klb) * (t₀ * ‖w‖) ^ (l + 1) := by
        have h3 := abs_sub_abs_le_abs_sub (t₀ ^ l * (dirPow l b w z₀ / (Nat.factorial l : ℝ))) (b (z₀ + (t₀ : ℂ) * w))
        rw [abs_sub_comm, abs_mul, abs_of_pos (pow_pos ht₀_pos l)] at h3
        have hmul_eq : t₀ ^ l * dirPow l b w z₀ / (Nat.factorial l : ℝ) = t₀ ^ l * (dirPow l b w z₀ / (Nat.factorial l : ℝ)) := by ring
        rw [hmul_eq] at h2
        linarith only [h3, h1, h2]
      rw [mul_pow, pow_succ' t₀ l] at htri
      have hcancel := (mul_le_mul_iff_right₀ (pow_pos ht₀_pos l)).mp
        (by linarith only [htri] : t₀ ^ l * |dirPow l b w z₀ / (Nat.factorial l : ℝ)| ≤ t₀ ^ l * ((K_r + Klb) * t₀ * ‖w‖ ^ (l + 1)))
      have hle2 := min_le_right (R / (2 * ‖w‖)) (|dirPow l b w z₀ / (Nat.factorial l : ℝ)| / (2 * (K_r + Klb + 1) * ‖w‖ ^ (l + 1)))
      have hlt2 : (K_r + Klb) * t₀ * ‖w‖ ^ (l + 1) < |dirPow l b w z₀ / (Nat.factorial l : ℝ)| := by
        have hwp : 0 < ‖w‖ ^ (l + 1) := pow_pos (norm_pos_iff.mpr hw_ne) _
        have hap : 0 < |dirPow l b w z₀ / (Nat.factorial l : ℝ)| := abs_pos.mpr (div_ne_zero hne (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero l)))
        have hsum_nn : 0 ≤ K_r + Klb + 1 := by linarith only [hKr_nn, hKlb]
        calc (K_r + Klb) * t₀ * ‖w‖ ^ (l + 1)
            < (K_r + Klb + 1) * t₀ * ‖w‖ ^ (l + 1) :=
              mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_right (lt_add_one _) ht₀_pos) hwp
          _ ≤ (K_r + Klb + 1) * (|dirPow l b w z₀ / (Nat.factorial l : ℝ)| / (2 * (K_r + Klb + 1) * ‖w‖ ^ (l + 1))) * ‖w‖ ^ (l + 1) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle2 hsum_nn) hwp.le
          _ = |dirPow l b w z₀ / (Nat.factorial l : ℝ)| / 2 := by field_simp [(by positivity : K_r + Klb + 1 ≠ 0), hwp.ne']
          _ < _ := half_lt_self hap
      exact not_lt_of_ge hcancel hlt2
    obtain ⟨i₀, j₀, hij₀, hne₀⟩ := hb_nvan
    let P : Polynomial ℝ := ∑ i ∈ Finset.range (l + 1), Polynomial.monomial i ((Nat.choose l i : ℝ) * dxy i (l - i) b z₀)
    have hP0 : P = 0 := Polynomial.funext fun x => by
      dsimp only [P]
      rw [show Polynomial.eval x _ = ∑ i ∈ Finset.range (l + 1), Polynomial.eval x _ from map_sum (Polynomial.evalRingHom x) _ _, Polynomial.eval_zero]
      have heq := hdp_zero ⟨x, 1⟩; dsimp [dirPow] at heq
      simpa [Polynomial.eval_monomial, mul_assoc, mul_left_comm, mul_comm] using heq
    have hc0 : P.coeff i₀ = 0 := by rw [hP0, Polynomial.coeff_zero]
    rw [show P.coeff i₀ = ∑ i ∈ Finset.range (l + 1), _ from map_sum (Polynomial.lcoeff ℝ i₀) _ _,
        Finset.sum_eq_single i₀] at hc0
    · simp only [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, Finsupp.single_apply] at hc0
      exact hne₀ (by simpa [show l - i₀ = j₀ by omega] using (mul_eq_zero.mp hc0).resolve_left (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'))
    · intro i _ hij; simp [Polynomial.lcoeff_apply, Polynomial.coeff_monomial, hij]
    · intro hh; exact absurd (Finset.mem_range.mpr (by omega)) hh
  let hv_ex : ∃ n : ℕ, ∃ i j : ℕ, i + j = n ∧ dxy i j v z₀ ≠ 0 :=
    ⟨hv_not_big.choose, hv_not_big.choose_spec.1⟩
  let p : ℕ := Nat.find hv_ex
  have hv_van : ∀ i j : ℕ, i + j < p → dxy i j v z₀ = 0 := fun i j hij => by
    by_contra hne; exact Nat.find_min hv_ex hij ⟨i, j, rfl, hne⟩
  have hv_nvan : ∃ i j : ℕ, i + j = p ∧ dxy i j v z₀ ≠ 0 := Nat.find_spec hv_ex
  have hmp_le_l : m + p ≤ l := by
    have h1 : p ≤ hv_not_big.choose := Nat.find_min' _ hv_not_big.choose_spec.1
    omega
  have hm_lt_p : m < p := by
    by_contra hle; push Not at hle
    obtain ⟨i₀, j₀, hij₀, hne₀⟩ := hv_nvan
    by_cases hlt : i₀ + j₀ < m
    · exact hne₀ (hvan i₀ j₀ hlt).2
    · exact hne₀ (dxy_eq_zero_of_dirPow_eq_zero (by omega : i₀ + j₀ = m) hvc0)
  exact rule_out_equal_mod_finish hΩ hc hH hU hel hb_nn hz₀ hb₀ hA1_rad hA2_rad hm hc_pos hvan huc
    hR hcl_sub hl_ge1 hmp_le_l hm_lt_p hv_van hv_nvan (div_nonneg hKb hca_pos.le) hO_B hKBg_nn hO_Bg
    (fun w hw => by have := hI_bd w hw; dsimp only [Irad] at this; simp only [add_sub_cancel_left] at this; exact this)
    hA_O hKu hO_u hKux hO_ux hKuy hO_uy


/-! ### Part 5: Main `MK4` theorem: isolated zero with strictly negative winding & boundary flux -/

theorem zero_set_isolated_neg_deg_local {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hel : LocalEL Ω k a s q H U)
    (hb_nn : ∀ z ∈ Ω, 0 ≤ a z * B U z)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Ω) (hP₁ : U.1 z₁ ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hz₀_fr : z₀ ∈ frontier {z ∈ Ω | a z * B U z = 0}) :
    U.1 z₀ = 0 ∧
    ∃ (r : ℝ) (m : ℕ), 0 < r ∧ 1 ≤ m ∧ Metric.closedBall z₀ r ⊆ Ω ∧
      (∀ z ∈ Metric.closedBall z₀ r, z ≠ z₀ → U.1 z ≠ 0) ∧
      (∀ ζ : ℂ → ℝ, ContDiff ℝ smTop ζ →
        (∀ z : ℂ, ‖z - z₀‖ ≤ r / 2 → ζ z = 1) →
        (∀ z : ℂ, 3 * r / 4 ≤ ‖z - z₀‖ → ζ z = 0) →
        ∫ z in Ω, (B U z * ζ z + (dx (fun w => a w * B U w) z * dx ζ z +
          dy (fun w => a w * B U w) z * dy ζ z) / (k z * ‖U.1 z‖ ^ 2)) =
        2 * Real.pi * (-(m : ℝ))) := by
  have hb₀ : a z₀ * B U z₀ = 0 :=
    (isClosed_eq (hc.2.1.mul (contDiff_B hU)).continuous continuous_const).closure_subset_iff.mpr
      (fun _ (hz : _ ∈ {z | z ∈ Ω ∧ a z * B U z = 0}) => hz.2) hz₀_fr.1
  have hb_nn_cl : ∀ z ∈ closure Ω, 0 ≤ a z * B U z := fun z hz =>
    (isClosed_le continuous_const (hc.2.1.mul (contDiff_B hU)).continuous).closure_subset_iff.mpr
      hb_nn hz
  have hfr_pos : z₀ ∈ frontier {z ∈ Ω | 0 < a z * B U z} :=
    ⟨mem_closure_iff.mpr fun V hV hzV => by
        by_contra hno; push Not at hno
        have hsub : V ∩ Ω ⊆ {z ∈ Ω | a z * B U z = 0} := fun w hw =>
          ⟨hw.2, le_antisymm (not_lt.mp fun hgt => Set.eq_empty_iff_forall_notMem.mp hno w ⟨hw.1, hw.2, hgt⟩) (hb_nn w hw.2)⟩
        exact hz₀_fr.2 (mem_interior.mpr ⟨V ∩ Ω, hsub, hV.inter hΩ.1, hzV, hz₀⟩),
     fun hi => (by simpa [hb₀] using (interior_subset hi).2 : (0 : ℝ) < 0).false⟩
  have hP₀ : U.1 z₀ = 0 := b_eq_zero_implies_P_eq_zero hΩ hc hH hU hel hz₀ hb_nn_cl hb₀ hfr_pos
  refine ⟨hP₀, ?_⟩
  -- Shift to central radial gauge centered at `z₀` (preserves `‖U.1‖`, `B`, `LocalEL`, `a * B`)
  obtain ⟨U', hU'_ok, hU'_el, hnorm_eq, hB_eq, hA1_rad, hA2_rad⟩ := radial_gauge_shift hΩ hc hU hel z₀
  have hP₁' : U'.1 z₁ ≠ 0 := norm_pos_iff.mp (by rw [hnorm_eq]; exact norm_pos_iff.mpr hP₁)
  have hP₀' : U'.1 z₀ = 0 := norm_eq_zero.mp (by rw [hnorm_eq, hP₀, norm_zero])
  have hb'_eq : (fun z => a z * B U' z) = fun z => a z * B U z := funext fun z => by rw [hB_eq z]
  have hb'_nn : ∀ z ∈ Ω, 0 ≤ a z * B U' z := fun z hz => by rw [hB_eq z]; exact hb_nn z hz
  have hb'₀ : a z₀ * B U' z₀ = 0 := by rw [hB_eq z₀]; exact hb₀
  have hz₀_fr' : z₀ ∈ frontier {z ∈ Ω | a z * B U' z = 0} := by
    convert hz₀_fr using 2; ext z; simp [hB_eq z]
  obtain ⟨m, u_c, v_c, hm_ge1, hne_pair, hvan, huc, hvc, R, K, hR, hK, hcl_sub, hrem⟩ :=
    leading_complex_P hΩ hc hU'_ok hU'_el hz₁ hP₁' hz₀ hP₀'
  let C : ℂ := (u_c + Complex.I * v_c) / 2
  let D : ℂ := (starRingEnd ℂ u_c + Complex.I * starRingEnd ℂ v_c) / 2
  have hC_le_D : ‖C‖ ≤ ‖D‖ :=
    rule_out_lt_mod hΩ hc hH hU'_ok hU'_el hb'_nn hz₀ hb'₀
      (fun z => by rw [hA1_rad z]; simp_rw [← hB_eq])
      (fun z => by rw [hA2_rad z]; simp_rw [← hB_eq]) hm_ge1 hvan huc hvc
  have hC_lt_D : ‖C‖ < ‖D‖ := by
    refine lt_of_le_of_ne hC_le_D fun heq => ?_
    have hdet : u_c.re * v_c.im - v_c.re * u_c.im = 0 := by
      have hsq : ‖D‖ ^ 2 - ‖C‖ ^ 2 = 0 := by rw [heq, sub_self]
      have hid : ‖D‖ ^ 2 - ‖C‖ ^ 2 = u_c.re * v_c.im - v_c.re * u_c.im := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, Complex.normSq_apply]
        dsimp [C, D]; simp [Complex.div_ofNat_re, Complex.div_ofNat_im]; ring
      linarith only [hsq, hid]
    -- Choose unit `e : ℂ` so `e * (u_c, v_c)` has second component `0` and first component `≠ 0`!
    obtain ⟨α, u_c', hu_c'_ne, hrot⟩ : ∃ (α : ℝ) (u_c' : ℂ), u_c' ≠ 0 ∧
        let e : ℂ := Complex.exp (Complex.I * (α : ℂ))
        e.re * u_c - e.im * v_c = u_c' ∧ e.im * u_c + e.re * v_c = 0 := by
      by_cases hu0 : u_c = 0
      · have hv0 : v_c ≠ 0 := hne_pair.resolve_left (not_not.mpr hu0)
        refine ⟨Real.pi / 2, -v_c, neg_ne_zero.mpr hv0, ?_, ?_⟩
        · rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_two, Real.sin_pi_div_two, hu0]
          simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_sub]
        · rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by ring,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, Real.cos_pi_div_two, Real.sin_pi_div_two, hu0]
          simp only [Complex.ofReal_zero, Complex.ofReal_one, zero_mul, one_mul, zero_add]
      · have hns_u : u_c.re ^ 2 + u_c.im ^ 2 ≠ 0 := normSq_ne_zero_of_ne hu0
        let t : ℝ := (v_c.re * u_c.re + v_c.im * u_c.im) / (u_c.re ^ 2 + u_c.im ^ 2)
        have hvc_eq : v_c = (t : ℂ) * u_c := by
          apply Complex.ext
          · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
            dsimp [t]; field_simp [hns_u]; linear_combination -u_c.im * hdet
          · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
            dsimp [t]; field_simp [hns_u]; linear_combination u_c.re * hdet
        let α : ℝ := -Real.arctan t
        have hc_α : Real.cos α = (Real.sqrt (1 + t ^ 2))⁻¹ := by dsimp [α]; rw [Real.cos_neg, Real.cos_arctan, one_div]
        have hs_α : Real.sin α = -t / Real.sqrt (1 + t ^ 2) := by
          dsimp [α]; rw [Real.sin_neg, Real.sin_arctan]; ring
        have hsq_p : 0 < Real.sqrt (1 + t ^ 2) := Real.sqrt_pos.mpr (by positivity)
        refine ⟨α, ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) * u_c, mul_ne_zero (Complex.ofReal_ne_zero.mpr hsq_p.ne') hu0, ?_, ?_⟩
        · rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc_α, hs_α, hvc_eq]
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hsq_p.ne']
          rw [show ((Real.sqrt (1 + t ^ 2) : ℝ) : ℂ) ^ 2 = ((1 + t ^ 2 : ℝ) : ℂ) by
            rw [← Complex.ofReal_pow, Real.sq_sqrt (by positivity)]]; push_cast; ring
        · rw [show Complex.I * (α : ℂ) = (α : ℂ) * Complex.I by ring,
            Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc_α, hs_α, hvc_eq]
          push_cast; field_simp [Complex.ofReal_ne_zero.mpr hsq_p.ne']; ring
    obtain ⟨hU1_ok, hU1_el, hU1_norm, hU1_B, hU1_A1, hU1_A2⟩ := rotate_field_phase hΩ hU'_ok hU'_el α
    let e : ℂ := Complex.exp (Complex.I * (α : ℂ))
    let U₁ : Field := (fun z => e * U'.1 z, U'.2.1, U'.2.2)
    have hU1_lin : ∀ {f1 f2 : ℂ → ℝ} (c1 c2 : ℝ) (i j : ℕ), ContDiff ℝ smTop f1 → ContDiff ℝ smTop f2 →
        dxy i j (fun z => c1 * f1 z + c2 * f2 z) z₀ = c1 * dxy i j f1 z₀ + c2 * dxy i j f2 z₀ := by
      intro f1 f2 c1 c2 i j hf1 hf2
      have hsc_x : ∀ (α' : ℝ) {g : ℂ → ℝ}, ContDiff ℝ smTop g → dx (fun z => α' * g z) = fun z => α' * dx g z :=
        fun α' {g} hg => funext fun z => by
          rw [dx_eq_fderiv ((hg.differentiable smTop_ne_zero z).hasFDerivAt.const_mul α').differentiableAt,
              ((hg.differentiable smTop_ne_zero z).hasFDerivAt.const_mul α').fderiv, smul_apply, smul_eq_mul,
              ← dx_eq_fderiv (hg.differentiable smTop_ne_zero z)]
      have hsc_y : ∀ (α' : ℝ) {g : ℂ → ℝ}, ContDiff ℝ smTop g → dy (fun z => α' * g z) = fun z => α' * dy g z :=
        fun α' {g} hg => funext fun z => by
          rw [dy_eq_fderiv ((hg.differentiable smTop_ne_zero z).hasFDerivAt.const_mul α').differentiableAt,
              ((hg.differentiable smTop_ne_zero z).hasFDerivAt.const_mul α').fderiv, smul_apply, smul_eq_mul,
              ← dy_eq_fderiv (hg.differentiable smTop_ne_zero z)]
      have hdx_s : ∀ {g1 g2 : ℂ → ℝ}, ContDiff ℝ smTop g1 → ContDiff ℝ smTop g2 →
          dx (fun z => g1 z + g2 z) = fun z => dx g1 z + dx g2 z := fun {g1 g2} hg1 hg2 => funext fun z => by
        have hfd := (hg1.differentiable smTop_ne_zero z).hasFDerivAt.add (hg2.differentiable smTop_ne_zero z).hasFDerivAt
        rw [show dx (fun z => g1 z + g2 z) z = fderiv ℝ (g1 + g2) z 1 from dx_eq_fderiv hfd.differentiableAt,
            hfd.fderiv, add_apply,
            ← dx_eq_fderiv (hg1.differentiable smTop_ne_zero z), ← dx_eq_fderiv (hg2.differentiable smTop_ne_zero z)]
      have hdy_s : ∀ {g1 g2 : ℂ → ℝ}, ContDiff ℝ smTop g1 → ContDiff ℝ smTop g2 →
          dy (fun z => g1 z + g2 z) = fun z => dy g1 z + dy g2 z := fun {g1 g2} hg1 hg2 => funext fun z => by
        have hfd := (hg1.differentiable smTop_ne_zero z).hasFDerivAt.add (hg2.differentiable smTop_ne_zero z).hasFDerivAt
        rw [show dy (fun z => g1 z + g2 z) z = fderiv ℝ (g1 + g2) z Complex.I from dy_eq_fderiv hfd.differentiableAt,
            hfd.fderiv, add_apply,
            ← dy_eq_fderiv (hg1.differentiable smTop_ne_zero z), ← dy_eq_fderiv (hg2.differentiable smTop_ne_zero z)]
      have hiy : ∀ k : ℕ, dy^[k] (fun z => c1 * f1 z + c2 * f2 z) = fun z => c1 * dy^[k] f1 z + c2 * dy^[k] f2 z := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih, hdy_s (contDiff_const.mul (contDiff_dy_iter k hf1)) (contDiff_const.mul (contDiff_dy_iter k hf2)),
              hsc_y c1 (contDiff_dy_iter k hf1), hsc_y c2 (contDiff_dy_iter k hf2)]
          ext z; simp [Function.iterate_succ_apply']
      have hix : ∀ k : ℕ, dx^[k] (fun z => c1 * dy^[j] f1 z + c2 * dy^[j] f2 z) =
          fun z => c1 * dx^[k] (dy^[j] f1) z + c2 * dx^[k] (dy^[j] f2) z := fun k => by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply', ih,
              hdx_s (contDiff_const.mul (contDiff_dx_iter k (contDiff_dy_iter j hf1))) (contDiff_const.mul (contDiff_dx_iter k (contDiff_dy_iter j hf2))),
              hsc_x c1 (contDiff_dx_iter k (contDiff_dy_iter j hf1)), hsc_x c2 (contDiff_dx_iter k (contDiff_dy_iter j hf2))]
          ext z; simp [Function.iterate_succ_apply']
      dsimp [dxy]; rw [hiy j]; exact congrFun (hix i) z₀
    have hre1 : (fun z => (U₁.1 z).re) = fun z => e.re * (U'.1 z).re + (-e.im) * (U'.1 z).im := funext fun z => by
      dsimp [U₁]; simp [Complex.mul_re]; ring
    have him1 : (fun z => (U₁.1 z).im) = fun z => e.im * (U'.1 z).re + e.re * (U'.1 z).im := funext fun z => by
      dsimp [U₁]; simp [Complex.mul_im]; ring
    have hvan1 : ∀ i j : ℕ, i + j < m → dxy i j (fun z => (U₁.1 z).re) z₀ = 0 ∧ dxy i j (fun z => (U₁.1 z).im) z₀ = 0 :=
      fun i j hij => ⟨by rw [hre1, hU1_lin _ _ i j (contDiff_re hU'_ok.1) (contDiff_im hU'_ok.1), (hvan i j hij).1, (hvan i j hij).2]; ring,
                      by rw [him1, hU1_lin _ _ i j (contDiff_re hU'_ok.1) (contDiff_im hU'_ok.1), (hvan i j hij).1, (hvan i j hij).2]; ring⟩
    have huc1 : ∀ w : ℂ, dirPow m (fun z => (U₁.1 z).re) w z₀ / (Nat.factorial m : ℝ) =
        (((‖u_c'‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.arg u_c' : ℝ) : ℂ)) * w ^ m).re := fun w => by
      have hlin_dp : dirPow m (fun z => (U₁.1 z).re) w z₀ = e.re * dirPow m (fun z => (U'.1 z).re) w z₀ - e.im * dirPow m (fun z => (U'.1 z).im) w z₀ := by
        dsimp [dirPow]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [hre1, hU1_lin _ _ j (m - j) (contDiff_re hU'_ok.1) (contDiff_im hU'_ok.1)]; ring
      rw [hlin_dp, sub_div, mul_div_assoc, mul_div_assoc, huc w, hvc w]
      have hpol : ((‖u_c'‖ : ℝ) : ℂ) * Complex.exp (Complex.I * ((Complex.arg u_c' : ℝ) : ℂ)) = u_c' := by
        have := Complex.norm_mul_exp_arg_mul_I u_c'; rw [mul_comm Complex.I]; exact this
      rw [hpol, ← hrot.1]; simp [Complex.mul_re]; ring
    have hvc1 : ∀ w : ℂ, dirPow m (fun z => (U₁.1 z).im) w z₀ = 0 := fun w => by
      have hlin_dp : dirPow m (fun z => (U₁.1 z).im) w z₀ = e.im * dirPow m (fun z => (U'.1 z).re) w z₀ + e.re * dirPow m (fun z => (U'.1 z).im) w z₀ := by
        dsimp [dirPow]; rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [him1, hU1_lin _ _ j (m - j) (contDiff_re hU'_ok.1) (contDiff_im hU'_ok.1)]; ring
      have hd : dirPow m (fun z => (U₁.1 z).im) w z₀ / (Nat.factorial m : ℝ) = 0 := by
        rw [hlin_dp, add_div, mul_div_assoc, mul_div_assoc, huc w, hvc w]
        have : e.im * (u_c * w ^ m).re + e.re * (v_c * w ^ m).re = ((e.im * u_c + e.re * v_c) * w ^ m).re := by
          simp [Complex.mul_re]; ring
        rw [this, hrot.2, zero_mul, Complex.zero_re]
      exact (div_eq_zero_iff.mp hd).resolve_right (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))
    exact rule_out_equal_mod hΩ hc hH hU1_ok hU1_el (fun z hz => by rw [hU1_B z]; exact hb'_nn z hz)
      hz₀ (by convert hz₀_fr' using 2; ext z; simp [hU1_B z])
      (by rw [hU1_B z₀]; exact hb'₀)
      (fun z => by rw [hU1_A1 z, hA1_rad z]; simp_rw [hU1_B, hB_eq])
      (fun z => by rw [hU1_A2 z, hA2_rad z]; simp_rw [hU1_B, hB_eq])
      hm_ge1 (norm_pos_iff.mpr hu_c'_ne) hvan1 huc1 hvc1
  -- Apply `phase_winding_of_dominant` and `boundary_flux_eq_winding` on `U'` (same `B`, `‖U'.1‖`, `a * B` as `U`!)
  obtain ⟨r, hr_pos, hr_le_R, hne_r, hwind⟩ := phase_winding_of_dominant hU'_ok.1 hC_lt_D hR hK hrem
  refine ⟨r, m, hr_pos, hm_ge1, (Metric.closedBall_subset_closedBall hr_le_R).trans hcl_sub,
    fun z hzr hz0 => norm_pos_iff.mp (by rw [← hnorm_eq]; exact norm_pos_iff.mpr (hne_r z hzr hz0)),
    fun ζ hζ hζ_in hζ_out => ?_⟩
  have hflux := boundary_flux_eq_winding hΩ hc hH hU'_ok hU'_el hr_pos
    ((Metric.closedBall_subset_closedBall hr_le_R).trans hcl_sub) hne_r hwind hζ hζ_in hζ_out
  simp only [hB_eq, hnorm_eq] at hflux
  rw [hflux]; cases m with | zero => simp | succ m' => simp [Int.negSucc_eq]

theorem zero_set_isolated_neg_deg {Ω : Set ℂ} {k a s q H : ℂ → ℝ} {h : ℝ} {U : Field}
    (hΩ : SmoothDom Ω) (hc : CoeffsOk Ω k a s q H) (hH : ∀ z ∈ closure Ω, H z = h)
    (hU : okS U) (hmin : ∀ W, okS W → energy Ω k a s q H U ≤ energy Ω k a s q H W)
    (hb_nn : ∀ z ∈ Ω, 0 ≤ a z * B U z)
    {z₁ : ℂ} (hz₁ : z₁ ∈ Ω) (hP₁ : U.1 z₁ ≠ 0)
    {z₀ : ℂ} (hz₀ : z₀ ∈ Ω) (hz₀_fr : z₀ ∈ frontier {z ∈ Ω | a z * B U z = 0}) :
    U.1 z₀ = 0 ∧
    ∃ (r : ℝ) (m : ℕ), 0 < r ∧ 1 ≤ m ∧ Metric.closedBall z₀ r ⊆ Ω ∧
      (∀ z ∈ Metric.closedBall z₀ r, z ≠ z₀ → U.1 z ≠ 0) ∧
      (∀ ζ : ℂ → ℝ, ContDiff ℝ smTop ζ →
        (∀ z : ℂ, ‖z - z₀‖ ≤ r / 2 → ζ z = 1) →
        (∀ z : ℂ, 3 * r / 4 ≤ ‖z - z₀‖ → ζ z = 0) →
        ∫ z in Ω, (B U z * ζ z + (dx (fun w => a w * B U w) z * dx ζ z +
          dy (fun w => a w * B U w) z * dy ζ z) / (k z * ‖U.1 z‖ ^ 2)) =
        2 * Real.pi * (-(m : ℝ))) :=
  zero_set_isolated_neg_deg_local hΩ hc hH hU (localEL_of_min hΩ hc hU hmin) hb_nn hz₁ hP₁ hz₀ hz₀_fr

end StrictPos
end GeoFreeBdy
