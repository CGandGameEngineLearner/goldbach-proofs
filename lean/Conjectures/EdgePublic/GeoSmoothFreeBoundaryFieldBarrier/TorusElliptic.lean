import Mathlib
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.Defs
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusSobolev
import Conjectures.EdgePublic.GeoSmoothFreeBoundaryFieldBarrier.TorusFourier

open MeasureTheory Filter Topology BigOperators

namespace GeoFreeBdy
namespace TorusH

/-! ### Extra Sobolev algebra lemmas for `m = 0, 1` and conjugation / real-imag parts -/

lemma wt_neg (k : ℤ × ℤ) : wt (-k) = wt k := by
  unfold wt; simp

lemma inHs_conj {m : ℕ} {c : ℤ × ℤ → ℂ} (hc : InHs m c) :
    InHs m (fun k => starRingEnd ℂ (c (-k))) :=
  ((Equiv.neg (ℤ × ℤ)).summable_iff.mpr hc).congr fun k => by
    simp only [Function.comp_apply, Equiv.neg_apply, wt_neg, Complex.norm_conj]

lemma inHs_neg_fun {m : ℕ} {c : ℤ × ℤ → ℂ} (hc : InHs m c) :
    InHs m (fun k => -c k) :=
  hc.congr fun k => by simp

lemma inHs_sub {m : ℕ} {a b : ℤ × ℤ → ℂ} (ha : InHs m a) (hb : InHs m b) :
    InHs m (fun k => a k - b k) :=
  (inHs_add ha (inHs_neg_fun hb)).congr fun k => by simp [sub_eq_add_neg]

private lemma conj_e2 (k : ℤ × ℤ) (p : ℝ × ℝ) : starRingEnd ℂ (e2 k p) = e2 (-k) p := by
  have hc1 : ∀ (n : ℤ) (t : ℝ), starRingEnd ℂ (e1 n t) = e1 (-n) t := fun n t => by
    unfold e1; rw [← Complex.exp_conj]; congr 1
    simp only [map_mul, Complex.conj_I, Complex.conj_ofReal, Int.cast_neg]
    push_cast; ring
  unfold e2; rw [map_mul, hc1, hc1]; rfl

lemma inHs_re {m : ℕ} {f : ℝ × ℝ → ℂ} (hf_int : Integrable f μT2) (hf : InHs m (fcoeff2 f)) :
    InHs m (fcoeff2 (fun p => ((f p).re : ℂ))) := by
  have heq : fcoeff2 (fun p => ((f p).re : ℂ)) =
      fun k => (1 / 2 : ℂ) * (fcoeff2 f k + starRingEnd ℂ (fcoeff2 f (-k))) := by
    ext k; unfold fcoeff2
    have hre : ∀ p, e2 (-k) p * ((f p).re : ℂ) =
        (1 / 2 : ℂ) * (e2 (-k) p * f p + starRingEnd ℂ (e2 k p * f p)) := fun p => by
      rw [map_mul, conj_e2 k p, ← mul_add, Complex.add_conj]; push_cast; ring
    rw [show (fun p => e2 (-k) p * (fun p => ((f p).re : ℂ)) p) =
        fun p => (1 / 2 : ℂ) * (e2 (-k) p * f p + starRingEnd ℂ (e2 k p * f p)) from funext hre]
    rw [integral_const_mul, mul_left_comm]
    congr 1
    have hi : Integrable (fun p => e2 (-k) p * f p) μT2 := integrable_e2_mul hf_int (-k)
    have hi1 : Integrable (fun p => e2 k p * f p) μT2 := integrable_e2_mul hf_int k
    have hi2 : Integrable (fun p => starRingEnd ℂ (e2 k p * f p)) μT2 :=
      Complex.conjCLE.toContinuousLinearMap.integrable_comp hi1
    rw [integral_add hi hi2, show ∫ p, starRingEnd ℂ (e2 k p * f p) ∂μT2 =
      starRingEnd ℂ (∫ p, e2 k p * f p ∂μT2) from Complex.conjCLE.integral_comp_comm _]
    rw [mul_add, map_mul, map_inv₀, Complex.conj_ofReal, neg_neg]
  rw [heq]
  exact inHs_smul _ (inHs_add hf (inHs_conj hf))

lemma inHs_im {m : ℕ} {f : ℝ × ℝ → ℂ} (hf_int : Integrable f μT2) (hf : InHs m (fcoeff2 f)) :
    InHs m (fcoeff2 (fun p => ((f p).im : ℂ))) := by
  have heq : (fun p => ((f p).im : ℂ)) = fun p => ((-Complex.I * f p).re : ℂ) :=
    funext fun p => by simp [Complex.mul_re]
  rw [heq]
  exact inHs_re (hf_int.const_mul (-Complex.I)) (by
    have : fcoeff2 (fun p => -Complex.I * f p) = fun k => -Complex.I * fcoeff2 f k :=
      funext fun k => fcoeff2_smul (-Complex.I) f k
    rw [this]; exact inHs_smul (-Complex.I) hf)

private lemma summable_double_conv {u v : ℤ × ℤ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k)
    (hu : Summable u) (hv : Summable v) :
    Summable (fun k : ℤ × ℤ => ∑' j : ℤ × ℤ, u j * v (k - j)) := by
  refine summable_of_sum_le (c := (∑' j, u j) * ∑' x, v x)
    (fun k => tsum_nonneg fun j => mul_nonneg (hu_nn j) (hv_nn _)) fun s => ?_
  have hs_j : ∀ k ∈ s, Summable (fun j => u j * v (k - j)) := fun k _ =>
    Summable.of_nonneg_of_le (fun j => mul_nonneg (hu_nn j) (hv_nn _))
      (fun j => mul_le_mul_of_nonneg_left (hv.le_tsum (k - j) (fun _ _ => hv_nn _)) (hu_nn j))
      (hu.mul_right _)
  rw [← Summable.tsum_finsetSum hs_j]
  have hpt : ∀ j : ℤ × ℤ, ∑ k ∈ s, u j * v (k - j) ≤ u j * ∑' x, v x := fun j => by
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (hu_nn j)
    have hinj : Set.InjOn (fun k : ℤ × ℤ => k - j) s := fun a _ b _ h => sub_left_inj.mp h
    calc ∑ k ∈ s, v (k - j) = ∑ x ∈ s.image (fun k => k - j), v x :=
          (Finset.sum_image (f := v) hinj).symm
      _ ≤ ∑' x, v x := hv.sum_le_tsum _ (fun _ _ => hv_nn _)
  calc ∑' j, ∑ k ∈ s, u j * v (k - j)
      ≤ ∑' j, u j * ∑' x, v x := (summable_sum hs_j).tsum_le_tsum hpt (hu.mul_right _)
    _ = (∑' j, u j) * ∑' x, v x := tsum_mul_right

/-- Multiplying an `H^m` sequence by a smooth (`H^{m+2}`) sequence preserves `H^m` for ALL `m : ℕ`! -/
lemma inHs_conv_smooth_left {m : ℕ} {a b : ℤ × ℤ → ℂ}
    (ha : InHs (m + 2) a) (hb : InHs m b) :
    InHs m (fun k => ∑' j : ℤ × ℤ, a j * b (k - j)) := by
  have ha1 : Summable (fun j => ‖a j‖) := summable_norm_of_inHs (by omega) ha
  have ha_w2 : InHs 2 (fun j => ((Real.sqrt (wt j ^ m) : ℝ) : ℂ) * a j) :=
    ha.congr fun j => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
        Real.sq_sqrt (pow_nonneg (wt_pos j).le m), pow_add]; ring
  have ha_w1 : Summable (fun j => Real.sqrt (wt j ^ m) * ‖a j‖) :=
    (summable_norm_of_inHs le_rfl ha_w2).congr fun j => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  have hb0 : Summable (fun j => ‖b j‖ ^ 2) := (inHs_mono (Nat.zero_le m) hb).congr fun j => by simp
  have hbw : Summable (fun j => (Real.sqrt (wt j ^ m) * ‖b j‖) ^ 2) :=
    hb.congr fun j => by rw [mul_pow, Real.sq_sqrt (pow_nonneg (wt_pos j).le m)]
  have h1 := summable_conv_l1_l2 (fun j => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (a j)))
    (fun j => norm_nonneg (b j)) ha_w1 hb0
  have h2 := summable_conv_l1_l2 (fun j => norm_nonneg (a j))
    (fun j => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (b j))) ha1 hbw
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (wt_pos k).le m) (sq_nonneg _)) (fun k => ?_)
    ((h1.add h2).mul_left (2 * (4 : ℝ) ^ m))
  have hsq_wt : ∀ j : ℤ × ℤ, Real.sqrt (wt k ^ m) ≤
      (2 : ℝ) ^ m * (Real.sqrt (wt j ^ m) + Real.sqrt (wt (k - j) ^ m)) := fun j => by
    have hpow := wt_pow_le_add m k j
    have hrhs : wt j ^ m + wt (k - j) ^ m ≤ (Real.sqrt (wt j ^ m) + Real.sqrt (wt (k - j) ^ m)) ^ 2 := by
      rw [add_sq, Real.sq_sqrt (pow_nonneg (wt_pos j).le m), Real.sq_sqrt (pow_nonneg (wt_pos (k - j)).le m)]
      nlinarith [Real.sqrt_nonneg (wt j ^ m), Real.sqrt_nonneg (wt (k - j) ^ m)]
    have hsq_l : wt k ^ m ≤ ((2 : ℝ) ^ m * (Real.sqrt (wt j ^ m) + Real.sqrt (wt (k - j) ^ m))) ^ 2 := by
      rw [mul_pow, show ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m by rw [← pow_mul, mul_comm, pow_mul]; norm_num]
      exact hpow.trans (mul_le_mul_of_nonneg_left hrhs (by positivity))
    exact (Real.sqrt_le_sqrt hsq_l).trans_eq (Real.sqrt_sq (by positivity))
  have hs_ab : Summable (fun j => ‖a j‖ * ‖b (k - j)‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun j => by
        have hbd : ‖b (k - j)‖ ≤ ∑' x, ‖b x‖ ^ 2 + 1 := by
          have := hb0.le_tsum (k - j) (fun _ _ => sq_nonneg _)
          nlinarith [sq_nonneg (‖b (k - j)‖ - 1)]
        exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)) (ha1.mul_right _)
  have hs_t1 : Summable (fun j => (Real.sqrt (wt j ^ m) * ‖a j‖) * ‖b (k - j)‖) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun j => by
        have hbd : ‖b (k - j)‖ ≤ ∑' x, ‖b x‖ ^ 2 + 1 := by
          have := hb0.le_tsum (k - j) (fun _ _ => sq_nonneg _)
          nlinarith [sq_nonneg (‖b (k - j)‖ - 1)]
        exact mul_le_mul_of_nonneg_left hbd (by positivity)) (ha_w1.mul_right _)
  have hs_t2 : Summable (fun j => ‖a j‖ * (Real.sqrt (wt (k - j) ^ m) * ‖b (k - j)‖)) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun j => by
        have hbd : Real.sqrt (wt (k - j) ^ m) * ‖b (k - j)‖ ≤ ∑' x, (Real.sqrt (wt x ^ m) * ‖b x‖) ^ 2 + 1 := by
          have := hbw.le_tsum (k - j) (fun _ _ => sq_nonneg _)
          nlinarith [sq_nonneg (Real.sqrt (wt (k - j) ^ m) * ‖b (k - j)‖ - 1)]
        exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)) (ha1.mul_right _)
  have hnorm_sum : ‖∑' j, a j * b (k - j)‖ ≤ ∑' j, ‖a j‖ * ‖b (k - j)‖ :=
    (norm_tsum_le_tsum_norm (hs_ab.congr fun j => (norm_mul _ _).symm)).trans_eq
      (tsum_congr fun j => norm_mul _ _)
  have hmul_le : Real.sqrt (wt k ^ m) * ‖∑' j, a j * b (k - j)‖ ≤
      (2 : ℝ) ^ m * ((∑' j, (Real.sqrt (wt j ^ m) * ‖a j‖) * ‖b (k - j)‖) +
        (∑' j, ‖a j‖ * (Real.sqrt (wt (k - j) ^ m) * ‖b (k - j)‖))) := by
    rw [← hs_t1.tsum_add hs_t2, ← tsum_mul_left]
    calc Real.sqrt (wt k ^ m) * ‖∑' j, a j * b (k - j)‖
        ≤ Real.sqrt (wt k ^ m) * ∑' j, ‖a j‖ * ‖b (k - j)‖ :=
          mul_le_mul_of_nonneg_left hnorm_sum (Real.sqrt_nonneg _)
      _ = ∑' j, Real.sqrt (wt k ^ m) * (‖a j‖ * ‖b (k - j)‖) := (tsum_mul_left).symm
      _ ≤ ∑' j, (2 : ℝ) ^ m * ((Real.sqrt (wt j ^ m) * ‖a j‖) * ‖b (k - j)‖ +
            ‖a j‖ * (Real.sqrt (wt (k - j) ^ m) * ‖b (k - j)‖)) :=
          (hs_ab.mul_left _).tsum_le_tsum (fun j => by
            have := mul_le_mul_of_nonneg_right (hsq_wt j) (mul_nonneg (norm_nonneg (a j)) (norm_nonneg (b (k - j))))
            linarith) ((hs_t1.add hs_t2).mul_left _)
  have hsq := pow_le_pow_left₀ (by positivity) hmul_le 2
  rw [mul_pow, Real.sq_sqrt (pow_nonneg (wt_pos k).le m), mul_pow] at hsq
  have h2m : ((2 : ℝ) ^ m) ^ 2 = (4 : ℝ) ^ m := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have hle_ab : ∀ x y : ℝ, (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := fun x y => by nlinarith [sq_nonneg (x - y)]
  exact hsq.trans (by
    rw [h2m]
    calc (4 : ℝ) ^ m * _ ≤ (4 : ℝ) ^ m * (2 * _) :=
          mul_le_mul_of_nonneg_left (hle_ab _ _) (by positivity)
      _ = 2 * (4 : ℝ) ^ m * _ := by ring)

/-- `H¹ · H¹ ⊆ L²` on `ℤ × ℤ` (elementary AM-GM + Cauchy-Schwarz, using `∑ wt⁻² < ∞`). -/
lemma summable_conv_h1_h1 {u v : ℤ × ℤ → ℝ}
    (hu_nn : ∀ k, 0 ≤ u k) (hv_nn : ∀ k, 0 ≤ v k)
    (hu : Summable (fun k => wt k * u k ^ 2)) (hv : Summable (fun k => wt k * v k ^ 2)) :
    Summable (fun k : ℤ × ℤ => (∑' j : ℤ × ℤ, u j * v (k - j)) ^ 2) := by
  let C0 : ℝ := ∑' x : ℤ × ℤ, (wt x ^ 2)⁻¹
  have hC0_nn : 0 ≤ C0 := tsum_nonneg fun x => by positivity
  have hsum_w : ∀ k : ℤ × ℤ, Summable (fun j : ℤ × ℤ => (wt j)⁻¹ * (wt (k - j))⁻¹) ∧
      ∑' j : ℤ × ℤ, (wt j)⁻¹ * (wt (k - j))⁻¹ ≤ C0 := fun k => by
    have hshift : Summable (fun j : ℤ × ℤ => (wt (k - j) ^ 2)⁻¹) :=
      (Equiv.subLeft k).summable_iff.mpr summable_inv_wt_sq
    have hle : ∀ j : ℤ × ℤ, (wt j)⁻¹ * (wt (k - j))⁻¹ ≤ (1 / 2 : ℝ) * ((wt j ^ 2)⁻¹ + (wt (k - j) ^ 2)⁻¹) :=
      fun j => by
        rw [← inv_pow, ← inv_pow]
        nlinarith [sq_nonneg ((wt j)⁻¹ - (wt (k - j))⁻¹)]
    have hs := Summable.of_nonneg_of_le (fun j => by positivity [wt_pos j, wt_pos (k - j)]) hle
      ((summable_inv_wt_sq.add hshift).mul_left (1 / 2))
    refine ⟨hs, ?_⟩
    calc ∑' j, (wt j)⁻¹ * (wt (k - j))⁻¹
        ≤ ∑' j, (1 / 2 : ℝ) * ((wt j ^ 2)⁻¹ + (wt (k - j) ^ 2)⁻¹) :=
          hs.tsum_le_tsum hle ((summable_inv_wt_sq.add hshift).mul_left (1 / 2))
      _ = (1 / 2 : ℝ) * (C0 + ∑' j, (wt (k - j) ^ 2)⁻¹) := by
          rw [tsum_mul_left, summable_inv_wt_sq.tsum_add hshift]
      _ = C0 := by
          have : ∑' j, (wt (k - j) ^ 2)⁻¹ = C0 :=
            (Equiv.subLeft k).tsum_eq (fun x => (wt x ^ 2)⁻¹)
          rw [this]; ring
  have hle_pt : ∀ k : ℤ × ℤ,
      (∑' j, u j * v (k - j)) ^ 2 ≤ C0 * ∑' j, (wt j * u j ^ 2) * (wt (k - j) * v (k - j) ^ 2) := fun k => by
    have hsw := (hsum_w k).1
    have hsu : Summable (fun j => (wt j * u j ^ 2) * (wt (k - j) * v (k - j) ^ 2)) :=
      Summable.of_nonneg_of_le (fun j => by positivity [wt_pos j, wt_pos (k - j)])
        (fun j => mul_le_mul_of_nonneg_left (hv.le_tsum (k - j) fun x _ => by positivity [wt_pos x])
          (by positivity [wt_pos j])) (hu.mul_right _)
    have hs_uv : Summable (fun j => u j * v (k - j)) :=
      Summable.of_nonneg_of_le (fun j => mul_nonneg (hu_nn j) (hv_nn _))
        (fun j => by
          have hp1 : 0 < wt j := wt_pos j
          have hp2 : 0 < wt (k - j) := wt_pos (k - j)
          have hsq := sq_nonneg (Real.sqrt ((wt j)⁻¹ * (wt (k - j))⁻¹) -
            Real.sqrt ((wt j * u j ^ 2) * (wt (k - j) * v (k - j) ^ 2)))
          have hprod : Real.sqrt ((wt j)⁻¹ * (wt (k - j))⁻¹) *
              Real.sqrt ((wt j * u j ^ 2) * (wt (k - j) * v (k - j) ^ 2)) = u j * v (k - j) := by
            rw [← Real.sqrt_mul (by positivity)]
            have heq : (wt j)⁻¹ * (wt (k - j))⁻¹ * (wt j * u j ^ 2 * (wt (k - j) * v (k - j) ^ 2)) =
                (u j * v (k - j)) ^ 2 := by field_simp [hp1.ne', hp2.ne']
            rw [heq, Real.sqrt_sq (mul_nonneg (hu_nn j) (hv_nn _))]
          rw [sub_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)] at hsq
          have hsq' : 0 ≤ (wt j)⁻¹ * (wt (k - j))⁻¹ - 2 * (u j * v (k - j)) +
              wt j * u j ^ 2 * (wt (k - j) * v (k - j) ^ 2) := by
            have := hsq; linarith [hprod]
          linarith)
        ((hsw.add hsu).mul_left (1 / 2))
    have hcs_fin : ∀ s : Finset (ℤ × ℤ),
        (∑ j ∈ s, u j * v (k - j)) ^ 2 ≤
          (∑ j ∈ s, (wt j)⁻¹ * (wt (k - j))⁻¹) *
          ∑ j ∈ s, (wt j * u j ^ 2) * (wt (k - j) * v (k - j) ^ 2) := fun s => by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq s
        (fun j => Real.sqrt ((wt j)⁻¹ * (wt (k - j))⁻¹))
        (fun j => Real.sqrt ((wt j * u j ^ 2) * (wt (k - j) * v (k - j) ^ 2)))
      have heq_l : ∀ j, Real.sqrt ((wt j)⁻¹ * (wt (k - j))⁻¹) *
          Real.sqrt ((wt j * u j ^ 2) * (wt (k - j) * v (k - j) ^ 2)) = u j * v (k - j) := fun j => by
        rw [← Real.sqrt_mul (by positivity [wt_pos j, wt_pos (k - j)])]
        have heq : (wt j)⁻¹ * (wt (k - j))⁻¹ * (wt j * u j ^ 2 * (wt (k - j) * v (k - j) ^ 2)) =
            (u j * v (k - j)) ^ 2 := by field_simp [(wt_pos j).ne', (wt_pos (k - j)).ne']
        rw [heq, Real.sqrt_sq (mul_nonneg (hu_nn j) (hv_nn _))]
      simp_rw [heq_l] at h1
      have hs1 : ∀ j, Real.sqrt ((wt j)⁻¹ * (wt (k - j))⁻¹) ^ 2 = (wt j)⁻¹ * (wt (k - j))⁻¹ :=
        fun j => Real.sq_sqrt (mul_nonneg (inv_nonneg.mpr (wt_pos j).le) (inv_nonneg.mpr (wt_pos (k - j)).le))
      have hs2 : ∀ j, Real.sqrt ((wt j * u j ^ 2) * (wt (k - j) * v (k - j) ^ 2)) ^ 2 =
          (wt j * u j ^ 2) * (wt (k - j) * v (k - j) ^ 2) :=
        fun j => Real.sq_sqrt (mul_nonneg (mul_nonneg (wt_pos j).le (sq_nonneg _)) (mul_nonneg (wt_pos (k - j)).le (sq_nonneg _)))
      simp_rw [hs1, hs2] at h1; exact h1
    have hlim := le_of_tendsto_of_tendsto (Filter.Tendsto.pow hs_uv.hasSum 2)
      (Filter.Tendsto.mul hsw.hasSum hsu.hasSum) (Filter.Eventually.of_forall hcs_fin)
    exact hlim.trans (mul_le_mul_of_nonneg_right (hsum_w k).2
      (tsum_nonneg fun j => by positivity [wt_pos j, wt_pos (k - j)]))
  have hdbl := summable_double_conv (fun j => by positivity [wt_pos j]) (fun j => by positivity [wt_pos j]) hu hv
  exact Summable.of_nonneg_of_le (fun _ => sq_nonneg _) hle_pt (hdbl.mul_left C0)

private lemma sqrt_wt_le_two_add (k j : ℤ × ℤ) :
    Real.sqrt (wt k) ≤ 2 * (Real.sqrt (wt j) + Real.sqrt (wt (k - j))) := by
  have hs := wt_sub_le k j
  have hr : wt j + wt (k - j) ≤ (Real.sqrt (wt j) + Real.sqrt (wt (k - j))) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (wt_pos j).le, Real.sq_sqrt (wt_pos (k - j)).le]
    nlinarith [Real.sqrt_nonneg (wt j), Real.sqrt_nonneg (wt (k - j))]
  exact (Real.sqrt_le_sqrt (show wt k ≤ (2 * (Real.sqrt (wt j) + Real.sqrt (wt (k - j)))) ^ 2 by nlinarith)).trans_eq
    (Real.sqrt_sq (mul_nonneg (by norm_num) (add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))))

private lemma inHs_one_conv_pt_le {a b : ℤ × ℤ → ℂ}
    (ha1 : Summable (fun j => ‖a j‖))
    (ha_w : Summable (fun j => (Real.sqrt (wt j) * ‖a j‖) ^ 2))
    (hb0 : Summable (fun j => ‖b j‖ ^ 2))
    (hbw : Summable (fun j => (Real.sqrt (wt j) * ‖b j‖) ^ 2))
    (k : ℤ × ℤ) :
    wt k ^ 1 * ‖∑' j : ℤ × ℤ, a j * b (k - j)‖ ^ 2 ≤
      8 * ((∑' j, (Real.sqrt (wt j) * ‖a j‖) * ‖b (k - j)‖) ^ 2 +
        (∑' j, ‖a j‖ * (Real.sqrt (wt (k - j)) * ‖b (k - j)‖)) ^ 2) := by
  have hs_ab : Summable (fun j => ‖a j‖ * ‖b (k - j)‖) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (norm_nonneg _)) (fun j => by
      have hbd : ‖b (k - j)‖ ≤ ∑' x, ‖b x‖ ^ 2 + 1 := by
        have := hb0.le_tsum (k - j) fun _ _ => sq_nonneg _
        nlinarith [sq_nonneg (‖b (k - j)‖ - 1)]
      exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)) (ha1.mul_right _)
  have hs_t1 : Summable (fun j => (Real.sqrt (wt j) * ‖a j‖) * ‖b (k - j)‖) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (norm_nonneg _))
      (fun j => by
        simp only [Function.comp_apply, Equiv.subLeft_apply]
        nlinarith [sq_nonneg (Real.sqrt (wt j) * ‖a j‖ - ‖b (k - j)‖)])
      ((ha_w.add (hb0.comp_injective (Equiv.subLeft k).injective)).mul_left (1 / 2))
  have hs_t2 : Summable (fun j => ‖a j‖ * (Real.sqrt (wt (k - j)) * ‖b (k - j)‖)) :=
    Summable.of_nonneg_of_le (fun j => mul_nonneg (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)))
      (fun j => by
        have hbd : Real.sqrt (wt (k - j)) * ‖b (k - j)‖ ≤ ∑' x, (Real.sqrt (wt x) * ‖b x‖) ^ 2 + 1 := by
          have := hbw.le_tsum (k - j) fun _ _ => sq_nonneg _
          nlinarith [sq_nonneg (Real.sqrt (wt (k - j)) * ‖b (k - j)‖ - 1)]
        exact mul_le_mul_of_nonneg_left hbd (norm_nonneg _)) (ha1.mul_right _)
  have hnorm_sum : ‖∑' j, a j * b (k - j)‖ ≤ ∑' j, ‖a j‖ * ‖b (k - j)‖ :=
    (norm_tsum_le_tsum_norm (hs_ab.congr fun j => (norm_mul _ _).symm)).trans_eq
      (tsum_congr fun j => norm_mul _ _)
  have hmul : Real.sqrt (wt k) * ‖∑' j, a j * b (k - j)‖ ≤
      2 * ((∑' j, (Real.sqrt (wt j) * ‖a j‖) * ‖b (k - j)‖) +
        (∑' j, ‖a j‖ * (Real.sqrt (wt (k - j)) * ‖b (k - j)‖))) := by
    rw [← hs_t1.tsum_add hs_t2, ← tsum_mul_left]
    calc Real.sqrt (wt k) * ‖∑' j, a j * b (k - j)‖
        ≤ Real.sqrt (wt k) * ∑' j, ‖a j‖ * ‖b (k - j)‖ :=
          mul_le_mul_of_nonneg_left hnorm_sum (Real.sqrt_nonneg _)
      _ = ∑' j, Real.sqrt (wt k) * (‖a j‖ * ‖b (k - j)‖) := (tsum_mul_left).symm
      _ ≤ ∑' j, 2 * ((Real.sqrt (wt j) * ‖a j‖) * ‖b (k - j)‖ +
            ‖a j‖ * (Real.sqrt (wt (k - j)) * ‖b (k - j)‖)) :=
          (hs_ab.mul_left _).tsum_le_tsum (fun j => by
            have := mul_le_mul_of_nonneg_right (sqrt_wt_le_two_add k j) (mul_nonneg (norm_nonneg (a j)) (norm_nonneg (b (k - j))))
            linarith) ((hs_t1.add hs_t2).mul_left _)
  set A := ∑' j, (Real.sqrt (wt j) * ‖a j‖) * ‖b (k - j)‖
  set B := ∑' j, ‖a j‖ * (Real.sqrt (wt (k - j)) * ‖b (k - j)‖)
  set S := Real.sqrt (wt k) * ‖∑' j, a j * b (k - j)‖
  have hsq : S ^ 2 ≤ 8 * (A ^ 2 + B ^ 2) := by
    have hnn : 0 ≤ S := mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
    nlinarith [sq_nonneg (A - B), hmul]
  simpa only [S, mul_pow, Real.sq_sqrt (wt_pos k).le, pow_one] using hsq

/-- `H² · H¹ ⊆ H¹` on `ℤ × ℤ` (used for the `s = 2 → 3` nonlinear Ginzburg-Landau step!). -/
lemma inHs_one_conv_of_inHs_two_one {a b : ℤ × ℤ → ℂ} (ha : InHs 2 a) (hb : InHs 1 b) :
    InHs 1 (fun k => ∑' j : ℤ × ℤ, a j * b (k - j)) := by
  have ha1 : Summable (fun j => ‖a j‖) := summable_norm_of_inHs le_rfl ha
  have hbw : Summable (fun j => (Real.sqrt (wt j) * ‖b j‖) ^ 2) :=
    hb.congr fun j => by rw [mul_pow, Real.sq_sqrt (wt_pos j).le, pow_one]
  have ha_h1 : Summable (fun j => wt j * (Real.sqrt (wt j) * ‖a j‖) ^ 2) :=
    ha.congr fun j => by rw [mul_pow, Real.sq_sqrt (wt_pos j).le, sq]; ring
  have hb_h1 : Summable (fun j => wt j * ‖b j‖ ^ 2) := hb.congr fun j => by rw [pow_one]
  have h1 := summable_conv_h1_h1 (fun j => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (fun j => norm_nonneg _) ha_h1 hb_h1
  have h2 := summable_conv_l1_l2 (fun j => norm_nonneg (a j))
    (fun j => mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg (b j))) ha1 hbw
  have hb0 : Summable (fun j => ‖b j‖ ^ 2) := (inHs_mono (Nat.zero_le 1) hb).congr fun j => by simp
  have ha_w : Summable (fun j => (Real.sqrt (wt j) * ‖a j‖) ^ 2) :=
    (inHs_mono (by norm_num : 1 ≤ 2) ha).congr fun j => by rw [mul_pow, Real.sq_sqrt (wt_pos j).le, pow_one]
  exact Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (wt_pos k).le 1) (sq_nonneg _))
    (inHs_one_conv_pt_le ha1 ha_w hb0 hbw) ((h1.add h2).mul_left 8)

/-! ### Smooth periodic functions, Fourier multiplication, and smoothness inversion -/

def IsPer2 (f : ℝ × ℝ → ℂ) : Prop :=
  ∀ x y : ℝ, f (x + twoPi, y) = f (x, y) ∧ f (x, y + twoPi) = f (x, y)

lemma inHs_of_contDiff_per {f : ℝ × ℝ → ℂ} (hf : ContDiff ℝ smTop f) (hper : IsPer2 f) (m : ℕ) :
    InHs m (fcoeff2 f) := by
  have hdx_cd : ∀ {g : ℝ × ℝ → ℂ}, ContDiff ℝ smTop g → IsPer2 g →
      ContDiff ℝ smTop (fun p : ℝ × ℝ => deriv (fun x => g (x, p.2)) p.1) ∧
      IsPer2 (fun p : ℝ × ℝ => deriv (fun x => g (x, p.2)) p.1) := fun {g} hg hp => by
    have heq : (fun p : ℝ × ℝ => deriv (fun x => g (x, p.2)) p.1) = fun p => fderiv ℝ g p (1, 0) :=
      funext fun p => (((hg.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.1
        ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv)
    refine ⟨?_, fun x y => ⟨?_, ?_⟩⟩
    · rw [heq]; exact (hg.fderiv_right (by simp : smTop ≤ smTop) |>.clm_apply contDiff_const)
    · dsimp only
      have hfun : (fun t => g (t, y)) = fun t => g (t - twoPi, y) := funext fun t => by
        have := (hp (t - twoPi) y).1; rwa [sub_add_cancel] at this
      have hlin : HasDerivAt (fun t : ℝ => (t - twoPi, y)) ((1 : ℝ), (0 : ℝ)) (x + twoPi) :=
        ((hasDerivAt_id (x + twoPi)).sub_const twoPi).prodMk (hasDerivAt_const _ y)
      have hdg : HasFDerivAt g (fderiv ℝ g (x, y)) (x + twoPi - twoPi, y) := by
        rw [add_sub_cancel_right]; exact (hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt
      rw [hfun, show deriv (fun t => g (t - twoPi, y)) (x + twoPi) = (fderiv ℝ g (x, y)) (1, 0) from
        (hdg.comp_hasDerivAt (x + twoPi) hlin).deriv,
        show deriv (fun t => g (t - twoPi, y)) x = deriv (fun t => g (t, y)) x from
          congrFun (congrArg deriv hfun.symm) x]
      exact (((hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt x
          ((hasDerivAt_id x).prodMk (hasDerivAt_const x y))).deriv).symm
    · dsimp only
      have : (fun t => g (t, y + twoPi)) = fun t => g (t, y) := funext fun t => (hp t y).2
      rw [this]
  have hdy_cd : ∀ {g : ℝ × ℝ → ℂ}, ContDiff ℝ smTop g → IsPer2 g →
      ContDiff ℝ smTop (fun p : ℝ × ℝ => deriv (fun y => g (p.1, y)) p.2) ∧
      IsPer2 (fun p : ℝ × ℝ => deriv (fun y => g (p.1, y)) p.2) := fun {g} hg hp => by
    have heq : (fun p : ℝ × ℝ => deriv (fun y => g (p.1, y)) p.2) = fun p => fderiv ℝ g p (0, 1) :=
      funext fun p => (((hg.differentiable smTop_ne_zero p).hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv)
    refine ⟨?_, fun x y => ⟨?_, ?_⟩⟩
    · rw [heq]; exact (hg.fderiv_right (by simp : smTop ≤ smTop) |>.clm_apply contDiff_const)
    · dsimp only
      have : (fun t => g (x + twoPi, t)) = fun t => g (x, t) := funext fun t => (hp x t).1
      rw [this]
    · dsimp only
      have hfun : (fun t => g (x, t)) = fun t => g (x, t - twoPi) := funext fun t => by
        have := (hp x (t - twoPi)).2; rwa [sub_add_cancel] at this
      have hlin : HasDerivAt (fun t : ℝ => (x, t - twoPi)) ((0 : ℝ), (1 : ℝ)) (y + twoPi) :=
        (hasDerivAt_const _ x).prodMk ((hasDerivAt_id (y + twoPi)).sub_const twoPi)
      have hdg : HasFDerivAt g (fderiv ℝ g (x, y)) (x, y + twoPi - twoPi) := by
        rw [add_sub_cancel_right]; exact (hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt
      rw [hfun, show deriv (fun t => g (x, t - twoPi)) (y + twoPi) = (fderiv ℝ g (x, y)) (0, 1) from
        (hdg.comp_hasDerivAt (y + twoPi) hlin).deriv,
        show deriv (fun t => g (x, t - twoPi)) y = deriv (fun t => g (x, t)) y from
          congrFun (congrArg deriv hfun.symm) y]
      exact (((hg.differentiable smTop_ne_zero (x, y)).hasFDerivAt.comp_hasDerivAt y
          ((hasDerivAt_const y x).prodMk (hasDerivAt_id y))).deriv).symm
  have hpow_x : ∀ r : ℕ, ∃ g : ℝ × ℝ → ℂ, ContDiff ℝ smTop g ∧ IsPer2 g ∧
      ∀ k, fcoeff2 g k = (Complex.I * (k.1 : ℂ)) ^ r * fcoeff2 f k := fun r => by
    induction r with
    | zero => exact ⟨f, hf, hper, fun k => by simp⟩
    | succ r ih =>
      obtain ⟨g, hg, hp, hfg⟩ := ih
      obtain ⟨hgx, hpx⟩ := hdx_cd hg hp
      exact ⟨fun p => deriv (fun x => g (x, p.2)) p.1, hgx, hpx, fun k => by
        rw [fcoeff2_dx hg (fun y => by have := (hp 0 y).1; simpa using this) k, hfg k, pow_succ]; push_cast; ring⟩
  have hpow_y : ∀ r : ℕ, ∃ g : ℝ × ℝ → ℂ, ContDiff ℝ smTop g ∧ IsPer2 g ∧
      ∀ k, fcoeff2 g k = (Complex.I * (k.2 : ℂ)) ^ r * fcoeff2 f k := fun r => by
    induction r with
    | zero => exact ⟨f, hf, hper, fun k => by simp⟩
    | succ r ih =>
      obtain ⟨g, hg, hp, hfg⟩ := ih
      obtain ⟨hgy, hpy⟩ := hdy_cd hg hp
      exact ⟨fun p => deriv (fun y => g (p.1, y)) p.2, hgy, hpy, fun k => by
        rw [fcoeff2_dy hg (fun x => by have := (hp x 0).2; simpa using this) k, hfg k, pow_succ]; push_cast; ring⟩
  obtain ⟨gx, hgx, _, hfgx⟩ := hpow_x m
  obtain ⟨gy, hgy, _, hfgy⟩ := hpow_y m
  have hs0 : Summable (fun k => ‖fcoeff2 f k‖ ^ 2) := (hasSum_sq_fcoeff2 (memLp_μT2_of_cont hf.continuous)).summable
  have hsx : Summable (fun k => ‖fcoeff2 gx k‖ ^ 2) := (hasSum_sq_fcoeff2 (memLp_μT2_of_cont hgx.continuous)).summable
  have hsy : Summable (fun k => ‖fcoeff2 gy k‖ ^ 2) := (hasSum_sq_fcoeff2 (memLp_μT2_of_cont hgy.continuous)).summable
  refine Summable.of_nonneg_of_le (fun k => mul_nonneg (pow_nonneg (wt_pos k).le m) (sq_nonneg _)) (fun k => ?_)
    (((hs0.add hsx).add hsy).mul_left ((3 : ℝ) ^ m))
  have hwt_le : wt k ^ m ≤ (3 : ℝ) ^ m * (1 + ((k.1 : ℝ) ^ 2) ^ m + ((k.2 : ℝ) ^ 2) ^ m) := by
    let M : ℝ := max 1 (max ((k.1 : ℝ) ^ 2) ((k.2 : ℝ) ^ 2))
    have hM_nn : 0 ≤ M := le_trans zero_le_one (le_max_left _ _)
    have h1 : wt k ≤ 3 * M := by
      unfold wt
      linarith [le_max_left (1 : ℝ) (max ((k.1 : ℝ) ^ 2) ((k.2 : ℝ) ^ 2)),
        (le_max_left ((k.1 : ℝ) ^ 2) ((k.2 : ℝ) ^ 2)).trans (le_max_right 1 _),
        (le_max_right ((k.1 : ℝ) ^ 2) ((k.2 : ℝ) ^ 2)).trans (le_max_right 1 _)]
    have hMm : M ^ m ≤ 1 + ((k.1 : ℝ) ^ 2) ^ m + ((k.2 : ℝ) ^ 2) ^ m := by
      rcases max_choice (1 : ℝ) (max ((k.1 : ℝ) ^ 2) ((k.2 : ℝ) ^ 2)) with he | he
      · change M = 1 at he; rw [he, one_pow]
        linarith [pow_nonneg (sq_nonneg (k.1 : ℝ)) m, pow_nonneg (sq_nonneg (k.2 : ℝ)) m]
      · rcases max_choice ((k.1 : ℝ) ^ 2) ((k.2 : ℝ) ^ 2) with h2 | h2
        · change M = _ at he; rw [he, h2]
          linarith [pow_nonneg (sq_nonneg (k.2 : ℝ)) m]
        · change M = _ at he; rw [he, h2]
          linarith [pow_nonneg (sq_nonneg (k.1 : ℝ)) m]
    exact (pow_le_pow_left₀ (wt_pos k).le h1 m).trans (by
      rw [mul_pow]; exact mul_le_mul_of_nonneg_left hMm (by positivity))
  have hx_eq : ((k.1 : ℝ) ^ 2) ^ m * ‖fcoeff2 f k‖ ^ 2 = ‖fcoeff2 gx k‖ ^ 2 := by
    rw [hfgx k, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow,
      ← pow_mul, ← pow_mul, mul_comm m 2, pow_mul, pow_mul, sq_abs]
  have hy_eq : ((k.2 : ℝ) ^ 2) ^ m * ‖fcoeff2 f k‖ ^ 2 = ‖fcoeff2 gy k‖ ^ 2 := by
    rw [hfgy k, norm_mul, norm_pow, norm_mul, Complex.norm_I, one_mul, Complex.norm_intCast, mul_pow,
      ← pow_mul, ← pow_mul, mul_comm m 2, pow_mul, pow_mul, sq_abs]
  calc wt k ^ m * ‖fcoeff2 f k‖ ^ 2
      ≤ (3 : ℝ) ^ m * (1 + ((k.1 : ℝ) ^ 2) ^ m + ((k.2 : ℝ) ^ 2) ^ m) * ‖fcoeff2 f k‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hwt_le (sq_nonneg _)
    _ = (3 : ℝ) ^ m * (‖fcoeff2 f k‖ ^ 2 + ‖fcoeff2 gx k‖ ^ 2 + ‖fcoeff2 gy k‖ ^ 2) := by
        rw [← hx_eq, ← hy_eq]; ring

lemma torus_smooth_of_inHs {f : ℝ × ℝ → ℂ} (hfc : Continuous f) (hper : IsPer2 f)
    (hs : ∀ m : ℕ, InHs m (fcoeff2 f)) : ContDiff ℝ smTop f := by
  have h1 : Summable (fun k => ‖fcoeff2 f k‖) := summable_norm_of_inHs le_rfl (hs 2)
  have heq : f = torusEval (fcoeff2 f) := funext fun p =>
    (torusEval_eq_of_summable hfc hper h1 p).symm
  rw [heq]; exact contDiff_torusEval hs

lemma fcoeff2_mul_eq_conv {g f : ℝ × ℝ → ℂ} (hg_c : Continuous g) (hper : IsPer2 g)
    (hg1 : Summable (fun k => ‖fcoeff2 g k‖)) (hf : Integrable f μT2) (k : ℤ × ℤ) :
    fcoeff2 (fun p => g p * f p) k = ∑' j : ℤ × ℤ, fcoeff2 g j * fcoeff2 f (k - j) := by
  have hge : ∀ p, g p = torusEval (fcoeff2 g) p := fun p =>
    (torusEval_eq_of_summable hg_c hper hg1 p).symm
  have hfun : (fun p => e2 (-k) p * (g p * f p)) = fun p => ∑' j, fcoeff2 g j * (e2 (-(k - j)) p * f p) :=
    funext fun p => by
      rw [hge p]; unfold torusEval
      have hs_j : Summable (fun j => fcoeff2 g j * e2 j p) :=
        Summable.of_norm ((hg1.congr fun j => by rw [norm_mul, norm_e2, mul_one]))
      calc e2 (-k) p * ((∑' j, fcoeff2 g j * e2 j p) * f p)
          = (∑' j, fcoeff2 g j * e2 j p) * (e2 (-k) p * f p) := by ring
        _ = ∑' j, (fcoeff2 g j * e2 j p) * (e2 (-k) p * f p) := (hs_j.tsum_mul_right _).symm
        _ = ∑' j, fcoeff2 g j * (e2 (-(k - j)) p * f p) := tsum_congr fun j => by
            rw [show fcoeff2 g j * e2 j p * (e2 (-k) p * f p) = fcoeff2 g j * ((e2 j p * e2 (-k) p) * f p) by ring,
              ← e2_add, show j + -k = -(k - j) by ext <;> simp <;> ring]
  have hint_j : ∀ j : ℤ × ℤ, Integrable (fun p => fcoeff2 g j * (e2 (-(k - j)) p * f p)) μT2 := fun j =>
    (integrable_e2_mul hf (-(k - j))).const_mul (fcoeff2 g j)
  have hne_top : (∑' j : ℤ × ℤ, ∫⁻ p, ‖fcoeff2 g j * (e2 (-(k - j)) p * f p)‖ₑ ∂μT2) ≠ ⊤ := by
    have hpt : ∀ j : ℤ × ℤ, ∫⁻ p, ‖fcoeff2 g j * (e2 (-(k - j)) p * f p)‖ₑ ∂μT2 =
        ENNReal.ofReal (‖fcoeff2 g j‖ * ∫ p, ‖f p‖ ∂μT2) := fun j => by
      have hi : Integrable (fun p => fcoeff2 g j * (e2 (-(k - j)) p * f p)) μT2 := hint_j j
      have heq_n : (fun p => ‖fcoeff2 g j * (e2 (-(k - j)) p * f p)‖) = fun p => ‖fcoeff2 g j‖ * ‖f p‖ :=
        funext fun p => by simp only [norm_mul, norm_e2, one_mul]
      rw [← ofReal_integral_norm_eq_lintegral_eNorm hi, heq_n, integral_const_mul]
    have hrew_sum : (∑' j : ℤ × ℤ, ∫⁻ p, ‖fcoeff2 g j * (e2 (-(k - j)) p * f p)‖ₑ ∂μT2) =
        ENNReal.ofReal (∑' j : ℤ × ℤ, ‖fcoeff2 g j‖ * ∫ p, ‖f p‖ ∂μT2) := by
      simp_rw [hpt]
      exact (ENNReal.ofReal_tsum_of_nonneg (f := fun j => ‖fcoeff2 g j‖ * ∫ p, ‖f p‖ ∂μT2)
        (fun j => mul_nonneg (norm_nonneg _) (integral_nonneg fun _ => norm_nonneg _))
        (hg1.mul_right (∫ p, ‖f p‖ ∂μT2))).symm
    rw [hrew_sum]; exact ENNReal.ofReal_ne_top
  change (↑(twoPi ^ 2))⁻¹ * ∫ p, e2 (-k) p * (g p * f p) ∂μT2 = _
  rw [hfun, integral_tsum (fun j => (hint_j j).aestronglyMeasurable) hne_top, ← tsum_mul_left]
  exact tsum_congr fun j => by
    rw [integral_const_mul]
    change (↑(twoPi ^ 2))⁻¹ * (fcoeff2 g j * ∫ p, e2 (-(k - j)) p * f p ∂μT2) =
      fcoeff2 g j * ((↑(twoPi ^ 2))⁻¹ * ∫ p, e2 (-(k - j)) p * f p ∂μT2)
    ring

/-- If `g` is `C^∞` periodic and `f ∈ H^m ∩ L²`, then `g * f ∈ H^m` for ALL `m : ℕ`! -/
lemma inHs_smooth_mul {m : ℕ} {g f : ℝ × ℝ → ℂ} (hg : ContDiff ℝ smTop g) (hper : IsPer2 g)
    (hf_int : Integrable f μT2) (hf : InHs m (fcoeff2 f)) :
    InHs m (fcoeff2 (fun p => g p * f p)) := by
  have hg_s := inHs_of_contDiff_per hg hper
  have heq : fcoeff2 (fun p => g p * f p) = fun k => ∑' j, fcoeff2 g j * fcoeff2 f (k - j) :=
    funext fun k => fcoeff2_mul_eq_conv hg.continuous hper (summable_norm_of_inHs le_rfl (hg_s 2)) hf_int k
  rw [heq]; exact inHs_conv_smooth_left (hg_s (m + 2)) hf

/-- If `g` is continuous periodic in `H^m` (`m ≥ 2`) and `f ∈ H^m ∩ L¹`, then `g * f ∈ H^m`. -/
lemma inHs_mul_of_inHs_ge_two {m : ℕ} (hm : 2 ≤ m) {g f : ℝ × ℝ → ℂ}
    (hg_c : Continuous g) (hper : IsPer2 g) (hg : InHs m (fcoeff2 g))
    (hf_int : Integrable f μT2) (hf : InHs m (fcoeff2 f)) :
    InHs m (fcoeff2 (fun p => g p * f p)) := by
  have heq : fcoeff2 (fun p => g p * f p) = fun k => ∑' j, fcoeff2 g j * fcoeff2 f (k - j) :=
    funext fun k => fcoeff2_mul_eq_conv hg_c hper (summable_norm_of_inHs hm hg) hf_int k
  rw [heq]; exact inHs_conv_algebra hm hg hf

/-- If `g` is continuous periodic in `H²` and `f ∈ H¹ ∩ L¹`, then `g * f ∈ H¹`. -/
lemma inHs_one_mul_of_inHs_two_one {g f : ℝ × ℝ → ℂ}
    (hg_c : Continuous g) (hper : IsPer2 g) (hg : InHs 2 (fcoeff2 g))
    (hf_int : Integrable f μT2) (hf : InHs 1 (fcoeff2 f)) :
    InHs 1 (fcoeff2 (fun p => g p * f p)) := by
  have heq : fcoeff2 (fun p => g p * f p) = fun k => ∑' j, fcoeff2 g j * fcoeff2 f (k - j) :=
    funext fun k => fcoeff2_mul_eq_conv hg_c hper (summable_norm_of_inHs le_rfl hg) hf_int k
  rw [heq]; exact inHs_one_conv_of_inHs_two_one hg hf

/-! ### Periodic extension of functions supported compactly inside `(0, 2π)²` -/

noncomputable def toC_sq (z₀ : ℂ) (r₀ : ℝ) (p : ℝ × ℝ) : ℂ :=
  z₀ + ((r₀ / Real.pi : ℝ) : ℂ) * ⟨p.1 - Real.pi, p.2 - Real.pi⟩

noncomputable def ofC_sq (z₀ : ℂ) (r₀ : ℝ) (z : ℂ) : ℝ × ℝ :=
  (Real.pi + (Real.pi / r₀) * (z - z₀).re, Real.pi + (Real.pi / r₀) * (z - z₀).im)

lemma toC_ofC_sq {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (z : ℂ) : toC_sq z₀ r₀ (ofC_sq z₀ r₀ z) = z := by
  unfold toC_sq ofC_sq
  apply Complex.ext <;> simp <;> field_simp [Real.pi_pos.ne', hr₀.ne'] <;> ring

lemma ofC_toC_sq {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (p : ℝ × ℝ) : ofC_sq z₀ r₀ (toC_sq z₀ r₀ p) = p := by
  unfold toC_sq ofC_sq
  ext <;> simp <;> field_simp [Real.pi_pos.ne', hr₀.ne'] <;> ring

lemma toC_sq_mem_ball {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) {p : ℝ × ℝ}
    (h1 : ‖toC_sq z₀ r₀ p - z₀‖ < r₀) : p.1 ∈ Set.Ioo 0 twoPi ∧ p.2 ∈ Set.Ioo 0 twoPi := by
  have hre : |p.1 - Real.pi| < Real.pi := by
    have h := (Complex.abs_re_le_norm (toC_sq z₀ r₀ p - z₀)).trans_lt h1
    simp only [toC_sq, add_sub_cancel_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, abs_mul, abs_of_pos (div_pos hr₀ Real.pi_pos)] at h
    have := (lt_div_iff₀ (div_pos hr₀ Real.pi_pos)).mpr (by linarith : |p.1 - Real.pi| * (r₀ / Real.pi) < r₀)
    rwa [show r₀ / (r₀ / Real.pi) = Real.pi by field_simp [hr₀.ne', Real.pi_pos.ne']] at this
  have him : |p.2 - Real.pi| < Real.pi := by
    have h := (Complex.abs_im_le_norm (toC_sq z₀ r₀ p - z₀)).trans_lt h1
    simp only [toC_sq, add_sub_cancel_left, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, abs_mul, abs_of_pos (div_pos hr₀ Real.pi_pos)] at h
    have := (lt_div_iff₀ (div_pos hr₀ Real.pi_pos)).mpr (by linarith : |p.2 - Real.pi| * (r₀ / Real.pi) < r₀)
    rwa [show r₀ / (r₀ / Real.pi) = Real.pi by field_simp [hr₀.ne', Real.pi_pos.ne']] at this
  exact ⟨⟨by linarith [(abs_lt.mp hre).1], by unfold twoPi; linarith [(abs_lt.mp hre).2]⟩,
         ⟨by linarith [(abs_lt.mp him).1], by unfold twoPi; linarith [(abs_lt.mp him).2]⟩⟩

/-- Canonical representative in `[0, 2π)` modulo `2π`. -/
noncomputable def mod2Pi (x : ℝ) : ℝ := x - twoPi * ⌊x / twoPi⌋

lemma mod2Pi_mem (x : ℝ) : mod2Pi x ∈ Set.Ico 0 twoPi := by
  unfold mod2Pi
  have h1 := (le_div_iff₀ twoPi_pos).mp (Int.floor_le (x / twoPi))
  have h2 := (div_lt_iff₀ twoPi_pos).mp (Int.lt_floor_add_one (x / twoPi))
  exact ⟨by linarith, by linarith⟩

lemma mod2Pi_add (x : ℝ) : mod2Pi (x + twoPi) = mod2Pi x := by
  unfold mod2Pi
  rw [show (x + twoPi) / twoPi = x / twoPi + 1 by field_simp [twoPi_pos.ne'], Int.floor_add_one]
  push_cast; ring

lemma mod2Pi_eq_self {x : ℝ} (h0 : 0 ≤ x) (h1 : x < twoPi) : mod2Pi x = x := by
  unfold mod2Pi
  have hf : ⌊x / twoPi⌋ = 0 := Int.floor_eq_zero_iff.mpr ⟨div_nonneg h0 twoPi_pos.le, (div_lt_one twoPi_pos).mpr h1⟩
  rw [hf]; simp

/-- Periodic wrapper of a function on `ℂ` supported strictly inside the open ball `ball z₀ r₀`. -/
noncomputable def perWrap (z₀ : ℂ) (r₀ : ℝ) (f : ℂ → ℂ) (p : ℝ × ℝ) : ℂ :=
  f (toC_sq z₀ r₀ (mod2Pi p.1, mod2Pi p.2))

lemma perWrap_isPer2 (z₀ : ℂ) (r₀ : ℝ) (f : ℂ → ℂ) : IsPer2 (perWrap z₀ r₀ f) := fun x y =>
  ⟨by unfold perWrap; rw [mod2Pi_add], by unfold perWrap; rw [mod2Pi_add]⟩

lemma perWrap_eq_on_Icc (z₀ : ℂ) (r₀ : ℝ) {f : ℂ → ℂ} {p : ℝ × ℝ}
    (h1 : p.1 ∈ Set.Icc 0 twoPi) (h2 : p.2 ∈ Set.Icc 0 twoPi)
    (hsupp : ∀ z : ℂ, r₀ ≤ ‖z - z₀‖ → f z = 0) :
    perWrap z₀ r₀ f p = f (toC_sq z₀ r₀ p) := by
  by_cases hr : 0 < r₀
  · by_cases hb1 : p.1 < twoPi
    · by_cases hb2 : p.2 < twoPi
      · unfold perWrap; rw [mod2Pi_eq_self h1.1 hb1, mod2Pi_eq_self h2.1 hb2]
      · have hp2 : p.2 = twoPi := le_antisymm h2.2 (le_of_not_gt hb2)
        have hout : r₀ ≤ ‖toC_sq z₀ r₀ p - z₀‖ := by
          by_contra hlt; exact (lt_irrefl twoPi) (hp2 ▸ (toC_sq_mem_ball hr (lt_of_not_ge hlt)).2.2)
        rw [hsupp _ hout]; unfold perWrap
        rw [hp2, show twoPi = 0 + twoPi by ring, mod2Pi_add, mod2Pi_eq_self le_rfl twoPi_pos]
        exact hsupp _ (by by_contra hlt; exact (lt_irrefl (0 : ℝ)) (toC_sq_mem_ball hr (lt_of_not_ge hlt)).2.1)
    · have hp1 : p.1 = twoPi := le_antisymm h1.2 (le_of_not_gt hb1)
      have hout : r₀ ≤ ‖toC_sq z₀ r₀ p - z₀‖ := by
        by_contra hlt; exact (lt_irrefl twoPi) (hp1 ▸ (toC_sq_mem_ball hr (lt_of_not_ge hlt)).1.2)
      rw [hsupp _ hout]; unfold perWrap
      rw [hp1, show twoPi = 0 + twoPi by ring, mod2Pi_add, mod2Pi_eq_self le_rfl twoPi_pos]
      exact hsupp _ (by by_contra hlt; exact (lt_irrefl (0 : ℝ)) (toC_sq_mem_ball hr (lt_of_not_ge hlt)).1.1)
  · rw [hsupp _ (by linarith [norm_nonneg (toC_sq z₀ r₀ p - z₀)])]
    unfold perWrap; exact hsupp _ (by linarith [norm_nonneg (toC_sq z₀ r₀ (mod2Pi p.1, mod2Pi p.2) - z₀)])

lemma contDiff_perWrap {z₀ : ℂ} {r₀ δ : ℝ} (hr₀ : 0 < r₀) (hδ : 0 < δ) {f : ℂ → ℂ}
    (hf : ContDiff ℝ smTop f) (hsupp : ∀ z : ℂ, r₀ - δ ≤ ‖z - z₀‖ → f z = 0) :
    ContDiff ℝ smTop (perWrap z₀ r₀ f) := by
  have hmargin : ∃ ε > 0, ε ≤ Real.pi / 2 ∧ ∀ p : ℝ × ℝ,
      p.1 ∈ Set.Icc 0 twoPi → p.2 ∈ Set.Icc 0 twoPi →
      (p.1 < ε ∨ twoPi - ε < p.1 ∨ p.2 < ε ∨ twoPi - ε < p.2) →
      r₀ - δ ≤ ‖toC_sq z₀ r₀ p - z₀‖ := by
    let ε : ℝ := min (Real.pi / 2) (δ * Real.pi / (2 * r₀))
    have hε_pi : ε ≤ Real.pi / 2 := min_le_left _ _
    refine ⟨ε, lt_min (by positivity) (by positivity), hε_pi, ?_⟩
    intro p h1 h2 hbd
    have hsc : r₀ / Real.pi * (Real.pi - ε) ≥ r₀ - δ / 2 := by
      have hε : ε ≤ δ * Real.pi / (2 * r₀) := min_le_right _ _
      have : r₀ / Real.pi * ε ≤ δ / 2 := by
        calc r₀ / Real.pi * ε ≤ r₀ / Real.pi * (δ * Real.pi / (2 * r₀)) :=
              mul_le_mul_of_nonneg_left hε (by positivity)
          _ = δ / 2 := by field_simp [Real.pi_pos.ne', hr₀.ne']
      have heq : r₀ / Real.pi * (Real.pi - ε) = r₀ - r₀ / Real.pi * ε := by
        field_simp [Real.pi_pos.ne']
      linarith
    rcases hbd with hx | hx | hy | hy
    · have hre : r₀ / Real.pi * (Real.pi - ε) ≤ ‖toC_sq z₀ r₀ p - z₀‖ := by
        calc r₀ / Real.pi * (Real.pi - ε) ≤ r₀ / Real.pi * |p.1 - Real.pi| :=
              mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith) (by positivity)
          _ = |(toC_sq z₀ r₀ p - z₀).re| := by
              simp only [toC_sq, add_sub_cancel_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, abs_mul, abs_of_pos (div_pos hr₀ Real.pi_pos)]
          _ ≤ ‖toC_sq z₀ r₀ p - z₀‖ := Complex.abs_re_le_norm _
      linarith
    · have hre : r₀ / Real.pi * (Real.pi - ε) ≤ ‖toC_sq z₀ r₀ p - z₀‖ := by
        calc r₀ / Real.pi * (Real.pi - ε) ≤ r₀ / Real.pi * |p.1 - Real.pi| :=
              mul_le_mul_of_nonneg_left (by unfold twoPi at hx; rw [abs_of_nonneg (by linarith [Real.pi_pos])]; linarith) (by positivity)
          _ = |(toC_sq z₀ r₀ p - z₀).re| := by
              simp only [toC_sq, add_sub_cancel_left, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, sub_zero, abs_mul, abs_of_pos (div_pos hr₀ Real.pi_pos)]
          _ ≤ ‖toC_sq z₀ r₀ p - z₀‖ := Complex.abs_re_le_norm _
      linarith
    · have him : r₀ / Real.pi * (Real.pi - ε) ≤ ‖toC_sq z₀ r₀ p - z₀‖ := by
        calc r₀ / Real.pi * (Real.pi - ε) ≤ r₀ / Real.pi * |p.2 - Real.pi| :=
              mul_le_mul_of_nonneg_left (by rw [abs_of_nonpos (by linarith [Real.pi_pos])]; linarith) (by positivity)
          _ = |(toC_sq z₀ r₀ p - z₀).im| := by
              simp only [toC_sq, add_sub_cancel_left, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, add_zero, abs_mul, abs_of_pos (div_pos hr₀ Real.pi_pos)]
          _ ≤ ‖toC_sq z₀ r₀ p - z₀‖ := Complex.abs_im_le_norm _
      linarith
    · have him : r₀ / Real.pi * (Real.pi - ε) ≤ ‖toC_sq z₀ r₀ p - z₀‖ := by
        calc r₀ / Real.pi * (Real.pi - ε) ≤ r₀ / Real.pi * |p.2 - Real.pi| :=
              mul_le_mul_of_nonneg_left (by unfold twoPi at hy; rw [abs_of_nonneg (by linarith [Real.pi_pos])]; linarith) (by positivity)
          _ = |(toC_sq z₀ r₀ p - z₀).im| := by
              simp only [toC_sq, add_sub_cancel_left, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
                zero_mul, add_zero, abs_mul, abs_of_pos (div_pos hr₀ Real.pi_pos)]
          _ ≤ ‖toC_sq z₀ r₀ p - z₀‖ := Complex.abs_im_le_norm _
      linarith
  obtain ⟨ε, hε_pos, hε_le, hbd⟩ := hmargin
  have hε_lt : ε < Real.pi := by linarith [Real.pi_pos]
  rw [contDiff_iff_contDiffAt]; intro p
  let m1 : ℝ := mod2Pi p.1; let m2 : ℝ := mod2Pi p.2
  have hm1 := mod2Pi_mem p.1; have hm2 := mod2Pi_mem p.2
  by_cases hin : ε / 2 < m1 ∧ m1 < twoPi - ε / 2 ∧ ε / 2 < m2 ∧ m2 < twoPi - ε / 2
  · let k1 : ℤ := ⌊p.1 / twoPi⌋; let k2 : ℤ := ⌊p.2 / twoPi⌋
    let shift : ℝ × ℝ → ℂ := fun q => toC_sq z₀ r₀ (q.1 - twoPi * k1, q.2 - twoPi * k2)
    have hshift_cd : ContDiff ℝ smTop shift :=
      contDiff_const.add (contDiff_const.mul (Complex.equivRealProdCLM.symm.contDiff.comp
        ((contDiff_fst.sub contDiff_const |>.sub contDiff_const).prodMk
         (contDiff_snd.sub contDiff_const |>.sub contDiff_const))))
    refine (hf.comp hshift_cd).contDiffAt.congr_of_eventuallyEq ?_
    let O : Set (ℝ × ℝ) := {q | (k1 : ℝ) * twoPi < q.1 ∧ q.1 < ((k1 + 1 : ℤ) : ℝ) * twoPi ∧
      (k2 : ℝ) * twoPi < q.2 ∧ q.2 < ((k2 + 1 : ℤ) : ℝ) * twoPi}
    have hO_o : IsOpen O :=
      (isOpen_lt continuous_const continuous_fst).inter
        ((isOpen_lt continuous_fst continuous_const).inter
          ((isOpen_lt continuous_const continuous_snd).inter (isOpen_lt continuous_snd continuous_const)))
    have hp_O : p ∈ O := by
      have hm1_e : m1 = p.1 - twoPi * k1 := rfl
      have hm2_e : m2 = p.2 - twoPi * k2 := rfl
      exact ⟨by linarith [hin.1], by push_cast; linarith [hin.2.1],
             by linarith [hin.2.2.1], by push_cast; linarith [hin.2.2.2]⟩
    refine Filter.eventually_of_mem (hO_o.mem_nhds hp_O) fun q hq => ?_
    have hf1 : ⌊q.1 / twoPi⌋ = k1 := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ twoPi_pos).mpr hq.1.le, (div_lt_iff₀ twoPi_pos).mpr (by simpa using hq.2.1)⟩
    have hf2 : ⌊q.2 / twoPi⌋ = k2 := Int.floor_eq_iff.mpr
      ⟨(le_div_iff₀ twoPi_pos).mpr hq.2.2.1.le, (div_lt_iff₀ twoPi_pos).mpr (by simpa using hq.2.2.2)⟩
    dsimp only [Function.comp_apply, shift]; unfold perWrap mod2Pi; rw [hf1, hf2]
  · -- Near the seam, `perWrap` is identically `0` on a ball of radius `ε / 2`!
    refine (contDiffAt_const (c := (0 : ℂ))).congr_of_eventuallyEq (Filter.eventually_of_mem
      (Metric.ball_mem_nhds p (show 0 < ε / 2 by positivity)) fun q hq => ?_)
    have hdx : |q.1 - p.1| < ε / 2 := (le_max_left _ _).trans_lt (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq)
    have hdy : |q.2 - p.2| < ε / 2 := (le_max_right _ _).trans_lt (by simpa [Metric.mem_ball, Prod.dist_eq, Real.dist_eq] using hq)
    have hmod_s : ∀ (t : ℝ) (k : ℤ), mod2Pi (t + twoPi * (k : ℝ)) = mod2Pi t := fun t k => by
      unfold mod2Pi
      rw [show (t + twoPi * (k : ℝ)) / twoPi = t / twoPi + (k : ℝ) by field_simp [twoPi_pos.ne'], Int.floor_add_intCast]
      push_cast; ring
    have hmod_dist : ∀ a b : ℝ, |b - a| < ε / 2 →
        (mod2Pi a ≤ ε / 2 ∨ twoPi - ε / 2 ≤ mod2Pi a) →
        (mod2Pi b < ε ∨ twoPi - ε < mod2Pi b) := fun a b hab ha => by
      let δx := b - a
      have hm_a := mod2Pi_mem a
      rcases ha with hl | hr
      · by_cases hpos : 0 ≤ mod2Pi a + δx
        · have hb_eq : mod2Pi b = mod2Pi a + δx := by
            have : b = (mod2Pi a + δx) + twoPi * (⌊a / twoPi⌋ : ℝ) := by unfold mod2Pi; ring
            rw [this, hmod_s, mod2Pi_eq_self hpos (by unfold twoPi; linarith [(abs_lt.mp hab).2, hε_lt])]
          exact Or.inl (by linarith [(abs_lt.mp hab).2])
        · have hb_eq : mod2Pi b = mod2Pi a + δx + twoPi := by
            have : b = (mod2Pi a + δx + twoPi) + twoPi * ((⌊a / twoPi⌋ - 1 : ℤ) : ℝ) := by
              unfold mod2Pi; push_cast; ring
            rw [this, hmod_s (mod2Pi a + δx + twoPi) (⌊a / twoPi⌋ - 1),
              mod2Pi_eq_self (by unfold twoPi; linarith [hm_a.1, (abs_lt.mp hab).1, hε_lt]) (by linarith)]
          exact Or.inr (by linarith [hm_a.1, (abs_lt.mp hab).1, hε_pos])
      · by_cases hlt : mod2Pi a + δx < twoPi
        · have hb_eq : mod2Pi b = mod2Pi a + δx := by
            have : b = (mod2Pi a + δx) + twoPi * (⌊a / twoPi⌋ : ℝ) := by unfold mod2Pi; ring
            rw [this, hmod_s, mod2Pi_eq_self (by unfold twoPi at hr; linarith [(abs_lt.mp hab).1, hε_lt]) hlt]
          exact Or.inr (by linarith [(abs_lt.mp hab).1])
        · have hb_eq : mod2Pi b = mod2Pi a + δx - twoPi := by
            have : b = (mod2Pi a + δx - twoPi) + twoPi * ((⌊a / twoPi⌋ + 1 : ℤ) : ℝ) := by
              unfold mod2Pi; push_cast; ring
            rw [this, hmod_s (mod2Pi a + δx - twoPi) (⌊a / twoPi⌋ + 1),
              mod2Pi_eq_self (by linarith) (by unfold twoPi at hm_a ⊢; linarith [hm_a.2, (abs_lt.mp hab).2, hε_lt])]
          exact Or.inl (by linarith [hm_a.2, (abs_lt.mp hab).2])
    have hq_bd : mod2Pi q.1 < ε ∨ twoPi - ε < mod2Pi q.1 ∨ mod2Pi q.2 < ε ∨ twoPi - ε < mod2Pi q.2 := by
      simp only [not_and_or, not_lt] at hin
      rcases hin with h | h | h | h
      · exact (hmod_dist p.1 q.1 hdx (Or.inl h)).elim Or.inl (Or.inr ∘ Or.inl)
      · exact (hmod_dist p.1 q.1 hdx (Or.inr h)).elim Or.inl (Or.inr ∘ Or.inl)
      · exact (hmod_dist p.2 q.2 hdy (Or.inl h)).elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
      · exact (hmod_dist p.2 q.2 hdy (Or.inr h)).elim (Or.inr ∘ Or.inr ∘ Or.inl) (Or.inr ∘ Or.inr ∘ Or.inr)
    have hqm1 := mod2Pi_mem q.1; have hqm2 := mod2Pi_mem q.2
    exact hsupp _ (hbd (mod2Pi q.1, mod2Pi q.2) ⟨hqm1.1, hqm1.2.le⟩ ⟨hqm2.1, hqm2.2.le⟩ hq_bd)

/-- Periodic Biot-Savart solver on `𝕋²`: given `f ∈ L²(μT2)` (real-valued, mean zero optional),
    construct `u ∈ H²(𝕋²)` and `A₁ = ∂_y u, A₂ = -∂_x u ∈ H¹(𝕋²)` with
    `curl A = f - avg(f)` and `div A = 0` weakly against every Fourier mode `e2 (-k)`! -/
lemma biot_savart_fourier {f : ℝ × ℝ → ℂ} (hf : MemLp f 2 μT2) :
    ∃ (u A₁ A₂ : Lp ℂ 2 μT2),
      let fc := fcoeff2 f
      (∀ k : ℤ × ℤ, fcoeff2 u k = if k = (0, 0) then 0 else
        -(((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ * fc k) ∧
      (∀ k : ℤ × ℤ, fcoeff2 A₁ k = Complex.I * (k.2 : ℂ) * fcoeff2 u k) ∧
      (∀ k : ℤ × ℤ, fcoeff2 A₂ k = -(Complex.I * (k.1 : ℂ) * fcoeff2 u k)) ∧
      InHs 2 (fcoeff2 u) ∧ InHs 1 (fcoeff2 A₁) ∧ InHs 1 (fcoeff2 A₂) ∧
      (∑' k : ℤ × ℤ, wt k * (‖fcoeff2 A₁ k‖ ^ 2 + ‖fcoeff2 A₂ k‖ ^ 2)) ≤
        2 * ∑' k : ℤ × ℤ, ‖fc k‖ ^ 2 := by
  let fc := fcoeff2 f
  have hfc_l2 : Summable (fun k => ‖fc k‖ ^ 2) := (hasSum_sq_fcoeff2 hf).summable
  let uc : ℤ × ℤ → ℂ := fun k => if k = (0, 0) then 0 else
    -(((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 : ℝ) : ℂ)⁻¹ * fc k
  have huc_H2 : InHs 2 uc := inHs_of_lap (m := 0) (f := fun k => if k = (0, 0) then 0 else fc k)
    (Summable.of_nonneg_of_le (fun _ => by positivity) (fun k => by dsimp only; split_ifs <;> simp) hfc_l2)
    (fun k hk => by
      dsimp [uc]; rw [ite_eq_right hk, ite_eq_right hk]
      have hne : ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 : ℝ) ≠ 0 := by
        have h1 : k.1 ≠ 0 ∨ k.2 ≠ 0 := by by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
        rcases h1 with h | h <;> positivity
      have hnec : (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hne
      rw [← mul_assoc, neg_mul_neg, mul_inv_cancel₀ hnec, one_mul])
  let a1c : ℤ × ℤ → ℂ := fun k => Complex.I * (k.2 : ℂ) * uc k
  let a2c : ℤ × ℤ → ℂ := fun k => -(Complex.I * (k.1 : ℂ) * uc k)
  have ha1_H1 : InHs 1 a1c := inHs_mul_k2 huc_H2
  have ha2_H1 : InHs 1 a2c := inHs_neg_fun (inHs_mul_k1 huc_H2)
  obtain ⟨u, hu_fc, _⟩ := torus_l2_of_ell2 (c := uc) ((inHs_mono (Nat.zero_le 2) huc_H2).congr fun k => by simp)
  obtain ⟨A₁, ha1_fc, _⟩ := torus_l2_of_ell2 (c := a1c) ((inHs_mono (Nat.zero_le 1) ha1_H1).congr fun k => by simp)
  obtain ⟨A₂, ha2_fc, _⟩ := torus_l2_of_ell2 (c := a2c) ((inHs_mono (Nat.zero_le 1) ha2_H1).congr fun k => by simp)
  have hbd : ∑' k : ℤ × ℤ, wt k * (‖a1c k‖ ^ 2 + ‖a2c k‖ ^ 2) ≤ 2 * ∑' k, ‖fc k‖ ^ 2 := by
    have hpt : ∀ k : ℤ × ℤ, wt k * (‖a1c k‖ ^ 2 + ‖a2c k‖ ^ 2) ≤ 2 * ‖fc k‖ ^ 2 := fun k => by
      by_cases hk : k = (0, 0)
      · subst hk; simp [a1c, a2c, uc]
      · have hpos : 0 < (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
          have h1 : k.1 ≠ 0 ∨ k.2 ≠ 0 := by by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
          rcases h1 with h | h <;> positivity
        have hge1 : 1 ≤ (k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2 := by
          have h1 : k.1 ≠ 0 ∨ k.2 ≠ 0 := by by_contra h; push Not at h; exact hk (Prod.ext h.1 h.2)
          rcases h1 with h | h
          · have : (1 : ℝ) ≤ |(k.1 : ℝ)| := by exact_mod_cast Int.one_le_abs h
            nlinarith [sq_abs (k.1 : ℝ), sq_nonneg (k.2 : ℝ)]
          · have : (1 : ℝ) ≤ |(k.2 : ℝ)| := by exact_mod_cast Int.one_le_abs h
            nlinarith [sq_abs (k.2 : ℝ), sq_nonneg (k.1 : ℝ)]
        have hun : ‖uc k‖ ^ 2 = ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹ ^ 2 * ‖fc k‖ ^ 2 := by
          dsimp [uc]; rw [ite_eq_right hk, norm_mul, norm_neg, norm_inv, Complex.norm_real,
            Real.norm_of_nonneg hpos.le, mul_pow]
        have hsum_a : ‖a1c k‖ ^ 2 + ‖a2c k‖ ^ 2 = ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹ * ‖fc k‖ ^ 2 := by
          dsimp [a1c, a2c]
          rw [norm_neg, norm_mul, norm_mul, norm_mul, norm_mul, Complex.norm_I, one_mul, one_mul,
            Complex.norm_intCast, Complex.norm_intCast, mul_pow, mul_pow, sq_abs, sq_abs, hun]
          field_simp [hpos.ne']; ring
        rw [hsum_a]
        have hratio : wt k * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹ ≤ 2 := by
          rw [mul_inv_le_iff₀ hpos]; unfold wt; linarith
        calc wt k * (((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹ * ‖fc k‖ ^ 2)
            = (wt k * ((k.1 : ℝ) ^ 2 + (k.2 : ℝ) ^ 2)⁻¹) * ‖fc k‖ ^ 2 := by ring
          _ ≤ 2 * ‖fc k‖ ^ 2 := mul_le_mul_of_nonneg_right hratio (sq_nonneg _)
    have hs_l : Summable (fun k => wt k * (‖a1c k‖ ^ 2 + ‖a2c k‖ ^ 2)) :=
      ((ha1_H1.add ha2_H1).congr fun k => by rw [show wt k ^ 1 = wt k from pow_one _]; ring)
    exact (hs_l.tsum_le_tsum hpt (hfc_l2.mul_left 2)).trans_eq tsum_mul_left
  refine ⟨u, A₁, A₂, hu_fc, fun k => by rw [ha1_fc, hu_fc], fun k => by rw [ha2_fc, hu_fc],
    ?_, ?_, ?_, ?_⟩
  · rwa [show fcoeff2 u = uc from funext hu_fc]
  · rwa [show fcoeff2 A₁ = a1c from funext ha1_fc]
  · rwa [show fcoeff2 A₂ = a2c from funext ha2_fc]
  · simpa only [show fcoeff2 A₁ = a1c from funext ha1_fc, show fcoeff2 A₂ = a2c from funext ha2_fc] using hbd

/-- Change of variables between `μT2` and Lebesgue measure on the open square `sqOpen z₀ r₀`. -/
def sqIoc (z₀ : ℂ) (r₀ : ℝ) : Set ℂ :=
  {w : ℂ | z₀.re - r₀ < w.re ∧ w.re ≤ z₀.re + r₀ ∧ z₀.im - r₀ < w.im ∧ w.im ≤ z₀.im + r₀}

lemma sqIoc_measurableSet (z₀ : ℂ) (r₀ : ℝ) : MeasurableSet (sqIoc z₀ r₀) :=
  ((isOpen_lt continuous_const Complex.reCLM.continuous).measurableSet.inter
    ((isClosed_le Complex.reCLM.continuous continuous_const).measurableSet.inter
      ((isOpen_lt continuous_const Complex.imCLM.continuous).measurableSet.inter
        (isClosed_le Complex.imCLM.continuous continuous_const).measurableSet)))

lemma ball_subset_sqIoc (z₀ : ℂ) (r₀ : ℝ) : Metric.ball z₀ r₀ ⊆ sqIoc z₀ r₀ := fun w hw => by
  have hre : |w.re - z₀.re| < r₀ := (Complex.abs_re_le_norm (w - z₀)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  have him : |w.im - z₀.im| < r₀ := (Complex.abs_im_le_norm (w - z₀)).trans_lt (by simpa [Metric.mem_ball, dist_eq_norm] using hw)
  exact ⟨by linarith [(abs_lt.mp hre).1], by linarith [(abs_lt.mp hre).2],
         by linarith [(abs_lt.mp him).1], by linarith [(abs_lt.mp him).2]⟩

lemma continuous_toC_sq (z₀ : ℂ) (r₀ : ℝ) : Continuous (toC_sq z₀ r₀) := by
  have hEq : toC_sq z₀ r₀ = fun p : ℝ × ℝ => z₀ + ((r₀ / Real.pi : ℝ) : ℂ) *
      Complex.equivRealProdCLM.symm (p.1 - Real.pi, p.2 - Real.pi) := rfl
  rw [hEq]
  exact continuous_const.add (continuous_const.mul (Complex.equivRealProdCLM.symm.continuous.comp
    ((continuous_fst.sub continuous_const).prodMk (continuous_snd.sub continuous_const))))

lemma map_toC_sq {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) :
    Measure.map (toC_sq z₀ r₀) μT2 =
      ENNReal.ofReal ((Real.pi / r₀) ^ 2) • (volume : Measure ℂ).restrict (sqIoc z₀ r₀) := by
  let sc : ℝ := r₀ / Real.pi
  have hsc_pos : 0 < sc := div_pos hr₀ Real.pi_pos
  have hsc_inv : sc⁻¹ = Real.pi / r₀ := inv_div r₀ Real.pi
  have hme : MeasurableEmbedding (toC_sq z₀ r₀) :=
    (Homeomorph.mk ⟨toC_sq z₀ r₀, ofC_sq z₀ r₀, ofC_toC_sq hr₀, toC_ofC_sq hr₀⟩
      (continuous_toC_sq z₀ r₀) (by unfold ofC_sq; fun_prop)).measurableEmbedding
  ext s hs
  rw [Measure.map_apply hme.measurable hs, smul_apply, smul_eq_mul, Measure.restrict_apply hs]
  have himg : toC_sq z₀ r₀ '' (Set.Ioc (0 : ℝ) twoPi ×ˢ Set.Ioc (0 : ℝ) twoPi) = sqIoc z₀ r₀ := by
    ext w; constructor
    · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩
      have hlo : z₀.re - r₀ < z₀.re + sc * (x - Real.pi) := by
        have : -r₀ < sc * (x - Real.pi) := by
          have := mul_lt_mul_of_pos_left (by linarith [hx.1] : -Real.pi < x - Real.pi) hsc_pos
          rwa [show sc * -Real.pi = -r₀ by dsimp [sc]; field_simp [Real.pi_pos.ne']] at this
        linarith
      have hhi : z₀.re + sc * (x - Real.pi) ≤ z₀.re + r₀ := by
        have : sc * (x - Real.pi) ≤ r₀ := by
          have := mul_le_mul_of_nonneg_left (by unfold twoPi at hx; linarith [hx.2] : x - Real.pi ≤ Real.pi) hsc_pos.le
          rwa [show sc * Real.pi = r₀ by dsimp [sc]; field_simp [Real.pi_pos.ne']] at this
        linarith
      have hlo2 : z₀.im - r₀ < z₀.im + sc * (y - Real.pi) := by
        have : -r₀ < sc * (y - Real.pi) := by
          have := mul_lt_mul_of_pos_left (by linarith [hy.1] : -Real.pi < y - Real.pi) hsc_pos
          rwa [show sc * -Real.pi = -r₀ by dsimp [sc]; field_simp [Real.pi_pos.ne']] at this
        linarith
      have hhi2 : z₀.im + sc * (y - Real.pi) ≤ z₀.im + r₀ := by
        have : sc * (y - Real.pi) ≤ r₀ := by
          have := mul_le_mul_of_nonneg_left (by unfold twoPi at hy; linarith [hy.2] : y - Real.pi ≤ Real.pi) hsc_pos.le
          rwa [show sc * Real.pi = r₀ by dsimp [sc]; field_simp [Real.pi_pos.ne']] at this
        linarith
      simpa [sqIoc, toC_sq, sc] using And.intro hlo (And.intro hhi (And.intro hlo2 hhi2))
    · intro hw
      refine ⟨ofC_sq z₀ r₀ w, ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩, toC_ofC_sq hr₀ w⟩
      · dsimp [ofC_sq]
        have : -Real.pi < (Real.pi / r₀) * (w.re - z₀.re) := by
          have := mul_lt_mul_of_pos_left (by linarith [hw.1] : -r₀ < w.re - z₀.re) (div_pos Real.pi_pos hr₀)
          rwa [show Real.pi / r₀ * -r₀ = -Real.pi by field_simp [hr₀.ne']] at this
        simpa [Complex.sub_re] using by linarith
      · dsimp [ofC_sq]; unfold twoPi
        have : (Real.pi / r₀) * (w.re - z₀.re) ≤ Real.pi := by
          have := mul_le_mul_of_nonneg_left (by linarith [hw.2.1] : w.re - z₀.re ≤ r₀) (div_pos Real.pi_pos hr₀).le
          rwa [show Real.pi / r₀ * r₀ = Real.pi by field_simp [hr₀.ne']] at this
        simpa [Complex.sub_re] using by linarith
      · dsimp [ofC_sq]
        have : -Real.pi < (Real.pi / r₀) * (w.im - z₀.im) := by
          have := mul_lt_mul_of_pos_left (by linarith [hw.2.2.1] : -r₀ < w.im - z₀.im) (div_pos Real.pi_pos hr₀)
          rwa [show Real.pi / r₀ * -r₀ = -Real.pi by field_simp [hr₀.ne']] at this
        simpa [Complex.sub_im] using by linarith
      · dsimp [ofC_sq]; unfold twoPi
        have : (Real.pi / r₀) * (w.im - z₀.im) ≤ Real.pi := by
          have := mul_le_mul_of_nonneg_left (by linarith [hw.2.2.2] : w.im - z₀.im ≤ r₀) (div_pos Real.pi_pos hr₀).le
          rwa [show Real.pi / r₀ * r₀ = Real.pi by field_simp [hr₀.ne']] at this
        simpa [Complex.sub_im] using by linarith
  have hpre : toC_sq z₀ r₀ ⁻¹' s ∩ (Set.Ioc 0 twoPi ×ˢ Set.Ioc 0 twoPi) =
      toC_sq z₀ r₀ ⁻¹' (s ∩ sqIoc z₀ r₀) := by
    ext p; constructor
    · rintro ⟨hp1, hp2⟩; exact ⟨hp1, himg ▸ ⟨p, hp2, rfl⟩⟩
    · rintro ⟨hp1, hp2⟩; refine ⟨hp1, ?_⟩
      obtain ⟨q, hq, hqe⟩ := himg.symm ▸ hp2
      have : p = q := by have := congrArg (ofC_sq z₀ r₀) hqe; simpa [ofC_toC_sq hr₀] using this.symm
      rwa [this]
  rw [μT2_eq_restrict, Measure.restrict_apply (hme.measurable hs), hpre]
  have hpre_eq : toC_sq z₀ r₀ ⁻¹' (s ∩ sqIoc z₀ r₀) =
      (fun p : ℝ × ℝ => (z₀.re + sc * (p.1 - Real.pi), z₀.im + sc * (p.2 - Real.pi))) ⁻¹'
      (Complex.equivRealProdCLM.symm ⁻¹' (s ∩ sqIoc z₀ r₀)) := by
    ext ⟨x, y⟩
    have hpt : toC_sq z₀ r₀ (x, y) = Complex.equivRealProdCLM.symm
        (z₀.re + sc * (x - Real.pi), z₀.im + sc * (y - Real.pi)) := by
      apply Complex.ext <;> simp [toC_sq, sc, Complex.equivRealProdCLM_symm_apply]
    simp only [Set.mem_preimage, hpt]
  rw [hpre_eq]
  have hvol_eq : ∀ t : Set (ℝ × ℝ), MeasurableSet t →
      (volume.prod volume) ((fun p : ℝ × ℝ => (z₀.re + sc * (p.1 - Real.pi), z₀.im + sc * (p.2 - Real.pi))) ⁻¹' t) =
      ENNReal.ofReal ((Real.pi / r₀) ^ 2) * (volume.prod volume) t := fun t ht => by
    let fx : ℝ → ℝ := fun x => z₀.re + sc * (x - Real.pi)
    let fy : ℝ → ℝ := fun y => z₀.im + sc * (y - Real.pi)
    have hmx : Measure.map fx volume = ENNReal.ofReal sc⁻¹ • volume := by
      ext u hu
      rw [Measure.map_apply (by fun_prop) hu, smul_apply, smul_eq_mul]
      have hfx_eq : fx = fun x => sc * x + (z₀.re - sc * Real.pi) := funext fun x => by dsimp [fx]; ring
      rw [hfx_eq, show (fun x => sc * x + (z₀.re - sc * Real.pi)) ⁻¹' u =
        (sc * ·) ⁻¹' ((· + (z₀.re - sc * Real.pi)) ⁻¹' u) from rfl,
        Real.volume_preimage_mul_left hsc_pos.ne', measure_preimage_add_right,
        abs_of_pos (inv_pos.mpr hsc_pos)]
    have hmy : Measure.map fy volume = ENNReal.ofReal sc⁻¹ • volume := by
      ext u hu
      rw [Measure.map_apply (by fun_prop) hu, smul_apply, smul_eq_mul]
      have hfy_eq : fy = fun y => sc * y + (z₀.im - sc * Real.pi) := funext fun y => by dsimp [fy]; ring
      rw [hfy_eq, show (fun y => sc * y + (z₀.im - sc * Real.pi)) ⁻¹' u =
        (sc * ·) ⁻¹' ((· + (z₀.im - sc * Real.pi)) ⁻¹' u) from rfl,
        Real.volume_preimage_mul_left hsc_pos.ne', measure_preimage_add_right,
        abs_of_pos (inv_pos.mpr hsc_pos)]
    have hmp : Measure.map (Prod.map fx fy) (volume.prod volume) =
        ENNReal.ofReal ((Real.pi / r₀) ^ 2) • (volume.prod volume) := by
      rw [← Measure.map_prod_map volume volume (by fun_prop) (by fun_prop), hmx, hmy,
        Measure.prod_smul_left, Measure.prod_smul_right, smul_smul,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hsc_pos.le), ← sq, hsc_inv]
    have := congrArg (fun μ => μ t) hmp
    rw [Measure.map_apply (by fun_prop) ht, smul_apply, smul_eq_mul] at this
    exact this
  rw [hvol_eq _ (Complex.equivRealProdCLM.symm.continuous.measurable (hs.inter (sqIoc_measurableSet z₀ r₀)))]
  congr 1
  rw [← Measure.volume_eq_prod ℝ ℝ]
  exact Complex.volume_preserving_equiv_real_prod.symm.measure_preimage
    (hs.inter (sqIoc_measurableSet z₀ r₀)).nullMeasurableSet

lemma integral_toC_sq_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) (g : ℂ → E)
    (hg : AEStronglyMeasurable g (volume.restrict (sqIoc z₀ r₀))) :
    ∫ p, g (toC_sq z₀ r₀ p) ∂μT2 = (Real.pi / r₀) ^ 2 • ∫ z in sqIoc z₀ r₀, g z := by
  have hme_c : AEMeasurable (toC_sq z₀ r₀) μT2 := (continuous_toC_sq z₀ r₀).aemeasurable
  have hg' : AEStronglyMeasurable g (Measure.map (toC_sq z₀ r₀) μT2) :=
    hg.mono_ac (by rw [map_toC_sq hr₀]; exact Measure.smul_absolutelyContinuous)
  have := integral_map hme_c hg'
  rw [map_toC_sq hr₀, integral_smul_measure, ENNReal.toReal_ofReal (by positivity)] at this
  exact this.symm

lemma aestronglyMeasurable_toC_sq {E : Type*} [NormedAddCommGroup E] {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    {g : ℂ → E} (hg : AEStronglyMeasurable g (volume.restrict (sqIoc z₀ r₀))) :
    AEStronglyMeasurable (fun p => g (toC_sq z₀ r₀ p)) μT2 := by
  have hmeas : Measurable (toC_sq z₀ r₀) := (continuous_toC_sq z₀ r₀).measurable
  have hac : Measure.map (toC_sq z₀ r₀) μT2 ≪ volume.restrict (sqIoc z₀ r₀) := by
    rw [map_toC_sq hr₀]; exact Measure.smul_absolutelyContinuous
  exact hg.comp_quasiMeasurePreserving ⟨hmeas.aemeasurable, hac⟩

lemma memLp_toC_sq {z₀ : ℂ} {r₀ : ℝ} (hr₀ : 0 < r₀) {g : ℂ → ℂ}
    (hg : MemLp g 2 (volume.restrict (sqIoc z₀ r₀))) :
    MemLp (fun p => g (toC_sq z₀ r₀ p)) 2 μT2 := by
  refine (memLp_norm_iff (aestronglyMeasurable_toC_sq hr₀ hg.aestronglyMeasurable)).mp
    ((memLp_two_iff_integrable_sq (aestronglyMeasurable_toC_sq hr₀ hg.aestronglyMeasurable).norm).mpr ?_)
  have hi : Integrable (fun z => ‖g z‖ ^ 2) (volume.restrict (sqIoc z₀ r₀)) :=
    (memLp_two_iff_integrable_sq hg.aestronglyMeasurable.norm).mp hg.norm
  have hme_c : Measurable (toC_sq z₀ r₀) := (continuous_toC_sq z₀ r₀).measurable
  have hsm : Integrable (fun z => ‖g z‖ ^ 2) (Measure.map (toC_sq z₀ r₀) μT2) := by
    rw [map_toC_sq hr₀]; exact hi.smul_measure ENNReal.ofReal_ne_top
  exact hsm.comp_measurable hme_c
