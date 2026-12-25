import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.AsyC
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.OK
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.LiftFinal

/-!
Manuscript Lemma lift25 at one complex specialization `T = t` with `t` in the maximal order
of an imaginary quadratic field: a nonzero quotient there has modulus at least one, and the
complex root bound is the same as the real one.
-/

namespace SIO

open SurfaceCore Polynomial Finset

lemma IsO.eval_ev {q : Qd} {t : ℂ} (ht : IsO q t) (p : Polynomial ℤ) : IsO q (ev p t) := by
  have := ht.eval p
  rwa [ev, Polynomial.aeval_def, algebraMap_int_eq]

lemma norm_sum_pow_le (c : ℕ → ℤ) (A : ℤ) (hc : ∀ i, |c i| ≤ A) (t : ℂ) (d : ℕ) :
    ‖∑ i ∈ range d, c i • t ^ i‖ ≤ (A : ℝ) * ∑ i ∈ range d, ‖t‖ ^ i := by
  refine (norm_sum_le _ _).trans ?_
  rw [mul_sum]
  refine sum_le_sum (fun i _ => ?_)
  rw [norm_term]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc i) (by positivity)

lemma geom_leR (A t : ℝ) (hA : A ≤ t - 1) (d : ℕ) (ht : 0 ≤ t) :
    A * ∑ i ∈ range d, t ^ i ≤ t ^ d - 1 := by
  have hs : 0 ≤ ∑ i ∈ range d, t ^ i := sum_nonneg (fun i _ => pow_nonneg ht i)
  have hg := geom_sum_mul t d
  calc A * ∑ i ∈ range d, t ^ i ≤ (t - 1) * ∑ i ∈ range d, t ^ i :=
        mul_le_mul_of_nonneg_right hA hs
    _ = t ^ d - 1 := by rw [mul_comm]; exact hg

/-- The complex root bound and the size comparison with a monic divisor. -/
theorem eq_zero_of_eval_dvdC {q : Qd} {H R : Polynomial ℤ} (hH : H.Monic)
    (hR : R.natDegree < H.natDegree) {A B : ℤ} (hA : ∀ s, |R.coeff s| ≤ A)
    (hB : ∀ s, |H.coeff s| ≤ B) (t : ℂ) (ht : ((A + B + 1 : ℤ) : ℝ) ≤ ‖t‖)
    (hdvd : ODvd q (ev H t) (ev R t)) : R = 0 := by
  have hA0 : (0 : ℝ) ≤ A := by exact_mod_cast (abs_nonneg _).trans (hA 0)
  have hB0 : (0 : ℝ) ≤ B := by exact_mod_cast (abs_nonneg _).trans (hB 0)
  push_cast at ht
  have ht0 : 0 ≤ ‖t‖ := norm_nonneg t
  set d := H.natDegree
  have hRt : ‖ev R t‖ ≤ (A : ℝ) * ∑ i ∈ range d, ‖t‖ ^ i := by
    rw [ev, aeval_eq_sum_range' hR]
    exact norm_sum_pow_le _ A hA t d
  have hHt : ev H t = t ^ d + ∑ i ∈ range d, H.coeff i • t ^ i := by
    rw [ev, aeval_eq_sum_range' (Nat.lt_succ_self d), sum_range_succ, hH.coeff_natDegree]
    rw [one_smul, add_comm]
  have hL : ‖∑ i ∈ range d, H.coeff i • t ^ i‖ ≤ (B : ℝ) * ∑ i ∈ range d, ‖t‖ ^ i :=
    norm_sum_pow_le _ B hB t d
  have hgeom := geom_leR ((A : ℝ) + B) ‖t‖ (by linarith) d ht0
  have hlt : ‖ev R t‖ < ‖ev H t‖ := by
    rw [hHt]
    have h1 : ‖t ^ d‖ ≤ ‖t ^ d + ∑ i ∈ range d, H.coeff i • t ^ i‖
        + ‖∑ i ∈ range d, H.coeff i • t ^ i‖ := by
      have := norm_sub_le (t ^ d + ∑ i ∈ range d, H.coeff i • t ^ i)
        (∑ i ∈ range d, H.coeff i • t ^ i)
      simpa using this
    rw [norm_pow] at h1
    nlinarith
  have hR0 : ev R t = 0 := by
    by_contra hne
    have := hdvd.norm_le hne
    linarith
  by_contra hne
  set e := R.natDegree
  have hlc : R.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hlc1 : (1 : ℝ) ≤ |(R.leadingCoeff : ℝ)| := by
    rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hlc
  have hRe : ev R t = R.leadingCoeff • t ^ e + ∑ i ∈ range e, R.coeff i • t ^ i := by
    rw [ev, aeval_eq_sum_range' (Nat.lt_succ_self e), sum_range_succ, add_comm]
    rfl
  have hS : ‖∑ i ∈ range e, R.coeff i • t ^ i‖ ≤ (A : ℝ) * ∑ i ∈ range e, ‖t‖ ^ i :=
    norm_sum_pow_le _ A hA t e
  have hg2 := geom_leR (A : ℝ) ‖t‖ (by linarith) e ht0
  have hte : 0 ≤ ‖t‖ ^ e := pow_nonneg ht0 e
  have h1 : ‖R.leadingCoeff • t ^ e‖ = |(R.leadingCoeff : ℝ)| * ‖t‖ ^ e := norm_term _ _ _
  have h2 : R.leadingCoeff • t ^ e = -∑ i ∈ range e, R.coeff i • t ^ i := by
    rw [hRe] at hR0; linear_combination hR0
  rw [h2, norm_neg] at h1
  nlinarith

/-- One large specialization in the order detects divisibility by a monic `H`. -/
theorem dvd_of_eval_dvdC {H : Polynomial ℤ} (hH : H.Monic) (D : ℕ) :
    ∃ c : ℕ, ∀ (q : Qd) (A : ℤ) (R : Polynomial ℤ), Bnd D A R → ∀ t : ℂ, IsO q t →
      (c : ℝ) * ((A : ℝ) + 1) ≤ ‖t‖ → ODvd q (ev H t) (ev R t) → H ∣ R := by
  by_cases h1 : H = 1
  · exact ⟨0, fun _ A R _ t _ _ _ => by rw [h1]; exact one_dvd R⟩
  obtain ⟨B, hB⟩ := exists_bnd H
  obtain ⟨Dr, Ar, hr⟩ := exists_bnd_range (fun i => ((X : Polynomial ℤ) ^ i).modByMonic H) (D + 1)
  have hB0 := hB.nonneg
  have hAr0 : 0 ≤ Ar := (hr 0 (by omega)).nonneg
  refine ⟨((D + 1) * Ar + B + 1).toNat, fun q A R hR t htO ht hdvd => ?_⟩
  have hA0 := hR.nonneg
  rw [show (((((D + 1) * Ar + B + 1).toNat : ℕ)) : ℝ) = (((D + 1) * Ar + B + 1 : ℤ) : ℝ) by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg (by positivity)]] at ht
  have hsum : R.modByMonic H = ∑ i ∈ range (D + 1), R.coeff i •
      (((X : Polynomial ℤ) ^ i).modByMonic H) := by
    conv_lhs => rw [as_sum_range' R (D + 1) (Nat.lt_succ_of_le hR.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← smul_X_eq_monomial, map_smul, modByMonicHom_apply]
  have hcoef : ∀ s, |(R.modByMonic H).coeff s| ≤ (D + 1) * Ar * A := by
    intro s
    rw [hsum, finsetSum_coeff]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ range (D + 1),
        |(R.coeff i • (((X : Polynomial ℤ) ^ i).modByMonic H)).coeff s| ≤ Ar * A := by
      intro i hi
      rw [smul_eq_C_mul, coeff_C_mul, abs_mul, mul_comm]
      exact mul_le_mul ((hr i (mem_range.mp hi)).2 s) (hR.2 i) (abs_nonneg _) hAr0
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring_nf; rfl
  have hdeg : (R.modByMonic H).natDegree < H.natDegree := natDegree_modByMonic_lt R hH h1
  have hdvd' : ODvd q (ev H t) (ev (R.modByMonic H) t) := by
    obtain ⟨k, hk, hkR⟩ := hdvd
    have e := modByMonic_add_div R H
    have e2 : ev R t = ev (R.modByMonic H) t + ev H t * ev (R.divByMonic H) t := by
      rw [← ev_mul, ← ev_add, e]
    refine ⟨k - ev (R.divByMonic H) t, hk.sub (htO.eval_ev _), ?_⟩
    rw [mul_sub, ← hkR, e2]; ring
  have ht' : (((D + 1) * Ar * A + B + 1 : ℤ) : ℝ) ≤ ‖t‖ := by
    have : ((D : ℤ) + 1) * Ar * A + B + 1 ≤ (((D : ℤ) + 1) * Ar + B + 1) * (A + 1) := by
      nlinarith
    have h' : ((((D : ℤ) + 1) * Ar * A + B + 1 : ℤ) : ℝ) ≤
        ((((D : ℤ) + 1) * Ar + B + 1 : ℤ) : ℝ) * ((A : ℝ) + 1) := by
      exact_mod_cast this
    push_cast at h' ht ⊢
    linarith
  have h0 := eq_zero_of_eval_dvdC hH hdeg hcoef hB.2 t ht' hdvd'
  exact (modByMonic_eq_zero_iff_dvd hH).mp h0

end SIO
