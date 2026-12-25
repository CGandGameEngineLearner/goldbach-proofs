import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterBarrier.Local

namespace SFB
noncomputable section

open SurfaceCore Polynomial Finset

-- The coefficient estimate is adapted from SurfaceCore.dvd_of_eval_dvd (LiftBnd).
lemma dvd_near {H : ℤ[X]} (hH : H.Monic) (D : ℕ) (m : ℕ) (hm : 0 < m) :
    ∃ c : ℕ, ∀ {A : ℤ} {R U : ℤ[X]} {n : ℕ}, Bnd D A R → H ∣ U - R →
      Near H m n U → (c:ℤ)*A < n → H ∣ U := by
  obtain ⟨Dr, Ar, hr⟩ := exists_bnd_range (fun i => ((X : Polynomial ℤ) ^ i).modByMonic H) (D + 1)
  have hAr0 : 0 ≤ Ar := (hr 0 (by omega)).nonneg
  refine ⟨((m:ℤ)*((D:ℤ)+1)*Ar).toNat,fun {A R U n} hR hd hh hn => ?_⟩
  have hA0 := hR.nonneg
  rw [Int.toNat_of_nonneg (by positivity)] at hn
  -- the remainder as a combination of the remainders of powers
  have hsum : R.modByMonic H = ∑ i ∈ range (D + 1), R.coeff i • (((X : Polynomial ℤ) ^ i).modByMonic H) := by
    conv_lhs => rw [as_sum_range' R (D + 1) (Nat.lt_succ_of_le hR.1)]
    rw [← modByMonicHom_apply, map_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← smul_X_eq_monomial, map_smul, modByMonicHom_apply]
  have hcoef : ∀ s, |(R.modByMonic H).coeff s| ≤ (D + 1) * Ar * A := by
    intro s
    rw [hsum, finsetSum_coeff]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have : ∀ i ∈ range (D + 1), |(R.coeff i • (((X : Polynomial ℤ) ^ i).modByMonic H)).coeff s| ≤ Ar * A := by
      intro i hi
      rw [smul_eq_C_mul, coeff_C_mul, abs_mul, mul_comm]
      exact mul_le_mul ((hr i (mem_range.mp hi)).2 s) (hR.2 i) (abs_nonneg _) hAr0
    refine (sum_le_sum this).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast; ring_nf; rfl
  obtain ⟨z,hz⟩ := hh.trans (by simpa using (dvd_neg.mpr hd) : H ∣ R-U)
  have he := (modByMonic_eq_zero_iff_dvd hH).mpr hz
  rw [← modByMonicHom_apply,map_sub,map_nsmul,map_nsmul,sub_eq_zero,modByMonicHom_apply,
    modByMonicHom_apply] at he
  have hr0 : R.modByMonic H = 0 := by
    ext s
    have hs := congrArg (lcoeff ℤ s) he
    rw [map_nsmul,map_nsmul,lcoeff_apply,lcoeff_apply,nsmul_eq_mul,nsmul_eq_mul] at hs
    have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
    have hl : |(m:ℤ)*(R.modByMonic H).coeff s| < n := by
      rw [abs_mul,abs_of_pos hm']
      apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hcoef s) hm'.le)
      linarith
    have h0 : (z.modByMonic H).coeff s = 0 := by
      rw [hs,abs_mul,abs_of_nonneg (Int.natCast_nonneg _)] at hl
      by_contra h
      have h1 : 1 ≤ |(z.modByMonic H).coeff s| := by have := abs_pos.mpr h;omega
      nlinarith [Int.natCast_nonneg n]
    rw [h0,mul_zero] at hs
    change (R.modByMonic H).coeff s = 0
    exact (mul_eq_zero.mp hs).resolve_left hm'.ne'
  simpa using dvd_add hd ((modByMonic_eq_zero_iff_dvd hH).mp hr0)

end
end SFB
