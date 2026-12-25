import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.CoreFull

/-! Copy of SIO.coreC with the data D X L exposed (so that the same polynomial serves both
conjuncts) and the lift and BigC facts returned. -/

namespace SurfaceImaginaryGrowth

open SurfaceCore SurfaceDigitLength Polynomial SIO

set_option maxHeartbeats 2000000 in
theorem coreD (W : ℕ → Prop) (D : Data) (X : Aux D) (L : LiftHyp D) (hD : D.Good W)
    (hc : Compat D X L) (hB : Budget D X) :
    ∃ (T0 C r C2 : ℕ) (R0 : ℝ),
      (pdOf X).P.totalDegree = 3 ∧ 2 ≤ T0 ∧
      (∀ e : ℕ, W e → ∀ M : ℕ, ∃ (X' Y Z : ℤ → ℤ) (c k : ℕ), ∀ T : ℤ, (T0 : ℤ) ≤ T →
        evP (pdOf X).P T e (X' T) (Y T) (Z T) = 0 ∧ T ^ M ≤ Z T ∧ Z T ≤ Z (T + 1) ∧
          Z T ≤ (c : ℤ) * T ^ k) ∧
      (∀ (q : Qd) (T : ℂ), IsO q T → R0 ≤ ‖T‖ → ∀ e : ℕ, (e : ℝ) ≤ ‖T‖ →
        ∀ x y z : ℂ, IsO q x → IsO q y → IsO q z → evPC (pdOf X).P T e x y z = 0 →
        (T.im = 0 → x.im = 0 ∧ y.im = 0 ∧ z.im = 0) ∧
        (W e ∨ ∃ n : ℕ, ‖T‖ ≤ (C : ℝ) * (1 + (e : ℝ) + (n : ℝ)) ^ r ∧
          ‖T‖ ^ n ≤ ‖T‖ ^ C2 * max 1 ‖z‖)) ∧
      (∀ (q : Qd) (e : ℕ) (w : List (Fin 3)) (t : ℂ), IsO q t →
        (C : ℝ) * (1 + (e : ℝ) + (w.length : ℝ)) ^ r < ‖t‖ →
        ODvd q (ev L.FX t) (ev (L.ν w 0) t) → ODvd q (ev L.FY t) (ev (L.ν w 1) t) →
        ODvd q (ev L.H t) (ev (L.Q e w) t) → D.Exact e w) ∧
      1 ≤ R0 ∧ (∀ T : ℂ, R0 ≤ ‖T‖ → BigC D X C2 T) := by
  have hE : Extra D := ⟨hD.cX_lc, hD.cY_lc, hD.wz_lc, hD.wz_lt⟩
  obtain ⟨T1, hT1⟩ := ev_big hD hE X
  obtain ⟨C, r, hlift⟩ := lift_ofC L
  obtain ⟨R0, hR0⟩ := bigC_ev hD X hB
  set T0 : ℕ := (max T1 2).toNat with hT0
  have hT0z : max T1 2 ≤ (T0 : ℤ) := by rw [hT0]; omega
  have hBig : ∀ T : ℤ, (T0 : ℤ) ≤ T → Big D X T := fun T hT =>
    hT1 T (le_trans (le_trans (le_max_left _ _) hT0z) hT)
  -- total degree
  have hWz0 : X.Wz.eval 0 ≠ 0 := by
    intro h
    have := X.eval_W X.Wz D.wz X.hz 0
    rw [h] at this
    push_cast at this
    have hw := hD.wz_ne 0
    push_cast at hw
    have hM : (X.M : ℚ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
    exact hw ((mul_eq_zero.mp this.symm).resolve_left hM)
  set N0 : ℤ := if X.Wx.eval 0 + X.Wy.eval 0 = 0 then 1 else 0 with hN0
  have hN : X.Wx.eval 0 + X.Wy.eval 0 + N0 * X.Wz.eval 0 ≠ 0 := by
    rw [hN0]; split_ifs with h
    · rw [h, one_mul, zero_add]; exact hWz0
    · rw [zero_mul, add_zero]; exact h
  have hK0 : D.K.eval 0 ≠ 0 := by
    have h1 := hD.growth 0
    have := hD.α_pos 0; have := hD.β_pos 0; have := hD.γ_pos 0; have := hD.S_pos 0
    have := abs_nonneg (D.a.eval 0); have := abs_nonneg (D.b.eval 0)
    have := abs_nonneg (D.c.eval 0)
    intro h; rw [h] at h1; linarith
  have htd : (pdOf X).P.totalDegree = 3 :=
    (pdOf X).totalDegree_P N0 (by show ((X.M : ℤ)) ≠ 0; exact_mod_cast X.Mpos.ne') hK0
      (hD.cX_ne 0) (hD.cY_ne 0) hN
  refine ⟨T0, C, r, (pden X).natDegree + 1, max R0 1, htd, by omega, ?_, ?_,
    fun q e w t ht h1 h2 h3 h4 => hlift q e w t ht h1 h2 h3 h4, le_max_right _ _,
    fun T hT => hR0 T (le_trans (le_max_left _ _) hT)⟩
  · intro e he Mt
    obtain ⟨w, hred, hlen, x, y, z, hex⟩ := hD.long_words e he (Mt + X.C3)
    obtain ⟨i0, i1, i2⟩ := exact_ids X e w x y z hex
    set Zpoly : ℤ[X] := z + Polynomial.X ^ X.d * (1 + (e : ℤ[X]) + x + y) with hZp
    refine ⟨fun T => x.eval T, fun T => y.eval T,
      fun T => z.eval T + T ^ X.d * (1 + e + x.eval T + y.eval T),
      (cB Zpoly).toNat, Zpoly.natDegree, ?_⟩
    intro T hT
    have B := hBig T hT
    have B1 := hBig (T + 1) (by omega)
    have hT2 := B.T2
    have ids : ∀ t : ℤ, D.α.eval t + D.cX.eval t * x.eval t = orbAt D w t 0 ∧
        D.β.eval t + D.cY.eval t * y.eval t = orbAt D w t 1 ∧
        wnum X t e (x.eval t) (y.eval t) (z.eval t + t ^ X.d * (1 + e + x.eval t + y.eval t))
          = (X.M : ℤ) * orbAt D w t 2 := by
      intro t
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (Polynomial.eval t) i0
        rw [eval_add, eval_mul, SurfaceDigitLength.orb_eval] at this; exact this
      · have := congrArg (Polynomial.eval t) i1
        rw [eval_add, eval_mul, SurfaceDigitLength.orb_eval] at this; exact this
      · have := congrArg (Polynomial.eval t) i2
        simp only [eval_add, eval_mul, eval_natCast] at this
        rw [SurfaceDigitLength.orb_eval] at this
        simp only [wnum]
        unfold orbAt
        rw [← this]; ring
    obtain ⟨hu, hv, hw⟩ := ids T
    obtain ⟨hu1, hv1, hw1⟩ := ids (T + 1)
    obtain ⟨-, -, hz1, -, -, hgrow⟩ := core_at hD X B e w hred _ _ _ hu hv hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [evP_pd, hu, hv, hw, Gp_cub, ← p_eq, orbAt, SurfaceDigitLength.cub_act, ← kappa_eval, sub_self, mul_zero]
    · have h1 : T ^ (Mt + X.C3) ≤ T ^ w.length := pow_le_pow_right₀ (by omega) hlen
      have h2 : T ^ (Mt + X.C3) = T ^ X.C3 * T ^ Mt := by rw [pow_add, mul_comm]
      have h3 : 0 < T ^ X.C3 := pow_pos (by omega) _
      have : T ^ X.C3 * T ^ Mt ≤ T ^ X.C3 * (z.eval T + T ^ X.d * (1 + e + x.eval T + y.eval T)) := by
        linarith
      exact le_of_mul_le_mul_left this h3
    · exact mono_at hD X B B1 e w hred _ _ _ _ _ _ hu hv hw hu1 hv1 hw1
    · have hev : Zpoly.eval T = z.eval T + T ^ X.d * (1 + e + x.eval T + y.eval T) := by
        simp [hZp]
      have h1 := abs_eval_le Zpoly T (by omega)
      rw [hev] at h1
      have hc : ((cB Zpoly).toNat : ℤ) = cB Zpoly := Int.toNat_of_nonneg (cB_nonneg _)
      rw [hc]
      exact (le_abs_self _).trans h1
  · intro q T hTO hT e he x y z hx hy hz h0
    have B := hR0 T (le_trans (le_max_left _ _) hT)
    obtain ⟨⟨w, hred, hu0, hv0, hw0⟩, hrest⟩ :=
      soundC hD X L hc (fun q e w t ht h1 h2 h3 h4 => hlift q e w t ht h1 h2 h3 h4) hTO B e he
        x y z hx hy hz h0
    refine ⟨fun hTr => ?_, hrest⟩
    have hpd := B.g7
    have hcX : ev D.cX T ≠ 0 := by
      intro h; apply hpd; simp [pden, ev_mul, h]
    have hcY : ev D.cY T ≠ 0 := by
      intro h; apply hpd; simp [pden, ev_mul, h]
    have hWz : ev X.Wz T ≠ 0 := by
      intro h; apply hpd; simp [pden, ev_mul, h]
    have im := fun p => ev_im_zero p hTr
    have hxr : x.im = 0 := by
      have h1 := congrArg Complex.im hu0
      simp only [Complex.add_im, Complex.mul_im, im, zero_mul, zero_add, add_zero] at h1
      have h2 : (ev D.cX T).re ≠ 0 := by
        intro h3; apply hcX; apply Complex.ext <;> simp [h3, im]
      exact (mul_eq_zero.mp h1).resolve_left h2
    have hyr : y.im = 0 := by
      have h1 := congrArg Complex.im hv0
      simp only [Complex.add_im, Complex.mul_im, im, zero_mul, zero_add, add_zero] at h1
      have h2 : (ev D.cY T).re ≠ 0 := by
        intro h3; apply hcY; apply Complex.ext <;> simp [h3, im]
      exact (mul_eq_zero.mp h1).resolve_left h2
    refine ⟨hxr, hyr, ?_⟩
    have h1 := congrArg Complex.im hw0
    have hTd : (T ^ X.d).im = 0 := by
      have : T = ((T.re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hTr]
      rw [this, ← Complex.ofReal_pow]; exact Complex.ofReal_im _
    have hTdr : T ^ X.d = (((T ^ X.d).re : ℝ) : ℂ) := by apply Complex.ext <;> simp [hTd]
    simp only [wnumC] at h1
    have hzu : (z - T ^ X.d * (1 + e + x + y)).im = z.im := by
      rw [Complex.sub_im, Complex.mul_im, hTd]
      simp [hxr, hyr]
    simp only [Complex.add_im, Complex.mul_im, im, zero_mul, zero_add, add_zero,
      Complex.natCast_im, Complex.natCast_re, mul_zero, hxr, hyr] at h1
    rw [hzu] at h1
    have h3 : (ev X.Wz T).re ≠ 0 := by
      intro h4; apply hWz; apply Complex.ext <;> simp [h4, im]
    exact (mul_eq_zero.mp h1).resolve_left h3

end SurfaceImaginaryGrowth
