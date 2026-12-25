import Mathlib
import Conjectures.CenterManuscripts.SurfaceUniformNegativeCount.Tags
namespace Twig
noncomputable section

open SurfaceCore SIO SurfaceDigitLength Polynomial
-- Portions adapted from jiazhenz026, SurfaceImaginaryOrders, commit 7db68c92 (Apache-2.0).

theorem get_cfg (W : ℕ → Prop) (hW : REPred W) :
    ∃ (G : Cfg) (X : Aux G.data) (L : LiftHyp G.data), G.Ok W ∧ Compat G.data X L ∧ Budget G.data X := by
  obtain ⟨G, h⟩ := exists_cfg W hW
  set N := bnd G.data (auxOf h) + G.K.natDegree + 1 with hN
  have hN2 : G.K.natDegree < 2 * N := by omega
  have h' := raiseK_ok h N hN2
  refine ⟨raiseK G N, auxOf h', Cfg.liftHyp h', h', compat_of h', ?_⟩
  apply budget_of
  have e1 : bnd (raiseK G N).data (auxOf h') = bnd G.data (auxOf h) := rfl
  have e2 : (raiseK G N).data.K.natDegree = 2 * G.S.natDegree + 2 * N := raiseK_deg h N hN2
  rw [e1, e2]; omega


set_option maxHeartbeats 2000000 in
theorem witnesses {D : Data} {W : ℕ → Prop} (hD : D.Good W) (X : Aux D) :
    ∃ T0 : ℕ, (pdOf X).P.totalDegree = 3 ∧
      (∀ e : ℕ, W e → ∀ M : ℕ, ∃ (XX Y Z : ℤ → ℤ) (c k : ℕ), ∀ T : ℤ, (T0 : ℤ) ≤ T →
        evP (pdOf X).P T e (XX T) (Y T) (Z T) = 0 ∧ T ^ M ≤ Z T ∧ Z T ≤ Z (T + 1) ∧
          Z T ≤ (c : ℤ) * T ^ k) := by
  have hE : Extra D := ⟨hD.cX_lc, hD.cY_lc, hD.wz_lc, hD.wz_lt⟩
  obtain ⟨T1, hT1⟩ := ev_big hD hE X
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
  refine ⟨T0, htd, ?_⟩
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

end
end Twig
