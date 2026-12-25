import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SecProof

/-!
Completeness (exact long words give monotone integer families) and the assembly of
`DigitCore W` from the core data.
-/

namespace SurfaceDigitLength

open SurfaceCore Polynomial

section

variable {W : ℕ → Prop} {D : Data}

lemma toQ_ofNat (e : ℕ) : Data.toQ (e : ℤ[X]) = (e : ℚ[X]) := by simp [Data.toQ]

/-- Integral identities of an exact word. -/
lemma exact_ids (X : Aux D) (e : ℕ) (w : List (Fin 3)) (x y z : ℤ[X])
    (hex : D.fwdQ e (Data.toQ x) (Data.toQ y) (Data.toQ z) = fun i => Data.toQ (D.orb w i)) :
    D.α + D.cX * x = D.orb w 0 ∧ D.β + D.cY * y = D.orb w 1 ∧
      X.W0 + X.We * (e : ℤ[X]) + X.Wx * x + X.Wy * y + X.Wz * z = (X.M : ℤ[X]) * D.orb w 2 := by
  have h0 := congrFun hex 0
  have h1 := congrFun hex 1
  have h2 := congrFun hex 2
  simp only [Data.fwdQ, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2
  refine ⟨toQ_injective ?_, toQ_injective ?_, toQ_injective ?_⟩
  · simp only [Data.toQ, Polynomial.map_add, Polynomial.map_mul] at h0 ⊢; exact h0
  · simp only [Data.toQ, Polynomial.map_add, Polynomial.map_mul] at h1 ⊢; exact h1
  · have e1 : Data.toQ (X.W0 + X.We * (e : ℤ[X]) + X.Wx * x + X.Wy * y + X.Wz * z) =
        (X.M : ℚ[X]) * (D.w0 + D.we * (e : ℚ[X]) + D.wx * Data.toQ x + D.wy * Data.toQ y
          + D.wz * Data.toQ z) := by
      have : Data.toQ (X.W0 + X.We * (e : ℤ[X]) + X.Wx * x + X.Wy * y + X.Wz * z) =
          Data.toQ X.W0 + Data.toQ X.We * Data.toQ (e : ℤ[X]) + Data.toQ X.Wx * Data.toQ x
            + Data.toQ X.Wy * Data.toQ y + Data.toQ X.Wz * Data.toQ z := by
        simp only [Data.toQ, Polynomial.map_add, Polynomial.map_mul]
      rw [this, X.h0, X.he, X.hx, X.hy, X.hz, toQ_ofNat]; ring
    rw [e1, h2]
    simp only [Data.toQ, Polynomial.map_mul, Polynomial.map_natCast]

set_option maxHeartbeats 1000000 in
/-- Section 3 with the four extra facts on the data. -/
theorem sec3_ext (hD : D.Good W) (hE : Extra D) : DigitCore W := by
  obtain ⟨X⟩ := aux_exists D hD
  obtain ⟨T1, hT1⟩ := ev_big hD hE X
  obtain ⟨C, r, hlift⟩ := hD.lift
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
    (pdOf X).totalDegree_P N0 (by show ((X.M : ℤ)) ≠ 0; exact_mod_cast X.Mpos.ne') hK0 (hD.cX_ne 0) (hD.cY_ne 0) hN
  refine ⟨(pdOf X).P, T0, C, r, X.C3, htd, by omega, ?_, ?_⟩
  · intro e T x y z hT h0
    have := sound_at hD X (hBig T hT) C r hlift e x y z h0
    exact this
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
    -- identities at an integer
    have ids : ∀ t : ℤ, D.α.eval t + D.cX.eval t * x.eval t = orbAt D w t 0 ∧
        D.β.eval t + D.cY.eval t * y.eval t = orbAt D w t 1 ∧
        wnum X t e (x.eval t) (y.eval t) (z.eval t + t ^ X.d * (1 + e + x.eval t + y.eval t))
          = (X.M : ℤ) * orbAt D w t 2 := by
      intro t
      refine ⟨?_, ?_, ?_⟩
      · have := congrArg (Polynomial.eval t) i0
        rw [eval_add, eval_mul, orb_eval] at this; exact this
      · have := congrArg (Polynomial.eval t) i1
        rw [eval_add, eval_mul, orb_eval] at this; exact this
      · have := congrArg (Polynomial.eval t) i2
        simp only [eval_add, eval_mul, eval_natCast] at this
        rw [orb_eval] at this
        simp only [wnum]
        unfold orbAt
        rw [← this]; ring
    obtain ⟨hu, hv, hw⟩ := ids T
    obtain ⟨hu1, hv1, hw1⟩ := ids (T + 1)
    obtain ⟨-, -, hz1, -, -, hgrow⟩ := core_at hD X B e w hred _ _ _ hu hv hw
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- the equation
      rw [evP_pd, hu, hv, hw, Gp_cub, ← p_eq, orbAt, cub_act, ← kappa_eval, sub_self, mul_zero]
    · -- growth
      have h1 : T ^ (Mt + X.C3) ≤ T ^ w.length := pow_le_pow_right₀ (by omega) hlen
      have h2 : T ^ (Mt + X.C3) = T ^ X.C3 * T ^ Mt := by rw [pow_add, mul_comm]
      have h3 : 0 < T ^ X.C3 := pow_pos (by omega) _
      have : T ^ X.C3 * T ^ Mt ≤ T ^ X.C3 * (z.eval T + T ^ X.d * (1 + e + x.eval T + y.eval T)) := by
        linarith
      exact le_of_mul_le_mul_left this h3
    · -- monotonicity
      exact mono_at hD X B B1 e w hred _ _ _ _ _ _ hu hv hw hu1 hv1 hw1
    · -- polynomial bound
      have hev : Zpoly.eval T = z.eval T + T ^ X.d * (1 + e + x.eval T + y.eval T) := by
        simp [hZp]
      have h1 := abs_eval_le Zpoly T (by omega)
      rw [hev] at h1
      have hc : ((cB Zpoly).toNat : ℤ) = cB Zpoly := Int.toNat_of_nonneg (cB_nonneg _)
      rw [hc]
      exact (le_abs_self _).trans h1

end

/-- Section 3, given the four extra facts for every core datum. -/
theorem sec3_of_extra (h : ∀ (W : ℕ → Prop) (D : Data), D.Good W → Extra D) : Sec3 :=
  fun W D hD => sec3_ext hD (h W D hD)

/-- Section 3 of the manuscript (the core now records the four extra facts in `Good`). -/
theorem sec3 : Sec3 :=
  sec3_of_extra (fun _ _ hD => ⟨hD.cX_lc, hD.cY_lc, hD.wz_lc, hD.wz_lt⟩)

/-- The task from the core theorem. -/
theorem target_of_core21 (h21 : SurfaceCore.Thm21) : Target := target_of_thm21 h21 sec3

end SurfaceDigitLength
