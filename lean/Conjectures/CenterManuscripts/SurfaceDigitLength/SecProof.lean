import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.Glue2
import Conjectures.CenterManuscripts.SurfaceDigitLength.Main

/-!
Section 3 of the manuscript on top of the core data: soundness and completeness of the
sheared cubic, assembled into `DigitCore W`.
-/

namespace SurfaceDigitLength

open SurfaceCore Polynomial

section

variable {W : ℕ → Prop} {D : Data}

/-- The sheared polynomial data. -/
noncomputable def pdOf (X : Aux D) : PD :=
  ⟨X.M, D.K, D.a, D.b, D.c, D.κ, D.α, D.β, D.cX, D.cY, X.W0, X.We, X.Wx, X.Wy, X.Wz, X.d⟩

lemma evP_pd (X : Aux D) (T e x y z : ℤ) :
    evP (pdOf X).P T e x y z = Gp (X.M : ℤ) (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T)
      (D.κ.eval T) (D.α.eval T + D.cX.eval T * x) (D.β.eval T + D.cY.eval T * y)
      (wnum X T e x y z) :=
  (pdOf X).evP_P T e x y z

lemma desc_hyp (hD : D.Good W) (X : Aux D) {T : ℤ} (B : Big D X T) :
    DescHyp (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) (D.S.eval T) X.M (seedAt D T)
      ![D.α.eval T, D.β.eval T, D.γ.eval T] := by
  rw [seedAt_val]
  have h1 := hD.α_pos T; have h2 := hD.β_pos T; have h3 := hD.γ_pos T; have h4 := hD.S_pos T
  have dS : ∀ {p : ℤ[X]}, D.S ^ 2 ∣ p → D.S.eval T ∣ p.eval T := fun h =>
    Polynomial.eval_dvd ((dvd_pow_self D.S two_ne_zero).trans h)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro j; fin_cases j <;> simp <;> omega
  · simpa [P0, L1] using B.d1
  · simpa [P0] using B.d2
  · simpa [P0] using B.d3
  · simpa [P0, L1] using B.d4
  · simpa [P0, L1] using B.d5
  · exact_mod_cast X.Mpos
  · simpa using dS hD.cong_K
  · simpa using dS hD.cong_a
  · simpa using dS hD.cong_b
  · simpa using dS hD.cong_c
  · intro j; fin_cases j <;> simp <;> omega
  · intro j; fin_cases j
    · simpa using B.cα
    · simpa using B.cβ
    · simpa using B.cγ

lemma p_eq (p : Fin 3 → ℤ) : p = ![p 0, p 1, p 2] := by
  funext i; fin_cases i <;> rfl

set_option maxHeartbeats 1000000 in
/-- Soundness at one large integer. -/
theorem sound_at (hD : D.Good W) (X : Aux D) {T : ℤ} (B : Big D X T) (C r : ℕ)
    (hlift : ∀ (e : ℕ) (w : List (Fin 3)) (t : ℤ),
      (C : ℤ) * (1 + (e : ℤ) + (w.length : ℤ)) ^ r < t →
      (∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb w)) →
      ∃ x y z : Polynomial ℤ, D.fwdQ e (Data.toQ x) (Data.toQ y) (Data.toQ z) =
        fun i => Data.toQ (D.orb w i))
    (e : ℕ) (x y z : ℤ) (h0 : evP (pdOf X).P T e x y z = 0) :
    1 ≤ z ∧ (W e ∨ ∃ n : ℕ, T ≤ (C : ℤ) * (1 + e + n) ^ r ∧ T ^ n ≤ T ^ X.C3 * z ^ X.C3) := by
  rw [evP_pd] at h0
  set u := D.α.eval T + D.cX.eval T * x with hu
  set v := D.β.eval T + D.cY.eval T * y with hv
  set w' := wnum X T e x y z with hw'
  have hM0 : (X.M : ℤ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
  have hMq : (X.M : ℚ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
  -- integrality of the third coordinate
  set rq : ℚ := (w' : ℚ) / X.M with hrq
  have hr : (X.M : ℚ) * rq = w' := by rw [hrq]; field_simp
  have hq : rq ^ 2 - (((D.K.eval T * u * v + D.c.eval T : ℤ)) : ℚ) * rq
      + ((u ^ 2 + v ^ 2 - D.a.eval T * u - D.b.eval T * v - D.κ.eval T : ℤ) : ℚ) = 0 := by
    have h1 := congrArg (Int.castRingHom ℚ) h0
    rw [Gp_map, map_zero] at h1
    simp only [eq_intCast, Int.cast_natCast] at h1
    rw [← hr, Gp_cub] at h1
    have h2 : cub ((D.K.eval T : ℤ) : ℚ) ((D.a.eval T : ℤ) : ℚ) ((D.b.eval T : ℤ) : ℚ)
        ((D.c.eval T : ℤ) : ℚ) ![(u : ℚ), (v : ℚ), rq] - ((D.κ.eval T : ℤ) : ℚ) = 0 := by
      have := mul_eq_zero.mp h1
      rcases this with h | h
      · exact absurd (pow_eq_zero_iff (by norm_num) |>.mp h) hMq
      · exact h
    simp [cub] at h2
    push_cast
    linear_combination h2
  obtain ⟨n, hn⟩ := int_root hq
  have hwn : w' = X.M * n := by
    have : ((w' : ℤ) : ℚ) = ((X.M * n : ℤ) : ℚ) := by push_cast; rw [← hr, hn]
    exact_mod_cast this
  -- the integer point
  have hcub : cub (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) ![u, v, n] =
      cub (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) (seedAt D T) := by
    rw [hwn, Gp_cub] at h0
    have := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hM0)
    rw [← kappa_eval]; linarith
  have hS : D.S.eval T ∣ D.cX.eval T := Polynomial.eval_dvd hD.cong_fwd.1
  have hS' : D.S.eval T ∣ D.cY.eval T := Polynomial.eval_dvd hD.cong_fwd.2.1
  have hcong : Cong (D.S.eval T) X.M ![D.α.eval T, D.β.eval T, D.γ.eval T] ![u, v, n] := by
    intro j; fin_cases j
    · show D.S.eval T ∣ (X.M : ℤ) * (u - D.α.eval T)
      rw [hu, add_sub_cancel_left]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hS _) _
    · show D.S.eval T ∣ (X.M : ℤ) * (v - D.β.eval T)
      rw [hv, add_sub_cancel_left]
      exact Dvd.dvd.mul_left (Dvd.dvd.mul_right hS' _) _
    · show D.S.eval T ∣ (X.M : ℤ) * (n - D.γ.eval T)
      have e1 : (X.M : ℤ) * (n - D.γ.eval T) = (X.W0 - (X.M : ℤ[X]) * (D.γ + D.S)).eval T
          + X.M * D.S.eval T + X.We.eval T * e + X.Wx.eval T * x + X.Wy.eval T * y
          + X.Wz.eval T * (z - T ^ X.d * (1 + e + x + y)) := by
        have : (X.M : ℤ) * n = w' := hwn.symm
        rw [mul_sub, this, hw']; simp only [wnum, eval_sub, eval_mul, eval_natCast, eval_add]; ring
      rw [e1]
      refine dvd_add (dvd_add (dvd_add (dvd_add (dvd_add (Polynomial.eval_dvd X.d0)
        (dvd_mul_left _ _)) (Dvd.dvd.mul_right (Polynomial.eval_dvd X.de) _))
        (Dvd.dvd.mul_right (Polynomial.eval_dvd X.dx) _))
        (Dvd.dvd.mul_right (Polynomial.eval_dvd X.dy) _))
        (Dvd.dvd.mul_right (Polynomial.eval_dvd X.dz) _)
  have hscong : Cong (D.S.eval T) X.M ![D.α.eval T, D.β.eval T, D.γ.eval T] (seedAt D T) := by
    rw [seedAt_val]
    intro j; fin_cases j
    · simp
    · simp
    · simp [eval_add]
  obtain ⟨w, hred, hpt⟩ := descent (desc_hyp hD X B) hscong ![u, v, n] hcub hcong
  have hpt' : ∀ j, ![u, v, n] j = orbAt D w T j := fun j => congrFun hpt j
  have hu0 : D.α.eval T + D.cX.eval T * x = orbAt D w T 0 := hpt' 0
  have hv0 : D.β.eval T + D.cY.eval T * y = orbAt D w T 1 := hpt' 1
  have hw0 : wnum X T e x y z = (X.M : ℤ) * orbAt D w T 2 := by
    rw [← hw', hwn, ← hpt' 2]; rfl
  obtain ⟨-, -, hz1, -, -, hgrow⟩ := core_at hD X B e w hred x y z hu0 hv0 hw0
  refine ⟨hz1, ?_⟩
  by_cases hlt : (C : ℤ) * (1 + (e : ℤ) + (w.length : ℤ)) ^ r < T
  · left
    apply exact_W hD e w
    apply hlift e w T hlt
    refine ⟨x, y, z - T ^ X.d * (1 + e + x + y), ?_⟩
    have E0 := X.eval_W X.W0 D.w0 X.h0 T
    have Ee := X.eval_W X.We D.we X.he T
    have Ex := X.eval_W X.Wx D.wx X.hx T
    have Ey := X.eval_W X.Wy D.wy X.hy T
    have Ez := X.eval_W X.Wz D.wz X.hz T
    funext i
    fin_cases i
    · show ((D.α.eval T : ℤ) : ℚ) + ((D.cX.eval T : ℤ) : ℚ) * (x : ℚ) = (((D.orb w 0).eval T : ℤ) : ℚ)
      rw [orb_eval]
      change _ = ((orbAt D w T 0 : ℤ) : ℚ)
      rw [← hu0]; push_cast; ring
    · show ((D.β.eval T : ℤ) : ℚ) + ((D.cY.eval T : ℤ) : ℚ) * (y : ℚ) = (((D.orb w 1).eval T : ℤ) : ℚ)
      rw [orb_eval]
      change _ = ((orbAt D w T 1 : ℤ) : ℚ)
      rw [← hv0]; push_cast; ring
    · show D.w0.eval (T : ℚ) + D.we.eval (T : ℚ) * (e : ℚ) + D.wx.eval (T : ℚ) * (x : ℚ)
          + D.wy.eval (T : ℚ) * (y : ℚ) + D.wz.eval (T : ℚ) * ((z - T ^ X.d * (1 + e + x + y) : ℤ) : ℚ)
          = (((D.orb w 2).eval T : ℤ) : ℚ)
      rw [orb_eval]
      change _ = ((orbAt D w T 2 : ℤ) : ℚ)
      have hc : ((wnum X T e x y z : ℤ) : ℚ) = (X.M : ℚ) * (D.w0.eval (T : ℚ)
          + D.we.eval (T : ℚ) * (e : ℚ) + D.wx.eval (T : ℚ) * (x : ℚ)
          + D.wy.eval (T : ℚ) * (y : ℚ) + D.wz.eval (T : ℚ) * ((z - T ^ X.d * (1 + e + x + y) : ℤ) : ℚ)) := by
        simp only [wnum]; push_cast; rw [E0, Ee, Ex, Ey, Ez]; push_cast; ring
      have hc2 : ((wnum X T e x y z : ℤ) : ℚ) = (X.M : ℚ) * ((orbAt D w T 2 : ℤ) : ℚ) := by
        rw [hw0]; push_cast; ring
      rw [hc] at hc2
      exact mul_left_cancel₀ hMq hc2
  · right
    refine ⟨w.length, not_lt.mp hlt, ?_⟩
    have hC3 : X.C3 ≠ 0 := by simp [Aux.C3]
    have hz : z ≤ z ^ X.C3 := le_self_pow₀ hz1 hC3
    have hT0 : 0 ≤ T ^ X.C3 := pow_nonneg (by have := B.T2; omega) _
    calc T ^ w.length ≤ T ^ X.C3 * z := hgrow
      _ ≤ T ^ X.C3 * z ^ X.C3 := mul_le_mul_of_nonneg_left hz hT0

end

end SurfaceDigitLength
