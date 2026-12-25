import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.Sound2

/-! (O3) core: the structure theorem at one complex parameter T in the order. Every zero is the
orbit point of a reduced word w (identities), the length of w is controlled by the size of z, and
either the word is exact or T is small compared with the word length. Copy of SIO.soundC with the
conclusion kept separate (no W e). -/

namespace SurfaceImaginaryGrowth

open SurfaceCore SurfaceDigitLength Polynomial SIO

variable {D : Data}

set_option maxHeartbeats 2000000 in
theorem structC {W : ℕ → Prop} (hD : D.Good W) (X : Aux D) (L : LiftHyp D) (hc : Compat D X L)
    {C r C2 : ℕ}
    (hlift : ∀ (q : Qd) (e : ℕ) (w : List (Fin 3)) (t : ℂ), IsO q t →
      (C : ℝ) * (1 + (e : ℝ) + (w.length : ℝ)) ^ r < ‖t‖ →
      ODvd q (ev L.FX t) (ev (L.ν w 0) t) → ODvd q (ev L.FY t) (ev (L.ν w 1) t) →
      ODvd q (ev L.H t) (ev (L.Q e w) t) → D.Exact e w)
    {q : Qd} {T : ℂ} (hTO : IsO q T) (B : BigC D X C2 T) (e : ℕ) (he : (e : ℝ) ≤ ‖T‖)
    (x y z : ℂ) (hx : IsO q x) (hy : IsO q y) (hz : IsO q z)
    (h0 : evPC (pdOf X).P T e x y z = 0) :
    ∃ w : List (Fin 3), Reduced w ∧ ev D.α T + ev D.cX T * x = ev (D.orb w 0) T ∧
        ev D.β T + ev D.cY T * y = ev (D.orb w 1) T ∧
        wnumC X T e x y z = (X.M : ℂ) * ev (D.orb w 2) T ∧
        ‖T‖ ^ w.length ≤ ‖T‖ ^ C2 * max 1 ‖z‖ ∧
        (‖T‖ ≤ (C : ℝ) * (1 + (e : ℝ) + (w.length : ℝ)) ^ r ∨ D.Exact e w) := by
  rw [evPC_pd] at h0
  have hev : ∀ p : Polynomial ℤ, IsO q (ev p T) := fun p => hTO.eval_ev p
  have heO : IsO q (e : ℂ) := IsO.natCast e
  set U := ev D.α T + ev D.cX T * x with hU
  set V := ev D.β T + ev D.cY T * y with hV
  set w' := wnumC X T e x y z with hw'
  set zu := z - T ^ X.d * (1 + e + x + y) with hzu
  have hzuO : IsO q zu := hz.sub ((hTO.pow _).mul (((IsO.one.add heO).add hx).add hy))
  have hUO : IsO q U := (hev _).add ((hev _).mul hx)
  have hVO : IsO q V := (hev _).add ((hev _).mul hy)
  have hw'O : IsO q w' :=
    ((((hev _).add ((hev _).mul heO)).add ((hev _).mul hx)).add ((hev _).mul hy)).add
      ((hev _).mul hzuO)
  have hM0 : (X.M : ℂ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
  set Wc := w' / (X.M : ℂ) with hWc
  have hw'W : w' = (X.M : ℂ) * Wc := by rw [hWc]; field_simp
  -- the cubic equation
  have hcub : cub (ev D.K T) (ev D.a T) (ev D.b T) (ev D.c T) ![U, V, Wc] = ev D.κ T := by
    rw [hw'W, Gp_cub] at h0
    have := (mul_eq_zero.mp h0).resolve_left (pow_ne_zero 2 hM0)
    exact sub_eq_zero.mp this
  -- integrality of the third coordinate
  have hWcO : IsO q Wc := by
    obtain ⟨-, a1, b1, hab⟩ := hw'O
    refine IsO.of_root (β := -(ev D.K T * U * V + ev D.c T))
      (γ := U ^ 2 + V ^ 2 - ev D.a T * U - ev D.b T * V - ev D.κ T) ?_ ?_ ?_ ?_
    · exact ((((hev _).mul hUO).mul hVO).add (hev _)).neg
    · exact ((((hUO.pow 2).add (hVO.pow 2)).sub ((hev _).mul hUO)).sub ((hev _).mul hVO)).sub (hev _)
    · refine ⟨a1 / X.M, b1 / X.M, ?_⟩
      rw [hWc, hab]; push_cast; field_simp
    · rw [← hcub]; simp [cub]; ring
  set p : Fin 3 → ℂ := ![U, V, Wc] with hp
  have hpO : ∀ j, IsO q (p j) := by
    intro j; fin_cases j
    · exact hUO
    · exact hVO
    · exact hWcO
  have hcub' : cub (ev D.K T) (ev D.a T) (ev D.b T) (ev D.c T) p =
      cub (ev D.K T) (ev D.a T) (ev D.b T) (ev D.c T) (seedC D T) := by
    rw [hcub, kappaC]
  -- congruences
  have hS0 : ev D.S T ≠ 0 := by
    intro h; have := B.lt0; rw [h, norm_zero] at this; linarith [norm_nonneg ((X.M : ℂ) * ev D.α T)]
  have hcXe : ev D.cX T = ev D.S T * ev L.FX T := by rw [L.cX_eq, ev_mul]
  have hcYe : ev D.cY T = ev D.S T * ev L.FY T := by rw [L.cY_eq, ev_mul]
  have hW0e : ev X.W0 T = (X.M : ℂ) * ev D.γ T + ev D.S T * ev L.g0 T := by
    rw [hc.W0_eq, ev_add, ev_mul, ev_mul, ev_C]; push_cast; ring
  have hWee : ev X.We T = ev D.S T * ev L.ge T := by rw [hc.We_eq, ev_mul]
  have hWxe : ev X.Wx T = ev D.S T * ev L.FX T * ev L.gx T := by rw [hc.Wx_eq, ev_mul, ev_mul]
  have hWye : ev X.Wy T = ev D.S T * ev L.FY T * ev L.gy T := by rw [hc.Wy_eq, ev_mul, ev_mul]
  have hWze : ev X.Wz T = ev D.S T * ev L.H T := by rw [hc.Wz_eq, ev_mul]
  have hw'e : w' = (X.M : ℂ) * ev D.γ T + ev D.S T * (ev L.g0 T + ev L.ge T * e
      + ev L.FX T * ev L.gx T * x + ev L.FY T * ev L.gy T * y + ev L.H T * zu) := by
    rw [hw', wnumC, hW0e, hWee, hWxe, hWye, hWze]; ring
  set c0 : Fin 3 → ℂ := ![ev D.α T, ev D.β T, ev D.γ T] with hc0
  have hcong : CongC q (ev D.S T) X.M c0 p := by
    intro j; fin_cases j
    · refine ⟨(X.M : ℂ) * ev L.FX T * x, ((IsO.natCast _).mul (hev _)).mul hx, ?_⟩
      simp [hp, hc0, hU, hcXe]; ring
    · refine ⟨(X.M : ℂ) * ev L.FY T * y, ((IsO.natCast _).mul (hev _)).mul hy, ?_⟩
      simp [hp, hc0, hV, hcYe]; ring
    · refine ⟨ev L.g0 T + ev L.ge T * e + ev L.FX T * ev L.gx T * x + ev L.FY T * ev L.gy T * y
        + ev L.H T * zu, ?_, ?_⟩
      · exact (((((hev _).add ((hev _).mul heO)).add (((hev _).mul (hev _)).mul hx)).add
          (((hev _).mul (hev _)).mul hy)).add ((hev _).mul hzuO))
      · show (X.M : ℂ) * (Wc - ev D.γ T) = _
        rw [mul_sub, ← hw'W, hw'e]; ring
  have hscong : CongC q (ev D.S T) X.M c0 (seedC D T) := by
    rw [seedC_val]
    intro j; fin_cases j
    · exact ⟨0, IsO.zero, by simp [hc0]⟩
    · exact ⟨0, IsO.zero, by simp [hc0]⟩
    · exact ⟨X.M, IsO.natCast _, by simp [hc0, ev_add]; ring⟩
  -- the descent hypotheses
  have dS : ∀ {r : Polynomial ℤ}, D.S ^ 2 ∣ r → ODvd q (ev D.S T) (ev r T) := fun h =>
    odvd_ev hTO ((dvd_pow_self D.S two_ne_zero).trans h)
  have hseedO : ∀ j, IsO q (seedC D T j) := fun j => hev _
  have h2ev : ev (2 : Polynomial ℤ) T = 2 := by
    rw [show (2 : Polynomial ℤ) = ((2 : ℕ) : Polynomial ℤ) by norm_num, ev_natCast]; norm_num
  have hDH : DescHypC q (ev D.K T) (ev D.a T) (ev D.b T) (ev D.c T) (ev D.S T) X.M
      (seedC D T) c0 := by
    refine ⟨hseedO, hev _, hev _, hev _, hev _, ?_, ?_, ?_, ?_, ?_, ?_, X.Mpos, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩
    · rw [seedC_val]; intro j; fin_cases j
      · exact B.pos0
      · exact B.pos1
      · exact B.pos2
    · rw [seedC_val]; simpa using B.d1
    · rw [seedC_val]; simpa using B.d2
    · rw [seedC_val]; simpa using B.d3
    · rw [seedC_val]; simpa using B.d4
    · rw [seedC_val]; simpa using B.d5
    · have := dS hD.cong_K; rwa [ev_sub, ev_one] at this
    · have := dS hD.cong_a
      simpa [hc0, ev_sub, ev_mul, ev_C, h2ev] using this
    · have := dS hD.cong_b
      simpa [hc0, ev_sub, ev_mul, ev_C, h2ev] using this
    · have := dS hD.cong_c
      simpa [hc0, ev_sub, ev_mul, ev_C, h2ev] using this
    · intro j; fin_cases j <;> exact hev _
    · intro j; fin_cases j
      · exact B.ne0
      · exact B.ne1
      · exact B.ne2
    · intro j; fin_cases j
      · exact B.lt0
      · exact B.lt1
      · exact B.lt2
  obtain ⟨w, hred, hpw⟩ := descentC hDH p hpO hcub' hcong
  have horb := orbC (D := D) w T
  have hpw' : ∀ j, p j = ev (D.orb w j) T := by
    intro j; rw [hpw, ← horb]
  have hu0 : U = ev (D.orb w 0) T := hpw' 0
  have hv0 : V = ev (D.orb w 1) T := hpw' 1
  have hw0 : Wc = ev (D.orb w 2) T := hpw' 2
  refine ⟨w, hred, hu0, hv0, by rw [hw'W, hw0], ?_, ?_⟩
  · have hT1 := B.T1
    have hz1 : (1 : ℝ) ≤ max 1 ‖z‖ := le_max_left _ _
    have hTC : (1 : ℝ) ≤ ‖T‖ ^ C2 := one_le_pow₀ hT1
    cases w with
    | nil =>
      simp only [List.length_nil, pow_zero]
      nlinarith
    | cons i w'' =>
      set k0 := ‖ev D.K T‖ / 2 with hk0
      have hG : GrowHypC (ev D.K T) (ev D.a T) (ev D.b T) (ev D.c T) (seedC D T) := by
        refine ⟨?_, ?_⟩
        · rw [seedC_val]; intro j; fin_cases j
          · exact B.pos0
          · exact B.pos1
          · exact B.pos2
        · rw [seedC_val]; simpa using B.gbig
      obtain ⟨-, hdom, hgrow⟩ := growC hG w'' i hred
      rw [← hpw] at hdom hgrow
      have hk1 : 1 ≤ k0 := by
        have := B.gT; linarith
      have hc4 : ‖ev (pc4a X) T + (e : ℂ) * ev (pc4b X) T‖ ≤
          ‖ev (pc4a X) T‖ + ‖T‖ * ‖ev (pc4b X) T‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_mul, Complex.norm_natCast]
        have := mul_le_mul_of_nonneg_right he (norm_nonneg (ev (pc4b X) T))
        linarith
      have hpi1 : k0 ≤ ‖p i‖ := by
        have : k0 ≤ k0 ^ (w''.length + 1) := le_self_pow₀ hk1 (by omega)
        linarith
      have hz := zlow ![ev (pc1 X) T, ev (pc2 X) T, ev (pc3 X) T]
        (ev (pc4a X) T + (e : ℂ) * ev (pc4b X) T) p i k0 (by linarith) hdom
        (by fin_cases i
            · simpa using B.g31
            · simpa using B.g32
            · simpa using B.g33)
        (by simpa using B.g4)
        (by have := B.g5; linarith)
      have hid := den_identity X T e x y z U V Wc rfl rfl hw'W
      have hsum : ![ev (pc1 X) T, ev (pc2 X) T, ev (pc3 X) T] 0 * p 0
          + ![ev (pc1 X) T, ev (pc2 X) T, ev (pc3 X) T] 1 * p 1
          + ![ev (pc1 X) T, ev (pc2 X) T, ev (pc3 X) T] 2 * p 2
          + (ev (pc4a X) T + (e : ℂ) * ev (pc4b X) T) = ev (pden X) T * z := by
        rw [hid]; simp [hp]
      rw [hsum, norm_mul] at hz
      have hTk : ‖T‖ ^ (i :: w'').length ≤ k0 ^ (i :: w'').length :=
        pow_le_pow_left₀ (norm_nonneg _) B.gT _
      have h6 := B.g6
      have hzz : ‖z‖ ≤ max 1 ‖z‖ := le_max_right _ _
      have hpn : 0 ≤ ‖ev (pden X) T‖ := norm_nonneg _
      have hlen : (i :: w'').length = w''.length + 1 := rfl
      rw [hlen] at hTk ⊢
      have h7 : ‖p i‖ ≤ 4 * ‖ev (pden X) T‖ * ‖z‖ := by linarith
      have h8 : 4 * ‖ev (pden X) T‖ * ‖z‖ ≤ ‖T‖ ^ C2 * max 1 ‖z‖ :=
        mul_le_mul h6 hzz (norm_nonneg _) (by positivity)
      linarith

  · rcases lt_or_ge ((C : ℝ) * (1 + (e : ℝ) + (w.length : ℝ)) ^ r) ‖T‖ with hlt | hlt
    swap
    · exact Or.inl hlt
    right
    -- normalized coordinates
    have horb0 : ev (D.orb w 0) T = ev D.α T + ev D.S T * ev (L.ν w 0) T := by
      rw [L.orb0, ev_add, ev_mul]
    have horb1 : ev (D.orb w 1) T = ev D.β T + ev D.S T * ev (L.ν w 1) T := by
      rw [L.orb1, ev_add, ev_mul]
    have horb2 : ev (D.orb w 2) T = ev D.γ T + ev D.S T * ev (L.ν w 2) T := by
      rw [L.orb2, ev_add, ev_mul]
    have hX1 : ev L.FX T * x = ev (L.ν w 0) T := by
      apply mul_left_cancel₀ hS0
      have := hu0; rw [hU, horb0, hcXe] at this
      linear_combination this
    have hY1 : ev L.FY T * y = ev (L.ν w 1) T := by
      apply mul_left_cancel₀ hS0
      have := hv0; rw [hV, horb1, hcYe] at this
      linear_combination this
    have hZ1 : ev L.H T * zu = ev (L.Q e w) T := by
      have h2 : w' = (X.M : ℂ) * ev (D.orb w 2) T := by rw [hw'W, hw0]
      rw [hw'e, horb2] at h2
      have h3 : ev D.S T * ((X.M : ℂ) * ev (L.ν w 2) T) = ev D.S T * (ev L.g0 T + ev L.ge T * e
          + ev L.FX T * ev L.gx T * x + ev L.FY T * ev L.gy T * y + ev L.H T * zu) := by
        linear_combination -h2
      have h4 := mul_left_cancel₀ hS0 h3
      simp only [LiftHyp.Q, ev_sub, ev_mul, ev_C]
      rw [← hc.M_eq]
      push_cast
      rw [← hX1, ← hY1]
      linear_combination -h4
    exact hlift q e w T hTO hlt ⟨x, hx, hX1.symm⟩ ⟨y, hy, hY1.symm⟩ ⟨zu, hzuO, hZ1.symm⟩

end SurfaceImaginaryGrowth
