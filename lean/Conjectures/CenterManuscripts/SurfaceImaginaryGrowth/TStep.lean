import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Struct
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.ExpC

/-! (O4) at one complex parameter T: uniqueness (point determined by its word) and the polylog
fibre bound for the zeros with coordinates of norm at most H. -/

namespace SurfaceImaginaryGrowth

open SurfaceCore SurfaceDigitLength Polynomial SIO SurfaceGrowthGap

variable {D : Data}

lemma pden_ne {X : Aux D} {T : ℂ} (h : ev (pden X) T ≠ 0) :
    ev D.cX T ≠ 0 ∧ ev D.cY T ≠ 0 ∧ ev X.Wz T ≠ 0 := by
  refine ⟨fun h0 => h ?_, fun h0 => h ?_, fun h0 => h ?_⟩ <;> simp [pden, ev_mul, h0]

lemma uniqC (X : Aux D) {T : ℂ} (h : ev (pden X) T ≠ 0) (e : ℕ) (w : List (Fin 3))
    {x1 y1 z1 x2 y2 z2 : ℂ}
    (hu1 : ev D.α T + ev D.cX T * x1 = ev (D.orb w 0) T)
    (hv1 : ev D.β T + ev D.cY T * y1 = ev (D.orb w 1) T)
    (hw1 : wnumC X T e x1 y1 z1 = (X.M : ℂ) * ev (D.orb w 2) T)
    (hu2 : ev D.α T + ev D.cX T * x2 = ev (D.orb w 0) T)
    (hv2 : ev D.β T + ev D.cY T * y2 = ev (D.orb w 1) T)
    (hw2 : wnumC X T e x2 y2 z2 = (X.M : ℂ) * ev (D.orb w 2) T) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
  obtain ⟨hX, hY, hZ⟩ := pden_ne h
  have hx : x1 = x2 := mul_left_cancel₀ hX (by linear_combination hu1 - hu2)
  have hy : y1 = y2 := mul_left_cancel₀ hY (by linear_combination hv1 - hv2)
  subst hx; subst hy
  refine ⟨rfl, rfl, ?_⟩
  have h1 : ev X.Wz T * (z1 - z2) = 0 := by
    have := hw1.trans hw2.symm
    simp only [wnumC] at this
    linear_combination this
  exact sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hZ)

lemma ev_le_pow (p : ℤ[X]) {N : ℕ} (hN : p.natDegree ≤ N) {T : ℂ} (hT : 1 ≤ ‖T‖) :
    ‖ev p T‖ ≤ cS p * ‖T‖ ^ N :=
  (norm_ev_le p T hT).trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hT hN) (cS_nonneg p))

lemma fin_le (a c E H : ℝ) (ha : a ≤ c) (h : 0 ≤ E * H) : a * (E * H) ≤ c * E * H := by
  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right ha h

/-- Orbit coordinates of a zero in the box are at most c4 * norm T ^ C5 * H. -/
lemma orbit_bound (X : Aux D) : ∃ (c4 : ℝ) (C5 : ℕ), 1 ≤ c4 ∧
    ∀ (T : ℂ) (e : ℕ) (x y z : ℂ) (H : ℝ), 1 ≤ ‖T‖ → (e : ℝ) ≤ ‖T‖ → 1 ≤ H →
      ‖x‖ ≤ H → ‖y‖ ≤ H → ‖z‖ ≤ H →
      ‖ev D.α T + ev D.cX T * x‖ ≤ c4 * ‖T‖ ^ C5 * H ∧
      ‖ev D.β T + ev D.cY T * y‖ ≤ c4 * ‖T‖ ^ C5 * H ∧
      ‖wnumC X T e x y z‖ ≤ c4 * ‖T‖ ^ C5 * H := by
  set N := D.α.natDegree + D.cX.natDegree + D.β.natDegree + D.cY.natDegree + X.W0.natDegree
    + X.We.natDegree + X.Wx.natDegree + X.Wy.natDegree + X.Wz.natDegree with hN
  set c4 := 1 + cS D.α + cS D.cX + cS D.β + cS D.cY + cS X.W0 + cS X.We + cS X.Wx + cS X.Wy
    + 5 * cS X.Wz with hc4
  have h0 := cS_nonneg D.α; have h1 := cS_nonneg D.cX; have h2 := cS_nonneg D.β
  have h3 := cS_nonneg D.cY; have h4 := cS_nonneg X.W0; have h5 := cS_nonneg X.We
  have h6 := cS_nonneg X.Wx; have h7 := cS_nonneg X.Wy; have h8 := cS_nonneg X.Wz
  refine ⟨c4, N + X.d + 1, by linarith, fun T e x y z H hT he hH hx hy hz => ?_⟩
  set E := ‖T‖ ^ (N + X.d + 1) with hE
  have hTN : ‖T‖ ^ N ≤ E := pow_le_pow_right₀ hT (by omega)
  have hTN1 : ‖T‖ ^ N * ‖T‖ ≤ E := by rw [← pow_succ]; exact pow_le_pow_right₀ hT (by omega)
  have hTNd : ‖T‖ ^ N * ‖T‖ ^ X.d * ‖T‖ ≤ E := by
    rw [← pow_add, ← pow_succ]
  have hTNd' : ‖T‖ ^ N * ‖T‖ ^ X.d ≤ E := by
    rw [← pow_add]; exact pow_le_pow_right₀ hT (by omega)
  have hP1 : 1 ≤ ‖T‖ ^ N := one_le_pow₀ hT
  have hEp : 0 ≤ E := by positivity
  have hd1 : 1 ≤ ‖T‖ ^ X.d := one_le_pow₀ hT
  have bα := ev_le_pow D.α (N := N) (by omega) hT
  have bcX := ev_le_pow D.cX (N := N) (by omega) hT
  have bβ := ev_le_pow D.β (N := N) (by omega) hT
  have bcY := ev_le_pow D.cY (N := N) (by omega) hT
  have bW0 := ev_le_pow X.W0 (N := N) (by omega) hT
  have bWe := ev_le_pow X.We (N := N) (by omega) hT
  have bWx := ev_le_pow X.Wx (N := N) (by omega) hT
  have bWy := ev_le_pow X.Wy (N := N) (by omega) hT
  have bWz := ev_le_pow X.Wz (N := N) (by omega) hT
  have hxn := norm_nonneg x; have hyn := norm_nonneg y; have hzn := norm_nonneg z
  have hEH : E ≤ E * H := le_mul_of_one_le_right hEp hH
  refine ⟨?_, ?_, ?_⟩
  · calc ‖ev D.α T + ev D.cX T * x‖ ≤ ‖ev D.α T‖ + ‖ev D.cX T‖ * ‖x‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ cS D.α * ‖T‖ ^ N + cS D.cX * ‖T‖ ^ N * H := by
          exact add_le_add bα (mul_le_mul bcX hx (norm_nonneg _) (by positivity))
      _ ≤ cS D.α * (E * H) + cS D.cX * (E * H) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hTN.trans hEH) h0) ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTN (by linarith)) h1
      _ ≤ c4 * E * H := by
          rw [← add_mul]; exact fin_le _ _ _ _ (by rw [hc4]; linarith) (by positivity)
  · calc ‖ev D.β T + ev D.cY T * y‖ ≤ ‖ev D.β T‖ + ‖ev D.cY T‖ * ‖y‖ := by
          rw [← norm_mul]; exact norm_add_le _ _
      _ ≤ cS D.β * ‖T‖ ^ N + cS D.cY * ‖T‖ ^ N * H := by
          exact add_le_add bβ (mul_le_mul bcY hy (norm_nonneg _) (by positivity))
      _ ≤ cS D.β * (E * H) + cS D.cY * (E * H) := by
          refine add_le_add (mul_le_mul_of_nonneg_left (hTN.trans hEH) h2) ?_
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTN (by linarith)) h3
      _ ≤ c4 * E * H := by
          rw [← add_mul]; exact fin_le _ _ _ _ (by rw [hc4]; linarith) (by positivity)
  · have hzu : ‖z - T ^ X.d * (1 + e + x + y)‖ ≤ ‖T‖ ^ X.d * ‖T‖ * 5 * H := by
      have ha : ‖(1 : ℂ) + e + x + y‖ ≤ 1 + ‖T‖ + H + H := by
        have := norm_add_le ((1 : ℂ) + e + x) y
        have := norm_add_le ((1 : ℂ) + e) x
        have := norm_add_le (1 : ℂ) (e : ℂ)
        rw [norm_one, Complex.norm_natCast] at this
        linarith
      have hb : ‖z - T ^ X.d * (1 + e + x + y)‖ ≤ ‖z‖ + ‖T‖ ^ X.d * ‖(1 : ℂ) + e + x + y‖ := by
        rw [← norm_pow, ← norm_mul]; exact norm_sub_le _ _
      have hc : ‖T‖ ^ X.d * ‖(1 : ℂ) + e + x + y‖ ≤ ‖T‖ ^ X.d * (1 + ‖T‖ + H + H) :=
        mul_le_mul_of_nonneg_left ha (by positivity)
      have hd : H ≤ ‖T‖ ^ X.d * ‖T‖ * H := by
        have : 1 ≤ ‖T‖ ^ X.d * ‖T‖ := one_le_mul_of_one_le_of_one_le hd1 hT
        calc H = 1 * H := by ring
          _ ≤ (‖T‖ ^ X.d * ‖T‖) * H := mul_le_mul_of_nonneg_right this (by linarith)
      have hf : ‖T‖ ^ X.d * (1 + ‖T‖ + H + H) ≤ ‖T‖ ^ X.d * ‖T‖ * 4 * H := by
        have : 1 + ‖T‖ + H + H ≤ ‖T‖ * 4 * H := by
          have hTH : ‖T‖ ≤ ‖T‖ * H := le_mul_of_one_le_right (by linarith) hH
          have hHT : H ≤ ‖T‖ * H := le_mul_of_one_le_left (by linarith) hT
          have hone : 1 ≤ ‖T‖ * H := one_le_mul_of_one_le_of_one_le hT hH
          linarith only [hTH, hHT, hT, hone]
        calc ‖T‖ ^ X.d * (1 + ‖T‖ + H + H) ≤ ‖T‖ ^ X.d * (‖T‖ * 4 * H) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = _ := by ring
      linarith only [hb, hc, hd, hf, hz]
    have hWz := mul_le_mul bWz hzu (norm_nonneg _) (by positivity)
    have heT : ‖(e : ℂ)‖ ≤ ‖T‖ := by rw [Complex.norm_natCast]; exact he
    have hWe := mul_le_mul bWe heT (norm_nonneg _) (by positivity)
    have hWx := mul_le_mul bWx hx (norm_nonneg _) (by positivity)
    have hWy := mul_le_mul bWy hy (norm_nonneg _) (by positivity)
    have hsum : ‖wnumC X T e x y z‖ ≤ ‖ev X.W0 T‖ + ‖ev X.We T‖ * ‖(e : ℂ)‖ + ‖ev X.Wx T‖ * ‖x‖
        + ‖ev X.Wy T‖ * ‖y‖ + ‖ev X.Wz T‖ * ‖z - T ^ X.d * (1 + e + x + y)‖ := by
      simp only [wnumC, ← norm_mul]
      refine (norm_add_le _ _).trans ?_
      gcongr
      refine (norm_add_le _ _).trans ?_
      gcongr
      refine (norm_add_le _ _).trans ?_
      gcongr
      exact norm_add_le _ _
    have k1 : cS X.W0 * ‖T‖ ^ N ≤ cS X.W0 * (E * H) :=
      mul_le_mul_of_nonneg_left (hTN.trans hEH) h4
    have k2 : cS X.We * ‖T‖ ^ N * ‖T‖ ≤ cS X.We * (E * H) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (hTN1.trans hEH) h5
    have k3 : cS X.Wx * ‖T‖ ^ N * H ≤ cS X.Wx * (E * H) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTN (by linarith)) h6
    have k4 : cS X.Wy * ‖T‖ ^ N * H ≤ cS X.Wy * (E * H) := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hTN (by linarith)) h7
    have k5 : cS X.Wz * ‖T‖ ^ N * (‖T‖ ^ X.d * ‖T‖ * 5 * H) ≤ 5 * cS X.Wz * (E * H) := by
      have : ‖T‖ ^ N * (‖T‖ ^ X.d * ‖T‖ * 5 * H) = 5 * ((‖T‖ ^ N * ‖T‖ ^ X.d * ‖T‖) * H) := by ring
      rw [mul_assoc, this]
      have h9 : (‖T‖ ^ N * ‖T‖ ^ X.d * ‖T‖) * H ≤ E * H :=
        mul_le_mul_of_nonneg_right hTNd (by linarith)
      calc cS X.Wz * (5 * ((‖T‖ ^ N * ‖T‖ ^ X.d * ‖T‖) * H))
          = 5 * (cS X.Wz * ((‖T‖ ^ N * ‖T‖ ^ X.d * ‖T‖) * H)) := by ring
        _ ≤ 5 * (cS X.Wz * (E * H)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h9 h8) (by norm_num)
        _ = _ := by ring
    have hfin : ‖wnumC X T e x y z‖ ≤
        (cS X.W0 + cS X.We + cS X.Wx + cS X.Wy + 5 * cS X.Wz) * (E * H) := by
      have e1 : (cS X.W0 + cS X.We + cS X.Wx + cS X.Wy + 5 * cS X.Wz) * (E * H) =
          cS X.W0 * (E * H) + cS X.We * (E * H) + cS X.Wx * (E * H) + cS X.Wy * (E * H)
            + 5 * cS X.Wz * (E * H) := by ring
      rw [e1]
      linarith only [hsum, bW0, k1, hWe, k2, hWx, k3, hWy, k4, hWz, k5]
    exact hfin.trans (fin_le _ _ _ _ (by rw [hc4]; linarith) (by positivity))

end SurfaceImaginaryGrowth
