import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.Glue

/-!
Monotonicity of the sheared coordinate from `T` to `T + 1` (manuscript Lemma growth25,
discrete form), and exact words give `W e` (via `encode` and `P_eq`).
-/

namespace SurfaceDigitLength

open SurfaceCore Polynomial

lemma cub_map {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (K a b c : R) (p : Fin 3 → R) :
    f (cub K a b c p) = cub (f K) (f a) (f b) (f c) (fun i => f (p i)) := by
  simp [cub]

/-- `T ^ d - B / Wz` is nondecreasing, cross-multiplied. -/
lemma fb_mono {B Wz : ℤ[X]} {d : ℕ} {T : ℤ} (h : FB B Wz d T) (h0 : 0 < Wz.eval T)
    (h1 : 0 < Wz.eval (T + 1)) :
    Wz.eval (T + 1) * (T ^ d * Wz.eval T - B.eval T) ≤
      Wz.eval T * ((T + 1) ^ d * Wz.eval (T + 1) - B.eval (T + 1)) := by
  unfold FB at h
  have a1 : Wz.eval T * B.eval (T + 1) ≤ Wz.eval T * |B.eval (T + 1)| :=
    mul_le_mul_of_nonneg_left (le_abs_self _) h0.le
  have a2 : Wz.eval (T + 1) * (-B.eval T) ≤ Wz.eval (T + 1) * |B.eval T| :=
    mul_le_mul_of_nonneg_left (neg_le_abs _) h1.le
  nlinarith

section

variable {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D)
include hD

lemma key_id {T : ℤ} (e : ℕ) (w : List (Fin 3)) (x y z : ℤ)
    (hw : wnum X T e x y z = (X.M : ℤ) * orbAt D w T 2) :
    X.Wz.eval T * z = (X.M : ℤ) * orbAt D w T 2 + (T ^ X.d * X.Wz.eval T - X.W0.eval T)
      + (T ^ X.d * X.Wz.eval T - X.We.eval T) * e + (T ^ X.d * X.Wz.eval T - X.Wx.eval T) * x
      + (T ^ X.d * X.Wz.eval T - X.Wy.eval T) * y := by
  rw [← hw]; simp only [wnum]; ring

lemma den_pos (T : ℤ) : 0 < D.K.eval T + AE D T := by
  have h1 := hD.growth T
  have h2 := hD.α_pos T; have h3 := hD.β_pos T; have h4 := hD.γ_pos T; have h5 := hD.S_pos T
  simp only [AE, L1, Sg, eval_add]
  have := abs_nonneg (D.a.eval T); have := abs_nonneg (D.b.eval T)
  have := abs_nonneg (D.c.eval T)
  linarith

/-- One coordinate `(p - o) / B` is nondecreasing from `T` to `T + 1`. -/
lemma coord_mono {T : ℤ} (B : Big D X T) (w : List (Fin 3)) (hred : Reduced w) (j : Fin 3)
    (o B0 : ℤ[X]) (hB0 : 0 < B0.eval T) (hB1 : 0 < B0.eval (T + 1)) (hR : RatioC D B0 o T)
    (hko : o.eval T ≤ KS D T)
    (hseed : seedAt D T j = o.eval T) (hseed' : seedAt D (T + 1) j = o.eval (T + 1))
    (x x' : ℤ) (hx : o.eval T + B0.eval T * x = orbAt D w T j)
    (hx' : o.eval (T + 1) + B0.eval (T + 1) * x' = orbAt D w (T + 1) j)
    (hratio : j ∈ w → (D.K.eval (T + 1) - AE D (T + 1)) * orbAt D w T j ≤
      (D.K.eval T + AE D T) * orbAt D w (T + 1) j) : x ≤ x' := by
  by_cases hj : j ∈ w
  · have hk : KS D T ≤ orbAt D w T j := by
      have := act_mem_ge (gh hD T) w hred j hj
      rwa [Ks_eq] at this
    have := ratio_step (hratio hj) hk hB0.le (den_pos hD T) hR.1 hR.2
    have e1 : orbAt D w T j - o.eval T = B0.eval T * x := by linarith
    have e2 : orbAt D w (T + 1) j - o.eval (T + 1) = B0.eval (T + 1) * x' := by linarith
    rw [e1, e2] at this
    have h3 : (B0.eval T * B0.eval (T + 1)) * x ≤ (B0.eval T * B0.eval (T + 1)) * x' := by
      linarith
    exact le_of_mul_le_mul_left h3 (mul_pos hB0 hB1)
  · have h1 : orbAt D w T j = o.eval T := by
      unfold orbAt; rw [act_not_mem w j hj, hseed]
    have h2 : orbAt D w (T + 1) j = o.eval (T + 1) := by
      unfold orbAt; rw [act_not_mem w j hj, hseed']
    have e1 : B0.eval T * x = 0 := by linarith
    have e2 : B0.eval (T + 1) * x' = 0 := by linarith
    have : x = 0 := (mul_eq_zero.mp e1).resolve_left hB0.ne'
    have : x' = 0 := (mul_eq_zero.mp e2).resolve_left hB1.ne'
    omega

set_option maxHeartbeats 1000000 in
/-- Monotonicity of the sheared coordinate. -/
theorem mono_at {T : ℤ} (B : Big D X T) (B1 : Big D X (T + 1)) (e : ℕ) (w : List (Fin 3))
    (hred : Reduced w) (x y z x' y' z' : ℤ)
    (hu : D.α.eval T + D.cX.eval T * x = orbAt D w T 0)
    (hv : D.β.eval T + D.cY.eval T * y = orbAt D w T 1)
    (hw : wnum X T e x y z = (X.M : ℤ) * orbAt D w T 2)
    (hu' : D.α.eval (T + 1) + D.cX.eval (T + 1) * x' = orbAt D w (T + 1) 0)
    (hv' : D.β.eval (T + 1) + D.cY.eval (T + 1) * y' = orbAt D w (T + 1) 1)
    (hw' : wnum X (T + 1) e x' y' z' = (X.M : ℤ) * orbAt D w (T + 1) 2) : z ≤ z' := by
  obtain ⟨hx0, hy0, -, -, -, -⟩ := core_at hD X B e w hred x y z hu hv hw
  obtain ⟨hx0', hy0', -, -, -, -⟩ := core_at hD X B1 e w hred x' y' z' hu' hv' hw'
  have hG := gh hD T
  have hG' := gh hD (T + 1)
  have hs : ∀ j, seedAt D T j ≤ seedAt D (T + 1) j := by
    intro j; rw [seedAt_val, seedAt_val]
    fin_cases j
    · exact B.mα
    · exact B.mβ
    · exact B.mγ
  have hND : D.K.eval T + Aerr (D.a.eval T) (D.b.eval T) (D.c.eval T) (seedAt D T) ≤
      D.K.eval (T + 1) - Aerr (D.a.eval (T + 1)) (D.b.eval (T + 1)) (D.c.eval (T + 1))
        (seedAt D (T + 1)) := by
    rw [Aerr_eq, Aerr_eq]; exact B.nd
  have MW := mono_word hG hG' hs hND w hred
  have hr : ∀ j, j ∈ w → (D.K.eval (T + 1) - AE D (T + 1)) * orbAt D w T j ≤
      (D.K.eval T + AE D T) * orbAt D w (T + 1) j := by
    intro j hj
    have := (MW j).2 hj
    rw [Aerr_eq, Aerr_eq] at this
    exact this
  have sv := seedAt_val (D := D) T
  have sv' := seedAt_val (D := D) (T + 1)
  have hxx : x ≤ x' := coord_mono hD X B w hred 0 D.α D.cX B.pX B1.pX B.rX B.kα
    (by rw [sv]; simp) (by rw [sv']; simp) x x' hu hu' (hr 0)
  have hyy : y ≤ y' := coord_mono hD X B w hred 1 D.β D.cY B.pY B1.pY B.rY B.kβ
    (by rw [sv]; simp) (by rw [sv']; simp) y y' hv hv' (hr 1)
  have k := key_id hD X e w x y z hw
  have k' := key_id hD X e w x' y' z' hw'
  set Wz := X.Wz.eval T with hWz
  set Wz' := X.Wz.eval (T + 1) with hWz'
  have p0 : 0 < Wz := B.pZ
  have p1 : 0 < Wz' := B1.pZ
  have he0 : (0 : ℤ) ≤ e := by positivity
  -- pieces
  have fe := fb_mono B.fe p0 p1
  have fx := fb_mono B.fx p0 p1
  have fy := fb_mono B.fy p0 p1
  have ae : Wz' * (T ^ X.d * Wz - X.We.eval T) * e ≤
      Wz * ((T + 1) ^ X.d * Wz' - X.We.eval (T + 1)) * e := mul_le_mul_of_nonneg_right fe he0
  have sx1 := B1.sx
  have sy1 := B1.sy
  have nx1 : 0 ≤ (T + 1) ^ X.d * Wz' - X.Wx.eval (T + 1) := by
    linarith [le_abs_self (X.Wx.eval (T + 1)), abs_nonneg (X.Wx.eval (T + 1))]
  have ny1 : 0 ≤ (T + 1) ^ X.d * Wz' - X.Wy.eval (T + 1) := by
    linarith [le_abs_self (X.Wy.eval (T + 1)), abs_nonneg (X.Wy.eval (T + 1))]
  have ax : Wz' * (T ^ X.d * Wz - X.Wx.eval T) * x ≤
      Wz * ((T + 1) ^ X.d * Wz' - X.Wx.eval (T + 1)) * x' := by
    have h1 := mul_le_mul_of_nonneg_right fx hx0
    have h2 : Wz * ((T + 1) ^ X.d * Wz' - X.Wx.eval (T + 1)) * x ≤
        Wz * ((T + 1) ^ X.d * Wz' - X.Wx.eval (T + 1)) * x' :=
      mul_le_mul_of_nonneg_left hxx (mul_nonneg p0.le nx1)
    linarith
  have ay : Wz' * (T ^ X.d * Wz - X.Wy.eval T) * y ≤
      Wz * ((T + 1) ^ X.d * Wz' - X.Wy.eval (T + 1)) * y' := by
    have h1 := mul_le_mul_of_nonneg_right fy hy0
    have h2 : Wz * ((T + 1) ^ X.d * Wz' - X.Wy.eval (T + 1)) * y ≤
        Wz * ((T + 1) ^ X.d * Wz' - X.Wy.eval (T + 1)) * y' :=
      mul_le_mul_of_nonneg_left hyy (mul_nonneg p0.le ny1)
    linarith
  have a0 : Wz' * ((X.M : ℤ) * orbAt D w T 2 + (T ^ X.d * Wz - X.W0.eval T)) ≤
      Wz * ((X.M : ℤ) * orbAt D w (T + 1) 2 + ((T + 1) ^ X.d * Wz' - X.W0.eval (T + 1))) := by
    have hM : (0 : ℤ) ≤ X.M := by positivity
    by_cases h2 : (2 : Fin 3) ∈ w
    · have hk : KS D T ≤ orbAt D w T 2 := by
        have := act_mem_ge (gh hD T) w hred 2 h2
        rwa [Ks_eq] at this
      have hR := B.rZ
      simp only [RatioC, eval_zero, zero_mul, sub_zero, abs_zero, mul_zero] at hR
      have := ratio_step (o := 0) (o' := 0) (hr 2 h2) hk p0.le (den_pos hD T) hR.1
        (by simpa using hR.2)
      simp only [sub_zero] at this
      have f0 := fb_mono B.f0 p0 p1
      have : Wz' * ((X.M : ℤ) * orbAt D w T 2) ≤ Wz * ((X.M : ℤ) * orbAt D w (T + 1) 2) := by
        have := mul_le_mul_of_nonneg_left this hM
        linarith
      linarith
    · have q1 : orbAt D w T 2 = (D.γ + D.S).eval T := by
        unfold orbAt; rw [act_not_mem w 2 h2, sv]; simp
      have q2 : orbAt D w (T + 1) 2 = (D.γ + D.S).eval (T + 1) := by
        unfold orbAt; rw [act_not_mem w 2 h2, sv']; simp
      have fg := fb_mono B.fg p0 p1
      have g1 : X.Wg.eval T = X.W0.eval T - (X.M : ℤ) * (D.γ + D.S).eval T := by
        simp [Aux.Wg]
      have g2 : X.Wg.eval (T + 1) = X.W0.eval (T + 1) - (X.M : ℤ) * (D.γ + D.S).eval (T + 1) := by
        simp [Aux.Wg]
      rw [q1, q2]
      rw [g1, g2] at fg
      linarith
  have hfin : Wz' * (Wz * z) ≤ Wz * (Wz' * z') := by
    rw [k, k']
    linarith
  have h3 : (Wz * Wz') * z ≤ (Wz * Wz') * z' := by linarith
  exact le_of_mul_le_mul_left h3 (mul_pos p0 p1)

/-- An exact word gives `W e`. -/
lemma exact_W (e : ℕ) (w : List (Fin 3))
    (h : ∃ x y z : ℤ[X], D.fwdQ e (Data.toQ x) (Data.toQ y) (Data.toQ z) =
      fun i => Data.toQ (D.orb w i)) : W e := by
  obtain ⟨x, y, z, hxyz⟩ := h
  refine (hD.encode e).mpr ⟨x, y, z, ?_⟩
  unfold Enc
  apply toQ_injective
  rw [show Data.toQ 0 = 0 from Polynomial.map_zero _]
  change (Polynomial.mapRingHom (Int.castRingHom ℚ)) _ = 0
  rw [MvPolynomial.eval₂_comp_left]
  have hcomp : (Polynomial.mapRingHom (Int.castRingHom ℚ)).comp
      (Polynomial.mapRingHom (Int.castRingHom ℤ)) =
      (RingHom.id _).comp (Polynomial.mapRingHom (Int.castRingHom ℚ)) := by
    ext p n <;> simp [Polynomial.coeff_X]
  rw [hcomp, ← MvPolynomial.eval₂_map, hD.P_eq]
  simp only [MvPolynomial.eval₂_mul, MvPolynomial.eval₂_C, MvPolynomial.eval₂_sub, RingHom.id_apply]
  have hc : MvPolynomial.eval₂ (RingHom.id _)
      ((Polynomial.mapRingHom (Int.castRingHom ℚ)) ∘ ![(e : ℤ[X]), x, y, z])
      (cub (MvPolynomial.C (Data.toQ D.K)) (MvPolynomial.C (Data.toQ D.a))
        (MvPolynomial.C (Data.toQ D.b)) (MvPolynomial.C (Data.toQ D.c)) D.fwdPoly) =
      cub (Data.toQ D.K) (Data.toQ D.a) (Data.toQ D.b) (Data.toQ D.c)
        (D.fwdQ e (Data.toQ x) (Data.toQ y) (Data.toQ z)) := by
    rw [← MvPolynomial.coe_eval₂Hom, cub_map]
    simp only [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_C, RingHom.id_apply]
    congr 1
    funext i
    fin_cases i <;> simp [Data.fwdPoly, Data.fwdQ, Data.toQ]
  rw [hc, hxyz]
  have h2 : cub (Data.toQ D.K) (Data.toQ D.a) (Data.toQ D.b) (Data.toQ D.c)
      (fun i => Data.toQ (D.orb w i)) = Data.toQ D.κ := by
    change cub (Polynomial.mapRingHom (Int.castRingHom ℚ) D.K) (Polynomial.mapRingHom _ D.a)
      (Polynomial.mapRingHom _ D.b) (Polynomial.mapRingHom _ D.c)
      (fun i => Polynomial.mapRingHom (Int.castRingHom ℚ) (D.orb w i)) = _
    rw [← cub_map, Data.orb, cub_act]
    rfl
  rw [h2, sub_self, mul_zero]

end

end SurfaceDigitLength
