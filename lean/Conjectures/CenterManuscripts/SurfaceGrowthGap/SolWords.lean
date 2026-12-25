import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.SecFinal
import Conjectures.CenterManuscripts.SurfaceGrowthGap.CountWords

namespace SurfaceGrowthGap

open SurfaceCore SurfaceDigitLength Polynomial

/-- A word is exact for input `e` if it lifts to an integer polynomial solution of `fwdQ`. -/
def ExactWord (D : Data) (e : ℕ) (w : List (Fin 3)) : Prop :=
  ∃ x y z : ℤ[X], D.fwdQ e (Data.toQ x) (Data.toQ y) (Data.toQ z) = fun i => Data.toQ (D.orb w i)

set_option maxHeartbeats 1000000 in
/-- Extract the reduced word and affine coordinates from any integer zero at large `T`. -/
lemma sol_word {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D)
    {T : ℤ} (B : Big D X T) (e : ℕ) (x y z : ℤ)
    (h0 : evP (pdOf X).P T e x y z = 0) :
    ∃ w : List (Fin 3), Reduced w ∧
      D.α.eval T + D.cX.eval T * x = orbAt D w T 0 ∧
      D.β.eval T + D.cY.eval T * y = orbAt D w T 1 ∧
      wnum X T e x y z = (X.M : ℤ) * orbAt D w T 2 := by
  rw [evP_pd] at h0
  set u := D.α.eval T + D.cX.eval T * x with hu
  set v := D.β.eval T + D.cY.eval T * y with hv
  set w' := wnum X T e x y z with hw'
  have hM0 : (X.M : ℤ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
  have hMq : (X.M : ℚ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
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
    intro j; fin_cases j <;> simp [eval_add]
  obtain ⟨w, hred, hpt⟩ := descent (desc_hyp hD X B) hscong ![u, v, n] hcub hcong
  have hpt' : ∀ j, ![u, v, n] j = orbAt D w T j := fun j => congrFun hpt j
  exact ⟨w, hred, hpt' 0, hpt' 1, by rw [hwn]; exact congrArg ((X.M : ℤ) * ·) (hpt' 2)⟩

lemma sol_unique_of_word {D : Data} (X : Aux D) {T : ℤ} (B : Big D X T) (e : ℕ)
    (w : List (Fin 3)) {x1 y1 z1 x2 y2 z2 : ℤ}
    (hu1 : D.α.eval T + D.cX.eval T * x1 = orbAt D w T 0)
    (hv1 : D.β.eval T + D.cY.eval T * y1 = orbAt D w T 1)
    (hw1 : wnum X T e x1 y1 z1 = (X.M : ℤ) * orbAt D w T 2)
    (hu2 : D.α.eval T + D.cX.eval T * x2 = orbAt D w T 0)
    (hv2 : D.β.eval T + D.cY.eval T * y2 = orbAt D w T 1)
    (hw2 : wnum X T e x2 y2 z2 = (X.M : ℤ) * orbAt D w T 2) :
    x1 = x2 ∧ y1 = y2 ∧ z1 = z2 := by
  have hx : x1 = x2 := by
    have : D.cX.eval T * x1 = D.cX.eval T * x2 := by linarith
    exact mul_left_cancel₀ B.pX.ne' this
  have hy : y1 = y2 := by
    have : D.cY.eval T * y1 = D.cY.eval T * y2 := by linarith
    exact mul_left_cancel₀ B.pY.ne' this
  subst hx; subst hy
  have hz : z1 = z2 := by
    have h1 : wnum X T e x1 y1 z1 = wnum X T e x1 y1 z2 := by linarith
    simp only [wnum] at h1
    have h2 : X.Wz.eval T * (z1 - z2) = 0 := by linarith
    have h3 : z1 - z2 = 0 := (mul_eq_zero.mp h2).resolve_left B.pZ.ne'
    omega
  exact ⟨rfl, rfl, hz⟩

/-- Extra bounds on `(x, y, z)` and `orbAt D w T` at large `T`. -/
lemma sol_bounds {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D)
    {T : ℤ} (B : Big D X T) (e : ℕ) (w : List (Fin 3)) (hred : Reduced w)
    (x y z : ℤ)
    (hu : D.α.eval T + D.cX.eval T * x = orbAt D w T 0)
    (hv : D.β.eval T + D.cY.eval T * y = orbAt D w T 1)
    (hw : wnum X T e x y z = (X.M : ℤ) * orbAt D w T 2) :
    (0 ≤ x ∧ 0 ≤ y ∧ 1 ≤ z ∧ x ≤ z ∧ y ≤ z ∧ T ^ w.length ≤ T ^ X.C3 * z) ∧
    (∀ j : Fin 3, orbAt D w T j ≤ T ^ X.C3 * z) ∧
    T ^ X.d ≤ 2 * z := by
  obtain ⟨hx0, hy0, hz1, hxz, hyz, hlen⟩ := core_at hD X B e w hred x y z hu hv hw
  set Wz := X.Wz.eval T with hWz
  set td := T ^ X.d with htd
  have hWzp : 0 < Wz := B.pZ
  have hG := gh hD T
  have hpos : ∀ j, 1 ≤ orbAt D w T j := (forward_growth _ _ _ _ _ hG w hred).1
  have key : Wz * z = (X.M : ℤ) * orbAt D w T 2 + (td * Wz - X.W0.eval T)
      + (td * Wz - X.We.eval T) * e + (td * Wz - X.Wx.eval T) * x
      + (td * Wz - X.Wy.eval T) * y := by
    rw [← hw]; simp only [wnum]; rw [← hWz, ← htd]; ring
  have a0 := B.s0; have ae := B.se; have ax := B.sx; have ay := B.sy
  rw [← hWz, ← htd] at a0 ae ax ay
  have b0 : td * Wz ≤ 2 * (td * Wz - X.W0.eval T) := by linarith [le_abs_self (X.W0.eval T)]
  have be : 0 ≤ td * Wz - X.We.eval T := by linarith [le_abs_self (X.We.eval T), abs_nonneg (X.We.eval T)]
  have bx : 0 ≤ td * Wz - X.Wx.eval T := by linarith [le_abs_self (X.Wx.eval T), abs_nonneg (X.Wx.eval T)]
  have bY : 0 ≤ td * Wz - X.Wy.eval T := by linarith [le_abs_self (X.Wy.eval T), abs_nonneg (X.Wy.eval T)]
  have hM : (1 : ℤ) ≤ X.M := by exact_mod_cast X.Mpos
  have hp2 := hpos 2
  have hMp : orbAt D w T 2 ≤ (X.M : ℤ) * orbAt D w T 2 := le_mul_of_one_le_left (by omega) hM
  have hMp0 : 0 ≤ (X.M : ℤ) * orbAt D w T 2 := by linarith
  have t1 : 0 ≤ (td * Wz - X.We.eval T) * e := mul_nonneg be (by positivity)
  have t2 : 0 ≤ (td * Wz - X.Wx.eval T) * x := mul_nonneg bx hx0
  have t3 : 0 ≤ (td * Wz - X.Wy.eval T) * y := mul_nonneg bY hy0
  have hWzz : orbAt D w T 2 ≤ Wz * z := by
    have h0nn : 0 ≤ td * Wz - X.W0.eval T := by linarith [le_abs_self (X.W0.eval T), abs_nonneg (X.W0.eval T)]
    linarith
  have htdz : td ≤ 2 * z := by
    have h1 : td * Wz ≤ 2 * (Wz * z) := by linarith
    have h2 : Wz * td ≤ Wz * (2 * z) := by linarith
    exact le_of_mul_le_mul_left h2 hWzp
  have horb : ∀ j : Fin 3, orbAt D w T j ≤ T ^ X.C3 * z := by
    intro j
    fin_cases j
    · show orbAt D w T 0 ≤ _
      rw [← hu]
      have h1 : D.cX.eval T * x ≤ D.cX.eval T * z := mul_le_mul_of_nonneg_left hxz B.pX.le
      have h2 : D.α.eval T ≤ D.α.eval T * z := le_mul_of_one_le_right (hD.α_pos T).le hz1
      have h3 : (D.α.eval T + D.cX.eval T) * z ≤ T ^ X.C3 * z :=
        mul_le_mul_of_nonneg_right B.u1 (by omega)
      linarith
    · show orbAt D w T 1 ≤ _
      rw [← hv]
      have h1 : D.cY.eval T * y ≤ D.cY.eval T * z := mul_le_mul_of_nonneg_left hyz B.pY.le
      have h2 : D.β.eval T ≤ D.β.eval T * z := le_mul_of_one_le_right (hD.β_pos T).le hz1
      have h3 : (D.β.eval T + D.cY.eval T) * z ≤ T ^ X.C3 * z :=
        mul_le_mul_of_nonneg_right B.u2 (by omega)
      linarith
    · show orbAt D w T 2 ≤ _
      have u3 := B.u3
      rw [← hWz] at u3
      have h3 : Wz * z ≤ T ^ X.C3 * z := mul_le_mul_of_nonneg_right u3 (by omega)
      linarith
  exact ⟨⟨hx0, hy0, hz1, hxz, hyz, hlen⟩, horb, htdz⟩

lemma sol_nonexact_bound {D : Data} (X : Aux D) {T : ℤ} {C r : ℕ}
    (hlift : ∀ (e : ℕ) (w : List (Fin 3)) (t : ℤ),
      (C : ℤ) * (1 + (e : ℤ) + (w.length : ℤ)) ^ r < t →
      (∃ x y z : ℤ, D.fwdAt t e x y z = at3 t (D.orb w)) →
      ExactWord D e w)
    {e : ℕ} {w : List (Fin 3)} {x y z : ℤ}
    (hu : D.α.eval T + D.cX.eval T * x = orbAt D w T 0)
    (hv : D.β.eval T + D.cY.eval T * y = orbAt D w T 1)
    (hw : wnum X T e x y z = (X.M : ℤ) * orbAt D w T 2)
    (hnot : ¬ ExactWord D e w) :
    T ≤ (C : ℤ) * (1 + (e : ℤ) + (w.length : ℤ)) ^ r := by
  by_contra hlt
  push Not at hlt
  apply hnot
  apply hlift e w T hlt
  have hMq : (X.M : ℚ) ≠ 0 := by exact_mod_cast X.Mpos.ne'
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
    rw [← hu]; push_cast; ring
  · show ((D.β.eval T : ℤ) : ℚ) + ((D.cY.eval T : ℤ) : ℚ) * (y : ℚ) = (((D.orb w 1).eval T : ℤ) : ℚ)
    rw [orb_eval]
    change _ = ((orbAt D w T 1 : ℤ) : ℚ)
    rw [← hv]; push_cast; ring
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
      rw [hw]; push_cast; ring
    rw [hc] at hc2
    exact mul_left_cancel₀ hMq hc2

/-- Polynomial in `t` giving `Tv C' A e b t`. -/
noncomputable def Tpoly_t (C' A e b : ℕ) : ℤ[X] :=
  Polynomial.C (b : ℤ) + Polynomial.C (C' : ℤ) * (Polynomial.C (1 + (e : ℤ)) + Polynomial.X ^ 2) ^ A

lemma eval_Tpoly_t (C' A e b : ℕ) (t : ℤ) :
    (Tpoly_t C' A e b).eval t = Tv C' A e b t := by
  simp [Tpoly_t, Tv]

lemma natDegree_Tpoly_t {C' A : ℕ} (hC' : 0 < C') (hA : 0 < A) (e b : ℕ) :
    (Tpoly_t C' A e b).natDegree = 2 * A := by
  set base : ℤ[X] := Polynomial.C (1 + (e : ℤ)) + Polynomial.X ^ 2
  have hbase_deg : base.natDegree = 2 := by
    rw [show base = Polynomial.X ^ 2 + Polynomial.C (1 + (e : ℤ)) by ring]
    rw [natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simp
  have hbase_monic : base.Monic := by
    rw [show base = Polynomial.X ^ 2 + Polynomial.C (1 + (e : ℤ)) by ring]
    exact (Polynomial.monic_X_pow 2).add_of_left
      (by rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by norm_num : (0 : WithBot ℕ) < 2))
  have hpow_deg : (base ^ A).natDegree = 2 * A := by
    rw [hbase_monic.natDegree_pow, hbase_deg]; ring
  have hpow_ne : base ^ A ≠ 0 := (hbase_monic.pow A).ne_zero
  have hmul_deg : (Polynomial.C (C' : ℤ) * base ^ A).natDegree = 2 * A := by
    rw [natDegree_C_mul (by exact_mod_cast hC'.ne'), hpow_deg]
  unfold Tpoly_t
  rw [natDegree_add_eq_right_of_natDegree_lt]
  · exact hmul_deg
  · rw [natDegree_C, hmul_deg]; omega

lemma leadingCoeff_Tpoly_t {C' A : ℕ} (hC' : 0 < C') (hA : 0 < A) (e b : ℕ) :
    (Tpoly_t C' A e b).leadingCoeff = (C' : ℤ) := by
  set base : ℤ[X] := Polynomial.C (1 + (e : ℤ)) + Polynomial.X ^ 2
  have hbase_monic : base.Monic := by
    rw [show base = Polynomial.X ^ 2 + Polynomial.C (1 + (e : ℤ)) by ring]
    exact (Polynomial.monic_X_pow 2).add_of_left
      (by rw [degree_X_pow]; exact lt_of_le_of_lt degree_C_le (by norm_num : (0 : WithBot ℕ) < 2))
  have hpow_monic : (base ^ A).Monic := hbase_monic.pow A
  have hpow_deg : (base ^ A).natDegree = 2 * A := by
    rw [hbase_monic.natDegree_pow]
    have : base.natDegree = 2 := by
      rw [show base = Polynomial.X ^ 2 + Polynomial.C (1 + (e : ℤ)) by ring]
      rw [natDegree_add_eq_left_of_natDegree_lt] <;> simp
    rw [this]; ring
  have hmul_deg : (Polynomial.C (C' : ℤ) * base ^ A).natDegree = 2 * A := by
    rw [natDegree_C_mul (by exact_mod_cast hC'.ne'), hpow_deg]
  have hmul_lc : (Polynomial.C (C' : ℤ) * base ^ A).leadingCoeff = (C' : ℤ) := by
    rw [leadingCoeff_mul, leadingCoeff_C, hpow_monic.leadingCoeff, mul_one]
  unfold Tpoly_t
  rw [leadingCoeff_add_of_degree_lt]
  · exact hmul_lc
  · have h1 : (Polynomial.C (b : ℤ)).degree ≤ 0 := degree_C_le
    have h2 : (Polynomial.C (C' : ℤ) * base ^ A).degree = (2 * A : ℕ) := by
      rw [degree_eq_natDegree (by
        intro h
        have := congrArg Polynomial.leadingCoeff h
        rw [hmul_lc, leadingCoeff_zero] at this
        omega), hmul_deg]
    rw [h2]
    have hpos : (0 : WithBot ℕ) < ((2 * A : ℕ) : WithBot ℕ) := by exact_mod_cast (by omega : 0 < 2 * A)
    exact lt_of_le_of_lt h1 hpos

/-- Data of the sheared polynomial triple for an exact word `w`. -/
lemma exact_poly_props {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D)
    {T0 : ℕ} (hBig : ∀ T : ℤ, (T0 : ℤ) ≤ T → Big D X T) (hT0 : 2 ≤ T0)
    {e : ℕ} {w : List (Fin 3)} (hred : Reduced w) (hex : ExactWord D e w) :
    ∃ (xp yp zp : ℤ[X]),
      (∀ T : ℤ, (T0 : ℤ) ≤ T →
        evP (pdOf X).P T e (xp.eval T) (yp.eval T) (zp.eval T) = 0 ∧
        D.α.eval T + D.cX.eval T * xp.eval T = orbAt D w T 0 ∧
        D.β.eval T + D.cY.eval T * yp.eval T = orbAt D w T 1 ∧
        wnum X T e (xp.eval T) (yp.eval T) (zp.eval T) = (X.M : ℤ) * orbAt D w T 2) ∧
      2 ≤ zp.natDegree ∧ 0 < zp.leadingCoeff ∧ w.length ≤ X.C3 + zp.natDegree := by
  obtain ⟨x, y, z, hfwd⟩ := hex
  obtain ⟨i0, i1, i2⟩ := exact_ids X e w x y z hfwd
  set zp : ℤ[X] := z + Polynomial.X ^ X.d * (1 + (e : ℤ[X]) + x + y) with hzp
  have hids : ∀ T : ℤ,
      D.α.eval T + D.cX.eval T * x.eval T = orbAt D w T 0 ∧
      D.β.eval T + D.cY.eval T * y.eval T = orbAt D w T 1 ∧
      wnum X T e (x.eval T) (y.eval T) (zp.eval T) = (X.M : ℤ) * orbAt D w T 2 := by
    intro T
    have hze : zp.eval T = z.eval T + T ^ X.d * (1 + e + x.eval T + y.eval T) := by
      simp [hzp]
    refine ⟨?_, ?_, ?_⟩
    · have := congrArg (Polynomial.eval T) i0
      rw [eval_add, eval_mul, orb_eval] at this; exact this
    · have := congrArg (Polynomial.eval T) i1
      rw [eval_add, eval_mul, orb_eval] at this; exact this
    · have := congrArg (Polynomial.eval T) i2
      simp only [eval_add, eval_mul, eval_natCast] at this
      rw [orb_eval] at this
      simp only [wnum, hze]
      unfold orbAt
      rw [← this]; ring
  have hall : ∀ T : ℤ, (T0 : ℤ) ≤ T →
      evP (pdOf X).P T e (x.eval T) (y.eval T) (zp.eval T) = 0 ∧
      D.α.eval T + D.cX.eval T * x.eval T = orbAt D w T 0 ∧
      D.β.eval T + D.cY.eval T * y.eval T = orbAt D w T 1 ∧
      wnum X T e (x.eval T) (y.eval T) (zp.eval T) = (X.M : ℤ) * orbAt D w T 2 := by
    intro T hT
    obtain ⟨hu, hv, hw⟩ := hids T
    refine ⟨?_, hu, hv, hw⟩
    rw [evP_pd, hu, hv, hw, Gp_cub, ← p_eq, orbAt, cub_act, ← kappa_eval, sub_self, mul_zero]
  have hbound : ∀ T : ℤ, (T0 : ℤ) ≤ T →
      1 ≤ zp.eval T ∧ T ^ X.d ≤ 2 * zp.eval T ∧ T ^ w.length ≤ T ^ X.C3 * zp.eval T := by
    intro T hT
    obtain ⟨hu, hv, hw⟩ := hids T
    obtain ⟨⟨_, _, hz1, _, _, hlen⟩, _, htd⟩ := sol_bounds hD X (hBig T hT) e w hred _ _ _ hu hv hw
    exact ⟨hz1, htd, hlen⟩
  have hdeg2 : 2 ≤ zp.natDegree := by
    by_contra hlt
    push Not at hlt
    have hd2 : 2 ≤ X.d := by simp only [Aux.d]; omega
    set T : ℤ := max (T0 : ℤ) (2 * cB zp + 1)
    have hT0' : (T0 : ℤ) ≤ T := le_max_left _ _
    have hT1 : 1 ≤ T := by omega
    have h1 := (hbound T hT0').2.1
    have h2 : T ^ 2 ≤ T ^ X.d := pow_le_pow_right₀ hT1 hd2
    have h3 : zp.eval T ≤ cB zp * T ^ zp.natDegree := (le_abs_self _).trans (abs_eval_le zp T hT1)
    have h4 : T ^ zp.natDegree ≤ T ^ 1 := pow_le_pow_right₀ hT1 (by omega)
    have h5 : cB zp * T ^ zp.natDegree ≤ cB zp * T := by
      simpa using mul_le_mul_of_nonneg_left h4 (cB_nonneg zp)
    have h6 : T ^ 2 ≤ 2 * cB zp * T := by linarith
    have h7 : T * T ≤ (2 * cB zp) * T := by linarith
    have h8 : T ≤ 2 * cB zp := le_of_mul_le_mul_right h7 (by omega)
    have h9 : 2 * cB zp + 1 ≤ T := le_max_right _ _
    omega
  have hlc : 0 < zp.leadingCoeff := by
    by_contra hle
    push Not at hle
    have hne : zp ≠ 0 := by
      intro h0; rw [h0, natDegree_zero] at hdeg2; omega
    have hneg : 0 < (-zp).leadingCoeff := by
      rw [leadingCoeff_neg]
      have : zp.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hne
      omega
    obtain ⟨T1, _, hpos⟩ := eventually_pos (-zp) hneg (by rw [natDegree_neg]; omega)
    set T : ℤ := max (T0 : ℤ) T1
    have h1 := (hbound T (le_max_left _ _)).1
    have h2 := hpos T (le_max_right _ _)
    rw [eval_neg] at h2
    linarith
  have hlen : w.length ≤ X.C3 + zp.natDegree := by
    by_contra hlt
    push Not at hlt
    set T : ℤ := max (T0 : ℤ) (cB zp + 1)
    have hT0' : (T0 : ℤ) ≤ T := le_max_left _ _
    have hT1 : 1 ≤ T := by omega
    have h1 := (hbound T hT0').2.2
    have h2 : zp.eval T ≤ cB zp * T ^ zp.natDegree := (le_abs_self _).trans (abs_eval_le zp T hT1)
    have h3 : T ^ X.C3 * zp.eval T ≤ cB zp * T ^ (X.C3 + zp.natDegree) := by
      rw [pow_add]
      have hTC3 : (0 : ℤ) ≤ T ^ X.C3 := pow_nonneg (by omega) _
      nlinarith
    have h4 : T ^ (X.C3 + zp.natDegree + 1) ≤ T ^ w.length := pow_le_pow_right₀ hT1 (by omega)
    have h5 : T ^ (X.C3 + zp.natDegree) * T ≤ cB zp * T ^ (X.C3 + zp.natDegree) := by
      rw [pow_succ] at h4; linarith
    have hpos : (0 : ℤ) < T ^ (X.C3 + zp.natDegree) := pow_pos (by omega) _
    have h6 : T ≤ cB zp := le_of_mul_le_mul_left (by linarith) hpos
    have h7 : cB zp + 1 ≤ T := le_max_right _ _
    omega
  exact ⟨x, y, zp, hall, hdeg2, hlc, hlen⟩

end SurfaceGrowthGap
