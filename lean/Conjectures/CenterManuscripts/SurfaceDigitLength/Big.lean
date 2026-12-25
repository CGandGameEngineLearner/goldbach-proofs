import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.Facts

/-!
All explicit inequalities needed at one large integer `T`, and the proof that they hold
for all large `T` (uniformly in the input `e` and in the word).
-/

namespace SurfaceDigitLength

open SurfaceCore Polynomial

/-- `1 + |a| + |b| + |c|` at `T`. -/
noncomputable def L1 (D : Data) (T : ℤ) : ℤ := 1 + |D.a.eval T| + |D.b.eval T| + |D.c.eval T|

/-- The product of the seed coordinates at `T`. -/
noncomputable def P0 (D : Data) (T : ℤ) : ℤ := D.α.eval T * D.β.eval T * (D.γ + D.S).eval T

/-- The sum of the seed coordinates at `T`. -/
noncomputable def Sg (D : Data) (T : ℤ) : ℤ := D.α.eval T + D.β.eval T + (D.γ + D.S).eval T

/-- The error term `Aerr` at `T`. -/
noncomputable def AE (D : Data) (T : ℤ) : ℤ := L1 D T + Sg D T

/-- The effective growth factor `Ks` at `T`. -/
noncomputable def KS (D : Data) (T : ℤ) : ℤ :=
  D.K.eval T - (|D.a.eval T| + |D.b.eval T| + |D.c.eval T|) - 2 * Sg D T

/-- Ratio conditions for a denominator `B` and offset `o`. -/
def RatioC (D : Data) (B o : ℤ[X]) (T : ℤ) : Prop :=
  0 ≤ (D.K.eval (T + 1) - AE D (T + 1)) * B.eval T - (D.K.eval T + AE D T) * B.eval (T + 1) ∧
    (D.K.eval T + AE D T) * |o.eval (T + 1) * B.eval T - o.eval T * B.eval (T + 1)| ≤
      KS D T * ((D.K.eval (T + 1) - AE D (T + 1)) * B.eval T - (D.K.eval T + AE D T) * B.eval (T + 1))

/-- Monotonicity condition for `T ^ d - B / Wz`. -/
def FB (B Wz : ℤ[X]) (d : ℕ) (T : ℤ) : Prop :=
  |B.eval (T + 1)| * Wz.eval T + |B.eval T| * Wz.eval (T + 1) ≤
    ((T + 1) ^ d - T ^ d) * Wz.eval T * Wz.eval (T + 1)

/-- Everything needed at one integer. -/
structure Big (D : Data) (X : Aux D) (T : ℤ) : Prop where
  T2 : 2 ≤ T
  Ks : T ≤ KS D T
  d1 : 15 * P0 D T ^ 2 + 3 * L1 D T * P0 D T < D.K.eval T
  d2 : 15 * P0 D T ^ 2 + 3 * (|D.a.eval T| + |D.b.eval T|) * P0 D T < |D.c.eval T|
  d3 : 15 * P0 D T ^ 2 + 3 * |D.a.eval T| * P0 D T < |D.b.eval T|
  d4 : 4 * (L1 D T + (3 * P0 D T ^ 2 + L1 D T * P0 D T)) ≤ D.K.eval T
  d5 : 288 + 144 * L1 D T + 144 * D.K.eval T * P0 D T + 144 * (3 * P0 D T ^ 2 + L1 D T * P0 D T)
    < D.K.eval T ^ 2
  cα : (X.M : ℤ) * D.α.eval T < D.S.eval T
  cβ : (X.M : ℤ) * D.β.eval T < D.S.eval T
  cγ : (X.M : ℤ) * D.γ.eval T < D.S.eval T
  pX : 0 < D.cX.eval T
  pY : 0 < D.cY.eval T
  pZ : 0 < X.Wz.eval T
  s0 : 2 * |X.W0.eval T| ≤ T ^ X.d * X.Wz.eval T
  se : 2 * |X.We.eval T| ≤ T ^ X.d * X.Wz.eval T
  sx : 2 * |X.Wx.eval T| ≤ T ^ X.d * X.Wz.eval T
  sy : 2 * |X.Wy.eval T| ≤ T ^ X.d * X.Wz.eval T
  sg : 2 * |X.Wg.eval T| ≤ T ^ X.d * X.Wz.eval T
  u1 : D.α.eval T + D.cX.eval T ≤ T ^ X.C3
  u2 : D.β.eval T + D.cY.eval T ≤ T ^ X.C3
  u3 : X.Wz.eval T ≤ T ^ X.C3
  nd : D.K.eval T + AE D T ≤ D.K.eval (T + 1) - AE D (T + 1)
  mα : D.α.eval T ≤ D.α.eval (T + 1)
  mβ : D.β.eval T ≤ D.β.eval (T + 1)
  mγ : (D.γ + D.S).eval T ≤ (D.γ + D.S).eval (T + 1)
  rX : RatioC D D.cX D.α T
  rY : RatioC D D.cY D.β T
  rZ : RatioC D X.Wz 0 T
  f0 : FB X.W0 X.Wz X.d T
  fe : FB X.We X.Wz X.d T
  fx : FB X.Wx X.Wz X.d T
  fy : FB X.Wy X.Wz X.d T
  fg : FB X.Wg X.Wz X.d T
  kα : D.α.eval T ≤ KS D T
  kβ : D.β.eval T ≤ KS D T

section

variable {W : ℕ → Prop} {D : Data} (hD : D.Good W)
include hD

lemma ob_L1 : Ob (L1 D) D.c.natDegree := by
  obtain ⟨_, _, _, _, _⟩ := degs hD
  exact ob_add (ob_add (ob_add (ob_const' 1 _) (ob_mono (ob_abs (ob_poly D.a)) (by omega)))
    (ob_mono (ob_abs (ob_poly D.b)) (by omega))) (ob_abs (ob_poly D.c))

omit hD in
lemma ob_P0 : Ob (P0 D) D.sdeg :=
  ob_mul (ob_mul (ob_poly D.α) (ob_poly D.β)) (ob_poly (D.γ + D.S))

lemma ob_Sg : Ob (Sg D) D.sdeg := by
  have := sdeg_eq hD
  have := deg_γS hD
  exact ob_add (ob_add (ob_poly_le D.α (by omega)) (ob_poly_le D.β (by omega)))
    (ob_poly_le (D.γ + D.S) (by omega))

lemma ob_AE : Ob (AE D) D.c.natDegree := by
  obtain ⟨_, _, _, _, _⟩ := degs hD
  exact ob_add (ob_L1 hD) (ob_mono (ob_Sg hD) (by omega))

lemma lo_KS : Lo (KS D) D.K.natDegree := by
  obtain ⟨_, _, _, _, _⟩ := degs hD
  have h : Ob (fun T => (|D.a.eval T| + |D.b.eval T| + |D.c.eval T|) + 2 * Sg D T)
      D.c.natDegree :=
    ob_add (ob_add (ob_add (ob_mono (ob_abs (ob_poly D.a)) (by omega))
      (ob_mono (ob_abs (ob_poly D.b)) (by omega))) (ob_abs (ob_poly D.c)))
      (ob_mono (ob_mul (ob_const 2) (ob_Sg hD)) (by omega))
  exact lo_congr (lo_sub (lo_poly D.K (lcK hD)) h (by omega))
    (fun T => le_of_eq (by simp only [KS]; ring))

lemma ob_P0sq (j : ℕ) (hj : 2 * D.sdeg ≤ j) (k : ℤ) : Ob (fun T => k * P0 D T ^ 2) j :=
  ob_mono (ob_congr (ob_mul (ob_const k) (ob_mul (ob_P0 (D := D)) (ob_P0 (D := D))))
    (fun T => by ring)) (by omega)

lemma ev_big (hE : Extra D) (X : Aux D) : Ev (Big D X) := by
  obtain ⟨g0, g1, g2, g3, g4⟩ := degs hD
  have hsd := sdeg_eq hD
  have hγS := deg_γS hD
  have lK := lo_poly D.K (lcK hD)
  have oL1 := ob_L1 hD
  have oP0 := ob_P0 (D := D)
  have oAE := ob_AE hD
  have lKS := lo_KS hD
  have lcWz := X.Wz_lc hE
  have dWz := X.Wz_deg
  have hWzK : X.Wz.natDegree < D.K.natDegree := by rw [dWz]; exact hE.wz_lt
  have hd : X.d = X.W0.natDegree + X.We.natDegree + X.Wx.natDegree + X.Wy.natDegree
      + X.Wg.natDegree + 2 := rfl
  have oa := ob_abs (ob_poly D.a)
  have ob' := ob_abs (ob_poly D.b)
  -- the inequalities
  have e1 : Ev (fun T => (2 : ℤ) ≤ T) := ev_ge 2
  have e2 : Ev (fun T => T ≤ KS D T) :=
    ev_mono (ev_lt lKS ob_id (by omega)) (fun T h => le_of_lt h)
  have e3 : Ev (fun T => 15 * P0 D T ^ 2 + 3 * L1 D T * P0 D T < D.K.eval T) :=
    ev_lt lK (ob_add (ob_P0sq hD (D.c.natDegree + D.sdeg) (by omega) 15)
      (ob_mono (ob_mul (ob_mul (ob_const 3) oL1) oP0) (k := D.c.natDegree + D.sdeg) (by omega)))
      (by omega)
  have e4 : Ev (fun T => 15 * P0 D T ^ 2 + 3 * (|D.a.eval T| + |D.b.eval T|) * P0 D T
      < |D.c.eval T|) :=
    ev_lt (lo_abs_poly D.c (ne_zero_of_deg (by omega)))
      (ob_add (ob_P0sq hD (D.b.natDegree + D.sdeg) (by omega) 15)
        (ob_mono (ob_mul (ob_mul (ob_const 3) (ob_add (ob_mono oa (k := D.b.natDegree) (by omega))
          ob')) oP0) (k := D.b.natDegree + D.sdeg) (by omega))) (by omega)
  have e5 : Ev (fun T => 15 * P0 D T ^ 2 + 3 * |D.a.eval T| * P0 D T < |D.b.eval T|) :=
    ev_lt (lo_abs_poly D.b (ne_zero_of_deg (by omega)))
      (ob_add (ob_P0sq hD (D.a.natDegree + D.sdeg) (by omega) 15)
        (ob_mono (ob_mul (ob_mul (ob_const 3) oa) oP0) (k := D.a.natDegree + D.sdeg) (by omega)))
        (by omega)
  have e6 : Ev (fun T => 4 * (L1 D T + (3 * P0 D T ^ 2 + L1 D T * P0 D T)) ≤ D.K.eval T) :=
    ev_mono (ev_lt lK (ob_mul (ob_const 4) (ob_add (ob_mono oL1 (k := D.c.natDegree + D.sdeg)
      (by omega)) (ob_add (ob_P0sq hD (D.c.natDegree + D.sdeg) (by omega) 3) (ob_mul oL1 oP0))))
      (by omega)) (fun T h => le_of_lt h)
  have e7 : Ev (fun T => 288 + 144 * L1 D T + 144 * D.K.eval T * P0 D T
      + 144 * (3 * P0 D T ^ 2 + L1 D T * P0 D T) < D.K.eval T ^ 2) := by
    have lK2 : Lo (fun T => D.K.eval T ^ 2) (D.K.natDegree + D.K.natDegree) :=
      lo_congr (lo_mul lK lK) (fun T => le_of_eq (by ring))
    have J : Ob (fun T => 288 + 144 * L1 D T + 144 * D.K.eval T * P0 D T
        + 144 * (3 * P0 D T ^ 2 + L1 D T * P0 D T)) (D.K.natDegree + D.sdeg) :=
      ob_add (ob_add (ob_add (ob_const' 288 _)
        (ob_mono (ob_mul (ob_const 144) oL1) (k := D.K.natDegree + D.sdeg) (by omega)))
        (ob_mono (ob_mul (ob_mul (ob_const 144) (ob_poly D.K)) oP0) (k := D.K.natDegree + D.sdeg)
          (by omega)))
        (ob_mono (ob_mul (ob_const 144) (ob_add (ob_P0sq hD (D.K.natDegree + D.sdeg) (by omega) 3)
          (ob_mono (ob_mul oL1 oP0) (k := D.K.natDegree + D.sdeg) (by omega))))
          (k := D.K.natDegree + D.sdeg) (by omega))
    exact ev_lt lK2 J (by omega)
  have lS := lo_poly D.S (by rw [hD.S_monic.leadingCoeff]; exact one_pos)
  have e8 : Ev (fun T => (X.M : ℤ) * D.α.eval T < D.S.eval T) :=
    ev_lt lS (ob_mul (ob_const _) (ob_poly D.α)) (by have := hD.α_lt; omega)
  have e9 : Ev (fun T => (X.M : ℤ) * D.β.eval T < D.S.eval T) :=
    ev_lt lS (ob_mul (ob_const _) (ob_poly D.β)) (by have := hD.β_lt; omega)
  have e10 : Ev (fun T => (X.M : ℤ) * D.γ.eval T < D.S.eval T) :=
    ev_lt lS (ob_mul (ob_const _) (ob_poly D.γ)) (by have := hD.γ_lt; omega)
  have e11 := lo_pos (lo_poly D.cX hE.cX_lc)
  have e12 := lo_pos (lo_poly D.cY hE.cY_lc)
  have e13 := lo_pos (lo_poly X.Wz lcWz)
  have e14 := ev_small X.W0 X.Wz lcWz X.d (by omega)
  have e15 := ev_small X.We X.Wz lcWz X.d (by omega)
  have e16 := ev_small X.Wx X.Wz lcWz X.d (by omega)
  have e17 := ev_small X.Wy X.Wz lcWz X.d (by omega)
  have e18 := ev_small X.Wg X.Wz lcWz X.d (by omega)
  have hC3 : X.C3 = (D.α.natDegree + D.cX.natDegree + D.β.natDegree + D.cY.natDegree
      + X.Wz.natDegree) + 1 := rfl
  have e19 : Ev (fun T => D.α.eval T + D.cX.eval T ≤ T ^ X.C3) := by
    rw [hC3]; exact ev_le_pow (ob_add (ob_poly_le D.α (by omega)) (ob_poly_le D.cX (by omega)))
  have e20 : Ev (fun T => D.β.eval T + D.cY.eval T ≤ T ^ X.C3) := by
    rw [hC3]; exact ev_le_pow (ob_add (ob_poly_le D.β (by omega)) (ob_poly_le D.cY (by omega)))
  have e21 : Ev (fun T => X.Wz.eval T ≤ T ^ X.C3) := by
    rw [hC3]; exact ev_le_pow (ob_poly_le X.Wz (by omega))
  have e22 : Ev (fun T => D.K.eval T + AE D T ≤ D.K.eval (T + 1) - AE D (T + 1)) :=
    ev_mono (ev_lt (lo_dl D.K (lcK hD) (by omega)) (ob_add oAE (ob_shift oAE)) (by omega))
      (fun T h => by linarith)
  have e23 := ev_mono_poly D.α (by rw [hD.α_monic.leadingCoeff]; exact one_pos)
  have e24 := ev_mono_poly D.β (by rw [hD.β_monic.leadingCoeff]; exact one_pos)
  have e25 := ev_mono_poly (D.γ + D.S) (by rw [hD.γS_monic.leadingCoeff]; exact one_pos)
  have e26 : Ev (RatioC D D.cX D.α) :=
    ev_ratio D.K D.cX D.α (AE D) (KS D) D.c.natDegree (lcK hD) hE.cX_lc hD.cX_lt oAE (by omega)
      lKS (by omega)
  have e27 : Ev (RatioC D D.cY D.β) :=
    ev_ratio D.K D.cY D.β (AE D) (KS D) D.c.natDegree (lcK hD) hE.cY_lc hD.cY_lt oAE (by omega)
      lKS (by omega)
  have e28 : Ev (RatioC D X.Wz 0) :=
    ev_ratio D.K X.Wz 0 (AE D) (KS D) D.c.natDegree (lcK hD) lcWz hWzK oAE (by omega)
      lKS (by rw [natDegree_zero]; omega)
  have e29 : Ev (FB X.W0 X.Wz X.d) := ev_fB X.W0 X.Wz lcWz X.d (by omega)
  have e30 : Ev (FB X.We X.Wz X.d) := ev_fB X.We X.Wz lcWz X.d (by omega)
  have e31 : Ev (FB X.Wx X.Wz X.d) := ev_fB X.Wx X.Wz lcWz X.d (by omega)
  have e32 : Ev (FB X.Wy X.Wz X.d) := ev_fB X.Wy X.Wz lcWz X.d (by omega)
  have e33 : Ev (FB X.Wg X.Wz X.d) := ev_fB X.Wg X.Wz lcWz X.d (by omega)
  have e34 : Ev (fun T => D.α.eval T ≤ KS D T) :=
    ev_mono (ev_lt lKS (ob_poly D.α) (by omega)) (fun T h => le_of_lt h)
  have e35 : Ev (fun T => D.β.eval T ≤ KS D T) :=
    ev_mono (ev_lt lKS (ob_poly D.β) (by omega)) (fun T h => le_of_lt h)
  obtain ⟨T0, hT0⟩ := ev_and e1 (ev_and e2 (ev_and e3 (ev_and e4 (ev_and e5 (ev_and e6
    (ev_and e7 (ev_and e8 (ev_and e9 (ev_and e10 (ev_and e11 (ev_and e12 (ev_and e13
    (ev_and e14 (ev_and e15 (ev_and e16 (ev_and e17 (ev_and e18 (ev_and e19 (ev_and e20
    (ev_and e21 (ev_and e22 (ev_and e23 (ev_and e24 (ev_and e25 (ev_and e26 (ev_and e27
    (ev_and e28 (ev_and e29 (ev_and e30 (ev_and e31 (ev_and e32 (ev_and e33 (ev_and e34 e35)))))))))))))))))))))))))))))))))
  refine ⟨T0, fun T hT => ?_⟩
  obtain ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19,
    x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35⟩ := hT0 T hT
  exact ⟨x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19,
    x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35⟩

end

end SurfaceDigitLength
