import Mathlib
import Conjectures.CenterManuscripts.SurfaceDigitLength.Big

/-!
Glue at one large integer: the orbit at `T`, positivity, the size of the sheared
coordinate, and its monotonicity from `T` to `T + 1`.
-/

namespace SurfaceDigitLength

open SurfaceCore Polynomial

section

variable {W : ℕ → Prop} {D : Data}

lemma seedAt_val (T : ℤ) :
    seedAt D T = ![D.α.eval T, D.β.eval T, (D.γ + D.S).eval T] := by
  funext i; fin_cases i <;> simp [seedAt, Data.seed]

lemma gh (hD : D.Good W) (T : ℤ) :
    GrowthHyp (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) (seedAt D T) := by
  rw [seedAt_val]
  have h1 := hD.α_pos T; have h2 := hD.β_pos T; have h3 := hD.γ_pos T; have h4 := hD.S_pos T
  have h5 := hD.growth T
  refine ⟨?_, ?_⟩
  · intro j; fin_cases j <;> simp <;> omega
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, eval_add]
    linarith

lemma Ks_eq (T : ℤ) :
    Ks (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) (seedAt D T) = KS D T := by
  rw [seedAt_val]; simp [Ks, KS, Sg]

lemma Aerr_eq (T : ℤ) :
    Aerr (D.a.eval T) (D.b.eval T) (D.c.eval T) (seedAt D T) = AE D T := by
  rw [seedAt_val]; simp [Aerr, AE, L1, Sg]

lemma kappa_eval (T : ℤ) :
    D.κ.eval T = cub (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) (seedAt D T) := by
  simp [Data.κ, cub, seedAt]

/-- The cross-multiplied ratio step. -/
lemma ratio_step {R R' o o' B B' Num Den k : ℤ} (hR : Num * R ≤ Den * R') (hk : k ≤ R)
    (hB : 0 ≤ B) (hDen : 0 < Den) (hN : 0 ≤ Num * B - Den * B')
    (hK : Den * |o' * B - o * B'| ≤ k * (Num * B - Den * B')) :
    (R - o) * B' ≤ (R' - o') * B := by
  have h1 : Num * R * B ≤ Den * R' * B := mul_le_mul_of_nonneg_right hR hB
  have h2 : k * (Num * B - Den * B') ≤ R * (Num * B - Den * B') := mul_le_mul_of_nonneg_right hk hN
  have h3 := le_abs_self (o' * B - o * B')
  have h4 : Den * (o' * B - o * B') ≤ Den * |o' * B - o * B'| := mul_le_mul_of_nonneg_left h3 hDen.le
  have h5 : Den * ((R - o) * B') ≤ Den * ((R' - o') * B) := by nlinarith
  exact le_of_mul_le_mul_left h5 hDen

end

section

variable {W : ℕ → Prop} {D : Data} (hD : D.Good W) (X : Aux D)
include hD

/-- The orbit at `T` along a word. -/
noncomputable def orbAt (D : Data) (w : List (Fin 3)) (T : ℤ) : Fin 3 → ℤ :=
  act (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) w (seedAt D T)

/-- The numerator of the third coordinate in terms of the sheared `z`. -/
noncomputable def wnum (X : Aux D) (T e x y z : ℤ) : ℤ :=
  X.W0.eval T + X.We.eval T * e + X.Wx.eval T * x + X.Wy.eval T * y
    + X.Wz.eval T * (z - T ^ X.d * (1 + e + x + y))

set_option maxHeartbeats 1000000 in
/-- Positivity and size of the sheared coordinate at one integer. -/
lemma core_at {T : ℤ} (B : Big D X T) (e : ℕ) (w : List (Fin 3)) (hred : Reduced w)
    (x y z : ℤ) (hu : D.α.eval T + D.cX.eval T * x = orbAt D w T 0)
    (hv : D.β.eval T + D.cY.eval T * y = orbAt D w T 1)
    (hw : wnum X T e x y z = (X.M : ℤ) * orbAt D w T 2) :
    0 ≤ x ∧ 0 ≤ y ∧ 1 ≤ z ∧ x ≤ z ∧ y ≤ z ∧ T ^ w.length ≤ T ^ X.C3 * z := by
  have hG := gh hD T
  have hinv := forward_growth _ _ _ _ _ hG w hred
  have hpos : ∀ j, 1 ≤ orbAt D w T j := hinv.1
  have hKs := Ks_eq (D := D) T
  have hT2 := B.T2
  -- x, y nonnegative
  have hx0 : 0 ≤ x := by
    have hge : D.α.eval T ≤ orbAt D w T 0 := by
      by_cases h0 : (0 : Fin 3) ∈ w
      · have := act_mem_ge hG w hred 0 h0
        rw [hKs] at this
        have := B.kα
        unfold orbAt; linarith
      · have := act_not_mem (K := D.K.eval T) (a := D.a.eval T) (b := D.b.eval T)
          (c := D.c.eval T) (s := seedAt D T) w 0 h0
        unfold orbAt; rw [this, seedAt_val]; simp
    by_contra hneg
    push Not at hneg
    have : D.cX.eval T * x < 0 := mul_neg_of_pos_of_neg B.pX hneg
    linarith
  have hy0 : 0 ≤ y := by
    have hge : D.β.eval T ≤ orbAt D w T 1 := by
      by_cases h0 : (1 : Fin 3) ∈ w
      · have := act_mem_ge hG w hred 1 h0
        rw [hKs] at this
        have := B.kβ
        unfold orbAt; linarith
      · have := act_not_mem (K := D.K.eval T) (a := D.a.eval T) (b := D.b.eval T)
          (c := D.c.eval T) (s := seedAt D T) w 1 h0
        unfold orbAt; rw [this, seedAt_val]; simp
    by_contra hneg
    push Not at hneg
    have : D.cY.eval T * y < 0 := mul_neg_of_pos_of_neg B.pY hneg
    linarith
  -- the sheared coordinate
  set Wz := X.Wz.eval T with hWz
  set td := T ^ X.d with htd
  have hWzp : 0 < Wz := B.pZ
  have hd2 : 2 ≤ X.d := by simp only [Aux.d]; omega
  have htd4 : 4 ≤ td := by
    have : (2 : ℤ) ^ 2 ≤ T ^ X.d := (pow_le_pow_left₀ (by norm_num) hT2 2).trans
      (pow_le_pow_right₀ (by omega) hd2)
    rw [htd]; linarith
  have key : Wz * z = (X.M : ℤ) * orbAt D w T 2 + (td * Wz - X.W0.eval T)
      + (td * Wz - X.We.eval T) * e + (td * Wz - X.Wx.eval T) * x
      + (td * Wz - X.Wy.eval T) * y := by
    rw [← hw]; simp only [wnum]; rw [← hWz, ← htd]; ring
  have a0 := B.s0; have ae := B.se; have ax := B.sx; have ay := B.sy
  rw [← hWz, ← htd] at a0 ae ax ay
  have b0 : 0 ≤ td * Wz - X.W0.eval T := by linarith [le_abs_self (X.W0.eval T), abs_nonneg (X.W0.eval T)]
  have be : 0 ≤ td * Wz - X.We.eval T := by linarith [le_abs_self (X.We.eval T), abs_nonneg (X.We.eval T)]
  have bx : td * Wz ≤ 2 * (td * Wz - X.Wx.eval T) := by linarith [le_abs_self (X.Wx.eval T), abs_nonneg (X.Wx.eval T)]
  have bY : td * Wz ≤ 2 * (td * Wz - X.Wy.eval T) := by linarith [le_abs_self (X.Wy.eval T), abs_nonneg (X.Wy.eval T)]
  have he0 : (0 : ℤ) ≤ e := by positivity
  have hM : (1 : ℤ) ≤ X.M := by exact_mod_cast X.Mpos
  have hp2 := hpos 2
  have hMp : orbAt D w T 2 ≤ (X.M : ℤ) * orbAt D w T 2 := le_mul_of_one_le_left (by omega) hM
  have t1 : 0 ≤ (td * Wz - X.We.eval T) * e := mul_nonneg be he0
  have t2 : td * Wz * x ≤ 2 * ((td * Wz - X.Wx.eval T) * x) := by nlinarith
  have t3 : td * Wz * y ≤ 2 * ((td * Wz - X.Wy.eval T) * y) := by nlinarith
  have tW : 0 ≤ td * Wz := mul_nonneg (by linarith) hWzp.le
  have t2' : 0 ≤ (td * Wz - X.Wx.eval T) * x := mul_nonneg (by linarith) hx0
  have t3' : 0 ≤ (td * Wz - X.Wy.eval T) * y := mul_nonneg (by linarith) hy0
  have hWzz : orbAt D w T 2 ≤ Wz * z := by linarith
  have hz1 : 1 ≤ z := by
    by_contra hneg; push Not at hneg
    have : Wz * z ≤ Wz * 0 := mul_le_mul_of_nonneg_left (by omega) hWzp.le
    linarith
  have hMp0 : 0 ≤ (X.M : ℤ) * orbAt D w T 2 := by linarith
  have k1 : (td * Wz - X.Wx.eval T) * x ≤ Wz * z := by linarith
  have k2 : (td * Wz - X.Wy.eval T) * y ≤ Wz * z := by linarith
  have k3 : 4 * (Wz * x) ≤ td * (Wz * x) :=
    mul_le_mul_of_nonneg_right htd4 (mul_nonneg hWzp.le hx0)
  have k4 : 4 * (Wz * y) ≤ td * (Wz * y) :=
    mul_le_mul_of_nonneg_right htd4 (mul_nonneg hWzp.le hy0)
  have hxz : x ≤ z := by
    have h1 : Wz * (2 * x) ≤ Wz * z := by
      have : td * (Wz * x) = td * Wz * x := by ring
      linarith
    have := le_of_mul_le_mul_left h1 hWzp
    linarith
  have hyz : y ≤ z := by
    have h1 : Wz * (2 * y) ≤ Wz * z := by
      have : td * (Wz * y) = td * Wz * y := by ring
      linarith
    have := le_of_mul_le_mul_left h1 hWzp
    linarith
  refine ⟨hx0, hy0, hz1, hxz, hyz, ?_⟩
  have hC3 : (1 : ℤ) ≤ T ^ X.C3 := one_le_pow₀ (by omega)
  have hb : ∀ j, orbAt D w T j ≤ T ^ X.C3 * z := by
    intro j
    fin_cases j
    · show orbAt D w T 0 ≤ _
      rw [← hu]
      have u1 := B.u1
      have h1 : D.cX.eval T * x ≤ D.cX.eval T * z := mul_le_mul_of_nonneg_left hxz B.pX.le
      have h2 : D.α.eval T ≤ D.α.eval T * z := le_mul_of_one_le_right (hD.α_pos T).le hz1
      have h3 : (D.α.eval T + D.cX.eval T) * z ≤ T ^ X.C3 * z :=
        mul_le_mul_of_nonneg_right u1 (by omega)
      linarith
    · show orbAt D w T 1 ≤ _
      rw [← hv]
      have u2 := B.u2
      have h1 : D.cY.eval T * y ≤ D.cY.eval T * z := mul_le_mul_of_nonneg_left hyz B.pY.le
      have h2 : D.β.eval T ≤ D.β.eval T * z := le_mul_of_one_le_right (hD.β_pos T).le hz1
      have h3 : (D.β.eval T + D.cY.eval T) * z ≤ T ^ X.C3 * z :=
        mul_le_mul_of_nonneg_right u2 (by omega)
      linarith
    · show orbAt D w T 2 ≤ _
      have u3 := B.u3
      rw [← hWz] at u3
      have h3 : Wz * z ≤ T ^ X.C3 * z := mul_le_mul_of_nonneg_right u3 (by omega)
      linarith
  cases w with
  | nil =>
    simp only [List.length_nil, pow_zero]
    have : (1 : ℤ) * 1 ≤ T ^ X.C3 * z := mul_le_mul hC3 hz1 (by norm_num) (by omega)
    linarith
  | cons i w' =>
    have hmax := (hinv.2 i w' rfl).2.2
    have hk : T ≤ Ks (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T) (seedAt D T) := by
      rw [hKs]; exact B.Ks
    have hTn : T ^ (i :: w').length ≤ (Ks (D.K.eval T) (D.a.eval T) (D.b.eval T) (D.c.eval T)
        (seedAt D T)) ^ (i :: w').length := pow_le_pow_left₀ (by omega) hk _
    have hpi := hb i
    have : T ^ (i :: w').length ≤ orbAt D (i :: w') T i := hTn.trans hmax
    linarith

end

end SurfaceDigitLength
