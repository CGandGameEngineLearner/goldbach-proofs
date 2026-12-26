import Mathlib
import Conjectures.CenterManuscripts.SurfaceFilterProjection.AuxGrowth

namespace SFD
noncomputable section
open SFB SurfaceCore SurfaceDigitLength SurfaceFilterTrichotomy
open Polynomial
namespace Tilt
variable (R : Tilt)

-- As in SurfaceDigitLength.Glue2.mono_at, after replacing the first two
-- multipliers by the two unscaled orbit coordinates.
set_option maxHeartbeats 1200000 in
theorem mono_at {T : ℤ} {c r e : ℕ} {p q : Pt} {w : Word}
    (B : R.Large T) (B1 : R.Large (T+1)) (hred : Reduced w)
    (hp : (R.sys c r).link T e w p) (hq : (R.sys c r).link (T+1) e w q) : p 2 ≤ q 2 := by
  have hG := gh R.good T
  have hG' := gh R.good (T + 1)
  have hs : ∀ j, seedAt R.D T j ≤ seedAt R.D (T + 1) j := by
    intro j; rw [seedAt_val, seedAt_val]
    fin_cases j
    · exact B.base.mα
    · exact B.base.mβ
    · exact B.base.mγ
  have hND : R.D.K.eval T + Aerr (R.D.a.eval T) (R.D.b.eval T) (R.D.c.eval T) (seedAt R.D T) ≤
      R.D.K.eval (T + 1) - Aerr (R.D.a.eval (T + 1)) (R.D.b.eval (T + 1)) (R.D.c.eval (T + 1))
        (seedAt R.D (T + 1)) := by
    rw [Aerr_eq, Aerr_eq]; exact B.base.nd
  have MW := mono_word hG hG' hs hND w hred
  have hr : ∀ j, j ∈ w → (R.D.K.eval (T + 1) - AE R.D (T + 1)) * orbAt R.D w T j ≤
      (R.D.K.eval T + AE R.D T) * orbAt R.D w (T + 1) j := by
    intro j hj
    have := (MW j).2 hj
    rw [Aerr_eq, Aerr_eq] at this
    exact this
  have sv := seedAt_val (D := R.D) T
  have sv' := seedAt_val (D := R.D) (T + 1)

  let x := orbAt R.D w T 0
  let y := orbAt R.D w T 1
  let x' := orbAt R.D w (T+1) 0
  let y' := orbAt R.D w (T+1) 1
  have hxx : x ≤ x' := (MW 0).1
  have hyy : y ≤ y' := (MW 1).1
  have hxy : ∀ i, 1 ≤ orbAt R.D w T i := (forward_growth _ _ _ _ _ hG w hred).1
  have hx0 : 0 ≤ x := le_trans (by decide : (0:ℤ) ≤ 1) (hxy 0)
  have hy0 : 0 ≤ y := le_trans (by decide : (0:ℤ) ≤ 1) (hxy 1)
  have k := R.key hp
  have k' := R.key hq
  set Wz := R.Wz.eval T with hWz
  set Wz' := R.Wz.eval (T + 1) with hWz'
  have p0 : 0 < Wz := B.pZ
  have p1 : 0 < Wz' := B1.pZ
  have he0 : (0 : ℤ) ≤ e := by positivity
  -- pieces
  have fe := fb_mono B.fe p0 p1
  have fx := fb_mono B.fx p0 p1
  have fy := fb_mono B.fy p0 p1
  have ae : Wz' * (T ^ R.d * Wz - R.We.eval T) * e ≤
      Wz * ((T + 1) ^ R.d * Wz' - R.We.eval (T + 1)) * e := mul_le_mul_of_nonneg_right fe he0
  have sx1 := B1.sx
  have sy1 := B1.sy
  have nx1 : 0 ≤ (T + 1) ^ R.d * Wz' - R.gx.eval (T + 1) := by
    linarith [le_abs_self (R.gx.eval (T + 1)), abs_nonneg (R.gx.eval (T + 1))]
  have ny1 : 0 ≤ (T + 1) ^ R.d * Wz' - R.gy.eval (T + 1) := by
    linarith [le_abs_self (R.gy.eval (T + 1)), abs_nonneg (R.gy.eval (T + 1))]
  have ax : Wz' * (T ^ R.d * Wz - R.gx.eval T) * x ≤
      Wz * ((T + 1) ^ R.d * Wz' - R.gx.eval (T + 1)) * x' := by
    have h1 := mul_le_mul_of_nonneg_right fx hx0
    have h2 : Wz * ((T + 1) ^ R.d * Wz' - R.gx.eval (T + 1)) * x ≤
        Wz * ((T + 1) ^ R.d * Wz' - R.gx.eval (T + 1)) * x' :=
      mul_le_mul_of_nonneg_left hxx (mul_nonneg p0.le nx1)
    linarith
  have ay : Wz' * (T ^ R.d * Wz - R.gy.eval T) * y ≤
      Wz * ((T + 1) ^ R.d * Wz' - R.gy.eval (T + 1)) * y' := by
    have h1 := mul_le_mul_of_nonneg_right fy hy0
    have h2 : Wz * ((T + 1) ^ R.d * Wz' - R.gy.eval (T + 1)) * y ≤
        Wz * ((T + 1) ^ R.d * Wz' - R.gy.eval (T + 1)) * y' :=
      mul_le_mul_of_nonneg_left hyy (mul_nonneg p0.le ny1)
    linarith
  have a0 : Wz' * ((R.M : ℤ) * orbAt R.D w T 2 + (T ^ R.d * Wz - R.V0.eval T)) ≤
      Wz * ((R.M : ℤ) * orbAt R.D w (T + 1) 2 + ((T + 1) ^ R.d * Wz' - R.V0.eval (T + 1))) := by
    have hM : (0 : ℤ) ≤ R.M := by positivity
    by_cases h2 : (2 : Fin 3) ∈ w
    · have hk : KS R.D T ≤ orbAt R.D w T 2 := by
        have := act_mem_ge (gh R.good T) w hred 2 h2
        rwa [Ks_eq] at this
      have hR := B.rZ
      simp only [RatioC, eval_zero, zero_mul, sub_zero, abs_zero, mul_zero] at hR
      have := ratio_step (o := 0) (o' := 0) (hr 2 h2) hk p0.le (den_pos R.good T) hR.1
        (by simpa using hR.2)
      simp only [sub_zero] at this
      have f0 := fb_mono B.f0 p0 p1
      have : Wz' * ((R.M : ℤ) * orbAt R.D w T 2) ≤ Wz * ((R.M : ℤ) * orbAt R.D w (T + 1) 2) := by
        have := mul_le_mul_of_nonneg_left this hM
        linarith
      linarith
    · have q1 : orbAt R.D w T 2 = (R.D.γ + R.D.S).eval T := by
        unfold orbAt; rw [act_not_mem w 2 h2, sv]; simp
      have q2 : orbAt R.D w (T + 1) 2 = (R.D.γ + R.D.S).eval (T + 1) := by
        unfold orbAt; rw [act_not_mem w 2 h2, sv']; simp
      have fg := fb_mono B.fg p0 p1
      have g1 : R.Vg.eval T = R.V0.eval T - (R.M : ℤ) * (R.D.γ + R.D.S).eval T := by
        simp [Vg]
      have g2 : R.Vg.eval (T + 1) = R.V0.eval (T + 1) - (R.M : ℤ) * (R.D.γ + R.D.S).eval (T + 1) := by
        simp [Vg]
      rw [q1, q2]
      rw [g1, g2] at fg
      linarith
  have hfin : Wz' * (Wz * p 2) ≤ Wz * (Wz' * q 2) := by
    rw [k, k']
    unfold x x' at ax
    unfold y y' at ay
    linarith only [a0,ae,ax,ay]
  have h3 : (Wz * Wz') * p 2 ≤ (Wz * Wz') * q 2 := by linarith
  exact le_of_mul_le_mul_left h3 (mul_pos p0 p1)


end Tilt

end
end SFD
