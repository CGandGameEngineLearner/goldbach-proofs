import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.BigEv
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.Sound2
import Conjectures.CenterManuscripts.SurfaceDigitLength.SurfaceCore.Final

/-!
The construction with a raised degree of `K` (the manuscript allows increasing the degree
of `K`): `K` only enters `cong_K`, `gap_K`, `K_monic`, `growth`, and the affine map does not
involve it. Explicit integral forms `Aux`, compatibility with `liftHyp`, the degree budget.
-/

namespace SIO

open SurfaceCore SurfaceDigitLength Polynomial

noncomputable section

/-- The configuration with `K` replaced by `K + S^2 X^(2N)`. -/
def raiseK (G : Cfg) (N : ℕ) : Cfg := { G with K := G.K + G.S ^ 2 * Polynomial.X ^ (2 * N) }

lemma raiseK_deg {G : Cfg} {W : ℕ → Prop} (h : G.Ok W) (N : ℕ) (hN : G.K.natDegree < 2 * N) :
    (G.K + G.S ^ 2 * Polynomial.X ^ (2 * N)).natDegree = 2 * G.S.natDegree + 2 * N := by
  have hSm : G.S.Monic := h.F_monic.pow _
  have hm : (G.S ^ 2 * Polynomial.X ^ (2 * N)).Monic := (hSm.pow 2).mul (monic_X_pow _)
  have hd : (G.S ^ 2 * Polynomial.X ^ (2 * N)).natDegree = 2 * G.S.natDegree + 2 * N := by
    rw [(hSm.pow 2).natDegree_mul (monic_X_pow _), natDegree_pow, natDegree_X_pow]
  rw [natDegree_add_eq_right_of_natDegree_lt (by rw [hd]; omega), hd]

lemma raiseK_ok {G : Cfg} {W : ℕ → Prop} (h : G.Ok W) (N : ℕ) (hN : G.K.natDegree < 2 * N) :
    (raiseK G N).Ok W := by
  have hSm : G.S.Monic := h.F_monic.pow _
  have hm : (G.S ^ 2 * Polynomial.X ^ (2 * N)).Monic := (hSm.pow 2).mul (monic_X_pow _)
  have hdeg := raiseK_deg h N hN
  refine { h with cong_K := ?_, gap_K := ?_, K_monic := ?_, growth := ?_ }
  · show G.S ^ 2 ∣ G.K + G.S ^ 2 * Polynomial.X ^ (2 * N) - 1
    have e : G.K + G.S ^ 2 * Polynomial.X ^ (2 * N) - 1 = (G.K - 1) + G.S ^ 2 * Polynomial.X ^ (2 * N) := by
      ring
    rw [e]; exact dvd_add h.cong_K (dvd_mul_right _ _)
  · show G.sdeg + G.c.natDegree < (G.K + G.S ^ 2 * Polynomial.X ^ (2 * N)).natDegree
    rw [hdeg]; have := h.gap_K; omega
  · show (G.K + G.S ^ 2 * Polynomial.X ^ (2 * N)).Monic
    refine hm.add_of_right (degree_lt_degree ?_)
    have hd : (G.S ^ 2 * Polynomial.X ^ (2 * N)).natDegree = 2 * G.S.natDegree + 2 * N := by
      rw [(hSm.pow 2).natDegree_mul (monic_X_pow _), natDegree_pow, natDegree_X_pow]
    rw [hd]; omega
  · intro t
    show 6 + |G.a.eval t| + |G.b.eval t| + |G.c.eval t|
      + 2 * (G.α.eval t + G.β.eval t + G.γ.eval t + G.S.eval t)
      < (G.K + G.S ^ 2 * Polynomial.X ^ (2 * N)).eval t
    have h1 := h.growth t
    have h2 : 0 ≤ G.S.eval t ^ 2 * t ^ (2 * N) :=
      mul_nonneg (sq_nonneg _) (by rw [pow_mul]; exact pow_nonneg (sq_nonneg t) N)
    simp only [eval_add, eval_mul, eval_pow, eval_X]
    linarith

/-- Explicit integral forms of the affine coefficients. -/
def auxOf {G : Cfg} {W : ℕ → Prop} (h : G.Ok W) : Aux G.data where
  M := G.M
  Mpos := Nat.mul_pos h.cst_pos (Nat.mul_pos (by norm_num) h.e2_pos)
  W0 := G.wt0
  We := G.wte
  Wx := G.wtx
  Wy := G.wty
  Wz := G.wtz
  h0 := by
    show Cfg.toQ G.wt0 = (G.M : ℚ[X]) * (C (1 / (G.M : ℚ)) * Cfg.toQ G.wt0)
    rw [← mul_assoc, Cfg.lift_scale h, one_mul]
  he := by
    show Cfg.toQ G.wte = (G.M : ℚ[X]) * (C (1 / (G.M : ℚ)) * Cfg.toQ G.wte)
    rw [← mul_assoc, Cfg.lift_scale h, one_mul]
  hx := by
    show Cfg.toQ G.wtx = (G.M : ℚ[X]) * (C (1 / (G.M : ℚ)) * Cfg.toQ G.wtx)
    rw [← mul_assoc, Cfg.lift_scale h, one_mul]
  hy := by
    show Cfg.toQ G.wty = (G.M : ℚ[X]) * (C (1 / (G.M : ℚ)) * Cfg.toQ G.wty)
    rw [← mul_assoc, Cfg.lift_scale h, one_mul]
  hz := by
    show Cfg.toQ G.wtz = (G.M : ℚ[X]) * (C (1 / (G.M : ℚ)) * Cfg.toQ G.wtz)
    rw [← mul_assoc, Cfg.lift_scale h, one_mul]
  d0 := ⟨G.g0 - C (G.M : ℤ), by
    show G.Mz * G.γ + G.S * G.g0 - (G.M : ℤ[X]) * (G.γ + G.S) = G.S * (G.g0 - C (G.M : ℤ))
    simp only [Cfg.Mz, ← Polynomial.C_eq_natCast]; push_cast; ring⟩
  de := ⟨G.ge, rfl⟩
  dx := ⟨G.F ^ G.k * G.gx, by show G.S * G.F ^ G.k * G.gx = G.S * (G.F ^ G.k * G.gx); ring⟩
  dy := ⟨G.F ^ (G.k + 1) * G.gy, by
    show G.S * G.F ^ (G.k + 1) * G.gy = G.S * (G.F ^ (G.k + 1) * G.gy); ring⟩
  dz := ⟨G.H, rfl⟩

lemma compat_of {G : Cfg} {W : ℕ → Prop} (h : G.Ok W) : Compat G.data (auxOf h) (Cfg.liftHyp h) where
  M_eq := rfl
  W0_eq := rfl
  We_eq := rfl
  Wx_eq := rfl
  Wy_eq := rfl
  Wz_eq := rfl

end

end SIO
