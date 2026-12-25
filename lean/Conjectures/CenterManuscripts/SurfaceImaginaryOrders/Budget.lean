import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryOrders.Construct

/-!
Degree budget: all coefficients of the third coordinate identity have degree bounded by a
quantity independent of `K`; raising `K` gives `Budget`.
-/

namespace SIO

open SurfaceCore SurfaceDigitLength Polynomial

variable {D : Data}

/-- A bound for the degrees of the identity coefficients. -/
noncomputable def bnd (D : Data) (X : Aux D) : ℕ :=
  4 * (D.cX.natDegree + D.cY.natDegree + X.W0.natDegree + X.We.natDegree + X.Wx.natDegree
    + X.Wy.natDegree + X.Wz.natDegree + D.α.natDegree + D.β.natDegree + X.d)

lemma nd_mul (p q : Polynomial ℤ) : (p * q).natDegree ≤ p.natDegree + q.natDegree :=
  natDegree_mul_le
lemma nd_add (p q : Polynomial ℤ) : (p + q).natDegree ≤ p.natDegree + q.natDegree :=
  (natDegree_add_le p q).trans (max_le (by omega) (by omega))
lemma nd_sub (p q : Polynomial ℤ) : (p - q).natDegree ≤ p.natDegree + q.natDegree :=
  (natDegree_sub_le p q).trans (max_le (by omega) (by omega))
lemma nd_Xp (d : ℕ) : (Polynomial.X ^ d : Polynomial ℤ).natDegree ≤ d := natDegree_X_pow_le d

lemma budget_of (X : Aux D) (h : bnd D X + 1 < D.K.natDegree) : Budget D X := by
  unfold bnd at h
  have hC : (Polynomial.C (X.M : ℤ)).natDegree = 0 := natDegree_C _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold pc1
    have := nd_mul D.cY (X.Wz * Polynomial.X ^ X.d - X.Wx)
    have := nd_sub (X.Wz * Polynomial.X ^ X.d) X.Wx
    have := nd_mul X.Wz (Polynomial.X ^ X.d)
    have := nd_Xp X.d
    omega
  · unfold pc2
    have := nd_mul D.cX (X.Wz * Polynomial.X ^ X.d - X.Wy)
    have := nd_sub (X.Wz * Polynomial.X ^ X.d) X.Wy
    have := nd_mul X.Wz (Polynomial.X ^ X.d)
    have := nd_Xp X.d
    omega
  · unfold pc3
    have := nd_mul (Polynomial.C (X.M : ℤ) * D.cX) D.cY
    have := nd_mul (Polynomial.C (X.M : ℤ)) D.cX
    omega
  · unfold pc4a
    have := nd_add (-(D.cX * D.cY * X.W0) + D.cY * X.Wx * D.α + D.cX * X.Wy * D.β)
      (X.Wz * Polynomial.X ^ X.d * (D.cX * D.cY - D.cY * D.α - D.cX * D.β))
    have := nd_add (-(D.cX * D.cY * X.W0) + D.cY * X.Wx * D.α) (D.cX * X.Wy * D.β)
    have := nd_add (-(D.cX * D.cY * X.W0)) (D.cY * X.Wx * D.α)
    have e1 : (-(D.cX * D.cY * X.W0)).natDegree = (D.cX * D.cY * X.W0).natDegree := natDegree_neg _
    have := nd_mul (D.cX * D.cY) X.W0
    have := nd_mul D.cX D.cY
    have := nd_mul (D.cY * X.Wx) D.α
    have := nd_mul D.cY X.Wx
    have := nd_mul (D.cX * X.Wy) D.β
    have := nd_mul D.cX X.Wy
    have := nd_mul (X.Wz * Polynomial.X ^ X.d) (D.cX * D.cY - D.cY * D.α - D.cX * D.β)
    have := nd_mul X.Wz (Polynomial.X ^ X.d)
    have := nd_Xp X.d
    have := nd_sub (D.cX * D.cY - D.cY * D.α) (D.cX * D.β)
    have := nd_sub (D.cX * D.cY) (D.cY * D.α)
    have := nd_mul D.cY D.α
    have := nd_mul D.cX D.β
    omega
  · unfold pc4b
    have := nd_add (-(D.cX * D.cY * X.We)) (X.Wz * Polynomial.X ^ X.d * (D.cX * D.cY))
    have e1 : (-(D.cX * D.cY * X.We)).natDegree = (D.cX * D.cY * X.We).natDegree := natDegree_neg _
    have := nd_mul (D.cX * D.cY) X.We
    have := nd_mul D.cX D.cY
    have := nd_mul (X.Wz * Polynomial.X ^ X.d) (D.cX * D.cY)
    have := nd_mul X.Wz (Polynomial.X ^ X.d)
    have := nd_Xp X.d
    omega

/-- The full core for one r.e. set: data, integral forms, lift data, compatibility, budget. -/
theorem core_exists (W : ℕ → Prop) (hW : REPred W) :
    ∃ (D : Data) (X : Aux D) (L : LiftHyp D), D.Good W ∧ Compat D X L ∧ Budget D X := by
  obtain ⟨G, h⟩ := exists_cfg W hW
  set N := bnd G.data (auxOf h) + G.K.natDegree + 1 with hN
  have hN2 : G.K.natDegree < 2 * N := by omega
  have h' := raiseK_ok h N hN2
  refine ⟨(raiseK G N).data, auxOf h', Cfg.liftHyp h', Cfg.good h', compat_of h', ?_⟩
  apply budget_of
  have e1 : bnd (raiseK G N).data (auxOf h') = bnd G.data (auxOf h) := rfl
  have e2 : (raiseK G N).data.K.natDegree = 2 * G.S.natDegree + 2 * N := raiseK_deg h N hN2
  rw [e1, e2]; omega

end SIO
