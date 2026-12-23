import Conjectures.Bsd.ClosureEcExistence.EcCoin

-- Adapted from OpenAI math, Apache-2.0, commit 25d68c071b4859f800ddbe07a3d51f37830104d2.
-- EC/Height blob 116285b3fdfe48bfe5aa105271a56c97a31b60d3; all original declarations retained.
noncomputable section

namespace OAI.NumberTheory.RankCircuits.EC.Base

variable (E : Base)

lemma height_nonneg (P) : 0 ≤ E.height P := sq_nonneg _

lemma height_quad : Quadratic E.height := by
  intro P Q
  simp only [height,map_add,map_sub]
  exact parallelogram_law_with_norm ℝ (E.vec P) (E.vec Q)

@[simp] lemma height_zero : E.height 0 = 0 := E.height_quad.zero

@[simp] lemma height_neg (P) : E.height (-P) = E.height P := E.height_quad.neg _

lemma height_nsmul (n : ℕ) (P) : E.height (n • P) = n^2 * E.height P := E.height_quad.nsmul ..

lemma height_zsmul (n : ℤ) (P) : E.height (n • P) = n^2 * E.height P := E.height_quad.zsmul ..

lemma height_tors {P} (hp : IsOfFinAddOrder P) : E.height P = 0 := E.height_quad.tors hp

lemma height_add_tors (P) {Q} (hq : IsOfFinAddOrder Q) : E.height (P+Q) = E.height P :=
  E.height_quad.add_tors _ hq

lemma height_add_le (P Q) : E.height (P+Q) ≤ 2 * (E.height P + E.height Q) := by
  linarith only [E.height_quad P Q,E.height_nonneg (P-Q)]

lemma height_sub_le (P Q) : E.height (P-Q) ≤ 2 * (E.height P + E.height Q) := by
  linarith only [E.height_quad P Q,E.height_nonneg (P+Q)]

variable {n : ℕ} [NeZero n] {P : Pt}

lemma height_auto (g) (hp : P ∈ E.level n) :
    E.height (E.auto g P) = E.height P := by rw [height,height,E.vec_auto g hp]

lemma logN_inf (g) (hp : P ∈ E.level n) :
    E.logN (.inf g) P = E.height P := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (n : ℝ) ≠ 0 by exact_mod_cast NeZero.ne n))
  rw [←E.logN_nsmul, ←E.height_nsmul]
  exact E.arch_seed _ _ hp

lemma logN_fin {p : Nat.Primes} (e : ℂ ≃+* Cp p) (hp : P ∈ E.level n) :
    E.logN (.fin e) P = 0 := by
  apply mul_left_cancel₀ (pow_ne_zero 2 (show (n : ℝ) ≠ 0 by exact_mod_cast NeZero.ne n))
  rw [←E.logN_nsmul, mul_zero]
  exact E.fin_seed _ _ hp

lemma logN_level (w : World) (hp : P ∈ E.level n) :
    Real.exp (E.logN w P) = w.loss (Real.exp (E.height P)) := by
  cases w with
  | inf => rw [E.logN_inf _ hp,World.loss_inf]
  | fin => rw [E.logN_fin _ hp,World.loss_fin,Real.exp_zero]

end OAI.NumberTheory.RankCircuits.EC.Base
