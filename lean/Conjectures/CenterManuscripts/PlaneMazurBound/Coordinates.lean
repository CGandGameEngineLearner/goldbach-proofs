import Mathlib
import Conjectures.CenterManuscripts.PlaneCubicCompactQuery.MzVC

/- Short Weierstrass coordinate formulas adapted from carl-joseph-lee,
   MazurFivePotentialGood, e2309f062af9703089a76d089c8a7fc0e8cbc40e,
   Goldbach proof library under Apache 2.0. The equivalence for a change
   of variables is shared with PlaneCubicCompactQuery via MzVC. -/
namespace FiveOrbit
open WeierstrassCurve WeierstrassCurve.Affine
open scoped Classical
noncomputable section

def cubic {K : Type} [CommRing K] (a b u : K) := u ^ 3 + a * u + b

section Curve
variable {K : Type} [Field K] [DecidableEq K] {W : WeierstrassCurve K}

def X : W.toAffine.Point → K
  | .zero => 0
  | .some x _ _ => x
def Y : W.toAffine.Point → K
  | .zero => 0
  | .some _ y _ => y

omit [DecidableEq K] in
lemma apart {P Q : W.toAffine.Point} (p : P ≠ 0) (q : Q ≠ 0) (h : P ≠ Q) (k : P ≠ -Q) :
    X P ≠ X Q := by
  cases P with
  | zero => exact (p rfl).elim
  | some x y e =>
    cases Q with
    | zero => exact (q rfl).elim
    | some u v f =>
      intro a
      change x = u at a
      subst u
      rcases Y_eq_of_X_eq e.1 f.1 rfl with g | g
      · subst y
        exact h rfl
      · subst y
        exact k rfl

variable [W.IsShortNF]

omit [DecidableEq K] in
lemma curve {P : W.toAffine.Point} (h : P ≠ 0) : Y P ^ 2 = cubic W.a₄ W.a₆ (X P) := by
  cases P with
  | zero => exact (h rfl).elim
  | some x y e =>
    have eqn := (equation_iff _ _).mp e.1
    simpa [X,Y,cubic,toAffine,a₁_of_isShortNF,a₂_of_isShortNF,a₃_of_isShortNF] using eqn

lemma chord {P Q : W.toAffine.Point} (p : P ≠ 0) (q : Q ≠ 0) (h : X P ≠ X Q) :
    (Y P - Y Q)^2 = (X P - X Q)^2 * (X (P + Q) + X P + X Q) := by
  cases P with
  | zero => exact (p rfl).elim
  | some x y e =>
    cases Q with
    | zero => exact (q rfl).elim
    | some u v f =>
      change x ≠ u at h
      rw [Point.add_some (fun z => h z.1)]
      simp only [X,Y,addX,slope_of_X_ne h,toAffine,a₁_of_isShortNF,a₂_of_isShortNF]
      have h' := sub_ne_zero.mpr h
      field_simp
      ring

lemma tangent {P : W.toAffine.Point} (p : P ≠ 0) (q : 2 • P ≠ 0) :
    (3 * X P ^ 2 + W.a₄)^2 = 4 * cubic W.a₄ W.a₆ (X P) * (X (2 • P) + 2 * X P) := by
  rw [← curve p,two_smul]
  rw [two_smul] at q
  cases P with
  | zero => exact (p rfl).elim
  | some x y e =>
    have h : y ≠ W.toAffine.negY x y := fun a => q (Point.add_of_Y_eq rfl a)
    rw [Point.add_some (fun z => h z.2)]
    simp only [X,Y,addX,slope_of_Y_ne rfl h,negY,toAffine,a₁_of_isShortNF,
      a₂_of_isShortNF,a₃_of_isShortNF,zero_mul,sub_zero,add_zero]
    simp only [negY,toAffine,a₁_of_isShortNF,a₃_of_isShortNF,zero_mul,sub_zero] at h
    have h' := sub_ne_zero.mpr h
    rw [show (4 : K) * y ^ 2 = (y - -y)^2 by ring]
    generalize y - -y = d at h' ⊢
    field_simp
    ring


lemma both {P Q : W.toAffine.Point} (p : P ≠ 0) (q : Q ≠ 0) (h : X P ≠ X Q) :
    (Y P + Y Q)^2 = (X P - X Q)^2 * (X (P - Q) + X P + X Q) := by
  have hn : X (-Q) = X Q ∧ Y (-Q) = -Y Q := by
    cases Q with
    | zero => exact (q rfl).elim
    | some x y e =>
      simp [Point.neg_some,X,Y,negY,toAffine]
  simpa only [hn.1,hn.2,neg_neg,sub_eq_add_neg] using
    chord p (neg_ne_zero.mpr q) (by rwa [hn.1])

lemma pairSum {P Q : W.toAffine.Point} (p : P ≠ 0) (q : Q ≠ 0) (h : X P ≠ X Q) :
    2 * (cubic W.a₄ W.a₆ (X P) + cubic W.a₄ W.a₆ (X Q)) =
    (X P - X Q)^2 * ((X (P + Q) + X P + X Q) + (X (P - Q) + X P + X Q)) := by
  rw [mul_add ((X P - X Q)^2),← chord p q h,← both p q h,← curve p,← curve q]
  ring

end Curve
end
end FiveOrbit
