import Mathlib
open WeierstrassCurve.Affine.Point

theorem Conjectures.CenterManuscripts.MazurFourSquare : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ f : (ZMod 4 × ZMod 4) →+ E.toAffine.Point, ¬ Function.Injective f) := by
  classical
  intro E _ f hf
  -- Every nonzero double has abscissa at least that of every nonzero
  -- rational two-torsion point, by completing a square.
  have compare (P Q : E.toAffine.Point) (hne : P+P ≠ 0) (hq : Q ≠ 0) (ht : Q+Q = 0) :
      Q.xRep 0 ≤ (P+P).xRep 0 := by
    cases Q with
    | zero => exact (hq rfl).elim
    | some z w hw =>
      have root := isRoot_twoTorsionPolynomial_of_add_self hw ht
      rw [Polynomial.IsRoot.def,WeierstrassCurve.eval_toPoly_twoTorsionPolynomial] at root
      cases P with
      | zero => exact (hne (zero_add _)).elim
      | some x y h =>
        have ne : y ≠ E.toAffine.negY x y := fun h' => hne (add_self_of_Y_eq h')
        rw [xRep_add_self_of_Y_ne h ne]
        have pos := lt_of_le_of_ne (sq_nonneg (2*y+E.a₁*x+E.a₃))
          (by rw [← WeierstrassCurve.Affine.den_duplication_eq h.1]
              exact Ne.symm ((WeierstrassCurve.Affine.den_duplication_eq_zero_iff h.1).not.mpr ne))
        rw [← WeierstrassCurve.Affine.den_duplication_eq h.1] at pos
        change z ≤ (x^4 - E.b₄*x^2 - 2*E.b₆*x - E.b₈) /
          (4*x^3 + E.b₂*x^2 + 2*E.b₄*x + E.b₆)
        apply (le_div_iff₀ pos).mpr
        have sq : (x^4 - E.b₄*x^2 - 2*E.b₆*x - E.b₈) -
            z*(4*x^3 + E.b₂*x^2 + 2*E.b₄*x + E.b₆) =
            (x^2-2*z*x-2*z^2-(E.b₂*z+E.b₄)/2)^2 := by
          change 4*z^3 + E.b₂*z^2 + 2*E.b₄*z + E.b₆ = 0 at root
          linear_combination (-2*x-z-E.b₂/4)*root - (1/4)*E.b_relation
        exact sub_nonneg.mp (sq.symm ▸ sq_nonneg _)
  let a : ZMod 4 × ZMod 4 := (1,0)
  let b : ZMod 4 × ZMod 4 := (0,1)
  have ha : f a + f a ≠ 0 := by
    rw [← map_add,← f.map_zero]
    exact fun h => (show a+a ≠ 0 by decide) (hf h)
  have hb : f b + f b ≠ 0 := by
    rw [← map_add,← f.map_zero]
    exact fun h => (show b+b ≠ 0 by decide) (hf h)
  have ta : (f a + f a) + (f a + f a) = 0 := by
    rw [← map_add,← map_add,show a+a+(a+a)=0 by decide,f.map_zero]
  have tb : (f b + f b) + (f b + f b) = 0 := by
    rw [← map_add,← map_add,show b+b+(b+b)=0 by decide,f.map_zero]
  have eq : (f a + f a).xRep = (f b + f b).xRep := by
    funext i
    fin_cases i
    · exact le_antisymm (compare (f b) _ hb ha ta) (compare (f a) _ ha hb tb)
    · generalize f a + f a = P at ha ⊢
      generalize f b + f b = Q at hb ⊢
      cases P <;> cases Q <;> first | rfl | contradiction
  rcases eq_or_eq_neg_of_xRep_eq_xRep eq with h|h
  · rw [← map_add,← map_add] at h
    exact (show a+a ≠ b+b by decide) (hf h)
  · rw [← map_add,← map_add,← map_neg] at h
    exact (show a+a ≠ -(b+b) by decide) (hf h)
