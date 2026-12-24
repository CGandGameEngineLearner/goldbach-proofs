import Mathlib
open WeierstrassCurve WeierstrassCurve.Affine

private def flexQ (b c d x : ℚ) : Prop :=
  ∃ y l : ℚ, y^2 = x^3+b*x^2+c*x+d ∧ 2*y*l = 3*x^2+2*b*x+c ∧ l^2 = 3*x+b

private lemma orderedFlex {b c d x z : ℚ} (hx : flexQ b c d x) (hz : flexQ b c d z)
    (lt : x < z) : False := by
  obtain ⟨y,l,h₁,h₂,h₃⟩ := hx
  obtain ⟨v,k,g₁,g₂,g₃⟩ := hz
  let u := z-x
  have hu : 0 < u := sub_pos.mpr lt
  have a : k^2 = l^2 + 3*u := by
    unfold u
    linear_combination g₃ - h₃
  have t : 2*v*k = 2*l*(y+u*l)+3*u^2 := by
    unfold u
    linear_combination g₂ - h₂ - 2*(z-x)*h₃
  have s : v^2 = (y+u*l)^2+u^3 := by
    unfold u
    linear_combination g₁ - h₁ - (z-x)*h₂ - (z-x)^2*h₃
  have he : 0 = u*(3*(2*y+u*l)^2 + u^2*l^2 + 3*u^3) := by
    calc
      0 = 4*v^2*k^2 - (2*v*k)^2 := by ring
      _ = _ := by rw [a,t,s]; ring
  exact (ne_of_gt (show 0 < u*(3*(2*y+u*l)^2 + u^2*l^2 + 3*u^3) by positivity)) he.symm

private lemma flexAt {E : WeierstrassCurve ℚ} [E.IsElliptic] {x y : ℚ}
    (h : E.toAffine.Nonsingular x y)
    (ht : 3 • Point.some x y h = 0) :
    flexQ (E.a₂ + E.a₁^2/4) (E.a₄ + E.a₁*E.a₃/2) (E.a₆ + E.a₃^2/4) x := by
  rw [three_nsmul, ← add_assoc] at ht
  have hd := eq_neg_of_add_eq_zero_left ht
  have hy : y ≠ E.toAffine.negY x y := by
    intro he
    rw [Point.add_of_Y_eq rfl he, zero_add] at ht
    exact Point.some_ne_zero h ht
  rw [Point.add_of_Y_ne hy, Point.neg_some] at hd
  have hX := (Point.some.inj hd).1
  let l := E.toAffine.slope x x y y
  have hl : l * (y-E.toAffine.negY x y) = 3*x^2+2*E.a₂*x+E.a₄-E.a₁*y := by
    unfold l
    rw [slope_of_Y_ne rfl hy, div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
  unfold negY at hl
  change E.toAffine.addX x x l = x at hX
  unfold addX at hX
  refine ⟨y+(E.a₁*x+E.a₃)/2, l+E.a₁/2, ?_, ?_, ?_⟩
  · have he := (equation_iff _ _).mp h.1
    linear_combination he
  · linear_combination hl
  · linear_combination hX

private theorem flexPair {E : WeierstrassCurve ℚ} [E.IsElliptic] (P Q : E.toAffine.Point)
    (hp : P ≠ 0) (hq : Q ≠ 0) (ht : 3 • P = 0) (hu : 3 • Q = 0) :
    P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (hp rfl).elim
  | some x y h =>
    cases Q with
    | zero => exact (hq rfl).elim
    | some z v g =>
      have hx := flexAt h ht
      have hz := flexAt g hu
      have he : x = z := le_antisymm (not_lt.mp (orderedFlex hz hx)) (not_lt.mp (orderedFlex hx hz))
      subst z
      rcases Y_eq_of_X_eq h.1 g.1 rfl with ee|ee
      · left
        subst y
        rfl
      · right
        rw [Point.neg_some, Point.some.injEq]
        exact ⟨rfl, ee⟩

theorem Conjectures.CenterManuscripts.MazurThreeSquare : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ f : (ZMod 3 × ZMod 3) →+ E.toAffine.Point, ¬ Function.Injective f) := by
  intro E _ f hf
  let a : ZMod 3 × ZMod 3 := (1,0)
  let b : ZMod 3 × ZMod 3 := (0,1)
  have ha : f a ≠ 0 := fun h => (show a ≠ 0 by unfold a; decide) (hf (h.trans (map_zero f).symm))
  have hb : f b ≠ 0 := fun h => (show b ≠ 0 by unfold b; decide) (hf (h.trans (map_zero f).symm))
  have h3a : 3 • f a = 0 := by
    rw [← map_nsmul, show 3 • a = 0 by unfold a; decide, map_zero]
  have h3b : 3 • f b = 0 := by
    rw [← map_nsmul, show 3 • b = 0 by unfold b; decide, map_zero]
  rcases flexPair (f a) (f b) ha hb h3a h3b with h|h
  · exact (show a ≠ b by unfold a b; decide) (hf h)
  · rw [← map_neg] at h
    exact (show a ≠ -b by unfold a b; decide) (hf h)
