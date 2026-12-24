import Mathlib

/- Source: Taoyu Zhu, Hilbert's Tenth Problem in Two Variables over
   the Rationals, §5 (v7.2, 6a1c1f1dbf), MazurDivisionRoot.
   We work over ℚ and use Mathlib's affine group law and the odd recursion
   for preΨ'. Subtract the tangent slope m from the next secant slopes.
   This reduces the two comparisons of abscissas to identities of degree
   two and four in the new slope differences. -/

namespace RationalOddRoot
open Polynomial WeierstrassCurve WeierstrassCurve.Affine

variable (E : WeierstrassCurve ℚ)

private theorem cubic (x : ℚ) :
    4 * eval x E.Ψ₃ =
      (12*x + E.b₂) * eval x E.Ψ₂Sq - (6*x^2 + E.b₂*x + E.b₄)^2 := by
  norm_num [Ψ₃, Ψ₂Sq]
  linear_combination E.b_relation

private theorem quartic (x : ℚ) :
    eval x E.preΨ₄ =
      (6*x^2 + E.b₂*x + E.b₄) * eval x E.Ψ₃ - (eval x E.Ψ₂Sq)^2 := by
  norm_num [preΨ₄, Ψ₃, Ψ₂Sq]
  linear_combination x^2 * E.b_relation

private theorem div5 :
    E.preΨ' 5 = E.preΨ₄ * E.Ψ₂Sq ^ 2 - E.Ψ₃ ^ 3 := by
  simpa [preΨ'_four,preΨ'_one,preΨ'_two,preΨ'_three] using E.preΨ'_odd 0

private theorem div7 :
    E.preΨ' 7 = E.preΨ' 5 * E.Ψ₃ ^ 3 - E.preΨ₄ ^ 3 * E.Ψ₂Sq ^ 2 := by
  simpa [preΨ'_four,preΨ'_one,preΨ'_two,preΨ'_three] using E.preΨ'_odd 1

private theorem initial (x y m : ℚ)
    (h : E.toAffine.Equation x y)
    (hm : m * (y - E.toAffine.negY x y) =
      3*x^2 + 2*E.a₂*x + E.a₄ - E.a₁*y) :
    let u := y - E.toAffine.negY x y
    let k := 2*m + E.a₁
    let d := x - E.toAffine.addX x x m
    eval x E.Ψ₂Sq = u^2 ∧ eval x E.Ψ₃ = d*u^2 ∧
      eval x E.preΨ₄ = (k*d-u)*u^3 := by
  intro u k d
  have hQ : eval x E.Ψ₂Sq = u^2 := by
    rw [equation_iff] at h
    simp only [u, Ψ₂Sq, b₂, b₄, b₆, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X, negY]
    linear_combination -4 * h
  have hB : 6*x^2 + E.b₂*x + E.b₄ = k*u := by
    simp only [u,k,b₂,b₄,negY] at hm ⊢
    linear_combination -2 * hm
  have hD : 12*x + E.b₂ = 4*d + k^2 := by
    simp only [b₂,d,k,addX]
    ring
  have h3 := cubic E x
  rw [hD,hQ,hB] at h3
  have hC : eval x E.Ψ₃ = d*u^2 := by
    linear_combination h3 / 4
  refine ⟨hQ,hC,?_⟩
  rw [quartic,hB,hC,hQ]
  ring

private theorem formulas (x u d k l t : ℚ)
    (h2 : eval x E.Ψ₂Sq = u^2) (h3 : eval x E.Ψ₃ = d*u^2)
    (h4 : eval x E.preΨ₄ = (k*d-u)*u^3)
    (ht : t = k + l) (hu : u = d*t) :
    eval x (E.preΨ' 5) = -(d^2 * u^6) * (l*t+d) ∧
    eval x (E.preΨ' 7) = d^4 * u^12 * (l^3*t-d*l*t-d^2) := by
  have hh : k*d - u = -d*l := by rw [hu,ht]; ring
  rw [hh] at h4
  have h5 : eval x (E.preΨ' 5) = -(d^2*u^6)*(l*t+d) := by
    rw [div5,eval_sub,eval_mul,eval_pow,eval_pow,h2,h3,h4]
    linear_combination -d*l*u^6 * hu
  refine ⟨h5,?_⟩
  rw [div7,eval_sub,eval_mul,eval_mul,eval_pow,eval_pow,eval_pow,h2,h3,h4,h5]
  linear_combination d^3*l^3*u^12 * hu

private theorem seven_relation (l t d q : ℚ)
    (h : (q+t)*l + d = 0)
    (hc : q * (q+t-l) = d + 2*l*t) :
    l^3*t-d*l*t-d^2 = 0 := by
  have he : d = -((q+t)*l) := by linarith
  subst d
  linear_combination -l^2 * hc

private theorem secant (x y m n : ℚ)
    (hn : n * (x - E.toAffine.addX x x m) = y - E.toAffine.addY x x y m) :
    y - E.toAffine.negY x y = (x - E.toAffine.addX x x m) * (n+m+E.a₁) ∧
    E.toAffine.addX x (E.toAffine.addX x x m) n - x = (n-m)*(n+m+E.a₁) := by
  constructor
  · simp only [addY,negAddY,negY] at hn ⊢
    linear_combination -hn
  · simp only [addX]
    ring

private theorem fourth (x y m n r x₂ x₃ : ℚ)
    (hx₂ : x₂ = E.toAffine.addX x x m)
    (hx₃ : x₃ = E.toAffine.addX x x₂ n)
    (hx₄ : x₃ = E.toAffine.addX x x₃ r)
    (hr : r * (x-x₃) = y - E.toAffine.addY x x₂ y n)
    (hu : y - E.toAffine.negY x y = (x-x₂)*(n+m+E.a₁))
    (hx : x₃ - x = (n-m)*(n+m+E.a₁)) (ht : n+m+E.a₁ ≠ 0) :
    (n-m)^3*(n+m+E.a₁) - (x-x₂)*(n-m)*(n+m+E.a₁) - (x-x₂)^2 = 0 := by
  have hs : (r+n+E.a₁)*(x₃-x)+(y-E.toAffine.negY x y) = 0 := by
    rw [addY,negAddY,← hx₃] at hr
    simp only [negY] at hr ⊢
    linear_combination -hr
  rw [hx, hu] at hs
  apply seven_relation _ _ _ (r-m)
  · apply mul_right_cancel₀ ht
    linear_combination hs
  · simp only [addX] at hx₂ hx₄
    linear_combination hx₂ - hx₄ + 2*hx

private theorem small {G : Type} [AddCommGroup G] (P : G) (hP : P ≠ 0)
    (N : ℕ) (h : N = 5 ∨ N = 7) (hz : N • P = 0) :
    ∀ i : ℕ, 0 < i → i ≤ 4 → i • P ≠ 0 := by
  have : Fact N.Prime := ⟨by rcases h with rfl | rfl <;> decide⟩
  have ho : addOrderOf P = N := addOrderOf_eq_prime hz hP
  intro i hi hi' he
  have hd := Nat.le_of_dvd hi (addOrderOf_dvd_iff_nsmul_eq_zero.mpr he)
  omega

private theorem point_root [E.IsElliptic] (N : ℕ) (hN : N = 5 ∨ N = 7)
    (x y : ℚ) (h : E.toAffine.Nonsingular x y)
    (hz : N • (Point.some x y h : E.toAffine.Point) = 0) :
    eval x (E.preΨ' N) = 0 := by
  let P := Point.some x y h
  have hP : P ≠ 0 := Point.some_ne_zero h
  have hn := small P hP N hN hz
  have h2 : (2 : ℕ) • P ≠ 0 := hn 2 (by decide) (by decide)
  have h3 : (3 : ℕ) • P ≠ 0 := hn 3 (by decide) (by decide)
  have h4 : (4 : ℕ) • P ≠ 0 := hn 4 (by decide) (by decide)
  have hy : y ≠ E.toAffine.negY x y := by
    intro he
    apply h2
    rw [two_smul]
    exact Point.add_of_Y_eq rfl he
  let m := E.toAffine.slope x x y y
  let x₂ := E.toAffine.addX x x m
  let y₂ := E.toAffine.addY x x y m
  have hs₂ : E.toAffine.Nonsingular x₂ y₂ := nonsingular_add h h (fun e => hy e.2)
  have e₂ : (2 : ℕ) • P = Point.some x₂ y₂ hs₂ := by
    rw [two_smul]
    exact Point.add_of_Y_ne hy
  have hx₂ : x ≠ x₂ := by
    intro he
    rcases (Point.X_eq_iff (h₁ := h) (h₂ := hs₂)).mp he with he' | he'
    · apply hP
      calc P = (2 : ℕ) • P - P := by abel
           _ = 0 := sub_eq_zero.mpr (e₂.trans he'.symm)
    · apply h3
      calc (3 : ℕ) • P = P + (2 : ℕ) • P := by abel
           _ = 0 := by rw [e₂]; exact eq_neg_iff_add_eq_zero.mp he'
  let n := E.toAffine.slope x x₂ y y₂
  let x₃ := E.toAffine.addX x x₂ n
  let y₃ := E.toAffine.addY x x₂ y n
  have hs₃ : E.toAffine.Nonsingular x₃ y₃ := nonsingular_add h hs₂ (fun e => hx₂ e.1)
  have e₃ : (3 : ℕ) • P = Point.some x₃ y₃ hs₃ := by
    rw [show (3 : ℕ) • P = P + (2 : ℕ) • P by abel,e₂]
    exact Point.add_of_X_ne hx₂
  have hx₃ : x ≠ x₃ := by
    intro he
    rcases (Point.X_eq_iff (h₁ := h) (h₂ := hs₃)).mp he with he' | he'
    · apply h2
      calc (2 : ℕ) • P = (3 : ℕ) • P - P := by abel
           _ = 0 := sub_eq_zero.mpr (e₃.trans he'.symm)
    · apply h4
      calc (4 : ℕ) • P = P + (3 : ℕ) • P := by abel
           _ = 0 := by rw [e₃]; exact eq_neg_iff_add_eq_zero.mp he'
  have hm : m * (y - E.toAffine.negY x y) =
      3*x^2 + 2*E.a₂*x + E.a₄ - E.a₁*y := by
    unfold m
    rw [slope_of_Y_ne rfl hy,div_mul_cancel₀ _ (sub_ne_zero.mpr hy)]
  have hn' : n * (x-x₂) = y-y₂ := by
    unfold n
    rw [slope_of_X_ne hx₂,div_mul_cancel₀ _ (sub_ne_zero.mpr hx₂)]
  obtain ⟨hu,hx⟩ := secant E x y m n hn'
  obtain ⟨hQ,hC,hD⟩ := initial E x y m h.1 hm
  obtain ⟨h5,h7⟩ := formulas E x (y - E.toAffine.negY x y) (x-x₂)
    (2*m+E.a₁) (n-m) (n+m+E.a₁) hQ hC hD (by ring) hu
  rcases hN with rfl | rfl
  · have he : x₂ = x₃ := by
      apply (Point.X_eq_iff (h₁ := hs₂) (h₂ := hs₃)).mpr
      right
      rw [← e₂,← e₃,eq_neg_iff_add_eq_zero,← add_smul]
      exact hz
    have he' : (n-m)*(n+m+E.a₁) + (x-x₂) = 0 := by
      change x₃ - x = _ at hx
      rw [← hx, he]
      ring
    rw [h5,he',mul_zero]
  · let r := E.toAffine.slope x x₃ y y₃
    have hr : r * (x-x₃) = y-y₃ := by
      unfold r
      rw [slope_of_X_ne hx₃,div_mul_cancel₀ _ (sub_ne_zero.mpr hx₃)]
    have hs₄ := nonsingular_add h hs₃ (fun e => hx₃ e.1)
    have e₄ : (4 : ℕ) • P = Point.some _ _ hs₄ := by
      rw [show (4 : ℕ) • P = P + (3 : ℕ) • P by abel,e₃]
      exact Point.add_of_X_ne hx₃
    have he : x₃ = E.toAffine.addX x x₃ r := by
      apply (Point.X_eq_iff (h₁ := hs₃) (h₂ := hs₄)).mpr
      right
      rw [← e₃,← e₄,eq_neg_iff_add_eq_zero,← add_smul]
      exact hz
    have ht : n+m+E.a₁ ≠ 0 := by
      intro ht
      rw [ht,mul_zero] at hu
      exact hy (sub_eq_zero.mp hu)
    rw [h7,fourth E x y m n r x₂ x₃ rfl rfl he hr hu hx ht,mul_zero]

end RationalOddRoot

theorem Conjectures.CenterManuscripts.MazurDivisionRoot : (by
  classical
  exact ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], ∀ n ∈ ([5,7] : List ℕ), ∀ (x y : ℚ) (h : E.toAffine.Nonsingular x y), n • (WeierstrassCurve.Affine.Point.some x y h : E.toAffine.Point) = 0 → Polynomial.eval x (E.preΨ' n) = 0) := by
  classical
  intro E _ n hn x y h hz
  exact RationalOddRoot.point_root E n (by simpa using hn) x y h hz
