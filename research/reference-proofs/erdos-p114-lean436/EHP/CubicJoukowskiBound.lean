module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic

@[expose] public section

noncomputable section

namespace EHP

/-- A quadratic majorant for the square-root function. This supplies an
algebraic proof of the three-branch estimate in Dahlke, Lemma 4.1,
without differentiating at a zero of one branch. -/
theorem cubic_sqrt_quadratic_majorant (a b x : ℝ) (ha : 0≤a) (hb : 1≤b)
    (hab : a^2=b^2+3) (hx : x∈Set.Icc (-1:ℝ) 1) :
    Real.sqrt (b^2+1-2*x) ≤
      b-(x-1/2)/b-2*(x-1/2)^2/(b*(a+b)^2) := by
  let D := (a+b)^2
  let y := x-1/2
  have hb0 : 0<b := by linarith
  have ha2 : 2≤a := by nlinarith
  have hD : 9≤D := by dsimp only [D]; nlinarith
  have hD0 : 0<D := by linarith
  have hy : -(3/2:ℝ)≤y ∧ y≤1/2 := by dsimp only [y]; constructor <;> linarith [hx.1,hx.2]
  have hy2 : y^2≤9/4 := by nlinarith [sq_nonneg (y-1/2)]
  have hDrel : D^2-(4*b^2+6)*D+9=0 := by
    dsimp only [D]
    linear_combination (a^2+4*a*b+3*b^2-3)*hab
  let N := b^2*D-y*D-2*y^2
  have hN : 0≤N := by
    dsimp only [N]
    nlinarith [mul_nonneg hD0.le (by nlinarith : 0≤b^2-1),
      mul_nonneg hD0.le (sub_nonneg.mpr hy.2)]
  have hpoly : N^2-b^2*D^2*(b^2-2*y) =
      4*y^2*(y+3/2)*(y+D-3/2) := by
    dsimp only [N]
    linear_combination y^2*hDrel
  have hright : 0≤4*y^2*(y+3/2)*(y+D-3/2) := by
    apply mul_nonneg
    · exact mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg y)) (by linarith)
    · linarith
  have hsq : b^2*D^2*(b^2-2*y)≤N^2 := by linarith
  have hP : b-y/b-2*y^2/(b*D)=N/(b*D) := by
    dsimp only [N]
    field_simp
  rw [show b^2+1-2*x=b^2-2*y by dsimp only [y]; ring]
  change Real.sqrt (b^2-2*y)≤b-y/b-2*y^2/(b*D)
  rw [hP]
  apply Real.sqrt_le_iff.mpr
  refine ⟨div_nonneg hN (mul_pos hb0 hD0).le, ?_⟩
  rw [div_pow, le_div_iff₀ (sq_pos_of_pos (mul_pos hb0 hD0)), mul_pow]
  simpa only [mul_comm] using hsq

/-- The sharp three-term estimate uses only the first two moments and
the lower endpoint of the cosine coordinates. -/
theorem cubic_three_square_roots_bound (a b x y z : ℝ) (ha : 0≤a) (hb : 1≤b)
    (hab : a^2=b^2+3)
    (hx : x∈Set.Icc (-1:ℝ) 1) (hy : y∈Set.Icc (-1:ℝ) 1) (hz : z∈Set.Icc (-1:ℝ) 1)
    (hs : x+y+z=0) (hq : x^2+y^2+z^2=3/2) :
    Real.sqrt (b^2+1-2*x)+Real.sqrt (b^2+1-2*y)+Real.sqrt (b^2+1-2*z) ≤ a+2*b := by
  have h1 := cubic_sqrt_quadratic_majorant a b x ha hb hab hx
  have h2 := cubic_sqrt_quadratic_majorant a b y ha hb hab hy
  have h3 := cubic_sqrt_quadratic_majorant a b z ha hb hab hz
  have hb0 : b≠0 := by linarith
  have hab0 : a+b≠0 := by linarith
  have hs1 : (x-1/2)+(y-1/2)+(z-1/2)=-(3/2:ℝ) := by linarith
  have hs2 : (x-1/2)^2+(y-1/2)^2+(z-1/2)^2=9/4 := by nlinarith
  have he : (b-(x-1/2)/b-2*(x-1/2)^2/(b*(a+b)^2))+
      (b-(y-1/2)/b-2*(y-1/2)^2/(b*(a+b)^2))+
      (b-(z-1/2)/b-2*(z-1/2)^2/(b*(a+b)^2))=a+2*b := by
    have he1 : (b-(x-1/2)/b-2*(x-1/2)^2/(b*(a+b)^2))+
        (b-(y-1/2)/b-2*(y-1/2)^2/(b*(a+b)^2))+
        (b-(z-1/2)/b-2*(z-1/2)^2/(b*(a+b)^2)) =
        3*b-((x-1/2)+(y-1/2)+(z-1/2))/b -
          2*((x-1/2)^2+(y-1/2)^2+(z-1/2)^2)/(b*(a+b)^2) := by ring
    rw [he1,hs1,hs2]
    field_simp
    linear_combination (12-8*b*(a+b))*hab
  linarith

end EHP

