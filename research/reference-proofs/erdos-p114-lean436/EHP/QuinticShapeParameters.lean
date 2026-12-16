module

public import EHP.QuinticCriticalChords
public import EHP.CriticalValueAffine

@[expose] public section
noncomputable section
open Polynomial Metric Set

namespace EHP

/-- With the first two critical points at 0 and 1, these are the signed,
normalized cubic and quadratic coefficients after centering the source. -/
def quinticShapeF (u v : ℂ) : ℂ := -(2+2*(v-u)^2+(u+v-1)^2)/16

def quinticShapeG (u v : ℂ) : ℂ := (u+v-1)*(1-(v-u)^2)/32

def quinticShapeOne (u v : ℂ) : ℂ := (-3+5*(u+v)-10*u*v)/12

def quinticShapeAt (u v : ℂ) : ℂ := u^3*(-3*u^2+5*(u+u*v)-10*v)/12

def quinticShapeValues (u v : ℂ) : Set ℂ :=
  {0,quinticShapeOne u v,quinticShapeAt u v,quinticShapeAt v u}

private def shapePolynomial (u v : ℂ) : ℂ[X] :=
  X^5-C (5/4*(1+u+v))*X^4+C (5/3*(u+v+u*v))*X^3-C (5/2*u*v)*X^2

private theorem shapePolynomial_form (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v : ℂ) (hr : p.derivative.roots={0,1,u,v}) :
    p=shapePolynomial u v+C (p.eval 0) := by
  let q := shapePolynomial u v
  have he : (p-q).derivative=0 := by
    rw [derivative_sub,sub_eq_zero,quintic_derivative_of_critical_roots p hp hd 0 1 u v hr]
    apply Polynomial.funext
    intro z
    simp only [q,shapePolynomial,derivative_sub,derivative_add,derivative_C_mul,
      derivative_X_pow,eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_pow]
    norm_num
    ring
  have hc := eq_C_of_derivative_eq_zero he
  have h0 : (p-q).coeff 0=p.eval 0 := by
    simp [q,shapePolynomial,coeff_zero_eq_eval_zero]
  rw [h0] at hc
  exact (sub_eq_iff_eq_add.mp hc).trans (add_comm _ _)

/-- The two coefficient formulas are for the centered translate of the
given polynomial itself. -/
theorem quintic_shape_centered_coefficients (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v : ℂ) (hr : p.derivative.roots={0,1,u,v}) :
    3*(centeredPolynomial p).coeff 3/10=quinticShapeF u v ∧
      (centeredPolynomial p).coeff 2/10=quinticShapeG u v := by
  let μ := (1+u+v)/4
  have hpoly := shapePolynomial_form p hp hd u v hr
  have hcoeff4 := congrArg (fun f : ℂ[X] => f.coeff 4) hpoly
  simp only [shapePolynomial,coeff_add,coeff_sub,coeff_C_mul_X_pow,coeff_X_pow,coeff_C]
    at hcoeff4
  norm_num at hcoeff4
  have hshift : centeringShift p=μ := by
    rw [centeringShift,nextCoeff_of_natDegree_pos (by omega),hd]
    norm_num
    dsimp only [μ]
    linear_combination -hcoeff4/5
  have hder : (centeredPolynomial p).derivative=
      C 5*X^4 + C (10*quinticShapeF u v)*X^2 + C (20*quinticShapeG u v)*X +
        C (5*μ*(μ-1)*(μ-u)*(μ-v)) := by
    rw [centeredPolynomial,hshift,derivative_comp,
      quintic_derivative_of_critical_roots p hp hd 0 1 u v hr]
    apply Polynomial.funext
    intro z
    simp only [μ,quinticShapeF,quinticShapeG,derivative_add,derivative_X,derivative_C,
      eval_comp,eval_add,eval_pow,eval_sub,eval_mul,eval_X,eval_C,eval_one,eval_zero]
    ring
  have h2 := congrArg (fun f : ℂ[X] => f.coeff 2) hder
  have h1 := congrArg (fun f : ℂ[X] => f.coeff 1) hder
  simp only [coeff_derivative,coeff_add,coeff_C_mul_X_pow,coeff_C_mul_X,coeff_C] at h2 h1
  norm_num at h2 h1
  exact ⟨by linear_combination h2/10,by linear_combination h1/20⟩

theorem quintic_marked_critical_iff (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v z : ℂ) (hr : p.derivative.roots={0,1,u,v}) :
    IsCriticalPoint p z ↔ z=0 ∨ z=1 ∨ z=u ∨ z=v := by
  rw [IsCriticalPoint,quintic_derivative_of_critical_roots p hp hd 0 1 u v hr]
  simp [sub_eq_zero,or_assoc]

/-- The four critical values, translated by the value at 0. Equality of
sets allows both critical points and critical values to coincide. -/
theorem quintic_shape_critical_values (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v : ℂ) (hr : p.derivative.roots={0,1,u,v}) :
    criticalValues p=(fun w => w+p.eval 0) '' quinticShapeValues u v := by
  have he (z : ℂ) : p.eval z=(shapePolynomial u v).eval z+p.eval 0 := by
    simpa only [eval_add,eval_C] using
      congrArg (fun f : ℂ[X] => f.eval z) (shapePolynomial_form p hp hd u v hr)
  have h₁ : (shapePolynomial u v).eval 1=quinticShapeOne u v := by
    simp only [shapePolynomial,quinticShapeOne,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    ring
  have hu : (shapePolynomial u v).eval u=quinticShapeAt u v := by
    simp only [shapePolynomial,quinticShapeAt,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    ring
  have hv : (shapePolynomial u v).eval v=quinticShapeAt v u := by
    simp only [shapePolynomial,quinticShapeAt,eval_sub,eval_add,eval_mul,eval_pow,eval_X,eval_C]
    ring
  have hone := (he 1).trans (congrArg (·+p.eval 0) h₁)
  have hu' := (he u).trans (congrArg (·+p.eval 0) hu)
  have hv' := (he v).trans (congrArg (·+p.eval 0) hv)
  ext y
  constructor
  · rintro ⟨z,hz,rfl⟩
    rcases (quintic_marked_critical_iff p hp hd u v z hr).mp hz with rfl|rfl|rfl|rfl
    · exact ⟨0,by simp [quinticShapeValues],zero_add _⟩
    · exact ⟨_,by simp [quinticShapeValues],hone.symm⟩
    · exact ⟨_,by simp [quinticShapeValues],hu'.symm⟩
    · exact ⟨_,by simp [quinticShapeValues],hv'.symm⟩
  · rintro ⟨w,hw,rfl⟩
    simp only [quinticShapeValues,mem_insert_iff,mem_singleton_iff] at hw
    rcases hw with rfl|rfl|rfl|rfl
    · exact ⟨0,(quintic_marked_critical_iff p hp hd u v _ hr).mpr (by simp),by simp⟩
    · exact ⟨1,(quintic_marked_critical_iff p hp hd u v _ hr).mpr (by simp),hone⟩
    · exact ⟨u,(quintic_marked_critical_iff p hp hd u v _ hr).mpr (by simp),hu'⟩
    · exact ⟨v,(quintic_marked_critical_iff p hp hd u v _ hr).mpr (by simp),hv'⟩

theorem quintic_shape_critical_diameter (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v : ℂ) (hr : p.derivative.roots={0,1,u,v}) :
    diam (criticalValues p)=diam (quinticShapeValues u v) := by
  rw [quintic_shape_critical_values p hp hd u v hr]
  exact (isometry_add_right (p.eval 0)).diam_image _

end EHP
