module

public import EHP.AffinePolynomial
public import EHP.CriticalValues

@[expose] public section
noncomputable section
open Polynomial Metric

namespace EHP

/-- Difference of the two marked critical values. All four arguments
are critical points with their derivative-root multiplicities. -/
def quinticCriticalChord (a b c d : ℂ) : ℂ :=
  -(5/6) * (b-a)^3 * (((a+b)/2-c)*((a+b)/2-d)+(b-a)^2/20)

private def quinticPrimitive (a b c d : ℂ) : ℂ[X] :=
  X^5 - C (5/4*(a+b+c+d))*X^4
    + C (5/3*(a*b+a*c+a*d+b*c+b*d+c*d))*X^3
    - C (5/2*(a*b*c+a*b*d+a*c*d+b*c*d))*X^2 + C (5*a*b*c*d)*X

private theorem quinticPrimitive_derivative (a b c d : ℂ) :
    (quinticPrimitive a b c d).derivative =
      C 5*(X-C a)*(X-C b)*(X-C c)*(X-C d) := by
  apply Polynomial.funext
  intro z
  simp only [quinticPrimitive,derivative_add,derivative_sub,derivative_C_mul,
    derivative_X_pow,derivative_X,eval_sub,eval_add,eval_mul,eval_X,eval_C,eval_pow,
    eval_one]
  norm_num
  ring

theorem quintic_derivative_of_critical_roots (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (a b c d : ℂ) (hr : p.derivative.roots={a,b,c,d}) :
    p.derivative=C 5*(X-C a)*(X-C b)*(X-C c)*(X-C d) := by
  have h := (IsAlgClosed.splits p.derivative).eq_prod_roots
  simpa [hr,leadingCoeff_derivative,hp.leadingCoeff,hd,mul_assoc] using h

/-- A prescribed pair of distinct critical points can be placed first in
the list of four roots, even when one of them is multiple. -/
theorem quintic_mark_two_critical_points (p : ℂ[X]) (hd : p.natDegree=5)
    (a b : ℂ) (hab : a≠b) (ha : IsCriticalPoint p a) (hb : IsCriticalPoint p b) :
    ∃ c d : ℂ, p.derivative.roots={a,b,c,d} := by
  classical
  have hne : p.derivative≠0 := derivative_ne_zero.mpr (by omega)
  have hcard : p.derivative.roots.card=4 := by
    rw [← (IsAlgClosed.splits p.derivative).natDegree_eq_card_roots,natDegree_derivative,hd]
  obtain ⟨s,hs⟩ := Multiset.exists_cons_of_mem ((mem_roots hne).mpr ha)
  have hbs := (mem_roots hne).mpr hb
  rw [hs,Multiset.mem_cons] at hbs
  obtain ⟨t,ht⟩ := Multiset.exists_cons_of_mem (hbs.resolve_left hab.symm)
  rw [hs,ht] at hcard
  simp only [Multiset.card_cons] at hcard
  obtain ⟨c,d,hcd⟩ := Multiset.card_eq_two.mp (show t.card=2 by omega)
  exact ⟨c,d,by rw [hs,ht,hcd]; rfl⟩

/-- Closed formula for an actual critical-value difference of a monic
quintic, valid also on all collision strata. -/
theorem quintic_critical_value_difference (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (a b c d : ℂ) (hr : p.derivative.roots={a,b,c,d}) :
    p.eval b-p.eval a=quinticCriticalChord a b c d := by
  let q := quinticPrimitive a b c d
  have hconst : p-q=C ((p-q).coeff 0) := eq_C_of_derivative_eq_zero (by
    rw [derivative_sub,quintic_derivative_of_critical_roots p hp hd a b c d hr,
      quinticPrimitive_derivative,sub_self])
  have he (z : ℂ) : p.eval z-q.eval z=(p-q).coeff 0 := by
    simpa only [eval_sub,eval_C] using congrArg (fun f : ℂ[X] => f.eval z) hconst
  have hval : q.eval b-q.eval a=quinticCriticalChord a b c d := by
    simp only [q,quinticPrimitive,quinticCriticalChord,eval_pow,eval_sub,eval_add,eval_mul,
      eval_C,eval_X]
    ring
  linear_combination he b - he a + hval

private theorem quintic_midpoint_sq (a b c : ℂ) (ha : ‖a-c‖≤1) (hb : ‖b-c‖≤1) :
    ‖(a+b)/2-c‖^2+‖b-a‖^2/4≤1 := by
  have h := parallelogram_law_with_norm ℝ (a-c) (b-c)
  rw [show a-c+(b-c)=2*((a+b)/2-c) by ring,
      show a-c-(b-c)=-(b-a) by ring,norm_neg,norm_mul] at h
  norm_num at h
  nlinarith only [h,pow_le_pow_left₀ (norm_nonneg _) ha 2,
    pow_le_pow_left₀ (norm_nonneg _) hb 2]

/-- Chord bound when all four critical points lie within unit distance
of one another. -/
theorem norm_quinticCriticalChord_le (a b c d : ℂ)
    (hac : ‖a-c‖≤1) (hbc : ‖b-c‖≤1) (had : ‖a-d‖≤1) (hbd : ‖b-d‖≤1) :
    ‖quinticCriticalChord a b c d‖≤5/6*‖b-a‖^3 := by
  have hc := quintic_midpoint_sq a b c hac hbc
  have hd := quintic_midpoint_sq a b d had hbd
  have hprod : ‖(a+b)/2-c‖*‖(a+b)/2-d‖+‖b-a‖^2/20≤1 := by
    nlinarith only [hc,hd,sq_nonneg (‖(a+b)/2-c‖-‖(a+b)/2-d‖),sq_nonneg ‖b-a‖]
  have hnorm := norm_add_le (((a+b)/2-c)*((a+b)/2-d)) ((b-a)^2/20)
  rw [norm_mul,norm_div,norm_pow] at hnorm
  norm_num at hnorm
  have hlast := hnorm.trans hprod
  rw [quinticCriticalChord,norm_mul,norm_mul,norm_neg,norm_div,norm_pow]
  norm_num
  exact mul_le_of_le_one_right (by positivity) hlast

/-- The normalized bound for the entire set of critical values. -/
theorem quintic_critical_diameter_le_of_unit_dist (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5)
    (hunit : ∀ a b, IsCriticalPoint p a → IsCriticalPoint p b → ‖a-b‖≤1) :
    diam (criticalValues p)≤5/6 := by
  apply diam_le_of_forall_dist_le (by norm_num)
  rintro _ ⟨b,hb,rfl⟩ _ ⟨a,ha,rfl⟩
  by_cases h : a=b
  · subst b; norm_num
  obtain ⟨c,d,hr⟩ := quintic_mark_two_critical_points p hd a b h ha hb
  have hne : p.derivative≠0 := derivative_ne_zero.mpr (by omega)
  have hc : IsCriticalPoint p c := (mem_roots hne).mp (by simp [hr])
  have hd' : IsCriticalPoint p d := (mem_roots hne).mp (by simp [hr])
  rw [dist_eq_norm,quintic_critical_value_difference p hp hd a b c d hr]
  calc
    _ ≤ 5/6*‖b-a‖^3 := norm_quinticCriticalChord_le a b c d (hunit _ _ ha hc)
      (hunit _ _ hb hc) (hunit _ _ ha hd') (hunit _ _ hb hd')
    _ ≤ 5/6 := mul_le_of_le_one_right (by norm_num) (pow_le_one₀ (norm_nonneg _) (hunit _ _ hb ha))

end EHP
