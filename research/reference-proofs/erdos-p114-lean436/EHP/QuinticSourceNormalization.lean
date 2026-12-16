module

public import EHP.QuinticShapeParameters
public import EHP.Deformation.LineMassComparison

@[expose] public section
noncomputable section
open Polynomial Metric Set

namespace EHP

/-- Marking and rescaling a farthest pair of critical points reduces every
quintic of positive critical-value diameter to the source-shape chart.
The scale and translation are retained for the subsequent deficit comparison. -/
theorem quintic_farthest_pair_normalization (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (hpos : 0<diam (criticalValues p)) :
    ∃ a b u v : ℂ, a≠0 ∧
      let q := affineNormalizedPolynomial p a b
      q.Monic ∧ q.natDegree=5 ∧ q.derivative.roots={0,1,u,v} ∧
        (∀ x y, IsCriticalPoint q x → IsCriticalPoint q y → ‖x-y‖≤1) ∧
        diam (criticalValues p)=‖a‖^5*diam (quinticShapeValues u v) := by
  have hne : (criticalValues p).Nonempty := by
    by_contra he
    rw [not_nonempty_iff_eq_empty.mp he,diam_empty] at hpos
    exact lt_irrefl _ hpos
  have hvs := (criticalValues_finite p (by omega)).isCompact
  obtain ⟨_,⟨r,hr,rfl⟩,_,⟨s,hs,rfl⟩,hrs⟩ := compact_diameter_pair _ hvs hne
  have hneq : r≠s := by
    intro he
    rw [he,sub_self,norm_zero] at hrs
    linarith
  let S : Set ℂ := {z | IsCriticalPoint p z}
  have hS : S.Finite := by
    simpa only [S,IsCriticalPoint,IsRoot] using
      finite_setOfPred_isRoot (derivative_ne_zero.mpr (by omega) : p.derivative≠0)
  obtain ⟨b,hb,c,hc,hdiam⟩ := compact_diameter_pair S hS.isCompact ⟨r,hr⟩
  let a := c-b
  have hsize : ‖a‖=diam S := (norm_sub_rev _ _).trans hdiam
  have ha : a≠0 := by
    have h := dist_le_diam_of_mem hS.isCompact.isBounded (show r∈S from hr) (show s∈S from hs)
    have hpos' := (dist_pos.mpr hneq).trans_le h
    intro hzero
    rw [←hsize,hzero,norm_zero] at hpos'
    exact lt_irrefl _ hpos'
  let q := affineNormalizedPolynomial p a b
  have hq : q.Monic := affineNormalizedPolynomial_monic p hp a b ha
  have hdq : q.natDegree=5 := (affineNormalizedPolynomial_natDegree p a b ha).trans hd
  have h₀ : IsCriticalPoint q 0 := (affineNormalizedPolynomial_critical p a b 0 ha).mpr
    (by simpa only [mul_zero,zero_add] using (show IsCriticalPoint p b from hb))
  have h₁ : IsCriticalPoint q 1 := (affineNormalizedPolynomial_critical p a b 1 ha).mpr
    (by simpa only [a,mul_one,sub_add_cancel] using (show IsCriticalPoint p c from hc))
  obtain ⟨u,v,huv⟩ := quintic_mark_two_critical_points q hdq 0 1 zero_ne_one h₀ h₁
  refine ⟨a,b,u,v,ha,hq,hdq,huv,?_,?_⟩
  · intro x y hx hy
    have hxy := dist_le_diam_of_mem hS.isCompact.isBounded
      (show a*x+b∈S from (affineNormalizedPolynomial_critical p a b x ha).mp hx)
      (show a*y+b∈S from (affineNormalizedPolynomial_critical p a b y ha).mp hy)
    rw [dist_eq_norm,show a*x+b-(a*y+b)=a*(x-y) by ring,norm_mul,←hsize] at hxy
    exact (le_of_mul_le_mul_left (by simpa only [mul_one] using hxy) (norm_pos_iff.mpr ha) :
      ‖x-y‖≤1)
  · have hqD := criticalValues_diam_affineNormalizedPolynomial p a b ha
    change diam (criticalValues q)=_ at hqD
    rw [hd,quintic_shape_critical_diameter q hq hdq u v huv] at hqD
    rw [hqD,mul_inv_cancel_left₀ (pow_ne_zero 5 (norm_ne_zero_iff.mpr ha))]

/-- In the chart, the two remaining roots belong to the lens of the two
unit disks, and are within unit distance of each other. -/
theorem quintic_shape_source_lens (p : ℂ[X]) (hp : p.Monic)
    (hd : p.natDegree=5) (u v : ℂ) (hr : p.derivative.roots={0,1,u,v})
    (hunit : ∀ a b, IsCriticalPoint p a → IsCriticalPoint p b → ‖a-b‖≤1) :
    ‖u‖≤1 ∧ ‖u-1‖≤1 ∧ ‖v‖≤1 ∧ ‖v-1‖≤1 ∧ ‖u-v‖≤1 := by
  have h₀ := (quintic_marked_critical_iff p hp hd u v 0 hr).mpr (by simp)
  have h₁ := (quintic_marked_critical_iff p hp hd u v 1 hr).mpr (by simp)
  have hu := (quintic_marked_critical_iff p hp hd u v u hr).mpr (by simp)
  have hv := (quintic_marked_critical_iff p hp hd u v v hr).mpr (by simp)
  exact ⟨by simpa only [sub_zero] using hunit u 0 hu h₀,hunit u 1 hu h₁,
    by simpa only [sub_zero] using hunit v 0 hv h₀,hunit v 1 hv h₁,hunit u v hu hv⟩

end EHP
