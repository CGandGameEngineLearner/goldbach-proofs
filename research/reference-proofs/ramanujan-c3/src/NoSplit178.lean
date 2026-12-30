import Laurent178
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
open Filter Topology
noncomputable section
variable {R : Type} [NormedCommRing R]

open Polynomial
variable {K : Type} [Field K] (v : AbsoluteValue K ℝ)

theorem idempotent_norm {e : R} (he : IsIdempotentElem e) (hne : e ≠ 0) :
    1 ≤ ‖e‖ := by
  have h := norm_mul_le e e
  rw [show e*e=e from he] at h
  nlinarith [norm_pos_iff.mpr hne]

theorem Chart.trivial (C : Chart K R) (e : R) (he : IsIdempotentElem e)
    (hd : e ∈ closure {x : R | ∃ p n, C.eval p n = x}) : e = 0 ∨ e = 1 := by
  by_contra! h
  have h₁ := idempotent_norm he h.1
  have h₂ := idempotent_norm he.one_sub (sub_ne_zero.mpr (Ne.symm h.2))
  let U := {x : R | 1/2 < ‖x‖} ∩ {x : R | 1/2 < ‖1-x‖} ∩
    {x : R | ‖x*(1-x)‖ < 1/4}
  have ho : IsOpen U :=
    ((isOpen_lt continuous_const (by fun_prop)).inter
      (isOpen_lt continuous_const (by fun_prop))).inter (isOpen_lt (by fun_prop) continuous_const)
  have hu : e ∈ U := by
    refine ⟨⟨by change 1/2 < ‖e‖; linarith, by change 1/2 < ‖1-e‖; linarith⟩, ?_⟩
    change ‖e*(1-e)‖ < 1/4
    rw [mul_sub,mul_one,show e*e=e from he,sub_self,norm_zero]
    norm_num
  obtain ⟨x,⟨⟨hx,hy⟩,hz⟩,p,n,rfl⟩ := mem_closure_iff.mp hd U ho hu
  exact not_le.mpr hz (C.gap p n hx hy)
#print axioms Chart.trivial
