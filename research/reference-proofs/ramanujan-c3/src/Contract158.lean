import RootChart158
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical
variable {Q N : Type} [Group N]

variable [TopologicalSpace N]

variable {k : Type} [Field k] [TopologicalSpace k] {D : Disc k} {W : Weights r I}

namespace RootChart
variable (R : RootChart D W N)

theorem iter (g : N) (i : I) (n : ℕ) :
    R.coord ((R.tor W.dominant)^[n] g) i = (D.p ^ W.weight i W.dominant)^n * R.coord g i := by
  induction n with
  | zero => simp
  | succ n ih => rw [Function.iterate_succ_apply',R.scale,ih,pow_succ',mul_assoc]

theorem action (a b : Lattice r) (g : N) : R.tor (a+b) g = R.tor b (R.tor a g) := by
  apply R.coord.injective
  funext i
  rw [R.scale,R.scale,R.scale,W.add,zpow_add₀ D.nonzero,mul_comm (D.p ^ W.weight i a),mul_assoc]

theorem inverse_action (a b : Lattice r) (g : N) :
    (R.tor (a+b)).symm g = (R.tor a).symm ((R.tor b).symm g) := by
  apply (R.tor (a+b)).injective
  rw [ContinuousMulEquiv.apply_symm_apply,R.action,ContinuousMulEquiv.apply_symm_apply,
    ContinuousMulEquiv.apply_symm_apply]

variable [IsTopologicalRing k]
theorem tend (g : N) : Tendsto (fun n : ℕ => (R.tor W.dominant)^[n] g) atTop (𝓝 1) := by
  have h : Tendsto (fun n : ℕ => R.coord ((R.tor W.dominant)^[n] g)) atTop (𝓝 (R.coord 1)) := by
    rw [R.origin,tendsto_pi_nhds]
    intro i
    simp only [R.iter,Pi.zero_apply]
    exact D.positive_tend (W.strict i) _
  simpa only [Function.comp_def,Homeomorph.symm_apply_apply] using
    (R.coord.symm.continuous.tendsto (R.coord 1)).comp h

def contraction [Finite I] : Contraction N where
  U := R.U
  op := R.opened
  cmp := R.compact
  T := R.tor W.dominant
  stable := R.stable
  tend := R.tend

#print axioms contraction
#print axioms inverse_action
