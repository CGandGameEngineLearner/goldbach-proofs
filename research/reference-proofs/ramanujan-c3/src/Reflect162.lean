import Density162
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]

def reflect (f : SatTorus r → ℂ) (x : SatTorus r) := star (f (dualStar x))

theorem reflect_power (a : Lattice r) : reflect (powerFn a) = powerFn (-a) := by
  funext x
  simp only [reflect,powerFn,monomial,dualStar,Units.coe_star,Units.val_inv_eq_inv_val,
    Pi.neg_apply,star_prod,star_zpow₀,star_star,inv_zpow,zpow_neg]

theorem reflect_mem {f : SatTorus r → ℂ} (h : f ∈ laurent r) : reflect f ∈ laurent r := by
  induction h using Submodule.span_induction with
  | mem a ha =>
    obtain ⟨a,rfl⟩ := ha
    rw [reflect_power]; exact power_mem _
  | zero =>
    rw [show reflect (0 : SatTorus r → ℂ) = 0 by ext;simp [reflect]]
    exact (laurent r).zero_mem
  | add f g _ _ u v =>
    rw [show reflect (f+g) = reflect f + reflect g by funext;simp [reflect]]
    exact (laurent r).add_mem u v
  | smul c f _ u =>
    rw [show reflect (c • f) = star c • reflect f by funext;simp [reflect]]
    exact (laurent r).smul_mem _ u

theorem extend_star {f g : SatTorus r → ℂ} (hf : f ∈ laurent r) (hg : g ∈ laurent r)
    (h : ∀ x, dualStar x = x → g x = star (f x)) : ∀ x, g x = star (f (dualStar x)) := by
  have he := laurent_dense ((laurent r).sub_mem hg (reflect_mem hf)) (fun x hx => by
    rw [Pi.sub_apply,reflect,hx,h x hx,sub_self])
  exact fun x => congrFun (sub_eq_zero.mp he) x

#print axioms extend_star
