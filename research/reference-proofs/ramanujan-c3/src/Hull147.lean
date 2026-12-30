import Exp147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

def algebraGroup (S : Subalgebra ℂ (Square m)) : Subgroup (GLPoints m ℂ) where
  carrier := {g | g.val ∈ S ∧ (g⁻¹).val ∈ S}
  one_mem' := by simp [S.one_mem]
  mul_mem' := by
    intro x y hx hy
    rw [Set.mem_ofPred_eq,_root_.mul_inv_rev,Units.val_mul,Units.val_mul]
    exact ⟨S.mul_mem hx.1 hy.1,S.mul_mem hy.2 hx.2⟩
  inv_mem' := by
    intro x hx
    rw [Set.mem_ofPred_eq,inv_inv]
    exact ⟨hx.2,hx.1⟩

theorem algebra_lie {J : Subgroup (GLPoints m ℂ)} (hc : ZClosed J) (hi : ZIrreducible J)
    (S : Subalgebra ℂ (Square m)) (h : lieSpace J ≤ S.toSubmodule) :
    ∀ g ∈ J, g.val ∈ S := by
  let U := J ⊓ algebraGroup S
  have he : J ≤ zHull U := by
    apply subgroup_of_lie J _ hc hi (zHull_closed _) (zHull_le hc inf_le_left)
    intro X hx
    apply curve_lie _ (expMatrix X) _ (exp_at_zero X) (exp_inverse X) X (expMatrix_deriv X)
    intro z
    refine le_zHull U ⟨subgroup_exp hc hx z,exponential_closed S X (h hx) z,?_⟩
    rw [exp_inverse]
    exact exponential_closed S X (h hx) _
  intro g hg
  have ht : g.val - 1 ∈ S := closed_linear_test U S.toSubmodule
    (fun x hx => S.sub_mem hx.2.1 S.one_mem) g (he hg)
  simpa using S.add_mem ht S.one_mem

#print axioms algebra_lie
