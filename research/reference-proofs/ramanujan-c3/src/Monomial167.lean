import Invariant167
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


def monomials (r : ℕ) : Multiplicative (Lattice r) →* coordRing r where
  toFun a := ⟨powerFn a.toAdd,power_mem _⟩
  map_one' := Subtype.ext (by funext x; simp [powerFn,monomial])
  map_mul' a b := Subtype.ext (power_add a.toAdd b.toAdd)

theorem eval_monomial (f : coordRing r →ₐ[ℂ] ℂ) :
    ∃ x : SatTorus r, ∀ a, f ⟨powerFn a,power_mem a⟩ = monomial x a := by
  let U := (f.toMonoidHom.comp (monomials r)).toHomUnits
  let x : SatTorus r := fun i => U (Multiplicative.ofAdd (axis164 i))
  refine ⟨x,fun a => ?_⟩
  have e : U (Multiplicative.ofAdd a) = ∏ i, x i ^ a i := by
    have he : a = ∑ i, a i • axis164 i := by
      simpa only [Pi.basisFun_repr,axis164] using ((Pi.basisFun ℤ (Fin r)).sum_repr a).symm
    conv_lhs => rw [he,ofAdd_sum,map_prod]
    simp only [ofAdd_zsmul,map_zpow,x]
  have he := congrArg Units.val e
  rw [Units.coe_prod] at he
  simp only [Units.val_zpow_eq_zpow_val] at he
  exact he
#print axioms eval_monomial
