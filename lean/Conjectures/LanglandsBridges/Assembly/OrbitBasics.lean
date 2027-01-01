import Mathlib
open scoped Topology
namespace V1Assembly
variable {X : Type} (G : X → Type) [∀ i, Group (G i)] [∀ i, TopologicalSpace (G i)]
  [∀ i, IsTopologicalGroup (G i)] (K : ∀ i, Subgroup (G i))
  [Fact (∀ i, IsOpen (K i : Set (G i)))] [DecidableEq X]
local notation "Ad" => RestrictedProduct G (fun i => (K i : Set (G i))) Filter.cofinite
theorem singleContinuous (i : X) : Continuous (RestrictedProduct.mulSingleMonoidHom K i) := by
  let f := RestrictedProduct.mulSingleMonoidHom K i
  let E : (∀ i, K i) → Ad := RestrictedProduct.structureMap G (fun i => (K i : Set (G i))) Filter.cofinite
  have he : (fun k : K i => f k.val) = E ∘ (fun k : K i => (Pi.mulSingle i k : ∀ j, K j)) := by
    funext k
    refine RestrictedProduct.ext _ _ fun j => ?_
    change Pi.mulSingle i k.val j = ((Pi.mulSingle i k : ∀ j, K j) j).val
    by_cases hj : j = i
    · subst j; rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same]
    · rw [Pi.mulSingle_eq_of_ne hj, Pi.mulSingle_eq_of_ne hj]; rfl
  have hc : Continuous (fun k : K i => f k.val) := by
    rw [he]
    exact RestrictedProduct.isEmbedding_structureMap.continuous.comp (continuous_mulSingle (A := fun j => ↥(K j)) i)
  apply continuous_of_continuousAt_one f
  exact (show ContinuousOn f (K i : Set (G i)) from continuousOn_iff_continuous_domRestrict.mpr hc).continuousAt
    ((Fact.out : ∀ j, IsOpen (K j : Set (G j))) i |>.mem_nhds (K i).one_mem)
#print axioms singleContinuous
omit [∀ i, TopologicalSpace (G i)] [∀ i, IsTopologicalGroup (G i)] [Fact (∀ i, IsOpen (K i : Set (G i)))] in
theorem singleSplit (i : X) (a : Ad) :
    let loc := RestrictedProduct.mulSingleMonoidHom K i
    ∃ b : Ad, a = loc (a i) * b ∧ ∀ g, loc g * b = b * loc g := by
  intro loc
  let b := (loc (a i))⁻¹ * a
  refine ⟨b, (mul_inv_cancel_left _ _).symm, ?_⟩
  intro g
  refine RestrictedProduct.ext _ _ fun j => ?_
  change Pi.mulSingle i g j * ((Pi.mulSingle i (a i) j)⁻¹ * a j) =
    ((Pi.mulSingle i (a i) j)⁻¹ * a j) * Pi.mulSingle i g j
  by_cases e : j = i
  · subst j; simp
  · rw [Pi.mulSingle_eq_of_ne e,one_mul,mul_one]
#print axioms singleSplit
end V1Assembly
