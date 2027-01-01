import Parts167
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical

namespace Resolution
variable [FiniteDimensional ℂ E]

def block (T : I → End ℂ E) (χ : I → ℂ) : Submodule ℂ E :=
  ⨅ i, Module.End.eigenspace (T i) (χ i)

theorem resolve_selfadjoint (T : I → End ℂ E) (ht : ∀ i, (T i).IsSymmetric)
    (hc : ∀ i j, Commute (T i) (T j)) (v : E) :
    ∃ (n : ℕ) (x : Fin n → E) (χ : Fin n → I → ℂ),
      (∑ a, x a) = v ∧ Orthogonal Finset.univ x ∧
      ∀ a i, T i (x a) = χ a i • x a := by
  have he : (⨆ χ, block T χ) = ⊤ :=
    LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute ht (fun i j _ => hc i j)
  have hv : v ∈ ⨆ χ, block T χ := by rw [he]; exact Submodule.mem_top
  obtain ⟨f,hf,hs⟩ := (Submodule.mem_iSup_iff_exists_finsupp (block T) v).mp hv
  let e := (Fintype.equivFin ↥f.support).symm
  refine ⟨_,fun a => f (e a),fun a => (e a).val,?_,?_,?_⟩
  · rw [Equiv.sum_comp e (fun a => f a.val)]
    exact (Finset.sum_attach f.support f).trans hs
  · intro a _ b _ hab
    have hne : (e a).val ≠ (e b).val := fun h => hab (e.injective (Subtype.ext h))
    exact LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces ht hne
      ⟨_,hf (e a)⟩ ⟨_,hf (e b)⟩
  · intro a i
    exact Module.End.mem_eigenspace_iff.mp
      ((Submodule.mem_iInf _).mp (hf (e a)) i)
#print axioms resolve_selfadjoint
