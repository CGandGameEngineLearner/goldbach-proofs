import Joint167
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

open MeasureTheory Set
open scoped ENNReal InnerProductSpace Classical

namespace Resolution
variable [FiniteDimensional ℂ E]

theorem resolve (T : I → End ℂ E) (h : ∀ i j, Commute (T i) (T j))
    (hs : ∀ i j, Commute (star (T i)) (T j)) (v : E) :
    ∃ (n : ℕ) (x : Fin n → E) (χ : Fin n → I → ℂ),
      (∑ a, x a) = v ∧ Orthogonal Finset.univ x ∧
      ∀ a i, T i (x a) = χ a i • x a := by
  obtain ⟨n,x,χ,hv,ho,he⟩ := resolve_selfadjoint (splitOp T)
    (fun i => symmetric _ _) (commute_both h hs) v
  refine ⟨n,x,fun a i => χ a (i,false) + Complex.I * χ a (i,true),hv,ho,?_⟩
  intro a i
  have hr : (realPart (T i) : End ℂ E) (x a) = χ a (i,false) • x a := he a (i,false)
  have hi : (imaginaryPart (T i) : End ℂ E) (x a) = χ a (i,true) • x a := he a (i,true)
  rw [← realPart_add_I_smul_imaginaryPart (T i),LinearMap.add_apply,LinearMap.smul_apply,
    hr,hi,add_smul,mul_smul]
#print axioms resolve

theorem identify_star (B C : End ℂ E) (h : ∀ v, ⟪B v,v⟫_ℂ = ⟪v,C v⟫_ℂ) :
    star B = C := by
  have he : B = star C := by
    apply (ext_inner_map B (star C)).mp
    intro v
    rw [LinearMap.star_eq_adjoint,LinearMap.adjoint_inner_left,h]
  rw [he,star_star]
#print axioms identify_star
