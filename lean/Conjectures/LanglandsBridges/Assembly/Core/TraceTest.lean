import Conjectures.LanglandsBridges.Assembly.Core.SatakeSpan
open Module
noncomputable section
namespace LiuAssembly.ProperLevi
variable {X W J Z V : Type} [CommGroup X] [Group W] [Fintype W]
  [AddCommGroup V] [Module ℂ V]

def value (t : X →* ℂˣ) := MonoidAlgebra.lift ℂ ℂ X ((Units.coeHom ℂ).comp t)

theorem trace_test (σ : W →* MulAut X) (P : J → MonoidAlgebra ℂ X)
    (height : X → ℕ) (hi : ∀ j, Symmetric σ (P j))
    (tri : ∀ m, ∃ j, (P j).coeff m ≠ 0 ∧ ∀ x, (P j).coeff x ≠ 0 →
      height x < height m ∨ ∃ w, x = σ w m)
    (Q : MonoidAlgebra ℂ X) (hq : Symmetric σ Q) (a : J → Z)
    (H : Z → Module.End ℂ V) :
    ∃ T : HeckeTest Z,
      (∀ (c : Z → ℂ) (t : X →* ℂˣ), (∀ j, c (a j) = value t (P j)) →
        T.eval c = value t Q) ∧
      (∀ (y : V) (ℓ : Dual ℂ V) (t : X →* ℂˣ),
        (∀ j, ℓ (H (a j) y) = value t (P j) * ℓ y) →
        ℓ (T.op H y) = value t Q * ℓ y) := by
  classical
  obtain ⟨w,hw⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp
    (satake_span σ P height hi tri Q hq)
  let e := (Fintype.equivFin w.support).symm
  let u := fun i => (e i).val
  have eq : ∑ i, w (u i) • P (u i) = Q := by
    rw [← hw]
    exact (Equiv.sum_comp e (fun j => w j.val • P j.val)).trans
      (Finset.sum_attach w.support (fun i => w i • P i))
  refine ⟨⟨_,fun i => [a (u i)],fun i => w (u i)⟩,?_,?_⟩
  · intro c t h
    rw [← eq]
    simp [HeckeTest.eval,wordValue,map_sum,map_smul,h]
  · intro y ℓ t h
    rw [← eq]
    simp [HeckeTest.op,wordAction,map_sum,map_smul,h,Finset.sum_mul,mul_assoc]
end LiuAssembly.ProperLevi
#print axioms LiuAssembly.ProperLevi.trace_test
