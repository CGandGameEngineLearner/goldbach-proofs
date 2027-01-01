import Conjectures.LanglandsBridges.AssemblySatakeTriangularOrbits
import Conjectures.LanglandsBridges.Assembly.LocalScalar
namespace V1Assembly
open Conjectures.LanglandsBridges
set_option maxHeartbeats 3200000
#print axioms AssemblySatakeTriangularOrbits
def Twisted {H : Type} [Group H] (φ : MulAut H) (x y : H) : Prop :=
  ∃ u : H, x = u * y * (φ u)⁻¹

theorem Twisted.join {H : Type} [Group H] {φ : MulAut H} {x y z : H}
    (a : Twisted φ x y) (b : Twisted φ y z) : Twisted φ x z := by
  obtain ⟨u,rfl⟩ := a
  obtain ⟨w,rfl⟩ := b
  exact ⟨u*w,by rw [map_mul,mul_inv_rev]; simp only [mul_assoc]⟩

structure SatakeChart (G Λ W D H : Type) [AddCommGroup Λ] [Group W] [Fintype W]
    [Group D] [Group H] (f : D →* H) where
  frob : MulAut D
  phi : MulAut H
  twist : H
  compat : ∀ g, f (frob g) * twist = twist * phi (f g)
  source : D
  σ : W →* MulAut (Multiplicative Λ)
  poly : G → MonoidAlgebra ℂ (Multiplicative Λ)
  ht : Multiplicative Λ → ℕ
  stable : ∀ w m, ht (σ w m) = ht m
  inv : ∀ j w, MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom (poly j) = poly j
  tri : ∀ m, ∃ j, (poly j).coeff m ≠ 0 ∧ ∀ x, (poly j).coeff x ≠ 0 →
        ht x < ht m ∨ ∃ w, x = σ w m
  torus : (Multiplicative Λ →* ℂˣ) → H
  weyl : ∀ s t, (∃ w, ∀ m, s m = t (σ w m)) → Twisted phi (torus s) (torus t)
  z : Multiplicative Λ →* ℂˣ
  levi : Twisted phi (torus z) (f source * twist)

namespace SatakeChart
variable {G Λ W D H : Type} [AddCommGroup Λ] [Group W] [Fintype W]
  [Group D] [Group H] {f : D →* H} (C : SatakeChart G Λ W D H f)

noncomputable def eval (h : G) (t : Multiplicative Λ →* ℂˣ) : ℂ :=
  MonoidAlgebra.lift ℂ ℂ (Multiplicative Λ) ((Units.coeHom ℂ).comp t) (C.poly h)

theorem evalFormula (h : G) :
    C.eval h C.z = ∑ᶠ l : Λ, (C.poly h).coeff (Multiplicative.ofAdd l) *
      (C.z (Multiplicative.ofAdd l) : ℂ) := by
  unfold eval
  rw [MonoidAlgebra.lift_apply,Finsupp.sum]
  let g := fun m => (C.poly h).coeff m * (C.z m : ℂ)
  change (∑ m ∈ (C.poly h).coeff.support, g m) = ∑ᶠ m, g m
  symm
  apply finsum_eq_sum_of_support_subset
  intro x hx
  apply Finsupp.mem_support_iff.mpr
  intro hz
  exact hx (by simp [g,hz])

theorem twistedTransfer {t : Multiplicative Λ →* ℂˣ}
    (ht : ∃ w, ∀ m, t m = C.z (C.σ w m))
    (s : D) (hs : Twisted C.frob C.source s) :
    Twisted C.phi (C.torus t) (f s * C.twist) := by
  refine (C.weyl t C.z ht).join (C.levi.join ?_)
  obtain ⟨u,hu⟩ := hs
  refine ⟨f u,?_⟩
  rw [hu,map_mul,map_mul,map_inv]
  have eq : (f (C.frob u))⁻¹ * C.twist = C.twist * (C.phi (f u))⁻¹ := by
    rw [inv_mul_eq_iff_eq_mul,← mul_assoc,C.compat,mul_inv_cancel_right]
  simp only [mul_assoc,eq]
#print axioms evalFormula
#print axioms twistedTransfer
end SatakeChart
end V1Assembly
