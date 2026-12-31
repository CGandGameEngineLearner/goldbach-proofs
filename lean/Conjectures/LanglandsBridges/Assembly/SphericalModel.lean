import Conjectures.LanglandsBridges.Assembly.SphericalSeed
import Conjectures.LanglandsBridges.Assembly.CentralTransfer
namespace V1Assembly
open LiuInput LiuJordan LiuAssembly LiuSynthesis
noncomputable section
variable {G X W : Type} [Group G] [CommGroup X] [Group W] {K : Subgroup G}
def SphericalSeed.Criteria (s : SphericalSeed K X) (σ : W →* MulAut X) (ht : X → ℕ) : Prop :=
  ∃ (I F : Type) (_ : Field F) (test : I → X → ℤ) (E : MonoidAlgebra ℂ X →+* F),
    Function.Injective E ∧
    let wt := fun x => s.l (s.b x)
    let twist := fun w => MonoidAlgebra.mapDomainAlgHom ℂ ℂ (σ w).toMonoidHom
    (∀ w, ∃ L : (G → F) →ₗ[F] F, L (fun x => E (s.f x)) ≠ 0 ∧
      ∀ (u : s.B) (g : G), L (fun x => E (s.f (x*u.val*g))) =
        E (twist w (s.f u.val)) * L (fun x => E (s.f (x*g)))) ∧
    (∀ x y, (∀ w i, test i (σ w x) ≤ test i y) →
      ht x < ht y ∨ ∃ w, x = σ w y) ∧
    (∀ m, ∃ j, (∃ w, wt j = σ w m) ∧
      ∀ k ∈ K, ∀ i, test i (wt (k*j)) ≤ test i (wt j))

structure SphericalModel {H D : Type} [Group H] [Group D] {β : D →* MulAut H}
    (Y : Realization (ImageGroup β)) (M : Subgroup (ImageGroup β)) (P : StandardPosition M) (fr : D)
    {T : Type} [Group T] (L : Subgroup T) (Λ Ω : Type) [AddCommGroup Λ] [Group Ω] [Fintype Ω] where
  σ : Ω →* MulAut (Multiplicative Λ)
  seed : SphericalSeed L (Multiplicative Λ)
  ht : Multiplicative Λ → ℕ
  stable : ∀ w m, ht (σ w m) = ht m
  criteria : seed.Criteria σ ht
  torus : (Multiplicative Λ →* ℂˣ) → H
  weyl : ∀ s t, (∃ w, ∀ m, s m = t (σ w m)) → Twisted (β fr) (torus s) (torus t)
  label : P.Target → Multiplicative Λ →* ℂˣ
  classify : ∀ m : ↥M, Semi (Y.ι m.val) → m.val.right = β.rangeRestrict fr →
    Twisted (β fr) (torus (label (P.iso m))) (P.iso m).left.val
end
end V1Assembly
