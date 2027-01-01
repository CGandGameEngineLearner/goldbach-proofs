import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection
open HFD.Cyclic
namespace CPR

variable {A : Type} [Group A]

def fixed (V : Submodule ℂ (A → ℂ)) (L : Subgroup A) : Submodule ℂ (A → ℂ) :=
  Submodule.ofLinearComb {g | g ∈ V ∧ ∀ a∈L, T a g = g}
    ⟨0,V.zero_mem,fun _ _ => rfl⟩ (by
      intro u hu v hv a b
      refine ⟨V.add_mem (V.smul_mem a hu.1) (V.smul_mem b hv.1),?_⟩
      intro x hx
      change a • T x u + b • T x v = _
      rw [hu.2 x hx, hv.2 x hx])

theorem bound (V : Submodule ℂ (A → ℂ)) (L Δ : Subgroup A)
    (χ : Δ → ℂ) (s : Finset A)
    (hχ : ∀ g∈V, ∀ δ : Δ, ∀ x, g (δ.val*x) = χ δ * g x)
    (hs : ∀ g∈V, (∀ a∈L, T a g = g) → ∀ x, g x ≠ 0 →
      ∃ δ : Δ, ∃ y∈s, ∃ j∈L, x = δ.val*y*j) :
    FiniteDimensional ℂ (fixed V L) ∧ Module.finrank ℂ (fixed V L) ≤ s.card := by
  let W := fixed V L
  let F : W →ₗ[ℂ] (↥s → ℂ) := LinearMap.pi (fun y => (LinearMap.proj y.val).comp W.subtype)
  have hinj : Function.Injective F := by
    rw [← LinearMap.ker_eq_bot,LinearMap.ker_eq_bot']
    intro g hg
    apply Subtype.ext
    funext x
    change g.val x = 0
    by_contra hn
    have hm : g.val ∈ V ∧ ∀ a∈L, T a g.val = g.val := g.property
    obtain ⟨δ,y,hy,j,hj,rfl⟩ := hs g.val hm.1 hm.2 x hn
    have hz : g.val y = 0 := congrFun hg ⟨y,hy⟩
    apply hn
    rw [show g.val (δ.val*y*j) = g.val (δ.val*y) from congrFun (hm.2 j hj) _,hχ _ hm.1,hz,mul_zero]
  haveI := FiniteDimensional.of_injective F hinj
  refine ⟨this,?_⟩
  simpa only [Module.finrank_pi,Fintype.card_coe] using LinearMap.finrank_le_finrank_of_injective hinj

theorem det (V : Submodule ℂ (A → ℂ)) [FiniteDimensional ℂ V] (d : ℕ)
    (hd : Module.finrank ℂ V ≤ d) (v : A → A → ℂ) (hv : ∀ g, v g ∈ V)
    (x g : Fin (d+1) → A) : (Matrix.of fun i j => v (g j) (x i)).det = 0 := by
  let F : V →ₗ[ℂ] (Fin (d+1) → ℂ) := LinearMap.pi (fun i => (LinearMap.proj (x i)).comp V.subtype)
  let col : Fin (d+1) → V := fun j => ⟨_, hv (g j)⟩
  by_contra hn
  have hi : LinearIndependent ℂ col := LinearIndependent.of_comp F
    (Matrix.linearIndependent_cols_of_det_ne_zero hn)
  have hc := hi.fintype_card_le_finrank
  rw [Fintype.card_fin] at hc
  exact (Nat.not_succ_le_self d) (hc.trans hd)
end CPR