import PeriodicGenerated
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel
noncomputable section
open scoped Classical
variable {A I : Type} [Group A] [Finite I] (Γ : I → Subgroup A) (Ξ K : Subgroup A)

theorem family_generated (hz : Ξ ≤ Subgroup.center A)
    (S : Submodule ℂ (I → A → ℂ))
    (hS : ∀ i t, Pi.single i (deltaCell (Γ i) Ξ K t) ∈ S)
    (x : I → A → ℂ) (hx : ∀ i, PeriodicLevel (Γ i) Ξ K (x i)) : x ∈ S := by
  let := Fintype.ofFinite I
  have hh (i : I) : Pi.single i (x i) ∈ S :=
    periodic_generated (Γ i) Ξ K hz (S.comap (LinearMap.single ℂ (fun _ : I => A → ℂ) i))
      (hS i) (x i) (hx i)
  have e : ∑ i, Pi.single i (x i) = x := by
    funext i
    rw [Finset.sum_apply,Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      exact Pi.single_eq_of_ne hj.symm _
    · simp
  rw [← e]
  exact S.sum_mem fun i _ => hh i
