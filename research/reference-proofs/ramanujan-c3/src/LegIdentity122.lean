import LegTest122
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
  {U V Γ : Type} [AddCommGroup U] [Module ℂ U] [Group Γ]
  [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] U) (T : LegMaps U Γ G J n)
  (C : Coefficient G J n)

local instance (L : LegMaps U Γ G J n) (D : Coefficient G J n) : AddCommGroup (L.M D) := L.add D
local instance (L : LegMaps U Γ G J n) (D : Coefficient G J n) : Module ℂ (L.M D) := L.linear D

theorem identity_on_orbit (S : LegMaps V Γ G J n) (h : LegComparison (MonoidHom.id _) f S T)
    (a : Fin n → Γ) (he : S.act C a = 1) (g : Fin n → Γ) (x : V) :
    T.act C (a*g) (T.create C (f x)) = T.act C g (T.create C (f x)) := by
  obtain ⟨t,hc,ha,_⟩ := h C
  have ht (u : Fin n → Γ) :
      t (S.act C u (S.create C x)) = T.act C u (T.create C (f x)) := by
    rw [ha,hc]
    rfl
  rw [← ht,← ht,map_mul,he,one_mul]
#print axioms identity_on_orbit
