import LevelLeg122
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
  {U V Γ : Type} [AddCommGroup U] [Module ℂ U] [Group Γ]
  [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] U) (T : LegMaps U Γ G J n)
  (C : Coefficient G J n)

local instance (L : LegMaps U Γ G J n) (D : Coefficient G J n) : AddCommGroup (L.M D) := L.add D
local instance (L : LegMaps U Γ G J n) (D : Coefficient G J n) : Module ℂ (L.M D) := L.linear D

theorem orbit_trivial_iff (hf : Function.Injective f) (hs : LevelStable f T)
    (a : Fin n → Γ) :
    (levelLeg f T hf hs).act C a = 1 ↔
      ∀ (g : Fin n → Γ) (x : V), T.act C (a*g) (T.create C (f x)) =
        T.act C g (T.create C (f x)) := by
  simp only [map_mul,mul_apply_eq_comp]
  constructor
  · intro h g x
    let y : legOrbit f T C := ⟨_,leg_mem f T C g x⟩
    have e : legOrbitAction f T C a y = y := DFunLike.congr_fun h y
    exact congrArg Subtype.val e
  intro h
  apply LinearMap.ext
  intro y
  apply Subtype.ext
  change T.act C a (show legOrbit f T C from y).val = (show legOrbit f T C from y).val
  have aux : ∀ z ∈ legOrbit f T C, T.act C a z = z := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨g,x,rfl⟩ := hz
      exact h g x
    | zero => simp
    | add _ _ _ _ hx hy => rw [map_add,hx,hy]
    | smul _ _ _ hx => rw [map_smul,hx]
  exact aux _ (show legOrbit f T C from y).property

theorem level_stable_iff (hf : Function.Injective f) :
    LevelStable f T ↔ ∃ S : LegMaps V Γ G J n, LegComparison (MonoidHom.id _) f S T := by
  refine ⟨fun hs => ⟨_,level_compare f T hf hs⟩,?_⟩
  rintro ⟨S,h⟩ D g x
  exact ⟨threeSteps S g D x,(transport_three_steps h D g x).symm⟩

#print axioms orbit_trivial_iff
#print axioms level_stable_iff
