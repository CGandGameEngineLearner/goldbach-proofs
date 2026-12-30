import OrbitReturn122
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
variable {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ} {n : ℕ}
  {U V Γ : Type} [AddCommGroup U] [Module ℂ U] [Group Γ]
  [AddCommGroup V] [Module ℂ V] (f : V →ₗ[ℂ] U) (T : LegMaps U Γ G J n)
  (C : Coefficient G J n)

local instance (L : LegMaps U Γ G J n) (D : Coefficient G J n) : AddCommGroup (L.M D) := L.add D
local instance (L : LegMaps U Γ G J n) (D : Coefficient G J n) : Module ℂ (L.M D) := L.linear D

def levelLeg (hf : Function.Injective f) (hs : LevelStable f T) : LegMaps V Γ G J n where
  M D := legOrbit f T D
  add _ := inferInstance
  linear _ := inferInstance
  create := legStart f T
  act := legOrbitAction f T
  annihilate D := legReturn f T D hf hs
  natural D E h := by
    obtain ⟨a,ha,hb,hc⟩ := T.natural D E h
    have hm : ∀ y ∈ legOrbit f T D, a y ∈ legOrbit f T E := by
      intro y hy
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨g,x,rfl⟩ := hy
        rw [hb,ha]
        exact leg_mem f T E g x
      | zero => simp
      | add _ _ _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
      | smul _ _ _ hx => rw [map_smul]; exact Submodule.smul_mem _ _ hx
    refine ⟨a.restrict hm,fun x => Subtype.ext (ha (f x)),fun g y => Subtype.ext (hb g y.val),?_⟩
    intro y
    apply hf
    rw [leg_return_eq,leg_return_eq]
    exact hc y.val

theorem level_compare (hf : Function.Injective f) (hs : LevelStable f T) :
    LegComparison (MonoidHom.id _) f (levelLeg f T hf hs) T := by
  intro D
  exact ⟨(legOrbit f T D).subtype,fun _ => rfl,fun _ _ => rfl,
    fun y => (leg_return_eq f T D hf hs y).symm⟩

#print axioms level_compare
