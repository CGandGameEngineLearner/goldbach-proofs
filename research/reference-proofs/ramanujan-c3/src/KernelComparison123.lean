import FreeLeg123
namespace ResearchSupport.Defs.Ramanujan.C3
open Module WordComparison
noncomputable section
variable {W Δ : Type} [Group W] [Group Δ] {n : ℕ}
  {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
  {A : Type} [Ring A] [Algebra ℂ A] {G J : Subgroup Aˣ}

variable (K : Coefficient G J n → (Fin n → W) → End ℂ V)
    (h : ∀ C D, Arrow C D → ∀ g, K C g = K D g)
    (φ : W →* Δ) (f : V →ₗ[ℂ] U) (T : LegMaps U Δ G J n)
local instance (L : LegMaps U Δ G J n) (C : Coefficient G J n) : AddCommGroup (L.M C) := L.add C
local instance (L : LegMaps U Δ G J n) (C : Coefficient G J n) : Module ℂ (L.M C) := L.linear C

theorem kernel_comparison (he : ∀ C g x, threeSteps T (φ ∘ g) C (f x) = f (K C g x)) :
    LegComparison φ f (kernelLeg K h) T := by
  intro C
  let t : ((Fin n → W) →₀ V) →ₗ[ℂ] T.M C :=
    Finsupp.lsum ℂ (fun g => (T.act C (φ ∘ g)).comp ((T.create C).comp f))
  have et (g : Fin n → W) (x : V) :
      t (Finsupp.single g x) = T.act C (φ ∘ g) (T.create C (f x)) := by
    unfold t
    rw [Finsupp.lsum_single]; rfl
  refine ⟨t,?_,?_,?_⟩
  · intro x
    change t (Finsupp.single 1 x) = _
    rw [et,show φ ∘ (1 : Fin n → W) = 1 from map_one (onTuple φ),map_one];rfl
  · intro a
    change ∀ y : (Fin n → W) →₀ V, t (freeAction a y) = T.act C (φ ∘ a) (t y)
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | single b x =>
      rw [free_single,et,et,show φ ∘ (a*b) = (φ ∘ a)*(φ ∘ b) from map_mul (onTuple φ) a b,map_mul]
      rfl
  · change ∀ y : (Fin n → W) →₀ V, T.annihilate C (t y) = f (Finsupp.lsum ℂ (K C) y)
    intro y
    induction y using Finsupp.induction_linear with
    | zero => simp
    | add _ _ ha hb => simp only [map_add,ha,hb]
    | single b x => rw [et,Finsupp.lsum_single];exact he C b x

#print axioms kernel_comparison
