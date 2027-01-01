import Laws168
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology Set
open scoped Classical
noncomputable section
variable {r : ℕ} {I J W : Type} [Fintype W]


theorem coefficient_exists (a : Lattice r) :
    ∃ f : (SatTorus r → ℂ) →ₗ[ℂ] ℂ, ∀ b, f (powerFn b) = if b = a then 1 else 0 := by
  let Y := Fin r → Circle
  let T : (Lattice r →₀ ℂ) →ₗ[ℂ] (Y → ℂ) :=
    Finsupp.linearCombination ℂ (fun b : Lattice r => ⇑(frequency b))
  have hi : Function.Injective T :=
    (linearIndependent_monoidHom (Fin r → Circle) ℂ).comp frequency frequency_inj
  obtain ⟨L,hL⟩ := T.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let B : (SatTorus r → ℂ) →ₗ[ℂ] (Y → ℂ) :=
    { toFun := fun g u => g (unitPoint u)
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  refine ⟨(Finsupp.lapply a).comp (L.comp B),fun b => ?_⟩
  have h : L (T (Finsupp.single b 1)) = Finsupp.single b 1 :=
    DFunLike.congr_fun hL _
  have e : T (Finsupp.single b 1) = B (powerFn b) := by
    rw [show T = Finsupp.linearCombination ℂ (fun b : Lattice r => ⇑(frequency b)) from rfl,
      Finsupp.linearCombination_single,one_smul]
    rfl
  rw [e] at h
  change L (B (powerFn b)) a = _
  rw [h,Finsupp.single_apply]
#print axioms coefficient_exists
