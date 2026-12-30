import AmbientAction
namespace ResearchSupport.Defs.Ramanujan.C3
open Module
noncomputable section
variable {U W M X : Type} [AddCommGroup U] [Module ℂ U] [FiniteDimensional ℂ U]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup M] [Module ℂ M]
  [TopologicalSpace X] {ℓ : ℕ} [Fact ℓ.Prime] (ι : PadicAlgCl ℓ ≃+* ℂ)

theorem matrix_continuity (E : M →ₗ[ℂ] (U →ₗ[ℂ] W)) (he : Function.Injective E)
    (a : X → M) (hc : ∀ u : U, ∀ l : Module.Dual ℂ W,
      Continuous fun x => ι.symm (l (E (a x) u))) (f : Module.Dual ℂ M) :
    Continuous fun x => ι.symm (f (a x)) := by
  let b := Module.finBasis ℂ U
  let I := Fin (finrank ℂ U)
  let A : M →ₗ[ℂ] (I → W) := LinearMap.pi fun i => (LinearMap.applyₗ (b i)).comp E
  have hi : Function.Injective A := by
    intro x y h
    exact he (b.ext fun i => congrFun h i)
  obtain ⟨B,hB⟩ := A.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hi)
  let l : I → Module.Dual ℂ W := fun i =>
    (f.comp B).comp (LinearMap.single ℂ (fun _ : I => W) i)
  have decomp (z : M) : f z = ∑ i : I, l i (E z (b i)) := by
    have hs : A z = ∑ i : I, LinearMap.single ℂ (fun _ : I => W) i (E z (b i)) := by
      funext j
      rw [Finset.sum_apply, Finset.sum_eq_single j]
      · simp [A]
      · intro i _ hn
        simp [Pi.single_eq_of_ne (Ne.symm hn)]
      · simp
    have hz : B (A z) = z := DFunLike.congr_fun hB z
    calc
      f z = (f.comp B) (A z) := by rw [LinearMap.comp_apply,hz]
      _ = _ := by rw [hs,map_sum]; rfl
  simp_rw [decomp,map_sum]
  exact continuous_finsetSum _ fun i _ => hc (b i) (l i)

#print axioms matrix_continuity
