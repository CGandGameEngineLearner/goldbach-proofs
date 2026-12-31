import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Shift
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.LegRange
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Rigid
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Reduction

namespace GD
variable {k F L Ω I : Type} [Field k] [Fintype k] [Field F] [Algebra k F]
    [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsAlgClosed L]
    (t : F) (u : I → L →ₐ[k] Ω) (φ : L ≃ₐ[k] L)
    (W : Subgroup ((L ≃ₐ[k] L) × Multiplicative ℤ))
    (D : Subgroup ((Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)))
    (hφ : ∀ z, φ z = z ^ Fintype.card k)
    (hW : ∀ w, w ∈ W ↔ ((∀ a : F, w.1 (algebraMap F L a) = algebraMap F L a) ∧
        ∀ z : L, IsAlgebraic k z → w.1 z = (φ ^ (-w.2.toAdd)) z))
    (hd : ∀ d : Multiplicative ℤ, ∃ w : W, w.val.2 = d)
    (hD : ∀ g, g ∈ D ↔ (∀ z : Ω, IsAlgebraic k z → g.1 z = z) ∧
      ∀ i a, g.1 (u i (algebraMap F L a)) = u i ((φ ^ (g.2 i).toAdd) (algebraMap F L a)))


include hW hd hD hφ in
set_option maxHeartbeats 400000 in
theorem kernel [Fintype I] [Nonempty I] [Algebra.EssFiniteType k F]
    (hL : ∀ z : L, IsAlgebraic (Algebra.adjoin k {algebraMap F L t}) z)
    (hx : IsTranscendenceBasis k (fun i => u i (algebraMap F L t)))
    (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E]
    [FiniteDimensional ℚ_[ℓ] E] (n : ℕ) (ρ : D →* Matrix (Fin n) (Fin n) E)
    (hc : ∀ ε : ℝ, 0 < ε → ∃ S : Finset Ω, ∀ g : D, g.val.2 = 1 →
      (∀ z ∈ S, g.val.1 z = z) → ∀ a b, ‖(ρ g - 1) a b‖ < ε)
    (g : D) (hg : g.val.2 = 1) (hu : ∀ i z, g.val.1 (u i z) = u i z) : ρ g = 1 := by
  classical
  let x := fun i => u i (algebraMap F L t)
  by_contra hne
  obtain ⟨z,S,hz,hS⟩ := reduction (algebraMap F L) t u
    (fun y => hx.isAlgebraic.isAlgebraic y) φ D hD ℓ E n ρ hc g hg hne
  apply hz
  refine inductLegs x hx z ?_ g.val.1 ?_
  · intro i a hi hb
    let B := cl (k := k) x {i}ᶜ
    haveI : IsAlgClosed B := by
      change IsAlgClosed (algebraicClosure (IntermediateField.adjoin k (x '' {i}ᶜ)) Ω)
      exact IsAlgClosure.isAlgClosed (IntermediateField.adjoin k (x '' {i}ᶜ))
    obtain ⟨d,σ,hb',hs,he⟩ := shift t u φ W D hφ hW hd hD hL hx i
    obtain ⟨T,hT⟩ := orbitFix t u φ D hD i S z hS d σ he
    refine rigid B (x i) (cl_compl_trans x hx i) (cl_compl_alg x hx i)
      σ hb' hs z T hT a hb ?_
    intro y hy
    apply hi
    rwa [mem_cl_iff,Set.image_singleton]
  · intro i y hy
    rw [mem_cl_iff,Set.image_singleton] at hy
    obtain ⟨a,rfl⟩ := legRange (algebraMap F L t) (u i) y hy
    exact hu i a

end GD
