import Mathlib
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Kernel
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Generic
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Weil
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Continuity

theorem Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
      [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
      [IsScalarTower (Polynomial k) (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F] [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F],
    (∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x) →
    ∀ (L : Type) [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
      [IsAlgClosure F L] (I : Type) [Fintype I] [Nonempty I],
    let t := algebraMap (RatFunc k) F RatFunc.X
    let j := algebraMap F L
    let q := Fintype.card k
    ∃ (φ : L ≃ₐ[k] L) (W : Subgroup ((L ≃ₐ[k] L) × Multiplicative ℤ)),
      (∀ z, φ z = z ^ q) ∧
      (∀ w, w ∈ W ↔ ((∀ a : F, w.1 (j a) = j a) ∧
        ∀ z : L, IsAlgebraic k z → w.1 z = (φ ^ (-(Multiplicative.toAdd w.2))) z)) ∧
      (∀ d : Multiplicative ℤ, ∃ w : W, w.val.2 = d) ∧
      (∃ (Ω : Type) (_ : Field Ω) (_ : Algebra k Ω) (_ : IsAlgClosed Ω)
        (u : I → L →ₐ[k] Ω),
        (∀ i h z, IsAlgebraic k z → u i z = u h z) ∧
        AlgebraicIndependent k (fun i => u i (j t)) ∧
        ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => u i (j t)))) z) ∧
      ∀ (Ω : Type) [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] (u : I → L →ₐ[k] Ω),
      (∀ i h z, IsAlgebraic k z → u i z = u h z) →
      AlgebraicIndependent k (fun i => u i (j t)) →
      (∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => u i (j t)))) z) →
      ∃ (D : Subgroup ((Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ))) (π : D →* (I → W)),
        (∀ g, g ∈ D ↔ (∀ z : Ω, IsAlgebraic k z → g.1 z = z) ∧
          ∀ i a, g.1 (u i (j a)) = u i ((φ ^ Multiplicative.toAdd (g.2 i)) (j a))) ∧
        Function.Surjective π ∧
        (∀ g i, (π g i).val.2 = g.val.2 i ∧
          ∀ z : L, u i ((π g i).val.1 z) =
            g.val.1 (u i ((φ ^ (-(Multiplicative.toAdd (g.val.2 i)))) z))) ∧
        (∀ g : D, π g = 1 ↔ ∀ i z, g.val.1 (u i z) = u i z) ∧
        ∀ (ℓ : ℕ) [Fact ℓ.Prime], ¬ ℓ ∣ q →
        ∀ (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
          (n : ℕ) (ρ : D →* Matrix (Fin n) (Fin n) E),
        (∀ ε : ℝ, 0 < ε → ∃ S : Finset Ω, ∀ g : D, g.val.2 = 1 →
          (∀ z ∈ S, g.val.1 z = z) → ∀ a b, ‖(ρ g - 1) a b‖ < ε) →
        ∃! r : (I → W) →* Matrix (Fin n) (Fin n) E,
          (∀ g, r (π g) = ρ g) ∧
          ∀ ε : ℝ, 0 < ε → ∃ S : Finset L, ∀ w : I → W,
            (∀ i, (w i).val.2 = 1) → (∀ i, ∀ z ∈ S, (w i).val.1 z = z) →
            ∀ a b, ‖(r w - 1) a b‖ < ε) := by
  classical
  intro k F _ _ _ _ _ _ _ _ _ _ hconst L _ _ _ _ _ I _ _ t j q
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  haveI : Algebra.EssFiniteType k F := GD.finiteFunc
  obtain ⟨φ,W,hφ,hW,hd⟩ := GD.weil k F hconst L
  refine ⟨φ,W,hφ,hW,hd,GD.generic k F hconst L I,?_⟩
  intro Ω _ _ _ u hc hi ha
  have hL := GD.basisFunc k F L
  obtain ⟨D,π,hD,hsur,hπ,hker⟩ := GD.fullGroup u φ W hW hφ t hL hc hi ha
  refine ⟨D,π,hD,hsur,hπ,hker,?_⟩
  intro ℓ _ _ E _ _ _ n ρ hρ
  have he (g : D) (i : I) : (π g i).val.2 = g.val.2 i ∧
      (g.val.2 = 1 → ∀ z, u i ((π g i).val.1 z) = g.val.1 (u i z)) := by
    refine ⟨(hπ g i).1,fun h z => ?_⟩
    have e := (hπ g i).2 z
    rw [h] at e
    change u i ((π g i).val.1 z) = g.val.1 (u i ((φ ^ (-(0 : ℤ))) z)) at e
    simpa only [neg_zero,zpow_zero,AlgEquiv.one_apply] using e
  have hf (a : Ω ≃ₐ[k] Ω) (h : ∀ i z, a (u i z) = u i z) : (a,1) ∈ D := by
    apply (hD _).mpr
    constructor
    · intro z hz
      obtain ⟨y,rfl,_⟩ := GD.constantIn (u (Classical.arbitrary I)) z hz
      exact h _ _
    · intro i y
      change a (u i (j y)) = u i ((φ ^ (0 : ℤ)) (j y))
      rw [zpow_zero]
      exact h i _
  refine DGL.descent u (j t) ha W D π hsur he hf hker ρ ?_ hρ
  intro g hg
  have hg0 : g.val.2 = 1 := by
    funext i
    have hd' := (hπ g i).1.symm
    rw [hg] at hd'
    exact hd'
  have haL : ∀ z : L, IsAlgebraic (Algebra.adjoin k {j t}) z := by
    have h := hL.isAlgebraic
    rw [Set.range_const] at h
    exact h.isAlgebraic
  have hx := hi.isTranscendenceBasis_iff_isAlgebraic.mpr ⟨ha⟩
  exact GD.kernel t u φ W D hφ hW hd hD haL hx ℓ E n ρ hρ g hg0 ((hker g).mp hg)
