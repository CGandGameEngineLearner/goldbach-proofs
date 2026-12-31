import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Group
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.InductBase

namespace GD
variable {k F L Ω I : Type} [Field k] [Fintype k] [Field F] [Algebra k F]
   [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
   [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [Fintype I]

theorem finiteFunc [Algebra (RatFunc k) F] [IsScalarTower k (RatFunc k) F]
    [FunctionField k F] : Algebra.EssFiniteType k F := by
  classical
  haveI : Algebra.EssFiniteType k (RatFunc k) :=
    IntermediateField.fg_top_iff.mp ⟨{RatFunc.X},by rw [Finset.coe_singleton,RatFunc.adjoin_X]⟩
  exact Algebra.EssFiniteType.comp k (RatFunc k) F

theorem finiteGround [Algebra.EssFiniteType k F] (u : I → L →ₐ[k] Ω) :
    ∃ T : Finset Ω, ∀ g : Ω ≃ₐ[k] Ω, (∀ x ∈ T, g x = x) →
      ∀ i a, g (u i (algebraMap F L a)) = u i (algebraMap F L a) := by
  classical
  obtain ⟨s,hs⟩ := IntermediateField.fg_top k F
  refine ⟨Finset.univ.biUnion (fun i : I => s.image (fun a => u i (algebraMap F L a))),?_⟩
  intro g hg i a
  have h : a ∈ IntermediateField.adjoin k (s : Set F) := by rw [hs]; trivial
  induction h using IntermediateField.adjoin_induction with
  | mem x hx => exact hg _ (Finset.mem_biUnion.mpr
      ⟨i,Finset.mem_univ _,Finset.mem_image.mpr ⟨x,hx,rfl⟩⟩)
  | algebraMap x => rw [← IsScalarTower.algebraMap_apply k F L,(u i).commutes,g.commutes]
  | add _ _ _ _ h j => simp only [map_add,h,j]
  | mul _ _ _ _ h j => simp only [map_mul,h,j]
  | inv _ _ h => simp only [map_inv₀,h]

theorem constCl (x : I → Ω) (s : Set I) (y : Ω) (hy : IsAlgebraic k y) :
    y ∈ cl (k := k) x s :=
  mem_algebraicClosure_iff.mpr (hy.tower_top (L := IntermediateField.adjoin k (x '' s)))

variable (t : F) (u : I → L →ₐ[k] Ω) (φ : L ≃ₐ[k] L)
    (D : Subgroup ((Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)))
    (hD : ∀ g, g ∈ D ↔ (∀ z : Ω, IsAlgebraic k z → g.1 z = z) ∧
      ∀ i a, g.1 (u i (algebraMap F L a)) = u i ((φ ^ (g.2 i).toAdd) (algebraMap F L a)))

include hD in
theorem orbitFix [Algebra.EssFiniteType k F]
    (i : I) (S : Finset Ω) (z : Ω)
    (H : ∀ h : D, h.val.2 = 1 → (∀ y ∈ S, h.val.1 y = y) →
      ∀ d : D, h.val.1 (d.val.1 z) = d.val.1 z)
    (d : D) (σ : Ω ≃ₐ[k] Ω) (he : ∀ y, σ y = (d.val.1 y) ^ Fintype.card k) :
    let B := cl (k := k) (fun l => u l (algebraMap F L t)) {i}ᶜ
    ∃ T : Finset Ω, ∀ τ : Ω ≃ₐ[B] Ω, τ (u i (algebraMap F L t)) = u i (algebraMap F L t) →
      (∀ y ∈ T, τ y = y) → ∀ n : ℕ, τ ((σ ^ n) z) = (σ ^ n) z := by
  classical
  intro B
  obtain ⟨T,hT⟩ := finiteGround (F := F) u
  refine ⟨S ∪ T,?_⟩
  intro τ _ hτ n
  let a := τ.restrictScalars k
  have ha : (a,(1 : I → Multiplicative ℤ)) ∈ D := by
    apply (hD _).mpr
    constructor
    · intro y hy
      exact τ.commutes (⟨y,constCl _ _ y hy⟩ : B)
    · intro l x
      change a (u l (algebraMap F L x)) = u l ((φ ^ (0 : ℤ)) (algebraMap F L x))
      rw [zpow_zero]
      exact hT a (fun y hy => hτ y (Finset.mem_union_right _ hy)) l x
  let h : D := ⟨(a,1),ha⟩
  have H' := H h rfl (fun y hy => hτ y (Finset.mem_union_left _ hy)) (d^n)
  change τ ((d^n).val.1 z) = (d^n).val.1 z at H'
  have e (m : ℕ) : (σ ^ m) z = ((d^m).val.1 z) ^ (Fintype.card k ^ m) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ',AlgEquiv.mul_apply,he,ih,map_pow,← pow_mul,pow_succ (Fintype.card k),pow_succ' d]
      rfl
  rw [e,map_pow,H']
end GD
