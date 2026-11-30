import Lib.CM.IntegralKernelFibre
import Lib.Shimura.AbelianScheme.FiniteMultiplication
import Lib.Shimura.CongruenceRelation.KernelReduction

/-! # Degree of multiplication on the fibres of a uniformised abelian scheme -/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat Module CartesianMonoidalCategory AddMonObj
open scoped TensorProduct MonoidalCategory

namespace New.CMGoodReduction

variable {O V : Type} [CommRing O] [ValuativeArc O] [FinComplexSpace V]
    {A : Over (Spec (of O))} [IsAbelianScheme A]

private theorem generic_torsion_card (U : Uniformisation A V) {n : ℕ} (hn : n ≠ 0) :
    Nat.card {y : specOver O ℂ ⟶ A // y ≫ (n • 𝟙 A) = 0} = n ^ (finrank ℂ V * 2) := by
  let b := ValuativeArc.genericPt (O := O)
  let e : (𝟙_ (Over (Spec (of O))) ⟶ A) ≃ (Over.mk b ⟶ A) :=
    Equiv.ofBijective _ (bijective_restrict_genericPt (A := A))
  have compat (s : 𝟙_ (Over (Spec (of O))) ⟶ A) : n • s = 0 ↔ e s ≫ (n • 𝟙 A) = 0 := by
    change n • s = 0 ↔ (toUnit (Over.mk b) ≫ s) ≫ (n • 𝟙 A) = 0
    rw [comp_nsmul, Category.comp_id, ← comp_nsmul]
    have zero : toUnit (Over.mk b) ≫ (0 : 𝟙_ (Over (Spec (of O))) ⟶ A) = 0 := comp_zero ..
    rw [← zero]
    exact e.injective.eq_iff.symm
  let count (f : Spec (of ℂ) ⟶ Spec (of O)) :=
    Nat.card {y : Over.mk f ⟶ A // y ≫ (n • 𝟙 A) = 0}
  calc
    _ = count b := congrArg count (ValuativeArc.genericPt_eq (O := O)).symm
    _ = _ := (Nat.card_congr (e.subtypeEquiv compat).symm).trans (U.card_torsion hn)

/-- The kernel ring of multiplication on any field fibre has degree
computed by the same integral uniformisation. Cartier separation on the
complex fibre and flatness account for all inseparable multiplicities. -/
theorem exists_nsmul_fibre_degree (U : Uniformisation A V) {n : ℕ} (hn : n ≠ 0)
    {k : Type} [Field k] (b : O →+* k)
    {B : Over (Spec (of k))} [AddObj B] [ModuleObj ℤ B]
    {j : (Over.map (specMap b)).obj B ⟶ A} (H : IsGroupBaseChange (R := ℤ) (specMap b) j) :
    ∃ (C₀ : CommAlgCat k) (i₀ : specOver k C₀ ⟶ B),
      Variety.IsFiniteKernelRing (n • 𝟙 B) C₀ i₀ ∧ finrank k C₀ = n ^ (finrank ℂ V * 2) := by
  let : Algebra O k := b.toAlgebra
  let := ValuationRing.isLocalRing O
  have hfin := Variety.isFinite_nsmul_id A hn
  have : IsAdditive (n • 𝟙 A) := isAdditive_of_universal (by simp [comp_nsmul, smul_add])
  have hiso := Variety.isIsogeny_of_locallyQuasiFinite (n • 𝟙 A) inferInstance
    (IsAbelianScheme.nsmul_surjective n hn)
  obtain ⟨S, i, K⟩ := Variety.exists_finite_kernel_ring (f := n • 𝟙 A) hfin
  let := K.finite
  let := K.flat
  have : Module.Free O S := Module.free_of_flat_of_isLocalRing
  have KI : Variety.IsFiniteKernelRing ((n : ℤ) • 𝟙 A) S i := by simpa using K
  obtain ⟨i₀, K₀, -⟩ := scalar_kernel_baseChange H (n : ℤ) KI
  refine ⟨.of k (k ⊗[O] S), i₀, by simpa only [Nat.cast_smul_eq_nsmul] using K₀, ?_⟩
  let pb := Variety.isGroupBaseChange_counit (O := ℤ) (specMap (algebraMap O ℂ)) (A := A)
  obtain ⟨iC, KC, -⟩ := scalar_kernel_baseChange pb (n : ℤ) KI
  let := KC.isClosedImmersion
  have hm := Over.mono_of_mono_left iC
  let D := ℂ ⊗[O] S
  let : Fintype (D →ₐ[ℂ] ℂ) := Fintype.ofFinite _
  let ev := LinearMap.pi (fun f : D →ₐ[ℂ] ℂ ↦ f.toLinearMap)
  have hinj : Function.Injective ev := by
    apply LinearMap.ker_eq_bot.mp
    apply LinearMap.ker_eq_bot'.mpr
    intro s hs
    by_contra nz
    obtain ⟨f, hf⟩ := Variety.cartier ℂ hm
      (fun x y z ↦ KC.exists_comp_eq _ (by simp [KC.comp_eq_zero, add_comp, AddGrpObj.sub_comp])) nz
    exact hf (congrFun hs f)
  calc
    _ = finrank ℂ D := by change finrank k (k ⊗[O] S) = finrank ℂ (ℂ ⊗[O] S)
                          rw [finrank_baseChange, finrank_baseChange]
    _ = Nat.card (D →ₐ[ℂ] ℂ) := le_antisymm
      (by simpa [Nat.card_eq_fintype_card] using LinearMap.finrank_le_finrank_of_injective hinj)
      (card_algHom_le_finrank ℂ D ℂ)
    _ = Nat.card (S →ₐ[O] ℂ) := Nat.card_congr (AlgHom.liftEquiv O ℂ S ℂ).symm
    _ = _ := (Nat.card_congr (kernelPointsEquiv ℂ _ K)).trans (generic_torsion_card U hn)

end New.CMGoodReduction
