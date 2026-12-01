import New.Congruences.BrumerStark.RibetArtinMap
import Mathlib.Algebra.Algebra.Epi

/-! # The Ribet epimorphism after change to the character order

The class injection and the place generators are used over the original odd group ring.
The resulting map on ∇ extends to the character order by the tensor universal property.
This order of construction also covers nonflat changes of coefficients in (125). -/

namespace ERH.DKRibet

open LinearMap Submodule TensorProduct New.OddPart.RitterWeiss
open scoped MonoidAlgebra

variable {S R G Q V ι L₀ L₁ G₀ G₁ : Type*} [CommRing S] [CommRing R] [Algebra S R]
  [Group G] [CommGroup Q] [Algebra ℤ[Q] S] [Algebra.IsEpi ℤ[Q] S]
  [AddCommGroup V] [Module S V] [Module R V] [IsScalarTower S R V]
  [Fintype ι] [DecidableEq ι] [AddCommGroup L₀] [Module S L₀]
  [AddCommGroup L₁] [Module S L₁] [AddCommGroup G₀] [Module S G₀]
  [AddCommGroup G₁] [Module S G₁]

/-- The middle arrow of DK (125) on R⊗∇, starting with the actual Artin quotient on
the integral odd side. Here S is the original group ring with 2 inverted and projected
to the minus part, or any epimorphic image of the integral group ring with the indicated
unit. The snake calculation at a place is the commutator formula of Appendix A.9;
its multiplier is 2 at complex conjugation. The output describes the map on Artin
classes and on chosen lifts of the places. -/
theorem ribet_nabla_baseChange (P : TateSquare S L₀ L₁ G₀ G₁)
    (π : G →* Q) (hπ : Function.Surjective π) (χ : G →* Sˣ)
    (hχ : ∀ g, algebraMap ℤ[Q] S (MonoidAlgebra.of ℤ Q (π g)) = (χ g : S))
    (H : ι → Subgroup G) (κ : G → V) (lines : ι → V)
    (hk : ∀ g h, κ (g*h) = κ g + (χ g : S) • κ h) (τ : G) (hτ : κ τ = 0)
    (w : Sˣ) (hw : (χ τ : S) - 1 = w)
    (hloc : ∀ v, ∀ g : H v, κ g.val = (χ g.val : S) • (-lines v) - (-lines v))
    (hgen : span R (Set.range κ ∪ Set.range lines) = ⊤)
    (places : ker (onCokernels P) ≃ₗ[S] (∀ v, S ⧸ placeIdeal χ H v))
    (rec : π.ker →* Multiplicative (ker P.glob ⧸ range (onKernels P)))
    (hartin : Function.Surjective rec)
    (heq : ∀ g n, (rec (kernelConjugate π g n)).toAdd = (χ g : S) • (rec n).toAdd)
    (hunr : ∀ n ∈ rec.ker, κ n.val = 0)
    (lift : ι → Nabla P) (hlift : ∀ v, places (placeProjection P (lift v)) = Pi.single v 1)
    (hsnake : ∀ v, ∀ g : H v,
      classInclusion P (rec (kernelCommutator π τ g.val)⁻¹).toAdd =
        (-(w : S)) • (((χ g.val : S) - 1) • lift v)) :
    ∃ β : (R ⊗[S] Nabla P) →ₗ[R] V, Function.Surjective β ∧
      (∀ n : π.ker, β (1 ⊗ₜ classInclusion P (rec n).toAdd) = κ n.val) ∧
      ∀ v, β (1 ⊗ₜ lift v) = -lines v := by
  let A := ker P.glob ⧸ range (onKernels P)
  let : Module ℤ[Q] A := Module.compHom A (algebraMap ℤ[Q] S)
  let : Module ℤ[Q] V := Module.compHom V (algebraMap ℤ[Q] S)
  let : IsScalarTower ℤ[Q] S A := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let : IsScalarTower ℤ[Q] S V := IsScalarTower.of_algebraMap_smul (fun _ _ ↦ rfl)
  let ray (n : π.ker) : A := (rec n).toAdd
  have he (g) (n) : ray (kernelConjugate π g n) = MonoidAlgebra.of ℤ Q (π g) • ray n := by
    rw [← algebraMap_smul S, hχ]
    exact heq g n
  obtain ⟨aZ, aS, har, hten, _, _⟩ := artin_class_map (A := A) π hπ χ hχ κ hk rec hartin he hunr
  let α := aS.comp (TensorProduct.lid' ℤ[Q] S A).symm.toLinearMap
  have ha (n : π.ker) : α (ray n) = κ n.val := by
    simp only [α, comp_apply, LinearEquiv.coe_coe, TensorProduct.lid'_symm_apply, hten]
    exact har n
  let l := reciprocityCocycle π τ w ray
  have hcl := map_reciprocityCocycle π χ κ hk τ hτ w hw ray α ha
  let p := places.toLinearMap.comp (placeProjection P)
  have hex : range (classInclusion P) = ker p := by
    rw [range_classInclusion]
    ext n
    exact places.map_eq_zero_iff.symm
  have hker : ker (classInclusion P) ≤ ker α := by
    rw [LinearMap.ker_eq_bot.mpr (classInclusion_injective P)]
    exact bot_le
  obtain ⟨b, hleft, hplace, _⟩ := lift_class_map_on_places χ H lines (classInclusion P) p hex α
    hker lift hlift (fun v g ↦ by
      refine ⟨l g.val, ?_, ?_⟩
      · have h := hsnake v g
        change classInclusion P (rec (kernelCommutator π τ g.val)⁻¹).toAdd = _ at h
        rw [map_inv] at h
        change classInclusion P (-ray (kernelCommutator π τ g.val)) = _ at h
        rw [map_neg, neg_smul, neg_inj] at h
        dsimp only [l, reciprocityCocycle]
        rw [map_smul, h, ← mul_smul, Units.inv_mul, one_smul]
      · rw [show α (l g.val) = _ from hcl g.val, hloc, sub_smul, one_smul])
  let β := b.liftBaseChange R
  have hb (a : A) : β (1 ⊗ₜ classInclusion P a) = α a :=
    (LinearMap.liftBaseChange_one_tmul R b _).trans (DFunLike.congr_fun hleft a)
  have hv (v) : β (1 ⊗ₜ lift v) = -lines v :=
    (LinearMap.liftBaseChange_one_tmul R b _).trans (hplace v)
  refine ⟨β, LinearMap.range_eq_top.mp ?_, fun n ↦ (hb _).trans (ha n), hv⟩
  rw [eq_top_iff, ← hgen, span_le]
  rintro _ (⟨g,rfl⟩ | ⟨v,rfl⟩)
  · exact ⟨1 ⊗ₜ classInclusion P (l g), (hb _).trans (hcl g)⟩
  · exact ⟨-(1 ⊗ₜ lift v), by simp [hv]⟩

end ERH.DKRibet
