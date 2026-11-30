import Mathlib.LinearAlgebra.TensorProduct.Lift
import New.Congruences.FirstOrder.LayerThetaArtinReading
import New.Congruences.BrumerStark.LayerGroupRingIndex
import New.Congruences.BrumerStark.DyadicConeIndex

/-! # The integral ray bound after projecting the odd layer

The supported character order is a quotient of the p-adic minus group ring.
Tensoring its quotient map is surjective even when projection loses injectivity.
-/

noncomputable section
namespace New.OddPart.SelmerLayer.LayerRibetDatum

open New NumberField New.BrumerStark New.OddPart.RitterWeiss.Tate ERH.DKRibet LinearMap
open scoped MonoidAlgebra TensorProduct

/-- Integral relations whose scalars vanish in the character order can be
imposed on the class group before taking its supported quotient. -/
private theorem tensorCard_dvd_quotient {A S N : Type} [CommRing A] [CommRing S] [Algebra A S]
    [AddCommGroup N] [Module A N] (I : Ideal A) (h : I ≤ RingHom.ker (algebraMap A S)) :
    Nat.card (S ⊗[A] N) ∣ Nat.card (S ⊗[A] (N ⧸ (I • (⊤ : Submodule A N)))) := by
  let K := I • (⊤ : Submodule A N)
  let t := TensorProduct.mk A S N 1
  have hk : K ≤ ker t := Submodule.smul_le.mpr fun a ha x _ ↦ by
    rw [mem_ker, map_smul, ← IsScalarTower.algebraMap_smul S a, RingHom.mem_ker.mp (h ha), zero_smul]
  let f := (K.liftQ t hk).liftBaseChange S
  let q := K.mkQ.baseChange S
  have id : f ∘ₗ q = LinearMap.id := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro a x
    change a • (1 ⊗ₜ[A] x) = a ⊗ₜ[A] x
    exact (TensorProduct.tmul_eq_smul_one_tmul a x).symm
  exact AddSubgroup.card_dvd_of_surjective (f := f.toAddMonoidHom)
    (fun x ↦ ⟨q x, DFunLike.congr_fun id x⟩)

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
attribute [local instance] ribetLayerCommGroup layerBaseAlgebra layerRealAlgebra
local notation "G" => RibetLayerGroup p E b
local notation "L" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b))
local notation "c" => layerConjugation p E b
local notation "A" => ℤ[G]
local notation "B" => ℤ_[p][L]
local notation "C" => minusGroupRing ℤ_[p] G c
local notation "σ" => layerMinusSpecialization p E b
private local instance : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
private local instance : Algebra A C := minusScalarAlgebra ℤ_[p] c
private local instance : Algebra A B := (σ).toAlgebra

/-- The actual specialization used by the ordinary layer is the integral
structure map of the p-adic minus group ring in cyclotomic coordinates. -/
theorem minusEquiv_specialization (r : A) :
    minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ_[p] b (algebraMap A C r) = σ r := by
  let e := minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ_[p] b
  have basis (x : G) : e (algebraMap A C (MonoidAlgebra.of ℤ G x)) = σ (MonoidAlgebra.of ℤ G x) := by
    have hb : algebraMap A C (MonoidAlgebra.of ℤ G x) =
        Ideal.Quotient.mk _ (MonoidAlgebra.single x (1 : ℤ_[p])) := by
      change Ideal.Quotient.mk _ (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ ℤ_[p]) (MonoidAlgebra.single x 1)) = _
      rw [MonoidAlgebra.mapAlgHom_single, map_one]
    rw [hb, layerMinusSpecialization_of]
    unfold e minusGroupRingLayerEquivCyc
    simp only [AlgEquiv.trans_apply]
    rw [minusGroupRingCongr_mk_single]
    change minusGroupRingProdUnitsIntEquiv ℤ_[p] L
      (Ideal.Quotient.mk _ (MonoidAlgebra.single (layerAutEquivCycProd b x) 1)) = _
    rw [minusGroupRingProdUnitsIntEquiv_mk_single, mul_one]
    obtain ⟨g,ε,rfl⟩ := exists_layerAction b x
    cases ε <;> simp [layerAutEquivCycProd_layerAction_false,layerAutEquivCycProd_layerAction_true,
      layerOverCM_action,layerLabelEquiv_apply,layerClass]
  change e (algebraMap A C r) = _
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single x z =>
    have hz : MonoidAlgebra.single x z = z • MonoidAlgebra.of ℤ G x := by
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.smul_single]
    rw [hz, map_zsmul, map_zsmul, map_zsmul, basis]

variable (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)
local notation "J" => LayerRibetDatum.nonzeroOrbits D M
local notation "π" => CyclicRoster.project (LayerRibetDatum.cyclic D) J
local notation "R" => orbitCharGroupRing ℤ_[p] L (fun i : J ↦ CyclicRoster.Coeff (Subtype.val i))
  (fun i ↦ CyclicRoster.reading (LayerRibetDatum.cyclic D) (Subtype.val i))
private local instance : Algebra A R := ((π).comp σ).toAlgebra

/-- Projection to any supported family gives a quotient of the p-primary
part of the integral minus coinvariants, for the actual layer action. -/
theorem supportedTensor_card_dvd (N : Type) [AddCommGroup N] [Module A N] [Finite N] :
    Nat.card (R ⊗[A] N) ∣ p ^ (Nat.card (N ⧸ normImage c N)).factorization p := by
  let e := minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ_[p] b
  let f : C →+* R := (π).comp e.toRingHom
  let l : C →ₗ[A] R :=
    { f.toAddMonoidHom with
      map_smul' := fun r x ↦ by
        rw [Algebra.smul_def, Algebra.smul_def]
        change f (algebraMap A C r * x) = (π) (σ r) * f x
        rw [map_mul]
        exact congrArg (fun y ↦ (π) y * f x) (minusEquiv_specialization r) }
  have onto : Function.Surjective l :=
    (orbitCharEvalToRing_surjective ℤ_[p] L _ _).comp e.surjective
  let : Finite (N ⧸ normImage c N) := Finite.of_surjective _ (normImage c N).mkQ_surjective
  have d := AddSubgroup.card_dvd_of_surjective (f := (l.rTensor N).toAddMonoidHom) (rTensor_surjective N onto)
  rw [Nat.card_congr (minusModuleCoefficientLinear ℤ_[p] c N).toEquiv,
    card_padicInt_tensor_finite_eq_pow_factorization] at d
  exact d

/-- Bound the supported quotient after imposing any integral norm relations
annihilated by every supported reading on this layer. -/
theorem supportedTensor_card_dvd_of_relations (N : Type) [AddCommGroup N] [Module A N] [Finite N]
    (I : Ideal A) (h : I ≤ RingHom.ker (algebraMap A R)) :
    let Q := N ⧸ (I • (⊤ : Submodule A N))
    Nat.card (R ⊗[A] N) ∣ p ^ (Nat.card (Q ⧸ normImage c Q)).factorization p := by
  let : Finite (N ⧸ (I • (⊤ : Submodule A N))) := Finite.of_surjective _ (I • (⊤ : Submodule A N)).mkQ_surjective
  exact (tensorCard_dvd_quotient (N := N) I h).trans (D.supportedTensor_card_dvd M _)

/-- If the imposed relations already contain 1+c, the remaining integral
quotient is minus and its p-primary order bounds the supported tensor. -/
theorem supportedTensor_card_dvd_of_minus_relations (N : Type) [AddCommGroup N] [Module A N] [Finite N]
    (I : Ideal A) (h : I ≤ RingHom.ker (algebraMap A R)) (hc : 1 + MonoidAlgebra.of ℤ G c ∈ I) :
    Nat.card (R ⊗[A] N) ∣ p ^ (Nat.card (N ⧸ (I • (⊤ : Submodule A N)))).factorization p := by
  let K := I • (⊤ : Submodule A N)
  let Q := N ⧸ K
  have zero : normImage c Q = ⊥ := by
    apply le_antisymm _ bot_le
    rintro _ ⟨x,rfl⟩
    obtain ⟨y,rfl⟩ := K.mkQ_surjective x
    change K.mkQ y + MonoidAlgebra.of ℤ G c • K.mkQ y = 0
    rw [← K.mkQ.map_smul, ← K.mkQ.map_add]
    apply (Submodule.Quotient.mk_eq_zero _).mpr
    simpa only [add_smul, one_smul] using
      (Submodule.smul_mem_smul hc (show y ∈ (⊤ : Submodule A N) from Submodule.mem_top))
  have d := D.supportedTensor_card_dvd_of_relations M N I h
  change _ ∣ p ^ (Nat.card (Q ⧸ normImage c Q)).factorization p at d
  rwa [Nat.card_congr ((normImage c Q).quotEquivOfEqBot zero).toEquiv] at d

end New.OddPart.SelmerLayer.LayerRibetDatum
