import New.Congruences.BrumerStark.LayerGroupRingIndex
import New.Congruences.FirstOrder.DyadicSaturation
import New.Congruences.FirstOrder.RitterWeissLayerFundamentalBasis
import New.Congruences.FirstOrder.RitterWeissRosterKernelScalar

/-! # The arithmetic kernel determinant in the dyadic annihilation caller

Select one presenting roster and bases of its comparison kernels. The
determinant on these bases generates the Fitting ideal of the cone on the
receiver's literal global and local cocycles. -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate
open NumberField New.BrumerStark LinearMap
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime
local notation "realBase" => maximalRealSubfield E
attribute [local instance] layerRosterBaseAlgebra
variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "arch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _) : arch) : dyadic ⊕ arch)
local notation "S" => orbitDecomposition (F := realBase) dyadic arch i₀
local notation "emb" => orbitEmbedding (F := realBase) dyadic arch i₀
local notation "J" => exceptionalOrbits (F := realBase) dyadic arch
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

private local instance stageKernelGalois : IsGalois realBase H := isGalois_layer_over_real (ℓ := 2) (E := E) b

local notation "α" => New.globalFundamentalClass realBase H
local notation "ha" => fundamentalClass_compatibleAt (F := realBase) (K := H)
variable (q : FinPlace (maximalRealSubfield E))
local notation "localClass" => layerFundamentalLocal (E := E) b
local notation "globalClass" => formationGlobalCocycle α
local notation "comparison" => layerFundamentalCompatible (E := E) b α ha
local notation "ray" => layerPlacesAbove 2 E b q
local notation "old" => localGlobalSquare globalClass S localClass emb comparison (layerResidualCoefficient (E := E) b q)
local notation "idx" => {j : J // j ≠ orbitOf (F := realBase) dyadic arch i₀}
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
attribute [local instance] layerRosterCommGroup
attribute [local instance] layerRosterStabilizerFinite layerRosterTateAdd layerRosterTateModule
attribute [local instance] layerRosterUnitAdd layerRosterUnitModule
local notation "A" => minusGroupRing ℤ_[2] G c
private local instance stageKernelAlgebra : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c
local notation "source" => AssembledModule globalClass S localClass emb comparison (layerResidualCoefficient (E := E) b q)
local notation "receiverZ" => layerGlobalFundamentalCocycle (E := E) b
local notation "receiverP" => layerLocalFundamentalCocycle (E := E) b
local notation "receiverH" => layerCompatibleClasses (E := E) b
local notation "receiverCone(" v ")" => AssembledModule receiverZ S receiverP emb receiverH (layerResidualCoefficient (E := E) b v)

/-- The lower and upper bases come from one actual auxiliary presentation. -/
def IsLayerKernelDeterminant (δ : A) : Prop :=
  ∃ (m : ℕ) (w : Fin m → FinPlace H)
    (hu : ∀ i, Algebra.IsUnramifiedAt (𝓞 realBase) (w i).asIdeal)
    (h : HasFormationDeterminant (E := E) b α ha q w hu),
    δ = rosterKernelScalar b α ha q w hu h

variable [New.HasUnitSubStar E] {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol 2 E η) {sign : ℤˣ} (hsign : (sign : ℤ) = η q.asIdeal)
    (hr : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ q.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)

omit [New.HasUnitSubStar E] in
private theorem fitting_on_receiver (δ : A)
    (hf : GeneratesFitting A (A ⊗[ℤ[G]] source) δ) :
    GeneratesFitting A (A ⊗[ℤ[G]] receiverCone(q)) δ := by
  have hz : globalClass = receiverZ := formationGlobalCocycle_eq_receiver
  have hp : localClass = receiverP := funext fun j ↦ formationLocalCocycle_eq_receiver _
  suffices ∀ (z : New.Z2 (galoisClassRep realBase H))
      (p : ∀ j, New.Z2 (layerExceptionalCoefficient (E := E) b j))
      (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (S j)) (emb j)),
      globalClass = z → localClass = p →
      GeneratesFitting A (A ⊗[ℤ[G]] AssembledModule z S p emb h
        (layerResidualCoefficient (E := E) b q)) δ from
    this receiverZ receiverP receiverH hz hp
  rintro _ _ _ rfl rfl
  exact hf

include hη hsign hr in
private theorem exists_computed_generator :
    ∃ δ : A, IsLayerKernelDeterminant (E := E) b q δ ∧
      GeneratesFitting A (A ⊗[ℤ[G]] receiverCone(q)) δ := by
  have hq : (2 : 𝓞 realBase) ∉ q.asIdeal := by
    intro h
    have bound := hr 2 Nat.prime_two (by simpa using h)
    have pos : 0 < Module.finrank ℚ realBase := Module.finrank_pos
    omega
  obtain ⟨m,w,hw,_,hp⟩ := exists_layer_square_presentation (E := E) b q hq hη
    (hsign ▸ sign.ne_zero) hr (Classical.choice (inferInstance : Nonempty (Sylow 2 G))) ∅
  let hu := fun i ↦ (hw i).2
  let δ := rosterKernelScalar b α ha q w hu hp
  exact ⟨δ,⟨m,w,hu,hp,rfl⟩, fitting_on_receiver b q δ (rosterKernelScalar_fitting b α ha q w hu hp)⟩

/-- A determinant computed on a presenting auxiliary roster of this layer. -/
def layerKernelDeterminant : A :=
  (exists_computed_generator (E := E) b q hη hsign hr).choose

theorem layerKernelDeterminant_computed :
    IsLayerKernelDeterminant (E := E) b q (layerKernelDeterminant (E := E) b q hη hsign hr) :=
  (exists_computed_generator (E := E) b q hη hsign hr).choose_spec.1

/-- The chosen determinant generates the Fitting ideal of the receiver's
module on its literal cocycles. -/
theorem layerKernelDeterminant_fitting :
    GeneratesFitting A (A ⊗[ℤ[G]] receiverCone(q)) (layerKernelDeterminant (E := E) b q hη hsign hr) :=
  (exists_computed_generator (E := E) b q hη hsign hr).choose_spec.2

local notation "word(" θ ")" => (∑ s : G, θ (Subtype.val (layerLabelEquiv (ℓ := 2) b s))⁻¹ • MonoidAlgebra.of ℤ G s)

/-- Divisibility of each smoothed integral word by the determinant computed
on the two arithmetic kernel bases for that layer and smoothing prime. -/
def KernelWordDivisibility : Prop :=
  ∀ (η : Ideal (𝓞 realBase) →* ℤ) (hη : IsRelSymbol 2 E η)
      (v : FinPlace realBase) (a : labels),
      (a.1 : ZMod (2 ^ b)) = (v.q : ZMod (2 ^ b)) →
      ∀ (hsign : (a.2 : ℤ) = η v.asIdeal)
        (hr : ∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ v.asIdeal → Module.finrank ℚ realBase + 1 < r)
        (values : labels → ℂ), (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (values i)) →
      ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = values i - (v.q : ℂ) * values (i * a⁻¹)) →
        layerKernelDeterminant (E := E) b v hη hsign hr ∣ algebraMap ℤ[G] A word(θ)

/-- Arithmetic divisibility supplies the Fitting input of the localized annihilation theorem. -/
theorem localizedAnnihilation_of_kernelDeterminant
    (hdiv : KernelWordDivisibility (E := E) b) :
    LocalizedAnnihilationStatement 2 E b := by
  apply localizedAnnihilation_of_layer_fitting_canonical (E := E) b
  intro η hη v a hlabel hsign hr values hvalues θ hθ
  obtain ⟨gen,eqn⟩ := layerKernelDeterminant_fitting (E := E) b v hη hsign hr
  refine ⟨gen, ?_⟩
  rw [eqn, Ideal.mem_span_singleton]
  exact hdiv η hη v a hlabel hsign hr values hvalues θ hθ

/-- Supply the dyadic input on every physical stage by verifying the single
word-divisibility assertion on those stages. -/
theorem dkswAtTwoInput_of_kernelDeterminants {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (hdiv : ∀ (params : New.Parameters k) (s b : ℕ), KernelWordDivisibility (E := params.E s) b) :
    ERH.DKSWAtTwoInput k := by
  intro params s b _
  exact localizedAnnihilation_of_kernelDeterminant (E := params.E s) b (hdiv params s b)

section SplitPlace
open New.Selmer

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] (P : New.Parameters k) (s b : ℕ)
local notation "K₀" => maximalRealSubfield (P.E s)
local notation "stage" => P.E s

/-- A completely split depleted dyadic place annihilates the smoothed word
in the minus group ring itself, so the actual computed determinant divides it. -/
theorem kernelWordDivisibility_of_split (v : FinPlace K₀) (hv : (2 : 𝓞 K₀) ∈ v.asIdeal)
    (hsplit : decompGroup Gal(New.Ω/K₀) (placeOver v) ≤ (layerPlusSubgroup 2 stage b).toSubgroup) :
    KernelWordDivisibility (E := stage) b := by
  intro η hη q a hlabel hsign hr values hvalues θ hθ
  have hpair (g : Gal(New.Ω/stage)) : θ (layerClass 2 stage b g false) = θ (layerClass 2 stage b g true) := by
    let y := (QuotientGroup.mk (toGalPlus stage g) :
      Gal(New.Ω/K₀) ⧸ (layerPlusSubgroup 2 stage b).toSubgroup)
    have eqn := New.OddPart.DyadicSaturation.coefficients_eq_of_split P s b v hv hsplit hη hlabel hsign hvalues hθ
      y (y * layerPlusConj 2 stage b)
    simpa [y, layerPlusConj, layerPlusEmb_mk, layerPlusHom_toGalPlus, layerPlusHom_conjPlus, layerClass] using eqn
  have signed (u : (New.cyclotomicCharMod (Γ := Gal(New.Ω/stage)) New.Ω (2 ^ b)).range) :
      θ (u.val,1) = θ (-u.val,-1) := by
    obtain ⟨g,hg⟩ := u.property
    simpa [layerClass,hg] using hpair g
  refine ⟨0, ?_⟩
  rw [mul_zero]
  apply (minusGroupRingLayerEquivCyc (ℓ := 2) (E := stage) ℤ_[2] b).injective
  rw [map_zero, minusGroupRingLayerEquivCyc_sum_inv]
  simp [stickelbergerElemSharpR, signed]

/-- At a physical stage only depths without a completely split dyadic
place require an arithmetic determinant comparison. -/
theorem dkswAtTwoInput_of_remaining_kernelDeterminants
    (hdiv : ∀ (params : New.Parameters k) (j n : ℕ),
      (∀ v : FinPlace (maximalRealSubfield (params.E j)), (2 : 𝓞 _) ∈ v.asIdeal →
        ¬ decompGroup Gal(New.Ω/maximalRealSubfield (params.E j)) (placeOver v) ≤
          (layerPlusSubgroup 2 (params.E j) n).toSubgroup) →
      KernelWordDivisibility (E := params.E j) n) : ERH.DKSWAtTwoInput k := by
  apply dkswAtTwoInput_of_kernelDeterminants
  intro params j n
  by_cases hex : ∃ v : FinPlace (maximalRealSubfield (params.E j)), (2 : 𝓞 _) ∈ v.asIdeal ∧
    decompGroup Gal(New.Ω/maximalRealSubfield (params.E j)) (placeOver v) ≤ (layerPlusSubgroup 2 (params.E j) n).toSubgroup
  · obtain ⟨v,hv,hsplit⟩ := hex
    exact kernelWordDivisibility_of_split params j n v hv hsplit
  · exact hdiv params j n fun v hv hs ↦ hex ⟨v,hv,hs⟩

end SplitPlace

end New.OddPart.RitterWeiss.Tate
