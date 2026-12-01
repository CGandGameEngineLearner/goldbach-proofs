import New.Congruences.FirstOrder.RitterWeissLayerGroup
import New.Congruences.FirstOrder.RitterWeissMinusCoefficients
import New.Congruences.FirstOrder.RitterWeissLowerKernel

/-!
# The dyadic idèlic character conclusion from the minus Fitting ideal

Use the full Galois group of the layer over the real base, the native
smoothed class coefficients, and the coefficient ring ℤ₂[G]/(1+c).
The Fitting formulation is independent of any choice of presentation.
The direct determinant criterion uses surjectivity on the displayed
square. DKSW Lemma 4.9 proves surjectivity after adjoining sufficiently
many auxiliary unramified places.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark LinearMap
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients Classical

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
local instance : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩
local notation "realBase" => maximalRealSubfield E
local instance (b : ℕ) : Algebra realBase (layerField 2 E b) := layerBaseAlgebra b
open scoped IsMulCommutative in
local instance (b : ℕ) : CommGroup (layerField 2 E b ≃ₐ[realBase] layerField 2 E b) := by
  refine { (inferInstance : Group (layerField 2 E b ≃ₐ[realBase] layerField 2 E b)) with mul_comm := ?_ }
  let := isAbelianGalois_layer_over_real (ℓ := 2) (E := E) b
  exact mul_comm

variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "c" => layerAction (ℓ := 2) b (1 : Gal(New.Ω / E)) true
local notation "A" => minusGroupRing ℤ_[2] G c
local instance : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] c
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "arch" => (Finset.univ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b) (Finset.mem_univ _) : arch) : dyadic ⊕ arch)
local notation "S" => orbitDecomposition (F := realBase) dyadic arch i₀
local notation "emb" => orbitEmbedding (F := realBase) dyadic arch i₀
local notation "J" => exceptionalOrbits (F := realBase) dyadic arch
local notation "j₀" => orbitOf (F := realBase) dyadic arch i₀
local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ

private abbrev coefficientAtOrbit (j : J) := orbitLocalRep (F := realBase) dyadic arch i₀ j
private abbrev stabilizerAtOrbit (j : J) := S j
private abbrev embeddingAtOrbit (j : J) := emb j

variable (z : New.Z2 (galoisClassRep (maximalRealSubfield E) (layerField 2 E b)))
  (p : ∀ j, New.Z2 (coefficientAtOrbit (E := E) b j))
  (h : ∀ j, CompatibleClasses (p j) z (subgroupIncl (stabilizerAtOrbit (E := E) b j))
    (embeddingAtOrbit (E := E) b j))

local notation "cone(" q ")" => AssembledModule z S p emb h (layerResidualCoefficient (E := E) b q)
local notation "sq(" q ")" => localGlobalSquare z S p emb h (layerResidualCoefficient (E := E) b q)
local notation "word(" θ ")" => (∑ s : G, θ (Subtype.val (layerLabelEquiv (ℓ := 2) b s))⁻¹ • MonoidAlgebra.of ℤ G s)

private theorem inverseClass_mem_fitt (q : FinPlace realBase) (θ : labels → ℤ)
    [Module.Finite A (A ⊗[ℤ[G]] cone(q))]
    (hm : algebraMap ℤ[G] A word(θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone(q))) :
    algebraMap ℤ[G] A (inverseClassTheta (E := E) b θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone(q)) := by
  let P : ℤ[G] → Prop := fun r ↦ algebraMap ℤ[G] A r ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone(q))
  exact Eq.mpr (congrArg P (inverseClassTheta_eq_sum_galois (E := E) b θ)) hm

private theorem inverseClass_kills (q : FinPlace realBase) (θ : labels → ℤ)
    (hm : ∃ hf : Module.Finite A (A ⊗[ℤ[G]] cone(q)), haveI := hf
      algebraMap ℤ[G] A word(θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone(q))) :
    ∀ t : cone(q), (1 : ℤ_[2]) ⊗ₜ[ℤ] (Submodule.Quotient.mk
      (inverseClassTheta (E := E) b θ • t) : cone(q) ⧸ normImage c (cone(q))) = 0 := by
  obtain ⟨hf, hθ⟩ := hm
  let := hf
  exact minus_tmul_eq_zero_of_mem_fitt ℤ_[2] c (cone(q)) (inverseClassTheta (E := E) b θ)
    (inverseClass_mem_fitt b z p h q θ hθ)

/-- The dyadic localization theorem from membership of the smoothed integral
word in the Fitting ideal over the native minus group ring. -/
theorem localizedAnnihilation_of_layer_fitting
    (hfit : ∀ η : Ideal (𝓞 realBase) →* ℤ, IsRelSymbol 2 E η →
      ∀ (q : FinPlace realBase) (q₀ : labels),
      (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)) → (q₀.2 : ℤ) = η q.asIdeal →
      (∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) →
      ∀ v : labels → ℂ, (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (v i)) →
      ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = v i - (q.q : ℂ) * v (i * q₀⁻¹)) →
      ∃ hf : Module.Finite A (A ⊗[ℤ[G]] cone(q)),
        haveI := hf
        algebraMap ℤ[G] A word(θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone(q))) :
    LocalizedAnnihilationStatement 2 E b :=
  localizedAnnihilation_of_layer_cone (E := E) b z p h fun η hη q q₀ hq₁ hq₂ hr v hv θ hθ ↦
    inverseClass_kills (E := E) b z p h q θ (hfit η hη q q₀ hq₁ hq₂ hr v hv θ hθ)

private abbrev lowerTermAt (j : J) := (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule
private abbrev upperTermAt (j : J) := (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule
local instance : ∀ j, AddCommGroup (lowerTermAt (E := E) b j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[G] (lowerTermAt (E := E) b j) := fun _ ↦ inferInstance
local instance : ∀ j, AddCommGroup (upperTermAt b p j) := fun _ ↦ inferInstance
local instance : ∀ j, Module ℤ[G] (upperTermAt b p j) := fun _ ↦ inferInstance

/-- Supply the membership used by the dyadic theorem from divisibility by
the determinant of the actual arithmetic kernel differential. The lower
basis uses the orbit of the distinguished infinite place. -/
theorem layer_fitting_of_upperDet (q : FinPlace realBase) (θ : labels → ℤ)
    (hv : Function.Surjective (sq(q)).v)
    (V : Module.Basis {j : J // j ≠ j₀} A (A ⊗[ℤ[G]] ker (sq(q)).v))
    (hd : let B := lowerKernelBasis z S p emb h (layerResidualCoefficient (E := E) b q) j₀
      (toMatrix V (B.baseChange A) ((kernelDifferential (sq(q))).baseChange A)).det ∣
        algebraMap ℤ[G] A word(θ)) :
    ∃ hf : Module.Finite A (A ⊗[ℤ[G]] cone(q)),
      haveI := hf
      algebraMap ℤ[G] A word(θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] cone(q)) := by
  let u := layerResidualCoefficient (E := E) b q
  let B := lowerKernelBasis z S p emb h u j₀
  let : Module.Finite ℤ[G] (ker (sq(q)).b) := Module.Finite.of_basis B
  let : Module.Finite ℤ[G] (cone(q)) := Module.Finite.of_surjective (fromKernelCokernel (sq(q)))
    (fromKernelCokernel_surjective (sq(q)) hv)
  refine ⟨inferInstance, ?_⟩
  rw [fitt_nabla_baseChange_of_upperBasis z S p emb h u A j₀ hv V, Ideal.mem_span_singleton]
  exact hd

/-- The native dyadic endpoint in determinant form. Both bases refer to the
same selected orbit complement, and the supplied upper basis lives over the
dyadic minus ring. -/
theorem localizedAnnihilation_of_layer_upperDet
    (hd : ∀ η : Ideal (𝓞 realBase) →* ℤ, IsRelSymbol 2 E η →
      ∀ (q : FinPlace realBase) (q₀ : labels),
      (q₀.1 : ZMod (2 ^ b)) = (q.q : ZMod (2 ^ b)) → (q₀.2 : ℤ) = η q.asIdeal →
      (∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ q.asIdeal → Module.finrank ℚ realBase + 1 < r) →
      ∀ v : labels → ℂ, (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (v i)) →
      ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = v i - (q.q : ℂ) * v (i * q₀⁻¹)) →
      Function.Surjective (sq(q)).v ∧
      ∃ V : Module.Basis {j : J // j ≠ j₀} A (A ⊗[ℤ[G]] ker (sq(q)).v),
      let B := lowerKernelBasis z S p emb h (layerResidualCoefficient (E := E) b q) j₀
      (toMatrix V (B.baseChange A) ((kernelDifferential (sq(q))).baseChange A)).det ∣
        algebraMap ℤ[G] A word(θ)) : LocalizedAnnihilationStatement 2 E b := by
  apply localizedAnnihilation_of_layer_fitting b z p h
  intro η hη q q₀ h₁ h₂ hr v hval θ hθ
  obtain ⟨hs, V, hdet⟩ := hd η hη q q₀ h₁ h₂ hr v hval θ hθ
  exact layer_fitting_of_upperDet b z p h q θ hs V hdet

end New.OddPart.RitterWeiss.Tate
