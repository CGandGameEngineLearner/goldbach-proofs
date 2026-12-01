import New.Congruences.FirstOrder.RitterWeissArchJoinLayer
import New.Congruences.FirstOrder.RitterWeissStageScalarCaller
import Lib.General.Algebra.FittingIdealTensor

/-!
# The real places on minus parts: the factor `2 ^ r`, and the receiver's divisibility

Brumer–Stark formalisation, lane T1 (ORDER-0019-erh-27, task E-BS-TWO): the base change of
`fitt_layer_markedArch_univ` (`RitterWeissArchJoinLayer.lean`) to the minus group ring
`A = ℤ_2[G] / (c + 1)` of a dyadic layer, in the form consumed by the receiver's caller
`dkswAtTwoInput_of_kernelDeterminants` (`RitterWeissStageScalarCaller.lean`).

* `algebraMap_of_minusScalar`: the complex conjugation is `-1` in the minus group ring;
* `New.Selmer.fitt_baseChange_mul_pow`: an identity `Fitt M = Fitt N · (x) ^ n` survives base
  change;
* `fitt_minus_layer_markedArch_univ`: over `A`,
  `Fitt (A ⊗ ∇ with all infinite places marked) = Fitt (A ⊗ ∇ with none marked) · (2) ^ r`,
  `r` the number of infinite places of `E⁺` — the factor `2 ^ r` between the two forms of the
  main theorem of Dasgupta–Kakde–Silliman–Wang (arXiv:2310.16399, Lemma 2.5 and Remark 2.8);
* `layerKernelDeterminant_dvd_iff_mem_unmarked`: an element is divisible by the receiver's
  determinant `layerKernelDeterminant` if and only if it lies in
  `Fitt (A ⊗ ∇ with no infinite place marked) · (2) ^ r`;
* `kernelWordDivisibility_iff_unmarked`: the receiver's binder `KernelWordDivisibility` in that
  form.

So the receiver's binder `KernelWordDivisibility` is EQUIVALENT to: every smoothed word lies in
`Fitt (A ⊗ ∇ with no infinite place marked) · (2) ^ r`.  That membership is the inclusion of
Ribet's method at `2` on the square with the real places unmarked; it is NOT proved here.
-/

noncomputable section

namespace New.Selmer

open scoped TensorProduct

/-- An identity `Fitt M = Fitt N · (x) ^ n` survives base change. -/
theorem fitt_baseChange_mul_pow {R R' : Type} [CommRing R] [CommRing R'] [Algebra R R']
    {M N : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
    [AddCommGroup N] [Module R N] [Module.Finite R N] (x : R) (n : ℕ)
    (h : fitt R M = fitt R N * Ideal.span {x} ^ n) :
    fitt R' (R' ⊗[R] M) = fitt R' (R' ⊗[R] N) * Ideal.span {algebraMap R R' x} ^ n := by
  rw [fitt_baseChange, fitt_baseChange, h, Ideal.map_mul, Ideal.map_pow, Ideal.map_span,
    Set.image_singleton]

end New.Selmer

namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark LinearMap
open scoped TensorProduct MonoidAlgebra DiscreteCoefficients Classical NumberField.AdeleRing

/-- **The complex conjugation is `-1` in the minus group ring.** -/
theorem algebraMap_of_minusScalar {D : Type} [CommGroup D] (O : Type) [CommRing O] (c : D) :
    letI : Algebra ℤ[D] (minusGroupRing O D c) := minusScalarAlgebra O c
    algebraMap ℤ[D] (minusGroupRing O D c) (MonoidAlgebra.of ℤ D c) = -1 := by
  let : Algebra ℤ[D] (minusGroupRing O D c) := minusScalarAlgebra O c
  rw [eq_neg_iff_add_eq_zero]
  have h : (MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O)).toRingHom (MonoidAlgebra.of ℤ D c) =
      MonoidAlgebra.single c (1 : O) := by
    simp [MonoidAlgebra.of_apply]
  change Ideal.Quotient.mk _
    ((MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O)).toRingHom (MonoidAlgebra.of ℤ D c)) + 1 = 0
  rw [h, ← map_one (Ideal.Quotient.mk _), ← map_add]
  exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span rfl)

variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
attribute [local instance] layerRosterDyadicPrime layerRosterBaseAlgebra
variable (b : ℕ)
local notation "realBase" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "G" => H ≃ₐ[realBase] H
local notation "conj" => layerAction (ℓ := 2) (E := E) b (1 : Gal(New.Ω / E)) true
local notation "dyadic" => dyadicPlaces (E := E) b
local notation "allArch" => (Finset.univ : Finset (InfinitePlace H))
local notation "noArch" => (∅ : Finset (InfinitePlace H))
local notation "i₀" => (Sum.inr (Subtype.mk (layerRealPlace (ℓ := 2) (E := E) b)
  (Finset.mem_univ _) : allArch) : dyadic ⊕ allArch)
private local instance archJoinMinusGalois : IsGalois realBase H :=
  isGalois_layer_over_real (ℓ := 2) (E := E) b
attribute [local instance] layerRosterCommGroup
attribute [local instance] layerRosterOldUpperAdd layerRosterOldUpperModule
attribute [local instance] layerRosterOldLowerAdd layerRosterOldLowerModule
variable (q : FinPlace (maximalRealSubfield E))
local notation "smoothing" => layerPlacesAbove 2 E b q
local notation "A" => minusGroupRing ℤ_[2] G conj
private local instance archJoinMinusAlgebra : Algebra ℤ[G] A := minusScalarAlgebra ℤ_[2] conj

private abbrev minusUpper (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') :=
  let w := markedArchPlace dyadic i₀ A' j
  (Rep.ind (MulAction.stabilizer G w).subtype
    (Rep.of (action (localFundamentalCocycle realBase w)))).ρ.asModule

private abbrev minusLower (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') :=
  let w := markedArchPlace dyadic i₀ A' j
  (Rep.ind (MulAction.stabilizer G w).subtype
    (Rep.of (Representation.leftRegular ℤ (MulAction.stabilizer G w)))).ρ.asModule

private local instance minusUpperAdd (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') : AddCommGroup (minusUpper b A' j) :=
  inferInstance
private local instance minusUpperModule (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') : Module ℤ[G] (minusUpper b A' j) :=
  inferInstance
private local instance minusLowerAdd (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') : AddCommGroup (minusLower b A' j) :=
  inferInstance
private local instance minusLowerModule (A' : Finset (InfinitePlace H))
    (j : exceptionalOrbits (F := realBase) dyadic A') : Module ℤ[G] (minusLower b A' j) :=
  inferInstance

local notation "unmarked" => markedArchSquare dyadic i₀ noArch smoothing
  (dyadicPlaces_stable (E := E) b) (layerNoArch_stable (E := E) b)
  (layerSmoothing_stable (E := E) b q)
local notation "marked" => markedArchSquare dyadic i₀ allArch smoothing
  (dyadicPlaces_stable (E := E) b) (layerAllArch_stable (E := E) b)
  (layerSmoothing_stable (E := E) b q)

/-- **The real places on minus parts.**  Over `A = ℤ_2[G] / (c + 1)`:
`Fitt (A ⊗ ∇ with all infinite places marked) = Fitt (A ⊗ ∇ with none marked) · (2) ^ r`. -/
theorem fitt_minus_layer_markedArch_univ (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    [Module.Finite ℤ[G] (Nabla (unmarked))] [Module.Finite ℤ[G] (Nabla (marked))] :
    New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla (marked)) =
      New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla (unmarked)) *
        Ideal.span {(2 : A)} ^ Fintype.card (InfinitePlace realBase) := by
  have h := New.Selmer.fitt_baseChange_mul_pow (R' := A) (MonoidAlgebra.of ℤ G conj - 1)
    (Fintype.card (InfinitePlace realBase)) (fitt_layer_markedArch_univ (E := E) b q hq)
  have e : algebraMap ℤ[G] A (MonoidAlgebra.of ℤ G conj - 1) = -2 := by
    rw [map_sub, map_one, algebraMap_of_minusScalar ℤ_[2] conj]
    ring
  rw [e, Ideal.span_singleton_neg] at h
  exact h

/-- Transport of a Fitting generator along an equality of squares. -/
private theorem generatesFitting_of_eq {L₀ L₁ G₀ G₁ : Type} [AddCommGroup L₀] [Module ℤ[G] L₀]
    [AddCommGroup L₁] [Module ℤ[G] L₁] [AddCommGroup G₀] [Module ℤ[G] G₀] [AddCommGroup G₁]
    [Module ℤ[G] G₁] {P Q : TateSquare ℤ[G] L₀ L₁ G₀ G₁} (e : P = Q) (δ : A)
    (h : GeneratesFitting A (A ⊗[ℤ[G]] Nabla Q) δ) : GeneratesFitting A (A ⊗[ℤ[G]] Nabla P) δ := by
  subst e
  exact h

variable [New.HasUnitSubStar E] {η : Ideal (𝓞 (maximalRealSubfield E)) →* ℤ}
    (hη : IsRelSymbol 2 E η) {sign : ℤˣ} (hsign : (sign : ℤ) = η q.asIdeal)
    (hr : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ q.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r)

include hη hsign hr in
/-- **The receiver's divisibility is a membership on the square with no infinite place marked.**
An element of `A` is divisible by the determinant `layerKernelDeterminant` of the receiver's caller
if and only if it lies in `Fitt (A ⊗ ∇ with no infinite place marked) · (2) ^ r`. -/
theorem layerKernelDeterminant_dvd_iff_mem_unmarked (hq : (2 : 𝓞 realBase) ∉ q.asIdeal)
    [Module.Finite ℤ[G] (Nabla (unmarked))] {x : A} :
    layerKernelDeterminant (E := E) b q hη hsign hr ∣ x ↔
      x ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla (unmarked)) *
        Ideal.span {(2 : A)} ^ Fintype.card (InfinitePlace realBase) := by
  have hfin : Module.Finite ℤ[G] (Nabla (marked)) :=
    have := finite_layer_markedArch_univ (E := E) b q hq
    Module.Finite.of_restrictScalars_finite ℤ _ _
  obtain ⟨gen, eqn⟩ := generatesFitting_of_eq b (markedArchSquare_full_layer (E := E) b q) _
    (layerKernelDeterminant_fitting (E := E) b q hη hsign hr)
  constructor
  · intro h
    rw [← fitt_minus_layer_markedArch_univ (E := E) b q hq]
    rw [← Ideal.mem_span_singleton, ← eqn] at h
    exact h
  · intro hx
    rw [← fitt_minus_layer_markedArch_univ (E := E) b q hq] at hx
    rw [← Ideal.mem_span_singleton, ← eqn]
    exact hx

omit [IsCMField E] [Algebra E Ω] [New.HasUnitSubStar E] in
/-- A smoothing place of large residue characteristic is not dyadic. -/
theorem two_notMem_of_large
    (hr : ∀ r : ℕ, r.Prime → (r : 𝓞 (maximalRealSubfield E)) ∈ q.asIdeal →
      Module.finrank ℚ (maximalRealSubfield E) + 1 < r) : (2 : 𝓞 realBase) ∉ q.asIdeal := by
  intro h
  have bound := hr 2 Nat.prime_two (by simpa using h)
  have pos : 0 < Module.finrank ℚ realBase := Module.finrank_pos
  omega

local notation "labels" => (ZMod (2 ^ b))ˣ × ℤˣ
local notation "word(" θ ")" =>
  (∑ s : G, θ (Subtype.val (layerLabelEquiv (ℓ := 2) b s))⁻¹ • MonoidAlgebra.of ℤ G s)
local notation "unmarkedAt(" v ")" => markedArchSquare dyadic i₀ noArch (layerPlacesAbove 2 E b v)
  (dyadicPlaces_stable (E := E) b) (layerNoArch_stable (E := E) b)
  (layerSmoothing_stable (E := E) b v)

/-- **The receiver's binder on the square with no infinite place marked.**
`KernelWordDivisibility`, the hypothesis of `dkswAtTwoInput_of_kernelDeterminants`, holds if and
only if every smoothed integral word lies in `Fitt (A ⊗ ∇ with no infinite place marked) · (2) ^ r`
— the source's `Θ^# / 2 ^ r ∈ Fitt` on the pair with the real places in `Σ'`.  The right-hand
side is the statement that Ribet's method at `2` has to produce; it is not proved here. -/
theorem kernelWordDivisibility_iff_unmarked :
    KernelWordDivisibility (E := E) b ↔
      ∀ (η : Ideal (𝓞 realBase) →* ℤ) (_ : IsRelSymbol 2 E η)
        (v : FinPlace realBase) (a : labels),
        (a.1 : ZMod (2 ^ b)) = (v.q : ZMod (2 ^ b)) → (a.2 : ℤ) = η v.asIdeal →
        (∀ r : ℕ, r.Prime → (r : 𝓞 realBase) ∈ v.asIdeal → Module.finrank ℚ realBase + 1 < r) →
        ∀ values : labels → ℂ, (∀ i, IsDirichletValue (classCoeff 2 η b i) 0 (values i)) →
        ∀ θ : labels → ℤ, (∀ i, (θ i : ℂ) = values i - (v.q : ℂ) * values (i * a⁻¹)) →
        ∀ [Module.Finite ℤ[G] (Nabla (unmarkedAt(v)))],
          algebraMap ℤ[G] A word(θ) ∈ New.Selmer.fitt A (A ⊗[ℤ[G]] Nabla (unmarkedAt(v))) *
            Ideal.span {(2 : A)} ^ Fintype.card (InfinitePlace realBase) := by
  constructor
  · intro h η hη v a hlabel hsign hr values hvalues θ hθ _
    exact (layerKernelDeterminant_dvd_iff_mem_unmarked (E := E) b v hη hsign hr
      (two_notMem_of_large (E := E) v hr)).1 (h η hη v a hlabel hsign hr values hvalues θ hθ)
  · intro h η hη v a hlabel hsign hr values hvalues θ hθ
    have hq := two_notMem_of_large (E := E) v hr
    have hfin : Module.Finite ℤ[G] (Nabla (unmarkedAt(v))) :=
      have := finite_layer_markedArch_empty (E := E) b v hq
      Module.Finite.of_restrictScalars_finite ℤ _ _
    exact (layerKernelDeterminant_dvd_iff_mem_unmarked (E := E) b v hη hsign hr hq).2
      (h η hη v a hlabel hsign hr values hvalues θ hθ)

end New.OddPart.RitterWeiss.Tate
