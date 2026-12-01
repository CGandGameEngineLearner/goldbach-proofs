import New.Congruences.FirstOrder.LayerConductorTheta
import Lib.General.Geometry.GaloisCovers
import Lib.PadicHodge.PeriodRings.Ainf

/-!
# The Euler factors between the two Stickelberger elements of the layer

Let `D : LayerRibetDatum p E b` be a datum of the layer `H_b = E(μ_{p^b})` over `F = E⁺` (fields
of the tower: `E/E⁺` unramified at the finite places). The element `D.thetaSharp` of the odd
Brumer–Stark statement is depleted at every prime over `p`; the Stickelberger element
`D.conductorTheta` of the keystone theorem (Dasgupta–Kakde, *Ann. of Math.* 197 (2023),
Theorem 3.3) is depleted only at the primes dividing the conductor. This file proves

`D.thetaSharp = ∏_{v | p, v ∤ 𝔠} (1 - [Frob_v])^# · (D.conductorTheta)^#`

in the integral group ring `ℤ_p[Γ]` (`thetaSharp_eq_prod_mul`), in the form of the field
`analytic` of `RibetLayerPresentation` with `smoothing = 1` (`conductor_analytic`), from the
two families of readings and the joint injectivity of the character orbits.

* `eq_of_forall_fieldReading`: the readings at the character orbits separate `ℤ_p[Γ]`;
* `fieldReading_conductorTheta`: the Artin readings of `D.conductorTheta`;
* `conductorPlaces_subset`: the primes dividing the conductor lie over `p`;
* `unramFrob`, `preEuler`, `fieldReading_preEuler`: the factor `1 - σ[Frob_v]⁻¹` at a prime
  not dividing the conductor, and its readings `1 - ψ(v)`;
* `involution_thetaSharp_eq_prod_mul`, `thetaSharp_eq_prod_mul`, `conductorCount`,
  `conductorEuler`, `conductor_analytic`.

For `ERH.DasguptaKakdeOddInput` (fields `theta`, `count`, `euler`, `smoothing`, `analytic` of
`D.Presentation` at the level of the conductor).
-/

noncomputable section

namespace New.OddPart.SelmerLayer

open New NumberField ERH.DKRibet New.BrumerStark New.OddPart.RitterWeiss.Tate New.Selmer
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient New.BrumerStark.OrdinaryFamily
open scoped MonoidAlgebra

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

local notation "F" => maximalRealSubfield E
local notation "layer" => layerField p E b
local notation "G" => RibetLayerGroup p E b

attribute [local instance] layerBaseAlgebra isAbelianGalois_layer_over_real ribetLayerCommGroup

private local instance : @IsScalarTower F layer Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := layer) (A := Ω) fun _ ↦ rfl

private local instance : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : Nat.Prime p).ne_zero⟩

local notation "𝔠" => layerRibetConductor p E b
local notation "h𝔠" => ribetConductor_ne_zero (maximalRealSubfield E) (layerField p E b)

namespace LayerRibetDatum

variable (D : LayerRibetDatum (p := p) (E := E) (b := b))

local notation "LayerGroup" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b))
local notation "σ" => layerMinusSpecialization p E b
local notation "B" => ℤ_[p][LayerGroup]
local notation "Orbit" => CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) D.generator
local notation "U" => layerPlusSubgroup p E b

/-- **The readings at the character orbits separate the integral group ring.** -/
theorem eq_of_forall_fieldReading (ι : PadicAlgCl p →+* ℂ) {x y : B}
    (h : ∀ j : Orbit, ι (D.fieldReading j x) = ι (D.fieldReading j y)) : x = y := by
  rw [← sub_eq_zero]
  have hv : ∀ j : Orbit, CyclicRoster.valueAt D.cyclic j (x - y) = 0 := by
    intro j
    have h1 : D.fieldReading j (x - y) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact ι.injective (h j)
    exact Subtype.val_injective h1
  refine CyclicRoster.project_joint (K := PadicAlgCl p) D.cyclic Set.univ (x - y) ?_ ?_
  · refine Subtype.ext (funext fun i ↦ ?_)
    rw [CyclicRoster.project_value]
    exact hv i.val
  · refine Subtype.ext (funext fun i ↦ ?_)
    rw [CyclicRoster.project_value]
    exact hv i.val

/-- **The Artin readings of the Stickelberger element at the level of the conductor.** -/
theorem fieldReading_conductorTheta [HasUnitSubStar E] (ι : PadicAlgCl p →+* ℂ) (j : Orbit) :
    ι (D.fieldReading j D.conductorTheta) =
      layerEulerReading p E b D.q (conductorPlaces p E b) (D.orbitArtinCharacter ι j) := by
  let e := (CyclicRoster.Coeff j).val.comp (CyclicRoster.valueAt D.cyclic j)
  exact (D.thetaValue_conductorTheta ι e).trans
    (D.thetaValue_eq_layerEulerReading (inverseCharacter e ι) _ fun t ↦
      (D.orbitArtinCharacter_inverse ι j t).symm)

omit D in
/-- The primes dividing the conductor of the layer lie over `p` (fields of the tower). -/
theorem conductorPlaces_subset [HasUnitSubStar E] :
    conductorPlaces p E b ⊆ layerPrimesOver p E := by
  intro v hv
  rw [mem_layerPrimesOver_iff]
  by_contra hp
  have htop := layerRibetConductor_coprime p E b v hp
  have hle : 𝔠 ≤ v.asIdeal := (narrowModulus_support_iff F 𝔠 h𝔠 v).1 hv
  exact v.isPrime.ne_top ((sup_eq_left.2 hle).symm.trans htop)

variable (p E b) in
/-- The Artin image of the class of a prime not dividing the conductor: its Frobenius in the
layer (and `1` at the primes dividing the conductor). -/
def unramFrob (v : FinPlace F) : G :=
  ((rayIdealClass F 𝔠 h𝔠 v.asIdeal).map (conductorArtin p b E)).getD 1

variable (p E b) in
/-- The Euler factor `1 - σ[Frob_v]⁻¹` of the minus group ring, before the involution. -/
def preEuler (v : FinPlace F) : B := 1 - σ (MonoidAlgebra.of ℤ G (unramFrob p b E v)⁻¹)

/-- **The readings of the Euler factor at a prime not dividing the conductor**: `1 - ψ(v)` for
the Artin character `ψ` of the orbit. -/
theorem fieldReading_preEuler (ι : PadicAlgCl p →+* ℂ) (j : Orbit) {v : FinPlace F}
    (hv : v ∉ conductorPlaces p E b) :
    ι (D.fieldReading j (preEuler p b E v)) =
      1 - QZChar.artinHeckeChar (pullbackQZChar U (D.orbitArtinCharacter ι j)) v.asIdeal := by
  let e := (CyclicRoster.Coeff j).val.comp (CyclicRoster.valueAt D.cyclic j)
  let ηc : G →* ℂ := inverseCharacter e ι
  let η₀ : RayIdealClass F 𝔠 h𝔠 →* ℂ := ηc.comp (conductorArtin p b E)
  let χ := pullbackQZChar U (D.orbitArtinCharacter ι j)
  have same (g : Gal(Ω/F)) : η₀ ((exists_hilbert_ray_projection F 𝔠 h𝔠).choose g) =
      (qzToComplex (QZChar.toHom χ g) : ℂ) := by
    change ηc (((conductorArtin p b E).comp (exists_hilbert_ray_projection F 𝔠 h𝔠).choose) g) = _
    rw [ribetConductorArtin_projection, pullbackQZChar_apply]
    exact (D.orbitArtinCharacter_inverse ι j (QuotientGroup.mk g)).symm
  have hw := ribetRayWeight_eq_artin η₀ χ same v hv
  have hcop : v.asIdeal ⊔ 𝔠 = ⊤ := by
    by_contra h
    exact hv ((narrowModulus_support_iff F 𝔠 h𝔠 v).2
      (le_sup_right.trans_eq (v.isMaximal.eq_of_le h le_sup_left).symm))
  have hcl := rayIdealClass_eq_some F 𝔠 h𝔠 v.asIdeal v.ne_bot hcop
  have h1 : rayWeight η₀ v.asIdeal = ηc (unramFrob p b E v) := by
    simp [rayWeight, unramFrob, hcl, η₀]
  rw [← hw, h1, preEuler, map_sub, map_sub, map_one, map_one]
  rfl

open scoped Classical in
/-- Enlarging the depleted set multiplies the Euler reading by the new Euler factors. -/
theorem layerEulerReading_of_subset (q : FinPlace F) {S₀ S₁ : Finset (FinPlace F)}
    (h : S₀ ⊆ S₁) (ψ : RibetLayerQuotient p E b →* Multiplicative QZ) :
    layerEulerReading p E b q S₁ ψ =
      (∏ v ∈ S₁ \ S₀, (1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)) *
        layerEulerReading p E b q S₀ ψ := by
  have hprod := Finset.prod_sdiff h
    (f := fun v : FinPlace F ↦ 1 - QZChar.artinHeckeChar (pullbackQZChar U ψ) v.asIdeal)
  rw [layerEulerReading, layerEulerReading, ← hprod]
  ring

open scoped Classical in
/-- **The element before the involution of `D.thetaSharp` is the product of the Euler factors
at the primes over `p` not dividing the conductor with the Stickelberger element at the level of
the conductor.** -/
theorem involution_thetaSharp_eq_prod_mul [HasUnitSubStar E] (ι : PadicAlgCl p →+* ℂ) :
    groupRingInvolution ℤ_[p] LayerGroup D.thetaSharp =
      (∏ v ∈ layerPrimesOver p E \ conductorPlaces p E b, preEuler p b E v) *
        D.conductorTheta := by
  refine D.eq_of_forall_fieldReading ι fun j ↦ ?_
  rw [D.reading_involution_thetaSharp_primesOver ι j, map_mul, map_mul, _root_.map_prod, _root_.map_prod,
    D.fieldReading_conductorTheta ι j,
    layerEulerReading_of_subset D.q conductorPlaces_subset (D.orbitArtinCharacter ι j)]
  congr 1
  exact (Finset.prod_congr rfl fun v hv ↦
    D.fieldReading_preEuler ι j (Finset.mem_sdiff.1 hv).2).symm

variable (p E b) in
open scoped Classical in
/-- The number of primes over `p` that do not divide the conductor of the layer. -/
def conductorCount : ℕ := (layerPrimesOver p E \ conductorPlaces p E b).card

variable (p E b) in
open scoped Classical in
/-- The primes over `p` that do not divide the conductor, enumerated. -/
def conductorPrime (i : Fin (conductorCount p b E)) : FinPlace F :=
  ((layerPrimesOver p E \ conductorPlaces p E b).equivFin.symm i).val

open scoped Classical in
omit D in
theorem conductorPrime_mem (i : Fin (conductorCount p b E)) :
    conductorPrime p b E i ∈ layerPrimesOver p E \ conductorPlaces p E b :=
  ((layerPrimesOver p E \ conductorPlaces p E b).equivFin.symm i).property

variable (p E b) in
/-- The Euler factors of the presentation at the level of the conductor: `(1 - σ[Frob_v]⁻¹)^#`
at the primes `v` over `p` that do not divide the conductor. -/
def conductorEuler (i : Fin (conductorCount p b E)) : B :=
  groupRingInvolution ℤ_[p] LayerGroup (preEuler p b E (conductorPrime p b E i))

open scoped Classical in
omit D in
theorem prod_conductorEuler :
    ∏ i, conductorEuler p b E i = groupRingInvolution ℤ_[p] LayerGroup
      (∏ v ∈ layerPrimesOver p E \ conductorPlaces p E b, preEuler p b E v) := by
  rw [_root_.map_prod, ← Finset.prod_coe_sort (layerPrimesOver p E \ conductorPlaces p E b)
    (fun v ↦ groupRingInvolution ℤ_[p] LayerGroup (preEuler p b E v))]
  exact Fintype.prod_equiv (layerPrimesOver p E \ conductorPlaces p E b).equivFin.symm _ _
    fun i ↦ rfl

omit D [NumberField E] [IsCMField E] [Algebra E Ω] in
/-- There is an embedding of the algebraic closure of `ℚ_p` into `ℂ` (Steinitz). -/
theorem exists_padicAlgCl_embedding : Nonempty (PadicAlgCl p →+* ℂ) := by
  obtain ⟨e, -⟩ := New.exists_ringEquiv_extend (New.mk_complex_eq_mk_padicAlgCl (p := p))
    (algebraMap ℚ ℂ) (algebraMap ℚ (PadicAlgCl p))
    (algebraMap ℚ ℂ).injective (algebraMap ℚ (PadicAlgCl p)).injective
  exact ⟨e.symm.toRingHom⟩

/-- **The field `analytic` of the presentation at the level of the conductor**:
`D.thetaSharp = 1 · (∏ (1 - σ[Frob_v]⁻¹)^# · (D.conductorTheta)^#)`. -/
theorem conductor_analytic [HasUnitSubStar E] :
    D.thetaSharp = 1 * ((∏ i, conductorEuler p b E i) *
      groupRingInvolution ℤ_[p] LayerGroup D.conductorTheta) := by
  obtain ⟨ι⟩ := exists_padicAlgCl_embedding (p := p)
  rw [one_mul, prod_conductorEuler, ← map_mul, ← D.involution_thetaSharp_eq_prod_mul ι,
    groupRingInvolution_involutive]

end LayerRibetDatum

end New.OddPart.SelmerLayer
