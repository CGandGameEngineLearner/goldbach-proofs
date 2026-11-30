import New.Congruences.FirstOrder.LayerConductorPlaces
import New.Congruences.FirstOrder.RibetLayerMinusIndex

/-! # The DK Stickelberger element on the actual finite layer

Dasgupta–Kakde, *On the Brumer–Stark conjecture*, Introduction (authors’ 15 February 2022 version, pp. 3–6),
define the equivariant value by evaluating a character at the L-value of
its inverse. Theorem 1.3 (6) uses the involution of this element on the
contragredient ray-class dual. Here the original integral class labels,
the singleton smoothing prime, and the polynomial generator come from
one layer datum. Only odd readings are needed in the integral minus quotient.
-/

noncomputable section
open New NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate New.BrumerStark ERH.DKRibet
open scoped MonoidAlgebra Classical

namespace ERH.LiteratureInputs

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

attribute [local instance] layerBaseAlgebra ribetLayerCommGroup isGalois_layer_over_real
local notation "G" => RibetLayerGroup p E b
local notation "Γ" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b))
local notation "Q" => RibetLayerQuotient p E b
local notation "c" => layerConjugation p E b
local notation "A⁻" => minusGroupRing ℤ_[p] G c
local notation "e" => minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ_[p] b
local notation "σ" => layerMinusSpecialization p E b

private local instance : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : p.Prime).ne_zero⟩
private local instance : Finite Q :=
  (layerPlusSubgroup p E b).toSubgroup.quotient_finite_of_isOpen (layerPlusSubgroup p E b).isOpen'
private local instance (R : Type) [CommRing R] : Algebra ℤ[G] (minusGroupRing R G c) :=
  minusScalarAlgebra R c

variable (D : LayerRibetDatum (p := p) (E := E) (b := b))

/-- The paper's special-value equation on odd complex characters of the actual
Galois group. The finite depleted set is S and the smoothing prime is D.q. -/
def DKThetaValues (S : Finset (FinPlace (maximalRealSubfield E))) (W : ℤ[G]) : Prop :=
  ∀ χ : G →* ℂˣ, χ c ≠ 1 →
    placeCharacterMap χ W = layerEulerReading p E b D.q S
      ((rationalAngleCharacter (χ.comp (layerQuotientRestriction p E b)))⁻¹)

/-- The integral representative with the smoothed coefficients on their
original class labels, with the basis element indexed by inverse Frobenius. -/
def dkClassWord : ℤ[G] :=
  letI : Fintype Q := Fintype.ofFinite _
  ∑ t : Q, D.coeff (layerPlusEmb p E b t) •
    MonoidAlgebra.of ℤ G ((layerQuotientRestriction p E b t)⁻¹)

/-- The class word satisfies the defining DK equation on every odd character
by the smoothed partial zeta identity of the original datum. -/
theorem dkClassWord_values (S : Finset (FinPlace (maximalRealSubfield E)))
    (hS : ∀ v : FinPlace (maximalRealSubfield E), v ∈ S ↔ D.symbol v.asIdeal = 0) :
    DKThetaValues D S (dkClassWord D) := by
  intro χ odd
  let : Fintype Q := Fintype.ofFinite _
  let θ := rationalAngleCharacter (χ.comp (layerQuotientRestriction p E b))
  have reading (t : Q) : qzToComplex (θ⁻¹ t) = χ ((layerQuotientRestriction p E b t)⁻¹) := by
    rw [MonoidHom.inv_apply, map_inv, map_inv, rationalAngleCharacter_spec]
    rfl
  have nontrivial : θ⁻¹ ≠ 1 := by
    intro bad
    have atConj := reading (layerPlusConj p E b)
    rw [bad, MonoidHom.one_apply, map_one, layerQuotientRestriction_conj, map_inv] at atConj
    exact odd (inv_eq_one.mp atConj.symm)
  have special := sum_qzToComplex_mul_theta_eq D.relative b S hS D.norm_frob D.sign_frob
    D.value_at_zero D.smoothing θ⁻¹ nontrivial
  change placeCharacterMap χ (∑ t : Q, D.coeff (layerPlusEmb p E b t) •
    MonoidAlgebra.of ℤ G ((layerQuotientRestriction p E b t)⁻¹)) = _
  rw [_root_.map_sum]
  refine Eq.trans (Finset.sum_congr rfl fun t _ ↦ ?_) special
  rw [map_zsmul, reading]
  simp [placeCharacterMap, mul_comm]

/-- A basis automorphism has an integral sign and a single cyclic coordinate
over each of the coefficient rings used in the comparison. -/
private theorem cyclicImage_of (R : Type) [CommRing R] (g : G) :
    minusGroupRingLayerEquivCyc (ℓ := p) (E := E) R b
      (algebraMap ℤ[G] (minusGroupRing R G c) (MonoidAlgebra.of ℤ G g)) =
      MonoidAlgebra.single (layerAutEquivCycProd (ℓ := p) (E := E) b g).1
        (((layerAutEquivCycProd (ℓ := p) (E := E) b g).2 : ℤ) : R) := by
  have hmap : algebraMap ℤ[G] (minusGroupRing R G c) (MonoidAlgebra.of ℤ G g) =
      Ideal.Quotient.mk _ (MonoidAlgebra.single g (1 : R)) := by
    change Ideal.Quotient.mk _ (MonoidAlgebra.mapAlgHom G (Algebra.ofId ℤ R)
      (MonoidAlgebra.single g (1 : ℤ))) = _
    rw [MonoidAlgebra.mapAlgHom_single, map_one]
  rw [hmap]
  unfold minusGroupRingLayerEquivCyc
  simp only [AlgEquiv.trans_apply, minusGroupRingCongr_mk_single]
  change minusGroupRingProdUnitsIntEquiv R Γ
    (Ideal.Quotient.mk _ (MonoidAlgebra.single (layerAutEquivCycProd (ℓ := p) (E := E) b g)
      (1 : R))) = _
  rw [minusGroupRingProdUnitsIntEquiv_mk_single, mul_one]

private theorem cyclicImage_coeff_cast (R : Type) [CommRing R] (W : ℤ[G]) (a : Γ) :
    (minusGroupRingLayerEquivCyc (ℓ := p) (E := E) R b
      (algebraMap ℤ[G] (minusGroupRing R G c) W)).coeff a =
      (((minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ b
        (algebraMap ℤ[G] (minusGroupRing ℤ G c) W)).coeff a : ℤ) : R) := by
  induction W using MonoidAlgebra.induction_on with
  | of g =>
    rw [cyclicImage_of, cyclicImage_of]
    by_cases h : a = (layerAutEquivCycProd (ℓ := p) (E := E) b g).1
    · subst a
      simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Int.cast_id]
    · simp only [MonoidAlgebra.coeff_single, Finsupp.single_eq_of_ne h, Int.cast_zero]
  | add x y hx hy => simp [map_add, MonoidAlgebra.coeff_add, hx, hy]
  | smul n x hx =>
    simp only [map_zsmul, MonoidAlgebra.coeff_smul_apply]
    simp only [zsmul_eq_mul, Int.cast_id, Int.cast_mul, hx]

private theorem project_sharp (W : ℤ[G]) :
    σ (groupRingInvolution ℤ G W) = groupRingInvolution ℤ_[p] Γ (σ W) := by
  induction W using MonoidAlgebra.induction_on with
  | of g =>
    simpa only [MonoidAlgebra.of_apply, groupRingInvolution_single, inv_inv] using
      (groupRingInvolution_minus_inv (p := p) (E := E) (b := b) g⁻¹).symm
  | add x y hx hy => simp only [map_add, hx, hy]
  | smul r x hx => simp only [map_zsmul, hx]

private theorem dkOrbitReading (S : Finset (FinPlace (maximalRealSubfield E))) (W : ℤ[G])
    (values : DKThetaValues D S W) (ι : PadicAlgCl p →+* ℂ)
    (j : CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) D.generator) :
    ι (D.fieldReading j (σ W)) = layerEulerReading p E b D.q S (D.orbitArtinCharacter ι j) := by
  let φ := ι.comp ((D.fieldReading j).comp σ)
  let χ := groupReading φ
  have odd : χ c ≠ 1 := by
    intro h
    have bad : ι (D.fieldReading j (σ (MonoidAlgebra.of ℤ G c))) = 1 := congrArg Units.val h
    rw [layerMinusSpecialization_conj, map_neg, map_one, map_neg, map_one] at bad
    norm_num at bad
  have read := values χ odd
  change placeCharacterMap (groupReading φ) W = _ at read
  rw [placeCharacterMap_groupReading] at read
  exact read

/-- The unsharpened value is the actual inverse-label class word in the minus
quotient. This includes layers where some Euler readings vanish. -/
theorem dkTheta_eq_inverseClassWord [HasUnitSubStar E] (W : ℤ[G])
    (values : DKThetaValues D (LayerRibetDatum.layerPrimesOver p E) W) :
    algebraMap ℤ[G] A⁻ W = algebraMap ℤ[G] A⁻
      (∑ g : G, D.coeff ((layerLabelEquiv (ℓ := p) b g).val)⁻¹ • MonoidAlgebra.of ℤ G g) := by
  apply (minusGroupRingLayerEquivCyc (ℓ := p) (E := E) ℤ_[p] b).injective
  rw [LayerRibetDatum.minusEquiv_specialization, minusGroupRingLayerEquivCyc_sum_inv]
  change σ W = groupRingInvolution ℤ_[p] Γ D.thetaSharp
  obtain ⟨ι⟩ := LayerRibetDatum.exists_padicAlgCl_embedding (p := p)
  exact D.eq_of_forall_fieldReading ι fun j ↦
    (dkOrbitReading D _ W values ι j).trans (D.reading_involution_thetaSharp_primesOver ι j).symm

/-- The sharp element in DK Theorem 1.3 evaluates to the polynomial of the
original ray-class caller with its two signed coefficients and positive powers. -/
theorem dkThetaSharp_eq_eval_polynomial [HasUnitSubStar E] (W : ℤ[G])
    (values : DKThetaValues D (LayerRibetDatum.layerPrimesOver p E) W) :
    e (algebraMap ℤ[G] A⁻ (groupRingInvolution ℤ G W)) =
      New.Selmer.evalGen ℤ_[p] D.generator D.polynomial := by
  have h := congrArg e (dkTheta_eq_inverseClassWord D W values)
  rw [LayerRibetDatum.minusEquiv_specialization, minusGroupRingLayerEquivCyc_sum_inv] at h
  change σ W = groupRingInvolution ℤ_[p] Γ D.thetaSharp at h
  rw [LayerRibetDatum.minusEquiv_specialization, project_sharp, h, groupRingInvolution_involutive, D.eval_polynomial]

/-- For the actual integral class word, the defining character equations and
the equality in the cyclic order are both supplied on the fully depleted layer. -/
theorem dkClassWord_full_depletion [HasUnitSubStar E] :
    DKThetaValues D (LayerRibetDatum.layerPrimesOver p E) (dkClassWord D) ∧
      e (algebraMap ℤ[G] A⁻ (groupRingInvolution ℤ G (dkClassWord D))) =
        New.Selmer.evalGen ℤ_[p] D.generator D.polynomial := by
  have values := dkClassWord_values D (LayerRibetDatum.layerPrimesOver p E) fun v ↦
    (LayerRibetDatum.mem_layerPrimesOver_iff v).trans (D.relative.apply_eq_zero_iff_mem v).symm
  exact ⟨values, dkThetaSharp_eq_eval_polynomial D _ values⟩

/-- The same sharp equality holds in DK's source ring before completion.
Each cyclic coordinate is an integer, so equality after embedding in ℤ_p
already detects equality in the integral cyclic order. -/
theorem dkThetaSharp_eq_classWord_awayTwo [HasUnitSubStar E] (W : ℤ[G])
    (values : DKThetaValues D (LayerRibetDatum.layerPrimesOver p E) W) :
    let R := minusGroupRing (Localization.Away (2 : ℤ)) G c
    algebraMap ℤ[G] R (groupRingInvolution ℤ G W) =
      algebraMap ℤ[G] R (groupRingInvolution ℤ G (dkClassWord D)) := by
  let O := Localization.Away (2 : ℤ)
  intro R
  let X := groupRingInvolution ℤ G W
  let Y := groupRingInvolution ℤ G (dkClassWord D)
  have hp : e (algebraMap ℤ[G] A⁻ X) = e (algebraMap ℤ[G] A⁻ Y) :=
    (dkThetaSharp_eq_eval_polynomial D W values).trans (dkClassWord_full_depletion D).2.symm
  apply (minusGroupRingLayerEquivCyc (ℓ := p) (E := E) O b).injective
  ext a
  have same := congrArg (fun z : ℤ_[p][Γ] ↦ z.coeff a) hp
  change (e (algebraMap ℤ[G] A⁻ X)).coeff a = (e (algebraMap ℤ[G] A⁻ Y)).coeff a at same
  rw [cyclicImage_coeff_cast ℤ_[p] X, cyclicImage_coeff_cast ℤ_[p] Y] at same
  have integral := Int.cast_injective (α := ℤ_[p]) same
  exact (cyclicImage_coeff_cast O X a).trans
    ((congrArg (Int.cast : ℤ → O) integral).trans (cyclicImage_coeff_cast O Y a).symm)

/-- With depletion at the conductor, the literal DK element gives the original
conductor element, including on character orbits where the full value vanishes. -/
theorem dkTheta_eq_conductorTheta [HasUnitSubStar E] (W : ℤ[G])
    (values : DKThetaValues D (conductorPlaces p E b) W) :
    e (algebraMap ℤ[G] A⁻ W) = D.conductorTheta := by
  rw [LayerRibetDatum.minusEquiv_specialization]
  obtain ⟨ι⟩ := LayerRibetDatum.exists_padicAlgCl_embedding (p := p)
  exact D.eq_of_forall_fieldReading ι fun j ↦
    (dkOrbitReading D _ W values ι j).trans (D.fieldReading_conductorTheta ι j).symm

/-- For an element defined with only the conductor places depleted, enlarging to
all places over p multiplies by the omitted Euler factors. This holds at p = 2. -/
theorem dkConductorTheta_full_depletion [HasUnitSubStar E] (W : ℤ[G])
    (values : DKThetaValues D (conductorPlaces p E b) W) :
    groupRingInvolution ℤ_[p] Γ (New.Selmer.evalGen ℤ_[p] D.generator D.polynomial) =
      (∏ v ∈ LayerRibetDatum.layerPrimesOver p E \ conductorPlaces p E b,
        LayerRibetDatum.preEuler p b E v) * e (algebraMap ℤ[G] A⁻ W) := by
  obtain ⟨ι⟩ := LayerRibetDatum.exists_padicAlgCl_embedding (p := p)
  rw [D.eval_polynomial, D.involution_thetaSharp_eq_prod_mul ι, dkTheta_eq_conductorTheta D W values]

end ERH.LiteratureInputs
