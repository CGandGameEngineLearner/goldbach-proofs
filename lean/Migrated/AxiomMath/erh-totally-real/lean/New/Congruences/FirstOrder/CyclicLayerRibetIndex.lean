import New.Congruences.BrumerStark.CofinalRibetDeterminant
import New.Congruences.BrumerStark.CyclicSplitOrder
import New.Congruences.BrumerStark.RibetOrbitIndex
import New.Congruences.BrumerStark.RibetPlaceCharacter
import New.Congruences.FirstOrder.RibetLayerRay

/-! # H5 and the two character components of the odd layer

Read the integral element before adding Euler factors, on the cyclic group of
the given layer. Its nonzero readings select the character order used for the
ordinary inclusion. A singular differential at each zero and the H5 count of
the projected Tate cone give the reverse index for the same matrix.
-/

noncomputable section

namespace New.OddPart.SelmerLayer

open New NumberField ERH.DKRibet New.BrumerStark New.OddPart.RitterWeiss LinearMap Matrix _root_.Module
open scoped TensorProduct MonoidAlgebra New.OddPart.RitterWeiss.Tate.DiscreteCoefficients

namespace LayerRibetDatum

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]
  (D : LayerRibetDatum (p := p) (E := E) (b := b)) (M : D.Presentation)

local notation "LayerGroup" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b))
attribute [local instance] ribetLayerCommGroup
local notation "G" => RibetLayerGroup p E b
local notation "σ" => layerMinusSpecialization p E b
local notation "B" => ℤ_[p][LayerGroup]
local notation "Orbit" => CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) D.generator

/-- The supported character orbits of the integral pre-depletion element in the presentation. -/
def nonzeroOrbits : Set Orbit := {j | CyclicRoster.valueAt D.cyclic j M.theta ≠ 0}

local notation "J" => D.nonzeroOrbits M
local notation "O" => (fun i : J ↦ CyclicRoster.Coeff (Subtype.val i))
local notation "χ" => (fun i : J ↦ CyclicRoster.reading D.cyclic (Subtype.val i))
local notation "R" => (orbitCharGroupRing ℤ_[p] LayerGroup O χ)
local notation "π" => CyclicRoster.project D.cyclic J

private local instance : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : Nat.Prime p).ne_zero⟩

private local instance : Fintype J := Fintype.ofFinite J

/-- Evaluate the source of the cone in the splitting field at an orbit. -/
abbrev fieldReading (j : Orbit) :=
  (CyclicRoster.Coeff j).val.toRingHom.comp (CyclicRoster.valueAt D.cyclic j).toRingHom

local notation "F₀" => maximalRealSubfield E
local notation "U" => layerPlusSubgroup p E b
local notation "Q" => RibetLayerQuotient p E b
local notation "res" => layerQuotientRestriction p E b
local notation "pr" => QuotientGroup.mk' (OpenSubgroup.toSubgroup U)

private theorem conjugation_moved (j : Orbit) :
    groupReading ((D.fieldReading j).comp σ) (layerConjugation p E b) ≠ 1 := by
  intro hc
  have eq : D.fieldReading j (σ (MonoidAlgebra.of ℤ G (layerConjugation p E b))) = 1 := congrArg Units.val hc
  rw [layerMinusSpecialization_conj, map_neg, map_one] at eq
  norm_num at eq

private local instance : Finite Q := (U).toSubgroup.quotient_finite_of_isOpen (U).isOpen'

private abbrev complexOrbitReading (ι : PadicAlgCl p →+* ℂ) (j : Orbit) : Q →* ℂˣ :=
  (Units.map ι.toMonoidHom).comp ((groupReading ((D.fieldReading j).comp σ)).comp res)

/-- The Artin character reading the coefficient at g on the unsharpened
Stickelberger word. That coefficient multiplies the basis element at g⁻¹. -/
def orbitArtinCharacter (ι : PadicAlgCl p →+* ℂ) (j : Orbit) : Q →* Multiplicative New.QZ :=
  (rationalAngleCharacter (D.complexOrbitReading ι j))⁻¹

theorem orbitArtinCharacter_inverse (ι : PadicAlgCl p →+* ℂ) (j : Orbit) (t : Q) :
    (qzToComplex (D.orbitArtinCharacter ι j t) : ℂ) =
      ι (D.fieldReading j (σ (MonoidAlgebra.of ℤ G (res t)⁻¹))) := by
  change (qzToComplex ((rationalAngleCharacter (D.complexOrbitReading ι j) t)⁻¹) : ℂ) = _
  rw [map_inv, rationalAngleCharacter_spec, ← (D.complexOrbitReading ι j).map_inv]
  change ι (D.fieldReading j (σ (MonoidAlgebra.of ℤ G (res t⁻¹)))) = _
  rw [map_inv]

/-- Test the inverse convention against every integer coefficient word,
with the very character used by the analytic class-number formula. -/
theorem read_inverse_class_word (ι : PadicAlgCl p →+* ℂ) (j : Orbit) [Fintype Q] (z : Q → ℤ) :
    ι (D.fieldReading j (σ (∑ t : Q, z t • MonoidAlgebra.of ℤ G (res t)⁻¹))) =
      ∑ t : Q, (qzToComplex (D.orbitArtinCharacter ι j t) : ℂ) * z t := by
  simp only [map_sum, zsmul_eq_mul, map_mul, map_intCast, orbitArtinCharacter_inverse, mul_comm]

private theorem trivial_reading_of_angle (ι : PadicAlgCl p →+* ℂ) (j : Orbit) (t : Q)
    (h : D.orbitArtinCharacter ι j t = 1) :
    groupReading ((D.fieldReading j).comp σ) (res t) = 1 := by
  have hc : rationalAngleCharacter (D.complexOrbitReading ι j) t = 1 := inv_eq_one.mp h
  have eq := (rationalAngleCharacter_spec (D.complexOrbitReading ι j) t).symm
  rw [hc, map_one] at eq
  apply Units.ext
  apply ι.injective
  simpa only [complexOrbitReading, MonoidHom.comp_apply, Units.coe_map, RingHom.toMonoidHom_eq_coe,
    MonoidHom.coe_ofClass, Units.val_one, map_one] using congrArg Units.val eq

private theorem orbitArtinCharacter_odd (ι : PadicAlgCl p →+* ℂ) (j : Orbit) :
    D.orbitArtinCharacter ι j (layerPlusConj p E b) ≠ 1 := by
  intro h
  have eq := D.trivial_reading_of_angle ι j _ h
  rw [layerQuotientRestriction_conj] at eq
  exact D.conjugation_moved j eq

/-- A vanished pre-depletion reading supplies the place required by the degree-zero
lattice, from its Euler identity on the common conductor. The same smoothing
prime and the same set of depleted primes are used at all orbits. -/
theorem zeroPlace_of_euler {T : Type} (S : T → Subgroup G) (depleted : Finset (FinPlace F₀))
    (places : ∀ v ∈ depleted, ∃ i, S i ≤ (decompGroup Gal(Ω/F₀) (placeOver v)).map ((res).comp pr))
    (ι : PadicAlgCl p →+* ℂ)
    (values : ∀ j, ι (D.fieldReading j M.theta) = layerEulerReading p E b D.q depleted (D.orbitArtinCharacter ι j))
    (j : Orbit) (zero : CyclicRoster.valueAt D.cyclic j M.theta = 0) :
    ∃ i, S i ≤ (groupReading ((D.fieldReading j).comp σ)).ker := by
  have hz : D.fieldReading j M.theta = 0 := congrArg Subtype.val zero
  have he := values j
  rw [hz, map_zero] at he
  obtain ⟨v, hv, fixed⟩ := exists_depleted_place_of_zero p E b D.q depleted _ (D.orbitArtinCharacter_odd ι j) he.symm
  obtain ⟨i, place⟩ := places v hv
  refine ⟨i, fun g hg ↦ ?_⟩
  obtain ⟨t, ht, rfl⟩ := place hg
  have hc := fixed ht
  rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply, pullbackQZChar_apply] at hc
  exact D.trivial_reading_of_angle ι j (pr t) hc

attribute [local instance] layerRealAlgebra

/-- The prime-to-p subgroup of the cyclic coefficient group. -/
noncomputable abbrev layerTamePart := sylowComplement (Classical.choice (inferInstance : Nonempty (Sylow p LayerGroup)))

local notation "H" => layerTamePart (p := p) (E := E) (b := b)
local notation "family" => CyclicRoster.splitCharacter D.cyclic J
local notation "full" => RingHom.comp (CyclicRoster.extendSplit D.cyclic J) π
private local instance : Fintype H := Fintype.ofFinite _

local notation "C" => CyclicRoster.SplitCoeff ℤ_[p] (PadicAlgCl p) D.generator
local notation "inc" => AlgHom.toRingHom (Subalgebra.val C)
local notation "toCyc" => inverseLayerOverCM p E b
local notation "sign" => layerSign p E b C

private abbrev sylow : Sylow p LayerGroup := Classical.choice inferInstance

/-- An individual tame fibre of the split nonvanishing roster. -/
abbrev fibre (c : TameCharacter H family) := TameFibre H family c

private abbrev part (c : TameCharacter H family) := fun j : D.fibre M c ↦ family j.val

/-- The actual odd characters of the layer used for the cusp forms. Their
cyclotomic component is inverted because the matrix precedes the involution. -/
abbrev hilbertCharacters (c : TameCharacter H family) := twistedFamily toCyc sign (D.part M c)

/-- The common prime-to-p character lifted trivially over the Sylow subgroup,
with the same sign and the same inversion as the ordinary point. -/
abbrev hilbertResidual (c : TameCharacter H family) : G →* (C)ˣ :=
  sign * ((c.val.comp (tameProjection (sylow (p := p) (E := E) (b := b)))).comp toCyc)

/-- At every residue map in characteristic p the full T2 characters on this
fibre have the indicated common residual character, including their sign. -/
theorem hilbertCharacters_residue {k : Type} [CommRing k] [IsReduced k] [CharP k p] (red : (C) →+* k)
    (c : TameCharacter H family) (j : D.fibre M c) (g : G) :
    red (D.hilbertCharacters M c j g : C) = red (D.hilbertResidual M c g : C) := by
  let P := sylow (p := p) (E := E) (b := b)
  have eq := tameProjection_residue P red (family j.val) (toCyc g)
  have he := DFunLike.congr_fun j.property (tameProjection P (toCyc g))
  change family j.val (tameProjection P (toCyc g)).val = c.val _ at he
  rw [he] at eq
  change red ((sign g : C) * _) = red ((sign g : C) * _)
  simp only [map_mul]
  exact congrArg (red (sign g : C) * ·) eq

private local instance (c : TameCharacter H family) : Fintype (D.fibre M c) := Fintype.ofFinite _

local notation "onFibre" => fun c ↦ RingHom.comp (restrictTame H family c) full

/-- The ray quotient for the cusp and the finite places removed from its Artin
value. The full-conductor and all-above-p constructions can differ at unramified places. -/
structure RayLevel (D : LayerRibetDatum (p := p) (E := E) (b := b)) where
  level : Ideal (𝓞 F₀)
  nonzero : level ≠ 0
  ray : DedekindZetaZeroFree.AbelianQuotient.RayIdealClass F₀ level nonzero →* G
  depleted : Finset (FinPlace F₀)

/-- The norm-conductor level, with one smoothing prime. -/
abbrev conductorLevel : D.RayLevel :=
  ⟨D.tameLevel, D.tameLevel_ne_zero, D.rayToLayer, conductorPlaces p E b⟩

/-- The integral scalar order of one tame fibre and its projection from the layer. -/
abbrev tameOrder (c : TameCharacter H family) := (characterEvaluation (D.part M c)).range

abbrev projectTame (c : TameCharacter H family) : B →+* D.tameOrder M c := onFibre c

/-- On a supported fibre every coordinate of theta survives. Algebraicity in
the finite layer group ring supplies a nonzero p-adic scalar in its principal
ideal. Thus the weight precision may be chosen before any T2 specialization. -/
theorem exists_tameDepth (c : TameCharacter H family) :
    ∃ d : ℕ, 0 < d ∧ (p : D.tameOrder M c)^d ∈ Ideal.span {D.projectTame M c M.theta} := by
  classical
  let S := D.tameOrder M c
  let h := D.projectTame M c
  let : Algebra ℤ_[p] S := (h.comp (algebraMap ℤ_[p] B)).toAlgebra
  let f : B →ₐ[ℤ_[p]] S := ⟨h, fun _ ↦ rfl⟩
  have reg : h M.theta ∈ nonZeroDivisors S := by
    apply mem_nonZeroDivisors_iff_right.mpr
    intro x hx
    apply Subtype.ext
    funext j
    have hn := CyclicRoster.extendSplit_ne_zero D.cyclic J M.theta j.val j.val.1.property
    exact (mul_eq_zero.mp (congrArg (fun y : S ↦ y.val j) hx)).resolve_right hn
  have hi : IsIntegral ℤ_[p] M.theta := Algebra.IsIntegral.isIntegral _
  have intg := hi.map f
  obtain ⟨r,hr,div⟩ := intg.isAlgebraic.exists_ne_zero_dvd reg
  have hd : r ∣ (p : ℤ_[p])^r.valuation := by
    nth_rw 1 [PadicInt.unitCoeff_spec hr]
    exact (PadicInt.unitCoeff hr).isUnit.mul_left_dvd.mpr dvd_rfl
  refine ⟨r.valuation + 1, Nat.succ_pos _, Ideal.mem_span_singleton.mpr ?_⟩
  have mapped := div.trans (map_dvd (algebraMap ℤ_[p] S) hd)
  change h M.theta ∣ algebraMap ℤ_[p] S ((p : ℤ_[p])^r.valuation) at mapped
  rw [map_pow, map_natCast] at mapped
  exact mapped.trans (pow_dvd_pow _ (Nat.le_succ _))

/-- A positive weight precision determined by the integral scalar of this fibre. -/
def tameDepth (c : TameCharacter H family) := (D.exists_tameDepth M c).choose

theorem tameDepth_spec (c : TameCharacter H family) : 0 < D.tameDepth M c ∧
    (p : D.tameOrder M c)^(D.tameDepth M c) ∈ Ideal.span {D.projectTame M c M.theta} :=
  (D.exists_tameDepth M c).choose_spec

/-- Reading an inverse Galois basis element in the determinant order gives
the signed character of that T2 constituent. -/
theorem projectTame_inv_basis (c : TameCharacter H family) (j : D.fibre M c) (g : G) :
    inc (((D.projectTame M c) (σ (MonoidAlgebra.of ℤ G g⁻¹))).val j) =
      inc (D.hilbertCharacters M c j g : C) := by
  refine (CyclicRoster.extendSplit_read D.cyclic J _ j.val).trans ?_
  rw [layerMinusSpecialization_inv_basis]
  change _ = inc ((sign g : C) * (family j.val (toCyc g) : C))
  simp [MonoidAlgebra.lift_single, Algebra.smul_def, layerSign]

/-- The remainder of the T2-to-T3 comparison on this actual tame fibre.
The coefficient order, scalar map, residual character and levels are all fixed. -/
abbrev heckeComparison (ι : PadicAlgCl p →+* ℂ) (c : TameCharacter H family) (d : ℕ) (L : D.RayLevel := D.conductorLevel) :=
  RibetHeckeComparison inc ι L.ray (D.hilbertResidual M c) (D.hilbertCharacters M c) d
    (onFibre c) M.matrix M.theta (twistedFamilyScalar toCyc sign (D.part M c) (inverseLayerOverCM_surjective p E b))

/-- Evaluation of the integral determinant scalar in the T2 family. -/
abbrev cuspValues (ι : PadicAlgCl p →+* ℂ) (L : D.RayLevel := D.conductorLevel) :=
  ∀ (c : TameCharacter H family) (j : D.fibre M c),
    ι (inc (((onFibre c) M.theta).val j)) = New.BrumerStark.OrdinaryFamily.thetaValue p
      (ι.toMonoidHom.comp (coefficientCharacter inc L.ray (D.hilbertCharacters M c j)))

/-- Reading the inverse layer basis in the integral matrix, with complex
coefficients supplied by the chosen embedding. -/
abbrev inverseCharacter (e : B →ₐ[ℤ_[p]] PadicAlgCl p) (ι : PadicAlgCl p →+* ℂ) : G →* ℂ :=
  ι.toMonoidHom.comp (e.toMonoidHom.comp ((σ).toMonoidHom.comp ((MonoidAlgebra.of ℤ G).comp invMonoidHom)))

/-- One scalar identity on the entire odd dual, before selecting any
nonvanishing orbit or tame fibre. -/
def thetaReadings (ι : PadicAlgCl p →+* ℂ) (L : D.RayLevel := D.conductorLevel) : Prop :=
  ∀ e : B →ₐ[ℤ_[p]] PadicAlgCl p, ι (e M.theta) = New.BrumerStark.OrdinaryFamily.thetaValue p
    ((inverseCharacter e ι).comp L.ray)

private theorem orbitValues [HasUnitSubStar E] (ι : PadicAlgCl p →+* ℂ) (h : D.thetaReadings M ι) (j : Orbit) :
    ι (D.fieldReading j M.theta) = layerEulerReading p E b D.q (conductorPlaces p E b) (D.orbitArtinCharacter ι j) := by
  let e := (CyclicRoster.Coeff j).val.comp (CyclicRoster.valueAt D.cyclic j)
  exact (h e).trans (D.thetaValue_eq_layerEulerReading (inverseCharacter e ι) _ fun t ↦
    (D.orbitArtinCharacter_inverse ι j t).symm)

theorem cuspValues_of_readings (L : D.RayLevel) (ι : PadicAlgCl p →+* ℂ) (h : D.thetaReadings M ι L) : D.cuspValues M ι L := by
  intro c j
  let η := (C).val.toMonoidHom.comp ((Units.coeHom C).comp (family j.val))
  let e := MonoidAlgebra.lift ℤ_[p] (PadicAlgCl p) LayerGroup η
  have eq : (inverseCharacter e ι).comp L.ray =
      ι.toMonoidHom.comp (coefficientCharacter inc L.ray (D.hilbertCharacters M c j)) := by
    ext x
    let g := L.ray x
    change ι (e (σ (MonoidAlgebra.of ℤ G g⁻¹))) = ι (inc ((sign g : C) * (family j.val (toCyc g) : C)))
    rw [layerMinusSpecialization_inv_basis]
    simp [e, η, MonoidAlgebra.lift_single, Algebra.smul_def, layerSign]
  refine (congrArg ι (CyclicRoster.extendSplit_read D.cyclic J M.theta j.val)).trans ?_
  exact (h e).trans (congrArg (New.BrumerStark.OrdinaryFamily.thetaValue p) eq)

private def cofinalTest (L : D.RayLevel) (ι : PadicAlgCl p →+* ℂ) (readings : D.cuspValues M ι L)
    (c : TameCharacter H family) (hecke : ¬IsUnit ((onFibre c) M.theta) → ∃ d, D.heckeComparison M ι c d L) :
    CofinalRibetTest F₀ p (onFibre c) M.matrix M.theta :=
  .of_twisted inc Subtype.val_injective ι L.ray toCyc (inverseLayerOverCM_surjective p E b)
    sign (D.hilbertResidual M c) (D.part M c) _ _ _ (readings c) hecke

/-- The H5 upper order on the nonvanishing orbits of this very presentation. -/
abbrev supportedConeBound {L₀ L₁ G₀ G₁ : Type}
    [AddCommGroup L₀] [Module ℤ[G] L₀] [AddCommGroup L₁] [Module ℤ[G] L₁]
    [AddCommGroup G₀] [Module ℤ[G] G₀] [AddCommGroup G₁] [Module ℤ[G] G₁]
    (P : TateSquare ℤ[G] L₀ L₁ G₀ G₁) : Prop :=
  letI := ((π).comp σ).toAlgebra
  Nat.card (R ⊗[ℤ[G]] Nabla P) ∣ ∏ i : J, Nat.card (O i ⧸ Ideal.span {CyclicRoster.valueAt D.cyclic i.val M.theta})

/-- The H5 count and ordinary test on the projected layer. The two kernel
bases are chosen over the integral minus group ring. The transpose is the
one used by the Selmer dual. The place map is integral and independent of
the character. On the original square it is the degree-zero projection,
and on an enlarged square it can be transported by the cone equivalence. -/
inductive ConeSquare (depleted : Finset (FinPlace F₀)) : Type 1 where
  | of_square {L₀ L₁ G₀ G₁ : Type}
    [AddCommGroup L₀] [Module ℤ[G] L₀] [AddCommGroup L₁] [Module ℤ[G] L₁]
    [AddCommGroup G₀] [Module ℤ[G] G₀] [AddCommGroup G₁] [Module ℤ[G] G₁]
    (P : TateSquare ℤ[G] L₀ L₁ G₀ G₁) (hv : Function.Surjective P.v)
    (V : letI := (σ).toAlgebra; Basis (Fin M.size) B (B ⊗[ℤ[G]] ker P.v))
    (W : letI := (σ).toAlgebra; Basis (Fin M.size) B (B ⊗[ℤ[G]] ker P.b))
    (matrix : letI := (σ).toAlgebra; M.matrix = (toMatrix V W ((kernelDifferential P).baseChange B))ᵀ)
    (h5 : D.supportedConeBound M P)
    (q : Nabla P →ₗ[ℤ[G]] ker (Tate.totalPlaceDegree (layerOrbitDecomposition p E b depleted)))
    (onto : Function.Surjective q) : ConeSquare depleted

/-- The fixed-weight comparison still required from the Hecke algebra of the actual cusp. -/
def heckeAt (L : D.RayLevel) (ι : PadicAlgCl p →+* ℂ) : Prop :=
  ∀ c : TameCharacter H family, ¬IsUnit ((onFibre c) M.theta) → ∃ d, D.heckeComparison M ι c d L

/-- The character of a marked normalized T2 point at this ray quotient. -/
abbrev pointCharacter (L : D.RayLevel) (c : TameCharacter H family) (j : D.fibre M c) :=
  coefficientCharacter inc L.ray (D.hilbertCharacters M c j)

abbrev pointResidual (L : D.RayLevel) (c : TameCharacter H family) :=
  coefficientCharacter inc L.ray (D.hilbertResidual M c)

/-- The upstream fixed-weight obligation, evaluated on every supported point
of the actual T2 congruence at one positive precision per nonunit fibre. -/
def testsOnPoints (L : D.RayLevel) (ι : PadicAlgCl p →+* ℂ)
    (test : ∀ c : TameCharacter H family, ℕ → ℕ → D.fibre M c → (Ideal (𝓞 F₀) → PadicAlgCl p) → Prop) : Prop :=
  ∀ c : TameCharacter H family, ¬ IsUnit ((onFibre c) M.theta) →
    let d := D.tameDepth M c
    RibetHeckeComparisonAtLevel inc ι L.ray (D.hilbertResidual M c) (D.hilbertCharacters M c) d
      (onFibre c) M.theta (twistedFamilyScalar toCyc sign (D.part M c) (inverseLayerOverCM_surjective p E b))
      (test c d)

theorem heckeAt_of_testsOnPoints (L : D.RayLevel) (ι : PadicAlgCl p →+* ℂ)
    {test : ∀ c : TameCharacter H family, ℕ → ℕ → D.fibre M c → (Ideal (𝓞 F₀) → PadicAlgCl p) → Prop}
    (h : D.testsOnPoints M L ι test) (allAt : New.BrumerStark.OrdinaryFamily.atLevel p L.level = New.BrumerStark.OrdinaryFamily.above F₀ p)
    (usePoint : ∀ c, let d := D.tameDepth M c; ∀ k, (p^d).totient ∣ k - 1 → ∀ j a, test c d k j a →
      OrdinaryRibetTest F₀ p k d L.level L.nonzero ι (D.pointResidual M L c)
        (Set.range (D.pointCharacter M L c)) (D.pointCharacter M L c j,a) (onFibre c) M.matrix M.theta) :
    D.heckeAt M L ι := by
  intro c hc
  exact ⟨D.tameDepth M c, ((h c hc).toComparison Subtype.val_injective allAt).mono (usePoint c)⟩

/-- On a fixed integral square, the ordinary and Artin tests must use the
same depleted places as the place projection and the same theta as the matrix. -/
structure ConeArithmetic where
  rayLevel : D.RayLevel
  square : D.ConeSquare M rayLevel.depleted
  embedding : PadicAlgCl p →+* ℂ
  readings : D.thetaReadings M embedding rayLevel
  values : ∀ j, embedding (D.fieldReading j M.theta) =
    layerEulerReading p E b D.q rayLevel.depleted (D.orbitArtinCharacter embedding j)
  hecke : D.heckeAt M rayLevel embedding

/-- The norm-conductor constructor derives the zero-orbit values from the same ray readings. -/
def ConeArithmetic.of_square [HasUnitSubStar E] {L₀ L₁ G₀ G₁ : Type}
    [AddCommGroup L₀] [Module ℤ[G] L₀] [AddCommGroup L₁] [Module ℤ[G] L₁]
    [AddCommGroup G₀] [Module ℤ[G] G₀] [AddCommGroup G₁] [Module ℤ[G] G₁]
    (P : TateSquare ℤ[G] L₀ L₁ G₀ G₁) (hv : Function.Surjective P.v)
    (V : letI := (σ).toAlgebra; Basis (Fin M.size) B (B ⊗[ℤ[G]] ker P.v))
    (W : letI := (σ).toAlgebra; Basis (Fin M.size) B (B ⊗[ℤ[G]] ker P.b))
    (matrix : letI := (σ).toAlgebra; M.matrix = (toMatrix V W ((kernelDifferential P).baseChange B))ᵀ)
    (h5 : D.supportedConeBound M P)
    (q : Nabla P →ₗ[ℤ[G]] ker (Tate.totalPlaceDegree (layerOrbitDecomposition p E b (conductorPlaces p E b))))
    (onto : Function.Surjective q)
    (ι : PadicAlgCl p →+* ℂ)
    (readings : D.thetaReadings M ι)
    (hecke : ∀ c : TameCharacter H family, ¬IsUnit ((onFibre c) M.theta) → ∃ d, D.heckeComparison M ι c d) : D.ConeArithmetic M :=
  ⟨D.conductorLevel, .of_square P hv V W matrix h5 q onto, ι, readings, D.orbitValues M ι readings, hecke⟩

/-- The zero-orbit calculation and the supported H5 index depend only on the
arithmetic square, its Euler values and its two prescribed integral bases. -/
private theorem coneIndexAtOrbits {depleted : Finset (FinPlace F₀)}
    (square : D.ConeSquare M depleted) (ι : PadicAlgCl p →+* ℂ)
    (values : ∀ j, ι (D.fieldReading j M.theta) =
      layerEulerReading p E b D.q depleted (D.orbitArtinCharacter ι j)) :
    CyclicRoster.project D.cyclic Jᶜ M.matrix.det = 0 ∧
      CyclicRoster.project D.cyclic Jᶜ M.theta = 0 ∧ RibetIndexComparison (π M.matrix.det) (π M.theta) := by
  classical
  obtain ⟨P,hv,V,W,matrix,h5,q,onto⟩ := square
  let := (σ).toAlgebra
  have hdet := (congrArg det matrix).trans (det_transpose _)
  let := padicIntegerRingPadicInt p
  let : Finite (IsLocalRing.ResidueField ℤ_[p]) := Finite.of_equiv (ZMod p) PadicInt.residueField.symm.toEquiv
  have (i : J) : Ring.HasFiniteQuotients (O i) := .of_module_finite ℤ_[p] _
  refine ⟨?_,?_,?_⟩
  · apply Subtype.ext
    funext j
    rw [CyclicRoster.project_value]
    have hz : CyclicRoster.valueAt D.cyclic j.val M.theta = 0 := not_ne_iff.mp j.property
    apply Subtype.val_injective
    change D.fieldReading j.val M.matrix.det = 0
    rw [hdet]
    let e := D.fieldReading j.val
    let := e.toAlgebra
    let := (e.comp σ).toAlgebra
    have : IsScalarTower ℤ[G] B (PadicAlgCl p) := IsScalarTower.of_algebraMap_eq' rfl
    obtain ⟨i, hi⟩ := D.zeroPlace_of_euler M _ depleted (layerOrbit_covers_depleted p E b depleted) ι values j.val hz
    have visible := cone_visible_of_place (e.comp σ) _ q onto i hi _ (D.conjugation_moved j.val)
    exact (kernelDet_projected P (PadicAlgCl p) V W).symm.trans
      (kernelDet_zero_of_visible_cone P hv (PadicAlgCl p) (projectedBasis V) (projectedBasis W) visible)
  · apply Subtype.ext
    funext j
    rw [CyclicRoster.project_value]
    exact not_ne_iff.mp j.property
  · let := (π).toAlgebra
    let := ((π).comp σ).toAlgebra
    have : IsScalarTower ℤ[G] B R := IsScalarTower.of_algebraMap_eq' rfl
    rw [hdet]
    have nonzero (i : J) : (π M.theta).val i ≠ 0 := by
      rw [CyclicRoster.project_value]
      exact i.property
    have index := RibetIndexComparison.of_orbit_cone P hv χ
      (projectedBasis V) (projectedBasis W) (π M.theta)
      nonzero (CyclicRoster.finiteIndex D.cyclic J) (by simpa only [CyclicRoster.project_value] using h5)
    rw [kernelDet_projected] at index
    exact index

/-- Construct the reverse index at the actual layer datum and presentation.
The degree-zero comparison, its square differential in the indicated bases,
the H5 upper bound on the cone order, the ordinary Hecke test and the
Euler readings are the arithmetic inputs. The complement and the place
witness at every zero are constructed from the same pre-depletion element. -/
def integralIndexOfCone (A : D.ConeArithmetic M) :
    IntegralRibetIndex (maximalRealSubfield E) p M.matrix M.theta := by
  classical
  obtain ⟨L,square,ι,readings,values,hecke⟩ := A
  have arithmetic := D.coneIndexAtOrbits M square ι values
  exact .components π (CyclicRoster.project D.cyclic Jᶜ)
    (orbitCharEvalToRing_surjective ℤ_[p] LayerGroup O χ) (CyclicRoster.project_joint D.cyclic J)
    arithmetic.1 arithmetic.2.1 (CyclicRoster.extendSplit D.cyclic J) (CyclicRoster.contractSplit D.cyclic J (π M.theta)) arithmetic.2.2
    (ComponentRibetTests.of_tame H family (sylowComplement_card_isUnit (Classical.choice
      (inferInstance : Nonempty (Sylow p LayerGroup)))) full M.matrix M.theta
      (fun c ↦ D.cofinalTest M L ι (D.cuspValues_of_readings M L ι readings) c (hecke c)))

/-- The projected Ribet inclusions on the nonunit fibres of this same
matrix imply equality of its integral determinant ideal and theta. -/
theorem ideal_eq_of_tame_determinants {depleted : Finset (FinPlace F₀)}
    (square : D.ConeSquare M depleted) (ι : PadicAlgCl p →+* ℂ)
    (values : ∀ j, ι (D.fieldReading j M.theta) =
      layerEulerReading p E b D.q depleted (D.orbitArtinCharacter ι j))
    (test : ∀ c : TameCharacter H family, ¬IsUnit (D.projectTame M c M.theta) →
      D.projectTame M c M.matrix.det ∈ Ideal.span {D.projectTame M c M.theta}) :
    Ideal.span {M.matrix.det} = Ideal.span {M.theta} := by
  classical
  obtain ⟨hd,ht,index⟩ := D.coneIndexAtOrbits M square ι values
  apply ribet_det_span_of_index M.matrix M.theta π (CyclicRoster.project D.cyclic Jᶜ)
    (orbitCharEvalToRing_surjective ℤ_[p] LayerGroup O χ) (CyclicRoster.project_joint D.cyclic J) hd ht _ index
  apply CyclicRoster.contractSplit D.cyclic J (π M.theta)
  let e := tameCharacterEquiv H family (sylowComplement_card_isUnit (Classical.choice
    (inferInstance : Nonempty (Sylow p LayerGroup))))
  have factor (c : TameCharacter H family) :
      (e (full M.matrix.det)) c ∈ Ideal.span {(e (full M.theta)) c} := by
    by_cases unit : IsUnit (D.projectTame M c M.theta)
    · change D.projectTame M c M.matrix.det ∈ Ideal.span {D.projectTame M c M.theta}
      rw [Ideal.span_singleton_eq_top.mpr unit]
      exact Submodule.mem_top
    · exact test c unit
  choose z hz using fun c ↦ Ideal.mem_span_singleton.mp (factor c)
  apply Ideal.mem_span_singleton.mpr
  refine ⟨e.symm z,e.injective ?_⟩
  rw [map_mul,e.apply_symm_apply]
  exact funext hz

/-- The T2 cofinal congruence required by this square uses the published
narrow quotient and the whole character fibre at its residual system. -/
def tameCusps (ι : PadicAlgCl p →+* ℂ) (L : D.RayLevel := D.conductorLevel) : Prop :=
  ∀ c : TameCharacter H family, ¬IsUnit ((onFibre c) M.theta) →
    New.BrumerStark.OrdinaryFamily.cofinalOrdinaryCuspidalCongruence inc ι L.ray
      (D.hilbertResidual M c) (D.hilbertCharacters M c) p

/-- Ordinary attachment on the nonunit fibres of this presentation, at its fixed
level and embedding. Each fibre keeps its own residual character. -/
def tameAttachments (ι : PadicAlgCl p →+* ℂ) (L : D.RayLevel) (bound : ℕ) : Prop :=
  ∀ c : TameCharacter H family, ¬IsUnit (D.projectTame M c M.theta) → ∀ j : D.fibre M c,
    ∀ {k}, bound < k → 2 < k → Odd k →
      LocalizedAttachmentFor ι k (D.pointCharacter M L c j) (D.pointResidual M L c)

theorem tameAttachments_of_above (ι : PadicAlgCl p →+* ℂ) (L : D.RayLevel) {bound : ℕ}
    (source : LocalizedAttachmentAbove F₀ p bound) : D.tameAttachments M ι L bound := by
  intro c hu j k hb hk odd a pt
  exact source hb hk odd pt

theorem integralIndexOfCone_familySource (A : D.ConeArithmetic M) {bound : ℕ}
    (source : D.tameAttachments M A.embedding A.rayLevel bound) :
    (D.integralIndexOfCone M A).FamilySource bound := by
  classical
  obtain ⟨L,⟨P,hv,V,W,matrix,h5,q,onto⟩,ι,readings,values,hecke⟩ := A
  change ∀ c, (D.cofinalTest M L ι (D.cuspValues_of_readings M L ι readings) c (hecke c)).FamilySource
    (fun k ↦ max 2 bound < k ∧ Odd k)
  intro c
  unfold cofinalTest CofinalRibetTest.of_twisted
  split_ifs with hu
  · trivial
  · intro _ k h
    exact ⟨(max_lt_iff.mp h.1).1, fun j ↦ source c hu j (max_lt_iff.mp h.1).2 (max_lt_iff.mp h.1).1 h.2⟩

theorem integralIndexOfCone_cusp (A : D.ConeArithmetic M) :
    (D.integralIndexOfCone M A).CuspCongruence ↔ D.tameCusps M A.embedding A.rayLevel := by
  classical
  obtain ⟨L,⟨P,hv,V,W,matrix,h5,q,onto⟩,ι,readings,values,hecke⟩ := A
  change (∀ c, (D.cofinalTest M L ι (D.cuspValues_of_readings M L ι readings) c (hecke c)).CuspCongruence) ↔ _
  apply forall_congr'
  intro c
  apply CofinalRibetTest.of_twisted_cusp

/-- One weight at the comparison depth of each nonunit physical fibre supplies the
T2 input to the determinant of this cone and this presentation. -/
theorem ideal_eq_of_cone_weights (A : D.ConeArithmetic M)
    (weights : ∀ (c : TameCharacter H family) (hu : ¬IsUnit ((onFibre c) M.theta)),
      ∃ k, 2 < k ∧ (p^(A.hecke c hu).choose).totient ∣ k - 1 ∧
        New.BrumerStark.OrdinaryFamily.ordinaryCuspidalCongruence inc A.embedding A.rayLevel.ray
          (D.hilbertResidual M c) (D.hilbertCharacters M c) p k)
    (source : LocalizedAttachmentInput (maximalRealSubfield E) p) :
    Ideal.span {M.matrix.det} = Ideal.span {M.theta} := by
  refine (D.integralIndexOfCone M A).ideal_eq_of_weight ?_ source
  classical
  obtain ⟨L,⟨P,hv,V,W,matrix,h5,q,onto⟩,ι,readings,values,hecke⟩ := A
  change ∀ c, (D.cofinalTest M L ι (D.cuspValues_of_readings M L ι readings) c (hecke c)).CuspAtPrecision
  intro c
  apply CofinalRibetTest.of_twisted_precision
  exact weights c

end LayerRibetDatum
end New.OddPart.SelmerLayer
