import New.Congruences.BrumerStark.AbelianClassNumberMinus
import New.Congruences.FirstOrder.RibetLayerMinus

/-! # The zero readings of the partially depleted odd theta element

A primitive odd Artin value at zero and a smoothing factor are nonzero.
A vanishing reading therefore detects a depleted place whose full
decomposition group acts trivially on that character.
-/

noncomputable section

namespace New.OddPart.SelmerLayer

open New New.BrumerStark NumberField New.OddPart.RitterWeiss.Tate New.Selmer
open scoped Classical Pointwise

section FiniteCharacter

variable {G : Type} [Group G] [Finite G] (χ : G →* ℂˣ)

private theorem exists_qz_reading (g : G) : ∃ a, qzToComplex a = χ g := by
  let n := Nat.card G
  have hn : n ≠ 0 := Nat.card_pos.ne'
  have hpow : (χ g : ℂ) ^ n = 1 := congrArg Units.val
    (show (χ g) ^ n = 1 by rw [← map_pow, pow_card_eq_one', map_one])
  obtain ⟨k, -, hk⟩ := (Complex.isPrimitiveRoot_exp n hn).eq_pow_of_pow_eq_one hpow
  refine ⟨Multiplicative.ofAdd (QZ.mk ((k : ℚ) / n)), Units.ext ?_⟩
  rw [qzToComplex_ofAdd_mk, ← hk, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

/-- Lift a finite-image complex character through the usual exponential on ℚ/ℤ. -/
def rationalAngleCharacter : G →* Multiplicative QZ where
  toFun g := (exists_qz_reading χ g).choose
  map_one' := qzToComplex_injective (by rw [(exists_qz_reading χ 1).choose_spec, map_one, map_one])
  map_mul' g t := qzToComplex_injective (by
    rw [(exists_qz_reading χ (g * t)).choose_spec, map_mul, map_mul,
      (exists_qz_reading χ g).choose_spec, (exists_qz_reading χ t).choose_spec])

theorem rationalAngleCharacter_spec (g : G) : qzToComplex (rationalAngleCharacter χ g) = χ g :=
  (exists_qz_reading χ g).choose_spec

end FiniteCharacter

variable {F : Type} [Field F] [EmbeddedNumberField F]

private theorem decomp_le_of_char_one (χ : QZChar Gal(Ω/F)) (v : FinPlace F)
    (h : QZChar.artinHeckeChar χ v.asIdeal = 1) : decompGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ := by
  have hi : inertiaGroup Gal(Ω/F) (placeOver v) ≤ QZChar.ker χ := by
    by_contra hr
    exact zero_ne_one ((QZChar.artinHeckeChar_prime_of_ramified χ hr).symm.trans h)
  obtain ⟨φ, hφ⟩ := v.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
  apply v.isPlaceOver_placeOver.decompGroup_le hφ (QZChar.isOpen_ker χ) hi
  rw [QZChar.mem_ker_iff, ← ofAdd_eq_one, ← QZChar.toHom_apply]
  apply qzToComplex_injective
  apply Units.ext
  simpa only [map_one, Units.val_one, ← QZChar.artinHeckeChar_prime_of_unramified χ hi hφ] using h

private theorem smoothing_ne_zero (χ : QZChar Gal(Ω/F)) (q : FinPlace F) :
    1 - QZChar.artinHeckeChar χ q.asIdeal * (q.q : ℂ) ≠ 0 := by
  by_cases hi : inertiaGroup Gal(Ω/F) (placeOver q) ≤ QZChar.ker χ
  · obtain ⟨φ, hφ⟩ := q.isPlaceOver_placeOver.exists_isFrob Gal(Ω/F)
    rw [QZChar.artinHeckeChar_prime_of_unramified χ hi hφ]
    intro h
    have he := congrArg norm (sub_eq_zero.mp h)
    rw [norm_one, norm_mul, norm_qzToComplex, one_mul, Complex.norm_natCast] at he
    exact (ne_of_lt (show (1 : ℝ) < q.q by exact_mod_cast q.one_lt_q)) he
  · simp [QZChar.artinHeckeChar_prime_of_ramified χ hi]

variable (p : ℕ) [ThePrime p] (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (b : ℕ)

local notation "F₀" => maximalRealSubfield E
local notation "layer" => layerField p E b
local notation "U" => layerPlusSubgroup p E b
/-- The finite quotient on which the analytic class-number formula is stated. -/
abbrev RibetLayerQuotient := Gal(Ω/F₀) ⧸ (layerPlusSubgroup p E b).toSubgroup

local notation "Q" => RibetLayerQuotient p E b
local notation "G" => RibetLayerGroup p E b

private local instance : Finite Q := (U).toSubgroup.quotient_finite_of_isOpen (U).isOpen'

section LayerAction

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real
private local instance : @IsScalarTower F₀ layer Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F₀) (S := layer) (A := Ω) fun _ ↦ rfl

/-- Restriction to the CM layer, factored through its finite abstract quotient. -/
def layerQuotientRestriction : Q →* G := by
  let f : Gal(Ω/F₀) →* G := AlgEquiv.restrictNormalHom layer
  refine QuotientGroup.lift (U).toSubgroup f ?_
  intro s hs
  change s ∈ (layerPlusHom p E b).ker at hs
  rw [layerPlusHom_ker_eq] at hs
  obtain ⟨g, hg, rfl⟩ := hs
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact ((toGalPlus E g).restrictNormal_commutes layer x).trans (x.property ⟨g, hg⟩)

/-- The quotient map carries the complex conjugation used by H5 to the actual layer involution. -/
theorem layerQuotientRestriction_conj :
    layerQuotientRestriction p E b (layerPlusConj p E b) = layerConjugation p E b := by
  apply AlgEquiv.ext
  intro x
  apply Subtype.ext
  exact (conjPlus E).restrictNormal_commutes layer x

open GroundTheory.Global.AdeleBaseChange

/-- A layer automorphism fixing the finite place lifts to an element of the
absolute decomposition group at any chosen extension of that place. -/
theorem stabilizer_le_layer_decomp {A : ClosurePlace} {w : FinPlace layer} (hw : IsPlaceOver A w) :
    MulAction.stabilizer G w ≤ (decompGroup Gal(Ω/F₀) A).map
      ((layerQuotientRestriction p E b).comp (QuotientGroup.mk' (U).toSubgroup)) := by
  intro t ht
  obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective Ω t
  let g : G := s.restrictNormal layer
  have hgw : g • w = w := ht
  have hmove : IsPlaceOver (s • A) w := by
    intro x
    let y := RingOfIntegers.mapRingHom (g⁻¹ : G).toRingHom x
    have hy : (s • (algebraMap layer Ω (y : layer))) = algebraMap layer Ω (x : layer) := by
      change s (algebraMap layer Ω (y : layer)) = _
      rw [← s.restrictNormal_commutes layer]
      exact congrArg (algebraMap layer Ω) (g.apply_symm_apply (x : layer))
    have hyw : y ∈ w.asIdeal ↔ x ∈ w.asIdeal := by
      change x ∈ (comapPrime (g⁻¹ : G).toRingEquiv w).asIdeal ↔ _
      rw [comapPrime_eq_inv_smul, inv_inv, hgw]
    rw [← hy]
    exact (smul_apply_smul_lt_one_iff s).trans ((hw y).trans hyw)
  obtain ⟨u, hu⟩ := hmove.exists_smul (U).toSubgroup hw
  refine ⟨u.val * s, MulAction.mem_stabilizer_iff.mpr ?_, ?_⟩
  · rw [mul_smul]
    exact hu
  · have one : QuotientGroup.mk' (U).toSubgroup u.val = 1 := (QuotientGroup.eq_one_iff _).mpr u.property
    rw [map_mul, MonoidHom.comp_apply, one, map_one, one_mul]
    rfl

attribute [local instance] ribetLayerCommGroup

/-- Every finite prime represented in the exceptional place set supplies its actual
orbit to the lattice. Commutativity makes its stabilizer independent of the
representative chosen by the Ritter–Weiss square. -/
theorem exceptionalOrbit_over_depleted (B : Finset (FinPlace layer)) (A : Finset (InfinitePlace layer)) (i₀ : B ⊕ A)
    (hB : ∀ (g : G) w, w ∈ B → g • w ∈ B) (hA : ∀ (g : G) w, w ∈ A → g • w ∈ A)
    (v : FinPlace F₀) (cover : ∀ w : FinPlace layer, w.below F₀ = v → w ∈ B) :
    ∃ j, orbitDecomposition (F := F₀) B A i₀ j ≤ (decompGroup Gal(Ω/F₀) (placeOver v)).map
      ((layerQuotientRestriction p E b).comp (QuotientGroup.mk' (U).toSubgroup)) := by
  obtain ⟨w, hw, hv⟩ := v.isPlaceOver_placeOver.exists_above (L := layer)
  let k : B ⊕ A := Sum.inl ⟨w, cover w hv⟩
  obtain ⟨j, g, hg⟩ := translatedPlace_cover (F := F₀) B A i₀ hB hA k
  have he : g • orbitPlace B A i₀ j = (Sum.inl w : RWPlace layer) :=
    (indexedPlace_translated B A i₀ hB hA j g).trans (congrArg (indexedPlace B A) hg)
  refine ⟨j, fun t ht ↦ stabilizer_le_layer_decomp p E b hw ?_⟩
  have htw : t • (g • orbitPlace B A i₀ j) = g • orbitPlace B A i₀ j := by
    rw [← mul_smul, mul_comm t g, mul_smul, MulAction.mem_stabilizer_iff.mp ht]
  rw [he] at htw
  exact Sum.inl.inj htw

/-- All primes of the layer above the given finite base set. -/
def layerFinitePlaces (depleted : Finset (FinPlace F₀)) : Finset (FinPlace layer) :=
  (show (FinPlace.below F₀ ⁻¹' (depleted : Set (FinPlace F₀)) : Set (FinPlace layer)).Finite by
    simpa [Set.preimage_compl] using tendsto_place_comap_cofinite (algebraMap F₀ layer) depleted.finite_toSet.compl_mem_cofinite).toFinset

omit [IsCMField E] in
private theorem mem_layerFinitePlaces (depleted : Finset (FinPlace F₀)) (w : FinPlace layer) :
    w ∈ layerFinitePlaces p E b depleted ↔ w.below F₀ ∈ depleted := Set.Finite.mem_toFinset _

local notation "arch" => (Finset.univ : Finset (InfinitePlace layer))
local notation "realPlace" => (Subtype.mk (layerRealPlace (ℓ := p) (E := E) b) (Finset.mem_univ _) : arch)

/-- The actual finite and archimedean place orbits of the layer, with the
distinguished real place used by the integral square. -/
abbrev layerOrbitDecomposition (depleted : Finset (FinPlace F₀)) :=
  orbitDecomposition (F := F₀) (layerFinitePlaces p E b depleted) arch (Sum.inr realPlace)

theorem layerOrbit_covers_depleted (depleted : Finset (FinPlace F₀)) (v : FinPlace F₀) (hv : v ∈ depleted) :
    ∃ j, layerOrbitDecomposition p E b depleted j ≤ (decompGroup Gal(Ω/F₀) (placeOver v)).map
      ((layerQuotientRestriction p E b).comp (QuotientGroup.mk' (U).toSubgroup)) := by
  apply exceptionalOrbit_over_depleted p E b _ _ _ _ (fun _ _ _ ↦ Finset.mem_univ _) v
  · intro w hw
    exact (mem_layerFinitePlaces p E b _ w).mpr (hw ▸ hv)
  · intro g w hw
    apply (mem_layerFinitePlaces p E b _ _).mpr
    have hplace :=  finiteSmoothing_stable (w.below F₀) g w
      ((below_eq_iff w (w.below F₀)).mp rfl)
    have eq : (g • w).below F₀ = w.below F₀ := (below_eq_iff _ _).mpr hplace
    rw [eq]
    exact (mem_layerFinitePlaces p E b _ w).mp hw

end LayerAction

/-- The primitive Artin value of every odd character on this very layer is nonzero. -/
theorem oddLayerValue_ne_zero (ψ : Q →* Multiplicative QZ) (odd : ψ (layerPlusConj p E b) ≠ 1) :
    QZChar.artinHeckeL (pullbackQZChar U ψ) 0 ≠ 0 := by
  let : Fintype (Q →* Multiplicative QZ) := Fintype.ofFinite _
  have h := prod_odd_artinHeckeL_zero_mul_eq_nat (F := F₀) (H := layer) U (layerPlusConj p E b)
    (layerPlusMaxRealSubgroup p E b) rfl
  have prod_ne : (∏ ψ ∈ Finset.univ.filter (fun ψ : Q →* Multiplicative QZ ↦ ψ (layerPlusConj p E b) ≠ 1),
      QZChar.artinHeckeL (pullbackQZChar U ψ) 0) ≠ 0 := by
    intro hz
    change ((hasseUnitIndex layer * Units.torsionOrder layer : ℕ) : ℂ) *
      (∏ ψ ∈ Finset.univ.filter (fun ψ : Q →* Multiplicative QZ ↦ ψ (layerPlusConj p E b) ≠ 1),
        QZChar.artinHeckeL (pullbackQZChar U ψ) 0) = _ at h
    rw [hz, mul_zero] at h
    exact (Nat.cast_ne_zero.2 (mul_ne_zero (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
      (relativeClassNumber_pos layer).ne')) h.symm
  exact Finset.prod_ne_zero_iff.mp prod_ne ψ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, odd⟩)

/-- The smoothing prime and precisely the depleted primes, before adding the
Euler factors for the unramified places omitted from the conductor. -/
def layerEulerReading (q : FinPlace F₀) (depleted : Finset (FinPlace F₀)) (ψ : Q →* Multiplicative QZ) : ℂ :=
  let χ := pullbackQZChar U ψ
  (1 - QZChar.artinHeckeChar χ q.asIdeal * (q.q : ℂ)) *
    (∏ v ∈ depleted, (1 - QZChar.artinHeckeChar χ v.asIdeal)) * QZChar.artinHeckeL χ 0

/-- Every zero of the partially depleted odd value comes from a prime at which
the decomposition group acts trivially on the character. -/
theorem exists_depleted_place_of_zero (q : FinPlace F₀) (depleted : Finset (FinPlace F₀))
    (ψ : Q →* Multiplicative QZ) (odd : ψ (layerPlusConj p E b) ≠ 1)
    (zero : layerEulerReading p E b q depleted ψ = 0) :
    ∃ v ∈ depleted, decompGroup Gal(Ω/F₀) (placeOver v) ≤ QZChar.ker (pullbackQZChar U ψ) := by
  let χ := pullbackQZChar U ψ
  have prod_zero := (mul_eq_zero.mp ((mul_eq_zero.mp zero).resolve_right (oddLayerValue_ne_zero p E b ψ odd))).resolve_left
    (smoothing_ne_zero χ q)
  obtain ⟨v, hv, he⟩ := Finset.prod_eq_zero_iff.mp prod_zero
  exact ⟨v, hv, decomp_le_of_char_one χ v (sub_eq_zero.mp he).symm⟩

end New.OddPart.SelmerLayer
