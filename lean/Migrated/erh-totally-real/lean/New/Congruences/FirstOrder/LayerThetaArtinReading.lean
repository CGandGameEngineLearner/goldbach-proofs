import New.Congruences.FirstOrder.CyclicLayerRibetIndex
import New.Congruences.FirstOrder.RelSymbolUnramified

/-!
# The Artin readings of the Stickelberger element of the layer

Let `D : LayerRibetDatum p E b` be a datum of the layer `H_b = E(μ_{p^b})` over `F = E⁺` with
smoothing prime `𝔮 = D.q`, and let `θ = (D.thetaSharp)^ι` be the image of its integral minus
Stickelberger element under the inversion of the group ring (the element before the involution).
This file proves, for every character orbit `j` of the cyclic layer and every finite set `S` of
primes of `F` consisting of the primes at which the relative symbol vanishes,

`ι (D.fieldReading j θ) = (1 − ψ(𝔮)·N𝔮) · ∏_{v ∈ S} (1 − ψ(v)) · L(ψ, 0)`

where `ψ = D.orbitArtinCharacter ι j` is the Artin character of `Gal(H_b/F)` attached to the
orbit and `L` its primitive Artin–Hecke `L`-function (`reading_involution_thetaSharp`): the field
`values` of `LayerRibetDatum.ConeArithmetic` with `depleted = S`, for every presentation with
`theta = (D.thetaSharp)^ι` (`Presentation.values_of_theta_eq`, `Presentation.values_of_count_eq_zero`).
For the fields of the tower (`HasUnitSubStar E`) the set `S` is the set of the primes over `p`
(`layerPrimesOver`, `reading_involution_thetaSharp_primesOver`).

* `layerLabelEquiv_restrictNormal`, `layerLabelEquiv_layerQuotientRestriction`: the class label
  of the restriction of an automorphism to the layer is its signed cyclotomic label;
* `minusSpecialization_classWord`: `θ` is the minus specialisation of the class word
  `∑_t D.coeff(t) · t⁻¹` over `Gal(H_b/F)`.

For `ERH.DasguptaKakdeOddInput` (Dasgupta–Kakde, *Ann. of Math.* 197 (2023), §3.1, the
character values of `Θ^#_{Σ,Σ'}`).
-/

noncomputable section

namespace New.OddPart.SelmerLayer

open New NumberField ERH.DKRibet New.BrumerStark New.OddPart.RitterWeiss New.Selmer
open New.OddPart.RitterWeiss.Tate
open scoped MonoidAlgebra

variable {p b : ℕ} [ThePrime p] {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω]

section Labels

variable (p E b)

attribute [local instance] layerBaseAlgebra isGalois_layer_over_real ribetLayerCommGroup

private local instance : @IsScalarTower (maximalRealSubfield E) (layerField p E b) Ω
    Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := maximalRealSubfield E) (S := layerField p E b) (A := Ω)
    fun _ ↦ rfl

local notation "F₀" => maximalRealSubfield E
local notation "layer" => layerField p E b
local notation "U" => layerPlusSubgroup p E b
local notation "Q" => RibetLayerQuotient p E b
local notation "G" => RibetLayerGroup p E b

/-- **The class label of the restriction of an automorphism of `Ω/E⁺` to the layer is its
signed cyclotomic label.** -/
theorem layerLabelEquiv_restrictNormal (s : Gal(Ω/F₀)) :
    (layerLabelEquiv (ℓ := p) (E := E) b (AlgEquiv.restrictNormalHom layer s)).val =
      layerPlusHom p E b s := by
  by_cases hs : s ∈ (toGalPlus E).range
  · obtain ⟨g, rfl⟩ := hs
    have h : AlgEquiv.restrictNormalHom layer (toGalPlus E g) = layerAction b g false :=
      AlgEquiv.ext fun x ↦ Subtype.ext ((toGalPlus E g).restrictNormal_commutes layer x)
    rw [h, layerLabelEquiv_apply, layerPlusHom_toGalPlus]
  · have hcg : conjPlus E * s ∈ (toGalPlus E).range :=
      (Subgroup.mul_mem_iff_of_index_two index_range_toGalPlus).mpr
        (iff_of_false (notMem_range_toGalPlus isComplexConj_conjPlus) hs)
    obtain ⟨g, hg⟩ := hcg
    have h : AlgEquiv.restrictNormalHom layer s = layerAction b g true := by
      refine AlgEquiv.ext fun x ↦ Subtype.ext ?_
      change _ = New.cmConj (g x.val)
      have hgx : g x.val = New.cmConj (s x.val) := DFunLike.congr_fun hg x.val
      rw [hgx, New.cmConj_cmConj]
      exact s.restrictNormal_commutes layer x
    have hl : layerPlusHom p E b (conjPlus E) * layerPlusHom p E b s =
        layerClass p E b g false := by
      rw [← map_mul, ← hg, layerPlusHom_toGalPlus]
    rw [layerPlusHom_conjPlus] at hl
    have hl' : layerPlusHom p E b s = (-1, -1) * layerClass p E b g false := by
      rw [← hl, ← mul_assoc]
      simp
    rw [h, layerLabelEquiv_apply, hl']
    simp [layerClass, mul_comm]

/-- The class label of an element of the finite quotient `Gal(H_b/E⁺)`. -/
theorem layerLabelEquiv_layerQuotientRestriction (t : Q) :
    (layerLabelEquiv (ℓ := p) (E := E) b (layerQuotientRestriction p E b t)).val =
      layerPlusEmb p E b t := by
  induction t using QuotientGroup.induction_on with
  | H s => exact layerLabelEquiv_restrictNormal (p := p) (E := E) (b := b) s

end Labels

namespace LayerRibetDatum

variable (D : LayerRibetDatum (p := p) (E := E) (b := b))

local notation "LayerGroup" => MonoidHom.range (cyclotomicCharMod (Γ := Gal(Ω/E)) Ω (p ^ b))
attribute [local instance] ribetLayerCommGroup
local notation "G" => RibetLayerGroup p E b
local notation "σ" => layerMinusSpecialization p E b
local notation "B" => ℤ_[p][LayerGroup]
local notation "Orbit" => CyclicRoster.Orbit ℤ_[p] (PadicAlgCl p) D.generator
local notation "F₀" => maximalRealSubfield E
local notation "U" => layerPlusSubgroup p E b
local notation "Q" => RibetLayerQuotient p E b
local notation "res" => layerQuotientRestriction p E b

private local instance : NeZero (p ^ b) := ⟨pow_ne_zero b (Fact.out : Nat.Prime p).ne_zero⟩

private local instance : Finite Q := (U).toSubgroup.quotient_finite_of_isOpen (U).isOpen'

omit D in
/-- The minus specialisation of a group element: its cyclotomic coordinate over `E`, with its
sign as coefficient. -/
theorem layerMinusSpecialization_of (x : G) :
    σ (MonoidAlgebra.of ℤ G x) = MonoidAlgebra.single (layerOverCM p E b x)
      ((((layerLabelEquiv b x).val.2 : ℤˣ) : ℤ) : ℤ_[p]) := by
  change (MonoidAlgebra.lift ℤ B G _) (MonoidAlgebra.single x 1) = _
  rw [MonoidAlgebra.lift_single, one_smul]
  rfl

omit D in
/-- The elements of `Gal(H_b/E⁺)` with a given cyclotomic coordinate `γ` over `E` are the two
elements with labels `(γ, 1)` and `(−γ, −1)`. -/
theorem layerOverCM_eq_iff (t : Q) (γ : LayerGroup) :
    layerOverCM p E b (res t) = γ ↔
      layerPlusEmb p E b t = (γ.val, 1) ∨ layerPlusEmb p E b t = (-γ.val, -1) := by
  have hval : ((layerOverCM p E b (res t) : LayerGroup) : (ZMod (p ^ b))ˣ) =
      (layerPlusEmb p E b t).1 *
        Units.map (Int.castRingHom (ZMod (p ^ b))).toMonoidHom (layerPlusEmb p E b t).2 := by
    rw [← layerLabelEquiv_layerQuotientRestriction]
    rfl
  rw [← Subtype.coe_inj, hval]
  constructor
  · intro h
    rcases Int.units_eq_one_or (layerPlusEmb p E b t).2 with h2 | h2
    · left
      rw [h2, map_one, mul_one] at h
      exact Prod.ext h h2
    · right
      have hm : Units.map (Int.castRingHom (ZMod (p ^ b))).toMonoidHom (-1 : ℤˣ) = -1 := by
        ext
        simp
      rw [h2, hm, mul_neg, mul_one] at h
      exact Prod.ext (neg_eq_iff_eq_neg.1 h) h2
  · rintro (h | h) <;> rw [h]
    · simp
    · have hm : Units.map (Int.castRingHom (ZMod (p ^ b))).toMonoidHom (-1 : ℤˣ) = -1 := by
        ext
        simp
      rw [hm]
      simp

/-- **The element before the involution is the minus specialisation of the class word**
`∑_t D.coeff(t)·t⁻¹` over `Gal(H_b/E⁺)`. -/
theorem minusSpecialization_classWord [Fintype Q] :
    σ (∑ t : Q, D.coeff (layerPlusEmb p E b t) • MonoidAlgebra.of ℤ G (res t)⁻¹) =
      groupRingInvolution ℤ_[p] LayerGroup D.thetaSharp := by
  classical
  let := Fintype.ofFinite LayerGroup
  have hθ : D.thetaSharp = ∑ γ : LayerGroup, MonoidAlgebra.single γ (D.signed γ) := by
    unfold thetaSharp stickelbergerElemSharpR
    rfl
  rw [hθ, map_sum, map_sum]
  simp_rw [map_zsmul, ← map_inv, layerMinusSpecialization_of, groupRingInvolution_single]
  rw [← Finset.sum_fiberwise (s := Finset.univ) (g := fun t : Q ↦ layerOverCM p E b (res t))]
  refine Finset.sum_congr rfl fun γ _ ↦ ?_
  let gfun : (ZMod (p ^ b))ˣ × ℤˣ → B := fun r ↦
    D.coeff r • (MonoidAlgebra.single γ⁻¹ (((r.2 : ℤˣ) : ℤ) : ℤ_[p]) : B)
  have hterm : ∀ t ∈ Finset.univ.filter (fun t : Q ↦ layerOverCM p E b (res t) = γ),
      D.coeff (layerPlusEmb p E b t) • (MonoidAlgebra.single (layerOverCM p E b (res t⁻¹))
        ((((layerLabelEquiv b (res t⁻¹)).val.2 : ℤˣ) : ℤ) : ℤ_[p]) : B) =
      gfun (layerPlusEmb p E b t) := by
    intro t ht
    have ht' := (Finset.mem_filter.1 ht).2
    rw [layerLabelEquiv_layerQuotientRestriction, map_inv, map_inv, ht', map_inv, Prod.snd_inv,
      Int.units_inv_eq_self]
  rw [Finset.sum_congr rfl hterm,
    ← Finset.sum_image (f := gfun) (fun x _ y _ h ↦ layerPlusEmb_injective b h)]
  have himg : (Finset.univ.filter (fun t : Q ↦ layerOverCM p E b (res t) = γ)).image
      (layerPlusEmb p E b) = {(γ.val, 1), (-γ.val, -1)} := by
    ext r
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨t, ht, rfl⟩
      exact (layerOverCM_eq_iff t γ).1 ht
    · intro hr
      obtain ⟨g, hg⟩ := γ.property
      have h1 : layerPlusEmb p E b (QuotientGroup.mk (toGalPlus E g)) = (γ.val, 1) := by
        change layerPlusHom p E b (toGalPlus E g) = _
        rw [layerPlusHom_toGalPlus, ← hg]
        simp [layerClass]
      have h2 : layerPlusEmb p E b (QuotientGroup.mk (conjPlus E * toGalPlus E g)) =
          (-γ.val, -1) := by
        change layerPlusHom p E b (conjPlus E * toGalPlus E g) = _
        rw [map_mul, layerPlusHom_toGalPlus, layerPlusHom_conjPlus, ← hg]
        simp [layerClass]
      rcases hr with rfl | rfl
      · exact ⟨_, (layerOverCM_eq_iff _ γ).2 (Or.inl h1), h1⟩
      · exact ⟨_, (layerOverCM_eq_iff _ γ).2 (Or.inr h2), h2⟩
  have hne : ((γ.val, 1) : (ZMod (p ^ b))ˣ × ℤˣ) ≠ (-γ.val, -1) := fun h ↦ by
    have h1 : (1 : ℤˣ) = -1 := congrArg Prod.snd h
    exact absurd h1 (by decide)
  rw [himg, Finset.sum_pair hne]
  simp only [gfun, signed]
  rw [MonoidAlgebra.smul_single, MonoidAlgebra.smul_single, ← MonoidAlgebra.single_add]
  congr 1
  simp [sub_eq_add_neg]

/-- The Artin character of an orbit is odd, hence not trivial. -/
theorem orbitArtinCharacter_ne_one (ι : PadicAlgCl p →+* ℂ) (j : Orbit) :
    D.orbitArtinCharacter ι j ≠ 1 := by
  intro h
  have h1 := D.orbitArtinCharacter_inverse ι j (layerPlusConj p E b)
  have hc : (layerConjugation p E b)⁻¹ = layerConjugation p E b :=
    inv_eq_of_mul_eq_one_right (layerConj_sq b)
  rw [h, MonoidHom.one_apply, map_one, Units.val_one, layerQuotientRestriction_conj, hc,
    layerMinusSpecialization_conj, map_neg, map_one, map_neg, map_one] at h1
  norm_num at h1

/-- **The Artin readings of the element before the involution**: at every character orbit of
the layer, the reading of `(D.thetaSharp)^ι` is the value at `0` of the primitive Artin–Hecke
`L`-function of the orbit, smoothed at `D.q` and depleted at the primes where the relative
symbol vanishes. -/
theorem reading_involution_thetaSharp (ι : PadicAlgCl p →+* ℂ) (j : Orbit)
    (S : Finset (FinPlace F₀)) (hS : ∀ v : FinPlace F₀, v ∈ S ↔ D.symbol v.asIdeal = 0) :
    ι (D.fieldReading j (groupRingInvolution ℤ_[p] LayerGroup D.thetaSharp)) =
      layerEulerReading p E b D.q S (D.orbitArtinCharacter ι j) := by
  let : Fintype Q := Fintype.ofFinite _
  rw [← D.minusSpecialization_classWord, D.read_inverse_class_word ι j]
  exact sum_qzToComplex_mul_theta_eq D.relative b S hS D.norm_frob D.sign_frob D.value_at_zero
    D.smoothing _ (D.orbitArtinCharacter_ne_one ι j)

variable (p E) in
/-- The primes of `E⁺` over `p`. -/
def layerPrimesOver : Finset (FinPlace (maximalRealSubfield E)) :=
  (finite_natCast_mem (K := maximalRealSubfield E) p).toFinset

omit [IsCMField E] [Algebra E Ω] in
theorem mem_layerPrimesOver_iff (v : FinPlace (maximalRealSubfield E)) :
    v ∈ layerPrimesOver p E ↔ (p : 𝓞 (maximalRealSubfield E)) ∈ v.asIdeal :=
  Set.Finite.mem_toFinset _

/-- **The Artin readings on the fields of the tower**: for `E/E⁺` unramified at the finite
places the depleted set is the set of the primes over `p`. -/
theorem reading_involution_thetaSharp_primesOver [HasUnitSubStar E] (ι : PadicAlgCl p →+* ℂ)
    (j : Orbit) :
    ι (D.fieldReading j (groupRingInvolution ℤ_[p] LayerGroup D.thetaSharp)) =
      layerEulerReading p E b D.q (layerPrimesOver p E) (D.orbitArtinCharacter ι j) :=
  D.reading_involution_thetaSharp ι j _ fun v ↦
    (mem_layerPrimesOver_iff v).trans (D.relative.apply_eq_zero_iff_mem v).symm

/-- A presentation without added Euler factors and with trivial smoothing factor has
`theta = (D.thetaSharp)^ι`. -/
theorem Presentation.theta_eq_of_count_eq_zero (M : D.Presentation) (hc : M.count = 0)
    (hs : M.smoothing = 1) : M.theta = groupRingInvolution ℤ_[p] LayerGroup D.thetaSharp := by
  have : IsEmpty (Fin M.count) := by
    rw [hc]
    exact Fin.isEmpty'
  have h := M.analytic
  rw [hs, one_mul, Finset.prod_of_isEmpty, one_mul] at h
  exact ((congrArg (groupRingInvolution ℤ_[p] LayerGroup) h).trans
    (groupRingInvolution_involutive M.theta)).symm

/-- **The field `values` of `ConeArithmetic`** for a presentation with
`theta = (D.thetaSharp)^ι`, with the depleted set the primes at which the relative symbol
vanishes. -/
theorem Presentation.values_of_theta_eq (M : D.Presentation)
    (hθ : M.theta = groupRingInvolution ℤ_[p] LayerGroup D.thetaSharp)
    (ι : PadicAlgCl p →+* ℂ) (S : Finset (FinPlace F₀))
    (hS : ∀ v : FinPlace F₀, v ∈ S ↔ D.symbol v.asIdeal = 0) (j : Orbit) :
    ι (D.fieldReading j M.theta) = layerEulerReading p E b D.q S (D.orbitArtinCharacter ι j) := by
  rw [hθ]
  exact D.reading_involution_thetaSharp ι j S hS

end LayerRibetDatum

end New.OddPart.SelmerLayer
