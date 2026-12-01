import New.BrumerStark.OrdinaryCuspFamily
import New.Congruences.BrumerStark.RibetRayEuler
import New.Congruences.BrumerStark.RibetConductorArtin
import New.Congruences.FirstOrder.RibetLayerEuler
import New.Congruences.FirstOrder.RibetLayerGenerator

/-! # The common narrow ray quotient on the cyclotomic CM layer -/

noncomputable section

namespace New.OddPart.SelmerLayer

open New NumberField ERH.DKRibet New.BrumerStark New.OddPart.RitterWeiss.Tate
open GroundTheory.Global.AdeleBaseChange
open DedekindZetaZeroFree.AbelianQuotient New.BrumerStark.OrdinaryFamily

/-- The embedding of the maximal real subfield is inherited from the specified CM field. -/
noncomputable abbrev layerRealAlgebra (E : Type) [Field E] [NumberField E] [Algebra E Ω] :
    Algebra (maximalRealSubfield E) Ω :=
  Algebra.ofSubsemiring (maximalRealSubfield E)

/-- The inherited scalar map is the restriction of the specified embedding of E. -/
theorem layerRealAlgebra_map (E : Type) [Field E] [NumberField E] [Algebra E Ω] :
    (layerRealAlgebra E).algebraMap = (algebraMap E Ω).comp (algebraMap (maximalRealSubfield E) E) := rfl

variable (p : ℕ) [ThePrime p] (E : Type) [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (b : ℕ)

local notation "F" => maximalRealSubfield E
local notation "layer" => layerField p E b
local notation "G" => RibetLayerGroup p E b
local notation "U" => layerPlusSubgroup p E b

attribute [local instance] layerBaseAlgebra isAbelianGalois_layer_over_real

private local instance : @IsScalarTower F layer Ω Algebra.toSMul Algebra.toSMul Algebra.toSMul :=
  IsScalarTower.of_algebraMap_eq (R := F) (S := layer) (A := Ω) fun _ ↦ rfl

/-- The common conductor is taken for the complete abelian extension. -/
abbrev layerRibetConductor := ribetConductor F layer

/-- Away from p the physical CM tower is unramified, hence no such prime
divides the finite norm conductor, at any layer. -/
theorem layerRibetConductor_coprime [HasUnitSubStar E] (v : FinPlace F) (hp : (p : 𝓞 F) ∉ v.asIdeal) :
    v.asIdeal ⊔ layerRibetConductor p E b = ⊤ := by
  apply (normConductorIdeal_coprime F layer v).2
  intro w hw
  have eq : FinPlace.below F w = v := (below_eq_iff w v).2 hw
  let A := placeOver w
  have hAw : IsPlaceOver A w := FinPlace.isPlaceOver_placeOver (w : FinPlace layer)
  have hAv : IsPlaceOver A v := eq ▸ hAw.isPlaceOver_below
  have : Fact (U).toSubgroup.IsOpen := ⟨(U).isOpen'⟩
  apply Ideal.ramificationIdx_eq_one_iff.mp
  apply hAv.ramificationIdx_eq_one_of_inertiaGroup_le (Γ := Gal(Ω/F)) (L := layer) (U).toSubgroup hAw
  rw [(eq_fixingSubgroup_of_isProGalois (K := F) (L := layer) (V := (U).toSubgroup)).1]
  rintro g hg ⟨_,x,rfl⟩
  exact inertiaGroup_fixes_layerField_of_not_dvd_prime b hp hAv hg x

theorem layerRibetConductor_support [HasUnitSubStar E] :
    primeSupport (layerRibetConductor p E b) ⊆ above F p := by
  have hc := ribetConductor_ne_zero F layer
  have hpn : Ideal.span {(p : 𝓞 F)} ≠ 0 := mt Ideal.span_singleton_eq_bot.mp
    (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  intro a ha
  obtain ⟨prime, divides⟩ := (Ideal.mem_normalizedFactors_iff hc).mp (Multiset.mem_toFinset.mp ha)
  let v : FinPlace F := ⟨a, prime, fun h ↦ hc (le_bot_iff.mp (h ▸ divides))⟩
  apply Multiset.mem_toFinset.mpr
  refine (Ideal.mem_normalizedFactors_iff hpn).2 ⟨prime, (Ideal.span_singleton_le_iff_mem _).mpr ?_⟩
  by_contra h
  have htop := layerRibetConductor_coprime p E b v h
  exact prime.ne_top ((sup_eq_left.mpr divides).symm.trans htop)

/-- Exactly the finite primes dividing the conductor of the whole layer. -/
abbrev conductorPlaces := (narrowIdealModulus F (layerRibetConductor p E b) (ribetConductor_ne_zero F layer)).finitePart.support

namespace LayerRibetDatum

variable {p E b} (D : LayerRibetDatum (p := p) (E := E) (b := b))

abbrev tameLevel := layerRibetConductor p E b * D.q.asIdeal

theorem tameLevel_ne_zero : D.tameLevel ≠ 0 := mul_ne_zero (ribetConductor_ne_zero F layer) D.q.ne_bot

/-- The fixed surjective ray map for every character in every tame fibre. -/
abbrev rayToLayer : RayIdealClass F D.tameLevel D.tameLevel_ne_zero →* G :=
  ribetConductorArtin F layer D.tameLevel_ne_zero (dvd_mul_right _ _)

theorem rayToLayer_surjective : Function.Surjective D.rayToLayer :=
  ribetConductorArtin_surjective F layer D.tameLevel_ne_zero (dvd_mul_right _ _)

theorem rayToLayer_projection :
    D.rayToLayer.comp (exists_hilbert_ray_projection F D.tameLevel D.tameLevel_ne_zero).choose =
      AlgEquiv.restrictNormalHom layer := ribetConductorArtin_projection ..

/-- Read the same group character in the T2 scalar and in the Artin Euler
product of H5. The extra smoothing prime contributes its norm exactly once. -/
theorem thetaValue_eq_layerEulerReading [HasUnitSubStar E] (η : G →* ℂ)
    (ψ : RibetLayerQuotient p E b →* Multiplicative QZ)
    (h : ∀ t, η (layerQuotientRestriction p E b t) = (qzToComplex (ψ t) : ℂ)) :
    thetaValue p (η.comp D.rayToLayer) =
      layerEulerReading p E b D.q (conductorPlaces p E b) ψ := by
  let c := layerRibetConductor p E b
  have hc : c ≠ 0 := ribetConductor_ne_zero F layer
  let lower := ribetConductorArtin F layer hc (dvd_refl c)
  let η₀ := η.comp lower
  let χ := pullbackQZChar U ψ
  have same (g : Gal(Ω/F)) : η₀ ((exists_hilbert_ray_projection F c hc).choose g) = (qzToComplex (QZChar.toHom χ g) : ℂ) := by
    change η ((lower.comp (exists_hilbert_ray_projection F c hc).choose) g) = _
    rw [ribetConductorArtin_projection, pullbackQZChar_apply]
    exact h (QuotientGroup.mk g)
  have support := layerRibetConductor_support p E b
  have hqP : D.q.asIdeal ∉ above F p := fun hq ↦ D.away ((Ideal.span_singleton_le_iff_mem _).mp
    ((Ideal.mem_normalizedFactors_iff (mt Ideal.span_singleton_eq_bot.mp
      (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero))).mp (Multiset.mem_toFinset.mp hq)).2)
  have hqc : D.q ∉ conductorPlaces p E b := by
    intro hv
    apply hqP (support (Multiset.mem_toFinset.mpr ((Ideal.mem_normalizedFactors_iff hc).mpr
      ⟨D.q.isPrime,(narrowModulus_support_iff F c hc D.q).mp hv⟩)))
  have pull : η.comp D.rayToLayer = η₀.comp (rayRestriction hc D.tameLevel_ne_zero (dvd_mul_right _ _)) := by
    change η.comp (ribetConductorArtin F layer _ _) = (η.comp (ribetConductorArtin F layer hc (dvd_refl c))).comp _
    rw [MonoidHom.comp_assoc, ribetConductorArtin_restrict]
  rw [pull, thetaValue_single_smoothing hc (Ideal.prime_of_isPrime D.q.ne_bot D.q.isPrime) p support hqP,
    ribetRayValue_eq_artin η₀ χ same, ribetRayWeight_eq_artin η₀ χ same D.q hqc]
  unfold layerEulerReading
  change (_ * _) * (1 - (D.q.q : ℂ) * _) = (1 - _ * (D.q.q : ℂ)) * _ * _
  ring

end LayerRibetDatum
end New.OddPart.SelmerLayer
