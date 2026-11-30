import New.LiteratureInputs.BrumerStarkFullDualFitting
import New.LiteratureInputs.LayerQuotient

/-! # Finite-layer action on the full Pontryagin dual -/
noncomputable section
namespace ERH.LiteratureInputs
open New New.OddPart New.BrumerStark NumberField

private theorem divOffAct_mul' {H G : Type*} [Field H] [NumberField H]
    [Group G] [MulSemiringAction G H]
    (T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
    (g h : G) (d : divisorsOff H T) :
    divOffAct T (g * h) d = divOffAct T g (divOffAct T h d) := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  let v := primeAct (g * h)⁻¹ w
  have hw : w = primeAct (g * h) v := (primeAct_apply_inv (g * h) w).symm
  change divAct (g * h) d.val w = divAct g (divAct h d.val) w
  rw [hw, divAct_apply, primeAct_mul, divAct_apply, divAct_apply]

private theorem divOffAct_one' {H G : Type*} [Field H] [NumberField H]
    [Group G] [MulSemiringAction G H]
    (T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
    (d : divisorsOff H T) : divOffAct T (1 : G) d = d := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  change divAct (1 : G) d.val w = d.val w
  have he := divAct_apply (1 : G) d.val w
  simpa only [primeAct_one] using he

variable {ℓ b : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω] (𝔮 : FinPlace (maximalRealSubfield E))

local notation "R" => Additive (IdeleRayClassGroup (layerField ℓ E b) ∅
  (layerPlacesAbove ℓ E b 𝔮))
local notation "D" => layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮

theorem layerTwistAut_mul_false (g h : Gal(Ω / E)) :
    layerTwistAut (ℓ := ℓ) b 𝔮 (g * h) false =
      layerTwistAut b 𝔮 g false * layerTwistAut b 𝔮 h false := by
  refine Subtype.ext (RingEquiv.ext fun z ↦ Subtype.ext ?_)
  change (g * h) • (z : Ω) = g • (h • (z : Ω))
  exact mul_smul g h (z : Ω)

theorem layerTwistAut_eq_one_of_mem (g : Gal(Ω / E)) (hg : g ∈ layerKer ℓ E b) :
    layerTwistAut (ℓ := ℓ) b 𝔮 g false = 1 := by
  refine Subtype.ext (RingEquiv.ext fun z ↦ Subtype.ext ?_)
  change g • (z : Ω) = (z : Ω)
  exact z.property ⟨g, hg⟩

theorem layerRayClass_gal_mul (g h : Gal(Ω / E)) (a : R) :
    (galRayClassAut b (g * h) (empty_stable_twist b (g * h) false)
      (layerPlacesAbove_stable_twist b (g * h) false 𝔮)).toAdditive a =
    (galRayClassAut b g (empty_stable_twist b g false)
      (layerPlacesAbove_stable_twist b g false 𝔮)).toAdditive
        ((galRayClassAut b h (empty_stable_twist b h false)
          (layerPlacesAbove_stable_twist b h false 𝔮)).toAdditive a) := by
  obtain ⟨d, rfl⟩ := SelmerLayer.divisorToRay_surjective a
  change (twistRayClassAut b (g * h) false _ _).toAdditive (SelmerLayer.divisorToRay d) =
    (twistRayClassAut b g false _ _).toAdditive
      ((twistRayClassAut b h false _ _).toAdditive (SelmerLayer.divisorToRay d))
  rw [← divisorToRay_twist, ← divisorToRay_twist, ← divisorToRay_twist,
    layerTwistAut_mul_false, divOffAct_mul']

theorem layerRayClass_gal_eq_id (g : Gal(Ω / E)) (hg : g ∈ layerKer ℓ E b) (a : R) :
    (galRayClassAut b g (empty_stable_twist b g false)
      (layerPlacesAbove_stable_twist b g false 𝔮)).toAdditive a = a := by
  obtain ⟨d, rfl⟩ := SelmerLayer.divisorToRay_surjective a
  change (twistRayClassAut b g false _ _).toAdditive (SelmerLayer.divisorToRay d) = _
  rw [← divisorToRay_twist, layerTwistAut_eq_one_of_mem 𝔮 g hg, divOffAct_one']

def layerRayClassAction (g : Gal(Ω / E)) : R →+ R :=
  (galRayClassAut b g (empty_stable_twist b g false)
    (layerPlacesAbove_stable_twist b g false 𝔮)).toAdditive.toAddMonoidHom

/-- The actual full-dual action, before passing to the finite quotient. -/
def fullRayDualNativeRepresentation : Representation ℤ (Gal(Ω / E)) D where
  toFun g := (layerRayPontryaginConj 𝔮 g).toIntLinearMap
  map_one' := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    change f.val ((galRayClassAut b (1 : Gal(Ω / E))⁻¹ _ _).toAdditive a) = f.val a
    exact congrArg f.val (layerRayClass_gal_eq_id 𝔮 (1 : Gal(Ω / E))⁻¹
      ((layerKer ℓ E b).inv_mem (Subgroup.one_mem _)) a)
  map_mul' g h := by
    apply LinearMap.ext
    intro f
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro a
    change f.val ((galRayClassAut b (g * h)⁻¹ _ _).toAdditive a) =
      f.val ((galRayClassAut b h⁻¹ _ _).toAdditive
        ((galRayClassAut b g⁻¹ _ _).toAdditive a))
    change f.val (layerRayClassAction 𝔮 (g * h)⁻¹ a) =
      f.val (layerRayClassAction 𝔮 h⁻¹ (layerRayClassAction 𝔮 g⁻¹ a))
    rw [mul_inv_rev]
    exact congrArg f.val (layerRayClass_gal_mul 𝔮 h⁻¹ g⁻¹ a)

theorem fullRayDualNativeRepresentation_ker (g : Gal(Ω / E))
    (hg : g ∈ layerKer ℓ E b) :
    fullRayDualNativeRepresentation (b := b) 𝔮 g = 1 := by
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro a
  change f.val ((galRayClassAut b g⁻¹ _ _).toAdditive a) = f.val a
  rw [layerRayClass_gal_eq_id 𝔮 g⁻¹ ((layerKer ℓ E b).inv_mem hg)]

/-- The full source dual is genuinely a module over the finite cyclotomic layer. -/
def fullRayDualLayerRepresentation :
    Representation ℤ (Gal(Ω / E) ⧸ layerKer ℓ E b) D :=
  QuotientGroup.lift (layerKer ℓ E b) (fullRayDualNativeRepresentation 𝔮)
    (fun g hg ↦ fullRayDualNativeRepresentation_ker 𝔮 g hg)

/-- Reindex by the cyclotomic range used in the minus-group-ring identification. -/
def fullRayDualCyclicRepresentation :
    Representation ℤ
      (New.cyclotomicCharMod (Γ := Gal(Ω / E)) Ω (ℓ ^ b)).range D :=
  (fullRayDualLayerRepresentation 𝔮).comp
    (ERHLiteratureInputs.layerQuotientEquivRange ℓ E b).symm.toMonoidHom

end ERH.LiteratureInputs
