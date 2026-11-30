import New.Congruences.BrumerStark.HilbertRayAvatar
import Lib.ClassField.Global.ArtinReciprocity
import New.BrumerStark.EisensteinCoefficients
import New.Congruences.BrumerStark.HilbertHeckeFrames

/-! # The finite idele character of the prescribed Hilbert ray avatar

The global Artin map takes a uniformizer to inverse arithmetic Frobenius.
Inverting the character pulled back along this map recovers the ideal reading.
-/

noncomputable section

open New NumberField New.BrumerStark DedekindZetaZeroFree.AbelianQuotient
open scoped Classical Topology

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [Algebra F Ω]
  {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {K : Type*} [CommSemiring K]
  (η : RayIdealClass F n hn →* K)
local notation "GalF" => Gal(Ω/F)

private def rayOnAbelianization : TopologicalAbelianization GalF →* Kˣ :=
  QuotientGroup.lift _ (hilbertRayAvatar η) (Subgroup.topologicalClosure_minimal _
    (Group.Abelianization.commutator_le_ker _) ((locallyConstant_hilbertRayAvatar η).isClosed_fiber 1))

/-- Arithmetic normalization of the prescribed ray character on every finite idele. -/
def hilbertRayFiniteCharacter : (𝔸f F)ˣ →* Kˣ :=
  ((rayOnAbelianization η).comp (artinMap GalF))⁻¹

theorem locallyConstant_hilbertRayFiniteCharacter : IsLocallyConstant (hilbertRayFiniteCharacter η) := by
  have h : IsLocallyConstant (rayOnAbelianization η) := by
    intro S
    apply (QuotientGroup.isQuotientMap_mk (_root_.commutator GalF).topologicalClosure).isOpen_preimage.mp
    exact locallyConstant_hilbertRayAvatar η S
  exact (h.comp_continuous continuous_artinMap).comp Inv.inv

/-- Reading through any lift of the Artin symbol gives the inverse ray avatar. -/
theorem hilbertRayFiniteCharacter_of_artin {t : (𝔸f F)ˣ} {g : GalF}
    (h : artinMap GalF t = (g : TopologicalAbelianization GalF)) :
    hilbertRayFiniteCharacter η t = (hilbertRayAvatar η g)⁻¹ := by
  change ((rayOnAbelianization η) (artinMap GalF t))⁻¹ = _
  rw [h]
  rfl

theorem hilbertRayFiniteCharacter_positive (r : Fˣ) (hr : IsTotallyPositive r.val) :
    hilbertRayFiniteCharacter η (principalIdele r) = 1 := by
  change (rayOnAbelianization η (artinMap GalF (principalIdele r)))⁻¹ = 1
  rw [artinMap_principalIdele_eq_one_of_isTotallyPositive hr, map_one, inv_one]

/-- The original ideal character is recovered at every prime outside its modulus. -/
theorem hilbertRayFiniteCharacter_uniformizer
    (w : FinPlace F) (hw : ¬w.asIdeal ∣ n) :
    (hilbertRayFiniteCharacter η (hilbertPrimeIdele w) : K) = rayWeight η w.asIdeal := by
  obtain ⟨g, hg, he⟩ :=
    w.isPlaceOver_placeOver.exists_isFrob_localArtin_eq_inv (Γ := GalF) (v_uniformizer w)
  have hart := w.isPlaceOver_placeOver.artinAt_eq_of_localArtin_eq he
  have hr : hilbertRayFiniteCharacter η (hilbertPrimeIdele w) = (hilbertRayAvatar η g.val⁻¹)⁻¹ :=
    hilbertRayFiniteCharacter_of_artin η (g := g.val⁻¹) ((artinMap_locIdele w (uniformizer w)).trans hart)
  rw [map_inv, inv_inv] at hr
  have hcoeff : rayWeight η w.asIdeal = (hilbertRayAvatar η g.val : K) := by
    change ((rayIdealClass F n hn w.asIdeal).map η).getD 0 = _
    rw [hilbertRayAvatar_at_frobenius η hw w.isPlaceOver_placeOver hg]
    rfl
  exact (congrArg Units.val hr).trans hcoeff.symm

end ERH.DKRibet
