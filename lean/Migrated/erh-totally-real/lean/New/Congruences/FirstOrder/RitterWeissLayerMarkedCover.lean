import New.Congruences.FirstOrder.RitterWeissRamifiedPlaces
import New.Congruences.FirstOrder.RitterWeissLayer
import New.Congruences.BrumerStark.AbelianClassNumberMinus

/-! # The marked places cover ramification on every physical cyclotomic layer -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate

open NumberField New.BrumerStark
attribute [local instance] layerBaseAlgebra
section Layer
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
variable {p : ℕ} [New.ThePrime p] (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField p E b

/-- The inertia calculation on the embedded layer gives ramification index
one in its ring of integers, at each place away from the tower prime. -/
theorem layer_ramificationIdx_eq_one [New.HasUnitSubStar E] (w : FinPlace H)
    (hw : w ∉ New.placesDividing H p) : w.asIdeal.ramificationIdx (𝓞 F) = 1 := by
  let U := (layerPlusSubgroup p E b).toSubgroup
  have := IsScalarTower.of_algebraMap_eq (R := F) (S := H) (A := New.Ω) (fun _ ↦ rfl)
  let : Fact U.IsOpen := ⟨(layerPlusSubgroup p E b).isOpen'⟩
  have hA : New.IsPlaceOver (New.placeOver w) (w.below F) :=
    w.isPlaceOver_placeOver.isPlaceOver_below
  have hv : (p : 𝓞 F) ∉ (w.below F).asIdeal := by
    change algebraMap (𝓞 F) (𝓞 H) (p : 𝓞 F) ∉ w.asIdeal
    rw [map_natCast]
    exact hw
  apply hA.ramificationIdx_eq_one_of_inertiaGroup_le U w.isPlaceOver_placeOver
  rw [(New.eq_fixingSubgroup_of_isProGalois (K := F) (L := H) (V := U)).1]
  intro τ hτ
  apply (mem_fixingSubgroup_iff _).2
  rintro _ ⟨x, rfl⟩
  exact inertiaGroup_fixes_layerField_of_not_dvd_prime b hv hA hτ x

end Layer

private local instance markedCoverPrime : New.ThePrime 2 := @New.ThePrime.mk 2 ⟨Nat.prime_two⟩

/-- On the actual parameter fields every ramified orbit is already in the
dyadic set. The conclusion holds for every choice of smoothing prime. -/
theorem stage_omittedRamifiedOrbits_isEmpty {k : Type} [Field k] [NumberField k]
    [IsTotallyReal k] (P : New.Parameters k) (s b : ℕ) (q : FinPlace (maximalRealSubfield (P.E s))) :
    IsEmpty (omittedRamifiedOrbits («F» := maximalRealSubfield (P.E s))
      (dyadicPlaces (E := P.E s) b) (layerPlacesAbove 2 (P.E s) b q)) := by
  apply (omittedRamifiedOrbits_isEmpty_iff ..).mpr
  intro w hr
  left
  rw [dyadicPlaces_coe]
  by_contra hw
  exact hr (layer_ramificationIdx_eq_one (E := P.E s) (p := 2) b w hw)

end New.OddPart.RitterWeiss.Tate
