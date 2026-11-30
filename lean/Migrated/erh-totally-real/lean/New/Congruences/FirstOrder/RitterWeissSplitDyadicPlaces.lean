import New.Congruences.FirstOrder.LayerFieldCM
import New.Congruences.BrumerStark.DyadicCMPlaceIndex
import New.Congruences.FirstOrder.RitterWeissLayerRoster
import Lib.General.NumberTheory.FrobeniusOrbits

/-! # The fixed dyadic roster and the full dyadic roster at a physical stage -/

noncomputable section
namespace New.OddPart.RitterWeiss.Tate
open NumberField IsDedekindDomain GroundTheory.Global.AdeleBaseChange

theorem cmConjugation_smul_finPlace {F K : Type} [Field F] [IsTotallyReal F]
    [Field K] [NumberField K] [IsCMField K] [Algebra F K] (w : FinPlace K) :
    cmConjugation F K • w = star w := by
  apply HeightOneSpectrum.ext
  ext x
  have h := comapPrime_eq_inv_smul (cmConjugation F K)⁻¹ w
  rw [inv_inv] at h
  rw [← h, New.mem_star_place]
  have hinv : (cmConjugation F K)⁻¹ = cmConjugation F K :=
    inv_eq_of_mul_eq_one_right (AlgEquiv.ext fun y ↦ star_star y)
  rw [hinv]
  rfl

attribute [local instance] layerRosterDyadicPrime layerRosterBaseAlgebra
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E New.Ω]
local notation "F" => maximalRealSubfield E
variable (b : ℕ)
local notation "H" => layerField 2 E b
local notation "dyadic" => dyadicPlaces (E := E) b

/-- The primitive root of the stage field persists in the layer. Every
prime above two is therefore exchanged with a distinct conjugate. -/
theorem layer_dyadic_conjugation_ne [New.HasPrimitiveRoot5040 E] (w : FinPlace H) (hw : w ∈ dyadic) :
    cmConjugation F H • w ≠ w := by
  obtain ⟨ζ,hζ⟩ := New.HasPrimitiveRoot5040.exists_primitive_root (E := E)
  let : New.HasPrimitiveRoot5040 H := ⟨⟨algebraMap E H ζ, hζ.map_of_injective (algebraMap E H).injective⟩⟩
  rw [cmConjugation_smul_finPlace]
  apply New.HasPrimitiveRoot5040.isSplit_of_two_mem
  simpa [dyadicPlaces] using hw

theorem layer_fixed_dyadic_eq_empty [New.HasPrimitiveRoot5040 E] :
    cmFixedPlaces F dyadic = ∅ := by
  classical
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro w hw
  obtain ⟨h,hf⟩ := Finset.mem_filter.mp hw
  exact layer_dyadic_conjugation_ne b w h hf

omit [IsCMField E] in
theorem layer_dyadic_nonempty : (dyadic).Nonempty := by
  obtain ⟨w,hw⟩ := New.FinPlace.exists_natCast_mem H 2
  exact ⟨w, by simpa [dyadicPlaces] using hw⟩

/-- The index theorem and the full kernel presentation use different
finite place sets at every physical parameter stage. -/
theorem stage_dyadic_rosters_ne {k : Type} [Field k] [NumberField k] [IsTotallyReal k]
    (params : New.Parameters k) (s n : ℕ) :
    cmFixedPlaces (maximalRealSubfield (params.E s)) (dyadicPlaces (E := params.E s) n) ≠
      dyadicPlaces (E := params.E s) n := by
  rw [layer_fixed_dyadic_eq_empty]
  exact (layer_dyadic_nonempty (E := params.E s) n).ne_empty.symm

end New.OddPart.RitterWeiss.Tate
