import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.GroupTheory.OrderOfElement

/-! # Restricting a local integral ring to a number field -/
noncomputable section
namespace ERH.CMReduction

open NumberField IsDedekindDomain IsLocalRing

/-- The integral elements of a number field inside a discretely valued field
with finite residue field form its localization at a finite prime. The centre
is determined by the nonunits of the original valuation ring. -/
theorem exists_restricted_localization {L Ω V : Type} [Field L] [NumberField L]
    [Field Ω] [CommRing V] [IsDomain V] [IsDiscreteValuationRing V]
    [Algebra V Ω] [IsFractionRing V Ω] [Finite (ResidueField V)] (i : L →+* Ω) :
    ∃ (w : HeightOneSpectrum (𝓞 L)) (T : Subalgebra (𝓞 L) L),
      IsLocalization.AtPrime T w.asIdeal ∧
      (∀ x : L, x ∈ T ↔ i x ∈ Set.range (algebraMap V Ω)) ∧
      ∀ r : 𝓞 L, r ∈ w.asIdeal ↔ ∃ z ∈ maximalIdeal V, algebraMap V Ω z = i r := by
  classical
  let tv := (algebraMap V Ω).range.comap i
  have val (x : L) : x ∈ tv ∨ x⁻¹ ∈ tv := by
    change IsLocalization.IsInteger V (i x) ∨ IsLocalization.IsInteger V (i x⁻¹)
    rw [map_inv₀]
    exact ValuationRing.isInteger_or_isInteger V (i x)
  let A := ValuationSubring.ofSubring tv val
  have inA (r : 𝓞 L) : (r : L) ∈ A := by
    change i (r : L) ∈ Set.range (algebraMap V Ω)
    apply IsIntegrallyClosed.isIntegral_iff.mp
    exact ((r.2.map (i.toIntAlgHom)).tower_top : IsIntegral V _)
  let j : 𝓞 L →+* A := (algebraMap (𝓞 L) L).codRestrict A inA
  let k := algebraMap V Ω
  let e : V ≃+* k.range := RingEquiv.ofBijective k.rangeRestrict
    ⟨fun _ _ h ↦ IsFractionRing.injective V Ω (congrArg Subtype.val h), k.rangeRestrict_surjective⟩
  let m : A →+* V := e.symm.toRingHom.comp ((i.comp A.subtype).codRestrict k.range (fun x ↦ x.2))
  have mval (x : A) : algebraMap V Ω (m x) = i x := by
    exact congrArg Subtype.val (e.apply_symm_apply _)
  let J := (maximalIdeal V).comap (m.comp j)
  let _ := Fintype.ofFinite (ResidueField V)
  let c := Fintype.card (ResidueField V)
  have cpos : 0 < c := Fintype.card_pos
  have cJ : (c : 𝓞 L) ∈ J := by
    change (m.comp j) (c : 𝓞 L) ∈ maximalIdeal V
    rw [map_natCast, ← residue_eq_zero_iff, map_natCast]
    exact Nat.cast_card_eq_zero _
  have nz : J ≠ ⊥ := fun h ↦ (Nat.cast_ne_zero.mpr cpos.ne') (show (c : 𝓞 L) = 0 from by simpa [h] using cJ)
  let w : HeightOneSpectrum (𝓞 L) := ⟨J, Ideal.comap_isPrime _ _, nz⟩
  let T := Localization.subalgebra.ofField L w.asIdeal.primeCompl w.asIdeal.primeCompl_le_nonZeroDivisors
  have ht : A ≠ ⊤ := by
    intro h
    have hc : (c : L) ≠ 0 := Nat.cast_ne_zero.mpr cpos.ne'
    have hx : (c : L)⁻¹ ∈ A := h ▸ show (c : L)⁻¹ ∈ (⊤ : ValuationSubring L) from trivial
    have unit : IsUnit (j (c : 𝓞 L)) := isUnit_iff_exists_inv.mpr
      ⟨⟨_,hx⟩, Subtype.ext (mul_inv_cancel₀ hc)⟩
    exact (show ¬IsUnit (m (j (c : 𝓞 L))) from cJ) (unit.map m)
  have incl : w.valuationSubringAtPrime L ≤ A := by
    rintro _ ⟨r,s,hs,rfl⟩
    have hu : IsUnit (m (j s)) := not_not.mp (fun hn ↦ hs (show (m.comp j) s ∈ maximalIdeal V from hn))
    have hu' : i (s : L) = algebraMap V Ω (m (j s)) := (mval (j s)).symm
    change i ((r : L) * (s : L)⁻¹) ∈ Set.range (algebraMap V Ω)
    exact ⟨m (j r) * ↑hu.unit⁻¹, by
      rw [map_mul, map_mul, map_inv₀, hu', mval]
      congr 1
      exact (Units.val_inv_eq_inv_val (Units.map k.toMonoidHom hu.unit))⟩
  have eqv := ValuationSubring.eq_of_le_of_ne_top _ incl ht
  refine ⟨w,T,inferInstance,fun x ↦ ?_,fun r ↦ ?_⟩
  · change x ∈ w.valuationSubringAtPrime L ↔ x ∈ A
    rw [eqv]
  · change m (j r) ∈ maximalIdeal V ↔ _
    constructor
    · intro h
      exact ⟨_,h,mval _⟩
    · rintro ⟨z,hz,eq⟩
      exact (IsFractionRing.injective V Ω ((mval (j r)).trans eq.symm)) ▸ hz

end ERH.CMReduction
