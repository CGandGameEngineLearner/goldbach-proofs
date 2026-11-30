import Lib.Shimura.ThetaGroup
import Lib.Shimura.AbelianScheme.Pairings
import Mathlib.FieldTheory.Perfect

/-!
# Normalized special-fibre lifts of translations

Over a perfect residue field of characteristic `p`, a `p`-power torsion
translation preserving a line bundle has a unique lift of the same bounded
exponent to its space of global sections.
-/

noncomputable section

namespace New.Variety

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory Over
open scoped MonoidalCategory

variable {κ : Type} [Field κ] {A : Over (Spec (CommRingCat.of κ))} [AddObj A]
  {ι : Type} {L : LineBundle A.left ι} {z : 𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A}
  {T : Module.End κ (L.H0 κ)}

/-- Changing the rigidified lift by a unit multiplies its frame by that unit. -/
theorem IsTranslationLift.smul_unit (hT : IsTranslationLift L z T) (u : κˣ) :
    IsTranslationLift L z ((u : κ) • T) := by
  obtain ⟨f, ⟨⟨reg, trans⟩, unit⟩, read⟩ := hT
  refine ⟨fun i ↦ (u : κ) • f i, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i B C φ t ht
    simp [HSMul.hSMul, SMul.smul, reg i φ t ht]
  · intro i j B t hi hj
    simp [HSMul.hSMul, SMul.smul, trans i j B t hi hj, mul_left_comm]
  · intro i B t hi
    exact (u.isUnit.map (Spec.preimage (t ≫ A.hom)).hom).mul (unit i B t hi)
  · intro s i a B t hi ha
    change (Spec.preimage (t ≫ A.hom)).hom (u : κ) * (T s).val i B t =
      ((Spec.preimage (t ≫ A.hom)).hom (u : κ) * f (i, a) B t) * _
    rw [read s i a B t hi ha, mul_assoc]

/-- A `p^m`-torsion point in the kernel of the polarization has one and only
one translation lift on the nonzero space of sections whose `p^m`th power is
the identity. The original linear-system definitions provide the lift and
give its proportionality to any other lift. -/
theorem existsUnique_translationLift_pow_eq_one [Nontrivial (L.H0 κ)] (p m : ℕ)
    [ExpChar κ p] [PerfectRing κ p] (hA : HasConstFunctions A.hom)
    (hz : (p ^ m) • z = 0) (hK : L.picClass.pairing (toUnit A ≫ z) (𝟙 A) = 0) :
    ∃! T : Module.End κ (L.H0 κ), IsTranslationLift L z T ∧ T ^ (p ^ m) = 1 := by
  obtain ⟨T, hT⟩ := exists_isTranslationLift_iff.mpr hK
  have h0 : IsTranslationLift L 0 (1 : Module.End κ (L.H0 κ)) := by
    simpa using hT.pow 0
  have hpow : IsTranslationLift L 0 (T ^ (p ^ m)) := hz ▸ hT.pow (p ^ m)
  obtain ⟨c, hc⟩ := hpow.exists_eq_smul hA h0
  have hscalar : T ^ (p ^ m) = c • (1 : Module.End κ (L.H0 κ)) := LinearMap.ext hc
  have hc0 : c ≠ 0 := by
    intro h
    obtain ⟨v, hv⟩ := exists_ne (0 : L.H0 κ)
    obtain ⟨b, hb⟩ := h0.exists_eq_smul hA hpow
    apply hv
    simpa [hscalar, h] using hb v
  let F := iterateFrobeniusEquiv κ p m
  let u := F.symm (c⁻¹)
  have hu : u ^ (p ^ m) = c⁻¹ := F.apply_symm_apply _
  have hu0 : u ≠ 0 := (map_ne_zero F.symm).2 (inv_ne_zero hc0)
  let U := u • T
  have hU : IsTranslationLift L z U := hT.smul_unit (Units.mk0 u hu0)
  have hUn : U ^ (p ^ m) = 1 := by
    rw [show U = u • T from rfl, smul_pow, hu, hscalar, smul_smul, inv_mul_cancel₀ hc0, one_smul]
  refine ⟨U, ⟨hU, hUn⟩, ?_⟩
  rintro V ⟨hV, hVn⟩
  obtain ⟨r, hr⟩ := hV.exists_eq_smul hA hU
  have heq : V = r • U := LinearMap.ext hr
  rw [heq, smul_pow, hUn] at hVn
  have hr1 : r = 1 := F.injective <| by
    rw [map_one]
    exact smul_left_injective κ (one_ne_zero : (1 : Module.End κ (L.H0 κ)) ≠ 0)
      (hVn.trans (one_smul κ _).symm)
  simpa only [Commute, hr1, one_smul] using heq


/-- Normalized lifts of a constant subgroup of p-power exponent form a
representation on the actual space of sections of the special fibre. -/
theorem existsUnique_wildTranslationAction [Nontrivial (L.H0 κ)] {P : Type} [CommGroup P]
    (p m : ℕ) [ExpChar κ p] [PerfectRing κ p] (hA : HasConstFunctions A.hom)
    (z : Additive P →+ (𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A))
    (expP : ∀ a : P, a ^ (p ^ m) = 1)
    (kernel : ∀ a : P, L.picClass.pairing (toUnit A ≫ z (Additive.ofMul a)) (𝟙 A) = 0) :
    ∃! T : P →* Module.End κ (L.H0 κ),
      ∀ a, IsTranslationLift L (z (Additive.ofMul a)) (T a) := by
  let n := p ^ m
  have hz (a : P) : n • z (Additive.ofMul a) = 0 := by
    rw [← map_nsmul, ← ofMul_pow, expP, ofMul_one, map_zero]
  have lifts := fun a ↦ existsUnique_translationLift_pow_eq_one p m hA (hz a) (kernel a)
  choose S hS uniq using lifts
  have comm (a b : P) : Commute (S a) (S b) := by
    have rev : IsTranslationLift L (z (Additive.ofMul a) + z (Additive.ofMul b)) (S b * S a) := by
      rw [add_comm]
      exact (hS b).1.mul (hS a).1
    obtain ⟨r, hr⟩ := ((hS a).1.mul (hS b).1).exists_eq_smul hA rev
    have h : SemiconjBy (S a) (S b) (r • S b) := by
      change S a * S b = (r • S b) * S a
      rw [smul_mul_assoc]
      exact LinearMap.ext hr
    have hpow := (h.pow_right n).eq
    rw [smul_pow, (hS b).2, mul_one, smul_mul_assoc, one_mul] at hpow
    have hne : S a ≠ 0 := by
      intro h0
      have hpos : p ^ m ≠ 0 := pow_ne_zero m (expChar_ne_zero κ p)
      exact zero_ne_one (by simpa [h0, zero_pow hpos] using (hS a).2 :
        (0 : Module.End κ (L.H0 κ)) = 1)
    have hrn : r ^ n = 1 := smul_left_injective κ hne (hpow.symm.trans (one_smul κ _).symm)
    have hr1 : r = 1 := (iterateFrobeniusEquiv κ p m).injective <| by
      rw [map_one]
      exact hrn
    simpa only [Commute, hr1, one_smul] using h
  let T : P →* Module.End κ (L.H0 κ) :=
    { toFun := S
      map_one' := (uniq 1 1 ⟨by simpa using (hS 1).1.pow 0, one_pow _⟩).symm
      map_mul' a b := (uniq (a*b) (S a * S b) ⟨by
        simpa using (hS a).1.mul (hS b).1,
        by rw [(comm a b).mul_pow, (hS a).2, (hS b).2, one_mul]⟩).symm }
  refine ⟨T, fun a ↦ (hS a).1, fun V hV ↦ DFunLike.ext _ _ fun a ↦ ?_⟩
  exact uniq a (V a) ⟨hV a, by rw [← map_pow, expP, map_one]⟩

/-- The parallelogram law puts every constant subgroup of exponent dividing
`p^m` in the polarization kernel of the `p^m`th tensor power. This yields
its canonical wild deck action without prescribing any lifts. -/
theorem existsUnique_wildTranslationAction_pow {P : Type} [CommGroup P]
    (p m : ℕ) [ExpChar κ p] [PerfectRing κ p] (hA : HasConstFunctions A.hom)
    (hL : L.picClass.ParallelogramLaw (A := A)) [Nontrivial ((L.pow (p^m)).H0 κ)]
    (z : Additive P →+ (𝟙_ (Over (Spec (CommRingCat.of κ))) ⟶ A))
    (expP : ∀ a : P, a ^ (p ^ m) = 1) :
    ∃! T : P →* Module.End κ ((L.pow (p^m)).H0 κ),
      ∀ a, IsTranslationLift (L.pow (p^m)) (z (Additive.ofMul a)) (T a) := by
  apply existsUnique_wildTranslationAction p m hA z expP
  intro a
  rw [LineBundle.picClass_pow, hL.nsmul_pairing_eq_pairing_nsmul, ← comp_nsmul,
    ← map_nsmul, ← ofMul_pow, expP, ofMul_one, map_zero]
  simp [Pic.pairing]

end New.Variety

end
