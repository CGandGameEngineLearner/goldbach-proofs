module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.WittCoordinatePolynomials.DepRestrictSupport
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ArtinHasseExponentials.RangeCoeff

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open MvPolynomial

variable {p : ℕ} [Fact p.Prime]

def rangeCoeff_3 (c : ℕ → ℕ) (n : ℕ) {S : Type} [CommRing S] (ξ : WittVector p S) (ν : S) : S :=
  ∏ k ∈ Finset.range n, ∑ i ∈ Finset.range (p ^ n), (c i : S) * (ξ.coeff k * ν ^ p ^ k) ^ i

variable (p) in
structure WittVectorRangeCoeffToZModData (c : ℕ → ℕ) : Prop where
  zero : c 0 = 1
  one : c 1 = 1
  add : ∀ (S : Type) [CommRing S], (p : S) = 0 → ∀ (n : ℕ) (ν : S), ν ^ p ^ n = 0 → ∀ ξ η : WittVector p S,
    rangeCoeff_3 c n (ξ + η) ν = rangeCoeff_3 c n ξ ν * rangeCoeff_3 c n η ν

theorem rangeCoeffIdentity (c : ℕ → ℕ) (n : ℕ) {S S' : Type} [CommRing S] [CommRing S'] (f : S →+* S')
    (ξ : WittVector p S) (ν : S) : f (rangeCoeff_3 c n ξ ν) = rangeCoeff_3 c n (WittVector.map f ξ) (f ν) := by
  simp [rangeCoeff_3, WittVector.map_coeff]

theorem existsPowIdentityPadicInt : ∃ c, WittVectorRangeCoeffToZModData p c := by
  obtain ⟨b, hb0Impl, hb1, hb⟩ := PowCompXCompTheory.powIdentity_137 p
  refine ⟨fun i => (PadicInt.toZMod (b i)).val, by simp [hb0Impl, ZMod.val_one], by simp [hb1, ZMod.val_one], ?_⟩
  intro S _ hS n ν hν ξ η
  let f : ℤ_[p] →+* S := (ZMod.castHom (ringChar.dvd hS) S).comp PadicInt.toZMod
  have hf (i : ℕ) : ((PadicInt.toZMod (b i)).val : S) = f (b i) := ZMod.natCast_val _
  simpa only [rangeCoeff_3, PowCompXCompTheory.rangeCoeff_7, hf] using PowCompXCompTheory.rangeCoeffIdentity_2 hb0Impl (hb n) f hν ξ η

end ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
