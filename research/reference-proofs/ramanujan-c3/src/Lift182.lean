import Coordinate182
namespace ResearchSupport.Defs.Ramanujan.C3.Annulus
noncomputable section
open Polynomial IsLocalRing
variable {R : Type} [CommRing R] [IsDomain R] [IsLocalRing R] [Finite (ResidueField R)]
  [IsAdicComplete (maximalIdeal R) R] (p : ℕ) [Fact p.Prime] [CharP R p]
local notation "q" => Nat.card (ResidueField R)

omit [IsAdicComplete (maximalIdeal R) R] in
theorem residue_power (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [Finite (ResidueField R)]
    [CharP R p] : ∃ n : ℕ, Nat.card (ResidueField R) = p^n := by
  let _ := Fintype.ofFinite (ResidueField R)
  let _ : CharP (ResidueField R) p :=
    CharP.of_ringHom_of_ne_zero (residue R) p (Fact.out : p.Prime).ne_zero
  obtain ⟨n,_,hn⟩ := FiniteField.card (ResidueField R) p
  exact ⟨n,Nat.card_eq_fintype_card.trans hn⟩

include p in
theorem unique_digit (x : ResidueField R) :
    ∃! a : R, a ^ q = a ∧ residue R a = x := by
  let _ := Fintype.ofFinite (ResidueField R)
  have hq : 1 < q := Finite.one_lt_card
  obtain ⟨n,hn⟩ := residue_power p R
  have hp : (q : R) = 0 := by
    have hn' : n ≠ 0 := by intro h; rw [hn,h,pow_zero] at hq; exact lt_irrefl _ hq
    rw [hn,Nat.cast_pow,CharP.cast_eq_zero R p,zero_pow hn']
  let f : Polynomial R := X^q-X
  have hm : f.Monic := monic_X_pow_sub (by rw [degree_X]; exact_mod_cast hq)
  have hd (a : R) : IsUnit (f.derivative.eval a) := by
    rw [show f = X^q-X from rfl,Polynomial.derivative_sub,derivative_X_pow,hp]
    simp
  have he (a : R) : f.eval a = a^q - a := by simp [f]
  obtain ⟨b,rfl⟩ := residue_surjective x
  have hb : f.eval b ∈ maximalIdeal R := by
    rw [← residue_eq_zero_iff,he,map_sub,map_pow,Nat.card_eq_fintype_card,FiniteField.pow_card,sub_self]
  obtain ⟨a,ha,hab⟩ := HenselianRing.is_henselian f hm b hb ((hd b).map (Ideal.Quotient.mk (maximalIdeal R)))
  have hh : residue R a = residue R b := by rw [← sub_eq_zero,← map_sub,residue_eq_zero_iff]; exact hab
  change f.eval a = 0 at ha
  refine ⟨a,⟨sub_eq_zero.mp ((he a).symm.trans ha),hh⟩,?_⟩
  rintro z ⟨hz,hzb⟩
  apply eq_of_eval_eq_zero_of_not_isUnit_sub _ ha _ (hd z)
  · rw [he,hz,sub_self]
  change z - a ∈ maximalIdeal R
  rw [← residue_eq_zero_iff,map_sub,hzb,hh,sub_self]
#print axioms unique_digit
