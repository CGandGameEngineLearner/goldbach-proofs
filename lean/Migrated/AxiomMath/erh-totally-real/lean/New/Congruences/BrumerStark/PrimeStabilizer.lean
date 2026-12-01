import New.Congruences.BrumerStark.SelmerAction

/-!
# The automorphisms of a number field that preserve two sets of primes

The Selmer module `Sel_Σ^{Σ′}(H)` is a module over a group `G` acting on `H` by ring automorphisms
that preserves `Σ_H` and `Σ′_H` (`StablePrimes G S`). The largest such group is the subgroup
`primeStab S S'` of `RingAut H` defined here; in the application (`H` a layer of the cyclotomic
tower of a CM field `E`, `Σ_H` the primes over `ℓ`, `Σ′_H` the primes over a prime `𝔮` of `E⁺`) the
Galois group of `H` over `E⁺` is contained in it. For `ERH.DasguptaKakdeOddInput`.

* `primeStab S S'`, with `StablePrimes (primeStab S S') S` and `StablePrimes (primeStab S S') S'`;
* `mem_primeStab_of_forall`: membership from stability of the two sets under the automorphism.
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H]

/-- The ring automorphisms of `H` that preserve the two sets of primes `S`, `S'`. -/
def primeStab (S S' : Set (HeightOneSpectrum (𝓞 H))) : Subgroup (RingAut H) where
  carrier := {σ | ∀ w, (primeAct σ w ∈ S ↔ w ∈ S) ∧ (primeAct σ w ∈ S' ↔ w ∈ S')}
  one_mem' := fun w ↦ by rw [primeAct_one]; exact ⟨Iff.rfl, Iff.rfl⟩
  mul_mem' := fun {σ τ} hσ hτ w ↦ by
    rw [primeAct_mul]
    exact ⟨(hσ _).1.trans (hτ w).1, (hσ _).2.trans (hτ w).2⟩
  inv_mem' := fun {σ} hσ w ↦ by
    have h := hσ (primeAct σ⁻¹ w)
    rw [primeAct_apply_inv] at h
    exact ⟨h.1.symm, h.2.symm⟩

lemma mem_primeStab_of_forall {S S' : Set (HeightOneSpectrum (𝓞 H))} {σ : RingAut H}
    (hS : ∀ w, primeAct σ w ∈ S ↔ w ∈ S) (hS' : ∀ w, primeAct σ w ∈ S' ↔ w ∈ S') :
    σ ∈ primeStab S S' := fun w ↦ ⟨hS w, hS' w⟩

/-- The action of an element of the stabiliser on the primes is that of the automorphism. -/
lemma primeAct_coe {S S' : Set (HeightOneSpectrum (𝓞 H))} (g : primeStab S S')
    (w : HeightOneSpectrum (𝓞 H)) : primeAct g w = primeAct (g : RingAut H) w := rfl

instance (S S' : Set (HeightOneSpectrum (𝓞 H))) : StablePrimes (primeStab S S') S :=
  ⟨fun g w hw ↦ ((g.2 w).1).2 hw⟩

instance (S S' : Set (HeightOneSpectrum (𝓞 H))) : StablePrimes (primeStab S S') S' :=
  ⟨fun g w hw ↦ ((g.2 w).2).2 hw⟩

end New.BrumerStark
