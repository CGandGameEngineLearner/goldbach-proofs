import New.Congruences.BrumerStark.SelmerAction
import New.Congruences.BrumerStark.BurnsSequence

/-!
# The action of a group of automorphisms on divisors

Node M6 of `erh/designs/brumer-stark-dependency-map-erh-11.md` (Lemma 3.1 of Dasgupta–Kakde), for
`ERH.DasguptaKakdeOddInput`: the equivariance needed to make the maps of `BurnsSequence.lean`
maps of `G`-modules. For a group `G` acting on the number field `H` by field automorphisms:

* `New.BrumerStark.divAct g`: the action on divisors, `(g d)_{g w} = d_w`;
* `divMap_smoothAct`: the divisor map is equivariant, `div (g α) = g (div α)`;
* `divAct_mem_divisorsOff`, `divAct_mem_principalDivisors`: for a `G`-stable `S'` the divisors
  prime to `S'` and the principal divisors are stable.
-/

open IsDedekindDomain NumberField

namespace New.BrumerStark

variable {H : Type*} [Field H] [NumberField H] {G : Type*} [Group G] [MulSemiringAction G H]

/-- The action of `g` on the divisors of `H`: `(g d)_{g w} = d_w`. -/
noncomputable def divAct (g : G) :
    (HeightOneSpectrum (𝓞 H) →₀ ℤ) ≃+ (HeightOneSpectrum (𝓞 H) →₀ ℤ) :=
  (Finsupp.domCongr (primeAct (H := H) g) : (HeightOneSpectrum (𝓞 H) →₀ ℤ) ≃+ _)

omit [NumberField H] in
lemma divAct_apply (g : G) (d : HeightOneSpectrum (𝓞 H) →₀ ℤ) (w : HeightOneSpectrum (𝓞 H)) :
    divAct g d (primeAct g w) = d w := by
  simp [divAct, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- **The divisor map is equivariant**: `div (g α) = g (div α)`. -/
lemma divMap_smoothAct (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G)
    (α : smoothUnits H S') :
    divMap H S' (Additive.ofMul (smoothAct S' g α)) = divAct g (divMap H S' (Additive.ofMul α)) := by
  refine Finsupp.ext fun w ↦ ?_
  have hw : w = primeAct g (primeAct g⁻¹ w) := (primeAct_apply_inv g w).symm
  rw [hw, divAct_apply, divMap_apply, divMap_apply]
  exact ordAt_primeAct g (primeAct g⁻¹ w) (α : Hˣ)

omit [NumberField H] in
lemma divAct_mem_divisorsOff (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S'] (g : G)
    {d : HeightOneSpectrum (𝓞 H) →₀ ℤ} (hd : d ∈ divisorsOff H S') :
    divAct g d ∈ divisorsOff H S' := by
  intro w hw
  have h1 : w = primeAct g (primeAct g⁻¹ w) := (primeAct_apply_inv g w).symm
  rw [h1, divAct_apply]
  exact hd _ (StablePrimes.mem g⁻¹ w hw)

/-- The principal divisors are stable under `G`. -/
lemma divAct_mem_principalDivisors (S' : Set (HeightOneSpectrum (𝓞 H))) [StablePrimes G S']
    (g : G) (p : principalDivisors H S') :
    ∃ q : principalDivisors H S', ((q : divisorsOff H S') : HeightOneSpectrum (𝓞 H) →₀ ℤ) =
      divAct g ((p : divisorsOff H S') : HeightOneSpectrum (𝓞 H) →₀ ℤ) := by
  obtain ⟨α, rfl⟩ := divP_surjective S' p
  refine ⟨divP H S' (Additive.ofMul (smoothAct S' g (Additive.toMul α))), ?_⟩
  exact divMap_smoothAct S' g (Additive.toMul α)

end New.BrumerStark
