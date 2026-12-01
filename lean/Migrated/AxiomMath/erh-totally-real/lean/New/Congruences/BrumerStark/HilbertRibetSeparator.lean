import New.Congruences.BrumerStark.HilbertRayAvatar
import New.Congruences.BrumerStark.HilbertRegularInertia
import New.Congruences.BrumerStark.RibetFiniteStabilizer
import New.Congruences.BrumerStark.RibetOrdinaryRatios

/-! # The simultaneous Ribet separator for the ordinary Hilbert family

Use global irreducibility to rule out a globally fixed line. Inside a finite-index
stabilizer's normal core intersect with the ray kernel of the *actual* nebentype.
Positive weight supplies regular inertia there, even when the prime ramifies over ℚ.
The integral trace congruence places the prescribed fibre outside every such stabilizer. -/

namespace ERH.DKRibet

open New NumberField Matrix
open DedekindZetaZeroFree.AbelianQuotient

/-- The element in DK Proposition 9.3 directly from the ordinary representations,
their integral trace congruence and the unit gap. Every specified local column
is moved, including the columns of quadratic inductions. -/
theorem exists_hilbert_ribet_separator {F f v Q T W : Type} [Field F] [NumberField F] [Algebra F Ω]
    {p k : ℕ} [Fact p.Prime] [Finite f] [Finite v] [Group Q] [Finite Q]
    [CommRing T] [IsLocalRing T] [CommRing W] [Nontrivial W]
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {bad : Finset (FinPlace F)}
    (hk : 1 < k) (η : f → RayIdealClass F n hn →* PadicAlgCl p)
    {a : f → FinPlace F → PadicAlgCl p} {ρ : f → Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)}
    (attached : ∀ i, IsOrdinaryHilbertRepresentation F p k bad (hilbertRayAvatar (η i)) (a i) (ρ i))
    (prime : v → FinPlace F) (hp : ∀ j, p ∣ (prime j).q) (A : v → ClosurePlace)
    (hA : ∀ j, IsPlaceOver (A j) (prime j)) (π : Gal(Ω/F) →* Q) (hπ : Function.Surjective π) (q : Q)
    (M : v → f → GL (Fin 2) (PadicAlgCl p)) (e : T →+* (f → PadicAlgCl p)) (φ : T →+* W)
    (tr : Gal(Ω/F) → T) (α δ : Gal(Ω/F) →* Tˣ)
    (htr : ∀ g i, (ρ i g).val.trace = e (tr g) i)
    (cong : ∀ g, φ (tr g) = φ (α g) + φ (δ g))
    (gap : ∀ g, π g = q → IsUnit ((α g : T) - δ g)) :
    ∃ τ : Gal(Ω/F), π τ = q ∧ ∀ j i, τ ∉ ordinaryLineStabilizer (ρ i) (PadicAlgCl p ∙ (M j i).val.col 0) := by
  let ray := (exists_hilbert_ray_projection F n hn).choose
  let eval (i : f) := (Pi.evalRingHom (fun _ : f ↦ PadicAlgCl p) i).comp e
  obtain ⟨τ, hτ, move⟩ := exists_separating_of_hecke_congruence π hπ q
    (fun ji : v × f ↦ ρ ji.2) (fun ji ↦ M ji.1 ji.2) (by
      rintro ⟨j,i⟩ allStable
      have full (g : Gal(Ω/F)) : g ∈ ordinaryLineStabilizer (ρ i)
          (PadicAlgCl p ∙ (M j i).val.col 0) := by rw [allStable]; trivial
      exact ((attached i).2.2.1 _ (fun g x hx ↦ (full g x).2 hx)).elim
        (ordinary_column_proper _).1 (ordinary_column_proper _).2) (by
      rintro ⟨j,i⟩ J hJ
      obtain ⟨s, hs, _, reg⟩ := exists_regular_ordinary_inertia hk (attached i) (hp j) (hA j)
        (J ⊓ ray.ker) (by
          intro t ht
          change (η i).toHomUnits (ray t) = 1
          rw [show ray t = 1 from ht.2, map_one])
      exact ⟨s, hs.1, reg⟩) (fun ji ↦ eval ji.2) φ tr α δ (fun g ji ↦ (htr g ji.2).symm) cong gap
  exact ⟨τ, hτ, fun j i ↦ move (j,i)⟩

end ERH.DKRibet
