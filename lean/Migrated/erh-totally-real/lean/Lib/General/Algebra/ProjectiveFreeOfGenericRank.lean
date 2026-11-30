import Mathlib.RingTheory.Artinian.Module
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# A projective module over a semilocal ring is free of its generic rank

Let `R` be a commutative ring with finitely many maximal ideals — for instance a group ring
`ℤ_ℓ[G]` of a finite abelian group, or a quotient of it. A finite projective `R`-module `P` whose
rank is `n` at every minimal prime of `R` is free of rank `n`. The rank at the minimal primes can
be read after inverting a non-zero-divisor `x`: if `P[1/x]` is free of rank `n` over `R[1/x]`,
then `P` is free of rank `n`.

* `New.finite_maximalSpectrum_of_finite`: a finite algebra over a local ring has finitely many
  maximal ideals.
* `New.rankAtStalk_eq_of_forall_minimalPrimes`: the rank of a finite projective module is `n`
  everywhere if it is `n` at the minimal primes.
* `New.nonempty_basis_of_rankAtStalk_eq`: over a ring with finitely many maximal ideals, a finite
  projective module of constant rank `n` has a basis indexed by `Fin n`.
* `New.nonempty_basis_of_projective_of_away`: the statement with `R[1/x]` above.

## Relation to the literature

Known results. Freeness of finite projective modules of constant rank over a semilocal ring:
Stacks Project, Tag 02M9 (Mathlib: `Module.nonempty_basis_of_flat_of_finrank_eq`). That the rank
of a projective `ℤ_ℓ[G]`-module is determined by `ℚ_ℓ ⊗ P`: Swan, Induced representations and
projective modules, Ann. of Math. 71 (1960), Theorem 8.1 (here only the commutative case). Used
for the quadratic presentation of the Ritter–Weiss module: Dasgupta–Kakde, On the Brumer–Stark
conjecture, Ann. of Math. 197 (2023), Appendix A; Dasgupta–Kakde–Silliman–Wang,
arXiv:2310.16399, §4.4.
-/

namespace New

open Module TensorProduct

/-- A finite algebra over a local ring has finitely many maximal ideals. -/
theorem finite_maximalSpectrum_of_finite (O R : Type*) [CommRing O] [IsLocalRing O] [CommRing R]
    [Algebra O R] [Module.Finite O R] : Finite (MaximalSpectrum R) := by
  let 𝔪 := IsLocalRing.maximalIdeal O
  let I : Ideal R := 𝔪.map (algebraMap O R)
  have h𝔪 : 𝔪.IsMaximal := IsLocalRing.maximalIdeal.isMaximal O
  let _ : Field (O ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Module.Finite (O ⧸ 𝔪) (R ⧸ I) := Module.Finite.of_restrictScalars_finite O _ _
  have : IsArtinianRing (R ⧸ I) := IsArtinianRing.of_finite (O ⧸ 𝔪) (R ⧸ I)
  -- Every maximal ideal of `R` contains `I`, so it comes from a maximal ideal of `R ⧸ I`.
  have h_le (𝔫 : MaximalSpectrum R) : I ≤ 𝔫.asIdeal := by
    have h_max : (𝔫.asIdeal.comap (algebraMap O R)).IsMaximal :=
      Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (algebraMap O R)
        (algebraMap_isIntegral_iff.2 inferInstance) 𝔫.asIdeal
    rw [Ideal.map_le_iff_le_comap]
    exact (IsLocalRing.eq_maximalIdeal h_max).ge
  have h_surj : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have h_map (𝔫 : MaximalSpectrum R) : (𝔫.asIdeal.map (Ideal.Quotient.mk I)).IsMaximal := by
    refine (Ideal.map_eq_top_or_isMaximal_of_surjective _ h_surj 𝔫.isMaximal).resolve_left
      fun h_top ↦ 𝔫.isMaximal.ne_top ?_
    have h_comap := Ideal.comap_map_of_surjective (Ideal.Quotient.mk I) h_surj 𝔫.asIdeal
    rw [h_top, Ideal.comap_top, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 (h_le 𝔫)] at h_comap
    exact h_comap.symm
  refine Finite.of_injective (fun 𝔫 : MaximalSpectrum R ↦
    (⟨𝔫.asIdeal.map (Ideal.Quotient.mk I), h_map 𝔫⟩ : MaximalSpectrum (R ⧸ I))) fun 𝔫₁ 𝔫₂ h ↦ ?_
  have h_eq : 𝔫₁.asIdeal.map (Ideal.Quotient.mk I) = 𝔫₂.asIdeal.map (Ideal.Quotient.mk I) :=
    congrArg MaximalSpectrum.asIdeal h
  have h_comap (𝔫 : MaximalSpectrum R) :
      (𝔫.asIdeal.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = 𝔫.asIdeal := by
    rw [Ideal.comap_map_of_surjective _ h_surj, ← RingHom.ker_eq_comap_bot, Ideal.mk_ker,
      sup_eq_left.2 (h_le 𝔫)]
  ext1
  rw [← h_comap 𝔫₁, ← h_comap 𝔫₂, h_eq]

variable {R : Type*} [CommRing R] (P : Type*) [AddCommGroup P] [Module R P] [Module.Finite R P]
  [Module.Projective R P]

/-- For a maximal ideal `𝔪`, the dimension of `P / 𝔪 P` over `R / 𝔪` is the rank of `P` at `𝔪`. -/
lemma finrank_quotient_tensor_eq_rankAtStalk (𝔪 : Ideal R) [h𝔪 : 𝔪.IsMaximal] :
    finrank (R ⧸ 𝔪) ((R ⧸ 𝔪) ⊗[R] P) = rankAtStalk P ⟨𝔪, h𝔪.isPrime⟩ := by
  rw [rankAtStalk_eq]
  let e : 𝔪.ResidueField ⊗[R ⧸ 𝔪] ((R ⧸ 𝔪) ⊗[R] P) ≃ₗ[𝔪.ResidueField] 𝔪.ResidueField ⊗[R] P :=
    AlgebraTensorModule.cancelBaseChange _ _ _ _ _
  let _ : Field (R ⧸ 𝔪) := Ideal.Quotient.field 𝔪
  have : Module.Free (R ⧸ 𝔪) ((R ⧸ 𝔪) ⊗[R] P) := Module.Free.of_divisionRing _ _
  have h1 : finrank 𝔪.ResidueField (𝔪.ResidueField ⊗[R ⧸ 𝔪] ((R ⧸ 𝔪) ⊗[R] P)) =
      finrank (R ⧸ 𝔪) ((R ⧸ 𝔪) ⊗[R] P) := finrank_baseChange
  rw [← h1, e.finrank_eq]

/-- The rank of a finite projective module is `n` at every prime if it is `n` at every minimal
prime. -/
theorem rankAtStalk_eq_of_forall_minimalPrimes (n : ℕ)
    (h : ∀ 𝔭 : PrimeSpectrum R, 𝔭.asIdeal ∈ minimalPrimes R → rankAtStalk P 𝔭 = n)
    (𝔮 : PrimeSpectrum R) : rankAtStalk P 𝔮 = n := by
  have : Module.FinitePresentation R P := Module.finitePresentation_of_projective R P
  obtain ⟨𝔭, h𝔭, h_le⟩ := Ideal.exists_minimalPrimes_le (bot_le : ⊥ ≤ 𝔮.asIdeal)
  have h_prime : 𝔭.IsPrime := h𝔭.1.1
  rw [← rankAtStalk_eq_of_le_of_finite_of_flat P (p := ⟨𝔭, h_prime⟩) (q := 𝔮) h_le]
  exact h ⟨𝔭, h_prime⟩ h𝔭

/-- **A finite projective module of constant rank over a ring with finitely many maximal ideals is
free.** -/
theorem nonempty_basis_of_rankAtStalk_eq [Finite (MaximalSpectrum R)] (n : ℕ)
    (h : ∀ 𝔭 : PrimeSpectrum R, rankAtStalk P 𝔭 = n) : Nonempty (Basis (Fin n) R P) :=
  nonempty_basis_of_flat_of_finrank_eq R P n fun 𝔪 ↦ by
    have := 𝔪.isMaximal
    rw [finrank_quotient_tensor_eq_rankAtStalk P 𝔪.asIdeal, h]

/-- **A projective module is free of its generic rank.** Let `R` have finitely many maximal
ideals, `x` a non-zero-divisor of `R` and `S = R[1/x]`. If `P` is a finite projective `R`-module
such that `S ⊗ P` is free of rank `n` over `S`, then `P` is free of rank `n` over `R`. -/
theorem nonempty_basis_of_projective_of_away [Finite (MaximalSpectrum R)] {x : R}
    (hx : x ∈ nonZeroDivisors R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away x S]
    (n : ℕ) [Module.Free S (S ⊗[R] P)] (hn : finrank S (S ⊗[R] P) = n) :
    Nonempty (Basis (Fin n) R P) := by
  refine nonempty_basis_of_rankAtStalk_eq P n
    (rankAtStalk_eq_of_forall_minimalPrimes P n fun 𝔭 h𝔭 ↦ ?_)
  -- A minimal prime does not contain the non-zero-divisor `x`, so it comes from `R[1/x]`.
  have h_disj : Disjoint (Submonoid.powers x : Set R) (𝔭.asIdeal : Set R) := by
    rw [Set.disjoint_left]
    rintro y ⟨k, rfl⟩ hy
    exact notMem_nonZeroDivisors_of_mem_mem_minimalPrimes (𝔭.isPrime.mem_of_pow_mem k hy) h𝔭 hx
  obtain ⟨𝔮, rfl⟩ : 𝔭 ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) := by
    rw [PrimeSpectrum.localization_comap_range S (Submonoid.powers x)]
    exact h_disj
  rw [← rankAtStalk_baseChange (S := S) (M := P) 𝔮, rankAtStalk_eq_finrank_of_free, Pi.natCast_def]
  exact hn

end New
