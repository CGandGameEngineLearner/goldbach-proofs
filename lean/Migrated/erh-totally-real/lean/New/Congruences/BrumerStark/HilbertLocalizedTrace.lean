import New.Congruences.BrumerStark.HilbertRayAvatar
import New.Congruences.BrumerStark.HilbertClassicalOrdinaryQuotient
import New.BrumerStark.OrdinaryCuspFamily

/-! # The determinant and residual trace of a localized Hilbert point

The normalized ideal coefficients and diamond character in the T2 maximal-ideal
factor determine both global readings of the attached representation. The two
characters use the same Artin projection to the narrow ray group.
-/

open NumberField New Matrix Polynomial New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient
open scoped NumberField

namespace ERH.DKRibet

private theorem hilbert_good_frobenius_dense
    {F : Type} [Field F] [NumberField F] [Algebra F Ω] {n : Ideal (𝓞 F)} (hn : n ≠ ⊥)
    (p : ℕ) [Fact p.Prime] (bad : Finset (FinPlace F)) {S : Set Gal(Ω/F)} (closed : IsClosed S)
    (good : ∀ v ∉ bad, ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p →
      ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g → g ∈ S) :
    ∀ g : Gal(Ω/F), g ∈ S := by
  classical
  intro g
  by_contra hg
  have hfinite := (above F p).finite_toSet.preimage IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn
  have exc := bad.finite_toSet.union ((narrowIdealModulus F n hn).finitePart.support.finite_toSet.union hfinite)
  obtain ⟨v, hv, -, A, hA, s, hs, hf, -⟩ := New.chebotarev closed.isOpen_compl ⟨g, hg⟩ exc
  have hb : v ∉ bad := fun h ↦ hv (Or.inl h)
  have hn' : ¬v.asIdeal ∣ n := fun h ↦ hv (Or.inr (Or.inl
    ((narrowModulus_support_iff F n hn v).mpr (Ideal.le_of_dvd h))))
  have hp' : v.asIdeal ∉ above F p := fun h ↦ hv (Or.inr (Or.inr h))
  exact hs (good v hb hn' hp' A hA s hf)

/-- The good traces alone determine the global Eisenstein residue of the normalized point. -/
theorem localized_hilbert_residual_of_good_traces
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {p k : ℕ} [Fact p.Prime]
    {ι : PadicAlgCl p →+* ℂ} {η χ : RayIdealClass F n hn →* PadicAlgCl p}
    {a : Ideal (𝓞 F) → PadicAlgCl p} (point : localizedPoint ι p k η χ a)
    {ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)} (hρ : Continuous ρ)
    {bad : Finset (FinPlace F)}
    (good : ∀ v ∉ bad, ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p →
      ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g → (ρ g).val.trace = a v.asIdeal) :
    ∀ g : Gal(Ω/F), ‖(ρ g).val.trace - (1 + (hilbertRayAvatar χ g : PadicAlgCl p))‖ < 1 := by
  let S := {g : Gal(Ω/F) | (ρ g).val.trace - (1 + (hilbertRayAvatar χ g : PadicAlgCl p)) ∈ Metric.ball 0 1}
  have closed : IsClosed S := (IsUltrametricDist.isClosed_ball (0 : PadicAlgCl p) 1).preimage
    ((Units.continuous_val.comp hρ).matrix_trace.sub
      (continuous_const.add (Units.continuous_val.comp (locallyConstant_hilbertRayAvatar χ).continuous)))
  intro g
  suffices g ∈ S by simpa only [S, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right] using this
  apply hilbert_good_frobenius_dense hn p bad closed _ g
  intro v hv hnv hp A hA t ht
  have ray : rayWeight χ v.asIdeal = (hilbertRayAvatar χ t : PadicAlgCl p) := by
    change ((rayIdealClass F n hn v.asIdeal).map χ).getD 0 = _
    rw [hilbertRayAvatar_at_frobenius χ hnv hA ht]
    rfl
  simpa only [S, Set.mem_ofPred_eq, Metric.mem_ball, dist_zero_right, good v hv hnv hp A hA t ht, ← ray]
    using point.2.1 v.asIdeal v.prime hnv hp

/-- The Frobenius polynomial of the selected cusp point supplies the global
determinant of the Wiles specialization and the Eisenstein residual trace on
every Galois element. -/
theorem localized_hilbert_determinant_and_residual_trace
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {p k : ℕ} [Fact p.Prime]
    {ι : PadicAlgCl p →+* ℂ} {η χ : RayIdealClass F n hn →* PadicAlgCl p}
    {a : Ideal (𝓞 F) → PadicAlgCl p} (point : localizedPoint ι p k η χ a)
    {ρ : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)} (hρ : Continuous ρ)
    {bad : Finset (FinPlace F)}
    (good : ∀ v ∉ bad, ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p →
      ∀ A : ClosurePlace, IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (ρ g).val.charpoly = X ^ 2 - C (a v.asIdeal) * X +
          C (rayWeight η v.asIdeal * (v.q : PadicAlgCl p) ^ (k - 1))) :
    ∀ g : Gal(Ω/F),
      (ρ g).val.det = ((hilbertRayAvatar η g * cyclotomicCharIn (PadicAlgCl p) Ω p g ^ (k - 1) :
        (PadicAlgCl p)ˣ) : PadicAlgCl p) ∧
      ‖(ρ g).val.trace - (1 + (hilbertRayAvatar χ g : PadicAlgCl p))‖ < 1 := by
  classical
  let _ : ThePrime p := ⟨⟩
  let detChar : Gal(Ω/F) →* (PadicAlgCl p)ˣ := hilbertRayAvatar η * (cyclotomicCharIn (PadicAlgCl p) Ω p (Γ := Gal(Ω/F))) ^ (k - 1)
  have hcyc : Continuous (cyclotomicCharIn (PadicAlgCl p) Ω p (Γ := Gal(Ω/F))) :=
    (continuous_algebraMap ℤ_[p] (PadicAlgCl p)).units_map.comp (continuous_cyclotomicChar p)
  have hdet : Continuous (fun g ↦ (detChar g : PadicAlgCl p)) := Units.continuous_val.comp
    ((locallyConstant_hilbertRayAvatar η).continuous.mul (hcyc.pow _))
  let S := {g : Gal(Ω/F) | (ρ g).val.det = (detChar g : PadicAlgCl p) ∧
    (ρ g).val.trace - (1 + (hilbertRayAvatar χ g : PadicAlgCl p)) ∈ Metric.ball 0 1}
  have closed : IsClosed S := (isClosed_eq (Units.continuous_val.comp hρ).matrix_det hdet).inter
    ((IsUltrametricDist.isClosed_ball (0 : PadicAlgCl p) 1).preimage
      ((Units.continuous_val.comp hρ).matrix_trace.sub
        (continuous_const.add (Units.continuous_val.comp (locallyConstant_hilbertRayAvatar χ).continuous))))
  intro g
  suffices hg : g ∈ S by
    exact ⟨hg.1, by simpa only [Metric.mem_ball, dist_zero_right] using hg.2⟩
  apply hilbert_good_frobenius_dense hn p bad closed _ g
  intro v hb hn' hp' A hA s hf
  have hp : (p : 𝓞 F) ∉ v.asIdeal := by
    intro h
    apply hp'
    apply Multiset.mem_toFinset.mpr
    apply (Ideal.mem_normalizedFactors_iff (I := Ideal.span {(p : 𝓞 F)}) ?_).mpr
    · exact ⟨v.isPrime, (Ideal.span_singleton_le_iff_mem _).mpr h⟩
    · exact mt Ideal.span_singleton_eq_bot.mp (Nat.cast_ne_zero.mpr (Fact.out : Nat.Prime p).ne_zero)
  have cyc : (cyclotomicCharIn (PadicAlgCl p) Ω p s : PadicAlgCl p) = v.q := by
    change algebraMap ℤ_[p] (PadicAlgCl p) ((cyclotomicChar Ω p s).val) = _
    rw [hf.cyclotomicChar_eq p (hA.valuation_natCast_eq_one_iff.mpr hp), map_natCast]
  have atFrob (θ : RayIdealClass F n hn →* PadicAlgCl p) :
      rayWeight θ v.asIdeal = (hilbertRayAvatar θ s : PadicAlgCl p) := by
    change ((rayIdealClass F n hn v.asIdeal).map θ).getD 0 = _
    rw [hilbertRayAvatar_at_frobenius θ hn' hA hf]
    rfl
  let b := rayWeight η v.asIdeal * (v.q : PadicAlgCl p) ^ (k - 1)
  have eqn : (ρ s).val.charpoly = X ^ 2 - C (a v.asIdeal) * X + C b := good v hb hn' hp' A hA s hf
  constructor
  · have h := congrArg (fun f : (PadicAlgCl p)[X] ↦ f.coeff 0) eqn
    change (ρ s).val.det = (hilbertRayAvatar η s : PadicAlgCl p) * (cyclotomicCharIn (PadicAlgCl p) Ω p s : PadicAlgCl p) ^ (k - 1)
    rw [cyc, ← atFrob]
    change (ρ s).val.det = b
    simpa [Matrix.charpoly_fin_two, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using h
  · have h := congrArg (fun f : (PadicAlgCl p)[X] ↦ f.coeff 1) eqn
    have tr : (ρ s).val.trace = a v.asIdeal := by
      simpa [Matrix.charpoly_fin_two, Polynomial.coeff_sub, Polynomial.coeff_X_pow] using h
    simpa only [Metric.mem_ball, dist_zero_right, tr, ← atFrob] using point.2.1 v.asIdeal v.prime hn' hp'

/-- The native ordinary Wiles caller on the exact good and U eigenvalues of
the stabilized form. The constant coefficients at good primes supply the
Galois determinant, and the local Eisenstein congruence gives the second output. -/
theorem ordinary_representation_of_localized_hilbert_point
    {F R ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    {k : ℕ}
    (point : Option ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (hsep : Function.Injective fun x : R ↦ fun i : ι ↦ point (some i) x)
    (r : Option ι → Gal(New.Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
    (irr : ∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
      (∀ g x, x ∈ V → (r none g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤)
    (c : Gal(New.Ω/F)) (hc : c*c = 1) (hodd : ∀ i : ι, (r (some i) c).val.det = -1)
    (bad : Option ι → Finset (FinPlace F)) (T detCoeff : FinPlace F → R)
    (hgood : ∀ i v, v ∉ bad i → ∀ A : ClosurePlace, New.IsPlaceOver A v →
      (∀ g ∈ inertiaGroup Gal(New.Ω/F) A, r i g = 1) ∧ ∀ g : Gal(New.Ω/F), New.IsFrob A v.q g →
        (r i g).val.charpoly = X ^ 2 - C (point i (T v)) * X + C (point i (detCoeff v)))
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {emb : PadicAlgCl p →+* ℂ}
    {η χ : RayIdealClass F n hn →* PadicAlgCl p} {a : Ideal (𝓞 F) → PadicAlgCl p}
    (localized : localizedPoint emb p k η χ a)
    (eigen : ∀ v : FinPlace F, point none (T v) = a v.asIdeal)
    (constant : ∀ v ∉ bad none, ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p →
      point none (detCoeff v) = rayWeight η v.asIdeal * (v.q : PadicAlgCl p) ^ (k - 1))
    (hlocal : ∀ v : FinPlace F, p ∣ v.q → ∀ A : ClosurePlace, New.IsPlaceOver A v → ∀ i : ι,
      ∃ (η : decompGroup Gal(New.Ω/F) A →* (PadicAlgCl p)ˣ) (M : GL (Fin 2) (PadicAlgCl p)),
        Continuous η ∧ (∀ g, g.val ∈ inertiaGroup Gal(New.Ω/F) A → η g = 1) ∧
        (∀ g, New.IsFrob A v.q g.val → (η g : PadicAlgCl p) = point (some i) (T v)) ∧
        ∀ g : decompGroup Gal(New.Ω/F) A, (M⁻¹ * r (some i) g * M).val 1 0 = 0 ∧
          (M⁻¹ * r (some i) g * M).val 1 1 = η g) :
    IsOrdinaryHilbertRepresentation F p k (bad none) (hilbertRayAvatar η) (fun v ↦ a v.asIdeal) (r none) ∧
      ∀ g : Gal(Ω/F), ‖(r none g).val.trace - (1 + (hilbertRayAvatar χ g : PadicAlgCl p))‖ < 1 := by
  obtain readings := localized_hilbert_determinant_and_residual_trace localized (hr none)
    (bad := bad none) (by
      intro v hv hn' hp' A hA g hg
      simpa only [eigen v, constant v hv hn' hp'] using (hgood none v hv A hA).2 g hg)
  have rep := ordinary_hilbert_representation_at_irreducible_point point hpoint hsep r hr irr
    c hc hodd bad T detCoeff hgood (hilbertRayAvatar η) (fun g ↦ (readings g).1) hlocal
  exact ⟨by simpa only [eigen] using rep, fun g ↦ (readings g).2⟩

end ERH.DKRibet
