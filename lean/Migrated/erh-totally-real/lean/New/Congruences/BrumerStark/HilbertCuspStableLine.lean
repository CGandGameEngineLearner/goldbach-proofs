import New.Congruences.BrumerStark.HilbertStrictTraceWeight

/-! # A localized Hilbert cusp form excludes a stable line in its representation -/

open NumberField New Matrix Polynomial New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped NumberField

namespace ERH.DKRibet

/-- A compatible representation with the ordinary inertia root at the primes over p
is irreducible. The archimedean estimate used here is proved on the localized vector. -/
theorem irreducible_of_localized_hilbert_cusp_on
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    {p k : ℕ} [Fact p.Prime] (hk : 1 < k)
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {ι : PadicAlgCl p →+* ℂ}
    {η χ : RayIdealClass F n hn →* PadicAlgCl p} {a : Ideal (𝓞 F) → PadicAlgCl p}
    (H : localizedPoint ι p k η χ a)
    (r : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : Continuous r)
    (hψ : IsOfFinOrder (hilbertRayAvatar (F := F) η))
    (T : Set (FinPlace F)) (dense : HilbertFrobeniusNearOne T)
    (ψ : Gal(Ω/F) →* (PadicAlgCl p)ˣ) (hfinite : IsOfFinOrder ψ)
    (det : ∀ g, (r g).val.det = (ψ g : PadicAlgCl p) *
      (cyclotomicCharIn (PadicAlgCl p) Ω p g : PadicAlgCl p)^(k-1))
    (inert : ∀ v : FinPlace F, (p : 𝓞 F) ∈ v.asIdeal → ∃ e : ℕ, 0 < e ∧
      ∀ t ∈ inertiaGroup Gal(Ω/F) (placeOver v), (r (t^e)).val.charpoly.IsRoot 1)
    (bad : Finset (FinPlace F))
    (good : ∀ v ∉ bad, v ∈ T → ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p → ∀ A : ClosurePlace,
      IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (r g).val.charpoly = X^2 - C (a v.asIdeal) * X + C (rayWeight η v.asIdeal * (v.q : PadicAlgCl p)^(k-1))) :
    ∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
      (∀ g x, x ∈ V → (r g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤ := by
  classical
  intro V hV
  by_contra! hproper
  obtain ⟨c,d,hc,hd,split⟩ := characters_of_stable_hilbert_line r hr V hV hproper
  obtain ⟨θ,S,even,matchFrob⟩ := hilbert_rank_one_realization ι (c/d) (hc.div' hd) (by
    intro v hv
    obtain ⟨e,he,hi⟩ := inert v hv
    obtain ⟨m,M,hM,-,h⟩ := hilbert_diagonal_inertial_weight _ r _ _ c d (k-1) hfinite det split he hi
    exact ⟨m,M,hM,h⟩)
  apply no_finite_hilbert_diagonal_ratio (w := k-1) (by omega) r _ hfinite det inert c d split
  let D := (narrowIdealModulus F n hn).finitePart.support
  let P := (above F p).finite_toSet.preimage IsDedekindDomain.HeightOneSpectrum.asIdeal_injective.injOn
  apply finite_order_hilbert_diagonal_ratio_of_strict_trace_on (k := k) (by omega) ι c d hc hd θ even
    (S ∪ (bad ∪ (D ∪ P.toFinset))) T dense (fun v hv ↦ matchFrob v (fun h ↦ hv (Finset.mem_union_left _ h)))
  intro v hv ht A hA g hg
  simp only [Finset.mem_union, not_or, Set.Finite.mem_toFinset] at hv
  have hn' : ¬v.asIdeal ∣ n := fun h ↦ hv.2.2.1 ((narrowModulus_support_iff F n hn v).mpr (Ideal.le_of_dvd h))
  have hp : v.asIdeal ∉ above F p := hv.2.2.2
  have poly := (split g).symm.trans (good v hv.2.1 ht hn' hp A hA g hg)
  have dt : (c g : PadicAlgCl p) * (d g : PadicAlgCl p) = rayWeight η v.asIdeal * (v.q : PadicAlgCl p)^(k-1) := by
    simpa using congrArg (fun f : (PadicAlgCl p)[X] ↦ f.eval 0) poly
  have tr : (c g : PadicAlgCl p) + (d g : PadicAlgCl p) = a v.asIdeal := by
    have z := congrArg (fun f : (PadicAlgCl p)[X] ↦ f.eval 1) poly
    simp only [eval_mul, eval_sub, eval_add, eval_pow, eval_C, eval_X, one_pow, mul_one] at z
    linear_combination dt - z
  have ray : rayWeight η v.asIdeal = (hilbertRayAvatar η g : PadicAlgCl p) := by
    change ((rayIdealClass F n hn v.asIdeal).map η).getD 0 = _
    rw [hilbertRayAvatar_at_frobenius η hn' hA hg]
    rfl
  obtain ⟨J,hJ,kill⟩ := hψ.exists_pow_eq_one
  have killed : (hilbertRayAvatar η g)^J = 1 := DFunLike.congr_fun kill g
  have unitNorm : ‖ι (hilbertRayAvatar η g : PadicAlgCl p)‖ = 1 := by
    apply Complex.norm_eq_one_of_pow_eq_one _ hJ.ne'
    simpa only [map_one, Units.val_one, Units.val_pow_eq_pow_val, map_pow] using
      congrArg (fun u : (PadicAlgCl p)ˣ ↦ ι u.val) killed
  constructor
  · rw [← map_mul,dt,ray,map_mul,norm_mul,unitNorm,one_mul,map_pow,map_natCast,norm_pow,Complex.norm_natCast]
  · rw [← map_add,tr]
    exact hilbert_localized_strict_hecke_trace H v hn' hp

/-- A compatible representation with the ordinary inertia root at the primes over p
is irreducible. The archimedean estimate used here is proved on the localized vector. -/
theorem irreducible_of_localized_hilbert_cusp
    {F : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F Ω]
    {p k : ℕ} [Fact p.Prime] (hk : 1 < k)
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {ι : PadicAlgCl p →+* ℂ}
    {η χ : RayIdealClass F n hn →* PadicAlgCl p} {a : Ideal (𝓞 F) → PadicAlgCl p}
    (H : localizedPoint ι p k η χ a)
    (r : Gal(Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : Continuous r)
    (hψ : IsOfFinOrder (hilbertRayAvatar (F := F) η))
    (det : ∀ g, (r g).val.det = (hilbertRayAvatar η g : PadicAlgCl p) *
      (cyclotomicCharIn (PadicAlgCl p) Ω p g : PadicAlgCl p)^(k-1))
    (inert : ∀ v : FinPlace F, (p : 𝓞 F) ∈ v.asIdeal → ∃ e : ℕ, 0 < e ∧
      ∀ t ∈ inertiaGroup Gal(Ω/F) (placeOver v), (r (t^e)).val.charpoly.IsRoot 1)
    (bad : Finset (FinPlace F))
    (good : ∀ v ∉ bad, ¬v.asIdeal ∣ n → v.asIdeal ∉ above F p → ∀ A : ClosurePlace,
      IsPlaceOver A v → ∀ g : Gal(Ω/F), IsFrob A v.q g →
        (r g).val.charpoly = X^2 - C (a v.asIdeal) * X + C (rayWeight η v.asIdeal * (v.q : PadicAlgCl p)^(k-1))) :
    ∀ V : Submodule (PadicAlgCl p) (Fin 2 → PadicAlgCl p),
      (∀ g x, x ∈ V → (r g).val *ᵥ x ∈ V) → V = ⊥ ∨ V = ⊤ := by
  exact irreducible_of_localized_hilbert_cusp_on hk H r hr hψ Set.univ hilbertFrobeniusNearOne_univ
    (hilbertRayAvatar η) hψ det inert bad (fun v hv _ ↦ good v hv)

end ERH.DKRibet
