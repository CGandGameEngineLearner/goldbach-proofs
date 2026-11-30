import New.Congruences.BrumerStark.HilbertLocalizedTrace
import New.Congruences.BrumerStark.HilbertCuspStableLine
import New.Congruences.BrumerStark.HilbertInertiaSpecialization

/-! # Ordinary Galois specialization at a cuspidal Hilbert point

The finite diamond character and the auxiliary ordinary quotients yield the
determinant and inertia roots used to exclude a stable line at the chosen
classical weight. The strict spherical trace estimate is proved on its nonzero cusp form.
-/

open NumberField New Matrix Polynomial New.BrumerStark New.BrumerStark.OrdinaryFamily
open DedekindZetaZeroFree.AbelianQuotient
open scoped NumberField

namespace ERH.DKRibet

/-- A Hilbert diamond character has finite exponent on the absolute Galois group. -/
theorem finite_order_hilbertRayAvatar {F : Type} [Field F] [NumberField F] [Algebra F Ω]
    {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {K : Type*} [CommMonoid K]
    (η : RayIdealClass F n hn →* K) : IsOfFinOrder (hilbertRayAvatar η) := by
  classical
  let := Fintype.ofFinite (RayIdealClass F n hn)
  refine isOfFinOrder_iff_pow_eq_one.mpr ⟨Fintype.card (RayIdealClass F n hn),
    Fintype.card_pos, MonoidHom.ext fun g ↦ ?_⟩
  change (η.toHomUnits ((exists_hilbert_ray_projection F n hn).choose g)) ^ _ = 1
  rw [← map_pow, pow_card_eq_one, map_one]

/-- The localized ordinary attachment from the cuspidal Hecke trace. Irreducibility is proved at
this point, including its needed inertial roots and finite nebentype. -/
theorem ordinary_representation_of_localized_cuspidal_point
    {F R ι : Type} [Field F] [NumberField F] [IsTotallyReal F] [Algebra F New.Ω]
    [CommRing R] [TopologicalSpace R] [CompactSpace R] {p : ℕ} [Fact p.Prime]
    {k : ℕ} (hk : 1 < k)
    (point : Option ι → R →+* PadicAlgCl p) (hpoint : ∀ i, Continuous (point i))
    (hsep : Function.Injective fun x : R ↦ fun i : ι ↦ point (some i) x)
    (r : Option ι → Gal(New.Ω/F) →* GL (Fin 2) (PadicAlgCl p)) (hr : ∀ i, Continuous (r i))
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
  have irr := irreducible_of_localized_hilbert_cusp hk localized (r none) (hr none)
    (finite_order_hilbertRayAvatar η)
    (fun g ↦ (readings g).1) (by
      intro v hv
      refine ⟨1, by decide, ?_⟩
      intro t ht
      rw [pow_one]
      have hdvd : p ∣ v.q := by
        have hq := v.one_lt_q
        rw [v.q_eq_pow_inertiaDeg hv] at hq ⊢
        obtain h | h := Nat.eq_zero_or_pos (v.asIdeal.inertiaDeg ℤ)
        · simp [h] at hq
        · exact dvd_pow_self _ h.ne'
      let J := Set.range (some : ι → Option ι)
      have sep : Function.Injective fun x : R ↦ fun j : J ↦ point j.1 x := by
        intro x y hxy
        apply hsep
        funext i
        exact congrFun hxy ⟨some i, i, rfl⟩
      have root := isRoot_at_weight_of_good_frobenius point hpoint r hr bad T detCoeff
        (fun i q hq A hA ↦ (hgood i q hq A hA).2) t 1 sep (by
          rintro _ ⟨i, rfl⟩
          obtain ⟨δ, M, -, unram, -, tri⟩ := hlocal v hdvd _ v.isPlaceOver_placeOver i
          let u : decompGroup Gal(Ω/F) (placeOver v) := ⟨t, ht.1⟩
          obtain ⟨h10, h11⟩ := tri u
          have H := (diagonal_and_charpoly_of_quotient M (r (some i) t) (δ u) h10 h11).2
          simp [H, unram u ht, Polynomial.IsRoot.def]) none
      simpa only [map_one] using root) (bad none) (by
      intro v hv hn hp A hA g hg
      simpa only [eigen,constant v hv hn hp] using (hgood none v hv A hA).2 g hg)
  exact ordinary_representation_of_localized_hilbert_point point hpoint hsep r hr irr c hc hodd
    bad T detCoeff hgood localized eigen constant hlocal

end ERH.DKRibet
