import Lib.ClassField.GreenbergWiles.SelmerLevels
import New.Congruences.FirstOrder.OddClasses

/-!
# Node D3: Finiteness, finite generation, and `(X ^ m - 1)` annihilation of `layerCharsMinus`

This file proves the finiteness and cyclotomic-layer action properties (Brumer–Stark dependency map
`#1823`, Node **D3**) for the Pontryagin-dual character modules `New.OddPart.layerChars` and
`New.OddPart.layerCharsMinus` over any finite free `ℓ`-adic coefficient ring
`[New.PadicIntegerRing O ℓ]` (in particular `O = ℤ_[ℓ]`):

* `New.OddPart.finite_layerChars_of_inertiaAbove` & `New.OddPart.finite_layerCharsMinus_of_inertiaAbove`:
  for any finite set `S` of finite places of `E` and any vanishing set `I ⊇ New.inertiaAbove Sᶜ`,
  both `layerChars ℓ E O b B I` and `layerCharsMinus hI_star` are finite, via
  `New.finite_cocycles_unramified_outside` (`Lib.ClassField.GreenbergWiles.SelmerLevels`) applied to
  the open subgroup `G = New.OddPart.layerKer ℓ E b` over `H_b = New.OddPart.layerField ℓ E b`.
* Specializations to BOTH Brumer–Stark modules:
  * **Odd-prime `T`-ray dual (`T2`, Dasgupta–Kakde):**
    `New.OddPart.finite_layerChars_inertiaAwayFrom` and
    `New.OddPart.finite_layerCharsMinus_inertiaAwayFrom`.
  * **Localized `S_ℓ`-class dual (`T1`, DKSW at `ℓ = 2`):**
    `New.OddPart.finite_layerChars_splitInertia` and
    `New.OddPart.finite_layerCharsMinus_splitInertia`.
* Finite generation and finite length over `O` and over `O[X]` (`X` acting as `layerMinusConj g`),
  producing an explicit `Fin r` generating family for `StrongBrumerStarkStatement`:
  `New.OddPart.module_finite_layerCharsMinus_of_inertiaAbove`,
  `New.OddPart.length_layerCharsMinus_ne_top_of_inertiaAbove`,
  `New.OddPart.exists_fin_generators_layerCharsMinus_of_inertiaAbove`, and
  `New.OddPart.exists_fin_generators_layerCharsMinus_inertiaAwayFrom`.
* Exact `(X ^ m - 1)` and `ℓ ^ B` annihilation and abelian factorization of `layerMinusConj`
  through `Γ_b = Gal(Ω/E) ⧸ layerKer ℓ E b`:
  `New.OddPart.layerMinusConj_pow_eq_one`, `New.OddPart.layerMinusConj_eq_of_inv_mul_mem_layerKer`,
  `New.OddPart.layerMinusConj_comm`, `New.OddPart.aeval_X_pow_sub_one_layerMinusConj_eq_zero`,
  `New.OddPart.pow_prime_smul_layerCharsMinus_eq_zero`,
  `New.OddPart.aeval_C_pow_prime_layerMinusConj_eq_zero`,
  `New.OddPart.single_X_pow_sub_one_mem_relationsOf`, and
  `New.OddPart.single_C_pow_prime_mem_relationsOf`.
-/

noncomputable section

open NumberField Polynomial

namespace New.OddPart

section AbstractModule

/-- Any finite `O`-module `N` equipped with an endomorphism `G : N →ₗ[O] N` admits a finite
generating family `φ : Fin r → N` over `O[X]` (`X` acting as `G`). -/
theorem exists_fin_generators_of_finite {O N : Type} [CommRing O] [AddCommGroup N] [Module O N]
    [Finite N] (G : N →ₗ[O] N) :
    ∃ (r : ℕ) (φ : Fin r → N), ∀ x : N, ∃ v : Fin r → O[X], x = ∑ i, aeval G (v i) (φ i) := by
  classical
  let _ : Fintype N := Fintype.ofFinite N
  let e := Fintype.equivFin N
  refine ⟨Fintype.card N, e.symm, fun x ↦ ⟨fun i ↦ if i = e x then (1 : O[X]) else 0, ?_⟩⟩
  rw [Finset.sum_eq_single (e x)]
  · dsimp only
    rw [ite_eq_left rfl, aeval_one, one_apply_eq_self, Equiv.symm_apply_apply]
  · intro i _ hi
    dsimp only
    rw [ite_eq_right hi, aeval_zero, LinearMap.zero_apply]
  · intro hx
    exact absurd (Finset.mem_univ (e x)) hx

/-- Membership in `New.OddPart.relationsOf G φ`. -/
lemma mem_relationsOf_iff {O N ι : Type} [CommRing O] [AddCommGroup N] [Module O N] [Fintype ι]
    (G : N →ₗ[O] N) (φ : ι → N) (v : ι → O[X]) :
    v ∈ New.OddPart.relationsOf G φ ↔ ∑ i, aeval G (v i) (φ i) = 0 :=
  Iff.rfl

/-- If a polynomial `P : O[X]` annihilates an endomorphism `G : N →ₗ[O] N`, then for any family
`φ : ι → N`, every coordinate vector `Pi.single i P` lies in `relationsOf G φ`. -/
theorem single_mem_relationsOf_of_aeval_eq_zero {O N ι : Type} [CommRing O] [AddCommGroup N]
    [Module O N] [Fintype ι] [DecidableEq ι] (G : N →ₗ[O] N) (φ : ι → N) {P : O[X]}
    (hP : aeval G P = 0) (i : ι) :
    Pi.single i P ∈ New.OddPart.relationsOf G φ := by
  rw [mem_relationsOf_iff, Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, hP, LinearMap.zero_apply]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, aeval_zero, LinearMap.zero_apply]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end AbstractModule

section Finiteness

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω] {O : Type} [CommRing O] [New.PadicIntegerRing O ℓ]

private lemma finite_quotSpan_prime_pow (B : ℕ) : Finite (New.QuotSpan ((ℓ : O) ^ B)) := by
  have hℓ : (ℓ : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  exact Ring.HasFiniteQuotients.finiteQuotient (by simp [pow_ne_zero B hℓ])

omit [IsCMField E] in
/-- **General finiteness of `layerChars`:** if `I ⊆ Gal(Ω/E)` contains all inertia groups above
places of `E` outside a finite set `S`, then `layerChars ℓ E O b B I` is finite. -/
theorem finite_layerChars_of_inertiaAbove {b B : ℕ} {S : Set (FinPlace E)} (hS : S.Finite)
    {I : Set Gal(New.Ω / E)} (hSI : New.inertiaAbove Sᶜ ⊆ I) :
    Finite (New.OddPart.layerChars ℓ E O b B I) := by
  have : Finite (New.QuotSpan ((ℓ : O) ^ B)) := finite_quotSpan_prime_pow (ℓ := ℓ) (O := O) B
  let _ : TopologicalSpace (Unit → New.QuotSpan ((ℓ : O) ^ B)) := ⊥
  have : DiscreteTopology (Unit → New.QuotSpan ((ℓ : O) ^ B)) := ⟨rfl⟩
  let V : New.DiscreteModule ℤ (New.OddPart.layerKer ℓ E b) :=
    New.DiscreteModule.of
      (Representation.trivial ℤ (New.OddPart.layerKer ℓ E b) (Unit → New.QuotSpan ((ℓ : O) ^ B)))
      (by
        change Continuous (fun p : New.OddPart.layerKer ℓ E b × (Unit → New.QuotSpan ((ℓ : O) ^ B)) ↦
          p.2)
        exact continuous_snd)
  have : Finite V := inferInstanceAs (Finite (Unit → New.QuotSpan ((ℓ : O) ^ B)))
  let SH : Set (FinPlace (New.OddPart.layerField ℓ E b)) := FinPlace.below E ⁻¹' S
  have hSH : SH.Finite := by
    simpa [SH, Set.preimage_compl] using
      New.tendsto_place_comap_cofinite (algebraMap E (New.OddPart.layerField ℓ E b))
        hS.compl_mem_cofinite
  have hfin := New.finite_cocycles_unramified_outside
    (G := New.OddPart.layerKer ℓ E b) (K := New.OddPart.layerField ℓ E b) V hSH
  have : Finite {z ∈ New.Z1 V.ρ | ∀ v ∉ SH, ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
      ∀ g ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A, z g = 0} := hfin.to_subtype
  refine Finite.of_injective (fun φ : New.OddPart.layerChars ℓ E O b B I ↦
    (⟨φ.1, ?_⟩ : {z ∈ New.Z1 V.ρ | ∀ v ∉ SH, ∀ A : New.ClosurePlace, New.IsPlaceOver A v →
      ∀ g ∈ New.inertiaGroup (New.OddPart.layerKer ℓ E b) A, z g = 0})) ?_
  · obtain ⟨h_loc, h_hom, h_van⟩ := φ.2
    refine ⟨⟨h_loc.continuous, fun x y ↦ by simpa [V, Representation.trivial] using h_hom x y⟩,
      fun v hv A hA g hg ↦ h_van g (hSI ⟨v.below E, hv, A, hA.isPlaceOver_below, ?_⟩)⟩
    exact ⟨hg.1, hg.2⟩
  · intro φ ψ h
    exact Subtype.ext (congrArg (fun x ↦ x.1) h)

/-- **General finiteness of `layerCharsMinus`:** under `New.inertiaAbove Sᶜ ⊆ I` for finite `S`,
the minus-part `layerCharsMinus hI_star` is finite. -/
theorem finite_layerCharsMinus_of_inertiaAbove {b B : ℕ} {S : Set (FinPlace E)} (hS : S.Finite)
    {I : Set Gal(New.Ω / E)} (hSI : New.inertiaAbove Sᶜ ⊆ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) :
    Finite (New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star) := by
  have : Finite (New.OddPart.layerChars ℓ E O b B I) :=
    finite_layerChars_of_inertiaAbove hS hSI
  exact inferInstance

omit [IsCMField E] [Algebra E New.Ω] in
/-- Only finitely many finite places of `E` lie above a given finite place `𝔮` of `E⁺`. -/
lemma finite_finPlaces_below_eq (𝔮 : FinPlace (maximalRealSubfield E)) :
    {w : FinPlace E | w.below (maximalRealSubfield E) = 𝔮}.Finite := by
  have h : {w : FinPlace E | w.below (maximalRealSubfield E) = 𝔮} =
      FinPlace.below (maximalRealSubfield E) ⁻¹' {𝔮} := rfl
  rw [h]
  simpa [Set.preimage_compl] using
    New.tendsto_place_comap_cofinite (algebraMap (maximalRealSubfield E) E)
      (Set.finite_singleton 𝔮).compl_mem_cofinite

/-- **Node D3 (`T2` full character module):** `layerChars` on `inertiaAwayFrom E 𝔮` is finite. -/
theorem finite_layerChars_inertiaAwayFrom (b B : ℕ) (𝔮 : FinPlace (maximalRealSubfield E)) :
    Finite (New.OddPart.layerChars ℓ E O b B (New.OddPart.inertiaAwayFrom E 𝔮)) :=
  finite_layerChars_of_inertiaAbove (finite_finPlaces_below_eq 𝔮) Set.Subset.rfl

/-- **Node D3 (`T2` Dasgupta–Kakde odd module):** `layerCharsMinus` on `inertiaAwayFrom E 𝔮`
(the Pontryagin dual of `Cl^{𝔮}(H_b)^-` modulo `ℓ ^ B`) is finite. -/
theorem finite_layerCharsMinus_inertiaAwayFrom (b B : ℕ) (𝔮 : FinPlace (maximalRealSubfield E)) :
    Finite (New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
      (New.OddPart.inertiaAwayFrom_star 𝔮)) :=
  finite_layerCharsMinus_of_inertiaAbove (finite_finPlaces_below_eq 𝔮) Set.Subset.rfl
    (New.OddPart.inertiaAwayFrom_star 𝔮)

/-- **Node D3 (`T1` full localized module):** `layerChars` on `splitInertia ℓ E` is finite. -/
theorem finite_layerChars_splitInertia (b B : ℕ) :
    Finite (New.OddPart.layerChars ℓ E O b B (New.OddPart.splitInertia ℓ E)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  exact finite_layerChars_of_inertiaAbove (New.finite_natCast_mem (K := E) ℓ) Set.subset_union_left

/-- **Node D3 (`T1` DKSW localized minus module, in particular at `ℓ = 2`):** `layerCharsMinus` on
`splitInertia ℓ E` (the Pontryagin dual of `Cl(𝓞_{H_b}[1/ℓ])_-` modulo `ℓ ^ B`) is finite. -/
theorem finite_layerCharsMinus_splitInertia (b B : ℕ) :
    Finite (New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
      (New.OddPart.splitInertia_star ℓ E)) := by
  have : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
  exact finite_layerCharsMinus_of_inertiaAbove (New.finite_natCast_mem (K := E) ℓ)
    Set.subset_union_left (New.OddPart.splitInertia_star ℓ E)

/-- Every `layerCharsMinus` module with `I ⊇ New.inertiaAbove Sᶜ` (`S` finite) is finitely
generated over `O`. -/
theorem module_finite_layerCharsMinus_of_inertiaAbove {b B : ℕ} {S : Set (FinPlace E)}
    (hS : S.Finite) {I : Set Gal(New.Ω / E)} (hSI : New.inertiaAbove Sᶜ ⊆ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) :
    Module.Finite O (New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star) := by
  have : Finite (New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star) :=
    finite_layerCharsMinus_of_inertiaAbove hS hSI hI_star
  exact Module.Finite.of_finite

/-- Every `layerCharsMinus` module with `I ⊇ New.inertiaAbove Sᶜ` (`S` finite) has finite length
over `O`. -/
theorem length_layerCharsMinus_ne_top_of_inertiaAbove {b B : ℕ} {S : Set (FinPlace E)}
    (hS : S.Finite) {I : Set Gal(New.Ω / E)} (hSI : New.inertiaAbove Sᶜ ⊆ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) :
    Module.length O (New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star) ≠
      ⊤ := by
  have : Finite (New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star) :=
    finite_layerCharsMinus_of_inertiaAbove hS hSI hI_star
  exact Module.length_ne_top

/-- **Node D3 (explicit `Fin r` generating family over `O[X]`):** under `I ⊇ New.inertiaAbove Sᶜ`
(`S` finite), `layerCharsMinus` admits a finite generating family `φ : Fin r → layerCharsMinus`
over `O[X]` for the action `X ↦ layerMinusConj g`. -/
theorem exists_fin_generators_layerCharsMinus_of_inertiaAbove {b B : ℕ} {S : Set (FinPlace E)}
    (hS : S.Finite) {I : Set Gal(New.Ω / E)} (hSI : New.inertiaAbove Sᶜ ⊆ I)
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (g : Gal(New.Ω / E)) :
    ∃ (r : ℕ)
      (φ : Fin r → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star),
      ∀ x : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star,
        ∃ v : Fin r → O[X],
          x = ∑ i, aeval (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B)
            hI hI_star g) (v i) (φ i) := by
  have : Finite (New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star) :=
    finite_layerCharsMinus_of_inertiaAbove hS hSI hI_star
  exact exists_fin_generators_of_finite
    (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g)

/-- **Node D3 (`T2` explicit `Fin r` generating family):** `layerCharsMinus` on `inertiaAwayFrom E 𝔮`
has a finite generating family over `O[X]` (in particular over `ℤ_[ℓ][X]`). -/
theorem exists_fin_generators_layerCharsMinus_inertiaAwayFrom (b B : ℕ)
    (𝔮 : FinPlace (maximalRealSubfield E)) (g : Gal(New.Ω / E)) :
    ∃ (r : ℕ)
      (φ : Fin r → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
        (New.OddPart.inertiaAwayFrom_star 𝔮)),
      ∀ x : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B)
          (New.OddPart.inertiaAwayFrom_star 𝔮),
        ∃ v : Fin r → O[X],
          x = ∑ i, aeval (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B)
            (New.OddPart.inertiaAwayFrom_conj 𝔮)
            (New.OddPart.inertiaAwayFrom_star 𝔮) g) (v i) (φ i) :=
  exists_fin_generators_layerCharsMinus_of_inertiaAbove (finite_finPlaces_below_eq 𝔮)
    Set.Subset.rfl (New.OddPart.inertiaAwayFrom_conj 𝔮) (New.OddPart.inertiaAwayFrom_star 𝔮) g

end Finiteness

section CyclotomicLayerAction

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [Algebra E New.Ω]
  {O : Type} [CommRing O] {b B : ℕ} {I : Set Gal(New.Ω / E)}

private lemma layerChars_apply_conj_mem {φ : New.OddPart.layerChars ℓ E O b B I}
    {k : Gal(New.Ω / E)} (hk : k ∈ New.OddPart.layerKer ℓ E b)
    (w : New.OddPart.layerKer ℓ E b) :
    φ.1 ⟨k⁻¹ * (w : Gal(New.Ω / E)) * k, by
      have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
      change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (k⁻¹ * w.1 * k) = 1
      have hw : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) w.1 = 1 := w.2
      simp [map_mul, map_inv, hw]⟩ = φ.1 w := by
  obtain ⟨-, h2, -⟩ := φ.2
  let k' : New.OddPart.layerKer ℓ E b := ⟨k, hk⟩
  have h1 : φ.1 1 = 0 := by
    have h := h2 1 1
    rw [mul_one] at h
    simpa using h
  have h_inv : φ.1 k'⁻¹ = -φ.1 k' := by
    have h := h2 k'⁻¹ k'
    rw [inv_mul_cancel, h1] at h
    exact eq_neg_of_add_eq_zero_left h.symm
  have h_sub : (⟨k⁻¹ * (w : Gal(New.Ω / E)) * k, by
      have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
      change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) (k⁻¹ * w.1 * k) = 1
      have hw : New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) w.1 = 1 := w.2
      simp [map_mul, map_inv, hw]⟩ : New.OddPart.layerKer ℓ E b) = k'⁻¹ * w * k' :=
    Subtype.ext rfl
  rw [h_sub, h2, h2, h_inv]
  abel

/-- Conjugation by `1` acts as the identity on `layerChars`. -/
lemma layerCharsConj_one (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I) :
    New.OddPart.layerCharsConj (ℓ := ℓ) (O := O) (b := b) (B := B) (1 : Gal(New.Ω / E)) (hI 1) =
      LinearMap.id := by
  refine LinearMap.ext fun φ ↦ Subtype.ext (funext fun x ↦ ?_)
  refine congrArg φ.1 (Subtype.ext ?_)
  change (1 : Gal(New.Ω / E))⁻¹ * (x : Gal(New.Ω / E)) * 1 = x
  simp

/-- Conjugation by `g₁ * g₂` on `layerChars` is `layerCharsConj g₁ ∘ layerCharsConj g₂`. -/
lemma layerCharsConj_mul (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (g₁ g₂ : Gal(New.Ω / E)) :
    New.OddPart.layerCharsConj (ℓ := ℓ) (O := O) (b := b) (B := B) (g₁ * g₂) (hI (g₁ * g₂)) =
      New.OddPart.layerCharsConj g₁ (hI g₁) ∘ₗ New.OddPart.layerCharsConj g₂ (hI g₂) := by
  refine LinearMap.ext fun φ ↦ Subtype.ext (funext fun x ↦ ?_)
  refine congrArg φ.1 (Subtype.ext ?_)
  change (g₁ * g₂)⁻¹ * (x : Gal(New.Ω / E)) * (g₁ * g₂) =
    g₂⁻¹ * (g₁⁻¹ * (x : Gal(New.Ω / E)) * g₁) * g₂
  group

/-- Powers of `layerCharsConj g` equal `layerCharsConj (g ^ k)`. -/
lemma layerCharsConj_pow (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (g : Gal(New.Ω / E)) (k : ℕ) :
    New.OddPart.layerCharsConj (ℓ := ℓ) (O := O) (b := b) (B := B) g (hI g) ^ k =
      New.OddPart.layerCharsConj (g ^ k) (hI (g ^ k)) := by
  induction k with
  | zero =>
    rw [pow_zero, pow_zero, layerCharsConj_one]
    rfl
  | succ k ih =>
    rw [pow_succ, ih, Module.End.mul_eq_comp, pow_succ, layerCharsConj_mul]

/-- Elements of `layerKer ℓ E b` act trivially on `layerChars` by conjugation. -/
lemma layerCharsConj_eq_id_of_mem_layerKer
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    {k : Gal(New.Ω / E)} (hk : k ∈ New.OddPart.layerKer ℓ E b) :
    New.OddPart.layerCharsConj (ℓ := ℓ) (O := O) (b := b) (B := B) k (hI k) = LinearMap.id := by
  refine LinearMap.ext fun φ ↦ Subtype.ext (funext fun x ↦ ?_)
  exact layerChars_apply_conj_mem hk x

/-- Conjugation on `layerChars` depends only on the coset in `Gal(Ω/E) ⧸ layerKer ℓ E b`. -/
lemma layerCharsConj_eq_of_inv_mul_mem_layerKer
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    {g₁ g₂ : Gal(New.Ω / E)} (h : g₁⁻¹ * g₂ ∈ New.OddPart.layerKer ℓ E b) :
    New.OddPart.layerCharsConj (ℓ := ℓ) (O := O) (b := b) (B := B) g₁ (hI g₁) =
      New.OddPart.layerCharsConj g₂ (hI g₂) := by
  have hg₂ : g₂ = g₁ * (g₁⁻¹ * g₂) := by group
  conv_rhs => rw [hg₂]
  rw [layerCharsConj_mul, layerCharsConj_eq_id_of_mem_layerKer hI h, LinearMap.comp_id]

/-- Since `Gal(Ω/E) ⧸ layerKer ℓ E b` is abelian (it embeds in `(ZMod (ℓ ^ b))ˣ`), conjugation
operators on `layerChars` commute pairwise. -/
lemma layerCharsConj_comm (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (g₁ g₂ : Gal(New.Ω / E)) :
    New.OddPart.layerCharsConj (ℓ := ℓ) (O := O) (b := b) (B := B) g₁ (hI g₁) ∘ₗ
        New.OddPart.layerCharsConj g₂ (hI g₂) =
      New.OddPart.layerCharsConj g₂ (hI g₂) ∘ₗ New.OddPart.layerCharsConj g₁ (hI g₁) := by
  rw [← layerCharsConj_mul, ← layerCharsConj_mul]
  refine layerCharsConj_eq_of_inv_mul_mem_layerKer hI ?_
  have : NeZero (ℓ ^ b) := ⟨pow_ne_zero b (Fact.out : ℓ.Prime).ne_zero⟩
  change New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) ((g₁ * g₂)⁻¹ * (g₂ * g₁)) = 1
  simp only [map_mul, map_inv]
  rw [mul_comm (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g₂)
      (New.cyclotomicCharMod (Γ := Gal(New.Ω / E)) New.Ω (ℓ ^ b) g₁),
    inv_mul_cancel]

end CyclotomicLayerAction

section MinusLayerAction

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω] {O : Type} [CommRing O] {b B : ℕ} {I : Set Gal(New.Ω / E)}

/-- Conjugation by `1` acts as `1` on `layerCharsMinus`. -/
lemma layerMinusConj_one (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) :
    New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star 1 = 1 := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change New.OddPart.layerCharsConj (ℓ := ℓ) (O := O) (b := b) (B := B) 1 (hI 1) x.1 = x.1
  rw [layerCharsConj_one hI]
  rfl

/-- `layerMinusConj (g₁ * g₂) = layerMinusConj g₁ ∘ₗ layerMinusConj g₂`. -/
lemma layerMinusConj_mul (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (g₁ g₂ : Gal(New.Ω / E)) :
    New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star (g₁ * g₂) =
      New.OddPart.layerMinusConj hI hI_star g₁ ∘ₗ New.OddPart.layerMinusConj hI hI_star g₂ := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change New.OddPart.layerCharsConj (g₁ * g₂) (hI (g₁ * g₂)) x.1 =
    New.OddPart.layerCharsConj g₁ (hI g₁) (New.OddPart.layerCharsConj g₂ (hI g₂) x.1)
  rw [layerCharsConj_mul hI g₁ g₂]
  rfl

/-- Powers of `layerMinusConj g` equal `layerMinusConj (g ^ k)`. -/
lemma layerMinusConj_pow (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (g : Gal(New.Ω / E)) (k : ℕ) :
    New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g ^ k =
      New.OddPart.layerMinusConj hI hI_star (g ^ k) := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  have h1 : ((New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g ^ k) x :
      New.OddPart.layerChars ℓ E O b B I) =
      (New.OddPart.layerCharsConj g (hI g) ^ k) x.1 := by
    rw [New.OddPart.layerMinusConj, Module.End.pow_restrict]
    rfl
  rw [h1, layerCharsConj_pow hI g k]
  rfl

/-- `layerMinusConj` factors through the finite abelian quotient `Γ_b = Gal(Ω/E) ⧸ layerKer ℓ E b`. -/
lemma layerMinusConj_eq_of_inv_mul_mem_layerKer
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I)
    {g₁ g₂ : Gal(New.Ω / E)} (h : g₁⁻¹ * g₂ ∈ New.OddPart.layerKer ℓ E b) :
    New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g₁ =
      New.OddPart.layerMinusConj hI hI_star g₂ := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change New.OddPart.layerCharsConj g₁ (hI g₁) x.1 = New.OddPart.layerCharsConj g₂ (hI g₂) x.1
  rw [layerCharsConj_eq_of_inv_mul_mem_layerKer hI h]

/-- Conjugation operators on `layerCharsMinus` commute pairwise. -/
lemma layerMinusConj_comm (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (g₁ g₂ : Gal(New.Ω / E)) :
    New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g₁ ∘ₗ
        New.OddPart.layerMinusConj hI hI_star g₂ =
      New.OddPart.layerMinusConj hI hI_star g₂ ∘ₗ New.OddPart.layerMinusConj hI hI_star g₁ := by
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change (New.OddPart.layerCharsConj g₁ (hI g₁) ∘ₗ New.OddPart.layerCharsConj g₂ (hI g₂)) x.1 =
    (New.OddPart.layerCharsConj g₂ (hI g₂) ∘ₗ New.OddPart.layerCharsConj g₁ (hI g₁)) x.1
  rw [layerCharsConj_comm hI g₁ g₂]

/-- **Node D3 (order dividing `m`):** if `g ^ m ∈ layerKer ℓ E b`, then
`(layerMinusConj g) ^ m = 1`. -/
theorem layerMinusConj_pow_eq_one (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) {g : Gal(New.Ω / E)} {m : ℕ}
    (hgm : g ^ m ∈ New.OddPart.layerKer ℓ E b) :
    New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g ^ m = 1 := by
  rw [layerMinusConj_pow hI hI_star g m]
  refine LinearMap.ext fun x ↦ Subtype.ext ?_
  change New.OddPart.layerCharsConj (g ^ m) (hI (g ^ m)) x.1 = x.1
  rw [layerCharsConj_eq_id_of_mem_layerKer hI hgm]
  rfl

/-- **Node D3 (`(X ^ m - 1)` annihilation):** if `g ^ m ∈ layerKer ℓ E b`, then `X ^ m - 1`
annihilates `layerCharsMinus` under `X ↦ layerMinusConj g`. -/
theorem aeval_X_pow_sub_one_layerMinusConj_eq_zero
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) {g : Gal(New.Ω / E)} {m : ℕ}
    (hgm : g ^ m ∈ New.OddPart.layerKer ℓ E b) :
    aeval (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g)
      (X ^ m - 1 : O[X]) = 0 := by
  simp [layerMinusConj_pow_eq_one hI hI_star hgm]

/-- Every element of `layerCharsMinus` at precision `B` is killed by `(ℓ : O) ^ B`. -/
theorem pow_prime_smul_layerCharsMinus_eq_zero (hI_star : ∀ x ∈ I, New.conjGal x ∈ I)
    (x : New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star) :
    ((ℓ : O) ^ B) • x = 0 :=
  Subtype.ext (Subtype.ext (funext fun y ↦ funext fun u ↦
    New.smul_quot_eq_zero_of_dvd dvd_rfl (x.1.1 y u)))

/-- The constant polynomial `C ((ℓ : O) ^ B)` annihilates `layerCharsMinus` under
`X ↦ layerMinusConj g`. -/
theorem aeval_C_pow_prime_layerMinusConj_eq_zero
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (g : Gal(New.Ω / E)) :
    aeval (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g)
      (C ((ℓ : O) ^ B) : O[X]) = 0 := by
  refine LinearMap.ext fun x ↦ ?_
  rw [aeval_C, Module.algebraMap_end_apply, LinearMap.zero_apply]
  exact pow_prime_smul_layerCharsMinus_eq_zero hI_star x

/-- For any generating family `φ` of `layerCharsMinus` and `g ^ m ∈ layerKer ℓ E b`, each
coordinate vector `Pi.single i (X ^ m - 1)` lies in `relationsOf (layerMinusConj g) φ`. -/
theorem single_X_pow_sub_one_mem_relationsOf
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) {g : Gal(New.Ω / E)} {m : ℕ}
    (hgm : g ^ m ∈ New.OddPart.layerKer ℓ E b) {ι : Type} [Fintype ι] [DecidableEq ι]
    (φ : ι → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star) (i : ι) :
    Pi.single i (X ^ m - 1 : O[X]) ∈
      New.OddPart.relationsOf
        (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g) φ :=
  single_mem_relationsOf_of_aeval_eq_zero _ φ
    (aeval_X_pow_sub_one_layerMinusConj_eq_zero hI hI_star hgm) i

/-- For any generating family `φ` of `layerCharsMinus`, each coordinate vector
`Pi.single i (C ((ℓ : O) ^ B))` lies in `relationsOf (layerMinusConj g) φ`. -/
theorem single_C_pow_prime_mem_relationsOf
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (g : Gal(New.Ω / E)) {ι : Type} [Fintype ι]
    [DecidableEq ι]
    (φ : ι → New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B) hI_star) (i : ι) :
    Pi.single i (C ((ℓ : O) ^ B) : O[X]) ∈
      New.OddPart.relationsOf
        (New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B) hI hI_star g) φ :=
  single_mem_relationsOf_of_aeval_eq_zero _ φ
    (aeval_C_pow_prime_layerMinusConj_eq_zero hI hI_star g) i

end MinusLayerAction

section PrecisionChange

variable {ℓ : ℕ} [New.ThePrime ℓ] {E : Type} [Field E] [NumberField E] [IsCMField E]
  [Algebra E New.Ω] {O : Type} [CommRing O] {b : ℕ} {I : Set Gal(New.Ω / E)}

/-- The canonical `O`-linear projection `O / ℓ^B₂ →ₗ[O] O / ℓ^B₁` for `B₁ ≤ B₂`. -/
noncomputable def quotSpanProj {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    New.QuotSpan ((ℓ : O) ^ B₂) →ₗ[O] New.QuotSpan ((ℓ : O) ^ B₁) :=
  Submodule.mapQ _ _ LinearMap.id <|
    (Ideal.span_singleton_le_iff_mem _).2 <|
      Ideal.mem_span_singleton.2 (pow_dvd_pow (ℓ : O) hB)

/-- The canonical `O`-linear inclusion `O / ℓ^B₁ →ₗ[O] O / ℓ^B₂` (multiplication by `ℓ ^ (B₂ - B₁)`)
for `B₁ ≤ B₂`. -/
noncomputable def quotSpanIncl {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    New.QuotSpan ((ℓ : O) ^ B₁) →ₗ[O] New.QuotSpan ((ℓ : O) ^ B₂) :=
  Submodule.mapQ _ _ (LinearMap.lsmul O O ((ℓ : O) ^ (B₂ - B₁))) <|
    (Ideal.span_singleton_le_iff_mem _).2 <| Ideal.mem_span_singleton.2 <| by
      change (ℓ : O) ^ B₂ ∣ (ℓ : O) ^ (B₂ - B₁) * (ℓ : O) ^ B₁
      rw [← pow_add, Nat.sub_add_cancel hB]

lemma quotSpanIncl_injective [IsDomain O] [CharZero O] {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂) :
    Function.Injective (quotSpanIncl (ℓ := ℓ) (O := O) hB) := by
  have hℓ : (ℓ : O) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : ℓ.Prime).ne_zero
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  induction x using Submodule.Quotient.induction_on with
  | _ t =>
    rw [quotSpanIncl, Submodule.mapQ_apply, Submodule.Quotient.mk_eq_zero,
      Ideal.mem_span_singleton] at hx
    change (ℓ : O) ^ B₂ ∣ (ℓ : O) ^ (B₂ - B₁) * t at hx
    rw [← Nat.sub_add_cancel hB, pow_add, Nat.add_sub_cancel,
      mul_dvd_mul_iff_left (pow_ne_zero _ hℓ)] at hx
    exact (Submodule.Quotient.mk_eq_zero _).2 (Ideal.mem_span_singleton.2 hx)

/-- Post-composition of `layerChars` by an `O`-linear map `f : O / ℓ^B₁ →ₗ[O] O / ℓ^B₂`. -/
noncomputable def layerCharsMap {B₁ B₂ : ℕ}
    (f : New.QuotSpan ((ℓ : O) ^ B₁) →ₗ[O] New.QuotSpan ((ℓ : O) ^ B₂)) :
    New.OddPart.layerChars ℓ E O b B₁ I →ₗ[O] New.OddPart.layerChars ℓ E O b B₂ I where
  toFun φ := ⟨fun x u ↦ f (φ.1 x u), by
    obtain ⟨h1, h2, h3⟩ := φ.2
    refine ⟨h1.comp fun m u ↦ f (m u), fun x y ↦ ?_, fun x hx ↦ ?_⟩
    · funext u; simp only [h2 x y, Pi.add_apply, map_add]
    · funext u; simp only [h3 x hx, Pi.zero_apply, map_zero]⟩
  map_add' _ _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_add f _ _)
  map_smul' _ _ := Subtype.ext (funext fun _ ↦ funext fun _ ↦ map_smul f _ _)

/-- Post-composition of `layerCharsMinus` by an `O`-linear map `f : O / ℓ^B₁ →ₗ[O] O / ℓ^B₂`. -/
noncomputable def layerCharsMinusMap {B₁ B₂ : ℕ} (hI_star : ∀ x ∈ I, New.conjGal x ∈ I)
    (f : New.QuotSpan ((ℓ : O) ^ B₁) →ₗ[O] New.QuotSpan ((ℓ : O) ^ B₂)) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B₁) hI_star →ₗ[O]
      New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B₂) hI_star :=
  (layerCharsMap f).restrict fun φ hφ ↦ by
    rw [New.OddPart.layerCharsMinus, LinearMap.mem_ker, LinearMap.add_apply,
      LinearMap.id_apply] at hφ ⊢
    refine Subtype.ext (funext fun x ↦ funext fun u ↦ ?_)
    have hx := congrFun (congrFun (congrArg Subtype.val hφ) x) u
    change f _ + f _ = 0
    rw [← map_add]
    exact (congrArg f hx).trans (map_zero f)

/-- `layerCharsMinusMap f` intertwines `layerMinusConj g`. -/
lemma layerCharsMinusMap_comm_conj {B₁ B₂ : ℕ}
    (hI : ∀ (g' : Gal(New.Ω / E)), ∀ x ∈ I, g'⁻¹ * x * g' ∈ I)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) (g : Gal(New.Ω / E))
    (f : New.QuotSpan ((ℓ : O) ^ B₁) →ₗ[O] New.QuotSpan ((ℓ : O) ^ B₂)) :
    layerCharsMinusMap hI_star f ∘ₗ
        New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B₁) hI hI_star g =
      New.OddPart.layerMinusConj (ℓ := ℓ) (O := O) (b := b) (B := B₂) hI hI_star g ∘ₗ
        layerCharsMinusMap hI_star f :=
  LinearMap.ext fun _ ↦ Subtype.ext (Subtype.ext (funext fun _ ↦ funext fun _ ↦ rfl))

/-- For `B₁ ≤ B₂`, the canonical `layerMinusConj`-equivariant inclusion
`layerCharsMinus (B := B₁) ↪ layerCharsMinus (B := B₂)`. -/
noncomputable def layerCharsMinusIncl {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B₁) hI_star →ₗ[O]
      New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B₂) hI_star :=
  layerCharsMinusMap hI_star (quotSpanIncl hB)

lemma layerCharsMinusIncl_injective [IsDomain O] [CharZero O] {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) :
    Function.Injective (layerCharsMinusIncl (ℓ := ℓ) (O := O) (b := b) hB hI_star) := fun φ ψ h ↦ by
  refine Subtype.ext (Subtype.ext (funext fun x ↦ funext fun u ↦ quotSpanIncl_injective hB ?_))
  exact congrFun (congrFun (congrArg (fun z ↦ z.1.1) h) x) u

/-- For `B₁ ≤ B₂`, the canonical `layerMinusConj`-equivariant reduction
`layerCharsMinus (B := B₂) → layerCharsMinus (B := B₁)`. -/
noncomputable def layerCharsMinusProj {B₁ B₂ : ℕ} (hB : B₁ ≤ B₂)
    (hI_star : ∀ x ∈ I, New.conjGal x ∈ I) :
    New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B₂) hI_star →ₗ[O]
      New.OddPart.layerCharsMinus (ℓ := ℓ) (O := O) (b := b) (B := B₁) hI_star :=
  layerCharsMinusMap hI_star (quotSpanProj hB)

end PrecisionChange

end New.OddPart
