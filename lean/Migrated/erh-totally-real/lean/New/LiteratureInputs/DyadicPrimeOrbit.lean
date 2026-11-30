import New.LiteratureInputs.DyadicUnitCoefficients
import New.Congruences.FirstOrder.DyadicWordNonvanishing

/-! # The original signed-place filter is the split Galois orbit -/
noncomputable section
open scoped Classical Pointwise
open New New.BrumerStark NumberField New.OddPart New.OddPart.SelmerLayer
open New.OddPart.RitterWeiss.Tate New.OddPart.DyadicWordNonvanishing

namespace ERH.LiteratureInputs
private local instance : ThePrime 2 := @ThePrime.mk 2 ⟨Nat.prime_two⟩
variable {E : Type} [Field E] [NumberField E] [IsCMField E] [Algebra E Ω] (b : ℕ)
local notation "F" => maximalRealSubfield E
local notation "H" => layerField 2 E b
local notation "Q" => RibetLayerQuotient 2 E b
local instance : Algebra F H := layerBaseAlgebra b
local instance : IsGalois F H := isGalois_layer_over_real (ℓ := 2) (E := E) b

/-- The native signed action transports the actual prime below a closure place. -/
theorem isPlaceOver_twistPlace_layerAction {A : ClosurePlace} {P : FinPlace H}
    (hAP : IsPlaceOver A P) (g : Gal(Ω / E)) (ε : Bool) :
    IsPlaceOver (twistPlace g ε A) (layerAction (ℓ := 2) b g ε • P) := by
  intro x
  obtain ⟨y, rfl⟩ := (MulSemiringAction.toRingEquiv (H ≃ₐ[F] H) (𝓞 H)
    (layerAction (ℓ := 2) b g ε)).surjective x
  rw [GroundTheory.Global.SemiLocal.smul_asIdeal]
  change (twistPlace g ε A).valuation
      (algebraMap H Ω ((layerAction (ℓ := 2) b g ε • y : 𝓞 H) : H)) < 1 ↔
    layerAction (ℓ := 2) b g ε • y ∈ layerAction (ℓ := 2) b g ε • P.asIdeal
  rw [Ideal.smul_mem_pointwise_smul_iff]
  cases ε
  · change (g • A).valuation (g (algebraMap H Ω (y : H))) < 1 ↔ y ∈ P.asIdeal
    exact (smul_apply_smul_lt_one_iff (A := A) g).trans (hAP y)
  · change (conjPlace (g • A)).valuation (cmConj (g (algebraMap H Ω (y : H)))) < 1 ↔
      y ∈ P.asIdeal
    rw [conjPlace, comap_apply_lt_one_iff]
    change (g • A).valuation (cmConj (cmConj (g (algebraMap H Ω (y : H))))) < 1 ↔ _
    rw [cmConj_cmConj]
    exact (smul_apply_smul_lt_one_iff (A := A) g).trans (hAP y)

/-- The signed-place condition is exactly equality with the corresponding orbit point. -/
theorem isPlaceOver_twistPlace_iff {A : ClosurePlace} {P u : FinPlace H}
    (hAP : IsPlaceOver A P) (g : Gal(Ω / E)) (ε : Bool) :
    IsPlaceOver (twistPlace g ε A) u ↔ layerAction (ℓ := 2) b g ε • P = u := by
  constructor
  · exact fun h ↦ (isPlaceOver_twistPlace_layerAction b hAP g ε).unique h
  · intro h
    rw [← h]
    exact isPlaceOver_twistPlace_layerAction b hAP g ε

/-- Freeness of the actual split prime orbit makes the original label filter a singleton. -/
theorem signed_place_filter_iff {A : ClosurePlace} {P : FinPlace H}
    (hAP : IsPlaceOver A P)
    (hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1)
    (q : Q) (t : (ZMod (2 ^ b))ˣ × ℤˣ) :
    (∃ (g : Gal(Ω / E)) (ε : Bool), layerClass 2 E b g ε = t⁻¹ ∧
      IsPlaceOver (twistPlace g ε A) (layerQuotientRestriction 2 E b q • P)) ↔
    t = (layerPlusEmb 2 E b q)⁻¹ := by
  have hi : Function.Injective (fun a : Q ↦ layerQuotientRestriction 2 E b a • P) := by
    intro a c h
    change layerQuotientRestriction 2 E b a • P = layerQuotientRestriction 2 E b c • P at h
    have hfix : layerQuotientRestriction 2 E b (a⁻¹ * c) • P = P := by
      rw [map_mul, map_inv, mul_smul, ← h, inv_smul_smul]
    exact inv_mul_eq_one.mp (hsplit _ hfix)
  constructor
  · rintro ⟨g, ε, hg, hp⟩
    obtain ⟨a, ha⟩ := (layerQuotientRestriction_bijective (E := E) b).surjective
      (layerAction (ℓ := 2) b g ε)
    have haq : a = q := hi (by
      change layerQuotientRestriction 2 E b a • P = layerQuotientRestriction 2 E b q • P
      rw [ha]
      exact (isPlaceOver_twistPlace_iff b hAP g ε).mp hp)
    have hl := layerLabelEquiv_layerQuotientRestriction (E := E) b a
    rw [ha, layerLabelEquiv_apply, hg, haq] at hl
    exact (inv_eq_iff_eq_inv).mp hl
  · intro ht
    obtain ⟨g, ε, hact⟩ := exists_layerAction (ℓ := 2) b (layerQuotientRestriction 2 E b q)
    refine ⟨g, ε, ?_, ?_⟩
    · have hl := congrArg (fun a ↦ (layerLabelEquiv (ℓ := 2) (E := E) b a).val) hact
      rw [layerLabelEquiv_apply, layerLabelEquiv_layerQuotientRestriction] at hl
      simpa only [ht, inv_inv] using hl
    · exact (isPlaceOver_twistPlace_iff b hAP g ε).mpr (congrArg (fun a ↦ a • P) hact)

/-- On a split orbit the original finite signed-label sum is the single prescribed coefficient. -/
theorem sum_signed_place_filter_eq {A : ClosurePlace} {P : FinPlace H}
    (hAP : IsPlaceOver A P)
    (hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1)
    (q : Q) (θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ) :
    (∑ t with (∃ (g : Gal(Ω / E)) (ε : Bool),
      layerClass 2 E b g ε = t⁻¹ ∧
      IsPlaceOver (twistPlace g ε A) (layerQuotientRestriction 2 E b q • P)), θ t) =
      θ (layerPlusEmb 2 E b q)⁻¹ := by
  simp only [signed_place_filter_iff b hAP hsplit q]
  apply Finset.sum_eq_single
  · intro t ht hne
    exact (hne (Finset.mem_filter.mp ht).2).elim
  · intro hnot
    exact (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩)).elim

omit [IsCMField E] in
/-- The real-base Galois action preserves the prime below. -/
theorem layer_smul_below (P : FinPlace H) (s : H ≃ₐ[F] H) :
    (s • P).below F = P.below F := by
  have : P.asIdeal.LiesOver (P.below F).asIdeal := ⟨rfl⟩
  have h : (s • P.asIdeal).LiesOver (P.below F).asIdeal := inferInstance
  exact IsDedekindDomain.HeightOneSpectrum.ext h.over.symm

/-- All finite primes over the same real-base prime occur in the actual quotient orbit. -/
theorem exists_layerQuotient_smul {P u : FinPlace H} (hu : u.below F = P.below F) :
    ∃ q : Q, layerQuotientRestriction 2 E b q • P = u := by
  have : P.asIdeal.LiesOver (P.below F).asIdeal := ⟨rfl⟩
  have : u.asIdeal.LiesOver (P.below F).asIdeal :=
    ⟨congrArg IsDedekindDomain.HeightOneSpectrum.asIdeal hu.symm⟩
  obtain ⟨s, hs⟩ := Ideal.exists_smul_eq_of_isGaloisGroup
    (P.below F).asIdeal P.asIdeal u.asIdeal (H ≃ₐ[F] H)
  obtain ⟨q, rfl⟩ := (layerQuotientRestriction_bijective (E := E) b).surjective s
  exact ⟨q, IsDedekindDomain.HeightOneSpectrum.ext hs⟩

/-- The actual prime-orbit divisor and the original endpoint signed-label divisor agree at
every finite prime, including those away from the chosen prime. -/
theorem original_divisor_of_orbit_coefficients {A : ClosurePlace} {P : FinPlace H}
    (hAP : IsPlaceOver A P)
    (hsplit : ∀ g : Q, layerQuotientRestriction 2 E b g • P = P → g = 1)
    (θ : (ZMod (2 ^ b))ˣ × ℤˣ → ℤ) (x : Hˣ)
    (hoff : ∀ u : FinPlace H, u.below F ≠ P.below F → u.valuation H (x : H) = 1)
    (horbit : ∀ g : Q, -(((layerQuotientRestriction 2 E b g) • P).valuation H (x : H)).log =
      θ (layerPlusEmb 2 E b g)⁻¹) (u : FinPlace H) :
    -(u.valuation H (x : H)).log =
      ∑ t with (∃ (g : Gal(Ω / E)) (ε : Bool),
        layerClass 2 E b g ε = t⁻¹ ∧ IsPlaceOver (twistPlace g ε A) u), θ t := by
  by_cases hu : u.below F = P.below F
  · obtain ⟨q, rfl⟩ := exists_layerQuotient_smul b hu
    exact (horbit q).trans (sum_signed_place_filter_eq b hAP hsplit q θ).symm
  · have hnone (t : (ZMod (2 ^ b))ˣ × ℤˣ) :
        ¬∃ (g : Gal(Ω / E)) (ε : Bool), layerClass 2 E b g ε = t⁻¹ ∧
          IsPlaceOver (twistPlace g ε A) u := by
      rintro ⟨g, ε, -, hp⟩
      have he := (isPlaceOver_twistPlace_iff b hAP g ε).mp hp
      exact hu (he ▸ layer_smul_below b P (layerAction (ℓ := 2) b g ε))
    rw [hoff u hu]
    simp only [WithZero.log_one, neg_zero]
    symm
    apply Finset.sum_eq_zero
    intro t ht
    exact (hnone t (Finset.mem_filter.mp ht).2).elim

end ERH.LiteratureInputs
