import New.Congruences.BrumerStark.HilbertCyclotomicInertia
import Lib.ClassField.Global.ExistenceTheorem
import Lib.ClassField.HeckeCharacter.AlgebraicValues
import Lib.General.NumberTheory.CoefficientRings
import Mathlib.RingTheory.FractionalIdeal.Norm

/-! # Cyclotomic reciprocity on the local units of a number field

The rational absolute ideal norm and the product of all p-adic embeddings give
a character of finite ideles. Squaring removes the signs of field norms at real
places. Global reciprocity and Chebotarev identify the resulting character with
the square of the cyclotomic character. On a local unit the rational factor is one.
-/

noncomputable section

open New NumberField Finset Subgroup
open scoped NumberField nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

/-- The product of the p-adic components weighted by an integer at each embedding. -/
def hilbertIdelicWeights (a : (F →+* PadicAlgCl p) → ℤ) : (𝔸f F)ˣ →* (PadicAlgCl p)ˣ :=
  ∏ σ : F →+* PadicAlgCl p, (Units.map (adeleExtension σ).toMonoidHom) ^ a σ

theorem continuous_hilbertIdelicWeights (a : (F →+* PadicAlgCl p) → ℤ) : Continuous (hilbertIdelicWeights a) := by
  simp only [hilbertIdelicWeights, MonoidHom.coe_finsetProd, Finset.prod_fn]
  exact continuous_finsetProd _ fun σ _ ↦ (continuous_adeleExtension σ).units_map.zpow _

theorem hilbertIdelicWeights_on_principal (a : (F →+* PadicAlgCl p) → ℤ) (x : Fˣ) :
    (hilbertIdelicWeights a (principalIdele x) : PadicAlgCl p) = ∏ σ : F →+* PadicAlgCl p, σ x ^ a σ := by
  simp only [hilbertIdelicWeights, MonoidHom.finsetProd_apply, MonoidHom.zpow_apply]
  rw [← Units.coeHom_apply, map_prod]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  simp only [Units.coeHom_apply, Units.val_zpow_eq_zpow_val, Units.coe_map, RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, principalIdele, adeleExtension_algebraMap]

theorem hilbertIdelicWeights_on_local {v : FinPlace F} (a : FinPlace F → ℤ) (x : (LocField v)ˣ) :
    hilbertIdelicWeights (fun σ : F →+* PadicAlgCl p ↦ a (placeOfEmb σ)) (locIdele v x) =
      hilbertIdelicWeights (fun _ : F →+* PadicAlgCl p ↦ 1) (locIdele v x) ^ a v := by
  classical
  simp only [hilbertIdelicWeights, MonoidHom.finsetProd_apply, MonoidHom.zpow_apply, zpow_one, ← Finset.prod_zpow]
  refine Finset.prod_congr rfl fun σ _ ↦ ?_
  by_cases h : placeOfEmb σ = v
  · rw [h]
  · have h1 : Units.map (adeleExtension σ).toMonoidHom (locIdele v x) = 1 := by
      apply Units.ext
      simp [adeleExtension, locIdele_apply_of_ne h, -RingEquiv.toRingHom_eq_coe]
    rw [h1]; simp

theorem hilbertIdelicWeights_away (a : (F →+* PadicAlgCl p) → ℤ) {v : FinPlace F}
    (hv : (p : 𝓞 F) ∉ v.asIdeal) (x : (LocField v)ˣ) : hilbertIdelicWeights a (locIdele v x) = 1 := by
  simp only [hilbertIdelicWeights, MonoidHom.finsetProd_apply, MonoidHom.zpow_apply]
  refine Finset.prod_eq_one fun σ _ ↦ ?_
  have h : placeOfEmb σ ≠ v := fun e ↦ hv (e ▸ natCast_mem_placeOfEmb σ)
  have h1 : Units.map (adeleExtension σ).toMonoidHom (locIdele v x) = 1 := by
    apply Units.ext
    simp [adeleExtension, locIdele_apply_of_ne h, -RingEquiv.toRingHom_eq_coe]
  rw [h1]; simp

/-- On the Artin symbol of a local unit, the square of the cyclotomic
character is the square of the product of the p-adic embeddings at the place.
This works with the finite-idele reciprocity law also for totally real F. -/
theorem hilbert_cyclotomic_on_local_units [Algebra F Ω] {v : FinPlace F} (A : ClosurePlace) (hA : IsPlaceOver A v)
    (x : (LocField v)ˣ) (hx : Valued.v x.val = 1) (g : decompGroup Gal(Ω/F) A)
    (hg : localArtin Gal(Ω/F) A v x = ⟦g⟧) :
    cyclotomicCharIn (PadicAlgCl p) Ω p g.val ^ 2 =
      hilbertIdelicWeights (fun _ : F →+* PadicAlgCl p ↦ 1) (locIdele v x) ^ 2 := by
  classical
  let _ : ThePrime p := ⟨⟩
  let _ : EmbeddedNumberField F := {}
  obtain ⟨d, -, hd, hπ, hpr⟩ := exists_idele_divisor_hom (K := F)
  let D := (Units.map (algebraMap ℚ (PadicAlgCl p)).toMonoidHom).comp
    ((Units.map FractionalIdeal.absNorm.toMonoidHom).comp d)
  let P := hilbertIdelicWeights (fun _ : F →+* PadicAlgCl p ↦ 1)
  let B := (P / D) ^ 2
  have DC : Continuous D := by
    refine Continuous.of_isOpen_ker D (Subgroup.isOpen_mono (H₁ := d.ker) ?_ (hd ▸ isOpen_idelesUnitOff _))
    intro y hy
    simp [D, MonoidHom.mem_ker.mp hy]
  have BC : Continuous B := ((continuous_hilbertIdelicWeights _).div' DC).pow 2
  obtain ⟨μ, hμ, atArt⟩ := exists_comp_artinMap Gal(Ω/F) B BC (by
    intro y _
    have hP : (P (principalIdele y) : PadicAlgCl p) = (Algebra.norm ℚ (y : F) : ℚ) := by
      rw [hilbertIdelicWeights_on_principal]
      simp only [zpow_one]
      exact ((RingHom.equivRatAlgHom F (PadicAlgCl p)).prod_comp (· (y : F))).trans (Algebra.norm_eq_prod_embeddings ℚ _ _).symm
    have hD : (D (principalIdele y) : PadicAlgCl p) = (|(Algebra.norm ℚ (y : F))| : ℚ) := by
      change ((FractionalIdeal.absNorm (d (principalIdele y)).val : ℚ) : PadicAlgCl p) = _
      rw [hpr]
      exact_mod_cast FractionalIdeal.absNorm_span_singleton (𝓞 F) (y : F)
    apply Units.ext
    simp only [B, MonoidHom.pow_apply, MonoidHom.div_apply, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val, Units.val_one]
    rw [div_pow, hP, hD, ← Rat.cast_pow, ← Rat.cast_pow, sq_abs, Rat.cast_pow, div_self]
    exact pow_ne_zero _ (hP ▸ (P (principalIdele y)).ne_zero))
  let ε := cyclotomicCharIn (Γ := Gal(Ω/F)) (PadicAlgCl p) Ω p
  have contε : Continuous ε := (continuous_algebraMap ℤ_[p] (PadicAlgCl p)).units_map.comp (continuous_cyclotomicChar p)
  have Du (w : FinPlace F) (u : (LocField w)ˣ) (hu : Valued.v u.val = 1) : D (locIdele w u) = 1 := by
    have hd1 : d (locIdele w u) = 1 := MonoidHom.mem_ker.mp (hd ▸ locIdele_mem_idelesUnitOff hu)
    simp [D, hd1]
  have eqμ : ∀ s, μ s = ε s ^ 2 := by
    intro s
    by_contra hn
    obtain ⟨w, hw, -, T, hT, t, ht, hf, -⟩ := New.chebotarev (isOpen_ne_fun hμ (contε.pow 2)) ⟨s, hn⟩ (finite_natCast_mem (K := F) p)
    apply ht
    obtain ⟨z, hz, htz⟩ := hT.exists_localArtin_eq_of_isFrob (g := t⁻¹) (by simpa using hf)
    have hμz := atArt (locIdele w z) t⁻¹ (by rw [artinMap_locIdele]; exact hT.artinAt_eq_of_localArtin_eq htz)
    have hDz : D (locIdele w z) = D (locIdele w (uniformizer w)) := by
      apply div_eq_one.mp
      rw [← map_div, ← map_div]
      apply Du
      simp [hz, v_uniformizer]
    have hDπ : (D (locIdele w (uniformizer w)) : PadicAlgCl p) = w.q := by
      change ((FractionalIdeal.absNorm (d (locIdele w (uniformizer w))).val : ℚ) : PadicAlgCl p) = _
      rw [hπ, show (FractionalIdeal.mk0 F ⟨w.asIdeal, _⟩).val = (w.asIdeal : FractionalIdeal (𝓞 F)⁰ F) from rfl,
        FractionalIdeal.coeIdeal_absNorm]
      norm_cast
    have hε : (ε t : PadicAlgCl p) = w.q := by
      change algebraMap ℤ_[p] (PadicAlgCl p) (cyclotomicChar Ω p t : ℤ_[p]) = _
      rw [hf.cyclotomicChar_eq p (hT.valuation_natCast_eq_one_iff.mpr hw), map_natCast]
    apply Units.ext
    have hh := congrArg Units.val hμz
    simp only [B, MonoidHom.pow_apply, MonoidHom.div_apply, Units.val_pow_eq_pow_val, Units.val_div_eq_div_val] at hh
    rw [map_inv, Units.val_inv_eq_inv_val, hilbertIdelicWeights_away _ hw, Units.val_one, hDz, hDπ, one_div, inv_pow, inv_inj] at hh
    simpa [hε] using hh
  have h := atArt (locIdele v x) g.val (by rw [artinMap_locIdele]; exact hA.artinAt_eq_of_localArtin_eq hg)
  change ε g.val ^ 2 = P (locIdele v x) ^ 2
  rw [← eqμ, h]
  simp only [B, MonoidHom.pow_apply, MonoidHom.div_apply, Du _ _ hx, div_one]

end ERH.DKRibet
