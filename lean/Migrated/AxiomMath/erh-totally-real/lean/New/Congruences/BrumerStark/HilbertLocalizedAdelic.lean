import New.Congruences.BrumerStark.HilbertAdelicComponents

/-!
# The adelic form of the localized T2 constituent

Both good and ordinary operators are read on the original marked lattice of the
same nonzero constituent. The good eigenvalue and the ordinary unit are its
normalized ideal coefficients.
-/

noncomputable section
open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {n : Ideal (𝓞 F)} {hn : n ≠ ⊥} {K : Type*} [NormedField K] {ι : K →+* ℂ}
  {p k : ℕ} {η χ : RayIdealClass F n hn →* K} {a : Ideal (𝓞 F) → K}
local notation "FI" => FractionalIdeal (𝓞 F)⁰ F
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}

/-- The primitive ray weight selected by the conductor restriction in localizedPoint. -/
def hilbertLocalizedWeight (η : RayIdealClass F n hn →* ℂ) : Ideal (𝓞 F) → ℂ :=
  rayWeight (exists_primitive_rayRestriction η).choose_spec.choose_spec.choose_spec.choose

/-- Supply the nonzero adelic GL₂ form, with the T and U readings of the actual
localized point. The equality of the normalized lattice Hecke sum with the
finite-adelic double-coset action is a separate comparison. -/
theorem hilbert_localized_adelic_eigenform (H : localizedPoint ι p k η χ a) :
    ∃ (L : Ideal (𝓞 F)) (hL : L ≠ ⊥)
      (h : stabilizedPoint ι p k L (hilbertLocalizedWeight (ι.toMonoidHom.comp η)) a),
      L ∣ n * primeProduct (above F p \ atLevel p n) ∧
      (∃ g z, z ∈ hilbertTube V ∧ hilbertOrdinaryAdelicForm h hL g z ≠ 0) ∧
      IsLocallyConstant (hilbertOrdinaryAdelicForm h hL) ∧
      (∀ g, DifferentiableOn ℂ (hilbertOrdinaryAdelicForm h hL g) (hilbertTube V) ∧
        ∃ (J : FIˣ) (b : F → ℂ), HasExpansion (realEmb F) (hilbertOrdinaryAdelicForm h hL g) b ∧
          ∀ ξ, b ξ ≠ 0 → ξ ∈ J.val ∧ ∀ v, 0 < realEmb F v ξ) ∧
      (∀ (q : Ideal (𝓞 F)), Prime q → ¬q ∣ L → ∀ (A : FIˣ) z, z ∈ hilbertTube V →
        heckeT (realEmb F) (q.absNorm : ℂ)⁻¹ q h.2.2.choose
          (chartLattice (realEmb F) A.val 1 z) (oneVec (realEmb F)) =
          ι (a q) * hilbertOrdinaryAdelicForm h hL (hilbertComponentFrame A) z) ∧
      ∀ q ∈ above F p, q ∣ L ∧ ‖a q‖ = 1 ∧ ∀ (A : FIˣ) z, z ∈ hilbertTube V →
        heckeU (realEmb F) (q.absNorm : ℂ)⁻¹ q h.2.2.choose
          (chartLattice (realEmb F) A.val 1 z) (oneVec (realEmb F)) =
          ι (a q) * hilbertOrdinaryAdelicForm h hL (hilbertComponentFrame A) z := by
  obtain ⟨L, hd, h⟩ := H.1
  have hprod : primeProduct (above F p \ atLevel p n) ≠ 0 := by
    refine Finset.prod_ne_zero_iff.mpr fun q hq ↦ ?_
    exact (UniqueFactorizationMonoid.prime_of_normalized_factor q
      (Multiset.mem_toFinset.mp (Finset.mem_sdiff.mp hq).1)).ne_zero
  have hL : L ≠ ⊥ := ne_zero_of_dvd_ne_zero (mul_ne_zero hn hprod) hd
  obtain ⟨hval, hlc, -⟩ := hilbertOrdinaryAdelicForm_cuspidal h hL
  obtain ⟨-, c, hlev, -⟩ := h.2.2.choose_spec.1
  refine ⟨L, hL, h, hd, hval, hlc, hilbertOrdinaryAdelicForm_all_frames h hL, ?_, ?_⟩
  · intro q hq hqL A z hz
    exact (h.2.2.choose_spec.2.1 q hq hqL A z hz).trans
      (congrArg (ι (a q) * ·) (hilbertAdelicValue_component hlev hL A z).symm)
  · intro q hq
    obtain ⟨hd, hu, hU⟩ := h.2.2.choose_spec.2.2 q hq
    refine ⟨hd, hu, fun A z hz ↦ ?_⟩
    exact (hU A z hz).trans (congrArg (ι (a q) * ·) (hilbertAdelicValue_component hlev hL A z).symm)

end ERH.DKRibet
