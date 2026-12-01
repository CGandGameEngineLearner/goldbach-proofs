import New.Congruences.BrumerStark.HilbertAdelicConstantTerm
import New.Congruences.BrumerStark.HilbertArtinCenter

/-! # Vanishing adelic constant terms for the localized Hecke eigenvector -/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix Polynomial MeasureTheory
open DedekindZetaZeroFree DedekindZetaZeroFree.AbelianQuotient
open scoped Classical

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {n : Ideal (𝓞 F)} {hn : n ≠ ⊥}
  {p k : ℕ} {η χ : RayIdealClass F n hn →* K} {a : Ideal (𝓞 F) → K}
local notation "G" => GL (Fin 2) (𝔸f F)

/-- The cuspidality, nonvanishing and Hecke polynomial assertions at one stabilized vector. -/
def IsHilbertCuspidalHeckeVector (L : Ideal (𝓞 F)) (hL : L ≠ ⊥)
    (h : stabilizedPoint ι p k L (hilbertLocalizedWeight (ι.toMonoidHom.comp η)) a) : Prop :=
    (∃ x g, hilbertFullGroupValue h hL x g ≠ 0) ∧
    (∀ x g (μ : Measure (({v : InfinitePlace F // v.IsReal} → ℝ) × 𝔸f F)) [μ.IsAddHaarMeasure]
      (S : Set _), IsAddFundamentalDomain (hilbertUnipotentDiagonal F).range S μ →
        IntegrableOn (hilbertUnipotentValue h hL x g) S μ ∧
        ∫ u in S, hilbertUnipotentValue h hL x g u ∂μ = 0) ∧
    HasHilbertDoubleCosetReadings p k L (fun I ↦ ι (a I)) (hilbertFullGroupValue h hL) ∧
    ∀ (w : FinPlace F), ¬w.asIdeal ∣ n → w.asIdeal ∉ above F p → ∃ t : ℕ → ℂ,
      t 0 = 1 ∧ (∀ x, heckeCoset (rightRegular ℂ G ℂ) (hilbertFrameLevel L ![0,1])
        (hilbertHeckeDiagonal w) (hilbertFullGroupValue h hL x) = t 1 • hilbertFullGroupValue h hL x) ∧
      (∀ x g, hilbertFullGroupValue h hL x (g * diagGL ![hilbertPrimeIdele w,hilbertPrimeIdele w]) =
        t 2 * hilbertFullGroupValue h hL x g) ∧
      (heckePoly w.q 2 t).scaleRoots (((((w.q : ℝ)^((k : ℝ)/2)) : ℝ) : ℂ) / w.q) =
        (X^2 - C (a w.asIdeal) * X + C (rayWeight η w.asIdeal * (w.q : K)^(k-1))).map ι

/-- The normalized nonzero eigenvector from the localized point has zero
adelic constant terms at every frame. The ordinary correspondences and the
arithmetic polynomial at every good place act on this same vector. -/
theorem hilbert_localized_cuspidal_hecke_vector (H : localizedPoint ι p k η χ a) (hk : 0 < k) :
    ∃ (L : Ideal (𝓞 F)) (hL : L ≠ ⊥)
      (h : stabilizedPoint ι p k L (hilbertLocalizedWeight (ι.toMonoidHom.comp η)) a),
      L ∣ n * primeProduct (above F p \ atLevel p n) ∧
      IsHilbertCuspidalHeckeVector L hL h := by
  obtain ⟨L, hL, h, hd, hne, hcoset, hpoly⟩ := hilbert_localized_hecke_polynomial H hk
  refine ⟨L, hL, h, hd, hne, ?_, hcoset, hpoly⟩
  intro x g μ _ S hS
  exact ⟨hilbertUnipotentValue_integrableOn h hL x g μ S hS, hilbertFullGroupValue_cuspidal h hL x g μ S hS⟩

/-- The cuspidal Hecke vector and the prescribed ray central character on the same
stabilized witness, with the finite character evaluated at arbitrary ideles. -/
theorem hilbert_localized_cuspidal_hecke_vector_with_center [Algebra F Ω]
    (H : localizedPoint ι p k η χ a) (hk : 0 < k) :
    ∃ (L : Ideal (𝓞 F)) (hL : L ≠ ⊥)
      (h : stabilizedPoint ι p k L (hilbertLocalizedWeight (ι.toMonoidHom.comp η)) a),
      L ∣ n * primeProduct (above F p \ atLevel p n) ∧ IsHilbertCuspidalHeckeVector L hL h ∧
      ∀ (r : {v : InfinitePlace F // v.IsReal} → ℝˣ) (t : (𝔸f F)ˣ) x g,
        hilbertFullGroupValue h hL (fun v ↦ x v * GeneralLinearGroup.scalar (Fin 2) (r v))
          (g * GeneralLinearGroup.scalar (Fin 2) t) =
          ((((|∏ v, (r v).val| / ∏ v, (r v).val : ℝ) : ℂ)^k) *
            ι (hilbertRayFiniteCharacter η t : K)) * hilbertFullGroupValue h hL x g := by
  obtain ⟨L,hL,h,hd,hvec⟩ := hilbert_localized_cuspidal_hecke_vector H hk
  exact ⟨L,hL,h,hd,hvec,hilbertFullGroupValue_ray_center h hL⟩

end ERH.DKRibet
