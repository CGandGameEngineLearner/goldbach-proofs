import New.Congruences.BrumerStark.HilbertUnipotentOrbit
import New.Congruences.BrumerStark.HilbertPeriodAveraging

/-! # Adelic cuspidality of the ordinary Hilbert vector

On a positive real frame left upper unipotents translate the argument of
the holomorphic form and fix its automorphy factor. A rational diagonal
moves any other sign component to a positive one and rescales the path
of integration. The resulting constant term uses every real and finite
unipotent coordinate and any rational fundamental domain.
-/

noncomputable section

open New New.BrumerStark New.BrumerStark.OrdinaryFamily NumberField Matrix MeasureTheory UpperHalfPlane
open scoped Classical Topology nonZeroDivisors

namespace ERH.DKRibet

variable {F : Type} [Field F] [NumberField F] [IsTotallyReal F]
  {K : Type*} [NormedField K] {ι : K →+* ℂ} {p k : ℕ}
  {N : Ideal (𝓞 F)} {ψ : Ideal (𝓞 F) → ℂ} {a : Ideal (𝓞 F) → K}
local notation "V" => {v : InfinitePlace F // InfinitePlace.IsReal v}
local notation "A" => (V → ℝ) × 𝔸f F
local notation "GL₂" => GL (Fin 2)
local notation "upper" => GeneralLinearGroup.upperRightHom
local notation "fin" => algebraMap F (𝔸f F)

private theorem positive_orbit_value (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (hx : ∀ v, 0 < (x v).det.val) (g : GL₂ (𝔸f F)) :
    ∃ z ∈ hilbertTube V, ∃ C : ℂ, ∀ y : V → ℝ,
      hilbertUnipotentValue H hN x g (y,0) =
        C * hilbertOrdinaryAdelicForm H hN g (fun v ↦ z v + (y v : ℂ)) := by
  let z (v : V) := num (x v) Complex.I / denom (x v) Complex.I
  have hz (v : V) : 0 < (z v).im := by
    dsimp only [z]
    rw [moebius_im]
    exact div_pos (mul_pos (hx v) (by simp)) (normSq_denom_pos _ (by simp))
  refine ⟨z, hz, (((∏ v, (x v).det.val) * finIdeleAbs g.det) ^ ((k : ℝ)/2) : ℝ) *
    (∏ v, denom (x v) Complex.I) ^ (-(k : ℤ)), fun y ↦ ?_⟩
  let X (v : V) := upper (y v) * x v
  have hd (v : V) : (X v).det.val = (x v).det.val := by simp [X]
  have hden (v : V) : denom (X v) Complex.I = denom (x v) Complex.I := by
    simp [X, denom, Matrix.mul_apply, Fin.sum_univ_two]
  have hpoint (v : V) : num (X v) Complex.I / denom (X v) Complex.I = z v + y v := by
    rw [hden, div_eq_iff (denom_ne_zero_of_im _ (by simp))]
    dsimp only [z]
    rw [add_mul, div_mul_cancel₀ _ (denom_ne_zero_of_im _ (by simp))]
    simp [X, num, denom, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  change hilbertFullGroupValue H hN X (upper 0 * g) = _
  rw [AddChar.map_zero_eq_one, one_mul, hilbertFullGroupValue_positive H hN X (fun v ↦ (hd v).symm ▸ hx v)]
  change ((((∏ v, (X v).det.val) * finIdeleAbs g.det) ^ ((k : ℝ)/2) : ℝ) : ℂ) *
    (∏ v, denom (X v) Complex.I) ^ (-(k : ℤ)) *
    hilbertOrdinaryAdelicForm H hN g (fun v ↦ num (X v) Complex.I / denom (X v) Complex.I) = _
  rw [show (fun v ↦ num (X v) Complex.I / denom (X v) Complex.I) = _ from funext hpoint]
  simp only [hd, hden]

private theorem positive_orbit_period (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (hx : ∀ v, 0 < (x v).det.val) (g : GL₂ (𝔸f F)) :
    ∃ m : ℕ, ∀ u : A, (∫ t in (0 : ℝ)..1,
      hilbertUnipotentValue H hN x g (fun v ↦ t * m + u.1 v, u.2)) = 0 := by
  obtain ⟨m, _, hm⟩ := hilbertOrdinaryAdelicForm_unipotent_period H hN g
  obtain ⟨z, hz, C, hC⟩ := positive_orbit_value H hN x hx g
  refine ⟨m, fun u ↦ ?_⟩
  obtain ⟨r, hr⟩ := hilbertUnipotentValue_finite_adjustment H hN x g u.2
  let w (v : V) : ℂ := z v + ((u.1 v - realEmb F v r : ℝ) : ℂ)
  have hw : w ∈ hilbertTube V := fun v ↦ by simpa [w] using hz v
  have he (t : ℝ) : hilbertUnipotentValue H hN x g (fun v ↦ t * m + u.1 v, u.2) =
      C * hilbertOrdinaryAdelicForm H hN g (fun v ↦ w v + (t : ℂ) * m) := by
    rw [hr.self_of_nhds, hC]
    apply congrArg (fun Z ↦ C * hilbertOrdinaryAdelicForm H hN g Z)
    funext v
    simp [w]
    ring
  simp only [he, intervalIntegral.integral_const_mul, hm w hw, mul_zero]

private theorem diag_upper {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (d : Rˣ) (u : S) :
    GeneralLinearGroup.map f (diagGL ![d,1]) * upper u =
      upper (f d.val * u) * GeneralLinearGroup.map f (diagGL ![d,1]) := by
  apply Units.ext
  ext1 i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- In these real adelic coordinates the rational diagonal has a measurable
fundamental domain of volume one inside a compact set. It is a fundamental
domain for every Haar normalization. -/
theorem hilbertUnipotentDiagonal_fundamentalDomain (F : Type) [Field F] [NumberField F]
    [IsTotallyReal F] :
    ∃ (C D : Set (({v : InfinitePlace F // v.IsReal} → ℝ) × 𝔸f F)),
      IsCompact C ∧ D ⊆ C ∧ MeasurableSet D ∧ volume D = 1 ∧
      ∀ μ : Measure _, IsAddFundamentalDomain (hilbertUnipotentDiagonal F).range D μ := by
  have : IsEmpty {v : InfinitePlace F // v.IsComplex} :=
    ⟨fun v ↦ (InfinitePlace.not_isReal_iff_isComplex.mpr v.property) (IsTotallyReal.isReal _)⟩
  have : IsProbabilityMeasure (volume : Measure ({v : InfinitePlace F // v.IsComplex} → ℂ)) := by
    constructor
    change Measure.pi (fun _ ↦ volume) Set.univ = 1
    rw [show (Set.univ : Set ({v : InfinitePlace F // v.IsComplex} → ℂ)) =
      Set.univ.pi (fun _ ↦ Set.univ) by ext; simp, Measure.pi_pi]
    simp
  let e : mixedEmbedding.mixedSpace F ≃ₗ[ℝ] ({v : InfinitePlace F // v.IsReal} → ℝ) := LinearEquiv.prodUnique
  let φ := RingHom.pi (realEmb F)
  obtain ⟨R, _, hC, D, hD, hmeas, hvol, hu⟩ :=
    exists_hasFundDomain φ e (show MeasurePreserving e from measurePreserving_fst) (fun _ ↦ rfl)
  refine ⟨_, D, hC, hD, hmeas, hvol, fun μ ↦ .mk' hmeas.nullMeasurableSet fun u ↦ ?_⟩
  let j := hilbertUnipotentDiagonal F
  have hj : Function.Injective j := fun _ _ h ↦ (algebraMap F (𝔸f F)).injective (congrArg Prod.snd h)
  exact (j.ofInjective hj).existsUnique_congr_right.mp (hu u)

/-- The orbit integral is absolutely convergent on every rational fundamental domain. -/
theorem hilbertUnipotentValue_integrableOn (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F)) (μ : Measure A) [μ.IsAddHaarMeasure] (S : Set A)
    (hS : IsAddFundamentalDomain (hilbertUnipotentDiagonal F).range S μ) :
    IntegrableOn (hilbertUnipotentValue H hN x g) S μ := by
  have : Countable (hilbertUnipotentDiagonal F).range :=
    (Set.countable_range (hilbertUnipotentDiagonal F)).to_subtype
  obtain ⟨C, D, hC, hD, _, _, hfund⟩ := hilbertUnipotentDiagonal_fundamentalDomain F
  apply (hS.integrableOn_iff (hfund μ) _).mpr
  · exact (ContinuousOn.integrableOn_compact hC
      (hilbertUnipotentValue_continuous H hN x g).continuousOn).mono_set hD
  · rintro ⟨_, r, rfl⟩ u
    exact hilbertUnipotentValue_rational H hN x g r u

/-- The full left upper unipotent orbit has zero rational constant term
at every real and finite frame of the ordinary eigensystem. -/
theorem hilbertFullGroupValue_cuspidal (H : stabilizedPoint ι p k N ψ a) (hN : N ≠ ⊥)
    (x : V → GL₂ ℝ) (g : GL₂ (𝔸f F))
    (μ : Measure A) [μ.IsAddHaarMeasure] (S : Set A)
    (hS : IsAddFundamentalDomain (hilbertUnipotentDiagonal F).range S μ) :
    ∫ u in S, hilbertUnipotentValue H hN x g u ∂μ = 0 := by
  let Γ := (hilbertUnipotentDiagonal F).range
  have : Countable Γ := (Set.countable_range (hilbertUnipotentDiagonal F)).to_subtype
  obtain ⟨γ, hγ⟩ := hilbert_exists_positive_translate x
  let d := γ.det
  let δ : GL₂ F := diagGL ![d,1]
  have hδ : δ.det = d := by
    apply Units.ext
    simp [δ, GeneralLinearGroup.val_det_apply]
  let X := hilbertRealTranslate δ x
  let G := GeneralLinearGroup.map fin δ * g
  have hX (v : V) : 0 < (X v).det.val := by
    simpa only [X, hilbertRealTranslate, map_mul, Units.val_mul, GeneralLinearGroup.map_det,
      Units.coe_map, MonoidHom.coe_ofClass, hδ, d] using! hγ v
  obtain ⟨m, hm⟩ := positive_orbit_period H hN X hX G
  let path (t : ℝ) : A := (fun v ↦ (t * m) / realEmb F v d.val, 0)
  apply setIntegral_eq_zero_of_translation_average hS (hilbertUnipotentValue_continuous H hN x g)
    (v := path)
  · rintro ⟨_,r,rfl⟩ u
    exact hilbertUnipotentValue_rational H hN x g r u
  · dsimp [path]; fun_prop
  · intro u
    let u' : A := (fun v ↦ realEmb F v d.val * u.1 v, fin d.val * u.2)
    have he (t : ℝ) : hilbertUnipotentValue H hN x g (path t + u) =
        hilbertUnipotentValue H hN X G (fun v ↦ t * m + u'.1 v, u'.2) := by
      have hr := hilbertFullGroupValue_rational H hN δ
        (fun v ↦ upper ((path t + u).1 v) * x v) (upper (path t + u).2 * g)
      have ha (v : V) : realEmb F v d.val * ((t*m) / realEmb F v d.val + u.1 v) =
          t*m + u'.1 v := by
        rw [mul_add, mul_div_cancel₀ _ ((map_ne_zero (realEmb F v)).mpr d.ne_zero)]
      simpa only [hilbertUnipotentValue, path, Prod.fst_add, Prod.snd_add, Pi.add_apply,
        zero_add, X, G, hilbertRealTranslate, δ, ← mul_assoc, diag_upper, ha, u'] using hr.symm
    simpa only [he] using hm u'

end ERH.DKRibet
