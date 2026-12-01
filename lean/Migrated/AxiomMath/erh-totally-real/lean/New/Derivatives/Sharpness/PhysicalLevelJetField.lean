import New.Derivatives.Sharpness.OneCopyLevelSections
import New.Derivatives.Sharpness.ProductJetFrame

/-!
# The physical level field at a marked split prime

A marked section family determines the exact original indicator span for any number
of copies. At a split prime the two integral coordinate frames give the same finite
lattice. The primitive scalar may be replaced by any generator of the same local content.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open NumberField MvPowerSeries JetModuleCriterion

private theorem image_eq_of_equal_norm {p : ℕ} [Fact p.Prime] {V : Type*} [AddCommGroup V]
    [Module ℂ_[p] V] [Module (valRingCp p) V] [IsScalarTower (valRingCp p) ℂ_[p] V]
    (N : Submodule (valRingCp p) V) {x y : ℂ_[p]} (h : ‖x‖ = ‖y‖) :
    N.map ((LinearMap.lsmul ℂ_[p] _ x).restrictScalars (valRingCp p)) =
    N.map ((LinearMap.lsmul ℂ_[p] _ y).restrictScalars (valRingCp p)) := by
  suffices incl : ∀ x y : ℂ_[p], ‖x‖ = ‖y‖ →
      N.map ((LinearMap.lsmul ℂ_[p] _ x).restrictScalars (valRingCp p)) ≤
      N.map ((LinearMap.lsmul ℂ_[p] _ y).restrictScalars (valRingCp p)) from
    le_antisymm (incl _ _ h) (incl _ _ h.symm)
  rintro x y hxy _ ⟨v, hv, rfl⟩
  by_cases hy : y = 0
  · have hx : x = 0 := norm_eq_zero.mp (hxy.trans (by simp [hy]))
    subst x
    subst y
    exact ⟨v, hv, rfl⟩
  let r : valRingCp p := ⟨x/y, by
    rw [mem_valRingCp, norm_div, hxy, div_self (norm_ne_zero_iff.mpr hy)]⟩
  refine ⟨r • v, N.smul_mem r hv, ?_⟩
  change y • (r • v) = x • v
  rw [← algebraMap_smul ℂ_[p] r, smul_smul]
  congr 1
  change y * (x/y) = x
  field_simp

private theorem splitFrame_eq_integral {p : ℕ} [hp : Fact p.Prime] {X : Type} [Fintype X]
    [DecidableEq X] (d m : ℕ) (hd : d < p) (U : MvPowerSeries X ℂ_[p])
    (T : X → MvPowerSeries X ℂ_[p]) (hT : ∀ x, constantCoeff (T x) = 0)
    (hU : ‖constantCoeff U‖ = 1)
    (ui : ∀ α : X →₀ ℕ, α.degree < p → ‖coeff α U‖ ≤ 1)
    (ti : ∀ x (α : X →₀ ℕ), α.degree < p → ‖coeff α (T x)‖ ≤ 1)
    (jac : ‖(Matrix.of fun x y : X ↦ coeff (Finsupp.single y 1) (T x)).det‖ = 1) :
    jetFrameLattice (R := valRingCp p) d (U ^ m) hT =
      Submodule.pi Set.univ (fun _ : JetIdx X d ↦ LinearMap.range (Algebra.linearMap (valRingCp p) ℂ_[p])) := by
  classical
  let cut (S : MvPowerSeries X ℂ_[p]) (h : ∀ α : X →₀ ℕ, α.degree < p → ‖coeff α S‖ ≤ 1) :
      MvPowerSeries X (valRingCp p) := fun α ↦ if ha : α.degree < p then ⟨coeff α S, h α ha⟩ else 0
  have read (S h) (α : X →₀ ℕ) (ha : α.degree < p) :
      ((coeff α (cut S h) : valRingCp p) : ℂ_[p]) = coeff α S := by
    change ((cut S h α : valRingCp p) : ℂ_[p]) = _
    simp [cut, ha]
  let U₀ := cut U ui
  let T₀ := fun x ↦ cut (T x) (ti x)
  have unit : IsUnit (constantCoeff U₀) := by
    rw [isUnit_integer_iff_norm_eq_one, ← coeff_zero_eq_constantCoeff, read U ui 0 (by simpa using hp.out.pos)]
    simpa [coeff_zero_eq_constantCoeff] using hU
  have z (x) : constantCoeff (T₀ x) = 0 := by
    apply Subtype.ext
    rw [← coeff_zero_eq_constantCoeff, read (T x) (ti x) 0 (by simpa using hp.out.pos)]
    simpa [coeff_zero_eq_constantCoeff] using hT x
  have trunc : seriesOnJet d U = seriesOnJet d (U₀.map (valRingCp p).subtype) := by
    apply (jetRingCoeffs_bijective d).1
    rw [jetRingCoeffs_seriesOnJet, jetRingCoeffs_seriesOnJet]
    funext α
    change coeff α.1 U = coeff α.1 (U₀.map (valRingCp p).subtype)
    rw [coeff_map]
    exact (read U ui α.1 (α.2.trans_lt hd)).symm
  have pow_eq := congrArg (jetRingCoeffs d) (congrArg (· ^ m) trunc)
  rw [← map_pow, ← map_pow, jetRingCoeffs_seriesOnJet, jetRingCoeffs_seriesOnJet, ← map_pow] at pow_eq
  apply jetFrameLattice_eq_integralJetSpace_of_truncUnit d hT (f_int := U₀ ^ m)
    (by rw [map_pow]; exact unit.pow _) (fun α ha ↦ (congrFun pow_eq ⟨α,ha⟩).trans (coeff_map (valRingCp p).subtype α (U₀ ^ m)))
    z (fun x α ha ↦ (read _ _ α (ha.trans_lt hd)).symm)
  rw [isUnit_integer_iff_norm_eq_one]
  let J := Matrix.of fun x y : X ↦ coeff (Finsupp.single y 1) (T₀ x)
  have eqn : J.map (valRingCp p).subtype = Matrix.of fun x y : X ↦ coeff (Finsupp.single y 1) (T x) := by
    ext x y
    exact read _ _ _ (by simpa using hp.out.one_lt)
  change ‖(valRingCp p).subtype J.det‖ = 1
  rw [RingHom.map_det]
  change ‖(J.map (valRingCp p).subtype).det‖ = 1
  rw [eqn, jac]

variable {E : Type} [Field E] [CMType E] [WeilData E] {𝔪 : Modulus E}
    {p : ℕ} [Fact p.Prime] [PadicPlace p] {d : ℕ} {a δ : ℂ} {marks : InfinitePlace E → ℂ}

/-- The exact full product span, at the requested local generator and any integral
power of the split Hermitian frame. Takes its one-copy equality from the section matrix. -/
theorem MarkedLevelSections.fullImage (G : MarkedLevelSections 𝔪 p d a δ marks)
    (t m : ℕ) (hd : d < p) (c : ℂ_[p]) (hc : ‖c‖ = ‖(ιₚ G.c : ℂ_[p])‖)
    (U : MvPowerSeries (InfinitePlace E) ℂ_[p])
    (T : InfinitePlace E → MvPowerSeries (InfinitePlace E) ℂ_[p])
    (hT : ∀ x, constantCoeff (T x) = 0) (hU : ‖constantCoeff U‖ = 1)
    (ui : ∀ α : InfinitePlace E →₀ ℕ, α.degree < p → ‖coeff α U‖ ≤ 1)
    (ti : ∀ x (α : InfinitePlace E →₀ ℕ), α.degree < p → ‖coeff α (T x)‖ ≤ 1)
    (jac : ‖(Matrix.of fun x y : InfinitePlace E ↦ coeff (Finsupp.single y 1) (T x)).det‖ = 1) :
    Submodule.span (valRingCp p) (Set.range fun y : Matrix (Fin t) Unit 𝔪.ResidueRing ↦ jetTrunc d
      ((a ^ t • ((stdSpace E Unit).hom (stdSpace E (Fin t))).jetSeriesPi marks
        (modDatum (stdSpace E Unit) (stdSpace E (Fin t)) 𝔪 (Pi.single y 1) Fock.vacVector)).map ιₚ)) =
    Submodule.map ((LinearMap.lsmul ℂ_[p] _ ((c / ιₚ δ) ^ t)).restrictScalars (valRingCp p))
      (jetFrameLattice (R := valRingCp p) d (∏ b : Fin t, rename (fun x ↦ (x,b,())) (U ^ m))
        (T := fun y : InfinitePlace E × Fin t × Unit ↦ rename (fun x ↦ (x,y.2.1,())) (T y.1))
        (fun y ↦ by simp [hT])) := by
  classical
  let v := fun y ↦ rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
    ((a • rankOneModel.jetSeriesPi marks (levelIndicator 𝔪 y)).map ιₚ)
  have one := G.exactSpan
  rw [jetFrameLattice_eq_integralJetSpace_of_truncUnit (K := ℂ_[p]) (f := G.frame.map (valRingCp p).subtype)
    (T := fun z ↦ (G.coord z).map (valRingCp p).subtype) d _ G.frameUnit (fun _ _ ↦ coeff_map ..)
    G.coordZero (fun _ _ _ ↦ coeff_map ..) G.jacobian] at one
  have scaler : ‖(ιₚ (G.c / δ) : ℂ_[p])‖ = ‖c / ιₚ δ‖ := by rw [map_div₀, norm_div, norm_div, hc]
  rw [image_eq_of_equal_norm _ scaler, ← splitFrame_eq_integral d m hd U T hT hU ui ti jac] at one
  have prod := product_jetFrame_exact (R := valRingCp p) t d v (c / ιₚ δ) (U ^ m) hT one
  refine Eq.trans (congrArg (Submodule.span _) ?_) prod
  let row (y : Matrix (Fin t) Unit 𝔪.ResidueRing) (b : Fin t) : Matrix Unit Unit 𝔪.ResidueRing :=
    fun _ _ ↦ y b ()
  have factor (y : Matrix (Fin t) Unit 𝔪.ResidueRing) :
      ((a ^ t • ((stdSpace E Unit).hom (stdSpace E (Fin t))).jetSeriesPi marks
        (modDatum (stdSpace E Unit) (stdSpace E (Fin t)) 𝔪 (Pi.single y 1) Fock.vacVector)).map ιₚ) =
      ∏ b, rename (fun x ↦ (x,b,())) (v (row y b)) := by
    rw [jetSeriesPi_modDatum_fin_eq_prod, show a ^ t = ∏ _ : Fin t, a by simp,
      ← Finset.prod_smul, map_prod]
    apply Finset.prod_congr rfl
    intro b _
    simp only [v, row, levelIndicator, rankOneModel, smul_eq_C_mul, map_mul, MvPowerSeries.map_C,
      rename_C, rename_map, ← AlgHom.comp_apply, rename_comp_rename]
    rfl
  ext z
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨row y, congrArg (jetTrunc d) (factor y).symm⟩
  · rintro ⟨j, rfl⟩
    refine ⟨fun b _ ↦ j b () (), ?_⟩
    apply congrArg (jetTrunc d)
    exact factor (fun b _ ↦ j b () ())

/-- Read the split-unit bounds in the coefficient field of the physical model. -/
theorem MarkedLevelSections.fullImage_mapped (G : MarkedLevelSections 𝔪 p d a δ marks)
    (t m : ℕ) (hd : d < p) (c : ℂ_[p]) (hc : ‖c‖ = ‖(ιₚ G.c : ℂ_[p])‖)
    {K : Type} [CommRing K] (ι : K →+* ℂ_[p])
    (U : MvPowerSeries (InfinitePlace E) K) (X : InfinitePlace E → MvPowerSeries (InfinitePlace E) K)
    (hX : ∀ x, constantCoeff (X x) = 0)
    (hsplit : ‖ι (constantCoeff U)‖ = 1 ∧
      (∀ α : InfinitePlace E →₀ ℕ, α.degree < p → ‖ι (coeff α U)‖ ≤ 1) ∧
      (∀ x (α : InfinitePlace E →₀ ℕ), α.degree < p → ‖ι (coeff α (X x))‖ ≤ 1) ∧
      ‖ι (Matrix.of fun x y : InfinitePlace E ↦ coeff (Finsupp.single y 1) (X x)).det‖ = 1) :
    Submodule.span (valRingCp p) (Set.range fun y : Matrix (Fin t) Unit 𝔪.ResidueRing ↦ jetTrunc d
      ((a ^ t • ((stdSpace E Unit).hom (stdSpace E (Fin t))).jetSeriesPi marks
        (modDatum (stdSpace E Unit) (stdSpace E (Fin t)) 𝔪 (Pi.single y 1) Fock.vacVector)).map ιₚ)) =
    Submodule.map ((LinearMap.lsmul ℂ_[p] _ ((c / ιₚ δ) ^ t)).restrictScalars (valRingCp p))
      (jetFrameLattice (R := valRingCp p) d (∏ b : Fin t, rename (fun x ↦ (x,b,())) (U.map ι ^ m))
        (T := fun y : InfinitePlace E × Fin t × Unit ↦ rename (fun x ↦ (x,y.2.1,())) ((X y.1).map ι))
        (fun y ↦ by simp [hX]))
    := by
  classical
  apply G.fullImage t m hd c hc (U.map ι) (fun x ↦ (X x).map ι) (by simp [hX])
  · simpa using hsplit.1
  · simpa only [coeff_map] using hsplit.2.1
  · simpa only [coeff_map] using hsplit.2.2.1
  · let J := Matrix.of fun x y : InfinitePlace E ↦ coeff (Finsupp.single y 1) (X x)
    have eqn : (Matrix.of fun x y : InfinitePlace E ↦ coeff (Finsupp.single y 1) ((X x).map ι)) =
        ι.mapMatrix J := Matrix.ext fun x y ↦ coeff_map ..
    rw [eqn, ← RingHom.map_det]
    exact hsplit.2.2.2

end New.LevelPrimeJetImage
