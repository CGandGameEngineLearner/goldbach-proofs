import New.Derivatives.Sharpness.OriginalIndicatorSection
import New.Derivatives.Sharpness.PhysicalLevelJetImage

/-!
# The physical section matrix on a Weil space of any rank

The actual level indicators and their signed weight basis are read by the
same generic Taylor map. Reading the integral sections on the same tower
computes the full span in the prescribed formal frame.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open AlgebraicGeometry CategoryTheory JetModuleCriterion NumberField Module Space

variable {σ n n' E : Type} [Fintype σ] [DecidableEq σ] [Field E] [CMType E] [WeilData E]
  [Fintype n] [Fintype n'] [DecidableEq n] [DecidableEq n'] {ε : n → ℤˣ} {ε' : n' → ℤˣ}
  {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- A signed section presentation of the original Weil indicators. Its Taylor
comparison is on integral sections of the specified line. -/
structure IndicatorSectionReading {p d : ℕ} [Fact p.Prime] [PadicPlace p]
    (V : Space E n ε) (V' : Space E n' ε') (𝔪 : Modulus E)
    (J : 𝒮 (V.hom V') → JetSpace σ d ℂ_[p]) (f : MvPowerSeries σ ℂ_[p])
    {T : σ → MvPowerSeries σ ℂ_[p]} (hT : ∀ i, MvPowerSeries.constantCoeff (T i) = 0)
    (scale : ℂ_[p]) where
  R : Type
  [ringR : CommRing R]
  [localR : IsLocalRing R]
  [complexR : Algebra R ℂ]
  [padicR : Algebra R ℂ_[p]]
  [charR : CharP (IsLocalRing.ResidueField R) p]
  P : Type
  C : Type
  B : Type
  H : Type
  Ξₚ : Type
  Ξ : Type
  W : Type
  [pGroup : CommGroup P]
  [pFinite : Fintype P]
  [cGroup : CommGroup C]
  [cFinite : Fintype C]
  [bFinite : Fintype B]
  [cDec : DecidableEq C]
  [bDec : DecidableEq B]
  [hGroup : CommGroup H]
  [hFinite : Fintype H]
  [xpNonempty : Nonempty Ξₚ]
  [xFinite : Fintype Ξ]
  [wAdd : AddCommGroup W]
  [wMod : Module ℂ W]
  m : ℕ
  G : LevelSectionChart R σ P C B m d
  φ : R →+* valRingCp p
  scalars : ∀ r, algebraMap (valRingCp p) ℂ_[p] (φ r) = algebraMap R ℂ_[p] r
  degree : 3*d ≤ m
  wild : ∀ a : P, ∃ h : ℕ, a^(p^h) = 1
  tame : ¬p ∣ Fintype.card C
  u : Rˣ
  χₚ : Ξₚ → P →* Rˣ
  χ : Ξ → C →* Rˣ
  orth : ∀ x y : C, ∑ ξ : Ξ, (χ ξ x : R) * (((χ ξ y)⁻¹ : Rˣ) : R) =
    if x = y then (Fintype.card C : R) else 0
  label : ((Ξₚ × Ξ) × B) ≃ Matrix n' n 𝔪.ResidueRing
  j : W →ₗ[ℂ] 𝒮 (V.hom V')
  injective : Function.Injective j
  I : Matrix n' n 𝔪.ResidueRing → W
  indicator : ∀ y, j (I y) = modDatum V V' 𝔪 (Pi.single y 1) Fock.vacVector
  generic : G.L.H0 R →ₛₗ[algebraMap R ℂ] W
  b : Basis ((P × C) × B) ℂ W
  weight : ∀ w, generic (G.weight w) = b w
  A : (P × C) × H →* Module.End ℂ W
  c : ℂ
  δ : ℂ
  nonzero : c ≠ 0
  det : δ = algebraMap R ℂ (u : R) * Fintype.card (P × C)
  normalization : ‖(ιₚ (c / δ) : ℂ_[p])‖ = ‖scale‖
  η : B → H →* ℂˣ
  orthH : ∀ i j : B, ∑ h : H, (((η i h)⁻¹ : ℂˣ) : ℂ) * (η j h : ℂ) =
    if i = j then (Fintype.card H : ℂ) else 0
  vacuum : ∀ x h, A (x,h) (∑ y, I y) = c • ∑ z : B, (η z h : ℂ) • b (x,z)
  character : Matrix n' n 𝔪.ResidueRing → ((P × C) × H →* ℂˣ)
  eigen : ∀ y x, A x (I y) = (character y x : ℂ) • I y
  distinct : Function.Injective character
  phase : ∀ t (x : (P × C) × H), character (label t) x =
    splitWeightCharacter χₚ χ t.1 x.1 * η t.2 x.2
  compare : ∀ s : G.L.H0 R, J (j (generic s)) =
    jetFrameMap (R := R) d f hT (sectionExpansion G.L G.i G.tower s)

attribute [instance] IndicatorSectionReading.ringR IndicatorSectionReading.localR
  IndicatorSectionReading.complexR IndicatorSectionReading.padicR IndicatorSectionReading.charR
  IndicatorSectionReading.pGroup IndicatorSectionReading.pFinite IndicatorSectionReading.cGroup
  IndicatorSectionReading.cFinite IndicatorSectionReading.bFinite IndicatorSectionReading.cDec
  IndicatorSectionReading.bDec IndicatorSectionReading.hGroup IndicatorSectionReading.hFinite
  IndicatorSectionReading.xpNonempty IndicatorSectionReading.xFinite
  IndicatorSectionReading.wAdd IndicatorSectionReading.wMod

variable {d : ℕ} {V : Space E n ε} {V' : Space E n' ε'} {𝔪 : Modulus E}
  {J : 𝒮 (V.hom V') → JetSpace σ d ℂ_[p]} {f : MvPowerSeries σ ℂ_[p]}
  {T : σ → MvPowerSeries σ ℂ_[p]} {hT : ∀ i, MvPowerSeries.constantCoeff (T i) = 0} {scale : ℂ_[p]}

omit [PadicPlace p] in
/-- Changing the generator of a fractional principal ideal preserves its
multiple of any valuation-ring module. This includes the zero ideal. -/
theorem map_lsmul_eq_of_norm_eq {V : Type*} [AddCommGroup V] [Module ℂ_[p] V]
    (M : Submodule (valRingCp p) V) {a b : ℂ_[p]} (hab : ‖a‖ = ‖b‖) :
    M.map ((LinearMap.lsmul ℂ_[p] V a).restrictScalars (valRingCp p)) =
      M.map ((LinearMap.lsmul ℂ_[p] V b).restrictScalars (valRingCp p)) := by
  have leq (a b : ℂ_[p]) (h : ‖a‖ = ‖b‖) :
      M.map ((LinearMap.lsmul ℂ_[p] V a).restrictScalars (valRingCp p)) ≤
        M.map ((LinearMap.lsmul ℂ_[p] V b).restrictScalars (valRingCp p)) := by
    by_cases hb : b = 0
    · have ha : a = 0 := norm_eq_zero.mp (by simpa [hb] using h)
      simp [ha, hb]
    · let r : valRingCp p := ⟨a / b, by simp [mem_valRingCp, norm_div, h, hb]⟩
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨r • x, M.smul_mem r hx, ?_⟩
      change b • ((r : ℂ_[p]) • x) = a • x
      rw [smul_smul, show b * (r : ℂ_[p]) = a by dsimp [r]; field_simp]
  exact le_antisymm (leq a b hab) (leq b a hab.symm)

/-- Read the span of the original indicators in the given chart. -/
theorem IndicatorSectionReading.span_eq (S : IndicatorSectionReading V V' 𝔪 J f hT scale)
    (hJ : ∀ r v, J (r • v) = (ιₚ r : ℂ_[p]) • J v) :
    Submodule.span (valRingCp p) (Set.range fun y ↦ J (modDatum V V' 𝔪 (Pi.single y 1) Fock.vacVector)) =
      (jetFrameLattice (R := valRingCp p) d f hT).map ((LinearMap.lsmul ℂ_[p] _ scale).restrictScalars
        (valRingCp p)) := by
  rw [← map_lsmul_eq_of_norm_eq _ S.normalization]
  classical
  obtain ⟨π, hπ⟩ := S.j.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr S.injective)
  have proj (y) : π (modDatum V V' 𝔪 (Pi.single y 1) Fock.vacVector) = S.I y := by
    rw [← S.indicator]
    exact DFunLike.congr_fun hπ (S.I y)
  have vacuum : π (V.hom V').vacElem = ∑ y, S.I y := by
    rw [← sum_modDatum_vacVector_eq_vacElem V V' 𝔪, map_sum]
    exact Finset.sum_congr rfl fun y _ ↦ proj y
  let jets := fun t ↦ (ιₚ (S.c / S.δ) : ℂ_[p]) • jetFrameMap (R := S.R) d f hT
    (sectionExpansion S.G.L S.G.i S.G.tower (clearedWeightSection S.G.L S.G.weight S.u S.χₚ S.χ t))
  have physical (t) : J (modDatum V V' 𝔪 (Pi.single (S.label t) 1) Fock.vacVector) = jets t := by
    have eqn := modDatum_eq_generic_clearedWeightSection S.G.L S.G.weight S.u S.χₚ S.χ S.generic
      S.b S.weight V V' 𝔪 S.label π S.A S.c S.δ S.nonzero S.det S.η S.orthH
      (by simpa only [vacuum] using S.vacuum) S.character (by simpa only [proj] using S.eigen)
      S.distinct S.phase t
    rw [proj] at eqn
    rw [← S.indicator, eqn, map_smul, hJ, S.compare]
  obtain ⟨_, _, span⟩ := S.G.exactImage S.φ S.scalars S.degree S.wild S.tame S.u S.χₚ S.χ
    S.orth f hT (ιₚ (S.c / S.δ))
  change Submodule.span (valRingCp p) (Set.range jets) = _ at span
  have image : Set.range (fun y ↦ J (modDatum V V' 𝔪 (Pi.single y 1) Fock.vacVector)) = Set.range jets := by
    ext v
    constructor
    · rintro ⟨y, rfl⟩
      obtain ⟨t, rfl⟩ := S.label.surjective y
      exact ⟨t, (physical t).symm⟩
    · rintro ⟨t, rfl⟩
      exact ⟨S.label t, physical t⟩
  rwa [image]

end New.LevelPrimeJetImage
