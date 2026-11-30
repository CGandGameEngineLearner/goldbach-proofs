import New.Derivatives.Sharpness.OriginalIndicatorSection
import New.Derivatives.Sharpness.PhysicalLevelJetImage

/-!
# One-copy marked jets of the original residue indicators

Both realizations of a weight section are read at the same profile. The
generic deck action identifies the cleared integral section of each original
indicator, and the special-fibre comparison gives its exact jet image.
-/

noncomputable section

namespace New.LevelPrimeJetImage

open NumberField Space Module JetModuleCriterion AlgebraicGeometry
open IsLocalRing (ResidueField)

variable {E : Type} [Field E] [CMType E] [WeilData E] (𝔪 : Modulus E)

abbrev rankOneModel := (stdSpace E Unit).hom (stdSpace E Unit)

def levelIndicator (t : Matrix Unit Unit 𝔪.ResidueRing) : 𝒮 (rankOneModel (E := E)) :=
  modDatum (stdSpace E Unit) (stdSpace E Unit) 𝔪 (Pi.single t 1) Fock.vacVector

def levelIndicatorSpan := Submodule.span ℂ (Set.range (levelIndicator 𝔪))

/-- Linear projection used only to apply the generic Fourier comparison on
the finite space of level vectors. It fixes every original indicator. -/
def levelProjection : 𝒮 (rankOneModel (E := E)) →ₗ[ℂ] levelIndicatorSpan 𝔪 :=
  (levelIndicatorSpan 𝔪).projectionOnto _ (levelIndicatorSpan 𝔪).exists_isCompl.choose_spec

theorem levelProjection_indicator (t : Matrix Unit Unit 𝔪.ResidueRing) :
    ((levelProjection 𝔪 (levelIndicator 𝔪 t) : levelIndicatorSpan 𝔪) :
      𝒮 (rankOneModel (E := E))) = levelIndicator 𝔪 t := by
  let w : levelIndicatorSpan 𝔪 := ⟨_, Submodule.subset_span ⟨t, rfl⟩⟩
  exact congrArg Subtype.val (Submodule.projectionOnto_apply_left
    (levelIndicatorSpan 𝔪).exists_isCompl.choose_spec w)

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

/-- Read an actual one-copy Weil vector, with the primitive scalar and the
per-place marked source coordinates, in the chosen completion. -/
def markedOneJet (D : ℕ) (a : ℂ) (marks : InfinitePlace E → ℂ)
    (v : 𝒮 (rankOneModel (E := E))) : JetSpace (InfinitePlace E) D ℂ_[p] :=
  jetTrunc D (MvPowerSeries.rename (fun x : InfinitePlace E × Unit × Unit ↦ x.1)
    ((a • (rankOneModel (E := E)).jetSeriesPi marks v).map ιₚ))

theorem markedOneJet_smul (D : ℕ) (a : ℂ) (marks : InfinitePlace E → ℂ)
    (c : ℂ) (v : 𝒮 (rankOneModel (E := E))) :
    markedOneJet (p := p) D a marks (c • v) = ιₚ c • markedOneJet D a marks v := by
  have scalar (F : MvPowerSeries (InfinitePlace E × Unit × Unit) ℂ) :
      (c • F).map ιₚ = (ιₚ c : ℂ_[p]) • F.map ιₚ := by
    ext z
    simp [MvPowerSeries.coeff_map]
  unfold markedOneJet
  rw [(rankOneModel.jetSeriesPi marks).map_smul, smul_comm a c, scalar,
    AlgHom.map_smul_of_tower, LinearMap.map_smul]


local instance coeffAlgebra (O : Subring ℂ) : Algebra O ℂ_[p] :=
  (ιₚ.comp O.subtype).toAlgebra

/-- Geometric and analytic data at one split level reading. The generic
realization maps into the space spanned by the actual residue vectors. Its
Taylor comparison on integral sections uses the source scalar and profile in
the type. The determinant normalization is the same one used for clearing. -/
structure MarkedLevelSections (p : ℕ) [Fact p.Prime] [PadicPlace p] (D : ℕ)
    (a δ : ℂ) (marks : InfinitePlace E → ℂ) where
  O : Subring ℂ
  [localRing : IsLocalRing O]
  [resChar : CharP (ResidueField O) p]
  integral : ∀ r : O, ‖(ιₚ (r : ℂ) : ℂ_[p])‖ ≤ 1
  P : Type
  C : Type
  B : Type
  Ξₚ : Type
  Ξ : Type
  H : Type
  [pg : CommGroup P]
  [cg : CommGroup C]
  [hg : CommGroup H]
  [pf : Fintype P]
  [cf : Fintype C]
  [bf : Fintype B]
  [hf : Fintype H]
  [xf : Fintype Ξ]
  [xp : Nonempty Ξₚ]
  [dc : DecidableEq C]
  [db : DecidableEq B]
  n : ℕ
  degree : 3*D ≤ n
  chart : LevelSectionChart O (InfinitePlace E) P C B n D
  wild : ∀ x : P, ∃ m : ℕ, x^(p^m) = 1
  tame : ¬ p ∣ Fintype.card C
  u : Oˣ
  χₚ : Ξₚ → P →* Oˣ
  χ : Ξ → C →* Oˣ
  orth : ∀ x y : C, ∑ ξ : Ξ, (χ ξ x : O) * (((χ ξ y)⁻¹ : Oˣ) : O) =
    if x = y then (Fintype.card C : O) else 0
  label : ((Ξₚ × Ξ) × B) ≃ Matrix Unit Unit 𝔪.ResidueRing
  c : ℂ
  nonzero : c ≠ 0
  determinant : δ = algebraMap O ℂ (u : O) * Fintype.card (P × C)
  generic : chart.L.H0 O →ₛₗ[algebraMap O ℂ] levelIndicatorSpan 𝔪
  basis : Basis ((P × C) × B) ℂ (levelIndicatorSpan 𝔪)
  weight : ∀ w, generic (chart.weight w) = basis w
  action : (P × C) × H →* Module.End ℂ (levelIndicatorSpan 𝔪)
  η : B → H →* ℂˣ
  orthH : ∀ i j : B, ∑ h : H, (((η i h)⁻¹ : ℂˣ) : ℂ) * (η j h : ℂ) =
    if i = j then (Fintype.card H : ℂ) else 0
  vacuum : ∀ x h, action (x,h) (levelProjection 𝔪 (rankOneModel (E := E)).vacElem) =
    c • ∑ z : B, (η z h : ℂ) • basis (x,z)
  character : Matrix Unit Unit 𝔪.ResidueRing → ((P × C) × H →* ℂˣ)
  eigen : ∀ t y, action y (levelProjection 𝔪 (levelIndicator 𝔪 t)) =
    (character t y : ℂ) • levelProjection 𝔪 (levelIndicator 𝔪 t)
  distinct : Function.Injective character
  phase : ∀ t (y : (P × C) × H),
    character (label t) y = splitWeightCharacter χₚ χ t.1 y.1 * η t.2 y.2
  frame : MvPowerSeries (InfinitePlace E) (valRingCp p)
  coord : InfinitePlace E → MvPowerSeries (InfinitePlace E) (valRingCp p)
  frameUnit : IsUnit (MvPowerSeries.constantCoeff frame)
  coordZero : ∀ z, MvPowerSeries.constantCoeff (coord z) = 0
  jacobian : IsUnit (Matrix.of fun i j ↦ MvPowerSeries.coeff (Finsupp.single j 1) (coord i)).det
  compare : ∀ v : chart.L.H0 O, markedOneJet (p := p) D a marks (generic v).val =
    jetFrameMap (R := O) D (frame.map (valRingCp p).subtype)
      (T := fun z ↦ (coord z).map (valRingCp p).subtype)
      (fun z ↦ by simp [coordZero]) (sectionExpansion chart.L chart.i chart.tower v)

attribute [instance] MarkedLevelSections.localRing MarkedLevelSections.resChar
  MarkedLevelSections.pg MarkedLevelSections.cg MarkedLevelSections.hg
  MarkedLevelSections.pf MarkedLevelSections.cf MarkedLevelSections.bf MarkedLevelSections.hf
  MarkedLevelSections.xf MarkedLevelSections.xp MarkedLevelSections.dc MarkedLevelSections.db

variable {𝔪} {D : ℕ} {a δ : ℂ} {marks : InfinitePlace E → ℂ}

/-- Exact image of the original one-copy marked jets, including the content scalar. -/
theorem MarkedLevelSections.exactSpan (G : MarkedLevelSections 𝔪 p D a δ marks) :
    Submodule.span (valRingCp p) (Set.range fun y ↦
      markedOneJet D a marks (levelIndicator 𝔪 y)) =
    Submodule.map ((LinearMap.lsmul ℂ_[p] _ (ιₚ (G.c / δ))).restrictScalars (valRingCp p))
      (jetFrameLattice (R := valRingCp p) D (G.frame.map (valRingCp p).subtype)
        (T := fun z ↦ (G.coord z).map (valRingCp p).subtype) (fun z ↦ by simp [G.coordZero])) := by
  classical
  let φ : G.O →+* valRingCp p := (ιₚ.comp G.O.subtype).codRestrict _ G.integral
  let f := G.frame.map (valRingCp p).subtype
  let T := fun z ↦ (G.coord z).map (valRingCp p).subtype
  have hT : ∀ z, MvPowerSeries.constantCoeff (T z) = 0 := fun z ↦ by simp [T, G.coordZero]
  let V := stdSpace E Unit
  let scale : ℂ_[p] := ιₚ (G.c / δ)
  let read := (jetFrameMap (R := G.O) D f hT).comp (sectionExpansion G.chart.L G.chart.i G.chart.tower)
  let J := fun t ↦ scale • read (clearedWeightSection G.chart.L G.chart.weight G.u G.χₚ G.χ t)
  have actual (t) : markedOneJet (p := p) D a marks (levelIndicator 𝔪 (G.label t)) = J t := by
    let w := clearedWeightSection G.chart.L G.chart.weight G.u G.χₚ G.χ t
    have eqn := modDatum_eq_generic_clearedWeightSection G.chart.L G.chart.weight G.u G.χₚ G.χ
      G.generic G.basis G.weight V V 𝔪 G.label (levelProjection 𝔪) G.action
      G.c δ G.nonzero G.determinant G.η G.orthH G.vacuum G.character G.eigen G.distinct G.phase t
    have hw := congrArg Subtype.val eqn
    change (levelProjection 𝔪 (levelIndicator 𝔪 (G.label t))).val = (G.c / δ) • (G.generic w).val at hw
    rw [levelProjection_indicator] at hw
    rw [hw, markedOneJet_smul, G.compare]
    rfl
  obtain ⟨_, _, span⟩ := G.chart.exactImage φ (fun _ ↦ rfl) G.degree G.wild G.tame
    G.u G.χₚ G.χ G.orth f hT scale
  change Submodule.span (valRingCp p) (Set.range J) = _ at span
  have rangeEq : Set.range J = Set.range (fun y ↦ markedOneJet (p := p) D a marks (levelIndicator 𝔪 y)) := by
    ext v
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨_, actual t⟩
    · rintro ⟨y, rfl⟩
      obtain ⟨t, rfl⟩ := G.label.surjective y
      exact ⟨t, (actual t).symm⟩
  rw [rangeEq] at span
  exact span

/-- The single-copy hypothesis of the twelve-copy theorem. A local change of
the primitive generator by an element of norm at most one preserves the lower
inclusion. -/
theorem MarkedLevelSections.monomial_mem (G : MarkedLevelSections 𝔪 p D a δ marks)
    (c_v : ℂ_[p]) (hc : ‖c_v‖ ≤ ‖(ιₚ G.c : ℂ_[p])‖) (α : JetIdx (InfinitePlace E) D) :
    (c_v / ιₚ δ) • jetTrunc D (MvPowerSeries.monomial α.1 (1 : ℂ_[p])) ∈
      Submodule.span (valRingCp p) (Set.range fun y ↦
        markedOneJet D a marks (levelIndicator 𝔪 y)) := by
  classical
  let f := G.frame.map (valRingCp p).subtype
  let T := fun z ↦ (G.coord z).map (valRingCp p).subtype
  have hT : ∀ z, MvPowerSeries.constantCoeff (T z) = 0 := fun z ↦ by simp [T, G.coordZero]
  let scale : ℂ_[p] := ιₚ (G.c / δ)
  have span := G.exactSpan
  let m := MvPowerSeries.monomial α.1 (1 : ℂ_[p])
  have hm : jetTrunc D m ∈ jetFrameLattice (R := valRingCp p) D f hT := by
    simpa only [MvPowerSeries.map_monomial, map_one, m] using
      jetTrunc_integral_mem_jetFrameLattice_of_truncUnit (R := valRingCp p) D (f := f) (T := T) hT G.frameUnit
        (fun _ _ ↦ MvPowerSeries.coeff_map ..) G.coordZero
        (fun _ _ _ ↦ MvPowerSeries.coeff_map ..) G.jacobian (MvPowerSeries.monomial α.1 1)
  have incl : scale • jetTrunc D m ∈ Submodule.span (valRingCp p)
      (Set.range fun y ↦ markedOneJet (p := p) D a marks (levelIndicator 𝔪 y)) :=
    span.ge ⟨_, hm, rfl⟩
  have hc' : (ιₚ G.c : ℂ_[p]) ≠ 0 := (map_ne_zero ιₚ).2 G.nonzero
  let r : valRingCp p := ⟨c_v / ιₚ G.c, by simpa only [mem_valRingCp, norm_div, div_le_one₀ (norm_pos_iff.mpr hc')] using hc⟩
  have hr : (r : ℂ_[p]) * scale = c_v / ιₚ δ := by
    change c_v / ιₚ G.c * ιₚ (G.c / δ) = _
    rw [map_div₀]
    field_simp
  rw [← hr, ← smul_smul]
  exact Submodule.smul_mem _ r incl

end New.LevelPrimeJetImage
