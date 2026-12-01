import New.Derivatives.Vacuum.MarkedFormalDivisionTower

/-!
# The normalized integral character of the stage, on the chart of its division tower

Node H1.C4 on the actual character (task E-H1-CHAR; receiver erh-17, carbon-10 / carbon-9;
contract fixed by erh-17 on thread 1648, 14:09Z, 27 November 2026).

The valuation of the logarithmic differential of a formal character (equation (5) of H.1 §3) is
proved for an abstract integral series `χ` with

* `hχ0 : constantCoeff χ = 1`,
* `hχp : χ.subst Sp = χ ^ p` (`Sp` the series of multiplication by `p`),
* `hχξ : eval ξ χ = ζp` at a kernel point `ξ`, with `ζp ≠ 1`, `ζp ^ p = 1`

(`Tate.CpCharacterValuation.norm_dlog_character_of_eigenbasis_Cp`, called by
`ERH.GeometricSuppliers.norm_dlog_character_pairing_of_eigenbasis_Cp`). On the integral CM stage
the division tower at a mark (`IntegralCMStage.divisionTowerAtMark`, `HasEvaluatedDivisionTower`)
carries the Cartier series `F` through `RepresentsCharacterSeries`, its primitive value, the
division equations and the first reading `v 1 = fun i ↦ first (X i)` at the geometric detector.
This file adds, FOR THAT SAME `F` AND THAT SAME TOWER, the two laws that make `F` a character.
No witness is replaced: `g`, `first`, `F`, `v` are those of the given tower.

* `New.Raynaud.CartierTorsionTower.RepresentsCharacterSeries.eq_of_represents`: a formal point
  has at most one representing series (mixed jets).
* `New.Raynaud.formalOrderPullback_eq_subst`: the pull-back by an order element is the
  substitution of its values on the variables.
* `HasNormalizedDivisionTower`: `HasEvaluatedDivisionTower` with the two further clauses
  `constantCoeff F = 1` and `F.subst Sp = F ^ p`.
* `HasEvaluatedDivisionTower.normalized`: every evaluated division tower is normalized.
* `HasNormalizedDivisionTower.characterInputs`: the consumer's hypotheses `hχ0`, `hχp`, `hζp1`,
  `hζpp`, `hχξ` at the detector `ξ = fun i ↦ first (X i)`, with `ζp = ιₚ (f (t (T.character 1)))`.
* `first_eq_centredReading`: the first level `first (X i)` of the tower is the centred reading of
  the detector `specOver.map g ≫ j` in the chart functions `z i` (the form used by
  `IntegralCMStage.divisionRadiiAtKernelSections` for the tower above a kernel section).
* `IntegralCMStage.normalizedDivisionTowerAtMark`: `IntegralCMStage.divisionTowerAtMark` with
  the normalized tower on every chart (same kernel, columns, tower `T`, `t`, `f`).
-/

noncomputable section

open CategoryTheory AlgebraicGeometry CommRingCat NumberField New New.Space MvPowerSeries

namespace New.Raynaud

namespace CartierTorsionTower

variable {K : Type} [Field K] {O : ValuationSubring K} {S : Type} [CommRing S]
    {A : Over (Spec (CommRingCat.of O))} [AddObj A] [ModuleObj S A]
    {p : ℕ} {Ψ : AddChar (specOver O K ⟶ A) K} (T : CartierTorsionTower (S := S) O A p Ψ)
    {D ι : Type} [CommRing D] [Algebra O D]

/-- A formal point has at most one representing character series: two of them have the same
mixed jets. -/
theorem RepresentsCharacterSeries.eq_of_represents [IsAdicComplete (Ideal.span {(p : D)}) D]
    {Y : specOver O (MvPowerSeries ι D) ⟶ A} {F G : MvPowerSeries ι D}
    (hF : T.RepresentsCharacterSeries Y F) (hG : T.RepresentsCharacterSeries Y G) : F = G := by
  have h : ∀ n, Ideal.Quotient.mk (jetIdeal (ι := ι) (Ideal.span {(p : D)}) n) F =
      Ideal.Quotient.mk (jetIdeal (ι := ι) (Ideal.span {(p : D)}) n) G := fun n ↦ by
    let π := Ideal.Quotient.mkₐ O (jetIdeal (ι := ι) (Ideal.span {(p : D)}) n)
    have hπ : ∃ m : ℕ, jetIdeal (Ideal.span {(p : D)}) m ≤ RingHom.ker π.toRingHom :=
      ⟨n, fun _ hx ↦ Ideal.Quotient.eq_zero_iff_mem.mpr hx⟩
    exact (hF _ π hπ).choose_spec.trans (hG _ π hπ).choose_spec.symm
  exact (existsUnique_series_of_mixedJets (Ideal.span {(p : D)})
    (fun n ↦ Ideal.Quotient.mk (jetIdeal (ι := ι) (Ideal.span {(p : D)}) n) G)
    (fun {_ _} _ ↦ rfl)).unique h (fun _ ↦ rfl)

end CartierTorsionTower

section Chart

variable {R S ι : Type} [CommRing R] [IsLocalRing R] [CommRing S] [Fintype ι]
    {A : Over (Spec (CommRingCat.of R))} [AddObj A] [ModuleObj S A]
    {U : A.left.Opens} {z : ι → Γ(A.left,U)} {Y : specOver R (MvPowerSeries ι R) ⟶ A}
    (hY : IsFormalScalarChart (O := S) z Y) (D : Type) [CommRing D] [Algebra R D]

omit [IsLocalRing R] [Fintype ι] in
/-- The pull-back by an order element is the substitution of its values on the variables. -/
theorem formalOrderPullback_eq_subst (a : S) (G : MvPowerSeries ι D) :
    formalOrderPullback hY D a G = G.subst fun i ↦ formalOrderPullback hY D a (X i) := by
  have h : (fun i ↦ formalOrderPullback hY D a (X i)) =
      fun i ↦ (parameterValue z (a • Y) i).map (algebraMap R D) :=
    funext (formalOrderPullback_X hY D a)
  rw [h]
  change substAlgHom ((hY.2.2.2 a).choose.map (algebraMap R D)) G = _
  rw [substAlgHom_apply]

end Chart

end New.Raynaud

namespace ERH.VacuumDescent.CubicalFibreModel

open New.Raynaud New.Raynaud.CartierTorsionTower New.PointFn

variable {p : ℕ} [Fact p.Prime] [PadicPlace p]

local notation "𝒱" => (embValRing (p := p))
local notation "𝒟" => valRingCp p

private theorem adicComplete_valRingCp (p : ℕ) [Fact p.Prime] :
    IsAdicComplete (Ideal.span {(p : valRingCp p)}) (valRingCp p) := by
  let : ThePrime p := ⟨⟩
  exact New.instIsAdicCompleteOCSpanSingletonSetCast

section Marked

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k} {s : ℕ}
    {A : Over (Spec (CommRingCat.of (embValRing (p := p))))} [IsAbelianScheme A]
    [ModuleObj (𝓞 (P.E s)) A]
    {Ψ : AddChar (specOver (embValRing (p := p)) ℂ ⟶ A) ℂ}
    {T : CartierTorsionTower (S := 𝓞 (P.E s)) (embValRing (p := p)) A p Ψ}
    {B : CommAlgCat (embValRing (p := p))} {j : specOver (embValRing (p := p)) B ⟶ A}
    {t : T.ring 1 →ₐ[(embValRing (p := p))] B}
    {f : B →ₐ[(embValRing (p := p))] ℂ} {ι : Type} [Fintype ι]
    {U : A.left.Opens} {z : ι → Γ(A.left,U)}
    {Y : specOver (embValRing (p := p)) (MvPowerSeries ι (embValRing (p := p))) ⟶ A}

attribute [local instance] geometricChartAlgebra

/-- `HasEvaluatedDivisionTower` together with the two laws of a formal character for its Cartier
series: constant term `1`, and `F ∘ [p] = F ^ p` for the series `Sp` of multiplication by `p` on
the chart. The witnesses are in the same order as in `HasEvaluatedDivisionTower`. -/
def HasNormalizedDivisionTower (T : CartierTorsionTower (S := 𝓞 (P.E s)) 𝒱 A p Ψ)
    (t : T.ring 1 →ₐ[𝒱] B) (j : specOver 𝒱 B ⟶ A) (f : B →ₐ[𝒱] ℂ)
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y) : Prop :=
  let c := chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι)
  let Sp : ι → MvPowerSeries ι 𝒟 := fun i ↦
    (formalOrderPullback hY 𝒟 (p : 𝓞 (P.E s))) (MvPowerSeries.X i)
  ∃ (g : B →ₐ[𝒱] 𝒟) (first : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟)
    (F : MvPowerSeries ι 𝒟) (v : ℕ → ι → ℂ_[p]),
    (∀ a, (g a : ℂ_[p]) = ιₚ (f a)) ∧
    specOver.map ((first.restrictScalars 𝒱).comp c) ≫ Y = specOver.map g ≫ j ∧
    T.RepresentsCharacterSeries (specOver.map c ≫ Y) F ∧
    MvPowerSeries.constantCoeff F = 1 ∧ F.subst Sp = F ^ p ∧
    Tate.Evaluation.eval (v 1) (F.map (valRingCp p).subtype) = ιₚ (f (t (T.character 1))) ∧
    (∀ m i, ‖v m i‖ < 1) ∧ v 0 = 0 ∧ v 1 = (fun i ↦ (first (MvPowerSeries.X i) : ℂ_[p])) ∧
    ∀ m i, Tate.Evaluation.eval (v (m+1)) ((Sp i).map (valRingCp p).subtype) = v m i

/-- **The Cartier series of an evaluated division tower is a normalized character**, for the
same witnesses: the constant term is `1` (uniqueness of the representing series) and
`F.subst Sp = F ^ p` (`character_formalOrderPullback_nat`). -/
theorem HasEvaluatedDivisionTower.normalized {d : ℕ}
    (dim : SmoothOfRelativeDimension d A.hom)
    {hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y}
    (h : HasEvaluatedDivisionTower T t j f hY) : HasNormalizedDivisionTower T t j f hY := by
  obtain ⟨g, first, F, v, hg, point, series, value, small, zero, one, law⟩ := h
  have complete := adicComplete_valRingCp p
  obtain ⟨F₁, ⟨c1, s1⟩, -⟩ :=
    T.existsUnique_characterSeries_on_chart (D := valRingCp p) dim Y hY.2.1
  have hF : F = F₁ := series.eq_of_represents T s1
  have hpow := character_formalOrderPullback_nat hY p T series p (Fact.out : p.Prime).pos
  refine ⟨g, first, F, v, hg, point, series, hF ▸ c1, ?_, value, small, zero, one, law⟩
  rw [← formalOrderPullback_eq_subst hY (valRingCp p) (p : 𝓞 (P.E s)) F]
  exact hpow

omit [Fintype ι] in
/-- **The character inputs of equation (5) at the geometric detector**, in the form of their
consumer (`hχ0`, `hχp`, `hζp1`, `hζpp`, `hχξ` of `norm_dlog_character_pairing_of_eigenbasis_Cp`):
the kernel point is `ξ = fun i ↦ first (X i)`, the first level of the tower, and the root of
unity is `ζp = ιₚ (f (t (T.character 1)))`. The detector identities are kept. -/
theorem HasNormalizedDivisionTower.characterInputs
    {hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y}
    (h : HasNormalizedDivisionTower T t j f hY)
    (root : IsPrimitiveRoot (f (t (T.character 1))) p) :
    let c := chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι)
    let Sp : ι → MvPowerSeries ι 𝒟 := fun i ↦
      (formalOrderPullback hY 𝒟 (p : 𝓞 (P.E s))) (MvPowerSeries.X i)
    ∃ (g : B →ₐ[𝒱] 𝒟) (first : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) (χ : MvPowerSeries ι 𝒟),
      (∀ a, (g a : ℂ_[p]) = ιₚ (f a)) ∧
      specOver.map ((first.restrictScalars 𝒱).comp c) ≫ Y = specOver.map g ≫ j ∧
      MvPowerSeries.constantCoeff χ = 1 ∧ χ.subst Sp = χ ^ p ∧
      ιₚ (f (t (T.character 1))) ≠ 1 ∧ ιₚ (f (t (T.character 1))) ^ p = 1 ∧
      Tate.Evaluation.eval (fun i ↦ (first (MvPowerSeries.X i) : ℂ_[p]))
        (MvPowerSeries.map (algebraMap (valRingCp p) ℂ_[p]) χ) = ιₚ (f (t (T.character 1))) ∧
      (∀ i, ‖(first (MvPowerSeries.X i) : ℂ_[p])‖ < 1) := by
  obtain ⟨g, first, F, v, hg, point, -, h0, hp, value, small, -, one, -⟩ := h
  refine ⟨g, first, F, hg, point, h0, hp, fun e ↦ ?_, ?_, ?_, fun i ↦ ?_⟩
  · exact root.ne_one (Fact.out : p.Prime).one_lt (ιₚ.injective (e.trans (map_one ιₚ).symm))
  · rw [← map_pow, root.pow_eq_one, map_one]
  · rw [← one]
    exact value
  · have := small 1 i
    rwa [one] at this

omit [Fintype ι] in
/-- **The first level of the tower is the centred reading of the geometric detector**: if the
point of the chart read by `first` is the kernel point `specOver.map g ≫ j`, then
`first (X i)` is the value of the chart function `z i` at that point minus its value at the
origin — the form in which `IntegralCMStage.divisionRadiiAtKernelSections` states the first level
of the tower above a prescribed kernel section. -/
theorem first_eq_centredReading
    (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y)
    (first : MvPowerSeries ι 𝒟 →ₐ[𝒟] 𝒟) (g : B →ₐ[𝒱] 𝒟)
    (point : specOver.map ((first.restrictScalars 𝒱).comp
      (chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι))) ≫ Y = specOver.map g ≫ j) (i : ι) :
    first (MvPowerSeries.X i) =
      ofSection (z i) _ (specOver.map g ≫ j).left -
        ofSection (z i) _ (0 : specOver 𝒱 𝒟 ⟶ A).left := by
  let inc := Algebra.ofId 𝒱 𝒟
  let q := (first.restrictScalars 𝒱).comp (chartCoefficientMap (O := 𝒱) (D := 𝒟) (ι := ι))
  have land : LandsIn (0 : specOver 𝒱 𝒱 ⟶ A).left U := by rw [← hY.2.1]; exact hY.1.comp _
  have orig := isRegularOn_ofSection (z i) (CommRingCat.ofHom inc.toRingHom)
    (0 : specOver 𝒱 𝒱 ⟶ A).left land
  change ofSection (z i) _ (specOver.map inc ≫ (0 : specOver 𝒱 𝒱 ⟶ A)).left = _ at orig
  rw [comp_zero] at orig
  have co := scalar_parameters_pull hY q (1 : 𝓞 (P.E s)) i
  rw [one_smul, hY.2.2.1, one_smul, point] at co
  have hq : q (MvPowerSeries.X i) = first (MvPowerSeries.X i) := by
    change first ((MvPowerSeries.X i).map (algebraMap 𝒱 𝒟)) = _
    rw [MvPowerSeries.map_X]
  rw [← hq]
  exact co.trans (congrArg (_ - ·) orig.symm)

end Marked

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L]

open scoped Classical in
/-- **The division tower at a CM mark with its normalized character.** The statement of
`IntegralCMStage.divisionTowerAtMark` (`HasDivisionTowerAtMark`) with `HasEvaluatedDivisionTower`
replaced by `HasNormalizedDivisionTower` on every chart; the prime kernel, the quotient-dual
columns, the tower `T`, `t`, `f` and the primitive root are the same. -/
theorem IntegralCMStage.normalizedDivisionTowerAtMark (G : IntegralCMStage P s L)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : InfinitePlace (P.E s)) :
    letI := G.action
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let R := embValRing (p := p)
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A) (_ : AddObj (specOver R B))
      (_ : ModuleObj (𝓞 (P.E s) ⧸ w.asIdeal) (specOver R B))
      (Ψ : AddChar (specOver R ℂ ⟶ A) ℂ) (T : CartierTorsionTower (S := 𝓞 (P.E s)) R A p Ψ)
      (t : T.ring 1 →ₐ[R] B) (f : B →ₐ[R] ℂ),
      IsRaynaudPrimeKernel A w p (cmPrimeResidue p (Φ τ)) B j ∧ HasMarkedPrimeKernelColumns w j ∧
      specOver.map t ≫ T.inclusion 1 = j ∧ IsPrimitiveRoot (f (t (T.character 1))) p ∧
      ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left,U)), IsEtaleChart A.hom U z →
        ∀ (Y : specOver R (MvPowerSeries ι R) ⟶ A)
          (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
          HasNormalizedDivisionTower T t j f hY := by
  let := G.action
  obtain ⟨B, j, grp, act, Ψ, T, t, f, kernel, columns, square, root, hcov⟩ :=
    G.divisionTowerAtMark p τ
  have dim := (smoothOfRelativeDimension_isStableUnderBaseChange _).of_isPullback
    (.of_hasPullback G.principal.group.hom (integralBase L.val.toRingHom p)) G.relativeDimension
  exact ⟨B, j, grp, act, Ψ, T, t, f, kernel, columns, square, root,
    fun ι _ U z et Y hY ↦ (hcov ι U z et Y hY).normalized dim⟩

end ERH.VacuumDescent.CubicalFibreModel
