import New.Derivatives.Sharpness.MarkedNormalizedCharacter
import New.Derivatives.Vacuum.MarkedKernelSectionTower
import New.Derivatives.Vacuum.GlobalCMModelToTheta

/-! # A normalized Cartier detector and its Raynaud radii on one integral section -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField New New.Raynaud MvPowerSeries
open PointFn CartierTorsionTower Tate.Evaluation
open scoped Classical

namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [IsTotallyReal k] {P : Parameters k}
  {s : ℕ} {L : IntermediateField ℚ ℂ} [NumberField L]

attribute [local instance] geometricChartAlgebra

/-- The detector descends to a nonzero section of the marked kernel over the original
valuation ring. Its centred coordinates evaluate the normalized character to a primitive root. -/
theorem IntegralCMStage.exists_normalizedCharacterAtSection (G : IntegralCMStage P s L)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    letI := G.action
    let R := embValRing (p := p)
    let D := valRingCp p
    let A := (Over.pullback (integralBase L.val.toRingHom p)).obj G.principal.group
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left, U)), IsEtaleChart A.hom U z →
      ∀ (Y : specOver R (MvPowerSeries ι R) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      let Sp i := formalOrderPullback hY D (p : 𝓞 (P.E s)) (MvPowerSeries.X i)
      ∃ (x : specOver R R ⟶ A) (F : MvPowerSeries ι D),
        let ξ i : ℂ_[p] := (ofSection (z i) _ (specOver.map (Algebra.ofId R D) ≫ x).left -
          ofSection (z i) _ (0 : specOver R D ⟶ A).left : D)
        x ≠ 0 ∧ (∀ a ∈ w.asIdeal, a • x = 0) ∧ constantCoeff F = 1 ∧ F.subst Sp = F ^ p ∧
          (∀ i, ‖ξ i‖ < 1) ∧ IsPrimitiveRoot (eval ξ (F.map (algebraMap D ℂ_[p]))) p := by
  let := G.action
  intro R D A w ι _ U z et Y hY Sp
  obtain ⟨B, j, grp, act, Ψ, T, t, f, ker, _, square, root, allCharts⟩ :=
    G.normalizedDivisionTowerAtMark p τ
  let := grp
  let := act
  obtain ⟨g, first, F, read, point, one, power, _, _, value, small⟩ :=
    (allCharts ι U z et Y hY).characterInputs root
  let inc := Algebra.ofId R D
  let f₀ : B →ₐ[R] R := {
    toRingHom := f.toRingHom.codRestrict _ (fun a ↦ by
      change ‖ιₚ (f a)‖ ≤ 1
      rw [← read a]
      exact (g a).property)
    commutes' a := Subtype.ext (f.commutes a) }
  let x := specOver.map f₀ ≫ j
  have base : inc.comp f₀ = g := AlgHom.ext fun a ↦ Subtype.ext (read a).symm
  have basePoint : specOver.map inc ≫ x = specOver.map g ≫ j := by
    rw [← base, ← specOver.map_comp, Category.assoc]
  have columns (i : ι) := first_eq_centredReading hY first g point i
  rw [← basePoint] at columns
  have coords : (fun i ↦ (first (MvPowerSeries.X i) : ℂ_[p])) =
      fun i ↦ ((ofSection (z i) _ (specOver.map inc ≫ x).left -
        ofSection (z i) _ (0 : specOver R D ⟶ A).left : D) : ℂ_[p]) :=
    funext fun i ↦ congrArg Subtype.val (columns i)
  rw [coords] at value
  have generic : specOver.map f ≫ j = specOver.map (Algebra.ofId R ℂ) ≫ x := by
    rw [show f = (Algebra.ofId R ℂ).comp f₀ from AlgHom.ext fun _ ↦ rfl,
      ← specOver.map_comp, Category.assoc]
  refine ⟨x, F, ?_, ?_, one, power, fun i ↦ (congrArg norm (congrFun coords i)).symm.trans_lt (small i), ?_⟩
  · intro zero
    apply root.ne_one (Fact.out : p.Prime).one_lt
    have evaluated := T.read 1 (f.comp t)
    rwa [← specOver.map_comp, Category.assoc, square, generic, zero, comp_zero, Ψ.map_zero_eq_one] at evaluated
  · exact fun a ha ↦ (Submodule.mem_torsionBySet_iff _ _).mp ((ker.2.2.2.2.1 x).mp ⟨_, rfl⟩) ⟨a, ha⟩
  · rw [value]
    exact root.map_of_injective ιₚ.injective

/-- At a prime of the chosen overfield stage, the first tuple of the Raynaud division
tower is the detector of a normalized Cartier character in those very parameters. -/
theorem canonicalCMStageOver_normalizedDetectorRadii (P : Parameters k) (s : ℕ)
    (M : IntermediateField ℚ ℂ) [NumberField M] (le : canonicalCMStageField P s ≤ M)
    (p : ℕ) [Fact p.Prime] [PadicPlace p] (τ : P.Φ s) :
    let G := (canonicalCMStageOver P s M le).toIntegralCMStage P s
    letI := G.action
    let R := embValRing (p := p)
    let D := valRingCp p
    let A := (Over.pullback (integralBase M.val.toRingHom p)).obj G.principal.group
    let w := placeOfEmb (ιₚ.comp (Φ τ))
    ∀ (ι : Type) [Fintype ι] (U : A.left.Opens) (z : ι → Γ(A.left, U)), IsEtaleChart A.hom U z →
      ∀ (Y : specOver R (MvPowerSeries ι R) ⟶ A) (hY : IsFormalScalarChart (O := 𝓞 (P.E s)) z Y),
      let S (a : 𝓞 (P.E s)) i := formalOrderPullback hY D a (MvPowerSeries.X i)
      ∃ (r : ℕ+) (H : Fin r → MvPowerSeries ι D) (x : specOver R R ⟶ A)
        (F : MvPowerSeries ι D) (y : ℕ → ι → ℂ_[p]),
        Fintype.card (𝓞 (P.E s) ⧸ w.asIdeal) = p ^ (r : ℕ) ∧
        x ≠ 0 ∧ (∀ a ∈ w.asIdeal, a • x = 0) ∧ constantCoeff F = 1 ∧ F.subst (S p) = F ^ p ∧
        IsPrimitiveRoot (eval (y 1) (F.map (algebraMap D ℂ_[p]))) p ∧
        (∀ i, y 1 i = ((ofSection (z i) _ (specOver.map (Algebra.ofId R D) ≫ x).left -
          ofSection (z i) _ (0 : specOver R D ⟶ A).left : D) : ℂ_[p])) ∧
        (∀ n i, ‖y n i‖ < 1) ∧ y 0 = 0 ∧
        (∀ n i, eval (y (n+1)) ((S p i).map (valRingCp p).subtype) = y n i) ∧
        (∀ a ∈ w.asIdeal, ∀ i, eval (y 1) ((S a i).map (valRingCp p).subtype) = 0) ∧
        ∀ i : Fin r, ‖eval (y 1) ((H i).map (valRingCp p).subtype)‖ =
          (p : ℝ) ^ (-(CarryWeight.radius p r (fun n ↦
            ((Finset.univ.filter fun l : P.Φ s ↦ ∀ a : 𝓞 (P.E s),
              reducedCMEmbedding p (Φ l) a = reducedCMEmbedding p (Φ τ) a ^ p ^ (n % (r : ℕ))).card : ℚ) /
              (w.asIdeal.ramificationIdx ℤ : ℚ)) i.val : ℝ)) := by
  intro G
  let := G.action
  intro R D A w ι _ U z et Y hY S
  obtain ⟨_, _, _, _, r, _, _, _, _, H, _, _, _, _, size, sections⟩ :=
    G.divisionRadiiAtKernelSections p τ ι U z et Y hY
  obtain ⟨x, F, nz, ann, one, power, _, root⟩ :=
    G.exists_normalizedCharacterAtSection p τ ι U z et Y hY
  obtain ⟨y, small, zero, coords, law, kill, radii⟩ := sections x ann nz
  exact ⟨r, H, x, F, y, size, nz, ann, one, power, (funext coords) ▸ root,
    coords, small, zero, law, kill, radii⟩

end ERH.VacuumDescent.CubicalFibreModel
