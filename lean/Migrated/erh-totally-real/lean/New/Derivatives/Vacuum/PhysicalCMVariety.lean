import New.Derivatives.Vacuum.HalfIdealAbelianVariety
import New.Derivatives.Vacuum.CubicalFibreUniformisationIso
import New.Derivatives.Vacuum.CubicalFibreUniformisationLinear
import New.Derivatives.Vacuum.AlgebraicThetaPowers

/-!
# The physical CM abelian variety over `ℂ`, as a named object

`New.Parameters.exists_halfIdeal_abelianVariety` proves that the complex torus of the half-ideal
lattice of `P.E s` is the complex torus of a projective abelian variety with an action of the
integers of `P.E s`. This file fixes one such variety, so that the arithmetic descent and the
integral model can be stated on it:

* `New.Parameters.cmVariety P s`: the abelian scheme over `ℂ`, with its instances
  `IsAbelianScheme` and `ModuleObj (𝓞 (P.E s))`;
* `New.Parameters.cmVarietyBundle P s`: a linear system that embeds it in projective space
  (`New.Parameters.isProjEmbedding_cmVarietyBundle`) and whose class satisfies the parallelogram
  law (`New.Parameters.parallelogramLaw_cmVarietyBundle`);
* `New.Parameters.cmVarietyUniformisation P s`: its uniformisation by `ℂ^(Φ × Unit)`, with period
  lattice `realLattice (P.E s) Unit` (`New.Parameters.lattice_cmVarietyUniformisation`) and
  compatible with the action of the integers (`New.Parameters.cmVarietyUniformisation_smul`).

## Main statement

* `ERH.VacuumDescent.CubicalFibreModel.HasCMUniformisation.of_iso_cmVariety`: a cubical fibre
  model whose complex fibre is isomorphic to `P.cmVariety n`, additively on complex points, has
  the complex uniformisation with half-ideal periods.
* `ERH.VacuumDescent.CubicalFibreModel.exists_signedVacuum_on_cmVariety`: the signed line of the
  reference polarisation on `P.cmVariety s`, with the Weil vacuum as a section.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField New New.Space New.ThetaTori
  New.Variety New.PointFn ERH.VacuumDescent.AppellHumbertLine

namespace New.Parameters

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k] (P : Parameters k)
  (s : ℕ)

/-- The physical CM abelian variety over `ℂ` at the stage `s`: an abelian scheme whose complex
torus is `ℂ^(Φ × Unit) / realLattice (P.E s) Unit`. -/
def cmVariety : Over (Spec (CommRingCat.of ℂ)) := (P.exists_halfIdeal_abelianVariety s).choose

instance : IsAbelianScheme (P.cmVariety s) :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose

instance : ModuleObj (𝓞 (P.E s)) (P.cmVariety s) :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose

/-- The index set of the homogeneous coordinates of the projective embedding of `P.cmVariety s`. -/
def cmVarietyIndex : Type :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose

instance : Finite (P.cmVarietyIndex s) :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec.choose

/-- A linear system that embeds `P.cmVariety s` in projective space. -/
def cmVarietyBundle : LineBundle (P.cmVariety s).left (P.cmVarietyIndex s) :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose

/-- The uniformisation of `P.cmVariety s` by `ℂ^(Φ × Unit)`. -/
def cmVarietyUniformisation :
    Uniformisation (P.cmVariety s) (InfinitePlace (P.E s) × Unit → ℂ) :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose

/-- The linear system `P.cmVarietyBundle s` embeds `P.cmVariety s` in projective space. -/
theorem isProjEmbedding_cmVarietyBundle :
    (P.cmVarietyBundle s).IsProjEmbedding (P.cmVariety s).hom :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.1

/-- The relative dimension of `P.cmVariety s` is the number of infinite places of `P.E s`. -/
theorem smoothOfRelativeDimension_cmVariety :
    SmoothOfRelativeDimension (Fintype.card (InfinitePlace (P.E s))) (P.cmVariety s).hom :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.1

/-- An integer `d` of `P.E s` acts on the coordinate at the place `w` by `Φ w d`. -/
theorem cmVarietyUniformisation_smul (d : 𝓞 (P.E s)) (z : InfinitePlace (P.E s) × Unit → ℂ) :
    (P.cmVarietyUniformisation s).expMap (fun p ↦ Φ p.1 (d : P.E s) * z p) =
      d • (P.cmVarietyUniformisation s).expMap z :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.2.1 d z

/-- The uniformisation of `P.cmVariety s` intertwines the diagonal action `cmActionFock` of the
integers of `P.E s` on `ℂ^(Φ × Unit)` with their action on the variety. -/
theorem cmVarietyUniformisation_cmActionFock (a : 𝓞 (P.E s)) (z : P.Φ s × Unit → ℂ) :
    (P.cmVarietyUniformisation s).expMap (cmActionFock (P.E s) Unit a z) =
      a • (P.cmVarietyUniformisation s).expMap z :=
  P.cmVarietyUniformisation_smul s a z

/-- The period lattice of `P.cmVariety s` is the lattice of the Weil dictionary. -/
theorem lattice_cmVarietyUniformisation :
    (P.cmVarietyUniformisation s).lattice = realLattice (P.E s) Unit :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.2.2.2.1

/-- The class of the embedding line of `P.cmVariety s` satisfies the parallelogram law. -/
theorem parallelogramLaw_cmVarietyBundle : (P.cmVarietyBundle s).picClass.ParallelogramLaw :=
  (P.exists_halfIdeal_abelianVariety s).choose_spec.choose_spec.choose_spec.choose_spec
    |>.choose_spec.choose_spec.choose_spec.2.1

/-- A projective CM fibre with the marked half-ideal periods is algebraically
isomorphic to the named variety. The isomorphism realizes the specified complex
linear change of variables and intertwines the integral CM actions. -/
theorem existsUnique_cmVarietyIso_of_periods
    {X : Over (Spec (CommRingCat.of ℂ))} [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {W : Type} [FinComplexSpace W] (v : Uniformisation X W)
    (T : (InfinitePlace (P.E s) × Unit → ℂ) ≃L[ℂ] W)
    (lat : ∀ z, T z ∈ v.lattice ↔ z ∈ realLattice (P.E s) Unit)
    (action : ∀ (b : 𝓞 (P.E s)) z, v.expMap (T (cmActionFock (P.E s) Unit b z)) = b • v.expMap (T z))
    {J : Type} [Finite J] {N : LineBundle X.left J}
    (emb : N.IsProjEmbedding X.hom) (par : N.picClass.ParallelogramLaw) :
    ∃! i : P.cmVariety s ≅ X, IsLinear (R := 𝓞 (P.E s)) i.hom ∧
      ∀ z, (P.cmVarietyUniformisation s).expMap z ≫ i.hom = v.expMap (T z) := by
  let u := P.cmVarietyUniformisation s
  have eqn : u.lattice = (v.ofLinearEquiv T).lattice := by
    ext z
    rw [Uniformisation.mem_lattice_ofLinearEquiv, lat, P.lattice_cmVarietyUniformisation]
  obtain ⟨i, ⟨add, mark⟩, uniq⟩ := ERH.VacuumDescent.CubicalFibreModel.existsUnique_iso_of_lattice_eq
    u (v.ofLinearEquiv T) eqn (P.isProjEmbedding_cmVarietyBundle s) (P.parallelogramLaw_cmVarietyBundle s) emb par
  have read (z) : u.expMap z ≫ i.hom = v.expMap (T z) := mark z
  have sep := isSeparatingFamily_atGeneric_of_surjective u.surjective
  rw [atGeneric_eq] at sep
  refine ⟨i, ⟨⟨fun b ↦ sep.hom_ext (fun z ↦ ?_)⟩, read⟩, fun j hj ↦ uniq j ⟨hj.1.toIsAddMonHom, hj.2⟩⟩
  rw [← Category.assoc, ModuleObj.comp_smul, Category.comp_id, ModuleObj.comp_smul, ← P.cmVarietyUniformisation_smul,
    read, read]
  exact action b z

/-- The cartesian, CM-linear comparison used to descend the named variety to
an arithmetic model. A marked complex uniformisation of the model determines
both the comparison map and its effect on the exponential. -/
theorem exists_cmVarietyBaseChange_of_periods
    {S : Scheme.{0}} (b : Spec (CommRingCat.of ℂ) ⟶ S)
    (A : Over S) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E s)) A]
    {W : Type} [FinComplexSpace W] (v : Uniformisation ((Over.pullback b).obj A) W)
    (T : (InfinitePlace (P.E s) × Unit → ℂ) ≃L[ℂ] W)
    (lat : ∀ z, T z ∈ v.lattice ↔ z ∈ realLattice (P.E s) Unit)
    (action : ∀ (c : 𝓞 (P.E s)) z, v.expMap (T (cmActionFock (P.E s) Unit c z)) = c • v.expMap (T z))
    {J : Type} [Finite J] {N : LineBundle ((Over.pullback b).obj A).left J}
    (emb : N.IsProjEmbedding ((Over.pullback b).obj A).hom) (par : N.picClass.ParallelogramLaw) :
    ∃ p : (Over.map b).obj (P.cmVariety s) ⟶ A, IsGroupBaseChange (R := 𝓞 (P.E s)) b p ∧
      ∀ z, (Over.map b).map ((P.cmVarietyUniformisation s).expMap z) ≫ p =
        (Over.map b).map (v.expMap (T z)) ≫ (Over.mapPullbackAdj b).counit.app A := by
  obtain ⟨i, ⟨linear, mark⟩, _⟩ := P.existsUnique_cmVarietyIso_of_periods s v T lat action emb par
  let q := (Over.mapPullbackAdj b).counit.app A
  have base := Variety.isGroupBaseChange_counit (O := 𝓞 (P.E s)) b (A := A)
  have sq : IsPullback i.hom.left (P.cmVariety s).hom ((Over.pullback b).obj A).hom (𝟙 _) :=
    .of_horiz_isIso ⟨by rw [Over.w, Category.comp_id]⟩
  refine ⟨(Over.map b).map i.hom ≫ q, ⟨?_, fun {Z} ↦ ?_⟩, fun z ↦ ?_⟩
  · change IsPullback (i.hom.left ≫ q.left) (P.cmVariety s).hom A.hom b
    simpa only [Category.id_comp] using sq.paste_horiz base.isPullback
  · have comp (x : Z ⟶ P.cmVariety s) :
        (Over.map b).map x ≫ (Over.map b).map i.hom ≫ q = base.pointEquiv (x ≫ i.hom) := by
      simp only [IsGroupBaseChange.pointEquiv_apply, Functor.map_comp, Category.assoc, q]
    exact ⟨fun x y ↦ by simp only [comp, add_comp, map_add],
      fun c x ↦ by simp only [comp, IsLinear.smul_comp, map_smul]⟩
  · rw [← Category.assoc, ← Functor.map_comp, mark]

end New.Parameters

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K : Type} [Field K] {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **The complex uniformisation with half-ideal periods, from the physical CM variety.** If the
complex fibre of the group of the model is isomorphic to the physical CM abelian variety
`P.cmVariety n`, additively on complex points, then the model has the complex uniformisation with
half-ideal periods. -/
theorem HasCMUniformisation.of_iso_cmVariety {P : Parameters k} {n : ℕ}
    (j : P.cmVariety n ≅ (Over.pullback (complexBase σ)).obj M.group)
    (hj : ∀ x y : ComplexPoint (P.cmVariety n), (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom) :
    HasCMUniformisation σ M P n :=
  .of_iso (P.cmVarietyUniformisation n) (P.lattice_cmVarietyUniformisation n) j hj

/-- **The signed line and the Weil vacuum on the physical CM variety.** On `P.cmVariety s` there
is a line bundle `L`, isomorphic to its pull-back under `-1`, whose square carries the reference
polarisation, whose translate by a complex point has the class of `L` only for the point `0`, with
a frame `F` along the exponential whose automorphy factor on the half-ideal lattice is the
multiplier of the Weil dictionary, and a nonzero section whose reading in that frame is the theta
function of the vacuum vector. This is
`ERH.VacuumDescent.CubicalFibreModel.exists_signedVacuum_on_projective_halfIdeal` applied to the
variety, its uniformisation and its embedding line. -/
theorem exists_signedVacuum_on_cmVariety (P : Parameters k) (s : ℕ) :
    ∃ (I : Type) (_ : Fintype I) (L : LineBundle (P.cmVariety s).left I)
      (F : CoverFrame (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) L) (t : L.H0 ℂ),
      HasPolarizedProjectivePower (E := P.E s) L
        (atGeneric (O := ℂ) (P.cmVarietyUniformisation s).expMap) 2 ∧
      (L.pull (-𝟙 (P.cmVariety s)).left).IsIsomorphic L ∧
      (∀ x : ComplexPoint (P.cmVariety s),
        (L.pull (translation x).left).picClass = L.picClass ↔ x = 0) ∧
      t ≠ 0 ∧ (∀ l ∈ idealLattice (P.E s) Unit, ∀ z i,
        F.value (z + realImage l) i = ahMultiplier l z * F.value z i) ∧ ∀ z i,
        LandsIn ((P.cmVarietyUniformisation s).expMap z).left (L.opens i) →
          F.value z i * t.val i (.of ℂ) ((P.cmVarietyUniformisation s).expMap z).left =
            entireTheta (stdSpace (P.E s) Unit).vacElem z :=
  exists_signedVacuum_on_projective_halfIdeal (P.cmVarietyUniformisation s)
    (P.lattice_cmVarietyUniformisation s) (P.isProjEmbedding_cmVarietyBundle s)
    (P.parallelogramLaw_cmVarietyBundle s)

end ERH.VacuumDescent.CubicalFibreModel
