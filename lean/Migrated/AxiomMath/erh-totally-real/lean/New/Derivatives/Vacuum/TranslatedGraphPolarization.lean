import Lib.Shimura.AbelianScheme.UniversalCube
import New.Derivatives.Vacuum.ReferenceCMGraphDescent

/-! # Translation of the reference polarization on the physical fibre

The cube makes the biextension of a line independent of translation.
In particular T5's comparison may identify a translate of the reference
on the complex fibre; the integral graph and its marked generator stay on
the original arithmetic group. -/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory NumberField
  New New.Space New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

section Translation

variable {S : Scheme.{0}} {A : Over S} [AddObj A] {c : Pic A.left}
    (a : 𝟙_ (Over S) ⟶ A)

private theorem atPoint_translate {T : Over S} (x : T ⟶ A) :
    (c.pull (translation a).left).atPoint x = c.atPoint (x + toUnit T ≫ a) := by
  simp only [Pic.atPoint, ← Pic.pull_comp, ← Over.comp_left, translation, comp_add,
    Category.comp_id, ← Category.assoc, comp_toUnit]

/-- In Mumford's theorem of the square, the polarization pairing of a
translated line is exactly that of the original line on every test scheme. -/
theorem pairing_translate_of_cube (cube : c.CubeLaw) {T : Over S} (x y : T ⟶ A) :
    (c.pull (translation a).left).pairing x y = c.pairing x y := by
  simp only [Pic.pairing, atPoint_translate, zero_add]
  linear_combination (norm := abel) cube x y (toUnit T ≫ a)

/-- A translate of a cubical reference again satisfies the cube identity. -/
theorem cubeLaw_translate (cube : c.CubeLaw) : Pic.CubeLaw (A := A) (c.pull (translation a).left) := by
  intro T x y z
  have bil : c.pairing (x+y) z = c.pairing x z + c.pairing y z := by
    unfold Pic.pairing
    linear_combination (norm := abel) cube x y z
  rw [← pairing_translate_of_cube a cube, ← pairing_translate_of_cube a cube x,
    ← pairing_translate_of_cube a cube y] at bil
  unfold Pic.pairing at bil
  linear_combination (norm := abel) bil

/-- The cubic law is invariant under an arbitrary translation, including a
translation defined only after extending the coefficient field. -/
theorem cubeLaw_translate_iff : Pic.CubeLaw (A := A) (c.pull (translation a).left) ↔ c.CubeLaw := by
  refine ⟨fun h ↦ ?_, cubeLaw_translate a⟩
  have inv : translation (-a) ≫ translation a = 𝟙 A := by simp [AddGrpObj.comp_neg, comp_add]
  have undo := cubeLaw_translate (-a) h
  rwa [← Pic.pull_comp, ← Over.comp_left, inv, Over.id_left, Pic.pull_id] at undo

end Translation

/-- Transport the geometric cube through a marked translation class. -/
theorem cubeLaw_on_fibre_of_translatedClass
    {S S' : Scheme.{0}} {A : Over S} [AddObj A] {b : S' ⟶ S}
    {Q : Over S'} [AddObj Q] (e : Q ≅ (Over.pullback b).obj A) [IsAdditive e.inv]
    {I J : Type} (L : LineBundle Q.left I) (R : LineBundle A.left J) (hL : L.picClass.CubeLaw)
    (ref : ∃ x : 𝟙_ (Over S') ⟶ (Over.pullback b).obj A,
      (L.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj b).counit.app A).left).pull (translation x).left).picClass) :
    Pic.CubeLaw (A := (Over.pullback b).obj A) (R.picClass.pull ((Over.mapPullbackAdj b).counit.app A).left) := by
  obtain ⟨x, hx⟩ := ref
  apply (cubeLaw_translate_iff x).mp
  rw [Pic.pull_picClass, Pic.pull_picClass, ← hx, ← Pic.pull_picClass]
  exact hL.pull_of_additive e.inv

/-- On the original integral group the universal cube is rigidified along the
zero section and trivial on the marked fibre whenever the geometric class is
a translate of the restriction. The translating point need not lift. -/
theorem universalCube_restrictions_of_translatedClass
    {S S' : Scheme.{0}} {A : Over S} [AddObj A] {b : S' ⟶ S}
    {Q : Over S'} [AddObj Q] (e : Q ≅ (Over.pullback b).obj A) [IsAdditive e.inv]
    {I J : Type} (L : LineBundle Q.left I) (R : LineBundle A.left J) (hL : L.picClass.CubeLaw)
    (ref : ∃ x : 𝟙_ (Over S') ⟶ (Over.pullback b).obj A,
      (L.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj b).counit.app A).left).pull (translation x).left).picClass) :
    R.picClass.universalCube.atPoint (A := (A ⊗ A) ⊗ A) (0 : Over.mk (𝟙 S) ⟶ (A ⊗ A) ⊗ A) = 0 ∧
    R.picClass.universalCube.pull ((Over.mapPullbackAdj b).counit.app ((A ⊗ A) ⊗ A)).left = 0 :=
  ⟨R.picClass.universalCube_atPoint_zero,
    R.picClass.universalCube_pull_eq_zero (cubeLaw_on_fibre_of_translatedClass e L R hL ref)⟩

/-- A translated comparison on the marked fibre gives both restrictions
of the Rosati discrepancy for every chosen CM integer. -/
theorem rosati_restrictions_of_translatedClass
    {S S' : Scheme.{0}} {A : Over S} [AddObj A] {b : S' ⟶ S}
    {O : Type} [Ring O] [Star O] [ModuleObj O A]
    {Q : Over S'} [AddObj Q] [ModuleObj O Q] (e : Q ≅ (Over.pullback b).obj A) [IsLinear (R := O) e.inv]
    {I J : Type} (L : LineBundle Q.left I) (R : LineBundle A.left J) (hL : L.picClass.CubeLaw)
    (ref : ∃ x : 𝟙_ (Over S') ⟶ (Over.pullback b).obj A,
      (L.pull e.inv.left).picClass =
        ((R.pull ((Over.mapPullbackAdj b).counit.app A).left).pull (translation x).left).picClass)
    (a : O) (adj : ∀ {U : Over S'} (x y : U ⟶ Q), L.picClass.pairing (a • x) y = L.picClass.pairing x (star a • y)) :
    (R.picClass.rosatiDifference a).atPoint (A := A ⊗ A) (0 : Over.mk (𝟙 S) ⟶ A ⊗ A) = 0 ∧
    (R.picClass.rosatiDifference a).pull ((Over.mapPullbackAdj b).counit.app (A ⊗ A)).left = 0 := by
  have cub := cubeLaw_on_fibre_of_translatedClass e L R hL ref
  obtain ⟨q, hq⟩ := ref
  refine ⟨R.picClass.rosatiDifference_atPoint_zero a, R.picClass.rosatiDifference_pull_eq_zero a ?_⟩
  intro U x y
  dsimp only
  rw [← pairing_translate_of_cube q cub (a • x) y, ← pairing_translate_of_cube q cub x (star a • y),
    Pic.pull_picClass, Pic.pull_picClass, ← hq, ← Pic.pull_picClass, pairing_comp, pairing_comp,
    IsLinear.smul_comp, IsLinear.smul_comp]
  exact adj _ _

variable {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}

/-- The actual normalized integral graph can use a generated power of
any translate of the reference on the marked fibre. No lift of that
translation to the integral group or to its coefficient field is needed. -/
theorem exists_principalCMGraph_of_translatedReference
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    {J : Type} (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    (x : 𝟙_ _ ⟶ (Over.pullback (complexBase K.val.toRingHom)).obj A)
    {I : Type} (N : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj A).left I)
    (ref : N.picClass = ((R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).pull
      (translation x).left).picClass)
    {d : ℕ} (hd : d ≠ 0) (proj : HasPolarizedProjectivePower (E := P.E n) N (atGeneric (O := ℂ) u.expMap) d) :
    ∃ (I : Type) (L : LineBundle A.left I) (r : I → PointFn (Spec (CommRingCat.of (𝓞 K))))
      (hr : (L.pull (0 : Over.mk (𝟙 _) ⟶ A).left).IsFrame r) (par : L.picClass.ParallelogramLaw)
      (symm : (L.pull (-𝟙 A).left).IsIsomorphic L), L.picClass = traceOneGraphClass (E := P.E n) R.picClass ∧
        letI : ModuleObj (𝓞 (P.E n)) (ofParallelogram A L r hr par).group := inferInstanceAs (ModuleObj _ A)
        HasMarkedCMPrincipalization (M := ofParallelogram A L r hr par) (P := P) (n := n) u symm := by
  obtain ⟨I, L, r, hr, par, graph, symm, _⟩ := exists_integralGraph_of_referencePower (E := P.E n) A R cube
  let M := ofParallelogram A L r hr par
  let : ModuleObj (𝓞 (P.E n)) M.group := inferInstanceAs (ModuleObj (𝓞 (P.E n)) A)
  let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left
  obtain ⟨cub, cl⟩ := referenceGraph_baseChange M R cube graph K.val.toRingHom
  have eqc : N.picClass = (R.pull π).picClass.pull (translation x).left := ref
  have cubN : N.picClass.CubeLaw := eqc ▸ cubeLaw_translate x cub
  have cls : (L.pull π).picClass = traceOneGraphClass (E := P.E n) N.picClass := by
    rw [eqc]
    exact cl.trans (pairing_translate_of_cube x cub _ _).symm
  exact ⟨I, L, r, hr, par, symm, graph, principalization_of_complexReference M par symm u lat cm N cubN cls hd proj⟩

end ERH.VacuumDescent.CubicalFibreModel
