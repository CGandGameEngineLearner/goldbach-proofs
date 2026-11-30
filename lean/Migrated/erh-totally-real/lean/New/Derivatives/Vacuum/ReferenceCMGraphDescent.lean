import New.Derivatives.Vacuum.GeneratedGraphPullback
import New.Derivatives.Vacuum.ReferenceWeilPairing
import New.Derivatives.Vacuum.PrincipalThetaGraphDescent

/-! # The marked primitive graph from the reference polarization -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField New New.Space New.Variety

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}

/-- On a fixed integral model it suffices to identify its geometric line
with the graph of a complex reference. Construct the signed frame there,
algebraize its readings, and descend to the given integral line. -/
theorem principalization_of_complexReference
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) [ModuleObj (𝓞 (P.E n)) M.group]
    (par : M.line.picClass.ParallelogramLaw) (symm : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    {I : Type} (R : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj M.group).left I)
    (cube : R.picClass.CubeLaw)
    (graph : (M.line.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app M.group).left).picClass =
      traceOneGraphClass (E := P.E n) R.picClass)
    {d : ℕ} (hd : d ≠ 0) (proj : HasPolarizedProjectivePower (E := P.E n) R (atGeneric (O := ℂ) u.expMap) d) :
    HasMarkedCMPrincipalization (M := M) (P := P) (n := n) u symm := by
  obtain ⟨F, hF⟩ := exists_signedFrame_of_referencePower u lat (cm _) cube hd proj _ graph
  obtain ⟨C, he, _⟩ := exists_signedCharts_of_frame M u lat F hF
  obtain ⟨lands, analytic, trans, periodic⟩ := C.fibre_readings u lat he
  obtain ⟨m, hm, s, read⟩ := exists_graphSection_on_multiple R _ cube graph u lat cm hd proj
    (fun z i ↦ C.vacuumReading i z) analytic trans (lat ▸ periodic)
  have mark := exists_marked_principalModel_of_multiple (M := M) (P := P) (n := n) u lat C he hm s
    one_ne_zero (fun z i hi ↦ by
      rw [one_mul]
      exact read z i ((lands _ _).mpr hi)) par symm
  exact mark.exists_cm_model cm

/-- Choose the rigidified integral graph before the power realization.
The marked reference coordinates give the signed frame and the algebraic
section on a CM cover. Pullback to scalar multiplication and fpqc descent
supply the primitive generator with its full CM marking over every overfield. -/
theorem exists_principalCMGraph_of_referenceCoords
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    {J : Type} (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    {d : ℕ} (hd : d ≠ 0)
    (proj : HasPolarizedProjectivePower (E := P.E n)
      (R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left)
      (atGeneric (O := ℂ) u.expMap) d) :
    ∃ (I : Type) (L : LineBundle A.left I) (r : I → PointFn (Spec (CommRingCat.of (𝓞 K))))
      (hr : (L.pull (0 : Over.mk (𝟙 _) ⟶ A).left).IsFrame r) (par : L.picClass.ParallelogramLaw)
      (symm : (L.pull (-𝟙 A).left).IsIsomorphic L), L.picClass = traceOneGraphClass (E := P.E n) R.picClass ∧
        letI : ModuleObj (𝓞 (P.E n)) (ofParallelogram A L r hr par).group := inferInstanceAs (ModuleObj _ A)
        HasMarkedCMPrincipalization (M := ofParallelogram A L r hr par) (P := P) (n := n) u symm := by
  obtain ⟨I, L, r, hr, par, graph, symm, _⟩ := exists_integralGraph_of_referencePower (E := P.E n) A R cube
  let M := ofParallelogram A L r hr par
  let : ModuleObj (𝓞 (P.E n)) M.group := inferInstanceAs (ModuleObj (𝓞 (P.E n)) A)
  let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left
  obtain ⟨cub, cls⟩ := referenceGraph_baseChange M R cube graph K.val.toRingHom
  exact ⟨I, L, r, hr, par, symm, graph, principalization_of_complexReference M par symm u lat cm
    (R.pull π) cub cls hd proj⟩

/-- A symmetric generated reference power with its
algebraic Weil commutators supplies a stage over a single field containing
all prescribed auxiliary coefficients. -/
theorem exists_markedStage_of_generatedDivisionPairing
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    {J : Type} (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    {d : ℕ} (hd : d ≠ 0) {I : Type}
    (N : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj A).left I)
    (cls : N.picClass = d • (R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).picClass)
    (gen : N.IsLinearSystem)
    (parN : Pic.ParallelogramLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj A) N.picClass)
    (mark : HasMarkedDivisionPairing u N d) (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → Nonempty (MarkedPrincipalCMStage P n T) := by
  have proj := HasPolarizedProjectivePower.of_linearSystemDivisionPairing u lat cls gen parN mark
  obtain ⟨_, _, _, _, _, _, _, marked⟩ := exists_principalCMGraph_of_referenceCoords A R cube u lat cm hd proj
  obtain ⟨F, _, h, stage⟩ := marked.exists_stage
  let : NumberField ↥(F ⊔ coeff) := { to_finiteDimensional := IntermediateField.finiteDimensional_sup F coeff }
  exact ⟨F ⊔ coeff, inferInstance, h.trans le_sup_left, le_sup_right, fun T _ j ↦ stage T (le_sup_left.trans j)⟩
/-- Specialization to a projectively embedded reference power. -/
theorem exists_markedStage_of_referenceDivisionPairing
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    {J : Type} (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    {d : ℕ} (hd : d ≠ 0) {I : Type} [Finite I]
    (N : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj A).left I)
    (cls : N.picClass = d • (R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left).picClass)
    (emb : N.IsProjEmbedding ((Over.pullback (complexBase K.val.toRingHom)).obj A).hom)
    (parN : Pic.ParallelogramLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj A) N.picClass)
    (mark : HasMarkedDivisionPairing u N d) (coeff : IntermediateField ℚ ℂ) [NumberField coeff] :
    ∃ (F : IntermediateField ℚ ℂ) (_ : NumberField F), K ≤ F ∧ coeff ≤ F ∧
      ∀ (T : IntermediateField ℚ ℂ) [NumberField T], F ≤ T → Nonempty (MarkedPrincipalCMStage P n T) := by
  exact exists_markedStage_of_generatedDivisionPairing A R cube u lat cm hd N cls emb.isLinearSystem parN mark coeff

end ERH.VacuumDescent.CubicalFibreModel
