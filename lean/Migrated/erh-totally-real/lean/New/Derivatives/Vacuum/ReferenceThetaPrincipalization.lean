import New.Derivatives.Vacuum.ReferenceWeilPairing
import New.Derivatives.Vacuum.ReferenceGraphVacuum
import New.Derivatives.Vacuum.PrincipalThetaGraphDescent

/-! # Marked principalization using the algebraic pairings of the reference power -/

noncomputable section

open AlgebraicGeometry CategoryTheory New New.Space NumberField

namespace ERH.VacuumDescent.CubicalFibreModel

/-- The T5 principalization on the graph consumes only a nonzero complex
algebraic section. A marked projective power of the reference supplies the
signed charts and the graph gives the two class laws used by T5. -/
theorem exists_marked_principalModel_of_generatedReferencePairing
    {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) [ModuleObj (𝓞 (P.E n)) M.group]
    {I : Type} (R : LineBundle M.X I) (cube : R.picClass.CubeLaw)
    (graph : M.line.picClass = traceOneGraphClass (E := P.E n) R.picClass)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E n) × Unit → ℂ)) (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ z, u.expMap (cmActionFock (P.E n) Unit (traceOneStarInt (P.E n)) z) =
      traceOneStarInt (P.E n) • u.expMap z)
    {J : Type} (N : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj M.group).left J)
    {d : ℕ} (hd : d ≠ 0) (cls : N.picClass = d •
      (R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app M.group).left).picClass)
    (gen : N.IsLinearSystem)
    (parN : Pic.ParallelogramLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj M.group) N.picClass)
    (mark : HasMarkedDivisionPairing u N d)
    (s : (ThetaPushforward.lineOver (S := ℂ) M.group M.line).H0 ℂ) (hs : s ≠ 0) :
    ∃ sym : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line,
      HasMarkedPrincipalization (P := P) (n := n) u sym := by
  obtain ⟨_, L, _, hL, _, sym⟩ := exists_rigidified_symmetric_graphLine (E := P.E n) cube
  have eqc : M.line.picClass = L.picClass := graph.trans hL.symm
  have symmetric : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line :=
    LineBundle.picClass_eq_iff.mp (by
      rw [← Pic.pull_picClass, eqc, Pic.pull_picClass]
      exact LineBundle.picClass_eq_iff.mpr sym)
  have cub : M.line.picClass.CubeLaw := graph ▸ traceOneGraphClass_cubeLaw (E := P.E n) cube
  have par := Pic.ParallelogramLaw.of_cubeLaw_of_isSymmetric cub
    (Pic.isSymmetric_of_pull_neg (LineBundle.picClass_eq_iff.mpr symmetric))
  have proj := HasPolarizedProjectivePower.of_linearSystemDivisionPairing u lat cls gen parN mark
  obtain ⟨C, he, _⟩ := exists_signedCharts_of_referencePower M R cube graph u lat cm hd proj
  exact ⟨symmetric, exists_marked_principalModel_of_geometric_section u lat C he s hs par symmetric⟩


/-- A polarized power of the reference alone supplies T5's full marked
principalization. The signed section descends from its exact readings on
the multiplication cover, and its integral generator stays primitive on
every finite fibre after the common principalizing extension. -/
theorem exists_principalCMGraph_of_referencePower
    {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (A : Over (Spec (CommRingCat.of (𝓞 K)))) [IsAbelianScheme A] [ModuleObj (𝓞 (P.E n)) A]
    {J : Type} (R : LineBundle A.left J) (cube : R.picClass.CubeLaw)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj A) (P.Φ n × Unit → ℂ))
    (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ (a : 𝓞 (P.E n)) z, u.expMap (cmActionFock (P.E n) Unit a z) = a • u.expMap z)
    {d : ℕ} (hd : d ≠ 0) :
    let X := (Over.pullback (complexBase K.val.toRingHom)).obj A
    let π := ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app A).left
    let c := (R.pull π).picClass
    (∀ {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ X),
      Pic.pairing (A := X) c (traceOneStarInt (P.E n) • x) y =
        Pic.pairing (A := X) c x ((1 - traceOneStarInt (P.E n)) • y)) →
    HasPolarizedProjectivePower (E := P.E n) (R.pull π) (atGeneric (O := ℂ) u.expMap) d →
    ∃ (I : Type) (L : LineBundle A.left I) (r : I → PointFn (Spec (CommRingCat.of (𝓞 K))))
      (hr : (L.pull (0 : Over.mk (𝟙 _) ⟶ A).left).IsFrame r) (par : L.picClass.ParallelogramLaw)
      (symm : (L.pull (-𝟙 A).left).IsIsomorphic L), L.picClass = traceOneGraphClass (E := P.E n) R.picClass ∧
        letI : ModuleObj (𝓞 (P.E n)) (ofParallelogram A L r hr par).group := inferInstanceAs (ModuleObj _ A)
        HasMarkedCMPrincipalization (M := ofParallelogram A L r hr par) (P := P) (n := n) u symm := by
  intro X π c adj proj
  obtain ⟨I, L, r, hr, par, graph, symm, _⟩ := exists_integralGraph_of_referencePower (E := P.E n) A R cube
  let M := ofParallelogram A L r hr par
  let : ModuleObj (𝓞 (P.E n)) M.group := inferInstanceAs (ModuleObj (𝓞 (P.E n)) A)
  obtain ⟨C, he, s, _, readings⟩ := exists_pullbackVacuum_of_referencePower M R cube graph u lat (cm _) hd adj proj
  have marked := exists_marked_principalModel_of_multiple (M := M) (P := P) (n := n) u lat C he
    (mul_ne_zero (by decide) hd) s one_ne_zero (by simpa only [one_mul, atGeneric_eq] using readings) par symm
  exact ⟨I, L, r, hr, par, symm, graph, marked.exists_cm_model cm⟩
/-- Specialization to a projectively embedded reference power. -/
theorem exists_marked_principalModel_of_referencePairing
    {K : IntermediateField ℚ ℂ} [NumberField K] {k : Type} [Field k] [NumberField k]
    [NumberField.IsTotallyReal k] {P : Parameters k} {n : ℕ}
    (M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))) [ModuleObj (𝓞 (P.E n)) M.group]
    {I : Type} (R : LineBundle M.X I) (cube : R.picClass.CubeLaw)
    (graph : M.line.picClass = traceOneGraphClass (E := P.E n) R.picClass)
    (u : Uniformisation ((Over.pullback (complexBase K.val.toRingHom)).obj M.group)
      (InfinitePlace (P.E n) × Unit → ℂ)) (lat : u.lattice = realLattice (P.E n) Unit)
    (cm : ∀ z, u.expMap (cmActionFock (P.E n) Unit (traceOneStarInt (P.E n)) z) =
      traceOneStarInt (P.E n) • u.expMap z)
    {J : Type} [Finite J] (N : LineBundle ((Over.pullback (complexBase K.val.toRingHom)).obj M.group).left J)
    {d : ℕ} (hd : d ≠ 0) (cls : N.picClass = d •
      (R.pull ((Over.mapPullbackAdj (complexBase K.val.toRingHom)).counit.app M.group).left).picClass)
    (emb : N.IsProjEmbedding ((Over.pullback (complexBase K.val.toRingHom)).obj M.group).hom)
    (parN : Pic.ParallelogramLaw (A := (Over.pullback (complexBase K.val.toRingHom)).obj M.group) N.picClass)
    (mark : HasMarkedDivisionPairing u N d)
    (s : (ThetaPushforward.lineOver (S := ℂ) M.group M.line).H0 ℂ) (hs : s ≠ 0) :
    ∃ sym : (M.line.pull (-𝟙 M.group).left).IsIsomorphic M.line,
      HasMarkedPrincipalization (P := P) (n := n) u sym := by
  exact exists_marked_principalModel_of_generatedReferencePairing M R cube graph u lat cm N hd cls emb.isLinearSystem parN mark s hs

end ERH.VacuumDescent.CubicalFibreModel
