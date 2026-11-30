import New.Derivatives.Vacuum.PhysicalCMArithmeticModel

/-! # Semilinear invariance of the physical signed class -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits New New.Space NumberField
open scoped MonoidalCategory
namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- A base change preserving the marked commutators fixes a graph-normalized
effective class. Keeping the line arbitrary here also makes the comparison
independent of the choice of charts for the physical signed line. -/
private theorem fixed_signedClass_of_graph (P : Parameters k) (s : ℕ)
    {σ : ℂ →+* ℂ} {d : (Over.map (specMap σ)).obj (P.cmVariety s) ⟶ P.cmVariety s}
    (h : IsGroupBaseChange (R := 𝓞 (P.E s)) _ d) {I : Type}
    (L : LineBundle (P.cmVariety s).left I)
    (par : Pic.ParallelogramLaw (A := P.cmVariety s) L.picClass) (w : L.H0 ℂ) (hw : w ≠ 0)
    (graph : traceOneGraphClass (E := P.E s) (A := P.cmVariety s) L.picClass = L.picClass)
    (pair : HasMarkedFibrePairing (E := P.E s) (P.cmVarietyUniformisation s) (L.pull d.left)) :
    (L.pull d.left).picClass = (physicalSignedLine P s).line.picClass := by
  obtain ⟨v, hv⟩ := pull_section_ne_zero P s h w hw
  have par' := New.IsGroupBaseChange.parallelogram_pull (A := P.cmVariety s) (A' := P.cmVariety s)
    (l := L.picClass) h par
  have graph' := traceOneGraphClass_pull (A := P.cmVariety s) (A' := P.cmVariety s)
    (E := P.E s) (c := L.picClass) h
  rw [graph, Pic.pull_picClass] at graph'
  exact graph'.trans (traceOneGraphClass_of_markedFibrePairing P s _ par' pair v hv)

set_option maxHeartbeats 400000 in
/-- On the marked number-field model the entire algebraic Picard class of
the normalized signed line is fixed by every complex field endomorphism
over the algebraic numbers. The cubic and quadratic systems determine
the characteristic through the trace-one graph. -/
theorem exists_cmVariety_baseChange_signedClass {K : IntermediateField ℚ ℂ} [NumberField K]
    (P : Parameters k) (s : ℕ) (X : Over (Spec (.of K)))
    [IsAbelianScheme X] [ModuleObj (𝓞 (P.E s)) X]
    {p : (Over.map (specMap K.val.toRingHom)).obj (P.cmVariety s) ⟶ X}
    (mark : IsGroupBaseChange (R := 𝓞 (P.E s)) _ p)
    (σ : ℂ →+* ℂ) (fix : ∀ z : ℂ, IsAlgebraic ℚ z → σ z = z) :
    ∃ (d : (Over.map (specMap σ)).obj (P.cmVariety s) ⟶ P.cmVariety s)
      (_ : IsGroupBaseChange (R := 𝓞 (P.E s)) _ d), d.left ≫ p.left = p.left ∧
        ((physicalSignedLine P s).line.pull d.left).picClass = (physicalSignedLine P s).line.picClass := by
  obtain ⟨d, h, eq, pair⟩ := exists_cmVariety_baseChange_signedPairing P s X mark σ fix
  let S := physicalSignedLine P s
  exact ⟨d, h, eq, fixed_signedClass_of_graph P s h S.line S.parallelogram (S.basis ())
    (S.basis.ne_zero ()) (traceOneGraphClass_eq_physicalSignedLine P s S.quotient) pair⟩


end ERH.VacuumDescent.CubicalFibreModel
