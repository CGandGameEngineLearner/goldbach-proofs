import New.Derivatives.Vacuum.ReferencePolarizationFrame

/-! # Projective coordinates on a power of the trace-one graph -/

noncomputable section

open CategoryTheory AlgebraicGeometry New New.Space New.Variety New.ThetaTori NumberField

namespace ERH.VacuumDescent.CubicalFibreModel

variable {E : Type} [Field E] [CMType E] [WeilData E]
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [ModuleObj (𝓞 E) A]

/-- The square of the normalized graph line is the symmetrization of the
reference polarization. Evaluate the equality of the polarized pairings at
the identity and inversion. -/
theorem two_smul_traceOneGraphClass {c : Pic A.left} (cube : c.CubeLaw)
    (adj : ∀ {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ A),
      c.pairing (traceOneStarInt E • x) y = c.pairing x ((1 - traceOneStarInt E) • y)) :
    2 • traceOneGraphClass (E := E) c = c + c.pull (-𝟙 A).left := by
  obtain ⟨_, L, _, hL, _, sym⟩ := exists_rigidified_symmetric_graphLine (E := E) cube
  have inv : (traceOneGraphClass (E := E) c).pull (-𝟙 A).left = traceOneGraphClass (E := E) c := by
    rw [← hL, Pic.pull_picClass]
    exact LineBundle.picClass_eq_iff.mpr sym
  have eq := traceOneGraphClass_pairing cube adj (𝟙 A) (-𝟙 A)
  simp only [Pic.pairing, add_neg_cancel, Variety.atPoint_zero, add_zero] at eq
  simp only [Pic.atPoint, Over.id_left, Pic.pull_id, inv] at eq
  linear_combination (norm := abel) -eq

/-- Tensor a projective presentation of the reference power with its pullback
by inversion. The products of the original coordinates with the inverted ones
present a positive power of the graph on its actual marked exponential. -/
theorem HasPolarizedProjectivePower.traceOneGraph
    {I J : Type} (R : LineBundle A.left I) (M : LineBundle A.left J)
    (u : Uniformisation A (InfinitePlace E × Unit → ℂ)) (cube : R.picClass.CubeLaw)
    (adj : ∀ {T : Over (Spec (CommRingCat.of ℂ))} (x y : T ⟶ A),
      R.picClass.pairing (traceOneStarInt E • x) y =
        R.picClass.pairing x ((1 - traceOneStarInt E) • y))
    (graph : M.picClass = traceOneGraphClass (E := E) R.picClass) {d : ℕ}
    (proj : HasPolarizedProjectivePower (E := E) R (atGeneric (O := ℂ) u.expMap) d) :
    HasPolarizedProjectivePower (E := E) M (atGeneric (O := ℂ) u.expMap) (2 * d) := by
  obtain ⟨K, N, θ, B, χ, cls, ⟨h⟩, form⟩ := proj
  let F := -ContinuousLinearMap.id ℂ (InfinitePlace E × Unit → ℂ)
  let t := atGeneric (O := ℂ) u.expMap
  have point (z) : t (F z) = t z ≫ (-𝟙 A).left := by
    simp [F, t, ← Over.comp_left, AddGrpObj.comp_neg]
  have latt (l) (hl : l ∈ realLattice E Unit) : F l ∈ realLattice E Unit := (realLattice E Unit).neg_mem hl
  have coords := h.mul (h.pull F point latt)
  refine ⟨_, _, _, _, _, ?_, ⟨coords⟩, ?_⟩
  · change N.picClass + (N.pull (-𝟙 A).left).picClass = _
    rw [← Pic.pull_picClass, cls, map_nsmul, ← smul_add, graph, ← two_smul_traceOneGraphClass cube adj,
      smul_smul, mul_comm d]
  · have form_neg : riemannForm (B.pullForm F) = B.riemannForm := by
      apply LinearMap.ext₂
      intro x y
      simp [riemannForm_pullForm, F]
    rw [map_add, form_neg, form, ← two_smul ℕ, smul_smul]

end ERH.VacuumDescent.CubicalFibreModel
