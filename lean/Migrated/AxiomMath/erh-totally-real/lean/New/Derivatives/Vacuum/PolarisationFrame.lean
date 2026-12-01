import New.Derivatives.Vacuum.ParallelogramFrame
import New.Derivatives.Vacuum.ReferenceFrameCoordinates

/-!
# The frame of a projective embedding has a positive Riemann form

Let `u` be a uniformisation of a complex abelian variety `A` and `N` a line bundle that embeds `A`
in a projective space and satisfies the parallelogram law. The holomorphic frame of `N` on the
uniformising space given by `exists_frame_of_parallelogram` has an Appell–Humbert form `B` whose
Riemann form is positive, and a nonzero integer sends the dual lattice of `B` into the period
lattice (`exists_posFrame`). The proof glues the coordinate sections in the frame to theta
coordinates (`AnalyticPowerFrame.exists_thetaCoords`) and applies
positivity for theta coordinates of an embedding (`isPosRiemann_of_thetaCoords`) and
`IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice`.

These are the hypotheses on the frames in `kernel_eq_dualLattice_conj` and
`exists_uniformisation_hodgeDual_conj`.
-/

noncomputable section
open CategoryTheory AlgebraicGeometry New Complex

namespace ERH.VacuumDescent.CubicalFibreModel

variable {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A] {I V : Type}
  [FinComplexSpace V]

/-- If theta functions of type `(B, χ)` are homogeneous coordinates of a projective embedding of a
uniformised group, then the Riemann form of `B` is positive. (This is the private lemma
`New.Uniformisation.isPosRiemann_of_hasThetaCoords` of `Lib/Shimura/Uniformisation/AppellHumbert`,
restated with the same proof because that lemma cannot be called from another file.) -/
theorem isPosRiemann_of_thetaCoords (u : Uniformisation A V) {N : LineBundle A.left I}
    (hN : N.IsProjEmbedding A.hom) {B : RealComplexForm V} {χ : V → ℂ} {θ : V → I → ℂ}
    (h_theta : HasThetaCoords u.lattice (atGeneric u.expMap) N B χ θ) : IsPosRiemann B := by
  refine ⟨fun v hv ↦ not_le.1 fun h_le ↦ hv ?_⟩
  have h_line (t : ℂ) : u.expMap (t • v) = u.expMap 0 := by
    have h_mult : θ (t • v) = (t * t * B v v / 2).exp • θ 0 := funext fun j ↦
      h_theta.isAppellHumbert.apply_smul_of_nonpos (hf := h_theta.mem_thetaSpace j) v h_le t
    exact Over.OverMorphism.ext (hN.eq_of_isHomogeneousCoords (by simp)
      (by simpa only [h_mult, atGeneric_eq] using h_theta.hasFieldCoords (t • v))
      ((h_theta.hasFieldCoords 0).smul (exp_ne_zero _).isUnit) (N.exists_landsIn _))
  exact ContinuousLinearMap.toSpanSingleton_inj.1
    (u.linear_ext fun t : ℂ ↦ by simpa using h_line t)

/-- **A frame with positive Riemann form.** -/
theorem exists_posFrame (u : Uniformisation A V) (N : LineBundle A.left I)
    (emb : N.IsProjEmbedding A.hom) (par : N.picClass.ParallelogramLaw) :
    ∃ (B : RealComplexForm V) (χ : V → ℂ)
      (F : AnalyticPowerFrame N (atGeneric (O := ℂ) u.expMap) 1),
      IsAppellHumbert (L := u.lattice) B χ ∧
      (∀ l ∈ u.lattice, ∀ z i,
        F.value (z + l) i = χ l * exp (B l z + B l l / 2) * F.value z i) ∧
      (∀ a : V, a ≠ 0 → 0 < B.riemannForm a (Complex.I • a)) ∧
      ∃ n : ℕ, n ≠ 0 ∧ ∀ a ∈ RealComplexForm.dualLattice (L := u.lattice) B, n • a ∈ u.lattice := by
  obtain ⟨B, χ, F, data, shift⟩ := exists_frame_of_parallelogram u N par
  obtain ⟨θ, ⟨hθ⟩⟩ := F.exists_thetaCoords (fun z ↦ u.holomorphicAt z) emb.isLinearSystem
    (fun l hl z ↦ u.atGeneric_add_of_mem l hl z) data (fun l hl z i _ ↦ shift l hl z i)
  have pos : IsPosRiemann B := isPosRiemann_of_thetaCoords u emb hθ
  obtain ⟨n, hn0, hn⟩ := IsAppellHumbert.exists_nsmul_mem_of_mem_dualLattice (hB := data) (hp := pos)
  exact ⟨B, χ, F, data, shift, pos.riemannForm_pos, n, hn0, hn⟩

end ERH.VacuumDescent.CubicalFibreModel
