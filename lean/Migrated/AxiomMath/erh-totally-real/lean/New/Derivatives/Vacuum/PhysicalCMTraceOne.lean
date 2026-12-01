import New.Derivatives.Vacuum.PhysicalTraceOneSquare
import New.Derivatives.Vacuum.PhysicalCMSignedClass

/-! # Trace-one frames on the selected arithmetic CM fibre -/

noncomputable section
open AlgebraicGeometry CategoryTheory New New.Space NumberField
open scoped MonoidalCategory
namespace ERH.VacuumDescent.CubicalFibreModel

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- The arithmetic trace-one square on the chosen number-field line. The only
choice of scalar operator is an integral CM integer of trace one. -/
theorem physicalCMFibre_traceOneSquare_frame (P : Parameters k) (s : ℕ)
    (b : 𝓞 (P.E s)) (trace : b + star b = 1) :
    let D := physicalCMFibre P s
    ∃ w, (((D.line.pow 4).mul ((D.line.pull (b • 𝟙 D.group).left).pow 2)).mul
      ((D.line.pull ((1 + b) • 𝟙 D.group).left).pow 2).inv).IsFrame w := by
  let D := physicalCMFibre P s
  exact exists_traceOneSquare_frame_of_signedClass P s D.group D.cartesian D.line D.signed b trace

/-- The actual arithmetic line has the unsquared graph frame for every
integral CM scalar of trace one, including above residue characteristic two. -/
theorem PhysicalCMFibre.traceOneFrame {P : Parameters k} {s : ℕ} (D : PhysicalCMFibre P s)
    (b : 𝓞 (P.E s)) (trace : b + star b = 1) :
    ((D.line.pow 2).mul (D.line.pull (b • 𝟙 D.group).left)).IsIsomorphic
      (D.line.pull ((1 + b) • 𝟙 D.group).left) :=
  traceOne_isomorphism_of_diagonal D.line b New.Variety.atPoint_zero
    (traceOnePairing_of_signedClass P s D.group D.cartesian D.line.picClass D.signed b trace)

open New.Variety in
/-- The preferred trace-one operator gives the unsquared Picard identity on
the selected arithmetic line and the specified complex exponential. -/
theorem physicalCMFibre_traceOnePicardLaw (P : Parameters k) (s : ℕ) :
    let D := physicalCMFibre P s
    HasTraceOnePicardLaw (E := P.E s) D.line
      (fun z ↦ ((P.cmVarietyUniformisation s).expMap z).left ≫ D.projection.left) := by
  let D := physicalCMFibre P s
  let b := traceOneStarInt (P.E s)
  let u := P.cmVarietyUniformisation s
  let e := D.cartesian.pointEquiv.toAddEquiv.toAddMonoidHom.comp u.expMap
  have lift (z) : e (cmActionFock (P.E s) Unit b z) = b • e z := by
    change D.cartesian.pointEquiv (u.expMap _) = b • D.cartesian.pointEquiv (u.expMap z)
    exact (congrArg D.cartesian.pointEquiv (P.cmVarietyUniformisation_smul s b z)).trans
      (D.cartesian.pointEquiv.map_smul b _)
  refine ⟨(b • 𝟙 D.group).left, (𝟙 D.group + b • 𝟙 D.group).left, ?_, ?_, ?_⟩
  · intro z
    change (e _).left = (e z ≫ (b • 𝟙 D.group)).left
    rw [lift, ModuleObj.comp_smul, Category.comp_id]
  · intro z
    change (e _).left = (e z ≫ (𝟙 D.group + b • 𝟙 D.group)).left
    rw [map_add, lift, comp_add, Category.comp_id, ModuleObj.comp_smul, Category.comp_id]
  · have h := LineBundle.picClass_eq_iff.mpr (D.traceOneFrame b (by
      dsimp [b]; rw [star_traceOneStarInt]; ring))
    simpa only [LineBundle.picClass_mul, LineBundle.picClass_pow, ← Pic.pull_picClass,
      two_smul, add_smul, one_smul] using h

end ERH.VacuumDescent.CubicalFibreModel
