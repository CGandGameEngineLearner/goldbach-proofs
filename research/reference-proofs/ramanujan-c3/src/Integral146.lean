import VelocityConsequence145
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
variable {F : Type} [Field F] {n m r : ℕ} {v : Ramanujan.Place F}
  {G : QuasiSplitModel F n} {B : MatrixFrame F m} {D : BasedDual G B r}
  (C : PinnedAction D) (p : PlaceLift v)

variable {C p} (fs : LeviFSAt C p) (T : LeviCentersAt C p)

variable {R : StandardLevi (G.group.localPoints v) r} (K : DualLeviAt C p R)



open AmbientModels Matrix
open scoped ComplexOrder
namespace PinForm


open Reynolds
variable {J U : Subgroup (GLPoints m ℂ)} {T : TorusChart r J}
    {b : Weight r} {u : ℂ → GLPoints m ℂ}

variable (C : PinnedAction D)

open MeasureTheory
open scoped Matrix.Norms.Elementwise
variable {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z] {μ : Measure Z}

theorem integral_strict [Measure.IsOpenPosMeasure μ] {g : Z → ℂ}
    (hc : Continuous g) (hi : Integrable g μ) (h : ∀ x, 0 < g x) (z : Z) :
    0 < ∫ x, g x ∂μ := by
  have hp (x : Z) : 0 < RCLike.re (g x) ∧ 0 = RCLike.im (g x) := Complex.pos_iff.mp (h x)
  apply Complex.pos_iff.mpr
  change 0 < RCLike.re (∫ x, g x ∂μ) ∧ 0 = RCLike.im (∫ x, g x ∂μ)
  rw [← integral_re hi,← integral_im hi]
  refine ⟨integral_pos_of_integrable_nonneg_ne_zero (Complex.continuous_re.comp hc) hi.re
    (fun x => (hp x).1.le) (x := z) (hp z).1.ne',?_⟩
  simp only [fun x => (hp x).2.symm,integral_zero]

def transposeReal : Square m →ₗ[ℝ] Square m where
  toFun x := xᴴ
  map_add' := Matrix.conjTranspose_add
  map_smul' := by intro c x; simp

def quadCL (x : Fin m → ℂ) : Square m →ₗ[ℂ] ℂ where
  toFun M := star x ⬝ᵥ (M *ᵥ x)
  map_add' := by intro a b;rw [Matrix.add_mulVec,dotProduct_add]
  map_smul' := by intro c a;rw [Matrix.smul_mulVec,dotProduct_smul];rfl


abbrev continuousENormOfGroup (E : Type) [NormedAddCommGroup E] :
    ContinuousENorm E := inferInstance
local instance matrixENorm (d : ℕ) : ContinuousENorm (Square d) :=
  continuousENormOfGroup (Square d)

theorem integral_pos_matrix [Measure.IsOpenPosMeasure μ] {g : Z → Square m}
    (hc : Continuous g) (hi : Integrable g μ) (h : ∀ x, (g x).PosDef) (z : Z) :
    (∫ x, g x ∂μ).PosDef := by
  apply Matrix.posDef_iff_dotProduct_mulVec.mpr
  constructor
  · have e := (transposeReal (m := m)).toContinuousLinearMap.integral_comp_comm hi
    exact e.symm.trans (integral_congr_ae (Filter.Eventually.of_forall fun x => (h x).isHermitian))
  intro x hx
  let l := (quadCL x).toContinuousLinearMap
  change 0 < l (∫ y, g y ∂μ)
  refine lt_of_lt_of_eq ?_ (l.integral_comp_comm hi)
  exact integral_strict (l.continuous.comp hc) (l.integrable_comp hi)
    (fun y => (Matrix.posDef_iff_dotProduct_mulVec.mp (h y)).2 hx) z

#print axioms integral_pos_matrix
