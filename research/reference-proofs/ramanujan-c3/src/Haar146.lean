import Integral146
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
attribute [local instance] matrixENorm

def congrCL (x : Square m) : Square m →ₗ[ℂ] Square m where
  toFun Y := xᴴ * Y * x
  map_add' := by intro a b;rw [Matrix.mul_add,Matrix.add_mul]
  map_smul' := by intro c a;rw [Matrix.mul_smul,Matrix.smul_mul];rfl

theorem gram_cont (L : Subgroup (GLPoints m ℂ)) :
    Continuous (fun x : L => ((x⁻¹).val.val)ᴴ * (1 : Square m) * (x⁻¹).val.val) := by
  have he : Continuous (fun x : L => (x⁻¹).val.val) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_inv)
  exact (he.matrix_conjTranspose.mul continuous_const).mul he

theorem invariant_gram (L : Subgroup (GLPoints m ℂ)) [CompactSpace L] :
    ∃ H : Square m, H.PosDef ∧ L ≤ isometries H := by
  let _ := borel L
  have : BorelSpace L := ⟨rfl⟩
  let μ := Measure.haar (G := L)
  let g (x : L) := ((x⁻¹).val.val)ᴴ * (1 : Square m) * ((x⁻¹).val.val)
  have hc : Continuous g := gram_cont L
  have hi : Integrable g μ := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hp (x : L) : (g x).PosDef :=
    Matrix.PosDef.conjTranspose_mul_mul_same Matrix.PosDef.one
      (Matrix.mulVec_injective_of_isUnit ((x⁻¹).val.isUnit))
  refine ⟨_,integral_pos_matrix hc hi hp 1,?_⟩
  intro a ha
  let b : L := ⟨a,ha⟩
  let l := (congrCL a.val).toContinuousLinearMap
  change l (∫ y, g y ∂μ) = _
  refine (l.integral_comp_comm hi).symm.trans ?_
  refine Eq.trans ?_ (integral_mul_left_eq_self g b⁻¹)
  apply integral_congr_ae
  apply Filter.Eventually.of_forall
  intro y
  change b.val.valᴴ * g y * b.val.val = g (b⁻¹ * y)
  simp only [g,_root_.mul_inv_rev,inv_inv,Subgroup.coe_mul,Units.val_mul,Matrix.conjTranspose_mul,
    Matrix.mul_assoc]

#print axioms invariant_gram

def Uniform (L : Subgroup (GLPoints m ℂ)) : Prop :=
  ∃ R : ℝ, ∀ g ∈ L, ∀ i j, ‖g.val i j‖ ≤ R

theorem bounded_gram (L : Subgroup (GLPoints m ℂ)) (h : Uniform L) :
    ∃ H : Square m, H.PosDef ∧ L ≤ isometries H := by
  obtain ⟨R,hR⟩ := h
  have := compact_bound L R hR
  obtain ⟨H,hp,hs⟩ := invariant_gram L.topologicalClosure
  exact ⟨H,hp,L.le_topologicalClosure.trans hs⟩

#print axioms bounded_gram
