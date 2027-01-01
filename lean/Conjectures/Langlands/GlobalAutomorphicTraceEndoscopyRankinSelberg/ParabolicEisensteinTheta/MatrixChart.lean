
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.LocalHaar
import Mathlib.Topology.Instances.Matrix
import Mathlib.Topology.Algebra.Group.Units



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open Matrix MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal Classical
namespace Haar
variable {n k : ℕ} {F : Type} [Field F] (b : Shape n k)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def pad (x : Slot b → F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if h : b i ≤ b j then x ⟨(i,j),h⟩ else 0

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem pad_coord (p : std b F) : pad b (coord b p) = p.val.val := by
  ext i j
  rw [pad,of_apply]
  split
  · rfl
  exact (p.property (lt_of_not_ge ‹_›)).symm

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def domain (F : Type) [Field F] := {x : Slot b → F | (pad b x).det ≠ 0}

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def point (x : domain b F) : std b F :=
  ⟨GeneralLinearGroup.mkOfDetNeZero (pad b x.val) x.property, by
    intro i j h
    change pad b x.val i j = 0
    simp [pad,h.not_ge]⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem coord_point (x : domain b F) : coord b (point b x) = x.val := by
  funext i
  change pad b x.val i.val.1 i.val.2 = _
  rw [pad,of_apply,dite_eq_left i.property]

variable [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F] [T2Space F]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem chart : IsOpenEmbedding (coord b (F := F)) := by
  have cp : Continuous (pad b (F := F)) := by
    refine continuous_matrix fun i j => ?_
    by_cases t : b i ≤ b j
    · simp only [pad,of_apply,dite_eq_left t]
      exact continuous_apply _
    simp only [pad,of_apply,dite_eq_right t]
    exact continuous_const
  have op : IsOpen (domain b F) := isOpen_ne_fun cp.matrix_det continuous_const
  have h : Continuous (point b (F := F)) := by
    refine Continuous.subtype_mk (f := fun x : domain b F => (point b x).val) ?_ _
    rw [Units.continuous_iff]
    refine ⟨cp.comp continuous_subtype_val,continuous_iff_continuousAt.mpr fun x => ?_⟩
    simp only [GeneralLinearGroup.coe_inv]
    have hc : ContinuousAt (fun y : domain b F => pad b y.val) x :=
      (cp.comp continuous_subtype_val).continuousAt
    exact ContinuousAt.comp (f := fun y : domain b F => pad b y.val)
      (continuousAt_matrix_inv (pad b x.val) (by
        rw [show (Ring.inverse : F → F) = Inv.inv from funext Ring.inverse_eq_inv]
        exact continuousAt_inv₀ x.property)) hc
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_pi fun i => (Units.continuous_val.comp continuous_subtype_val).matrix_elem _ _)
    (coord_injective b) ?_
  intro s hs
  have e : coord b '' s = Subtype.val '' (point b ⁻¹' s) := by
    ext x
    constructor
    · rintro ⟨p,hp,rfl⟩
      let y : domain b F := ⟨coord b p,by
        change (pad b (coord b p)).det ≠ 0
        rw [pad_coord]; exact p.val.det_ne_zero⟩
      exact ⟨y,show point b y ∈ s from (show point b y = p from
        coord_injective b (coord_point b y)).symm ▸ hp,rfl⟩
    rintro ⟨y,t,rfl⟩
    exact ⟨point b y,t,coord_point b y⟩
  rw [e]
  exact op.isOpenMap_subtype_val _ (hs.preimage h)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem gl [LocallyCompactSpace (std b F)] (v : F →*₀ ℝ≥0)
    [MeasurableSpace (Slot b → F)] [BorelSpace (Slot b → F)]
    (ν : Measure (Slot b → F)) [IsAddHaarMeasure ν]
    (jac : LinearVolume b v ν) {K : Subgroup (std b F)} (h : Level K) (p : std b F) :
    modularCharacter p = productLaw b v p :=
  local_formula b v ν jac (MonoidHom.id _) (chart b) h p

end Haar

end LFInfra.ParabolicEisensteinTheta
end
