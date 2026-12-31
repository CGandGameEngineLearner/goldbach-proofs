
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Blocks



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open Matrix
open scoped Classical
variable {n k : ℕ}
variable (b : Shape n k) {F : Type*} [CommRing F]
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
abbrev Family (F : Type*) [CommRing F] := ∀ a : Fin k, GL (Fibre b a) F

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def joinMatrix (m : Family b F) : Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j => if e : b i = b j then (m (b j)).val ⟨i,e⟩ ⟨j,rfl⟩ else 0

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem join_tri (m : Family b F) : (joinMatrix b m).BlockTriangular b := by
  intro i j h
  simp [joinMatrix,h.ne']

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem join_read (m : Family b F) (a : Fin k) :
    (joinMatrix b m).toSquareBlock b a = (m a).val := by
  apply Matrix.ext
  rintro ⟨i,hi⟩ ⟨j,hj⟩
  cases hj.symm
  change joinMatrix b m i j = _
  rw [joinMatrix,of_apply,dite_eq_left hi]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def join (m : Family b F) : std b F :=
  ⟨GeneralLinearGroup.mk'' (joinMatrix b m) (by
    rw [(join_tri b m).det_fintype]
    apply IsUnit.prod_iff.mpr
    intro a _
    rw [join_read]
    exact isUnits_det_units (m a)),join_tri b m⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def read : std b F →* Family b F := MonoidHom.pi (block b)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem read_join (m : Family b F) : read b (join b m) = m :=
  funext fun a => Units.ext (join_read b m a)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem join_det (m : Family b F) :
    GeneralLinearGroup.det (join b m).val = ∏ a, GeneralLinearGroup.det (m a) := by
  rw [total]
  exact Finset.prod_congr rfl fun a _ =>
    congrArg GeneralLinearGroup.det (congrFun (read_join b m) a)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem join_left (x : std b F) : (join b (read b x)).val = diagonalPart b x := by
  apply Units.ext
  apply Matrix.ext; intro i j
  change joinMatrix b _ i j = mask b _ i j
  rw [joinMatrix,mask,of_apply,of_apply]
  split <;> rfl

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem read_cut (x : std b F) : read b (cut b x) = read b x :=
  funext fun a => Units.ext (square b x a)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem partition : ∑ a, size b a = n := by
  simpa [size,Fibre] using Fintype.sum_fiberwise b (fun _ => (1 : ℕ))

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem strict [Nontrivial F] {i j : Fin n} (h : b j < b i) :
    ∃ g : Mat n F, GeneralLinearGroup.det g = 1 ∧ g ∉ std b F := by
  have he : i ≠ j := (b.monotone.reflect_lt h).ne'
  let t := Matrix.transvection i j (1 : F)
  have d : t.det = 1 := det_transvection_of_ne i j he 1
  refine ⟨GeneralLinearGroup.mk'' t (by rw [d]; exact isUnit_one), Units.ext d,fun w => ?_⟩
  have z : t i j = 0 := w h
  simp [t,Matrix.transvection,he] at z

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem gl_onto : Function.Surjective (read (F := F) b) :=
  fun m => ⟨join b m, read_join b m⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Determinant-one points of the parabolic, realized inside SL. -/
def special (R : Type*) [CommRing R] :=
  (std b R).comap (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) R →* _)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def forgetSL : special b F →* std b F :=
  (SpecialLinearGroup.toGL.comp (special b F).subtype).codRestrict _ fun x => x.property

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
def readSL : special b F →* Family b F := (read b).comp (forgetSL b)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem sl_iff (m : Family b F) :
    m ∈ (readSL b).range ↔ (∏ a, GeneralLinearGroup.det (m a)) = 1 := by
  constructor
  · rintro ⟨x,rfl⟩
    exact (total b (forgetSL b x)).symm.trans (SpecialLinearGroup.coeToGL_det x.val)
  intro h
  have e : (join b m).val ∈ (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) F →* _).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det, MonoidHom.mem_ker,join_det,h]
  obtain ⟨x,hx⟩ := e
  have hx' : x ∈ special b F := by
    change SpecialLinearGroup.toGL x ∈ std b F
    rw [hx]; exact (join b m).property
  exact ⟨⟨x,hx'⟩,(congrArg (read b) (show forgetSL b ⟨x,hx'⟩ = join b m from
    Subtype.ext hx)).trans (read_join b m)⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem sl_factor (x : special b F) :
    ∃ u ∈ radical (F := F) b, forgetSL b x = u * cut b (forgetSL b x) ∧
      GeneralLinearGroup.det u.val = 1 ∧ GeneralLinearGroup.det (cut b (forgetSL b x)).val = 1 := by
  obtain ⟨u,hu,e⟩ := factor b (forgetSL b x)
  exact ⟨u,hu,e,(det_part b u).symm.trans
    (by rw [show diagonalPart b u = 1 from hu,map_one]),
    (det_part b _).trans (SpecialLinearGroup.coeToGL_det x.val)⟩

end LFInfra.ParabolicEisensteinTheta
end
