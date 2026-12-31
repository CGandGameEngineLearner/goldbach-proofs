
import Mathlib.Topology.Algebra.Group.Matrix
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.MatrixChart



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open Matrix MeasureTheory MeasureTheory.Measure
open scoped NNReal Classical
namespace Haar
variable {G H D : Type} [Group G] [Group H] [CommGroup D]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- Count first in the kernel and then in the image. No normality of the
open subgroups is needed. -/
theorem factor_index (d : G →* D) (f : H →* G) (im : f.range = d.ker)
    {U K : Subgroup G} (le : U ≤ K) :
    U.relIndex K = (U.comap f).relIndex (K.comap f) * (U.map d).relIndex (K.map d) := by
  let A := (U.map d).comap d ⊓ K
  have sub : U ≤ A := fun x hx => ⟨⟨x,hx,rfl⟩,le hx⟩
  rw [← Subgroup.relIndex_mul_relIndex U A K sub inf_le_right,
    show A.relIndex K = (U.map d).relIndex (K.map d) by
      unfold A; rw [Subgroup.inf_relIndex_right,Subgroup.relIndex_comap]]
  congr 1
  let B := K.comap f
  let e : B →* A := (f.comp B.subtype).codRestrict _ fun x =>
    ⟨⟨1,U.one_mem,by rw [map_one]; exact
      (show d (f x.val) = 1 from MonoidHom.mem_ker.mp (im ▸ (show f x.val ∈ f.range from ⟨_,rfl⟩))).symm⟩,x.property⟩
  let Q := B ⧸ (U.comap f).subgroupOf B
  let R := A ⧸ U.subgroupOf A
  let g : Q → R := fun x => (e x.out : R)
  have key (x y : B) : (e x : R) = e y ↔ (x : Q) = y := by
    rw [QuotientGroup.eq,QuotientGroup.eq,← map_inv,← map_mul]; rfl
  symm
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_,?_⟩)
  · intro x y h
    exact (Quotient.out_eq x).symm.trans (((key _ _).mp h).trans (Quotient.out_eq y))
  intro z
  let a := z.out
  obtain ⟨u,hu,du⟩ := a.property.1
  change d u = d a.val at du
  have m : a.val * u⁻¹ ∈ f.range := by
    rw [im,MonoidHom.mem_ker,map_mul,map_inv,du,mul_inv_cancel]
  obtain ⟨y,hy⟩ := m
  let x : B := ⟨y,show f y ∈ K by rw [hy]; exact K.mul_mem a.property.2 (K.inv_mem (le hu))⟩
  refine ⟨(x : Q),((key _ x).mpr (Quotient.out_eq _)).trans ?_⟩
  refine Eq.trans ?_ (show (a : R) = z from Quotient.out_eq z)
  rw [QuotientGroup.eq]
  change (f y)⁻¹ * a.val ∈ U
  rw [hy,DivisionMonoid.mul_inv_rev,inv_inv,inv_mul_cancel_right]
  exact hu

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem conj_comap (f : H →* G) (K : Subgroup G) (p : H) :
    (conjugate K (f p)).comap f = conjugate (K.comap f) p := by
  ext x
  rw [Subgroup.mem_comap,mem_conj,mem_conj,Subgroup.mem_comap,map_mul,map_mul,map_inv]

section
variable [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [TopologicalSpace H] [IsTopologicalGroup H] [LocallyCompactSpace H]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- A determinant constraint cancels the same index from the two sides. -/
theorem kernel_modular (d : G →* D) (f : H →* G) (im : f.range = d.ker)
    {K : Subgroup G} (h : Level K) (l : Level (K.comap f)) (p : H) :
    modularCharacter p = modularCharacter (f p) := by
  let L := conjugate K (f p)
  let U := K ⊓ L
  have eq : L.map d = K.map d := by
    ext x
    have e (a : G) : d ((MulAut.conj (f p)).toMonoidHom a) = d a := by
      change d (f p * a * (f p)⁻¹) = _
      rw [map_mul,map_mul,map_inv,mul_comm _ (d a),mul_inv_cancel_right]
    constructor
    · rintro ⟨_,⟨a,ha,rfl⟩,rfl⟩; exact ⟨a,ha,(e a).symm⟩
    rintro ⟨a,ha,rfl⟩; exact ⟨_,⟨a,ha,rfl⟩,e a⟩
  have id₁ := factor_index d f im (show U ≤ K from inf_le_left)
  have id₂ := factor_index d f im (show U ≤ L from inf_le_right)
  unfold U L at id₁ id₂
  rw [Subgroup.inf_relIndex_left,Subgroup.comap_inf,Subgroup.inf_relIndex_left,conj_comap] at id₁
  rw [Subgroup.inf_relIndex_right,Subgroup.comap_inf,Subgroup.inf_relIndex_right,conj_comap,eq] at id₂
  apply mul_right_cancel₀ (show (L.relIndex K : ℝ≥0) ≠ 0 by
    exact_mod_cast (h.index_pos (h.conj (f p))).ne')
  unfold L
  rw [ratio h,id₁,id₂,Nat.cast_mul,Nat.cast_mul,← mul_assoc,ratio l]
end

variable {n k : ℕ} {F : Type} [Field F] (b : Shape n k)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem sl_image : (forgetSL b (F := F)).range =
    (GeneralLinearGroup.det.comp (std b F).subtype).ker := by
  ext x
  constructor
  · rintro ⟨y,rfl⟩; exact SpecialLinearGroup.coeToGL_det y.val
  intro h
  have m : x.val ∈ (SpecialLinearGroup.toGL : SpecialLinearGroup (Fin n) F →* _).range := by
    rw [SpecialLinearGroup.range_toGL_eq_ker_det]; exact h
  obtain ⟨y,e⟩ := m
  exact ⟨⟨y,show SpecialLinearGroup.toGL y ∈ std b F by rw [e]; exact x.property⟩,Subtype.ext e⟩

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem sl [TopologicalSpace F] [IsTopologicalRing F] [ContinuousInv₀ F] [T2Space F]
    [LocallyCompactSpace (std b F)] [LocallyCompactSpace (special b F)]
    (v : F →*₀ ℝ≥0) [MeasurableSpace (Slot b → F)] [BorelSpace (Slot b → F)]
    (ν : Measure (Slot b → F)) [IsAddHaarMeasure ν] (jac : LinearVolume b v ν)
    {K : Subgroup (std b F)} (h : Level K) (l : Level (K.comap (forgetSL b))) (p : special b F) :
    modularCharacter p = productLaw b v (forgetSL b p) :=
  (kernel_modular _ _ (sl_image b) h l p).trans (gl b v ν jac h _)

end Haar

end LFInfra.ParabolicEisensteinTheta
end
