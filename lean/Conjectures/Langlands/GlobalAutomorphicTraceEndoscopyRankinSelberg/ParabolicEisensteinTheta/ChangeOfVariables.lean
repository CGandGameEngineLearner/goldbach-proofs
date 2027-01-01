
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.ParabolicEisensteinTheta.Modulus
import Mathlib.MeasureTheory.Measure.Haar.MulEquivHaarChar
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Topology.Instances.Matrix



noncomputable section
namespace LFInfra.ParabolicEisensteinTheta

open Matrix MeasureTheory MeasureTheory.Measure
open scoped NNReal ENNReal Classical Topology
namespace Haar
variable {I F : Type} [Fintype I] [DecidableEq I] [Field F] [TopologicalSpace F]
  [IsTopologicalRing F] [MeasurableSpace F] [BorelSpace F]
  [LocallyCompactSpace F] [T2Space F] [SecondCountableTopology F]

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
/-- A one-dimensional normalization on a single compact open additive subgroup. -/
structure Normalization (v : F →*₀ ℝ≥0) (μ : Measure F) (O : AddSubgroup F) : Prop where
  compact : IsCompact (O : Set F)
  opened : IsOpen (O : Set F)
  scale : ∀ a : F, a ≠ 0 → μ ((a * ·) '' (O : Set F)) = v a * μ O

variable {μ : Measure F} [IsAddHaarMeasure μ] {O : AddSubgroup F} {v : F →*₀ ℝ≥0}
  (h : Normalization v μ O)

set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem one_test (ν : Measure (I → F)) [IsAddHaarMeasure ν] (M : Matrix I I F)
    (nz : M.det ≠ 0) (c : ℝ≥0) (S : Set (I → F)) (op : IsOpen S)
    (cp : IsCompact S) (ne : S.Nonempty) (scale : ν (M.mulVec '' S) = c * ν S) :
    ∀ T : Set (I → F), ν (M.mulVec '' T) = c * ν T := by
  let g := GeneralLinearGroup.mkOfDetNeZero M nz
  let e : (I → F) ≃ₜ+ (I → F) := {
    toFun := M.mulVec
    invFun := (g⁻¹).val.mulVec
    left_inv := fun x => by
      change (g⁻¹).val *ᵥ g.val *ᵥ x = x
      rw [mulVec_mulVec,Units.inv_mul,one_mulVec]
    right_inv := fun x => by
      change g.val *ᵥ (g⁻¹).val *ᵥ x = x
      rw [mulVec_mulVec,Units.mul_inv,one_mulVec]
    map_add' := M.mulVec_add
    continuous_toFun := continuous_const.matrix_mulVec continuous_id
    continuous_invFun := continuous_const.matrix_mulVec continuous_id }
  have eq (T : Set (I → F)) : ν (M.mulVec '' T) = addEquivAddHaarChar e * ν T := by
    have t := addEquivAddHaarChar_smul_preimage ν (X := e '' T) e
    rw [Set.preimage_image_eq _ e.injective,ENNReal.smul_def,smul_eq_mul] at t
    exact t.symm
  have f := (ENNReal.mul_left_inj (op.measure_pos ν ne).ne' cp.measure_lt_top.ne).mp
    ((eq S).symm.trans scale)
  intro T
  rw [eq,f]

include h in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem diagonal_scale (d : I → F) (nz : (diagonal d).det ≠ 0) :
    let ν := Measure.pi (fun _ : I => μ)
    ∀ T : Set (I → F), ν ((diagonal d).mulVec '' T) = v (diagonal d).det * ν T := by
  intro ν
  let S := Set.univ.pi fun _ : I => (O : Set F)
  have ne (i : I) : d i ≠ 0 := by
    rw [det_diagonal] at nz
    exact Finset.prod_ne_zero_iff.mp nz i (Finset.mem_univ _)
  apply one_test ν _ nz _ S (isOpen_set_pi (Set.finite_univ) fun _ _ => h.opened)
    (isCompact_univ_pi fun _ => h.compact) ⟨0,fun _ _ => O.zero_mem⟩
  have image : (diagonal d).mulVec '' S =
      Set.univ.pi (fun i => (d i * ·) '' (O : Set F)) := by
    ext y
    constructor
    · rintro ⟨x,hx,rfl⟩ i _
      exact ⟨_,hx i trivial,(mulVec_diagonal d x i).symm⟩
    intro hy
    choose x hx e using fun i => hy i (Set.mem_univ i)
    exact ⟨x,fun i _ => hx i,funext fun i => (mulVec_diagonal d x i).trans (e i)⟩
  rw [image,det_diagonal,map_prod,Measure.pi_pi,Measure.pi_pi]
  simp_rw [h.scale _ (ne _)]
  rw [Finset.prod_mul_distrib]
  exact congrArg (· * _) (map_prod ENNReal.ofNNRealHom (fun i => v (d i)) _).symm

include h in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem shear_scale (t : TransvectionStruct I F) :
    let ν := Measure.pi (fun _ : I => μ)
    ∀ T : Set (I → F), ν (t.toMatrix.mulVec '' T) = v t.toMatrix.det * ν T := by
  intro ν
  let S := {x : I → F | ∀ i, x i ∈ O} ∩ ((fun x : I → F => t.c * x t.j) ⁻¹' (O : Set F))
  have cont : Continuous (fun x : I → F => t.c * x t.j) :=
    continuous_const.mul (continuous_apply _)
  have op : IsOpen S := by
    apply IsOpen.inter _ (h.opened.preimage cont)
    rw [Set.ofPred_forall]
    exact isOpen_iInter_of_finite fun _ => h.opened.preimage (continuous_apply _)
  have cp : IsCompact S := by
    have e : {x : I → F | ∀ i, x i ∈ O} = Set.univ.pi fun _ => (O : Set F) := by
      ext; simp [Set.mem_pi]
    apply IsCompact.inter_right _ (h.compact.isClosed.preimage cont)
    rw [e]
    exact isCompact_univ_pi fun _ => h.compact
  apply one_test ν _ (by rw [t.det]; exact one_ne_zero) _ S op cp
    ⟨0,fun _ => O.zero_mem,by simp⟩
  have step (a : F) (x : I → F) (hx : x ∈ S) (ha : a * x t.j ∈ O) :
      transvection t.i t.j a *ᵥ x ∈ S := by
    rw [transvection,add_mulVec,one_mulVec,single_mulVec]
    constructor
    · intro i
      rw [Pi.add_apply]
      apply O.add_mem (hx.1 i)
      by_cases e : i = t.i
      · simpa only [e,Function.update_self] using ha
      simp [e]
    simpa [t.hij.symm] using hx.2
  have e : t.toMatrix.mulVec '' S = S := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr fun x hx => step t.c x hx hx.2) ?_
    intro x hx
    refine ⟨_,step (-t.c) x hx (by rw [neg_mul]; exact O.neg_mem hx.2),?_⟩
    change transvection t.i t.j t.c *ᵥ transvection t.i t.j (-t.c) *ᵥ x = x
    rw [mulVec_mulVec,transvection_mul_transvection_same _ _ t.hij,add_neg_cancel,
      transvection_zero,one_mulVec]
  rw [e,t.det,map_one,ENNReal.coe_one,one_mul]

include h in
set_option maxHeartbeats 1200000 in
set_option synthInstance.maxHeartbeats 300000 in
set_option maxRecDepth 6000 in
theorem linear_scale (M : Matrix I I F) (nz : M.det ≠ 0) :
    let ν := Measure.pi (fun _ : I => μ)
    ∀ T : Set (I → F), ν (M.mulVec '' T) = v M.det * ν T := by
  intro ν
  refine diagonal_transvection_induction_of_det_ne_zero
    (fun A => ∀ T : Set (I → F), ν (A.mulVec '' T) = v A.det * ν T)
    M nz (diagonal_scale h) (shear_scale h) ?_
  intro A B _ _ a b s
  rw [show (A*B).mulVec = A.mulVec ∘ B.mulVec from funext fun x => (mulVec_mulVec x A B).symm,
    Set.image_comp,a,b,det_mul,map_mul,ENNReal.coe_mul,mul_assoc]

end Haar

end LFInfra.ParabolicEisensteinTheta
end
