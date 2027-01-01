import NormalLie135
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open Matrix Integration
variable {F : Type} [Field F] {n m r : ℕ} {G : QuasiSplitModel F n}
  {B : MatrixFrame F m} {D : BasedDual G B r}
  {T : TorusChart r (neutral B)} {b : Weight r} {u v : ℂ → GLPoints m ℂ}

variable {U : Subgroup (GLPoints m ℂ)} {Y : Square m}

theorem rootless_fixed (hc : ZClosed U) (hl : U ≤ neutral B)
    (ht : ∀ t, ∀ x ∈ U, T.t t * x * (T.t t)⁻¹ ∈ U)
    (h : ∀ b, ¬ Positive T U b) (hy : Y ∈ lieSpace U) (t : SplitPoints r ℂ) :
    actMatrix (T.t t) Y = Y := by
  let A := orbitExpansion T Y
  rw [A.matrix_sum]
  refine Eq.trans ?_ A.total.symm
  apply Finset.sum_congr rfl
  intro b hb
  have k := normal_component A ht hy b hb
  by_cases e : b = 0
  · simp [e,weightCharacter,wtEval]
  by_cases hz : A.coeff b = 0
  · simp [hz]
  have hr := nonzero_weight_root (T := T) (lie_mono _ _ hl k) hz b e (fun s => A.eigen s b hb)
  exact (h b ⟨_,hr.1,hr.2.1,hr.2.2.1,subgroup_exp hc k,hr.2.2.2.2⟩).elim

open scoped Matrix.Norms.Operator
theorem fixed_uni_zero (hc : ZClosed U) (hl : U ≤ neutral B) (hu : AllUnipotent U)
    (hy : Y ∈ lieSpace U) (he : ∀ t, actMatrix (T.t t) Y = Y) : Y = 0 := by
  have h (z : ℂ) : expMatrix Y z = 1 := by
    have comm (t) : Commute (asGL m (T.t t)).val (lin Y) := by
      have e := congrArg (fun M : Square m => M * (T.t t).val) (he t)
      simp only [actMatrix,mul_assoc,Units.inv_mul,mul_one] at e
      change lin (T.t t).val * lin Y = lin Y * lin (T.t t).val
      rw [← map_mul,← map_mul,e]
    obtain ⟨t,ht⟩ := exp_in_torus (T := T) (lie_tangent (lie_mono _ _ hl hy)) comm z
    have e : T.t t = expMatrix Y z := (asGL m).eq_symm_apply.mpr ht
    exact e.symm.trans (torus_unipotent t (hu _ (e.symm ▸ subgroup_exp hc hy z)))
  have d := expMatrix_deriv Y
  simp_rw [h] at d
  exact d.unique (hasDerivAt_const _ _)

#print axioms rootless_fixed
#print axioms fixed_uni_zero
