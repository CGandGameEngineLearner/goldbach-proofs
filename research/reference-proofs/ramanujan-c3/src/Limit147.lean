import Scale147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

variable (g : ℕ → L) (s : ℕ → ℝ) (Y : Square m)
  (hs : Tendsto s atTop (𝓝 0))
  (hy : Tendsto (fun n => s n • (g n).val.val) atTop (𝓝 Y))

include hy in
theorem limit_comm (P : Square m) (hc : ∀ x ∈ L, P * x.val = x.val * P) :
    P * Y = Y * P := by
  refine tendsto_nhds_unique (tendsto_const_nhds.mul hy) ((hy.mul tendsto_const_nhds).congr ?_)
  intro n
  rw [Matrix.smul_mul,Matrix.mul_smul,hc _ (g n).property]

include hy hs in
theorem limit_det (P : Square m) (hp : KernelProjection Y P)
    (hc : ∀ x ∈ L, P * x.val = x.val * P)
    (hd : ∀ x ∈ L, ‖(block P x.val).det‖ = 1) : Y = 0 := by
  by_contra hn
  have e := (limit_comm g s Y hy P hc).trans hp.1
  have ht : Continuous (fun T => ‖(block P T).det‖) := by
    unfold block
    exact (continuous_const.add (continuous_const.mul continuous_id)).matrix_det.norm
  have h : ‖(block P Y).det‖ = ‖(block P ((0 : ℝ) • 1)).det‖ := by
    refine tendsto_nhds_unique (ht.continuousAt.tendsto.comp hy)
      ((ht.continuousAt.tendsto.comp (hs.smul tendsto_const_nhds)).congr ?_)
    intro n
    simp only [Function.comp_apply]
    have c : P * (s n • (1 : Square m)) = (s n • (1 : Square m)) * P := by
      rw [Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_one,Matrix.one_mul]
    have a := det_block_mul _ _ (g n).val.val (idempotent hp) c
    rw [Matrix.smul_mul,Matrix.one_mul,hd _ (g n).property,mul_one] at a
    exact a.symm
  rw [zero_smul,block,block,Matrix.mul_zero,add_zero,projection_singular hp hn,norm_zero,
    Matrix.sub_mul,Matrix.one_mul,e,sub_zero,add_comm P,norm_eq_zero] at h
  exact sum_invertible hp e h

#print axioms limit_det
