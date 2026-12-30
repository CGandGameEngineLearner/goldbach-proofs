import Orthogonal151
namespace ResearchSupport.Defs.Ramanujan.C3
open GroupModel Field Module Integration
noncomputable section
namespace JointSelection
variable {I J A : Type}

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
open scoped InnerProductSpace

theorem one_block {u : Finset A} {x : A → E} (h : Orthogonal u x)
    {s : Finset I} {t : Finset J} {T : I → End ℂ E} {U : J → End ℂ E}
    {c : I → ℂ} {d : J → ℂ} {v : A → I → ℂ} {w : A → J → ℂ}
    (hv : EigenOn s u x T v) (hw : EigenOn t u x U w)
    {ε η : ℝ} (he : 0 < ε) (ht : 0 < η)
    (e : residual s T c (∑ a ∈ u, x a) < (ε/3)^2 * ‖∑ a ∈ u, x a‖ ^ 2)
    (f : residual t U d (∑ a ∈ u, x a) < (η/3)^2 * ‖∑ a ∈ u, x a‖ ^ 2) :
    ∃ a ∈ u, x a ≠ 0 ∧ error s (v a) c < ε^2 ∧ error t (w a) d < η^2 := by
  rw [residual_sum h _ _ _ _ hv,parseval h] at e
  rw [residual_sum h _ _ _ _ hw,parseval h] at f
  obtain ⟨a,ha,hm,hv',hw'⟩ := common_index u (fun a => ‖x a‖^2)
    (fun a => error s (v a) c) (fun a => error t (w a) d) he ht
    (fun _ => sq_nonneg _) (fun _ => error_nonneg _ _ _) (fun _ => error_nonneg _ _ _) e f
  exact ⟨a,ha,fun k => by simp [k] at hm,hv',hw'⟩

theorem truncate (s : Finset I) (T : I → End ℂ E) (c : I → ℂ)
    (hc : ∀ i ∈ s, Continuous (T i)) {f : E} (hf : f ≠ 0)
    (he : ∀ i ∈ s, T i f = c i • f) {D : Set E} (hd : f ∈ closure D)
    {ε : ℝ} (hp : 0 < ε) :
    ∃ b ∈ D, b ≠ 0 ∧ residual s T c b < (ε/3)^2 * ‖b‖^2 := by
  have k : Continuous (residual s T c) := by
    unfold residual
    exact continuous_finsetSum _ fun i hi =>
      ((hc i hi).sub (continuous_const.smul continuous_id)).norm.pow _
  have h : IsOpen {b : E | residual s T c b < (ε/3)^2 * ‖b‖^2} :=
    isOpen_lt k (by fun_prop)
  have hz : residual s T c f = 0 := by
    exact Finset.sum_eq_zero fun i hi => by rw [he i hi,sub_self,norm_zero];norm_num
  have hmem : f ∈ {b : E | residual s T c b < (ε/3)^2 * ‖b‖^2} := by
    change residual _ _ _ _ < _
    rw [hz]
    exact mul_pos (sq_pos_of_pos (div_pos hp (by norm_num : (0:ℝ) < 3))) (sq_pos_of_pos (norm_pos_iff.mpr hf))
  obtain ⟨b,hb,ha⟩ := mem_closure_iff.mp hd _ h hmem
  refine ⟨b,ha,?_,hb⟩
  intro e
  simp [e,residual] at hb

#print axioms one_block
#print axioms truncate
