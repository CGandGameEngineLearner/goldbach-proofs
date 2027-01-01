import Kernel147
namespace ResearchSupport.Defs.Ramanujan.C3.PinForm
open GroupModel Field Module Integration Matrix Filter Topology
open scoped Matrix.Norms.Elementwise
noncomputable section
open Reynolds
variable {m : ℕ} {L : Subgroup (GLPoints m ℂ)}

theorem scaled_limit (h : ¬ Uniform L) :
    ∃ (g : ℕ → L) (s : ℕ → ℝ) (Y : Square m), Y ≠ 0 ∧
      Tendsto s atTop (𝓝 0) ∧ Tendsto (fun n => s n • (g n).val.val) atTop (𝓝 Y) := by
  have he (n : ℕ) : ∃ a : L, (n : ℝ) < ‖a.val.val‖ := by
    by_contra! hn
    exact h ⟨n,fun x hx _ _ => (Matrix.norm_apply_le_norm _).trans (hn ⟨x,hx⟩)⟩
  choose a ha using he
  let s (n : ℕ) := ‖(a n).val.val‖⁻¹
  let y (n : ℕ) := s n • (a n).val.val
  have ht : Tendsto s atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    (tendsto_atTop_mono (fun n => (ha n).le) tendsto_natCast_atTop_atTop)
  have hy (n : ℕ) : y n ∈ Metric.sphere (0 : Square m) 1 := by
    have hp := lt_of_le_of_lt (Nat.cast_nonneg n) (ha n)
    rw [Metric.mem_sphere,dist_zero_right]
    simp only [y,s,norm_smul,Real.norm_eq_abs,abs_inv,abs_norm,inv_mul_cancel₀ hp.ne']
  obtain ⟨Y,hY,b,hb,he⟩ := (isCompact_sphere (0 : Square m) 1).tendsto_subseq hy
  refine ⟨a ∘ b,s ∘ b,Y,?_,ht.comp hb.tendsto_atTop,he⟩
  intro e
  simp [e] at hY

#print axioms scaled_limit
