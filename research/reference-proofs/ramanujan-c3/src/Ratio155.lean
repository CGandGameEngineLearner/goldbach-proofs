import Cube155
namespace ResearchSupport.Defs.Ramanujan.C3.JointSelection
open Module Filter Topology
noncomputable section
variable {r : ℕ} {I J : Type}
  {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem core_ratio (r B : ℕ) :
    Tendsto (fun m : ℕ => ((cube r m).card : ℝ) / (cube r (m+B)).card) atTop (𝓝 1) := by
  have ht : Tendsto (fun m : ℕ => 2*(m+B)+1) atTop atTop :=
    tendsto_atTop_mono (f := fun m : ℕ => m) (fun m => by omega) tendsto_id
  have hz := (tendsto_const_div_atTop_nhds_zero_nat (2*(B : ℝ))).comp ht
  have h : Tendsto (fun m : ℕ => 1 - (2*(B : ℝ))/((2*(m+B)+1 : ℕ) : ℝ)) atTop (𝓝 1) := by
    simpa only [sub_zero,Function.comp_def] using (tendsto_const_nhds (x := (1:ℝ))).sub hz
  have h' := h.pow r
  rw [one_pow] at h'
  apply h'.congr'
  filter_upwards with m
  rw [cube_card,cube_card,Nat.cast_pow,Nat.cast_pow,← div_pow]
  congr 1
  push_cast
  field_simp
  ring

theorem cube_pos (r m : ℕ) : 0 < ((cube r m).card : ℝ) := by rw [cube_card];positivity

#print axioms core_ratio
#print axioms cube_pos
