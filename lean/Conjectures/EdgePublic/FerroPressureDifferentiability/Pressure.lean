import Conjectures.EdgePublic.FerroPressureDifferentiability.Boxes

noncomputable section
namespace FTOD.Press
open Finset Filter Equiv EndWindow Axis
open scoped Classical Topology

variable {β : ℝ} {r l : ℕ}

def value (β h : ℝ) (l : ℕ) := Real.log (part l β h) / V l

private lemma abs_cut (hr : r+3 ∣ l+3) (hb : 0 < β) (h : ℝ) :
    |Real.log (part l β h) - (grid r l).card * Real.log (part r β h)| ≤
      β * (seamSet r l).card := by
  have ha (τ ρ : (X l × Fin 3) → Perm (X l))
      (he : ∀ i ∉ seamSet r l, τ i = ρ i) (hs : ∀ i, ∃ x y, τ i = swap x y) :
      Real.log (FSM.totf τ (β/2) (weight h)) ≤
        β*(seamSet r l).card + Real.log (FSM.totf ρ (β/2) (weight h)) := by
    have hi := word_total τ ρ _ he (weight h) (fun u => (weight_pos h u).le) 2
      (by norm_num) (by
        intro i _ u v
        obtain ⟨x,y,hi⟩ := hs i
        rw [hi,swap_right_push]
        exact weight_swap_le h _ _ _) (β/2) (by positivity)
    have h₁ := TailField.weight_total_pos τ (half_pos hb).le h
    have h₂ := TailField.weight_total_pos ρ (half_pos hb).le h
    have hj := Real.log_le_log h₁ hi
    rwa [Real.log_mul (Real.exp_pos _).ne' h₂.ne',Real.log_exp,div_mul_cancel₀ _ two_ne_zero] at hj
  have h₁ := ha (tau l) (layer hr) (layer_agree hr) (fun i => ⟨i.1,FSM.tip i,rfl⟩)
  have h₂ := ha (layer hr) (tau l) (fun i hi => (layer_agree hr i hi).symm)
    (fun i => ⟨i.1,_,rfl⟩)
  rw [layer_part,Real.log_pow] at h₁ h₂
  unfold part total at *
  exact abs_sub_le_iff.mpr ⟨by linarith only [h₁],by linarith only [h₂]⟩

lemma value_bound (hr : r+3 ∣ l+3) (hb : 0 < β) (h : ℝ) :
    |value β h l - value β h r| ≤ 3*β / ((r:ℝ)+3) := by
  have hm : ((seamSet r l).card:ℝ) ≤
      (grid r l).card * (3 * ((r:ℝ)+3)^2) := by
    have h1 : (seamSet r l).card ≤ (grid r l ×ˢ upperEdges r).card := card_image_le
    rw [card_product] at h1
    exact_mod_cast h1.trans (Nat.mul_le_mul_left _ (upperEdges_card _))
  have hv := grid_volume hr
  have hg : 0 < ((grid r l).card:ℝ) :=
    pos_of_mul_pos_left (hv.trans_gt (volume_pos l)) (volume_pos r).le
  have h0 := volume_pos r
  have h1 := volume_pos l
  have he : value β h r = (grid r l).card * Real.log (part r β h) / V l := by
    rw [←hv,mul_div_mul_left _ _ hg.ne'];rfl
  rw [he,value,← sub_div,abs_div,abs_of_pos h1]
  apply (div_le_div_of_nonneg_right ((abs_cut hr hb h).trans
    (mul_le_mul_of_nonneg_left hm hb.le)) h1.le).trans
  rw [← hv]
  have eq : (V r:ℝ) = ((r:ℝ)+3)^3 := by simp [V]
  rw [eq]
  apply le_of_eq
  field_simp

theorem limit_exists (hb : 0 < β) (h : ℝ) : ∃ p, Tendsto (value β h) atTop (𝓝 p) := by
  have ht : Tendsto (fun r : ℕ => 3*β / ((r:ℝ)+3)) atTop (𝓝 0) :=
    (tendsto_atTop_mono (fun r : ℕ => le_add_of_nonneg_right (a:=(r:ℝ)) (by norm_num : (0:ℝ) ≤ 3)) tendsto_natCast_atTop_atTop).const_div_atTop _
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨N,hN⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds (half_pos he)))
  refine ⟨N,fun i hi j hj => ?_⟩
  obtain ⟨l,_,h₁,h₂⟩ := extend_size i j N
  apply lt_of_le_of_lt (dist_triangle_left _ _ (value β h l))
  rw [Real.dist_eq,Real.dist_eq]
  exact (add_lt_add ((value_bound h₁ hb h).trans_lt (hN i hi))
    ((value_bound h₂ hb h).trans_lt (hN j hj))).trans_eq (add_halves _)

def limit (β h : ℝ) := limUnder atTop (value β h)

theorem value_limit (hb : 0 < β) (h : ℝ) : Tendsto (value β h) atTop (𝓝 (limit β h)) := by
  obtain ⟨p,hp⟩ := limit_exists hb h
  simpa only [limit,hp.limUnder_eq] using hp

end FTOD.Press
