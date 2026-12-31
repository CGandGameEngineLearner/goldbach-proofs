import Conjectures.TriangleLogSaving.Gi02.PriorInside
import Conjectures.TriangleLogSaving.Gi02.PriorMert

-- Adapted from our own GI01 proof (allezgavin), with the original credits.
-- Uses our GH08 curves and the OpenAI JointDickman Mertens estimate via Mert.
open Finset Filter Real DR AreaH
open scoped Topology Classical
noncomputable section
namespace FArc

private theorem shape (j : Bool) :
    ContinuousOn (curve j) (Set.Icc (3/10) (13/25)) ∧
    (∀ t ∈ Set.Icc (3/10:ℝ) (13/25), |curve j t| ≤ 4) ∧
    (MonotoneOn (curve j) (Set.Icc (3/10) (13/25)) ∨
      AntitoneOn (curve j) (Set.Icc (3/10) (13/25))) := by
  have den (t : ℝ) (ht : t ∈ Set.Icc (3/10:ℝ) (13/25)) : 0 < 1-t :=
    by linarith [ht.2]
  have arg (t : ℝ) (ht : t ∈ Set.Icc (3/10:ℝ) (13/25)) : 0 < 3-4*t :=
    by linarith [ht.2]
  cases j
  · simp only [curve, Bool.false_eq_true, ↓reduceIte]
    refine ⟨continuousOn_const.div (continuousOn_const.sub continuousOn_id)
      (fun t ht => (den t ht).ne'), ?_, Or.inl ?_⟩
    · intro t ht
      rw [abs_of_pos (one_div_pos.mpr (den t ht)), div_le_iff₀ (den t ht)]
      linarith [ht.2]
    intro x _ y hy hxy
    exact one_div_le_one_div_of_le (den y hy) (by linarith)
  simp only [curve, ↓reduceIte]
  refine ⟨((continuousOn_const.sub (continuousOn_const.mul continuousOn_id)).log
    (fun t ht => (arg t ht).ne')).div (continuousOn_const.sub continuousOn_id)
    (fun t ht => (den t ht).ne'), ?_, Or.inr ?_⟩
  · intro t ht
    rw [abs_div, abs_of_pos (den t ht), div_le_iff₀ (den t ht)]
    have ha := log_le_sub_one_of_pos (inv_pos.mpr (arg t ht))
    rw [log_inv] at ha
    have hb : (3-4*t)⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ (arg t ht)).mpr (by linarith [ht.2])
    exact abs_le.mpr ⟨by linarith [ht.2], by linarith [log_le_sub_one_of_pos (arg t ht)]⟩
  intro x hx y hy hxy
  have ha := log_le_sub_one_of_pos (div_pos (arg y hy) (arg x hx))
  rw [log_div (arg y hy).ne' (arg x hx).ne', le_sub_iff_add_le,
    le_div_iff₀ (arg x hx)] at ha
  have hb : log (3-4*y) - log (3-4*x) ≤ -2*(y-x) := by
    apply le_of_mul_le_mul_right _ (arg x hx)
    nlinarith only [ha, mul_nonneg (sub_nonneg.mpr hxy) (show 0 ≤ 2-(3-4*x) by linarith [hx.1])]
  simp only [curve, ↓reduceIte]
  rw [div_le_div_iff₀ (den y hy) (den x hx)]
  have hc : log (3-4*x) ≤ 2*(1-x) := by linarith [log_le_sub_one_of_pos (arg x hx), hx.1]
  nlinarith only [mul_le_mul_of_nonneg_right hb (den x hx).le,
    mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr hxy)]

theorem outside : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ (hi j : Bool) (η : ℝ), |η| ≤ margin n →
    |(∑ p ∈ part n hi η, 1/(p:ℝ)*curve j (lv n p)) - main hi j| ≤ C/log n := by
  obtain ⟨C,hC,H⟩ := mertQ
  refine ⟨16*C + 64*log 8, by positivity, ?_⟩
  filter_upwards [H, (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
    (eventually_ge_atTop (100 * log 8))] with n hn h8
  change 100 * log 8 ≤ log n at h8
  have hl : 0 < log n := lt_of_lt_of_le (by positivity) h8
  intro hi j η hη
  obtain ⟨elo,ehi⟩ := abs_le.mp (hη.trans
    (show margin n ≤ 1/100 from (div_le_iff₀ hl).2 (by linarith)))
  have hr : leftE hi ∈ Set.Icc (3/10:ℝ) (13/25) ∧
      rightE hi ∈ Set.Icc (3/10:ℝ) (13/25) ∧
      leftE hi + η ∈ Set.Icc (3/10:ℝ) (13/25) ∧
      rightE hi - η ∈ Set.Icc (3/10:ℝ) (13/25) ∧
      leftE hi + η ≤ rightE hi - η := by
    cases hi <;> simp only [leftE, rightE, Bool.false_eq_true, ↓reduceIte, Set.mem_Icc] <;>
      repeat' first | apply And.intro | linarith
  obtain ⟨ha,hb,hx,hy,hxy⟩ := hr
  obtain ⟨hf,hd,hm⟩ := shape j
  have he := shiftApprox n _ _ _ _ (C/log n) 4 (curve j) ha hb (by norm_num) (by norm_num)
    (by positivity) (by norm_num) hf hd hm hn _ _ hx hy
  rw [max_eq_right hxy, add_sub_cancel_left, sub_right_comm, sub_self, zero_sub, abs_neg] at he
  apply he.trans
  unfold margin at hη
  rw [add_div, mul_div_assoc, mul_div_assoc]
  linarith only [hη]

end FArc
