import Conjectures.TriangleLogSaving.Bn03.BoxBound
import Conjectures.TriangleLogSaving.Bn03.BoxSeries

/-! Combine box averages on the left and right edges of the same rectangle. -/

noncomputable section
namespace WindowBN

open VariationBI Box

/-- The same constant applies to every frequency and every allowed
translation. Only the strip within the indicated height is used. -/
theorem boxes (a : ℝ) (ha : 0 < a) :
    ∃ A : ℝ, 0 < A ∧ ∀ (P : ℕ → Bool) (D : ℂ → ℂ) (σ M L : ℝ) (n : ℕ),
      0 < σ → σ ≤ 4 → 0 ≤ M → 0 ≤ L → 1 ≤ n →
      (∀ s : ℂ, σ ≤ s.re → s.re ≤ 4 → |s.im| ≤ 9/10*(n:ℝ) →
        DifferentiableAt ℂ D s ∧ ‖D s‖ ≤ M) →
      LSeriesSummable (fun m => (delta P m : ℂ)) 4 →
      (∀ s : ℂ, s.re = 4 → |s.im| ≤ 9/10*(n:ℝ) →
        D s = LSeries (fun m => (delta P m : ℂ)) s) →
      LeftBound D σ n L → Basic P n a (A*(L + M / (n:ℝ))) := by
  refine ⟨cost a, cost_pos ha, ?_⟩
  intro P D σ M L n hs hs' hm hl hn hd hsum he hleft
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn0 : 0 < (n : ℝ) := by linarith
  have hnz : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hh : 0 < a*n := mul_pos ha hn0
  let R := 9/10*(n : ℝ)
  let f := fun z : ℂ => D z * (n : ℂ)^z
  have hf (z : ℂ) (hz : σ ≤ z.re) (hz' : z.re ≤ 4) (ht : |z.im| ≤ R) :
      DifferentiableAt ℂ f z :=
    (hd z hz hz' ht).1.mul (differentiableAt_id.const_cpow (Or.inl hnz))
  obtain ⟨F, hc, hF⟩ := extension hs' (show 0 ≤ R by unfold R; positivity)
    (fun z hz hz' ht => (hf z hz hz' ht).continuousAt)
  have hr := rect_initial hh.le hF hf
  have hzero (x t : ℝ) (hx : σ ≤ x) (hx' : x ≤ 4) (ht : |t| ≤ R) :
      ‖F (x,t)‖ ≤ M*(n : ℝ)^4 := by
    rw [hF x t hx hx' ht]
    change ‖D (vert x t) * (n : ℂ)^(vert x t)‖ ≤ _
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos (show 0 < n from hn), vert_re]
    refine mul_le_mul (hd _ (by simpa using hx) (by simpa using hx') (by simpa using ht)).2
      ?_ (by positivity) hm
    simpa using Real.rpow_le_rpow_of_exponent_le hn'
      (show x ≤ (4:ℕ) by norm_num; exact hx')
  have hfirst (t : ℝ) (ht : |t| + a*n ≤ R) : ‖avg (a*n) F (σ,t)‖ ≤ L/(2*a) := by
    rw [avg_eq hF le_rfl hs' hh.le ht, norm_div, norm_den hh]
    have hb : -(9/10)*(n : ℝ) ≤ t - a*n := by
      unfold R at ht
      linarith [neg_le_abs t]
    have he' : t + a*n ≤ 9/10*(n : ℝ) := by
      unfold R at ht
      linarith [le_abs_self t]
    refine (div_le_div_of_nonneg_right (hleft _ _ hb (by linarith) he')
      (by positivity : 0 ≤ 2*(a*n))).trans_eq ?_
    field_simp
  have he' (t : ℝ) (ht : |t| ≤ R) :
      F (4,t) = LSeries (fun m => (delta P m : ℂ)) (vert 4 t) * (n : ℂ)^(vert 4 t) := by
    rw [hF 4 t hs' le_rfl ht]
    unfold f
    rw [he _ (by simp) (by simpa using ht)]
  intro k hk hk' u hu
  have ht : |u*n| + k*(a*n) ≤ R := by
    rw [abs_mul, abs_of_pos hn0, ← mul_assoc, ← add_mul]
    exact mul_le_mul_of_nonneg_right hu hn0.le
  refine ⟨run (a*n) F k (4,u*n), ?_, ?_⟩
  · simpa only [arg, phase, mul_assoc] using run_series hh hn hsum he' k (u*n) ht
  · exact (run_bound ha hn' hs hm hl hc hr hzero hfirst k 4 (u*n) hs' le_rfl ht).trans
      (cost_bound ha hn' hl hm k hk hk')

end WindowBN
end
