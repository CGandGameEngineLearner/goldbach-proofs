import Conjectures.EdgePublic.FerroCycleDensityMagnetization.WordMatch
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Cost

noncomputable section
namespace FTOD.CD
open Filter Matrix Axis Equiv Finset NormedSpace Two Press
open scoped Topology Classical
variable {l r w : ℕ} {β m t d v δ : ℝ}

lemma readout (h : r ≤ l) (β m : ℝ) (q : ℕ) (p : Letter w) (t v : ℝ) :
    thermal l β (pol (boxSites r l) m q * lift h (tilted_test p r t v)) / V r =
      t * obsZ r l β m q + v * phaseW h β m q p := by
  rw [tilted_test,map_add,map_smul,map_smul,lift_spinM,mul_add,Matrix.mul_smul,Matrix.mul_smul,
    heat_add,thermal_smul,thermal_smul,obsZ,az,Matrix.mul_smul,thermal_smul,phaseW,boxSites_card h]
  ring

lemma test (hb : 0 < β) (hg : Mag β m) (h : r ≤ l) (q : ℕ) (p : Letter w) (t v : ℝ) :
    t * obsZ r l β m q + v * phaseW h β m q p ≤
      obsP r l β m q * (cost p r β t v + (value β t r-value β 0 r)) +
      (12 * β * ((r:ℝ)+3)^2 + 1)/(V r:ℝ) := by
  obtain ⟨hm,hu⟩ := mag_range hb hg
  have hc : Commute (spinM (X r)) (tilted_test p r t v) :=
    ((Commute.refl _).smul_right _).add_right ((tile_comm p).symm.smul_right _)
  have hd : (tilted_test p r t v)ᵀ = tilted_test p r t v := by
    rw [tilted_test,transpose_add,transpose_smul,transpose_smul,Lee.spinM_symm,tile_sym]
  have hh := thermal_lift h hb (tilted_test p r t v) hd _ (pol_pos _ _ _) (pol_le _ hm hu _)
    (pol_lift h m q) (pol_lift_heat _ _ _ _) (pol_lift_comm h hc _ _)
  rw [← readout]
  refine (div_le_div_of_nonneg_right hh (volume_pos r).le).trans ?_
  rw [add_div,mul_div_assoc,test_cost p hb]
  exact le_rfl

private lemma rearrange {a b p c g z : ℝ} (hp : 0 < p)
    (h : a + v*b ≤ p*(c+z) + g) (D : ℝ) :
    v * D - c ≤ z + (g - a - v * (b-p*D))/p := by
  rw [← sub_le_iff_le_add',le_div_iff₀ hp]
  linarith only [h]

lemma compare_word (p : Letter w) (hb : 0 < β) (hg : Mag β m)
    (q : ℕ) (t v : ℝ) (hd : limit β t - limit β 0 - t*picked m q < δ) :
    ∀ᶠ r in atTop, w+3 ∣ r+3 → ∀ᶠ l in atTop,
      v * (obs p l β / V w) - cost p r β t v < δ := by
  by_contra! h
  let P (r l : ℕ) := w+3 ∣ r+3 ∧ δ ≤ v * (obs p l β / V w) - cost p r β t v
  have hf : ∃ᶠ r in atTop, ∃ᶠ l in atTop, P r l :=
    h.mono fun _ hi => hi.2.mono fun _ hj => ⟨hi.1,hj⟩
  have hv : Variation β := fun hr => thermal_lift hr hb
  obtain ⟨s,hs,hbad⟩ := scales hv hb hg P hf
  have hp := pol_mass s hb hg hs q
  have hz := pol_z s hb hg hs q
  have hm := tile_match s hb hg hs q p (fun i => (hbad i).1)
  have hF := fee_pos (mag_range hb hg).1 q
  have he : Tendsto (fun n => obsP (s.r n) (s.l n) β m q * (obs p (s.l n) β / V w) -
      fee m q * obs p (s.l n) β / V w) atTop (𝓝 0) := by
    have hh := (hp.sub_const (fee m q)).abs.div_const (V w : ℝ)
    rw [sub_self,abs_zero,zero_div] at hh
    apply squeeze_zero_norm _ hh
    intro n
    rw [Real.norm_eq_abs,← mul_div_assoc,← sub_div,← sub_mul,abs_div,abs_mul,Nat.abs_cast]
    exact div_le_div_of_nonneg_right
      (mul_le_of_le_one_right (abs_nonneg _) (word_bound hb _)) (Nat.cast_nonneg _)
  have hM := hm.sub he
  rw [sub_zero] at hM
  have hlim := (((value_limit hb t).sub (value_limit hb 0)).comp s.grows).add
    (((((surface β).comp s.grows).sub (hz.const_mul t)).sub
      (hM.const_mul v)).div hp hF.ne')
  have hh : limit β t-limit β 0 + (0-t*(fee m q*picked m q)-v*0)/fee m q < δ := by
    rw [show (0-t*(fee m q*picked m q)-v*0)/fee m q = -(t*picked m q) by field_simp;ring]
    exact hd
  obtain ⟨i,hp',hi⟩ := ((hp.eventually (lt_mem_nhds hF)).and
    (hlim.eventually (gt_mem_nhds hh))).exists
  have he' := rearrange hp' (test hb hg (s.le i) q p t v) (obs p (s.l i) β / V w)
  simp only [Function.comp_apply,sub_sub_sub_cancel_right] at hi
  exact (hbad i).2.not_gt (he'.trans_lt hi)

end FTOD.CD
