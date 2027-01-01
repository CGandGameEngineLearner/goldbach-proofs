import Conjectures.EdgePublic.FerroTwoRootClustering.Test
import Conjectures.EdgePublic.FerroTwoRootClustering.PolMatch
import Conjectures.EdgePublic.FerroTwoRootClustering.Uniform

noncomputable section
namespace FTOD.Two
open Filter Finset Axis Press Root Matrix NormedSpace
open scoped Classical Topology

variable {β m v α t x : ℝ} {r l : ℕ} {z : Z} {J : Type} [Fintype J]

def obsZ (r l : ℕ) (β m : ℝ) (q : ℕ) :=
  thermal l β (pol (boxSites r l) m q * az (boxSites r l))

def obsP (r l : ℕ) (β m : ℝ) (q : ℕ) :=
  thermal l β (pol (boxSites r l) m q)

lemma test_readout (h : r ≤ l) (β m : ℝ) (q : ℕ) (e : Pairs r J) (t v : ℝ) :
    thermal l β (pol (boxSites r l) m q * lift h (testM e t v)) / V r =
      t * obsZ r l β m q + v * phase h β m q e := by
  rw [testM,map_add,map_smul,map_smul,lift_spinM,mul_add,Matrix.mul_smul,Matrix.mul_smul,
    heat_add,thermal_smul,thermal_smul,obsZ,az,Matrix.mul_smul,thermal_smul,phase,boxSites_card h]
  ring

lemma local_test (hvar : Variation β) (hb : 0 < β) (hg : Mag β m)
    (h : r ≤ l) (q : ℕ) {e : Pairs r J} (hj : Joins z r e)
    (ht : 0 < t) (hta : t ≤ α) (ha : α ≤ 1/1000)
    (hx : 0 < x) (hxr : x ≤ 1/2000) (hv : v = t*α^2*x ∨ v = -(t*α^2*x)) :
    t * obsZ r l β m q + v * phase h β m q e ≤
      obsP r l β m q * (v * bond r β t (md r z)/2 + charge α x*t/2 +
        (value β t r-value β 0 r)) + (12 * β * ((r:ℝ)+3)^2 + 1)/(V r:ℝ) := by
  obtain ⟨hm,hu⟩ := mag_range hb hg
  have hc : Commute (spinM (X r)) (testM e t v) := by
    apply Commute.add_right ((Commute.refl _).smul_right _)
    apply Commute.smul_right
    exact Commute.sum_right _ _ _ fun i _ => (spin_commute (pairSwap e i)).symm
  have hh := hvar h (testM e t v) (test_sym e t v) _ (pol_pos _ _ _) (pol_le _ hm hu _)
    (pol_lift h m q) (pol_lift_heat _ _ _ _) (pol_lift_comm h hc _ _)
  rw [← test_readout]
  refine (div_le_div_of_nonneg_right hh (volume_pos r).le).trans ?_
  rw [add_div,mul_div_assoc]
  exact add_le_add (mul_le_mul_of_nonneg_left (cost_read hj hb ht hta ha hx hxr hv)
    (thermal_nonneg hb (pol_pos _ _ _))) le_rfl

private lemma sandwich {a b d w p v g f C : ℝ}
    (hh : a + v*b ≤ p*(v*w/2+C) + g) (hw : |w| ≤ 1) :
    f * (v*(d-w)/2) ≤
      p*C + g - a - v*(b-f*d/2) + |p-f| * |v|/2 := by
  have h : (p-f)*v*w ≤ |p-f| * |v| := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_mul]
    exact mul_le_of_le_one_right (by positivity) hw
  linarith only [hh,h]

theorem compare_sequence (s : Scale) (hvar : Variation β) (hb : 0 < β)
    (hg : Mag β m) (hs : s.SquareFloor β m)
    (q : ℕ) {J : ℕ → Type} [∀ n, Fintype (J n)]
    (e : ∀ n, Pairs (s.r n) (J n)) (hj : ∀ n, Joins z (s.r n) (e n))
    (ht : 0 < t) (hta : t ≤ α) (ha : α ≤ 1/1000)
    (hx : 0 < x) (hxr : x ≤ 1/2000) (hv : v = t*α^2*x ∨ v = -(t*α^2*x))
    {δ : ℝ} (hd : charge α x*t/2 + (limit β t - limit β 0) - t*picked m q < δ) :
    ∀ᶠ n in atTop,
      v * (bond (s.l n) β 0 (md (s.l n) z) - bond (s.r n) β t (md (s.r n) z))/2 < δ := by
  have hP := pol_mass s hb hg hs q
  have hZ := pol_z s hb hg hs q
  have hM := pol_match s hb hg hs q z e hj
  have hF := fee_pos (mag_range hb hg).1 q
  have he := ((((hP.mul (((value_limit hb t).sub (value_limit hb 0)).comp s.grows
    |>.const_add (charge α x*t/2))).add ((surface β).comp s.grows)).sub
    (hZ.const_mul t)).sub (hM.const_mul v)).add
    ((((hP.sub_const (fee m q)).abs).mul_const |v|).div_const 2)
  have hi : fee m q * (charge α x*t/2 + (limit β t - limit β 0)) + 0 -
      t * (fee m q * picked m q) - v*0 + |fee m q-fee m q| * |v|/2 < fee m q*δ := by
    rw [sub_self,abs_zero]
    linarith only [mul_lt_mul_of_pos_left hd hF]
  filter_upwards [he.eventually (gt_mem_nhds hi)] with n hn
  have hw : |bond (s.r n) β t (md (s.r n) z)| ≤ 1 :=
    (mean_abs hb (Patch.trans 0 (md (s.r n) z)) t).trans (Patch.trans_norm _ _)
  apply lt_of_mul_lt_mul_left _ hF.le
  have hl := local_test hvar hb hg (s.le n) q (hj n) ht hta ha hx hxr hv
  rw [add_assoc (v*_/2)] at hl
  exact (sandwich (f:=fee m q) (d:=bond (s.l n) β 0 (md (s.l n) z)) hl hw).trans_lt hn

end FTOD.Two
