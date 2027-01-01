import Conjectures.EdgePublic.FerroCycleDensityMagnetization.WordCompare
import Conjectures.EdgePublic.FerroCycleDensityMagnetization.Normalize

noncomputable section
namespace FTOD.CD
open Filter Finset Two Press
open scoped Topology Classical
variable {β m : ℝ}

lemma select_field (hb : 0 < β) (hg : Mag β m) {a : ℝ} (ha : 0 < a) :
    ∃ (t : ℝ) (q : ℕ), 0 < t ∧ t ≤ 1 ∧
      limit β t - limit β 0 - t*picked m q < a*t := by
  obtain ⟨q,hq⟩ := ((picked_limit m).eventually
    (lt_mem_nhds (show m-a/2 < m by linarith))).exists
  obtain ⟨P,hP,hs⟩ := hg
  obtain ⟨t,ht,ht',h⟩ := Slope.small hs (half_pos ha)
  refine ⟨t,q,ht,ht'.le,?_⟩
  have eq (u : ℝ) : P u = limit β u - 3*β/2 :=
    tendsto_nhds_unique (hP u) ((value_limit hb u).sub_const _)
  have hu := (div_lt_iff₀ ht).mp (sub_lt_iff_lt_add.mp (abs_lt.mp h).2)
  rw [eq,eq] at hu
  linarith only [hu,mul_lt_mul_of_pos_left hq ht]

private lemma triangle {n a b A B d t ε : ℝ}
    (ha : d*t*(a/n)-A < ε/8*d/n*t) (hb : -(d*t)*(b/n)-B < ε/8*d/n*t)
    (hc : A+B ≤ 2*(ε/8)*(d*t)/n) (hd : 0 < d) (ht : 0 < t)
    (hn : 0 < n) (he : 0 < ε) : a-b < ε := by
  apply lt_of_mul_lt_mul_left _ (show 0 ≤ d*t/n by positivity)
  field_simp at ha hb hc
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_lt_div_iff_of_pos_right hn]
  linarith only [ha,hb,hc,show 0 < ε*d*t by positivity,he]

theorem static_limit (hb : 0 < β) (hg : Mag β m) : Static β := by
  apply normalize_limit
  intro w p
  apply cauchySeq_tendsto_of_complete
  refine Metric.cauchySeq_iff.mpr fun ε he => ?_
  obtain ⟨d,hd,hc⟩ := choose_cost p (by positivity : 0 < ε/8)
  have hw := volume_pos w
  obtain ⟨t,q,ht,ht',h⟩ := select_field hb hg (by positivity : 0 < ε/8*d/V w)
  obtain ⟨r,⟨hu,hv⟩,hr⟩ := select_number (by omega : 0 < w+3)
    ((compare_word p hb hg q t (d*t) h).and (compare_word p hb hg q t (-(d*t)) h))
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((hu hr).and (hv hr))
  refine ⟨N,fun i hi j hj => ?_⟩
  rw [Real.dist_eq,abs_lt]
  have hcost := hc hr hb ht ht'
  exact ⟨by linarith only [triangle (hN j hj).1 (hN i hi).2 hcost hd ht hw he],
    triangle (hN i hi).1 (hN j hj).2 hcost hd ht hw he⟩

end FTOD.CD
