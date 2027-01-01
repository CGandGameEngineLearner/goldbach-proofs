import Conjectures.EdgePublic.FerroTwoRootClustering.LocalTest
import Conjectures.EdgePublic.FerroTwoRootClustering.Links

noncomputable section
namespace FTOD.Two
open Filter Finset Axis Press Root Matrix
open scoped Topology Classical

variable {β m t ε : ℝ}

lemma total_polar (l : ℕ) (β t : ℝ) :
    mean l β t (spinM (X l)) / V l = polar l β t := by
  have hh : mean l β t (spinM (X l)) = ∑ x : X l, mean l β t (spinZ x) := by
    rw [← blockZ_univ]
    simp only [blockZ,mean,Finset.sum_mul,trace_sum,Finset.sum_div]
  rw [hh,sum_congr rfl (g:=fun _ => polar l β t) (fun x _ =>
      mean_conj β t x (Press.Disc.site_shift x)),sum_const,card_univ,volume_card,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (volume_pos l).ne'

lemma polar_bound (hb : 0 < β) (hg : Mag β m) (he : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ t : ℝ, 0 < t → t < δ →
      ∀ᶠ r : ℕ in atTop, |polar r β t - m| ≤ ε := by
  obtain ⟨P,hP,hs⟩ := hg
  obtain ⟨d,hd,hh⟩ := hs (ε/6) (by positivity)
  refine ⟨d/2,by positivity,fun t ht ht' => ?_⟩
  have aux (u : ℝ) (hu : 0 < u) (hud : u < d) :
      ∀ᶠ r : ℕ in atTop, |(press β u r - press β 0 r)/u - m| < ε/4 := by
    have he' := (hh u hu hud).trans (show ε/6 < ε/4 by linarith)
    exact ((((hP u).sub (hP 0)).div_const u).sub_const m).abs.eventually
      (gt_mem_nhds he')
  filter_upwards [aux t ht (by linarith),aux (t+t) (by positivity) (by linarith)] with r h1 h2
  have h3 := press_increment r hb 0 t
  have h4 := press_increment r hb (t+t) (-t)
  rw [zero_add,total_polar] at h3
  rw [show t+t + -t = t by ring,total_polar] at h4
  have hu := (lt_div_iff₀ ht).mp (show m-ε/4 < (press β t r - press β 0 r)/t by linarith only [(abs_lt.mp h1).1])
  have hv := (div_lt_iff₀ (by positivity : 0<t+t)).mp (sub_lt_iff_lt_add.mp (abs_lt.mp h2).2)
  apply abs_le.mpr
  constructor
  · apply le_of_mul_le_mul_left _ ht
    linarith only [h3,hu,mul_pos ht he]
  · apply le_of_mul_le_mul_left _ ht
    linarith only [h4,hu,hv,mul_pos ht he]

lemma tight_field (hg : Mag β m) (hb : 0 < β) (he : 0 < ε) :
    ∃ (t α x : ℝ) (q : ℕ), 0 < t ∧ t ≤ α ∧ α ≤ 1/1000 ∧
      0 < x ∧ x ≤ 1/2000 ∧ (∀ᶠ r in atTop, |polar r β t - m| ≤ ε) ∧
      charge α x*t/2 + (limit β t - limit β 0) - t*picked m q <
        (t*α^2*x)*ε/2 := by
  obtain ⟨δ,hd,hp⟩ := polar_bound hb hg he
  let x := min (ε / 10000000000) (1/2000)
  have hx : 0 < x := lt_min (by positivity) (by norm_num)
  have hxr : x ≤ 1/2000 := min_le_right _ _
  let α := x^2
  have ha : 0 < α := by unfold α; positivity
  have ha' : α ≤ 1/1000 := by unfold α;nlinarith
  have hcost : charge α x ≤ α^2*x*ε/4 := by
    unfold charge α
    have h : x ≤ ε / 10000000000 := min_le_left _ _
    linarith only [mul_le_mul_of_nonneg_left h (pow_pos hx 5).le,pow_pos hx 6]
  let d := α^2*x*ε/10
  have hd' : 0 < d := by unfold d; positivity
  obtain ⟨q,hq⟩ := ((picked_limit m).eventually (lt_mem_nhds
    (show m-d < m by linarith))).exists
  obtain ⟨P,hP,hs⟩ := hg
  obtain ⟨b,hb',hw⟩ := hs d hd'
  let t := min δ (min b α) / 2
  have ht : 0 < t := half_pos (lt_min hd (lt_min hb' ha))
  have h1 : t < δ ∧ t < b ∧ t < α := by
    simpa only [lt_min_iff] using half_lt_self (lt_min hd (lt_min hb' ha))
  refine ⟨t,α,x,q,ht,h1.2.2.le,ha',hx,hxr,hp t ht h1.1,?_⟩
  have eq (u : ℝ) : P u = limit β u - 3*β/2 :=
    tendsto_nhds_unique (hP u) ((value_limit hb u).sub_const _)
  have hu := (div_lt_iff₀ ht).mp (sub_lt_iff_lt_add.mp (abs_lt.mp (hw t ht h1.2.1)).2)
  rw [eq,eq] at hu
  have hqt := mul_lt_mul_of_pos_left hq ht
  have hdt := mul_pos ht hd'
  unfold d at hqt hdt hu
  linarith only [hqt,hdt,hu,mul_le_mul_of_nonneg_right hcost ht.le]

end FTOD.Two
