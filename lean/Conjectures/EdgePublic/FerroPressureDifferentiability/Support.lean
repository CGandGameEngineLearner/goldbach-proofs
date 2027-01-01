import Conjectures.EdgePublic.FerroPressureDifferentiability.BridgeMix
import Conjectures.EdgePublic.FerroPressureDifferentiability.FieldSlope

noncomputable section
namespace FTOD.Press
open Finset Filter EndWindow
open scoped Classical Topology

def curve (x : ℝ) := limit (Real.exp x) 0

lemma curve_convex : ConvexOn ℝ Set.univ curve := by
  refine convex_limit (u:=fun l x => value (Real.exp x) 0 l)
    (fun x => value_limit (Real.exp_pos x) 0) (fun l => ⟨convex_univ,?_⟩)
  intro x _ y _ a b ha hb hab
  have hh := gen_mix l 0 x y 0 0 ha hb hab
  simp only [mul_zero,add_zero,generated_zero] at hh
  simp only [smul_eq_mul,value]
  simpa only [add_div,mul_div_assoc] using div_le_div_of_nonneg_right hh (volume_pos l).le

def Line (x D : ℝ) : Prop := ∀ y, curve x + D*(y-x) ≤ curve y

def leftSlope (x : ℝ) := derivWithin curve (Set.Iio x) x
def rightSlope (x : ℝ) := derivWithin curve (Set.Ioi x) x

theorem slope_order (x : ℝ) : leftSlope x ≤ rightSlope x :=
  curve_convex.leftDeriv_le_rightDeriv_of_mem_interior (by simp)

lemma lines (x D : ℝ) (hl : leftSlope x ≤ D) (hr : D ≤ rightSlope x) : Line x D := by
  intro y
  rcases lt_trichotomy x y with h|h|h
  · have hh := hr.trans (curve_convex.rightDeriv_le_slope_of_mem_interior
      (by simp) (Set.mem_univ y) h)
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr h)] at hh
    linarith
  · simp [h]
  · have hh := (curve_convex.slope_le_leftDeriv_of_mem_interior
      (Set.mem_univ y) (by simp) h).trans hl
    rw [slope_def_field,div_le_iff₀ (sub_pos.mpr h)] at hh
    linarith

private lemma pair_budget (l k : ℕ) (x y h b p a c : ℝ)
    (ha : 0 ≤ a) (hc : 0 ≤ c) (hs : a+c=1) (hb : a*quota h k = c*b)
    (hp : lap l (Real.exp x) b k ≤ Real.exp (-b*p*(V l:ℝ))) :
    value (Real.exp (a*y+c*x)) 0 l ≤ a * value (Real.exp y) h l +
      c * (value (Real.exp x) 0 l - b*p) := by
  have hg := gen_mix l k y x (quota h k) (-b) ha hc hs
  rw [hb,mul_neg,add_neg_cancel,generated_zero] at hg
  have hi := Real.log_le_log (lap_pos l (Real.exp_pos x) b k) hp
  rw [Real.log_exp,lap_eq,Real.log_div (base_pos _ (Real.exp_pos x) _ _).ne'
    (part_zero l (Real.exp_pos x)).ne'] at hi
  change Real.log (generated l k x (-b)) - _ ≤ _ at hi
  have hj := Real.log_le_log (generated_pos _ _ _ _) (field_payment l k y h)
  unfold value
  rw [← mul_div_assoc,mul_sub,← mul_div_assoc,← add_sub_assoc,← add_div]
  rw [le_sub_iff_add_le,div_add' _ _ _ (volume_pos l).ne']
  apply div_le_div_of_nonneg_right _ (volume_pos l).le
  linarith only [hg,mul_le_mul_of_nonneg_left hi hc,mul_le_mul_of_nonneg_left hj ha]

private lemma pair_cost {x D : ℝ} (hl : Line x D) (y h : ℝ) (k : ℕ)
    (hq : 0 < quota h k) {p : ℝ} (hp : p < 2 * moment (Real.exp x)) :
    curve x + D*(y-x) + quota h k * p ≤ limit (Real.exp y) h := by
  obtain ⟨b,hb,he⟩ := above_lap (Real.exp_pos x)
    (hp.trans_le (magnet_floor (Real.exp_pos x) (has_mag (Real.exp_pos x)) k))
  let a := b / (b + quota h k)
  let c := quota h k / (b + quota h k)
  have ha : 0 < a := by unfold a; positivity
  have hc : 0 < c := by unfold c; positivity
  have hs : a+c = 1 := by unfold a c; rw [← add_div,div_self (by positivity)]
  have hx : a*quota h k = c*b := by unfold a c; ring
  have hi : curve (a*y+c*x) ≤ a * limit (Real.exp y) h + c * (curve x - b*p) :=
    le_of_tendsto_of_tendsto (value_limit (Real.exp_pos _) 0)
      (((value_limit (Real.exp_pos y) h).const_mul a).add
        (((value_limit (Real.exp_pos x) 0).sub_const (b*p)).const_mul c))
      (he.mono fun l h' => pair_budget l k x y h b p a c ha.le hc.le hs hx h')
  apply le_of_mul_le_mul_left _ ha
  linarith only [(hl _).trans hi,congrArg (fun z => z*p) hx,
    congrArg (fun z => z*curve x) hs,congrArg (fun z => z*(D*x)) hs]

theorem line_field {x D : ℝ} (hl : Line x D) (y : ℝ) {h : ℝ} (hh : 0 < h) :
    curve x + D*(y-x) + h*moment (Real.exp x) ≤ limit (Real.exp y) h := by
  have hh' : Tendsto (quota h) atTop (𝓝 (h/2)) := by
    unfold quota
    simpa only [side,sub_zero] using (tendsto_const_nhds (x:=h/2)).sub
      (side_inf.const_div_atTop (Real.log 2))
  have hp := (tendsto_const_nhds (x:=2*moment (Real.exp x))).sub Patch.tol_zero
  rw [sub_zero] at hp
  rw [show h*moment (Real.exp x) = h/2 * (2*moment (Real.exp x)) by ring]
  refine le_of_tendsto (((hh'.mul hp).const_add (curve x+D*(y-x)))) ?_
  filter_upwards [hh'.eventually (lt_mem_nhds (half_pos hh))] with k hq
  exact pair_cost hl y h k hq (sub_lt_self _ (Patch.tol_pos k))

end FTOD.Press
