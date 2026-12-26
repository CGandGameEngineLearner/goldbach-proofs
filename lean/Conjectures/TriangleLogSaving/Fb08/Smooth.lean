import Conjectures.TriangleLogSaving.Fb08.Foundation
import Conjectures.TriangleLogSaving.Fb08.Interpolation

noncomputable section
namespace FB08
open scoped Classical

def mwindow (X : ℕ) (β x : ℝ) : ℂ := (W (x / X) : ℂ) * e (β * x)

theorem sm_e_norm (x : ℝ) : ‖e x‖ = 1 := by
  rw [e, Complex.norm_exp]
  simp

theorem sm_W_mem (x : ℝ) : 0 ≤ W x ∧ W x ≤ 1 := by
  exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩

theorem sm_W_zero {x : ℝ} (hx : x ≤ 1/8 ∨ 2 ≤ x) : W x = 0 := by
  unfold W
  apply max_eq_left
  apply le_trans (min_le_right _ _)
  rcases hx with hx | hx
  · exact le_trans (min_le_left _ _) (by linarith)
  · exact le_trans (min_le_right _ _) (by linarith)

theorem mwindow_norm (X : ℕ) (β x : ℝ) : ‖mwindow X β x‖ ≤ 1 := by
  rw [mwindow, norm_mul, sm_e_norm, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (sm_W_mem _).1]
  exact (sm_W_mem _).2

theorem mwindow_zero {X : ℕ} (hX : 0 < X) (β x : ℝ)
    (hx : x ≤ (X:ℝ)/8 ∨ 2*(X:ℝ) ≤ x) : mwindow X β x = 0 := by
  have hx' : x / X ≤ 1/8 ∨ 2 ≤ x / X := by
    have hx0 : (0:ℝ) < (X:ℝ) := by positivity
    rcases hx with hx | hx
    · exact Or.inl ((div_le_iff₀ hx0).mpr (by linarith))
    · exact Or.inr ((le_div_iff₀ hx0).mpr hx)
  rw [mwindow, sm_W_zero hx', Complex.ofReal_zero, zero_mul]

end FB08
end

noncomputable section
namespace FB08
open scoped Classical

theorem sm_W_dist (u v : ℝ) : |W u - W v| ≤ 8 * |u - v| := by
  unfold W
  refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · simp
  refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ ?_)
  · rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul, abs_of_pos (show (0:ℝ) < 8 by norm_num)]
  · rw [show (2-u) - (2-v) = -(u-v) by ring, abs_neg]
    linarith [abs_nonneg (u-v)]

theorem sm_exp_four : (16:ℝ) ≤ Real.exp 4 := by
  have h : (2:ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
  have hpow := pow_le_pow_left₀ (by norm_num) h 4
  rw [← Real.exp_nat_mul] at hpow
  norm_num at hpow
  exact hpow

private theorem sm_exp_sub_le {x y : ℝ} (h : x ≤ 4) :
    Real.exp x - Real.exp y ≤ Real.exp 4 * |x - y| := by
  have hp : 0 < Real.exp x := Real.exp_pos x
  have hh := Real.add_one_le_exp (y-x)
  rw [Real.exp_sub, le_div_iff₀ hp] at hh
  calc
    _ ≤ Real.exp x * (x - y) := by linarith
    _ ≤ Real.exp x * |x - y| := mul_le_mul_of_nonneg_left (le_abs_self _) hp.le
    _ ≤ Real.exp 4 * |x - y| := mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr h) (abs_nonneg _)

theorem sm_exp_dist {u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    |Real.exp (8*u-4) - Real.exp (8*v-4)| ≤ (8 * Real.exp 4) * |u - v| := by
  have hu4 : 8*u-4 ≤ 4 := by linarith
  have hv4 : 8*v-4 ≤ 4 := by linarith
  have h := sm_exp_sub_le (y := 8*v-4) hu4
  have k := sm_exp_sub_le (y := 8*u-4) hv4
  rw [abs_sub_comm (8*v-4)] at k
  have h' := abs_sub_le_iff.mpr ⟨h, k⟩
  rw [sub_sub_sub_cancel_right, ← mul_sub, abs_mul,
    abs_of_pos (show (0:ℝ) < 8 by norm_num)] at h'
  nlinarith only [h']

def smChart (X : ℕ) (u : ℝ) : ℝ := (X:ℝ) * Real.exp (8*u-4)

theorem smChart_pos {X : ℕ} (hX : 0 < X) (u : ℝ) : 0 < smChart X u := by
  unfold smChart
  positivity

theorem smChart_inv {X : ℕ} (hX : 0 < X) {x : ℝ} (hx : 0 < x) :
    smChart X (1/2 + Real.log (x / X) / 8) = x := by
  have h0 : (0:ℝ) < X := by exact_mod_cast hX
  unfold smChart
  rw [show 8 * (1 / 2 + Real.log (x / X) / 8) - 4 = Real.log (x / X) by ring,
    Real.exp_log (div_pos hx h0), mul_div_cancel₀ _ h0.ne']

theorem sm_pow_bound {X p : ℕ} (hX : 0 < X) (hp : p ∈ band X) :
    (0:ℝ) < p ∧ 0 ≤ Real.log p ∧ Real.log p ≤ (43/100:ℝ) * Real.log X := by
  obtain ⟨hi,hprime⟩ := Finset.mem_filter.mp hp
  have hp0 : (0:ℝ) < p := by exact_mod_cast hprime.pos
  have h : (p:ℝ) ≤ (X:ℝ)^(43/100:ℝ) :=
    (Nat.cast_le.mpr (Finset.mem_Ioc.mp hi).2).trans (Nat.floor_le (by positivity))
  refine ⟨hp0, Real.log_nonneg (by exact_mod_cast hprime.one_lt.le), ?_⟩
  rw [← Real.log_rpow (by positivity : (0:ℝ) < X)]
  exact Real.log_le_log hp0 h

private theorem sm_ratio_eq {p : ℕ} {x : ℝ} (hp : (0:ℝ) < p) (hx : 0 < x)
    (hd : 1 ≤ Real.log x - Real.log p) :
    ratio p x = 1 + Real.log p / (Real.log x - Real.log p) := by
  rw [ratio, Real.log_div hx.ne' hp.ne']
  have hd' : 0 < Real.log x - Real.log p := by linarith
  field_simp
  ring

theorem sm_log_lower {X p : ℕ} (hX : 0 < X) (hl : 100 ≤ Real.log X)
    (hp : p ∈ band X) {x : ℝ} (hx : (X:ℝ) / 16 ≤ x) :
    1 ≤ Real.log x - Real.log p ∧ Real.log p ≤ Real.log x - Real.log p := by
  have h' := Real.log_le_log (show 0 < (X:ℝ) / 16 by positivity) hx
  have h16 : Real.log 16 ≤ 4 := (Real.log_le_iff_le_exp (by norm_num)).mpr sm_exp_four
  rw [Real.log_div (by positivity) (by norm_num)] at h'
  have hp' := (sm_pow_bound hX hp).2.2
  constructor <;> linarith

theorem sm_ratio_bounds {X p : ℕ} (hX : 0 < X) (hl : 100 ≤ Real.log X)
    (hp : p ∈ band X) {x : ℝ} (hx : (X:ℝ)/16 ≤ x) :
    1 ≤ ratio p x ∧ ratio p x ≤ 2 := by
  obtain ⟨hp0,hlog,-⟩ := sm_pow_bound hX hp
  obtain ⟨h1,h2⟩ := sm_log_lower hX hl hp hx
  have h0 : 0 < Real.log x - Real.log p := by linarith
  rw [sm_ratio_eq hp0 (lt_of_lt_of_le (by positivity) hx) h1]
  exact ⟨le_add_of_nonneg_right (div_nonneg hlog h0.le),
    by linarith only [(div_le_one h0).mpr h2]⟩

private theorem sm_ratio_diff_basic {a b c : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hc : 0 ≤ c) (hca : c ≤ a) :
    |(1+c/a)-(1+c/b)| ≤ |a-b| := by
  have ha' : 0 < a := by linarith
  have hb' : 0 < b := by linarith
  have ht : 0 < a*b := by positivity
  have he : (1+c/a)-(1+c/b) = c*(b-a)/(a*b) := by
    field_simp
    ring
  rw [he, abs_div, abs_mul, abs_of_nonneg hc, abs_of_pos ht, abs_sub_comm b,
    div_le_iff₀ ht, mul_comm c]
  exact mul_le_mul_of_nonneg_left (hca.trans (le_mul_of_one_le_right ha'.le hb)) (abs_nonneg _)

theorem sm_ratio_dist {X p : ℕ} (hX : 0 < X) (hl : 100 ≤ Real.log X)
    (hp : p ∈ band X) {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    |ratio p (smChart X u) - ratio p (smChart X v)| ≤ 8 * |u - v| := by
  obtain ⟨hp0,hlog,hp'⟩ := sm_pow_bound hX hp
  have h1 : ∀ w : ℝ, Real.log (smChart X w) = Real.log X + (8*w-4) := by
    intro w
    rw [smChart, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  have hu1 : 1 ≤ Real.log (smChart X u) - Real.log p := by rw [h1]; linarith
  have hu2 : Real.log p ≤ Real.log (smChart X u) - Real.log p := by rw [h1]; linarith
  have hv1 : 1 ≤ Real.log (smChart X v) - Real.log p := by rw [h1]; linarith
  rw [sm_ratio_eq hp0 (smChart_pos hX u) hu1, sm_ratio_eq hp0 (smChart_pos hX v) hv1]
  refine (sm_ratio_diff_basic hu1 hv1 hlog hu2).trans ?_
  rw [h1, h1, show Real.log X + (8*u-4) - Real.log p -
    (Real.log X + (8*v-4) - Real.log p) = 8*(u-v) by ring,
    abs_mul, abs_of_pos (show (0:ℝ) < 8 by norm_num)]

end FB08
end

noncomputable section
namespace FB08
open scoped Classical
open Filter

theorem mwindow_continuous (X : ℕ) (β : ℝ) : Continuous (mwindow X β) := by
  unfold mwindow W e
  fun_prop

theorem sm_ratio_continuous {X p : ℕ} (hX : 0 < X) (hl : 100 ≤ Real.log X)
    (hp : p ∈ band X) :
    ContinuousOn (ratio p) (Set.Icc ((X:ℝ)/16) (4*X)) := by
  have hpos : ∀ x ∈ Set.Icc ((X:ℝ)/16) (4*X), 0 < x :=
    fun _ hx => lt_of_lt_of_le (by positivity) hx.1
  have hp' := (sm_pow_bound hX hp).1
  refine ContinuousOn.div (continuousOn_id.log ?_)
    ((continuousOn_id.div_const (p:ℝ)).log ?_) ?_
  · exact fun x hx => (hpos x hx).ne'
  · exact fun x hx => (div_pos (hpos x hx) hp').ne'
  · intro x hx
    change Real.log (x/p) ≠ 0
    rw [Real.log_div (hpos x hx).ne' hp'.ne']
    exact (lt_of_lt_of_le zero_lt_one (sm_log_lower hX hl hp hx.1).1).ne'

theorem sm_ratio_chart_norm {X p : ℕ} (hX : 0 < X) (hl : 100 ≤ Real.log X)
    (hp : p ∈ band X) {u : ℝ} (hu : 0 ≤ u) :
    |ratio p (smChart X u)| ≤ 2 := by
  obtain ⟨hp',-,hub⟩ := sm_pow_bound hX hp
  rw [ratio, Real.log_div (smChart_pos hX u).ne' hp'.ne']
  have h : Real.log (smChart X u) = Real.log X + (8*u-4) := by
    rw [smChart, Real.log_mul (by positivity) (by positivity), Real.log_exp]
  rw [h]
  have h1 : 0 < Real.log X + (8*u-4) - Real.log p := by linarith
  have h2 : 0 ≤ Real.log X + (8*u-4) := by linarith
  rw [abs_div, abs_of_nonneg h2, abs_of_pos h1, div_le_iff₀ h1]
  linarith

theorem sm_chart_div {X : ℕ} (hX : 0 < X) (u : ℝ) :
    smChart X u / X = Real.exp (8*u-4) := by
  exact mul_div_cancel_left₀ _ (by positivity : (X:ℝ) ≠ 0)

theorem sm_window_endpoints {X : ℕ} (hX : 0 < X) (β : ℝ) :
    mwindow X β (smChart X 0) = 0 ∧ mwindow X β (smChart X 1) = 0 := by
  have h : Real.exp (-4) ≤ 1/8 := by
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith only [sm_exp_four])
  have hh : 2 ≤ Real.exp 4 := by linarith only [sm_exp_four]
  constructor
  · rw [mwindow, sm_chart_div hX, mul_zero, zero_sub, sm_W_zero (Or.inl h),
      Complex.ofReal_zero, zero_mul]
  · rw [mwindow, sm_chart_div hX, mul_one, show (8:ℝ)-4 = 4 by norm_num, sm_W_zero (Or.inr hh),
      Complex.ofReal_zero, zero_mul]

private theorem sm_prod_diff (a b c d : ℂ) :
    ‖a*b - c*d‖ ≤ ‖a - c‖ * ‖b‖ + ‖c‖ * ‖b - d‖ := by
  rw [show a*b-c*d = (a-c)*b + c*(b-d) by ring, ← norm_mul, ← norm_mul]
  exact norm_add_le _ _

theorem sm_window_dist {X : ℕ} (hX : 0 < X) (β : ℝ) {u v : ℝ}
    (hu : u ≤ 1) (hv : v ≤ 1) :
    ‖mwindow X β (smChart X u) - mwindow X β (smChart X v)‖ ≤
      (64 * Real.exp 4) * gram X β * |u-v| := by
  let z := Real.exp (8*u-4) - Real.exp (8*v-4)
  have hz : |z| ≤ (8 * Real.exp 4) * |u-v| := sm_exp_dist hu hv
  have h1 := sm_W_dist (Real.exp (8*u-4)) (Real.exp (8*v-4))
  have h2 := ip_e_dist (β * smChart X u) (β * smChart X v)
  have hdiff : β * smChart X u - β * smChart X v = (X:ℝ) * β * z := by
    unfold smChart z
    ring
  rw [hdiff, abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg X)] at h2
  have hvn := sm_W_mem (Real.exp (8*v-4))
  rw [mwindow, mwindow, sm_chart_div hX, sm_chart_div hX]
  apply (sm_prod_diff _ _ _ _).trans
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ip_e_norm, mul_one,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hvn.1]
  calc
    _ ≤ 8 * |z| + 1 * (8 * ((X:ℝ) * |β| * |z|)) := by
      exact add_le_add h1 (mul_le_mul hvn.2 h2 (norm_nonneg _) zero_le_one)
    _ = 8 * gram X β * |z| := by unfold gram; ring
    _ ≤ 8 * gram X β * ((8 * Real.exp 4) * |u-v|) := by
      exact mul_le_mul_of_nonneg_left hz (by unfold gram; positivity)
    _ = _ := by ring

def smoothK : ℝ := 256 * Real.exp 4

theorem smoothK_ge_one : 1 ≤ smoothK := by
  unfold smoothK
  linarith only [sm_exp_four]

theorem sm_window_ratio_dist {X p : ℕ} (hX : 0 < X) (hl : 100 ≤ Real.log X)
    (hp : p ∈ band X) (β : ℝ) {u v : ℝ}
    (hu : u ∈ Set.Icc (0:ℝ) 1) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    ‖mwindow X β (smChart X u) * (ratio p (smChart X u) : ℂ) -
       mwindow X β (smChart X v) * (ratio p (smChart X v) : ℂ)‖ ≤
      smoothK * gram X β * |u-v| := by
  apply (sm_prod_diff _ _ _ _).trans
  have hgram : 1 ≤ gram X β := by
    unfold gram
    exact le_add_of_nonneg_right (by positivity)
  rw [Complex.norm_real, Real.norm_eq_abs, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  calc
    _ ≤ 64 * Real.exp 4 * gram X β * |u-v| * 2 + 1 * (8 * |u-v|) := by
      exact add_le_add
        (mul_le_mul (sm_window_dist hX β hu.2 hv.2)
          (sm_ratio_chart_norm hX hl hp hu.1) (abs_nonneg _) (by positivity))
        (mul_le_mul (mwindow_norm _ _ _) (sm_ratio_dist hX hl hp hu.1 hv.1)
          (abs_nonneg _) zero_le_one)
    _ = (128 * Real.exp 4 * gram X β + 8) * |u-v| := by ring
    _ ≤ _ := by
      refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
      have h4 := mul_le_mul sm_exp_four hgram (by norm_num) (Real.exp_pos _).le
      unfold smoothK
      linarith only [h4]

end FB08
end

noncomputable section
namespace FB08
open scoped Classical
open Filter

private theorem sm_chart_approx {X : ℕ} (hX : 0 < X) {M K : ℝ} (g : ℝ → ℂ)
    (ha : MApprox X M K (fun x => g (smChart X (1/2 + Real.log (x / X) / 8)))) :
    MApprox X M K g := by
  obtain ⟨s,b,t,ht,hb,hc,ha'⟩ := ha
  refine ⟨s,b,t,ht,hb,hc,?_⟩
  intro x hl hu
  have hx : 0 < x := lt_of_lt_of_le (by positivity) hl
  simpa only [smChart_inv hX hx] using ha' x hl hu

theorem mellin_window_of_interp
    (hi : ∀ (K : ℝ), 1 ≤ K →
      ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ X : ℕ in atTop, ∀ (M : ℝ) (g : ℝ → ℂ),
        1 ≤ M → M ≤ 4 * Real.sqrt X →
        g 0 = g 1 →
        (∀ u ∈ Set.Icc (0:ℝ) 1, ‖g u‖ ≤ K) →
        (∀ u ∈ Set.Icc (0:ℝ) 1, ∀ v ∈ Set.Icc (0:ℝ) 1,
          ‖g u - g v‖ ≤ K * M * |u - v|) →
        MApprox X M C (fun x => g (1/2 + Real.log (x / X) / 8))) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ β : ℝ,
      gram X β ≤ 4 * Real.sqrt X →
      let I := Set.Icc ((X:ℝ)/16) (4*X)
      let g := mwindow X β
      ContinuousOn g I ∧ MApprox X (gram X β) K g ∧
      ∀ p ∈ band X, ContinuousOn (fun x => g x * (ratio p x : ℂ)) I ∧
        MApprox X (gram X β) K (fun x => g x * (ratio p x : ℂ)) := by
  obtain ⟨C,hC,hh⟩ := hi smoothK smoothK_ge_one
  refine ⟨C,hC,?_⟩
  filter_upwards [hh, eventually_ge_atTop 1,
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop 100)] with X hh' hX hl
  change 100 ≤ Real.log (X : ℝ) at hl
  have hx : 0 < X := hX
  intro β hβ
  have hM : 1 ≤ gram X β := le_add_of_nonneg_right (by positivity)
  obtain ⟨h0,h1⟩ := sm_window_endpoints hx β
  refine ⟨(mwindow_continuous X β).continuousOn, ?_, ?_⟩
  · apply sm_chart_approx hx
    refine hh' _ (fun u => mwindow X β (smChart X u)) hM hβ (h0.trans h1.symm) ?_ ?_
    · exact fun _ _ => (mwindow_norm _ _ _).trans smoothK_ge_one
    intro u hu v hv
    refine (sm_window_dist hx β hu.2 hv.2).trans ?_
    have hK : 64 * Real.exp 4 ≤ smoothK := by
      unfold smoothK
      linarith only [sm_exp_four]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK (by linarith only [hM]))
      (abs_nonneg _)
  intro p hp
  refine ⟨(mwindow_continuous X β).continuousOn.mul
    (Complex.continuous_ofReal.comp_continuousOn (sm_ratio_continuous hx hl hp)), ?_⟩
  apply sm_chart_approx hx
  refine hh' _ (fun u => mwindow X β (smChart X u) * (ratio p (smChart X u) : ℂ))
    hM hβ ?_ ?_ ?_
  · rw [h0, h1, zero_mul, zero_mul]
  · intro u hu
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    refine (mul_le_mul (mwindow_norm _ _ _) (sm_ratio_chart_norm hx hl hp hu.1)
      (abs_nonneg _) zero_le_one).trans ?_
    unfold smoothK
    linarith only [sm_exp_four]
  exact fun _ hu _ hv => sm_window_ratio_dist hx hl hp β hu hv

end FB08
end

noncomputable section
namespace FB08
open Filter

theorem sm_absorb_log (C : ℝ) (hC : 0 ≤ C) (j : ℕ) (r : ℝ) (hr : 0 < r) :
    ∀ᶠ X : ℕ in atTop, C * L X ^ j + 1 ≤ (X:ℝ)^r := by
  have hs := ((isLittleO_log_rpow_rpow_atTop (j:ℝ) hr).const_mul_left
    ((C+1) * 3^j)).eventuallyLE
  have ht : Tendsto (fun X : ℕ => Real.log X) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hs, ht.eventually
    (eventually_ge_atTop 1), eventually_ge_atTop 2] with X hx hl h2
  change 1 ≤ Real.log X at hl
  have hlog : Real.log 2 ≤ Real.log X :=
    Real.log_le_log (by norm_num) (by exact_mod_cast h2)
  have hL : L X ≤ 3 * Real.log X := by
    rw [L, Real.log_mul (by norm_num) (by positivity)]
    linarith only [hl, hlog]
  have hL' : 1 ≤ L X := by
    unfold L
    exact le_add_of_nonneg_right (Real.log_nonneg (by
      have : (2:ℝ) ≤ X := by exact_mod_cast h2
      linarith only [this]))
  have hx' : (C+1) * 3^j * (Real.log X)^j ≤ (X:ℝ)^r := by
    simpa only [Real.rpow_natCast, Real.norm_of_nonneg (show
      0 ≤ (C+1) * 3^j * (Real.log X)^j by positivity),
      Real.norm_of_nonneg (show 0 ≤ (X:ℝ)^r by positivity)] using hx
  calc
    _ ≤ (C+1) * L X ^ j := by
      rw [add_mul, one_mul]
      exact add_le_add_right (one_le_pow₀ hL') _
    _ ≤ (C+1) * (3 * Real.log X)^j :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (zero_le_one.trans hL') hL j)
        (by positivity)
    _ = (C+1) * 3^j * (Real.log X)^j := by rw [mul_pow, mul_assoc]
    _ ≤ _ := hx'

theorem grh_absorb (C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ X : ℕ in atTop, C * L X ^ 7 + 1 ≤ (X:ℝ)^(1/200:ℝ) :=
  sm_absorb_log C hC 7 (1/200:ℝ) (by norm_num)

end FB08
end

noncomputable section
namespace FB08
open scoped Classical
open Filter

theorem mellin_window :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ X : ℕ in atTop, ∀ β : ℝ,
      gram X β ≤ 4 * Real.sqrt X →
      let I := Set.Icc ((X:ℝ)/16) (4*X)
      let g := mwindow X β
      ContinuousOn g I ∧ MApprox X (gram X β) K g ∧
      ∀ p ∈ band X, ContinuousOn (fun x => g x * (ratio p x : ℂ)) I ∧
        MApprox X (gram X β) K (fun x => g x * (ratio p x : ℂ)) :=
  mellin_window_of_interp mellin_interp

end FB08
end
