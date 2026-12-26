import Conjectures.TriangleLogSaving.Bh03.SerZeta
import Conjectures.TriangleLogSaving.Bh03.Factors
import Conjectures.TriangleLogSaving.Bh03.Common

noncomputable section
open scoped Classical Topology
open Set Filter

namespace BH26
variable {P : ℕ → Bool} {θ C α : ℝ}

private theorem ss_logCoeff (P : ℕ → Bool) {s : ℂ} (hs : 4 < s.re) :
    LSeriesSummable (fun n => (primePowers (gen P) n : ℂ)) s := by
  apply LSeriesSummable_of_le_const_mul_rpow hs
  refine ⟨8, ?_⟩
  intro n hn
  rw [Complex.norm_real, Real.norm_eq_abs,
    show (4:ℝ)-1 = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast]
  have h1 : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr (Nat.one_le_iff_ne_zero.mpr hn)
  exact (logCoeff_bound P n).trans (calc
    ((n:ℝ)+1)^3 ≤ ((n:ℝ)+n)^3 := by gcongr
    _ = 8*(n:ℝ)^3 := by ring)

private theorem ss_deriv (hθ : θ < 1/4) (hr : Regular P θ C)
    {s : ℂ} (hs : 4 < s.re) :
    deriv (F P) s = LSeries (fun n => (count P n : ℂ)) s -
      Dir (primePowers (gen P)) s * F P s := by
  let f : ℕ → ℂ := fun n => (count P n : ℂ)
  let g : ℕ → ℂ := fun n => (primePowers (gen P) n : ℂ)
  have hfg : LSeries.logMul f = LSeries.convolution g f := by
    funext n
    rw [LSeries.convolution_def]
    have h := congrArg Complex.ofReal (d_log_eq P n)
    simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_natCast,
      Complex.natCast_log] at h
    exact (mul_comm _ _).trans h
  have hs' : 1 < s.re := by linarith only [hs]
  have ha : LSeries.abscissaOfAbsConv f ≤ ((1:ℝ):EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable
      (fun r hr' => sc_sum hθ hr (s:=r) hr')
  have hd := LSeries_hasDerivAt (f:=f) (s:=s) (ha.trans_lt (EReal.coe_lt_coe_iff.mpr hs'))
  rw [hfg, LSeries_convolution' (ss_logCoeff P hs) (sc_sum hθ hr hs')] at hd
  have he : F P =ᶠ[𝓝 s] (fun z : ℂ => z-1) * LSeries f := by
    have h : ∀ᶠ z : ℂ in 𝓝 s, 1 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs'
    filter_upwards [h] with z hz using sc_F hθ hr hz
  rw [he.deriv_eq, (((hasDerivAt_id' s).sub_const 1).mul hd).deriv, sc_F hθ hr hs']
  change 1 * LSeries f s + (s-1)*(-(LSeries g s * LSeries f s)) =
    LSeries f s - LSeries g s * ((s-1)*LSeries f s)
  ring

private theorem ss_far (hθ : θ < 1/4) (hr : Regular P θ C)
    {s : ℂ} (hs : 4 < s.re) :
    F P s * Z s * Dir (a P) s = F P s * deriv Z s - deriv (F P) s * Z s := by
  have hrz := sz_regular hr
  have h1 : 1 < s.re := by linarith only [hs]
  have ht : θ < s.re := by linarith only [hs,hθ]
  have hz : Z =ᶠ[𝓝 s] F primes := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds ht] with z hz
    exact (sz_eq hθ hr (show z ∈ {s : ℂ | θ < s.re} from hz)).symm
  have ha : Dir (a P) s = Dir (primePowers (gen P)) s - Dir (primePowers (gen primes)) s := by
    unfold Dir
    rw [← LSeries_sub (ss_logCoeff P hs) (ss_logCoeff primes hs)]
    apply LSeries_congr
    intro n _
    rw [a_eq_logCoeff_sub, Complex.ofReal_sub, Pi.sub_apply]
  rw [ha, hz.deriv_eq, hz.eq_of_nhds, ss_deriv hθ hr hs, ss_deriv hθ hrz hs,
    sc_F hθ hr h1, sc_F hθ hrz h1]
  ring

theorem FZ_dirichlet (hθ : θ < 1/4) (hr : Regular P θ C) (edge : Edge P α)
    (s : ℂ) (hs : θ < s.re) (hαs : α < s.re) :
    F P s * Z s * Dir (a P) s = F P s * deriv Z s - deriv (F P) s * Z s := by
  let V := {s : ℂ | max θ α < s.re}
  have hf : AnalyticOnNhd ℂ (F P) V :=
    fun z hz => (hr.2.2.2 z (lt_of_le_of_lt (le_max_left _ _) hz)).2.1
  have hz : AnalyticOnNhd ℂ Z V :=
    fun z hz => (hr.2.2.2 z (lt_of_le_of_lt (le_max_left _ _) hz)).2.2
  have hd : AnalyticOnNhd ℂ (Dir (a P)) V := fun z h =>
    dir_analytic (fun r h' => (edge.right r h').2.2.1) z (lt_of_le_of_lt (le_max_right _ _) h)
  have h5 : (5:ℂ) ∈ V := by
    change max θ α < (5:ℂ).re
    rw [max_lt_iff]
    norm_num
    constructor <;> linarith only [hθ, edge.le_one]
  have he : EqOn (fun z => F P z * Z z * Dir (a P) z)
      (fun z => F P z * deriv Z z - deriv (F P) z * Z z) V := by
    apply ((hf.mul hz).mul hd).eqOn_of_preconnected_of_eventuallyEq
      ((hf.mul hz.deriv).sub (hf.deriv.mul hz)) (convex_halfSpace_re_gt _).isPreconnected h5
    have h : ∀ᶠ z in 𝓝 (5:ℂ), 4 < z.re :=
      (isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (show (4:ℝ) < (5:ℂ).re by norm_num)
    filter_upwards [h] with z hz' using ss_far hθ hr hz'
  exact he (show s ∈ V from max_lt hs hαs)

end BH26
