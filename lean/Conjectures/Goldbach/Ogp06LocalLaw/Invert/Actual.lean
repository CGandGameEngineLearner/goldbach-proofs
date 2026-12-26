import Conjectures.Goldbach.Ogp06LocalLaw.Thin.Pack

section
/-! Normalize the sharp sum over positive shifted indices and extend
its characteristic function by zero outside one period. -/
noncomputable section
open Finset Filter MeasureTheory OGP.Gain.Pairs OGP.Shift
open scoped Classical Real Topology
namespace OGP.CL

def actual (W : ℕ → ℝ) (h : ℤ) (X t : ℝ) :=
  ∑ n ∈ indices h ⌊X⌋₊, Complex.ofReal (W n/X) * probe (full h) t X n

def domain (X : ℝ) := Set.Ioc (-(π*√(center X))) (π*√(center X))

def chart (W : ℕ → ℝ) (h : ℤ) (X : ℝ) :=
  (domain X).indicator (actual W h X)

variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    {W : ℕ → ℝ} {h : ℤ} {X t : ℝ}

lemma short_cost (hW : ∀ n, 0 ≤ W n) (h : ℤ) (t : ℝ) (hx : 0 < X) :
    ‖actual W h X t - sharp W (full h) t X‖ ≤ (∑ n ∈ Icc 1 h.natAbs, W n)/X := by
  let I := Icc 1 ⌊X⌋₊
  have hs : indices h ⌊X⌋₊ ⊆ I := filter_subset _ _
  have hr : I \ indices h ⌊X⌋₊ ⊆ Icc 1 h.natAbs := by
    intro n hn
    obtain ⟨hn,hn'⟩ := Finset.mem_sdiff.mp hn
    have hne : ¬0 < (n:ℤ)+h := fun ht => hn' (mem_filter.mpr ⟨hn,ht⟩)
    exact mem_Icc.mpr ⟨(mem_Icc.mp hn).1,by omega⟩
  rw [norm_sub_rev,actual,sharp,← sum_sdiff_eq_sub hs,sum_div]
  refine (norm_sum_le _ _).trans (le_trans ?_ (sum_le_sum_of_subset_of_nonneg
    (f := fun n => W n/X) hr fun n _ _ => div_nonneg (hW n) hx.le))
  exact sum_le_sum fun n _ => by
    rw [norm_mul,probe_norm,mul_one,Complex.norm_real,Real.norm_of_nonneg (div_nonneg (hW n) hx.le)]

lemma actual_eq (W : ℕ → ℝ) (h : ℤ) (X t : ℝ) :
    actual W h X t = unit (-freq t X * center X) *
      (portion W h (unit (freq t X)) ⌊X⌋₊ / (X:ℂ)) := by
  rw [actual,portion,testSum,sum_div,mul_sum]
  refine sum_congr rfl fun n _ => ?_
  rw [probe,centered,full,Complex.ofReal_div]
  ring

lemma actual_norm (W : ℕ → ℝ) (h : ℤ) (hx : 0 < X) (t : ℝ) :
    ‖actual W h X t‖ = ‖portion W h (unit (freq t X)) ⌊X⌋₊‖ / X := by
  rw [actual_eq,norm_mul,unit_norm,one_mul,norm_div,Complex.norm_real,Real.norm_of_nonneg hx.le]

lemma in_period (t : ℝ) : ∀ᶠ X : ℝ in atTop, t ∈ domain X := by
  have ht := (Real.tendsto_sqrt_atTop.comp center_top).const_mul_atTop Real.pi_pos
  filter_upwards [ht.eventually_gt_atTop |t|] with X hx
  exact ⟨(abs_lt.mp hx).1, (abs_lt.mp hx).2.le⟩

theorem chart_limit (f : Form N k χ a) (hh : h ≠ 0) (t : ℝ) :
    Tendsto (fun X => chart (wt k a) h X t) atTop (𝓝 ((mean (wt k a):ℂ)*normal t)) := by
  have he := (tendsto_const_nhds (x := ∑ n ∈ Icc 1 h.natAbs, wt k a n)).div_atTop
    (show Tendsto (fun X : ℝ => X) atTop atTop from tendsto_id)
  refine approach (full_limit f hh t)
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he)
  filter_upwards [in_period t,eventually_gt_atTop 0] with X hx hp
  rw [chart,Set.indicator_of_mem hx]
  exact short_cost wt_nonneg h t hp

lemma probe_continuous (F : ℕ → ℕ) (X : ℝ) (n : ℕ) :
    Continuous (fun t => probe F t X n) := by
  simp only [probe,center_eq,freq]
  exact continuous_unit.comp (by fun_prop)

lemma actual_continuous (W : ℕ → ℝ) (h : ℤ) (X : ℝ) : Continuous (actual W h X) :=
  continuous_finsetSum _ fun n _ => continuous_const.mul (probe_continuous _ _ n)

lemma chart_integrable (W : ℕ → ℝ) (h : ℤ) (X : ℝ) : Integrable (chart W h X) :=
  ((actual_continuous W h X).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self).integrable_indicator
    measurableSet_Ioc

end OGP.CL
end
end

section
/-! The sharp cancellation bound supplies a single integrable envelope
on the expanding periods after the central change of variable. -/
noncomputable section
open Finset Filter MeasureTheory OGP.Gain.Pairs OGP.Shift
open scoped Classical Real Topology
namespace OGP.CL

variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    {W : ℕ → ℝ} {h : ℤ} {X t : ℝ}

lemma center_floor : ∀ᶠ X : ℝ in atTop, center X ≤ 2*center ⌊X⌋₊ := by
  filter_upwards [eventually_gt_atTop 2,center_top.eventually_ge_atTop 2,
    (scale_diff (by norm_num : (0:ℝ) < 1/2)).eventually
      (lt_mem_nhds (by norm_num : (-1:ℝ)<0))] with X hx hy he
  have hl : 1/2*X ≤ ⌊X⌋₊ := by linarith only [hx,Nat.lt_floor_add_one X]
  change -1 < center (1/2*X) - center X at he
  linarith only [hy,he,center_mono (by linarith : 1 < 1/2*X) hl]

lemma chord {u : ℝ} (hu : |u| ≤ π) :
    u^2 ≤ π^2 * ‖1-unit u‖^2 := by
  have hn : ‖1-unit u‖^2 = 2 - 2*Real.cos u := by
    rw [norm_sub_rev,← Complex.normSq_eq_norm_sq,Complex.normSq_sub,
      Complex.normSq_eq_norm_sq,unit_norm,Complex.normSq_one,map_one,mul_one,unit,
      Complex.exp_ofReal_mul_I_re]
    norm_num
  have hb := Real.cos_le_one_sub_mul_cos_sq hu
  rw [hn]
  have h : Real.cos u * π^2 ≤ π^2 - 2*u^2 := by
    have hh := mul_le_mul_of_nonneg_right hb (sq_nonneg π)
    refine hh.trans_eq ?_
    field_simp
  linarith only [h,sq_nonneg u]

lemma freq_sq (hy : 0 < center X) (hf : center X ≤ 2*center ⌊X⌋₊)
    (ht : t ∈ domain X) :
    t^2 ≤ 2*π^2 * (center ⌊X⌋₊ * ‖1-unit (freq t X)‖^2) := by
  have hs := Real.sqrt_pos.mpr hy
  have hu : |freq t X| ≤ π := by
    rw [freq,abs_div,abs_of_pos hs,div_le_iff₀ hs]
    exact abs_le.mpr ⟨ht.1.le,ht.2⟩
  calc
    _ = center X * freq t X ^ 2 := by
      rw [freq,div_pow,Real.sq_sqrt hy.le,mul_div_cancel₀ _ hy.ne']
    _ ≤ (2*center ⌊X⌋₊) * (π^2 * ‖1-unit (freq t X)‖^2) :=
      mul_le_mul hf (chord hu) (sq_nonneg _) (hy.le.trans hf)
    _ = _ := by ring

theorem envelope (f : Form N k χ a) (hh : h ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ X : ℝ in atTop, ∀ t : ℝ,
      ‖chart (wt k a) h X t‖ ≤ C*(1+t^2)⁻¹ := by
  obtain ⟨B,hB,hb⟩ := f.weights.upper
  obtain ⟨D,hD,hd⟩ := Grid.decay f hh
  refine ⟨B+2*π^2*D,by positivity,?_⟩
  filter_upwards [eventually_gt_atTop 0,center_floor,center_top.eventually_gt_atTop 0,
    tendsto_nat_floor_atTop.eventually hd] with X hx hf hy hd t
  by_cases ht : t ∈ domain X
  · rw [chart,Set.indicator_of_mem ht,actual_norm _ _ hx,
      ← div_eq_mul_inv,div_le_div_iff₀ hx (by positivity)]
    let z := unit (freq t X)
    let S := ‖portion (wt k a) h z ⌊X⌋₊‖
    have hs : 0 ≤ S := norm_nonneg _
    have hu : S ≤ B*X := ((portion_le wt_nonneg h (unit_norm _) _).trans (hb _)).trans
      (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) hB.le)
    have hv := (hd z (unit_norm _)).trans (mul_le_mul_of_nonneg_left (Nat.floor_le hx.le) hD.le)
    have hw := mul_le_mul_of_nonneg_right (freq_sq hy hf ht) hs
    change S * (1+t^2) ≤ _
    change center ⌊X⌋₊ * (‖1-unit (freq t X)‖^2 * S) ≤ _ at hv
    linarith only [hu,hw,mul_le_mul_of_nonneg_left hv (by positivity : 0 ≤ 2*π^2)]
  rw [chart,Set.indicator_of_notMem ht,norm_zero]
  positivity

end OGP.CL
end
end

section
/-! Integrable convergence in the rescaled frequency variable.
Multiplying by any unit phase cannot increase the integrated error. -/
noncomputable section
open Finset Filter MeasureTheory OGP.Gain.Pairs
open scoped Classical Real Topology
namespace OGP.CL

def model (W : ℕ → ℝ) (t : ℝ) := (mean W:ℂ)*(normal t:ℂ)
def deviation (W : ℕ → ℝ) (h : ℤ) (X : ℝ) :=
  ∫ t : ℝ, ‖chart W h X t - model W t‖

variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}

lemma normal_integrable : Integrable normal := by
  convert integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/2) using 1
  funext x
  rw [normal]
  congr 1
  ring

lemma model_integrable (W : ℕ → ℝ) : Integrable (model W) :=
  normal_integrable.ofReal.const_mul _

lemma model_norm (W : ℕ → ℝ) (t : ℝ) : ‖model W t‖ = |mean W| * normal t := by
  rw [model,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,
    Real.norm_of_nonneg (normal_pos t).le]

theorem dominated (f : Form N k χ a) {h : ℤ} (hh : h ≠ 0) :
    Tendsto (deviation (wt k a) h) atTop (𝓝 0) := by
  obtain ⟨C,_,hc⟩ := envelope f hh
  let W := wt k a
  let b (t : ℝ) := C*(1+t^2)⁻¹ + |mean W| * normal t
  have hb : Integrable b := (integrable_inv_one_add_sq.const_mul C).add
    (normal_integrable.const_mul _)
  let E (X t : ℝ) := ‖chart W h X t - model W t‖
  have hz : ∀ᵐ t : ℝ, Tendsto (fun X => E X t) atTop (𝓝 ((fun _ => (0:ℝ)) t)) :=
    ae_of_all _ fun t => tendsto_iff_norm_sub_tendsto_zero.mp (chart_limit f hh t)
  have he : ∀ᶠ X : ℝ in atTop, AEStronglyMeasurable (E X) :=
    Eventually.of_forall fun X =>
      (((chart_integrable W h X).sub (model_integrable W)).norm).aestronglyMeasurable
  have hu : ∀ᶠ X : ℝ in atTop, ∀ᵐ t : ℝ, ‖E X t‖ ≤ b t := by
    filter_upwards [hc] with X hx
    refine ae_of_all _ fun t => ?_
    change ‖‖chart W h X t - model W t‖‖ ≤ b t
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact (norm_sub_le _ _).trans (add_le_add (hx t) (model_norm W t).le)
  have hlim :=
    (tendsto_integral_filter_of_dominated_convergence (f := fun _ => (0:ℝ)) b he hu hb hz)
  rw [integral_zero] at hlim
  exact hlim

lemma compare_integrals (W : ℕ → ℝ) (h : ℤ) (X : ℝ) {g : ℝ → ℂ}
    (hg : Continuous g) (hu : ∀ t, ‖g t‖ = 1) :
    ‖(∫ t : ℝ, g t * chart W h X t) - (∫ t : ℝ, g t * model W t)‖ ≤ deviation W h X := by
  have hmul (q : ℝ → ℂ) (hq : Integrable q) : Integrable (fun t => g t * q t) := by
    refine hq.norm.mono' (hg.aestronglyMeasurable.mul hq.aestronglyMeasurable)
      (ae_of_all _ fun t => ?_)
    rw [norm_mul,hu,one_mul]
  rw [← integral_sub (hmul _ (chart_integrable W h X)) (hmul _ (model_integrable W))]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  simp only [← mul_sub,norm_mul,hu,one_mul,deviation]

end OGP.CL
end
end

section
/-! Orthogonality on the rescaled period. Integer output frequencies
are unrestricted, including negative indices. -/
noncomputable section
open Finset Filter MeasureTheory OGP.Gain.Pairs
open scoped Classical Real Topology
namespace OGP.CL

def dualPhase (y : ℝ) (j : ℤ) (t : ℝ) := unit (((y-j)/√y)*t)

def localSum (W : ℕ → ℝ) (h : ℤ) (X : ℝ) (j : ℤ) :=
  ∑ n ∈ (Shift.indices h ⌊X⌋₊).filter (fun n => (full h n:ℤ) = j), W n

lemma dual_continuous (y : ℝ) (j : ℤ) : Continuous (dualPhase y j) :=
  continuous_unit.comp (continuous_const.mul continuous_id)

lemma orthogonal_base (l : ℤ) (hl : l ≠ 0) :
    ∫ t : ℝ in -π..π, unit (t*l) = 0 := by
  have hz : (l:ℂ) ≠ 0 := by exact_mod_cast hl
  have he : (fun t : ℝ => unit (t*l)) =
      (fun t : ℝ => Complex.exp ((l*Complex.I)*t)) := by
    funext t
    rw [unit,Complex.ofReal_mul,Complex.ofReal_intCast]
    congr 1
    ring
  have hf : Complex.exp ((l*Complex.I)*(π:ℝ)) = Complex.exp ((l*Complex.I)*(-π:ℝ)) := by
    apply Complex.exp_eq_exp_iff_exists_int.mpr
    refine ⟨l,?_⟩
    push_cast
    ring
  rw [he,integral_exp_mul_complex (mul_ne_zero hz Complex.I_ne_zero),hf,sub_self,zero_div]

lemma orthogonal {s : ℝ} (hs : 0 < s) (m : ℕ) (j : ℤ) :
    (∫ t : ℝ in -(π*s)..π*s, unit (t/s*((m:ℝ)-j))) =
      if (m:ℤ) = j then Complex.ofReal (2*π*s) else 0 := by
  by_cases he : (m:ℤ) = j
  · subst j
    simp only [Int.cast_natCast,sub_self,mul_zero,unit_zero,ite_true,intervalIntegral.integral_const,
      Complex.real_smul,mul_one]
    congr 1
    ring
  rw [ite_eq_right he,show ((m:ℝ)-j) = ((((m:ℤ)-j:ℤ)):ℝ) by push_cast; rfl]
  have hh := intervalIntegral.integral_comp_div (fun u => unit (u*((((m:ℤ)-j:ℤ)):ℝ)))
    (a := -(π*s)) (b := π*s) hs.ne'
  rw [neg_div,mul_div_cancel_right₀ _ hs.ne',orthogonal_base _ (sub_ne_zero.mpr he),smul_zero] at hh
  exact hh

lemma phase_cancel (F : ℕ → ℕ) (X t : ℝ) (j : ℤ) (n : ℕ) :
    dualPhase (center X) j t * probe F t X n = unit (t/√(center X) * ((F n:ℝ)-j)) := by
  rw [dualPhase,probe,center_eq,freq,← unit_add]
  congr 1
  ring

lemma one_term (W : ℕ → ℝ) (F : ℕ → ℕ) (X : ℝ) (hy : 0 < center X) (j : ℤ) (n : ℕ) :
    (∫ t : ℝ in -(π*√(center X))..π*√(center X),
      dualPhase (center X) j t * (Complex.ofReal (W n/X)*probe F t X n)) =
    Complex.ofReal (2*π*√(center X)/X) *
      (if (F n:ℤ) = j then (W n:ℂ) else 0) := by
  simp_rw [mul_left_comm (dualPhase _ _ _) (Complex.ofReal _),phase_cancel]
  rw [intervalIntegral.integral_const_mul,orthogonal (Real.sqrt_pos.mpr hy)]
  split
  · push_cast
    ring
  simp

end OGP.CL
end
end

section
/-! Compute both Fourier integrals with the same convention. -/
noncomputable section
open Finset Filter MeasureTheory OGP.Gain.Pairs
open scoped Classical Real Topology
namespace OGP.CL

variable {X y : ℝ}

theorem chart_exact (W : ℕ → ℝ) (h : ℤ) (hy : 0 < center X) (j : ℤ) :
    (∫ t : ℝ, dualPhase (center X) j t * chart W h X t) =
      Complex.ofReal (2*π*√(center X)/X * localSum W h X j) := by
  let S := Shift.indices h ⌊X⌋₊
  have he (t : ℝ) : dualPhase (center X) j t * chart W h X t =
      (domain X).indicator (fun u => dualPhase (center X) j u * actual W h X u) t := by
    by_cases ht : t ∈ domain X
    · rw [chart,Set.indicator_of_mem ht,Set.indicator_of_mem ht]
    rw [chart,Set.indicator_of_notMem ht,Set.indicator_of_notMem ht,mul_zero]
  have hn : 0 ≤ π*√(center X) := by positivity
  simp_rw [he]
  rw [integral_indicator (by exact measurableSet_Ioc : MeasurableSet (domain X)),domain,
    ← intervalIntegral.integral_of_le (neg_le_self hn),localSum,Complex.ofReal_mul,Complex.ofReal_sum,
    sum_filter,mul_sum]
  simp_rw [actual,mul_sum]
  let g (n : ℕ) (t : ℝ) := dualPhase (center X) j t * (Complex.ofReal (W n/X)*probe (full h) t X n)
  have hc (n : ℕ) : Continuous (g n) :=
    (dual_continuous _ _).mul (continuous_const.mul (probe_continuous _ _ n))
  rw [intervalIntegral.integral_finsetSum (s := S) (f := g) (fun n _ => (hc n).intervalIntegrable _ _)]
  exact sum_congr rfl (fun n _ => one_term W (full h) X hy j n)

lemma root_factor :
    ((π:ℂ) / (1/2))^(1/2:ℂ) = (√(2*π):ℂ) := by
  rw [Real.sqrt_eq_rpow,Complex.ofReal_cpow (by positivity)]
  push_cast
  congr 1
  ring

lemma normal_transform (r : ℝ) :
    (∫ t : ℝ, unit (r*t) * normal t) =
      (√(2*π):ℂ) * Complex.ofReal (Real.exp (-(r^2/2))) := by
  have h := fourierIntegral_gaussian (b := (1:ℂ)/2) (by norm_num) (r:ℂ)
  rw [root_factor] at h
  have he (t : ℝ) : unit (r*t) * normal t =
      Complex.exp (Complex.I*r*t) * Complex.exp (-(1/2:ℂ)*(t:ℂ)^2) := by
    rw [unit,normal,Complex.ofReal_exp]
    push_cast
    congr 2 <;> ring
  simp_rw [he]
  rw [h,Complex.ofReal_exp]
  push_cast
  congr 2
  ring

lemma gauss_argument (hy : 0 < y) (j : ℤ) :
    -(((y-j)/√y)^2/2) = -((j:ℝ)-y)^2/(2*y) := by
  rw [div_pow,Real.sq_sqrt hy.le,sub_sq_comm y]
  ring

theorem model_exact (W : ℕ → ℝ) (hy : 0 < y) (j : ℤ) :
    (∫ t : ℝ, dualPhase y j t * model W t) =
      Complex.ofReal (mean W * (√(2*π) * Real.exp (-((j:ℝ)-y)^2/(2*y)))) := by
  simp_rw [model,mul_left_comm (dualPhase _ _ _) (mean W:ℂ),dualPhase]
  rw [integral_const_mul,normal_transform,gauss_argument hy,Complex.ofReal_mul,Complex.ofReal_mul]

end OGP.CL
end
end

section
/-! Uniform local Gaussian law. The error used for all j is the same
integral of the absolute difference of two characteristic functions. -/
noncomputable section
open Finset Filter MeasureTheory OGP.Gain.Pairs
open scoped Classical Real Topology
namespace OGP.CL

variable {N k : ℕ} {χ : DirichletCharacter ℂ N} {a : ℕ → ℂ}
    {W : ℕ → ℝ} {h : ℤ} {X ε y : ℝ}

lemma unscale (hx : 0 < X) (hy : 0 < y) (M L E : ℝ)
    (hb : |2*π*√y/X * L - M*(√(2*π)*E)| ≤ 2*π*ε) :
    |L - M*X/√(2*π*y)*E| ≤ ε*X/√y := by
  have hc : 0 < 2*π*√y/X := by positivity
  have he : 2*π*√y/X * (M*X/√(2*π*y)*E) = M*(√(2*π)*E) := by
    rw [Real.sqrt_mul (by positivity : 0 ≤ 2*π)]
    field_simp
    rw [Real.sq_sqrt (by positivity)]
    ring
  apply (mul_le_mul_iff_right₀ hc).mp
  rw [← abs_of_pos hc,← abs_mul,mul_sub,abs_of_pos hc,he]
  exact hb.trans_eq (by field_simp)

lemma uniform_error (W : ℕ → ℝ) (h : ℤ) (hx : 0 < X) (hy : 0 < center X)
    (hb : deviation W h X ≤ 2*π*ε) (j : ℤ) :
    |localSum W h X j - mean W*X/√(2*π*center X) *
      Real.exp (-((j:ℝ)-center X)^2/(2*center X))| ≤ ε*X/√(center X) := by
  have he := (compare_integrals W h X (dual_continuous (center X) j)
    (fun _ => unit_norm _)).trans hb
  rw [chart_exact W h hy,model_exact W hy,← Complex.ofReal_sub,Complex.norm_real,
    Real.norm_eq_abs] at he
  exact unscale hx hy _ _ _ he

lemma local_eq (W : ℕ → ℝ) (h : ℤ) (X : ℝ) (j : ℤ) :
    localSum W h X j = ∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ =>
      0 < (n:ℤ)+h ∧ (((n:ℤ)+h).toNat.primeFactorsList.length:ℤ) = j), W n := by
  rw [localSum,Shift.indices,filter_filter]
  refine sum_congr (filter_congr fun n _ => ?_) fun _ _ => rfl
  exact and_congr_right fun hh => by rw [full,index_pos hh,omega]

theorem local_law (f : Form N k χ a) (hh : h ≠ 0) (he : 0 < ε) :
    ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ j : ℤ,
      |(∑ n ∈ (Icc 1 ⌊X⌋₊).filter (fun n : ℕ =>
        0 < (n:ℤ)+h ∧ (((n:ℤ)+h).toNat.primeFactorsList.length:ℤ) = j), wt k a n)
        - mean (wt k a)*X/√(2*π*center X) * Real.exp (-((j:ℝ)-center X)^2/(2*center X))| ≤
        ε*X/√(center X) := by
  apply eventually_atTop.mp
  filter_upwards [eventually_gt_atTop 0,center_top.eventually_gt_atTop 0,
    (dominated f hh).eventually (gt_mem_nhds (by positivity : 0 < 2*π*ε))] with X hx hy hb j
  rw [← local_eq]
  exact uniform_error _ _ hx hy (le_of_lt hb) j

end OGP.CL
end
end
