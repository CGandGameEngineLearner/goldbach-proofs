import Mathlib
import Conjectures.Goldbach.AtgWheelAssembly
import Conjectures.Goldbach.AtgWheelTail
import Conjectures.Goldbach.AtgQuarterMixedSaving
import Conjectures.Goldbach.AtgOriginResidualSaving
import Conjectures.Goldbach.AtgResidualMajor

/-!
Adapted from Conjectures.Goldbach.AtgResidualMajor and
Conjectures.Goldbach.AtgQuarterWeightedTransfer (Apache-2.0).
We retain the full-tail constant 796/10000, reducing both the outer
error and the arc expense to 1/100000. This leaves enough room to
deduce the required coefficient even before adding the epsilon term.
-/
noncomputable section
namespace Residual
open Finset Real Filter MeasureTheory AtgWheel RestoreArc MovingArc TypeTwoDiagonal
variable {n m : ℕ}

theorem r04_expense_bound (h : Size n) :
    (∫ t in r₀ n..(1/4:ℝ), lossBudget n t) ≤ (n:ℝ)/100000 := by
  have h0 : 0 ≤ r₀ n := by unfold r₀; positivity
  have ha : Set.Ioc (r₀ n) (1/4:ℝ) ∩ major n ⊆ major n ∩ Set.Ioc (0:ℝ) 1 := by
    rw [Set.inter_comm]
    exact Set.inter_subset_inter_right _ (Set.Ioc_subset_Ioc h0 (by norm_num))
  have hf : volume (major n ∩ Set.Ioc (0:ℝ) 1) ≠ ⊤ :=
    ((measure_mono Set.inter_subset_right).trans_lt measure_Ioc_lt_top).ne
  have hv := volume_cover n
  rw [unitMeasure,measureReal_restrict_apply (major_meas n)] at hv
  rw [intervalIntegral.integral_of_le (origin_le h),lossBudget,
    setIntegral_indicator (major_meas n),setIntegral_const,smul_eq_mul]
  refine (mul_le_mul_of_nonneg_right ((measureReal_mono ha hf).trans hv) (expense_nn n)).trans ?_
  have hl := h.lpos
  have hn := h.posR
  have hh : 11200000 ≤ L n^8 := le_trans (by norm_num : (11200000:ℝ) ≤ 20^8)
    (pow_le_pow_left₀ (by norm_num) h.more 8)
  unfold rad expense allowance
  field_simp
  linarith only [hh]

theorem r04_outer_int (h : Size n) (hc : 12800000*(m:ℝ)^4 ≤ L n^2) :
    (∫ _ in -rad n..rad n, outerCost m n) ≤ (n:ℝ)/100000 := by
  rw [intervalIntegral.integral_const,smul_eq_mul,sub_neg_eq_add,← two_mul,outerCost]
  have hl := h.lpos
  have hn := h.posR
  unfold rad
  field_simp
  linarith only [hc]

theorem r04_centered_int (h : Size n) (he : Even n) (hm : 1 ≤ m) (hQ : m ≤ Q n)
    (hl : ∀ y ≥ m, ∀ k : ℕ, Even k → -(796/10000:ℝ) ≤ fullTail y k)
    (hc : 12800000*(m:ℝ)^4 ≤ L n^2) :
    -(7961/100000:ℝ)*n ≤ ∫ β in -rad n..rad n, combine n patch β := by
  have ha := (density_ii n (-rad n) (rad n)).const_mul (-(796/10000:ℝ))
  have hb : IntervalIntegrable (fun _ => outerCost m n) volume (-rad n) (rad n) :=
    continuous_const.intervalIntegrable _ _
  refine le_trans ?_ (intervalIntegral.integral_mono_on (neg_le_self (rad_nonneg n))
    (ha.sub hb) (combine_ii n patch_ii _ _) (fun _ ht => centered_low h he hm hQ hl ht))
  rw [intervalIntegral.integral_sub ha hb,intervalIntegral.integral_const_mul]
  linarith only [r04_outer_int h hc,density_int h]

theorem r04_residual_int (h : Size n) (hap : WideAp n) (he : Even n) (hm : 1 ≤ m) (hQ : m ≤ Q n)
    (hl : ∀ y ≥ m, ∀ k : ℕ, Even k → -(796/10000:ℝ) ≤ fullTail y k)
    (hc : 12800000*(m:ℝ)^4 ≤ L n^2) :
    -(7962/100000:ℝ)*n ≤ ∫ t in r₀ n..(1/4:ℝ), (major n).indicator (J n err err) t := by
  have ha := combine_ii n tilted_ii (r₀ n) (1/4)
  have hb : IntervalIntegrable (lossBudget n) volume (r₀ n) (1/4) :=
    ind_ii (continuous_const.intervalIntegrable _ _) (major_meas _)
  have hi := ind_ii ((AtgWheel.cont n err err).intervalIntegrable (r₀ n) (1/4)) (major_meas n)
  refine le_trans ?_ (intervalIntegral.integral_mono_on (origin_le h) (ha.sub hb) hi
    (fun _ ht => major_low h hap ht))
  rw [intervalIntegral.integral_sub ha hb,combine_eq h]
  linarith only [r04_centered_int h he hm hQ hl hc,r04_expense_bound h,h.posR]

theorem r04_finished : ∀ᶠ n : ℕ in atTop, Even n →
    -(7962/100000:ℝ)*n ≤ arc n err err - (∫ t in r₀ n..(1/4:ℝ), minorJ n err t) := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (full_lower.and (eventually_ge_atTop 1))
  have ht := (tendsto_natCast_atTop_atTop : Tendsto (fun n : ℕ => (n:ℝ)) atTop atTop)
  have hl : Tendsto L atTop atTop := Real.tendsto_log_atTop.comp ht
  filter_upwards [eventually_size,eventually_wide,hl.eventually_ge_atTop (m:ℝ),
    hl.eventually_ge_atTop (12800000*(m:ℝ)^4)] with n h hap h1 h2 he
  have hp : L n ≤ L n^2 := le_self_pow₀ (by linarith [h.more]) (by decide)
  rw [arc_diff]
  exact r04_residual_int h hap he (hm m le_rfl).2 (Nat.le_floor (h1.trans hp))
    (fun y hy => (hm y hy).1) (h2.trans hp)

end Residual
end

theorem Conjectures.Goldbach.RedMinorMissProfile : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let raw (x : ℕ) := err x / l x
  let flat (n : ℕ) := l n ^ 2 * ∫ t in r₀ n..(1/4:ℝ),
    @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n raw raw t)
  let S (n : ℕ) := (Finset.Icc 3 (n-3)).filter fun x => x.Prime ∧ (n-x).Prime
  let G (n : ℕ) := ∑ x ∈ S n, l x * l (n-x)
  let F (n : ℕ) (f g : ℕ → ℝ) := ∫ t in (0:ℝ)..(1/4:ℝ), J n f g t
  let O (n : ℕ) := ∫ t in (0:ℝ)..r₀ n, J n err err t
  let K (n : ℕ) := F n model model + 2*F n model err + O n + (arc n err err - cutArc n)
  exact ∀ ε : ℝ, 0 < ε → Ev fun n => S n = ∅ → cutArc n ≤ (ε-87/320)*n) := by
  classical
  intro Ev l pr model err wave J r₀ arc major minor cutArc raw flat S G F O K ε hε
  obtain ⟨N1, hN1_40, hN1⟩ := Conjectures.Goldbach.AtgQuarterMixedSaving (1 / 100000 : ℝ) (by norm_num)
  obtain ⟨N2, _, hN2⟩ := Conjectures.Goldbach.AtgOriginResidualSaving (1 / 100000 : ℝ) (by norm_num)
  obtain ⟨N3, hN3⟩ := Filter.eventually_atTop.mp Residual.r04_finished
  refine ⟨max (max N1 N2) (max N3 10000000), hN1_40.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro n hn heven miss
  have hn1 : N1 ≤ n := ((le_max_left _ _).trans (le_max_left _ _)).trans hn
  have hn2 : N2 ≤ n := ((le_max_right _ _).trans (le_max_left _ _)).trans hn
  have hn3 : N3 ≤ n := ((le_max_left _ _).trans (le_max_right _ _)).trans hn
  have hn4 : 10000000 ≤ n := ((le_max_right _ _).trans (le_max_right _ _)).trans hn
  have hn40 : 40003 ≤ n := hN1_40.trans hn1
  have hn_r : (40003 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn40
  have hfull_me : |∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t| ≤
      (1 / 100000 : ℝ) * (n : ℝ) :=
    hN1 n hn1 heven
  have horig_ee : |∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.err AtgWheel.err t| ≤
      (1 / 100000 : ℝ) * (n : ℝ) :=
    hN2 n hn2 heven
  have hres_maj : -(7962 / 100000 : ℝ) * (n : ℝ) ≤ AtgWheel.arc n AtgWheel.err AtgWheel.err - cutArc n :=
    hN3 n hn3 heven
  have hfull_mm : (45 / 128 : ℝ) * (n : ℝ) - 32 ≤
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t := by
    have hcounts := (WT.counts n hn40 heven).2
    have hB : (n : ℝ) ≤ 10 * ((WT.B n).card : ℝ) + 90 := by
      exact_mod_cast (show n ≤ 10 * (WT.B n).card + 90 by omega)
    have hF_eq : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), WT.F n t) =
        ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t := by
      apply intervalIntegral.integral_congr
      intro t _
      let P (x : ℕ) (t : ℝ) := Complex.exp (2 * Real.pi * Complex.I * x * t)
      have hw : AtgWheel.wave n AtgWheel.model t = ∑ x ∈ WT.A n, (15 / 4 : ℂ) * P x t := by
        unfold AtgWheel.wave AtgWheel.model WT.A P
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro x _
        split_ifs <;> simp
      change WT.F n t = (AtgWheel.wave n AtgWheel.model t * AtgWheel.wave n AtgWheel.model t *
        Complex.exp (-2 * Real.pi * Complex.I * n * t)).re
      rw [hw, Finset.sum_mul_sum, Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_mul, Complex.re_sum]
      apply Finset.sum_congr rfl
      intro y _
      let u : ℝ := 2 * Real.pi * (x + (y : ℝ) - n) * t
      have eq : (15 / 4 : ℂ) * P x t * (15 / 4 * P y t) * Complex.exp (-2 * Real.pi * Complex.I * n * t) =
          ((225 / 16 : ℝ) : ℂ) * Complex.exp ((u : ℂ) * Complex.I) := by
        unfold P u
        rw [show ∀ a b c : ℂ, 15 / 4 * a * (15 / 4 * b) * c = 225 / 16 * (a * b * c) by intros; ring,
          ← Complex.exp_add, ← Complex.exp_add]
        push_cast
        congr 2 <;> ring
      rw [eq, Complex.re_ofReal_mul]
      simp [WT.K, Complex.exp_re, u]
    have hval := WT.full n heven
    rw [hF_eq] at hval
    rw [hval]
    linarith
  have hfull_split :
      (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.pr AtgWheel.pr t) =
      (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.model t) +
        2 * (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.model AtgWheel.err t) +
        (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.err AtgWheel.err t) := by
    have hw (t : ℝ) : AtgWheel.wave n AtgWheel.pr t =
        AtgWheel.wave n AtgWheel.model t + AtgWheel.wave n AtgWheel.err t := by
      unfold AtgWheel.wave AtgWheel.err
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => by push_cast; ring
    have heq : AtgWheel.J n AtgWheel.pr AtgWheel.pr = fun t =>
        AtgWheel.J n AtgWheel.model AtgWheel.model t +
          2 * AtgWheel.J n AtgWheel.model AtgWheel.err t +
          AtgWheel.J n AtgWheel.err AtgWheel.err t := by
      ext t
      unfold AtgWheel.J
      rw [hw]
      simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im]
      ring
    have ha := (AtgWheel.cont n AtgWheel.model AtgWheel.model).intervalIntegrable (0 : ℝ) (1 / 4 : ℝ)
      (μ := MeasureTheory.volume)
    have hb := (show Continuous (fun t => 2 * AtgWheel.J n AtgWheel.model AtgWheel.err t) from
      continuous_const.mul (AtgWheel.cont n AtgWheel.model AtgWheel.err)).intervalIntegrable
      (0 : ℝ) (1 / 4 : ℝ) (μ := MeasureTheory.volume)
    have hc := (AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable (0 : ℝ) (1 / 4 : ℝ)
      (μ := MeasureTheory.volume)
    rw [heq, intervalIntegral.integral_add (ha.add hb) hc, intervalIntegral.integral_add ha hb,
      intervalIntegral.integral_const_mul]
  have hee_split :
      (∫ t in (0 : ℝ)..AtgWheel.r₀ n, AtgWheel.J n AtgWheel.err AtgWheel.err t) +
        AtgWheel.arc n AtgWheel.err AtgWheel.err =
      ∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.err AtgWheel.err t :=
    intervalIntegral.integral_add_adjacent_intervals
      ((AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable _ _)
      ((AtgWheel.cont n AtgWheel.err AtgWheel.err).intervalIntegrable _ _)
  have hno : ¬∃ x ∈ Finset.Icc 3 (n-3), x.Prime ∧ (n-x).Prime := by
    rintro ⟨x,hx,hp⟩
    have hxS : x ∈ S n := Finset.mem_filter.mpr ⟨hx,hp⟩
    rw [miss] at hxS
    exact Finset.notMem_empty _ hxS
  have hzero : (∫ t in (0 : ℝ)..(1 / 4 : ℝ), AtgWheel.J n AtgWheel.pr AtgWheel.pr t) = 0 :=
    AtgWheel.quarter n heven hno
  have hme_lo := (abs_le.mp hfull_me).1
  have horig_lo := (abs_le.mp horig_ee).1
  have hlarge : (10000000 : ℝ) ≤ (n:ℝ) := by exact_mod_cast hn4
  have hpos : 0 ≤ ε * (n:ℝ) := mul_nonneg hε.le (Nat.cast_nonneg _)
  linarith only [hlarge,hpos,hzero,hme_lo,horig_lo,hfull_mm,hfull_split,hee_split,hres_maj]
