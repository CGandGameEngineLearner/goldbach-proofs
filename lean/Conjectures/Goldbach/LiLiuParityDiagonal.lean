import Mathlib
import Conjectures.Goldbach.VinogradovThreePrimes

namespace LiDiagonal
open Filter Finset ArithmeticFunction

/-- All the discarded terms are controlled by the mass on proper
prime powers and the mass on divisors of N. -/
private lemma term_error {n N : ℕ} (hn : n ∈ Icc 1 N) {b : ℝ} (hb : |b| ≤ 1) :
    |(if n.Coprime N then vonMangoldt n ^ 2 * b else 0) -
        vonMangoldt n * Real.log n * b| ≤
      ((if ¬ n.Prime then vonMangoldt n else 0) +
       (if n ∣ N then vonMangoldt n else 0)) * Real.log N := by
  obtain ⟨hpos,hN⟩ := mem_Icc.mp hn
  have hl := Real.log_le_log (Nat.cast_pos.mpr (show 0 < n from hpos)) (Nat.cast_le.mpr hN)
  have hl₀ : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hpos.trans hN)
  have hv : 0 ≤ vonMangoldt n := vonMangoldt_nonneg
  by_cases hgood : n.Prime ∧ n.Coprime N
  · have hd := hgood.1.coprime_iff_not_dvd.mp hgood.2
    rw [ite_eq_left hgood.2]
    simp [hgood.1,hd,vonMangoldt_apply_prime hgood.1,sq]
  have hbad : vonMangoldt n ≤ (if ¬ n.Prime then vonMangoldt n else 0) +
      (if n ∣ N then vonMangoldt n else 0) := by
    by_cases hp : n.Prime
    · have hd : n ∣ N := by
        by_contra hd
        exact hgood ⟨hp,hp.coprime_iff_not_dvd.mpr hd⟩
      simp [hp,hd]
    rw [ite_eq_left hp]
    exact le_add_of_nonneg_right (by split <;> positivity)
  let x := if n.Coprime N then vonMangoldt n ^ 2 else 0
  have hx : 0 ≤ x := by unfold x; split <;> positivity
  have hx' : x ≤ vonMangoldt n * Real.log n := by
    have hv' := mul_le_mul_of_nonneg_left (vonMangoldt_le_log (n:=n)) hv
    unfold x
    split
    · rwa [sq]
    exact (mul_nonneg hv hv).trans hv'
  calc
    _ = |x - vonMangoldt n * Real.log n| * |b| := by
      rw [← abs_mul,sub_mul]
      unfold x
      split <;> simp
    _ ≤ |x - vonMangoldt n * Real.log n| := mul_le_of_le_one_right (abs_nonneg _) hb
    _ ≤ vonMangoldt n * Real.log n := by rw [abs_of_nonpos (sub_nonpos.mpr hx')]; linarith
    _ ≤ vonMangoldt n * Real.log N := mul_le_mul_of_nonneg_left hl hv
    _ ≤ _ := mul_le_mul_of_nonneg_right hbad hl₀

private lemma error_bound (f : ℝ → ℝ) (hf : ∀ x : ℝ, |f x| ≤ 1) {N : ℕ} (hN : 0 < N) :
    |(∑ n ∈ Icc 1 N, if Nat.Coprime n N then vonMangoldt n ^ 2 * f ((n:ℝ)/N) else 0) -
        ∑ n ∈ Icc 1 N, vonMangoldt n * Real.log n * f ((n:ℝ)/N)| ≤
      (Chebyshev.psi N - Chebyshev.theta N + Real.log N) * Real.log N := by
  have hd : (Icc 1 N).filter (fun n => n ∣ N) = N.divisors := by
    ext n
    rw [mem_filter,mem_Icc,Nat.mem_divisors]
    exact ⟨fun h => ⟨h.2,hN.ne'⟩,fun h =>
      ⟨⟨Nat.pos_of_dvd_of_pos h.1 hN,Nat.le_of_dvd hN h.1⟩,h.1⟩⟩
  have hi : Icc 1 N = Ioc 0 N := by ext; simp [Nat.succ_le_iff]
  rw [← sum_sub_distrib]
  apply (abs_sum_le_sum_abs _ _).trans
  apply (sum_le_sum (fun n hn => term_error hn (hf ((n:ℝ)/N)))).trans_eq
  rw [← sum_mul,sum_add_distrib,← sum_filter,← sum_filter,hd,vonMangoldt_sum,
    Chebyshev.psi_sub_theta_eq_sum_not_prime,Nat.floor_natCast,hi]

theorem arith (f : ℝ → ℝ) (hf : ∀ x : ℝ, |f x| ≤ 1) :
    Filter.Tendsto (fun N : ℕ => (1 / (N : ℝ)) *
      ((∑ n ∈ Finset.Icc 1 N, if Nat.Coprime n N then
        ArithmeticFunction.vonMangoldt n ^ 2 * f ((n : ℝ) / N) else 0) -
        ∑ n ∈ Finset.Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.log n *
          f ((n : ℝ)/N))) Filter.atTop (nhds 0) := by
  obtain ⟨C,hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  let g (N : ℕ) := Real.log N / Real.sqrt N
  have hg : Tendsto g atTop (nhds 0) := by
    have h := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero
    simpa only [g,Real.sqrt_eq_rpow,Function.comp_def] using h.comp tendsto_natCast_atTop_atTop
  have hu : Tendsto (fun N => C*g N + g N^2) atTop (nhds 0) := by
    simpa using (hg.const_mul C).add (hg.pow 2)
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hu
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hN
  have hl : 0 ≤ Real.log N := Real.log_nonneg (by exact_mod_cast hN)
  simp only [Function.comp_apply, abs_mul, abs_of_pos (by positivity : 0 < 1/(N:ℝ))]
  calc
    _ ≤ (1/(N:ℝ)) * ((C*Real.sqrt N + Real.log N)*Real.log N) :=
      mul_le_mul_of_nonneg_left ((error_bound f hf hN).trans
        (mul_le_mul_of_nonneg_right (add_le_add_left (hC _) _) hl)) (by positivity)
    _ = _ := by
      unfold g
      have hs := Real.sqrt_pos.mpr hn
      field_simp
      rw [Real.sq_sqrt hn.le]

end LiDiagonal

namespace LiDiagonal

/-- The modulus-one specialization of the quantitative prime number theorem.
Use a constant valid down to x = 1 for the summation by parts argument. -/
theorem pnt : ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 1 ≤ x →
    |Chebyshev.psi x - x| * (1 + Real.log x)^2 ≤ C * x := by
  obtain ⟨M, hM, x₀, hx₀, h⟩ :=
    GoldbachMajorArc.progression_error ((2:ℕ):ℝ) 1 (by norm_num) zero_lt_one
  let X := max x₀ (Real.exp 1)
  have hX : 1 ≤ X := hx₀.le.trans (le_max_left _ _)
  let K := (Chebyshev.psi X + X) * (1 + Real.log X)^2
  refine ⟨max (4*M) K, lt_of_lt_of_le (by positivity) (le_max_left _ _), ?_⟩
  intro x hx
  have hxp : 0 < x := zero_lt_one.trans_le hx
  rcases le_total X x with hx' | hx'
  · have hl : 1 ≤ Real.log x :=
      (Real.le_log_iff_exp_le hxp).mpr ((le_max_right _ _).trans hx')
    have hlog : 0 < Real.log x := zero_lt_one.trans_le hl
    have hψ : |Chebyshev.psi x - x| ≤ M*x*(Real.log x)^(-((2:ℕ):ℝ)) := by
      simpa [Chebyshev.psi, OAI.LargePrimeGaps.residuePrefix, OAI.LargePrimeGaps.residueSlice,
        Nat.mod_one, Nat.totient_one] using
        h x ((le_max_left _ _).trans hx') 1 0 Nat.one_pos (by simpa using hl) (by decide) (by decide)
    rw [Real.rpow_neg hlog.le, Real.rpow_natCast, ← div_eq_mul_inv] at hψ
    calc
      _ ≤ (M*x / (Real.log x)^2) * (2*Real.log x)^2 :=
        mul_le_mul hψ (pow_le_pow_left₀ (by positivity) (by linarith) 2)
          (sq_nonneg _) (by positivity)
      _ = 4*M*x := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) hxp.le
  · have hψ : |Chebyshev.psi x - x| ≤ Chebyshev.psi X + X := by
      have hmono := Chebyshev.psi_mono hx'
      rw [abs_le]
      constructor <;> linarith [Chebyshev.psi_nonneg x]
    have hsmall : |Chebyshev.psi x - x| * (1 + Real.log x)^2 ≤ K := by
      unfold K
      exact mul_le_mul hψ (pow_le_pow_left₀
        (add_nonneg zero_le_one (Real.log_nonneg hx))
        (add_le_add_right (Real.log_le_log hxp hx') _) 2) (sq_nonneg _) (by positivity)
    exact (hsmall.trans (le_max_right _ _)).trans
      (le_mul_of_one_le_right (le_max_of_le_left (by positivity)) hx)

end LiDiagonal

namespace LiDiagonal
open Finset MeasureTheory Filter
open scoped Topology

/-- Abel summation on the initial segment, rescaled to the unit interval. -/
private theorem abel_sum (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f) (hone : f 1 = 0)
    (N : ℕ) (hn : 0 < N) :
    (∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * f ((n:ℝ) / N)) =
      -(∫ u in (0:ℝ)..1, Chebyshev.psi ((N:ℝ)*u) * deriv f u) := by
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr hn
  let g : ℝ → ℝ := fun x => f (x / N)
  have hd (x : ℝ) : HasDerivAt g (deriv f (x/N) * (1/(N:ℝ))) x :=
    ((hf.differentiable one_ne_zero (x/N)).hasDerivAt).comp x ((hasDerivAt_id' x).div_const (N:ℝ))
  have hg : Continuous (deriv g) := by
    rw [show deriv g = fun x => deriv f (x/N) * (1/(N:ℝ)) from funext fun x => (hd x).deriv]
    exact ((hf.continuous_deriv le_rfl).comp (continuous_id.div_const (N:ℝ))).mul continuous_const
  have hs : (∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * f ((n:ℝ) / N)) =
      ∑ n ∈ Icc 0 N, g n * ArithmeticFunction.vonMangoldt n := by
    rw [← add_sum_Ioc_eq_sum_Icc (Nat.zero_le N), ← Icc_add_one_left_eq_Ioc]
    simp only [zero_add,ArithmeticFunction.map_zero,mul_zero]
    exact sum_congr rfl fun _ _ => mul_comm _ _
  have hscale := intervalIntegral.smul_integral_comp_mul_left (a := 0) (b := 1)
    (fun t => deriv g t * Chebyshev.psi t) (N:ℝ)
  rw [smul_eq_mul,mul_zero,mul_one,← intervalIntegral.integral_const_mul] at hscale
  have hgn : g N = 0 := by rw [show g N = f ((N:ℝ)/N) from rfl,div_self hN.ne',hone]
  rw [hs,sum_mul_eq_sub_integral_mul' ArithmeticFunction.vonMangoldt N
    (fun x _ => (hd x).differentiableAt) hg.integrableOn_Icc,hgn,zero_mul,zero_sub]
  simp_rw [← Chebyshev.psi_eq_sum_Icc]
  rw [← intervalIntegral.integral_of_le hN.le,← hscale]
  congr 1
  refine intervalIntegral.integral_congr fun x _ => ?_
  rw [(hd _).deriv,mul_div_cancel_left₀ _ hN.ne']
  field_simp

private theorem middle_integral {f : ℝ → ℝ}
    (hs : ∀ u : ℝ, f u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (g : ℝ → ℝ) :
    (∫ u in (0:ℝ)..1, g u * deriv f u) =
      ∫ u in (1/3:ℝ)..(2/3), g u * deriv f u := by
  have hz (x : ℝ) (hx : x ∉ Set.Icc (1/3:ℝ) (2/3)) : g x * deriv f x = 0 := by
    have he : f =ᶠ[𝓝 x] fun _ => (0:ℝ) := by
      filter_upwards [isClosed_Icc.isOpen_compl.mem_nhds hx] with u hu
      exact Classical.byContradiction fun h => hu (hs u h)
    rw [he.deriv_eq,deriv_const',mul_zero]
  rw [intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_of_le (by norm_num : (1/3:ℝ) ≤ 2/3),
    ← integral_Icc_eq_integral_Ioc, ← integral_Icc_eq_integral_Ioc,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz]
  exact setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
    hz x (fun h => hx (Set.Icc_subset_Icc (by norm_num) (by norm_num) h))

theorem abel (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hs : ∀ u : ℝ, f u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) (N : ℕ) (hn : 3 ≤ N) :
    (∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * f ((n:ℝ) / N)) -
      (N:ℝ) * (∫ u in (0:ℝ)..1, f u) =
      -(∫ u in (1/3:ℝ)..(2/3), (Chebyshev.psi ((N:ℝ)*u) - N*u) * deriv f u) := by
  have hone : f 1 = 0 := by
    by_contra hn
    linarith [(hs 1 hn).2]
  have hdf := hf.continuous_deriv le_rfl
  have hparts : (∫ u in (0:ℝ)..1, u * deriv f u) = -(∫ u in (0:ℝ)..1, f u) := by
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      (a := 0) (b := 1) (u := fun x => x) (v := f) (u' := fun _ => 1) (v' := deriv f)
      continuous_id.continuousOn hf.continuous.continuousOn
      (fun x _ => hasDerivAt_id' x) (fun x _ => (hf.differentiable one_ne_zero x).hasDerivAt)
      intervalIntegrable_const (hdf.intervalIntegrable _ _)
    simpa [hone] using h
  have hmono : Monotone (fun u : ℝ => Chebyshev.psi ((N:ℝ)*u)) :=
    fun _ _ h => Chebyshev.psi_mono (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  have hp : IntervalIntegrable (fun u => Chebyshev.psi ((N:ℝ)*u) * deriv f u) volume 0 1 :=
    hmono.intervalIntegrable.mul_continuousOn hdf.continuousOn
  have ht : IntervalIntegrable (fun u => (N:ℝ)*(u * deriv f u)) volume 0 1 :=
    (continuous_const.mul (continuous_id.mul hdf)).intervalIntegrable _ _
  rw [abel_sum f hf hone N (by omega), ← middle_integral hs]
  simp_rw [sub_mul,mul_assoc (N:ℝ)]
  rw [intervalIntegral.integral_sub hp ht,intervalIntegral.integral_const_mul,hparts]
  ring

end LiDiagonal

namespace LiDiagonal

open Filter
open scoped Topology

private theorem central_pnt {C : ℝ} (hc : 0 < C)
    (h : ∀ x : ℝ, 1 ≤ x → |Chebyshev.psi x - x| * (1 + Real.log x)^2 ≤ C * x)
    {x u : ℝ} (hx : 3 ≤ x) (hu : u ∈ Set.Icc (1/3:ℝ) (2/3)) :
    ‖Chebyshev.psi (x*u) - x*u‖ ≤ 9*C*x / (1+Real.log x)^2 := by
  obtain ⟨hl,hr⟩ := hu
  have hx' : 1 ≤ x := by linarith
  have hxu : 1 ≤ x*u := by nlinarith
  have hux : x*u ≤ x := by nlinarith
  have hlog := Real.log_nonneg hxu
  have hlog' := Real.log_nonneg hx'
  have hratio : 1+Real.log x ≤ 3*(1+Real.log (x*u)) := by
    have h₁ := Real.log_le_log (by linarith : 0 < x) (show x ≤ 3*(x*u) by nlinarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at h₁
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)]
  rw [Real.norm_eq_abs, le_div_iff₀ (by positivity)]
  calc
    _ ≤ |Chebyshev.psi (x*u) - x*u| * (3*(1+Real.log (x*u)))^2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hratio 2) (abs_nonneg _)
    _ = 9*(|Chebyshev.psi (x*u) - x*u| * (1+Real.log (x*u))^2) := by ring
    _ ≤ 9*(C*x) := mul_le_mul_of_nonneg_left
      ((h _ hxu).trans (mul_le_mul_of_nonneg_left hux hc.le)) (by norm_num)
    _ = _ := by ring

theorem integral_error (g : ℝ → ℝ) (hg : Continuous g) :
    Filter.Tendsto (fun N : ℕ => ((1 + Real.log N) / (N:ℝ)) *
      (∫ u in (1/3:ℝ)..(2/3), (Chebyshev.psi ((N:ℝ)*u) - N*u) * g u))
      Filter.atTop (nhds 0) := by
  obtain ⟨C, hc, h⟩ := pnt
  obtain ⟨K, hk⟩ := (isCompact_Icc (a := (1/3:ℝ)) (b := 2/3)).exists_bound_of_continuousOn
    hg.continuousOn
  have ht : Tendsto (fun N : ℕ => 1 + Real.log N) atTop atTop :=
    tendsto_atTop_add_const_left _ _ (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have ht' : Tendsto (fun N : ℕ => 9*C*|K| / (1 + Real.log N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop ht
  rw [tendsto_zero_iff_norm_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht'
    (Eventually.of_forall fun _ => norm_nonneg _) ?_
  filter_upwards [eventually_ge_atTop 3] with N hN
  have hN' : (3:ℝ) ≤ N := by exact_mod_cast hN
  have hlog := Real.log_nonneg (by linarith : 1 ≤ (N:ℝ))
  have hbd : ‖∫ u in (1/3:ℝ)..(2/3), (Chebyshev.psi ((N:ℝ)*u) - N*u) * g u‖ ≤
      9*C*N / (1+Real.log N)^2 * |K| := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const ?_).trans
      (mul_le_of_le_one_right (by positivity) (by norm_num))
    intro u hu
    rw [Set.uIoc_of_le (by norm_num : (1/3:ℝ) ≤ 2/3)] at hu
    have hi := Set.Ioc_subset_Icc_self hu
    rw [norm_mul]
    exact mul_le_mul (central_pnt hc h hN' hi) ((hk u hi).trans (le_abs_self _))
      (norm_nonneg _) (by positivity)
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left hbd (by positivity)).trans (le_of_eq ?_)
  field_simp

end LiDiagonal

namespace LiDiagonal
open Filter Topology

theorem smooth (φ : ℝ → ℝ) (hf : ContDiff ℝ 1 φ)
    (hs : ∀ u : ℝ, φ u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    ContDiff ℝ 1 (fun u => φ u ^ 2 * Real.log u) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  by_cases hx : x = 0
  · subst x
    have he : (fun u : ℝ => φ u ^ 2 * Real.log u) =ᶠ[𝓝 (0:ℝ)] (fun _ => (0:ℝ)) := by
      filter_upwards [gt_mem_nhds (by norm_num : (0:ℝ) < 1/3)] with u hu
      have hz : φ u = 0 := by
        by_contra h
        exact not_le_of_gt hu (hs u h).1
      simp [hz]
    apply ContDiffAt.congr_of_eventuallyEq _ he
    exact contDiffAt_const
  exact (hf.contDiffAt.pow 2).mul (contDiffAt_id.log hx)

end LiDiagonal

namespace LiDiagonal

open Filter Finset

noncomputable def residue (f : ℝ → ℝ) (N : ℕ) :=
  (1/(N:ℝ)) * ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * f ((n:ℝ)/N)
    - (∫ u in (0:ℝ)..1, f u)

theorem weighted (f : ℝ → ℝ) (hf : ContDiff ℝ 1 f)
    (hs : ∀ u : ℝ, f u ≠ 0 → 1/3 ≤ u ∧ u ≤ 2/3) :
    Tendsto (fun N : ℕ => (1 + Real.log N) * residue f N) atTop (nhds 0) ∧
    Tendsto (residue f) atTop (nhds 0) := by
  have h := (integral_error (deriv f) (hf.continuous_deriv le_rfl)).neg
  rw [neg_zero] at h
  have he : Tendsto (fun N : ℕ => (1 + Real.log N) * residue f N) atTop (nhds 0) := by
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 3] with N hN
    have hp : (N:ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [residue]
    rw [← mul_neg,← abel f hf hs N hN]
    field_simp
  refine ⟨he,?_⟩
  have hg : Tendsto (fun N : ℕ => 1 + Real.log N) atTop atTop :=
    tendsto_atTop_mono (fun N => le_add_of_nonneg_left zero_le_one)
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  refine (he.div_atTop hg).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hlog := Real.log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast hN)
  exact mul_div_cancel_left₀ _ (by positivity)

theorem separate (f : ℝ → ℝ) {N : ℕ} (hN : 0 < N) :
    (∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * Real.log n * f ((n:ℝ)/N)) =
      Real.log N * (∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n * f ((n:ℝ)/N)) +
      ∑ n ∈ Icc 1 N, ArithmeticFunction.vonMangoldt n *
        (f ((n:ℝ)/N) * Real.log ((n:ℝ)/N)) := by
  rw [mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun n hn => ?_
  have hn' : 0 < n := (mem_Icc.mp hn).1
  rw [Real.log_div (by positivity) (by positivity)]
  ring

end LiDiagonal
open Filter LiDiagonal

theorem Conjectures.Goldbach.LiLiuParityDiagonal : (by
  classical
  exact ∀ φ : ℝ → ℝ, ContDiff ℝ (↑(⊤ : ENat) : WithTop ENat) φ → φ ≠ 0 →
    (∀ u : ℝ, 0 ≤ φ u ∧ φ u ≤ 1) → (∀ u : ℝ, φ u = φ (1 - u)) →
    (∀ u : ℝ, φ u ≠ 0 → 1 / 3 ≤ u ∧ u ≤ 2 / 3) →
    let c : ℝ := ∫ u in (0 : ℝ)..1, φ u ^ 2
    let ell : ℝ := ∫ u in (0 : ℝ)..1, φ u ^ 2 * Real.log u
    let D : ℕ → ℝ := fun N => (1 / (N : ℝ)) * ∑ n ∈ Finset.Icc 1 N,
      if Nat.Coprime n N then ArithmeticFunction.vonMangoldt n ^ 2 * φ ((n : ℝ) / N) ^ 2 else 0
    ∀ ε : ℝ, 0 < ε → ∃ N₀ : ℕ, ∀ (N : ℕ) [NeZero N], N₀ ≤ N → Even N →
      |D N - (c * Real.log N + ell)| < ε) := by
  classical
  intro φ hf _ hb _ hs c ell D
  have hf' : ContDiff ℝ 1 φ := hf.of_le (by simp)
  let f : ℝ → ℝ := fun u => φ u ^ 2
  let g : ℝ → ℝ := fun u => f u * Real.log u
  have hsf (u : ℝ) (hu : f u ≠ 0) := hs u (fun he => hu (by simp [f,he]))
  have hsg (u : ℝ) (hu : g u ≠ 0) := hsf u (fun he => hu (by simp [g,he]))
  obtain ⟨h₁,h₂⟩ := weighted f (hf'.pow 2) hsf
  have h₃ := (weighted g (smooth φ hf' hs) hsg).2
  have h₄ := arith f (by
    intro u
    rw [show f u = φ u ^ 2 from rfl,abs_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (hb u).1 (hb u).2)
  have hl : Tendsto (fun N => D N - (c*Real.log N + ell)) atTop (nhds 0) := by
    have H := h₄.add ((h₁.sub h₂).add h₃)
    simp only [sub_zero,add_zero] at H
    refine H.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    rw [separate f hN]
    unfold D c ell residue g f
    ring
  intro ε hε
  obtain ⟨N₀,h⟩ := eventually_atTop.1 ((Metric.tendsto_nhds.mp hl) ε hε)
  exact ⟨N₀,fun N _ hN _ => by simpa only [Real.dist_eq,sub_zero] using h N hN⟩
