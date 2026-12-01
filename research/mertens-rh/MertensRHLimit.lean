import Mathlib
import Conjectures.Goldbach.RhSchoenfeldPsi
import Conjectures.Goldbach.ExplicitPsiSubTheta
import Conjectures.Goldbach.MertensAbelBridge
import Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7

open scoped BigOperators
open Filter MeasureTheory

noncomputable section

namespace Conjectures.Goldbach.MertensRHLimit_aux

def M0 : ℝ := Real.eulerMascheroniConstant +
  ∑' (p : Nat.Primes), (Real.log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ))

def Efun (t : ℝ) : ℝ :=
  Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
    2 * t ^ (1 / 3 : ℝ) * Real.log t

def Sfun (x : ℝ) : ℝ :=
  ∑ p ∈ (Finset.Ioc 0 ⌊x⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)

def Gfun (t : ℝ) : ℝ := Efun t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)

def majfun (t : ℝ) : ℝ := (1 / 10 : ℝ) * (Real.log t + 1) / (t * Real.sqrt t)

lemma Sfun_eq_range (x : ℝ) :
    Sfun x = ∑ p ∈ (Finset.range (⌊x⌋₊ + 1)).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  unfold Sfun
  apply Finset.sum_congr _ (fun _ _ => rfl)
  ext p
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ioc]
  constructor
  · rintro ⟨⟨hp1, hp2⟩, hpp⟩
    exact ⟨by omega, hpp⟩
  · rintro ⟨hpr, hpp⟩
    exact ⟨⟨Nat.Prime.pos hpp, by omega⟩, hpp⟩

lemma Sfun_split {c b : ℝ} (hcb : c ≤ b) :
    Sfun b = Sfun c + ∑ p ∈ (Finset.Ioc ⌊c⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ) := by
  unfold Sfun
  have hfloor : ⌊c⌋₊ ≤ ⌊b⌋₊ := Nat.floor_mono hcb
  have hset : (Finset.Ioc 0 ⌊b⌋₊ : Finset ℕ) =
      Finset.Ioc 0 ⌊c⌋₊ ∪ Finset.Ioc ⌊c⌋₊ ⌊b⌋₊ := by
    ext p
    simp only [Finset.mem_Ioc, Finset.mem_union]
    omega
  have hdisj : Disjoint ((Finset.Ioc 0 ⌊c⌋₊ : Finset ℕ).filter Nat.Prime)
      ((Finset.Ioc ⌊c⌋₊ ⌊b⌋₊ : Finset ℕ).filter Nat.Prime) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_filter, Finset.mem_Ioc] at hp1 hp2
    omega
  rw [hset, Finset.filter_union, Finset.sum_union hdisj]

lemma tendsto_R : Tendsto (fun x : ℝ => Sfun x - Real.log (Real.log x)) atTop (nhds M0) := by
  have h := Conjectures.Cuts.Task5ec7200ff0d3a3308cbcb1f7
  have hR : Tendsto (fun x : ℝ => Sfun x - Real.log (Real.log x)) atTop
      (nhds (Real.eulerMascheroniConstant +
        ∑' (p : Nat.Primes), (Real.log (1 - 1 / ((p : ℕ) : ℝ)) + 1 / ((p : ℕ) : ℝ)))) := by
    refine h.congr' ?_
    filter_upwards with x
    rw [Sfun_eq_range]
  simpa only [M0] using hR

lemma theta_bound (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    {t : ℝ} (ht : (73.2 : ℝ) ≤ t) :
    |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ Efun t := by
  have ht2 : (2 : ℝ) ≤ t := by linarith
  have hpsi := Conjectures.Goldbach.RhSchoenfeldPsi hRH t ht
  have hsub := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound ht2
  have htheta := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev t
  have hpsum := Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev t
  have h1 : |Chebyshev.psi t - t| ≤ Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) := by
    simpa only [hpsum] using hpsi
  have h3 : (0 : ℝ) ≤ Chebyshev.psi t - Chebyshev.theta t := hsub.1
  have h2 : Chebyshev.psi t - Chebyshev.theta t ≤
      Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := hsub.2
  have htri : |Chebyshev.theta t - t| ≤
      |Chebyshev.theta t - Chebyshev.psi t| + |Chebyshev.psi t - t| := by
    have heq : Chebyshev.theta t - t =
        (Chebyshev.theta t - Chebyshev.psi t) + (Chebyshev.psi t - t) := by ring
    rw [heq]
    exact abs_add_le _ _
  have hswap : |Chebyshev.theta t - Chebyshev.psi t| = Chebyshev.psi t - Chebyshev.theta t := by
    have heq : Chebyshev.theta t - Chebyshev.psi t = -(Chebyshev.psi t - Chebyshev.theta t) := by
      ring
    rw [heq, abs_neg, abs_of_nonneg h3]
  have hmain : |Chebyshev.theta t - t| ≤ Efun t := by
    have := htri
    rw [hswap] at this
    have hE : Efun t = Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) +
        Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t := rfl
    rw [hE]
    linarith
  simpa only [htheta] using hmain

lemma Efun_cont {a b : ℝ} (ha : 0 < a) : ContinuousOn Efun (Set.Icc a b) := by
  have hpos : ∀ t ∈ Set.Icc a b, 0 < t := fun t ht => lt_of_lt_of_le ha ht.1
  have hs : ContinuousOn Real.sqrt (Set.Icc a b) := Real.continuous_sqrt.continuousOn
  have hl : ContinuousOn Real.log (Set.Icc a b) :=
    Real.continuousOn_log.mono (fun t ht => by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact (hpos t ht).ne')
  have hrpow : ContinuousOn (fun t : ℝ => t ^ (1 / 3 : ℝ)) (Set.Icc a b) := by
    have h1 : ContinuousOn (fun t : ℝ => Real.exp (Real.log t * (1 / 3 : ℝ)))
        (Set.Icc a b) := by
      apply Real.continuous_exp.comp_continuousOn
      exact hl.mul_const _
    refine h1.congr ?_
    intro t ht
    exact Real.rpow_def_of_pos (hpos t ht) (1 / 3 : ℝ)
  have h1 : ContinuousOn (fun t : ℝ => Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi))
      (Set.Icc a b) := (hs.mul (hl.pow 2)).div_const _
  have h2 : ContinuousOn (fun t : ℝ => Real.log 4 * Real.sqrt t) (Set.Icc a b) :=
    continuousOn_const.mul hs
  have h3 : ContinuousOn (fun t : ℝ => 2 * t ^ (1 / 3 : ℝ) * Real.log t) (Set.Icc a b) :=
    (hrpow.const_mul 2).mul hl
  have hall : ContinuousOn (fun t : ℝ =>
      Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) +
        (Real.log 4 * Real.sqrt t + 2 * t ^ (1 / 3 : ℝ) * Real.log t)) (Set.Icc a b) :=
    h1.add (h2.add h3)
  convert hall using 2 with t
  simp only [Efun, add_assoc]

/-- `log 10 > 2.3`. Proved via `exp 23 < 10^10`. -/
lemma log_ten_gt : (2.3 : ℝ) < Real.log 10 := by
  have hexp23_lt : Real.exp 23 < (10 : ℝ) ^ 10 := by
    have h1 : (Real.exp 1) ^ 23 < (2.7182818286 : ℝ) ^ 23 :=
      pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos 1).le (by norm_num)
    have h2 : (2.7182818286 : ℝ) ^ 23 < (10 : ℝ) ^ 10 := by norm_num
    have hexp : Real.exp 23 = (Real.exp 1) ^ 23 := by
      rw [show (23 : ℝ) = ((23 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [hexp]
    linarith
  have h10 : (Real.exp 2.3) ^ 10 < (10 : ℝ) ^ 10 := by
    have hexp : Real.exp 23 = (Real.exp 2.3) ^ 10 := by
      rw [show (23 : ℝ) = ((10 : ℕ) : ℝ) * (2.3 : ℝ) by norm_num, Real.exp_nat_mul]
    linarith
  have hexp23 : Real.exp 2.3 < 10 := by
    by_contra hle
    have hle' : (10 : ℝ) ≤ Real.exp 2.3 := le_of_not_gt hle
    have h : (10 : ℝ) ^ 10 ≤ (Real.exp 2.3) ^ 10 :=
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 10) hle' 10
    linarith
  have hlog := Real.log_lt_log (Real.exp_pos 2.3) hexp23
  rwa [Real.log_exp] at hlog

/-- The log threshold coming from `x ≥ 10^19`. -/
lemma log_ge_1e19 (x : ℝ) (hx : (10 : ℝ) ^ 19 ≤ x) : (43.7 : ℝ) ≤ Real.log x := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
  have h1 : Real.log ((10 : ℝ) ^ 19) ≤ Real.log x := Real.log_le_log h10pos hx
  have h2 : Real.log ((10 : ℝ) ^ 19) = 19 * Real.log 10 := by
    rw [Real.log_pow]
    norm_num
  have h3 : (43.7 : ℝ) < 19 * Real.log 10 := by nlinarith [log_ten_gt]
  linarith

/-- Generalized `Efun_le` at the threshold `10^19` (instead of `exp 100`). -/
lemma Efun_le (t : ℝ) (ht : (10 : ℝ) ^ 19 ≤ t) :
    Efun t ≤ (1 / 10 : ℝ) * (Real.log t) ^ 2 * Real.sqrt t := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
  have ht1 : (1 : ℝ) ≤ t := by
    have h : (1 : ℝ) ≤ (10 : ℝ) ^ 19 := by norm_num
    linarith
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le h10pos ht
  have hst : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hL : (43.7 : ℝ) ≤ Real.log t := log_ge_1e19 t ht
  have hL0 : (0 : ℝ) < Real.log t := by linarith
  have hL2 : (43.7 : ℝ) ^ 2 ≤ (Real.log t) ^ 2 := by
    have h := mul_le_mul hL hL (by norm_num : (0 : ℝ) ≤ 43.7) hL0.le
    calc (43.7 : ℝ) ^ 2 = 43.7 * 43.7 := by ring
      _ ≤ Real.log t * Real.log t := h
      _ = (Real.log t) ^ 2 := by ring
  have hthird : t ^ (1 / 3 : ℝ) ≤ Real.sqrt t := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by norm_num)
  have hpi : (3.1415 : ℝ) ≤ Real.pi := by linarith [Real.pi_gt_d20]
  have hinv : 1 / (8 * Real.pi) ≤ 0.04 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
    nlinarith
  have hlog4 : Real.log 4 ≤ (2 : ℝ) := by
    have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
      rw [← Real.log_mul (by norm_num) (by norm_num)]; norm_num
    have h2 : Real.log 2 ≤ (1 : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    linarith
  have h1 : Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi)
      ≤ 0.04 * (Real.log t) ^ 2 * Real.sqrt t := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < 8 * Real.pi)]
    nlinarith [mul_nonneg (sq_nonneg (Real.log t)) hst]
  have h2 : Real.log 4 * Real.sqrt t ≤ (1 / 300 : ℝ) * (Real.log t) ^ 2 * Real.sqrt t := by
    have hq : (1 / 300 : ℝ) * (Real.log t) ^ 2 ≥ 2 := by nlinarith [hL2]
    have hq2 := mul_le_mul_of_nonneg_right hq hst
    nlinarith [hq2]
  have h3 : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤
      (1 / 20 : ℝ) * (Real.log t) ^ 2 * Real.sqrt t := by
    have h40 : (40 : ℝ) ≤ Real.log t := by linarith
    have hprod : (40 : ℝ) * Real.log t ≤ Real.log t * Real.log t :=
      mul_le_mul_of_nonneg_right h40 hL0.le
    have hq : 2 * Real.log t ≤ (1 / 20 : ℝ) * (Real.log t) ^ 2 := by nlinarith [hprod]
    have hstep : 2 * t ^ (1 / 3 : ℝ) * Real.log t ≤ 2 * Real.sqrt t * Real.log t := by
      nlinarith
    have hstep2 : 2 * Real.sqrt t * Real.log t ≤
        (1 / 20 : ℝ) * (Real.log t) ^ 2 * Real.sqrt t := by
      have hq2 := mul_le_mul_of_nonneg_right hq hst
      nlinarith [hq2]
    linarith
  have heq : Efun t = Real.sqrt t * (Real.log t) ^ 2 / (8 * Real.pi) + Real.log 4 * Real.sqrt t +
      2 * t ^ (1 / 3 : ℝ) * Real.log t := rfl
  rw [heq]
  have hnn : (0 : ℝ) ≤ (Real.log t) ^ 2 * Real.sqrt t := by positivity
  nlinarith [h1, h2, h3, hnn]

lemma pointwise (t : ℝ) (ht : (10 : ℝ) ^ 19 ≤ t) : Gfun t ≤ majfun t := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
  have ht0 : (0 : ℝ) < t := lt_of_lt_of_le h10pos ht
  have hL : (0 : ℝ) < Real.log t := by
    have := log_ge_1e19 t ht
    linarith
  have hE := Efun_le t ht
  have hkey : Efun t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
      ≤ ((1 / 10 : ℝ) * (Real.log t) ^ 2 * Real.sqrt t) * (Real.log t + 1) /
          (t ^ 2 * (Real.log t) ^ 2) := by
    have hden : (0 : ℝ) < t ^ 2 * (Real.log t) ^ 2 := by positivity
    have hnum : (0 : ℝ) ≤ Real.log t + 1 := by linarith
    apply div_le_div_of_nonneg_right ?_ hden.le
    exact mul_le_mul_of_nonneg_right hE hnum
  have hst : (0 : ℝ) ≤ Real.sqrt t := Real.sqrt_nonneg t
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht0.le
  have hsimp : ((1 / 10 : ℝ) * (Real.log t) ^ 2 * Real.sqrt t) * (Real.log t + 1) /
      (t ^ 2 * (Real.log t) ^ 2) = (1 / 10 : ℝ) * (Real.log t + 1) / (t * Real.sqrt t) := by
    have hL2 : (Real.log t) ^ 2 ≠ 0 := by positivity
    have ht2 : t ^ 2 ≠ 0 := by positivity
    have htne : t ≠ 0 := ht0.ne'
    have hstne : Real.sqrt t ≠ 0 := by positivity
    field_simp
    nlinarith [hsq]
  rw [hsimp] at hkey
  exact hkey

lemma prim_deriv (t : ℝ) (ht : 0 < t) :
    HasDerivAt (fun s : ℝ => -2 * (Real.log s + 3) / Real.sqrt s)
      ((Real.log t + 1) / (t * Real.sqrt t)) t := by
  have hsq : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht.le
  have hst : Real.sqrt t ≠ 0 := by positivity
  have hlog : HasDerivAt (fun s : ℝ => Real.log s) (t⁻¹) t := Real.hasDerivAt_log ht.ne'
  have hconst : HasDerivAt (fun s : ℝ => Real.log s + 3) (t⁻¹) t :=
    hlog.add_const 3
  have hsqrt : HasDerivAt (fun s : ℝ => Real.sqrt s) (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt ht.ne'
  have hnum : HasDerivAt (fun s : ℝ => -2 * (Real.log s + 3)) (-2 * t⁻¹) t :=
    hconst.const_mul (-2 : ℝ)
  have hquot : HasDerivAt (fun s : ℝ => (-2 * (Real.log s + 3)) / Real.sqrt s)
      (((-2 * t⁻¹) * Real.sqrt t - (-2 * (Real.log t + 3)) * (1 / (2 * Real.sqrt t))) /
        (Real.sqrt t) ^ 2) t :=
    hnum.div hsqrt hst
  have hfun : (fun s : ℝ => -2 * (Real.log s + 3) / Real.sqrt s) =
      fun s : ℝ => (-2 * (Real.log s + 3)) / Real.sqrt s := by
    ext s; ring
  rw [hfun]
  have hgoal : (((-2 * t⁻¹) * Real.sqrt t - (-2 * (Real.log t + 3)) * (1 / (2 * Real.sqrt t))) /
      (Real.sqrt t) ^ 2) = (Real.log t + 1) / (t * Real.sqrt t) := by
    have hsq2 : (Real.sqrt t) ^ 2 = t := by rw [pow_two]; exact hsq
    field_simp
    rw [hsq2]
    ring_nf
  rw [hgoal] at hquot
  exact hquot

lemma integral_bound {c b : ℝ} (hc : (10 : ℝ) ^ 19 ≤ c) (hcb : c ≤ b) :
    ∫ t in c..b, Gfun t ≤ 0.2 * (Real.log c + 3) / Real.sqrt c := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
  have hcpos : (0 : ℝ) < c := lt_of_lt_of_le h10pos hc
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le hcpos hcb
  have hGcont : ContinuousOn Gfun (Set.Icc c b) := by
    have hE := Efun_cont (a := c) (b := b) hcpos
    have hlog : ContinuousOn Real.log (Set.Icc c b) :=
      Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (lt_of_lt_of_le hcpos ht.1).ne')
    have hnum : ContinuousOn (fun t : ℝ => Real.log t + 1) (Set.Icc c b) :=
      hlog.add continuousOn_const
    have hden : ContinuousOn (fun t : ℝ => t ^ 2 * (Real.log t) ^ 2) (Set.Icc c b) :=
      (continuousOn_id.pow 2).mul (hlog.pow 2)
    have hden0 : ∀ t ∈ Set.Icc c b, t ^ 2 * (Real.log t) ^ 2 ≠ 0 := by
      intro t ht
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hcpos ht.1
      have hLt : (0 : ℝ) < Real.log t := by
        have hlogc : (43.7 : ℝ) ≤ Real.log c := log_ge_1e19 c hc
        have := Real.log_le_log hcpos ht.1
        linarith
      positivity
    exact (hE.mul hnum).div hden hden0
  have hmajcont : ContinuousOn majfun (Set.Icc c b) := by
    have hlog : ContinuousOn Real.log (Set.Icc c b) :=
      Real.continuousOn_log.mono (fun t ht => by
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
        exact (lt_of_lt_of_le hcpos ht.1).ne')
    have hnum : ContinuousOn (fun t : ℝ => (1 / 10 : ℝ) * (Real.log t + 1)) (Set.Icc c b) :=
      (hlog.add continuousOn_const).const_mul _
    have hden : ContinuousOn (fun t : ℝ => t * Real.sqrt t) (Set.Icc c b) :=
      continuousOn_id.mul Real.continuous_sqrt.continuousOn
    have hden0 : ∀ t ∈ Set.Icc c b, t * Real.sqrt t ≠ 0 := by
      intro t ht
      have ht0 : (0 : ℝ) < t := lt_of_lt_of_le hcpos ht.1
      have : (0 : ℝ) < Real.sqrt t := Real.sqrt_pos.mpr ht0
      positivity
    exact hnum.div hden hden0
  have hGcont' : ContinuousOn Gfun (Set.uIcc c b) := by
    rw [Set.uIcc_of_le hcb]; exact hGcont
  have hmajcont' : ContinuousOn majfun (Set.uIcc c b) := by
    rw [Set.uIcc_of_le hcb]; exact hmajcont
  have hGint : IntervalIntegrable Gfun volume c b := hGcont'.intervalIntegrable
  have hmajint : IntervalIntegrable majfun volume c b := hmajcont'.intervalIntegrable
  have hmono : ∫ t in c..b, Gfun t ≤ ∫ t in c..b, majfun t := by
    apply intervalIntegral.integral_mono_on hcb hGint hmajint
    intro t ht
    exact pointwise t (le_trans hc ht.1)
  have hder (t : ℝ) (ht : t ∈ Set.uIcc c b) :
      HasDerivAt (fun s : ℝ => (1 / 10 : ℝ) * (-2 * (Real.log s + 3) / Real.sqrt s))
        (majfun t) t := by
    have ht0 : (0 : ℝ) < t := by
      rcases Set.mem_uIcc.mp ht with h | h <;> linarith [hcpos]
    have hval : majfun t = (1 / 10 : ℝ) * ((Real.log t + 1) / (t * Real.sqrt t)) := by
      unfold majfun
      ring
    rw [hval]
    exact (prim_deriv t ht0).const_mul (1 / 10 : ℝ)
  have heq : ∫ t in c..b, majfun t =
      (1 / 10 : ℝ) * (-2 * (Real.log b + 3) / Real.sqrt b) -
        (1 / 10 : ℝ) * (-2 * (Real.log c + 3) / Real.sqrt c) := by
    have := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun s : ℝ => (1 / 10 : ℝ) * (-2 * (Real.log s + 3) / Real.sqrt s))
      (f' := majfun) hder hmajint
    simpa using this
  have hmain : (1 / 10 : ℝ) * (-2 * (Real.log b + 3) / Real.sqrt b) -
      (1 / 10 : ℝ) * (-2 * (Real.log c + 3) / Real.sqrt c)
      ≤ 0.2 * (Real.log c + 3) / Real.sqrt c := by
    have hbpos : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.mpr hb0
    have hcpos' : (0 : ℝ) < Real.sqrt c := Real.sqrt_pos.mpr hcpos
    have hA : (1 / 10 : ℝ) * (-2 * (Real.log b + 3) / Real.sqrt b)
        = -(1 / 5 : ℝ) * ((Real.log b + 3) / Real.sqrt b) := by ring
    have hB : (1 / 10 : ℝ) * (-2 * (Real.log c + 3) / Real.sqrt c)
        = -(1 / 5 : ℝ) * ((Real.log c + 3) / Real.sqrt c) := by ring
    rw [hA, hB]
    have hLb : (0 : ℝ) ≤ Real.log b + 3 := by
      have hb1 : (1 : ℝ) ≤ b := by linarith [hb0]
      have hlogb : (0 : ℝ) ≤ Real.log b := Real.log_nonneg hb1
      linarith
    have hLc : (0 : ℝ) ≤ Real.log c + 3 := by
      have hc1 : (1 : ℝ) ≤ c := by linarith [hcpos]
      have hlogc : (0 : ℝ) ≤ Real.log c := Real.log_nonneg hc1
      linarith
    have h1 : (0 : ℝ) ≤ (1 / 5 : ℝ) * ((Real.log b + 3) / Real.sqrt b) :=
      mul_nonneg (by norm_num) (div_nonneg hLb hbpos.le)
    have h2 : (0 : ℝ) ≤ (1 / 5 : ℝ) * ((Real.log c + 3) / Real.sqrt c) :=
      mul_nonneg (by norm_num) (div_nonneg hLc hcpos'.le)
    have h3 : 0.2 * (Real.log c + 3) / Real.sqrt c
        = (1 / 5 : ℝ) * ((Real.log c + 3) / Real.sqrt c) := by ring
    linarith
  calc ∫ t in c..b, Gfun t ≤ ∫ t in c..b, majfun t := hmono
    _ = (1 / 10 : ℝ) * (-2 * (Real.log b + 3) / Real.sqrt b) -
          (1 / 10 : ℝ) * (-2 * (Real.log c + 3) / Real.sqrt c) := heq
    _ ≤ 0.2 * (Real.log c + 3) / Real.sqrt c := hmain

lemma Efun_ratio_le (b : ℝ) (hb : (10 : ℝ) ^ 19 ≤ b) :
    Efun b / (b * Real.log b) ≤ (1 / 10 : ℝ) * (Real.log b / Real.sqrt b) := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le h10pos hb
  have hL : (0 : ℝ) < Real.log b := by
    have := log_ge_1e19 b hb
    linarith
  have hst : (0 : ℝ) < Real.sqrt b := Real.sqrt_pos.mpr hb0
  have hsq : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb0.le
  have hE := Efun_le b hb
  have h1 : Efun b / (b * Real.log b) ≤
      ((1 / 10 : ℝ) * (Real.log b) ^ 2 * Real.sqrt b) / (b * Real.log b) := by
    apply div_le_div_of_nonneg_right hE (by positivity)
  have h2 : ((1 / 10 : ℝ) * (Real.log b) ^ 2 * Real.sqrt b) / (b * Real.log b) =
      (1 / 10 : ℝ) * (Real.log b / Real.sqrt b) := by
    have hbne : b ≠ 0 := hb0.ne'
    have hLne : Real.log b ≠ 0 := hL.ne'
    have hstne : Real.sqrt b ≠ 0 := hst.ne'
    field_simp
    nlinarith [hsq]
  rw [h2] at h1
  exact h1

lemma log_div_sqrt_le (b : ℝ) (hb : (10 : ℝ) ^ 19 ≤ b) :
    Real.log b / Real.sqrt b ≤ b ^ (-(1 / 4 : ℝ)) := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
  have hb0 : (0 : ℝ) < b := lt_of_lt_of_le h10pos hb
  have hL : (43.7 : ℝ) ≤ Real.log b := log_ge_1e19 b hb
  -- step 1: log b <= b^(1/4)
  have hLq : Real.log b ≤ b ^ (1 / 4 : ℝ) := by
    have h1 : b ^ (1 / 4 : ℝ) = Real.exp (Real.log b * (1 / 4 : ℝ)) :=
      Real.rpow_def_of_pos hb0 (1 / 4 : ℝ)
    rw [h1]
    have hpow := Real.pow_div_factorial_le_exp (Real.log b * (1 / 4 : ℝ)) (by linarith) 2
    simp only [Nat.factorial_two, Nat.cast_ofNat] at hpow
    have hsq : (Real.log b * (1 / 4 : ℝ)) ^ 2 / 2 = (Real.log b) ^ 2 / 32 := by ring
    rw [hsq] at hpow
    have h4 : Real.log b ≤ (Real.log b) ^ 2 / 32 := by nlinarith
    linarith
  -- step 2: rewrite both sides using b^(1/2) = b^(1/4) * b^(1/4)
  have hsqrt : Real.sqrt b = b ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow b
  rw [hsqrt]
  have hneg : b ^ (-(1 / 4 : ℝ)) = (b ^ (1 / 4 : ℝ))⁻¹ := by
    rw [Real.rpow_neg hb0.le, one_div]
  rw [hneg]
  have hu : (0 : ℝ) < b ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hb0 _
  have hhalf : b ^ (1 / 2 : ℝ) = b ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ) := by
    rw [show (1 / 2 : ℝ) = 1 / 4 + 1 / 4 by norm_num, Real.rpow_add hb0]
  rw [hhalf]
  rw [div_le_iff₀ (by positivity : (0 : ℝ) < b ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ))]
  have hcalc : (b ^ (1 / 4 : ℝ))⁻¹ * (b ^ (1 / 4 : ℝ) * b ^ (1 / 4 : ℝ)) = b ^ (1 / 4 : ℝ) := by
    field_simp
  rw [hcalc]
  exact hLq

lemma tendsto_Efun_ratio :
    Tendsto (fun b : ℝ => Efun b / (b * Real.log b)) atTop (nhds 0) := by
  have hab : ∀ᶠ b : ℝ in atTop, (10 : ℝ) ^ 19 ≤ b := eventually_ge_atTop _
  have hnonneg : ∀ᶠ b : ℝ in atTop, (0 : ℝ) ≤ Efun b / (b * Real.log b) := by
    filter_upwards [hab] with b hb
    have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
    have hb0 : (0 : ℝ) < b := lt_of_lt_of_le h10pos hb
    have hL : (0 : ℝ) < Real.log b := by
      have := log_ge_1e19 b hb
      linarith
    have hE : (0 : ℝ) ≤ Efun b := by
      have h1 : (0 : ℝ) ≤ Real.sqrt b := Real.sqrt_nonneg b
      have h2 : (0 : ℝ) ≤ Real.log b := hL.le
      have h3 : (0 : ℝ) ≤ b ^ (1 / 3 : ℝ) := Real.rpow_nonneg hb0.le _
      unfold Efun
      have hpi : (0 : ℝ) < 8 * Real.pi := by positivity
      positivity
    positivity
  have hupper : ∀ᶠ b : ℝ in atTop,
      Efun b / (b * Real.log b) ≤ (1 / 10 : ℝ) * b ^ (-(1 / 4 : ℝ)) := by
    filter_upwards [hab] with b hb
    have h1 := Efun_ratio_le b hb
    have h2 := log_div_sqrt_le b hb
    have h3 : (1 / 10 : ℝ) * (Real.log b / Real.sqrt b) ≤ (1 / 10 : ℝ) * b ^ (-(1 / 4 : ℝ)) :=
      mul_le_mul_of_nonneg_left h2 (by norm_num)
    linarith
  have htend : Tendsto (fun b : ℝ => (1 / 10 : ℝ) * b ^ (-(1 / 4 : ℝ))) atTop (nhds 0) := by
    have h := tendsto_rpow_neg_atTop (y := (1 / 4 : ℝ)) (by norm_num)
    have h2 := h.const_mul (1 / 10 : ℝ)
    simpa using h2
  exact squeeze_zero' hnonneg hupper htend

/-- `exp 21.85 ≥ 10^9`. -/
lemma exp_2185_ge : (1e9 : ℝ) ≤ Real.exp 21.85 := by
  have hexp10 : (20000 : ℝ) < Real.exp 10 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
    have h2 : (20000 : ℝ) < (2.7 : ℝ) ^ 10 := by norm_num
    have h3 : (2.7 : ℝ) ^ 10 < (Real.exp 1) ^ 10 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by norm_num)
    have hexp : Real.exp 10 = (Real.exp 1) ^ 10 := by
      rw [show (10 : ℝ) = ((10 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    rw [hexp]; linarith
  have hexp20 : (4e8 : ℝ) < Real.exp 20 := by
    have h4 : (20000 : ℝ) ^ 2 < (Real.exp 10) ^ 2 :=
      pow_lt_pow_left₀ hexp10 (by norm_num) (by norm_num)
    have hexp : Real.exp 20 = (Real.exp 10) ^ 2 := by
      rw [show (20 : ℝ) = ((2 : ℕ) : ℝ) * 10 by norm_num, Real.exp_nat_mul]
    rw [hexp]
    have h : (20000 : ℝ) ^ 2 = 4e8 := by norm_num
    linarith
  have hexp185 : (2.5 : ℝ) ≤ Real.exp (1.85 : ℝ) := by
    have h := Real.add_one_le_exp (1.85 : ℝ)
    linarith
  have hsplit : Real.exp 21.85 = Real.exp 20 * Real.exp 1.85 := by
    rw [← Real.exp_add]; norm_num
  rw [hsplit]
  have h := mul_le_mul hexp20.le hexp185 (by norm_num: (0:ℝ) ≤ 2.5) (Real.exp_pos 20).le
  norm_num at h ⊢
  linarith

/-- `(0.3 L^2 + 0.6 L) e^{-L/2} ≤ 1e-6` for `L ≥ 43.7`. -/
lemma poly_exp_decay (L : ℝ) (hL : (43.7 : ℝ) ≤ L) :
    (0.3 * L ^ 2 + 0.6 * L) * Real.exp (-(L / 2)) ≤ 1e-6 := by
  set s : ℝ := L - 43.7 with hs
  have hs0 : 0 ≤ s := by linarith
  have hLs : L = s + 43.7 := by linarith
  have hexp_lower : (1e9 : ℝ) * (1 + s / 2 + s ^ 2 / 8) ≤ Real.exp (L / 2) := by
    have hsplit : Real.exp (L / 2) = Real.exp 21.85 * Real.exp (s / 2) := by
      rw [← Real.exp_add]
      congr 1
      linarith
    rw [hsplit]
    have hT : 1 + s / 2 + s ^ 2 / 8 ≤ Real.exp (s / 2) := by
      have h := Real.quadratic_le_exp_of_nonneg (x := s / 2) (by linarith)
      have hsq : (s / 2) ^ 2 / 2 = s ^ 2 / 8 := by ring
      linarith
    have h1 : (1e9 : ℝ) * (1 + s / 2 + s ^ 2 / 8) ≤ (1e9 : ℝ) * Real.exp (s / 2) :=
      mul_le_mul_of_nonneg_left hT (by norm_num)
    have h2 : (1e9 : ℝ) ≤ Real.exp 21.85 := exp_2185_ge
    have h3 : (1e9 : ℝ) * Real.exp (s / 2) ≤ Real.exp 21.85 * Real.exp (s / 2) :=
      mul_le_mul_of_nonneg_right h2 (Real.exp_pos _).le
    linarith
  have hnum : 0.3 * L ^ 2 + 0.6 * L ≤ 1000 * (1 + s / 2 + s ^ 2 / 8) := by
    rw [hLs]
    nlinarith [hs0, sq_nonneg s]
  rw [Real.exp_neg]
  rw [← div_eq_mul_inv]
  rw [div_le_iff₀ (Real.exp_pos (L / 2))]
  nlinarith [hnum, hexp_lower]

/-- `sqrt x = exp (log x / 2)` for `x > 0`. -/
lemma sqrt_eq_exp_half (x : ℝ) (hx : 0 < x) :
    Real.sqrt x = Real.exp (Real.log x / 2) := by
  rw [Real.sqrt_eq_rpow, Real.rpow_def_of_pos hx]
  congr 1
  ring

/-- The numerical main estimate at the `10^19` threshold. -/
lemma numeric_bound (x : ℝ) (hx : (10 : ℝ) ^ 19 ≤ x) :
    Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x
      ≤ 1e-6 / Real.log x := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le h10pos hx
  have hL : (43.7 : ℝ) ≤ Real.log x := log_ge_1e19 x hx
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hst : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hE := Efun_le x hx
  have h1 : Efun x / (x * Real.log x) ≤ (1 / 10 : ℝ) * (Real.log x / Real.sqrt x) := by
    have hden : (0 : ℝ) < x * Real.log x := by positivity
    have h2 : Efun x / (x * Real.log x) ≤
        ((1 / 10 : ℝ) * (Real.log x) ^ 2 * Real.sqrt x) / (x * Real.log x) :=
      div_le_div_of_nonneg_right hE hden.le
    have h3 : ((1 / 10 : ℝ) * (Real.log x) ^ 2 * Real.sqrt x) / (x * Real.log x) =
        (1 / 10 : ℝ) * (Real.log x / Real.sqrt x) := by
      have hxne : x ≠ 0 := hx0.ne'
      have hLne : Real.log x ≠ 0 := hL0.ne'
      have hstne : Real.sqrt x ≠ 0 := hst.ne'
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      field_simp
      nlinarith [hsq]
    linarith
  have h2 : 0.2 * (Real.log x + 3) / Real.sqrt x =
      0.2 * (Real.log x / Real.sqrt x) + 0.6 / Real.sqrt x := by
    rw [show (0.2 : ℝ) * (Real.log x + 3) = 0.2 * Real.log x + 0.6 by ring]
    rw [add_div, mul_div_assoc]
  have hsum : Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x ≤
      (0.3 * Real.log x + 0.6) / Real.sqrt x := by
    rw [h2]
    have hsplit : (0.3 * Real.log x + 0.6) / Real.sqrt x =
        0.3 * (Real.log x / Real.sqrt x) + 0.6 / Real.sqrt x := by
      rw [add_div, mul_div_assoc]
    rw [hsplit]
    linarith
  refine le_trans hsum ?_
  rw [sqrt_eq_exp_half x hx0]
  rw [div_le_div_iff₀ (Real.exp_pos (Real.log x / 2)) hL0]
  have hpoly := poly_exp_decay (Real.log x) hL
  rw [Real.exp_neg] at hpoly
  have hmul := mul_le_mul_of_nonneg_right hpoly (Real.exp_pos (Real.log x / 2)).le
  have hc : (0.3 * (Real.log x) ^ 2 + 0.6 * Real.log x) *
      (Real.exp (Real.log x / 2))⁻¹ * Real.exp (Real.log x / 2) =
      0.3 * (Real.log x) ^ 2 + 0.6 * Real.log x := by
    rw [mul_assoc, inv_mul_cancel₀ (Real.exp_pos (Real.log x / 2)).ne', mul_one]
  rw [hc] at hmul
  nlinarith [hmul]

/-- **Mertens bound in the large range**: for `x ≥ 10^19`,
`Sfun x - log log x` is within `1e-6 / log x` of the Meissel–Mertens constant. -/
theorem mertens_bound_general
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ x : ℝ, (10 : ℝ) ^ 19 ≤ x →
      |Sfun x - Real.log (Real.log x) - M0| ≤ 1e-6 / Real.log x := by
  intro x hx
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le h10pos hx
  have hx2 : (2 : ℝ) ≤ x := by
    have h : (2 : ℝ) ≤ (10 : ℝ) ^ 19 := by norm_num
    linarith
  have hx73 : (73.2 : ℝ) ≤ x := by
    have h : (73.2 : ℝ) ≤ (10 : ℝ) ^ 19 := by norm_num
    linarith
  have hineq (b : ℝ) (hxb : x ≤ b) :
      |(Sfun b - Real.log (Real.log b)) - (Sfun x - Real.log (Real.log x))| ≤
        Efun b / (b * Real.log b) + Efun x / (x * Real.log x) +
          0.2 * (Real.log x + 3) / Real.sqrt x := by
    have hEcont : ContinuousOn Efun (Set.Icc x b) := Efun_cont hxpos
    have hEbound : ∀ t ∈ Set.Icc x b,
        |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ Efun t := by
      intro t ht
      exact theta_bound hRH (le_trans hx73 ht.1)
    have hbridge := Conjectures.Goldbach.MertensAbelBridge x b Efun hx2 hxb hEcont hEbound
    have hint := integral_bound hx hxb
    have hsplit := Sfun_split hxb
    have hgoal : |(Sfun b - Real.log (Real.log b)) - (Sfun x - Real.log (Real.log x))| =
        |(∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log b) - Real.log (Real.log x))| := by
      rw [hsplit]
      ring_nf
    rw [hgoal]
    refine le_trans hbridge ?_
    have hint' : ∫ t in x..b, Efun t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
        ≤ 0.2 * (Real.log x + 3) / Real.sqrt x := by
      simpa only [Gfun] using hint
    linarith
  have hlimf : Tendsto (fun b : ℝ =>
      |(Sfun b - Real.log (Real.log b)) - (Sfun x - Real.log (Real.log x))|) atTop
      (nhds |M0 - (Sfun x - Real.log (Real.log x))|) := by
    have h1 : Tendsto (fun b : ℝ => (Sfun b - Real.log (Real.log b)) -
        (Sfun x - Real.log (Real.log x))) atTop
        (nhds (M0 - (Sfun x - Real.log (Real.log x)))) :=
      tendsto_R.sub_const _
    have h2 : Tendsto (fun z : ℝ => |z|) (nhds (M0 - (Sfun x - Real.log (Real.log x))))
        (nhds |M0 - (Sfun x - Real.log (Real.log x))|) :=
      continuous_abs.continuousAt
    exact h2.comp h1
  have hlimg : Tendsto (fun b : ℝ => Efun b / (b * Real.log b) +
      (Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x)) atTop
      (nhds (0 + (Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x))) :=
    tendsto_Efun_ratio.add_const _
  have hev : ∀ᶠ b : ℝ in atTop,
      |(Sfun b - Real.log (Real.log b)) - (Sfun x - Real.log (Real.log x))| ≤
        Efun b / (b * Real.log b) +
          (Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x) := by
    filter_upwards [eventually_ge_atTop x] with b hxb
    have := hineq b hxb
    linarith
  have hkey := le_of_tendsto_of_tendsto hlimf hlimg hev
  have hKsmall : Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x
      ≤ 1e-6 / Real.log x := numeric_bound x hx
  calc |Sfun x - Real.log (Real.log x) - M0|
      = |M0 - (Sfun x - Real.log (Real.log x))| := by rw [abs_sub_comm]
    _ ≤ 1e-6 / Real.log x := by linarith

/-- Sharper form of the same limit argument: the endpoint plus integral contribution
is at most `(0.3 * log x + 0.6) / sqrt x`. -/
lemma H_le_sharp (x : ℝ) (hx : (10 : ℝ) ^ 19 ≤ x) :
    Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x
      ≤ (0.3 * Real.log x + 0.6) / Real.sqrt x := by
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
  have hx0 : (0 : ℝ) < x := lt_of_lt_of_le h10pos hx
  have hL : (43.7 : ℝ) ≤ Real.log x := log_ge_1e19 x hx
  have hL0 : (0 : ℝ) < Real.log x := by linarith
  have hst : (0 : ℝ) < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hE := Efun_le x hx
  have h1 : Efun x / (x * Real.log x) ≤ (1 / 10 : ℝ) * (Real.log x / Real.sqrt x) := by
    have hden : (0 : ℝ) < x * Real.log x := by positivity
    have h2 : Efun x / (x * Real.log x) ≤
        ((1 / 10 : ℝ) * (Real.log x) ^ 2 * Real.sqrt x) / (x * Real.log x) :=
      div_le_div_of_nonneg_right hE hden.le
    have h3 : ((1 / 10 : ℝ) * (Real.log x) ^ 2 * Real.sqrt x) / (x * Real.log x) =
        (1 / 10 : ℝ) * (Real.log x / Real.sqrt x) := by
      have hxne : x ≠ 0 := hx0.ne'
      have hLne : Real.log x ≠ 0 := hL0.ne'
      have hstne : Real.sqrt x ≠ 0 := hst.ne'
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx0.le
      field_simp
      nlinarith [hsq]
    linarith
  have h2 : 0.2 * (Real.log x + 3) / Real.sqrt x =
      0.2 * (Real.log x / Real.sqrt x) + 0.6 / Real.sqrt x := by
    rw [show (0.2 : ℝ) * (Real.log x + 3) = 0.2 * Real.log x + 0.6 by ring]
    rw [add_div, mul_div_assoc]
  have hsplit : (0.3 * Real.log x + 0.6) / Real.sqrt x =
      0.3 * (Real.log x / Real.sqrt x) + 0.6 / Real.sqrt x := by
    rw [add_div, mul_div_assoc]
  rw [hsplit, h2]
  linarith

/-- **Mertens bound, sharp form**: for `x ≥ 10^19`, the deviation of `Sfun x - log log x`
from `M0` is at most `(0.3 log x + 0.6)/sqrt x`. -/
theorem mertens_bound_sharp
    (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ x : ℝ, (10 : ℝ) ^ 19 ≤ x →
      |Sfun x - Real.log (Real.log x) - M0| ≤ (0.3 * Real.log x + 0.6) / Real.sqrt x := by
  intro x hx
  have h10pos : (0 : ℝ) < (10 : ℝ) ^ 19 := by norm_num
  have hxpos : (0 : ℝ) < x := lt_of_lt_of_le h10pos hx
  have hx2 : (2 : ℝ) ≤ x := by
    have h : (2 : ℝ) ≤ (10 : ℝ) ^ 19 := by norm_num
    linarith
  have hx73 : (73.2 : ℝ) ≤ x := by
    have h : (73.2 : ℝ) ≤ (10 : ℝ) ^ 19 := by norm_num
    linarith
  have hineq (b : ℝ) (hxb : x ≤ b) :
      |(Sfun b - Real.log (Real.log b)) - (Sfun x - Real.log (Real.log x))| ≤
        Efun b / (b * Real.log b) + Efun x / (x * Real.log x) +
          0.2 * (Real.log x + 3) / Real.sqrt x := by
    have hEcont : ContinuousOn Efun (Set.Icc x b) := Efun_cont hxpos
    have hEbound : ∀ t ∈ Set.Icc x b,
        |(∑ p ∈ (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime, Real.log (p : ℝ)) - t| ≤ Efun t := by
      intro t ht
      exact theta_bound hRH (le_trans hx73 ht.1)
    have hbridge := Conjectures.Goldbach.MertensAbelBridge x b Efun hx2 hxb hEcont hEbound
    have hint := integral_bound hx hxb
    have hsplit := Sfun_split hxb
    have hgoal : |(Sfun b - Real.log (Real.log b)) - (Sfun x - Real.log (Real.log x))| =
        |(∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊b⌋₊).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) -
          (Real.log (Real.log b) - Real.log (Real.log x))| := by
      rw [hsplit]
      ring_nf
    rw [hgoal]
    refine le_trans hbridge ?_
    have hint' : ∫ t in x..b, Efun t * (Real.log t + 1) / (t ^ 2 * (Real.log t) ^ 2)
        ≤ 0.2 * (Real.log x + 3) / Real.sqrt x := by
      simpa only [Gfun] using hint
    linarith
  have hlimf : Tendsto (fun b : ℝ =>
      |(Sfun b - Real.log (Real.log b)) - (Sfun x - Real.log (Real.log x))|) atTop
      (nhds |M0 - (Sfun x - Real.log (Real.log x))|) := by
    have h1 : Tendsto (fun b : ℝ => (Sfun b - Real.log (Real.log b)) -
        (Sfun x - Real.log (Real.log x))) atTop
        (nhds (M0 - (Sfun x - Real.log (Real.log x)))) :=
      tendsto_R.sub_const _
    have h2 : Tendsto (fun z : ℝ => |z|) (nhds (M0 - (Sfun x - Real.log (Real.log x))))
        (nhds |M0 - (Sfun x - Real.log (Real.log x))|) :=
      continuous_abs.continuousAt
    exact h2.comp h1
  have hlimg : Tendsto (fun b : ℝ => Efun b / (b * Real.log b) +
      (Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x)) atTop
      (nhds (0 + (Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x))) :=
    tendsto_Efun_ratio.add_const _
  have hev : ∀ᶠ b : ℝ in atTop,
      |(Sfun b - Real.log (Real.log b)) - (Sfun x - Real.log (Real.log x))| ≤
        Efun b / (b * Real.log b) +
          (Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x) := by
    filter_upwards [eventually_ge_atTop x] with b hxb
    have := hineq b hxb
    linarith
  have hkey := le_of_tendsto_of_tendsto hlimf hlimg hev
  have hsharp : Efun x / (x * Real.log x) + 0.2 * (Real.log x + 3) / Real.sqrt x
      ≤ (0.3 * Real.log x + 0.6) / Real.sqrt x := H_le_sharp x hx
  calc |Sfun x - Real.log (Real.log x) - M0|
      = |M0 - (Sfun x - Real.log (Real.log x))| := by rw [abs_sub_comm]
    _ ≤ (0.3 * Real.log x + 0.6) / Real.sqrt x := by linarith

/-- Axler's error budget dominates the sharp deviation term. -/
lemma axler_numeric (L : ℝ) (hL : (43.7 : ℝ) ≤ L) :
    (0.3 * L + 0.6) * Real.exp (-(L / 2)) ≤ 1 / (20 * L ^ 3) + 3 / (16 * L ^ 4) := by
  have hL0 : (0 : ℝ) < L := by linarith
  have hRHS : 3 / (16 * L ^ 4) ≤ 1 / (20 * L ^ 3) + 3 / (16 * L ^ 4) := by
    have h1 : (0 : ℝ) < 1 / (20 * L ^ 3) := by positivity
    linarith
  have hexp : (1e9 : ℝ) ≤ Real.exp 21.85 := exp_2185_ge
  by_cases h100 : L ≤ 100
  · -- small case
    have hLHS1 : (0.3 * L + 0.6) ≤ 30.6 := by linarith
    have hLHS2 : Real.exp (-(L / 2)) ≤ Real.exp (-(43.7 / 2)) := by
      apply Real.exp_le_exp.mpr; linarith
    have hLHS0 : (0 : ℝ) ≤ Real.exp (-(L / 2)) := (Real.exp_pos _).le
    have hLHS : (0.3 * L + 0.6) * Real.exp (-(L / 2)) ≤ 30.6 * Real.exp (-(43.7 / 2)) :=
      mul_le_mul hLHS1 hLHS2 hLHS0 (by norm_num)
    have hinv : Real.exp (-(43.7 / 2)) ≤ 1e-9 := by
      have h1 : Real.exp (-(43.7 / 2)) = (Real.exp (43.7 / 2))⁻¹ := by rw [Real.exp_neg]
      have h2 : Real.exp (43.7 / 2) = Real.exp 21.85 := by norm_num
      rw [h1, h2]
      have h3 := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 1e9) hexp
      have h4 : (1e-9 : ℝ) = (1e9)⁻¹ := by norm_num
      rw [h4]
      simpa only [one_div] using h3
    have hLHS3 : (0.3 * L + 0.6) * Real.exp (-(L / 2)) ≤ 3.06e-8 := by
      have h30 : (30.6 : ℝ) * 1e-9 = 3.06e-8 := by norm_num
      calc (0.3 * L + 0.6) * Real.exp (-(L / 2))
          ≤ 30.6 * Real.exp (-(43.7 / 2)) := hLHS
        _ ≤ 30.6 * 1e-9 := by nlinarith [hinv]
        _ = 3.06e-8 := h30
    have hRHS2 : (5e-8 : ℝ) ≤ 1 / (20 * L ^ 3) := by
      have hL3 : L ^ 3 ≤ (100 : ℝ) ^ 3 := pow_le_pow_left₀ hL0.le h100 3
      have h2 : 20 * L ^ 3 ≤ 20 * (100 : ℝ) ^ 3 := by nlinarith
      have h3 : (0 : ℝ) < 20 * L ^ 3 := by positivity
      have h4 : 1 / (20 * (100 : ℝ) ^ 3) ≤ 1 / (20 * L ^ 3) :=
        one_div_le_one_div_of_le h3 h2
      have h5 : (5e-8 : ℝ) = 1 / (20 * (100 : ℝ) ^ 3) := by norm_num
      rw [h5]; exact h4
    have h306 : (3.06e-8 : ℝ) ≤ 5e-8 := by norm_num
    have hle1 : (0.3 * L + 0.6) * Real.exp (-(L / 2)) ≤ 1 / (20 * L ^ 3) :=
      le_trans hLHS3 (le_trans h306 hRHS2)
    have hpos : (0 : ℝ) ≤ 3 / (16 * L ^ 4) := by positivity
    linarith [hle1, hpos]
  · -- large case
    have h100' : (100 : ℝ) ≤ L := le_of_lt (not_le.mp h100)
    have hpow : (L / 2) ^ 10 / (Nat.factorial 10 : ℝ) ≤ Real.exp (L / 2) :=
      Real.pow_div_factorial_le_exp (L / 2) (by positivity) 10
    have hfac : (Nat.factorial 10 : ℝ) = 3628800 := by norm_num [Nat.factorial]
    rw [hfac] at hpow
    have hpow2 : L ^ 10 / 3.72e9 ≤ Real.exp (L / 2) := by
      have h1 : (L / 2) ^ 10 / 3628800 = L ^ 10 / 3715891200 := by
        rw [show (L / 2) ^ 10 = L ^ 10 / 1024 by ring]
        rw [div_div]
        norm_num
      rw [h1] at hpow
      have h2 : L ^ 10 / 3.72e9 ≤ L ^ 10 / 3715891200 := by
        apply div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)
      linarith
    have he2 : Real.exp (-(L / 2)) = (Real.exp (L / 2))⁻¹ := by rw [Real.exp_neg]
    have hinv : (Real.exp (L / 2))⁻¹ ≤ (L ^ 10 / 3.72e9)⁻¹ :=
      inv_anti₀ (by positivity) hpow2
    have hnonneg : (0 : ℝ) ≤ 0.3 * L + 0.6 := by linarith
    have hmul : (0.3 * L + 0.6) * (Real.exp (L / 2))⁻¹ ≤
        (0.3 * L + 0.6) * (L ^ 10 / 3.72e9)⁻¹ :=
      mul_le_mul_of_nonneg_left hinv hnonneg
    have heq : (L ^ 10 / 3.72e9)⁻¹ = 3.72e9 / L ^ 10 := by rw [inv_div]
    rw [heq] at hmul
    have hbound : (0.3 * L + 0.6) * (3.72e9 / L ^ 10) ≤ 3 / (16 * L ^ 4) := by
      have hL10 : (0 : ℝ) < L ^ 10 := pow_pos hL0 10
      have hL4 : (0 : ℝ) < 16 * L ^ 4 := by positivity
      rw [show (0.3 * L + 0.6) * (3.72e9 / L ^ 10) = 3.72e9 * (0.3 * L + 0.6) / L ^ 10 by ring]
      rw [div_le_div_iff₀ hL10 hL4]
      have hL5 : (1e10 : ℝ) ≤ L ^ 5 := by
        have h1 : (100 : ℝ) ^ 5 ≤ L ^ 5 := pow_le_pow_left₀ (by norm_num) h100' 5
        have h2 : ((100 : ℝ) ^ 5) = 1e10 := by norm_num
        linarith
      have hA : 0.3 * L + 0.6 ≤ 0.31 * L := by nlinarith
      have hp4 : (0 : ℝ) < L ^ 4 := pow_pos hL0 4
      have hp5 : (0 : ℝ) < L ^ 5 := pow_pos hL0 5
      have hstep1 : 3.72e9 * (0.3 * L + 0.6) * (16 * L ^ 4) ≤
          3.72e9 * (0.31 * L) * (16 * L ^ 4) := by nlinarith [hA, hp4]
      have hstep2 : 3.72e9 * (0.31 * L) * (16 * L ^ 4) = (3.72e9 * 0.31 * 16) * L ^ 5 := by ring
      have hstep3 : (3.72e9 * 0.31 * 16 : ℝ) * L ^ 5 ≤ (3e10) * L ^ 5 := by nlinarith [hp5]
      have hstep4 : (3e10 : ℝ) * L ^ 5 ≤ 3 * L ^ 10 := by nlinarith [hL5, hp5]
      calc 3.72e9 * (0.3 * L + 0.6) * (16 * L ^ 4)
          ≤ 3.72e9 * (0.31 * L) * (16 * L ^ 4) := hstep1
        _ = (3.72e9 * 0.31 * 16) * L ^ 5 := hstep2
        _ ≤ (3e10) * L ^ 5 := hstep3
        _ ≤ 3 * L ^ 10 := hstep4
    have he2' : (0.3 * L + 0.6) * Real.exp (-(L / 2)) =
        (0.3 * L + 0.6) * (Real.exp (L / 2))⁻¹ := by rw [he2]
    rw [he2']
    exact le_trans hmul (le_trans hbound hRHS)
/-- Converting the natural-range sum (primes `< n`) into `Sfun`. -/
lemma range_sum_le_Sfun (n : ℕ) :
    (∑ p ∈ (Finset.range n).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤ Sfun (n : ℝ) := by
  rw [Sfun_eq_range]
  have hfloor : ⌊((n : ℝ))⌋₊ = n := Nat.floor_natCast n
  rw [hfloor]
  have hsub : (Finset.range n).filter Nat.Prime ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_range] at hp ⊢
    exact ⟨by omega, hp.2⟩
  refine Finset.sum_le_sum_of_subset_of_nonneg hsub ?_
  intro p _ _
  positivity

/-- Upper Axler bound at integer points `k ≥ 10^19`. -/
lemma mertens_upper_grid (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0)
    (k : ℕ) (hk : (10 : ℕ) ^ 19 ≤ k) :
    (∑ p ∈ (Finset.range k).filter Nat.Prime, (1 : ℝ) / (p : ℝ)) ≤
      Real.log (Real.log (k : ℝ)) + M0 +
        1 / (20 * (Real.log (k : ℝ)) ^ 3) + 3 / (16 * (Real.log (k : ℝ)) ^ 4) := by
  set y : ℝ := (k : ℝ) with hy
  have hy19 : (10 : ℝ) ^ 19 ≤ y := by
    have h : ((10 : ℕ) ^ 19 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    have h10 : ((10 : ℕ) ^ 19 : ℝ) = (10 : ℝ) ^ 19 := by norm_num
    rw [h10] at h
    simpa only [hy] using h
  have hL : (43.7 : ℝ) ≤ Real.log y := log_ge_1e19 y hy19
  have hsharp := mertens_bound_sharp hRH y hy19
  have habs := abs_le.mp hsharp
  have hH : |Sfun y - Real.log (Real.log y) - M0| ≤
      (0.3 * Real.log y + 0.6) / Real.sqrt y := hsharp
  have hstep : (0.3 * Real.log y + 0.6) / Real.sqrt y ≤
      1 / (20 * (Real.log y) ^ 3) + 3 / (16 * (Real.log y) ^ 4) := by
    rw [sqrt_eq_exp_half y (by positivity)]
    rw [div_eq_mul_inv, ← Real.exp_neg]
    exact axler_numeric (Real.log y) hL
  have hmain : Sfun y ≤ Real.log (Real.log y) + M0 +
      1 / (20 * (Real.log y) ^ 3) + 3 / (16 * (Real.log y) ^ 4) := by
    have := (abs_le.mp hsharp).2
    linarith
  have hle := range_sum_le_Sfun k
  have hconv : Sfun (k : ℝ) = Sfun y := by rw [hy]
  rw [hconv] at hle
  linarith

end Conjectures.Goldbach.MertensRHLimit_aux

namespace Conjectures.Goldbach

open Conjectures.Goldbach.MertensRHLimit_aux

/-- **Mertens bound in the large range, from the Riemann Hypothesis.**
For every `x ≥ 10^19` the reciprocal-prime sum differs from `log log x + M0` by at most
`1e-6 / log x`, where `M0` is the Meissel-Mertens constant. -/
theorem MertensRHLimit (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ x : ℝ, (10 : ℝ) ^ 19 ≤ x →
      |Sfun x - Real.log (Real.log x) - M0| ≤ 1e-6 / Real.log x :=
  mertens_bound_general hRH

/-- Sharper form of `MertensRHLimit`: the deviation is at most
`(0.3 * log x + 0.6) / sqrt x`. -/
theorem MertensRHLimit_sharp (hRH : ∀ s : ℂ, 1 / 2 < s.re → s ≠ 1 → riemannZeta s ≠ 0) :
    ∀ x : ℝ, (10 : ℝ) ^ 19 ≤ x →
      |Sfun x - Real.log (Real.log x) - M0| ≤ (0.3 * Real.log x + 0.6) / Real.sqrt x :=
  mertens_bound_sharp hRH

end Conjectures.Goldbach
