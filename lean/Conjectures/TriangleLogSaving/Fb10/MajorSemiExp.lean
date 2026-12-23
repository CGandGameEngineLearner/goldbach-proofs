import Mathlib
import Conjectures.TriangleLogSaving.Fb10.MajorVsum

namespace Fb10
noncomputable section

open scoped BigOperators Classical ArithmeticFunction.vonMangoldt ArithmeticFunction.Moebius
open Finset MeasureTheory
open LixiangAnalyticNumberTheory.AdditiveNumberTheory

/-- Double-sum expansion for `expFn c d (fSemi Y c d P)`. -/
lemma expFn_fSemi_eq_double_sum {Y c d : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (α : ℝ) :
    expFn c d (fSemi Y c d P) α =
      ∑ p₁ ∈ P, ((1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) : ℝ) : ℂ) *
        SLam (max p₁ (c / p₁)) (d / p₁) ((p₁ : ℝ) * α) := by
  unfold expFn fSemi SLam
  have h1 : ∀ x ∈ Ioc c d,
      ((∑ p₁ ∈ P, if p₁ ∣ x ∧ max p₁ (c / p₁) < x / p₁ ∧ x / p₁ ≤ d / p₁
        then Λ (x / p₁) / Real.log ((Y : ℝ) / (p₁ : ℝ)) else 0 : ℝ) : ℂ) * e (α * (x : ℝ)) =
      ∑ p₁ ∈ P, if p₁ ∣ x ∧ max p₁ (c / p₁) < x / p₁ ∧ x / p₁ ≤ d / p₁
        then ((1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) : ℝ) : ℂ) *
          ((Λ (x / p₁) : ℂ) * e (α * (x : ℝ))) else 0 := by
    intro x _
    push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    split_ifs
    · simp only [div_eq_mul_inv, Complex.ofReal_mul, Complex.ofReal_inv, one_mul]; ring
    · simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  have hp1_pos : 0 < p₁ := (hP p₁ hp₁).pos
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun p₂ _ => p₁ * p₂) (fun x _ => x / p₁) ?_ ?_ ?_ ?_ ?_
  · intro p₂ hp₂
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hp₂
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right p₁ p₂, ?_, ?_⟩
    · have hlt : c / p₁ < p₂ := lt_of_le_of_lt (le_max_right _ _) h1
      rw [Nat.div_lt_iff_lt_mul hp1_pos, mul_comm] at hlt; exact hlt
    · rw [Nat.le_div_iff_mul_le hp1_pos, mul_comm] at h2; exact h2
    · rwa [Nat.mul_div_cancel_left _ hp1_pos]
    · rwa [Nat.mul_div_cancel_left _ hp1_pos]
  · intro x hx
    rcases mem_filter.mp hx with ⟨_, _, h1, h2⟩
    exact mem_Ioc.mpr ⟨h1, h2⟩
  · intro p₂ _; exact Nat.mul_div_cancel_left p₂ hp1_pos
  · intro x hx; exact Nat.mul_div_cancel' (mem_filter.mp hx).2.1
  · intro p₂ _
    rw [Nat.mul_div_cancel_left p₂ hp1_pos]
    congr 2; push_cast; ring

lemma expFn_gSemi_eq_double_sum {Y c d : ℕ} (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (β : ℝ) :
    expFn c d (gSemi Y c d P) β =
      ∑ p₁ ∈ P, ((1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) : ℝ) : ℂ) *
        Vsum (max p₁ (c / p₁)) (d / p₁) ((p₁ : ℝ) * β) := by
  unfold expFn gSemi Vsum
  have h1 : ∀ x ∈ Ioc c d,
      ((∑ p₁ ∈ P, if p₁ ∣ x ∧ max p₁ (c / p₁) < x / p₁ ∧ x / p₁ ≤ d / p₁
        then 1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) else 0 : ℝ) : ℂ) * e (β * (x : ℝ)) =
      ∑ p₁ ∈ P, if p₁ ∣ x ∧ max p₁ (c / p₁) < x / p₁ ∧ x / p₁ ≤ d / p₁
        then ((1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) : ℝ) : ℂ) * e (β * (x : ℝ)) else 0 := by
    intro x _
    push_cast; rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun p₁ _ => ?_
    split_ifs <;> simp
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun p₁ hp₁ => ?_
  have hp1_pos : 0 < p₁ := (hP p₁ hp₁).pos
  rw [← Finset.sum_filter, Finset.mul_sum]
  symm
  refine Finset.sum_bij' (fun p₂ _ => p₁ * p₂) (fun x _ => x / p₁) ?_ ?_ ?_ ?_ ?_
  · intro p₂ hp₂
    obtain ⟨h1, h2⟩ := mem_Ioc.mp hp₂
    refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨?_, ?_⟩, dvd_mul_right p₁ p₂, ?_, ?_⟩
    · have hlt : c / p₁ < p₂ := lt_of_le_of_lt (le_max_right _ _) h1
      rw [Nat.div_lt_iff_lt_mul hp1_pos, mul_comm] at hlt; exact hlt
    · rw [Nat.le_div_iff_mul_le hp1_pos, mul_comm] at h2; exact h2
    · rwa [Nat.mul_div_cancel_left _ hp1_pos]
    · rwa [Nat.mul_div_cancel_left _ hp1_pos]
  · intro x hx
    rcases mem_filter.mp hx with ⟨_, _, h1, h2⟩
    exact mem_Ioc.mpr ⟨h1, h2⟩
  · intro p₂ _; exact Nat.mul_div_cancel_left p₂ hp1_pos
  · intro x hx; exact Nat.mul_div_cancel' (mem_filter.mp hx).2.1
  · intro p₂ _; congr 2; push_cast; ring

/-- Major-arc approximation for `expFn c d (fG Y)`. -/
lemma norm_expFn_fG_major_err {C : ℝ} (hC : 0 < C)
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k) -
        (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {Y c d q₀ a₀ : ℕ} (hY : 16 ≤ Y) (hcd : c ≤ d) (hd2 : 2 ≤ d) (hdY : d ≤ Y)
    (hq : 1 ≤ q₀) (hqY : q₀ ≤ Y) (ha : Nat.Coprime a₀ q₀) (β : ℝ) :
    ‖expFn c d (fG Y) ((a₀ : ℝ) / (q₀ : ℝ) + β) -
      ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d (gG Y) β‖ ≤
      (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
        (Y : ℝ) ^ (3 / 4 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 := by
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlogY_ge1 : 1 ≤ Real.log (Y : ℝ) := by
    rw [Real.le_log_iff_exp_le (by exact_mod_cast (show 0 < Y by omega))]
    have : (16 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    linarith [Real.exp_one_lt_d9]
  have hfG_eq : expFn c d (fG Y) ((a₀ : ℝ) / (q₀ : ℝ) + β) =
      ((1 / Real.log (Y : ℝ) : ℝ) : ℂ) * SLam c d ((a₀ : ℝ) / (q₀ : ℝ) + β) := by
    unfold expFn fG SLam; rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => by push_cast; ring
  have hgG_eq : expFn c d (gG Y) β = ((1 / Real.log (Y : ℝ) : ℝ) : ℂ) * Vsum c d β := by
    unfold expFn gG Vsum; rw [Finset.mul_sum]
  have hfactor : expFn c d (fG Y) ((a₀ : ℝ) / (q₀ : ℝ) + β) -
      ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d (gG Y) β =
      ((1 / Real.log (Y : ℝ) : ℝ) : ℂ) *
        (SLam c d ((a₀ : ℝ) / (q₀ : ℝ) + β) - ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum c d β) := by
    rw [hfG_eq, hgG_eq]; ring
  rw [hfactor, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have h1 := norm_SLam_major_err hC hAP hq ha hcd hd2 β
  have hinv_le1 : 1 / Real.log (Y : ℝ) ≤ 1 := div_le_one_of_le₀ hlogY_ge1 hlogY_pos.le
  have hd_le_Y : (d : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hdY
  have hsq_le : Real.sqrt (d : ℝ) ≤ (Y : ℝ) ^ (3 / 4 : ℝ) := by
    calc Real.sqrt (d : ℝ) ≤ Real.sqrt (Y : ℝ) := Real.sqrt_le_sqrt hd_le_Y
      _ = (Y : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow _
      _ ≤ (Y : ℝ) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ Y by omega)) (by norm_num)
  have hlog_le : Real.log (2 * (q₀ : ℝ) * (d : ℝ)) ≤ Real.log (2 * (Y : ℝ) ^ 2) := by
    refine Real.log_le_log (by positivity) ?_
    have hq_le : (q₀ : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hqY
    nlinarith
  have hlog_nn : 0 ≤ Real.log (2 * (q₀ : ℝ) * (d : ℝ)) :=
    Real.log_nonneg (by
      have : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq
      have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd2
      nlinarith)
  calc (1 / Real.log (Y : ℝ)) * ‖SLam c d ((a₀ : ℝ) / (q₀ : ℝ) + β) -
        ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum c d β‖
      ≤ 1 * ((2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (d : ℝ) * |β|) *
          Real.sqrt (d : ℝ) * (Real.log (2 * (q₀ : ℝ) * (d : ℝ))) ^ 2) :=
        mul_le_mul hinv_le1 h1 (norm_nonneg _) zero_le_one
    _ ≤ (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
          (Y : ℝ) ^ (3 / 4 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 := by
        rw [one_mul]; gcongr

/-- Major-arc approximation for `expFn c d (fSemi Y c d P)`. -/
lemma norm_expFn_fSemi_major_err {C : ℝ} (hC : 0 < C)
    (hAP : ∀ q a X : ℕ, 0 < q → Nat.Coprime a q → 2 ≤ X →
      |(∑ k ∈ (Finset.range (X + 1)).filter (fun k => k % q = a % q), Λ k) -
        (X : ℝ) / (q.totient : ℝ)| ≤
        C * Real.sqrt (X : ℝ) * (Real.log (2 * (q : ℝ) * (X : ℝ))) ^ 2)
    {Y c d q₀ a₀ : ℕ} (hY : 16 ≤ Y) (hdY : d ≤ Y)
    (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ Y < p ^ 3 ∧ p ^ 2 < d)
    (hq : 1 ≤ q₀) (hqP : (q₀ : ℝ) ≤ arcP Y) (ha : Nat.Coprime a₀ q₀) (β : ℝ) :
    ‖expFn c d (fSemi Y c d P) ((a₀ : ℝ) / (q₀ : ℝ) + β) -
      ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * expFn c d (gSemi Y c d P) β‖ ≤
      4 * (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
        (Y : ℝ) ^ (3 / 4 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (show 0 < Y by omega)
  have hY1 : (1 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (show 1 ≤ Y by omega)
  have hlogY_pos : 0 < Real.log (Y : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < Y by omega))
  have hlogY_ge1 : 1 ≤ Real.log (Y : ℝ) := by
    rw [Real.le_log_iff_exp_le hY_pos]
    have : (16 : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hY
    linarith [Real.exp_one_lt_d9]
  have hqY : q₀ ≤ Y := by
    have : (q₀ : ℝ) ≤ (Y : ℝ) := hqP.trans (by
      unfold arcP
      simpa using Real.rpow_le_rpow_of_exponent_le hY1 (show (1 / 25 : ℝ) ≤ 1 by norm_num))
    exact_mod_cast this
  rw [expFn_fSemi_eq_double_sum P (fun p hp => (hP p hp).1),
    expFn_gSemi_eq_double_sum P (fun p hp => (hP p hp).1),
    Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine (norm_sum_le _ _).trans ?_
  have hterm : ∀ p₁ ∈ P,
      ‖((1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) : ℝ) : ℂ) *
          SLam (max p₁ (c / p₁)) (d / p₁) ((p₁ : ℝ) * ((a₀ : ℝ) / (q₀ : ℝ) + β)) -
        ((μ q₀ : ℂ) / (q₀.totient : ℂ)) *
          (((1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) : ℝ) : ℂ) *
            Vsum (max p₁ (c / p₁)) (d / p₁) ((p₁ : ℝ) * β))‖ ≤
        2 * (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
          Real.sqrt ((Y : ℝ) / (p₁ : ℝ)) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 := by
    intro p₁ hp₁
    have hsp := hP p₁ hp₁
    have hp1_pos : 0 < p₁ := hsp.1.pos
    have hp1_rpos : (0 : ℝ) < (p₁ : ℝ) := by exact_mod_cast hp1_pos
    have hhalf := log_div_p1_ge_half hY hp1_pos (le_of_lt (hsp.2.2.trans_le hdY))
    have hlog_Yp1_pos : 0 < Real.log ((Y : ℝ) / (p₁ : ℝ)) := by linarith
    have hinv_le2 : 1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) ≤ 2 := by
      rw [div_le_iff₀ hlog_Yp1_pos]; linarith
    have hq_lt_p1 : q₀ < p₁ := by
      have h1 : (q₀ : ℝ) ^ 3 < (p₁ : ℝ) ^ 3 := by
        have hq3 : (q₀ : ℝ) ^ (3 : ℕ) ≤ (Y : ℝ) := by
          calc (q₀ : ℝ) ^ (3 : ℕ) ≤ ((Y : ℝ) ^ (1 / 25 : ℝ)) ^ (3 : ℕ) :=
                pow_le_pow_left₀ (Nat.cast_nonneg q₀) hqP 3
            _ = (Y : ℝ) ^ (3 / 25 : ℝ) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hY_pos.le]; norm_num
            _ ≤ (Y : ℝ) ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hY1 (by norm_num)
            _ = (Y : ℝ) := Real.rpow_one _
        exact hq3.trans_lt (by exact_mod_cast hsp.2.1)
      by_contra hc; push Not at hc
      have : (p₁ : ℝ) ^ 3 ≤ (q₀ : ℝ) ^ 3 := pow_le_pow_left₀ (Nat.cast_nonneg p₁) (by exact_mod_cast hc) 3
      linarith
    have hcop_p1 : Nat.Coprime p₁ q₀ := by
      refine hsp.1.coprime_iff_not_dvd.mpr fun hdvd => ?_
      have := Nat.le_of_dvd (by omega) hdvd; omega
    have hcop_ap1 : Nat.Coprime (a₀ * p₁) q₀ := ha.mul_left hcop_p1
    have hrew : ((1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) : ℝ) : ℂ) *
          SLam (max p₁ (c / p₁)) (d / p₁) ((p₁ : ℝ) * ((a₀ : ℝ) / (q₀ : ℝ) + β)) -
        ((μ q₀ : ℂ) / (q₀.totient : ℂ)) *
          (((1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) : ℝ) : ℂ) *
            Vsum (max p₁ (c / p₁)) (d / p₁) ((p₁ : ℝ) * β)) =
        ((1 / Real.log ((Y : ℝ) / (p₁ : ℝ)) : ℝ) : ℂ) *
          (SLam (max p₁ (c / p₁)) (d / p₁) (((a₀ * p₁ : ℕ) : ℝ) / (q₀ : ℝ) + (p₁ : ℝ) * β) -
            ((μ q₀ : ℂ) / (q₀.totient : ℂ)) * Vsum (max p₁ (c / p₁)) (d / p₁) ((p₁ : ℝ) * β)) := by
      have harg : (p₁ : ℝ) * ((a₀ : ℝ) / (q₀ : ℝ) + β) =
          ((a₀ * p₁ : ℕ) : ℝ) / (q₀ : ℝ) + (p₁ : ℝ) * β := by push_cast; ring
      rw [harg]; ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    by_cases huv : max p₁ (c / p₁) ≤ d / p₁
    · have hv2 : 2 ≤ d / p₁ := by
        have h1 : p₁ ^ 2 < d := hsp.2.2
        have h2 : 2 * p₁ ≤ d := by have := hsp.1.two_le; nlinarith
        exact (Nat.le_div_iff_mul_le hp1_pos).mpr h2
      have h1 := norm_SLam_major_err hC hAP hq hcop_ap1 huv hv2 ((p₁ : ℝ) * β)
      have hdp1_mul : ((d / p₁ : ℕ) : ℝ) * |(p₁ : ℝ) * β| ≤ (Y : ℝ) * |β| := by
        rw [abs_mul, abs_of_pos hp1_rpos]
        have hle : ((d / p₁ : ℕ) : ℝ) * (p₁ : ℝ) ≤ (Y : ℝ) := by
          exact_mod_cast (Nat.div_mul_le_self d p₁).trans hdY
        nlinarith [abs_nonneg β]
      have hdp1_le : ((d / p₁ : ℕ) : ℝ) ≤ (Y : ℝ) / (p₁ : ℝ) := by
        rw [le_div_iff₀ hp1_rpos]; exact_mod_cast (Nat.div_mul_le_self d p₁).trans hdY
      have hlog_le : Real.log (2 * (q₀ : ℝ) * ((d / p₁ : ℕ) : ℝ)) ≤ Real.log (2 * (Y : ℝ) ^ 2) := by
        refine Real.log_le_log (by positivity) ?_
        have hq_le : (q₀ : ℝ) ≤ (Y : ℝ) := by exact_mod_cast hqY
        have hd_le : ((d / p₁ : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (Nat.div_le_self d p₁).trans hdY
        nlinarith
      have hlog_nn : 0 ≤ Real.log (2 * (q₀ : ℝ) * ((d / p₁ : ℕ) : ℝ)) :=
        Real.log_nonneg (by
          have : (1 : ℝ) ≤ (q₀ : ℝ) := by exact_mod_cast hq
          have : (2 : ℝ) ≤ ((d / p₁ : ℕ) : ℝ) := by exact_mod_cast hv2
          nlinarith)
      have hsq_le : Real.sqrt ((d / p₁ : ℕ) : ℝ) ≤ Real.sqrt ((Y : ℝ) / (p₁ : ℝ)) :=
        Real.sqrt_le_sqrt hdp1_le
      have hpi_le : 1 + 2 * Real.pi * ((d / p₁ : ℕ) : ℝ) * |(p₁ : ℝ) * β| ≤
          1 + 2 * Real.pi * (Y : ℝ) * |β| := by
        have : (2 * Real.pi) * (((d / p₁ : ℕ) : ℝ) * |(p₁ : ℝ) * β|) ≤
            (2 * Real.pi) * ((Y : ℝ) * |β|) :=
          mul_le_mul_of_nonneg_left hdp1_mul (by positivity)
        linarith
      calc (1 / Real.log ((Y : ℝ) / (p₁ : ℝ))) * _
          ≤ 2 * ((2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * ((d / p₁ : ℕ) : ℝ) * |(p₁ : ℝ) * β|) *
              Real.sqrt ((d / p₁ : ℕ) : ℝ) * (Real.log (2 * (q₀ : ℝ) * ((d / p₁ : ℕ) : ℝ))) ^ 2) :=
            mul_le_mul hinv_le2 h1 (norm_nonneg _) (by norm_num)
        _ ≤ 2 * ((2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
              Real.sqrt ((Y : ℝ) / (p₁ : ℝ)) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2) := by gcongr
        _ = 2 * (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
              Real.sqrt ((Y : ℝ) / (p₁ : ℝ)) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 := by ring
    · have hempty : Ioc (max p₁ (c / p₁)) (d / p₁) = ∅ := Finset.Ioc_eq_empty (by omega)
      simp only [SLam, Vsum, hempty, sum_empty, mul_zero, sub_self, norm_zero, mul_zero]
      positivity
  have hP_sub : P ⊆ Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊ := by
    intro p hp
    have hsp := hP p hp
    refine mem_Icc.mpr ⟨hsp.1.pos, Nat.le_floor ?_⟩
    rw [Real.le_sqrt (Nat.cast_nonneg p) hY_pos.le]
    exact_mod_cast (le_of_lt (hsp.2.2.trans_le hdY))
  calc ∑ p₁ ∈ P, _
      ≤ ∑ p₁ ∈ P, 2 * (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
          Real.sqrt ((Y : ℝ) / (p₁ : ℝ)) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 :=
        Finset.sum_le_sum hterm
    _ = 2 * (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
          Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 *
          ∑ p₁ ∈ P, (1 : ℝ) / Real.sqrt (p₁ : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p₁ _ => ?_
        rw [Real.sqrt_div hY_pos.le]; ring
    _ ≤ 2 * (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
          Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 *
          (2 * Real.sqrt (Real.sqrt (Y : ℝ))) := by
        gcongr
        calc ∑ p₁ ∈ P, (1 : ℝ) / Real.sqrt (p₁ : ℝ)
            ≤ ∑ k ∈ Finset.Icc 1 ⌊Real.sqrt (Y : ℝ)⌋₊, (1 : ℝ) / Real.sqrt (k : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hP_sub (fun _ _ _ => by positivity)
          _ ≤ 2 * Real.sqrt (⌊Real.sqrt (Y : ℝ)⌋₊ : ℝ) := sum_inv_sqrt_le _
          _ ≤ 2 * Real.sqrt (Real.sqrt (Y : ℝ)) := by gcongr; exact Nat.floor_le (Real.sqrt_nonneg _)
    _ = 4 * (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
          (Y : ℝ) ^ (3 / 4 : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 := by
        have hprod : Real.sqrt (Y : ℝ) * Real.sqrt (Real.sqrt (Y : ℝ)) = (Y : ℝ) ^ (3 / 4 : ℝ) := by
          rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hY_pos.le,
            ← Real.rpow_add hY_pos]; norm_num
        calc 2 * (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
              Real.sqrt (Y : ℝ) * (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 *
              (2 * Real.sqrt (Real.sqrt (Y : ℝ)))
            = 4 * (2 * C + 4) * (q₀ : ℝ) * (1 + 2 * Real.pi * (Y : ℝ) * |β|) *
              (Real.sqrt (Y : ℝ) * Real.sqrt (Real.sqrt (Y : ℝ))) *
              (Real.log (2 * (Y : ℝ) ^ 2)) ^ 2 := by ring
          _ = _ := by rw [hprod]


end
end Fb10
