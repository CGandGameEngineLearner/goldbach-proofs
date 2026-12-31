import ResearchSupport.DeltaGln.CStatements
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
/-! The sole analytic input here is a bound on individual prefixes of the signed prime weight.
No hypothesis is added as an axiom. -/
set_option autoImplicit false
set_option linter.style.longLine false
open Finset Filter
noncomputable section
namespace GoldbachGL

def tau (j : ℕ) : ℤ := ((Polynomial.X : Polynomial ℤ) *
  (∏ k ∈ Finset.Icc 1 j, (1 - (Polynomial.X : Polynomial ℤ)^k)^24)).coeff j

def w (p : ℕ) : ℝ :=
  if Nat.Prime p then (if 0 ≤ tau p then Real.log p else -Real.log p) else 0

abbrev L (n : ℕ) := Nat.log 2 n
abbrev Q (n : ℕ) := n/(L n)^8
abbrev J (n : ℕ) := Icc 1 ((L n)^8)
def cap (n : ℕ) : ℝ := (n : ℝ) ^ (4/5 : ℝ)

/-- This weaker form of the analytic bound from the paper suffices for all four statements. -/
def AnalyticInput : Prop := ∀ᶠ n : ℕ in atTop, ∀ h ∈ J n, Prefix w n h (cap n)

theorem w_support (p : ℕ) (hp : ¬ p.Prime) : w p = 0 := by
  unfold w
  rw [ite_eq_right hp]

theorem w_bound {p n : ℕ} (hp : p ≤ n) : |w p| ≤ Real.log n := by
  by_cases h : p.Prime
  · have hpos : 0 < (p : ℝ) := by exact_mod_cast h.pos
    have hlog := Real.log_le_log hpos (show (p : ℝ) ≤ n by exact_mod_cast hp)
    unfold w
    rw [ite_eq_left h]
    split
    · rwa [abs_of_nonneg (Real.log_natCast_nonneg p)]
    · rwa [abs_neg, abs_of_nonneg (Real.log_natCast_nonneg p)]
  · rw [w_support _ h, abs_zero]
    exact Real.log_natCast_nonneg n

theorem w_sum {n : ℕ} (hn : 1 ≤ n) :
    (∑ k ∈ range (n+1), |w k|) ≤ 2 * n * Real.log n := by
  calc
    _ ≤ ∑ _k ∈ range (n+1), Real.log n :=
      sum_le_sum (fun _ hk => w_bound (Nat.le_of_lt_succ (mem_range.mp hk)))
    _ = (n+1 : ℕ) * Real.log n := by rw [sum_const, card_range, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast (show n+1 ≤ 2*n by omega))
      (Real.log_natCast_nonneg n)

theorem log_upper {n : ℕ} (hn : 2 ≤ n) :
    Real.log n ≤ 2*(L n : ℝ) := by
  have h := Nat.lt_pow_succ_log_self (b:=2) (by decide) n
  have hr : (n : ℝ) < 2^(L n + 1) := by exact_mod_cast h
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hm := (Real.log_lt_log hn' hr).le
  rw [Real.log_pow, Nat.cast_add, Nat.cast_one] at hm
  have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (x:=2) (by norm_num)]
  have h3 : (1 : ℝ) ≤ L n := by exact_mod_cast Nat.log_pos (by decide : 1 < 2) hn
  nlinarith

theorem log_lower {n : ℕ} (hn : 1 ≤ n) :
    (L n : ℝ) ≤ Real.log n / Real.log 2 := by
  have h : (2 : ℝ)^(L n) ≤ n := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega : n ≠ 0)
  have hr := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hr
  exact (le_div_iff₀ (Real.log_pos (by norm_num : (1:ℝ) < 2))).mpr hr

structure Good (n : ℕ) : Prop where
  four : 4 ≤ n
  log : 1 ≤ Real.log n
  cut : 0 < Q n
  size : (L n : ℝ)^8 * cap n ≤ (n:ℝ) / (Real.log n)^6
  pref : ∀ h ∈ J n, Prefix w n h (cap n)

theorem good_eventually (h : AnalyticInput) : ∀ᶠ n : ℕ in atTop, Good n := by
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have ho := (isLittleO_log_rpow_rpow_atTop (14 : ℕ) (by norm_num : (0:ℝ) < 1/5)).bound
    (pow_pos h2 8)
  filter_upwards [eventually_ge_atTop 4, (Real.tendsto_log_atTop.comp ht).eventually_ge_atTop 1,
    ht.eventually ho, h] with n hn hl hpow hp
  change 1 ≤ Real.log (n:ℝ) at hl
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hlog : 0 < Real.log (n:ℝ) := by linarith
  have hpn : (Real.log (n:ℝ))^14 ≤ Real.log 2 ^ 8 * ((n:ℝ) ^ (1/5 : ℝ)) := by
    simp only [Real.rpow_natCast, Real.norm_eq_abs] at hpow
    rwa [abs_of_nonneg (by positivity : 0 ≤ (Real.log (n:ℝ))^14),
      abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(1/5 : ℝ))] at hpow
  have haux : ((Real.log n / Real.log 2)^8) * Real.log n ^ 6 ≤ (n:ℝ)^(1/5 : ℝ) := by
    rw [div_pow, div_mul_eq_mul_div, ← pow_add, div_le_iff₀ (by positivity), mul_comm ((n:ℝ)^_)]
    exact hpn
  have hb : (L n : ℝ)^8 * cap n ≤ (n:ℝ) / (Real.log n)^6 := by
    apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (L n : ℝ)^8 * (Real.log n)^6 * cap n := by ring
      _ ≤ (Real.log n / Real.log 2)^8 * (Real.log n)^6 * cap n := by
        have hc : 0 ≤ cap n := by unfold cap; positivity
        gcongr
        exact log_lower (by omega)
      _ ≤ (n:ℝ)^(1/5 : ℝ) * cap n :=
        mul_le_mul_of_nonneg_right haux (by unfold cap; positivity)
      _ = (n:ℝ) := by
        unfold cap
        rw [← Real.rpow_add hn', show (1/5:ℝ)+4/5=1 by norm_num, Real.rpow_one]
  have hcap : 1 ≤ cap n := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ n by omega)) (by norm_num)
  have hc : (L n : ℝ)^8 ≤ (n:ℝ) := by
    calc
      _ ≤ (L n : ℝ)^8 * cap n := le_mul_of_one_le_right (by positivity) hcap
      _ ≤ _ := hb.trans (div_le_self hn'.le (one_le_pow₀ hl))
  have hc' : (L n)^8 ≤ n := by exact_mod_cast hc
  have hl' : 0 < L n := Nat.log_pos (by decide) (by omega)
  exact ⟨hn, hl, Nat.div_pos hc' (pow_pos hl' 8), hb, hp⟩

theorem prefix_budget {n : ℕ} (hg : Good n) (S : Finset ℕ) (hs : S ⊆ J n) :
    (∑ _h ∈ S, cap n) ≤ (n:ℝ)/(Real.log n)^6 := by
  have hc : (J n).card = (L n)^8 := by unfold J; rw [Nat.card_Icc]; omega
  refine (sum_le_sum_of_subset_of_nonneg hs (fun _ _ _ => ?_)).trans ?_
  · unfold cap; positivity
  · rw [sum_const, hc, nsmul_eq_mul, Nat.cast_pow]
    exact hg.size

theorem prefixes_of_input (h : AnalyticInput) : TH8009 := by
  obtain ⟨n₀, hh⟩ := eventually_atTop.1 (good_eventually h)
  refine ⟨1, one_pos, n₀, (hh n₀ le_rfl).four, ?_⟩
  intro n hn
  have hg := hh n hn
  refine ⟨fun _ => cap n, fun _ _ => ?_, hg.pref, ?_⟩
  · unfold cap; positivity
  · rw [one_mul]
    refine (prefix_budget hg _ (Subset.refl _)).trans ?_
    exact div_le_div_of_nonneg_left (by positivity) (by have := hg.log; positivity)
      (pow_le_pow_right₀ hg.log (by decide : 4 ≤ 6))

end GoldbachGL
