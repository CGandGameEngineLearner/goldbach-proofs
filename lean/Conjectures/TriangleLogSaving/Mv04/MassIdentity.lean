import Conjectures.TriangleLogSaving.Mv04.MassReindex
import Conjectures.TriangleLogSaving.Mv04.Bound
open Filter Finset
open scoped Classical
noncomputable section
namespace MVFour
open MvPairEight Mv01Sum1

variable {n q : ℕ}

lemma mass_change (h : Large n) (hq : q ∈ Qset n) :
    V (low n) q - V (U n) q =
      divSum n q (middle n) * Real.log q + divSum n q (extra n) - tail n q := by
  have hp := h.uq hq
  have hq0 : 0 < q := (Nat.zero_le _).trans_lt hp
  have e : V (low n) q - V (U n) q = S (U n) q - S (low n) q := by
    linarith only [V_add_S hp, V_add_S (h.hi.trans_lt hp)]
  rw [e,S_all,S_all]
  have h1 := div_middle_mass h hq0 (fun _ => Real.log q)
  have h2 := div_middle_mass h hq0 (fun i => Real.log i)
  have h3 := div_low_mass h hq0
  have h4 := div_upper_mass n hq0
  have e1 : divSum n q (middle n) * Real.log q =
      ∑ i ∈ mods n, middle n i * Real.log q * (if i ∣ q then 1 else 0) := by
    rw [divSum,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [e1]
  simp only [divSum,extra,sub_mul,sum_sub_distrib]
  linarith only [h1,h2,h3,h4]

lemma log_pos_q (h : Large n) (hq : q ∈ Qset n) :
    0 < Real.log q ∧ Real.log n ≤ 2 * Real.log q := by
  have he : 2 ≤ q := (h.lo.trans h.hi).trans (h.uq hq).le
  have he' : 1 < (q:ℝ) := by exact_mod_cast he
  have hq2 : n ≤ q^2 := by
    have ht := (mem_filter.mp hq).2.1
    exact ht.le.trans (by rw [sq];exact Nat.mul_le_mul_right _ he)
  have hn := h.np
  have h1 := Real.log_le_log (by positivity : 0 < (n:ℝ))
    (show (n:ℝ) ≤ (q:ℝ)^2 by exact_mod_cast hq2)
  rw [Real.log_pow] at h1
  exact ⟨Real.log_pos he',by simpa using h1⟩

def longSum (n b : ℕ) := ∑ q ∈ (Qset n).filter (· ≤ n), wfn n q * V b q / Real.log q
def shortSum (n b : ℕ) := ∑ q ∈ Qset n, wfn n q * S b q / Real.log q
def mainSize (n : ℕ) :=
  ((n:ℝ) / (Real.log n)^2) *
    ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2)

lemma mainSize_lower (n : ℕ) : (n:ℝ) / Real.log n ^ 2 ≤ mainSize n := by
  unfold mainSize
  refine le_mul_of_one_le_right (by positivity) ?_
  have h : (∏ _p ∈ n.primeFactors.filter (2 < ·), (1:ℝ)) ≤
      ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/((p:ℝ)-2) := by
    apply prod_le_prod₀ (fun _ _ => zero_le_one)
    intro p hp
    have hh : (2:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2
    exact (one_le_div (by linarith)).mpr (by linarith)
  simpa using h

lemma tail_sum_le (h : Large n)
    (hc : (∑ q ∈ Qset n, |tail n q|) ≤ (n:ℝ)/(1024 * Real.log n)) :
    |∑ q ∈ Qset n, wfn n q * tail n q / Real.log q| ≤ (n:ℝ)/(32 * Real.log n ^ 2) := by
  have hl := h.lp
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ q ∈ Qset n, (14 / Real.log n) * |tail n q| := by
      refine sum_le_sum fun q hq => ?_
      obtain ⟨hp,h2⟩ := log_pos_q h hq
      rw [abs_div,abs_mul,abs_of_pos hp, mul_div_right_comm]
      refine mul_le_mul_of_nonneg_right ((div_le_div_of_nonneg_right (wfn_abs_le _ _) hp.le).trans ?_)
        (abs_nonneg _)
      rw [div_le_div_iff₀ hp hl]
      linarith
    _ ≤ 14 / Real.log n * ((n:ℝ)/(1024 * Real.log n)) := by
      rw [← mul_sum]
      exact mul_le_mul_of_nonneg_left hc (by positivity)
    _ ≤ _ := by field_simp; linarith

lemma cut_small :
    ∀ᶠ n : ℕ in atTop, Even n → shortSum n (low n) ≤ -(mainSize n)/6 := by
  obtain ⟨N,_,hv⟩ := Conjectures.TriangleLogSaving.Mv01
  filter_upwards [eventually_ge_atTop N,large_eventually] with n hn h
  exact fun he => hv n hn he (low n) h.c12 h.c10

end MVFour
