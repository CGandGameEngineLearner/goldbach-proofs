import Conjectures.Cuts.Refute4fd0ee4a7b0d2a240826c94e.Twist

noncomputable section
namespace Quarter
open Complex Finset
open scoped Classical ArithmeticFunction.vonMangoldt

def band (n : ℕ) := (Ico n (2*n)).filter Nat.Prime
def pweight (n p : ℕ) : ℝ := Real.log p * win (Real.log p - Real.log n)
def pSum (n : ℕ) (s : ℂ) :=
  ∑ p ∈ band n, (pweight n p:ℂ) * (p:ℂ)^(-s)

lemma pweight_nonneg (n p : ℕ) : 0 ≤ pweight n p :=
  mul_nonneg (Real.log_natCast_nonneg _) (win_bound _).1

lemma psplit {n : ℕ} (hn : 1 ≤ n) (s : ℂ) :
    (∑' m, mang n s m) = pSum n s +
      ∑ m ∈ (Ioc 0 ⌊2*(n:ℝ)⌋₊).filter (fun m => ¬ m.Prime), mang n s m := by
  let T := Ioc 0 ⌊2*(n:ℝ)⌋₊
  have ht : ∀ m : ℕ, m ∈ T ↔ 0 < m ∧ m ≤ 2*n := by
    intro m
    unfold T
    rw [mem_Ioc,Nat.le_floor_iff (by positivity)]
    exact_mod_cast Iff.rfl
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hsup {m : ℕ} (h : mang n s m ≠ 0) : 0 < m ∧ n < m ∧ m < 2*n := by
    have h' := mang_support hn0 h
    exact_mod_cast h'
  have he : (∑' m, mang n s m) = ∑ m ∈ T, mang n s m :=
    tsum_eq_sum fun m hm => by
      by_contra h
      exact hm ((ht m).mpr ⟨(hsup h).1,(hsup h).2.2.le⟩)
  rw [he,←sum_filter_add_sum_filter_not T Nat.Prime]
  congr 1
  have hsub : band n ⊆ T.filter Nat.Prime := by
    intro p hp
    obtain ⟨hp,hh⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(ht p).mpr ⟨hh.pos,(mem_Ico.mp hp).2.le⟩,hh⟩
  have hres : (∑ m ∈ band n, mang n s m) = ∑ m ∈ T.filter Nat.Prime, mang n s m := by
    refine sum_subset hsub ?_
    intro m hm ho
    by_contra h0
    exact ho (mem_filter.mpr ⟨mem_Ico.mpr ⟨(hsup h0).2.1.le,(hsup h0).2.2⟩,
      (mem_filter.mp hm).2⟩)
  rw [←hres]
  exact sum_congr rfl fun p hp => by
    rw [mang,ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]; rfl

def PrimeControl (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ {n : ℕ}, 1 ≤ n → ∀ {s : ℂ}, 0 ≤ s.re →
    ‖pSum n s - V n s 1‖ ≤ C * (n:ℝ)^(1/2-s.re) * Real.log (2+|s.im|)

lemma prime_control (hRH : RiemannHypothesis) : ∃ C : ℝ, PrimeControl C := by
  obtain ⟨D,hD,hM⟩ := mang_twist hRH
  obtain ⟨B,hB,hT⟩ := prime_power_bound
  refine ⟨D+2*B+1,by linarith,?_⟩
  intro n hn s hs
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have h := hM hn1 hs
  have h' := hT hn1 hs
  rw [psplit hn s,add_sub_right_comm] at h
  have hr := height_min s.im
  have h0 : 0 ≤ (n:ℝ)^((1:ℝ)/2-s.re) := by positivity
  have tri (a b : ℂ) : ‖a‖ ≤ ‖a+b‖ + ‖b‖ := by
    simpa using norm_sub_le (a+b) b
  refine (tri _ _).trans ((add_le_add h h').trans ?_)
  nlinarith only [mul_le_mul_of_nonneg_left hr (mul_nonneg hB.le h0),
    mul_nonneg h0 (le_trans (by norm_num : (0:ℝ) ≤ 1/2) hr)]

def pConst : ℝ := if h : RiemannHypothesis then Classical.choose (prime_control h) else 1

lemma pConst_control (hRH : RiemannHypothesis) : PrimeControl pConst := by
  rw [pConst,dite_eq_left hRH]
  exact Classical.choose_spec (prime_control hRH)

lemma pConst_one : 1 ≤ pConst := by
  by_cases h : RiemannHypothesis
  · exact (pConst_control h).1
  · simp [pConst,h]

lemma base_mass {n : ℕ} (hn : 1 ≤ n) (hRH : RiemannHypothesis) :
    |(∑ p ∈ band n, pweight n p) - n| ≤ pConst * (n:ℝ)^((1:ℝ)/2) := by
  have h := (pConst_control hRH).2 hn (s:=0) (by simp)
  have hv : V n 0 1 = (n:ℂ) := by
    rw [V,sub_zero,W_one,one_mul,mul_one,←Complex.ofReal_exp,
      Real.exp_log (by exact_mod_cast hn : (0:ℝ) < n),ofReal_natCast]
  rw [hv,zero_re,zero_im,abs_zero,add_zero,sub_zero] at h
  have he : pSum n 0 - (n:ℂ) = (((∑ p ∈ band n, pweight n p) - n : ℝ):ℂ) := by
    simp [pSum]
  rw [he,Complex.norm_real,Real.norm_eq_abs] at h
  have hp : 0 ≤ pConst := le_trans zero_le_one pConst_one
  exact h.trans (mul_le_of_le_one_right (by positivity) (by linarith [Real.log_two_lt_d9]))
end Quarter
