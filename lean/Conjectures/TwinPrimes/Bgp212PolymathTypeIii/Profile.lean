import Conjectures.TwinPrimes.Bgp212PolymathTypeIii.Bridge
open scoped ContDiff
open PrimeGap186 Finset
namespace BgpSingle

lemma profile {c b C x N : ℝ} {m : ℕ → ℕ} {B : ℕ → ℝ} {f : ℕ → ℂ}
    (J : ℕ) (hc : 0 < c) (hC : 1 ≤ C) (hlo : 1/C ≤ c) (hhi : b ≤ C)
    (hx : Real.exp 1 ≤ x) (hN : 1 ≤ N) (hNx : N ≤ x^2) (hf : IsSmooth' c b B m f N) :
    ∃ ψ : ℝ → ℂ, ContDiff ℝ ∞ ψ ∧ Function.support ψ ⊆ Set.Icc (1/C) C ∧
      (∀ r : ℕ, r ≤ J → ∀ t : ℝ, ‖iteratedDeriv r ψ t‖ ≤
        (∑ j ∈ range (J+1), |B j| * 2 ^ m j) * (Real.log x) ^ ((((range (J+1)).sup m) : ℕ) : ℝ)) ∧
      (∀ n : ℕ, positiveCompactProfileSequence ψ C N 0 n = f n) ∧ f 0 = 0 := by
  obtain ⟨ψ,hψ,hs,hd,hf⟩ := hf
  have hs' : Function.support ψ ⊆ Set.Icc (1/C) C :=
    fun t ht => ⟨hlo.trans (hs t ht).1, (hs t ht).2.trans hhi⟩
  have hl : 1 ≤ Real.log x := by
    simpa using Real.log_le_log (Real.exp_pos 1) hx
  have hp := zero_lt_one.trans_le hN
  have hn : Real.log N ≤ 2 * Real.log x := by
    simpa using Real.log_le_log hp hNx
  refine ⟨ψ,hψ,hs',?_,?_,?_⟩
  · intro r hr t
    have hr' : r ∈ range (J+1) := mem_range.mpr (Nat.lt_succ_of_le hr)
    have hloN := Real.log_nonneg hN
    rw [Real.rpow_natCast]
    calc
      _ ≤ B r * (Real.log N)^m r := hd r t
      _ ≤ |B r| * (2 * Real.log x)^m r := by
        exact mul_le_mul (le_abs_self _) (pow_le_pow_left₀ hloN hn _)
          (pow_nonneg hloN _) (abs_nonneg _)
      _ = |B r| * 2^m r * (Real.log x)^m r := by rw [mul_pow, mul_assoc]
      _ ≤ _ := mul_le_mul (single_le_sum (f:=fun j => |B j| * (2:ℝ)^m j)
              (by intros; positivity) hr')
            (pow_le_pow_right₀ hl (le_sup hr')) (by positivity) (by positivity)
  · intro n
    rw [positiveCompactProfileSequence_apply _ _ _ (by positivity : 0 < 1/C) hp ψ hs',hf n]
  · rw [hf, Nat.cast_zero, zero_div]
    by_contra h
    exact hc.not_ge (hs 0 h).1

lemma mark {c b C D x M : ℝ} {k l : ℕ} {f : ℕ → ℂ}
    (hlo : 1/C ≤ c) (hhi : b ≤ C) (_hC : 1 ≤ C)
    (hx : Real.exp 1 ≤ x) (hM : 1 ≤ M) (hbM : b*M ≤ x^2)
    (hf : IsCoeff' D k l f) (hLoc : LocScale' c b f M) :
    ∃ α : ℕ →₀ ℂ, α 0 = 0 ∧ (∀ n, 1 ≤ n → α n = f n) ∧
      (∀ n ∈ α.support, M/C ≤ (n:ℝ) ∧ (n:ℝ) ≤ C*M) ∧
      (∀ n ∈ α.support, ‖α n‖ ≤ |D| * 3^l * (n.divisors.card:ℝ)^k * (Real.log x)^(l:ℝ)) := by
  let g : ℕ → ℂ := fun n => if n = 0 then 0 else f n
  have hg (n : ℕ) (hn : g n ≠ 0) : 1 ≤ n ∧ g n = f n ∧ c*M ≤ (n:ℝ) ∧ (n:ℝ) ≤ b*M := by
    have hp : n ≠ 0 := by intro e; simp [e,g] at hn
    have he : g n = f n := ite_eq_right hp
    rw [he] at hn
    exact ⟨Nat.one_le_iff_ne_zero.mpr hp,he,hLoc n (Nat.one_le_iff_ne_zero.mpr hp) hn⟩
  let α := Finsupp.onFinset (Icc 1 ⌊b*M⌋₊) g
    (fun n hn => mem_Icc.mpr ⟨(hg n hn).1,Nat.le_floor (hg n hn).2.2.2⟩)
  have hl : 1 ≤ Real.log x := by simpa using Real.log_le_log (Real.exp_pos 1) hx
  refine ⟨α, by simp [α,g], fun n hn => ite_eq_right (by omega), ?_, ?_⟩
  · intro n hn
    obtain ⟨_,_,hl',hh⟩ := hg n (Finsupp.mem_support_iff.mp hn)
    have hm := zero_le_one.trans hM
    exact ⟨(by rw [show M/C = 1/C*M by ring]; exact (mul_le_mul_of_nonneg_right hlo hm).trans hl'),
      hh.trans (mul_le_mul_of_nonneg_right hhi hm)⟩
  · intro n hn
    obtain ⟨hn1,he,_,hhi'⟩ := hg n (Finsupp.mem_support_iff.mp hn)
    have hn' : 1 ≤ (n:ℝ) := Nat.one_le_cast.mpr hn1
    have hl' : Real.log n ≤ 2 * Real.log x := by
      simpa using Real.log_le_log (zero_lt_one.trans_le hn') (hhi'.trans hbM)
    change ‖g n‖ ≤ _
    rw [he,Real.rpow_natCast]
    have hn0 := Real.log_nonneg hn'
    refine (hf n hn1).trans ?_
    calc
      _ ≤ |D| * (n.divisors.card:ℝ)^k * (3 * Real.log x)^l := by
        exact mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
          (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity)
      _ = _ := by rw [mul_pow]; ring

lemma pad {a C x k e f g : ℝ} (hx : 1 ≤ x) (hc : 1 ≤ C) (ha : 1/C ≤ a)
    (he : 0 < e) (h : a*x^(1-k) ≤ f*g) :
    x^(1/2 + (1/2-k) - e/4)/C ≤ f*g := by
  rw [div_eq_mul_one_div,mul_comm]
  exact (mul_le_mul ha (Real.rpow_le_rpow_of_exponent_le hx
    (by linarith : 1/2 + (1/2-k) - e/4 ≤ 1-k)) (Real.rpow_nonneg (zero_le_one.trans hx) _)
    ((by positivity : (0:ℝ) ≤ 1/C).trans ha)).trans h

lemma padUp {a C x k e f : ℝ} (hx : 1 ≤ x) (hc : 1 ≤ C) (ha : a ≤ C)
    (he : 0 < e) (h : f ≤ a*x^k) : f ≤ C*x^(1/2 - (1/2-k) + e/4) :=
  h.trans (mul_le_mul ha (Real.rpow_le_rpow_of_exponent_le hx
    (by linarith : k ≤ 1/2 - (1/2-k) + e/4)) (Real.rpow_nonneg (zero_le_one.trans hx) _)
    (zero_le_one.trans hc))

end BgpSingle
