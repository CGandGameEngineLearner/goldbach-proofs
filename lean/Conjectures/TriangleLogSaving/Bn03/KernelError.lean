import Conjectures.TriangleLogSaving.Bn03.KernelWeight

/-! The off-diagonal terms which can reduce the test are majorized by
a summable multiple of Λ(m)/m². The improvement for n>2m yields a
uniform o(1) after summation by dominated convergence. -/

noncomputable section
namespace WindowBN
open VariationBI
namespace Detect

open Filter Topology
variable {a : ℝ} {Q n m : ℕ} {A : Finset ℕ}

def price (a : ℝ) : ℝ := 4*closeCost a + farCost a
def shrink (n m : ℕ) : ℝ := if n ≤ 2*m then 1 else 1 / (n:ℝ)
def envelope (a : ℝ) (m : ℕ) : ℝ :=
  cost a * price a * (ArithmeticFunction.vonMangoldt m / (m:ℝ)^2)
def remainder (a : ℝ) (n m : ℕ) : ℝ := envelope a m * shrink n m

lemma shrink_interval (n m : ℕ) :
    1/(n:ℝ) ≤ shrink n m ∧ shrink n m ≤ 1 := by
  have h : 1/(n:ℝ) ≤ 1 := by
    rcases Nat.eq_zero_or_pos n with he|hn
    · simp [he]
    · exact (div_le_iff₀ (by positivity : 0 < (n:ℝ))).mpr (by
        simpa using (show 1 ≤ (n:ℝ) by exact_mod_cast hn))
  unfold shrink
  split
  · exact ⟨h, le_rfl⟩
  · exact ⟨le_rfl, h⟩

lemma envelope_nonneg (a : ℝ) (m : ℕ) : 0 ≤ envelope a m := by
  have hl := ArithmeticFunction.vonMangoldt_nonneg (n:=m)
  unfold envelope cost price closeCost farCost
  positivity

lemma remainder_nonneg (a : ℝ) (n m : ℕ) : 0 ≤ remainder a n m :=
  mul_nonneg (envelope_nonneg ..) (le_trans (by positivity) (shrink_interval ..).1)

lemma envelope_sum (a : ℝ) : Summable (envelope a) := by
  have hs : Summable (LSeries.term
      (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) 2) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
  apply (hs.norm.mul_left (cost a * price a)).congr
  intro m
  by_cases hm : m = 0
  · simp [hm,LSeries.term,envelope]
  · rw [LSeries.term_of_ne_zero hm, norm_div, Complex.cpow_ofNat, norm_pow,
      Complex.norm_natCast, Complex.norm_real,
      Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
    rfl

lemma remainder_le (a : ℝ) (n m : ℕ) : ‖remainder a n m‖ ≤ envelope a m := by
  rw [Real.norm_of_nonneg (remainder_nonneg ..)]
  exact mul_le_of_le_one_right (envelope_nonneg ..) (shrink_interval ..).2

lemma remainder_sum (a : ℝ) (n : ℕ) : Summable (remainder a n) :=
  Summable.of_norm_bounded (envelope_sum a) (remainder_le a n)

lemma remainder_zero (a : ℝ) :
    Tendsto (fun n => ∑' m, remainder a n m) atTop (𝓝 0) := by
  have h (m : ℕ) : Tendsto (fun n => remainder a n m) atTop (𝓝 (0:ℝ)) := by
    have hh := (tendsto_one_div_atTop_nhds_zero_nat (𝕜:=ℝ)).const_mul (envelope a m)
    rw [mul_zero] at hh
    apply hh.congr'
    filter_upwards [eventually_gt_atTop (2*m)] with n hn
    simp [remainder,shrink,not_le.mpr hn]
  simpa using tendsto_tsum_of_dominated_convergence (f := remainder a) (g := fun _ => 0)
    (envelope_sum a) h (Eventually.of_forall (remainder_le a))

lemma atten_le (hQ : 0 < Q) (ha : 0 < a) (haQ : a = Real.pi/Q)
    (hp : m % Q ∈ A) (hn : 0 < n) (hm : 0 < m) (hne : m ≠ n) :
    ((n:ℝ)/m)^4 * atten a Q A n m ≤ price a * shrink n m / (m:ℝ)^2 := by
  have hm' : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₀ := atten_nonneg a Q A n m
  have hc : 0 ≤ closeCost a := by unfold closeCost; positivity
  have hf : 0 ≤ farCost a := by unfold farCost; positivity
  rw [le_div_iff₀ (by positivity : 0 < (m:ℝ)^2)]
  by_cases h : n ≤ 2*m ∧ m ≤ 2*n
  · have hnm : (n:ℝ)/m ≤ 2 := (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr
      (by exact_mod_cast h.1)
    rw [shrink, ite_eq_left h.1, mul_one]
    calc
      _ = ((n:ℝ)/m)^2 * ((n:ℝ)^2 * atten a Q A n m) := by field_simp
      _ ≤ 2^2 * closeCost a :=
        mul_le_mul (pow_le_pow_left₀ (by positivity) hnm 2)
          (close_bound hQ ha haQ hp hn hm hne h.1 h.2) (by positivity) (by positivity)
      _ ≤ price a := by unfold price; linarith only [hf]
  · have hfar : n > 2*m ∨ m > 2*n := by omega
    have hb := far_bound ha Q A hn hm hfar
    have hi : (n:ℝ)^5/(m:ℝ)^2 ≤ (n:ℝ)^10 :=
      (div_le_self (by positivity) (one_le_pow₀ hm')).trans
        (pow_le_pow_right₀ hn' (by decide))
    calc
      _ ≤ farCost a / n := by
        rw [le_div_iff₀ (by positivity : 0 < (n:ℝ))]
        calc
          _ = ((n:ℝ)^5/(m:ℝ)^2) * atten a Q A n m := by field_simp
          _ ≤ _ := (mul_le_mul_of_nonneg_right hi h₀).trans hb
      _ = farCost a * (1/(n:ℝ)) := by ring
      _ ≤ _ := mul_le_mul (by unfold price;linarith only [hc]) (shrink_interval ..).1
        (by positivity) (by unfold price; positivity)

lemma delta_ge (P : ℕ → Bool) (m : ℕ) :
    -(ArithmeticFunction.vonMangoldt m) ≤ delta P m := by
  have hw : 0 ≤ weight P m := by
    apply Finset.sum_nonneg
    intro i hi
    have h : 1 ≤ (i:ℝ) := by
      exact_mod_cast (show 1 ≤ i by have := (Finset.mem_Icc.mp hi).1;omega)
    split
    · exact Real.log_nonneg h
    · exact le_rfl
  unfold delta
  linarith only [hw]

def filterValue (b : Bool) (a : ℝ) (Q : ℕ) (A : Finset ℕ) (n : ℕ) (y : ℝ) :=
  kernel b a y * sieve a (n % Q) (A.erase (n % Q)) y

lemma error_bound (hQ : 0 < Q) (ha : 0 < a) (haQ : a = Real.pi/Q)
    (cover : ∀ m : ℕ, IsPrimePow m → m % Q ∈ A)
    (hn : 0 < n) (P : ℕ → Bool) (b : Bool) (hne : m ≠ n) :
    0 ≤ amp P n m * filterValue b a Q A n (arg n m) + remainder a n m := by
  rcases Nat.eq_zero_or_pos m with he|hm
  · simpa [amp, he] using remainder_nonneg a n 0
  have hs := (sieve_bounds a (n % Q) (A.erase (n % Q)) (arg n m)).1
  obtain ⟨hkr,hkc⟩ := kernel_bound b ha (arg_gap hn hm hne)
  let f := filterValue b a Q A n (arg n m)
  have h₀ : 0 ≤ f := mul_nonneg hkr hs
  have h₁ : f ≤ cost a * atten a Q A n m := by
    unfold f filterValue atten
    rw [← mul_assoc (cost a)]
    exact mul_le_mul_of_nonneg_right hkc hs
  by_cases hd : 0 ≤ delta P m
  · exact add_nonneg (mul_nonneg (mul_nonneg hd (by positivity)) h₀) (remainder_nonneg ..)
  have hM := delta_ge P m
  have hΛ : 0 < ArithmeticFunction.vonMangoldt m := by linarith
  have hrs := atten_le hQ ha haQ (cover m (ArithmeticFunction.vonMangoldt_pos_iff.mp hΛ))
    hn hm hne
  have hc : 0 ≤ cost a := by unfold cost; positivity
  let l := ArithmeticFunction.vonMangoldt m
  have hl : 0 ≤ l := hΛ.le
  have hlo : -(amp P n m * f) ≤ remainder a n m := by
    calc
      _ = (-delta P m)*((n:ℝ)/m)^4 * f := by unfold amp; ring
      _ ≤ l*((n:ℝ)/m)^4 * f :=
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (neg_le.mp hM) (by positivity)) h₀
      _ ≤ l*((n:ℝ)/m)^4 * (cost a * atten a Q A n m) :=
        mul_le_mul_of_nonneg_left h₁ (by positivity)
      _ = l * cost a * (((n:ℝ)/m)^4 * atten a Q A n m) := by ring
      _ ≤ l * cost a * (price a * shrink n m / (m:ℝ)^2) :=
        mul_le_mul_of_nonneg_left hrs (by positivity)
      _ = remainder a n m := by unfold remainder envelope l;ring
  exact neg_le_iff_add_nonneg'.mp hlo

end Detect
end WindowBN
end
