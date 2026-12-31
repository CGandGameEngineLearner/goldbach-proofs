import ResearchSupport.DeltaGln.FEnergy

/-! Exact finite error bound for the Δ variance. Only the off-diagonal uses
progression prefixes. The diagonal retains the true fibre cardinalities. -/
set_option autoImplicit false
open Finset
noncomputable section
namespace GoldbachGL.Variance

def V (n a : ℕ) : ℝ := ∑ q ∈ Ioc a (2*a), energy n q w

def mass (n : ℕ) : ℝ := ∑ k ∈ range (n+1), w k ^ 2

def center (n a : ℕ) : ℝ :=
  (3 * (a:ℝ)^2 + a) / (2 * ((n:ℝ) + 1)) * mass n

theorem mass_nonneg (n : ℕ) : 0 ≤ mass n :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem fiber_rounding {n k q : ℕ} (hk : k ≤ n) (hq : 0 < q) :
    |((n : ℝ) + 1) - q * ((fiber n q (k%q)).card : ℝ)| ≤ q := by
  have h₁ := Nat.mod_add_div (n-k) q
  have h₂ := Nat.mod_add_div k q
  have h₃ := Nat.mod_lt (n-k) hq
  have h₄ := Nat.mod_lt k hq
  have ha : n + 1 ≤ q + q * (fiber n q (k%q)).card := by
    rw [fiber_size hk hq, mul_add, mul_add, mul_one]
    omega
  have hb : q * (fiber n q (k%q)).card ≤ q + (n+1) := by
    rw [fiber_size hk hq, mul_add, mul_add, mul_one]
    omega
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  exact ⟨by exact_mod_cast ha, by exact_mod_cast hb⟩

theorem recip_error {n k q : ℕ} (hn : 0 < n) (hk : k ≤ n) (hq : 0 < q) :
    |recip n k q - q / ((n:ℝ)+1)| ≤ 2 * (q:ℝ)^2 / (n * ((n:ℝ)+1)) := by
  have hc : 0 < ((fiber n q (k%q)).card : ℝ) := by
    rw [fiber_size hk hq]
    positivity
  have he : recip n k q - q / ((n:ℝ)+1) =
      (((n:ℝ)+1) - q * ((fiber n q (k%q)).card : ℝ)) * recip n k q / ((n:ℝ)+1) := by
    unfold recip
    field_simp
  rw [he, abs_div, abs_mul, abs_of_nonneg (recip_nonneg n k q),
    abs_of_pos (by positivity : 0 < (n:ℝ)+1)]
  calc
    _ ≤ (q:ℝ) * (2 * q / (n:ℝ)) / ((n:ℝ)+1) :=
      div_le_div_of_nonneg_right (mul_le_mul (fiber_rounding hk hq)
        (recip_bound hn hk hq) (recip_nonneg _ _ _) (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem diagonal_error {n q : ℕ} (hn : 0 < n) (hq : 0 < q) :
    |diagonal n q w - (q:ℝ) / (n+1:ℝ) * mass n| ≤
      2 * (q:ℝ)^2 / (n * ((n:ℝ)+1)) * mass n := by
  unfold diagonal mass
  rw [mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k hk => ?_)
  have hk' := Nat.le_of_lt_succ (mem_range.mp hk)
  rw [show w k ^ 2 / ((fiber n q (k%q)).card : ℝ) - (q:ℝ) / ((n:ℝ)+1) * w k ^ 2 =
    (recip n k q - (q:ℝ) / ((n:ℝ)+1)) * w k ^ 2 by unfold recip; ring,
    abs_mul, abs_of_nonneg (sq_nonneg (w k))]
  exact mul_le_mul_of_nonneg_right (recip_error hn hk' hq) (sq_nonneg _)

theorem sum_moduli (a : ℕ) :
    (∑ q ∈ Ioc a (2*a), (q:ℝ)) = (3 * (a:ℝ)^2 + a) / 2 := by
  have aux (b : ℕ) (h : a ≤ b) :
      (∑ q ∈ Ioc a b, (q:ℝ)) =
        ((b:ℝ) * (b+1:ℝ) - (a:ℝ) * (a+1:ℝ)) / 2 := by
    induction b, h using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      rw [sum_Ioc_succ_top hb, ih, Nat.cast_succ]
      ring
  rw [aux _ (by omega), Nat.cast_mul, Nat.cast_ofNat]
  ring

theorem diagonal_block_error {n : ℕ} (hn : 0 < n) (a : ℕ) :
    |(∑ q ∈ Ioc a (2*a), diagonal n q w) - center n a| ≤
      8 * (a:ℝ)^3 / (n * ((n:ℝ)+1)) * mass n := by
  have hc : center n a =
      ∑ q ∈ Ioc a (2*a), (q:ℝ) / ((n:ℝ)+1) * mass n := by
    simp only [div_eq_mul_inv, ← sum_mul, sum_moduli]
    unfold center
    field_simp
  rw [hc, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _q ∈ Ioc a (2*a),
        2 * (2*(a:ℝ))^2 / (n * ((n:ℝ)+1)) * mass n := by
      apply sum_le_sum
      intro q hq
      obtain ⟨hp,hb⟩ := mem_Ioc.mp hq
      refine (diagonal_error hn (Nat.zero_lt_of_lt hp)).trans ?_
      have hle : (q : ℝ) ≤ 2 * (a:ℝ) := by exact_mod_cast hb
      have := mass_nonneg n
      gcongr
    _ = _ := by
      have hcard : (Ioc a (2*a)).card = a := by rw [Nat.card_Ioc]; omega
      rw [sum_const, hcard, nsmul_eq_mul]
      ring

/-- The pointwise main term with two separate errors. The cutoff H need only
cover the displacements that occur at the smallest modulus a + 1. -/
theorem finite_error {n a H : ℕ} (hn : 0 < n) (ha : 0 < a) (hh : n/(a+1) ≤ H)
    (B : ℕ → ℝ) (hb : ∀ h ∈ Icc 1 H, 0 ≤ B h)
    (hp : ∀ h ∈ Icc 1 H, Prefix w n h (B h)) :
    |V n a - center n a| ≤
      8 * (a:ℝ)^3 / (n * ((n:ℝ)+1)) * mass n +
      2 * ((∑ k ∈ range (n+1), |w k|) * (8 * a / (n:ℝ)) * ∑ h ∈ Icc 1 H, B h) := by
  have he (q : ℕ) (hq : q ∈ Ioc a (2*a)) :
      energy n q w = diagonal n q w + 2 * ∑ h ∈ Icc 1 H, disp w n q h := by
    have hqa : a + 1 ≤ q := (mem_Ioc.mp hq).1
    have hq' : 0 < q := by omega
    have hqH := (Nat.div_le_div_left hqa (by omega : 0 < a+1)).trans hh
    have hsum : (∑ h ∈ Icc 1 (n/q), disp w n q h) = ∑ h ∈ Icc 1 H, disp w n q h := by
      refine sum_subset (Icc_subset_Icc_right hqH) fun h hm hnot => disp_zero w hq' ?_
      exact lt_of_not_ge fun hle => hnot (mem_Icc.mpr ⟨(mem_Icc.mp hm).1, hle⟩)
    rw [energy_identity w hq', hsum]
  have hblock := block w_support hn ha (Icc 1 H) B
    (fun _ hm => (mem_Icc.mp hm).1) hb hp
  unfold V
  rw [sum_congr rfl he, sum_add_distrib, ← mul_sum, add_sub_right_comm]
  refine (abs_add_le _ _).trans (add_le_add (diagonal_block_error hn a) ?_)
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul_of_nonneg_left hblock (by norm_num)

end GoldbachGL.Variance
