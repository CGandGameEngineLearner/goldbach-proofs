module

public import EHP.ExteriorModeTail

@[expose] public section

noncomputable section

open Real MeasureTheory Set Filter

namespace EHP

theorem sampled_cosine_coefficient_nonneg (k q : ℕ) (hk : 0 < k) :
    0 ≤ 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)) := by
  have hk1 : 1 ≤ (k:ℝ) := by exact_mod_cast hk
  have hq0 : 0 ≤ (q:ℝ) := by positivity
  have hk2 : 1 ≤ (k:ℝ)^2 := by nlinarith
  have hq2 : 1 ≤ ((q:ℝ)+1)^2 := by nlinarith
  have hd : 0 < 4*(k:ℝ)^2*((q:ℝ)+1)^2-1 := by nlinarith
  positivity

theorem exterior_mode_weight_le (n q : ℕ) (hn : 0 < n) :
    (95/117:ℝ)^(n*(q+1))/(2*(n*(q+1):ℕ)-1) ≤
      (95/117:ℝ)^n/(2*(n:ℝ)-1) := by
  have hN : n ≤ n*(q+1) := by rw [Nat.mul_succ]; omega
  have hnR : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hNR : (n:ℝ) ≤ (n*(q+1):ℕ) := by exact_mod_cast hN
  exact div_le_div₀ (by positivity) (pow_le_pow_of_le_one (by norm_num) (by norm_num) hN)
    (by linarith) (by linarith)

theorem exterior_mode_weighted_series_bound (k n : ℕ) (hk : 0 < k) (hn : 0 < n)
    (m : ℝ) (hm : 0 ≤ m) :
    Summable (fun q : ℕ => (4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      (8*Real.pi*m*(95/117:ℝ)^(n*(q+1))/(2*(n*(q+1):ℕ)-1))) ∧
    (∑' q : ℕ, (4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1)))*
      (8*Real.pi*m*(95/117:ℝ)^(n*(q+1))/(2*(n*(q+1):ℕ)-1))) ≤
      8*Real.pi*m*(2/Real.pi-Real.cos (Real.pi/(2*(k:ℝ)))/
        ((k:ℝ)*Real.sin (Real.pi/(2*(k:ℝ)))))*(95/117:ℝ)^n/(2*(n:ℝ)-1) := by
  let a := fun q : ℕ => 4/(Real.pi*(4*(k:ℝ)^2*((q:ℝ)+1)^2-1))
  let f := fun q : ℕ => a q*(8*Real.pi*m*(95/117:ℝ)^(n*(q+1))/(2*(n*(q+1):ℕ)-1))
  let C := 8*Real.pi*m*(95/117:ℝ)^n/(2*(n:ℝ)-1)
  have ha : ∀ q, 0 ≤ a q := fun q => sampled_cosine_coefficient_nonneg k q hk
  have has := sampledSine_cosine_coefficient_sum k hk
  have hsum := has.summable.mul_right C
  have hf0 : ∀ q, 0 ≤ f q := by
    intro q
    have hN : 1 ≤ (n*(q+1):ℕ) := Nat.mul_pos hn (by omega)
    have hNR : 1 ≤ ((n*(q+1):ℕ):ℝ) := by exact_mod_cast hN
    have hd : 0 < 2*((n*(q+1):ℕ):ℝ)-1 := by linarith
    dsimp [f]
    exact mul_nonneg (ha q) (by positivity)
  have hbound : ∀ q, f q ≤ a q*C := by
    intro q
    apply mul_le_mul_of_nonneg_left _ (ha q)
    have he := mul_le_mul_of_nonneg_left (exterior_mode_weight_le n q hn)
      (by positivity : 0 ≤ 8*Real.pi*m)
    dsimp [C]
    simpa only [mul_div_assoc] using he
  have hf := Summable.of_nonneg_of_le hf0 hbound hsum
  refine ⟨hf,?_⟩
  calc
    _ ≤ ∑' q, a q*C := hf.tsum_le_tsum hbound hsum
    _ = _ := by rw [tsum_mul_right,has.tsum_eq]; dsimp [C]; ring

end EHP
