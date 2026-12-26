import Mathlib

theorem Conjectures.Goldbach.AtgResidueSpikeTransfer : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let l (n : ℕ) := Real.log n
  let pr (x : ℕ) := if x.Prime then l x else 0
  let model (x : ℕ) : ℝ := if Nat.Coprime x 30 then 15/4 else 0
  let err (x : ℕ) := pr x - model x
  let wave (n : ℕ) (f : ℕ → ℝ) (t : ℝ) : ℂ :=
    ∑ x ∈ Finset.Icc 3 (n-3), (f x:ℂ) * Complex.exp (2*Real.pi*Complex.I*x*t)
  let J (n : ℕ) (f g : ℕ → ℝ) (t : ℝ) :=
    (wave n f t * wave n g t * Complex.exp (-2*Real.pi*Complex.I*n*t)).re
  let r₀ (n : ℕ) : ℝ := 1/(6*(n:ℝ))
  let arc (n : ℕ) (f g : ℕ → ℝ) := ∫ t in r₀ n..(1/4:ℝ), J n f g t
  let major (n : ℕ) (t : ℝ) := ∃ q ∈ Finset.Icc 1 (⌊l n ^ 2⌋₊), ∃ b ∈ Finset.range (q+1),
    |q*t - (b:ℝ)| ≤ l n ^ 2 / n
  let minor (n : ℕ) (t : ℝ) := @ite ℝ (major n t) (Classical.propDecidable _) 0 (J n err err t)
  let cutArc (n : ℕ) := ∫ t in r₀ n..(1/4:ℝ), minor n t
  let L (m : ℕ) := max (0:ℝ) (-(cutArc m)/(m:ℝ))
  let H (n : ℕ) := Nat.sqrt n
  exact (Ev fun n => (∑ j ∈ Finset.range (H n), (L (n+2*j))^2) ≤ (H n:ℝ) / l n) → (∃ c : ℝ, 0 < c ∧ Ev fun n => (1/8:ℝ) < L n →
    c * H n ≤ (((Finset.range (H n)).filter fun j => j % 15 = 0 ∧ (1/16:ℝ) ≤ L (n+2*j)).card:ℝ)) →
    Ev fun n => -(1/8:ℝ)*n ≤ cutArc n) := by
  intro Ev l pr model err wave J r₀ arc major minor cutArc L H
  rintro ⟨n₁, hn₁, h1⟩ ⟨c, hc, n₂, hn₂, h2⟩
  refine ⟨max (max n₁ n₂) (Nat.ceil (Real.exp (256 / c)) + 1), ?_, ?_⟩
  · exact le_trans hn₁ (le_trans (le_max_left _ _) (le_max_left _ _))
  · intro n hn heven
    have hge1 : n₁ ≤ n := le_trans (le_max_left _ _) (le_trans (le_max_left _ _) hn)
    have hge2 : n₂ ≤ n := le_trans (le_max_right _ _) (le_trans (le_max_left _ _) hn)
    have hge3 : Nat.ceil (Real.exp (256 / c)) + 1 ≤ n := le_trans (le_max_right _ _) hn
    have h40003 : 40003 ≤ n := le_trans hn₁ hge1
    have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hexp_lt : Real.exp (256 / c) < (n : ℝ) := by
      have hceil : Real.exp (256 / c) ≤ (Nat.ceil (Real.exp (256 / c)) : ℝ) := Nat.le_ceil _
      have hlt : (Nat.ceil (Real.exp (256 / c)) : ℝ) < (n : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (Real.exp (256 / c)) < n)
      linarith
    have hlog_gt : 256 / c < l n := by
      change 256 / c < Real.log (n : ℝ)
      rw [← Real.log_exp (256 / c)]
      exact Real.log_lt_log (Real.exp_pos _) hexp_lt
    have hlog_pos : 0 < l n := lt_trans (by positivity) hlog_gt
    have hinv_lt : 1 / l n < c / 256 := by
      have hmul : 256 < c * l n := by
        have := (div_lt_iff₀ hc).mp hlog_gt
        linarith
      rw [div_lt_div_iff₀ hlog_pos (by norm_num : (0 : ℝ) < 256)]
      linarith
    have hHpos : (0 : ℝ) < (H n : ℝ) := by
      change (0 : ℝ) < (Nat.sqrt n : ℝ)
      exact_mod_cast Nat.sqrt_pos.mpr (by omega : 0 < n)
    by_contra hlt
    have hlt' : cutArc n < -(1 / 8 : ℝ) * (n : ℝ) := lt_of_not_ge hlt
    have hLgt : (1 / 8 : ℝ) < L n := by
      change (1 / 8 : ℝ) < max (0 : ℝ) (-(cutArc n) / (n : ℝ))
      refine lt_max_of_lt_right ?_
      rw [lt_div_iff₀ hnpos]
      linarith
    let S := (Finset.range (H n)).filter fun j => j % 15 = 0 ∧ (1 / 16 : ℝ) ≤ L (n + 2 * j)
    have hcard : c * (H n : ℝ) ≤ (S.card : ℝ) := h2 n hge2 heven hLgt
    have hsum_ge : (c / 256) * (H n : ℝ) ≤ ∑ j ∈ Finset.range (H n), (L (n + 2 * j)) ^ 2 := by
      calc (c / 256) * (H n : ℝ)
          = (1 / 256 : ℝ) * (c * (H n : ℝ)) := by ring
        _ ≤ (1 / 256 : ℝ) * (S.card : ℝ) := by
            exact mul_le_mul_of_nonneg_left hcard (by norm_num)
        _ = ∑ _j ∈ S, ((1 / 16 : ℝ) ^ 2) := by
            simp only [Finset.sum_const, nsmul_eq_mul]
            ring
        _ ≤ ∑ j ∈ S, (L (n + 2 * j)) ^ 2 := by
            refine Finset.sum_le_sum fun j hj => ?_
            have hLj : (1 / 16 : ℝ) ≤ L (n + 2 * j) := (Finset.mem_filter.mp hj).2.2
            nlinarith
        _ ≤ ∑ j ∈ Finset.range (H n), (L (n + 2 * j)) ^ 2 := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) ?_
            intro j _ _
            positivity
    have hsum_le : ∑ j ∈ Finset.range (H n), (L (n + 2 * j)) ^ 2 ≤ (H n : ℝ) / l n := h1 n hge1 heven
    have hcomb : (c / 256) * (H n : ℝ) ≤ (1 / l n) * (H n : ℝ) := by
      have : (H n : ℝ) / l n = (1 / l n) * (H n : ℝ) := by ring
      linarith
    have hle : c / 256 ≤ 1 / l n := le_of_mul_le_mul_right hcomb hHpos
    linarith
