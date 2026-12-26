import Mathlib

theorem Conjectures.Goldbach.RedWeightRemovalGap : (by
  classical
  let Ev (pred : ℕ → Prop) := ∃ n₀ : ℕ, 40003 ≤ n₀ ∧ ∀ n ≥ n₀, Even n → pred n
  let W (n : ℕ) := (Finset.range n).filter fun p => n < 3*p ∧ 3*p < 2*n
  let R (n : ℕ) := (W n).filter fun p => 1 < n-p ∧ n < (n-p).minFac^5
  let P (n : ℕ) := (R n).filter Nat.Prime
  let l (n : ℕ) := Real.log n
  let U (n : ℕ) := n / (3 * l n ^ 2) * ∏ p ∈ n.primeFactors.filter (2 < ·), ((p:ℝ)-1)/(p-2:ℝ)
  let om (m : ℕ) := m.primeFactorsList.length
  let lam (m : ℕ) := (-1:ℝ)^om m
  let ad (m : ℕ) := m.primeFactorsList.countP fun q => decide (m.minFac*q^2 ≤ m)
  let wt (m : ℕ) : ℝ := (2 - (ad m:ℝ))*(1-lam m)
  let A (n : ℕ) := ∑ p ∈ P n, wt (n-p)
  let B (n : ℕ) := ∑ p ∈ P n, l p / l n
  let T (n : ℕ) := (P n).filter fun p => om (n-p) = 3
  let loss (n : ℕ) := ((T n).filter fun p => ad (n-p) = 3).card
  let band (m : ℕ) (n : ℕ) : ℕ :=
    if m.minFac^40 ≤ n^9 then 0 else if m.minFac^4 ≤ n then 1 else 2
  let tri (n j : ℕ) := ((T n).filter fun p => band (n-p) n = j).card
  let cut (n : ℕ) := Nat.sqrt (Nat.sqrt n)
  let v (n x : ℕ) := ∑ d ∈ x.divisors.filter (· ≤ cut n),
    (ArithmeticFunction.moebius d : ℝ) * (l (x/d) - ∑ e ∈ (x/d).divisors.filter (· ≤ cut n), ArithmeticFunction.vonMangoldt e)
  let a (n d : ℕ) := ∑ k ∈ d.divisors.filter (cut n < ·), (ArithmeticFunction.moebius k : ℝ)
  let I₁ (n : ℕ) := ∑ x ∈ R n, v n x * lam (n-x) / l n
  let I₂ (n : ℕ) := ∑ x ∈ R n, ∑ e ∈ x.divisors.filter (cut n < ·),
    a n (x/e) * ArithmeticFunction.vonMangoldt e * lam (n-x) / l n
  let pp (n : ℕ) := ∑ x ∈ (R n).filter (fun x => ¬ x.Prime), ArithmeticFunction.vonMangoldt x
  let pair (n : ℕ) := ((P n).filter fun p => (n-p).Prime).card
  let Y (n : ℕ) := ∑ x ∈ P n, lam (n-x) * (l x/l n)
  let Z (n : ℕ) := ∑ x ∈ (P n).filter (fun x => (n-x).Prime), l x/l n
  let D (n : ℕ) := ∑ x ∈ T n, l x/l n
  let E (n : ℕ) := pp n / l n
  exact Ev fun n => ∀ ε : ℝ, 0 < ε → (1-ε)*l n ≤ l (n/3) → 0 ≤ ((pair n:ℝ) + (T n).card) - (Z n+D n) ∧ ((pair n:ℝ) + (T n).card) - (Z n+D n) ≤ ε*((pair n:ℝ)+(T n).card)) := by
  intro Ev W R P l U om lam ad wt A B T loss band tri cut v a I₁ I₂ pp pair Y Z D E
  refine ⟨40003, le_rfl, ?_⟩
  intro n hn _ ε _ hε
  have hl_pos : 0 < l n := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hterm : ∀ x ∈ P n, 1 - ε ≤ l x / l n ∧ l x / l n ≤ 1 := by
    intro x hx
    have hxW : x ∈ W n := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).1
    have hlt : x < n := Finset.mem_range.mp (Finset.mem_filter.mp hxW).1
    have h3 : n < 3 * x := (Finset.mem_filter.mp hxW).2.1
    have hlo : l (n / 3) ≤ l x :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < n / 3))
        (by exact_mod_cast (by omega : n / 3 ≤ x))
    have hhi : l x ≤ l n :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < x))
        (by exact_mod_cast (by omega : x ≤ n))
    exact ⟨(le_div_iff₀ hl_pos).mpr (hε.trans hlo), (div_le_one hl_pos).mpr hhi⟩
  have hZ_lo : (1 - ε) * (pair n : ℝ) ≤ Z n := by
    calc
      (1 - ε) * (pair n : ℝ) = ∑ _x ∈ (P n).filter (fun x => (n - x).Prime), (1 - ε) := by
        simp [pair]; ring
      _ ≤ Z n := Finset.sum_le_sum fun x hx => (hterm x (Finset.mem_filter.mp hx).1).1
  have hZ_hi : Z n ≤ (pair n : ℝ) := by
    calc
      Z n ≤ ∑ _x ∈ (P n).filter (fun x => (n - x).Prime), (1 : ℝ) :=
        Finset.sum_le_sum fun x hx => (hterm x (Finset.mem_filter.mp hx).1).2
      _ = (pair n : ℝ) := by simp [pair]
  have hD_lo : (1 - ε) * ((T n).card : ℝ) ≤ D n := by
    calc
      (1 - ε) * ((T n).card : ℝ) = ∑ _x ∈ T n, (1 - ε) := by
        simp; ring
      _ ≤ D n := Finset.sum_le_sum fun x hx => (hterm x (Finset.mem_filter.mp hx).1).1
  have hD_hi : D n ≤ ((T n).card : ℝ) := by
    calc
      D n ≤ ∑ _x ∈ T n, (1 : ℝ) :=
        Finset.sum_le_sum fun x hx => (hterm x (Finset.mem_filter.mp hx).1).2
      _ = ((T n).card : ℝ) := by simp
  constructor <;> linarith
