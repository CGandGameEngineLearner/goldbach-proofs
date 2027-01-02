import Mathlib
import Conjectures.EdgePublic.FerroWholePartitionDensityL2.CharlierBase

noncomputable section
open Finset BigOperators Filter Topology
open scoped Classical

namespace FerroWPD

private lemma tendsto_finset_sum_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x => ∑ i ∈ s, f i x) l (nhds (∑ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.sum_insert ha] using h1.add h2

private lemma tendsto_finset_prod_real {ι α : Type*} (s : Finset ι) {f : ι → α → ℝ} {l : Filter α}
    {g : ι → ℝ} (hf : ∀ i ∈ s, Tendsto (f i) l (nhds (g i))) :
    Tendsto (fun x => ∏ i ∈ s, f i x) l (nhds (∏ i ∈ s, g i)) := by
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | @insert a s ha ih =>
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    simpa only [Finset.prod_insert ha] using h1.mul h2

private lemma prod_le_prod_nn_cl {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

private lemma binom_pow_real (x y : ℝ) (n : ℕ) :
    (x + y) ^ n = ∑ r ∈ Finset.range (n + 1), y ^ (n - r) * (n.choose r : ℝ) * x ^ r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Finset.sum_mul]
    have h1 : ∀ r ∈ Finset.range (n + 1),
        y ^ (n - r) * (n.choose r : ℝ) * x ^ r * (x + y) =
          y ^ (n - r) * (n.choose r : ℝ) * x ^ (r + 1) +
          y ^ (n + 1 - r) * (n.choose r : ℝ) * x ^ r := fun r hr => by
      have hle : r ≤ n := by have := Finset.mem_range.mp hr; omega
      rw [show n + 1 - r = (n - r) + 1 by omega, pow_succ, pow_succ]; ring
    rw [Finset.sum_congr rfl h1, Finset.sum_add_distrib]
    rw [Finset.sum_range_succ' (f := fun r => y ^ (n + 1 - r) * (n.choose r : ℝ) * x ^ r) n,
      Finset.sum_range_succ (f := fun r => y ^ (n - r) * (n.choose r : ℝ) * x ^ (r + 1)) n]
    rw [Finset.sum_range_succ' (f := fun r => y ^ (n + 1 - r) * ((n + 1).choose r : ℝ) * x ^ r) (n + 1)]
    rw [Finset.sum_range_succ (f := fun r => y ^ (n + 1 - (r + 1)) * ((n + 1).choose (r + 1) : ℝ) * x ^ (r + 1)) n]
    simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.sub_zero,
      Nat.sub_self, Nat.choose_self, one_mul]
    have hmid : (∑ r ∈ Finset.range n, y ^ (n - r) * (n.choose r : ℝ) * x ^ (r + 1)) +
        (∑ r ∈ Finset.range n, y ^ (n + 1 - (r + 1)) * (n.choose (r + 1) : ℝ) * x ^ (r + 1)) =
        ∑ r ∈ Finset.range n, y ^ (n + 1 - (r + 1)) * ((n + 1).choose (r + 1) : ℝ) * x ^ (r + 1) := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun r _ => ?_
      rw [Nat.add_sub_add_right, Nat.choose_succ_succ, Nat.cast_add]; ring
    linarith

/-- Falling-factorial linearization: `(c)_r * (c)_s = ∑_{k=0}^{r} C(r,k) C(s,k) k! (c)_{r+s-k}` in `ℝ`. -/
lemma descFactorial_mul_eq_sum (c r s : ℕ) :
    (c.descFactorial r : ℝ) * (c.descFactorial s : ℝ) =
      ∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ) * (c.descFactorial (r + s - k) : ℝ) := by
  induction s with
  | zero =>
    simp only [Nat.descFactorial_zero, Nat.cast_one, mul_one, add_zero]
    rw [Finset.sum_eq_single 0]
    · simp
    · intro k _ hk; rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]; simp
    · intro h; simp at h
  | succ s ih =>
    have hstep : ∀ m : ℕ, (c.descFactorial (m + 1) : ℝ) = (c.descFactorial m : ℝ) * ((c : ℝ) - (m : ℝ)) := by
      intro m
      rw [Nat.descFactorial_succ]
      by_cases hmc : m ≤ c
      · rw [Nat.cast_mul, Nat.cast_sub hmc, mul_comm]
      · have hgt : c < m := by omega
        rw [Nat.descFactorial_eq_zero_iff_lt.mpr hgt]; simp
    have hlhs : (c.descFactorial r : ℝ) * (c.descFactorial (s + 1) : ℝ) =
        ((c.descFactorial r : ℝ) * (c.descFactorial s : ℝ)) * ((c : ℝ) - (s : ℝ)) := by
      rw [hstep s]; ring
    rw [hlhs, ih, Finset.sum_mul]
    have hterm : ∀ k ∈ Finset.range (r + 1),
        (r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ) * (c.descFactorial (r + s - k) : ℝ) *
          ((c : ℝ) - (s : ℝ)) =
        (r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ) * (c.descFactorial (r + s + 1 - k) : ℝ) +
        (r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ) * ((r : ℝ) - (k : ℝ)) *
          (c.descFactorial (r + s - k) : ℝ) := by
      intro k hk
      have hkr : k ≤ r := by simp [Finset.mem_range] at hk; omega
      have h1 : r + s + 1 - k = (r + s - k) + 1 := by omega
      rw [h1, hstep (r + s - k)]
      have hsub : ((r + s - k : ℕ) : ℝ) = (r : ℝ) + (s : ℝ) - (k : ℝ) := by
        rw [Nat.cast_sub (by omega), Nat.cast_add]
      rw [hsub]; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
    -- Reindex the second sum by `k' = k + 1`.
    have hshift : ∀ k ∈ Finset.range (r + 1),
        (r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ) * ((r : ℝ) - (k : ℝ)) =
        (r.choose (k + 1) : ℝ) * (s.choose k : ℝ) * ((k + 1).factorial : ℝ) := by
      intro k hk
      have hkr : k ≤ r := by simp [Finset.mem_range] at hk; omega
      have hch : r.choose (k + 1) * (k + 1) = r.choose k * (r - k) := by
        have h := Nat.choose_succ_right_eq r k; linarith
      have hchR : (r.choose (k + 1) : ℝ) * ((k : ℝ) + 1) = (r.choose k : ℝ) * ((r : ℝ) - (k : ℝ)) := by
        have := congrArg (fun n : ℕ => (n : ℝ)) hch
        simpa [Nat.cast_mul, Nat.cast_add, Nat.cast_sub hkr] using this
      rw [Nat.factorial_succ, Nat.cast_mul]; push_cast
      calc (r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ) * ((r : ℝ) - (k : ℝ))
          = ((r.choose k : ℝ) * ((r : ℝ) - (k : ℝ))) * (s.choose k : ℝ) * (k.factorial : ℝ) := by ring
        _ = ((r.choose (k + 1) : ℝ) * ((k : ℝ) + 1)) * (s.choose k : ℝ) * (k.factorial : ℝ) := by rw [← hchR]
        _ = (r.choose (k + 1) : ℝ) * (s.choose k : ℝ) * (((k : ℝ) + 1) * (k.factorial : ℝ)) := by ring
    have h2 : ∑ k ∈ Finset.range (r + 1),
        (r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ) * ((r : ℝ) - (k : ℝ)) *
          (c.descFactorial (r + s - k) : ℝ) =
        ∑ k ∈ Finset.range (r + 1),
          (r.choose k : ℝ) * ((if k = 0 then 0 else s.choose (k - 1) : ℕ) : ℝ) * (k.factorial : ℝ) *
            (c.descFactorial (r + s + 1 - k) : ℝ) := by
      rw [Finset.sum_congr rfl fun k hk => by rw [hshift k hk]]
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]
      simp only [Nat.cast_zero, zero_mul, add_zero]
      rw [Finset.sum_range_succ' (fun k =>
        (r.choose k : ℝ) * ((if k = 0 then 0 else s.choose (k - 1) : ℕ) : ℝ) * (k.factorial : ℝ) *
          (c.descFactorial (r + s + 1 - k) : ℝ)) r]
      simp only [↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, add_zero, Nat.add_eq_zero_iff,
        one_ne_zero, and_false, Nat.add_sub_cancel]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkr : k < r := Finset.mem_range.mp hk
      rw [show r + s + 1 - (k + 1) = r + s - k by omega]
    rw [h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    cases k with
    | zero =>
      simp only [Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul, Nat.factorial_zero,
        Nat.sub_zero, ↓reduceIte, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      rw [show r + (s + 1) = (r + s) + 1 by omega, Nat.descFactorial_succ, Nat.cast_mul]
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
        Nat.choose_succ_succ, Nat.cast_add]
      rw [show r + (s + 1) - (k + 1) = r + s + 1 - (k + 1) by omega]; ring

/-- Concrete falling-factorial linearization coefficients for `charlier1 j _ m₁ * charlier1 j _ m₂`. -/
def charlierPairCoeff (j m₁ m₂ d : ℕ) : ℝ :=
  ∑ r ∈ Finset.range (m₁ + 1), ∑ s ∈ Finset.range (m₂ + 1),
    ∑ k ∈ Finset.range (r + 1),
      if r + s - k = d then
        (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
          ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
          ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ))
      else 0

lemma charlier1_mul_eq_sum (j c m₁ m₂ : ℕ) :
    charlier1 j c m₁ * charlier1 j c m₂ =
      ∑ d ∈ Finset.range (m₁ + m₂ + 1), charlierPairCoeff j m₁ m₂ d * (c.descFactorial d : ℝ) := by
  unfold charlier1 charlierPairCoeff
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  have hrew : ∀ r ∈ Finset.range (m₁ + 1), ∀ s ∈ Finset.range (m₂ + 1),
      (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) * (c.descFactorial r : ℝ) *
        ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ) * (c.descFactorial s : ℝ)) =
      ∑ k ∈ Finset.range (r + 1),
        (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
          ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
          ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) *
          (c.descFactorial (r + s - k) : ℝ) := by
    intro r _ s _
    calc _ = (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
              ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
              ((c.descFactorial r : ℝ) * (c.descFactorial s : ℝ)) := by ring
      _ = _ := by rw [descFactorial_mul_eq_sum c r s, Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
  rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => hrew r hr s hs]
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  calc ∑ r ∈ Finset.range (m₁ + 1), ∑ s ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.range (r + 1),
          (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
            ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
            ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) * (c.descFactorial (r + s - k) : ℝ)
      = ∑ r ∈ Finset.range (m₁ + 1), ∑ s ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.range (r + 1),
          ∑ d ∈ Finset.range (m₁ + m₂ + 1),
            if r + s - k = d then
              (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
                ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
                ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) * (c.descFactorial d : ℝ)
            else 0 := by
          refine Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs =>
            Finset.sum_congr rfl fun k _ => ?_
          have hr' : r ≤ m₁ := by simp [Finset.mem_range] at hr; omega
          have hs' : s ≤ m₂ := by simp [Finset.mem_range] at hs; omega
          have hmem : r + s - k ∈ Finset.range (m₁ + m₂ + 1) := by simp [Finset.mem_range]; omega
          have hite : ∀ d : ℕ, (if r + s - k = d then
              (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
                ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
                ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) * (c.descFactorial d : ℝ)
            else 0) = if r + s - k = d then
              (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
                ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
                ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) * (c.descFactorial (r + s - k) : ℝ)
            else 0 := fun d => by split_ifs with h <;> simp [h]
          simp_rw [hite, Finset.sum_ite_eq, if_pos hmem]
    _ = ∑ r ∈ Finset.range (m₁ + 1), ∑ s ∈ Finset.range (m₂ + 1),
          ∑ d ∈ Finset.range (m₁ + m₂ + 1), ∑ k ∈ Finset.range (r + 1), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ r ∈ Finset.range (m₁ + 1), ∑ d ∈ Finset.range (m₁ + m₂ + 1),
          ∑ s ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.range (r + 1), _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = _ := Finset.sum_comm

/-- Limiting `Ewens(q)` expectation of `charlier1 j C_j m₁ * charlier1 j C_j m₂`. -/
def charlierPairLim (q j m₁ m₂ : ℕ) : ℝ :=
  ∑ d ∈ Finset.range (m₁ + m₂ + 1), charlierPairCoeff j m₁ m₂ d * ((q : ℝ) / (j : ℝ)) ^ d

lemma charlierPairLim_one {j m₁ m₂ : ℕ} (hj : 1 ≤ j) :
    charlierPairLim 1 j m₁ m₂ = if m₁ = m₂ then (m₁.factorial : ℝ) / (j : ℝ) ^ m₁ else 0 := by
  have hj_ne : (j : ℝ) ≠ 0 := by positivity
  unfold charlierPairLim charlierPairCoeff
  simp_rw [Finset.sum_mul, ite_mul, zero_mul]
  conv_lhs =>
    arg 2; ext d; arg 2; ext r; arg 2; ext s; arg 2; ext k
    rw [show (if r + s - k = d then _ else 0) =
      if r + s - k = d then
        (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
          ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
          ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) * ((1 : ℝ) / (j : ℝ)) ^ (r + s - k)
      else 0 by split_ifs with h <;> simp [h]]
  rw [Finset.sum_comm]
  have hcollapse : ∀ r ∈ Finset.range (m₁ + 1),
      ∑ d ∈ Finset.range (m₁ + m₂ + 1), ∑ s ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.range (r + 1),
        (if r + s - k = d then
          (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
            ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
            ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) * ((1 : ℝ) / (j : ℝ)) ^ (r + s - k)
        else 0) =
      ∑ s ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.range (r + 1),
        (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
          ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
          ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) * ((1 : ℝ) / (j : ℝ)) ^ (r + s - k) := by
    intro r hr
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s hs => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hr' : r ≤ m₁ := by simp [Finset.mem_range] at hr; omega
    have hs' : s ≤ m₂ := by simp [Finset.mem_range] at hs; omega
    have hmem : r + s - k ∈ Finset.range (m₁ + m₂ + 1) := by simp [Finset.mem_range]; omega
    rw [Finset.sum_ite_eq]; simp [hmem]
  rw [Finset.sum_congr rfl hcollapse]
  have hpow_fac : ∀ r s k : ℕ, r ≤ m₁ → s ≤ m₂ → k ≤ r → k ≤ s →
      (-1 / (j : ℝ)) ^ (m₁ - r) * (-1 / (j : ℝ)) ^ (m₂ - s) * ((1 : ℝ) / (j : ℝ)) ^ (r + s - k) =
        (-1 : ℝ) ^ (m₁ - r) * (-1 : ℝ) ^ (m₂ - s) * (j : ℝ) ^ k / (j : ℝ) ^ (m₁ + m₂) := by
    intro r s k hr hs hkr hks
    rw [eq_div_iff (pow_ne_zero (m₁ + m₂) hj_ne)]
    rw [div_pow, div_pow, div_pow, one_pow]
    have hexp : (m₁ + m₂ : ℕ) = (m₁ - r) + (m₂ - s) + (r + s - k) + k := by omega
    rw [hexp, pow_add, pow_add, pow_add]
    field_simp [hj_ne]
  have hinner_alt : ∀ (m k : ℕ),
      ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) * (r.choose k : ℝ) =
        if k = m then 1 else 0 := by
    intro m k
    by_cases hkm : k ≤ m
    · have hsum1 : ∑ r ∈ Finset.range (m + 1), (-1 : ℝ) ^ (m - r) * (m.choose r : ℝ) * (r.choose k : ℝ) =
          ∑ t ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ ((m - k) - t) * (m.choose k : ℝ) * ((m - k).choose t : ℝ) := by
        rw [← Nat.Ico_zero_eq_range, ← Finset.sum_subset (Finset.Ico_subset_Ico (Nat.zero_le k) le_rfl)]
        · refine Finset.sum_bij (fun r _ => r - k)
            (fun r hr => by simp only [Finset.mem_Ico] at hr; simp [Finset.mem_range]; omega)
            (fun r₁ hr₁ r₂ hr₂ he => by simp only [Finset.mem_Ico] at hr₁ hr₂; omega)
            (fun t ht => by simp only [Finset.mem_range] at ht; exact ⟨t + k, by simp [Finset.mem_Ico]; omega, by omega⟩)
            (fun r hr => by
              simp only [Finset.mem_Ico] at hr
              have hrm : r ≤ m := by omega
              have hkr : k ≤ r := hr.1
              have hch : m.choose r * r.choose k = m.choose k * (m - k).choose (r - k) :=
                Nat.choose_mul hkr
              have hchR : (m.choose r : ℝ) * (r.choose k : ℝ) = (m.choose k : ℝ) * ((m - k).choose (r - k) : ℝ) := by
                exact_mod_cast hch
              rw [show m - r = (m - k) - (r - k) by omega, mul_assoc, hchR]; ring)
        · intro r hr_in hr; simp only [Finset.mem_Ico] at hr_in hr
          rw [Nat.choose_eq_zero_of_lt (by omega : r < k)]; simp
      rw [hsum1]
      have hfac : ∑ t ∈ Finset.range (m - k + 1), (-1 : ℝ) ^ ((m - k) - t) * (m.choose k : ℝ) * ((m - k).choose t : ℝ) =
          (m.choose k : ℝ) * (1 + (-1 : ℝ)) ^ (m - k) := by
        rw [binom_pow_real, Finset.mul_sum]
        refine Finset.sum_congr rfl fun t _ => by simp; ring
      rw [hfac, add_neg_cancel]
      by_cases he : k = m
      · subst he; simp
      · rw [if_neg he, zero_pow (by omega : m - k ≠ 0), mul_zero]
    · rw [if_neg (by omega)]
      refine Finset.sum_eq_zero fun r hr => ?_
      have : r < k := by simp [Finset.mem_range] at hr; omega
      rw [Nat.choose_eq_zero_of_lt this]; simp
  have hrew : ∑ r ∈ Finset.range (m₁ + 1), ∑ s ∈ Finset.range (m₂ + 1), ∑ k ∈ Finset.range (r + 1),
        (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
          ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
          ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) * ((1 : ℝ) / (j : ℝ)) ^ (r + s - k) =
      ∑ k ∈ Finset.range (m₁ + 1),
        ((k.factorial : ℝ) * (j : ℝ) ^ k / (j : ℝ) ^ (m₁ + m₂)) *
          (∑ r ∈ Finset.range (m₁ + 1), (-1 : ℝ) ^ (m₁ - r) * (m₁.choose r : ℝ) * (r.choose k : ℝ)) *
          (∑ s ∈ Finset.range (m₂ + 1), (-1 : ℝ) ^ (m₂ - s) * (m₂.choose s : ℝ) * (s.choose k : ℝ)) := by
    have hsum_ext : ∀ r ∈ Finset.range (m₁ + 1), ∀ s ∈ Finset.range (m₂ + 1),
        ∑ k ∈ Finset.range (r + 1),
          (-1 / (j : ℝ)) ^ (m₁ - r) * (m₁.choose r : ℝ) *
            ((-1 / (j : ℝ)) ^ (m₂ - s) * (m₂.choose s : ℝ)) *
            ((r.choose k : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) * ((1 : ℝ) / (j : ℝ)) ^ (r + s - k) =
        ∑ k ∈ Finset.range (m₁ + 1),
          ((k.factorial : ℝ) * (j : ℝ) ^ k / (j : ℝ) ^ (m₁ + m₂)) *
            ((-1 : ℝ) ^ (m₁ - r) * (m₁.choose r : ℝ) * (r.choose k : ℝ)) *
            ((-1 : ℝ) ^ (m₂ - s) * (m₂.choose s : ℝ) * (s.choose k : ℝ)) := by
      intro r hr s hs
      have hr' : r ≤ m₁ := by simp [Finset.mem_range] at hr; omega
      have hs' : s ≤ m₂ := by simp [Finset.mem_range] at hs; omega
      rw [← Finset.sum_subset (Finset.range_mono (by omega : r + 1 ≤ m₁ + 1))]
      · refine Finset.sum_congr rfl fun k hk => ?_
        have hkr : k ≤ r := by simp [Finset.mem_range] at hk; omega
        by_cases hks : k ≤ s
        · have hp := hpow_fac r s k hr' hs' hkr hks
          calc _ = ((-1 / (j : ℝ)) ^ (m₁ - r) * (-1 / (j : ℝ)) ^ (m₂ - s) * ((1 : ℝ) / (j : ℝ)) ^ (r + s - k)) *
                  ((m₁.choose r : ℝ) * (r.choose k : ℝ) * (m₂.choose s : ℝ) * (s.choose k : ℝ) * (k.factorial : ℝ)) := by ring
            _ = _ := by rw [hp]; ring
        · rw [Nat.choose_eq_zero_of_lt (by omega : s < k)]; simp
      · intro k _ hk; have : r < k := by simp [Finset.mem_range] at hk; omega
        rw [Nat.choose_eq_zero_of_lt this]; simp
    rw [Finset.sum_congr rfl fun r hr => Finset.sum_congr rfl fun s hs => hsum_ext r hr s hs]
    conv_lhs => arg 2; ext r; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hsw := Finset.sum_comm (s := Finset.range (m₁ + 1)) (t := Finset.range (m₂ + 1))
      (f := fun r s => ((k.factorial : ℝ) * (j : ℝ) ^ k / (j : ℝ) ^ (m₁ + m₂)) *
        ((-1 : ℝ) ^ (m₁ - r) * (m₁.choose r : ℝ) * (r.choose k : ℝ)) *
        ((-1 : ℝ) ^ (m₂ - s) * (m₂.choose s : ℝ) * (s.choose k : ℝ)))
    rw [hsw, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hrew]
  simp_rw [hinner_alt]
  by_cases h12 : m₁ = m₂
  · subst h12; rw [if_pos rfl, Finset.sum_eq_single m₁]
    · simp only [↓reduceIte, mul_one]
      rw [show (j : ℝ) ^ (m₁ + m₁) = (j : ℝ) ^ m₁ * (j : ℝ) ^ m₁ by rw [pow_add]]
      field_simp [hj_ne]
    · intro k _ hk; simp [if_neg hk]
    · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self m₁)) h
  · rw [if_neg h12]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases hk1 : k = m₁
    · subst hk1; simp [if_neg h12]
    · simp [if_neg hk1]

lemma tendsto_ewensE_descFactorial_prod {K q : ℕ} (hq : 1 ≤ q) (a : Fin K → ℕ) :
    Tendsto (fun l : ℕ => ewensE q (fun σ : Equiv.Perm (Torus l) =>
        ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)))
      atTop (nhds (∏ i : Fin K, ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i))) := by
  have hev : ∀ᶠ l : ℕ in atTop,
      ewensE q (fun σ : Equiv.Perm (Torus l) =>
        ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (a i) : ℝ)) =
        ((ewensM q (vol l - wdeg a) : ℝ) / (ewensM q (vol l) : ℝ)) *
          ∏ i : Fin K, ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i) := by
    filter_upwards [Filter.eventually_ge_atTop (wdeg a)] with l hl
    rw [ewens_factorial_moment hq a, card_torus l]
    have hvol : wdeg a ≤ vol l := by
      unfold vol; have : l ≤ l + 3 := by omega
      calc wdeg a ≤ l := hl
        _ ≤ l + 3 := this
        _ ≤ (l + 3) ^ 3 := Nat.le_self_pow (by omega) _
    unfold wdeg at hvol ⊢
    rw [if_pos hvol]
  have hvol_atTop : Tendsto vol atTop atTop :=
    Filter.tendsto_atTop_mono (fun l => by
      unfold vol; exact (Nat.le_add_right l 3).trans (Nat.le_self_pow (by omega) _)) tendsto_id
  refine (tendsto_congr' hev).mpr ?_
  simpa using ((tendsto_ewensM_ratio hq (wdeg a)).comp hvol_atTop).mul tendsto_const_nhds

lemma tendsto_ewensE_charlierK_mul {K q : ℕ} (hq : 1 ≤ q) (a b : Fin K → ℕ) :
    Tendsto (fun l : ℕ => ewensE q (fun σ : Equiv.Perm (Torus l) => charlierK a σ * charlierK b σ))
      atTop (nhds (∏ i : Fin K, charlierPairLim q (i.1 + 1) (a i) (b i))) := by
  have hexp : ∀ (l : ℕ) (σ : Equiv.Perm (Torus l)),
      charlierK a σ * charlierK b σ =
        ∑ d : (i : Fin K) → Fin (a i + b i + 1),
          (∏ i : Fin K, charlierPairCoeff (i.1 + 1) (a i) (b i) (d i).1) *
            ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (d i).1 : ℝ) := fun l σ => by
    unfold charlierK; rw [← Finset.prod_mul_distrib]
    have h1 : ∏ i : Fin K, charlier1 (i.1 + 1) (cycNum σ (i.1 + 1)) (a i) * charlier1 (i.1 + 1) (cycNum σ (i.1 + 1)) (b i) =
        ∏ i : Fin K, ∑ d : Fin (a i + b i + 1),
          charlierPairCoeff (i.1 + 1) (a i) (b i) d.1 * ((cycNum σ (i.1 + 1)).descFactorial d.1 : ℝ) :=
      Finset.prod_congr rfl fun i _ => by
        rw [charlier1_mul_eq_sum (i.1 + 1) (cycNum σ (i.1 + 1)) (a i) (b i)]
        exact (Fin.sum_univ_eq_sum_range (fun d =>
          charlierPairCoeff (i.1 + 1) (a i) (b i) d * ((cycNum σ (i.1 + 1)).descFactorial d : ℝ)) (a i + b i + 1)).symm
    rw [h1, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun d _ => Finset.prod_mul_distrib
  have hlin : ∀ l : ℕ, ewensE q (fun σ : Equiv.Perm (Torus l) => charlierK a σ * charlierK b σ) =
      ∑ d : (i : Fin K) → Fin (a i + b i + 1),
        (∏ i : Fin K, charlierPairCoeff (i.1 + 1) (a i) (b i) (d i).1) *
          ewensE q (fun σ : Equiv.Perm (Torus l) => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (d i).1 : ℝ)) := by
    intro l; unfold ewensE
    simp_rw [hexp l, Finset.mul_sum, mul_left_comm (ewensWt q _)]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun d _ => by rw [← Finset.mul_sum, mul_div_assoc]
  refine (tendsto_congr hlin).mpr ?_
  have hlim_eq : ∏ i : Fin K, charlierPairLim q (i.1 + 1) (a i) (b i) =
      ∑ d : (i : Fin K) → Fin (a i + b i + 1),
        (∏ i : Fin K, charlierPairCoeff (i.1 + 1) (a i) (b i) (d i).1) *
          ∏ i : Fin K, ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ (d i).1 := by
    unfold charlierPairLim
    have h1 : ∏ i : Fin K, ∑ d ∈ Finset.range (a i + b i + 1),
        charlierPairCoeff (i.1 + 1) (a i) (b i) d * ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ d =
        ∏ i : Fin K, ∑ d : Fin (a i + b i + 1),
          charlierPairCoeff (i.1 + 1) (a i) (b i) d.1 * ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ d.1 :=
      Finset.prod_congr rfl fun i _ =>
        (Fin.sum_univ_eq_sum_range (fun d =>
          charlierPairCoeff (i.1 + 1) (a i) (b i) d * ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ d) (a i + b i + 1)).symm
    rw [h1, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun d _ => Finset.prod_mul_distrib
  rw [hlim_eq]
  exact tendsto_finset_sum_real _ fun d _ =>
    tendsto_const_nhds.mul (tendsto_ewensE_descFactorial_prod hq (fun i => (d i).1))

lemma tendsto_ewensE_charlierK_mul_one {K : ℕ} (a b : Fin K → ℕ) :
    Tendsto (fun l : ℕ => ewensE 1 (fun σ : Equiv.Perm (Torus l) => charlierK a σ * charlierK b σ))
      atTop (nhds (if a = b then ∏ i : Fin K, ((a i).factorial : ℝ) / ((i.1 + 1 : ℕ) : ℝ) ^ (a i) else 0)) := by
  have h := tendsto_ewensE_charlierK_mul (q := 1) le_rfl a b
  have hlim : ∏ i : Fin K, charlierPairLim 1 (i.1 + 1) (a i) (b i) =
      if a = b then ∏ i : Fin K, ((a i).factorial : ℝ) / ((i.1 + 1 : ℕ) : ℝ) ^ (a i) else 0 := by
    simp_rw [charlierPairLim_one (Nat.succ_pos _)]
    by_cases hab : a = b
    · subst hab; simp
    · rw [if_neg hab]
      have ⟨i, hi⟩ : ∃ i : Fin K, a i ≠ b i := by
        by_contra h; push Not at h; exact hab (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
  rwa [hlim] at h

lemma tendsto_ewensE_charlierK {K q : ℕ} (hq : 1 ≤ q) (a : Fin K → ℕ) :
    Tendsto (fun l : ℕ => ewensE q (fun σ : Equiv.Perm (Torus l) => charlierK a σ))
      atTop (nhds (∏ i : Fin K, (((q : ℝ) - 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i))) := by
  have hexp : ∀ (l : ℕ) (σ : Equiv.Perm (Torus l)),
      charlierK a σ = ∑ r : (i : Fin K) → Fin (a i + 1),
        (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) *
          ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (r i).1 : ℝ) := fun l σ => by
    unfold charlierK charlier1
    have h1 : ∏ i : Fin K, ∑ r ∈ Finset.range (a i + 1),
        (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r) * ((a i).choose r : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r : ℝ) =
        ∏ i : Fin K, ∑ r : Fin (a i + 1),
          (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r.1) * ((a i).choose r.1 : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r.1 : ℝ) :=
      Finset.prod_congr rfl fun i _ =>
        (Fin.sum_univ_eq_sum_range (fun r =>
          (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r) * ((a i).choose r : ℝ) * ((cycNum σ (i.1 + 1)).descFactorial r : ℝ)) (a i + 1)).symm
    rw [h1, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
  have hlin : ∀ l : ℕ, ewensE q (fun σ : Equiv.Perm (Torus l) => charlierK a σ) =
      ∑ r : (i : Fin K) → Fin (a i + 1),
        (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) *
          ewensE q (fun σ : Equiv.Perm (Torus l) => ∏ i : Fin K, ((cycNum σ (i.1 + 1)).descFactorial (r i).1 : ℝ)) := by
    intro l; unfold ewensE
    simp_rw [hexp l, Finset.mul_sum, mul_left_comm (ewensWt q _)]
    rw [Finset.sum_comm, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum, mul_div_assoc]
  refine (tendsto_congr hlin).mpr ?_
  have hlim_eq : ∏ i : Fin K, (((q : ℝ) - 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i) =
      ∑ r : (i : Fin K) → Fin (a i + 1),
        (∏ i : Fin K, (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - (r i).1) * ((a i).choose (r i).1 : ℝ)) *
          ∏ i : Fin K, ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ (r i).1 := by
    have hbin : ∀ i : Fin K, (((q : ℝ) - 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i) =
        ∑ r : Fin (a i + 1),
          (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r.1) * ((a i).choose r.1 : ℝ) * ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ r.1 := fun i => by
      rw [show ((q : ℝ) - 1) / ((i.1 + 1 : ℕ) : ℝ) = (q : ℝ) / ((i.1 + 1 : ℕ) : ℝ) + (-1 / ((i.1 + 1 : ℕ) : ℝ)) by ring,
        binom_pow_real]
      exact (Fin.sum_univ_eq_sum_range (fun r =>
        (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r) * ((a i).choose r : ℝ) * ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ r) (a i + 1)).symm
    have h1 : ∏ i : Fin K, (((q : ℝ) - 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i) =
        ∏ i : Fin K, ∑ r : Fin (a i + 1),
          (-1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i - r.1) * ((a i).choose r.1 : ℝ) * ((q : ℝ) / ((i.1 + 1 : ℕ) : ℝ)) ^ r.1 :=
      Finset.prod_congr rfl fun i _ => hbin i
    rw [h1, Fintype.prod_sum]
    exact Finset.sum_congr rfl fun r _ => Finset.prod_mul_distrib
  rw [hlim_eq]
  exact tendsto_finset_sum_real _ fun r _ =>
    tendsto_const_nhds.mul (tendsto_ewensE_descFactorial_prod hq (fun i => (r i).1))

lemma ewensE_G1_sub_charlierTrunc_unif {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    ∀ ε > 0, ∃ K₀ : ℕ, ∀ K ≥ K₀, ∀ l : ℕ, K ≤ vol l →
      ewensE q (fun σ : Equiv.Perm (Torus l) => (G1 t σ - charlierTrunc t K σ) ^ 2) ≤ ε := by
  intro ε hε
  let w : ℕ → ℝ := fun j => htTheta t (j + 1) - 1
  let u4 : ℕ → ℝ := fun j => (1 + w j) ^ 4 - 1
  have hw_nn : ∀ j, 0 ≤ w j := fun j => by
    obtain ⟨_, _, hC⟩ := htTheta_sub_one_exp_bound ht; exact (hC (j + 1) (Nat.succ_pos _)).1.le
  have hu4_nn : ∀ j, 0 ≤ u4 j := fun j => by
    dsimp [u4]; exact sub_nonneg.mpr (one_le_pow₀ (by linarith [hw_nn j]))
  have hA_sum : Summable (fun j : ℕ => w j / ((j : ℝ) + 1)) := htTheta_summable_div ht
  have hu4_sum : Summable (fun j : ℕ => (q : ℝ) * u4 j / ((j : ℝ) + 1)) := by
    obtain ⟨C, _, hC⟩ := htTheta_sub_one_exp_bound ht
    have hs0 := htTheta_summable_bound ht (η := 0) (by positivity)
    have hbd : ∀ j, w j ≤ C := fun j =>
      (hC (j + 1) (Nat.succ_pos _)).2.trans (mul_le_of_le_one_right (by positivity)
        (Real.exp_le_one_iff.mpr (by
          have hp : 0 ≤ 2 * Real.pi ^ 2 * t * ((j + 1 : ℕ) : ℝ) := by positivity
          linarith)))
    refine Summable.of_nonneg_of_le (fun j => by have := hu4_nn j; positivity) (fun j => ?_)
      (hs0.mul_left ((q : ℝ) * (4 + 6 * C + 4 * C ^ 2 + C ^ 3)))
    have h0 := hw_nn j; have h1 := hbd j
    have hpoly : u4 j ≤ (4 + 6 * C + 4 * C ^ 2 + C ^ 3) * w j := by
      dsimp [u4]; rw [show (1 + w j) ^ 4 - 1 = w j * (4 + 6 * w j + 4 * (w j) ^ 2 + (w j) ^ 3) by ring]
      have hsq : (w j) ^ 2 ≤ C ^ 2 := pow_le_pow_left₀ h0 h1 2
      have hcu : (w j) ^ 3 ≤ C ^ 3 := pow_le_pow_left₀ h0 h1 3
      calc w j * (4 + 6 * w j + 4 * (w j) ^ 2 + (w j) ^ 3)
          ≤ w j * (4 + 6 * C + 4 * C ^ 2 + C ^ 3) := mul_le_mul_of_nonneg_left (by linarith) h0
        _ = (4 + 6 * C + 4 * C ^ 2 + C ^ 3) * w j := mul_comm _ _
    calc (q : ℝ) * u4 j / ((j : ℝ) + 1)
        ≤ (q : ℝ) * u4 j := div_le_self (by have := hu4_nn j; positivity) (by linarith [show (0 : ℝ) ≤ j by positivity])
      _ ≤ (q : ℝ) * ((4 + 6 * C + 4 * C ^ 2 + C ^ 3) * w j) := mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = (q : ℝ) * (4 + 6 * C + 4 * C ^ 2 + C ^ 3) * (Real.exp (0 * ((j + 1 : ℕ) : ℝ)) * (htTheta t (j + 1) - 1)) := by
          simp only [zero_mul, Real.exp_zero, one_mul]; dsimp [w]; ring
  let η := Real.pi ^ 2 * t
  have hη_pos : 0 < η := by positivity
  have hη_lt : η < 2 * Real.pi ^ 2 * t := by dsimp [η]; linarith [show 0 < Real.pi ^ 2 * t by positivity]
  let v : ℕ → ℝ := fun j => Real.exp (η * ((j + 1 : ℕ) : ℝ)) * w j
  have hv_sum : Summable v := htTheta_summable_bound ht hη_lt
  have hv_nn : ∀ j, 0 ≤ v j := fun j => mul_nonneg (Real.exp_pos _).le (hw_nn j)
  have hv_sq_sum : Summable (fun j => (v j) ^ 2) :=
    Summable.of_nonneg_of_le (fun _ => sq_nonneg _)
      (fun j => by nlinarith [hv_sum.le_tsum j fun _ _ => hv_nn _, hv_nn j])
      (hv_sum.mul_left (∑' m, v m))
  let C1 := Real.exp (2 * (∑' j, v j) + (q : ℝ) * (2 * (∑' j, v j) + ∑' j, (v j) ^ 2))
  let M4 := Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 j / ((j : ℝ) + 1)))
  have hM4_pos : 0 < M4 := Real.sqrt_pos.mpr (Real.exp_pos _)
  have htail1 : Tendsto (fun K : ℕ => ∑' j : ℕ, w (K + j) / (((K + j : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
    (tendsto_sum_nat_add (fun j : ℕ => w j / ((j : ℝ) + 1))).congr fun K =>
      tsum_congr fun j => by push_cast; ring_nf
  have htail2 : Tendsto (fun K : ℕ => ∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) atTop (nhds 0) :=
    (tendsto_sum_nat_add (fun j : ℕ => (q : ℝ) * u4 j / ((j : ℝ) + 1))).congr fun K =>
      tsum_congr fun j => by push_cast; ring_nf
  have ht_cut : Tendsto (fun K : ℕ => 2 * M4 *
      (Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) - 1) +
        (1 - Real.exp (-(∑' j : ℕ, w (K + j) / (((K + j : ℕ) : ℝ) + 1)))))) atTop (nhds 0) := by
    have h1 : Tendsto (fun K : ℕ => Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) - 1)) atTop (nhds 0) := by
      have he0 : Tendsto (fun K : ℕ => Real.exp (∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1))) atTop (nhds 1) := by
        have := (Real.continuous_exp.tendsto 0).comp htail2
        rwa [Real.exp_zero] at this
      have he : Tendsto (fun K : ℕ => Real.exp (∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) - 1) atTop (nhds 0) := by
        have := he0.sub (tendsto_const_nhds (x := (1 : ℝ)))
        rwa [sub_self] at this
      have hs := (Real.continuous_sqrt.tendsto 0).comp he
      rwa [Real.sqrt_zero] at hs
    have h2 : Tendsto (fun K : ℕ => 1 - Real.exp (-(∑' j : ℕ, w (K + j) / (((K + j : ℕ) : ℝ) + 1)))) atTop (nhds 0) := by
      have hn : Tendsto (fun K : ℕ => -(∑' j : ℕ, w (K + j) / (((K + j : ℕ) : ℝ) + 1))) atTop (nhds 0) := by
        have := htail1.neg; rwa [neg_zero] at this
      have he : Tendsto (fun K : ℕ => Real.exp (-(∑' j : ℕ, w (K + j) / (((K + j : ℕ) : ℝ) + 1)))) atTop (nhds 1) := by
        have := (Real.continuous_exp.tendsto 0).comp hn; rwa [Real.exp_zero] at this
      have hs := (tendsto_const_nhds (x := (1 : ℝ))).sub he
      rwa [sub_self] at hs
    have h12 := (tendsto_const_nhds (x := 2 * M4)).mul (h1.add h2)
    rwa [add_zero, mul_zero] at h12
  have ht_rk : Tendsto (fun K : ℕ => C1 * Real.exp (-2 * η * (K : ℝ))) atTop (nhds 0) := by
    have hlin : Tendsto (fun K : ℕ => -2 * η * (K : ℝ)) atTop atBot :=
      Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.mul (Real.tendsto_exp_atBot.comp hlin)
  have hev1 : ∀ᶠ K : ℕ in atTop, 2 * M4 *
      (Real.sqrt (Real.exp (∑' j : ℕ, (q : ℝ) * u4 (K + j) / (((K + j : ℕ) : ℝ) + 1)) - 1) +
        (1 - Real.exp (-(∑' j : ℕ, w (K + j) / (((K + j : ℕ) : ℝ) + 1))))) ≤ ε / 4 :=
    (ht_cut.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).mono fun _ h => h.le
  have hev2 : ∀ᶠ K : ℕ in atTop, C1 * Real.exp (-2 * η * (K : ℝ)) ≤ ε / 4 :=
    (ht_rk.eventually (gt_mem_nhds (by linarith : (0 : ℝ) < ε / 4))).mono fun _ h => h.le
  obtain ⟨K₀, hK₀⟩ := Filter.eventually_atTop.mp (hev1.and hev2)
  refine ⟨K₀, fun K hK l hl => ?_⟩
  have ⟨hbd1, hbd2⟩ := hK₀ K hK
  have hwt_nn : ∀ σ : Equiv.Perm (Torus l), 0 ≤ ewensWt q σ := fun σ => by rw [ewensWt_eq_pow hq]; positivity
  have hsum_pos : 0 < ∑ σ : Equiv.Perm (Torus l), ewensWt q σ := by
    rw [sum_ewensWt_eq hq]; exact mul_pos (by positivity) (by exact_mod_cast ewensM_pos hq _)
  have htri : ewensE q (fun σ : Equiv.Perm (Torus l) => (G1 t σ - charlierTrunc t K σ) ^ 2) ≤
      2 * ewensE q (fun σ : Equiv.Perm (Torus l) => (G1 t σ - G1Cut t K σ) ^ 2) +
        2 * ewensE q (fun σ : Equiv.Perm (Torus l) => (G1Cut t K σ - charlierTrunc t K σ) ^ 2) := by
    unfold ewensE
    have hpt : ∀ σ : Equiv.Perm (Torus l), (G1 t σ - charlierTrunc t K σ) ^ 2 ≤
        2 * (G1 t σ - G1Cut t K σ) ^ 2 + 2 * (G1Cut t K σ - charlierTrunc t K σ) ^ 2 := fun σ => by
      nlinarith [sq_nonneg ((G1 t σ - G1Cut t K σ) - (G1Cut t K σ - charlierTrunc t K σ))]
    calc (∑ σ, ewensWt q σ * (G1 t σ - charlierTrunc t K σ) ^ 2) / ∑ σ, ewensWt q σ
        ≤ (∑ σ, ewensWt q σ * (2 * (G1 t σ - G1Cut t K σ) ^ 2 + 2 * (G1Cut t K σ - charlierTrunc t K σ) ^ 2)) / ∑ σ, ewensWt q σ :=
          div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hwt_nn σ)) hsum_pos.le
      _ = _ := by
          simp_rw [mul_add, Finset.sum_add_distrib, add_div, mul_left_comm (ewensWt q _), ← Finset.mul_sum, mul_div_assoc]
  have hb1 : ewensE q (fun σ : Equiv.Perm (Torus l) => (G1 t σ - G1Cut t K σ) ^ 2) ≤ ε / 4 :=
    (ewensE_G1_sub_G1Cut_sq_unif (X := Torus l) hq ht (by rwa [card_torus])).trans hbd1
  have hb2 : ewensE q (fun σ : Equiv.Perm (Torus l) => (G1Cut t K σ - charlierTrunc t K σ) ^ 2) ≤ ε / 4 := by
    -- Reuse the exact proof constant `C1, η` directly via `abs_G1Cut_sub_charlierTrunc_le`.
    have hpt : ∀ σ : Equiv.Perm (Torus l),
        (G1Cut t K σ - charlierTrunc t K σ) ^ 2 ≤
          Real.exp (-2 * η * (K : ℝ)) * Real.exp (2 * ∑ i : Fin K, v i.1 / ((i.1 + 1 : ℕ) : ℝ)) *
            ∏ i : Fin K, (1 + (2 * v i.1 + (v i.1) ^ 2)) ^ (cycNum σ (i.1 + 1)) := fun σ => by
      have hb := abs_G1Cut_sub_charlierTrunc_le ht hη_pos K σ
      calc (G1Cut t K σ - charlierTrunc t K σ) ^ 2 = |G1Cut t K σ - charlierTrunc t K σ| ^ 2 := (sq_abs _).symm
        _ ≤ _ := pow_le_pow_left₀ (abs_nonneg _) hb 2
        _ = _ := by
            rw [mul_pow, ← Real.exp_nat_mul, Finset.prod_mul_distrib, mul_pow,
              ← Real.exp_sum, ← Real.exp_nat_mul, ← Finset.prod_pow, ← mul_assoc]
            refine congrArg₂ (· * ·) ?_ (Finset.prod_congr rfl fun i _ => ?_)
            · refine congrArg₂ (· * ·) (congrArg Real.exp (by push_cast; ring))
                (congrArg Real.exp (by
                  push_cast
                  exact congrArg (2 * ·) (Finset.sum_congr rfl fun i _ => by
                    dsimp [v, w]; push_cast; rfl)))
            · rw [← pow_mul, mul_comm _ 2, pow_mul]; congr 1; dsimp [v, w]; ring
    have hmono : ewensE q (fun σ : Equiv.Perm (Torus l) => (G1Cut t K σ - charlierTrunc t K σ) ^ 2) ≤
        Real.exp (-2 * η * (K : ℝ)) * Real.exp (2 * ∑ i : Fin K, v i.1 / ((i.1 + 1 : ℕ) : ℝ)) *
          ewensE q (fun σ : Equiv.Perm (Torus l) => ∏ i : Fin K, (1 + (2 * v i.1 + (v i.1) ^ 2)) ^ (cycNum σ (i.1 + 1))) := by
      unfold ewensE
      calc (∑ σ, ewensWt q σ * (G1Cut t K σ - charlierTrunc t K σ) ^ 2) / ∑ σ, ewensWt q σ
          ≤ (∑ σ, ewensWt q σ * (Real.exp (-2 * η * (K : ℝ)) * Real.exp (2 * ∑ i : Fin K, v i.1 / ((i.1 + 1 : ℕ) : ℝ)) *
              ∏ i : Fin K, (1 + (2 * v i.1 + (v i.1) ^ 2)) ^ (cycNum σ (i.1 + 1)))) / ∑ σ, ewensWt q σ :=
            div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ => mul_le_mul_of_nonneg_left (hpt σ) (hwt_nn σ)) hsum_pos.le
        _ = _ := by simp_rw [mul_left_comm (ewensWt q _), ← Finset.mul_sum]; rw [mul_div_assoc]
    have heg := ewens_prod_pow_le_exp (X := Torus l) hq (u := fun i : Fin K => 2 * v i.1 + (v i.1) ^ 2)
      (fun i => by have := hv_nn i.1; positivity)
    have hsum_le : 2 * (∑ i : Fin K, v i.1 / ((i.1 + 1 : ℕ) : ℝ)) +
        ∑ i : Fin K, (q : ℝ) * (2 * v i.1 + (v i.1) ^ 2) / ((i.1 + 1 : ℕ) : ℝ) ≤
        2 * (∑' j, v j) + (q : ℝ) * (2 * (∑' j, v j) + ∑' j, (v j) ^ 2) := by
      have h1 : ∑ i : Fin K, v i.1 / ((i.1 + 1 : ℕ) : ℝ) ≤ ∑' j, v j :=
        (Finset.sum_le_sum fun i _ => div_le_self (hv_nn i.1) (by exact_mod_cast Nat.succ_pos i.1)).trans
          ((Fin.sum_univ_eq_sum_range v K).symm ▸ hv_sum.sum_le_tsum (Finset.range K) fun _ _ => hv_nn _)
      have h2 : ∑ i : Fin K, (v i.1) ^ 2 / ((i.1 + 1 : ℕ) : ℝ) ≤ ∑' j, (v j) ^ 2 :=
        (Finset.sum_le_sum fun i _ => div_le_self (sq_nonneg _) (by exact_mod_cast Nat.succ_pos i.1)).trans
          ((Fin.sum_univ_eq_sum_range (fun j => (v j) ^ 2) K).symm ▸ hv_sq_sum.sum_le_tsum (Finset.range K) fun _ _ => sq_nonneg _)
      have heq : ∑ i : Fin K, (q : ℝ) * (2 * v i.1 + (v i.1) ^ 2) / ((i.1 + 1 : ℕ) : ℝ) =
          (q : ℝ) * (2 * ∑ i : Fin K, v i.1 / ((i.1 + 1 : ℕ) : ℝ) + ∑ i : Fin K, (v i.1) ^ 2 / ((i.1 + 1 : ℕ) : ℝ)) := by
        rw [Finset.mul_sum (s := Finset.univ) (a := (2 : ℝ)), ← Finset.sum_add_distrib, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [heq]; nlinarith [show (0 : ℝ) ≤ q by positivity]
    refine (hmono.trans (mul_le_mul_of_nonneg_left heg (by positivity))).trans ?_
    calc Real.exp (-2 * η * (K : ℝ)) * Real.exp (2 * ∑ i : Fin K, v i.1 / ((i.1 + 1 : ℕ) : ℝ)) *
            Real.exp (∑ i : Fin K, (q : ℝ) * (2 * v i.1 + (v i.1) ^ 2) / ((i.1 + 1 : ℕ) : ℝ))
        = Real.exp (2 * ∑ i : Fin K, v i.1 / ((i.1 + 1 : ℕ) : ℝ) +
            ∑ i : Fin K, (q : ℝ) * (2 * v i.1 + (v i.1) ^ 2) / ((i.1 + 1 : ℕ) : ℝ)) *
            Real.exp (-2 * η * (K : ℝ)) := by rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
      _ ≤ C1 * Real.exp (-2 * η * (K : ℝ)) :=
            mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr hsum_le) (Real.exp_pos _).le
      _ ≤ ε / 4 := hbd2
  linarith

private lemma charlierTrunc_lower_bound {α : ℕ → ℝ} (hα_nn : ∀ j, 0 ≤ α j) (M K : ℕ)
    (hK : M * M * M + M ≤ K) :
    ∏ j ∈ Finset.range M, ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ) ≤
      ∑ a ∈ (Finset.univ : Finset (Fin K → Fin (K + 1))).filter
          (fun a => wdeg (fun i => (a i).1) ≤ K),
        ∏ i : Fin K, (α i.1) ^ (a i).1 / ((a i).1.factorial : ℝ) := by
  rw [← Fin.prod_univ_eq_prod_range (fun j => ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ)) M]
  have hfin : ∏ j : Fin M, ∑ m ∈ Finset.range (M + 1), (α j.1) ^ m / (m.factorial : ℝ) =
      ∏ j : Fin M, ∑ m : Fin (M + 1), (α j.1) ^ m.1 / (m.1.factorial : ℝ) :=
    Finset.prod_congr rfl fun j _ =>
      (Fin.sum_univ_eq_sum_range (fun m => (α j.1) ^ m / (m.factorial : ℝ)) (M + 1)).symm
  rw [hfin, Fintype.prod_sum (fun (j : Fin M) (m : Fin (M + 1)) => (α j.1) ^ m.1 / (m.1.factorial : ℝ))]
  let emb (b : Fin M → Fin (M + 1)) : Fin K → Fin (K + 1) := fun i =>
    if h : i.1 < M then ⟨(b ⟨i.1, h⟩).1, by have := (b ⟨i.1, h⟩).2; nlinarith⟩ else ⟨0, Nat.succ_pos K⟩
  let S_K := (Finset.univ : Finset (Fin K → Fin (K + 1))).filter (fun a => wdeg (fun i => (a i).1) ≤ K)
  have hmem : ∀ b : Fin M → Fin (M + 1), emb b ∈ S_K := fun b => by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold wdeg
    have hle1 : ∑ i : Fin K, (i.1 + 1) * (emb b i).1 ≤ ∑ i : Fin K, (if i.1 < M then M * M else 0) :=
      Finset.sum_le_sum fun i _ => by
        dsimp [emb]; split_ifs with h
        · have hb : (b ⟨i.1, h⟩).1 ≤ M := by have := (b ⟨i.1, h⟩).2; omega
          nlinarith
        · simp
    have hle2 : ∑ i : Fin K, (if i.1 < M then M * M else 0) = M * (M * M) := by
      rw [← Finset.sum_filter]
      have hcard : (Finset.univ.filter fun i : Fin K => i.1 < M).card = M := by
        have : (Finset.univ.filter fun i : Fin K => i.1 < M).card = (Finset.univ : Finset (Fin M)).card :=
          Finset.card_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := M)) h))
            (fun j _ => ⟨⟨j.1, by have := j.2; nlinarith⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
        simpa using this
      rw [Finset.sum_const, hcard, smul_eq_mul]
    nlinarith
  have hinj : Function.Injective emb := fun b₁ b₂ he => funext fun j => Fin.ext (by
    have h := congrArg Fin.val (congrFun he ⟨j.1, by have := j.2; nlinarith⟩)
    simpa [emb, j.2] using h)
  have hval : ∀ b : Fin M → Fin (M + 1),
      ∏ i : Fin K, (α i.1) ^ (emb b i).1 / ((emb b i).1.factorial : ℝ) =
      ∏ j : Fin M, (α j.1) ^ (b j).1 / ((b j).1.factorial : ℝ) := fun b => by
    rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin K => i.1 < M)]
    have hone : ∏ i ∈ Finset.univ.filter (fun i : Fin K => ¬ i.1 < M),
        (α i.1) ^ (emb b i).1 / ((emb b i).1.factorial : ℝ) = 1 :=
      Finset.prod_eq_one fun i hi => by simp [emb, (Finset.mem_filter.mp hi).2]
    rw [hone, mul_one]
    exact Finset.prod_bij (fun i hi => ⟨i.1, (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => Fin.ext (congrArg (Fin.val (n := M)) h))
      (fun j _ => ⟨⟨j.1, by have := j.2; nlinarith⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, rfl⟩)
      (fun i hi => by simp [emb, (Finset.mem_filter.mp hi).2])
  calc ∑ b : Fin M → Fin (M + 1), ∏ j : Fin M, (α j.1) ^ (b j).1 / ((b j).1.factorial : ℝ)
      = ∑ a ∈ Finset.univ.image emb, ∏ i : Fin K, (α i.1) ^ (a i).1 / ((a i).1.factorial : ℝ) := by
        rw [Finset.sum_image (fun _ _ _ _ h => hinj h)]
        exact Finset.sum_congr rfl fun b _ => (hval b).symm
    _ ≤ ∑ a ∈ S_K, ∏ i : Fin K, (α i.1) ^ (a i).1 / ((a i).1.factorial : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun a ha => by obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp ha; exact hmem b)
          (fun a _ _ => Finset.prod_nonneg fun i _ => div_nonneg (pow_nonneg (hα_nn _) _) (by positivity))

private lemma tendsto_charlierTrunc_exp {α : ℕ → ℝ} (hα_nn : ∀ j, 0 ≤ α j) (hα_sum : Summable α) :
    Tendsto (fun K : ℕ =>
      ∑ a ∈ (Finset.univ : Finset (Fin K → Fin (K + 1))).filter
          (fun a => wdeg (fun i => (a i).1) ≤ K),
        ∏ i : Fin K, (α i.1) ^ (a i).1 / ((a i).1.factorial : ℝ))
      atTop (nhds (Real.exp (∑' j : ℕ, α j))) := by
  have hsum_K : ∀ K : ℕ,
      ∑ a ∈ (Finset.univ : Finset (Fin K → Fin (K + 1))).filter
          (fun a => wdeg (fun i => (a i).1) ≤ K),
        ∏ i : Fin K, (α i.1) ^ (a i).1 / ((a i).1.factorial : ℝ) ≤
      Real.exp (∑' j : ℕ, α j) := fun K => by
    calc _ ≤ ∑ a ∈ (Finset.univ : Finset (Fin K → Fin (K + 1))), ∏ i : Fin K, (α i.1) ^ (a i).1 / ((a i).1.factorial : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
              fun a _ _ => Finset.prod_nonneg fun i _ => div_nonneg (pow_nonneg (hα_nn _) _) (by positivity)
      _ = ∏ i : Fin K, ∑ m : Fin (K + 1), (α i.1) ^ m.1 / (m.1.factorial : ℝ) :=
            (Fintype.prod_sum (fun (i : Fin K) (m : Fin (K + 1)) => (α i.1) ^ m.1 / (m.1.factorial : ℝ))).symm
      _ ≤ ∏ i : Fin K, Real.exp (α i.1) :=
            prod_le_prod_nn_cl Finset.univ
              (fun i _ => Finset.sum_nonneg fun m _ => div_nonneg (pow_nonneg (hα_nn _) _) (by positivity))
              fun i _ => by
                rw [Fin.sum_univ_eq_sum_range (fun m => (α i.1) ^ m / (m.factorial : ℝ)) (K + 1)]
                exact Real.sum_le_exp_of_nonneg (hα_nn _) (K + 1)
      _ = Real.exp (∑ j ∈ Finset.range K, α j) := by rw [← Real.exp_sum, Fin.sum_univ_eq_sum_range α K]
      _ ≤ Real.exp (∑' j : ℕ, α j) := Real.exp_le_exp.mpr (hα_sum.sum_le_tsum _ fun _ _ => hα_nn _)
  have h1 : ∀ M : ℕ, ∏ j ∈ Finset.range M, ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ) ≤
      Real.exp (∑' j : ℕ, α j) := fun M => by
    calc ∏ j ∈ Finset.range M, ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ)
        ≤ ∏ j ∈ Finset.range M, Real.exp (α j) :=
          prod_le_prod_nn_cl (Finset.range M)
            (fun j _ => Finset.sum_nonneg fun m _ => div_nonneg (pow_nonneg (hα_nn j) m) (Nat.cast_nonneg _))
            (fun j _ => Real.sum_le_exp_of_nonneg (hα_nn j) (M + 1))
      _ = Real.exp (∑ j ∈ Finset.range M, α j) := (Real.exp_sum (Finset.range M) α).symm
      _ ≤ Real.exp (∑' j : ℕ, α j) := Real.exp_le_exp.mpr (hα_sum.sum_le_tsum _ fun j _ => hα_nn j)
  have hexp_lim : Tendsto (fun M : ℕ => ∏ j ∈ Finset.range M, ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ))
      atTop (nhds (Real.exp (∑' j : ℕ, α j))) := by
    have h2 : ∀ M₀ : ℕ,
        Tendsto (fun M : ℕ => ∏ j ∈ Finset.range M₀, ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ))
          atTop (nhds (Real.exp (∑ j ∈ Finset.range M₀, α j))) := fun M₀ => by
      rw [Real.exp_sum]
      refine tendsto_finset_prod_real _ fun j _ => ?_
      have := (Real.exp_eq_exp_ℝ ▸ NormedSpace.expSeries_div_hasSum_exp (α j)).tendsto_sum_nat
      exact this.comp (tendsto_add_atTop_nat 1)
    rw [Metric.tendsto_atTop]; intro δ hδ
    have hps : Tendsto (fun M₀ : ℕ => Real.exp (∑ j ∈ Finset.range M₀, α j)) atTop (nhds (Real.exp (∑' j : ℕ, α j))) :=
      (Real.continuous_exp.tendsto _).comp hα_sum.hasSum.tendsto_sum_nat
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hps (δ / 2) (by linarith)
    obtain ⟨M₁, hM₁⟩ := Metric.tendsto_atTop.mp (h2 M₀) (δ / 2) (by linarith)
    refine ⟨max M₀ M₁, fun M hM => ?_⟩
    have ha : Real.exp (∑' j : ℕ, α j) - Real.exp (∑ j ∈ Finset.range M₀, α j) < δ / 2 := by
      have := hM₀ M₀ le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
    have hb : Real.exp (∑ j ∈ Finset.range M₀, α j) -
        ∏ j ∈ Finset.range M₀, ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ) < δ / 2 := by
      have := hM₁ M (le_of_max_le_right hM); rw [Real.dist_eq, abs_lt] at this; linarith
    have hge1 : ∀ j : ℕ, 1 ≤ ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ) := fun j => by
      rw [Finset.sum_range_succ']; simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have : 0 ≤ ∑ m ∈ Finset.range M, (α j) ^ (m + 1) / ((m + 1).factorial : ℝ) :=
        Finset.sum_nonneg fun m _ => div_nonneg (pow_nonneg (hα_nn j) _) (Nat.cast_nonneg _)
      linarith
    have hmono : ∏ j ∈ Finset.range M₀, ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ) ≤
        ∏ j ∈ Finset.range M, ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ) := by
      have hle : M₀ ≤ M := le_of_max_le_left hM
      have hsp : M = M₀ + (M - M₀) := by omega
      have hsplit := Finset.prod_range_add (fun j => ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ)) M₀ (M - M₀)
      rw [← hsp] at hsplit
      rw [hsplit]
      have hrest : 1 ≤ ∏ k ∈ Finset.range (M - M₀), ∑ m ∈ Finset.range (M + 1), (α (M₀ + k)) ^ m / (m.factorial : ℝ) := by
        induction (M - M₀) with
        | zero => simp
        | succ d ih =>
          rw [Finset.prod_range_succ]
          have := hge1 (M₀ + d); nlinarith
      have hnn : 0 ≤ ∏ j ∈ Finset.range M₀, ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ) :=
        Finset.prod_nonneg fun j _ => (zero_le_one.trans (hge1 j))
      nlinarith
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith [h1 M]
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hexp_lim ε hε
  have hM_lo : Real.exp (∑' j : ℕ, α j) - ε <
      ∏ j ∈ Finset.range M, ∑ m ∈ Finset.range (M + 1), (α j) ^ m / (m.factorial : ℝ) := by
    have := hM M le_rfl; rw [Real.dist_eq, abs_lt] at this; linarith
  refine ⟨M * M * M + M, fun K hK => ?_⟩
  have hlo := charlierTrunc_lower_bound hα_nn M K hK
  rw [Real.dist_eq, abs_lt]; constructor <;> linarith [hsum_K K]

lemma tendsto_ewensE_G1 {q : ℕ} (hq : 1 ≤ q) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun l : ℕ => ewensE q (fun σ : Equiv.Perm (Torus l) => G1 t σ))
      atTop (nhds (Real.exp (((q : ℝ) - 1) * ∑' j : ℕ, (htTheta t (j + 1) - 1) / ((j : ℝ) + 1)))) := by
  let w : ℕ → ℝ := fun j => htTheta t (j + 1) - 1
  have hw_nn : ∀ j, 0 ≤ w j := fun j => by
    obtain ⟨_, _, hC⟩ := htTheta_sub_one_exp_bound ht; exact (hC (j + 1) (Nat.succ_pos _)).1.le
  have hA_sum : Summable (fun j : ℕ => ((q : ℝ) - 1) * w j / ((j : ℝ) + 1)) := by
    have := (htTheta_summable_div ht).mul_left ((q : ℝ) - 1)
    exact this.congr fun j => by ring
  have hlim_PK : ∀ K : ℕ,
      Tendsto (fun l : ℕ => ewensE q (fun σ : Equiv.Perm (Torus l) => charlierTrunc t K σ))
        atTop (nhds (∑ a ∈ (Finset.univ : Finset (Fin K → Fin (K + 1))).filter
            (fun a => wdeg (fun i => (a i).1) ≤ K),
          ∏ i : Fin K, (((q : ℝ) - 1) * w i.1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i).1 / ((a i).1.factorial : ℝ))) := by
    intro K
    have hlin : ∀ l : ℕ, ewensE q (fun σ : Equiv.Perm (Torus l) => charlierTrunc t K σ) =
        ∑ a ∈ (Finset.univ : Finset (Fin K → Fin (K + 1))).filter
            (fun a => wdeg (fun i => (a i).1) ≤ K),
          (∏ i : Fin K, (w i.1) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
            ewensE q (fun σ : Equiv.Perm (Torus l) => charlierK (fun i => (a i).1) σ) := by
      intro l; unfold ewensE charlierTrunc
      simp_rw [Finset.mul_sum, mul_left_comm (ewensWt q _)]
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => by rw [← Finset.mul_sum, mul_div_assoc]
    refine (tendsto_congr hlin).mpr ?_
    refine tendsto_finset_sum_real _ fun a _ => ?_
    have hlim := (tendsto_const_nhds (x := ∏ i : Fin K, (w i.1) ^ (a i).1 / ((a i).1.factorial : ℝ))).mul
      (tendsto_ewensE_charlierK hq (fun i => (a i).1))
    have heq : (∏ i : Fin K, (w i.1) ^ (a i).1 / ((a i).1.factorial : ℝ)) *
        (∏ i : Fin K, (((q : ℝ) - 1) / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i).1) =
        ∏ i : Fin K, (((q : ℝ) - 1) * w i.1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i).1 / ((a i).1.factorial : ℝ) := by
      rw [← Finset.prod_mul_distrib]
      exact Finset.prod_congr rfl fun i _ => by rw [div_pow, div_pow, mul_pow]; ring
    exact heq ▸ hlim
  -- Show the finite truncated sum converges to `exp((q-1) A_t)` as `K → ∞`!
  have htrunc_lim : Tendsto (fun K : ℕ =>
      ∑ a ∈ (Finset.univ : Finset (Fin K → Fin (K + 1))).filter
          (fun a => wdeg (fun i => (a i).1) ≤ K),
        ∏ i : Fin K, (((q : ℝ) - 1) * w i.1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i).1 / ((a i).1.factorial : ℝ))
      atTop (nhds (Real.exp (((q : ℝ) - 1) * ∑' j : ℕ, w j / ((j : ℝ) + 1)))) := by
    have hα_nn : ∀ j : ℕ, 0 ≤ ((q : ℝ) - 1) * w j / ((j : ℝ) + 1) := fun j =>
      div_nonneg (mul_nonneg (sub_nonneg.mpr (by exact_mod_cast hq)) (hw_nn j)) (by positivity)
    have h := tendsto_charlierTrunc_exp hα_nn hA_sum
    have heq : ∑' j : ℕ, ((q : ℝ) - 1) * w j / ((j : ℝ) + 1) =
        ((q : ℝ) - 1) * ∑' j : ℕ, w j / ((j : ℝ) + 1) := by
      rw [← tsum_mul_left]; exact tsum_congr fun j => by ring
    rw [heq] at h
    refine (tendsto_congr fun K => Finset.sum_congr rfl fun a _ =>
      Finset.prod_congr rfl fun i _ => ?_).mp h
    rw [Nat.cast_add, Nat.cast_one]
  -- Combine `tendsto_ewensE_charlierK` + `ewensE_G1_sub_charlierTrunc_unif` via triangle inequality!
  rw [Metric.tendsto_atTop]; intro ε hε
  obtain ⟨K₁, hK₁⟩ := ewensE_G1_sub_charlierTrunc_unif hq ht ((ε / 3) ^ 2) (by positivity)
  obtain ⟨K₂, hK₂⟩ := Metric.tendsto_atTop.mp htrunc_lim (ε / 3) (by linarith)
  let K := max K₁ K₂
  obtain ⟨L₁, hL₁⟩ := Metric.tendsto_atTop.mp (hlim_PK K) (ε / 3) (by linarith)
  refine ⟨max L₁ K, fun l hl => ?_⟩
  have hl_vol : K ≤ vol l := (le_of_max_le_right hl).trans (by
    unfold vol; exact (Nat.le_add_right l 3).trans (Nat.le_self_pow (by omega) _))
  have hwt_nn : ∀ σ : Equiv.Perm (Torus l), 0 ≤ ewensWt q σ := fun σ => by rw [ewensWt_eq_pow hq]; positivity
  have hsum_pos : 0 < ∑ σ : Equiv.Perm (Torus l), ewensWt q σ := by
    rw [sum_ewensWt_eq hq]; exact mul_pos (by positivity) (by exact_mod_cast ewensM_pos hq _)
  have hcs_1 : |ewensE q (fun σ : Equiv.Perm (Torus l) => G1 t σ) -
      ewensE q (fun σ : Equiv.Perm (Torus l) => charlierTrunc t K σ)| ≤ ε / 3 := by
    have hsub : ewensE q (fun σ : Equiv.Perm (Torus l) => G1 t σ) -
        ewensE q (fun σ : Equiv.Perm (Torus l) => charlierTrunc t K σ) =
        ewensE q (fun σ : Equiv.Perm (Torus l) => G1 t σ - charlierTrunc t K σ) := by
      unfold ewensE; simp_rw [mul_sub, Finset.sum_sub_distrib, sub_div]
    rw [hsub]
    have h1 := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun σ : Equiv.Perm (Torus l) => Real.sqrt (ewensWt q σ))
      (fun σ : Equiv.Perm (Torus l) => Real.sqrt (ewensWt q σ) * (G1 t σ - charlierTrunc t K σ))
    have hlhs : ∑ σ : Equiv.Perm (Torus l), Real.sqrt (ewensWt q σ) *
        (Real.sqrt (ewensWt q σ) * (G1 t σ - charlierTrunc t K σ)) =
        ∑ σ : Equiv.Perm (Torus l), ewensWt q σ * (G1 t σ - charlierTrunc t K σ) :=
      Finset.sum_congr rfl fun σ _ => by
        calc Real.sqrt (ewensWt q σ) * (Real.sqrt (ewensWt q σ) * (G1 t σ - charlierTrunc t K σ))
            = (Real.sqrt (ewensWt q σ) * Real.sqrt (ewensWt q σ)) * (G1 t σ - charlierTrunc t K σ) := by ring
          _ = ewensWt q σ * (G1 t σ - charlierTrunc t K σ) := by rw [Real.mul_self_sqrt (hwt_nn σ)]
    have hr1 : ∑ σ : Equiv.Perm (Torus l), Real.sqrt (ewensWt q σ) ^ 2 = ∑ σ, ewensWt q σ :=
      Finset.sum_congr rfl fun σ _ => Real.sq_sqrt (hwt_nn σ)
    have hr2 : ∑ σ : Equiv.Perm (Torus l), (Real.sqrt (ewensWt q σ) * (G1 t σ - charlierTrunc t K σ)) ^ 2 =
        ∑ σ, ewensWt q σ * (G1 t σ - charlierTrunc t K σ) ^ 2 :=
      Finset.sum_congr rfl fun σ _ => by rw [mul_pow, Real.sq_sqrt (hwt_nn σ)]
    rw [hlhs, hr1, hr2] at h1
    have hsq : (ewensE q (fun σ : Equiv.Perm (Torus l) => G1 t σ - charlierTrunc t K σ)) ^ 2 ≤ (ε / 3) ^ 2 := by
      unfold ewensE
      calc ((∑ σ, ewensWt q σ * (G1 t σ - charlierTrunc t K σ)) / ∑ σ, ewensWt q σ) ^ 2
          ≤ ((∑ σ, ewensWt q σ) * (∑ σ, ewensWt q σ * (G1 t σ - charlierTrunc t K σ) ^ 2)) / (∑ σ, ewensWt q σ) ^ 2 := by
            rw [div_pow]; exact div_le_div_of_nonneg_right h1 (sq_nonneg _)
        _ = (∑ σ, ewensWt q σ * (G1 t σ - charlierTrunc t K σ) ^ 2) / ∑ σ, ewensWt q σ := by field_simp [hsum_pos.ne']
        _ ≤ (ε / 3) ^ 2 := hK₁ K (le_max_left _ _) l hl_vol
    exact abs_le_of_sq_le_sq hsq (by linarith)
  have h2 := hL₁ l (le_of_max_le_left hl)
  have h3 := hK₂ K (le_max_right _ _)
  let sK := ∑ a ∈ (Finset.univ : Finset (Fin K → Fin (K + 1))).filter (fun a => wdeg (fun i => (a i).1) ≤ K),
    ∏ i : Fin K, (((q : ℝ) - 1) * w i.1 / ((i.1 + 1 : ℕ) : ℝ)) ^ (a i).1 / ((a i).1.factorial : ℝ)
  let e1 := ewensE q (fun σ : Equiv.Perm (Torus l) => G1 t σ)
  let e2 := ewensE q (fun σ : Equiv.Perm (Torus l) => charlierTrunc t K σ)
  let eT := Real.exp (((q : ℝ) - 1) * ∑' j : ℕ, w j / ((j : ℝ) + 1))
  rw [Real.dist_eq] at h2 h3 ⊢
  change |e1 - eT| < ε
  have ht1 : |e1 - e2| ≤ ε / 3 := hcs_1
  have ht2 : |e2 - sK| < ε / 3 := h2
  have ht3 : |sK - eT| < ε / 3 := h3
  have ha := abs_add_le (e1 - e2) ((e2 - sK) + (sK - eT))
  have hb := abs_add_le (e2 - sK) (sK - eT)
  rw [show (e1 - e2) + ((e2 - sK) + (sK - eT)) = e1 - eT by ring] at ha
  linarith

end FerroWPD
