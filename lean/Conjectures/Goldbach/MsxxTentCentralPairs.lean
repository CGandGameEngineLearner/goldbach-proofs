import Mathlib
import Conjectures.Goldbach.SynthShortIntervalPrimePowerExceptionalRemoval

theorem tentBound (n : ℕ) (hn : 4 ≤ n) (he : 2 ∣ n)
    (h : ¬ ∃ j : ℕ, n < 3*j ∧ 3*j < 2*n ∧ j.Prime ∧ (n-j).Prime) :
    (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
      ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n-j) *
        (max (0:ℝ) (1 - 6 * |(j:ℝ)/n - 1/2|)) ^ 2) ≤
      4 * Real.sqrt n * ((Real.log (n:ℝ))^3) := by
  classical
  let S := Finset.Icc 1 (n-1)
  let Q : Finset ℕ :=
    @Finset.filter ℕ (fun p : ℕ => Nat.Prime p ∧ Nat.Prime (n - p))
      (fun p => Classical.propDecidable (Nat.Prime p ∧ Nat.Prime (n - p)))
      (Finset.Icc 2 (n - 2))
  let F := fun j : ℕ => ArithmeticFunction.vonMangoldt j * ArithmeticFunction.vonMangoldt (n-j)
  let W := fun j : ℕ => max (0:ℝ) (1 - 6 * |(j:ℝ)/n - 1/2|)
  have hq : Q = S.filter (fun j => j.Prime ∧ (n-j).Prime) := by
    ext j
    simp only [Q,S,Finset.mem_filter,Finset.mem_Icc]
    constructor
    · rintro ⟨⟨_,_⟩,hp,hp'⟩
      exact ⟨⟨by omega,by omega⟩,hp,hp'⟩
    · rintro ⟨_,hp,hp'⟩
      have := hp'.two_le
      exact ⟨⟨hp.two_le,by omega⟩,hp,hp'⟩
  have hpos (j : ℕ) : 0 ≤ F j :=
    mul_nonneg ArithmeticFunction.vonMangoldt_nonneg ArithmeticFunction.vonMangoldt_nonneg
  have hz (j : ℕ) (hp : j.Prime) (hp' : (n-j).Prime) : W j = 0 := by
    apply max_eq_left
    by_contra! hw
    have hj := abs_le.mp (show |(j:ℝ)/n - 1/2| ≤ |(j:ℝ)/n - 1/2| from le_rfl)
    have hn' : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h₁ := (lt_div_iff₀ hn').mp (show (1:ℝ)/3 < (j:ℝ)/n by linarith [hj.1])
    have h₂ := (div_lt_iff₀ hn').mp (show (j:ℝ)/n < (2:ℝ)/3 by linarith [hj.2])
    exact h ⟨j, by exact_mod_cast (show (n:ℝ) < 3*j by linarith),
      by exact_mod_cast (show (3:ℝ)*j < 2*n by linarith),hp,hp'⟩
  refine le_trans ?_ (Conjectures.Goldbach.SynthShortIntervalPrimePowerExceptionalRemoval n hn he).2
  change (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n), F j * W j^2) ≤
    (∑ j ∈ S, F j) - ∑ j ∈ Q, Real.log (j:ℝ) * Real.log ((n-j:ℕ):ℝ)
  refine le_trans (b := ∑ j ∈ S, F j * W j^2) ?_ ?_
  · apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro i hi
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hi).1
      exact Finset.mem_Icc.mpr ⟨h1, by omega⟩
    · exact fun i _ _ => mul_nonneg (hpos i) (sq_nonneg _)
  rw [le_sub_iff_add_le, hq, Finset.sum_filter, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i hpi
    rw [hz i hpi.1 hpi.2]
    simp [F, ArithmeticFunction.vonMangoldt_apply_prime hpi.1,
      ArithmeticFunction.vonMangoldt_apply_prime hpi.2]
  · rw [add_zero]
    apply mul_le_of_le_one_right (hpos i)
    have hi : W i ≤ 1 := max_le (by norm_num) (by linarith [abs_nonneg ((i:ℝ)/n-1/2)])
    simpa using pow_le_pow_left₀ (show 0 ≤ W i from le_max_left _ _) hi 2



private theorem focusLogSmall (r : ℕ) :
    ∀ᶠ k : ℕ in Filter.atTop, Real.sqrt k * Real.log k ^ r ≤ (k:ℝ)/10000 := by
  have hh := (isLittleO_log_rpow_rpow_atTop (r:ℝ) (show (0:ℝ)<1/2 by norm_num)).bound
    (show 0 < (1:ℝ)/10000 by norm_num)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hh] with k hk
  rw [Real.norm_eq_abs, Real.norm_eq_abs, ← Real.sqrt_eq_rpow, Real.rpow_natCast,
    abs_of_nonneg (Real.sqrt_nonneg _)] at hk
  have hx := mul_le_mul_of_nonneg_left ((le_abs_self _).trans hk) (Real.sqrt_nonneg (k:ℝ))
  nlinarith only [hx,Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) k)]



theorem Conjectures.Goldbach.MsxxTentCentralPairs : (by
  classical
  let W (u : ℝ) := max 0 (1 - 6 * |u - 1/2|)
  let L : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let A (n : ℕ) := (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
    L j * L (n-j) * W ((j:ℝ) / n) ^ 2) / (n:ℝ)
  let P (n : ℕ) := ∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)
  let D (x : ℕ) := (Finset.Ico x (2*x)).filter Even
  let c (x : ℕ) := (∑ n ∈ D x, A n) / (∑ n ∈ D x, P n)
  exact (∃ x₀ : ℕ, ∀ x ≥ x₀, 1/1000 ≤ c x) →
    (∃ x₀ : ℕ, ∀ x ≥ x₀,
    Real.sqrt x * (∑ n ∈ D x, (A n - c x * P n) ^ 4) ≤ 1) →
    ∃ n₀ : ℕ, ∀ n ≥ n₀, Even n → ∃ j : ℕ, n < 3*j ∧ 3*j < 2*n ∧ j.Prime ∧ (n-j).Prime) := by
  classical
  let W (u : ℝ) := max 0 (1 - 6 * |u - 1/2|)
  let L : ℕ → ℝ := ArithmeticFunction.vonMangoldt
  let A (n : ℕ) := (∑ j ∈ (Finset.Ico 1 n).filter (fun j => Nat.Coprime j n),
    L j * L (n-j) * W ((j:ℝ) / n) ^ 2) / (n:ℝ)
  let P (n : ℕ) := ∏ q ∈ n.primeFactors.filter (fun q => 2 < q), ((q:ℝ)-1) / ((q:ℝ)-2)
  let D (x : ℕ) := (Finset.Ico x (2*x)).filter Even
  let c (x : ℕ) := (∑ n ∈ D x, A n) / (∑ n ∈ D x, P n)
  intro W L A P D c
  rintro ⟨N,hN⟩ ⟨M,hM⟩
  obtain ⟨K,hK⟩ := Filter.eventually_atTop.1 (focusLogSmall 3)
  refine ⟨max (max N M) (max K (10^32)), ?_⟩
  intro n hn he
  have h4 : 4 ≤ n := by omega
  have hp : 0 < (n:ℝ) := by positivity
  have hw : 10^32 ≤ (n:ℝ) := by exact_mod_cast (show 10^32 ≤ n by omega)
  have hs : (10:ℝ)^16 ≤ Real.sqrt n := (Real.le_sqrt (by norm_num) hp.le).mpr (by linarith)
  have hP : 1 ≤ P n := by
    apply Finset.one_le_prod₀
    intro q hq
    have ht : (2:ℝ) < q := by exact_mod_cast (Finset.mem_filter.mp hq).2
    exact (le_div_iff₀ (by linarith : 0 < (q:ℝ)-2)).mpr (by linarith)
  have hc : 1/1000 ≤ c n := hN n (by omega)
  have hmem : n ∈ D n := Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨le_rfl,by omega⟩,he⟩
  have hm : Real.sqrt n * (∑ m ∈ D n, (A m - c n * P m)^4) ≤ 1 :=
    hM n (by omega)
  have ht := Finset.single_le_sum (f := fun m => (A m - c n * P m)^4)
    (fun m _ => by positivity) hmem
  by_contra h
  have hu : A n ≤ 1/2500 := by
    apply (div_le_iff₀ hp).mpr
    have hh := tentBound n h4 (even_iff_two_dvd.mp he) h
    exact hh.trans (by linarith only [hK n (by omega)])
  have hd : 1/2000 ≤ c n * P n - A n := by
    nlinarith [mul_le_mul_of_nonneg_left hP (by linarith : 0 ≤ c n)]
  have hb := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2000) hd 4
  rw [show c n * P n - A n = -(A n - c n * P n) by ring, show (-(A n - c n * P n))^4 = (A n - c n * P n)^4 by ring] at hb
  have hh := mul_le_mul hs (hb.trans ht) (by positivity) (Real.sqrt_nonneg _)
  linarith only [hm,hh]
