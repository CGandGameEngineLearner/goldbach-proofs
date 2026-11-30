import Lib.Analytic.EntireLFunction
import Lib.Analytic.PolyaVinogradov

/-!
# Growth of Dirichlet L-functions near the line `re s = 1`

Let `χ` be a Dirichlet character modulo `N`. Partial summation with the sharp Pólya–Vinogradov /
`φ(N) / 2` bound for nonprincipal `χ ≠ 1` and the inclusion–exclusion bound `2 ^ (ω(N) - 1)` for
the principal character `χ = 1` gives direct linear-in-`s` upper bounds for Mathlib's
`DirichletCharacter.LFunction` (`χ ≠ 1`, `norm_LFunction_le_linear`, `O(√N log N)`) and
`DirichletCharacter.LFunctionTrivChar₁` (`χ = 1`, `norm_LFunctionTrivChar₁_le_linear`,
`O(2 ^ ω(N))`) on the half-plane `re s > 0`, feeding the Borel–Carathéodory bound in
`Lib.Analytic.HalfPlane`.

## Relation to the literature

Known result: partial-summation growth of `L(s, χ)` in `re s > 0`. Source: Montgomery and Vaughan,
Multiplicative Number Theory I, 2007, Lemma 10.15.
-/

noncomputable section

open Complex Real Set Filter Topology MeasureTheory Metric Asymptotics DirichletCharacter
open scoped Classical

namespace New

section Transform

variable {r : ℝ → ℂ} {C A α : ℝ} {s : ℂ}

/-- If `|r t| ≤ C t ^ α + A` on `(1, ∞)`, then the integrand of `∫₁^∞ r(t) t ^ (-s - 1) dt` is
dominated by `C t ^ (α - re s - 1) + A t ^ (-re s - 1)`. -/
lemma norm_mul_cpow_neg_add_one_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C * t ^ α + A)
    {t : ℝ} (ht : 1 < t) :
    ‖r t * t ^ (-(s + 1))‖ ≤ C * t ^ (α - s.re - 1) + A * t ^ (-(s.re + 1)) := by
  have ht_pos : 0 < t := one_pos.trans ht
  rw [norm_mul, norm_cpow_eq_rpow_re_of_pos ht_pos, neg_re, add_re, one_re]
  calc
    ‖r t‖ * t ^ (-(s.re + 1)) ≤ (C * t ^ α + A) * t ^ (-(s.re + 1)) :=
      mul_le_mul_of_nonneg_right (h_bound t ht) (by positivity)
    _ = C * t ^ (α - s.re - 1) + A * t ^ (-(s.re + 1)) := by
      rw [add_mul, mul_assoc, ← rpow_add ht_pos, show α + -(s.re + 1) = α - s.re - 1 by ring]

/-- For a measurable `r` with `|r t| ≤ C t ^ α + A` on `(1, ∞)`, the integral
`∫₁^∞ r(t) t ^ (-s - 1) dt` converges in `re s > max α 0`. -/
lemma integrableOn_mul_cpow_of_le (hr : Measurable r)
    (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C * t ^ α + A) (hα : α < s.re) (hs : 0 < s.re) :
    IntegrableOn (fun t : ℝ ↦ r t * t ^ (-(s + 1))) (Ioi 1) := by
  have h_maj : IntegrableOn (fun t : ℝ ↦ C * t ^ (α - s.re - 1) + A * t ^ (-(s.re + 1))) (Ioi 1) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul C).add
      ((integrableOn_Ioi_rpow_of_lt (by linarith) one_pos).const_mul A)
  exact h_maj.mono' (by fun_prop)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)

/-- If `|r t| ≤ C t ^ α + A` on `(1, ∞)`, then
`|∫₁^∞ r(t) t ^ (-s - 1) dt| ≤ C / (re s - α) + A / re s` for `re s > max α 0`. -/
lemma norm_integral_mul_cpow_le (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C * t ^ α + A)
    (hα : α < s.re) (hs : 0 < s.re) :
    ‖∫ t : ℝ in Ioi (1 : ℝ), r t * t ^ (-(s + 1))‖ ≤ C / (s.re - α) + A / s.re := by
  have h_exp₁ : α - s.re - 1 < -1 := by linarith
  have h_exp₂ : -(s.re + 1) < -1 := by linarith
  have h_int₁ : IntegrableOn (fun t : ℝ ↦ C * t ^ (α - s.re - 1)) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt h_exp₁ one_pos).const_mul C
  have h_int₂ : IntegrableOn (fun t : ℝ ↦ A * t ^ (-(s.re + 1))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt h_exp₂ one_pos).const_mul A
  calc
    _ ≤ ∫ t in Ioi (1 : ℝ), (C * t ^ (α - s.re - 1) + A * t ^ (-(s.re + 1))) :=
      norm_integral_le_of_norm_le (h_int₁.add h_int₂)
        (ae_restrict_of_forall_mem measurableSet_Ioi fun _ ↦ norm_mul_cpow_neg_add_one_le h_bound)
    _ = C / (s.re - α) + A / s.re := by
      rw [integral_add h_int₁ h_int₂, integral_const_mul, integral_const_mul,
        integral_Ioi_rpow_of_lt h_exp₁ one_pos, integral_Ioi_rpow_of_lt h_exp₂ one_pos,
        Real.one_rpow, Real.one_rpow]
      have h1 : α - s.re - 1 + 1 = -(s.re - α) := by ring
      have h2 : -(s.re + 1) + 1 = -s.re := by ring
      rw [h1, h2, neg_div_neg_eq, neg_div_neg_eq, mul_one_div, mul_one_div]

/-- For a measurable `r` with `|r t| ≤ C t ^ α + A` on `(1, ∞)`, the integral
`∫₁^∞ r(t) t ^ (-s - 1) dt` is holomorphic in `re s > max α 0`. -/
lemma differentiableAt_integral_mul_cpow (hr : Measurable r)
    (h_bound : ∀ t : ℝ, 1 < t → ‖r t‖ ≤ C * t ^ α + A) (hα : α < s.re) (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun z : ℂ ↦ ∫ t : ℝ in Ioi (1 : ℝ), r t * t ^ (-(z + 1))) s := by
  -- The integral is the Mellin transform at `-z` of `r` cut off below `1`. This function grows at
  -- most like `t ^ max α 0` and vanishes near `0`, so its transform is holomorphic in
  -- `re (-z) < -max α 0`.
  let f : ℝ → ℂ := (Ioi 1).indicator r
  let β : ℝ := max α 0
  have h_mellin (z : ℂ) : ∫ t in Ioi (1 : ℝ), r t * t ^ (-(z + 1)) = mellin f (-z) := by
    rw [mellin, ← inter_eq_right.2 (Ioi_subset_Ioi zero_le_one),
      ← setIntegral_indicator measurableSet_Ioi]
    simp [f, indicator, mul_comm, sub_eq_add_neg, add_comm]
  have f_bound (t : ℝ) : ‖f t‖ ≤ (|C| + |A|) * max 1 (t ^ β) := by
    by_cases ht : 1 < t
    · have h_rpow₁ : t ^ α ≤ t ^ β := rpow_le_rpow_of_exponent_le ht.le (le_max_left α 0)
      have h_rpow₂ : 1 ≤ t ^ β := one_le_rpow ht.le (le_max_right α 0)
      dsimp only [f]
      rw [indicator_of_mem ht, max_eq_right h_rpow₂]
      calc ‖r t‖ ≤ C * t ^ α + A := h_bound t ht
        _ ≤ |C| * t ^ β + |A| * t ^ β :=
          add_le_add
            (mul_le_mul (le_abs_self C) h_rpow₁ (rpow_nonneg (one_pos.trans ht).le α) (abs_nonneg C))
            ((le_abs_self A).trans (le_mul_of_one_le_right (abs_nonneg A) h_rpow₂))
        _ = (|C| + |A|) * t ^ β := by ring
    · dsimp only [f]
      rw [indicator_of_notMem ht, norm_zero]
      exact mul_nonneg (add_nonneg (abs_nonneg C) (abs_nonneg A)) (le_trans zero_le_one (le_max_left _ _))
  have f_loc : LocallyIntegrableOn f (Ioi 0) := by
    have h_rpow : ContinuousOn (fun t : ℝ ↦ t ^ β) (Ioi 0) :=
      ContinuousOn.rpow_const continuousOn_id fun t (ht : (0 : ℝ) < t) ↦ Or.inl ht.ne'
    have h_cont : ContinuousOn (fun t : ℝ ↦ (|C| + |A|) * max 1 (t ^ β)) (Ioi 0) :=
      (continuousOn_const (c := |C| + |A|)).mul ((continuousOn_const (c := (1 : ℝ))).sup h_rpow)
    have h_nonneg (t : ℝ) : 0 ≤ (|C| + |A|) * max 1 (t ^ β) :=
      mul_nonneg (add_nonneg (abs_nonneg C) (abs_nonneg A)) (le_trans zero_le_one (le_max_left _ _))
    exact (h_cont.locallyIntegrableOn measurableSet_Ioi).mono
      (hr.indicator measurableSet_Ioi).aestronglyMeasurable
      (.of_forall fun t ↦ (f_bound t).trans_eq (Real.norm_of_nonneg (h_nonneg t)).symm)
  have f_top : f =O[atTop] fun t : ℝ ↦ t ^ (-(-β)) := by
    refine .of_bound (|C| + |A|) ?_
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
    have h_rpow₂ : 1 ≤ t ^ β := one_le_rpow ht.le (le_max_right α 0)
    have h_eq : ‖t ^ (-(-β))‖ = max 1 (t ^ β) := by
      rw [neg_neg, Real.norm_of_nonneg (zero_le_one.trans h_rpow₂), max_eq_right h_rpow₂]
    exact (f_bound t).trans_eq (by rw [h_eq])
  have f_bot : f =O[𝓝[>] 0] fun t : ℝ ↦ t ^ (-(-s.re - 1)) := by
    refine (isBigO_zero _ _).congr' ?_ .rfl
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)] with t (ht : t < 1)
    simp [f, ht.le]
  simp only [h_mellin]
  have h_re_lt : (-s).re < -β := by simp [β, max_lt_iff, hα, hs]
  exact (mellin_differentiableAt_of_isBigO_rpow f_loc f_top h_re_lt f_bot (by simp)).comp s
    differentiableAt_id.neg

end Transform

variable {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ} {l : ℝ}

/-- The mean value of a Dirichlet character over the classes modulo `N`. -/
def charMean : ℂ := (∑ a : ZMod N, χ a) / N

/-- The mean value of a Dirichlet character has absolute value at most `1`. -/
lemma norm_charMean_le_one : ‖charMean χ‖ ≤ 1 := by
  have h_sum : ‖∑ a : ZMod N, χ a‖ ≤ N := by
    simpa using norm_sum_le_of_le Finset.univ fun a _ ↦ χ.norm_le_one a
  rw [charMean, norm_div, Complex.norm_natCast]
  exact div_le_one_of_le₀ h_sum N.cast_nonneg

/-- The mean value of a nonprincipal Dirichlet character is `0`. -/
lemma charMean_eq_zero (hχ : χ ≠ 1) : charMean χ = 0 := by
  rw [charMean, MulChar.sum_eq_zero_of_ne_one hχ, zero_div]

/-- A sum of `χ` over `N` consecutive integers is `N` times the mean value `charMean χ` of `χ`,
that is, the sum over all classes modulo `N`. -/
lemma sum_range_char_add (M : ℕ) :
    ∑ n ∈ Finset.range N, χ (M + n : ℕ) = N * charMean χ := by
  rw [charMean, mul_div_cancel₀ _ (NeZero.natCast_ne N ℂ),
    ← Equiv.sum_comp (Equiv.addLeft (M : ZMod N))]
  -- `n ↦ n mod N` is a bijection from `{0, …, N - 1}` to `ZMod N`.
  have val_natCast : ∀ n ∈ Finset.range N, (n : ZMod N).val = n :=
    fun n hn ↦ ZMod.val_natCast_of_lt (Finset.mem_range.1 hn)
  exact Finset.sum_nbij' (fun n ↦ (n : ZMod N)) ZMod.val (by simp) (by simp [ZMod.val_lt])
    val_natCast (fun a _ ↦ ZMod.natCast_zmod_val a) (by simp)

/-- The mean value of the principal character modulo `N` is `φ(N) / N`. -/
lemma charMean_one : charMean (1 : DirichletCharacter ℂ N) = (N.totient : ℂ) / N := by
  have h_sum : ∑ a : ZMod N, (1 : DirichletCharacter ℂ N) a = N.totient := by
    rw [← ZMod.card_units_eq_totient]
    let U : Finset (ZMod N) := Finset.univ.filter fun a : ZMod N ↦ IsUnit a
    calc ∑ a : ZMod N, (1 : DirichletCharacter ℂ N) a
        = ∑ a ∈ U, (1 : ℂ) := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          by_cases ha : IsUnit a
          · rw [ite_eq_left ha]
            exact MulChar.one_apply ha
          · rw [ite_eq_right ha]
            exact MulChar.map_nonunit _ ha
      _ = (U.card : ℂ) := by simp
      _ = (Fintype.card (ZMod N)ˣ : ℂ) := by
          norm_cast
          refine Finset.card_bij (fun (a : ZMod N) (ha : a ∈ U) ↦ (Finset.mem_filter.1 ha).2.unit)
            (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
          · intro a₁ ha₁ a₂ ha₂ h
            have := congrArg Units.val h
            simpa using this
          · intro u _
            exact ⟨u.val, Finset.mem_filter.2 ⟨Finset.mem_univ _, u.isUnit⟩, by simp⟩
  rw [charMean, h_sum]

/-- Sharp elementary character-sum bound: for a nonprincipal Dirichlet character `χ` modulo `N`,
every block sum `∑_{n ∈ [a, a + k)} χ(n)` has norm at most `φ(N) / 2`. -/
lemma norm_sum_Ico_le_totient_half (hχ : χ ≠ 1) (a k : ℕ) :
    ‖∑ n ∈ Finset.Ico a (a + k), χ n‖ ≤ (N.totient : ℝ) / 2 := by
  let S (M : ℕ) : ℂ := ∑ n ∈ Finset.range M, χ (a + n : ℕ)
  have h_full : S N = 0 := by
    change ∑ n ∈ Finset.range N, χ (a + n : ℕ) = 0
    rw [sum_range_char_add, charMean_eq_zero χ hχ, mul_zero]
  have S_periodic : Function.Periodic S N := fun M ↦ by
    simp only [S, Finset.sum_range_add, add_eq_left, ← add_assoc]
    rw [sum_range_char_add, charMean_eq_zero χ hχ, mul_zero]
  have h_eq : ∑ n ∈ Finset.Ico a (a + k), χ n = S (k % N) := by
    rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
    exact (S_periodic.map_mod_nat k).symm
  set r : ℕ := k % N
  have hr : r ≤ N := (Nat.mod_lt k (NeZero.pos N)).le
  let U (I : Finset ℕ) : Finset ℕ := I.filter fun n ↦ IsUnit ((a + n : ℕ) : ZMod N)
  have h_bound (I : Finset ℕ) : ‖∑ n ∈ I, χ (a + n : ℕ)‖ ≤ (U I).card := by
    have h_filt : ∑ n ∈ I, χ (a + n : ℕ) = ∑ n ∈ U I, χ (a + n : ℕ) := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      by_cases hu : IsUnit ((a + n : ℕ) : ZMod N)
      · rw [ite_eq_left hu]
      · rw [ite_eq_right hu]
        exact MulChar.map_nonunit _ hu
    rw [h_filt]
    exact (norm_sum_le_of_le (U I) fun n _ ↦ χ.norm_le_one _).trans_eq (by simp)
  have h_left : ‖S r‖ ≤ (U (Finset.range r)).card := h_bound (Finset.range r)
  have h_right : ‖S r‖ ≤ (U (Finset.Ico r N)).card := by
    have h_split : S r + ∑ n ∈ Finset.Ico r N, χ (a + n : ℕ) = 0 := by
      simpa [S, Finset.sum_range_add_sum_Ico _ hr] using h_full
    have h_neg : S r = -∑ n ∈ Finset.Ico r N, χ (a + n : ℕ) := eq_neg_of_add_eq_zero_left h_split
    rw [h_neg, norm_neg]
    exact h_bound (Finset.Ico r N)
  have h_card : (U (Finset.range r)).card + (U (Finset.Ico r N)).card = N.totient := by
    have h_disj : Disjoint (U (Finset.range r)) (U (Finset.Ico r N)) :=
      Finset.disjoint_filter_filter
        (by rw [Finset.range_eq_Ico]; exact Finset.Ico_disjoint_Ico_consecutive 0 r N)
    have h_union : U (Finset.range r) ∪ U (Finset.Ico r N) = U (Finset.range N) := by
      rw [← Finset.filter_union, Finset.range_eq_Ico, Finset.Ico_union_Ico_eq_Ico (Nat.zero_le r) hr,
        ← Finset.range_eq_Ico]
    rw [← Finset.card_union_of_disjoint h_disj, h_union, ← ZMod.card_units_eq_totient]
    refine Finset.card_bij
      (fun (n : ℕ) (hn : n ∈ U (Finset.range N)) ↦ (Finset.mem_filter.1 hn).2.unit)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_
    · intro n₁ hn₁ n₂ hn₂ h
      have h_val : ((a + n₁ : ℕ) : ZMod N) = ((a + n₂ : ℕ) : ZMod N) := by
        simpa using congrArg Units.val h
      have h_cast : (n₁ : ZMod N) = (n₂ : ZMod N) := by
        push_cast at h_val
        exact add_left_cancel h_val
      have h₁ : n₁ < N := Finset.mem_range.1 (Finset.mem_filter.1 hn₁).1
      have h₂ : n₂ < N := Finset.mem_range.1 (Finset.mem_filter.1 hn₂).1
      simpa [ZMod.val_natCast_of_lt h₁, ZMod.val_natCast_of_lt h₂] using congrArg ZMod.val h_cast
    · intro u _
      let b : ZMod N := u.val - (a : ZMod N)
      refine ⟨b.val, Finset.mem_filter.2 ⟨Finset.mem_range.2 b.val_lt, ?_⟩, ?_⟩
      · have h_eq : ((a + b.val : ℕ) : ZMod N) = u.val := by
          simp [b]
        rw [h_eq]
        exact u.isUnit
      · ext
        simp [b]
  rw [h_eq]
  have h_sum : 2 * ‖S r‖ ≤ (N.totient : ℝ) := by
    have h_card' : ((U (Finset.range r)).card : ℝ) + (U (Finset.Ico r N)).card = N.totient := by
      exact_mod_cast h_card
    linarith
  linarith

/-- Inclusion–exclusion bound for the principal character mod `N`:
`|∑_{1 ≤ n ≤ x} 1_N(n) - (φ(N)/N) x| ≤ 2 ^ (ω(N) - 1)` for every `x ≥ 0`
(at most `1` for every prime power `p ^ k`, and `≤ √N` for every `N ≥ 1`). -/
private lemma norm_sum_one_sub_charMean_le (N : ℕ) [NeZero N] {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : DirichletCharacter ℂ N) n -
        charMean (1 : DirichletCharacter ℂ N) * x‖ ≤
      (2 : ℝ) ^ (N.primeFactors.card - 1) := by
  set P : Finset ℕ := N.primeFactors
  let d (A : Finset ℕ) : ℕ := ∏ p ∈ A, p
  have hd_pos (A : Finset ℕ) (hA : A ∈ P.powerset) : 0 < d A :=
    Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors (Finset.mem_powerset.1 hA hp)).pos
  -- Step 1: `∑_{A ⊆ P} (-1)^|A| / d(A) = φ(N) / N`.
  have h_tot_expand : ∑ A ∈ P.powerset, (-1 : ℝ) ^ A.card / (d A : ℝ) = (N.totient : ℝ) / N := by
    have h_euler : (N.totient : ℝ) / N = ∏ p ∈ P, (-(p : ℝ)⁻¹ + 1) := by
      have h1 := Nat.totient_eq_mul_prod_factors N
      have h2 : (N.totient : ℝ) = (N : ℝ) * ∏ p ∈ P, (1 - (p : ℝ)⁻¹) := by
        have hq := congrArg (fun r : ℚ ↦ (r : ℝ)) h1
        simpa [P, sub_eq_add_neg] using hq
      have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne N)
      rw [h2, mul_div_cancel_left₀ _ hN_ne]
      refine Finset.prod_congr rfl fun p _ ↦ by ring
    rw [h_euler, Finset.prod_add]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    simp only [Finset.prod_const_one, mul_one, Finset.prod_neg, Finset.prod_inv_distrib,
      Nat.cast_prod, d, div_eq_mul_inv]
  -- Step 2: For every `n`, `1_{coprime(n, N)} = ∑_{A ⊆ P, d(A) ∣ n} (-1)^|A|`.
  have h_ind_cop (n : ℕ) :
      (if n.Coprime N then (1 : ℝ) else 0) =
        ∑ A ∈ P.powerset, if d A ∣ n then (-1 : ℝ) ^ A.card else 0 := by
    let Q := P.filter (· ∣ n)
    have h_dvd_iff (A : Finset ℕ) (hA : A ∈ P.powerset) : d A ∣ n ↔ A ⊆ Q := by
      constructor
      · intro hdvd p hp
        refine Finset.mem_filter.2 ⟨Finset.mem_powerset.1 hA hp, (Finset.dvd_prod_of_mem _ hp).trans hdvd⟩
      · intro hAQ
        refine Finset.prod_primes_dvd n (fun p hp ↦ (Nat.prime_of_mem_primeFactors
            (Finset.mem_powerset.1 hA hp)).prime) fun p hp ↦ (Finset.mem_filter.1 (hAQ hp)).2
    have h_sum_Q : ∑ A ∈ P.powerset, (if d A ∣ n then (-1 : ℝ) ^ A.card else 0) =
        ∑ A ∈ Q.powerset, (-1 : ℝ) ^ A.card := by
      rw [← Finset.sum_filter]
      refine Finset.sum_congr ?_ fun _ _ ↦ rfl
      ext A
      simp only [Finset.mem_filter, Finset.mem_powerset]
      exact ⟨fun ⟨hAP, hdvd⟩ ↦ (h_dvd_iff A (Finset.mem_powerset.2 hAP)).1 hdvd,
        fun hAQ ↦ ⟨hAQ.trans (Finset.filter_subset _ _),
          (h_dvd_iff A (Finset.mem_powerset.2 (hAQ.trans (Finset.filter_subset _ _)))).2 hAQ⟩⟩
    rw [h_sum_Q]
    have h_alt : ∑ A ∈ Q.powerset, (-1 : ℝ) ^ A.card = ∏ _p ∈ Q, ((-1 : ℝ) + (1 : ℝ)) := by
      rw [Finset.prod_add]
      refine Finset.sum_congr rfl fun A _ ↦ by simp
    rw [h_alt]
    by_cases hQ : Q = ∅
    · have hcop : n.Coprime N := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne
        let p := (n.gcd N).minFac
        have hp : p.Prime := Nat.minFac_prime hne
        have hp_in : p ∈ Q := Finset.mem_filter.2
          ⟨Nat.mem_primeFactors.2 ⟨hp, (Nat.minFac_dvd _).trans (Nat.gcd_dvd_right _ _), NeZero.ne N⟩,
            (Nat.minFac_dvd _).trans (Nat.gcd_dvd_left _ _)⟩
        rw [hQ] at hp_in
        exact Finset.notMem_empty p hp_in
      simp [hQ, hcop]
    · obtain ⟨p, hpQ⟩ := Finset.nonempty_iff_ne_empty.2 hQ
      have hncop : ¬n.Coprime N := by
        intro hcop
        have hpP : p ∈ P := (Finset.mem_filter.1 hpQ).1
        have hp_pr : p.Prime := Nat.prime_of_mem_primeFactors hpP
        have hp_dvd : p ∣ n.gcd N :=
          Nat.dvd_gcd (Finset.mem_filter.1 hpQ).2 (Nat.dvd_of_mem_primeFactors hpP)
        rw [hcop.gcd_eq_one] at hp_dvd
        exact hp_pr.ne_one (Nat.eq_one_of_dvd_one hp_dvd)
      rw [ite_eq_right hncop, Finset.prod_eq_zero hpQ (by ring)]
  -- Step 3: Count multiples of `d A` in `Icc 1 ⌊x⌋₊` as `⌊x / d A⌋₊`.
  have h_mult (A : Finset ℕ) (hA : A ∈ P.powerset) :
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ d A ∣ n)).card = ⌊x / (d A : ℝ)⌋₊ := by
    have hd_pos' : 0 < d A := hd_pos A hA
    have h_eq_set : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ d A ∣ n) =
        (Finset.Icc 1 (⌊x⌋₊ / d A)).image (fun k ↦ d A * k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, dvd_def]
      constructor
      · rintro ⟨⟨hn1, hn2⟩, k, rfl⟩
        refine ⟨k, ⟨?_, (Nat.le_div_iff_mul_le hd_pos').2 (by linarith)⟩, rfl⟩
        rcases eq_or_ne k 0 with rfl | hk
        · simp at hn1
        · omega
      · rintro ⟨k, ⟨hk1, hk2⟩, rfl⟩
        have hk_mul : d A * k ≤ ⌊x⌋₊ := by
          rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos').1 hk2
        exact ⟨⟨Nat.one_le_iff_ne_zero.2 (mul_ne_zero hd_pos'.ne' (by omega)), hk_mul⟩, k, rfl⟩
    rw [h_eq_set, Finset.card_image_of_injective _ (mul_right_injective₀ hd_pos'.ne'),
      Nat.card_Icc, Nat.add_sub_cancel, ← Nat.floor_div_natCast]
  -- Step 4: Rewrite the remainder as `∑_{A ⊆ P} (-1)^|A| * (⌊x / d A⌋₊ - x / d A)`.
  have h_char_sum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : DirichletCharacter ℂ N) n =
      ((∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n.Coprime N then (1 : ℝ) else 0 : ℝ) : ℂ) := by
    rw [ofReal_sum]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    by_cases hcop : n.Coprime N
    · rw [ite_eq_left hcop, ofReal_one]
      exact MulChar.one_apply ((ZMod.isUnit_iff_coprime n N).2 hcop)
    · rw [ite_eq_right hcop, ofReal_zero]
      exact MulChar.map_nonunit _ (mt (ZMod.isUnit_iff_coprime n N).1 hcop)
  have h_real_eq :
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n.Coprime N then (1 : ℝ) else 0) -
        ((N.totient : ℝ) / N) * x =
        ∑ A ∈ P.powerset, (-1 : ℝ) ^ A.card * ((⌊x / (d A : ℝ)⌋₊ : ℝ) - x / (d A : ℝ)) := by
    have h_s1 : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, if n.Coprime N then (1 : ℝ) else 0) =
        ∑ A ∈ P.powerset, (-1 : ℝ) ^ A.card * (⌊x / (d A : ℝ)⌋₊ : ℝ) := by
      simp_rw [h_ind_cop]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, h_mult A hA, mul_comm]
    have h_s2 : ((N.totient : ℝ) / N) * x =
        ∑ A ∈ P.powerset, (-1 : ℝ) ^ A.card * (x / (d A : ℝ)) := by
      rw [← h_tot_expand, Finset.sum_mul]
      refine Finset.sum_congr rfl fun A _ ↦ by ring
    rw [h_s1, h_s2, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun A _ ↦ by ring
  have h_eq_C :
      ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 : DirichletCharacter ℂ N) n -
        charMean (1 : DirichletCharacter ℂ N) * x =
        ((∑ A ∈ P.powerset, (-1 : ℝ) ^ A.card * ((⌊x / (d A : ℝ)⌋₊ : ℝ) - x / (d A : ℝ)) : ℝ) : ℂ) := by
    have hcm : charMean (1 : DirichletCharacter ℂ N) = (((N.totient : ℝ) / N : ℝ) : ℂ) := by
      simp [charMean_one]
    rw [h_char_sum, hcm, ← ofReal_mul, ← ofReal_sub, h_real_eq]
  rw [h_eq_C, norm_real, Real.norm_eq_abs]
  -- Step 5: Split `P.powerset` into even- and odd-cardinality subsets; each has size `≤ 2 ^ (|P| - 1)`.
  let E := P.powerset.filter fun A ↦ _root_.Even A.card
  let O := P.powerset.filter fun A ↦ ¬_root_.Even A.card
  have h_split :
      ∑ A ∈ P.powerset, (-1 : ℝ) ^ A.card * ((⌊x / (d A : ℝ)⌋₊ : ℝ) - x / (d A : ℝ)) =
        (∑ A ∈ O, (x / (d A : ℝ) - (⌊x / (d A : ℝ)⌋₊ : ℝ))) -
          ∑ A ∈ E, (x / (d A : ℝ) - (⌊x / (d A : ℝ)⌋₊ : ℝ)) := by
    rw [← Finset.sum_filter_add_sum_filter_not P.powerset (fun A ↦ _root_.Even A.card)]
    have hE : ∑ A ∈ E, (-1 : ℝ) ^ A.card * ((⌊x / (d A : ℝ)⌋₊ : ℝ) - x / (d A : ℝ)) =
        -∑ A ∈ E, (x / (d A : ℝ) - (⌊x / (d A : ℝ)⌋₊ : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [(Finset.mem_filter.1 hA).2.neg_one_pow]; ring
    have hO : ∑ A ∈ O, (-1 : ℝ) ^ A.card * ((⌊x / (d A : ℝ)⌋₊ : ℝ) - x / (d A : ℝ)) =
        ∑ A ∈ O, (x / (d A : ℝ) - (⌊x / (d A : ℝ)⌋₊ : ℝ)) := by
      refine Finset.sum_congr rfl fun A hA ↦ ?_
      rw [(Nat.not_even_iff_odd.1 (Finset.mem_filter.1 hA).2).neg_one_pow]; ring
    change (∑ A ∈ E, _) + (∑ A ∈ O, _) = _
    rw [hE, hO]; ring
  have h_frac_nn (A : Finset ℕ) : 0 ≤ x / (d A : ℝ) - (⌊x / (d A : ℝ)⌋₊ : ℝ) :=
    sub_nonneg.2 (Nat.floor_le (div_nonneg hx (Nat.cast_nonneg _)))
  have h_frac_le (A : Finset ℕ) : x / (d A : ℝ) - (⌊x / (d A : ℝ)⌋₊ : ℝ) ≤ 1 :=
    (sub_lt_iff_lt_add'.2 (Nat.lt_floor_add_one _)).le
  have hO_nn : 0 ≤ ∑ A ∈ O, (x / (d A : ℝ) - (⌊x / (d A : ℝ)⌋₊ : ℝ)) :=
    Finset.sum_nonneg fun A _ ↦ h_frac_nn A
  have hE_nn : 0 ≤ ∑ A ∈ E, (x / (d A : ℝ) - (⌊x / (d A : ℝ)⌋₊ : ℝ)) :=
    Finset.sum_nonneg fun A _ ↦ h_frac_nn A
  have hO_le : ∑ A ∈ O, (x / (d A : ℝ) - (⌊x / (d A : ℝ)⌋₊ : ℝ)) ≤ O.card :=
    (Finset.sum_le_card_nsmul _ _ 1 fun A _ ↦ h_frac_le A).trans_eq (by simp)
  have hE_le : ∑ A ∈ E, (x / (d A : ℝ) - (⌊x / (d A : ℝ)⌋₊ : ℝ)) ≤ E.card :=
    (Finset.sum_le_card_nsmul _ _ 1 fun A _ ↦ h_frac_le A).trans_eq (by simp)
  have h_cards : E.card ≤ 2 ^ (P.card - 1) ∧ O.card ≤ 2 ^ (P.card - 1) := by
    by_cases hP : P = ∅
    · have hE1 : E.card ≤ 1 := by
        calc E.card ≤ P.powerset.card := Finset.card_filter_le _ _
          _ = 1 := by simp [hP]
      have hO1 : O.card ≤ 1 := by
        calc O.card ≤ P.powerset.card := Finset.card_filter_le _ _
          _ = 1 := by simp [hP]
      simpa [hP] using ⟨hE1, hO1⟩
    · obtain ⟨p₀, hp₀⟩ := Finset.nonempty_iff_ne_empty.2 hP
      let toggle (A : Finset ℕ) : Finset ℕ := if p₀ ∈ A then A.erase p₀ else insert p₀ A
      have h_tog_inv (A : Finset ℕ) : toggle (toggle A) = A := by
        dsimp only [toggle]
        by_cases h : p₀ ∈ A
        · simp [h, Finset.insert_erase h]
        · simp [h, Finset.erase_insert h]
      have h_tog_sub (A : Finset ℕ) (hA : A ∈ P.powerset) : toggle A ∈ P.powerset := by
        rw [Finset.mem_powerset] at hA ⊢
        dsimp only [toggle]
        split_ifs
        · exact (Finset.erase_subset p₀ A).trans hA
        · exact Finset.insert_subset_iff.2 ⟨hp₀, hA⟩
      have h_tog_par (A : Finset ℕ) : _root_.Even (toggle A).card ↔ ¬_root_.Even A.card := by
        dsimp only [toggle]
        by_cases h : p₀ ∈ A
        · rw [ite_eq_left h, Finset.card_erase_of_mem h]
          have hpos : 1 ≤ A.card := Finset.card_pos.2 ⟨p₀, h⟩
          obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le' hpos
          rw [hk, Nat.add_sub_cancel]; simp [Nat.even_add_one]
        · rw [ite_eq_right h, Finset.card_insert_of_notMem h]; simp [Nat.even_add_one]
      have hEO : E.card = O.card :=
        Finset.card_bij (fun A _ ↦ toggle A)
          (fun A hA ↦ Finset.mem_filter.2 ⟨h_tog_sub A (Finset.mem_filter.1 hA).1,
            by rw [h_tog_par A]; exact not_not.2 (Finset.mem_filter.1 hA).2⟩)
          (fun A₁ _ A₂ _ h ↦ by have := congrArg toggle h; rwa [h_tog_inv, h_tog_inv] at this)
          (fun B hB ↦ ⟨toggle B, Finset.mem_filter.2 ⟨h_tog_sub B (Finset.mem_filter.1 hB).1,
            (h_tog_par B).2 (Finset.mem_filter.1 hB).2⟩, h_tog_inv B⟩)
      have h_tot : E.card + O.card = 2 ^ P.card := by
        rw [Finset.card_filter_add_card_filter_not, Finset.card_powerset]
      have h2 : 2 ^ P.card = 2 * 2 ^ (P.card - 1) := by
        conv_lhs => rw [← Nat.sub_add_cancel (Finset.card_pos.2 ⟨p₀, hp₀⟩), pow_succ']
      omega
  have hE_le' : (E.card : ℝ) ≤ (2 : ℝ) ^ (P.card - 1) := by exact_mod_cast h_cards.1
  have hO_le' : (O.card : ℝ) ≤ (2 : ℝ) ^ (P.card - 1) := by exact_mod_cast h_cards.2
  rw [h_split, abs_le]
  constructor <;> linarith

/-- Sharp character-sum remainder bound: the sum of `χ` up to `x` differs from `x` times its mean
value by at most `2 ^ (ω(N) - 1)` if `χ = 1`, and at most
`min (φ(N) / 2) ((5 / 3) * √N * ((2 / π) * log N + 1 / 8))` if `χ ≠ 1`. -/
lemma norm_sum_char_sub_le {x : ℝ} (hx : 0 ≤ x) :
    ‖∑ n ∈ Finset.Icc 1 ⌊x⌋₊, χ n - charMean χ * x‖ ≤
      if χ = 1 then (2 : ℝ) ^ (N.primeFactors.card - 1)
      else min ((N.totient : ℝ) / 2) ((5 / 3 : ℝ) * √N * ((2 / π) * Real.log N + 1 / 8)) := by
  by_cases hχ : χ = 1
  · subst hχ
    rw [ite_eq_left rfl]
    exact norm_sum_one_sub_charMean_le N hx
  · rw [ite_eq_right hχ, charMean_eq_zero χ hχ, zero_mul, sub_zero, ← Finset.Ico_add_one_right_eq_Icc,
      add_comm ⌊x⌋₊ 1]
    exact le_min (norm_sum_Ico_le_totient_half χ hχ 1 ⌊x⌋₊) (polya_vinogradov hχ 1 ⌊x⌋₊)

omit [NeZero N] in
/-- If `re s ≥ 1 + 1 / A` with `A > 0`, then `|L(s, χ)| ≤ 1 + A`, since the Dirichlet series of
`χ` is dominated by `ζ(re s)`. -/
lemma norm_LSeries_char_le {A : ℝ} (hA : 0 < A) (hs : 1 + 1 / A ≤ s.re) :
    ‖LSeries (fun n : ℕ ↦ χ n) s‖ ≤ 1 + A := by
  have hs_one : 1 < s.re := by linarith [one_div_pos.2 hA]
  have h_summable : Summable fun n : ℕ ↦ 1 / (n : ℝ) ^ s.re :=
    Real.summable_one_div_nat_rpow.2 hs_one
  have term_le (n : ℕ) : ‖LSeries.term (χ ·) s n‖ ≤ 1 / (n : ℝ) ^ s.re := by
    rw [LSeries.norm_term_eq]
    split_ifs
    · positivity
    · exact div_le_div_of_nonneg_right (χ.norm_le_one _) (by positivity)
  -- `ζ(σ) - 1 / (σ - 1) = 1 - σ T` with `T ≥ 0`
  have zeta_le : ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s.re ≤ 1 + 1 / (s.re - 1) := by
    have h_nonneg : 0 ≤ s.re * ZetaAsymptotics.termTSum s.re :=
      mul_nonneg (by linarith) (tsum_nonneg fun n ↦ ZetaAsymptotics.term_nonneg _ _)
    linarith [ZetaAsymptotics.zeta_limit_aux1 hs_one]
  calc
    _ ≤ ∑' n : ℕ, 1 / (n : ℝ) ^ s.re := tsum_of_norm_bounded h_summable.hasSum term_le
    _ = ∑' n : ℕ, 1 / (n + 1 : ℝ) ^ s.re := by
      rw [h_summable.tsum_eq_zero_add]
      simp [Real.zero_rpow (one_pos.trans hs_one).ne']
    _ ≤ 1 + 1 / (s.re - 1) := zeta_le
    _ ≤ 1 + A := by linarith [(one_div_le hA (sub_pos.2 hs_one)).1 (by linarith)]

/-- Partial summation identity on `re s > 1`: `L(s, χ) = s * (∫₁^∞ r(t) t ^ (-s - 1) dt + κ / (s - 1))`
where `r(t) = ∑_{1 ≤ n ≤ ⌊t⌋} χ(n) - κ t` and `κ = charMean χ`. -/
private lemma LFunction_eq_mul_integral_add (hs : 1 < s.re) :
    χ.LFunction s =
      s * ((∫ t in Ioi (1 : ℝ),
            (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n - charMean χ * t) * (t : ℂ) ^ (-(s + 1))) +
          charMean χ / (s - 1)) := by
  let κ : ℂ := charMean χ
  let B : ℝ := if χ = 1 then (2 : ℝ) ^ (N.primeFactors.card - 1)
    else min ((N.totient : ℝ) / 2) ((5 / 3 : ℝ) * √N * ((2 / π) * Real.log N + 1 / 8))
  let r (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n - κ * t
  have r_meas : Measurable r :=
    ((measurable_of_countable fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, χ n).comp
      Nat.measurable_floor).sub (by fun_prop)
  have r_le (t : ℝ) (ht : 1 < t) : ‖r t‖ ≤ 0 * t ^ (0 : ℝ) + B := by
    simpa [B] using norm_sum_char_sub_le χ (by linarith)
  have h_exp : (-s).re < -1 := by simpa
  have h_sum : (fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, ‖χ n‖) =O[atTop]
      fun M : ℕ ↦ (M : ℝ) ^ (1 : ℝ) := by
    refine isBigO_of_le _ fun M ↦ ?_
    have sum_le : ∑ n ∈ Finset.Icc 1 M, ‖χ n‖ ≤ M := by
      simpa using (Finset.Icc 1 M).sum_le_card_nsmul _ 1 fun n _ ↦ χ.norm_le_one n
    simpa [abs_of_nonneg, Finset.sum_nonneg] using sum_le
  have h_main : κ / (s - 1) = ∫ t in Ioi (1 : ℝ), κ * (t : ℂ) ^ (-s) := by
    rw [integral_const_mul, integral_Ioi_cpow_of_lt h_exp one_pos, ofReal_one, one_cpow,
      neg_add_eq_sub, ← neg_sub s, neg_div_neg_eq, mul_one_div]
  have h_int_r : IntegrableOn (fun t : ℝ ↦ r t * (t : ℂ) ^ (-(s + 1))) (Ioi 1) :=
    integrableOn_mul_cpow_of_le r_meas r_le (by linarith) (by linarith)
  have h_int_main : IntegrableOn (fun t : ℝ ↦ κ * (t : ℂ) ^ (-s)) (Ioi 1) :=
    (integrableOn_Ioi_cpow_of_lt h_exp one_pos).const_mul κ
  rw [χ.LFunction_eq_LSeries hs, LSeries_eq_mul_integral' _ zero_le_one hs h_sum, h_main,
    ← integral_add h_int_r h_int_main]
  congr 1
  refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 1 < t) ↦ ?_
  have ht_ne : (t : ℂ) ≠ 0 := ofReal_ne_zero.2 (one_pos.trans ht).ne'
  simp only [r, neg_add, cpow_add _ _ ht_ne, cpow_neg_one]
  field

/-- Partial summation on `re s > 0` for nonprincipal `χ ≠ 1`:
`‖χ.LFunction s‖ ≤ min (φ(N) / 2) ((5 / 3) * √N * ((2 / π) * log N + 1 / 8)) / re s * ‖s‖`. -/
lemma norm_LFunction_le_linear (hχ : χ ≠ 1) (hs : 0 < s.re) :
    ‖χ.LFunction s‖ ≤
      min ((N.totient : ℝ) / 2) ((5 / 3 : ℝ) * √N * ((2 / π) * Real.log N + 1 / 8)) / s.re * ‖s‖ := by
  let B : ℝ := min ((N.totient : ℝ) / 2) ((5 / 3 : ℝ) * √N * ((2 / π) * Real.log N + 1 / 8))
  let r (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ n - charMean χ * t
  let Φ (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1))
  have r_meas : Measurable r :=
    ((measurable_of_countable fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, χ n).comp
      Nat.measurable_floor).sub (by fun_prop)
  have r_le (t : ℝ) (ht : 1 < t) : ‖r t‖ ≤ 0 * t ^ (0 : ℝ) + B := by
    simpa [B, hχ] using norm_sum_char_sub_le χ (by linarith)
  have far_right (z : ℂ) (hz : 1 < z.re) : χ.LFunction z = z * Φ z := by
    simpa [Φ, r, charMean_eq_zero χ hχ] using LFunction_eq_mul_integral_add χ hz
  have identity : EqOn χ.LFunction (fun z ↦ z * Φ z) {z : ℂ | 0 < z.re} := by
    have h_left : AnalyticOnNhd ℂ χ.LFunction {z : ℂ | 0 < z.re} :=
      fun z _ ↦ (differentiable_LFunction hχ).analyticAt z
    have h_right : AnalyticOnNhd ℂ (fun z ↦ z * Φ z) {z : ℂ | 0 < z.re} :=
      DifferentiableOn.analyticOnNhd
        (fun z hz ↦ (differentiableAt_id.mul
          (differentiableAt_integral_mul_cpow r_meas r_le hz hz)).differentiableWithinAt)
        (isOpen_re_gt 0)
    exact h_left.eqOn_of_preconnected_of_eventuallyEq h_right
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp)
      (eventually_of_mem ((isOpen_re_gt 1).mem_nhds (by simp)) far_right)
  have hΦ : ‖Φ s‖ ≤ B / s.re :=
    (norm_integral_mul_cpow_le r_le hs hs).trans_eq (by rw [zero_div, zero_add])
  rw [identity hs, norm_mul, mul_comm]
  gcongr

/-- Partial summation on `re s > 0` for the principal character modulo `N`:
`‖LFunctionTrivChar₁ N s‖ ≤ ‖s‖ * (φ(N) / N + (2 ^ (ω(N) - 1) / re s) * ‖s - 1‖)`. -/
lemma norm_LFunctionTrivChar₁_le_linear (N : ℕ) [NeZero N] {s : ℂ} (hs : 0 < s.re) :
    ‖DirichletCharacter.LFunctionTrivChar₁ N s‖ ≤
      ‖s‖ * ((N.totient : ℝ) / N + (2 : ℝ) ^ (N.primeFactors.card - 1) / s.re * ‖s - 1‖) := by
  let χ₁ : DirichletCharacter ℂ N := 1
  let κ : ℂ := charMean χ₁
  let r (t : ℝ) : ℂ := ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, χ₁ n - κ * t
  let Φ (z : ℂ) : ℂ := ∫ t in Ioi (1 : ℝ), r t * (t : ℂ) ^ (-(z + 1))
  have r_meas : Measurable r :=
    ((measurable_of_countable fun M : ℕ ↦ ∑ n ∈ Finset.Icc 1 M, χ₁ n).comp
      Nat.measurable_floor).sub (by fun_prop)
  have r_le (t : ℝ) (ht : 1 < t) : ‖r t‖ ≤ 0 * t ^ (0 : ℝ) + (2 : ℝ) ^ (N.primeFactors.card - 1) := by
    simpa [χ₁] using norm_sum_char_sub_le χ₁ (by linarith)
  have far_right (z : ℂ) (hz : 1 < z.re) :
      DirichletCharacter.LFunctionTrivChar₁ N z = z * (κ + Φ z * (z - 1)) := by
    have hz_one : z - 1 ≠ 0 := ne_zero_of_re_pos (by simpa using hz)
    have hz_ne : z ≠ 1 := sub_ne_zero.1 hz_one
    rw [LFunctionTrivChar₁, Function.update_of_ne hz_ne,
      show LFunctionTrivChar N z = χ₁.LFunction z from rfl, LFunction_eq_mul_integral_add χ₁ hz]
    field
  have identity :
      EqOn (DirichletCharacter.LFunctionTrivChar₁ N) (fun z ↦ z * (κ + Φ z * (z - 1)))
        {z : ℂ | 0 < z.re} := by
    have h_left : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ N) {z : ℂ | 0 < z.re} :=
      fun z _ ↦ (differentiable_LFunctionTrivChar₁ N).analyticAt z
    have h_right :
        AnalyticOnNhd ℂ (fun z ↦ z * (κ + Φ z * (z - 1))) {z : ℂ | 0 < z.re} :=
      DifferentiableOn.analyticOnNhd
        (fun z hz ↦ (differentiableAt_id.mul
          (((differentiableAt_integral_mul_cpow r_meas r_le hz hz).mul
            (by fun_prop)).const_add κ)).differentiableWithinAt)
        (isOpen_re_gt 0)
    exact h_left.eqOn_of_preconnected_of_eventuallyEq h_right
      (convex_halfSpace_re_gt 0).isPreconnected (z₀ := 2) (by simp)
      (eventually_of_mem ((isOpen_re_gt 1).mem_nhds (by simp)) far_right)
  have hΦ : ‖Φ s‖ ≤ (2 : ℝ) ^ (N.primeFactors.card - 1) / s.re :=
    (norm_integral_mul_cpow_le r_le hs hs).trans_eq (by rw [zero_div, zero_add])
  have hκ : ‖κ‖ = (N.totient : ℝ) / N := by simp [κ, χ₁, charMean_one]
  rw [identity hs, norm_mul]
  gcongr
  calc ‖κ + Φ s * (s - 1)‖ ≤ ‖κ‖ + ‖Φ s‖ * ‖s - 1‖ := by
        rw [← norm_mul]
        exact norm_add_le _ _
    _ ≤ (N.totient : ℝ) / N + (2 : ℝ) ^ (N.primeFactors.card - 1) / s.re * ‖s - 1‖ := by
        rw [hκ]
        gcongr

end New

end
