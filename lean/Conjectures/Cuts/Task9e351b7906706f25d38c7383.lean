import Mathlib
import Conjectures.Goldbach.ExplicitPsiSubTheta

/-!
Cut L-goldbach-cut-9e351b7906706f25d38c7383 (route linnik-all-range).

The weighted twelve-fold operator is applied to two convolutions: the von Mangoldt one and
the prime-log one.  The difference of the two operators is bounded by the total absolute mass
of the outer binomial coefficients times the uniform difference of the convolutions
(operator lemma adapted from the fleet proof of L-goldbach-cut-d21826def4c724d563eb1108),
the uniform convolution difference is bounded by `2 log N (ψ(N) - θ(N))`, and the explicit
Chebyshev bound `ψ - θ ≤ log 4 √N + 2 N^{1/3} log N` of `ExplicitPsiSubTheta` is absorbed
numerically (numeric step adapted from the fleet proof of L-goldbach-cut-bc46ba566725330f7755fcc9).
-/

namespace Conjectures.Cuts.Task9e351b7906706f25d38c7383_aux

/-- The Fejér-type weight `c m` used by the operator (values `1/3`, `2/3`, `1`). -/
private noncomputable def wt (L : ℕ) (m : ℕ) : ℝ :=
  if m = 1 ∨ m = L then (1 / 3 : ℝ) else if m = 2 ∨ m + 1 = L then (2 / 3 : ℝ) else (1 : ℝ)

/-- The weight of a tuple `φ : Fin (12 - k) → Fin L` in the inner sum. -/
private noncomputable def W (L : ℕ) (c : ℕ → ℝ) (k : ℕ) (φ : Fin (12 - k) → Fin L) : ℝ :=
  ∏ i : Fin (12 - k), c ((φ i : ℕ) + 1) / ((L - 2 : ℕ) : ℝ)

/-- The exponent sum `∑ 2 ^ (φ i + 1)` attached to a tuple. -/
private def Sm (L : ℕ) (k : ℕ) (φ : Fin (12 - k) → Fin L) : ℕ :=
  ∑ i : Fin (12 - k), (2 : ℕ) ^ ((φ i : ℕ) + 1)

private lemma wt_nonneg (L m : ℕ) : 0 ≤ wt L m := by
  unfold wt
  split_ifs <;> norm_num

private lemma hshift {L : ℕ} {a : ℕ} (ha : 1 ≤ a) (v : ℝ) :
    (∑ i ∈ Finset.range L, (if i + 1 = a then v else 0)) = if a - 1 < L then v else 0 := by
  have hrw : (∑ i ∈ Finset.range L, (if i + 1 = a then v else 0)) =
      ∑ i ∈ Finset.range L, (if i = a - 1 then v else 0) := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i = a - 1
    · have h' : i + 1 = a := by omega
      rw [ite_eq_left h', ite_eq_left h]
    · have h' : ¬(i + 1 = a) := by omega
      rw [ite_eq_right h', ite_eq_right h]
  rw [hrw, Finset.sum_ite_eq']
  simp only [Finset.mem_range]

/-- The Fejér weights sum to `L - 2`, which is exactly the normalising denominator. -/
private lemma wt_sum {L : ℕ} (hL : 4 ≤ L) :
    (∑ i ∈ Finset.range L, wt L (i + 1)) = (L : ℝ) - 2 := by
  have hpt : ∀ i ∈ Finset.range L, wt L (i + 1) =
      1 - (if i + 1 = 1 then (2 / 3 : ℝ) else 0) - (if i + 1 = 2 then (1 / 3 : ℝ) else 0)
        - (if i + 1 = L - 1 then (1 / 3 : ℝ) else 0) - (if i + 1 = L then (2 / 3 : ℝ) else 0) := by
    intro i _
    unfold wt
    split_ifs
    all_goals first | omega | ring
  rw [Finset.sum_congr rfl hpt]
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  rw [hshift (by omega : 1 ≤ (1 : ℕ)) (2 / 3), hshift (by omega : 1 ≤ (2 : ℕ)) (1 / 3),
    hshift (by omega : 1 ≤ L - 1) (1 / 3), hshift (by omega : 1 ≤ L) (2 / 3)]
  have e1 : (1 - 1 : ℕ) < L := by omega
  have e2 : (2 - 1 : ℕ) < L := by omega
  have e3 : (L - 1 - 1 : ℕ) < L := by omega
  have e4 : (L - 1 : ℕ) < L := by omega
  rw [ite_eq_left e1, ite_eq_left e2, ite_eq_left e3, ite_eq_left e4]
  have hLr : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  linarith

/-- The absolute coefficients of the outer binomial sum add up to `(3/2)^x2`. -/
private lemma choose_weight_sum (x2 : ℕ) :
    (∑ k ∈ Finset.range (x2 + 1),
      |(x2.choose k : ℝ) * (-1 / 5 : ℝ) ^ k / (4 / 5 : ℝ) ^ x2|) = (3 / 2 : ℝ) ^ x2 := by
  have hpos : (0 : ℝ) < (4 / 5 : ℝ) ^ x2 := by positivity
  have habs : ∀ k : ℕ, |(x2.choose k : ℝ) * (-1 / 5 : ℝ) ^ k / (4 / 5 : ℝ) ^ x2| =
      (x2.choose k : ℝ) * (1 / 5 : ℝ) ^ k / (4 / 5 : ℝ) ^ x2 := by
    intro k
    rw [abs_div, abs_of_pos hpos, abs_mul, abs_pow, abs_of_nonneg (Nat.cast_nonneg (x2.choose k))]
    norm_num
  simp_rw [habs]
  rw [← Finset.sum_div]
  have hbin : (∑ k ∈ Finset.range (x2 + 1), (x2.choose k : ℝ) * (1 / 5 : ℝ) ^ k) =
      ((1 / 5 : ℝ) + 1) ^ x2 := by
    rw [add_pow]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [one_pow, mul_one]
    ring
  rw [hbin, ← div_pow]
  norm_num

/-- Abstract form of the operator bound: the finite weighted operator amplifies a uniform
convolution error by at most the total absolute mass of the outer coefficients. -/
private theorem op_bound {x1 x2 L : ℕ} (hL : 4 ≤ L)
    (c : ℕ → ℝ) (hc : ∀ m, 0 ≤ c m)
    (hsum : (∑ i ∈ Finset.range L, c (i + 1)) = (L : ℝ) - 2)
    (a : ℕ → ℝ) (ha : (∑ k ∈ Finset.range (x2 + 1), |a k|) ≤ 58)
    (f g : ℕ → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (hfg : ∀ n ≤ x1, |f n - g n| ≤ ε) :
    |(∑ k ∈ Finset.range (x2 + 1), a k * ∑ φ : Fin (12 - k) → Fin L,
        W L c k φ * (if Sm L k φ < x1 then f (x1 - Sm L k φ) else 0))
     - (∑ k ∈ Finset.range (x2 + 1), a k * ∑ φ : Fin (12 - k) → Fin L,
        W L c k φ * (if Sm L k φ < x1 then g (x1 - Sm L k φ) else 0))| ≤ 58 * ε := by
  have hD : ((L - 2 : ℕ) : ℝ) = (L : ℝ) - 2 := by
    have h2 : 2 ≤ L := by omega
    rw [Nat.cast_sub h2]
    push_cast
    ring
  have hDpos : (0 : ℝ) < ((L - 2 : ℕ) : ℝ) := by
    rw [hD]
    have hLr : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have hWnonneg : ∀ (k : ℕ) (φ : Fin (12 - k) → Fin L), 0 ≤ W L c k φ := by
    intro k φ
    unfold W
    refine Finset.prod_nonneg fun i _ => ?_
    exact div_nonneg (hc _) (le_of_lt hDpos)
  have hfin : (∑ j : Fin L, c ((j : ℕ) + 1)) = (L : ℝ) - 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ => c (j + 1))]
    exact hsum
  have hWsum : ∀ k : ℕ, (∑ φ : Fin (12 - k) → Fin L, W L c k φ) = 1 := by
    intro k
    unfold W
    rw [← Fintype.sum_pow (fun j : Fin L => c ((j : ℕ) + 1) / ((L - 2 : ℕ) : ℝ)) (12 - k)]
    have h1 : (∑ j : Fin L, c ((j : ℕ) + 1) / ((L - 2 : ℕ) : ℝ)) = 1 := by
      rw [← Finset.sum_div, hfin, hD]
      have hne : (L : ℝ) - 2 ≠ 0 := by
        have hLr : (4 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
        linarith
      exact div_self hne
    rw [h1, one_pow]
  have hV : ∀ (k : ℕ) (φ : Fin (12 - k) → Fin L),
      |(if Sm L k φ < x1 then f (x1 - Sm L k φ) else 0)
        - (if Sm L k φ < x1 then g (x1 - Sm L k φ) else 0)| ≤ ε := by
    intro k φ
    by_cases hS : Sm L k φ < x1
    · simp only [hS, ↓reduceIte]
      exact hfg _ (Nat.sub_le _ _)
    · simp only [hS, ↓reduceIte, sub_self, abs_zero]
      exact hε
  have hinner : ∀ k : ℕ,
      |(∑ φ : Fin (12 - k) → Fin L, W L c k φ * (if Sm L k φ < x1 then f (x1 - Sm L k φ) else 0))
        - (∑ φ : Fin (12 - k) → Fin L,
            W L c k φ * (if Sm L k φ < x1 then g (x1 - Sm L k φ) else 0))| ≤ ε := by
    intro k
    rw [← Finset.sum_sub_distrib]
    calc |∑ φ : Fin (12 - k) → Fin L,
          (W L c k φ * (if Sm L k φ < x1 then f (x1 - Sm L k φ) else 0)
            - W L c k φ * (if Sm L k φ < x1 then g (x1 - Sm L k φ) else 0))|
        ≤ ∑ φ : Fin (12 - k) → Fin L,
            |W L c k φ * (if Sm L k φ < x1 then f (x1 - Sm L k φ) else 0)
              - W L c k φ * (if Sm L k φ < x1 then g (x1 - Sm L k φ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ φ : Fin (12 - k) → Fin L, W L c k φ *
            |(if Sm L k φ < x1 then f (x1 - Sm L k φ) else 0)
              - (if Sm L k φ < x1 then g (x1 - Sm L k φ) else 0)| := by
          refine Finset.sum_congr rfl fun φ _ => ?_
          rw [← mul_sub, abs_mul, abs_of_nonneg (hWnonneg k φ)]
      _ ≤ ∑ φ : Fin (12 - k) → Fin L, W L c k φ * ε :=
          Finset.sum_le_sum fun φ _ => mul_le_mul_of_nonneg_left (hV k φ) (hWnonneg k φ)
      _ = (∑ φ : Fin (12 - k) → Fin L, W L c k φ) * ε := by rw [← Finset.sum_mul]
      _ = ε := by rw [hWsum k, one_mul]
  have hterm : ∀ k ∈ Finset.range (x2 + 1),
      |a k * (∑ φ : Fin (12 - k) → Fin L,
          W L c k φ * (if Sm L k φ < x1 then f (x1 - Sm L k φ) else 0))
        - a k * (∑ φ : Fin (12 - k) → Fin L,
            W L c k φ * (if Sm L k φ < x1 then g (x1 - Sm L k φ) else 0))| ≤ |a k| * ε := by
    intro k _
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (hinner k) (abs_nonneg _)
  rw [← Finset.sum_sub_distrib]
  calc |∑ k ∈ Finset.range (x2 + 1),
        (a k * (∑ φ : Fin (12 - k) → Fin L,
            W L c k φ * (if Sm L k φ < x1 then f (x1 - Sm L k φ) else 0))
          - a k * (∑ φ : Fin (12 - k) → Fin L,
              W L c k φ * (if Sm L k φ < x1 then g (x1 - Sm L k φ) else 0)))|
      ≤ ∑ k ∈ Finset.range (x2 + 1),
          |a k * (∑ φ : Fin (12 - k) → Fin L,
              W L c k φ * (if Sm L k φ < x1 then f (x1 - Sm L k φ) else 0))
            - a k * (∑ φ : Fin (12 - k) → Fin L,
                W L c k φ * (if Sm L k φ < x1 then g (x1 - Sm L k φ) else 0))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (x2 + 1), |a k| * ε := Finset.sum_le_sum hterm
    _ = (∑ k ∈ Finset.range (x2 + 1), |a k|) * ε := by rw [← Finset.sum_mul]
    _ ≤ 58 * ε := mul_le_mul_of_nonneg_right ha hε

/-! ### The prime-power residual of the weighted convolution -/

/-- The prime-log weight. -/
private noncomputable def lfun (m : ℕ) : ℝ := if Nat.Prime m then Real.log (m : ℝ) else 0

/-- The residual `Λ - prime log`, supported on proper prime powers. -/
private noncomputable def efun (m : ℕ) : ℝ :=
  (ArithmeticFunction.vonMangoldt m : ℝ) - lfun m

/-- The sine-square weight. -/
private noncomputable def wfun (x1 m : ℕ) : ℝ :=
  Real.sin (Real.pi * (m : ℝ) / (x1 : ℝ)) ^ (2 : ℕ)

private lemma wfun_nonneg (x1 m : ℕ) : 0 ≤ wfun x1 m := sq_nonneg _

private lemma wfun_le_one (x1 m : ℕ) : wfun x1 m ≤ 1 := Real.sin_sq_le_one _

/-- The prime-weighted convolution. -/
private noncomputable def convP (x1 n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 n, lfun m * lfun (n - m) * wfun x1 m * wfun x1 (n - m)

/-- The von Mangoldt convolution. -/
private noncomputable def convM (x1 n : ℕ) : ℝ :=
  ∑ m ∈ Finset.Ico 1 n, ArithmeticFunction.vonMangoldt m *
    ArithmeticFunction.vonMangoldt (n - m) * wfun x1 m * wfun x1 (n - m)

/-- The weighted twelve-fold operator. -/
private noncomputable def OP (x1 x2 L : ℕ) (a : ℕ → ℝ) (c : ℕ → ℝ) (f : ℕ → ℝ) : ℝ :=
  ∑ k ∈ Finset.range (x2 + 1), a k * ∑ φ : Fin (12 - k) → Fin L,
    W L c k φ * (if Sm L k φ < x1 then f (x1 - Sm L k φ) else 0)

private lemma lfun_nonneg {m : ℕ} (hm : 1 ≤ m) : 0 ≤ lfun m := by
  unfold lfun
  split_ifs
  · exact Real.log_nonneg (by exact_mod_cast hm)
  · exact le_rfl

private lemma lfun_le_log {m : ℕ} (hm : 1 ≤ m) : lfun m ≤ Real.log (m : ℝ) := by
  unfold lfun
  split_ifs
  · exact le_rfl
  · exact Real.log_nonneg (by exact_mod_cast hm)

private lemma efun_nonneg (m : ℕ) : 0 ≤ efun m := by
  unfold efun lfun
  by_cases hp : Nat.Prime m
  · rw [ArithmeticFunction.vonMangoldt_apply_prime hp, ite_eq_left hp, sub_self]
  · rw [ite_eq_right hp, sub_zero]
    exact ArithmeticFunction.vonMangoldt_nonneg

private lemma sum_reflect (e : ℕ → ℝ) (n : ℕ) :
    (∑ m ∈ Finset.Ico 1 n, e (n - m)) = ∑ m ∈ Finset.Ico 1 n, e m := by
  refine Finset.sum_bij (fun m _ => n - m) ?_ ?_ ?_ ?_
  · intro m hm
    rw [Finset.mem_Ico] at hm ⊢
    omega
  · intro a ha b hb h
    rw [Finset.mem_Ico] at ha hb
    omega
  · intro b hb
    rw [Finset.mem_Ico] at hb
    exact ⟨n - b, by rw [Finset.mem_Ico]; omega, by omega⟩
  · intro m hm
    rfl

/-- The uniform difference of the two weighted convolutions. -/
private lemma conv_bound {x1 n : ℕ} (hx1 : 2 ≤ x1) (hn : n ≤ x1) :
    |convM x1 n - convP x1 n| ≤
    2 * Real.log (x1 : ℝ) * (Real.log 4 * Real.sqrt (x1 : ℝ) +
      2 * (x1 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x1 : ℝ)) := by
  have h1x : (1 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast (show 1 ≤ x1 by omega)
  have hlogX : 0 ≤ Real.log (x1 : ℝ) := Real.log_nonneg h1x
  unfold convM convP
  have hterm : ∀ m ∈ Finset.Ico 1 n,
      (efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ) +
        lfun m * efun (n - m)) * (wfun x1 m * wfun x1 (n - m)) ≤
      Real.log (x1 : ℝ) * (efun m + efun (n - m)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    have hmn : m < n := (Finset.mem_Ico.mp hm).2
    have hnm1 : 1 ≤ n - m := by omega
    have hmX : m ≤ x1 := by omega
    have hnmX : n - m ≤ x1 := by omega
    have hwprod : wfun x1 m * wfun x1 (n - m) ≤ 1 :=
      le_trans (mul_le_mul (wfun_le_one _ _) (wfun_le_one _ _) (wfun_nonneg _ _) (by norm_num))
        (by norm_num)
    have hΛ : (ArithmeticFunction.vonMangoldt (n - m) : ℝ) ≤ Real.log (x1 : ℝ) :=
      ArithmeticFunction.vonMangoldt_le_log.trans
        (Real.log_le_log (by exact_mod_cast hnm1) (by exact_mod_cast hnmX))
    have hl : lfun m ≤ Real.log (x1 : ℝ) :=
      lfun_le_log hm1 |>.trans (Real.log_le_log (by exact_mod_cast hm1) (by exact_mod_cast hmX))
    have hA : efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ) *
        (wfun x1 m * wfun x1 (n - m)) ≤ efun m * Real.log (x1 : ℝ) := by
      calc efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ) *
            (wfun x1 m * wfun x1 (n - m))
          = (efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ)) *
              (wfun x1 m * wfun x1 (n - m)) := by ring
        _ ≤ (efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ)) * 1 :=
            mul_le_mul_of_nonneg_left hwprod
              (mul_nonneg (efun_nonneg m) ArithmeticFunction.vonMangoldt_nonneg)
        _ = efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ) := mul_one _
        _ ≤ efun m * Real.log (x1 : ℝ) := mul_le_mul_of_nonneg_left hΛ (efun_nonneg m)
    have hB : lfun m * efun (n - m) * (wfun x1 m * wfun x1 (n - m)) ≤
        Real.log (x1 : ℝ) * efun (n - m) := by
      calc lfun m * efun (n - m) * (wfun x1 m * wfun x1 (n - m))
          = (lfun m * efun (n - m)) * (wfun x1 m * wfun x1 (n - m)) := by ring
        _ ≤ (lfun m * efun (n - m)) * 1 :=
            mul_le_mul_of_nonneg_left hwprod
              (mul_nonneg (lfun_nonneg hm1) (efun_nonneg _))
        _ = lfun m * efun (n - m) := mul_one _
        _ ≤ Real.log (x1 : ℝ) * efun (n - m) :=
            mul_le_mul_of_nonneg_right hl (efun_nonneg _)
    calc (efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ) +
            lfun m * efun (n - m)) * (wfun x1 m * wfun x1 (n - m))
        = efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ) *
              (wfun x1 m * wfun x1 (n - m)) +
            lfun m * efun (n - m) * (wfun x1 m * wfun x1 (n - m)) := by ring
      _ ≤ efun m * Real.log (x1 : ℝ) + Real.log (x1 : ℝ) * efun (n - m) := add_le_add hA hB
      _ = Real.log (x1 : ℝ) * (efun m + efun (n - m)) := by ring
  have hnonneg : ∀ m ∈ Finset.Ico 1 n,
      0 ≤ (efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ) +
        lfun m * efun (n - m)) * (wfun x1 m * wfun x1 (n - m)) := by
    intro m hm
    have hm1 : 1 ≤ m := (Finset.mem_Ico.mp hm).1
    exact mul_nonneg
      (add_nonneg (mul_nonneg (efun_nonneg m) ArithmeticFunction.vonMangoldt_nonneg)
        (mul_nonneg (lfun_nonneg hm1) (efun_nonneg _)))
      (mul_nonneg (wfun_nonneg _ _) (wfun_nonneg _ _))
  have hdiff :
      (∑ m ∈ Finset.Ico 1 n, (ArithmeticFunction.vonMangoldt m : ℝ) *
          (ArithmeticFunction.vonMangoldt (n - m) : ℝ) * wfun x1 m * wfun x1 (n - m)) -
        (∑ m ∈ Finset.Ico 1 n, lfun m * lfun (n - m) * wfun x1 m * wfun x1 (n - m)) =
      ∑ m ∈ Finset.Ico 1 n,
        (efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ) +
          lfun m * efun (n - m)) * (wfun x1 m * wfun x1 (n - m)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    simp only [efun]
    ring
  have hsub : Finset.Ico 1 n ⊆ Finset.Icc 1 x1 := by
    intro m hm
    rw [Finset.mem_Icc]
    have h := Finset.mem_Ico.mp hm
    omega
  have hreindex : (∑ m ∈ Finset.Ico 1 n, efun (n - m)) = ∑ m ∈ Finset.Ico 1 n, efun m :=
    sum_reflect efun n
  have hsum_e : (∑ m ∈ Finset.Icc 1 x1, efun m) =
      Chebyshev.psi (x1 : ℝ) - Chebyshev.theta (x1 : ℝ) := by
    have hfloor : ⌊(x1 : ℝ)⌋₊ = x1 := Nat.floor_natCast x1
    have h1 : (∑ m ∈ Finset.Icc 1 x1, efun m) =
        (∑ m ∈ Finset.Icc 1 x1, (ArithmeticFunction.vonMangoldt m : ℝ)) -
          ∑ m ∈ Finset.Icc 1 x1, lfun m := by
      simp only [efun, Finset.sum_sub_distrib]
    have h2 : (∑ m ∈ Finset.Icc 1 x1, (ArithmeticFunction.vonMangoldt m : ℝ)) =
        Chebyshev.psi (x1 : ℝ) := by
      rw [← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.psi_sum_eq_chebyshev, hfloor]
    have h3 : (∑ m ∈ Finset.Icc 1 x1, lfun m) = Chebyshev.theta (x1 : ℝ) := by
      rw [← Conjectures.Goldbach.ExplicitPsiSubTheta_aux.theta_sum_eq_chebyshev, hfloor]
      unfold lfun
      rw [← Finset.sum_filter]
    rw [h1, h2, h3]
  have hpt : Chebyshev.psi (x1 : ℝ) - Chebyshev.theta (x1 : ℝ) ≤
      Real.log 4 * Real.sqrt (x1 : ℝ) +
        2 * (x1 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x1 : ℝ) :=
    (Conjectures.Goldbach.ExplicitPsiSubTheta_aux.bound (by exact_mod_cast hx1)).2
  rw [hdiff, abs_of_nonneg (Finset.sum_nonneg hnonneg)]
  calc (∑ m ∈ Finset.Ico 1 n,
          (efun m * (ArithmeticFunction.vonMangoldt (n - m) : ℝ) +
            lfun m * efun (n - m)) * (wfun x1 m * wfun x1 (n - m)))
      ≤ ∑ m ∈ Finset.Ico 1 n, Real.log (x1 : ℝ) * (efun m + efun (n - m)) :=
        Finset.sum_le_sum hterm
    _ = Real.log (x1 : ℝ) *
          ((∑ m ∈ Finset.Ico 1 n, efun m) + ∑ m ∈ Finset.Ico 1 n, efun (n - m)) := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib]
    _ = 2 * Real.log (x1 : ℝ) * ∑ m ∈ Finset.Ico 1 n, efun m := by
        rw [hreindex]
        ring
    _ ≤ 2 * Real.log (x1 : ℝ) * ∑ m ∈ Finset.Icc 1 x1, efun m := by
        refine mul_le_mul_of_nonneg_left ?_ (by nlinarith)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun m _ _ => efun_nonneg m)
    _ = 2 * Real.log (x1 : ℝ) *
          (Chebyshev.psi (x1 : ℝ) - Chebyshev.theta (x1 : ℝ)) := by rw [hsum_e]
    _ ≤ 2 * Real.log (x1 : ℝ) * (Real.log 4 * Real.sqrt (x1 : ℝ) +
          2 * (x1 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x1 : ℝ)) :=
        mul_le_mul_of_nonneg_left hpt (by nlinarith)

/-! ### The numerical absorption -/

private lemma log_le_twelve_mul_rpow (x : ℝ) (hx : 0 < x) :
    Real.log x ≤ 12 * x ^ (1 / 12 : ℝ) := by
  have h := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx (1 / 12 : ℝ))
  rw [Real.log_rpow hx] at h
  linarith

private lemma numeric {x1 : ℕ}
    (hx1 : ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1) :
    (58 : ℝ) * (2 * Real.log (x1 : ℝ) * (Real.log 4 * Real.sqrt (x1 : ℝ) +
      2 * (x1 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x1 : ℝ))) ≤ (x1 : ℝ) / 1000 := by
  have h70 : (70 : ℕ) ^ 12 ≤ x1 := by
    have h : (70 : ℕ) ^ 12 ≤ ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) +
        (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) + 1 := by norm_num
    omega
  have hx70 : (70 : ℝ) ^ 12 ≤ (x1 : ℝ) := by
    have h : ((70 : ℕ) ^ 12 : ℝ) ≤ (x1 : ℝ) := by exact_mod_cast h70
    simpa using h
  have hXpos : (0 : ℝ) < (x1 : ℝ) := by
    linarith [show (0 : ℝ) < (70 : ℝ) ^ 12 by positivity]
  have hX1 : (1 : ℝ) ≤ (x1 : ℝ) := by
    linarith [show (1 : ℝ) ≤ (70 : ℝ) ^ 12 by norm_num]
  set t : ℝ := (x1 : ℝ) ^ (1 / 12 : ℝ)
  have htpos : 0 < t := Real.rpow_pos_of_pos hXpos _
  have ht12 : t ^ (12 : ℕ) = (x1 : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have ht70 : (70 : ℝ) ≤ t := by
    by_contra hlt
    have hlt' : t < 70 := lt_of_not_ge hlt
    have hp : t ^ (12 : ℕ) < (70 : ℝ) ^ 12 := pow_lt_pow_left₀ hlt' htpos.le (by norm_num)
    linarith
  have hsqrt : √(x1 : ℝ) = t ^ (6 : ℕ) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hcbrt : (x1 : ℝ) ^ (1 / 3 : ℝ) = t ^ (4 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hXpos.le]
    norm_num
  have hlog : Real.log (x1 : ℝ) ≤ 12 * t :=
    log_le_twelve_mul_rpow _ hXpos
  have hlog0 : 0 ≤ Real.log (x1 : ℝ) := Real.log_nonneg hX1
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]
  have hinner : Real.log (4 : ℝ) * √(x1 : ℝ) + (2 : ℝ) * (x1 : ℝ) ^ (1 / 3 : ℝ) *
      Real.log (x1 : ℝ) ≤ 3 * t ^ 6 + 24 * t ^ 5 := by
    rw [hsqrt, hcbrt]
    have h1 : Real.log (4 : ℝ) * t ^ 6 ≤ 3 * t ^ 6 :=
      mul_le_mul_of_nonneg_right hlog4 (by positivity)
    have h2 : (2 : ℝ) * t ^ 4 * Real.log (x1 : ℝ) ≤ (2 : ℝ) * t ^ 4 * (12 * t) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith [show (2 : ℝ) * t ^ 4 * (12 * t) = 24 * t ^ 5 by ring]
  have hstep : (2 : ℝ) * Real.log (x1 : ℝ) *
      (Real.log (4 : ℝ) * √(x1 : ℝ) + (2 : ℝ) * (x1 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x1 : ℝ)) ≤
      (2 : ℝ) * (12 * t) * (3 * t ^ 6 + 24 * t ^ 5) := by
    have hA : (2 : ℝ) * Real.log (x1 : ℝ) ≤ (2 : ℝ) * (12 * t) :=
      mul_le_mul_of_nonneg_left hlog (by norm_num)
    exact mul_le_mul hA hinner (by positivity) (by positivity)
  have hpoly : (58 : ℝ) * ((2 : ℝ) * (12 * t) * (3 * t ^ 6 + 24 * t ^ 5)) ≤ t ^ 12 / 1000 := by
    have h70p5 : (70 : ℝ) ^ 5 = 1680700000 := by norm_num
    have h5 : (70 : ℝ) ^ 5 ≤ t ^ 5 := pow_le_pow_left₀ (by norm_num) ht70 5
    have h6 : (70 : ℝ) ^ 5 * t ≤ t ^ 5 * t := mul_le_mul_of_nonneg_right h5 htpos.le
    have hkey : 4176000 * t + 33408000 ≤ t ^ 6 := by
      have h : t ^ 5 * t = t ^ 6 := by ring
      linarith
    have hfin : 4176000 * t ^ 7 + 33408000 * t ^ 6 ≤ t ^ 12 := by
      calc 4176000 * t ^ 7 + 33408000 * t ^ 6 = (4176000 * t + 33408000) * t ^ 6 := by ring
        _ ≤ t ^ 6 * t ^ 6 := mul_le_mul_of_nonneg_right hkey (by positivity)
        _ = t ^ 12 := by ring
    have hexp : (58 : ℝ) * ((2 : ℝ) * (12 * t) * (3 * t ^ 6 + 24 * t ^ 5)) =
        4176 * t ^ 7 + 33408 * t ^ 6 := by ring
    linarith
  linarith [ht12]

end Conjectures.Cuts.Task9e351b7906706f25d38c7383_aux

open Conjectures.Cuts.Task9e351b7906706f25d38c7383_aux in
theorem Conjectures.Cuts.Task9e351b7906706f25d38c7383 :
∀ (x1 x2 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     (7 : ℕ) ≤ x2 →       x2 ≤ (10 : ℕ) →         have x6 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));         have x7 : ℝ := ↑(x6 - (2 : ℕ));         have x8 : ℕ → ℝ := fun (x8 : ℕ) => if x8 = (1 : ℕ) ∨ x8 = x6 then (1 / 3 : ℝ) else if x8 = (2 : ℕ) ∨ x8 + (1 : ℕ) = x6 then (2 / 3 : ℝ) else (1 : ℝ);         have x9 : ℕ → ℝ := fun (x9 : ℕ) => if Nat.Prime x9 then Real.log ↑x9 else (0 : ℝ);         have x10 : ℕ → ℝ := fun (x10 : ℕ) => ArithmeticFunction.vonMangoldt x10;         have x11 : ℕ → ℝ := fun (x11 : ℕ) => Real.sin (Real.pi * ↑x11 / ↑x1) ^ (2 : ℕ);         have x12 : ℕ → ℝ := fun (x12 : ℕ) => ∑ x13 ∈ Finset.Ico (1 : ℕ) x12, x9 x13 * x9 (x12 - x13) * x11 x13 * x11 (x12 - x13);         have x13 : ℕ → ℝ := fun (x13 : ℕ) => ∑ x14 ∈ Finset.Ico (1 : ℕ) x13, x10 x14 * x10 (x13 - x14) * x11 x14 * x11 (x13 - x14);         have x14 : ℕ → ℝ := fun (x14 : ℕ) => ↑(x2.choose x14) * (-1 / 5 : ℝ) ^ x14 / (4 / 5 : ℝ) ^ x2;         have x15 : ℝ := ∑ x15 ∈ Finset.range (x2 + (1 : ℕ)), x14 x15 * ∑ x16 : Fin ((12 : ℕ) - x15) → Fin x6, (∏ x17 : Fin ((12 : ℕ) - x15), x8 (↑(x16 x17) + (1 : ℕ)) / x7) * if ∑ x17 : Fin ((12 : ℕ) - x15), (2 : ℕ) ^ (↑(x16 x17) + (1 : ℕ)) < x1 then x12 (x1 - ∑ x17 : Fin ((12 : ℕ) - x15), (2 : ℕ) ^ (↑(x16 x17) + (1 : ℕ))) else (0 : ℝ);         have x16 : ℝ := ∑ x16 ∈ Finset.range (x2 + (1 : ℕ)), x14 x16 * ∑ x17 : Fin ((12 : ℕ) - x16) → Fin x6, (∏ x18 : Fin ((12 : ℕ) - x16), x8 (↑(x17 x18) + (1 : ℕ)) / x7) * if ∑ x18 : Fin ((12 : ℕ) - x16), (2 : ℕ) ^ (↑(x17 x18) + (1 : ℕ)) < x1 then x13 (x1 - ∑ x18 : Fin ((12 : ℕ) - x16), (2 : ℕ) ^ (↑(x17 x18) + (1 : ℕ))) else (0 : ℝ);         |x16 - x15| ≤ ↑x1 / (1000 : ℝ) := by
  intro x1 x2 hx1 _ hx2b
  dsimp only
  have hx1' : 128 ≤ x1 := by
    have h : (128 : ℕ) ≤ ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) +
        (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) + 1 := by norm_num
    omega
  have hL : 4 ≤ Nat.log 2 (101 * x1 / 800) := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  have h2 : 2 ≤ x1 := by omega
  let L : ℕ := Nat.log 2 (101 * x1 / 800)
  let c : ℕ → ℝ := fun m => if m = 1 ∨ m = L then (1 / 3 : ℝ)
    else if m = 2 ∨ m + 1 = L then (2 / 3 : ℝ) else (1 : ℝ)
  let a : ℕ → ℝ := fun k => (x2.choose k : ℝ) * (-1 / 5 : ℝ) ^ k / (4 / 5 : ℝ) ^ x2
  have hL' : 4 ≤ L := hL
  have hc : ∀ m, 0 ≤ c m := fun m => wt_nonneg L m
  have hsum : (∑ i ∈ Finset.range L, c (i + 1)) = (L : ℝ) - 2 := wt_sum hL'
  have ha : (∑ k ∈ Finset.range (x2 + 1), |a k|) ≤ 58 := by
    have h1 : (∑ k ∈ Finset.range (x2 + 1), |a k|) = (3 / 2 : ℝ) ^ x2 := choose_weight_sum x2
    rw [h1]
    calc (3 / 2 : ℝ) ^ x2 ≤ (3 / 2 : ℝ) ^ 10 := by gcongr; norm_num
      _ ≤ 58 := by norm_num
  let ε : ℝ := 2 * Real.log (x1 : ℝ) * (Real.log 4 * Real.sqrt (x1 : ℝ) +
    2 * (x1 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x1 : ℝ))
  have hε : 0 ≤ ε := by
    have hlogX : 0 ≤ Real.log (x1 : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ x1 by omega))
    have hlog4 : 0 ≤ Real.log 4 := (Real.log_pos (by norm_num)).le
    have hsqrt : 0 ≤ Real.sqrt (x1 : ℝ) := Real.sqrt_nonneg _
    have hrpow : 0 ≤ (x1 : ℝ) ^ (1 / 3 : ℝ) := Real.rpow_nonneg (by positivity) _
    have hin : 0 ≤ Real.log 4 * Real.sqrt (x1 : ℝ) + 2 * (x1 : ℝ) ^ (1 / 3 : ℝ) * Real.log (x1 : ℝ) := add_nonneg (mul_nonneg hlog4 hsqrt) (mul_nonneg (mul_nonneg (by norm_num) hrpow) hlogX)
    exact mul_nonneg (mul_nonneg (by norm_num) hlogX) hin
  have hfg : ∀ n ≤ x1, |convM x1 n - convP x1 n| ≤ ε := fun n hn => conv_bound h2 hn
  have hop : |OP x1 x2 L a c (convM x1) - OP x1 x2 L a c (convP x1)| ≤ 58 * ε :=
    op_bound hL' c hc hsum a ha (convM x1) (convP x1) ε hε hfg
  have hnum : 58 * ε ≤ (x1 : ℝ) / 1000 := numeric hx1
  change |OP x1 x2 L a c (convM x1) - OP x1 x2 L a c (convP x1)| ≤ (x1 : ℝ) / 1000
  linarith
