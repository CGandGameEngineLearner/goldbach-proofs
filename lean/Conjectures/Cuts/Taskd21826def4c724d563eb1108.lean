import Mathlib

namespace Conjectures.Cuts.Taskd21826def4c724d563eb1108_aux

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

end Conjectures.Cuts.Taskd21826def4c724d563eb1108_aux

open Conjectures.Cuts.Taskd21826def4c724d563eb1108_aux in
theorem Conjectures.Cuts.Taskd21826def4c724d563eb1108 :
∀ (x1 x2 : ℕ),   ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) + (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) < x1 →     (7 : ℕ) ≤ x2 →       x2 ≤ (10 : ℕ) →         ∀ (x6 x7 : ℕ → ℝ) (x8 : ℝ),           (∀ x9 ≤ x1, |x6 x9 - x7 x9| ≤ x8) →             have x10 : ℕ := Nat.log (2 : ℕ) ((101 : ℕ) * x1 / (800 : ℕ));             have x11 : ℝ := ↑(x10 - (2 : ℕ));             have x12 : ℕ → ℝ := fun (x12 : ℕ) => if x12 = (1 : ℕ) ∨ x12 = x10 then (1 / 3 : ℝ) else if x12 = (2 : ℕ) ∨ x12 + (1 : ℕ) = x10 then (2 / 3 : ℝ) else (1 : ℝ);             have x13 : ℕ → ℝ := fun (x13 : ℕ) => ↑(x2.choose x13) * (-1 / 5 : ℝ) ^ x13 / (4 / 5 : ℝ) ^ x2;             have x14 : (ℕ → ℝ) → ℝ := fun (x14 : ℕ → ℝ) =>               ∑ x15 ∈ Finset.range (x2 + (1 : ℕ)),                 x13 x15 *                   ∑ x16 : Fin ((12 : ℕ) - x15) → Fin x10,                     (∏ x17 : Fin ((12 : ℕ) - x15), x12 (↑(x16 x17) + (1 : ℕ)) / x11) *                       have x17 : ℕ := ∑ x17 : Fin ((12 : ℕ) - x15), (2 : ℕ) ^ (↑(x16 x17) + (1 : ℕ));                       if x17 < x1 then x14 (x1 - x17) else (0 : ℝ);             |x14 x6 - x14 x7| ≤ (58 : ℝ) * x8 := by
  intro x1 x2 hx1 _ hx2b x6 x7 x8 h
  dsimp only
  have hx1' : 128 ≤ x1 := by
    have h : (128 : ℕ) ≤ ((2 : ℕ) ^ (13 : ℕ) - (2 : ℕ)) * (2 : ℕ) ^ (61 : ℕ) +
        (4 : ℕ) * (10 : ℕ) ^ (18 : ℕ) + 1 := by norm_num
    omega
  have hL : 4 ≤ Nat.log 2 (101 * x1 / 800) := by
    refine Nat.le_log_of_pow_le (by norm_num) ?_
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    omega
  have hε : 0 ≤ x8 := by
    have h0 := h 0 (Nat.zero_le _)
    exact (abs_nonneg _).trans h0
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
  change |(∑ k ∈ Finset.range (x2 + 1), a k * ∑ φ : Fin (12 - k) → Fin L,
        W L c k φ * (if Sm L k φ < x1 then x6 (x1 - Sm L k φ) else 0))
     - (∑ k ∈ Finset.range (x2 + 1), a k * ∑ φ : Fin (12 - k) → Fin L,
        W L c k φ * (if Sm L k φ < x1 then x7 (x1 - Sm L k φ) else 0))| ≤ 58 * x8
  exact op_bound hL' c hc hsum a ha x6 x7 x8 hε h
