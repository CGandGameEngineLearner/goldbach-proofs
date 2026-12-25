import Mathlib.Tactic

open scoped BigOperators

private theorem prefix_difference_le (v f : ℕ → ℝ) {j l : ℕ} (hj : j ≤ l)
    (hf : ∀ i < l, 0 ≤ f i) (hv : ∀ i < l, v i ≤ f i) :
    (∑ i ∈ Finset.range l, v i) - (∑ i ∈ Finset.range j, v i) ≤
      ∑ i ∈ Finset.range l, f i := by
  classical
  let s := Finset.range l \ Finset.range j
  have split : (∑ i ∈ s, v i) + (∑ i ∈ Finset.range j, v i) = ∑ i ∈ Finset.range l, v i :=
    Finset.sum_sdiff (Finset.range_mono hj)
  calc
    _ = ∑ i ∈ s, v i := by linarith
    _ ≤ ∑ i ∈ s, f i := Finset.sum_le_sum fun i hi => hv i (Finset.mem_range.mp (Finset.mem_sdiff.mp hi).1)
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.sdiff_subset) fun i hi _ =>
      hf i (Finset.mem_range.mp hi)

private theorem sum_windows_le (f : ℕ → ℝ) (K l : ℕ) (hf : ∀ j, 0 ≤ f j) :
    (∑ i ∈ (Finset.range K).filter (fun i => l ≤ i), ∑ r ∈ Finset.range l, f (i - 1 - r)) ≤
      (l : ℝ) * ∑ j ∈ Finset.range (K - 1), f j := by
  classical
  let s := (Finset.range K).filter (fun i => l ≤ i)
  rw [Finset.sum_comm]
  calc
    _ ≤ ∑ _r ∈ Finset.range l, ∑ j ∈ Finset.range (K - 1), f j := by
      apply Finset.sum_le_sum
      intro r hr
      have hrl := Finset.mem_range.mp hr
      have injective : Set.InjOn (fun i : ℕ => i - 1 - r) ↑s := by
        intro i hi j hj eq
        have hi' := (Finset.mem_filter.mp hi).2
        have hj' := (Finset.mem_filter.mp hj).2
        dsimp at eq
        omega
      rw [← Finset.sum_image injective]
      apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun j _ _ => hf j)
      intro j hj
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
      have hik := Finset.mem_range.mp (Finset.mem_filter.mp hi).1
      have hil := (Finset.mem_filter.mp hi).2
      exact Finset.mem_range.mpr (by omega)
    _ = _ := by simp

theorem Conjectures.Collatz.ShellWeightReserve : (by
  classical
  exact (∀ (K l : ℕ) (a : ℕ → ℕ) (α : ℝ),
    0 < K → 0 < l → (15849 : ℝ) / 10000 ≤ α → α ≤ (15850 : ℝ) / 10000 →
    (∀ j < K - 1, 0 < a j) →
    1 + (∑ j ∈ Finset.range (K - 1), (a j : ℝ)) ≤ (α + 1 / 1000) * K →
    let R := fun (a : ℕ → ℕ) (i t : ℕ) =>
      ∑ r ∈ Finset.range t, ((a (i - 1 - r) : ℝ) - α);
    let w := fun (a : ℕ → ℕ) (i : ℕ) =>
      if i < l then 3 * α * l / 4 else
        (3 * α * l - min ((2 - α) * l)
          ((Finset.range (l+1)).sup' (by simp) (fun j => R a i l - R a i j))) / 4;
    let E := ∑ i ∈ Finset.range (K - 1), (a i - 2);
    let b := ((Finset.range (K - 1)).filter fun i => 3 ≤ a i).card;
    let D := (∑ i ∈ Finset.range K, w a i) / ((l : ℝ) * K);
    (100 * E ≤ K → 1 + (6 : ℝ) / 10000000 < 888 / 1000 * D) ∧
      (1000000 * l * b ≤ K → 1 + (6 : ℝ) / 10000000 < 887 / 1000 * D))) := by
  classical
  dsimp only
  intro K l a α hK hl alo ahi apos budget
  let I (j : ℕ) : ℝ := if 2 ≤ a j then 1 else 0
  let J (j : ℕ) : ℝ := if 3 ≤ a j then 1 else 0
  let E (j : ℕ) : ℝ := (a j - 2 : ℕ)
  let B (f : ℕ → ℝ) := ∑ j ∈ Finset.range (K - 1), f j
  let c : ℝ := 4151 / 10000
  let f (j : ℕ) := c * I j + E j
  let g (j : ℕ) := c * (I j + (l : ℝ) * J j)
  let reserve (i : ℕ) : ℝ := if i < l then 0 else min ((2 - α) * l)
    ((Finset.range (l + 1)).sup' (by simp) fun j =>
      (∑ r ∈ Finset.range l, ((a (i - 1 - r) : ℝ) - α)) -
      (∑ r ∈ Finset.range j, ((a (i - 1 - r) : ℝ) - α)))
  have cr : 0 ≤ c := by norm_num [c]
  have Inonneg (j : ℕ) : 0 ≤ I j := by unfold I; split <;> norm_num
  have Jnonneg (j : ℕ) : 0 ≤ J j := by unfold J; split <;> norm_num
  have Enonneg (j : ℕ) : 0 ≤ E j := Nat.cast_nonneg _
  have fnonneg (j : ℕ) : 0 ≤ f j := add_nonneg (mul_nonneg cr (Inonneg j)) (Enonneg j)
  have gnonneg (j : ℕ) : 0 ≤ g j :=
    mul_nonneg cr (add_nonneg (Inonneg j) (mul_nonneg (Nat.cast_nonneg _) (Jnonneg j)))
  have hdecompose (j : ℕ) (hj : j < K - 1) : (a j : ℝ) = 1 + I j + E j := by
    have hjp := apos j hj
    by_cases ht : 2 ≤ a j
    · simp [I, E, ht, Nat.cast_sub ht]
      ring
    · have ha : a j = 1 := by omega
      norm_num [I, E, ha]
  have hpoint (j : ℕ) (hj : j < K - 1) : (a j : ℝ) - α ≤ f j := by
    have aeq := hdecompose j hj
    by_cases ht : 2 ≤ a j
    · simp only [I, ht, ite_true] at aeq
      simp only [f, I, ht, ite_true, mul_one, c]
      linarith
    · simp only [I, ht, ite_false] at aeq
      simp only [f, I, ht, ite_false, mul_zero, zero_add]
      linarith
  have hcard : 1 + (∑ j ∈ Finset.range (K - 1), (1 : ℝ)) = (K : ℝ) := by
    have h₁ : 1 ≤ K := hK
    simp [Nat.cast_sub h₁]
  have htotal : (K : ℝ) + B I + B E = 1 + ∑ j ∈ Finset.range (K - 1), (a j : ℝ) := by
    rw [Finset.sum_congr rfl (fun j hj => hdecompose j (Finset.mem_range.mp hj))]
    simp only [Finset.sum_add_distrib, B]
    linarith only [hcard]
  have hkR : (0 : ℝ) < K := by exact_mod_cast hK
  have hlR : (0 : ℝ) < l := by exact_mod_cast hl
  have scalePos : 0 < (l : ℝ) * K := mul_pos hlR hkR
  have totalBound : B I + B E ≤ (586 / 1000 : ℝ) * K := by
    have hmul := mul_le_mul_of_nonneg_right (show α + 1 / 1000 ≤ (1586 / 1000 : ℝ) by linarith) hkR.le
    linarith only [htotal, budget, hmul]
  have epos : 0 ≤ B E := Finset.sum_nonneg fun j _ => Enonneg j
  have bcount : B J = (((Finset.range (K - 1)).filter fun i => 3 ≤ a i).card : ℝ) := by
    simp [B, J]
  have bf : B f = c * B I + B E := by simp [B, f, Finset.sum_add_distrib, Finset.mul_sum]
  have bg : B g = c * (B I + l * B J) := by
    simp only [B, g, ← Finset.mul_sum, Finset.sum_add_distrib]
  have bounds : ∀ i < K, l ≤ i →
      reserve i ≤ (∑ r ∈ Finset.range l, f (i - 1 - r)) ∧
      reserve i ≤ ∑ r ∈ Finset.range l, g (i - 1 - r) := by
    intro i hi hli
    have index (r : ℕ) (hr : r < l) : i - 1 - r < K - 1 := by omega
    let cut := (Finset.range (l + 1)).sup' (by simp) (fun j =>
      (∑ r ∈ Finset.range l, ((a (i - 1 - r) : ℝ) - α)) -
      (∑ r ∈ Finset.range j, ((a (i - 1 - r) : ℝ) - α)))
    have hres : reserve i = min ((2 - α) * l) cut := by
      simp only [reserve, cut, not_lt.mpr hli, ite_false]
    constructor
    · rw [hres]
      apply (min_le_right _ _).trans
      dsimp only [cut]
      apply Finset.sup'_le
      intro j hj
      exact prefix_difference_le _ _ (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))
        (fun r _ => fnonneg _) (fun r hr => hpoint _ (index r hr))
    · by_cases heavy : ∃ r < l, 3 ≤ a (i - 1 - r)
      · obtain ⟨r, hr, ha⟩ := heavy
        have gr : c * l ≤ g (i - 1 - r) := by
          dsimp only [g]
          rw [show J (i - 1 - r) = 1 by simp [J, ha], mul_one]
          exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (Inonneg _)) cr
        have sumr := Finset.single_le_sum (f := fun t => g (i - 1 - t))
          (fun t _ => gnonneg (i - 1 - t)) (Finset.mem_range.mpr hr)
        have cap : (2 - α) * l ≤ c * l := mul_le_mul_of_nonneg_right
          (show 2 - α ≤ c by dsimp [c]; linarith) hlR.le
        exact (hres ▸ min_le_left _ _).trans (cap.trans (gr.trans sumr))
      · rw [hres]
        apply (min_le_right _ _).trans
        dsimp only [cut]
        apply Finset.sup'_le
        intro j hj
        apply prefix_difference_le _ _ (by simpa using Nat.le_of_lt_succ (Finset.mem_range.mp hj))
          (fun r _ => gnonneg _)
        intro r hr
        have hnot : ¬3 ≤ a (i - 1 - r) := fun ha => heavy ⟨r, hr, ha⟩
        have he : a (i - 1 - r) - 2 = 0 := by omega
        simpa [f, g, E, J, he, hnot] using hpoint (i - 1 - r) (index r hr)
  let sumReserve := ∑ i ∈ Finset.range K, reserve i
  have filtered : sumReserve = ∑ i ∈ (Finset.range K).filter (fun i => l ≤ i), reserve i := by
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hli : l ≤ i
    · simp [hli]
    · simp [reserve, hli, Nat.lt_of_not_ge hli]
  have hfSum : sumReserve ≤ (l : ℝ) * B f := by
    rw [filtered]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (sum_windows_le f K l fnonneg)
    obtain ⟨hi, hli⟩ := Finset.mem_filter.mp hi
    exact (bounds i (Finset.mem_range.mp hi) hli).1
  have hgSum : sumReserve ≤ (l : ℝ) * B g := by
    rw [filtered]
    refine le_trans (Finset.sum_le_sum fun i hi => ?_) (sum_windows_le g K l gnonneg)
    obtain ⟨hi, hli⟩ := Finset.mem_filter.mp hi
    exact (bounds i (Finset.mem_range.mp hi) hli).2
  have ws : (∑ i ∈ Finset.range K, (3 * α * l - reserve i) / 4) =
      (3 * α * ((l : ℝ) * K) - sumReserve) / 4 := by
    rw [← Finset.sum_div, Finset.sum_sub_distrib]
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, sumReserve]
    ring
  have weights (i : ℕ) :
      (if i < l then 3 * α * l / 4 else (3 * α * l - min ((2 - α) * l)
        ((Finset.range (l + 1)).sup' (by simp) fun j =>
          (∑ r ∈ Finset.range l, ((a (i - 1 - r) : ℝ) - α)) -
          (∑ r ∈ Finset.range j, ((a (i - 1 - r) : ℝ) - α)))) / 4) =
      (3 * α * l - reserve i) / 4 := by
    by_cases hi : i < l <;> simp [reserve, hi]
  simp_rw [weights, ws]
  have alphaScaled := mul_le_mul_of_nonneg_right
    (show (47547 / 10000 : ℝ) ≤ 3 * α by linarith) scalePos.le
  constructor
  · intro he
    have heR : (100 : ℝ) * B E ≤ K := by
      dsimp [B, E]
      exact_mod_cast he
    have fbudget : B f ≤ (2491 / 10000 : ℝ) * K := by
      rw [bf]
      have ht := mul_le_mul_of_nonneg_left totalBound cr
      dsimp [c] at ht ⊢
      linarith only [ht, heR, hkR]
    have rb := hfSum.trans (mul_le_mul_of_nonneg_left fbudget hlR.le)
    rw [← mul_div_assoc, lt_div_iff₀ scalePos]
    nlinarith only [alphaScaled, rb, scalePos]
  · intro hb
    have hbR : (1000000 : ℝ) * l * B J ≤ K := by
      rw [bcount]
      exact_mod_cast hb
    have gbudget : B g ≤ (24325 / 100000 : ℝ) * K := by
      rw [bg]
      have ht := mul_le_mul_of_nonneg_left (show B I + l * B J ≤ (586001 / 1000000 : ℝ) * K by
        linarith only [totalBound, hbR, epos]) cr
      dsimp [c] at ht
      linarith only [ht, hkR]
    have rb := hgSum.trans (mul_le_mul_of_nonneg_left gbudget hlR.le)
    rw [← mul_div_assoc, lt_div_iff₀ scalePos]
    nlinarith only [alphaScaled, rb, scalePos]
