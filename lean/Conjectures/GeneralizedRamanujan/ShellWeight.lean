import Mathlib

theorem Conjectures.GeneralizedRamanujan.ShellWeight : (by
  classical
  exact ∀ d : ℕ, Summable (fun x : Fin d → ℕ => 1 / ((fun x : Fin d → ℕ => (1+(((fun x : Fin d → ℕ => ∑ i, x i) x):ℝ))^(d+1)) x)^2)) := by
  classical
  intro d
  let w : ℕ → ℝ := fun n => 1 / ((1 + (n : ℝ)) ^ (d + 1)) ^ 2
  have hw : ∀ n, 0 ≤ w n := fun n => by positivity
  have hsum_nat : Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ d * w n) := by
    have hp : Summable (fun n : ℕ => (((n + 1 : ℕ) : ℝ) ^ (d + 2))⁻¹) :=
      (Real.summable_nat_pow_inv.mpr (by omega : 1 < d + 2)).comp_injective Nat.succ_injective
    refine hp.congr fun n => ?_
    simp only [w]
    have ht : (1 + (n : ℝ)) = ((n + 1 : ℕ) : ℝ) := by push_cast; ring
    have htpos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
    rw [ht]
    have hpow : (((n + 1 : ℕ) : ℝ) ^ (d + 1)) ^ 2 =
        ((n + 1 : ℕ) : ℝ) ^ d * ((n + 1 : ℕ) : ℝ) ^ (d + 2) := by
      rw [← pow_mul, ← pow_add]; congr 1; omega
    rw [hpow]
    field_simp [htpos.ne']
  change Summable (fun x : Fin d → ℕ => w (∑ i, x i))
  refine summable_of_sum_le (fun x => hw _) (c := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ d * w n) fun F => ?_
  let N : ℕ := F.sup (fun x => ∑ i : Fin d, x i)
  have hmaps : ∀ x ∈ F, (∑ i : Fin d, x i) ∈ Finset.range (N + 1) := fun x hx =>
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := fun y => ∑ i : Fin d, y i) hx))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hterm : ∀ n ∈ Finset.range (N + 1),
      (∑ x ∈ F.filter (fun x => ∑ i : Fin d, x i = n), w (∑ i : Fin d, x i)) ≤
        ((n + 1 : ℕ) : ℝ) ^ d * w n := by
    intro n _
    have hconst : (∑ x ∈ F.filter (fun x => ∑ i : Fin d, x i = n), w (∑ i : Fin d, x i)) =
        ((F.filter (fun x => ∑ i : Fin d, x i = n)).card : ℝ) * w n := by
      trans ∑ _x ∈ F.filter (fun x => ∑ i : Fin d, x i = n), w n
      · refine Finset.sum_congr rfl fun x hx => ?_
        rw [(Finset.mem_filter.mp hx).2]
      · rw [Finset.sum_const, nsmul_eq_mul]
    rw [hconst]
    refine mul_le_mul_of_nonneg_right ?_ (hw n)
    have hsub : F.filter (fun x => ∑ i : Fin d, x i = n) ⊆
        Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1)) := by
      intro x hx
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_range]
      have hle : x i ≤ ∑ j : Fin d, x j := Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
      rw [(Finset.mem_filter.mp hx).2] at hle
      exact Nat.lt_succ_of_le hle
    have hcard : (F.filter (fun x => ∑ i : Fin d, x i = n)).card ≤ (n + 1) ^ d := by
      calc (F.filter (fun x => ∑ i : Fin d, x i = n)).card
          ≤ (Fintype.piFinset (fun _ : Fin d => Finset.range (n + 1))).card := Finset.card_le_card hsub
        _ = ∏ _ : Fin d, (Finset.range (n + 1)).card := Fintype.card_piFinset _
        _ = (n + 1) ^ d := by simp
    exact_mod_cast hcard
  calc ∑ n ∈ Finset.range (N + 1), ∑ x ∈ F.filter (fun x => ∑ i : Fin d, x i = n), w (∑ i : Fin d, x i)
      ≤ ∑ n ∈ Finset.range (N + 1), ((n + 1 : ℕ) : ℝ) ^ d * w n := Finset.sum_le_sum hterm
    _ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ d * w n :=
        hsum_nat.sum_le_tsum (Finset.range (N + 1)) (fun n _ => mul_nonneg (by positivity) (hw n))
