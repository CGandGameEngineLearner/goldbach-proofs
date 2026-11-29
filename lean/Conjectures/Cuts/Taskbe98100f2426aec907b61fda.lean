import Mathlib

namespace Conjectures.Cuts.Taskbe98100f2426aec907b61fda_aux

/-- Pigeonhole over the fibres of a map into a finite type: some fibre carries at least
`card α / card β` of the elements.
Adapted from Conjectures.Cuts.Taskcfcb19f90c0cda2888fd3f05 (accepted proof of
L-log-rank-cut-cfcb19f90c0cda2888fd3f05, worker w266). -/
private theorem exists_maximum_fiber {α β : Type} [Fintype α] [Fintype β] [Nonempty β]
    [DecidableEq β] (code : α → β) :
    ∃ w : β, Fintype.card α ≤ Fintype.card β * (Finset.univ.filter fun a => code a = w).card := by
  classical
  let count (w : β) := (Finset.univ.filter fun a => code a = w).card
  obtain ⟨w, _, hmax⟩ := Finset.exists_max_image Finset.univ count Finset.univ_nonempty
  have hsum : Fintype.card α = ∑ b : β, count b := by
    simpa only [Finset.card_univ] using
      (Finset.card_eq_sum_card_fiberwise (f := code) (s := Finset.univ) (t := Finset.univ)
        (fun _ _ => Finset.mem_univ _))
  refine ⟨w, ?_⟩
  calc
    Fintype.card α = ∑ b : β, count b := hsum
    _ ≤ ∑ _b : β, count w := Finset.sum_le_sum hmax
    _ = Fintype.card β * count w := by simp [Finset.sum_const]

end Conjectures.Cuts.Taskbe98100f2426aec907b61fda_aux

/-- A `0/1` matrix of rank `r` between `1` and `100` has a monochromatic rectangle of relative
size at least `2 ^ -(r + 1)`: the rows are coded by their pattern on `r` columns spanning the
column space (so at most `2 ^ r` classes, and rows in one class agree everywhere), then a
majority of the columns of one row of that class fixes the colour.  Since `r ≥ 1` gives
`r ^ (49999/100000) ≥ 1` and `r ≤ 100` gives `r + 1 ≤ 101`, any constant `x1 ≥ 101` absorbs
the factor `2 ^ (r + 1)`.
Adapted from Conjectures.Cuts.Taskcfcb19f90c0cda2888fd3f05 (accepted proof of
L-log-rank-cut-cfcb19f90c0cda2888fd3f05, worker w266). -/
theorem Conjectures.Cuts.Taskbe98100f2426aec907b61fda :
    ∀ (x1 : ℝ), (101 : ℝ) ≤ x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (0 : ℕ) < x3 → (1000 : ℕ) < x3 → (0 : ℕ) < x4 → (1000 : ℕ) < x4 → x3 ≤ x4 → (∀ (x11 : Fin x3) (x12 : Fin x4), x5 x11 x12 = (0 : ℝ) ∨ x5 x11 x12 = (1 : ℝ)) → (1 : ℕ) ≤ x5.rank → x5.rank ≤ (100 : ℕ) → ∃ (x14 : Finset (Fin x3)) (x15 : Finset (Fin x4)) (x16 : ℝ), (∀ x17 ∈ x14, ∀ x19 ∈ x15, x5 x17 x19 = x16) ∧ (↑x3 : ℝ) * (↑x4 : ℝ) ≤ (↑x14.card : ℝ) * (↑x15.card : ℝ) * Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  classical
  intro C hC m n M hm _hbig hn _hbig' _hmn hbool hrank hcap
  open Conjectures.Cuts.Taskbe98100f2426aec907b61fda_aux in
  obtain ⟨basis, hbasis, hspan, _⟩ :=
    Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range M.col)
  choose column hcolumn using hbasis
  let code (i : Fin m) (k : Fin (Module.finrank ℝ (Submodule.span ℝ (Set.range M.col)))) : Bool :=
    decide (M i (column k) = 1)
  have same_row (i i' : Fin m) (hcode : code i = code i') (j : Fin n) : M i j = M i' j := by
    have hcolumn_mem : M.col j ∈ Submodule.span ℝ (Set.range basis) := by
      rw [hspan]
      exact Submodule.subset_span (Set.mem_range_self j)
    refine Submodule.span_induction (p := fun v _ => v i = v i') ?_ rfl ?_ ?_ hcolumn_mem
    · rintro _ ⟨k, rfl⟩
      rw [← hcolumn k]
      change M i (column k) = M i' (column k)
      have hbit := congrFun hcode k
      change decide (M i (column k) = 1) = decide (M i' (column k) = 1) at hbit
      rcases hbool i (column k) with hzero | hone <;>
        rcases hbool i' (column k) with hzero' | hone' <;>
        simp_all
    · intro x y _ _ hx hy
      change x i + y i = x i' + y i'
      rw [hx, hy]
    · intro r v _ hv
      change r * v i = r * v i'
      rw [hv]
  obtain ⟨w, hw⟩ := exists_maximum_fiber code
  let A := Finset.univ.filter (fun i => code i = w)
  have rows : m ≤ 2 ^ M.rank * A.card := by
    simpa only [Fintype.card_fin, Fintype.card_fun, Fintype.card_bool,
      ← M.rank_eq_finrank_span_cols] using hw
  have hA : A.Nonempty := by
    apply Finset.card_pos.mp
    by_contra! hz
    have hzero : A.card = 0 := by omega
    simp [hzero] at rows
    omega
  obtain ⟨i, hi⟩ := hA
  have hi_code : code i = w := (Finset.mem_filter.mp hi).2
  let bit (j : Fin n) : Bool := decide (M i j = 1)
  obtain ⟨b, hb⟩ := exists_maximum_fiber bit
  let B := Finset.univ.filter (fun j => bit j = b)
  have cols : n ≤ 2 * B.card := by simpa only [Fintype.card_fin, Fintype.card_bool] using hb
  refine ⟨A, B, if b then 1 else 0, ?_, ?_⟩
  · intro i' hi' j hj
    have hi'_code : code i' = w := (Finset.mem_filter.mp hi').2
    have hbit : bit j = b := (Finset.mem_filter.mp hj).2
    rw [same_row i' i (hi'_code.trans hi_code.symm) j]
    change decide (M i j = 1) = b at hbit
    rcases hbool i j with hzero | hone <;> subst b <;> simp_all
  · have hrows : (m : ℝ) ≤ (2 : ℝ) ^ M.rank * A.card := by exact_mod_cast rows
    have hcols : (n : ℝ) ≤ 2 * (B.card : ℝ) := by exact_mod_cast cols
    calc
      (m : ℝ) * n ≤ (2 ^ M.rank * A.card) * (2 * (B.card : ℝ)) :=
        mul_le_mul hrows hcols (Nat.cast_nonneg _) (by positivity)
      _ = (A.card : ℝ) * B.card * (2 : ℝ) ^ (M.rank + 1) := by rw [pow_succ]; ring
      _ ≤ (A.card : ℝ) * B.card * Real.rpow 2 (C * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [← Real.rpow_natCast]
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have hr : (1 : ℝ) ≤ M.rank := by exact_mod_cast hrank
        have hcap' : (M.rank : ℝ) ≤ 100 := by exact_mod_cast hcap
        have hpow : 1 ≤ Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ) :=
          Real.one_le_rpow hr (by norm_num)
        have hC' : (101 : ℝ) ≤ C * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ) := by
          have hC0 : (0 : ℝ) ≤ C := by linarith
          calc (101 : ℝ) ≤ C := hC
            _ = C * 1 := (mul_one C).symm
            _ ≤ C * Real.rpow (M.rank : ℝ) (49999 / 100000 : ℝ) :=
              mul_le_mul_of_nonneg_left hpow hC0
        push_cast
        linarith
