import Mathlib

namespace Conjectures.Cuts.Task75529b7975e1b7f69dd6bf06_aux

/-! Method (adapted from the accepted proof of `L-log-rank-cut-be98100f2426aec907b61fda`,
worker w98, and of `L-log-rank-cut-cfcb19f90c0cda2888fd3f05`, worker w266): pick `r` columns
spanning the column space, where `r` is the rank; two rows agreeing on those columns agree
everywhere, so the rows fall into at most `2 ^ r` classes.  Each class is cut by the colour of
its columns into two monochromatic rectangles, giving a full cover by `2 ^ (r + 1)` rectangles.
For `1 ≤ r ≤ 100` the exponent `r + 1 ≤ 101 ≤ C * r ^ (49999 / 100000)` absorbs the count; for
`r = 0` the matrix is zero and a single rectangle of colour `0` covers it. -/

end Conjectures.Cuts.Task75529b7975e1b7f69dd6bf06_aux

theorem Conjectures.Cuts.Task75529b7975e1b7f69dd6bf06 :
    ∀ (x1 : ℝ), (101 : ℝ) ≤ x1 → ∀ (x3 x4 : ℕ) (x5 : Matrix (Fin x3) (Fin x4) ℝ), (∀ (x6 : Fin x3) (x7 : Fin x4), x5 x6 x7 = (0 : ℝ) ∨ x5 x6 x7 = (1 : ℝ)) → x5.rank ≤ (100 : ℕ) → ∃ (x8 : ℕ), (0 : ℕ) < x8 ∧ ∃ (x9 : Fin x8 → Finset (Fin x3)) (x10 : Fin x8 → Finset (Fin x4)) (x11 : Fin x8 → ℝ), (∀ (x12 : Fin x8), x11 x12 = (0 : ℝ) ∨ x11 x12 = (1 : ℝ)) ∧ (∀ (x12 : Fin x8), ∀ x13 ∈ x9 x12, ∀ x15 ∈ x10 x12, x5 x13 x15 = x11 x12) ∧ (∀ (x12 : Fin x3) (x13 : Fin x4), ∃ (x14 : Fin x8), x12 ∈ x9 x14 ∧ x13 ∈ x10 x14) ∧ (↑x8 : ℝ) ≤ Real.rpow (2 : ℝ) (x1 * (↑x5.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
  classical
  intro C hC m n M hbool hcap
  by_cases hr0 : M.rank = 0
  · have hM : ∀ (i : Fin m) (j : Fin n), M i j = 0 := by
      intro i j
      have hbot : Submodule.span ℝ (Set.range M.col) = ⊥ := by
        apply Submodule.finrank_eq_zero.mp
        rw [← Matrix.rank_eq_finrank_span_cols]
        exact hr0
      have hmem : M.col j ∈ Submodule.span ℝ (Set.range M.col) :=
        Submodule.subset_span ⟨j, rfl⟩
      rw [hbot] at hmem
      have hz : M.col j = 0 := by simpa using hmem
      have hz' := congrFun hz i
      simpa [Matrix.col_apply] using hz'
    refine ⟨1, Nat.one_pos, fun _ => Finset.univ, fun _ => Finset.univ, fun _ => 0,
      ?_, ?_, ?_, ?_⟩
    · intro _; exact Or.inl rfl
    · intro _ i _ j _; exact hM i j
    · intro i j; exact ⟨⟨0, Nat.zero_lt_one⟩, Finset.mem_univ i, Finset.mem_univ j⟩
    · rw [hr0, Nat.cast_zero]
      have hz : Real.rpow (0 : ℝ) (49999 / 100000 : ℝ) = 0 :=
        Real.zero_rpow (by norm_num)
      have h1 : Real.rpow (2 : ℝ) 0 = 1 := Real.rpow_zero 2
      rw [hz, mul_zero, h1]
      norm_num
  · have hrpos : 1 ≤ M.rank := by omega
    obtain ⟨basis, hbasis, hspan, _⟩ :=
      Submodule.exists_fun_fin_finrank_span_eq ℝ (Set.range M.col)
    choose column hcolumn using hbasis
    let d := Module.finrank ℝ (Submodule.span ℝ (Set.range M.col))
    have hd : d = M.rank := (Matrix.rank_eq_finrank_span_cols M).symm
    let code (i : Fin m) (k : Fin d) : Bool := decide (M i (column k) = 1)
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
    let A (w : Fin d → Bool) : Finset (Fin m) := Finset.univ.filter (fun i => code i = w)
    let B (w : Fin d → Bool) (b : Bool) : Finset (Fin n) :=
      Finset.univ.filter (fun j => ∀ i ∈ A w, decide (M i j = 1) = b)
    have hmono : ∀ (w : Fin d → Bool) (b : Bool) (i : Fin m) (j : Fin n),
        i ∈ A w → j ∈ B w b → M i j = (if b then (1 : ℝ) else 0) := by
      intro w b i j hi hj
      have hb : decide (M i j = 1) = b := (Finset.mem_filter.mp hj).2 i hi
      rcases hbool i j with h0 | h1
      · have hb' : b = false := by simpa [h0] using hb
        subst hb'; simp [h0]
      · have hb' : b = true := by simpa [h1] using hb
        subst hb'; simp [h1]
    have hcov : ∀ (i : Fin m) (j : Fin n),
        ∃ (w : Fin d → Bool) (b : Bool), i ∈ A w ∧ j ∈ B w b := by
      intro i j
      refine ⟨code i, decide (M i j = 1), ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩
        intro i' hi'
        have hci : code i' = code i := (Finset.mem_filter.mp hi').2
        rw [same_row i' i hci j]
    let ι := (Fin d → Bool) × Bool
    let e : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
    refine ⟨Fintype.card ι, Fintype.card_pos,
      fun k => A (e.symm k).1, fun k => B (e.symm k).1 (e.symm k).2,
      fun k => if (e.symm k).2 then (1 : ℝ) else 0, ?_, ?_, ?_, ?_⟩
    · intro k
      dsimp only
      cases hb : (e.symm k).2 <;> simp
    · intro k i hi j hj
      exact hmono _ _ i j hi hj
    · intro i j
      obtain ⟨w, b, hi, hj⟩ := hcov i j
      refine ⟨e ⟨w, b⟩, ?_, ?_⟩
      · simpa using hi
      · simpa using hj
    · have hcard : Fintype.card ι = 2 ^ (M.rank + 1) := by
        simp only [ι, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
          hd, pow_succ]
      have hexp : ((M.rank + 1 : ℕ) : ℝ) ≤ C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ) := by
        have hr1 : (1 : ℝ) ≤ (M.rank : ℝ) := by exact_mod_cast hrpos
        have hcap' : (M.rank : ℝ) ≤ 100 := by exact_mod_cast hcap
        have hpow : 1 ≤ (M.rank : ℝ).rpow (49999 / 100000 : ℝ) :=
          Real.one_le_rpow hr1 (by norm_num)
        have hC0 : (0 : ℝ) ≤ C := by linarith
        have h1 : ((M.rank + 1 : ℕ) : ℝ) ≤ 101 := by push_cast; linarith
        nlinarith
      have hle : (2 : ℝ) ^ (M.rank + 1 : ℕ) ≤
          (2 : ℝ) ^ (C * (M.rank : ℝ).rpow (49999 / 100000 : ℝ)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      rw [hcard, Nat.cast_pow]
      exact hle
