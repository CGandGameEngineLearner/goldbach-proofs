import Conjectures.Collatz.PeakSuffix
import Conjectures.Collatz.PeakLog
import Mathlib.Tactic.Positivity

/-
The suffix bound and logarithmic identity are the two verified Collatz
lemmas PeakSuffix and PeakLog. We combine them at the same endpoint n,
following the peak route of Esythium (L-collatz-peak-ascent).
-/

theorem Conjectures.Collatz.PeakAscent : (by
  classical
  exact (let T : ℕ → ℕ := fun x => if x % 2 = 0 then x / 2 else (3 * x + 1) / 2; let Tn : ℕ → ℕ → ℕ := fun k x => Nat.rec (motive := fun _ => ℕ) x (fun _ y => T y) k; let O : ℕ → ℕ → Finset ℕ := fun t x => (Finset.range t).filter (fun i => Tn i x % 2 = 1); let W : ℕ → ℕ → ℕ := fun t x => (O t x).card; let a : ℝ := Real.log 3 / Real.log 2; let D : ℕ → ℕ → ℝ := fun t x => (t : ℝ) - a * (W t x : ℝ); let f : ℕ → ℝ → ℕ → ℝ := fun x d i => a * (W i x : ℝ) - (1 + d) * (i : ℝ); let S : ℕ → ℝ → ℕ → Finset ℕ := fun x d n => (Finset.range n).filter (fun i => ∀ j ∈ Finset.Icc i n, f x d i ≤ f x d j); ∀ x A n : ℕ, ∀ d : ℝ, x ≥ 1 → A > 0 → Tn A x = x → n ≤ A → 0 ≤ d → d < a - 1 → (∀ i ∈ S x d n, Tn i x % 2 = 1) ∧ (Real.log (Nat.cast (Tn n x) : ℝ) - Real.log (x : ℝ)) / Real.log 2 ≤ D A x + d * (n : ℝ) + (a - 1 - d) * ((S x d n).card : ℝ))) := by
  classical
  intro T Tn O W a D f S x A n d hx _hA hret hn hd hda
  -- A nonnegative increment can occur only at an odd input.
  have step (i : ℕ) :
      f x d (i + 1) - f x d i ≤ a - 1 - d ∧
      (f x d i ≤ f x d (i + 1) → Tn i x % 2 = 1) := by
    have ins : O (i + 1) x =
        if Tn i x % 2 = 1 then insert i (O i x) else O i x := by
      dsimp only [O]
      rw [Finset.range_add_one, Finset.filter_insert]
    by_cases h : Tn i x % 2 = 1
    · have fresh : i ∉ O i x := by simp [O]
      have hw : W (i + 1) x = W i x + 1 := by
        dsimp only [W]
        rw [ins, ite_eq_left h, Finset.card_insert_of_notMem fresh]
      refine ⟨?_, fun _ => h⟩
      dsimp only [f]
      rw [hw, Nat.cast_add, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)
    · have hw : W (i + 1) x = W i x := by
        dsimp only [W]
        rw [ins, ite_eq_right h]
      have diff : f x d (i + 1) - f x d i = -(1 + d) := by
        dsimp only [f]
        rw [hw, Nat.cast_add, Nat.cast_one]
        ring
      constructor
      · linarith only [diff, hd, hda]
      · intro hinc
        exfalso
        linarith only [diff, hd, hinc]
  constructor
  · intro i hi
    obtain ⟨hi', hmin⟩ := Finset.mem_filter.mp hi
    exact (step i).2 (hmin (i + 1)
      (Finset.mem_Icc.mpr ⟨Nat.le_succ i, Finset.mem_range.mp hi'⟩))
  · have hs : f x d n - f x d 0 ≤ (a - 1 - d) * ((S x d n).card : ℝ) :=
      Conjectures.Collatz.PeakSuffix n (f x d) (a - 1 - d)
        (sub_nonneg.mpr hda.le) (fun i _ => (step i).1)
    have fzero : f x d 0 = 0 := by simp [f, W, O]
    have relate : f x d n + d * (n : ℝ) = -D n x := by
      dsimp only [f, D]
      ring
    -- The correction for an initial segment cannot exceed the full-period correction.
    let cost (i : ℕ) : ℝ := Real.log (1 + 1 / (3 * (Tn i x : ℝ)))
    have logeq (k : ℕ) : Real.log (Tn k x : ℝ) - Real.log (x : ℝ) +
        D k x * Real.log 2 = ∑ i ∈ O k x, cost i :=
      Conjectures.Collatz.PeakLog x k hx
    have sub : O n x ⊆ O A x := by
      intro i hi
      obtain ⟨hr, ho⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.range_mono hn hr, ho⟩
    have hsum : ∑ i ∈ O n x, cost i ≤ ∑ i ∈ O A x, cost i := by
      apply Finset.sum_le_sum_of_subset_of_nonneg sub
      intro i _ _
      exact Real.log_nonneg (le_add_of_nonneg_right (by positivity))
    have last := logeq A
    rw [hret, sub_self, zero_add] at last
    have bound : (Real.log (Tn n x : ℝ) - Real.log (x : ℝ)) / Real.log 2 ≤
        D A x - D n x := by
      apply (div_le_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
      rw [sub_mul]
      linarith only [logeq n, hsum, last]
    linarith only [bound, hs, relate, fzero]
