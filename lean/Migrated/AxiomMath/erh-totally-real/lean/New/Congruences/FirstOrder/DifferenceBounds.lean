import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Liouville
import New.Congruences.FirstOrder.EulerTransform

/-!
# Bounds for the Euler-transformed sequence by a derivative

Part (b) of prerequisite DR-2 of the Shintani–Cassou-Noguès route to `ERH.DeligneRibetInput`, in
the abstract form that needs no formula for the derivatives:

* `New.OddPart.CassouNogues.eulerSeq_eq_fwdDiff`: for a function `g` on the real line and
  `k ≤ m`, `eulerSeq (j ↦ g j) k m` is the `k`-th forward difference of `g` at `m - k`;
* `New.OddPart.CassouNogues.norm_fwdDiff_iter_le`: the iterated mean value inequality. If
  `G 0, G 1, …, G k` are successive derivatives on `[y, y + k]` and `‖G k‖ ≤ M` there, then the
  `k`-th forward difference of `G 0` at `y` has norm at most `M`;
* `New.OddPart.CassouNogues.norm_eulerSeq_le`: both together.

* `New.OddPart.CassouNogues.norm_eulerSeq_le_of_differentiableOn`: for `g` holomorphic on a
  half-plane `Re w > -c` and bounded by `B` on the discs of radius `(t + c) / 2` about the points
  `t ∈ [m - k, m]`, `‖eulerSeq (j ↦ g j) k m‖ ≤ k! · B · (2 / (m - k + c)) ^ k` (Cauchy's estimate
  for the `k`-th derivative).

To apply the last statement to `g(w) = ∏_τ (a_τ w + b_τ) ^ (-s)` one needs the elementary bound
`‖g(w)‖ ≤ A(s) · (t + c) ^ (-r · Re s)` on those discs; that step is not in this file.
-/

namespace New.OddPart.CassouNogues

/-- For a function on the real line, the Euler-transformed sequence is a forward difference. -/
lemma eulerSeq_eq_fwdDiff (g : ℝ → ℂ) (k m : ℕ) (hm : k ≤ m) :
    eulerSeq (fun j : ℕ ↦ g (j : ℝ)) k m = ((fwdDiff (1 : ℝ))^[k] g) ((m : ℝ) - (k : ℝ)) := by
  induction k generalizing m with
  | zero => simp [eulerSeq_zero]
  | succ k ih =>
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have h1 : (((j + 1 : ℕ) : ℝ) - (k : ℝ)) = (((j + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) + 1 := by
      push_cast; ring
    have h2 : ((j : ℝ) - (k : ℝ)) = (((j + 1 : ℕ) : ℝ) - ((k + 1 : ℕ) : ℝ)) := by
      push_cast; ring
    rw [eulerSeq_succ_succ, ih (j + 1) (by omega), ih j (by omega),
      Function.iterate_succ_apply', h1, h2]
    rfl

/-- **The iterated mean value inequality.** If `G (j + 1)` is the derivative of `G j` on
`[y, y + k]` for every `j < k`, and `‖G k‖ ≤ M` on `[y, y + k]`, then the `k`-th forward difference
of `G 0` at `y` has norm at most `M`. -/
theorem norm_fwdDiff_iter_le (k : ℕ) (G : ℕ → ℝ → ℂ) (y M : ℝ)
    (hderiv : ∀ j, j < k → ∀ t ∈ Set.Icc y (y + k), HasDerivAt (G j) (G (j + 1) t) t)
    (hM : ∀ t ∈ Set.Icc y (y + k), ‖G k t‖ ≤ M) :
    ‖((fwdDiff (1 : ℝ))^[k] (G 0)) y‖ ≤ M := by
  induction k generalizing G with
  | zero => simpa using hM y (by simp)
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    refine ih (fun j ↦ fwdDiff (1 : ℝ) (G j)) (fun j hj t ht ↦ ?_) (fun t ht ↦ ?_)
    · have ht1 : t + 1 ∈ Set.Icc y (y + ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
      have ht0 : t ∈ Set.Icc y (y + ((k + 1 : ℕ) : ℝ)) := by
        push_cast
        exact ⟨ht.1, by linarith [ht.2]⟩
      have d1 := (hderiv j (by omega) (t + 1) ht1).comp_add_const t 1
      have d0 := hderiv j (by omega) t ht0
      exact d1.sub d0
    · have hsub : Set.Icc t (t + 1) ⊆ Set.Icc y (y + ((k + 1 : ℕ) : ℝ)) := by
        intro x hx
        push_cast
        exact ⟨by linarith [ht.1, hx.1], by linarith [ht.2, hx.2]⟩
      have key := norm_image_sub_le_of_norm_deriv_le_segment' (f := G k) (f' := G (k + 1))
        (a := t) (b := t + 1) (C := M)
        (fun x hx ↦ (hderiv k (by omega) x (hsub hx)).hasDerivWithinAt)
        (fun x hx ↦ hM x (hsub (Set.Ico_subset_Icc_self hx))) (t + 1) (by simp)
      simpa [fwdDiff] using key

/-- The Euler-transformed sequence of the values of a function on `ℕ` is bounded by its `k`-th
derivative on `[m - k, m]`. -/
theorem norm_eulerSeq_le (k m : ℕ) (hm : k ≤ m) (G : ℕ → ℝ → ℂ) (M : ℝ)
    (hderiv : ∀ j, j < k → ∀ t ∈ Set.Icc ((m : ℝ) - k) m, HasDerivAt (G j) (G (j + 1) t) t)
    (hM : ∀ t ∈ Set.Icc ((m : ℝ) - k) m, ‖G k t‖ ≤ M) :
    ‖eulerSeq (fun j : ℕ ↦ G 0 (j : ℝ)) k m‖ ≤ M := by
  rw [eulerSeq_eq_fwdDiff (G 0) k m hm]
  refine norm_fwdDiff_iter_le k G _ M (fun j hj t ht ↦ ?_) (fun t ht ↦ ?_)
  · exact hderiv j hj t (by simpa using ht)
  · exact hM t (by simpa using ht)

lemma differentiableOn_iteratedDeriv {U : Set ℂ} (hU : IsOpen U) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g U) (j : ℕ) : DifferentiableOn ℂ (iteratedDeriv j g) U := by
  induction j with
  | zero => simpa [iteratedDeriv_zero] using hg
  | succ j ih =>
    rw [iteratedDeriv_succ]
    exact ih.deriv hU

/-- **Cauchy's estimate for the Euler-transformed sequence.** -/
theorem norm_eulerSeq_le_of_differentiableOn (g : ℂ → ℂ) (c : ℝ)
    (hg : DifferentiableOn ℂ g {w : ℂ | -c < w.re}) (k m : ℕ) (hm : k ≤ m)
    (hc : 0 < (m : ℝ) - k + c) (B : ℝ)
    (hB : ∀ t ∈ Set.Icc ((m : ℝ) - k) m, ∀ w : ℂ, ‖w - (t : ℂ)‖ ≤ (t + c) / 2 → ‖g w‖ ≤ B) :
    ‖eulerSeq (fun j : ℕ ↦ g ((j : ℝ) : ℂ)) k m‖ ≤
      k.factorial * B * (2 / ((m : ℝ) - k + c)) ^ k := by
  have hU : IsOpen {w : ℂ | -c < w.re} := isOpen_lt continuous_const Complex.continuous_re
  have hmem : ∀ t ∈ Set.Icc ((m : ℝ) - k) m, (t : ℂ) ∈ {w : ℂ | -c < w.re} := fun t ht ↦ by
    simp only [Set.mem_ofPred_eq, Complex.ofReal_re]
    linarith [ht.1]
  have h0 := norm_eulerSeq_le k m hm (fun j t ↦ iteratedDeriv j g (t : ℂ))
    (k.factorial * B * (2 / ((m : ℝ) - k + c)) ^ k) (fun j _ t ht ↦ ?_) (fun t ht ↦ ?_)
  · simpa [iteratedDeriv_zero] using h0
  · have hd : DifferentiableAt ℂ (iteratedDeriv j g) (t : ℂ) :=
      (differentiableOn_iteratedDeriv hU hg j).differentiableAt (hU.mem_nhds (hmem t ht))
    have h := hd.hasDerivAt
    rw [← iteratedDeriv_succ] at h
    exact h.comp_ofReal
  · have hR : 0 < (t + c) / 2 := by linarith [ht.1]
    have hball : Metric.closedBall (t : ℂ) ((t + c) / 2) ⊆ {w : ℂ | -c < w.re} := by
      intro w hw
      have h1 : |w.re - t| ≤ (t + c) / 2 := by
        have h2 := Complex.abs_re_le_norm (w - (t : ℂ))
        simp only [Complex.sub_re, Complex.ofReal_re] at h2
        have h3 : ‖w - (t : ℂ)‖ ≤ (t + c) / 2 := by
          rw [← dist_eq_norm]
          exact Metric.mem_closedBall.1 hw
        exact h2.trans h3
      simp only [Set.mem_ofPred_eq]
      have h4 := (abs_le.1 h1).1
      linarith [ht.1]
    have key := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le k hR
      (hg.diffContOnCl_ball hball) (C := B) (fun z hz ↦ hB t ht z (by
        have h5 : dist z (t : ℂ) = (t + c) / 2 := hz
        rw [← dist_eq_norm, h5]))
    have hB0 : 0 ≤ B := (norm_nonneg _).trans (hB t ht (t : ℂ) (by simpa using hR.le))
    have htc : 0 < t + c := by linarith [ht.1]
    calc ‖iteratedDeriv k g (t : ℂ)‖ ≤ k.factorial * B / ((t + c) / 2) ^ k := key
      _ = k.factorial * B * (2 / (t + c)) ^ k := by
          rw [div_eq_mul_inv, ← inv_pow, inv_div]
      _ ≤ k.factorial * B * (2 / ((m : ℝ) - k + c)) ^ k := by
          have h2 : 2 / (t + c) ≤ 2 / ((m : ℝ) - k + c) :=
            div_le_div_of_nonneg_left (by norm_num) hc (by linarith [ht.1])
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (div_nonneg (by norm_num) htc.le) h2 k)
            (mul_nonneg (Nat.cast_nonneg _) hB0)

end New.OddPart.CassouNogues
