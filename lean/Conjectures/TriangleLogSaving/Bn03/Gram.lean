import Conjectures.TriangleLogSaving.Bn03.Spacing

/-!
The averaging interval may depend on the coefficient being extracted.
Products of cut-off waves live on intersections of intervals, where the
same separation estimate applies.
-/
noncomputable section
namespace WindowBN
open VariationBI MeasureTheory

def window (X : ℕ) := Set.Ioc (-(9/10)*(X : ℝ)) (9/10*(X : ℝ))

def packet (S : Finset ℕ) (l r : ℕ → ℝ) (b : ℕ → ℂ) (t : ℝ) : ℂ :=
  ∑ n ∈ S, b n * (Set.Ioc (l n) (r n)).indicator (wave n) t

private def entry (l r : ℕ → ℝ) (b : ℕ → ℂ) (n m : ℕ) : ℝ → ℂ :=
  fun t => (b n * star (b m)) *
    (Set.Ioc (max (l n) (l m)) (min (r n) (r m))).indicator
      (fun u => wave n u * star (wave m u)) t

private lemma packet_sq (S : Finset ℕ) (l r : ℕ → ℝ) (b : ℕ → ℂ) (t : ℝ) :
    ((‖packet S l r b t‖^2 : ℝ) : ℂ) =
      ∑ n ∈ S, ∑ m ∈ S, entry l r b n m t := by
  rw [Complex.sq_norm, ← Complex.mul_conj, packet, map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold entry
  rw [← Set.Ioc_inter_Ioc]
  by_cases hn : t ∈ Set.Ioc (l n) (r n) <;> by_cases hm : t ∈ Set.Ioc (l m) (r m) <;>
    simp only [Set.indicator, Set.mem_inter_iff, hn, hm, and_self, and_false, false_and,
      ↓reduceIte, Complex.star_def, map_mul, map_zero, zero_mul, mul_zero]
  ring

private lemma entry_int (l r : ℕ → ℝ) (b : ℕ → ℂ) (n m X : ℕ) :
    Integrable (entry l r b n m) (volume.restrict (window X)) := by
  unfold entry
  refine Integrable.const_mul ?_ _
  refine Integrable.indicator ?_ measurableSet_Ioc
  have hc : Continuous (fun t => wave n t * star (wave m t)) := by unfold wave; fun_prop
  exact hc.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self

private lemma entry_est {X n m : ℕ} (hn : n ∈ Finset.Icc 1 X)
    (hm : m ∈ Finset.Icc 1 X) (l r : ℕ → ℝ) (b : ℕ → ℂ) :
    (∫ t in window X, entry l r b n m t).re ≤
      (2 * (X:ℝ)) * (‖b n‖^2 * spacing n m + ‖b m‖^2 * spacing m n) := by
  refine (Complex.re_le_norm _).trans ?_
  unfold entry window
  rw [integral_const_mul, setIntegral_indicator measurableSet_Ioc, Set.Ioc_inter_Ioc,
    norm_mul, norm_mul, norm_star, spacing_comm m n]
  have hl : -(X : ℝ) ≤ max (-(9/10)*(X:ℝ)) (max (l n) (l m)) :=
    le_max_of_le_left (by linarith [Nat.cast_nonneg (α := ℝ) X])
  have hu : min (9/10*(X:ℝ)) (min (r n) (r m)) ≤ (X:ℝ) :=
    min_le_of_left_le (by linarith [Nat.cast_nonneg (α := ℝ) X])
  refine (mul_le_mul_of_nonneg_left (cross_bound hn hm _ _ hl hu) (by positivity)).trans ?_
  have h := mul_nonneg (mul_nonneg (Nat.cast_nonneg (α := ℝ) X) (spacing_pos n m).le)
    (sq_nonneg (‖b n‖ - ‖b m‖))
  linarith only [h]

private lemma entry_sum {S : Finset ℕ} {X : ℕ} (hS : S ⊆ Finset.Icc 1 X)
    (l r : ℕ → ℝ) (b : ℕ → ℂ) :
    (∑ n ∈ S, ∑ m ∈ S, (∫ t in window X, entry l r b n m t).re) ≤
      8 * (X:ℝ) * height X * (∑ n ∈ S, ‖b n‖^2) := by
  let g (n m : ℕ) := ‖b n‖^2 * spacing n m
  have hrow : (∑ n ∈ S, ∑ m ∈ S, g n m) ≤ 2 * height X * (∑ n ∈ S, ‖b n‖^2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun n hn => ?_
    unfold g
    rw [← Finset.mul_sum, mul_comm (2 * height X)]
    exact mul_le_mul_of_nonneg_left (spacing_sum hS hn) (sq_nonneg _)
  calc
    _ ≤ ∑ n ∈ S, ∑ m ∈ S, (2 * (X:ℝ)) * (g n m + g m n) :=
      Finset.sum_le_sum fun n hn => Finset.sum_le_sum fun m hm =>
        entry_est (hS hn) (hS hm) l r b
    _ = 2 * (X:ℝ) * ((∑ n ∈ S, ∑ m ∈ S, g n m) + (∑ n ∈ S, ∑ m ∈ S, g n m)) := by
      simp only [← Finset.mul_sum, Finset.sum_add_distrib]
      rw [Finset.sum_comm (f := fun n m => g m n)]
    _ ≤ _ := by linarith only [mul_le_mul_of_nonneg_left hrow (Nat.cast_nonneg (α := ℝ) X)]

theorem gram_window {S : Finset ℕ} {X : ℕ} (hS : S ⊆ Finset.Icc 1 X)
    (l r : ℕ → ℝ) (b : ℕ → ℂ) :
    IntegrableOn (fun t => ‖packet S l r b t‖^2) (window X) ∧
    (∫ t in window X, ‖packet S l r b t‖^2) ≤
      8 * (X:ℝ) * height X * (∑ n ∈ S, ‖b n‖^2) := by
  have hs (n : ℕ) : Integrable (fun t => ∑ m ∈ S, entry l r b n m t)
      (volume.restrict (window X)) :=
    integrable_finsetSum S (fun m _ => entry_int l r b n m X)
  constructor
  · have hi : Integrable (fun t => ((‖packet S l r b t‖^2 : ℝ) : ℂ))
        (volume.restrict (window X)) := by
      simp_rw [packet_sq]
      exact integrable_finsetSum S (fun n _ => hs n)
    exact hi.re
  · have he : ((∫ t in window X, ‖packet S l r b t‖^2 : ℝ) : ℂ) =
        ∑ n ∈ S, ∑ m ∈ S, ∫ t in window X, entry l r b n m t := by
      rw [← integral_complex_ofReal]
      simp_rw [packet_sq]
      rw [integral_finsetSum S (fun n _ => hs n)]
      exact Finset.sum_congr rfl fun n _ =>
        integral_finsetSum S (fun m _ => entry_int l r b n m X)
    have h := congrArg Complex.re he
    simp only [Complex.ofReal_re, Complex.re_sum] at h
    exact h.le.trans (entry_sum hS l r b)

end WindowBN
end
