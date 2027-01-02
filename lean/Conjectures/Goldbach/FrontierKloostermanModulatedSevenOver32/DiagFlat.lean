import Conjectures.Goldbach.Watt1995MultiplicativeExceptionalMaassLargeSieve.WattTrace

noncomputable section

namespace WattDS

open Finset WattLocal
open Goldbach.Dyadic2k.HighModulus Goldbach.Dyadic2k.HighModulus.BilateralLocal
open scoped ContDiff ComplexConjugate

private lemma uniform_four_derivatives {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ) :
    ∃ H : ℝ, 0 < H ∧ ∀ u ∈ Set.Icc (-8 : ℝ) 8, ∀ j : ℕ, j ≤ 4 →
      ‖iteratedDeriv j φ u‖ ≤ H := by
  choose B hB using fun j : ℕ =>
    (isCompact_Icc (a := (-8 : ℝ)) (b := 8)).exists_bound_of_continuousOn
      (hf.continuous_iteratedDeriv j (by simp)).continuousOn
  have hb : 0 ≤ ∑ j ∈ range 5, |B j| := sum_nonneg fun _ _ => abs_nonneg _
  refine ⟨1 + ∑ j ∈ range 5, |B j|, by positivity, fun u hu j hj => ?_⟩
  refine (hB j u hu).trans ((le_abs_self _).trans ?_)
  exact (single_le_sum (f := fun i => |B i|) (fun i _ => abs_nonneg _)
    (mem_range.mpr (show j < 5 by omega))).trans (le_add_of_nonneg_left zero_le_one)

def diagonalScale (Y : ℝ) : ℝ := (1000 * Y)⁻¹

private lemma diagonal_scale_log {Y : ℝ} (hY : 1 ≤ Y) :
    1 + |Real.log (diagonalScale Y)| ≤ (1 + Real.log 1000) * (1 + Real.log (2 * Y)) := by
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hlog : 0 ≤ Real.log (1000 * Y) := Real.log_nonneg (by linarith)
  have hlt := Real.log_le_log hy (show Y ≤ 2 * Y by linarith)
  have ht : 0 ≤ Real.log (2 * Y) := Real.log_nonneg (by linarith)
  have hc : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
  rw [diagonalScale, Real.log_inv, abs_neg, abs_of_nonneg hlog,
    Real.log_mul (by norm_num : (1000 : ℝ) ≠ 0) hy.ne']
  linarith [mul_nonneg hc ht]

theorem flat_diagonal {K : ℝ} (hK : 0 < K) (hflat : FlatTrace K)
    {N n : ℕ} (hN : 0 < N) (hn : 0 < n)
    {φ : ℝ → ℂ} (hf : ContDiff ℝ ∞ φ) (hs : Function.support φ ⊆ Set.Icc (-8 : ℝ) 8) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Y : ℝ), 1 ≤ Y →
      ‖geom 1 N 1 (fun w => φ (Real.log (w / diagonalScale Y))) n n‖ ≤
        C * (1 + Real.log (2 * Y)) := by
  obtain ⟨H,hH,hb⟩ := uniform_four_derivatives hf
  have hd : Dyad n {n} := by
    refine ⟨hn, fun m hm => ?_⟩
    obtain rfl := mem_singleton.mp hm
    omega
  let E := Real.sqrt (bandEnergy N n {n} (fun _ => 1))
  have hE : 0 ≤ E := Real.sqrt_nonneg _
  have hl : 0 ≤ Real.log 1000 := Real.log_nonneg (by norm_num)
  refine ⟨K * H * (1 + Real.log 1000) * 2^4 * E * E + 1, by positivity, fun Y hY => ?_⟩
  have hy : 0 < Y := zero_lt_one.trans_le hY
  have hx : 0 < diagonalScale Y := by unfold diagonalScale; positivity
  have hx1 : diagonalScale Y ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  have hL : 0 ≤ 1 + Real.log (2 * Y) :=
    add_nonneg zero_le_one (Real.log_nonneg (by linarith))
  have ht := hflat (r := 1) (s := N) (ε := 1) one_pos hN (Nat.coprime_one_left _)
    (by norm_num) hx hH.le hf hs hb hd hd (fun _ => 1) (fun _ => 1)
  simp only [sum_singleton, map_one, one_mul] at ht
  refine ht.trans ?_
  calc
    _ ≤ K * H * ((1 + Real.log 1000) * (1 + Real.log (2 * Y))) * 2^4 * E * E := by
      change K * H * _ * _ * E * E ≤ _
      gcongr
      · exact diagonal_scale_log hY
      · linarith
    _ = K * H * (1 + Real.log 1000) * 2^4 * E * E * (1 + Real.log (2 * Y)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hL

theorem geomTerm_diagonal {N c q : ℕ} [NeZero q] (e : N * c = q)
    (φ : ℝ → ℂ) (n : ℕ) :
    geomTerm 1 N c 1 φ n n =
      φ (4 * Real.pi * Real.sqrt ((n : ℝ) * n) / q) *
        kloostermanSum q n n / (q : ℝ) := by
  subst q
  have hc := Nat.coprime_one_left (N*c)
  rw [geomTerm, dite_eq_left (And.intro hc (NeZero.ne (N*c)))]
  have hu : ZMod.unitOfCoprime 1 hc = 1 := Units.ext (by simp)
  simp only [Nat.cast_one, Real.sqrt_one, mul_one, hu, inv_one, Units.val_one, Int.cast_one,
    one_mul]

end WattDS
