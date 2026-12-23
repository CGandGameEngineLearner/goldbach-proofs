import Conjectures.TriangleLogSaving.Bn03.Block

/-! The margin below 1/4 pays for all three logarithms. Summing on
quarter scales costs a factor two, uniformly in the generating set. -/
noncomputable section
namespace WindowBN
open VariationBI

private lemma log_power {x ε : ℝ} (hx : 1 ≤ x) (he : 0 < ε) :
    height x ≤ (2 + 1/ε) * x^ε := by
  have hp : 0 < x := by linarith
  have h1 := Real.log_le_log (by positivity : 0 < 1+x) (show 1+x ≤ 2*x by linarith)
  rw [Real.log_mul (by norm_num) hp.ne'] at h1
  have h2 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  have h3 := Real.log_le_rpow_div hp.le he
  have h4 := Real.one_le_rpow hx he.le
  unfold height
  rw [add_mul, div_mul_eq_mul_div, one_mul]
  linarith only [h1,h2,h3,h4]

theorem absorb {σ : ℝ} (hs : σ < 1/4) (C K : ℝ) (hC : 0 < C) (hK : 0 < K) :
    ∃ A : ℝ, 0 < A ∧ ∀ X : ℕ, 1 ≤ X →
      C * ((X:ℝ)^σ)^2 * height X * (K * height X)^2 ≤ A * Real.sqrt X := by
  let ε := (1/2 - 2*σ)/3
  have he : 0 < ε := by unfold ε; linarith
  refine ⟨C*K^2*(2+1/ε)^3, by positivity, ?_⟩
  intro X hx
  have hx1 : 1 ≤ (X:ℝ) := by exact_mod_cast hx
  have hp : 0 < (X:ℝ) := by linarith
  have hpow : ((X:ℝ)^σ)^2 * ((X:ℝ)^ε)^3 = Real.sqrt X := by
    rw [sq, pow_succ _ 2, sq, ← Real.rpow_add hp, ← Real.rpow_add hp,
      ← Real.rpow_add hp, ← Real.rpow_add hp, Real.sqrt_eq_rpow]
    congr 1
    unfold ε
    ring
  have hh := zero_le_one.trans (height_ge_one (Nat.cast_nonneg (α := ℝ) X))
  calc
    _ = C*K^2*((X:ℝ)^σ)^2 * (height X)^3 := by ring
    _ ≤ C*K^2*((X:ℝ)^σ)^2 * ((2+1/ε) * (X:ℝ)^ε)^3 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hh (log_power hx1 he) _) (by positivity)
    _ = _ := by rw [← hpow]; ring

private def majorant (n : ℕ) : ℝ :=
  (∑ p ∈ Finset.Icc 2 n, |Real.log (p:ℝ)|) + |ArithmeticFunction.vonMangoldt n|

private theorem majorant_le (P : ℕ → Bool) (n : ℕ) : |delta P n| ≤ majorant n := by
  unfold delta majorant
  refine (abs_sub _ _).trans (add_le_add ?_ le_rfl)
  unfold weight
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  split
  · exact le_rfl
  · simp

private theorem short (P : ℕ → Bool) {X T : ℕ} (hx : X ≤ T) :
    (∑ n ∈ Finset.Ioc 0 X, |delta P n|) ≤ ∑ n ∈ Finset.Ioc 0 T, majorant n := by
  refine (Finset.sum_le_sum fun n _ => majorant_le P n).trans ?_
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc le_rfl hx) ?_
  intro n _ _
  exact (abs_nonneg _).trans (majorant_le P n)

private lemma sqrt_quarter (X : ℕ) :
    Real.sqrt (↑(X/4 : ℕ) : ℝ) ≤ Real.sqrt X / 2 := by
  have h : (↑(X/4 : ℕ) : ℝ)*4 ≤ X := by exact_mod_cast Nat.div_mul_le_self X 4
  rw [Real.sqrt_le_iff]
  exact ⟨by positivity, by nlinarith only [h, Real.sq_sqrt (Nat.cast_nonneg (α:=ℝ) X)]⟩

theorem sum_scales (T : ℕ) (A : ℝ) (hA : 0 < A) :
    ∃ B : ℝ, 0 < B ∧ ∀ (N : ℕ) (P : ℕ → Bool),
      (∀ X : ℕ, T < X → X ≤ N →
        (∑ n ∈ band X, |delta P n|) ≤ A * Real.sqrt X) →
      (∑ n ∈ Finset.Icc 1 N, |delta P n|) ≤ B * Real.sqrt N := by
  let D := ∑ n ∈ Finset.Ioc 0 T, majorant n
  have hd : 0 ≤ D := Finset.sum_nonneg fun n _ =>
    (abs_nonneg _).trans (majorant_le (fun _ => false) n)
  let B := D + 2*A
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B, hB, ?_⟩
  intro N P hb
  have aux (X : ℕ) (hX : X ≤ N) :
      (∑ n ∈ Finset.Ioc 0 X, |delta P n|) ≤ B * Real.sqrt X := by
    induction X using Nat.strong_induction_on with
    | ind X ih =>
      rcases Nat.eq_zero_or_pos X with rfl|hx
      · simp
      rcases le_or_gt X T with ht|ht
      · have he : 1 ≤ Real.sqrt (X:ℝ) := Real.one_le_sqrt.mpr (by exact_mod_cast hx)
        exact (short P ht).trans ((show D ≤ B by unfold B; linarith).trans
          (le_mul_of_one_le_right hB.le he))
      have hq : X/4 < X := by omega
      rw [← Finset.sum_Ioc_consecutive _ (Nat.zero_le (X/4)) hq.le]
      refine (add_le_add (ih _ hq (hq.le.trans hX)) (hb X ht hX)).trans ?_
      have hlow := mul_le_mul_of_nonneg_left (sqrt_quarter X) hB.le
      have hmore := mul_nonneg hd (Real.sqrt_nonneg (X:ℝ))
      unfold B at *
      linarith only [hlow, hmore]
  have eq : Finset.Icc 1 N = Finset.Ioc 0 N := by
    ext n
    simp only [Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [eq]
  exact aux N le_rfl

end WindowBN
end
