import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubringLamCondition
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SumLeData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SubmoduleZMod

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction ENNRealIsDenseTheory
theorem _root_.Arithmetic.ScaleRegime.kLtPow (n : ℕ) {C₀ : ℕ} (h₀ : 10 ≤ C₀)
    [Arithmetic.ScaleRegime.Bd (n : ℝ)] : ∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (p : submoduleInProof_12 C₀ s.J) (k k' : ℕ), 1 ≤ k → k < k' →
    PairFilterLogUpdateCommData s ((p.1 : ℕ) ^ n) (s.logHeightLeFinrank_2 n C₀ k') (s.logHeightLeFinrank_2 n C₀ k) := by
  filter_upwards [Arithmetic.ScaleRegime.arithmeticSubIff n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := C₀) (by omega),
    Arithmetic.ScaleRegime.cBound 18 (Arithmetic.ScaleRegime.xLeSubring (by norm_num))] with
    s mulEqCard ⟨_, _, base⟩ hJImpl p k k' hk hk'
  have hJ1 : 1 ≤ s.J := by linarith
  have low : 18 * s.J ^ 5 ≤ s.algebraMapIdentity n C₀ :=
    calc 18 * s.J ^ 5 ≤ s.J * s.J ^ 5 := by gcongr
      _ = 1 * s.J ^ 6 := by ring
      _ ≤ (2 * s.J ^ C₀) ^ (n + 3) * s.J ^ 20 := by
          gcongr
          exacts [one_le_pow₀ (by linarith [one_le_pow₀ hJ1 (n := C₀)]), by norm_num]
      _ ≤ _ := base
  have one : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ := le_trans (by linarith [one_le_pow₀ hJ1 (n := 5)]) low
  have powBoundInProof_65 : ∀ i, 1 ≤ i → s.algebraMapIdentity n C₀ ≤ s.logHeightLeFinrank_2 n C₀ i := fun i hi =>
    (Nat.le_self_pow (by omega) _).trans (Nat.le_add_right _ _)
  refine ⟨s.leAddLeftLamIdentityLe _ _ _, s.leAddLeftLamIdentityLe _ _ _, fun X hX => (mulEqCard _ X (powBoundInProof_65 k' (by omega)) hX).2 p,
    fun Y hY => (mulEqCard _ Y (powBoundInProof_65 k hk) hY).2 p, ?_, ?_⟩
  · have pos : (0 : ℝ) < s.logHeightLeFinrank_2 n C₀ k' := by exact_mod_cast NeZero.pos _
    rw [inv_pow, div_le_iff₀ pos, ← div_eq_inv_mul, le_div_iff₀ (by positivity), Sc.logHeightLeFinrank_2, Sc.logHeightLeFinrank_2]
    push_cast
    have pow : (1 : ℝ) ≤ s.algebraMapIdentity n C₀ ^ k := one_le_pow₀ one
    calc _ ≤ 6 * (3 * (s.algebraMapIdentity n C₀ : ℝ) ^ k)   * s.J ^ 5 := by gcongr; linarith
      _ = (s.algebraMapIdentity n C₀ : ℝ) ^ k * (18 * s.J ^  5) := by ring
      _ ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k * s.algebraMapIdentity n C₀ := by gcongr
      _ ≤ (s.algebraMapIdentity n C₀ : ℝ) ^ k' := by rw [←   pow_succ]; exact pow_le_pow_right₀ one hk'
      _ ≤ _ := by linarith
  · rw [pow_succ, mul_left_comm]
    exact mul_le_of_le_one_right (by positivity) (by rw [← div_eq_mul_inv, div_le_one (by linarith)]; linarith)
end ArithmeticProofFramework.ResidueGeometry.ShareDistSmulTheory
