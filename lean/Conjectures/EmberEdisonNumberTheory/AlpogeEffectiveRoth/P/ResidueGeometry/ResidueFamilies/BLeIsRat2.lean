import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueFamilies.SumLeData2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SitesLam2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SumLeData
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.GoodRuleTowers.RenamingSubgroup

section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.Lift
variable [Arithmetic.ScaleRegime.subringInProof]
open RadialMetricAction IsCompleteCAT0
section Cone
variable {X : Type} [MetricSpace X] [RadialMetricAction X] [IsCompleteCAT0 X] [MulAction mixedRenamingGroup X] [IsIsometricSMul mixedRenamingGroup X]
  [SMulCommClass mixedRenamingGroup ℝ≥0 X]
end Cone
variable {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {C₀ : ℕ}
private theorem powBoundInProof_183 {l R N : ℝ} {c : ℕ} (hl : 3 ≤ l) (h0 : 0 ≤ R) (hR : R ≤ l ^ c)
    (hN : l ^ (5 * c + 1) ≤ N) : 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ (l⁻¹ ^ c) ^ 2 := by
  have hAlgebraMapNeZero : 0 < l := by linarith
  have inlInr : 0 < N := lt_of_lt_of_le (by positivity) hN
  calc 3 * (R ^ 2 / N) / l⁻¹ ^ c ≤ l * ((l ^ c) ^ 2 / l ^ (5 * c + 1)) / l⁻¹ ^ c := by gcongr
    _ = (l⁻¹ ^ c) ^ 2 := by
      simp only [inv_pow]
      field_simp
      ring
theorem _root_.Arithmetic.ScaleRegime.bLeIsRat_2 (hA : NumberFieldAlgebraMapCondition d C) (h₀ : 10 ≤ C₀) (c : ℕ)
    [Arithmetic.ScaleRegime.Bd (C : ℝ)] (hAddLeArithmetic : 30 * c + 19 ≤ Arithmetic.ScaleRegime.subringInProof.be) : ∃ C' : ℕ, C' = 30 * c + 17 ∧ (∀ᶠ s : Sc in Arithmetic.ScaleRegime.subIff_2, ∀ (S : Subgroup mixedRenamingGroup) [Finite S]
    (v : A.M.F) (R B : ℝ), IsRat d v R B → R ≤ s.lam ^ c → B ≤ 2 * s.J ^ 2 →
    ∃ w, IsRat d w (R + 1) (B + s.lam ^ C') ∧ dist w (projInProof S v) ≤ 2 * s.tiImpl c ∧
      EvalGtNcardCondition (2 * s.tiImpl c) fun p : submoduleInProof_12 C₀ s.J => dist (A.reduceFiltration p.1 w) (projInProof S (A.reduceFiltration p.1 v)) ≤ 2 * s.tiImpl c) := by
  obtain ⟨C', hArithmetic_2, hC'⟩ := Arithmetic.ScaleRegime.bLeIsRat_3 hA h₀ (5 * c + 2) (Arithmetic.ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))
  refine ⟨C', by omega, ?_⟩
  filter_upwards [hC',
    Arithmetic.ScaleRegime.cLeLam 3 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)),
    Arithmetic.ScaleRegime.antitoneStrictBound] with s mean hl ⟨_, _, pos, anti⟩ S _ v R B hvImpl hR hB
  clear hAddLeArithmetic hArithmetic_2
  have := Fintype.ofFinite S
  have h1 : 1 ≤ s.lam := by linarith
  set N := ⌈s.lam ^ (5 * c + 1)⌉₊
  have low : s.lam ^ (5 * c + 1) ≤ N := Nat.le_ceil _
  have hN : 0 < N := Nat.ceil_pos.2 (by positivity)
  have up : (N : ℝ) ≤ s.lam ^ (5 * c + 2) := by
    have : (N : ℝ) < s.lam ^ (5 * c + 1) + 1 := Nat.ceil_lt_add_one (by positivity)
    have : 1 ≤ s.lam ^ (5 * c + 1) := one_le_pow₀ h1
    rw [pow_succ s.lam (5 * c + 1)]
    nlinarith
  have hv0Impl : radius v ≤ R := (hvImpl.range.filterLeB A.mass).1
  have small := powBoundInProof_183 hl ((valueNonneg v).trans hv0Impl) hR low
  have hOneBound_28 : s.tiImpl c ≤ 1 := by simpa [Sc.tiImpl] using anti (Nat.zero_le c)
  have hAddEqAnti : s.tiImpl (5 * c + 2) ≤ s.tiImpl c := anti (by omega)
  obtain ⟨θ, hθ, hPMembership_2⟩ := EvalGtNcardCondition.choice (C₀ := C₀) (J := s.J) (ε' := 0)
    (fun θ : Fin N → S => dist (spanToList (liftInProof_7 θ v) N) (projInProof S v) ^ 2)
    (fun θ p => dist (spanToList (liftInProof_7 θ (A.reduceFiltration p.1 v)) N) (projInProof S (A.reduceFiltration p.1 v)) ^ 2)
    (fun _ => sq_nonneg _) (fun _ _ => sq_nonneg _) (distLePow S hv0Impl hN) (pos c)
    (EvalGtNcardCondition.filterCondition le_rfl fun p => distLePow S ((resIdentity_2 p.1 v).2.trans_le hv0Impl) hN)
  have rat : ∀ i < N, IsRat d (liftInProof_7 θ v i) R B := fun i hi => by
    rw [liftInProof_7, dite_eq_left hi]
    exact hvImpl.g hA _
  obtain ⟨w, hw, isOpenMemTarget, hMeanRat⟩ := mean _ N R B hN rat up (hR.trans (pow_le_pow_right₀ h1 (by omega))) hB
  refine ⟨w, hw, ?_, (hMeanRat.depGt hPMembership_2).mono (by linarith) fun p ⟨h₁, h₂⟩ => ?_⟩
  · have : dist (spanToList (liftInProof_7 θ v) N) (projInProof S v) ≤ s.tiImpl c :=
      (sq_le_sq₀ dist_nonneg (pos c).le).1 (hθ.trans ((le_div_self (by positivity) (pos c) hOneBound_28).trans small))
    linarith [dist_triangle w (spanToList (liftInProof_7 θ v) N) (projInProof S v)]
  · simp only [unfoldExactsEq] at h₁
    have := (sq_le_sq₀ dist_nonneg (pos c).le).1 (h₂.trans small)
    linarith [dist_triangle (A.reduceFiltration p.1 w) (spanToList (liftInProof_7 θ (A.reduceFiltration p.1 v)) N) (projInProof S (A.reduceFiltration p.1 v))]
end ArithmeticProofFramework.ResidueGeometry.Lift
