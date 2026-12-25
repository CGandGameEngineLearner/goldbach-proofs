module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.Points
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.IocGrpOver
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.ClosedMemMonoGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.LocalDegreesAtPrimes.WordMatrices.WordFromCols

@[expose] public section

open MeasureTheory Filter Topology
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0

namespace UltrafilterFilterAtTopExpNonnegData
variable {σ : UltrafilterFilterAtTopExpNonnegData} {m m' : ℕ → ℕ}
def FilterCondition_3 (σ : UltrafilterFilterAtTopExpNonnegData) (m : ℕ → ℕ) : Prop := ∃ c : ℝ, ∀ᶠ J in (σ.𝒰 : Filter ℕ), (m J : ℝ) ^ 3 ≤ c * σ.u J

theorem oneBound_229 (σ : UltrafilterFilterAtTopExpNonnegData) : ∀ᶠ J in (σ.𝒰 : Filter ℕ), 1 ≤ σ.u J := σ.tendstoGtHyperfilter.eventually_ge_atTop 1

theorem FilterCondition_3.mono (h : σ.FilterCondition_3 m) (le : ∀ J, m' J ≤ m J) : σ.FilterCondition_3 m' :=
  h.imp fun _ hc => hc.mono fun J hJImpl => (pow_le_pow_left₀ (by positivity) (Nat.cast_le.2 (le J)) 3).trans hJImpl

theorem FilterCondition_3.add (h : σ.FilterCondition_3 m) (h' : σ.FilterCondition_3 m') : σ.FilterCondition_3 fun J => m J + m' J := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨c', hc'⟩ := h'
  refine ⟨4 * (c + c'), ?_⟩
  filter_upwards [hc, hc'] with J h h'
  have := add_pow_le (Nat.cast_nonneg (α := ℝ) (m J)) (Nat.cast_nonneg (m' J)) 3
  push_cast
  norm_num at this
  linarith

theorem FilterCondition_3.algebraMapInProof_6 (h : σ.FilterCondition_3 m) (k : ℕ) : σ.FilterCondition_3 fun J => k * m J := by
  obtain ⟨c, hc⟩ := h
  refine ⟨k ^ 3 * c, hc.mono fun J hJImpl => ?_⟩
  push_cast
  rw [mul_pow, mul_assoc]
  exact mul_le_mul_of_nonneg_left hJImpl (by positivity)

theorem filterConditionGtOne (σ : UltrafilterFilterAtTopExpNonnegData) : σ.FilterCondition_3 fun _ => 1 := ⟨1, σ.oneBound_229.mono fun J hJImpl => by simpa using hJImpl⟩

theorem FilterCondition_3.tendstoGt_6 (h : σ.FilterCondition_3 m) {f : ℕ → ℝ} {C : ℝ}
    (hf : ∀ᶠ J in (σ.𝒰 : Filter ℕ), |f J| ≤ C * (m J * lamBinEntropy (m J))) :
    Tendsto (fun J => f J / σ.u J) σ.𝒰 (𝓝 0) := by
  have lim := (SubMatrixWordWordData.tendstoGtMul h).const_mul C
  rw [mul_zero] at lim
  refine squeeze_zero_norm' ?_ lim
  filter_upwards [hf, σ.oneBound_229] with J hJImpl hu
  rw [Real.norm_eq_abs, abs_div, abs_of_pos (a := σ.u J) (by linarith), ← mul_div_assoc]
  gcongr

theorem FilterCondition_3.tendstoGtMul (h : σ.FilterCondition_3 m) : Tendsto (fun J => lamBinEntropy (m J) / σ.u J) σ.𝒰 (𝓝 0) := by
  refine h.tendstoGt_6 (C := 1) (.of_forall fun J => ?_)
  rw [abs_of_nonneg (valueNonneg_22 _), one_mul]
  rcases Nat.eq_zero_or_pos (m J) with e | e
  · simp [e, lamBinEntropy]
  · exact le_mul_of_one_le_left (valueNonneg_22 _) (Nat.one_le_cast.2 e)

end UltrafilterFilterAtTopExpNonnegData

namespace SubMatrixWordWordData
open ArithmeticGaussianGeometry
variable {A : ArithmeticGaussianGeometry} {σ : UltrafilterFilterAtTopExpNonnegData} {l : SubMatrixWordWordData A σ} {S : ℕ → A.M.Sub Unit}

theorem belowIff_8 {hS : ∀ J, A.IsStepGenerated (S J)} {ϑ : ℝ} :
    mvPolynomialPolynomial_2 ϑ (intermediateFieldGt S hS) ≤ l ↔ BelowInProof σ S (fun J => expInProof_19 (σ.u J) ϑ • 1) l.S l.t :=
  belowIff_5.trans (belowIff_6 (S' := S) (t' := fun J => expInProof_19 (σ.u J) ϑ • 1) fun _ => Fintype.equivFin Unit)

variable {d : ArakelovDegree A} (R : (linearIndependentEqInl d σ).Real)
theorem tendstoGtMatrix_13 (h : l.WordCondition) (hS : ∀ J, A.IsStepGenerated (S J)) (φ : ℝ) :
    Tendsto (fun J => d.rationalMapDegreeDefect (directSumSubspace (l.S J) (S J)) (Matrix.fromCols (l.t J) (expInProof_19 (σ.u J) φ • 1)) / σ.u J) σ.𝒰
      (𝓝 (R.C.toLatticeSystem.logIndex (R.U l ⊔ R.C.scale (-φ) (R.U (intermediateFieldGt S hS))))) := by
  have lim := ((h.mono (lBound_4 l (mvPolynomialPolynomial_2 φ (intermediateFieldGt S hS)))).U R).2.2
  rw [supLeMonoEq, show R.U (mvPolynomialPolynomial_2 φ (intermediateFieldGt S hS)) = _ from R.hEqInProof_6 φ _] at lim
  refine lim.congr fun J => ?_
  rw [xGtFromCols, equivFinEquivEq]
  congr 1
  refine submoduleSystemSubEq d ((Equiv.refl _).sumCongr (Fintype.equivFin Unit)) (submoduleSystemDirectSumSubmodules (l.word J) (hS J))
    (fun x => and_congr Iff.rfl iffSub) ?_
  rintro k (i | i) <;> rfl

end SubMatrixWordWordData
end ArithmeticProofFramework
