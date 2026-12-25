import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion

open Filter
open scoped NNReal
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry ArithmeticProofFramework.PrimePowerModules RadialMetricAction
open Arithmetic.ScaleRegime (subringInProof sumIffAeval erImpl)
open Arithmetic.E.DenseGeometryEstimates (CoeffConditionCondition_2 NatAbsMinCondition ArithmeticFamLowNameData EqvMvPolynomialCondition)

namespace ArithmeticCondition_91

variable [K : subringInProof] {A : ArithmeticGaussianGeometry} {d : ArakelovDegree A} {C : ℝ} {n : ℕ} {s : Sc} [ScaleRegime.Bd (n : ℝ)]
  [ScaleRegime.Bd ((10 : ℕ) : ℝ)] [ScaleRegime.Bd C]

theorem isRatGt (num : DenseGeometryEstimates.SubringSubmoduleCondition) (zero : DenseGeometryEstimates.SubringArithmeticCondition) (succ : DenseGeometryEstimates.SubringArithmeticCondition_3)
    (small : DenseGeometryEstimates.SubringArithmeticCondition_2) (𝒮 : Arithmetic.ScaleRegime.FamImpl A n 10 s) (hA : d.NumberFieldAlgebraMapCondition C) (adm : NatAbsMinCondition n 6 s)
    (hMem_30 : ∀ p, CoeffConditionCondition_2 (𝒮 p)) {j : ℕ} (hj : j ≤ n) (V : MixedSampleSpace → ℤ) (hV : MatrixPosCardBitsData s n 10 V)
    (sz : ∀ ω, |(V ω : ℝ)| ≤ s.logHeightLeFinrank_2 n 10 (ex n j)) :
    ∃ y, IsRat d y (sumIffAeval s + 1) (s.lam ^ 256) ∧ Arithmetic.ScaleRegime.RedAlgebraMapMapAlgebraMapOnFunData 𝒮 (erImpl s 6) (erImpl s 6) y (fun p => (𝒮 p).T.G j) V := by
  have pos := Arithmetic.ScaleRegime.iffSubIffSubring.1 Arithmetic.ScaleRegime.lamBound_2 s adm.ok
  have e : ((s.lamIdentity : ℝ≥0) : ℝ) = s.lam := Real.coe_toNNReal _ (by linarith [pos.1, pos.2.1])
  have low : ∀ p, ∃ (D : PrimeDigitModel (𝒮 p).W) (L : GoodRuleTower D (Arithmetic.ScaleRegime.subringMembership s) s.lamIdentity), ∀ j, (𝒮 p).T.G j = (L.G j).up n :=
    fun p => by rw [e]; exact hMem_30 p
  choose D L link using low
  let T : ArithmeticFamLowNameData 6 𝒮 := ⟨D, L, fun p => (strictMonoEqUniv (num adm p).2.2.1).some, link⟩
  have all : ∀ k j, k ≤ j → j ≤ n → EqvMvPolynomialCondition d T k j := fun k => by
    induction k with
    | zero => exact fun j _ hj => zero T hA adm j hj
    | succ k ih =>
      rintro (_ | j) hk hj
      · omega
      · exact succ T hA adm k j (by omega) hj (ih _ (by omega) hj) (ih _ (by omega) (by omega))
  exact small T hA adm j hj (all j j le_rfl hj) V hV sz

end ArithmeticCondition_91

theorem numSucc : ArithmeticCondition_91 := by
  intro num zero succ small K A d C n s _ _ _ 𝒮 hA adm hMem_30 j hj z hz hz'
  have facts := Arithmetic.ScaleRegime.iffSubIffSubring.1 ((Arithmetic.ScaleRegime.injectiveIdentity_2 (n := n) hA (le_refl 10)).and
    ((Arithmetic.ScaleRegime.arithmeticSubIff_7 n (C₀ := 10) (by omega)).and ((Arithmetic.ScaleRegime.mulLePow_2 n (C₀ := 10) (by omega)).and
    ((Arithmetic.ScaleRegime.mulBoundInProof_7 1 6 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)) (by have := adm.exponent; omega)).and
    (Arithmetic.ScaleRegime.antitoneStrictBound.and (Arithmetic.ScaleRegime.cBound 1 (Arithmetic.ScaleRegime.xLeSubring (by norm_num)))))))) s adm.ok
  obtain ⟨htrImpl, mulEqCard, ⟨hΔ, -, hbase⟩, hti, ⟨pos, -⟩, hJImpl⟩ := facts
  have hL := submoduleInProof_83 (J := s.J) (z := z) (by linarith) (by linarith) 0
  have one : (1 : ℝ) ≤ s.algebraMapIdentity n 10 := le_trans (one_le_mul_of_one_le_of_one_le
    (one_le_pow₀ (by linarith [one_le_pow₀ (n := 10) hJImpl])) (one_le_pow₀ hJImpl)) hbase
  have size : Real.exp z ≤ s.logHeightLeFinrank_2 n 10 (ex n j) :=
    calc Real.exp z ≤ Real.exp ((30 : ℕ) * s.logSubIff n 10) := Real.exp_le_exp.2 (by exact_mod_cast hz')
      _ = (s.algebraMapIdentity n 10 : ℝ) ^ 30 := by rw [Real.exp_nat_mul, Sc.logSubIff, Real.exp_log (by linarith)]
      _ ≤ (s.algebraMapIdentity n 10 : ℝ) ^ ex n j := pow_le_pow_right₀ one (by unfold ex; omega)
      _ ≤ _ := by exact_mod_cast Nat.le_add_right _ 2
  obtain ⟨y, hy, hl⟩ := ArithmeticCondition_91.isRatGt num zero succ small 𝒮 hA adm hMem_30 hj _ (mulEqCard z _ hz hL)
    fun ω => (submoduleLeExp (by linarith) 0 ω).trans size
  exact htrImpl 𝒮 _ y _ z _ _ _ _ (fun p => ⟨((𝒮 p).T.eqvReflSubmoduleMatrix j hj).eqv, (𝒮 p).T.diffHj j hj⟩) hz hL hy hl
    (by linarith [pos 6]) (by linarith)

end Arithmetic.E.WidthExponentTheory
