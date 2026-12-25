import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ResidueBoundAssembly.DisjointUnion
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.ScaleRegimes.SumLeDist2
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.ArakelovDegreeBounds.BoundedStepFiltrations.LamSqLeSq

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace Arithmetic.E.WidthExponentTheory
open ArithmeticProofFramework ArithmeticProofFramework.ResidueGeometry RadialMetricAction
open ArithmeticProofFramework.ResidueGeometry.TranscendentalAevalCondition (existsIdealMvPolynomial dataInProof dataInProof_3 dataExtIff)
open Arithmetic.ScaleRegime (subringInProof)

theorem haveILeRfl : SubringSupportMonomialCondition := by
  intro _ A d C s _ _ k z R Q hf hz hA hok hQ hk hR differentiableOnEqExp hD
  haveI : ScaleRegime.Bd (2 : ℝ) := ⟨(by norm_num : (2 : ℝ) ≤ ((10 : ℕ) : ℝ)).trans (ScaleRegime.Bd.le (x := ((10 : ℕ) : ℝ)))⟩
  have h₀ : (10 : ℕ) ≤ 10 := le_rfl
  have hdvd := ScaleRegime.iffSubIffSubring.1 (ScaleRegime.logLeSubmodule_2 h₀ 2) s hok
  obtain ⟨_, _, _, anti⟩ := ScaleRegime.iffSubIffSubring.1 ScaleRegime.antitoneStrictBound s hok
  obtain ⟨ht, htlImpl, hLamEqDivEqMulInv⟩ := ScaleRegime.iffSubIffSubring.1 ScaleRegime.lamBound_2 s hok
  have hl : 2 ≤ s.lam := ht.trans htlImpl
  have dEqAdd : ((dataExtIff z R hf hz).sumR : ℝ) ≤ s.lam * s.lam ^ 2 := by
    have : (dataExtIff z R hf hz).sumR = k * R := by simp [BinaryForms.Data.sumR, dataExtIff, dataInProof]
    rw [this, Nat.cast_mul]
    gcongr
  have hSLeUniv := ScaleRegime.iffSubIffSubring.1 (ScaleRegime.sumLeData hA h₀ 5 (ScaleRegime.mvPolynomialInProof_3 (by intro _ _; omega))) s hok
    (dataExtIff z R hf hz) (dEqAdd.trans (by rw [← pow_succ']; gcongr <;> linarith))
    ((Real.log_le_self (by positivity)).trans ?_) hD
  · refine (hSLeUniv.depGt (hdvd k Q hQ hk differentiableOnEqExp)).mono (by linarith [anti (show 1 ≤ 5 by norm_num)]) fun p hp x => ?_
    have hkp : k ≤ p.1 := by
      have : s.J ≤ s.J ^ 10 := le_self_pow₀ (by linarith) (by omega)
      exact_mod_cast hk.trans (hLamEqDivEqMulInv.trans (this.trans p.2.1))
    have hc := TranscendentalAevalCondition.injectiveGtOnePoint (AlgebraicClosure (ZMod p.1)) p.1 hkp
    let D := dataInProof (M := (A.res p.1).M) hc (fun v => A.reduceFiltration p.1 (z v)) R
      fun v => ArithmeticGaussianGeometry.supportMonomialRes _ (hz v)
    have off : D.subalgebraMvPolynomial ((Q : ℤ), (1 : ℤ)) := dataInProof_3 D (fun _ => rfl) fun v h =>
      hp.2 v ((CharP.intCast_eq_zero_iff _ _ _).1 h)
    have h₁ := hp.1 D ⟨fun _ => rfl, fun _ => rfl, rfl⟩ (Q, 1) off
    have e : D.ringHomBound ((Q : ℤ), (1 : ℤ)) = hZImpl p.1 (existsIdealMvPolynomial k) D.z Q := by
      rw [rangeBoundOnePointEq p.1 hc (A.res p.1).mass D (fun v => TranscendentalAevalCondition.onePointIdentity_8 _ v), ← D.stepIdentityUnusedVariablesEq off, Int.cast_one]
    have h₂ := distBound_19 p.1 hc D.z x Q
    have h₃ : s.tiImpl 5 ≤ 1 := by simpa [Sc.tiImpl] using anti (Nat.zero_le 5)
    rw [e] at h₁
    exact (dist_triangle _ _ _).trans ((add_le_add (h₁.trans h₃) h₂).trans_eq (add_comm _ _))
  · calc 2 * ((dataExtIff z R hf hz).H : ℝ) * (dataExtIff z R hf hz).sumR ≤ s.lam * s.lam * (s.lam * s.lam ^ 2) := by
          gcongr
          exact hk
      _ = s.lam ^ 5 := by ring
