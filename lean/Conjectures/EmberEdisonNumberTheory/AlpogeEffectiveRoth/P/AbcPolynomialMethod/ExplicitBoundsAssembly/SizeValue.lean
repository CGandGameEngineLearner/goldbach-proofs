import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.AbcPolynomialMethod.ExplicitBoundsAssembly.Export

open MvPolynomial
noncomputable section
namespace ExplicitBounds.EffectiveInequalities.RationalAbc
open Arithmetic
open ArithmeticProofFramework.PrimePowerModules.WittCoordinatePolynomials
open ArithmeticProofFramework.ResidueGeometry (PrimeFieldClosure)

private theorem pMemSubmodule_3 {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {m : ℕ} {v : Fin 3}
    {e : ℕ} {g g' : ℝ}
    {P : idealMvPowerSeries K (depInProof 2 (m + 1))} (h : P ∈ submoduleInProof_122 p K m v e g) (hg : g' ≤ g) :
        P ∈ submoduleInProof_122 p K m v e g' := by
  refine submoduleIffSig.2 fun I => ?_
  have hI := submoduleIffSig.1 h I
  rw [submoduleInProof_101, mem_restrictSupport_iff] at hI ⊢
  intro a ha
  exact (sub_le_sub_right hg _).trans (hI ha)

private theorem zeroLeOneHiMem {p : ℕ} [Fact p.Prime] {K : Type} [Field K] {r m d i N : ℕ}
    {P : idealMvPowerSeries K (depInProof 2 (m + 1))} (hr : r < p) (hi : 1 ≤ i) (hPN : P ∈ submoduleDep_2 p _ K 1 N)
    (hPj : ∀ j : Fin 2, P ∈ submoduleDep p _ K (valuationLtOne_2 {j}) (N - d - i))
    (hPv : ∀ (v : Fin 3) (e : ℕ), ¬ p ∣ e → P ∈ submoduleInProof_122 p K m v e ((e - 1) * d))
    {I : ProjectiveVarietiesCondition (depInProof 2 (m + 1))} (hI : asIdealEqP p 1 I ≤ 4 * m + 3) :
        D p K I P ∈ submoduleInProof_171 p K r m d N := by
  have h1 : 0 ≤ asIdealEqP p 1 I := degreeNonneg (fun _ => zero_le_one) I
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  simp only [submoduleInProof_171, Submodule.mem_inf, Submodule.mem_iInf]
  refine ⟨⟨?_, fun j => ?_⟩, fun v e he torsionPoints_2 => ?_⟩
  · have hD := depMembership I (depIffSupport.2 fun a ha => (depIffSupport_2.1 hPN a ha).le)
    exact depIffSupport.2 fun a ha => (depIffSupport.1 hD a ha).trans (by linarith)
  · have hj : 0 ≤ asIdealEqP p (valuationLtOne_2 {j}) I := degreeNonneg
      (fun l => by unfold valuationLtOne_2; split_ifs <;> norm_num) I
    have hD := depMembership I (hPj j)
    exact depIffSupport.2 fun a ha => (depIffSupport.1 hD a ha).trans (by linarith)
  · have hpe : ¬ p ∣ e := fun hd => by have := Nat.le_of_dvd (by omega) hd; omega
    refine pMemSubmodule_3 (submoduleMembership_31 (hPv v e hpe) I) ?_
    have : (0 : ℝ) ≤ e + m + 1 := by positivity
    nlinarith

theorem sizeValue : CardConditionCondition := by
  intro aux elim r m d i N T hT hm hi hN hAddLeFoldl p _ hr hκ
  obtain ⟨P, hP0, hPN, hPj, hPv⟩ := aux p (PrimeFieldClosure p) m d i N T hT hm hi hAddLeFoldl
  obtain ⟨h, δ, listHeightLog, hh, hδ, hI⟩ := elim p (PrimeFieldClosure p) 2 m N P N hN hκ hP0 hPN le_rfl
  refine ⟨h, δ, listHeightLog, hh, hδ, ?_⟩
  refine Submodule.span_le.2 ?_ (rMemSubmodule hPN (grpOverMemSubmoduleDep (fun _ => Nat.succ_pos m) hh) hI)
  rintro _ ⟨I, hIc, A, hA, rfl⟩
  refine Submodule.mul_mem_mul (zeroLeOneHiMem hr hi hPN hPj hPv ?_) hA
  push_cast at hIc
  linarith

end ExplicitBounds.EffectiveInequalities.RationalAbc
