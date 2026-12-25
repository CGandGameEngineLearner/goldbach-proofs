module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.LimUnderLeMatrix
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoGtMatrix

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
namespace AntiSumRangeSuccTheory
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

theorem matrixEqRange_5 {z : M.F} {R : ℕ} (h : IsIntegerStepWithin z R) (S : M.Sub Unit) {n : ℕ} (hn : 2 * R ≤ n) :
    conePairing (L2Filtration.ofLatticeElement S) z + (n - R) * FiniteMassSubmoduleSystem.rank S = ∑ i ∈ Finset.range n, FiniteMassSubmoduleSystem.rank (M := M) (S ⊓ z.step (R - i)) := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [← h.matrixEqRange_2]
    push_cast
    ring
  | succ n hn ih =>
    have hn' : (2 * R : ℝ) ≤ n := by exact_mod_cast hn
    have top : z.step (R - n) = ⊤ := top_unique (h.2.1.ge.trans (z.anti (by linarith)))
    rw [Finset.sum_range_succ, ← ih, top, inf_top_eq]
    push_cast
    ring

theorem rangeIdentity_48 (a : ℕ → ℝ) (n : ℕ) :
    ∑ e ∈ Finset.range n, ∑ j ∈ Finset.range (e + 1), a j = ∑ j ∈ Finset.range n, (n - j : ℝ) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ fun j => ((n + 1 : ℕ) - j : ℝ) * a j,
      Finset.sum_range_succ a, ← add_assoc, ← Finset.sum_add_distrib]
    push_cast
    congr 1
    · exact Finset.sum_congr rfl fun j _ => by ring
    · ring

theorem constBound (𝔟 : SaturatedFamily M) : 𝔟 ≤ SaturatedFamily.const ⊤ := SaturatedFamily.iffIffConst.2 fun e => le_top.trans (SaturatedFamily.constEqTop e).ge
theorem constBound_2 (𝔟 : SaturatedFamily M) : SaturatedFamily.const ⊥ ≤ 𝔟 := SaturatedFamily.iffIffConst.2 fun e => (SaturatedFamily.constEqBot_2 e).le.trans bot_le

private theorem volumeIdentity_5 (r : ℝ) : (fun a : ℝ => if a ≤ 0 then r else 0) =ᵐ[volume] fun a => if a < 0 then r else 0 := by
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [le_iff_lt_or_eq, show a ≠ 0 from ha, or_false]

theorem integrableGtStep_4 (c : SaturatedFiltration M) (χ : SaturatedFamily M → ℝ) (h₀ : χ (SaturatedFamily.const ⊥) = 0) {r : ℝ}
    (h₁ : χ (SaturatedFamily.const ⊤) = r) : Integrable fun a => χ (c.step a) - if a < 0 then r else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  have := integrableGtSub c.anti c.fin (fun a ha => (constBound _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (constBound_2 _)) χ h₀
  exact this.congr (EventuallyEq.rfl.sub (h₁ ▸ volumeIdentity_5 _))

theorem integrableEqStep {L : Type*} [CompleteRankLattice L] (x y : L2Filtration L) :
    Integrable (fun a => conePairing (L2Filtration.ofLatticeElement (x.step a)) y - if a < 0 then y.firstMoment else 0) ∧
      conePairing x y = ∫ a, (conePairing (L2Filtration.ofLatticeElement (x.step a)) y - if a < 0 then y.firstMoment else 0) :=
  ⟨(x.integrableGtStep_2 y).congr (EventuallyEq.rfl.sub (volumeIdentity_5 _)),
    (x.integrableEqStep y).trans (integral_congr_ae (EventuallyEq.rfl.sub (volumeIdentity_5 _)))⟩

theorem constEqMatrix {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) {z : M.F} {R : ℕ} (hz : IsIntegerStepWithin z R)
    (S : M.Sub Unit) : (SaturatedFamily.const S).matrixLimUnder g z R = conePairing (L2Filtration.ofLatticeElement S) z := by
  rw [← SaturatedFamily.natAbsInlBoundEq hg _ hz, SaturatedFamily.constEqMatrix_2 hg]

theorem matrixIdentityEq_5 (c c' : SaturatedFiltration M) : c.limUnderCofinite c' = c'.limUnderCofinite c := by simp only [SaturatedFiltration.limUnderCofinite, matrixIdentity]

theorem sqrtBound_8 {x C : ℝ} (hC : 0 ≤ C) (h : x ≤ C * √x) : √x ≤ C := by
  by_contra! lt
  have pos : 0 < √x := hC.trans_lt lt
  nlinarith [Real.mul_self_sqrt (Real.sqrt_pos.1 pos).le]

end AntiSumRangeSuccTheory
end BinaryForms
end ArithmeticProofFramework
