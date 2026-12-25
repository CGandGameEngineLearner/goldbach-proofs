module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.SaturatedFiltration
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.TendstoGtMatrix

@[expose] public section

open MeasureTheory Filter Topology Polynomial
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0
namespace BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K}

namespace SaturatedFamily
theorem constBound (𝔟 : SaturatedFamily M) : 𝔟 ≤ const ⊤ := fun e => le_top.trans (constEqTop e).ge
theorem constBound_2 (𝔟 : SaturatedFamily M) : const ⊥ ≤ 𝔟 := fun e => (constEqBot_2 e).le.trans bot_le
theorem infLeLeftInfLeRightLe (𝔟 limInProof_3 : SaturatedFamily M) : 𝔟.degreeOfLeN limInProof_3 ≤ 𝔟 := fun _ => inf_le_left
theorem infLeRightInfEqLeftLe (𝔟 limInProof_3 : SaturatedFamily M) : 𝔟.degreeOfLeN limInProof_3 ≤ limInProof_3 := fun _ => inf_le_right
theorem infEqLeftInfEqRightEq {𝔟 limInProof_3 : SaturatedFamily M} (h : 𝔟 ≤ limInProof_3) : 𝔟.degreeOfLeN limInProof_3 = 𝔟 := SaturatedFamily.ext (funext fun e => inf_eq_left.2 (h e))
theorem infEqRightConstEq {𝔟 limInProof_3 : SaturatedFamily M} (h : limInProof_3 ≤ 𝔟) : 𝔟.degreeOfLeN limInProof_3 = limInProof_3 :=
  SaturatedFamily.ext (funext fun e => inf_eq_right.2 (h e))
theorem constEqZero_6 : (const (⊥ : M.Sub Unit)).rank = 0 := by rw [constIdentity_3, FiniteMassSubmoduleSystem.rank_bot]
end SaturatedFamily

namespace SaturatedFiltration
variable (c c' : SaturatedFiltration M)

def natDegreeNeEval (χ : SaturatedFamily M → ℝ) : ℝ := ∫ a, (χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0)

theorem integrableGtStep_14 {χ : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    Integrable fun a => χ (c.step a) - if a ≤ 0 then χ (SaturatedFamily.const ⊤) else 0 := by
  obtain ⟨lo, hlo⟩ := c.low
  obtain ⟨hi, hhi⟩ := c.high
  exact integrableGtSub c.anti c.fin (lo := lo) (hi := hi)
    (fun a ha => (SaturatedFamily.constBound _).antisymm (hlo ▸ c.anti ha))
    (fun a ha => (hhi ▸ c.anti ha : c.step a ≤ _).antisymm (SaturatedFamily.constBound_2 _)) χ h₀

theorem lowEq {χ χ' : SaturatedFamily M → ℝ} (h : ∀ a, χ (c.step a) = χ' (c.step a)) : c.natDegreeNeEval χ = c.natDegreeNeEval χ' := by
  obtain ⟨lo, hlo⟩ := c.low
  simp only [natDegreeNeEval, ← hlo, h]

theorem lEqZero {χ : SaturatedFamily M → ℝ} (h : ∀ 𝔟, χ 𝔟 = 0) : c.natDegreeNeEval χ = 0 := by simp [natDegreeNeEval, h]

theorem integralMonoTopLe {χ χ' : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) (h₀' : χ' (SaturatedFamily.const ⊥) = 0)
    (top : χ (SaturatedFamily.const ⊤) = χ' (SaturatedFamily.const ⊤)) (h : ∀ a, χ (c.step a) ≤ χ' (c.step a)) : c.natDegreeNeEval χ ≤ c.natDegreeNeEval χ' :=
  integral_mono (c.integrableGtStep_14 h₀) (c.integrableGtStep_14 h₀') fun a => by
    simp only [top]
    exact sub_le_sub_right (h a) _

theorem mulIdentity_280 (r : ℝ) (χ : SaturatedFamily M → ℝ) : r * c.natDegreeNeEval χ = c.natDegreeNeEval fun 𝔟 => r * χ 𝔟 := by
  simp only [natDegreeNeEval, ← integral_const_mul, mul_sub, mul_ite, mul_zero]

open Classical in
theorem finIdentity_7 {χ : SaturatedFamily M → ℝ} (h₀ : χ (SaturatedFamily.const ⊥) = 0) :
    c.natDegreeNeEval χ = ∑ S ∈ c.fin.toFinset, χ S * c.natDegreeNeEval fun 𝔟 => if 𝔟 = S then 1 else 0 := by
  have split : ∀ a, ∑ S ∈ c.fin.toFinset, χ S * (if c.step a = S then 1 else 0) = χ (c.step a) := fun a => by simp
  obtain ⟨lo, hlo⟩ := c.low
  simp only [mulIdentity_280]
  simp only [natDegreeNeEval]
  rw [← integral_finsetSum _ fun S _ => c.integrableGtStep_14 (χ := fun 𝔟 => χ S * if 𝔟 = S then 1 else 0)
    (by split_ifs with h; exacts [by rw [← h, h₀, zero_mul], mul_zero _])]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Finset.sum_sub_distrib, split, ← hlo]
  split_ifs
  · rw [split]
  · rw [Finset.sum_const_zero]

theorem tendstoGt_27 {ι : Type*} {l : Filter ι} {χ : ι → SaturatedFamily M → ℝ} {χ₀ : SaturatedFamily M → ℝ}
    (h₀ : ∀ i, χ i (SaturatedFamily.const ⊥) = 0) (h₀' : χ₀ (SaturatedFamily.const ⊥) = 0)
    (lim : ∀ a, Tendsto (fun i => χ i (c.step a)) l (𝓝 (χ₀ (c.step a)))) :
    Tendsto (fun i => c.natDegreeNeEval (χ i)) l (𝓝 (c.natDegreeNeEval χ₀)) := by
  simp only [fun i => c.finIdentity_7 (h₀ i), c.finIdentity_7 h₀']
  refine tendsto_finsetSum _ fun S hS => Tendsto.mul_const _ ?_
  obtain ⟨a, rfl⟩ := c.fin.mem_toFinset.1 hS
  exact lim a

theorem integralCongrAeFilterUpwardsEq {g : Matrix (Fin 2) (Fin 2) K} {z : M.F} (top : (SaturatedFamily.const ⊤).isIntegralToSubring g z = z.firstMoment) :
    c.isIntegralToSubring g z = c.natDegreeNeEval (·.isIntegralToSubring g z) := by
  refine integral_congr_ae ?_
  filter_upwards [compl_mem_ae_iff.2 (measure_singleton (0 : ℝ))] with a ha
  simp only [top, le_iff_lt_or_eq, show ¬ a = 0 from ha, or_false]

def valEq : ℝ := c.natDegreeNeEval fun 𝔟 => c'.natDegreeNeEval fun limInProof_3 => (𝔟.degreeOfLeN limInProof_3).rank
end SaturatedFiltration

structure MonoMonotoneTopValEqData {L : Type*} [CompleteRankLattice L] (f : SaturatedFamily M → L) (q : ℝ) : Prop where
  mono : Monotone f
  top : f (SaturatedFamily.const ⊤) = ⊤
  val_eq : ∀ 𝔟, val (f 𝔟) = q * 𝔟.rank

theorem oneMulGt {p : K × K} (hp : p ≠ 0) : MonoMonotoneTopValEqData (fun 𝔟 : SaturatedFamily M => 𝔟.fiber p) 1 :=
  ⟨fun _ _ h => SaturatedFamily.iSupMonoSubmoduleSystemLe h p, SaturatedFamily.constEqS _ p, fun 𝔟 => (𝔟.tendstoNhdsUniqueEq hp).trans (one_mul _).symm⟩

theorem constIdentityMulIdentityGt {g : Matrix (Fin 2) (Fin 2) K} (hg : g.det ≠ 0) (q : ℕ) :
    MonoMonotoneTopValEqData (fun 𝔟 : SaturatedFamily M => 𝔟.supportMemIdeal g q) q :=
  ⟨fun _ _ h => SaturatedFamily.iSupMonoSubmoduleSystemLe_2 h g q, (SaturatedFamily.constIdentity _ hg q).trans subEqTop, fun 𝔟 => 𝔟.mulIdentity_17 hg q⟩

namespace MonoMonotoneTopValEqData
variable {L : Type*} [CompleteRankLattice L] {f : SaturatedFamily M → L} {q : ℝ} (h : MonoMonotoneTopValEqData f q) {c c' : SaturatedFiltration M} {x y : L2Filtration L}
include h

theorem leInfInfLeLeftLe_2 (𝔟 limInProof_3 : SaturatedFamily M) : q * (𝔟.degreeOfLeN limInProof_3).rank ≤ val (f 𝔟 ⊓ f limInProof_3) :=
  h.val_eq _ ▸ L2Filtration.strictMonotoneLe (le_inf (h.mono (𝔟.infLeLeftInfLeRightLe limInProof_3)) (h.mono (𝔟.infLeRightInfEqLeftLe limInProof_3)))

theorem mulIdentity_690 {𝔟 limInProof_3 : SaturatedFamily M} (le : 𝔟 ≤ limInProof_3) : q * (𝔟.degreeOfLeN limInProof_3).rank = val (f 𝔟 ⊓ f limInProof_3) := by
  rw [SaturatedFamily.infEqLeftInfEqRightEq le, inf_eq_left.2 (h.mono le), h.val_eq]

theorem mulIdentity_696 {𝔟 limInProof_3 : SaturatedFamily M} (le : limInProof_3 ≤ 𝔟) : q * (𝔟.degreeOfLeN limInProof_3).rank = val (f 𝔟 ⊓ f limInProof_3) := by
  rw [SaturatedFamily.infEqRightConstEq le, inf_eq_right.2 (h.mono le), h.val_eq]

theorem numberFieldEqOne : f (SaturatedFamily.const ⊥) = ⊥ := CompleteRankLattice.aEqBot (by rw [h.val_eq, SaturatedFamily.constEqZero_6, mul_zero])

theorem constEqZero_8 (S : L) : val (f (SaturatedFamily.const ⊥) ⊓ S) = 0 := by rw [h.numberFieldEqOne, bot_inf_eq, CompleteRankLattice.val_bot]
theorem constEqZero_7 (S : L) : val (S ⊓ f (SaturatedFamily.const ⊥)) = 0 := by rw [inf_comm, h.constEqZero_8]

theorem matrixIdentity_270 (hx : ∀ a, x.step a = f (c.step a)) (y : L2Filtration L) :
    conePairing x y = c.natDegreeNeEval fun 𝔟 => conePairing (L2Filtration.ofLatticeElement (f 𝔟)) y := by
  simp only [L2Filtration.integrableEqStep x, SaturatedFiltration.natDegreeNeEval, hx, h.top, L2Filtration.topIdentity_3]

theorem matrixIdentity_770 (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    conePairing x y = c.natDegreeNeEval fun 𝔟 => c'.natDegreeNeEval fun limInProof_3 => val (f 𝔟 ⊓ f limInProof_3) := by
  rw [h.matrixIdentity_270 hx]
  refine congrArg _ (funext fun 𝔟 => ?_)
  simp only [matrixIdentity _ y, h.matrixIdentity_270 hy, L2Filtration.matrixIdentity_29, inf_comm (f 𝔟)]

theorem mulLeMatrix_3 (hx : ∀ a, x.step a = f (c.step a)) (hy : ∀ a, y.step a = f (c'.step a)) :
    q * c.valEq c' ≤ conePairing x y := by
  have bot := fun 𝔟 => (h.mulIdentity_696 (SaturatedFamily.constBound_2 𝔟)).trans (h.constEqZero_7 _)
  have bot' := fun 𝔟 => (h.mulIdentity_690 (SaturatedFamily.constBound_2 𝔟)).trans (h.constEqZero_8 _)
  simp only [h.matrixIdentity_770 hx hy, SaturatedFiltration.valEq, SaturatedFiltration.mulIdentity_280]
  exact c.integralMonoTopLe (c'.lEqZero bot') (c'.lEqZero fun _ => h.constEqZero_8 _)
    (c'.lowEq fun _ => h.mulIdentity_696 (SaturatedFamily.constBound _)) fun a =>
      c'.integralMonoTopLe (bot _) (h.constEqZero_7 _) (h.mulIdentity_690 (SaturatedFamily.constBound _)) fun _ => h.leInfInfLeLeftLe_2 _ _

theorem mulEqPow_7 (hx : ∀ a, x.step a = f (c.step a)) : q * c.valEq c = radius x ^ 2 := by
  simp only [← matrixEqPow, h.matrixIdentity_770 hx hx, SaturatedFiltration.valEq, SaturatedFiltration.mulIdentity_280]
  refine c.lowEq fun a => c.lowEq fun b => ?_
  rcases le_total a b with le | le
  exacts [h.mulIdentity_696 (c.anti le), h.mulIdentity_690 (c.anti le)]
end MonoMonotoneTopValEqData

theorem SaturatedFiltration.tendstoGtMatrix_5 [Infinite K] (c c' : SaturatedFiltration M) :
    Tendsto (fun s : OnePoint K => conePairing (c.fiber (homogeneousCoords s)) (c'.fiber (homogeneousCoords s))) cofinite (𝓝 (c.valEq c')) := by
  have read := fun s => oneMulGt (M := M) (valueNeZero_4 s)
  simp only [fun s => (read s).matrixIdentity_770 (c := c) (c' := c') (x := c.fiber (homogeneousCoords s)) (y := c'.fiber (homogeneousCoords s))
    (fun _ => rfl) fun _ => rfl]
  refine c.tendstoGt_27 (fun s => c'.lEqZero fun _ => (read s).constEqZero_8 _) (c'.lEqZero fun 𝔟 => ?_) fun a =>
    c'.tendstoGt_27 (fun s => (read s).constEqZero_7 _) ?_ fun b => SaturatedFamily.tendstoGt_2 (c.deg a) (c'.deg b)
  · rw [SaturatedFamily.infEqLeftInfEqRightEq (SaturatedFamily.constBound_2 _), SaturatedFamily.constEqZero_6]
  · rw [SaturatedFamily.infEqRightConstEq (SaturatedFamily.constBound_2 _), SaturatedFamily.constEqZero_6]

theorem tendstoGtCofinite_6 {F : K × K → ℝ} {r : ℝ} (h : Tendsto (fun s : OnePoint K => F (homogeneousCoords s)) cofinite (𝓝 r)) :
    Tendsto (fun s : K => F (s, 1)) cofinite (𝓝 r) :=
  h.comp OnePoint.coe_injective.tendsto_cofinite

theorem SaturatedFiltration.matrixLimUnderEqEq [Infinite K] (c c' : SaturatedFiltration M) : c.limUnderCofinite c' = c.valEq c' :=
  (tendstoGtCofinite_6 (F := fun p => conePairing (c.fiber p) (c'.fiber p)) (c.tendstoGtMatrix_5 c')).limUnder_eq

end BinaryForms
end ArithmeticProofFramework
