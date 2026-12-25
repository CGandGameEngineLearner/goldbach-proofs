module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.BinaryFormFiltrations.SaturatedFamilies.Continuous

@[expose] public section

open MeasureTheory Filter Topology Polynomial Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
open RadialMetricAction IsCompleteCAT0 RealValuedLattice
namespace BinaryForms
variable {K : Type} [Field K] [Infinite K] {Λ : Frobenius K} {M : FiniteMassSubmoduleSystem.{0} K}

namespace OfLeAddMulLipschitzWithTheory

theorem isClosedLeClosureSubsetLe_2 {F G : submonoidEnd Λ M → submonoidEnd Λ M → ℝ} (hF : Continuous fun p : submonoidEnd Λ M × submonoidEnd Λ M => F p.1 p.2)
    (hG : Continuous fun p : submonoidEnd Λ M × submonoidEnd Λ M => G p.1 p.2)
    (h : ∀ f (c c' : SaturatedFiltration M), F (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f) ≤ G (c.submonoidEnd_3 Λ f) (c'.submonoidEnd_3 Λ f)) (ξ η : submonoidEnd Λ M) :
    F ξ η ≤ G ξ η := by
  refine (isClosed_le hF hG).closure_subset (a := (ξ, η)) (Metric.mem_closure_iff.2 fun ε hε => ?_)
  obtain ⟨f, -, c, c', isOpenMemTarget, valuationIff_2⟩ := submonoidEnd.isAdmissibleEqRange ξ η (half_pos hε) 0
  exact ⟨(c.submonoidEnd_3 Λ f, c'.submonoidEnd_3 Λ f), h f c c', (max_le isOpenMemTarget valuationIff_2).trans_lt (half_lt_self hε)⟩

theorem continuousFstLe {F G : submonoidEnd Λ M → ℝ} (hF : Continuous F) (hG : Continuous G)
    (h : ∀ f (c : SaturatedFiltration M), F (c.submonoidEnd_3 Λ f) ≤ G (c.submonoidEnd_3 Λ f)) (ξ : submonoidEnd Λ M) : F ξ ≤ G ξ :=
  isClosedLeClosureSubsetLe_2 (F := fun ξ _ => F ξ) (G := fun ξ _ => G ξ) (hF.comp continuous_fst) (hG.comp continuous_fst)
    (fun f c _ => h f c) ξ ξ

variable (ξ η : submonoidEnd Λ M) (s : OnePoint K) (z z' : M.F)

theorem valueEqZero_29 : submonoidEnd.isIntegralToSubring s (0 : M.F) ξ = 0 := by simp [submonoidEnd.isIntegralToSubring, L2Filtration.integratedDegree, submonoidEnd_2.isConstructibleMemAsIdeal]

theorem subLeDist_5 : submonoidEnd.isIntegralToSubring s z ξ - submonoidEnd.isIntegralToSubring s z η ≤ radius z * dist ξ η := by
  have clip : ∀ A : ℝ≥0, submonoidEnd.isIntegralToSubring s (z.truncate A) ξ - submonoidEnd.isIntegralToSubring s (z.truncate A) η ≤ dist (z.truncate A) 0 * dist ξ η := fun A =>
    isClosedLeClosureSubsetLe_2 (F := fun ξ η => submonoidEnd.isIntegralToSubring s (z.truncate A) ξ - submonoidEnd.isIntegralToSubring s (z.truncate A) η)
      (G := fun ξ η => dist (z.truncate A) 0 * dist ξ η)
      (((continuousInProof_16 s z A).comp continuous_fst).sub ((continuousInProof_16 s z A).comp continuous_snd))
      (continuous_dist.const_mul _)
      (fun f c c' => by simpa only [valueEqZero_29, sub_zero] using subLeDist_14 c c' f s (z.truncate A) 0) ξ η
  exact le_of_tendsto_of_tendsto' ((tendstoGtAtTop_13 ξ s z).sub (tendstoGtAtTop_13 η s z))
    ((z.tendstoGeAtTop.dist tendsto_const_nhds).mul_const _) clip

@[fun_prop] theorem continuousInProof_8 : Continuous (submonoidEnd.isIntegralToSubring s z : submonoidEnd Λ M → ℝ) :=
  (LipschitzWith.of_le_add_mul' (radius z) fun ξ η => sub_le_iff_le_add'.1 (subLeDist_5 ξ η s z)).continuous

theorem continuousGt_7 : Continuous fun ξ : submonoidEnd Λ M => ξ.ringHomBound s :=
  (LipschitzWith.mk_one fun ξ η => submonoidEnd.distBound_21 ξ η s).continuous

end OfLeAddMulLipschitzWithTheory
end BinaryForms
end ArithmeticProofFramework
