module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.HyperfilterLeAtTopFinSumFinEquiv
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.TagMove
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.HFExistsFlat
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.InfiniteExistsNotMemFinset
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.TendstoGtCard
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.HcolsMatrix

@[expose] public section

open Finset Filter Topology
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization

theorem moveHcolsMatrix (F : Flat) (hF : F.IsPositivelyHomogeneous) : Nonempty (FlatMassMoveMoveData F) := by
  obtain ⟨r, hr, hs⟩ := existsUltrafilterOfLe F
  have h0 : MatrixMoveTagData r := ⟨hs, hr.move, hr.differentialEqAevalAeval, hr.add⟩
  obtain ⟨ρ⟩ := r.hcolsMatrix
  obtain ⟨m⟩ := h0.leSupRightAevalIff ρ
  have hw : ∀ I I', Disjoint I I' → Nonempty (MatrixTagMatrixData r I I') := fun _ _ hd => hFExistsFlat hF hr h0 hd
  refine ⟨⟨m.W.N, h0.eNNRealLeMetric m, m.F, h0.moveEqStep m, h0.subEqSubmoduleSystem m, h0.add' m, infiniteExistsNotMemFinset h0 m hw, ?_⟩⟩
  intro σ κ _ _ _ s I E hvImpl
  obtain ⟨w⟩ := hw I ∅ (disjoint_empty_right I)
  have hJImpl := tendstoGtCard h0 m w.A s ⟨fun i => ⟨(hvImpl.1 i).1, (hvImpl.1 i).2.1⟩, hvImpl.2⟩
  have inner : ∀ᶠ L : ℕ in atTop, Tendsto (fun j => cardSSup (polynomialGNonneg F.toTensorValuation (inlInr_8 E j L)) s I j L) elimDistinct
      (𝓝 ((Fintype.card σ : ℝ) * (L * (Real.log (aevalIff_22 r s (1 / L)) - Real.log (Fintype.card σ))))) := by
    filter_upwards [eventually_gt_atTop 0] with L hL
    rcases isEmpty_or_nonempty σ with hσ | hσ
    · simp [cardSSup]
    · have := ((hr.tendstoGtElimDistinct hF s I E hvImpl (L := L) (by exact_mod_cast hL)).sub_const
        (L * Real.log (Fintype.card σ))).const_mul (Fintype.card σ : ℝ)
      convert this using 2 <;> first | (unfold cardSSup; ring) | ring
  intro U hU
  obtain ⟨V, hVU, hV, hm⟩ := mem_nhds_iff.1 hU
  have : ∀ᶠ L : ℕ in atTop, ∀ᶠ j in (elimDistinct : Filter ℕ), cardSSup (polynomialGNonneg F.toTensorValuation (inlInr_8 E j L)) s I j L ∈ U := by
    filter_upwards [inner, hJImpl (hV.mem_nhds hm)] with L h₁ h₂
    exact Filter.mem_of_superset (h₁ (hV.mem_nhds h₂)) fun j hj => hVU hj
  exact this

end ArithmeticProofFramework.FlatRealization
