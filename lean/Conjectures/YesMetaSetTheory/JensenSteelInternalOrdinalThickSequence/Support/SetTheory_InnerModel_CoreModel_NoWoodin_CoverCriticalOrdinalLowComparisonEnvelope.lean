import YesMetaZFC.Model.SetTheory.Embedding.RankFixed
import YesMetaZFC.Model.SetTheory.Internal.UniformizationSource
import YesMetaZFC.SetTheory.CumulativeRelative
import YesMetaZFC.SetTheory.Foundation
import Conjectures.YesMetaSetTheory.JensenSteelInternalCountableThickSequence.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverCriticalBoundedLowComparisonCode
import YesMetaZFC.SetTheory.InnerModel.Recursion.Graph


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- A common cumulative stage below the critical point is pointwise fixed by
the actual comparison.  The target owner is used only through its own rank
certificate; it is not required to be a member of the source owner. -/
theoremₛ js_cover_common_critical_ordinal_stage_fixed_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π highImage κ stage θ δ η : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π κ highImage)
    (ownerRank : V_d (kp_pair_l (ZF.modelsKP Z)) δ OwnerX)
    (ownerLimit : M.IsLimitOrdinal δ)
    (targetRank : V_d (kp_pair_l (ZF.modelsKP Z)) η OwnerY)
    (targetLimit : M.IsLimitOrdinal η)
    (stageRank : V_d (kp_pair_l (ZF.modelsKP Z)) θ stage)
    (stageBelowOwner : M.mem θ δ)
    (stageBelowTarget : M.mem θ η)
    (stageBelowCritical : M.mem θ κ) :
    M.mem stage OwnerX ∧ M.mem stage OwnerY ∧
      Vr_d OwnerX θ stage ∧ Vr_d OwnerY θ stage ∧
      ∀ x, M.mem x stage → Rd_entry_d x x π := by
  have hstageX : M.mem stage OwnerX :=
    ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z stageRank ownerRank stageBelowOwner
  have hstageY : M.mem stage OwnerY :=
    ZF.v_mem_l (kp_pair_l (ZF.modelsKP Z)) Z stageRank targetRank stageBelowTarget
  obtain_dep ⟨B, F, hBX, hFX, hcertX, _⟩ :=
    vr_source_l Z ownerRank ownerLimit stageBelowOwner stageRank
  obtain_dep ⟨C, G, hCY, hGY, hcertY, _⟩ :=
    vr_source_l Z targetRank targetLimit stageBelowTarget stageRank
  have rx : Vr_d OwnerX θ stage :=
    ⟨B, F, hBX, hFX, fun t _ => hcertX t⟩
  have ry : Vr_d OwnerY θ stage :=
    ⟨C, G, hCY, hGY, fun t _ => hcertY t⟩
  have hθ : Rd_entry_d θ θ π := critical.fixed θ stageBelowCritical
  have fixed : ∀ β, M.mem β θ → Rd_entry_d β β π :=
    fun β hβ => critical.fixed β (critical.ordinal.transitive θ stageBelowCritical β hβ)
  exact ⟨hstageX, hstageY, rx, ry,
    compare.rank_fixed_l Z owner.omega owner.transitive targetTransitive
      ownerModel targetModel hθ fixed hstageX rx hstageY ry⟩

/-- The ordinal stage containing every low target value supplies the image
bound required by the accepted bounded-low comparison producer.  Only the
stage and the low target are ranked; the whole target owner is never placed
in the source owner. -/
theoremₛ js_cover_common_critical_ordinal_stage_low_graph_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' A₀ δ α LowImage θ ζ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (hfX : M.mem f X)
    (hf'Y : M.mem f' Y)
    (hAX : M.mem A X)
    (hAY : M.mem A Y)
    (hAD : M.MemberSubset A D)
    (ownerRank : V_d (kp_pair_l (ZF.modelsKP Z)) δ OwnerX)
    (ownerLimit : M.IsLimitOrdinal δ)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP Z)) α X)
    (sourceBelow : M.mem α δ)
    (targetRank : V_d (kp_pair_l (ZF.modelsKP Z)) ζ Y)
    (stageRank : V_d (kp_pair_l (ZF.modelsKP Z)) θ LowImage)
    (stageBelowOwner : M.mem θ δ)
    (stageBelowTarget : M.mem θ ζ)
    (lowValuesInStage : ∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x LowImage)
    (hA₀Owner : M.mem A₀ OwnerX)
    (low : M.MemberSubset A₀ A)
    (graphImage : Rd_entry_d f f' π) :
    ∃ C σ B B' g g' U V k,
      M.mem C OwnerX ∧
      M.mem X OwnerX ∧
      M.mem LowImage OwnerX ∧
      M.MemberSubset X C ∧
      M.MemberSubset LowImage C ∧
      M.MemberSubset LowImage Y ∧
      M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X ∧
      (∀ i x, M.mem i A → (Rd_entry_d i x σ ↔ Rd_entry_d i x π)) ∧
      M.mem B X ∧ M.mem B' Y ∧
      M.mem g X ∧ M.mem g' Y ∧
      M.mem g OwnerX ∧ M.mem g' OwnerX ∧
      Fn0_d A B g ∧ Fn0_d A B' g' ∧
      (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
      (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
      (∀ i x x', M.mem i A → Rd_entry_d i x g →
        (Rd_entry_d x x' π ↔ Rd_entry_d i x' g')) ∧
      M.mem U OwnerX ∧ M.mem V OwnerX ∧ M.mem k OwnerX ∧
      Fn0_d U V k ∧
      (∀ x, M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g) ∧
      (∀ y, M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g') ∧
      (∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧
      (∀ i x, M.mem i A₀ → Rd_entry_d i x g →
        ∃ y, Rd_entry_d i y g' ∧ Rd_entry_d x y k) ∧
      (∀ i y, M.mem i A₀ → Rd_entry_d i y g' →
        ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x y k) := by
  have stageSubset : M.MemberSubset θ ζ :=
    (v_ordinal_l (kp_pair_l (ZF.modelsKP Z)) targetRank).transitive θ stageBelowTarget
  have lowImageTarget : M.MemberSubset LowImage Y :=
    ZF.v_mono_l (kp_pair_l (ZF.modelsKP Z)) Z stageRank targetRank stageSubset
  exact js_cover_common_critical_bounded_low_comparison_code_l Z owner
    targetTransitive ownerModel targetModel compare critical κBelowHigh source target
    hnω hD hf hf' hfX hf'Y hAX hAY hAD ownerRank ownerLimit sourceRank sourceBelow
    stageRank stageBelowOwner lowImageTarget lowValuesInStage hA₀Owner low graphImage

/-- Consume the actual evidence produced by the ordinal-stage envelope.  The
consumer keeps the native row graphs, their source-owned range bijection, and
the exact row readbacks needed by the later comparison argument. -/
theoremₛ js_cover_common_critical_ordinal_stage_low_graph_evidence_consumer_l
    {OwnerX X LowImage Y A f f' A₀ π : M.Domain}
    (evidence :
      ∃ C σ B B' g g' U V k,
        M.mem C OwnerX ∧
        M.mem X OwnerX ∧
        M.mem LowImage OwnerX ∧
        M.MemberSubset X C ∧
        M.MemberSubset LowImage C ∧
        M.MemberSubset LowImage Y ∧
        M.IsRestrictionOf (kp_pair_l (ZF.modelsKP Z)) σ π X ∧
        (∀ i x, M.mem i A → (Rd_entry_d i x σ ↔ Rd_entry_d i x π)) ∧
        M.mem B X ∧ M.mem B' Y ∧
        M.mem g X ∧ M.mem g' Y ∧
        M.mem g OwnerX ∧ M.mem g' OwnerX ∧
        Fn0_d A B g ∧ Fn0_d A B' g' ∧
        (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
        (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
        (∀ i x x', M.mem i A → Rd_entry_d i x g →
          (Rd_entry_d x x' π ↔ Rd_entry_d i x' g')) ∧
        M.mem U OwnerX ∧ M.mem V OwnerX ∧ M.mem k OwnerX ∧
        Fn0_d U V k ∧
        (∀ x, M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g) ∧
        (∀ y, M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g') ∧
        (∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π) ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V ∧
        (∀ i x, M.mem i A₀ → Rd_entry_d i x g →
          ∃ y, Rd_entry_d i y g' ∧ Rd_entry_d x y k) ∧
        (∀ i y, M.mem i A₀ → Rd_entry_d i y g' →
          ∃ x, Rd_entry_d i x g ∧ Rd_entry_d x y k)) :
    ∃ B B' g g' U V k,
      M.mem g OwnerX ∧ M.mem g' OwnerX ∧
      Fn0_d A B g ∧ Fn0_d A B' g' ∧
      (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
      (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
      M.mem U OwnerX ∧ M.mem V OwnerX ∧ M.mem k OwnerX ∧
      Fn0_d U V k ∧
      (∀ x, M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g) ∧
      (∀ y, M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g') ∧
      (∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π) ∧
      M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V := by
  obtain_dep ⟨C, σ, B, B', g, g', U, V, k,
    _hC, _hXOwner, _hImageOwner, _hAC, _hImageC, _hImageY, _hσπ, _lowRow,
    _hBX, _hB'Y, _hgX, _hg'Y, hgOwner, hg'Owner,
    hgFn, hg'Fn, hgRead, hg'Read, _exactRelation,
    hUOwner, hVOwner, hkOwner, hkFn, uRead, vRead, kRead,
    kBij, _forward, _backward⟩ := evidence
  exact ⟨B, B', g, g', U, V, k,
    hgOwner, hg'Owner, hgFn, hg'Fn, hgRead, hg'Read,
    hUOwner, hVOwner, hkOwner, hkFn, uRead, vRead, kRead, kBij⟩

/-- End-to-end consumer of the two actual producers: the common stage is
pointwise fixed, and its bounded low image yields the native low comparison
graph in the source owner. -/
theoremₛ js_cover_common_critical_ordinal_stage_low_graph_with_fixed_segment_l
    {ω μ K OwnerX OwnerR c d OwnerY OwnerS π high highImage κ n D
      X R K₀ K' Y S A f f' A₀ δ α η LowImage θ ζ : M.Domain}
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω μ K OwnerX OwnerR)
    (targetTransitive : M.TransitiveSet OwnerY)
    (ownerModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) c OwnerX OwnerR)
    (targetModel : Smem_d (kp_pair_l (ZF.modelsKP Z)) d OwnerY OwnerS)
    (compare : Smap_d (kp_pair_l (ZF.modelsKP Z)) ω c d OwnerX OwnerY π)
    (critical : Wd_crit_d (kp_pair_l (ZF.modelsKP Z)) OwnerX π high highImage)
    (κBelowHigh : M.mem κ high)
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K₀ X R)
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K' Y S)
    (hnω : M.mem n ω)
    (hD : Ep_space_d κ n D)
    (hf : Ep_fun_d κ X n f)
    (hf' : Ep_fun_d κ Y n f')
    (hfX : M.mem f X)
    (hf'Y : M.mem f' Y)
    (hAX : M.mem A X)
    (hAY : M.mem A Y)
    (hAD : M.MemberSubset A D)
    (ownerRank : V_d (kp_pair_l (ZF.modelsKP Z)) δ OwnerX)
    (ownerLimit : M.IsLimitOrdinal δ)
    (targetOwnerRank : V_d (kp_pair_l (ZF.modelsKP Z)) η OwnerY)
    (targetOwnerLimit : M.IsLimitOrdinal η)
    (sourceRank : V_d (kp_pair_l (ZF.modelsKP Z)) α X)
    (sourceBelow : M.mem α δ)
    (targetRank : V_d (kp_pair_l (ZF.modelsKP Z)) ζ Y)
    (stageRank : V_d (kp_pair_l (ZF.modelsKP Z)) θ LowImage)
    (stageBelowOwner : M.mem θ δ)
    (stageBelowTargetOwner : M.mem θ η)
    (stageBelowCritical : M.mem θ κ)
    (stageBelowTarget : M.mem θ ζ)
    (lowValuesInStage : ∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x LowImage)
    (hA₀Owner : M.mem A₀ OwnerX)
    (low : M.MemberSubset A₀ A)
    (graphImage : Rd_entry_d f f' π) :
    (∀ x, M.mem x LowImage → Rd_entry_d x x π) ∧
      ∃ B B' g g' U V k,
        M.mem g OwnerX ∧ M.mem g' OwnerX ∧
        Fn0_d A B g ∧ Fn0_d A B' g' ∧
        (∀ i x, Rd_entry_d i x g ↔ M.mem i A ∧ Rd_entry_d i x f) ∧
        (∀ i x, Rd_entry_d i x g' ↔ M.mem i A ∧ Rd_entry_d i x f') ∧
        M.mem U OwnerX ∧ M.mem V OwnerX ∧ M.mem k OwnerX ∧
        Fn0_d U V k ∧
        (∀ x, M.mem x U ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i x g) ∧
        (∀ y, M.mem y V ↔ ∃ i, M.mem i A₀ ∧ Rd_entry_d i y g') ∧
        (∀ x y, Rd_entry_d x y k ↔ M.mem x U ∧ Rd_entry_d x y π) ∧
        M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) k U V := by
  have fixedEvidence := js_cover_common_critical_ordinal_stage_fixed_l Z owner
    targetTransitive ownerModel targetModel compare critical
    ownerRank ownerLimit targetOwnerRank targetOwnerLimit stageRank
    stageBelowOwner stageBelowTargetOwner
    (critical.ordinal.transitive κ κBelowHigh θ stageBelowCritical)
  have graphEvidence := js_cover_common_critical_ordinal_stage_low_graph_l Z owner
    targetTransitive ownerModel targetModel compare critical κBelowHigh source target
    hnω hD hf hf' hfX hf'Y hAX hAY hAD ownerRank ownerLimit sourceRank sourceBelow
    targetRank stageRank stageBelowOwner stageBelowTarget lowValuesInStage
    hA₀Owner low graphImage
  have graph := js_cover_common_critical_ordinal_stage_low_graph_evidence_consumer_l Z
    graphEvidence
  exact ⟨fixedEvidence.2.2.2.2, graph⟩

private set_predicate js_cover_low_row_crossing_d / js_cover_low_row_crossing_m
    (f LowImage e bound values i) in M using Z.1 :=
  ⟪∃ ρ ∈ bound, ∃ x ∈ values,
    rd_entry0_sat_l(i, ρ, e) ∧ rd_entry0_sat_l(i, x, f) ∧ x ∉ LowImage⟫

private theorem js_cover_low_row_crossing_delta_l {N : Nat}
    (f LowImage e bound values i : Term N) :
    (js_cover_low_row_crossing_m f LowImage e bound values i).IsDelta0 := by
  unfold js_cover_low_row_crossing_m
  refine .existsMem _ (.existsMem _ ?_)
  exact .conj (rd_entry0_delta_l ..)
    (.conj (rd_entry0_delta_l ..) (.neg (.mem _ _)))

private set_predicate js_cover_low_row_code_d / js_cover_low_row_code_m
    (rows e ρ) in M using Z.1 :=
  ⟪∃ i ∈ rows, rd_entry0_sat_l(i, ρ, e)⟫

private theorem js_cover_low_row_code_delta_l {N : Nat}
    (rows e ρ : Term N) :
    (js_cover_low_row_code_m rows e ρ).IsDelta0 := by
  unfold js_cover_low_row_code_m
  exact .existsMem _ (rd_entry0_delta_l ..)

/-- Original-code decision for the low rows.  The crossing rows and their
ordinal codes are separated in the actual target model.  If no code occurs,
every low value lies in the proposed image stage.  Otherwise the least code
recovers the first crossing row and proves that all earlier coded rows stay
in the stage. -/
theoremₛ js_cover_common_critical_low_row_original_code_decision_l
    {ω κ K Y S A f' LowImage e bound : M.Domain}
    (target : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K Y S)
    (hAY : M.mem A Y)
    (hf'Y : M.mem f' Y)
    (fnF' : Fn0_d A Y f')
    (hLowImageY : M.mem LowImage Y)
    (heY : M.mem e Y)
    (hboundY : M.mem bound Y)
    (rowCode : M.IsSetInjectionFromTo (kp_pair_l (ZF.modelsKP Z)) e A bound) :
    (∀ i x, M.mem i A → Rd_entry_d i x f' → M.mem x LowImage) ∨
      ∃ i ρ x,
        M.mem i A ∧
        Rd_entry_d i ρ e ∧
        Rd_entry_d i x f' ∧
        ¬ M.mem x LowImage ∧
        ∀ j σ y,
          M.mem j A →
          Rd_entry_d j σ e →
          M.mem σ ρ →
          Rd_entry_d j y f' →
          M.mem y LowImage := by
  classical
  obtain_dep ⟨_, targetModel⟩ := target.code
  obtain_dep ⟨pairMembers, pairMembersY, unionPairs⟩ :=
    (target.algebra_l (ZF.modelsKP Z)).union f' hf'Y
  obtain_dep ⟨values, valuesY, unionValues⟩ :=
    (target.algebra_l (ZF.modelsKP Z)).union pairMembers pairMembersY
  have valueBound {i x} (entry : Rd_entry_d i x f') : M.mem x values := by
    obtain_dep ⟨p, hpair, hp⟩ := entry
    obtain_dep ⟨q, hq, hx⟩ := (kpair_union_l M hpair x).mpr (Or.inr rfl)
    exact (unionValues x).mpr ⟨q, (unionPairs q).mpr ⟨p, hp, hq⟩, hx⟩
  let φ : UnarySchema 5 := {
    code := closedₛ (js_cover_low_row_crossing_m
      (.bound 1) (.bound 2) (.bound 3) (.bound 4) (.bound 5) .newest) }
  let ρ : Env M 5 :=
    ⟨fun i => [f', LowImage, e, bound, values].get i, fun _ => Y⟩
  have hφ : Formula.IsDelta0 φ.code.erase := by
    simp only [schema_read, φ]
    exact js_cover_low_row_crossing_delta_l ..
  have readRow (i : M.Domain) : φ.denote ρ i ↔
      ∃ σ x, M.mem σ bound ∧ M.mem x values ∧
        Rd_entry_d i σ e ∧ Rd_entry_d i x f' ∧ ¬ M.mem x LowImage := by
    have read : φ.denote ρ i ↔
        js_cover_low_row_crossing_d f' LowImage e bound values i :=
      readₛ js_cover_low_row_crossing_sat_l Z ..
    exact read.trans ⟨
      fun ⟨σ, hσ, x, hx, he, hf, hout⟩ => ⟨σ, x, hσ, hx, he, hf, hout⟩,
      fun ⟨σ, x, hσ, hx, he, hf, hout⟩ => ⟨σ, hσ, x, hx, he, hf, hout⟩⟩
  have params : ∀ i, M.mem (ρ.bound i) Y :=
    Fin.cases hf'Y (Fin.cases hLowImageY (Fin.cases heY
      (Fin.cases hboundY (Fin.cases valuesY (fun i => i.elim0)))))
  obtain_dep ⟨crossRows, hcrossRowsY, hcrossRows⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega target.transitive targetModel target.theory
      φ hφ ρ params hAY
  have rowRead (i : M.Domain) : M.mem i crossRows ↔
      M.mem i A ∧ ∃ σ x, M.mem σ bound ∧ M.mem x values ∧
        Rd_entry_d i σ e ∧ Rd_entry_d i x f' ∧ ¬ M.mem x LowImage :=
    (hcrossRows i).trans (and_congr_right fun _ => readRow i)
  let ψ : UnarySchema 2 := {
    code := closedₛ (js_cover_low_row_code_m (.bound 1) (.bound 2) .newest) }
  let η : Env M 2 := ⟨fun i => [crossRows, e].get i, fun _ => Y⟩
  have hψ : Formula.IsDelta0 ψ.code.erase := by
    simp only [schema_read, ψ]
    exact js_cover_low_row_code_delta_l ..
  have readCode (σ : M.Domain) : ψ.denote η σ ↔
      ∃ i, M.mem i crossRows ∧ Rd_entry_d i σ e :=
    readₛ js_cover_low_row_code_sat_l Z ..
  obtain_dep ⟨codes, _hcodesY, hcodes⟩ :=
    sc_separate_source_l (kp_pair_l (ZF.modelsKP Z)) Z target.omega target.transitive targetModel target.theory
      ψ hψ η (Fin.cases hcrossRowsY (Fin.cases heY (fun i => i.elim0))) hboundY
  have codeRead (ρ : M.Domain) : M.mem ρ codes ↔
      M.mem ρ bound ∧ ∃ i, M.mem i crossRows ∧ Rd_entry_d i ρ e :=
    (hcodes ρ).trans (and_congr_right fun _ => readCode ρ)
  by_cases hcodesNonempty : ∃ ρ, M.mem ρ codes
  · obtain_dep ⟨ρ, hρcodes, hmin⟩ :=
      KP.mem_minimal_exists_d (ZF.modelsKP Z) hcodesNonempty
    obtain_dep ⟨_hρbound, i, hiRows, hiρe⟩ := (codeRead ρ).mp hρcodes
    obtain_dep ⟨hiA, ρ', x, _hρ'bound, _hxValues, hiρ'e, hixf', hxNot⟩ :=
      (rowRead i).mp hiRows
    have hρ'eq : ρ' = ρ := rowCode.1.1.2 i ρ' ρ hiρ'e hiρe
    subst ρ'
    refine Or.inr ⟨i, ρ, x, hiA, hiρe, hixf', hxNot, ?_⟩
    intro j σ y hjA hjσe hσρ hjyf'
    apply Classical.byContradiction
    intro hyNot
    have hσbound : M.mem σ bound := rowCode.1.output_mem_of_pairMember hjσe
    have hjRows : M.mem j crossRows := (rowRead j).mpr
      ⟨hjA, σ, y, hσbound, valueBound hjyf', hjσe, hjyf', hyNot⟩
    have hσcodes : M.mem σ codes := (codeRead σ).mpr ⟨hσbound, j, hjRows, hjσe⟩
    exact hmin σ hσcodes hσρ
  · left
    intro i x hiA hixf'
    apply Classical.byContradiction
    intro hxNot
    obtain_dep ⟨ρ, hρbound, hiρe⟩ := rowCode.1.2.2 i hiA
    have hiRows : M.mem i crossRows := (rowRead i).mpr
      ⟨hiA, ρ, x, hρbound, valueBound hixf', hiρe, hixf', hxNot⟩
    have hρcodes : M.mem ρ codes := (codeRead ρ).mpr ⟨hρbound, i, hiRows, hiρe⟩
    exact hcodesNonempty ⟨ρ, hρcodes⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
