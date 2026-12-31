import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxFirstRootMeasureObjectReturn
import Conjectures.YesMetaSetTheory.JensenSteelRound069TerminalOwnerRootAgreement.LocalCoreNonrootOriginalMeasure

/-! # Lemma 4.8: the first-root sequence-stability instance

The first-root return supplies the minimal internal successors.  The actual
late-node measure row is then transferred through the lowered first-section
comparison to the last root's original sequence row.  Sequence stability at
that root forbids the resulting total row carrying the same measure object.
-/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_first_root_sequence_successor_limit_l
    {ω κ K X R δ : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (next : Js_internal_cardinal_successor_d Z X κ δ) :
    M.IsLimitOrdinal δ := by
  obtain_dep ⟨oδ, κδ, δX, cardinal, _numbering⟩ :=
    js_phalanx_internal_successor_numbering_l Z source next
  rcases oδ.classify Z.1 with empty | ⟨η, oη, succ⟩ | lim
  · exact (empty κ κδ).elim
  · have ηδ := succ.predecessor_mem
    have ηX := source.transitive δ δX η ηδ
    have κη : M.MemberSubset κ η := by
      rcases (succ κ).mp κδ with lt | same
      · exact oη.transitive κ lt
      · exact fun x hx => (same x).mp hx
    have ωη : M.MemberSubset ω η := fun x hx => κη x (source.below x hx)
    obtain_dep ⟨c, model⟩ := source.code
    obtain_dep ⟨e, eX, identity, diag⟩ :=
      sc_identity_l Z source.omega source.transitive model source.theory ηX
    have bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e η η :=
      ⟨⟨fn0_function_l (ZF.modelsKP Z) identity, fun x y z xz yz =>
        ((diag x z).mp xz).2.trans ((diag y z).mp yz).2.symm⟩,
        fun x hx => ⟨x, hx, (diag x x).mpr ⟨hx, rfl⟩⟩⟩
    obtain_dep ⟨S, f, _, fX, owned, numbered⟩ :=
      sc_insert_enumeration_l Z source.omega source.transitive model source.theory
        source.omega_mem ηX ωη ηX eX ηX bij
    have same : S = δ := by
      apply Z.1.eq_of_same_members
      intro x
      refine (owned x).trans ((succ x).trans ?_).symm
      apply or_congr Iff.rfl
      exact ⟨Z.1.eq_of_same_members x η, fun eq => by subst x; exact fun _ => Iff.rfl⟩
    exact (cardinal η f ηδ fX (same ▸ numbered)).elim
  · exact lim

private theoremₛ js_phalanx_first_root_sequence_comparison_l
    {ω κ δ ρ X R Y S cut : M.Domain}
    (comp : Js_phalanx_measure_comparison_d Z ω κ cut ρ X R Y S)
    (next : Js_internal_cardinal_successor_d Z X κ δ)
    (bound : δ = cut ∨ M.mem δ cut) :
    Js_phalanx_measure_comparison_d Z ω κ δ ρ X R Y S := by
  obtain_dep ⟨K, J, A, α, P, μ, τ, C, earlySource, lateSource, oα, early, earlyAcc,
      oμ, late, lateAcc, τα, τμ, earlyShared, lateShared, trace, oρ, height, ρY,
      _limCut, boundCut, equalCut, ρCard⟩ := comp
  have limδ := js_phalanx_first_root_sequence_successor_limit_l Z earlySource next
  have δbound : δ = ρ ∨ M.mem δ ρ := by
    rcases bound with eq | lt
    · subst δ
      exact boundCut
    · rcases boundCut with eq | h
      · exact Or.inr (eq ▸ lt)
      · exact Or.inr (oρ.transitive cut h δ lt)
  have equalδ : δ = ρ → Ra_height_d ρ X ∨
      ∃ ζ f, M.mem ζ ρ ∧ M.mem f X ∧ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ ρ := by
    intro δρEq
    have cutρ : cut = ρ := by
      rcases bound with eq | lt
      · exact eq.symm.trans δρEq
      · rcases boundCut with eq | h
        · exact eq
        · have ρcut : M.mem ρ cut := δρEq ▸ lt
          exact (KP.mem_irrefl_d (ZF.modelsKP Z) ρ (oρ.transitive cut h ρ ρcut)).elim
    exact equalCut cutρ
  exact ⟨K, J, A, α, P, μ, τ, C, earlySource, lateSource, oα, early, earlyAcc,
    oμ, late, lateAcc, τα, τμ, earlyShared, lateShared, trace, oρ, height, ρY,
    limδ, δbound, equalδ, ρCard⟩

/-- Transfer the actual late-node measure row to the last root's original
sequence row.  The output keeps the same `U`, the original payload, and the
root-internal minimal successor used by the comparison. -/
theoremₛ js_phalanx_first_root_original_measure_sequence_row_l
    {ω a α T Q G E Applied Degrees N L D H Seq s k croot bpred appliedRoot dtarget
      p κ ℓ F degree δP δW j dlate W V Ppred Rpred Y S cut U Hmeasure : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (comparison : Js_phalanx_comparison_geometry_d Z ω a Q E L H)
    (rootStep : Js_phalanx_applied_step_d T Q E Applied Degrees D a s k croot bpred
      appliedRoot dtarget p κ ℓ F degree)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) croot W V)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) bpred Ppred Rpred)
    (ka : M.mem k a) (aj : M.mem a j)
    (lateRow : Rd_entry_d j dlate Q)
    (lateCode : KPair_d M dlate Y S)
    (cutRow : Rd_entry_d k cut L)
    (nextP : Js_internal_cardinal_successor_d Z Ppred κ δP)
    (boundP : δP = cut ∨ M.mem δP cut)
    (nextW : Js_internal_cardinal_successor_d Z W κ δW)
    (boundW : δW = cut ∨ M.mem δW cut)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (family : Em_source_d ω κ ℓ Y F)
    (ownerMeasure : Js_owner_measure_d Z ω Y κ ℓ F Hmeasure U) :
    ∃ A ν row H', Rd_entry_d a A Seq ∧ M.mem row A ∧ Rd_triple_d row ν κ F ∧
      Em_source_d ω κ ℓ W F ∧ Js_owner_measure_d Z ω W κ ℓ F H' U := by
  have okj : M.mem k j := by
    have oj := tree.order.ordinal.mem ((tree.model_domain j).mpr ⟨dlate, lateRow⟩)
    exact oj.transitive a aj k ka
  obtain_dep ⟨_, _, κ₀, ℓ₀, F₀, ρ, _payload₀, _lengthRow, comp⟩ :=
    comparison.first_section (i := k) (j := j) (b := bpred) (d := dlate)
      (X := Ppred) (R := Rpred) (Y := Y) (S := S) (κ := κ) (δ := δP)
      (cut := cut) (c := croot) (W := W) (V := V) (p := p)
      okj rootStep.predecessor_row lateRow predecessor.1.1 lateCode nextP boundP ka
      rootStep.owner_row owner.1.1 rootStep.operation_row cutRow
  have compδ := js_phalanx_first_root_sequence_comparison_l Z comp nextW boundW
  exact js_local_core_nonroot_original_measure_bridge_l Z sequenceMoves
    rootStep.owner_row owner.1.1 rootStep.operation_row rootStep.payload
    compδ nextW family ownerMeasure

/-- Concrete first-root consumer of Lemma 4.8.  The returned measure is not
assumed absent and is not assumed to have a pre-registered sequence row: the
row is produced from the original late measure data and the actual root
operation, then forbidden by root sequence stability. -/
theoremₛ js_phalanx_first_root_sequence_stability_instance_l
    {ω Ω a α T Q G E Applied Degrees N L D H Seq s k croot bpred appliedRoot dtarget
      p κ ℓ F degree Kowner Kpred j dlate W V Ppred Rpred Yroot Sroot Y S cut U rootMap
      Hmeasure γ : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (first : Js_first_exchange_d T E N)
    (comparison : Js_phalanx_comparison_geometry_d Z ω a Q E L H)
    (rootStep : Js_phalanx_applied_step_d T Q E Applied Degrees D a s k croot bpred
      appliedRoot dtarget p κ ℓ F degree)
    (ownerSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kowner W V)
    (predecessorSource : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω ω Kpred Ppred Rpred)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) croot W V)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) bpred Ppred Rpred)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) dtarget Yroot Sroot)
    (targetTrans : M.TransitiveSet Yroot)
    (rootActive : It_active_d Z ω croot bpred dtarget rootMap p)
    (oΩ : M.IsOrdinal Ω)
    (noΩOwner : ¬ M.mem Ω W)
    (predecessorHeight : Ra_height_d Ω Ppred)
    (exchange : ∀ h v l, M.mem h a → Rd_entry_d h v N → Rd_entry_d h l L →
      M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l W ∧
        ∀ ζ f, M.mem ζ l → M.mem f W → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ l)
    (ka : M.mem k a) (aj : M.mem a j)
    (lateRow : Rd_entry_d j dlate Q)
    (lateCode : KPair_d M dlate Y S)
    (cutRow : Rd_entry_d k cut L)
    (sequenceMoves : Js_phalanx_sequence_moves_d Q E Seq)
    (family : Em_source_d ω κ ℓ Y F)
    (ownerMeasure : Js_owner_measure_d Z ω Y κ ℓ F Hmeasure U)
    (height : Ra_height_d Ω W)
    (largest : Js_phalanx_largest_cardinal_d Z W γ)
    (cofinality : Js_internal_cofinality_d W κ γ)
    (stable : Js_phalanx_sequence_stable_at_d Z ω Ω Q Seq a) : False := by
  obtain_dep ⟨hκY, hUY, normalY⟩ := ownerMeasure.2.2.2
  have measure : Js_phalanx_normal_measure_d Y κ U := ⟨hκY, hUY, normalY⟩
  obtain_dep ⟨δP, δW, A, αidx, Pidx, μ, τ, C, b, B, nextP, boundP, nextW, boundW,
      oαidx, oμ, τα, τμ, early, late, earlyAcc, lateAcc, earlyShared, lateShared, trace,
      bτ, bC, bW, bY, earlyLow, low, lowHeight, uBound, uC, uW, lateNext, returned⟩ :=
    js_phalanx_first_root_measure_object_return_l Z tree first comparison rootStep
      ownerSource predecessorSource owner predecessor target targetTrans rootActive oΩ noΩOwner
      predecessorHeight exchange ka aj lateRow lateCode cutRow measure
  obtain_dep ⟨Aroot, ν, row, Hroot, seqRow, rowMem, triple, familyW, ownerW⟩ :=
    js_phalanx_first_root_original_measure_sequence_row_l Z tree comparison rootStep
      owner predecessor ka aj lateRow lateCode cutRow nextP boundP nextW boundW
      sequenceMoves family ownerMeasure
  exact stable rootStep.owner_row owner.1.1 seqRow height largest cofinality
    ⟨ν, row, ℓ, F, rowMem, triple, familyW⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
