import Conjectures.YesMetaSetTheory.JensenSteelCollapsingThickHullEqualsDef.Support.SetTheory_InnerModel_CoreModel_NoWoodin_PhalanxMeasureAgreementBelowSuccessor
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxHeightFromOriginalExtender.PhalanxOverflowStability

/-! # Lemma 4.8: the first-root measure-object return

The early predecessor of the first extender at the last root supplies the
internal successor previously required by `first_section`.  The same original
operation bounds the critical point by the original exchange cut.  A second
successor in the last root then lowers the actual common-layer comparison to
a Jensen initial segment and returns the same normal measure object.
 -/


namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

private theoremₛ js_phalanx_first_root_successor_limit_l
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

private theoremₛ js_phalanx_first_root_no_short_bijection_l
    {ω κ K X R J P S cut a f : M.Domain}
    (parent : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (owner : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J P S)
    (back : Ea_subset_d ω κ X P)
    (oCut : M.IsOrdinal cut) (κcut : M.mem κ cut)
    (cardinal : ∀ b g, M.mem b cut → M.mem g P →
      ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) g b cut)
    (short : a = κ ∨ M.mem a κ) (fX : M.mem f X)
    (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a cut) : False := by
  have aP := short.elim (fun eq => eq.symm ▸ owner.cardinal_mem)
    (owner.transitive κ owner.cardinal_mem a)
  have aCut := short.elim (fun eq => eq.symm ▸ κcut) (oCut.transitive κ κcut a)
  have aκ : M.MemberSubset a κ :=
    short.elim (fun eq x hx => eq ▸ hx) ((oCut.mem κcut).transitive a)
  obtain_dep ⟨W, hW, bound, iso⟩ := ep_transitive_code_l Z parent oCut.transitive fX bij
  have fP := (back.collapse_l Z parent owner aP
    ((owner.cardinal_small_l (ZF.modelsKP Z)).mono_l aκ) hW (fun p hp => by
      obtain_dep ⟨x, hx, y, hy, pair⟩ := bound p hp
      exact ⟨x, aκ x hx, y, aκ y hy, pair⟩) iso).2
  exact cardinal a f aCut fP bij

/-- The earliest-predecessor rule puts the critical point of the original
last-root operation strictly below the exchange cut at its predecessor. -/
theoremₛ js_phalanx_first_root_critical_below_cut_l
    {T E N s a k p κ ℓ F ν cut : M.Domain}
    (funν : M.IsSetFunction (kp_pair_l (ZF.modelsKP Z)) N)
    (first : Js_first_exchange_d T E N)
    (succ : M.SuccessorOf s a)
    (pred : It_pred_d T k s)
    (move : Rd_entry_d a p E)
    (payload : It_payload_d p κ ℓ F)
    (νRow : Rd_entry_d k ν N)
    (νcut : M.MemberSubset ν cut) :
    M.mem κ cut := by
  obtain_dep ⟨⟨v, vRow, κv⟩, _⟩ :=
    (first a s p κ ℓ F succ move payload k pred.1).mp pred
  have κν : M.mem κ ν := (funν.2 k v ν vRow νRow) ▸ κv
  exact νcut κ κν

/-- A cardinal exchange cut in the actual early source supplies its internal
successor, with the same cut as an upper bound. -/
theoremₛ js_phalanx_first_root_internal_successor_l
    {ω κ K X R cut : M.Domain}
    (source : Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ K X R)
    (oCut : M.IsOrdinal cut) (cutX : M.mem cut X) (κcut : M.mem κ cut)
    (cutCard : ∀ ζ f, M.mem ζ cut → M.mem f X →
      ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f ζ cut) :
    ∃ δ, Js_internal_cardinal_successor_d Z X κ δ ∧
      (δ = cut ∨ M.mem δ cut) := by
  refine js_phalanx_internal_successor_bound_l Z source cutX oCut κcut ?_
  intro a f short fX bij
  exact cutCard a f (short.elim (fun eq => eq.symm ▸ κcut)
    (oCut.transitive κ κcut a)) fX bij

private theoremₛ js_phalanx_first_root_comparison_l
    {ω κ δ ρ X R Y S cut : M.Domain}
    (comp : Js_phalanx_measure_comparison_d Z ω κ cut ρ X R Y S)
    (next : Js_internal_cardinal_successor_d Z X κ δ)
    (bound : δ = cut ∨ M.mem δ cut) :
    Js_phalanx_measure_comparison_d Z ω κ δ ρ X R Y S := by
  obtain_dep ⟨K, J, A, α, P, μ, τ, C, earlySource, lateSource, oα, early, earlyAcc,
      oμ, late, lateAcc, τα, τμ, earlyShared, lateShared, trace, oρ, height, ρY,
      _limCut, boundCut, equalCut, ρCard⟩ := comp
  have limδ := js_phalanx_first_root_successor_limit_l Z earlySource next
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

/-- Lower the actual first-section comparison to a root-internal successor.
The output keeps the common Jensen initial segment, the same measure object,
and the corresponding internal successor in the late model. -/
theoremₛ js_phalanx_first_root_measure_object_prefix_l
    {ω κ δ ρ X R Y S U cut : M.Domain}
    (comp : Js_phalanx_measure_comparison_d Z ω κ cut ρ X R Y S)
    (next : Js_internal_cardinal_successor_d Z X κ δ)
    (bound : δ = cut ∨ M.mem δ cut)
    (measure : Js_phalanx_normal_measure_d Y κ U) :
    ∃ A α P μ τ C b B,
      M.IsOrdinal α ∧ M.IsOrdinal μ ∧ M.MemberSubset τ α ∧ M.mem τ μ ∧
      Ja_value_d A α X ∧ Ja_value_d P μ Y ∧
      Ra_acceptable_d (ZF.modelsKP Z) A α ∧ Ra_acceptable_d (ZF.modelsKP Z) P μ ∧
      Ja_value_d A τ C ∧ Ja_value_d P τ C ∧
      (∀ x, M.mem x C → (M.mem x P ↔ M.mem x A)) ∧
      M.mem b τ ∧ M.mem B C ∧ M.mem B X ∧ M.mem B Y ∧
      Ja_value_d A b B ∧ Ja_value_d P b B ∧ Ra_height_d δ B ∧
      M.MemberSubset U B ∧ M.mem U C ∧ M.mem U X ∧
      Js_internal_cardinal_successor_d Z Y κ δ ∧
      Js_phalanx_normal_measure_d X κ U := by
  have compδ := js_phalanx_first_root_comparison_l Z comp next bound
  obtain_dep ⟨δρ, lateNext, _, returned⟩ :=
    js_phalanx_measure_comparison_cardinal_l Z compδ next measure
  obtain_dep ⟨K, J, A, α, P, μ, τ, C, earlySource, lateSource, oα, early, earlyAcc,
      oμ, late, lateAcc, τα, τμ, earlyShared, lateShared, trace, oρ, height, ρY,
      limδ, _boundδ, _equalδ, lateCardinal⟩ := compδ
  obtain_dep ⟨b, B, bτ, bC, bX, bY, earlyLow, low, lowHeight, uBound, uC, uX, _returned⟩ :=
    js_phalanx_measure_agreement_below_successor_l Z earlySource lateSource oα early earlyAcc
      oμ late lateAcc τα τμ earlyShared lateShared trace oρ height ρY lateCardinal
      limδ δρ next measure
  exact ⟨A, α, P, μ, τ, C, b, B, oα, oμ, τα, τμ, early, late, earlyAcc, lateAcc,
    earlyShared, lateShared, trace, bτ, bC, bX, bY, earlyLow, low, lowHeight, uBound, uC, uX,
    lateNext, returned⟩

/-- Discharge the predecessor-successor premise of the actual `first_section`.
The original last-root active edge and exchange cardinality construct that
successor in the real predecessor.  A root-internal successor then returns
the same measure object through the common initial segment. -/
theoremₛ js_phalanx_first_root_measure_object_return_l
    {ω Ω a α T Q G E Applied Degrees N L D H s k croot bpred appliedRoot dtarget
      p κ ℓ F degree Kowner Kpred j dlate W V Ppred Rpred Yroot Sroot Y S cut U rootMap : M.Domain}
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
    (measure : Js_phalanx_normal_measure_d Y κ U) :
    ∃ δP δW A αidx Pidx μ τ C b B,
      Js_internal_cardinal_successor_d Z Ppred κ δP ∧
      (δP = cut ∨ M.mem δP cut) ∧
      Js_internal_cardinal_successor_d Z W κ δW ∧
      (δW = cut ∨ M.mem δW cut) ∧
      M.IsOrdinal αidx ∧ M.IsOrdinal μ ∧ M.MemberSubset τ αidx ∧ M.mem τ μ ∧
      Ja_value_d A αidx W ∧ Ja_value_d Pidx μ Y ∧
      Ra_acceptable_d (ZF.modelsKP Z) A αidx ∧ Ra_acceptable_d (ZF.modelsKP Z) Pidx μ ∧
      Ja_value_d A τ C ∧ Ja_value_d Pidx τ C ∧
      (∀ x, M.mem x C → (M.mem x Pidx ↔ M.mem x A)) ∧
      M.mem b τ ∧ M.mem B C ∧ M.mem B W ∧ M.mem B Y ∧
      Ja_value_d A b B ∧ Ja_value_d Pidx b B ∧ Ra_height_d δW B ∧
      M.MemberSubset U B ∧ M.mem U C ∧ M.mem U W ∧
      Js_internal_cardinal_successor_d Z Y κ δW ∧
      Js_phalanx_normal_measure_d W κ U := by
  obtain_dep ⟨h, hα, hsucc⟩ := (tree.lambda_domain k).mp ⟨cut, cutRow⟩
  obtain ⟨ν, νRow⟩ := (tree.nu_domain k).mpr ⟨h, hα, hsucc⟩
  obtain_dep ⟨oCut, νcut, cutW, cutCard⟩ := exchange k ν cut ka νRow cutRow
  obtain_dep ⟨loc, agree, _ultra⟩ :=
    rootActive.read_l Z ownerSource predecessorSource owner predecessor target targetTrans
      rootStep.payload
  obtain_dep ⟨_, hκ, _, _, sat⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ownerSource.code).mp loc
  have pre := ((Formula.satisfies_conj_iff _ _ _).mp sat).1
  simp only [ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
  have ωκ : M.mem ω κ := pre.2.2.1
  have oκ := (loc.ordinals_l (ZF.modelsKP Z) ownerSource.transitive ownerSource.code).1
  obtain_dep ⟨_, ownerκ⟩ := ownerSource.rebase_l hκ (oκ.transitive ω ωκ)
    (sc_ordinal_small_l Z ownerSource.omega ownerSource.transitive owner ownerSource.theory hκ oκ)
  obtain_dep ⟨_, predecessorκ⟩ :=
    agree.subset_l.alphabet_l Z ownerκ predecessorSource oκ
  have κcut : M.mem κ cut :=
    js_phalanx_first_root_critical_below_cut_l Z tree.nus first rootStep.successor
      rootStep.predecessor rootStep.operation_row rootStep.payload νRow νcut
  have cutΩ : M.mem cut Ω := by
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) oCut oΩ with eq | lt | gt
    · exact (noΩOwner (eq ▸ cutW)).elim
    · exact lt
    · exact (noΩOwner (ownerSource.transitive cut cutW Ω gt)).elim
  have cutPred : M.mem cut Ppred := ((predecessorHeight cut).mp cutΩ).1
  have back : Ea_subset_d ω κ Ppred W := fun n D A hn space sub =>
    (agree n D A hn space sub).mpr
  obtain_dep ⟨δP, nextP, boundP⟩ :=
    js_phalanx_internal_successor_bound_l Z predecessorκ cutPred oCut κcut
      (fun a f short fPred bij =>
        js_phalanx_first_root_no_short_bijection_l Z predecessorκ ownerκ back oCut κcut
          cutCard short fPred bij)
  obtain_dep ⟨δW, nextW, boundW⟩ :=
    js_phalanx_first_root_internal_successor_l Z ownerκ oCut cutW κcut cutCard
  have okj : M.mem k j := by
    have oj := tree.order.ordinal.mem ((tree.model_domain j).mpr ⟨dlate, lateRow⟩)
    exact oj.transitive a aj k ka
  obtain_dep ⟨_, _, κ₀, ℓ₀, F₀, ρ, _payload₀, _lengthRow, comp⟩ :=
    comparison.first_section (i := k) (j := j) (b := bpred) (d := dlate)
      (X := Ppred) (R := Rpred) (Y := Y) (S := S) (κ := κ) (δ := δP)
      (cut := cut) (c := croot) (W := W) (V := V) (p := p)
      okj rootStep.predecessor_row lateRow predecessor.1.1 lateCode nextP boundP ka
      rootStep.owner_row owner.1.1 rootStep.operation_row cutRow
  obtain_dep ⟨A, αidx, Pidx, μ, τ, C, b, B, oαidx, oμ, τα, τμ, early, late,
      earlyAcc, lateAcc, earlyShared, lateShared, trace, bτ, bC, bW, bY, earlyLow,
      low, lowHeight, uBound, uC, uW, lateNext, returned⟩ :=
    js_phalanx_first_root_measure_object_prefix_l Z comp nextW boundW measure
  exact ⟨δP, δW, A, αidx, Pidx, μ, τ, C, b, B, nextP, boundP, nextW, boundW,
    oαidx, oμ, τα, τμ, early, late, earlyAcc, lateAcc, earlyShared, lateShared, trace,
    bτ, bC, bW, bY, earlyLow, low, lowHeight, uBound, uC, uW, lateNext, returned⟩

/-- The concrete Lemma 4.8 consumer for `ξ < α < γ`.  Stability of the last
root contradicts the returned measure object; no full-sequence totality or
predecessor sequence-stability premise is used. -/
theoremₛ js_phalanx_first_root_measure_object_conflict_l
    {ω Ω a α T Q G E Applied Degrees N L D H s k croot bpred appliedRoot dtarget
      p κ ℓ F degree Kowner Kpred j dlate W V Ppred Rpred Yroot Sroot Y S cut U rootMap : M.Domain}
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
    (measure : Js_phalanx_normal_measure_d Y κ U)
    (stable : ¬ Js_phalanx_normal_measure_d W κ U) : False := by
  obtain_dep ⟨δP, δW, A, αidx, Pidx, μ, τ, C, b, B, nextP, boundP, nextW, boundW,
      oαidx, oμ, τα, τμ, early, late, earlyAcc, lateAcc, earlyShared, lateShared, trace,
      bτ, bC, bW, bY, earlyLow, low, lowHeight, uBound, uC, uW, lateNext, returned⟩ :=
    js_phalanx_first_root_measure_object_return_l Z tree first comparison rootStep
      ownerSource predecessorSource owner predecessor target targetTrans rootActive oΩ noΩOwner
      predecessorHeight exchange ka aj lateRow lateCode cutRow measure
  exact stable returned

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
