import Conjectures.YesMetaSetTheory.JensenSteelPhalanxSuccessorStability.PhalanxSuccessorStability

/-! # 原后继首次溢出的测度见证

Jensen–Steel 4.8 的较早前驱分支沿严格前缀回返同一实际测度。
相等分支直接保留原拥有者的高度、最大基数的内部共尾数与原扩张子的测度。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal FilterZF

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原后继超过背景时，实际前驱恰有背景高度，原临界点等于其最大基数的
    内部共尾数。原扩张子的正规测度若须跨行，便通过实际交换点回到这个前驱。 -/
theoremₛ js_phalanx_successor_overflow_self_measure_l
    {ω Ω a α T Q G E Applied Degrees N L D i s k c b b₀ d p κ ℓ F degree
      P V X U O R Y S B ix maps rel q C W e A stage : M.Domain}
    (hw : M.IsOmega ω) (ωΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP Z)) Ω)
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degrees N L D)
    (hs : M.mem s α) (notRoot : M.mem a s)
    (step : Js_phalanx_applied_step_d T Q E Applied Degrees D i s k c b b₀ d p κ ℓ F degree)
    (sources : ∀ h v, Rd_entry_d h v Q → It_source_d Z ω v)
    (owner : Smem_d (kp_pair_l (ZF.modelsKP Z)) c O R) (ownerTrans : M.TransitiveSet O)
    (predecessor : Smem_d (kp_pair_l (ZF.modelsKP Z)) b P V) (applied : Smem_d (kp_pair_l (ZF.modelsKP Z)) b₀ X U)
    (target : Smem_d (kp_pair_l (ZF.modelsKP Z)) d Y S) (targetTrans : M.TransitiveSet Y)
    (locality : It_local_d (kp_pair_l (ZF.modelsKP Z)) ω O R κ ℓ F)
    (earlier : ∀ h v X R, M.mem h s → Rd_entry_d h v Q → Smem_d (kp_pair_l (ZF.modelsKP Z)) v X R → ¬ M.mem Ω X)
    (proper : b₀ ≠ b → ∃ A a β, M.IsOrdinal a ∧ M.mem β a ∧ Ja_value_d A a P ∧ Ja_value_d A β X)
    (stageOrd : M.IsOrdinal stage) (predecessorLayer : Ja_value_d A stage P)
    (acceptable : Ra_acceptable_d (ZF.modelsKP Z) A stage)
    (reps : Js_degree_representatives_d (ZF.modelsKP Z) ω κ ℓ F X degree B)
    (limit : Di_limit_d B ix maps rel q C W)
    (collapse : Wc_graph_d C W e) (bij : M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) e C Y)
    (actualArrow : b₀ = b → ¬ M.mem s D →
      ∃ j, It_map_d G k s j ∧ It_active_d Z ω c b₀ d j p)
    (powers : ∀ n D, M.mem n ω → M.mem D O → Ep_space_d κ n D → ∃ H, M.mem H O ∧ Source_d O D H)
    (classify : ∀ J, Ep_source_d (kp_pair_l (ZF.modelsKP Z)) ω κ J P V →
      (∀ u, M.mem u P → M.IsOrdinal u → ∃ β X θ μ, M.IsLimitOrdinal β ∧ M.mem β stage ∧
        Ja_value_d A β X ∧ Ra_height_d μ X ∧ Ra_cardinal_cut_d (ZF.modelsKP Z) P θ μ ∧
        M.mem μ Ω ∧ M.mem J X ∧ M.mem u X) ∨
      (∃ γ η, Js_phalanx_largest_cardinal_d Z P γ ∧ M.mem γ Ω ∧ Js_internal_cofinality_d P η γ ∧
        ∀ u, M.mem u γ → ∃ β X θ μ, M.IsLimitOrdinal β ∧ M.mem β stage ∧
          Ja_value_d A β X ∧ Ra_height_d μ X ∧ Ra_cardinal_cut_d (ZF.modelsKP Z) P θ μ ∧
          M.mem μ Ω ∧ M.mem J X ∧ M.mem u X))
    (first : Js_first_exchange_d T E N)
    (exchange : ∀ h v l, M.mem h i → Rd_entry_d h v N → Rd_entry_d h l L →
      M.IsOrdinal l ∧ M.MemberSubset v l ∧ M.mem l O ∧
        ∀ a f, M.mem a l → M.mem f O → ¬ M.IsSetBijectionFromTo (kp_pair_l (ZF.modelsKP Z)) f a l)
    (prefixReturn : ∀ T' Q' G' E' Applied' Degrees' N' L' D',
      Js_phalanx_tables_d Z a s T' Q' G' E' Applied' Degrees' N' L' D' →
      Js_phalanx_restriction_d s T Q G E Applied Degrees N L D T' Q' G' E' Applied' Degrees' N' L' D' →
      ∀ γ cut δ U, M.mem k i → Rd_entry_d k b Q' → Rd_entry_d i c Q' → Rd_entry_d k cut L' →
        Ra_height_d Ω P → Js_phalanx_largest_cardinal_d Z P γ →
        Js_internal_cofinality_d P κ γ → Js_internal_cardinal_successor_d Z P κ δ →
        (δ = cut ∨ M.mem δ cut) → Js_phalanx_normal_measure_d O κ U →
        Js_phalanx_normal_measure_d P κ U) :
    M.mem Ω Y →
    (k = i ∧ Ra_height_d Ω O ∧
      ∃ γ H U, Js_phalanx_largest_cardinal_d Z O γ ∧
        Js_internal_cofinality_d O κ γ ∧ Js_owner_measure_d Z ω O κ ℓ F H U) ∨
    (M.mem k i ∧ Ra_height_d Ω P ∧
      ∃ γ H U cut δ, Rd_entry_d k cut L ∧ Js_phalanx_largest_cardinal_d Z P γ ∧
        Js_internal_cofinality_d P κ γ ∧ Js_owner_measure_d Z ω O κ ℓ F H U ∧
        Js_internal_cardinal_successor_d Z P κ δ ∧ (δ = cut ∨ M.mem δ cut) ∧
        Js_phalanx_normal_measure_d P κ U) := by
  intro overflow
  have background : M.IsUncountableCardinal (kp_pair_l (ZF.modelsKP Z)) ω Ω := ⟨regular.isCardinal, ωΩ⟩
  obtain ⟨sameSource, nondrop, _, _, fullHeight⟩ := js_phalanx_successor_overflow_full_height_l Z hw
    background step owner ownerTrans predecessor applied target locality earlier proper
    ⟨A, stage, stageOrd, predecessorLayer⟩ reps limit collapse bij overflow
  obtain_dep ⟨j, _, actualStep⟩ := actualArrow sameSource nondrop
  have active : It_active_d Z ω c b d j p := sameSource ▸ actualStep
  have tp := ja_value_trans_l (ZF.models_kpi_l Z) predecessorLayer
  obtain_dep ⟨O', R', _, mo', ownerSource⟩ := (sources i c step.owner_row).mem_l Z ⟨O, R, owner, ownerTrans⟩
  obtain ⟨eqO, eqR⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mo'.1 owner.1
  subst O' R'
  obtain_dep ⟨P', V', _, mp', parentSource⟩ := (sources k b step.predecessor_row).mem_l Z ⟨P, V, predecessor, tp⟩
  obtain ⟨eqP, eqV⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) mp'.1 predecessor.1
  subst P' V'
  obtain_dep ⟨loc, agree, J, _, _, _, _, _, _, _, _, _, _, source, _⟩ :=
    active.system_l Z ownerSource parentSource owner predecessor step.payload
  obtain_dep ⟨_, _, actual⟩ :=
    active.read_l Z ownerSource parentSource owner predecessor target targetTrans step.payload
  have ownerFamily := loc.measures_l Z hw (ownerSource.read_source_l Z) ownerSource.code ownerSource.theory powers
  have family := ownerFamily.transfer_l agree
  have ord := loc.ordinals_l (ZF.modelsKP Z) ownerTrans ⟨c, owner⟩
  have oΩ := regular.isCardinal.1
  have ownerBound := earlier i c O R step.successor.predecessor_mem step.owner_row owner
  have ℓΩ : M.mem ℓ Ω := by
    obtain_dep ⟨_, _, ℓO, _, _⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ⟨c, owner⟩).mp loc
    rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) ord.2 oΩ with eq | lt | gt
    · exact (ownerBound (eq ▸ ℓO)).elim
    · exact lt
    · exact (ownerBound (ownerTrans ℓ ℓO Ω gt)).elim
  rcases classify J source with mini | ⟨γ, η, largest, γΩ, cf, cuts⟩
  · exact (js_phalanx_mini_successor_height_le_l Z source predecessor target family actual background ℓΩ
      stageOrd predecessorLayer acceptable mini overflow).elim
  have criticalCofinality : Js_internal_cofinality_d P κ γ := by
    have eq : η = κ := by
      apply Classical.byContradiction
      intro different
      have reverse : Ea_agree_d ω κ P O := fun n D A hn space sub => (agree n D A hn space sub).symm
      obtain_dep ⟨_, ownerκ⟩ := reverse.subset_l.alphabet_l Z source ownerSource ord.1
      obtain_dep ⟨_, _, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP Z)) ownerSource.code).mp loc
      simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff, Formula.satisfies_mem_iff] at pre
      have map := actual.elementary_l Z predecessor.1 target.1
      obtain_dep ⟨κ', _, moved⟩ := map.1.1.2.2 κ source.cardinal_mem
      have crit := actual.critical_l Z source family ownerκ reverse loc pre.1.2.2.2.2.1 predecessor target moved
      obtain_dep ⟨Γ, _, image⟩ := map.1.1.2.2 γ largest.2.1
      exact (js_phalanx_collapsing_successor_height_l Z source predecessor target family actual crit cf different
        regular ωΩ ℓΩ γΩ image stageOrd predecessorLayer acceptable cuts largest.2.2.2).2 overflow
    exact eq ▸ cf
  rcases (step.successor k).mp step.predecessor.1 with earlierIndex | sameIndex
  · obtain_dep ⟨T', Q', G', E', Applied', Degrees', N', L', D', prefixTree, restriction⟩ :=
      tree.prefix_l Z hs notRoot
    have predecessorRow := (restriction.model k b).mpr ⟨step.predecessor.1, step.predecessor_row⟩
    have ownerRow := (restriction.model i c).mpr ⟨step.successor.predecessor_mem, step.owner_row⟩
    obtain_dep ⟨⟨ν, νRow, _⟩, _⟩ :=
      (first i s p κ ℓ F step.successor step.operation_row step.payload k step.predecessor.1).mp step.predecessor
    obtain_dep ⟨h, hα, hsucc⟩ := (tree.nu_domain k).mp ⟨ν, νRow⟩
    obtain_dep ⟨cut, cutRow⟩ := (tree.lambda_domain k).mpr ⟨h, hα, hsucc⟩
    have os := tree.order.ordinal.mem hs
    have oi := os.mem step.successor.predecessor_mem
    have hs' : M.mem h s := by
      rcases KP.ordinal_trichotomy_l (ZF.modelsKP Z) (tree.order.ordinal.mem hα) oi with eq | lt | gt
      · exact eq.symm ▸ step.successor.predecessor_mem
      · exact os.transitive i step.successor.predecessor_mem h lt
      · rcases (hsucc i).mp gt with ik | ik
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (oi.transitive k earlierIndex i ik)).elim
        · exact (KP.mem_irrefl_d (ZF.modelsKP Z) k (Z.1.eq_of_same_members i k ik ▸ earlierIndex)).elim
    have cutRow' := (restriction.lambda k cut).mpr ⟨⟨h, hs', hsucc⟩, cutRow⟩
    obtain_dep ⟨H, U₀, measure⟩ := js_phalanx_owner_normal_measure_l Z ownerSource loc powers
    refine Or.inr ⟨earlierIndex, fullHeight, γ, H, U₀, cut, ?_⟩
    apply Classical.byContradiction
    intro missing
    exact js_phalanx_exchange_overflow_obstruction_l Z hw sources first tree.nus step.successor
      step.predecessor earlierIndex step.owner_row step.predecessor_row step.operation_row step.payload νRow cutRow
      exchange owner ownerTrans predecessor tp oΩ ownerBound fullHeight loc agree criticalCofinality measure
      (fun δ next bounded hκ hU normal =>
        missing ⟨δ, cutRow, largest, criticalCofinality, measure, next, bounded,
          prefixReturn T' Q' G' E' Applied' Degrees' N' L' D' prefixTree restriction γ cut δ U₀
            earlierIndex predecessorRow ownerRow cutRow' fullHeight largest criticalCofinality
            next bounded ⟨hκ, hU, normal⟩⟩)
  · have ek : k = i := Z.1.eq_of_same_members k i sameIndex
    have sameCode := tree.models.2 i b c (ek ▸ step.predecessor_row) step.owner_row
    have sameParent : Smem_d (kp_pair_l (ZF.modelsKP Z)) c P V := sameCode ▸ predecessor
    obtain ⟨sameCarrier, _⟩ := smdl_unique_l (kp_pair_l (ZF.modelsKP Z)) sameParent.1 owner.1
    obtain_dep ⟨H, U₀, measure⟩ := js_phalanx_owner_normal_measure_l Z ownerSource loc powers
    exact Or.inl ⟨ek, sameCarrier ▸ fullHeight, γ, H, U₀, sameCarrier ▸ largest,
      sameCarrier ▸ criticalCofinality, measure⟩

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
