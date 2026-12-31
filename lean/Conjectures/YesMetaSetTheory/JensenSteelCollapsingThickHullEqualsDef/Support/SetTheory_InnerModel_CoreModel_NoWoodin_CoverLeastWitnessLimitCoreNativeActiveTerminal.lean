import Conjectures.YesMetaSetTheory.JensenSteelLimitTreeCoreFromPrefix.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessLimitCoreFromPrefixes
import Conjectures.YesMetaSetTheory.JensenSteelComparedHullBoundedHitValues.Support.SetTheory_InnerModel_CoreModel_NoWoodin_CoverLeastWitnessNativeLimitApplication
import Conjectures.YesMetaSetTheory.JensenSteelOrderZeroQuotientCollapseAgreement.Support.IterationFrameCoreExtension

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal Stacking

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)

include CM

theoremₛ js_least_witness_limit_native_active_application_from_models_l
    {ω κ L Gshort c d X R Y S K K' : M.Domain}
    (mx : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) c X R) (my : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d Y S)
    (owner : Ic_model_d (ZFC.models_zf_l CM) ω κ K X R)
    (limitSource : Ic_model_d (ZFC.models_zf_l CM) ω κ K' Y S)
    (agree : Ea_agree_d ω κ Y X)
    (loc : It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω X R κ L Gshort)
    (strength : Ex_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ L X Gshort)
    (inacc : Sc_inaccessible_d ω X L) :
    ∃ b j p Yb Sb,
      Js_least_witness_limit_active_top_application_d (ZFC.models_zf_l CM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM)))
        ω κ L Gshort c d b j p ∧
      Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b Yb Sb ∧
      It_source_d (ZFC.models_zf_l CM) ω b := by
  have hL := inacc.limit_l (ZF.modelsKP (ZFC.models_zf_l CM)) owner.source.transitive
    (owner.source.algebra_l (ZF.modelsKP (ZFC.models_zf_l CM))).pair
  obtain_dep ⟨_, _, _, _, pre⟩ := (it_local_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) owner.source.code).mp loc
  simp only [ex_short_m, ex_pre_m, Formula.satisfies_conj_iff,
    Formula.satisfies_mem_iff] at pre
  have hκL : M.mem κ L := pre.1.2.2.2.2.1
  have hωL : M.mem ω L := hL.1.transitive κ hκL ω pre.1.2.2.1
  obtain_dep ⟨_, pₛ, cₛ, iₛ⟩ := owner.read_l (ZFC.models_zf_l CM)
  obtain_dep ⟨regular, sizes⟩ := iₛ L inacc
  obtain_dep ⟨_, _, b, j, _, _, target, ultra, ready, _, _, _, _, _, _⟩ :=
    limitSource.apply_l CM owner.source (owner.closed.bounded_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM)))) pₛ cₛ
      (regular ω hωL) sizes agree my loc strength hL
  obtain_dep ⟨P, hP, power⟩ := pₛ K owner.source.finite.mem_l
  have reverse : Ea_agree_d ω κ X Y :=
    fun n D B hn hD hB => (agree n D B hn hD hB).symm
  have family := (loc.measures_l (ZFC.models_zf_l CM) owner.source.omega
    (owner.source.read_source_l (ZFC.models_zf_l CM)) owner.source.code owner.source.theory
    (sf_finite_power_l (ZFC.models_zf_l CM) owner.source.omega owner.source.transitive
      owner.source.code owner.source.theory (owner.source.finite_l (ZF.modelsKP (ZFC.models_zf_l CM)))
      hP power)).transfer_l reverse
  have coherent := (loc.coherent_l (ZFC.models_zf_l CM) (owner.source.read_source_l (ZFC.models_zf_l CM))
    owner.source.code).transfer_l (ZFC.models_zf_l CM) reverse
  obtain ⟨_, omegaSource⟩ := ready.source.rebase_l ready.source.omega_mem
    (fun _ h => h) (ready.source.cardinal_small.mono_mem_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) target
      ready.source.omega_mem ready.source.below)
  obtain_dep ⟨p, payload, active⟩ := ultra.active_l (ZFC.models_zf_l CM)
    (owner.source.read_source_l (ZFC.models_zf_l CM)) mx owner.source.theory
    limitSource.source my loc reverse family coherent
  obtain ⟨Yb, Sb, targetMem, _⟩ := ultra.target_mem_l (ZFC.models_zf_l CM)
  exact ⟨b, j, p, Yb, Sb, ⟨active, payload, ultra⟩, targetMem.1,
    it_source_mem_l (ZFC.models_zf_l CM) target omegaSource⟩

theoremₛ js_least_witness_limit_core_active_terminal_of_parent_below_l
    {ω c₀ α s k H κ L Gshort owner d b j p Y S Yb Sb
      Ulim Qlim Glim Elim Torig Gorig : M.Domain}
    (limitCore : It_tree_core_d (ZFC.models_zf_l CM) ω c₀ α Ulim Qlim Glim Elim)
    (limit : M.IsLimitOrdinal s)
    (tailInside : ∀ x, M.mem x H → M.mem x s)
    (tailMaps : ∀ x y f, M.mem x H → M.mem y H →
      (It_map_d Glim x y f ↔ It_map_d Gorig x y f))
    (tailPreds : ∀ x y, M.mem y H →
      (It_pred_d Ulim x y ↔ It_pred_d Torig x y))
    (parentBelow : M.mem k s)
    (succ : M.SuccessorOf α s)
    (sourceRow : Rd_entry_d s owner Qlim)
    (parentRow : Rd_entry_d k d Qlim)
    (limitModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d Y S)
    (targetModel : Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b Yb Sb)
    (application : Js_least_witness_limit_active_top_application_d (ZFC.models_zf_l CM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM)))
      ω κ L Gshort owner d b j p) :
    ∃ β U Q' G' E',
      It_tree_core_d (ZFC.models_zf_l CM) ω c₀ β U Q' G' E' ∧
      It_step_d (ZFC.models_zf_l CM) ω U Q' G' E' s α ∧
      It_extension_d α s k Ulim Qlim Glim Elim β U Q' G' E' ∧
      Rd_entry_d s p E' ∧
      It_payload_d p κ L Gshort ∧
      (∀ q, Rd_entry_d s q E' → q = p) ∧
      (∀ i x, Rd_entry_d i x E' ↔
        Rd_entry_d i x Elim ∨ i = s ∧ x = p) ∧
      M.mem k s ∧
      Rd_entry_d α b Q' ∧
      It_map_d G' k α j ∧
      (∀ x y f, M.mem x H → M.mem y H →
        (It_map_d G' x y f ↔ It_map_d Gorig x y f)) ∧
      (∀ x y, M.mem y H →
        (It_pred_d U x y ↔ It_pred_d Torig x y)) ∧
      (∀ i c, M.mem i α →
        (Rd_entry_d i c Q' ↔ Rd_entry_d i c Qlim)) := by
  have ultraMap : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω d b Y Yb j :=
    application.ultra.elementary_l (ZFC.models_zf_l CM) limitModel targetModel
  obtain_dep ⟨β, U, Q', G', E', hβ, nextCore, orderRead, modelRead, mapRead,
      moveRead, edge, _⟩ :=
    it_tree_extend_core_l (ZFC.models_zf_l CM) limitCore succ sourceRow parentRow limitModel targetModel
      ultraMap (Or.inr application.active)
  have extension : It_extension_d α s k Ulim Qlim Glim Elim β U Q' G' E' :=
    ⟨hβ, orderRead,
      fun i a old => (modelRead i a).mpr (Or.inl old), mapRead,
      fun i a old => (moveRead i a).mpr (Or.inl old),
      fun i a different => (moveRead i a).trans
        ⟨fun row => row.elim id (fun added => (different added.1).elim), Or.inl⟩⟩
  have step : It_step_d (ZFC.models_zf_l CM) ω U Q' G' E' s α :=
    nextCore.steps s α hβ.predecessor_mem succ
  have moved : Rd_entry_d s p E' :=
    (moveRead s p).mpr (Or.inr ⟨rfl, rfl⟩)
  have moveUnique : ∀ q, Rd_entry_d s q E' → q = p :=
    fun q hq => nextCore.move_function.2 s q p hq moved
  have targetRow : Rd_entry_d α b Q' :=
    (modelRead α b).mpr (Or.inr ⟨rfl, rfl⟩)
  have finalTailMaps (x y f : M.Domain) (hx : M.mem x H) (hy : M.mem y H) :
      It_map_d G' x y f ↔ It_map_d Gorig x y f := by
    have hyα : M.mem y α :=
      limitCore.diagram.order.ordinal.transitive s succ.predecessor_mem y
        (tailInside y hy)
    exact (mapRead x y f hyα).trans (tailMaps x y f hx hy)
  have successorPreds {x y : M.Domain} (hy : M.mem y s) :
      It_pred_d U x y ↔ It_pred_d Ulim x y := by
    have belowNew {t : M.Domain} (ht : M.mem t s) : t ≠ α := by
      intro eq
      exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) α
        (eq ▸ limitCore.diagram.order.ordinal.transitive s succ.predecessor_mem t ht)
    have edgeRead {t : M.Domain} (ht : M.mem t s) (r : M.Domain) :
        Rd_entry_d r t U ↔ Rd_entry_d r t Ulim := by
      refine (orderRead r t).trans ?_
      constructor
      · rintro (old | ⟨eq, _⟩)
        · exact old
        · exact (belowNew ht eq).elim
      · exact Or.inl
    constructor
    · rintro ⟨hxy, hpred⟩
      have hx : M.mem x s := limit.1.transitive y hy x hxy
      refine ⟨hxy, fun r => ?_⟩
      exact (edgeRead hy r).symm.trans
        ((hpred r).trans (or_congr Iff.rfl (edgeRead hx r)))
    · rintro ⟨hxy, hpred⟩
      have hx : M.mem x s := limit.1.transitive y hy x hxy
      refine ⟨hxy, fun r => ?_⟩
      exact (edgeRead hy r).trans
        ((hpred r).trans (or_congr Iff.rfl (edgeRead hx r).symm))
  have finalTailPreds (x y : M.Domain) (hy : M.mem y H) :
      It_pred_d U x y ↔ It_pred_d Torig x y :=
    (successorPreds (tailInside y hy)).trans (tailPreds x y hy)
  have oldModelRead (i c : M.Domain) (hi : M.mem i α) :
      Rd_entry_d i c Q' ↔ Rd_entry_d i c Qlim := by
    have hne : i ≠ α := by
      intro eq
      exact KP.mem_irrefl_d (ZF.modelsKP (ZFC.models_zf_l CM)) α (eq ▸ hi)
    refine (modelRead i c).trans ⟨?_, Or.inl⟩
    rintro (old | ⟨eq, _⟩)
    · exact old
    · exact (hne eq).elim
  exact ⟨β, U, Q', G', E', nextCore, step, extension,
    moved, application.payload, moveUnique, moveRead, parentBelow, targetRow, edge,
    finalTailMaps, finalTailPreds, oldModelRead⟩

theoremₛ js_least_witness_limit_core_native_active_terminal_l
    {ω c₀ a s F B W Δ : M.Domain} {u U V : Fin 11 → M.Domain}
    (branchSource : Js_cover_branch_source_d (ZFC.models_zf_l CM) ω a s F B W u)
    (un : Js_cover_prefix_union_d F s U)
    (ambient : Js_cover_tree_row_d (ZFC.models_zf_l CM) ω a (V 0) V)
    (cut : Js_cover_tree_restriction_d U V)
    (normal : It_tree_core_d (ZFC.models_zf_l CM) ω c₀ (V 0) (V 1) (V 2) (V 3) (V 4))
    (hs : M.mem s (V 0))
    (limit : M.IsLimitOrdinal s) (finite : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔
      M.mem i s ∧ Rd_entry_d i s (V 1) ∧ M.mem i (V 9))
    (dropSteps : ∀ r, M.mem r (V 9) → ∃ i, M.SuccessorOf r i) :
    ∃ (H i parentModel d β Ulim Qlim Glim Elim : M.Domain),
      It_tree_core_d (ZFC.models_zf_l CM) ω c₀ β Ulim Qlim Glim Elim ∧
      M.SuccessorOf β s ∧
      M.mem i s ∧
      Rd_entry_d s d Qlim ∧
      Rd_entry_d i parentModel Qlim ∧
      (∀ x, M.mem x H → M.mem x s) ∧
      (∀ p q f, M.mem p H → M.mem q H →
        (It_map_d Glim p q f ↔ It_map_d (V 3) p q f)) ∧
      (∀ p q, M.mem q H →
        (It_pred_d Ulim p q ↔ It_pred_d (V 1) p q)) ∧
      ∀ (X R Yp Sp K K' κ L Gshort : M.Domain),
        Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d X R →
        Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) parentModel Yp Sp →
        Ic_model_d (ZFC.models_zf_l CM) ω κ K X R →
        Ic_model_d (ZFC.models_zf_l CM) ω κ K' Yp Sp →
        Ea_agree_d ω κ Yp X →
        It_local_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω X R κ L Gshort →
        Ex_strength_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) ω κ L X Gshort →
        Sc_inaccessible_d ω X L →
        ∃ γ Uf Qf Gf Ef b j p Yb Sb,
          It_tree_core_d (ZFC.models_zf_l CM) ω c₀ γ Uf Qf Gf Ef ∧
          It_step_d (ZFC.models_zf_l CM) ω Uf Qf Gf Ef s β ∧
          It_extension_d β s i Ulim Qlim Glim Elim γ Uf Qf Gf Ef ∧
          Js_least_witness_limit_active_top_application_d (ZFC.models_zf_l CM) (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM)))
            ω κ L Gshort d parentModel b j p ∧
          Rd_entry_d s p Ef ∧
          It_payload_d p κ L Gshort ∧
          (∀ q, Rd_entry_d s q Ef → q = p) ∧
          (∀ i x, Rd_entry_d i x Ef ↔
            Rd_entry_d i x Elim ∨ i = s ∧ x = p) ∧
          M.mem i s ∧
          Rd_entry_d β b Qf ∧
          It_map_d Gf i β j ∧
          Rd_entry_d s d Qf ∧
          Rd_entry_d i parentModel Qf ∧
          Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) d X R ∧
          Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) parentModel Yp Sp ∧
          Smdl_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CM))) b Yb Sb ∧
          It_source_d (ZFC.models_zf_l CM) ω b ∧
          (∀ x y f, M.mem x H → M.mem y H →
            (It_map_d Gf x y f ↔ It_map_d (V 3) x y f)) ∧
          (∀ x y, M.mem y H →
            (It_pred_d Uf x y ↔ It_pred_d (V 1) x y)) ∧
          ∀ θ, M.mem θ β → ∀ r c, M.mem r θ →
            (Rd_entry_d r c Qf ↔ Rd_entry_d r c Qlim) := by
  obtain_dep ⟨_, H, _, i, _, _, _, Elim, parentModel, d, _, _, _, β,
      Ulim, Qlim, Glim, _, core, hβ, _, _, iS, _, _, _, _, _, _, _,
      topRow, parentRow, _, _, tailInside, tailMaps, tailPreds, _, _⟩ :=
    js_least_witness_limit_stable_tail_core_from_prefixes_l (ZFC.models_zf_l CM) branchSource un
      ambient cut normal hs limit finite readDrop dropSteps
  refine ⟨H, i, parentModel, d, β, Ulim, Qlim, Glim, Elim,
    core, hβ, iS, topRow, parentRow, tailInside, tailMaps, tailPreds, ?_⟩
  intro X R Yp Sp K K' κ L Gshort ownerMem parentMem owner limitSource
    agree loc strength inacc
  obtain ⟨b, j, p, Yb, Sb, application, targetModel, targetSource⟩ :=
    js_least_witness_limit_native_active_application_from_models_l CM
      ownerMem parentMem owner limitSource agree loc strength inacc
  obtain ⟨γ, Uf, Qf, Gf, Ef, nextCore, step, extension, moved, payload,
      moveUnique, moveRead, parentBelow, targetRow, edge, finalTailMaps, finalTailPreds,
      oldModelRead⟩ :=
    js_least_witness_limit_core_active_terminal_of_parent_below_l CM core limit
      tailInside tailMaps tailPreds iS hβ topRow parentRow parentMem.1
      targetModel application
  refine ⟨γ, Uf, Qf, Gf, Ef, b, j, p, Yb, Sb,
    nextCore, step, extension, application, moved, payload, moveUnique,
    moveRead, parentBelow, targetRow, edge, extension.2.2.1 s d topRow,
    extension.2.2.1 i parentModel parentRow, ownerMem.1, parentMem.1,
    targetModel, targetSource, finalTailMaps, finalTailPreds, ?_⟩
  intro θ hθ r c hr
  exact oldModelRead r c
    (core.diagram.order.ordinal.transitive θ hθ r hr)

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
