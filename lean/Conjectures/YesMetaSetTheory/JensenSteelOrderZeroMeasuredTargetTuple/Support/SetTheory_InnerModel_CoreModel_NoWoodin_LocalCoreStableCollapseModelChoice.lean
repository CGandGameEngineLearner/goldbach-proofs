import Conjectures.YesMetaSetTheory.JensenSteelCollapsingActualInitialCut.Support.SetTheory_InnerModel_CoreModel_NoWoodin_LocalCoreCollapsingActualInitialCut


/-! The canonical thick-hull collapse retains the specified largest cardinal
when that ordinal is a cardinal in the background and both carriers have the
same ordinal height. -/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal InnerModel

universe u
variable {M : Structure.{u}}

section Collapse

variable (V : M.Models ZFC)

private noncomputable def js_stable_collapse_largest_schema : UnarySchema 0 := {
  code := closedₛ .conj (KP.ord0_m .newest)
    (.conj (Formula.forallMem .newest (.forallE (.neg (sh_bijection_m .newest (.bound 1) (.bound 2)))))
      (.forallE (.imp (KP.ord0_m .newest)
        (.existsE (sc_index_m (.bound 2) (.bound 1) .newest))))) }

/-- 最大基数谓词在任意实际 `Smem_d` 载体上的逐点读回。 -/
private theoremₛ js_stable_collapse_largest_read_l
    (Zf : M.Models ZF) {c X R γ : M.Domain}
    (trX : M.TransitiveSet X) (model : Smem_d (kp_pair_l (ZF.modelsKP Zf)) c X R)
    (hγ : M.mem γ X) (default : {x // M.mem x X}) :
    let L := smdl_structure_l (kp_pair_l (ZF.modelsKP Zf)) (R := R) model.1.2.1
    let ρ : Env L 0 := ⟨Fin.elim0, fun _ => default⟩
    js_stable_collapse_largest_schema.denote ρ ⟨γ, hγ⟩ ↔
      Js_phalanx_largest_cardinal_d Zf X γ := by
  let Kp := ZF.modelsKP Zf
  let I₀ := kp_pair_l Kp
  let L := smdl_structure_l I₀ (R := R) model.1.2.1
  let ρ : Env L 0 := ⟨Fin.elim0, fun _ => default⟩
  have ord {n} (env : Env L n) (a : Term n) :
      Formula.satisfies env (KP.ord0_m a) ↔ M.IsOrdinal (a.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l I₀ model trX (KP.ord0_delta_l a) env).trans (KP.ord0_sat_l Kp ..)
  have bij {n} (env : Env L n) (f a b : Term n) :
      Formula.satisfies env (sh_bijection_m f a b) ↔
        M.IsSetBijectionFromTo I₀ (f.eval env).val (a.eval env).val (b.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l I₀ model trX (sh_bijection_delta_l f a b) env).trans
        (sh_bijection_sat_l Kp ..)
  have index {n} (env : Env L n) (b a f : Term n) :
      Formula.satisfies env (sc_index_m b a f) ↔
        Sc_index_d (b.eval env).val (a.eval env).val (f.eval env).val := by
    simpa only [eval_image_env_l (M := L) (N := M) Subtype.val] using
      (smem_delta_image_l I₀ model trX (sc_index_delta_l b a f) env).trans
        (sc_index_sat_l Kp ..)
  have mem (a b : L.Domain) : L.mem a b ↔ M.mem a.val b.val :=
    smem_member_l I₀ model.1 model.2 a b
  have read (b : L.Domain) :
      js_stable_collapse_largest_schema.denote ρ b ↔
        Js_phalanx_largest_cardinal_d Zf X b.val := by
    apply (UnarySchema.read_open _ _ ρ b).trans
    simp only [Formula.satisfies_conj_iff,
      Formula.satisfies_forallMem_iff, Formula.satisfies_forall_iff,
      Formula.satisfies_neg_iff, Formula.satisfies_imp_iff, Formula.satisfies_exists_iff,
      ord, bij, index, Definitional.Term.eval_newest, Term.eval_bound_zero_push,
      Term.eval_bound_one_push, Term.eval_bound_two_push, mem]
    change (M.IsOrdinal b.val ∧
      (∀ a : L.Domain, M.mem a.val b.val → ∀ f : L.Domain,
        ¬ M.IsSetBijectionFromTo I₀ f.val a.val b.val) ∧
      (∀ a : L.Domain, M.IsOrdinal a.val → ∃ f : L.Domain,
        Sc_index_d b.val a.val f.val)) ↔ _
    constructor
    · rintro ⟨ordinal, noBijection, bounds⟩
      refine ⟨ordinal, b.property, ?_, ?_⟩
      · intro a f ab fX
        exact noBijection ⟨a, trX b.val b.property a ab⟩ ab ⟨f, fX⟩
      · intro a aX oa
        obtain_dep ⟨f, hf⟩ := bounds ⟨a, aX⟩ oa
        exact ⟨f.val, f.property, hf⟩
    · intro largest'
      refine ⟨largest'.1, fun a ab f => largest'.2.2.1 a.val f.val ab f.property, ?_⟩
      intro a oa
      obtain_dep ⟨f, fX, hf⟩ := largest'.2.2.2 a.val a.property oa
      exact ⟨⟨f, fX⟩, hf⟩
  exact read ⟨γ, hγ⟩

/-- Reflect existence of a largest cardinal to the actual collapse and
identify it using the ambient cardinality of `μ` and the ordinal action. -/
theoremₛ js_stable_collapse_preserves_largest_cardinal_l
    {ω Ω μ X c R B e R' j J : M.Domain}
    (hω : M.IsOmega ω) (height : Ra_height_d Ω X) (heightB : Ra_height_d Ω B)
    (trB : M.TransitiveSet B)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω J X R)
    (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X μ)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) μ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (target : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R')
    (map : Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j) :
    Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) B μ ∧ Rd_entry_d μ μ j := by
  let Kp := ZF.modelsKP (ZFC.models_zf_l V)
  have hμX := largest.2.1
  have hμΩ : M.mem μ Ω := (height μ).mpr ⟨hμX, largest.1⟩
  have hμB := ((heightB μ).mp hμΩ).1
  let L := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R) model.1.2.1
  let N := smdl_structure_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (R := R') target.1.2.1
  let ρ : Env L 0 := ⟨Fin.elim0, fun _ => ⟨μ, hμX⟩⟩
  let η : Env N 0 := ⟨Fin.elim0, fun _ => ⟨μ, hμB⟩⟩
  let φ := js_stable_collapse_largest_schema
  have input : Formula.satisfies (ρ.push ⟨μ, hμX⟩) φ.code.erase :=
    (UnarySchema.read_open _ _ ρ _).mp
      ((js_stable_collapse_largest_read_l (ZFC.models_zf_l V) src.transitive model hμX ⟨μ, hμX⟩).mpr largest)
  have reflect := smap_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω target.1 model.1 map (.existsE φ.code.erase)
    (by simpa only [Definitional.Formula.FreeClosed] using φ.code.closed)
    η ρ (fun i => Fin.elim0 i)
  simp only [Formula.satisfies_exists_iff] at reflect
  obtain_dep ⟨lambdaCard, hCardFormula⟩ := reflect.mpr ⟨⟨μ, hμX⟩, input⟩
  have largestB := (js_stable_collapse_largest_read_l (ZFC.models_zf_l V) trB target lambdaCard.property ⟨μ, hμB⟩).mp
    ((UnarySchema.read_open _ _ η lambdaCard).mpr hCardFormula)
  obtain_dep ⟨γ, hγX, hCardImage⟩ := map.1.1.2.2 lambdaCard.val lambdaCard.property
  have move := smap_source_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) hω target.1 model.1 map φ.code.erase φ.code.closed
    (η.push lambdaCard) (ρ.push ⟨γ, hγX⟩) (fun i => Fin.cases hCardImage (fun j => Fin.elim0 j) i)
  have largestγ := (js_stable_collapse_largest_read_l (ZFC.models_zf_l V) src.transitive model hγX ⟨μ, hμX⟩).mp
    ((UnarySchema.read_open _ _ ρ _).mpr (move.mp hCardFormula))
  have same := largest.unique_l (ZFC.models_zf_l V) src largestγ
  subst γ
  have le := map.ordinal_le_l (ZFC.models_zf_l V) hω trB src.transitive target model hCardImage largestB.1
  have eq : lambdaCard.val = μ := by
    rcases KP.ordinal_trichotomy_l Kp largestB.1 largest.1 with eq | lt | gt
    · exact eq
    · obtain_dep ⟨f, _, index⟩ := largestB.2.2.2 μ hμB largest.1
      exact (ZF.cardinal_not_le_member_l (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) (ZFC.models_zf_l V) cardμ lt (index.bound_l Kp)).elim
    · exact (KP.mem_irrefl_d Kp μ (le μ gt)).elim
  exact ⟨eq ▸ largestB, eq ▸ hCardImage⟩

/-- 任意满足原文高度与最大基数数据的原 weasel，其规范坍塌都给出保留
    原最大基数的候选。若实际截口已捕获 `τ`，同一坍塌还固定 `τ` 的序数迹。
    这里没有输入目标最大基数、目标内共尾数或目标稳定性。 -/
theoremₛ js_local_core_stable_collapse_candidate_l
    {ω Ω τ μ X allowed T D K base c R p C S T₀ D₀ K₀ J : M.Domain}
    (hω : M.IsOmega ω) (regularΩ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) Ω)
    (regularτ : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ) (ωΩ : M.mem ω Ω) (τΩ : M.mem τ Ω)
    (height : Ra_height_d Ω X)
    (top : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed X) (baseThick : Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed base)
    (src : Ep_source_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω ω J X R) (largest : Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) X μ)
    (cardμ : M.IsCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) μ)
    (ambient : M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ μ)
    (model : Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) c X R) (graph : M.IsSetFunctionFromTo (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) K D X)
    (skolem : Ssk_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω c X p C S T₀ D₀ K₀)
    (labels : M.MemberSubset T₀ T)
    (rows : ∀ a x, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K₀ → M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) a x K) :
    ∃ U Q B F j e R',
      (∀ A, M.mem A U ↔ Js_thick_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) X Ω τ allowed A) ∧
      (∀ x, M.mem x Q ↔ Js_thick_def_member_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω X T K U x) ∧
      M.TransitiveSet B ∧ Mc_iso_d Q B F ∧
      (∀ x y, M.PairMember (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) y x j ↔ Rd_entry_d x y F) ∧
      Smem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) e B R' ∧ Smap_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) ω e c B X j ∧ Ra_height_d Ω B ∧
      Js_phalanx_largest_cardinal_d (ZFC.models_zf_l V) B μ ∧ Rd_entry_d μ μ j ∧ M.mem τ B ∧
      ((∀ α, M.mem α τ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∨
        ∃ κ η image,
          M.mem κ τ ∧ M.mem κ η ∧
          Js_internal_cofinality_d X η μ ∧ M.IsCofinality (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) τ η ∧
          (τ = η ∨ M.mem τ η) ∧ ¬ M.mem κ Q ∧
          (∀ α, M.mem α κ → M.mem α Q ∧ Rd_entry_d α α F ∧ Rd_entry_d α α j) ∧
          Wd_crit_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l V))) B j κ image ∧ M.mem κ image ∧
          ∀ s t, Rd_entry_d s t j → ∀ i y, M.mem i κ → M.mem y κ →
            (Rd_entry_d i y t ↔ Rd_entry_d i y s)) := by
  obtain_dep ⟨U, Q, Γ, H, B, F, j, e, R', spec, definition, strong, Γbase, hull,
    trace, trB, collapse, reverse, target, map, heightB, unique, HQ, cut⟩ :=
    js_local_core_collapsing_actual_initial_cut_l V hω regularΩ regularτ ωΩ τΩ height
      top baseThick src largest ambient model graph skolem labels rows
  obtain ⟨largestB, fixedμ⟩ := js_stable_collapse_preserves_largest_cardinal_l V hω height heightB
    trB src largest cardμ model target map
  have hτB : M.mem τ B := ((heightB τ).mp τΩ).1
  refine ⟨U, Q, B, F, j, e, R', spec, definition, trB, collapse, reverse, target, map, heightB,
    largestB, fixedμ, hτB, cut⟩

end Collapse

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
