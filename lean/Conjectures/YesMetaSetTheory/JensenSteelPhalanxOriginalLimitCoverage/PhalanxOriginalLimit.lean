import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTailCone
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Projection
import YesMetaZFC.SetTheory.Collapse.RelationBounded

/-! # 原尾段直极限的坍塌代表

CMIP 6.6(4)、9.7 与 Jensen–Steel 4.8。先从原坍塌回拉标签商的一个
代表，再沿原树的过渡图把它移到严格晚于末根和全部下降的结点。同一个商投影
和坍塌图确定该代表在原极限入腿上的值。
-/

namespace YesMetaZFC.SetTheory.InnerModel.NoWoodin

open Definitional.Project Internal LargeCardinal

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)

/-- 原标签系统的商、坍塌和入腿给出完整原模型表中的极限代表。
    代表可以取在严格晚于末根和原下降集的枝结点。 -/
theoremₛ js_phalanx_original_limit_coverage_l
    {ω a α T Q G E Applied Degree N L D s Δ B J U p H R q C V d Y S e r : M.Domain}
    (tree : Js_phalanx_tables_d Z a α T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d Z ω a T Q G D)
    (hs : M.mem s α) (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ i, M.mem i D → ∃ k, M.SuccessorOf i k)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP Z)) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i s ∧ Rd_entry_d i s T ∧ M.mem i D)
    (system : It_system_d B J Q G U p H R)
    (stages : ∀ i, M.mem i B → M.mem i s ∧ Rd_entry_d i s T)
    (tail : ∀ i, M.mem i s → Rd_entry_d i s T → M.mem a i → M.MemberSubset Δ i → M.mem i B)
    (stageOrder : ∀ i j, M.mem i B → M.mem j B → Rd_entry_d i j T → Rd_entry_d i j J)
    (quotient : Di_limit_d U p H R q C V)
    (collapse : Wc_iso_d C V Y e)
    (row : Rd_entry_d s d Q) (tag : KPair_d M d Y S)
    (projection : ∀ w y, Rd_entry_d w y r ↔ M.mem w U ∧ ∃ v, Rd_entry_d w v q ∧ Rd_entry_d v y e)
    (legs : ∀ i f, M.mem i B → It_map_d G i s f → It_project_d r i f) :
    It_limit_d T Q G s := by
  have noDrop : ¬ M.mem s D := by
    intro drop
    obtain_dep ⟨k, step⟩ := dropSteps s drop
    exact it_successor_not_limit_l Z.1 (limit.1.mem step.predecessor_mem) step limit
  obtain_dep ⟨F, _, readF, _, _, cofinal, available⟩ :=
    js_phalanx_limit_tail_l Z tree maps hs ha limit finite readDrop noDrop
  intro c X R₀ hc tag₀ y hy
  have sameCode : c = d := tree.models.2 s c d hc row
  have originalTag : KPair_d M d X R₀ := sameCode ▸ tag₀
  have sameCarrier : X = Y := (kpair_injective_l M originalTag tag).1
  obtain_dep ⟨v, hv, vy⟩ := collapse.onto y (sameCarrier ▸ hy)
  obtain_dep ⟨u, uv⟩ := (quotient.range v).mp hv
  have uU := (quotient.projection.bound_l uv).1
  obtain_dep ⟨i, x, hi, pair, _⟩ := (system.tags.nodes u).mp uU
  have ui : Rd_entry_d u i p := (system.tags.index u i x pair).mpr uU
  obtain ⟨his, hisTree⟩ := stages i hi
  obtain_dep ⟨j, hj, ij⟩ := cofinal i his
  obtain_dep ⟨hjs, hjsTree, aj, late⟩ := (readF j).mp hj
  have hjB : M.mem j B := tail j hjs hjsTree aj late
  have ijTree : Rd_entry_d i j T := by
    rcases tree.order.chain i j s hisTree hjsTree with edge | backward
    · exact edge
    · rcases tree.order.forward j i backward with eq | ji
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i (eq ▸ ij)).elim
      · exact (KP.mem_irrefl_d (ZF.modelsKP Z) i ((limit.1.mem his).transitive j ji i ij)).elim
  obtain_dep ⟨w, wj, uw⟩ := system.system.total u i j ui (stageOrder i j hi hjB ijTree)
  have wU := (system.system.index.bound_l wj).1
  obtain_dep ⟨z, _, wz⟩ := quotient.projection.2.1 w wU
  have sameClass : v = z := Di_limit_d.commute_l system.system quotient uw uv wz
  have wy : Rd_entry_d w y r := (projection w y).mpr ⟨wU, v, sameClass.symm ▸ wz, vy⟩
  obtain_dep ⟨t, label, _⟩ := system.tags.label_l wj
  obtain_dep ⟨f, hf⟩ := available j s hj hjsTree (tree.order.refl s hs)
  exact ⟨j, hjs, hjsTree, f, hf, t, ((legs j f hjB hf).2 t y).mpr ⟨w, label, wy⟩⟩

variable (ZC : M.Models ZFC)

/-- 从原商和原坍塌直接得到 4.8 的非根极限高度界。 -/
theoremₛ js_phalanx_original_limit_height_le_l
    {ω Ω a α T Q G E Applied Degree N L D s Δ B J U p H R q C V d Y S e r : M.Domain}
    (tree : Js_phalanx_tables_d (ZFC.models_zf_l ZC) a α T Q G E Applied Degree N L D)
    (maps : Js_phalanx_actual_maps_d (ZFC.models_zf_l ZC) ω a T Q G D)
    (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) Ω) (short : M.mem s Ω)
    (hs : M.mem s α) (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ i, M.mem i D → ∃ k, M.SuccessorOf i k)
    (finite : Finite_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i s ∧ Rd_entry_d i s T ∧ M.mem i D)
    (system : It_system_d B J Q G U p H R)
    (stages : ∀ i, M.mem i B → M.mem i s ∧ Rd_entry_d i s T)
    (tail : ∀ i, M.mem i s → Rd_entry_d i s T → M.mem a i → M.MemberSubset Δ i → M.mem i B)
    (stageOrder : ∀ i j, M.mem i B → M.mem j B → Rd_entry_d i j T → Rd_entry_d i j J)
    (quotient : Di_limit_d U p H R q C V)
    (collapse : Wc_iso_d C V Y e)
    (row : Rd_entry_d s d Q) (tag : KPair_d M d Y S)
    (projection : ∀ w y, Rd_entry_d w y r ↔ M.mem w U ∧ ∃ v, Rd_entry_d w v q ∧ Rd_entry_d v y e)
    (legs : ∀ i f, M.mem i B → It_map_d G i s f → It_project_d r i f)
    (literal : ∀ i c, Rd_entry_d i c Q → It_mem_d (kp_pair_l (ZF.modelsKP (ZFC.models_zf_l ZC))) c)
    (earlier : ∀ i c X S₀, M.mem i s → Rd_entry_d i c Q → KPair_d M c X S₀ → ¬ M.mem Ω X) :
    (¬ M.mem Ω Y) ∧ ∃ δ, M.IsOrdinal δ ∧ M.MemberSubset δ Ω ∧
      ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x := by
  have coverage : It_limit_d T Q G s :=
    js_phalanx_original_limit_coverage_l (ZFC.models_zf_l ZC) tree maps hs ha limit dropSteps finite readDrop
      system stages tail stageOrder quotient collapse row tag projection legs
  exact js_phalanx_limit_tail_height_le_l ZC tree maps wΩ regular short hs ha limit
    dropSteps ⟨Δ, finite, readDrop⟩ coverage literal earlier row tag

end YesMetaZFC.SetTheory.InnerModel.NoWoodin
