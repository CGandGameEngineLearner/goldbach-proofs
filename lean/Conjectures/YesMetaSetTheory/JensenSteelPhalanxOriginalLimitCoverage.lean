import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTailCone
import YesMetaZFC.SetTheory.LargeCardinal.Iteration.Projection
import YesMetaZFC.SetTheory.Collapse.RelationBounded
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxOriginalLimitCoverage.PhalanxOriginalLimit

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxOriginalLimitCoverage :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (ZC : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l ZC
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  ∀ {ω Ω a α T Q G E Applied Degree N L D s Δ B J U p H R q C V d Y S e r : M.Domain}
    (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a α T Q G E Applied Degree N L D)
    (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T Q G D)
    (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω) (short : M.mem s Ω)
    (hs : M.mem s α) (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ i, M.mem i D → ∃ k, M.SuccessorOf i k)
    (finite : YesMetaZFC.SetTheory.Finite_d I ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i s ∧ entry i s T ∧ M.mem i D)
    (system : YesMetaZFC.SetTheory.LargeCardinal.It_system_d B J Q G U p H R)
    (stages : ∀ i, M.mem i B → M.mem i s ∧ entry i s T)
    (tail : ∀ i, M.mem i s → entry i s T → M.mem a i → M.MemberSubset Δ i → M.mem i B)
    (stageOrder : ∀ i j, M.mem i B → M.mem j B → entry i j T → entry i j J)
    (quotient : YesMetaZFC.SetTheory.Internal.Di_limit_d U p H R q C V)
    (collapse : YesMetaZFC.SetTheory.Wc_iso_d C V Y e)
    (row : entry s d Q) (tag : pair d Y S)
    (projection : ∀ w y, entry w y r ↔ M.mem w U ∧ ∃ v, entry w v q ∧ entry v y e)
    (legs : ∀ i f, M.mem i B → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i s f →
      YesMetaZFC.SetTheory.LargeCardinal.It_project_d r i f)
    (literal : ∀ i c, entry i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
    (earlier : ∀ i c X R₀, M.mem i s → entry i c Q → pair c X R₀ → ¬ M.mem Ω X),
    YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T Q G s ∧
      (¬ M.mem Ω Y) ∧ ∃ δ, M.IsOrdinal δ ∧ M.MemberSubset δ Ω ∧
        ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x := by
  intro M ZC
  dsimp only
  intro ω Ω a α T Q G E Applied Degree N L D s Δ B J U p H R q C V d Y S e r
  intro tree maps wΩ regular short hs ha limit dropSteps finite readDrop
  intro system stages tail stageOrder quotient collapse row tag projection legs literal earlier
  exact ⟨
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_original_limit_coverage_l
      (YesMetaZFC.SetTheory.ZFC.models_zf_l ZC) tree maps hs ha limit dropSteps finite readDrop
      system stages tail stageOrder quotient collapse row tag projection legs,
    YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_original_limit_height_le_l
      ZC tree maps wΩ regular short hs ha limit dropSteps finite readDrop
      system stages tail stageOrder quotient collapse row tag projection legs literal earlier⟩
