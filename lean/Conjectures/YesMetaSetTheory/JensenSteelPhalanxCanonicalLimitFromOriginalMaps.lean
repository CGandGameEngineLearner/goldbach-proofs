import Conjectures.YesMetaSetTheory.JensenSteelPhalanxOriginalLimitCoverage.PhalanxOriginalLimit
import YesMetaZFC.Model.SetTheory.DirectedSystem.Isomorphism
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitFromOriginalMaps.PhalanxLimitLabelledSystem
import Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitFromOriginalMaps.PhalanxLimitCanonicalQuotient

theorem Conjectures.YesMetaSetTheory.JensenSteelPhalanxCanonicalLimitFromOriginalMaps :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ {ω a α T Q G E Applied Degree N L D s Δ d Y S : M.Domain}
    (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a α T Q G E Applied Degree N L D)
    (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T Q G D)
    (hs : M.mem s α) (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ i, M.mem i D → ∃ k, M.SuccessorOf i k)
    (finite : YesMetaZFC.SetTheory.Finite_d I ω Δ)
    (readDrop : ∀ i, M.mem i Δ ↔ M.mem i s ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s T ∧ M.mem i D)
    (literal : ∀ i c, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
    (row : YesMetaZFC.SetTheory.InnerModel.Rd_entry_d s d Q) (target : YesMetaZFC.SetTheory.Internal.Smem_d I d Y S) (transitive : M.TransitiveSet Y),
    ∃ B J U p H R r q C V e,
      (∀ i, M.mem i B ↔ M.mem i s ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i s T ∧ M.mem a i ∧ M.MemberSubset Δ i) ∧
      (∀ i j, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j J ↔ M.mem i B ∧ M.mem j B ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d i j T) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_system_d B J Q G U p H R ∧ YesMetaZFC.SetTheory.Internal.Di_limit_d U p H R q C V ∧ YesMetaZFC.SetTheory.Internal.Di_classes_d U H q ∧ YesMetaZFC.SetTheory.InnerModel.Fn0_d U Y r ∧
      M.IsSetInjectionFromTo I e C Y ∧
      (∀ w y, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d w y r ↔ M.mem w U ∧ ∃ v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d w v q ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v y e) ∧
      (∀ i f, M.mem i B → YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i s f → YesMetaZFC.SetTheory.LargeCardinal.It_project_d r i f) ∧
      (∀ y, (∃ v, YesMetaZFC.SetTheory.InnerModel.Rd_entry_d v y e) ↔ ∃ i f x, M.mem i s ∧ YesMetaZFC.SetTheory.LargeCardinal.It_map_d G i s f ∧ YesMetaZFC.SetTheory.InnerModel.Rd_entry_d x y f) ∧
      (YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T Q G s ↔ YesMetaZFC.SetTheory.Wc_iso_d C V Y e) := by
  intro M Z
  dsimp only
  intro ω a α T Q G E Applied Degree N L D s Δ d Y S
  intro tree maps hs ha limit dropSteps finite readDrop literal row target transitive
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_canonical_limit_from_maps_l Z tree maps hs ha limit dropSteps finite readDrop literal row target transitive
