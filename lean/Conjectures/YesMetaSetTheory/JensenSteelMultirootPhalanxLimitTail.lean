import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxPrefixLimit.PhalanxPrefixLimit
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTail
import Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail.PhalanxLimitTailCone

theorem Conjectures.YesMetaSetTheory.JensenSteelMultirootPhalanxLimitTail :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (C : M.Models YesMetaZFC.SetTheory.ZFC),
  let Z := YesMetaZFC.SetTheory.ZFC.models_zf_l C
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let map := YesMetaZFC.SetTheory.LargeCardinal.It_map_d (M := M)
  let pair := YesMetaZFC.SetTheory.KPair_d M
  ∀ {ω Ω a α T Q G E A K N L D s d Y S : M.Domain}
    (tree : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_tables_d Z a α T Q G E A K N L D)
    (maps : YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_phalanx_actual_maps_d Z ω a T Q G D)
    (wΩ : M.mem ω Ω) (regular : M.IsRegularCardinal I Ω) (short : M.mem s Ω)
    (hs : M.mem s α) (ha : M.mem a s) (limit : M.IsLimitOrdinal s)
    (dropSteps : ∀ r, M.mem r D → ∃ i, M.SuccessorOf r i)
    (finiteDrops : ∃ Δ, YesMetaZFC.SetTheory.Finite_d I ω Δ ∧
      ∀ i, M.mem i Δ ↔ M.mem i s ∧ entry i s T ∧ M.mem i D)
    (coverage : YesMetaZFC.SetTheory.LargeCardinal.It_limit_d T Q G s)
    (literal : ∀ i c, entry i c Q → YesMetaZFC.SetTheory.LargeCardinal.It_mem_d I c)
    (earlier : ∀ i c X R, M.mem i s → entry i c Q → pair c X R → ¬ M.mem Ω X)
    (row : entry s d Q) (tag : pair d Y S),
    (∃ H B F P, M.MemberSubset H s ∧
      (∀ i, M.mem i s → ∃ j, M.mem j H ∧ M.mem i j) ∧
      YesMetaZFC.SetTheory.Internal.Di_order_d H B ∧
      (∀ i j, entry i j B ↔ M.mem i H ∧ M.mem j H ∧ entry i j T) ∧
      (∀ i j f, map F i j f ↔ entry i j B ∧ map G i j f) ∧
      (∀ i j, entry i j B → ∃ f, map F i j f) ∧
      YesMetaZFC.SetTheory.LargeCardinal.It_cone_d I ω H Q F d Y S P ∧
      (∀ i f, entry i f P ↔ M.mem i H ∧ map G i s f) ∧
      ∀ {i j f g x y}, entry i j B → entry i f P → entry j g P → entry x y f →
        ∃ z, entry z y g) ∧
    (¬ M.mem Ω Y) ∧ ∃ δ, M.IsOrdinal δ ∧ M.MemberSubset δ Ω ∧
      ∀ x, M.mem x δ ↔ M.mem x Y ∧ M.IsOrdinal x := by
  intro M C
  dsimp only
  intro ω Ω a α T Q G E A K N L D s d Y S
  intro tree maps wΩ regular short hs ha limit dropSteps finiteDrops coverage literal earlier row tag
  refine ⟨?_, YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_limit_tail_height_le_l
    C tree maps wΩ regular short hs ha limit dropSteps finiteDrops coverage literal earlier row tag⟩
  obtain ⟨X, R, target, _⟩ := literal s d row
  obtain ⟨eX, eR⟩ := YesMetaZFC.SetTheory.kpair_injective_l M target.1.1 tag
  subst X R
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_phalanx_limit_tail_cone_l
    (YesMetaZFC.SetTheory.ZFC.models_zf_l C) tree maps hs ha limit dropSteps finiteDrops coverage literal row target
