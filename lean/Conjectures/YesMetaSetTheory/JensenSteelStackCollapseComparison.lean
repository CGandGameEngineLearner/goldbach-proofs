import YesMetaZFC.Model.SetTheory.Internal.Collapse
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHierarchy
import YesMetaZFC.SetTheory.Collapse.Uniqueness
import Conjectures.YesMetaSetTheory.JensenSteelStackCollapseComparison.StackComparison

theorem Conjectures.YesMetaSetTheory.JensenSteelStackCollapseComparison :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let cut := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  ∀ {ω U c R H d S B F E a b X₀ Y₀ X Y P₀ Q₀ P Q : M.Domain}
    (hw : M.IsOmega ω) (tu : M.TransitiveSet U)
    (dst : YesMetaZFC.SetTheory.Internal.Smem_d I c U R)
    (sub : YesMetaZFC.SetTheory.Internal.Ssub_d I c d U R H S)
    (elem : YesMetaZFC.SetTheory.Internal.Selem_d I ω c d)
    (tb : M.TransitiveSet B) (iso : YesMetaZFC.SetTheory.Mc_iso_d H B F)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (lx : level E a X₀) (ly : level E b Y₀)
    (cutX : cut E X₀ P₀) (cutY : cut E Y₀ Q₀)
    (xx : entry X X₀ F) (yy : entry Y Y₀ F)
    (pp : entry P P₀ F) (qq : entry Q Q₀ F)
    (distinct : ¬ (X = Y ∧ P = Q)),
    (M.mem X Y ∧ cut Q X P) ∨ (M.mem Y X ∧ cut P Y Q) := by
  intro M Z
  dsimp only
  intro ω U c R H d S B F E a b X₀ Y₀ X Y P₀ Q₀ P Q hw tu dst sub elem
  intro tb iso oa ob lx ly cutX cutY xx yy pp qq distinct
  let K := YesMetaZFC.SetTheory.ZF.models_kpi_l Z
  obtain ⟨C, G, j, e, T, tc, collapse, _, inverse, src, map⟩ :=
    YesMetaZFC.SetTheory.Internal.selem_collapse_l Z hw tu dst sub elem
  obtain ⟨carriers, graphs⟩ :=
    YesMetaZFC.SetTheory.mc_map_unique_l K collapse.toMc_map_d iso.toMc_map_d tc tb
  subst C
  subst G
  have compare := YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_compare_collapse_l
    Z hw tb tu src dst map oa ob lx ly cutX cutY
    ((inverse X X₀).mpr xx) ((inverse Y Y₀).mpr yy)
    ((inverse P P₀).mpr pp) ((inverse Q Q₀).mpr qq)
  rcases compare with equal | ordered
  · exact (distinct equal).elim
  · exact ordered
