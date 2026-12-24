import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion
import Conjectures.YesMetaSetTheory.JensenSteelStackCommonCollapseHistory.StackCollapseHistory

theorem Conjectures.YesMetaSetTheory.JensenSteelStackCommonCollapseHistory :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let k := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l k
  let edge := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let history := YesMetaZFC.SetTheory.InnerModel.Ra_history_d (M := M)
  let closedUnderRudimentary := YesMetaZFC.SetTheory.InnerModel.Rd_closed_d (M := M)
  let indexed := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_indexed_d (M := M)
  let passiveCut := YesMetaZFC.SetTheory.InnerModel.Stacking.Je_seq_passive_cut_d (M := M)
  let topRows := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_top_rows_d (M := M)
  let compared := YesMetaZFC.SetTheory.InnerModel.NoWoodin.Js_stack_sequence_comparison_d (M := M)
  let membershipCode := YesMetaZFC.SetTheory.Internal.Smem_d I
  let elementaryMap := YesMetaZFC.SetTheory.Internal.Smap_d I
  ∀ {ω H U c d R S j E w W a₀ b₀ a b X₀ Y₀ η₀ ζ₀ P₀ Q₀ A₀ B₀ X Y η ζ P Q A B : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : membershipCode c H R) (dst : membershipCode d U S) (map : elementaryMap ω c d H U j)
    (closed : closedUnderRudimentary U) (indexed : indexed E) (base : level E w W)
    (aw : M.mem a₀ w) (bw : M.mem b₀ w) (oa : M.IsOrdinal a) (ob : M.IsOrdinal b)
    (lx : level P a X) (ly : level Q b Y)
    (oe : M.IsOrdinal η) (oz : M.IsOrdinal ζ) (hx : height η X) (hy : height ζ Y)
    (xp : passiveCut E η₀ P₀) (yp : passiveCut E ζ₀ Q₀)
    (xt : topRows E η₀ A₀) (yt : topRows E ζ₀ B₀)
    (ai : edge a₀ a j) (bi : edge b₀ b j)
    (xx : edge X₀ X j) (yy : edge Y₀ Y j)
    (he : edge η₀ η j) (hz : edge ζ₀ ζ j)
    (pp : edge P₀ P j) (qq : edge Q₀ Q j)
    (aa : edge A₀ A j) (bb : edge B₀ B j),
    ∃ F G f g, M.mem F H ∧ M.mem G H ∧ history E a₀ X₀ F ∧ history E b₀ Y₀ G ∧
      M.mem X₀ W ∧ M.mem Y₀ W ∧ M.IsSetInjectionFromTo I f X₀ X ∧
      M.IsSetInjectionFromTo I g Y₀ Y ∧
      (∀ x y, edge x y f ↔ M.mem x X₀ ∧ edge x y j) ∧
      (∀ x y, edge x y g ↔ M.mem x Y₀ ∧ edge x y j) ∧
      (∀ x y, edge x y f → (M.mem x E ↔ M.mem y P)) ∧
      (∀ x y, edge x y g → (M.mem x E ↔ M.mem y Q)) ∧
      compared X η P A Y ζ Q B := by
  intro M Z
  dsimp only
  intro ω H U c d R S j E w W a₀ b₀ a b X₀ Y₀ η₀ ζ₀ P₀ Q₀ A₀ B₀ X Y η ζ P Q A B
  intro hw th tu src dst map closed indexed base aw bw oa ob lx ly oe oz hx hy xp yp xt yt
  intro ai bi xx yy he hz pp qq aa bb
  exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_compare_sequence_through_history_l Z
    hw th tu src dst map closed indexed base aw bw oa ob lx ly oe oz hx hy xp yp xt yt
    ai bi xx yy he hz pp qq aa bb
