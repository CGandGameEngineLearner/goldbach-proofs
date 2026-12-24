import YesMetaZFC.Model.SetTheory.Embedding.PredicateTrace
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateHeight
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Tuple
import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion.StackSequenceComparison
import Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion.StackSequenceUnion

theorem Conjectures.YesMetaSetTheory.JensenSteelStackSequenceComparisonAndUnion :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let triple := YesMetaZFC.SetTheory.InnerModel.Rd_triple_d (M := M)
  let quad := YesMetaZFC.SetTheory.InnerModel.Rd_quad_d (M := M)
  let level := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let height := YesMetaZFC.SetTheory.InnerModel.Ra_height_d (M := M)
  let below (E η P : M.Domain) : Prop :=
    ∀ p, M.mem p P ↔ M.mem p E ∧ ∃ i, M.mem i η ∧ ∃ κ F, triple p i κ F
  let top (E η A : M.Domain) : Prop :=
    ∀ p, M.mem p A ↔ M.mem p E ∧ ∃ κ F, triple p η κ F
  let compared (X η P A Y ζ Q B : M.Domain) : Prop :=
    (X = Y ∧ η = ζ ∧ P = Q ∧ A = B) ∨
      (M.mem X Y ∧ M.mem η ζ ∧ below Q η P ∧ top Q η A) ∨
      (M.mem Y X ∧ M.mem ζ η ∧ below P ζ Q ∧ top P ζ B)
  (∀ {ω H U c d R S j E a b X₀ Y₀ η₀ ζ₀ P₀ Q₀ A₀ B₀ X Y η ζ P Q A B : M.Domain}
    (hw : M.IsOmega ω) (th : M.TransitiveSet H) (tu : M.TransitiveSet U)
    (src : YesMetaZFC.SetTheory.Internal.Smem_d I c H R)
    (dst : YesMetaZFC.SetTheory.Internal.Smem_d I d U S)
    (map : YesMetaZFC.SetTheory.Internal.Smap_d I ω c d H U j)
    (oa : M.IsOrdinal a) (ob : M.IsOrdinal b) (ox : M.IsOrdinal η₀) (oy : M.IsOrdinal ζ₀)
    (lx : level E a X₀) (ly : level E b Y₀) (hx : height η₀ X₀) (hy : height ζ₀ Y₀)
    (xp : below E η₀ P₀) (yp : below E ζ₀ Q₀) (xt : top E η₀ A₀) (yt : top E ζ₀ B₀)
    (xx : entry X₀ X j) (yy : entry Y₀ Y j) (he : entry η₀ η j) (hz : entry ζ₀ ζ j)
    (pp : entry P₀ P j) (qq : entry Q₀ Q j) (aa : entry A₀ A j) (bb : entry B₀ B j),
    compared X η P A Y ζ Q B) ∧
  (∀ {C : M.Domain}
    (ordinal : ∀ {r X η P A}, M.mem r C → quad r X η P A → M.IsOrdinal η)
    (higher : ∀ {r X η P A}, M.mem r C → quad r X η P A →
      ∃ s Y ζ Q B, M.mem s C ∧ quad s Y ζ Q B ∧ M.mem η ζ)
    (comparable : ∀ {r s X η P A Y ζ Q B}, M.mem r C → M.mem s C →
      quad r X η P A → quad s Y ζ Q B → compared X η P A Y ζ Q B),
    ∃ E, (∀ p, M.mem p E ↔ ∃ r X η P A, M.mem r C ∧ quad r X η P A ∧ M.mem p P) ∧
      (∀ p, M.mem p E → ∃ i κ F, M.IsOrdinal i ∧ triple p i κ F) ∧
      ∀ {r X η P A}, M.mem r C → quad r X η P A → below E η P ∧ top E η A) := by
  intro M Z
  dsimp only
  constructor
  · intro ω H U c d R S j E a b X₀ Y₀ η₀ ζ₀ P₀ Q₀ A₀ B₀ X Y η ζ P Q A B
    intro hw th tu src dst map oa ob ox oy lx ly hx hy xp yp xt yt xx yy he hz pp qq aa bb
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_compare_sequence_collapse_l Z
      hw th tu src dst map oa ob ox oy lx ly hx hy xp yp xt yt xx yy he hz pp qq aa bb
  · intro C ordinal higher comparable
    exact YesMetaZFC.SetTheory.InnerModel.NoWoodin.js_stack_sequence_union_l Z ordinal higher comparable
