import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateSkolemImage
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateBoundedFinite
import YesMetaZFC.SetTheory.InnerModel.Rudimentary.Rank
import YesMetaZFC.SetTheory.Card.Cofinality.LimitLength
import Conjectures.YesMetaSetTheory.StackingRegularCoveringSelectedCollapse.RegularCoveringSelectedCollapse
import Conjectures.YesMetaSetTheory.StackingRegularCoveringSelectedCollapse.RegularCoveringLocalSurjection
import Conjectures.YesMetaSetTheory.StackingRegularCoveringSelectedCollapse.RegularCoveringCollapseQueries

theorem Conjectures.YesMetaSetTheory.StackingRegularCoveringSelectedCollapse :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  let orders := YesMetaZFC.SetTheory.InnerModel.Ra_order_value_d (M := M)
  let evaluates := YesMetaZFC.SetTheory.InnerModel.Ra_sw_val_d K
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let cut := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let hull := YesMetaZFC.SetTheory.InnerModel.Ra_sw_hull_d K
  let formula := YesMetaZFC.SetTheory.Internal.Ss1_formula_d I
  let collapse := YesMetaZFC.SetTheory.Mc_iso_d (M := M)
  let embed := YesMetaZFC.SetTheory.InnerModel.Spred_s1_emb_d I
  ∀ {ω A ρ C γ L η heights allowed T p f : M.Domain} {n : Nat}
    (hw : M.IsOmega ω) (lev : jensen A ρ C)
    (og : M.IsOrdinal γ) (ord : orders A γ C L)
    (seq : M.IsCofinalOrdinalSequence I heights η ρ) (sel : M.IsCofinalSubset allowed η)
    (b₀ x₀ : Fin n) (form slot args value length codeLength program root : Fin n → M.Domain)
    (oβ : M.IsOrdinal (value b₀)) (oξ : M.IsOrdinal (value x₀))
    (seed : ∀ y, M.mem y T ↔ M.mem y (value b₀) ∨ y = p)
    (input : ∀ k, M.mem (value k) C ∧ M.mem p C ∧ M.mem (form k) C ∧
      M.mem (slot k) C ∧ M.mem (args k) C)
    (code : ∀ k, formula ω (form k) (codeLength k) (program k) (root k))
    (slotω : ∀ k, M.mem (slot k) ω) (lenω : ∀ k, M.mem (length k) ω)
    (arguments : ∀ k, M.IsSetFunctionFromTo I (args k) (length k) T)
    (evaluations : ∀ k, evaluates A C L p (form k) (slot k) (args k) (value k))
    (fC : M.mem f C) (surjFn : M.IsSetFunctionFromTo I f (value b₀) (value x₀))
    (onto : M.IsSetSurjectiveOnto I f (value b₀) (value x₀)),
    ∃ i d D g Ld E H G N B F j b h L' p' t,
      M.mem i allowed ∧ entry i d heights ∧ M.mem d ρ ∧ jensen A d D ∧
      M.IsOrdinal g ∧ orders A g D Ld ∧ cut A D E ∧ M.mem f D ∧
      hull ω A D Ld T H ∧ M.mem G H ∧
      M.IsSetFunctionFromTo I G (value b₀) (value x₀) ∧
      M.IsSetSurjectiveOnto I G (value b₀) (value x₀) ∧
      M.IsOrdinal b ∧ jensen B b N ∧ collapse H N F ∧
      embed N B D E j ∧ M.IsSetBijectionFromTo I j N H ∧
      (∀ x y, entry y x j ↔ entry x y F) ∧
      (∀ y, M.mem y B ↔ ∃ x, M.mem x E ∧ entry x y F) ∧
      entry (value b₀) (value b₀) j ∧ entry (value x₀) (value x₀) j ∧
      (∀ z, M.mem z (value x₀) → entry z z j) ∧
      entry p' p j ∧ M.IsOrdinal h ∧ orders B h N L' ∧
      M.IsSetFunctionFromTo I t (length x₀) N ∧
      entry (form x₀) (form x₀) j ∧ entry (slot x₀) (slot x₀) j ∧
      entry t (args x₀) j ∧ evaluates B N L' p' (form x₀) (slot x₀) t (value x₀) := by
  intro M Z
  try dsimp only
  intro ω A ρ C γ L η heights allowed T p f n
  intro hw lev og ord seq sel b₀ x₀ form slot args value length codeLength program root
  intro oβ oξ seed input code slotω lenω arguments evaluations fC surjFn onto
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_covering_selected_collapse_l Z
    hw lev og ord seq sel b₀ x₀ form slot args value length codeLength program root
    oβ oξ seed input code slotω lenω arguments evaluations fC surjFn onto
