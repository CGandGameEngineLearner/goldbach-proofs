import YesMetaZFC.Model.SetTheory.Reflection.ReflectedSeed
import YesMetaZFC.SetTheory.InnerModel.Jensen.PredicateTrace
import Conjectures.YesMetaSetTheory.StackingRegularStackRowTrace.RegularStackRowTrace

theorem Conjectures.YesMetaSetTheory.StackingRegularStackRowTrace :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF),
  let K := YesMetaZFC.SetTheory.ZF.modelsKP Z
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l K
  let membership := YesMetaZFC.SetTheory.Internal.Smem_d I
  let embedding := YesMetaZFC.SetTheory.Internal.Smap_d I
  let entry := YesMetaZFC.SetTheory.InnerModel.Rd_entry_d (M := M)
  let predicateCut := YesMetaZFC.SetTheory.InnerModel.Ra_cut_d (M := M)
  let jensen := YesMetaZFC.SetTheory.InnerModel.Ja_value_d (M := M)
  ∀ {ω P T k p t R S A B E E' E₀ b η sourceRows rows : M.Domain}
    (hw : M.IsOmega ω) (trP : M.TransitiveSet P) (trT : M.TransitiveSet T)
    (src : membership p P R) (dst : membership t T S) (map : embedding ω p t P T k)
    (stackEdge : entry A B k) (eEdge : entry E E' k)
    (targetTrace : predicateCut E₀ B E') (levB : jensen E₀ b B)
    (family : M.IsSequenceOfLength I rows η) (familyEdge : entry sourceRows rows k)
    (fixed : ∀ i, M.mem i η → entry i i k)
    (proper : ∀ i W, entry i W rows → ∃ l, M.mem l b ∧ jensen E₀ l W)
    (cover : ∀ y, M.mem y B → ∃ i W, entry i W rows ∧ M.mem y W)
    (rowTrace : ∀ i U W, entry i U sourceRows → entry i W rows → entry U W k →
      ∃ L L', entry L L' k ∧ predicateCut E₀ U L ∧ predicateCut E₀ W L'),
    predicateCut E₀ A E ∧ (∀ y, M.mem y B →
      ∃ U W, M.mem U A ∧ M.mem W B ∧ entry U W k ∧ M.mem y W) := by
  intro M Z
  dsimp only
  intro ω P T k p t R S A B E E' E₀ b η sourceRows rows
  intro hw trP trT src dst map stackEdge eEdge targetTrace levB family familyEdge fixed proper cover rowTrace
  exact YesMetaZFC.SetTheory.InnerModel.Stacking.stacking_regular_stack_trace_from_rows_l Z hw trP trT src dst map stackEdge eEdge
    targetTrace levB family familyEdge fixed proper cover rowTrace
