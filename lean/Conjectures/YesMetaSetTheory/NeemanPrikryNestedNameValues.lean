import YesMetaZFC.SetTheory.Descriptive.Tree.TreeTail
import YesMetaZFC.Model.Forcing.Names.ActualValuation
import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairInternalFilter
import Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues.PrikryPairExtensionValues

theorem Conjectures.YesMetaSetTheory.NeemanPrikryNestedNameValues :
  ∀ {M : YesMetaZFC.SetTheory.Structure} {N : YesMetaZFC.SetTheory.Structure}
    (Z : M.Models YesMetaZFC.SetTheory.ZF) (W : N.Models YesMetaZFC.SetTheory.ZF)
    {P R : M.Domain} {path : M.Domain → Prop},
  let Branch := fun (A : YesMetaZFC.SetTheory.Structure) (F T : A.Domain) (p : A.Domain → Prop) =>
    (∃ s, p s) ∧ (∀ s, p s → A.mem s T) ∧
      (∀ s t, p s → p t → A.MemberSubset s t ∨ A.MemberSubset t s) ∧
      (∀ s t, p s → A.mem t F → A.MemberSubset t s → p t)
  let Accepts := fun (A : YesMetaZFC.SetTheory.Structure) (C : A.Domain) (p : A.Domain → Prop) a =>
    A.mem a C ∧ ∃ s D, YesMetaZFC.SetTheory.KPair_d A a s D ∧ p s ∧ ∀ t, p t → A.mem t D
  let U := Accepts M P path
  let E := YesMetaZFC.Model.Forcing.Internal.extension_l M Z P R P U
  ∀ {Q B : E.Domain} {rightPath : E.Domain → Prop}
    {ω X F T : M.Domain} {ω' X' F' T' : E.Domain},
  let V := Accepts E Q rightPath
  let RValue := YesMetaZFC.Model.Forcing.Internal.Name_quot_l E Q B Q V
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  ∀ (leftOrder : YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P R P)
    (leftGeneric : YesMetaZFC.Model.Forcing.Internal.Generic_d M P R P U)
    (rightOrder : YesMetaZFC.Model.Forcing.Internal.Cond_order_d E Q B Q)
    (rightGeneric : YesMetaZFC.Model.Forcing.Internal.Generic_d E Q B Q V),
  let I' := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP
    (YesMetaZFC.Model.Forcing.Internal.preserves_zf_l leftOrder Z leftGeneric))
  ∀ (space : YesMetaZFC.SetTheory.Fseq_space_d I ω X F)
    (tree : YesMetaZFC.SetTheory.Descriptive.Tree_d F T) (branch : Branch M F T path)
    (lengths : ∀ n, M.mem n ω → ∃ s, path s ∧ M.IsSetFunctionFromTo I s n X)
    (pairs : ∀ p, M.mem p P → ∃ c C, YesMetaZFC.SetTheory.KPair_d M p c C)
    (space' : YesMetaZFC.SetTheory.Fseq_space_d I' ω' X' F')
    (tree' : YesMetaZFC.SetTheory.Descriptive.Tree_d F' T') (branch' : Branch E F' T' rightPath)
    (lengths' : ∀ n, E.mem n ω' → ∃ s, rightPath s ∧ E.IsSetFunctionFromTo I' s n X')
    (pairs' : ∀ p, E.mem p Q → ∃ c C, YesMetaZFC.SetTheory.KPair_d E p c C)
    (e : M.Domain → N.Domain) (j : E.Domain → N.Domain) (k : RValue → N.Domain)
    (eInj : Function.Injective e) (jInj : Function.Injective j)
    (eFull : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y)
    (jFull : ∀ a y, N.mem y (j a) ↔ ∃ x : E.Domain, x ∈ a ∧ j x = y)
    (kFull : ∀ a y, N.mem y (k a) ↔ ∃ x : RValue, x ∈ a ∧ k x = y)
    (leftGround : ∀ a x, YesMetaZFC.Model.Forcing.Internal.Gval_d M P R P U a x → j x = e a)
    (rightGround : ∀ a x, YesMetaZFC.Model.Forcing.Internal.Gval_d E Q B Q V a x → k x = j a)
    (wf : WellFounded M.mem) (wf' : WellFounded E.mem)
    {D h h' : N.Domain} (trans : N.TransitiveSet D)
    {inh : Nonempty {a : N.Domain // N.mem a D}}
    (native : (YesMetaZFC.SetTheory.InnerModel.rt_model_l D inh).Models YesMetaZFC.SetTheory.ZF)
    (contained : ∀ a, N.mem (e a) D) (hD : N.mem h D) (hD' : N.mem h' D)
    (reads : ∀ a, N.mem (e a) h ↔ ∃ s, path s ∧ M.mem a s)
    (reads' : ∀ a, N.mem (j a) h' ↔ ∃ s, rightPath s ∧ E.mem a s),
    ∃ H H' : N.Domain, N.mem H D ∧ N.mem H' D ∧
      (∀ p, U p ↔ N.mem (e p) H) ∧ (∀ p, V p ↔ N.mem (j p) H') ∧
      (∀ x : RValue, N.mem (k x) D) ∧
      (∀ τ σ x, YesMetaZFC.Model.Forcing.Internal.Qval_d M P R P U τ σ →
        YesMetaZFC.Model.Forcing.Internal.Qval_d E Q B Q V σ x →
        ∃ S S', YesMetaZFC.Model.Forcing.Internal.Nv_value_d H (e S) (e τ) (j σ) ∧
          YesMetaZFC.Model.Forcing.Internal.Nv_value_d H' (j S') (j σ) (k x)) ∧
      ∀ a x y, YesMetaZFC.Model.Forcing.Internal.Gval_d M P R P U a x →
        YesMetaZFC.Model.Forcing.Internal.Gval_d E Q B Q V x y → k y = e a := by
  intro M N Z W P R path
  dsimp only
  intro Q B rightPath ω X F T ω' X' F' T' leftOrder leftGeneric rightOrder rightGeneric
  intro space tree branch lengths pairs space' tree' branch' lengths' pairs'
  intro e j k eInj jInj eFull jFull kFull leftGround rightGround wf wf' D h h' trans inh native
  intro contained hD hD' reads reads'
  exact YesMetaZFC.SetTheory.LargeCardinal.prikry_join_nested_values_inside_l Z W
    (P := P) (R := R) (path := path) (Q := Q) (B := B) (rightPath := rightPath)
    leftOrder leftGeneric rightOrder rightGeneric
    space tree ⟨branch.1, branch.2.1, branch.2.2.1, branch.2.2.2⟩ lengths pairs
    space' tree' ⟨branch'.1, branch'.2.1, branch'.2.2.1, branch'.2.2.2⟩ lengths' pairs'
    e j k eInj jInj eFull jFull kFull leftGround rightGround wf wf'
    trans native contained hD hD' reads reads'
