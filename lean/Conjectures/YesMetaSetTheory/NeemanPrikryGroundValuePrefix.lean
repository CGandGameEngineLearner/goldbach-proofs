import Conjectures.YesMetaSetTheory.NeemanPrikryStemBound.PrikryStemUnion
import Conjectures.YesMetaSetTheory.NeemanPrikryGroundValuePrefix.PrikryStemValue

theorem Conjectures.YesMetaSetTheory.NeemanPrikryGroundValuePrefix :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω X F T B G P R : M.Domain},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let Pair := YesMetaZFC.SetTheory.KPair_d M
  let Step := YesMetaZFC.Model.Forcing.Internal.Entry_d M
  let Check := YesMetaZFC.Model.Forcing.Internal.Check_d M
  let ForcesEq := YesMetaZFC.Model.Forcing.Internal.Eq_force_d M P R P
  let Name := YesMetaZFC.Model.Forcing.Internal.Name_d M P
  let Decides := fun c τ x =>
    ∃ p, M.mem p P ∧ ∃ C σ, Pair p c C ∧ Check p x σ ∧ ForcesEq p τ σ
  ∀ (pair : YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d I ω F T B G)
    (order : YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ s C, Pair p s C ∧
      YesMetaZFC.SetTheory.LargeCardinal.PrikryCondition_d I ω F T G s C)
    (below : ∀ p q, Step p q R ↔ M.mem p P ∧ M.mem q P ∧
      YesMetaZFC.SetTheory.LargeCardinal.PrikryLe_d p q),
    (∀ {c τ x y : M.Domain}, Name τ → Decides c τ x → Decides c τ y → x = y) ∧
    (∀ {path : M.Domain → Prop} (hw : M.IsOmega ω)
      (space : YesMetaZFC.SetTheory.Fseq_space_d I ω X F)
      (branch : YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d F T path),
      let U := YesMetaZFC.SetTheory.LargeCardinal.PrikryBranchFilter_d P path
      (∀ (generic : YesMetaZFC.Model.Forcing.Internal.Generic_d M P R P U)
        {τ x c : M.Domain} (hc : path c)
        {v : YesMetaZFC.Model.Forcing.Internal.Name_quot_l M P R P U},
        YesMetaZFC.Model.Forcing.Internal.Qval_d M P R P U τ v →
        YesMetaZFC.Model.Forcing.Internal.Gval_d M P R P U x v →
        ∃ s p C σ, U p ∧ Pair p s C ∧ path s ∧ M.MemberSubset c s ∧
          Check p x σ ∧ ForcesEq p τ σ) ∧
      (∀ {τ x p c C σ s : M.Domain}, Name τ → U p → Pair p c C →
        Check p x σ → ForcesEq p τ σ → path s → M.MemberSubset c s →
        ∃ q D t, U q ∧ Pair q s D ∧ Step q p R ∧ Check q x t ∧ ForcesEq q τ t)) := by
  intro M Z ω X F T B G P R
  dsimp only
  intro pair order members below
  constructor
  · intro c τ x y name left right
    exact YesMetaZFC.SetTheory.LargeCardinal.prikry_stem_value_unique_l Z
      pair order members below name left right
  · intro path hw space branch
    constructor
    · intro generic τ x c hc v nameValue groundValue
      exact YesMetaZFC.SetTheory.LargeCardinal.prikry_ground_value_after_prefix_l Z
        hw space pair branch order members below generic hc nameValue groundValue
    · intro τ x p c C σ s name hp code checked forced hs cs
      exact YesMetaZFC.SetTheory.LargeCardinal.prikry_ground_value_extend_stem_l Z
        hw space branch order members below name hp code checked forced hs cs
