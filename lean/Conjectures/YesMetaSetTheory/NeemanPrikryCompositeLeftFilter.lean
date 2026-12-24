import Conjectures.YesMetaSetTheory.NeemanPrikryStemBound.PrikryStemUnion
import Conjectures.YesMetaSetTheory.NeemanPrikryCompositeLeftFilter.PrikryPairLeftFilterValue

theorem Conjectures.YesMetaSetTheory.NeemanPrikryCompositeLeftFilter :
  ∀ {M : YesMetaZFC.SetTheory.Structure} (Z : M.Models YesMetaZFC.SetTheory.ZF)
    {ω X F T B G P R X₀ F₀ T₀ P₀ L : M.Domain}
    {path leftPath : M.Domain → Prop},
  let I := YesMetaZFC.SetTheory.InnerModel.kp_pair_l (YesMetaZFC.SetTheory.ZF.modelsKP Z)
  let Pair := YesMetaZFC.SetTheory.KPair_d M
  let U := YesMetaZFC.SetTheory.LargeCardinal.PrikryBranchFilter_d P path
  let E := YesMetaZFC.Model.Forcing.Internal.extension_l M Z P R P U
  ∀ (hw : M.IsOmega ω) (space : YesMetaZFC.SetTheory.Fseq_space_d I ω X F)
    (pair : YesMetaZFC.SetTheory.LargeCardinal.PrikryPair_d I ω F T B G)
    (branch : YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d F T path)
    (order : YesMetaZFC.Model.Forcing.Internal.Cond_order_d M P R P)
    (members : ∀ p, M.mem p P ↔ ∃ c C, Pair p c C ∧
      YesMetaZFC.SetTheory.LargeCardinal.PrikryCondition_d I ω F T G c C)
    (generic : YesMetaZFC.Model.Forcing.Internal.Generic_d M P R P U)
    {split first : Nat} {cut : Nat → Nat} (g f : Nat → M.Domain) (candidate : M.Domain),
  let cursor : Nat → Nat × Nat := Nat.rec (motive := fun _ => Nat × Nat) (0, 0) fun n p =>
    if n = split then p else
      if split < n ∧ cut p.2 ≤ p.1 then (p.1, p.2 + 1) else (p.1 + 1, p.2)
  let value := fun n =>
    if n = split then candidate else
      if split < n ∧ cut (cursor n).2 ≤ (cursor n).1 then f (first + (cursor n).2) else g (cursor n).1
  ∀ (index prefixAt leftAt : Nat → M.Domain) (pos : Nat → Nat)
    (indexInj : Function.Injective index)
    (indexRead : ∀ a, M.mem a ω ↔ ∃ i, index i = a)
    (leftPos : ∀ i, pos i ≠ split ∧
      ¬ (split < pos i ∧ cut (cursor (pos i)).2 ≤ (cursor (pos i)).1) ∧ (cursor (pos i)).1 = i)
    (slot : M.IsSetFunction I L)
    (slotRead : ∀ i n, YesMetaZFC.Model.Forcing.Internal.Entry_d M i n L ↔
      ∃ k, index k = i ∧ index (pos k) = n)
    (prefixes : ∀ s, path s ↔ ∃ n, prefixAt n = s)
    (entries : ∀ n a, M.mem a (prefixAt n) ↔ ∃ k, k < n ∧ Pair a (index k) (value k))
    (leftSpace : YesMetaZFC.SetTheory.Fseq_space_d I ω X₀ F₀)
    (leftTree : YesMetaZFC.SetTheory.Descriptive.Tree_d F₀ T₀)
    (leftBranch : YesMetaZFC.SetTheory.LargeCardinal.PrikryPath_d F₀ T₀ leftPath)
    (leftPairs : ∀ p, M.mem p P₀ → ∃ c C, Pair p c C)
    (leftPrefixes : ∀ s, leftPath s ↔ ∃ n, leftAt n = s)
    (leftLengths : ∀ n, M.IsSetFunctionFromTo I (leftAt n) (index n) X₀)
    (leftEntries : ∀ n a, M.mem a (leftAt n) ↔ ∃ k, k < n ∧ Pair a (index k) (g k)),
    ∃ τ h, YesMetaZFC.Model.Forcing.Internal.Qval_d M P R P U τ h ∧
      ∃ e : M.Domain → E.Domain, Function.Injective e ∧
        (∀ a y, E.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) ∧
        (∀ a, YesMetaZFC.Model.Forcing.Internal.Gval_d M P R P U a (e a)) ∧
        ∃ Y H : E.Domain,
          (∀ a, E.mem (e a) Y ↔ ∃ s, leftPath s ∧ M.mem a s) ∧
          E.MemberSubset H (e P₀) ∧
          ∀ p, YesMetaZFC.SetTheory.LargeCardinal.PrikryBranchFilter_d P₀ leftPath p ↔ E.mem (e p) H := by
  intro M Z ω X F T B G P R X₀ F₀ T₀ P₀ L path leftPath
  dsimp only
  intro hw space pair branch order members generic split first cut g f candidate
  intro index prefixAt leftAt pos indexInj indexRead leftPos slot slotRead prefixes entries
  intro leftSpace leftTree leftBranch leftPairs leftPrefixes leftLengths leftEntries
  let cursor : Nat → Nat × Nat := Nat.rec (motive := fun _ => Nat × Nat) (0, 0) fun n p =>
    if n = split then p else
      if split < n ∧ cut p.2 ≤ p.1 then (p.1, p.2 + 1) else (p.1 + 1, p.2)
  have cursor_agrees (n : Nat) :
      cursor n = YesMetaZFC.SetTheory.LargeCardinal.prikryJoinCursor_l split cut n := by
    induction n with
    | zero => rfl
    | succ n ih =>
      change (if n = split then cursor n else
        if split < n ∧ cut (cursor n).2 ≤ (cursor n).1 then ((cursor n).1, (cursor n).2 + 1)
        else ((cursor n).1 + 1, (cursor n).2)) = _
      rw [ih]
      by_cases h : n = split
      · simp only [YesMetaZFC.SetTheory.LargeCardinal.prikryJoinCursor_l,
          YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurn_l, if_pos h]
      · by_cases ready : split < n ∧
          cut (YesMetaZFC.SetTheory.LargeCardinal.prikryJoinCursor_l split cut n).2 ≤
            (YesMetaZFC.SetTheory.LargeCardinal.prikryJoinCursor_l split cut n).1
        · simp only [YesMetaZFC.SetTheory.LargeCardinal.prikryJoinCursor_l,
            YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurn_l, if_neg h, if_pos ready]
        · simp only [YesMetaZFC.SetTheory.LargeCardinal.prikryJoinCursor_l,
            YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurn_l, if_neg h, if_neg ready]
  let value : Nat → M.Domain := fun n =>
    if n = split then candidate else
      if split < n ∧ cut (cursor n).2 ≤ (cursor n).1 then f (first + (cursor n).2) else g (cursor n).1
  have value_agrees (n : Nat) :
      value n = YesMetaZFC.SetTheory.LargeCardinal.prikryJoinValue_l split cut first g f candidate n := by
    dsimp only [value]
    rw [cursor_agrees]
    by_cases h : n = split
    · simp only [YesMetaZFC.SetTheory.LargeCardinal.prikryJoinValue_l,
        YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurnAt_l,
        YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurn_l, if_pos h]
    · by_cases ready : split < n ∧
        cut (YesMetaZFC.SetTheory.LargeCardinal.prikryJoinCursor_l split cut n).2 ≤
          (YesMetaZFC.SetTheory.LargeCardinal.prikryJoinCursor_l split cut n).1
      · simp only [YesMetaZFC.SetTheory.LargeCardinal.prikryJoinValue_l,
          YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurnAt_l,
          YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurn_l,
          YesMetaZFC.SetTheory.LargeCardinal.prikryJoinRight_l, if_neg h, if_pos ready]
      · simp only [YesMetaZFC.SetTheory.LargeCardinal.prikryJoinValue_l,
          YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurnAt_l,
          YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurn_l,
          YesMetaZFC.SetTheory.LargeCardinal.prikryJoinLeft_l, if_neg h, if_neg ready]
  have positions (i : Nat) :
      YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurnAt_l split cut (pos i) = .left ∧
        YesMetaZFC.SetTheory.LargeCardinal.prikryJoinLeft_l split cut (pos i) = i := by
    have row := leftPos i
    change pos i ≠ split ∧
      ¬ (split < pos i ∧ cut (cursor (pos i)).2 ≤ (cursor (pos i)).1) ∧ (cursor (pos i)).1 = i at row
    rw [cursor_agrees] at row
    exact ⟨by simp only [YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurnAt_l,
      YesMetaZFC.SetTheory.LargeCardinal.prikryJoinTurn_l, if_neg row.1, if_neg row.2.1], row.2.2⟩
  have entry_agrees (n : Nat) (a : M.Domain) :
      M.mem a (prefixAt n) ↔ ∃ k, k < n ∧ YesMetaZFC.SetTheory.KPair_d M a (index k)
        (YesMetaZFC.SetTheory.LargeCardinal.prikryJoinValue_l split cut first g f candidate k) := by
    have row := entries n a
    change (M.mem a (prefixAt n) ↔ ∃ k, k < n ∧
      YesMetaZFC.SetTheory.KPair_d M a (index k) (value k)) at row
    simpa only [value_agrees] using row
  exact YesMetaZFC.SetTheory.LargeCardinal.prikry_join_left_filter_value_l Z
    hw space pair branch order members generic (split := split) (first := first) (cut := cut)
    g f candidate index prefixAt leftAt pos indexInj indexRead positions slot slotRead
    prefixes entry_agrees leftSpace leftTree leftBranch leftPairs leftPrefixes leftLengths leftEntries
