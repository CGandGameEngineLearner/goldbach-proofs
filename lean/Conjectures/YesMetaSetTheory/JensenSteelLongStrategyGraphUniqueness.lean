import Conjectures.YesMetaSetTheory.SteelTaggedStablePayoff.WeakRawTaggedStrategy

open YesMetaZFC
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.Internal

theorem Conjectures.YesMetaSetTheory.JensenSteelLongStrategyGraphUniqueness :
    ∀ {M : Structure} (Z : M.Models ZF),
    let I := kp_pair_l (ZF.modelsKP Z)
    ∀ {ω B J z κ P W σ τ τ' : M.Domain},
      Fn0_d P B τ →
      Fn0_d P B τ' →
      (∀ p a, Rd_entry_d p a τ ↔
        M.mem p P ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_tagged_strategy_entry_d I ω J z κ W σ p a) →
      (∀ p a, Rd_entry_d p a τ' ↔
        M.mem p P ∧ YesMetaZFC.SetTheory.LargeCardinal.It_weak_tagged_strategy_entry_d I ω J z κ W σ p a) →
      τ = τ' := by
  intro M Z I
  intro ω B J z κ P W σ τ τ' fn fn' read read'
  apply Z.1.eq_of_same_members τ τ'
  intro value
  constructor
  · intro valueMem
    obtain ⟨p, _, b, _, code⟩ := fn.1 value valueMem
    have edge : Rd_entry_d p b τ := ⟨value, code, valueMem⟩
    have specification := (read p b).mp edge
    obtain ⟨other, otherCode, otherMem⟩ := (read' p b).mpr specification
    have same : other = value := YesMetaZFC.SetTheory.kpair_unique_l M Z.1 otherCode code
    exact same ▸ otherMem
  · intro valueMem
    obtain ⟨p, _, b, _, code⟩ := fn'.1 value valueMem
    have edge : Rd_entry_d p b τ' := ⟨value, code, valueMem⟩
    have specification := (read' p b).mp edge
    obtain ⟨other, otherCode, otherMem⟩ := (read p b).mpr specification
    have same : other = value := YesMetaZFC.SetTheory.kpair_unique_l M Z.1 otherCode code
    exact same ▸ otherMem
