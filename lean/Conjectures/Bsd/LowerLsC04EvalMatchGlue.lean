import Mathlib
import Conjectures.Bsd.ClosureLowerSeedBridgeV1

open Conjectures.Bsd.SeedC04 Filter
theorem Conjectures.Bsd.LowerLsC04EvalMatchGlue : (Conjectures.Bsd.LowerSeedBridgeV1.Glue.LsC04EvalMatchGlue) := by
  refine ⟨⟨⊤, GoodSet.mem_top⟩, ?_, ?_, ?_, ?_⟩
  · intro P Q
    exact ⟨P ⊓ Q, fun _ => GoodSet.mem_inf⟩
  · intro P F
    have he := P.eventually_mem.and F.eventually_cofinite_notMem
    exact ⟨⟨{p | p ∈ P ∧ p ∉ F}, he⟩,
      fun _ h => h.1, fun _ hf h => h.2 hf⟩
  · intro s
    have he : ∀ᶠ p : Nat.Primes in cofinite, ∀ P ∈ s, p ∈ P :=
      (Filter.eventually_all_finset s).mpr (fun P _ => P.eventually_mem)
    exact ⟨⟨{p | ∀ P ∈ s, p ∈ P}, he⟩, fun _ => Iff.rfl⟩
  · intro h
    exact h.exists_pack
