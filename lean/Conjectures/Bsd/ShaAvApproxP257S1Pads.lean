import Mathlib
import Conjectures.Bsd.ClosureShaAvCoarseV1
import Conjectures.Bsd.ClosureShaAvApproxBaseV1
import Conjectures.Bsd.ShaAvApproxP257S1Pads.M07S1Pads

-- Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0)
-- Mechanically ported from OAI/NumberTheory/ShaFiniteness/Pad/Global.lean
-- Task: L-bsd-sha-av-approx-p257-s1-pads

theorem Conjectures.Bsd.ShaAvApproxP257S1Pads : (Conjectures.Bsd.ShaAvApproxBaseV1.BlockS1Pads) := by
  have hp : Conjectures.Bsd.ShaAvApproxP257S1Pads.OAI.NumberTheory.ShaFiniteness.Pads :=
    Conjectures.Bsd.ShaAvApproxP257S1Pads.OAI.NumberTheory.ShaFiniteness.pads
  exact {
    uniformizer := fun K _ _ e => @hp.uniformizer K _ _ e
    residue := fun h _ hx hi => @hp.residue _ _ _ h _ hx hi
    localDiff_nonneg := fun K _ _ e => @hp.localDiff_nonneg K _ _ e
    localDiff_le := fun h => @hp.localDiff_le _ _ _ _ _ _ h
    localDiff_eq := fun {_ _ _ _} => hp.localDiff_eq
    localDiff_sup := fun K L _ _ _ e => @hp.localDiff_sup K L _ _ _ e
    localDiff_extension := fun e h _ hd => hp.localDiff_extension e h hd
    localDiff_map := fun K _ g _ e => @hp.localDiff_map K _ g _ e
    localDiff_galois := fun K _ _ _ e => @hp.localDiff_galois K _ _ _ e
    unram_iff := fun {_ _ _} => hp.unram_iff
    rdLog_sup := fun K L _ _ => @hp.rdLog_sup K L _ _
    rdLog_le := fun S c hin hout => hp.rdLog_le S c hin hout
    rdLog_map := fun K _ g => @hp.rdLog_map K _ g
  }

namespace Conjectures.Bsd.ShaAvApproxP257S1Pads

example (p : Nat.Primes) : OAI.NumberTheory.RankCircuits.Cp p = Conjectures.Bsd.ShaAvCoarseV1.Cp p := rfl
example (p : Nat.Primes) : OAI.NumberTheory.ShaFiniteness.Pad p = Conjectures.Bsd.ShaAvCoarseV1.Pad p := rfl
example {p : Nat.Primes} (e : OAI.NumberTheory.ShaFiniteness.Pad p) : OAI.NumberTheory.ShaFiniteness.padQ e = Conjectures.Bsd.ShaAvCoarseV1.padQ e := rfl

theorem nonvacuous_bot :
    ∀ e : Conjectures.Bsd.ShaAvCoarseV1.Pad ⟨2, Nat.prime_two⟩,
      letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
      Conjectures.Bsd.ShaAvCoarseV1.localDiff (⊥ : Conjectures.Bsd.ShaAvCoarseV1.Amb) e = 0 ∧
      Conjectures.Bsd.ShaAvCoarseV1.Unram (⊥ : Conjectures.Bsd.ShaAvCoarseV1.Amb) ⟨2, Nat.prime_two⟩ ∧
      (∃ x : (⊥ : Conjectures.Bsd.ShaAvCoarseV1.Amb), 0 < ‖e x‖ ∧ ‖e x‖ < 1) := by
  intro e
  let _ : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hp : Conjectures.Bsd.ShaAvApproxBaseV1.Pads := Conjectures.Bsd.ShaAvApproxP257S1Pads
  have hb : Conjectures.Bsd.ShaAvCoarseV1.localDiff (⊥ : Conjectures.Bsd.ShaAvCoarseV1.Amb) e = 0 :=
    hp.localDiff_eq.mpr fun _ _ => Conjectures.Bsd.ShaAvApproxP257S1Pads.OAI.NumberTheory.ShaFiniteness.fixes_bot _
  have hu : Conjectures.Bsd.ShaAvCoarseV1.Unram (⊥ : Conjectures.Bsd.ShaAvCoarseV1.Amb) ⟨2, Nat.prime_two⟩ :=
    hp.unram_iff.mpr fun e' => hp.localDiff_eq.mpr fun _ _ => Conjectures.Bsd.ShaAvApproxP257S1Pads.OAI.NumberTheory.ShaFiniteness.fixes_bot _
  obtain ⟨x, hx0, hx1, _⟩ := hp.uniformizer (⊥ : Conjectures.Bsd.ShaAvCoarseV1.Amb) e
  exact ⟨hb, hu, x, hx0, hx1⟩

end Conjectures.Bsd.ShaAvApproxP257S1Pads
