import Mathlib
import Conjectures.Bsd.ClosureLowerWaveCV1
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.BuilderDisplay
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.BuilderBarr
import Conjectures.Cuts.Refute08a0f9afe3b6adef41a6965d.BuilderModelRaw

/-!
SPDX-License-Identifier: Apache-2.0
Ported from github.com/openai/math commit 25d68c071b4859f800ddbe07a3d51f37830104d2
Source file: OAI/NumberTheory/BSD/RADCOM/Cat/Builder/Simulation.lean
-/

/-!
# Simulating seeds

This short bridge combines the Barr representation and raw
sheet construction. For mixed universes (e.g. `Hom` in `Type`),
one can combine the two directly as in this proof.

-/

public section
noncomputable section

namespace Conjectures.Bsd.SeedC03.Builder

namespace Seed
variable {O : Type 1} {Hom : O → O → Type 1} [∀ A B, AddCommGroup (Hom A B)]
  {P : Preadd O Hom} {Cut : O → Type 1}
  [∀ A, Lattice (Cut A)] [∀ A, BoundedOrder (Cut A)]
  {s : Seed P Cut}

/-- A seed with weak pullbacks and a zero object has a sheet simulation. -/
theorem WeakPB.exists_simulation (pb : s.WeakPB)
    (Z : O) (hz : (⊤ : Cut Z) = ⊥) :
    ∃ (C : Sheet) (F : s.Display C),
      F.Simulation ∧ F.obj Z = 0 ∧ F.Intersection := by
  obtain ⟨m,h⟩ := pb.exists_model
  exact ⟨_, _, m.simulation Z hz, m.display_zero Z hz, m.intersection Z hz h⟩

end Seed

end Conjectures.Bsd.SeedC03.Builder
