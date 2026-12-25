import Mathlib
import Conjectures.Erdos.Oai14Beal.CyclicPart02
import Conjectures.Erdos.Oai14Beal.CyclicPart03
import Conjectures.Erdos.Oai14Beal.SpectralBoundPart01
import Conjectures.Oeis.A000142.Bound
import Conjectures.Oeis.A000142.Small

/- SPDX-License-Identifier: Apache-2.0
Triangular factorials, including the index zero.
The reduction uses the degree-six height bound of OpenAI/math and adapts
Florent Tariolle's Brocard-Ramanujan argument to a different product.
The small range uses a separate exact modular certificate.
See also Kika Zen-U Hotta, hexagon:2612.02559v1, Theorem 1.4. -/

open OAI.NumberTheory.Beal OAI.NumberTheory.Beal.Cyclic

theorem Conjectures.Oeis.A000142 : (∀ n m : ℕ, 2 * Nat.factorial n = m * (m + 1) →
  Nat.factorial n = 1 ∨ Nat.factorial n = 6 ∨ Nat.factorial n = 120) := by
  intro n m he
  have hg : Global Shape.Local := global_of_spectral @Spectral.inequality localBridge
  exact TriProof.small (TriProof.bound_of_height hg he) he
