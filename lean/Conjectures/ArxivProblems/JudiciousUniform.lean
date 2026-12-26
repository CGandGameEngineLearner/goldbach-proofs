import Mathlib
import Conjectures.ArxivProblems.JudiciousUniform.Color

/-!
The Bollobás–Thomason partition bound in the formulation of Lin and
Zeng, Judicious r-partitions of r-uniform hypergraphs, arXiv:2611.13660.

For a fixed edge use its r vertices as marks. Each mark asks for a set
of outside vertices that together with the mark would meet the threshold.
If no disjoint witnesses exist, the sum of mean waiting times is at
least one. This uses the first-item recurrence for one request and the
last-item recurrence for all the others (Choice).

We normalize the waiting times to get fixed weights for this edge.
A weighted geometric mean bounds its initial cost by (r-1)/(2r-1)
(Start). Each still unsatisfied request pays for at most one unit of
relative increase over all possible next outside vertices (Product).
Processing that mark would meet the edge and erase its cost (Change).
Choose successive vertices keeping the total cost nonincreasing while
the accepted set remains below threshold. At the end the total cost is
the number of missed edges, contradicting the threshold (Greedy).
-/

theorem Conjectures.ArxivProblems.JudiciousUniform : (by
  classical
  exact
    ∀ (V : Type) [Fintype V] [DecidableEq V], ∀ r : ℕ, 2 ≤ r → ∀ E : Finset (Finset V), (∀ e ∈ E, e.card = r) →
    ∃ f : V → Fin r, ∀ i : Fin r, (r : ℝ) / (2*r-1) * E.card ≤ (E.filter fun e => ∃ v ∈ e, f v = i).card) := by
  classical
  intro V _ _ r hr E hE
  exact UniformPartition.uniform (by omega : 1 ≤ r) hE
