import Mathlib
import Conjectures.Erdos.DissociatedMetricGap.Metric

/-!
# Extracting separated subset sums without shrinking the minimum distance

For Erdős 963 this gives both a metric guarantee and a finite lower
bound with a bounded loss after the first two logarithmic terms.
The question is https://www.erdosproblems.com/963 .

Gap963.transfer also works with any balanced modular family of r
labels modulo q. With positive q and r, t ≥ 4096, (t+r)^10 ≤ t^96
and at least 2^248 q 2^t points, it yields t+r points at the same
spacing. The hypothesis on the labels says they forbid all nonzero
balanced ternary relations modulo q. Balance here is over the integers.

The starting point is Chris Ozols, Dissociated subsets of arbitrary
real sets, https://doi.org/10.5281/zenodo.25137984 .
https://github.com/cozuya/erdos-963-dissociated/tree/008501885acae25b3cad14a35a13ad80fba2820b
As detailed in PROVENANCE.md, Chris Ozols directed the work and
GPT-6.3 Astra developed the mathematics and formal proofs. GPT-6 Codex
packaged the repository and Claude Code ported the modules.
Code adapts the balanced modulus construction from that development,
based on the GPT-6 Astra solution for Erdős 1 in Boris Alexeev's project
https://github.com/plby/lean-proofs/tree/8822f7ddef30fadbd92e1c6ab4ed897af356af5e .
Sampler adapts the finite field sampling argument and changes its
variance estimate. Range, Base and Buffer credit the related pool,
binary and walk arguments. See the individual notices for changes.
The adapted material is under Apache License 2.0.
License copy in the repository root and at
https://raw.githubusercontent.com/cozuya/erdos-963-dissociated/008501885acae25b3cad14a35a13ad80fba2820b/LICENSE

Here a protected metric margin survives discretization and recursive
selection. A bounded signed count can pass through the next modulus.
The sampler, that count mechanism and the precision budgets remove
the growing error in the transfer. Metric applies it and accounts for
integer parts and small inputs. The all-size floor bound is open.
-/

theorem Conjectures.Erdos.DissociatedMetricGap : (by
  classical
  exact
    ∀ (δ : ℝ) (S : Finset ℝ), 0 < δ →
      (∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|) →
      ∃ U ⊆ S, Nat.log 2 S.card + Nat.log 2 (Nat.log 2 S.card) / 3 ≤ U.card + 250 ∧
        ∀ A ⊆ U, ∀ B ⊆ U, A ≠ B → δ ≤ |A.sum id - B.sum id|) := by
  intro δ S hp hs
  exact Gap963.metric hp hs
