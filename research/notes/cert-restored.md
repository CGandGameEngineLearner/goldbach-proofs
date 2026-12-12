# Restoring the five vanished Ramanujan-sum certificates

The catalogue registers 168 `L-goldbach-cert-<q>` lemmas of the shape

```
∀ a, Nat.Coprime a q →
  (∑ b ∈ (range q).filter (Nat.Coprime b q), exp (2π·i·a·b/q)) / φ(q) = (moebius q) / φ(q)
```

All 168 are marked proved, and the modules `lean/Conjectures/Goldbach/Cert<q>.lean`
exist for 163 of them. Five are missing from the tree: `q = 18, 49, 64, 121, 125`.
They were registered under the retired `PEqualNP.Outside` namespace, and when the
catalogue dropped that namespace the statements stayed while the sources did not.

`Cert25.lean` already proves Kluyver's identity for an arbitrary modulus in the
`GoldbachCert_25` namespace:

```lean
theorem GoldbachCert_25.kluyver (q a : ℕ) (hq : 0 < q) (ha : Nat.Coprime a q) :
    (∑ b ∈ (range q).filter (fun b => Nat.Coprime b q),
      Complex.exp (((2 * Real.pi * (a : ℝ) * b / q : ℝ) : ℂ) * Complex.I)) =
      (moebius q : ℂ)
```

Every one of the five missing moduli fails to be squarefree, so `moebius q = 0`, and
each missing certificate is a two-step corollary: apply Kluyver, then evaluate the
Möbius function to zero.

`CertRestored.lean` records the five statements verbatim from `research/gaps.json`
together with complete proofs, reusing the existing Kluyver development rather than
repeating root-of-unity computations. It contains no `sorry` and no axioms beyond the
standard three; it imports `Mathlib` and `Conjectures.Goldbach.Cert25` only.

Verification with the pinned toolchain (`leanprover/lean4:v4.36.0`, Mathlib `fc4f59e5`):

```
cd lean && lake build Conjectures.Goldbach.Cert25
cd lean && lake env lean ../research/notes/CertRestored.lean
```

Task definitions:
[cert-18](../problems/goldbach/routes/arc-budget/tasks/L-goldbach-cert-18.json),
[cert-49](../problems/goldbach/routes/arc-budget/tasks/L-goldbach-cert-49.json),
[cert-64](../problems/goldbach/routes/arc-budget/tasks/L-goldbach-cert-64.json),
[cert-121](../problems/goldbach/routes/arc-budget/tasks/L-goldbach-cert-121.json),
[cert-125](../problems/goldbach/routes/arc-budget/tasks/L-goldbach-cert-125.json).
