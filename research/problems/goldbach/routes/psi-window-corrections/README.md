# psi-window-corrections

Corrected statements for four merged cut tasks whose frozen premises are unsatisfiable.

## Why

Four accepted proofs on `main` are *vacuously* true: the frozen statement asks for
`∀ x1 ≤ (K-1 : ℝ), (K : ℝ) ≤ x1 → …` (or pairs a `10^19` lower bound with a `10^6`
ceiling), so the hypothesis set is contradictory and every proof of it is sound but
says nothing about Chebyshev's function.

| vacuous task | merged file | unsatisfiable pair |
|---|---|---|
| `L-goldbach-cut-0cc0b4fa0fcad2ad89a97a2c` | `lean/Conjectures/Cuts/Task0cc0b4fa0fcad2ad89a97a2c.lean` | `x1 ≤ 9999999999999999999` and `10^19 ≤ x1` |
| `L-goldbach-cut-64c8b7209825cdbdf6e9e76c` | `lean/Conjectures/Cuts/Task64c8b7209825cdbdf6e9e76c.lean` | `x1 ≤ 99999999999999` and `10^14 ≤ x1` |
| `L-goldbach-cut-476cdad0823b2221d97ae9ce` | `lean/Conjectures/Cuts/Task476cdad0823b2221d97ae9ce.lean` | `10^19 ≤ x1` and `x1 ≤ 1000000` |
| `L-goldbach-cut-58b4e842436a2e7eb8568c57` | `lean/Conjectures/Cuts/Task58b4e842436a2e7eb8568c57.lean` | `x1 ≤ 0` and `1/2 < x1` (and `x1` never occurs below) |

Detection follows `tools/check_nonvacuity.py` from #7275; closure follows the
`claims_closed` mechanism used in #7254 for the three vacuous Ratios tasks.

## What this route adds

Four sibling tasks with the intended, satisfiable statements (two-sided windows, no
vestigial variables, no off-by-one ceilings):

- `L-goldbach-psi-window-19-20-upper-bound` — `ψ(x)` within `8.75e-7·x/log x` of `x` on `[10^19, 10^20]`.
- `L-goldbach-psi-window-14-19-chebyshev` — `x − ψ(x) ≤ 0.94·√x` on `[10^14, 10^19]`.
- `L-goldbach-psi-lower-log-window` — `ψ(x) ≥ x − 8.75e-7·x/log x` for `log x ∈ [750, 1500]`.
- `L-goldbach-chen-window-asymptotic` — the weighted Chen window asymptotic with the vacuous premise removed.

Proofs are not included here: the four statements are the analytic content the original
tasks were meant to carry, and they should be claimed from the desk like any other task.

## Generator guard (suggested, separate PR)

The two `K-1` cases come from emitting a bounded quantifier `∀ x1 ≤ (K-1 : ℝ),` while the
body still assumes `K ≤ x1`. Two cheap guards would have caught all four cases:
reject a definition whose hypothesis intervals have empty intersection (already implemented
by `check_nonvacuity.py`), and reject bounded quantifiers whose binder variable carries a
second bound in the body.
