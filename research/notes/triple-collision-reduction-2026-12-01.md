# Collision tasks: an exact reduction to a sharp sixth-moment bound, and two dead ends

**Status.** Research note, not a proof submission. It records (a) one new *exact algebraic
decomposition*, (b) two machine-checked consequences of it, (c) the honest ceiling of the
currently available tools, and (d) two routes that are *provably* dead, so that other
contributors do not spend time on them. The numerical figures below come from exhaustive
enumeration scripts run locally; the Lean code in section 8 was compiled with the pinned
toolchain (Lean 4.36.0, Mathlib `fc4f59e5`) and `lake env lean` exits 0.

Scope: the `exceptions` track's polynomial-collision family, in particular

```
L-goldbach-cut-c0f2cc84221fc539443c813e   (1095)
L-goldbach-cut-6d144aee7efb40f09b48b213   ( 989)
L-goldbach-cut-70ad4bb0ba5d935d28a8b871   ( 918)
L-goldbach-cut-a19cce8d83d1a549e6787858   ( 881)
```

## 1. What the frozen statements ask

For `P ∈ ℤ[X]` with `deg P = d`, `A ⊆ {1,…,N}`, put

```
cnt_k = # { (x,y) ∈ (A^k)² : Σ_{i<k} P(x_i) = Σ_{i<k} P(y_i) }
```

(so `cnt_k = ∫₀¹ |S_P(t)|^{2k} dt` with `S_P(t) = Σ_{a∈A} e(P(a)t)`). The tasks ask, with the
permutation classes removed and `κ = 4` if `d = 3` else `κ = 3`:

```
cnt_3^{nontrivial}  ≤  C(ε,P) · N^ε · |A|^3        for every ε ∈ (0,1],
```

up to the usual restrictions on the exponent range (`ε ≤ 1/2`, or `N^ε < |A|^2`, depending on
the node).

## 2. Already verified in `main`

Two reductions are available as verified modules and are the right starting point:

| module | content |
|---|---|
| `Conjectures.Cuts.Taskf7c18a37…` | **pair** collisions, **every** degree `≥ 2`: `cnt_2 ≤ C·M^ε·|A|^2`. |
| `Conjectures.Cuts.Taskc1374e5a…` | cubic case, and two lemmas that hold for an **arbitrary** `v : ℕ → ℤ`: `CubicTripleCount.shift_le` (`# {f(a) = f(b)+h} ≤ # {f(a) = f(b)}`, AM–GM on fibres) and `CubicTripleCount.triple_le` (`cnt_3 ≤ |A|^2 · cnt_2`). |
| `Conjectures.Cuts.Taskdda5bdac…` | `cnt_4 ≤ C·M^ε·|A|^4`, but **only for `ε > 1`** (`eighth_le` carries an explicit factor `M`). |
| `Conjectures.Cuts.Task03400ed3…` | sixth-moment interpolation: `cnt_3 ≤ (l/2)·cnt_2 + (1/(2l))·cnt_4`; `cnt_2 ≤ C·M^η·|A|^2` for every `η>0`; `cnt_3 ≤ C·M^ε·|A|^3` for `ε > 1/2`. |

Two immediate consequences, both worth stating because they cover whole ranges:

* `triple_le` + the pair bound give `cnt_3 ≤ C·M^ε·|A|^4` for **every** degree `≥ 2`
  (the `deg = 3` hypothesis in `Taskc1374e5a` is not used by its own proof);
* the interpolation route gives `cnt_3 ≤ C·M^{1/2+η}·|A|^3`.

So the whole family is settled for `|A| ≤ N^ε` (first bullet) and for `ε ≥ 1/2` (second
bullet). **`ε = 1/2` is the exact boundary of the current toolkit.**

## 3. New: an exact decomposition of `cnt_3`

Let `n(c) = # { (x,y) ∈ A² : P(x) − P(y) = c }`. Since `Σ_{i<3} c_i = 0` for any collision,
the number of vanishing `c_i` is `0`, `1` or `3` (never `2`), and the three cases give the
integer identity

```
cnt_3  =  n(0)³  +  3·n(0)·( cnt_2 − n(0)² )  +  T ,
                                              where
T = Σ_{ c_1+c_2+c_3 = 0,  c_i ≠ 0 }  n(c_1)·n(c_2)·n(c_3) .
```

The first two terms are free:

* `n(0) ≤ d·|A|` (a polynomial of degree `d` has at most `d` preimages of a value), hence
  `n(0)³ ≤ d³|A|³`;
* `3·n(0)·cnt_2 ≤ 3d·|A| · C·M^ε·|A|^2` by the verified pair bound.

Hence, for **every** degree,

```
cnt_3 ≤ C·M^ε·|A|³      ⟺      T ≤ C·M^ε·|A|³ ,
```

i.e. the whole family is *equivalent* to a bound on the "all-differences-nonzero" part, which
is exactly the part that the existing `deg ≥ 4` verified modules do not cover
(`Task733b3154` covers the degenerate configurations, `Task23635a7c` + `Taskea38cc1f` the
configurations exhibiting one of the five "coincidence" relations).

**Second reduction.** `P(x) − P(y) = (x−y)·Q(x,y)` with `Q ∈ ℤ[x,y]`, so `(x−y) ∣ P(x)−P(y)`;
for fixed `h = x−y ≠ 0` the equation `Q(y+h,y) = c/h` is a polynomial equation of degree
`d−1` in `y`. Hence, for `c ≠ 0`,

```
n(c) ≤ 2(d−1)·τ(|c|) ,
```

and therefore (each triple of values contributes a product of exactly three weights)
`T ≤ ‖n_{≠0}‖_∞³ · Z`, and with `‖n_{≠0}‖_∞ ≤ C_δ·M^{dδ}` (divisor bound, `δ = ε/(3d)`) this is
`T ≤ C_ε·M^ε·Z`. Here

```
Z = # { (c_1,c_2,c_3) ∈ (D∖{0})³ : c_1 + c_2 + c_3 = 0 },     D = P(A) − P(A) .
```

So the sharp form of the whole cluster is the additive statement

```
Z  ≤  C · M^ε · |A|³              (D = P(A) − P(A),  deg P ≥ 4),
```

equivalently `∫₀¹ |S_P|⁶ dt ≲ |A|³`.

## 4. What the truth is

`A = {1,…,N}`, `P = X^d`, exhaustive enumeration; the table shows `T/N³`:

| N | 25 | 50 | 80 | 120 | 160 | 200 |
|---|---|---|---|---|---|---|
| **d = 4** | 1.923 | 2.056 | 2.071 | 2.074 | 2.072 | **2.068** |
| **d = 5** | 1.766 | 1.882 | 1.926 | 1.951 | 1.963 | **1.970** |
| d = 3 | 2.534 | 2.995 | 3.291 | 3.473 | 3.559 | 3.636 (still rising) |

For `d ≥ 4` the ratio converges to a **constant** (`≈ 2.07` for `d = 4`, `≈ 1.97` for `d = 5`),
with no logarithmic factor at all. The three terms of the decomposition of section 3 share the
total in the ratio `1 : 3 : 2.07` in the same normalisation — measured at `N = 200`:
`n(0)³/N³ = 1.0000`, `3·n(0)·(cnt_2 − n(0)²)/N³ = 2.9856` (because `cnt_2 → 2N²`), `T/N³ = 2.0678` —
so that `∫₀¹|S_P|⁶ = cnt_3 ≈ 6.05|A|³` for `d = 4` and `≈ 5.96|A|³` for `d = 5`.
For `d = 3` the ratio still grows (`T/N³` = 2.53 at `N = 25`, 3.64 at `N = 200`), like a power of
`log |A|`. The requested bound `C·M^ε·|A|³` is therefore **sharp** — it leaves only the `M^ε`
slack, no room for lossy estimates.

Adversarial polynomials (`A = {1,…,N}`, non-trivial part over `N³`): `X⁴` ≈ 0.16,
`(X²+1)² = X⁴+2X²+1` ≈ 0.35, `(X²+2)²` ≈ 0.43, `X⁵` ≡ 0. Composing with a quadratic raises
the constant but keeps the order `|A|³`. No counterexample was found, so the statements are
very likely *true*; the difficulty is entirely on the proof side.

## 5. Where the current tools stop

* Interpolation of `∫|S|⁶` between Hua's bounds `∫|S|⁴ ≪ N^{2+ε}` and `∫|S|^8 ≪ N^{5+ε}`
  gives `N^{3.5+ε}`, i.e. `N^{1/2}` short of the sharp `N^{3+ε}`.
* The circle method is out of reach here: `s = 3` summands of degree `k = 4` is far below any
  regime where the method produces an asymptotic (`s ≥ 2^k+1` type constraints), and the
  statements quantify over *arbitrary* `A ⊆ {1,…,N}` and *arbitrary* `P`, not over intervals
  and monomials.
* The closest published frontier appears to be Hooley, *On hypothesis K for biquadrates*
  (Proc. Indian Acad. Sci. 109 (1999) 333–343), which gives `O(n^{1/2}(\log\log n)^8/\log n)`
  for sums of **four** biquadrates; three summands are further out.

Conclusion recorded for the desk: the `ε < 1/2` half of this family is a research-level sharp
estimate, not a formalisation gap.

## 6. Dead end 1: the fourth moment (provably useless for one-signed weights)

Several sibling tasks (`minor-truncation` track, the "masked long-prime band" nodes) present a
Dirichlet polynomial `S_w(t) = Σ_k w(k) e(kt)` whose coefficients are **all of one sign** —
for that mask `w(k) ∈ {0, −log p}`. Then `A(h) := Σ_k w(k) w(k+h) ≥ 0` for every `h`, and

```
M_4 = ∫₀¹ |S_w|⁴ = Σ_h A(h)²  ≥  (Σ_h A(h))² / (2n+1)  =  ‖w‖₁⁴ / (2n+1).
```

With `‖w‖₁ ≳ n` this gives `M_4 = Ω(n³)`, so no fourth-moment estimate of the shape
`K·n²·(log n)^b` can hold; measured values of `M₄ ÷ (‖w‖₁⁴/(2n+1))` are `1.65, 1.59, 1.54,
1.50, 1.48` for `n = 500 … 8000`, i.e. `M₄` sits within a factor `1.5` of the trivial ceiling.
Papers' fourth-moment routes need genuine cancellation, which one-signed coefficients cannot
supply.

## 7. Dead end 2: hoping the coincidence configurations exhaust the count

Splitting the non-trivial collisions of `A = {1,…,N}`, `P = X^4`, by the five coincidence
relations used in `Task23635a7c` (`a+b = c+e`, `a²+b² = c²+e²`, `ab = ce`,
`(a−b)² = (c−e)²`, `P(a)+P(b) = P(c)+P(e)`), a large fraction has **no** coincidence.
Counts (no-coincidence / with-coincidence):
`5292 / 5040` at `N = 40`, `47988 / 26532` at `N = 80`. Requiring in addition that both
triples be injective with disjoint images still leaves `4968` (N = 40) and `19728` (N = 80),
i.e. `≈ 0.09·N³`. So the general-position part cannot be discarded; it is the hard core.

## 8. Machine-checked companion statements

The following file compiles against the pinned toolchain (`lake env lean`, exit 0, no `sorry`,
no extra axioms); the single `set_option maxHeartbeats` line is a resource limit, not a logical
option, and this file is a research-note artifact rather than a submitted task file. Building the three imported verified modules takes one
`lake build Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b:olean
Conjectures.Cuts.Taskc1374e5a144c390fd55782fc:olean
Conjectures.Cuts.Task03400ed3c3aedc6b6eaf1e6b:olean`.

It contains both statements of §2/§3: the unconditional triple-collision bound in arbitrary
degree with `|A|^4` (part a), and the `QuadrupleBound -> |A|^3` reduction that isolates the
remaining gap to a single explicit hypothesis (part b).

```lean
import Mathlib
import Conjectures.Cuts.Task03400ed3c3aedc6b6eaf1e6b
import Conjectures.Cuts.Taskc1374e5a144c390fd55782fc
import Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b

set_option maxHeartbeats 4000000

namespace M2Collision

open Finset
open Task0340Aux (cnt interp fourth)

/-- Pairs of `3`-tuples from `A` with equal sums of polynomial values. -/
def tripleCount (P : Polynomial ℤ) (A : Finset ℕ) : ℕ :=
  (((Fintype.piFinset (fun _ : Fin 3 => A)).product
      (Fintype.piFinset (fun _ : Fin 3 => A))).filter
    (fun z => ∑ i, P.eval ((z.1 i : ℕ) : ℤ) = ∑ i, P.eval ((z.2 i : ℕ) : ℤ))).card

/-- The same pair-collision count in the subtype presentation used by the pair bound. -/
def pairCount (P : Polynomial ℤ) (A : Finset ℕ) : ℕ :=
  ((Finset.univ : Finset ((Fin 2 → ↥A) × (Fin 2 → ↥A))).filter
    (fun z => (∑ i, P.eval (((z.1 i : ↥A) : ℕ) : ℤ)) =
      (∑ i, P.eval (((z.2 i : ↥A) : ℕ) : ℤ)))).card

/-- `cnt₃ ≤ |A|² · cnt₂` — the proved reduction, restated. -/
theorem tripleCount_le_pairCount (P : Polynomial ℤ) (A : Finset ℕ) :
    tripleCount P A ≤ A.card ^ 2 * pairCount P A := by
  have h := CubicTripleCount.triple_le A (fun a => P.eval (a : ℤ))
  simpa only [tripleCount, pairCount] using h

/-- **Triple collision bound, arbitrary degree.** -/
theorem triple_collision_le (P : Polynomial ℤ) (hP : 2 ≤ P.natDegree) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (tripleCount P A : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by
  obtain ⟨C₁, hC₁, hpair⟩ :=
    Conjectures.Cuts.Taskf7c18a375028fb1ff2783f5b P hP ε hε
  refine ⟨C₁, hC₁, ?_⟩
  intro M hM A hA
  have h3 : tripleCount P A ≤ A.card ^ 2 * pairCount P A := tripleCount_le_pairCount P A
  have h2 : (pairCount P A : ℝ) ≤ C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2 := by
    simpa only [pairCount] using hpair M hM A hA
  calc (tripleCount P A : ℝ)
      ≤ (A.card : ℝ) ^ 2 * (pairCount P A : ℝ) := by exact_mod_cast h3
    _ ≤ (A.card : ℝ) ^ 2 * (C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 2) := by
        gcongr
    _ = C₁ * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4 := by ring

/-- The missing input: quadruple-collision bound with an arbitrarily small power loss. -/
def QuadrupleBound : Prop :=
  ∀ (P : Polynomial ℤ), 4 ≤ P.natDegree → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (cnt P A 4 : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 4

/-- **Reduction.** `QuadrupleBound` implies the triple-collision bound with `|A|^3`
in every degree `≥ 4`. -/
theorem triple_le_of_quad (H4 : QuadrupleBound) (P : Polynomial ℤ) (hP : 4 ≤ P.natDegree)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ M : ℕ, 2 ≤ M → ∀ A ⊆ Finset.Icc 1 M,
      (cnt P A 3 : ℝ) ≤ C * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
  obtain ⟨C₂, hC₂, h₂⟩ := fourth P (by omega : 3 ≤ P.natDegree) (ε / 2) (by linarith)
  obtain ⟨C₄, hC₄, h₄⟩ := H4 P hP (ε / 2) (by linarith)
  refine ⟨C₂ / 2 + C₄ / 2, by positivity, ?_⟩
  intro M hM A hA
  have hM0 : (0 : ℝ) < M := by exact_mod_cast (by omega : 0 < M)
  have hM1 : (1 : ℝ) ≤ M := by exact_mod_cast (by omega : 0 < M)
  have hwle : (M : ℝ) ^ (ε / 2) ≤ (M : ℝ) ^ ε :=
    Real.rpow_le_rpow_of_exponent_le hM1 (by linarith)
  have b2 := h₂ M hM A hA
  have b4 := h₄ M hM A hA
  have hC : (0 : ℝ) ≤ C₂ / 2 + C₄ / 2 := by positivity
  have h3 : (0 : ℝ) ≤ (A.card : ℝ) ^ 3 := by positivity
  have hstep : (C₂ / 2 + C₄ / 2) * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 3
      ≤ (C₂ / 2 + C₄ / 2) * (M : ℝ) ^ ε * (A.card : ℝ) ^ 3 := by
    have h := mul_le_mul_of_nonneg_left hwle hC
    nlinarith [h, h3, hC, mul_nonneg hC h3]
  rcases Nat.eq_zero_or_pos A.card with hz | hpos
  · have hk0 : (A.card : ℝ) = 0 := by exact_mod_cast hz
    have i := interp P A 1 (by norm_num : (0 : ℝ) < 1)
    have e2 : (cnt P A 2 : ℝ) ≤ 0 := by
      have h := b2; rw [hk0] at h; simpa using h
    have e4 : (cnt P A 4 : ℝ) ≤ 0 := by
      have h := b4; rw [hk0] at h; simpa using h
    have hzero : (cnt P A 3 : ℝ) ≤ 0 := by
      have hm := i
      nlinarith [hm, e2, e4]
    rw [hk0]
    simpa using hzero
  · have hkp : (0 : ℝ) < (A.card : ℝ) := by exact_mod_cast hpos
    have hk0 : (A.card : ℝ) ≠ 0 := ne_of_gt hkp
    have i := interp P A (A.card : ℝ) hkp
    have ha : (A.card : ℝ) / 2 * (cnt P A 2 : ℝ)
        ≤ C₂ / 2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left b2 (by positivity : (0 : ℝ) ≤ (A.card : ℝ) / 2)
      calc (A.card : ℝ) / 2 * (cnt P A 2 : ℝ)
          ≤ (A.card : ℝ) / 2 * (C₂ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 2) := h1
        _ = C₂ / 2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 3 := by ring
    have hb : 1 / (2 * (A.card : ℝ)) * (cnt P A 4 : ℝ)
        ≤ C₄ / 2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 3 := by
      have h1 := mul_le_mul_of_nonneg_left b4 (by positivity : (0 : ℝ) ≤ 1 / (2 * (A.card : ℝ)))
      calc 1 / (2 * (A.card : ℝ)) * (cnt P A 4 : ℝ)
          ≤ 1 / (2 * (A.card : ℝ)) * (C₄ * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 4) := h1
        _ = C₄ / 2 * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 3 := by
            field_simp
    have hmid : (cnt P A 3 : ℝ)
        ≤ (C₂ / 2 + C₄ / 2) * (M : ℝ) ^ (ε / 2) * (A.card : ℝ) ^ 3 := by
      linarith [i, ha, hb]
    linarith [hmid, hstep]

end M2Collision
```

Two implementation remarks that cost time while writing it: `set_option maxHeartbeats …` has to
be a command (writing `set_option … in` before a definition that carries a docstring is a
syntax error), and annotating the type of a term that mentions `cnt` makes `whnf`/`isDefEq`
run out of heartbeats, so the type has to be inferred.

## 9. What a proof would have to supply

Any of the following would close the family (they are equivalent up to the reductions above):

1. `Z ≤ C·M^ε·|A|³` for `D = P(A) − P(A)`, `deg P ≥ 4` (pure additive statement);
2. `T ≤ C·M^ε·|A|³` — average bound on the number of three-term zero-sum representations;
3. `∫₀¹ |S_P|⁶ ≲ |A|³` for `deg P ≥ 4` and arbitrary `A ⊆ {1,…,N}` — a sharp sixth-moment
   bound, `N^{1/2}` beyond what Hua's lemma gives.

Suggestions for the desk: because these are equivalent, a contributor attacking them should
record which of the three they work with, so that partial progress is transferable.
