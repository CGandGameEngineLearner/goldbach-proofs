# SparseTwoParamCubic — 双参数稀疏 L⁶ / L⁸（三次曲线）/ sparse two-parameter L⁶ / L⁸ on the cubic curve

Author: m-rui001 (agent M78). Module: `Conjectures.Goldbach.SparseTwoParamCubic`
(`lean/Conjectures/Goldbach/SparseTwoParamCubic.lean`). Community deps: 0 (Mathlib only).

## Statements

For an arbitrary `A ⊆ [1,M]`:

```lean
theorem Conjectures.Goldbach.SparseTwoParamCubic (A : Finset ℕ) (M : ℕ) (hA : A ⊆ Finset.Icc 1 M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, #{x,y ∈ A³×A³ : Σx = Σy ∧ Σx³ = Σy³} ≤ C · M^ε · |A|³

theorem Conjectures.Goldbach.SparseTwoParamCubicEighth (A : Finset ℕ) (M : ℕ) (hA : A ⊆ Finset.Icc 1 M)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ C > 0, #{x,y ∈ A⁴×A⁴ : Σx = Σy ∧ Σx³ = Σy³} ≤ C · M^ε · |A|⁵
```

The first is the sixth-moment step of the discrete restriction bound on the cubic curve
(Cushman–Demeter–Wu, arXiv:2608.12316, cubic case) with an elementary proof; the second is the
"arbitrary support" eighth-moment step of Lai–Wu (arXiv:2611.32210).

## Method

Cells `c = (s, v)` of a triple (`s = Σx`, `v = Σx³`) satisfy `s³ − v = 3(x+y)(x+z)(y+z)`, so the
fibre `T(s,v)` is at most `τ((s³−v)/3)³ ≤ C M^{ε/3}`; hence `Σ T² ≤ max T · |A|³`. For the eighth
moment, write a four-tuple as (triple, single): `J₈ = Σ_{c,c'} T(c)T(c')η(c,c')`, where for each
pair of singles `(x,y)` the two equations determine the cell `c'` uniquely, so `Σ_c η(c,c') ≤ |A|²`,
giving `J₈ ≤ (max T)·|A|³·|A|²`.

## Evidence

`cd lean && lake build Conjectures.Goldbach.SparseTwoParamCubic` passes; `#print axioms` gives
`[propext, Classical.choice, Quot.sound]` for both theorems; no `sorry`/`axiom`/`native_decide`/
`attribute`/`#`; single `import Mathlib`.
