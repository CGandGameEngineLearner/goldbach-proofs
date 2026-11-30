import Lib.GroupScheme.Tate.UnitCouplingOfPoincare
import Lib.GroupScheme.Tate.LieVariableBridge
import Lib.GroupScheme.Tate.LogDerivativeLink
import Mathlib

/-!
# The least-degree unit statement for the logarithmic derivative of the frame (node H1.G4)

This file is an assembly of three finished theorems:

* `Tate.UnitCouplingOfPoincare.isLeastDegUnit_of_poincare` (A): the unit coupling for the
  function `hy P v` of the Poincaré function `P`, in the scaled marked variables of the factor of
  the conjugate prime, for every exponential `Eg` of `[p]` in these variables;
* `Tate.LieVariableBridge.isLeastDegUnit_all_variables` (B): the passage from the marked
  variables of the factor to all Lie variables of the chart;
* `Tate.LogDerivativeLink.scaled_logDerivative_eq` (C): the logarithmic derivative
  `Lg j = (∂U/∂x_j) / U` of the frame `U`, minus its constant term, is `hy P v` composed with the
  exponential `Xe` of the chart, where `v` is the column `j` of the Jacobian of `Xe`.

## The hypotheses of `isLeastDegUnit_logDerivative`

One chart `ι` of the formal group over a complete ultrametric normed field `K` of
characteristic `0`.

1. All hypotheses of (A) except its exponential `Eg`, with the same names and in the same order:
   the common data (`p`, `h`, `ram`, the multiplication `Sp` by `p`, the uniformiser `π0`); the
   side (X) of the first prime (the endomorphisms `Sεx`, `Sπx`, the root of unity `ζx`, the
   generators `hgen`, the eigenbasis `V`, `W` with the labels `lab` and the eigenvalues `θ`, the
   cotangent presentation `𝒩` of the kernel, the kernel point `ξx`, the marks `d`, the column `k`
   with the label `some s`); the Poincaré function `P` (P) and its two-variable unit `Vu`; the
   tower `y` (T); the pairing (N); the side (Y) of the conjugate prime (the marks `dbar`, the
   endomorphisms `Sεy`, `Sπy`, the root of unity `ζy`, the coordinates `Φ`, `Ψ`, the scales `t`,
   the occupied row `s₀` whose next `dd` rows are unoccupied, the scalar `cj`); the duality (D)
   of the marks and the row of the column `k`.
2. The hypotheses of (B) which are not among those of (A): the exponential `Xe` of the chart,
   the embedding `emb` of the marked coordinates into the Lie variables with the scalars `ev`,
   the linear parts `m` of the marked coordinates, the scales `tL` of the Lie variables and the
   scalar `c'`.
3. The frame in the Lie variables: a series `U` with non-zero constant term, the Poincaré series
   `Kp(x, y) = U(0) · U(x + y) / (U(x) · U(y))`, the logarithmic derivatives `Lg` of `U`, and
   the comparison `P(Xe(x), Xe(y)) = Kp(x, y)`.
4. The direction: a Lie variable `j` such that the column `k` of the eigenbasis `V` is the
   column `j` of the Jacobian of `Xe`.

## Geometric inputs

The following hypotheses are geometric inputs (they are not derived here):

* `hVu`: the two-variable unit `Vu` is integral (a consequence of a cubical frame);
* `hg`: the adjoint comparison, `hy ∘ Sεy − ζy ^ p ^ (s₀ + dd) · hy` is integral;
* `hy`, `hy0`, `hyS`: the tower of points;
* `hN`: the pairing of the two kernel points is not trivial;
* the facts on the exponential `Xe`: `hXp` (`[p] ∘ Xe = Xe ∘ (p · )`), `hXε`
  (`ε ∘ Xe = Xe ∘ diag`) and `hXt` (`Xe(tL · Z)` is integral).

## Result

* `isLeastDegUnit_logDerivative`: the series `Nj = c' · (Lg j − Lg j (0))(tL · Z)` is integral,
  its coefficient at the power `p ^ dd` of the Lie variable `emb (s₀, 0)` has norm one, and every
  other coefficient at an exponent of degree `≤ p ^ dd` has norm below one.
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum Tate.ScaledMulPi Tate.OccupiedRows
  Tate.MarkedCharacterValuation Tate.ParamsJacobian Tate.PartialEvaluation

open Tate.LimitEndomorphism (iter)

namespace Tate.LogDerivativeUnit

/-- **The least-degree unit statement for the logarithmic derivative of the frame** (node
H1.G4). In the situation of `Tate.UnitCouplingOfPoincare.isLeastDegUnit_of_poincare` (both
primes on one chart, the Poincaré function `P` with integral two-variable unit `Vu`, the tower
`y`, the non-trivial pairing, the adjoint comparison `hg`), let `Xe` be the exponential of the
chart as in `Tate.LieVariableBridge.isLeastDegUnit_all_variables` (it turns `Sp` into the
multiplication by `p` and `Sεy` into the rescaling by `ev`, and `Xe(tL · Z)` is integral), let
`U` be a frame in the Lie variables with the Poincaré series `Kp` and the logarithmic
derivatives `Lg`, with `P(Xe(x), Xe(y)) = Kp(x, y)`, and let `j` be a Lie variable such that the
column `k` of the eigenbasis `V` is the column `j` of the Jacobian of `Xe`. Then the series
`Nj = c' · (Lg j − Lg j (0))(tL · Z)` is integral, its coefficient at the power `p ^ dd` of the
Lie variable `emb (s₀, 0)` has norm one, and every other coefficient at an exponent of degree
`≤ p ^ dd` has norm below one. -/
theorem isLeastDegUnit_logDerivative {p h ram : ℕ} {d dbar : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]
    (hh : 0 < h) (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- the multiplication by `p`, common to both primes
    {Sp : ι → MvPowerSeries ι K}
    (hSp : ∀ i a, ‖coeff a (Sp i)‖ ≤ 1) (hSp0 : ∀ i, constantCoeff (Sp i) = 0)
    (hSplin : ∀ i j, coeff (Finsupp.single j 1) (Sp i) = if j = i then (p : K) else 0)
    -- (X) the endomorphisms of the first prime
    {Sεx Sπx : ι → MvPowerSeries ι K}
    (hSεx : ∀ i a, ‖coeff a (Sεx i)‖ ≤ 1) (hSεx0 : ∀ i, constantCoeff (Sεx i) = 0)
    (hSπx : ∀ i a, ‖coeff a (Sπx i)‖ ≤ 1) (hSπx0 : ∀ i, constantCoeff (Sπx i) = 0)
    (hεqx : iter Sεx (p ^ h) = Sεx)
    (hπεx : ∀ i, (Sπx i).subst Sεx = (Sεx i).subst Sπx)
    (hpεx : ∀ i, (Sp i).subst Sεx = (Sεx i).subst Sp)
    (hpπx : ∀ i, (Sp i).subst Sπx = (Sπx i).subst Sp)
    {ζx : K} (hζx : IsPrimitiveRoot ζx (p ^ h - 1))
    -- (X) the generators, homogeneous for the limit endomorphism
    {hgen : Fin h → MvPowerSeries ι K} (hgen1 : ∀ s a, ‖coeff a (hgen s)‖ ≤ 1)
    (hgen0 : ∀ s, constantCoeff (hgen s) = 0)
    (hhom : ∀ s : Fin h, (hgen s).subst Sεx = C (ζx ^ p ^ (s : ℕ)) * hgen s)
    -- (X) the eigenbasis of the tangent space
    {κ : Type*} [Fintype κ] [DecidableEq κ] {V : Matrix ι κ K} {W : Matrix κ ι K}
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)} {θ : κ → K}
    (hεV : jac Sεx * V =
      V * Matrix.diagonal (EigenbasisFacts.eig ζx (fun s : Fin h ↦ p ^ (s : ℕ)) lab))
    (hπV : jac Sπx * V = V * Matrix.diagonal θ)
    (hcard : ∀ s : Fin h, (Finset.univ.filter fun k ↦ lab k = some s).card = d s)
    (hθ : ∀ k, lab k ≠ none → ‖θ k‖ = ‖π0‖)
    -- (X) the cotangent presentation of the kernel
    {𝒩 : Set (Matrix ι ι K)}
    (hK1 : ∀ ℓ : ι → K, (∀ z, ‖ℓ z‖ ≤ 1) → ∃ c : Fin h → K, (∀ s, ‖c s‖ ≤ 1) ∧
      ∃ (m : ℕ) (n : Fin m → Matrix ι ι K) (ℓs : Fin m → ι → K), (∀ j, n j ∈ 𝒩) ∧
        (∀ j z, ‖ℓs j z‖ ≤ 1) ∧ ℓ = ∑ s, c s • grad (hgen s) + ∑ j, ℓs j ᵥ* n j)
    (hK2 : ∀ n ∈ 𝒩, ∀ s : Fin h, ∃ B : Matrix ι ι K, (∀ i j, ‖B i j‖ ≤ 1) ∧
      n * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) =
        B * CyclicBasis.proj (jac Sεx) ζx (p ^ h) (p ^ (s : ℕ)) * jac Sπx)
    -- (X) the kernel point of the first prime
    {ξx : ι → K} (hξx : ∀ z, ‖ξx z‖ < 1) (hξxπ : ∀ i, eval ξx (Sπx i) = 0)
    (hξxε : ∀ i, eval ξx (iter Sεx (p ^ h - 1) i) = ξx i)
    (hxs : ∀ s : Fin h, 0 < d s → ‖eval ξx (hgen s)‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost d ram) (s : ℕ) : ℚ) : ℝ)))
    (hξxp : ∀ i, eval ξx (Sp i) = 0)
    -- (X) the column of the eigenbasis
    (k : κ) (s : Fin h) (hk : lab k = some s) (hVk : ∀ z, ‖V z k‖ ≤ 1)
    (hgk : ‖∑ z, coeff (Finsupp.single z 1) (hgen s) * V z k‖ = 1)
    -- (P) the Poincaré function and its two-variable unit
    {P Vu : MvPowerSeries (ι ⊕ ι) K} (hPsym : swap P = P)
    (hP0 : ∀ a : ι →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0)
    (hVP : Vu * P ^ p =
      P.subst (Sum.elim (fun x ↦ X (Sum.inl x)) fun y ↦ rename Sum.inr (Sp y)))
    (hVu : ∀ e, ‖coeff e Vu‖ ≤ 1)
    -- (T) the tower of points
    {y : ℕ → ι → K} (hy : ∀ m z, ‖y m z‖ < 1) (hy0 : y 0 = 0)
    (hyS : ∀ m i, eval (y (m + 1)) (Sp i) = y m i)
    -- (N) the pairing of the two kernel points is not trivial
    (hN : eval (Sum.elim ξx (y 1)) Vu ≠ eval (Sum.elim (y 1) ξx) Vu)
    -- (Y) the endomorphisms of the conjugate prime
    {Sεy Sπy : ι → MvPowerSeries ι K} (hSεy0 : ∀ i, constantCoeff (Sεy i) = 0)
    (hSπy : ∀ i a, ‖coeff a (Sπy i)‖ ≤ 1) (hSπy0 : ∀ i, constantCoeff (Sπy i) = 0)
    (hπεy : ∀ i, (Sπy i).subst Sεy = (Sεy i).subst Sπy)
    (hpεy : ∀ i, (Sp i).subst Sεy = (Sεy i).subst Sp)
    (hpπy : ∀ i, (Sp i).subst Sπy = (Sπy i).subst Sp)
    {ζy : K} (hζy : IsPrimitiveRoot ζy (p ^ h - 1))
    -- (Y) the coordinates
    {Φ : Coord h dbar ⊕ τ' → MvPowerSeries ι K}
    {Ψ : ι → MvPowerSeries (Coord h dbar ⊕ τ') K}
    (hΦ : ∀ z a, ‖coeff a (Φ z)‖ ≤ 1) (hΦ0 : ∀ z, constantCoeff (Φ z) = 0)
    (hΨ : ∀ j a, ‖coeff a (Ψ j)‖ ≤ 1) (hΨ0 : ∀ j, constantCoeff (Ψ j) = 0)
    (hΦΨ : ∀ z, (Φ z).subst Ψ = X z) (hΨΦ : ∀ j, (Ψ j).subst Φ = X j)
    (hJ : jac Φ * jac Ψ = 1)
    (hE : conj Φ Ψ Sεy =
      diag (Sum.elim (fun x : Coord h dbar ↦ ζy ^ p ^ (x.1 : ℕ)) fun _ ↦ 0))
    (hshiftΦ : ∀ x x' : Coord h dbar, (x'.1 : ℕ) = x.1 → (x'.2 : ℕ) = (x.2 : ℕ) + 1 →
      conj Φ Ψ Sπy (Sum.inl x) = X (Sum.inl x'))
    (hjrow : ∀ x x' : Coord h dbar, (x.2 : ℕ) + 1 = dbar x.1 → (x'.1 : ℕ) = x.1 →
      ‖(jac Φ * jac Sπy * jac Ψ) (Sum.inl x) (Sum.inl x')‖ ≤ ‖π0‖ ^ (dbar x.1 - (x'.2 : ℕ)))
    (hjrow0 : ∀ x x' : Coord h dbar, (x.2 : ℕ) + 1 = dbar x.1 → (x'.1 : ℕ) = x.1 →
      (x'.2 : ℕ) = 0 →
      ‖(jac Φ * jac Sπy * jac Ψ) (Sum.inl x) (Sum.inl x')‖ = ‖π0‖ ^ (dbar x.1 - (x'.2 : ℕ)))
    -- (Y) the kernel point `y 1` of the conjugate prime
    (hyπ : ∀ i, eval (y 1) (Sπy i) = 0)
    (hinr : ∀ w, eval (y 1) (Φ (Sum.inr w)) = 0)
    (hynorm : ∀ x : Coord h dbar, (x.2 : ℕ) = 0 → ‖eval (y 1) (Φ (Sum.inl x))‖ =
      (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) (x.1 : ℕ) : ℚ) : ℝ)))
    (hyzero : ∀ x : Coord h dbar, (x.2 : ℕ) ≠ 0 → eval (y 1) (Φ (Sum.inl x)) = 0)
    -- (Y) the scales
    {t : ℕ → K} (ht : ∀ s < h, 0 < dbar s →
      ‖t s‖ = (p : ℝ) ^ (-((New.CarryWeight.radius p h (rowCost dbar ram) s : ℚ) : ℝ)))
    -- (Y) the target
    {s₀ : Occ h dbar} {dd : ℕ} (hdd : 1 ≤ dd)
    (hfree : ∀ n, 1 ≤ n → n ≤ dd → dbar (((s₀.1 : ℕ) + n) % h) = 0)
    {cj : K} (hcj : ‖cj‖ * ‖lam t π0 (top s₀)‖ ^ p ^ dd = 1) (hcjp : ‖cj * (p : K)‖ < 1)
    -- (Y) the adjoint comparison
    (hg : ∀ a, ‖coeff a ((PoincareDefect.hy P fun z ↦ V z k).subst Sεy -
      C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * PoincareDefect.hy P fun z ↦ V z k)‖ ≤ 1)
    -- (D) the duality of the marks and the row of the column
    (hdual : ∀ r < h, d r + dbar r = ram) (hrow : (s : ℕ) = ((s₀.1 : ℕ) + dd) % h)
    -- the exponential of the chart
    {Xe : ι → MvPowerSeries ι K} (hXe0 : ∀ i, constantCoeff (Xe i) = 0)
    (hXp : ∀ i, (Sp i).subst Xe = rescale (fun _ : ι ↦ (p : K)) (Xe i))
    {emb : Coord h dbar → ι} (hemb : Function.Injective emb) {ev : ι → K}
    (hev1 : ∀ x, ev (emb x) = ζy ^ p ^ (x.1 : ℕ))
    (hev0 : ∀ i, i ∉ Set.range emb → ev i = 0)
    (hXε : ∀ i, (Sεy i).subst Xe = rescale ev (Xe i))
    -- the linear parts of the marked coordinates
    {m : Coord h dbar → K} (hm : ∀ x, ‖m x‖ = 1)
    (hlinM : ∀ x i, coeff (Finsupp.single i 1) ((Φ (Sum.inl x)).subst Xe) =
      if i = emb x then m x else 0)
    -- the scales of the Lie variables
    {tL : ι → K} (htlam : ∀ x, ‖tL (emb x)‖ = ‖lam t π0 x‖)
    (hXt : ∀ i a, ‖coeff a (rescale tL (Xe i))‖ ≤ 1)
    {c' : K} (hc' : ‖c'‖ = ‖cj * (p : K)‖)
    -- the frame in the Lie variables
    {U : MvPowerSeries ι K} (hU : constantCoeff U ≠ 0) {Kp : MvPowerSeries (ι ⊕ ι) K}
    (hK : Kp * (rename Sum.inl U * rename Sum.inr U) =
      C (constantCoeff U) * U.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ)))
    {Lg : ι → MvPowerSeries ι K} (hLg : ∀ j, Lg j * U = pderiv j U)
    (hPK : P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ rename Sum.inr (Xe y)) =
      Kp)
    -- the direction
    (j : ι) (hcol : ∀ i, V i k = jac Xe i j) :
    (∀ a, ‖coeff a (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ ≤ 1) ∧
      ‖coeff (Finsupp.single (emb (top s₀)) (p ^ dd))
        (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ = 1 ∧
      ∀ β : ι →₀ ℕ, β.degree ≤ (Finsupp.single (emb (top s₀)) (p ^ dd)).degree →
        β ≠ Finsupp.single (emb (top s₀)) (p ^ dd) →
        ‖coeff β (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ < 1 := by
  have hV : (fun z ↦ V z k) = fun i ↦ jac Xe i j := funext hcol
  have hζn : ‖ζy‖ = 1 := DefectWeight.norm_eq_one_of_isPrimitiveRoot hζy
    (Nat.sub_pos_of_lt (Nat.one_lt_pow hh.ne' hp.out.one_lt)).ne'
  rw [LogDerivativeLink.scaled_logDerivative_eq hU hK hLg hXe0 hPK tL c' j, ← hV]
  exact LieVariableBridge.isLeastDegUnit_all_variables
    (lam_ne_zero hp.out.two_le hπ ht) hSp0 hSεy0 hΦ0 hΨ0 hΨΦ hζn hE hXe0 hXp hemb hev1 hev0 hXε
    hm hlinM htlam hXt hg hc' hcjp fun Eg hEg0 hEg1 hEgfe ↦ by
      obtain ⟨h1, h2, h3, -⟩ := UnitCouplingOfPoincare.isLeastDegUnit_of_poincare hh hram hpK
        hϖ hπ hSp hSp0 hSplin hSεx hSεx0 hSπx hSπx0 hεqx hπεx hpεx hpπx hζx hgen1 hgen0 hhom hVW
        hWV hεV hπV hcard hθ hK1 hK2 hξx hξxπ hξxε hxs hξxp k s hk hVk hgk hPsym hP0 hVP hVu hy
        hy0 hyS hN hSεy0 hSπy hSπy0 hπεy hpεy hpπy hζy hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ hE hshiftΦ hjrow
        hjrow0 hyπ hinr hynorm hyzero ht hdd hfree hcj hcjp hg hEg0 hEg1 hEgfe hdual hrow
      exact ⟨h1, h2, h3⟩

end Tate.LogDerivativeUnit
