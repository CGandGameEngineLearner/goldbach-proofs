import Lib.GroupScheme.Cubical.PoincareSeries
import Lib.GroupScheme.Cubical.QuadraticLaw
import Lib.GroupScheme.Tate.LogDerivativeUnit
import Lib.GroupScheme.Tate.PartialEvaluation
import Mathlib

/-!
# The least-degree unit of the logarithmic derivative of a cubical frame

The least-degree unit of the scaled logarithmic derivative of a cubical frame, in all Lie
variables: the Poincaré function and its two-variable unit are no longer hypotheses; what remains
besides the frame: the adjoint comparison `hg`, the tower, the pairing `hN`, the exponential facts
and the chart packages.

This file is an assembly of two finished theorems:

* `Cubical.CubicalFrame.exists_poincareSeries`: a cubical frame `(θ, Xe)` has a Poincaré series
  `P` in the formal parameters and a two-variable unit `Vu` with coefficients in the ring `R` of
  the frame;
* `Tate.LogDerivativeUnit.isLeastDegUnit_logDerivative`: the least-degree unit statement for the
  logarithmic derivative of a frame `U` whose Poincaré series is `P(Xe(x), Xe(y))`.

## Main definitions and results

* `Tate.LogDerivativeUnitOfCube.IsPoincare`: the five properties of the pair `(P, Vu)` given by
  `Cubical.CubicalFrame.exists_poincareSeries`, with the integrality of `Vu` written with the
  norm. It is a plain conjunction.
* `Tate.LogDerivativeUnitOfCube.isLeastDegUnit_logDerivative_of_cubicalFrame`: the statement of
  `Tate.LogDerivativeUnit.isLeastDegUnit_logDerivative` for the frame `θ` of a cubical frame
  `(θ, Xe)` over the unit ball `R` of `K`. The pairing `hN` and the adjoint comparison `hg` are
  asked for every pair `(P, Vu)` with `IsPoincare`.
-/

open MvPowerSeries Matrix

open Tate.FormalInverse Tate.MarkedParameters Tate.DiagonalCommutant Tate.Evaluation
  Tate.LeadingCoefficient Tate.CarryWeightMinimum Tate.ScaledMulPi Tate.OccupiedRows
  Tate.MarkedCharacterValuation Tate.ParamsJacobian Tate.PartialEvaluation

open Tate.LimitEndomorphism (iter)

namespace Tate.LogDerivativeUnitOfCube

/-- The pair `(P, Vu)` is a Poincaré series, with its two-variable unit, of the frame `θ` in the
formal parameters `Xe`, for the series `Sp` of multiplication by `p`: the five clauses of
`Cubical.CubicalFrame.exists_poincareSeries`, the last one (`Vu` integral) written with the
norm. -/
def IsPoincare {K : Type*} [NormedField K] {ι : Type*} [Finite ι] [DecidableEq ι] (p : ℕ)
    (θ : MvPowerSeries ι K) (Xe Sp : ι → MvPowerSeries ι K) (P Vu : MvPowerSeries (ι ⊕ ι) K) :
    Prop :=
  P.subst (Sum.elim (fun τ ↦ rename Sum.inl (Xe τ)) fun τ ↦ rename Sum.inr (Xe τ)) *
      (rename Sum.inl θ * rename Sum.inr θ) =
    θ.subst (fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ) : MvPowerSeries (ι ⊕ ι) K)) ∧
  rename Sum.swap P = P ∧
  (∀ a : ι →₀ ℕ, coeff (Finsupp.sumElim a 0) P = if a = 0 then 1 else 0) ∧
  Vu * P ^ p = P.subst (Sum.elim (fun τ ↦ X (Sum.inl τ)) fun τ ↦ rename Sum.inr (Sp τ)) ∧
  ∀ e, ‖coeff e Vu‖ ≤ 1

/-- **The least-degree unit statement for the logarithmic derivative of a cubical frame.** Let
`(θ, Xe)` be a cubical frame over the unit ball `R` of `K`, in the situation of
`Tate.LogDerivativeUnit.isLeastDegUnit_logDerivative` without its Poincaré function: both primes
on one chart, the tower `y`, the exponential `Xe` of the chart (it turns `Sp` into the
multiplication by `p` and `Sεy` into the rescaling by `ev`, and `Xe(tL · Z)` is integral), the
logarithmic derivatives `Lg` of `θ`, and a Lie variable `j` such that the column `k` of the
eigenbasis `V` is the column `j` of the Jacobian of `Xe`. Suppose that for every Poincaré series
`P` of the frame with two-variable unit `Vu` (`IsPoincare`) the pairing is not trivial (`hN`) and
the adjoint comparison holds (`hg`). Then the series `Nj = c' · (Lg j − Lg j (0))(tL · Z)` is
integral, its coefficient at the power `p ^ dd` of the Lie variable `emb (s₀, 0)` has norm one,
and every other coefficient at an exponent of degree `≤ p ^ dd` has norm below one. -/
theorem isLeastDegUnit_logDerivative_of_cubicalFrame {p h ram : ℕ} {d dbar : ℕ → ℕ} {K : Type*}
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [CharZero K] [hp : Fact p.Prime]
    (hh : 0 < h) (hram : 0 < ram) (hpK : ‖(p : K)‖ = (p : ℝ)⁻¹)
    {ϖ : K} (hϖ : ϖ ^ (p - 1) = -(p : K))
    {π0 : K} (hπ : ‖π0‖ = (p : ℝ) ^ (-(1 / (ram : ℝ))))
    {ι τ' : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ'] [DecidableEq τ']
    -- the cubical frame over the unit ball
    {R : Subring K} (hR : ∀ a : K, a ∈ R ↔ ‖a‖ ≤ 1)
    {θ : MvPowerSeries ι K} {Xe : ι → MvPowerSeries ι K} (H : Cubical.CubicalFrame R θ Xe)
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
    (hVW : V * W = 1) (hWV : W * V = 1) {lab : κ → Option (Fin h)} {ϑ : κ → K}
    (hεV : jac Sεx * V =
      V * Matrix.diagonal (EigenbasisFacts.eig ζx (fun s : Fin h ↦ p ^ (s : ℕ)) lab))
    (hπV : jac Sπx * V = V * Matrix.diagonal ϑ)
    (hcard : ∀ s : Fin h, (Finset.univ.filter fun k ↦ lab k = some s).card = d s)
    (hθ : ∀ k, lab k ≠ none → ‖ϑ k‖ = ‖π0‖)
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
    -- (T) the tower of points
    {y : ℕ → ι → K} (hy : ∀ m z, ‖y m z‖ < 1) (hy0 : y 0 = 0)
    (hyS : ∀ m i, eval (y (m + 1)) (Sp i) = y m i)
    -- (N) the pairing of the two kernel points is not trivial, for every Poincaré series
    (hN : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      eval (Sum.elim ξx (y 1)) Vu ≠ eval (Sum.elim (y 1) ξx) Vu)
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
    -- (Y) the adjoint comparison, for every Poincaré series
    (hg : ∀ P Vu : MvPowerSeries (ι ⊕ ι) K, IsPoincare p θ Xe Sp P Vu →
      ∀ a, ‖coeff a ((PoincareDefect.hy P fun z ↦ V z k).subst Sεy -
        C (ζy ^ p ^ (((s₀.1 : ℕ) + dd) % h)) * PoincareDefect.hy P fun z ↦ V z k)‖ ≤ 1)
    -- (D) the duality of the marks and the row of the column
    (hdual : ∀ r < h, d r + dbar r = ram) (hrow : (s : ℕ) = ((s₀.1 : ℕ) + dd) % h)
    -- the exponential of the chart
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
    -- the logarithmic derivatives of the frame
    {Lg : ι → MvPowerSeries ι K} (hLg : ∀ j, Lg j * θ = pderiv j θ)
    -- the direction
    (j : ι) (hcol : ∀ i, V i k = jac Xe i j) :
    (∀ a, ‖coeff a (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ ≤ 1) ∧
      ‖coeff (Finsupp.single (emb (top s₀)) (p ^ dd))
        (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ = 1 ∧
      ∀ β : ι →₀ ℕ, β.degree ≤ (Finsupp.single (emb (top s₀)) (p ^ dd)).degree →
        β ≠ Finsupp.single (emb (top s₀)) (p ^ dd) →
        ‖coeff β (C c' * rescale tL (Lg j - C (constantCoeff (Lg j))))‖ < 1 := by
  have hSpX : ∀ τ, (Xe τ).subst (fun τ' ↦ (p : K) • (X τ' : MvPowerSeries ι K)) =
      (Sp τ).subst Xe := fun τ ↦ by
    rw [hXp τ, rescale_eq_subst]
    rfl
  obtain ⟨P, Vu, h1, h2, h3, h4, h5⟩ := H.exists_poincareSeries p Sp hSp0 hSpX
  have hVu : ∀ e, ‖coeff e Vu‖ ≤ 1 := fun e ↦ (hR _).1 (h5 e)
  have hPoin : IsPoincare p θ Xe Sp P Vu := ⟨h1, h2, h3, h4, hVu⟩
  have hPsym : swap P = P := by rw [swap_eq_rename, h2]
  have hU : constantCoeff θ ≠ 0 := by
    rw [H.theta_one]
    exact one_ne_zero
  have hK : P.subst (Sum.elim (fun x ↦ rename Sum.inl (Xe x)) fun y ↦ rename Sum.inr (Xe y)) *
      (rename Sum.inl θ * rename Sum.inr θ) =
      C (constantCoeff θ) * θ.subst fun τ ↦ (X (Sum.inl τ) + X (Sum.inr τ)) := by
    rw [H.theta_one, map_one, one_mul]
    exact h1
  exact LogDerivativeUnit.isLeastDegUnit_logDerivative hh hram hpK hϖ hπ hSp hSp0 hSplin hSεx
    hSεx0 hSπx hSπx0 hεqx hπεx hpεx hpπx hζx hgen1 hgen0 hhom hVW hWV hεV hπV hcard hθ hK1 hK2
    hξx hξxπ hξxε hxs hξxp k s hk hVk hgk hPsym h3 h4 hVu hy hy0 hyS (hN P Vu hPoin) hSεy0 hSπy
    hSπy0 hπεy hpεy hpπy hζy hΦ hΦ0 hΨ hΨ0 hΦΨ hΨΦ hJ hE hshiftΦ hjrow hjrow0 hyπ hinr hynorm
    hyzero ht hdd hfree hcj hcjp (hg P Vu hPoin) hdual hrow H.x_zero hXp hemb hev1 hev0 hXε hm
    hlinM htlam hXt hc' hU hK hLg rfl j hcol

end Tate.LogDerivativeUnitOfCube
