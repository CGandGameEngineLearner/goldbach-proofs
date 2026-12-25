import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15

/-!
Pure signature-only sweet-spot splits carving clean, independent, anti-refutation-verified
sub-lemmas out of the three giant open Wave B `RankLower` blocks:
- `L-bsd-waveb-c14-compare-beams` (`OAI/.../C14/Compare/{Constants,Goal}.lean`)
- `L-bsd-waveb-c14-simultaneous-returns` (`OAI/.../C14/Returns.lean`)
- `L-bsd-waveb-c15-propagation-mesh` (`OAI/.../C15/Propagation/{Found,Spread}.lean`)

Reuses verbatim `Conjectures.Bsd.ClosureExportRadcomMegaC14C15` (`Mix.returnPrecision`,
`Mix.Return`, `Mix.Returns`, `Mix.Admissible`, `Mix.brCut`, `Mix.cmpCut`, `Mix.Hit`,
`Mix.Comparable`, `Coh.bmass`, `Coh.Regular`) with zero shadow copies.
Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.LowerAccelV1.WaveBSplit

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15
open Conjectures.Bsd.MegaC14C15.Sheet (Back cutRmul)

/-! ## 3. `C14/Compare/Constants.lean` exact fraction bands -/

/-- Surrogate cone depth threshold relative to low width (`Compare.τ`). -/
def cmpTau : ℝ := 1 / (10 : ℝ) ^ 100

/-- Depth fraction on vertical packets in grids (`Compare.δ`). -/
def cmpDelta : ℝ := cmpTau ^ 2 / 10

/-- Depth fraction in surrogate (`Compare.σ`). -/
def cmpSigma : ℝ := cmpTau - cmpTau ^ 2

/-- Depth fraction per placement in a pack of twenty (`Compare.pack`). -/
def cmpPack : ℝ := (1 - cmpSigma) / 20

/-- Error tolerance after surrogate replacement (`Compare.tol`). -/
def cmpTol : ℝ := 1 / (10 : ℝ) ^ 90

/-- Public task 3 (`OAI/.../C14/Compare/Constants.lean`): complete exact fraction
ordering and pack-sum identity for `Compare.{τ, δ, σ, pack, tol}`. -/
def CompareConstantsBands : Prop :=
  0 < cmpTau ∧
  cmpTau < cmpTol ∧
  0 < cmpDelta ∧
  cmpDelta < cmpSigma ∧
  0 < cmpSigma ∧
  cmpSigma < cmpTau ∧
  cmpTau < cmpPack ∧
  0 < cmpPack ∧
  cmpPack < 1 / 20 ∧
  20 * cmpPack + cmpSigma = 1 ∧
  cmpSigma < 1 ∧
  cmpDelta < 1 ∧
  0 < cmpTol

/-! ## 4. `C14/Returns.lean` precision comparisons & `Return`/`Admissible` plumbing -/

/-- Public task 4 (`OAI/.../C14/Returns.lean`): exact `Mix.returnPrecision` comparison
hierarchy against every `Mix.Admissible` constant, plus `Return → Returns`,
`Return → Regular`, `Admissible → Regular`, and return cost/gap upper bounds. -/
def ReturnsPrecisionAndMono : Prop :=
  (0 < Mix.returnPrecision ∧
    Mix.returnPrecision < 1 / (10 : ℝ) ^ 41 ∧
    Mix.returnPrecision < 1 / (10 : ℝ) ^ 40 ∧
    Mix.returnPrecision < 1 / (10 : ℝ) ^ 27 ∧
    Mix.returnPrecision < 1 / (10 : ℝ) ^ 13 ∧
    Mix.returnPrecision < 1 / (10 : ℝ) ^ 8) ∧
  (∀ {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
    {gs : GaugeSpec T.E} {v : W.Place} {R : ℝ} {c : ℚ} {p : Mix.Post a}
    {w : ℚ} {U : (Back W.G).Cut},
    M.Return gs v R c p w U →
      M.Returns gs v R c p ∧
      Coh.Regular W (M.host c p w) U ∧
      0 < w ∧ U ≠ ⊥ ∧
      Coh.cost W (M.host c p w) U ≤ Mix.returnPrecision * (R * (w : ℝ)) * len U) ∧
  (∀ {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)
    {gs : GaugeSpec T.E} {v : W.Place} {R : ℝ} {c : ℚ} {p : Mix.Post a}
    {w : ℚ} {U : (Back W.G).Cut},
    M.Admissible gs v R c p w U →
      Coh.Regular W (M.host c p w) U ∧
      0 < w ∧
      1 / (10 : ℝ) ^ 41 * W.r (M.host c p w) ≤ len U ∧
      Coh.cost W (M.host c p w) U ≤ 1 / (10 : ℝ) ^ 40 * (R * (w : ℝ)) * len U)

/-! ## 5. `C14/Compare/Goal.lean` `Hit`/`Comparable` monotonicity & filter plumbing -/

/-- Public task 5 (`OAI/.../C14/Compare/Goal.lean`): `Hit` ↔ `brCut` unfolding,
`Hit` introduction via `cutRmul` equality, `Comparable` persistence after excluding
any finite set of primes, and `Admissible` specialization. -/
def CompareHitCriterion : Prop :=
  (∀ {T : Tower} {W : Coh} {a : ℕ} [W.Here] (M : Mix T W a)
    {gs : GaugeSpec T.E} {c : ℚ} {x y : Mix.Post a} {n : ℚ}
    {q : Nat.Primes} {b : ℝ} {X Y : (Back W.G).Cut} {d : LitMult.Coord},
    M.Hit gs c x y n q b X Y d ↔
      let v := W.place (some q)
      let S := cutRmul (Coh.Place.bar v b (M.host c x n) X)
        (Coh.Place.bar v b (M.host c y ((q.val : ℚ) * n)) Y)
      (1 / 10000 : ℝ) * Coh.bmass W S ≤
        Coh.bmass W (S ⊓ M.brCut gs v b x y (n • x.ray c) (((q.val : ℚ) * n) • y.ray c)
          d q.val ((3 / 100 : ℚ) * n))) ∧
  (∀ {T : Tower} {W : Coh} {a : ℕ} [W.Here] (M : Mix T W a)
    {gs : GaugeSpec T.E} {c : ℚ} {x y : Mix.Post a} {n : ℚ}
    {q : Nat.Primes} {b : ℝ} {X Y : (Back W.G).Cut} {d : LitMult.Coord} {S : (Back W.C).Cut},
    S = cutRmul (Coh.Place.bar (W.place (some q)) b (M.host c x n) X)
      (Coh.Place.bar (W.place (some q)) b (M.host c y ((q.val : ℚ) * n)) Y) →
    (1 / 10000 : ℝ) * Coh.bmass W S ≤
      Coh.bmass W (S ⊓ M.cmpCut gs (W.place (some q)) b c x y n d q.val) →
    M.Hit gs c x y n q b X Y d) ∧
  (∀ {T : Tower} {W : Coh} {a : ℕ} [W.Here] (M : Mix T W a)
    {gs : GaugeSpec T.E} {v : W.Place} {R : ℝ} {c : ℚ} {x y : Mix.Post a},
    M.Comparable gs v R c x y →
    ∀ {n : ℕ}, 0 < n →
      ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 10000 ∧
        ∀ {s : Set Nat.Primes}, s.Finite →
          ∀ᶠ (q : Nat.Primes) in cofinite, q ∉ s ∧
            ∀ X Y : (Back W.G).Cut,
              M.Admissible gs v R c x n X →
              M.Admissible gs v R c y ((q.val : ℚ) * (n : ℚ)) Y →
              ∀ d, M.Hit gs c x y n q (ρ * logPrime q) X Y d) ∧
  (∀ {T : Tower} {W : Coh} {a : ℕ} [W.Here] (M : Mix T W a)
    {gs : GaugeSpec T.E} {v : W.Place} {R : ℝ} {c : ℚ} {x y : Mix.Post a},
    M.Comparable gs v R c x y →
    ∀ n : ℕ, 0 < n → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 10000 ∧
      ∀ᶠ (q : Nat.Primes) in cofinite, ∀ X Y : (Back W.G).Cut,
        M.Admissible gs v R c x n X →
        M.Admissible gs v R c y ((q.val : ℚ) * (n : ℚ)) Y →
        ∀ d, M.Hit gs c x y n q (ρ * logPrime q) X Y d)

/-! ## 6. `C15/Propagation/{Mesh,Found,Spread}.lean` market width/gain/tick arithmetic -/

/-- Market delta constant from `OAI/.../C15/Propagation/Mesh.lean` (`10^-130`). -/
def marketDelta : ℚ := 1 / (10 : ℚ) ^ 130

/-- Suitable width lower bound from `OAI/.../C15/Propagation/Found.lean`. -/
def marketBase (b : ℝ) (δ : ℝ) : ℕ := max 100000 ⌈b / δ⌉₊

/-- Speed constant from `OAI/.../C15/Propagation/Spread.lean`. -/
def spreadSpeed : ℝ := 1 - 10 * (marketDelta : ℝ)

/-- Public task 6 (`OAI/.../C15/Propagation/{Mesh,Found,Spread}.lean`): exact width,
gain, budget-move room, tick, step, and spread-speed inequalities over `marketDelta`
(`10^-130`) and `Mix.returnPrecision` (`10^-300`). -/
def PropagationFoundArith : Prop :=
  (∀ {b : ℝ} {N : ℕ}, marketBase b (marketDelta : ℝ) ≤ N →
    100000 ≤ N ∧ 0 < (N : ℚ) ∧ b ≤ (marketDelta : ℝ) * (N : ℝ)) ∧
  (∀ {e : ℚ} {η : ℝ}, 1 ≤ e → η ≤ Mix.returnPrecision * (e : ℝ) →
    (e : ℝ) / 5 ≤ (1 - (marketDelta : ℝ)) * (e : ℝ) - 2 * η) ∧
  (∀ {e d w z : ℚ}, 0 < e → 2 * e < d → d < w → d < z →
    0 < w - d ∧ 0 < z - d ∧ (2 * e) / ((w - (w - d)) + (z - (z - d))) < 1) ∧
  (∀ {b : ℚ}, 0 < b →
    let tick : ℚ := marketDelta * b
    let step : ℚ := (1 + 5 * marketDelta) * tick
    0 < tick ∧ 10 * tick < b ∧ 0 < step ∧ step < b ∧
    0 < spreadSpeed ∧
    6 * Mix.returnPrecision + spreadSpeed * ((1 + 5 * (marketDelta : ℝ)) * (marketDelta : ℝ)) ≤
      (1 - (marketDelta : ℝ)) * (marketDelta : ℝ))

end Conjectures.Bsd.LowerAccelV1.WaveBSplit
