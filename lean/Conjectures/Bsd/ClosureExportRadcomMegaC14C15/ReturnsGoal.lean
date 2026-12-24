import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaC14C15.MixCore

/-!
Faithful signature-only mirror of C14/Returns.lean, C14/Compare/Goal.lean,
C15/Align.lean, and C15/Found.lean
(openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2, Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.MegaC14C15.Mix

open Filter
open Conjectures.Bsd.SeedC03 (Coh)
open Conjectures.Bsd.SeedC03.HeckeWeil.AR
open Conjectures.Bsd.SeedC07 (logPrime)
open Conjectures.Bsd.SeedEcTower
open Conjectures.Bsd.MegaC14C15.Sheet (Back cutRmul)

variable {T : Tower} {W : Coh} {a : ℕ} (M : Mix T W a)

/-- Horizontal bundle at center c and rational width w. -/
abbrev host (c : ℚ) (p : Post a) (w : ℚ) : W.C.Ob :=
  M.obj p.fr (w • p.ray c)

/-- Origin packet at absolute depth r. -/
abbrev origin (gs : GaugeSpec T.E) (c : ℚ) (p : Post a) (w : ℚ) (r : ℝ) : (Back W.G).Cut :=
  M.bpacket gs p.fr (w • p.ray c) p.z ⟨0, (Ec.dyadic T.E).zero_mem⟩ r

/-- Gap to origin packet in units of length at the place v. -/
abbrev breach (gs : GaugeSpec T.E) (v : W.Place) (c : ℚ) (p : Post a) (w : ℚ) (h r : ℝ)
    (U : (Back W.G).Cut) : ℝ :=
  Coh.bmass W (Coh.Place.bar v h (M.host c p w) U ⊔ Coh.Place.bar v h (M.host c p w) (M.origin gs c p w r)) -
    Coh.bmass W (Coh.Place.bar v h (M.host c p w) U ⊓ Coh.Place.bar v h (M.host c p w) (M.origin gs c p w r))

/-- Precision threshold 10^{-300} matching C14/Returns.lean. -/
def returnPrecision : ℝ := 1 / (10 : ℝ) ^ 300

/-- Return predicate linking simultaneous returns, propagation, and comparison. -/
structure Return (gs : GaugeSpec T.E) (v : W.Place) (R : ℝ) (c : ℚ) (p : Post a) (w : ℚ)
    (U : (Back W.G).Cut) : Prop extends Coh.Regular W (M.host c p w) U where
  pos : 0 < w
  ne_bot : U ≠ ⊥
  cost : Coh.cost W (M.host c p w) U ≤ returnPrecision * (R * (w : ℝ)) * len U
  gap : M.breach gs v c p w (R * (w : ℝ)) (returnPrecision * (w : ℝ)) U ≤
    returnPrecision * (R * (w : ℝ) * len U)

/-- Existence of a return cut at center c and scale R. -/
def Returns (gs : GaugeSpec T.E) (v : W.Place) (R : ℝ) (c : ℚ) (p : Post a) : Prop :=
  ∃ w U, M.Return gs v R c p w U

/-- Admissibility predicate for the comparison step. -/
structure Admissible (gs : GaugeSpec T.E) (v : W.Place) (R : ℝ) (c : ℚ) (p : Post a) (w : ℚ)
    (U : (Back W.G).Cut) : Prop extends Coh.Regular W (M.host c p w) U where
  pos : 0 < w
  rank : 1 / (10 : ℝ) ^ 41 * W.r (M.host c p w) ≤ len U
  cost : Coh.cost W (M.host c p w) U ≤ 1 / (10 : ℝ) ^ 40 * (R * (w : ℝ)) * len U
  gap : M.breach gs v c p w (1 / (10 : ℝ) ^ 13 * R * (w : ℝ)) (1 / (10 : ℝ) ^ 8 * (w : ℝ)) U ≤
    1 / (10 : ℝ) ^ 27 * (1 / (10 : ℝ) ^ 13 * R * (w : ℝ) * len U)

/-- Local bracket kernel in the two-marker system (C14/Compare/Goal.lean). -/
def brCut (gs : GaugeSpec T.E) (v : W.Place) (b : ℝ) (x y : Post a) (A B : HMat ℕ)
    (d : LitMult.Coord) (q : ℕ) (r : ℚ) : (Back W.C).Cut :=
  (M.redShort v b (x.fr ⊔ y.fr) (A + B) (d.brWidth x.z y.z q r)
    (d.bracket T.E gs x.z y.z q r)).ker

/-- Comparison bracket at prime q. -/
abbrev cmpCut (gs : GaugeSpec T.E) (v : W.Place) (b : ℝ) (c : ℚ) (x y : Post a)
    (n : ℚ) (d : LitMult.Coord) (q : ℕ) : (Back W.C).Cut :=
  M.brCut gs v b x y (n • x.ray c) ((q * n) • y.ray c) d q ((3 / 100 : ℚ) * n)

/-- Comparison hit predicate at prime q. -/
def Hit [W.Here] (gs : GaugeSpec T.E) (c : ℚ) (x y : Post a)
    (n : ℚ) (q : Nat.Primes) (b : ℝ)
    (X Y : (Back W.G).Cut) (d : LitMult.Coord) : Prop :=
  let v := W.place (some q)
  let S := cutRmul (Coh.Place.bar v b (M.host c x n) X)
    (Coh.Place.bar v b (M.host c y ((q.val : ℚ) * n)) Y)
  (1 / 10000 : ℝ) * Coh.bmass W S ≤
    Coh.bmass W (S ⊓ M.cmpCut gs v b c x y n d q.val)

/-- Comparability for two posts at all sufficiently large primes. -/
def Comparable [W.Here] (gs : GaugeSpec T.E) (v : W.Place) (R : ℝ) (c : ℚ) (x y : Post a) : Prop :=
  ∀ n : ℕ, 0 < n → ∃ ρ : ℝ, 0 < ρ ∧ ρ ≤ 1 / 10000 ∧
    ∀ᶠ (q : Nat.Primes) in cofinite, ∀ X Y : (Back W.G).Cut,
      M.Admissible gs v R c x n X → M.Admissible gs v R c y ((q.val : ℚ) * (n : ℚ)) Y →
      ∀ d, M.Hit gs c x y n q (ρ * logPrime q) X Y d

/-- Coordinate-label shortening test (C15/Align.lean). -/
abbrev test (gs : GaugeSpec T.E) (p : Post a) (A : HMat ℕ)
    (d : LitMult.Coord) (x : Option KB) (r : ℚ) : (Back W.G).Arr :=
  M.short p.fr A (d.width p.z r) (d.ell T.E gs p.z x r)

/-- Difference alignment at thickness e. -/
structure Align (gs : GaugeSpec T.E) (p q : Post a) (A B : HMat ℕ)
    (U V : (Back W.G).Cut) (e : ℚ) : Prop where
  apart : p.Apart q
  le : U ≤ (M.H p.fr A).full
  right : V ≤ (M.H q.fr B).full
  kill : U * V ≤ (M.short (p.fr ⊔ q.fr) (A + B) (e • (p.diff q).sq)
    (LitMult.wall T.E gs .E (p.diff q) 0 e)).ker

/-- Support on rational coordinate labels at thickness 2 and cost <= Rm. -/
def SupportedAt (gs : GaugeSpec T.E) (p : Post a) (R : ℝ) (c : ℚ) : Prop :=
  ∃ x : LitMult.Coord → Option KB, (∀ d, LitMult.RationalLabel (x d)) ∧
    ∀ᶠ N : ℕ in atTop, ∃ m : ℕ, N ≤ m ∧ m ≤ 2 * N ∧
      let A := (m : ℚ) • p.ray c
      ∃ U : (Back W.G).Cut, Coh.Regular W (M.obj p.fr A) U ∧ U ≠ ⊥ ∧
        Coh.cost W (M.obj p.fr A) U ≤ R * (m : ℝ) * len U ∧
        ∀ d, U ≤ (M.test gs p A d (x d) 2).ker

/-- Simultaneous endpoint support across all axes. -/
def Supported (gs : GaugeSpec T.E) : Prop :=
  ∀ R₀ : ℝ, ∃ R ≥ R₀, ∀ i : Fin a, ∃ c : ℚ,
    200 * (a : ℝ) * R ≤ (c : ℝ) ^ 2 ∧ M.SupportedAt gs (startPost i) R c

/-- Cheap dual cut in a dyadic width window (C15/Found.lean). -/
structure Cheap (R : ℝ) (c : ℚ) (p : Post a) (N m : ℕ) (B : (Back W.G).Cut) :
    Prop extends Coh.Regular W (M.host c p m) B where
  pos : 0 < m
  lower : N ≤ m
  upper : m ≤ 2 * N
  ne_bot : B ≠ ⊥
  cost : Coh.cost W (M.host c p m) B ≤ R * (m : ℝ) * len B

abbrev Stripe (gs : GaugeSpec T.E) (c : ℚ) (p q : Post a) (m n : ℚ) :=
  M.Align gs p q (m • p.ray c) (n • q.ray c)

/-- Aligned cut sequences produced by propagation. -/
structure Found (gs : GaugeSpec T.E) (v : W.Place) (R : ℝ) (c : ℚ) (f k l h : Post a) where
  n₀ : ℕ
  low : ℕ → (Back W.G).Cut
  high : ℕ → (Back W.G).Cut
  final : ℕ → (Back W.G).Cut
  key : ℕ → (Back W.G).Cut
  mF : ℕ → ℕ
  mK : ℕ → ℕ
  pos : 100000 ≤ n₀
  lo_adm : ∀ {n : ℕ}, n₀ ≤ n → M.Admissible gs v R c l n (low n)
  hi_adm : ∀ {n : ℕ}, n₀ ≤ n → M.Admissible gs v R c h n (high n)
  final_cheap : ∀ {N : ℕ}, n₀ ≤ N → M.Cheap R c f N (mF N) (final N)
  key_cheap : ∀ {N : ℕ}, n₀ ≤ N → M.Cheap R c k N (mK N) (key N)
  key_final : ∀ {N N' : ℕ}, n₀ ≤ N → n₀ ≤ N' →
    M.Stripe gs c k f (mK N) (mF N') (key N) (final N') 1
  key_low : ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N →
    M.Stripe gs c k l (mK N) n (key N) (low n) ((n : ℚ) / 100000)
  key_high : ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N →
    M.Stripe gs c k h (mK N) n (key N) (high n) ((n : ℚ) / 100000)
  final_low : ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N →
    M.Stripe gs c f l (mF N) n (final N) (low n) ((n : ℚ) / 100000)
  final_high : ∀ {n N : ℕ}, n₀ ≤ n → n ≤ N →
    M.Stripe gs c f h (mF N) n (final N) (high n) ((n : ℚ) / 100000)

abbrev Propagated (gs : GaugeSpec T.E) (v : W.Place) (R : ℝ) (c : ℚ) (f k l h : Post a) : Prop :=
  Nonempty (M.Found gs v R c f k l h)

def Propagates (gs : GaugeSpec T.E) : Prop :=
  ∃ R₀ : ℝ, ∀ R : ℝ, R₀ ≤ R →
    ∀ {v : W.Place}, v.weight = 1 → v.Extended →
    ∀ {c : ℚ} {r f k l h : Post a},
      List.Pairwise Post.Twin [r, f, k, l, h] →
      M.Returns gs v R c r → M.Propagated gs v R c f k l h

end Conjectures.Bsd.MegaC14C15.Mix
