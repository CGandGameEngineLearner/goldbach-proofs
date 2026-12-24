import Conjectures.Bsd.ClosureExportErUpperMegaB.M01RootsAndBridge

/-!
Pure no-sugar DirSeries, Zeta.Split, Zeta.Ideals, and HR.Tiling definitions.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/Analytic/DirSeries.lean
- OAI/NumberTheory/RankCircuits/Analytic/Tiling.lean
- OAI/NumberTheory/RankCircuits/Analytic/Hartley.lean
- OAI/NumberTheory/RankCircuits/Analytic/Zeta/Split.lean
- OAI/NumberTheory/RankCircuits/Analytic/Zeta/Ideals.lean
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB

open Filter Set MeasureTheory Real NumberField Module
open scoped Topology ENNReal nonZeroDivisors

namespace DirSeries

abbrev PP := Nat.Primes × ℕ+

namespace PP

variable (q : PP)

abbrev p : Nat.Primes := q.1

abbrev k : ℕ := q.2.val

def y : ℝ := (q.k : ℝ) * PNT.logp q.p

end PP

def Abs (c : PP → ℂ) (σ : ℝ) : Prop :=
  Summable fun q : PP => ‖c q‖ * Real.exp (-σ * q.y)

def diff (c : PP → ℂ) (q : PP) : ℂ := c q * (q.y : ℂ)

def term (c : PP → ℂ) (s : ℂ) (q : PP) : ℂ := c q * Complex.exp (-s * (q.y : ℂ))

def total (c : PP → ℂ) (s : ℂ) : ℂ := ∑' q : PP, term c s q

end DirSeries

namespace HR

structure Tiling {G E : Type*} [NormedAddCommGroup E] [MeasureSpace E]
    (e : G → E) (v : ℝ) where
  base : Set E
  rad : ℝ
  one_le_rad : 1 ≤ rad
  norm_le_rad (y : E) : y ∈ base → ‖y‖ ≤ rad
  meas : MeasurableSet base
  vol : volume base = ENNReal.ofReal (Real.exp v)
  partitions (x : E) : ∃! g, x - e g ∈ base

end HR

def rdLog (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / (finrank ℚ K : ℝ)

namespace Zeta

open DirSeries

variable (K : Type*) [Field K] [NumberField K]

def bp (p : Nat.Primes) : Ideal ℤ := Ideal.span {(p.val : ℤ)}

def efac (p : Nat.Primes) : ℕ := (bp p).ramificationIdxIn (𝓞 K)

def ffac (p : Nat.Primes) : ℕ := (bp p).inertiaDegIn (𝓞 K)

def gfac (p : Nat.Primes) : ℕ := ((bp p).primesOver (𝓞 K)).ncard

abbrev Over (p : Nat.Primes) := (bp p).primesOver (𝓞 K)

abbrev FI := (FractionalIdeal (𝓞 K)⁰ K)ˣ

abbrev II := (Ideal (𝓞 K))⁰

def mass (J : FI K) : ℝ := Real.log (FractionalIdeal.absNorm J.val : ℝ)

def dual (J : FI K) : FI K :=
  Units.mk0 (FractionalIdeal.dual ℤ ℚ J.val)
    (FractionalIdeal.dual_ne_zero _ _ J.ne_zero)

def prin : Kˣ →* FI K where
  toFun x := Units.mk0 (FractionalIdeal.spanSingleton (𝓞 K)⁰ (x : K))
    (FractionalIdeal.spanSingleton_ne_zero_iff.mpr x.ne_zero)
  map_one' := Units.ext (map_one _)
  map_mul' _ _ := Units.ext (map_mul _ _ _)

def archLog (x : Kˣ) (w : InfinitePlace K) : ℝ := Real.log (w x)

def fromII (I : II K) : FI K :=
  Units.mk0 _ (FractionalIdeal.coeIdeal_ne_zero.mpr (nonZeroDivisors.ne_zero I.property))

abbrev Node (J : FI K) := ↥(J.val : Submodule (𝓞 K) K)

def offset : ℝ := (finrank ℚ K : ℝ) * rdLog K / 2

abbrev Y := InfinitePlace K → ℝ

def sumArch (y : Y K) : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * y w

def deg (J : FI K) (y : Y K) : ℝ := offset K + mass K J + sumArch K y

end Zeta

end Conjectures.Bsd.ErUpperMegaB
