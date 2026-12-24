import Conjectures.Bsd.ClosureExportErUpperMegaB.M02DirAndSplit

/-!
Pure no-sugar RankCircuits.Analytic.Zeta definitions and 26-file pillar classes:
Point, Poisson, Charge, Mellin, Euler, Xi, Formula, Peel, Decay, Explicit,
Arch, Modulus, Psi, and PNT.
Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaB.Zeta

open Filter Set MeasureTheory ProbabilityTheory Real NumberField Module DirSeries
open scoped Topology ENNReal nonZeroDivisors

def qf {ι : Type*} [Fintype ι] (x : ι → ℝ) : ℝ := ∑ i, (x i) ^ 2

def gau {ι : Type*} [Fintype ι] (a : ℝ) (x : ι → ℝ) : ℝ :=
  Real.exp (-Real.pi * a * qf x)

def ep (x : ℝ) : ℝ≥0∞ := ENNReal.ofReal (Real.exp x)

structure Point (K : Type*) [Field K] [NumberField K] where
  J : FI K
  y : Y K

namespace Point

variable {K : Type*} [Field K] [NumberField K]

def measSpace (K : Type*) [Field K] [NumberField K] : MeasurableSpace (Point K) :=
  ⨅ J, MeasurableSpace.map (mk J) inferInstance

def vol (K : Type*) [Field K] [NumberField K] :
    @Measure (Point K) (measSpace K) :=
  letI : MeasurableSpace (Point K) := measSpace K
  Measure.sum fun J => volume.map (mk J)

def move (x : Kˣ) (p : Point K) : Point K :=
  ⟨p.J / prin K x, p.y + archLog K x⟩

def b (p : Point K) : ℝ := deg K p.J p.y

def weight (y : Y K) : ℝ :=
  Real.exp (-Real.pi * sumArch K (fun w => (Real.exp (y w)) ^ 2))

open Classical in
def W (p : Point K) : ℝ≥0∞ :=
  if 1 ≤ p.J then ENNReal.ofReal (weight p.y) else 0

def sweep (g : Point K → ℝ≥0∞) (p : Point K) : ℝ≥0∞ :=
  ∑' x : Kˣ, g (move x p)

def partition (p : Point K) : ℝ≥0∞ := W p / sweep W p

end Point

def charge (K : Type*) [Field K] [NumberField K] : Measure ℝ :=
  letI : MeasurableSpace (Point K) := Point.measSpace K
  Measure.map Point.b ((Point.vol K).withDensity Point.W)

def haar (K : Type*) [Field K] [NumberField K] : Measure ℝ :=
  letI : MeasurableSpace (Point K) := Point.measSpace K
  Measure.map Point.b ((Point.vol K).withDensity Point.partition)

def moment (K : Type*) [Field K] [NumberField K] (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t, ep (s * t) ∂(charge K)

def pole (K : Type*) [Field K] [NumberField K] : ℝ :=
  (haar K (Set.Icc 0 1)).toReal

def cut (μ : Measure ℝ) (S : Set ℝ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in S, ep (s * t) ∂μ

def ray (K : Type*) [Field K] [NumberField K] : ℂ → ℂ :=
  complexMGF id ((charge K).restrict (Set.Ici 0))

def xi (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  (pole K : ℂ) + s * (s - 1) * (ray K s + ray K (1 - s))

def FinMoments (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ s : ℝ, 1 < s → moment K s < ⊤

open Classical in
def k (K : Type*) [Field K] [NumberField K] : ℕ :=
  if ∃ w : InfinitePlace K, w.IsReal then 2 else 1

def d (K : Type*) [Field K] [NumberField K] : ℝ := finrank ℚ K

def copies (K : Type*) [Field K] [NumberField K] : ℕ := Fintype.card (InfinitePlace K)

def C (K : Type*) [Field K] [NumberField K] : ℝ :=
  d K / 2 * (rdLog K - Real.log (2 * Real.pi / k K))

def infFactor (K : Type*) [Field K] [NumberField K] (s : ℝ) : ℝ :=
  Real.exp (C K * s) * (Real.Gamma (s / k K) / 2) ^ copies K

def coeff (K : Type*) [Field K] [NumberField K] (q : PP) : ℝ :=
  if ffac K q.p ∣ q.k then (ffac K q.p : ℝ) * (gfac K q.p : ℝ) else 0

def von (K : Type*) [Field K] [NumberField K] (q : PP) : ℝ :=
  coeff K q * PNT.logp q.p

def lc (K : Type*) [Field K] [NumberField K] (q : PP) : ℝ :=
  coeff K q / (q.k : ℝ)

def logits (K : Type*) [Field K] [NumberField K] : ℂ → ℂ :=
  total (fun q => (lc K q : ℂ))

def pitch (K : Type*) [Field K] [NumberField K] : ℂ → ℂ :=
  total (fun q => (von K q : ℂ))

def regular (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  s * (Complex.exp ((C K : ℂ) * s) * (Complex.Gamma (s / (k K : ℂ)) / 2) ^ copies K)

def form (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  regular K s * (s - 1) * Complex.exp (logits K s)

def formGrad (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  1 / s + ((C K : ℂ) + (d K : ℂ) / 2 * Complex.digamma (s / (k K : ℂ))) +
    1 / (s - 1) - pitch K s

structure Jet (f : ℂ → ℂ) (v s : ℂ) : Prop where
  nz : f s ≠ 0
  hd : HasDerivAt f (f s * v) s

def normxi (K : Type*) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  xi K s / (pole K : ℂ)

abbrev Spectrum (K : Type*) [Field K] [NumberField K] :=
  Σ z : ℂ, Fin (analyticOrderNatAt (normxi K) z)

def RH (K : Type*) [Field K] [NumberField K] : Prop :=
  ∀ w : Spectrum K, w.1.re = 1 / 2

def Spectrum.signal {K : Type*} [Field K] [NumberField K]
    (w : Spectrum K) (x : ℝ) : ℂ :=
  ((((x : ℂ) ^ w.1 + (x : ℂ) ^ (1 - w.1)) - 1) - (x : ℂ)) / (2 * w.1 * (1 - w.1))

def waves (K : Type*) [Field K] [NumberField K] (x : ℝ) : ℂ :=
  ∑' w : Spectrum K, w.signal x

def arch_piece (m n : ℕ) (x : ℝ) : ℝ :=
  (1 - x ^ (m * (n + 1) + 1)) / (((n : ℝ) + 1) * ((m : ℝ) * ((n : ℝ) + 1) + 1))

def arch_series (m : ℕ) (x : ℝ) : ℝ := ∑' n : ℕ, arch_piece m n x

def arch (m : ℕ) (x : ℝ) : ℝ :=
  (m : ℝ) * (1 - x + x * Real.log x) - arch_series m x

def offsetTerm (K : Type*) [Field K] [NumberField K] : ℝ :=
  d K / 2 * Real.eulerMascheroniConstant - C K

def through (x : ℝ) : Set PP := {q : PP | q.y ≤ x}

open Classical in
def ramps (K : Type*) [Field K] [NumberField K] (x : ℝ) : ℝ :=
  ∑' q : PP, von K q * max (Real.exp (-q.y) - x) 0

open Classical in
def psi (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℝ :=
  ∑' q : PP, if q.y ≤ t then von K q else 0

def err (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℝ :=
  ramps K (Real.exp (-t)) - t

def primesLE (x : ℝ) : Set Nat.Primes := {p : Nat.Primes | PNT.logp p ≤ x}

open Classical in
def single (K : Type*) [Field K] [NumberField K] (t : ℝ) : ℝ :=
  ∑' p : Nat.Primes, if PNT.logp p ≤ t then von K (p, 1) else 0

structure Moment (n : ℕ) (f : ℝ → ℂ) (v : ℂ) : Prop where
  cont : ContinuousOn (fun x : ℝ => (x : ℂ) ^ n * f x) (Set.Icc 0 1)
  val : (∫ x in (0 : ℝ)..1, (x : ℂ) ^ n * f x) = v

class XiFormulaTheory : Prop where
  moments : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], FinMoments K
  pole_pos : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K], 0 < pole K
  xi_entire : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    Differentiable ℂ (xi K)
  xi_symm : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (s : ℂ),
    xi K (1 - s) = xi K s
  xi_real : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {s : ℝ},
    1 < s → xi K s = ((s * (s - 1) * (moment K s).toReal : ℝ) : ℂ)
  formula : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {s : ℂ},
    1 < s.re → xi K s = form K s
  xi_jet : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {s : ℂ},
    1 < s.re → Jet (xi K) (formGrad K s) s

class ZeroFreeTheory : Prop where
  edge_nonzero : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {z : ℂ},
    z.re = 1 → xi K z ≠ 0
  zeros_strip : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {z : ℂ},
    xi K z = 0 → z.re ∈ Set.Ioo (0 : ℝ) 1
  no_real_zero : letI : IsGalois ℚ ℚ := IsGalois.self ℚ; ∀ s : ℝ, xi ℚ s ≠ 0

class ExplicitPsiTheory : Prop where
  wave_moment : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ),
    Moment n (waves K) (-formGrad K ((n : ℂ) + 2))
  ramps_moment : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] (n : ℕ),
    0 < n → Moment n (fun x => (ramps K x : ℂ)) (pitch K ((n : ℂ) + 2))
  explicit : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K] {x : ℝ},
    x ∈ Set.Ioc (0 : ℝ) 1 →
      waves K x = (((1 - x) * Real.log x + offsetTerm K * (1 - x) +
        d K / 2 * arch (k K) x + ramps K x : ℝ) : ℂ)
  psi_limit : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    Tendsto (fun t => Real.exp (-t) * psi K t) atTop (nhds 1)
  pnt_basic : PNT.Basic
  psi_effective : ∀ (K : Type) [Field K] [NumberField K] [IsGalois ℚ K],
    RH K → ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 ≤ t →
      |psi K t - Real.exp t| ≤ C * Real.exp (t / 2) * (1 + t) ^ 2
  pnt_effective_of_rh :
    letI : IsGalois ℚ ℚ := IsGalois.self ℚ
    RH ℚ → PNT.Effective

end Conjectures.Bsd.ErUpperMegaB.Zeta
