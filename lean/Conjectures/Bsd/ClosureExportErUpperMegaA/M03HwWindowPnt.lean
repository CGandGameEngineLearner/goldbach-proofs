import Mathlib

/-!
Zero-command analytic, window, prime-number-theorem, and HeckeWeil pure-data
interfaces for the EllipticRank upper-bound stack.
Source: openai/math@25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
- OAI/NumberTheory/RankCircuits/Analytic/PNT.lean:15-26
- OAI/NumberTheory/RankCircuits/Arithmetic.lean:12-71
- OAI/NumberTheory/RankCircuits/Analytic/HW.lean:18-21
- OAI/NumberTheory/RankCircuits/Window/{Kernel,Heat,Thin,Rail,Cell/Tests,Cell/Palette,Echo/Angle}.lean
- OAI/NumberTheory/EllipticRank/Statement.lean:14-48
- OAI/NumberTheory/HeckeWeil/Band.lean:11-98
- OAI/NumberTheory/HeckeWeil/Window/{Profile,Cone,Rear,Folding}.lean
-/

noncomputable section

namespace Conjectures.Bsd.ErUpperMegaA

open Filter MeasureTheory Real ProbabilityTheory
open scoped Topology

namespace PNT

def logp (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)

def W (x : ℝ) : ℝ := ∑' p : Nat.Primes, if logp p ≤ x then logp p else 0

def Effective : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |W x - Real.exp x| ≤ C * Real.exp (x / 2) * (1 + x) ^ 2

end PNT

namespace Window

def width : ℝ := 1 / 10

def tent (x : ℝ) : ℝ := max (width - |x|) 0

abbrev PPIdx := Nat.Primes × Bool

def ppow (q : PPIdx) : ℕ := if q.2 then 2 else 1

def logp (p : Nat.Primes) : ℝ := Real.log (p.val : ℝ)

def shift (q : PPIdx) : ℝ := ppow q * logp q.1

def weight (q : PPIdx) : ℝ := logp q.1 * Real.exp (-shift q / 2)

lemma width_pos : 0 < width := by norm_num [width]

lemma width_lt_half : width < (1 : ℝ) / 2 := by norm_num [width]

lemma half_le_logp (p : Nat.Primes) : (1 : ℝ) / 2 ≤ logp p := by
  have h : (1 : ℝ) / 2 ≤ Real.log 2 := by
    linarith [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
  exact h.trans (Real.log_le_log (by norm_num) (by exact_mod_cast p.property.two_le))

lemma logp_pos (p : Nat.Primes) : 0 < logp p := by linarith [half_le_logp p]

lemma logp_le_shift (q : PPIdx) : logp q.1 ≤ shift q :=
  le_mul_of_one_le_left (logp_pos q.1).le (by unfold ppow; split <;> norm_num)

lemma finite_logp_le (x : ℝ) : Set.Finite {p : Nat.Primes | logp p ≤ x} := by
  obtain ⟨n, hn⟩ := exists_nat_gt (Real.exp x)
  refine Set.Finite.of_injOn ?_ Subtype.val_injective.injOn (Set.finite_Iic n)
  intro p (hp : logp p ≤ x)
  have h : (p.val : ℝ) ≤ n := by
    calc
      (p.val : ℝ) = Real.exp (logp p) := (Real.exp_log (by exact_mod_cast p.property.pos)).symm
      _ ≤ Real.exp x := Real.exp_le_exp.mpr hp
      _ ≤ n := hn.le
  change p.val ≤ n
  exact_mod_cast h

lemma finite_shift_le (x : ℝ) : Set.Finite {q : PPIdx | shift q ≤ x} :=
  ((finite_logp_le x).prod (Set.finite_univ : Set.Finite (Set.univ : Set Bool))).subset
    (fun q h => ⟨(logp_le_shift q).trans h, trivial⟩)

lemma patch_finite (S : Set Nat.Primes) (d : ℝ) :
    Set.Finite {q : PPIdx | q.1 ∈ S ∧ |d - shift q| ≤ 1} :=
  (finite_shift_le (d + 1)).subset (by
    rintro q ⟨-, h⟩
    change shift q ≤ d + 1
    linarith [(abs_le.mp h).1])

def patch (S : Set Nat.Primes) (d : ℝ) : Finset PPIdx := (patch_finite S d).toFinset

def kernel (S : Set Nat.Primes) (f : PPIdx → ℝ) (d : ℝ) : ℝ :=
  ∑ q ∈ patch S d, weight q * tent (d - shift q) * f q

def tentMoment : ℝ :=
  (∫ x in Set.Ioc 0 width, Real.exp (x / 2)) * (∫ x in Set.Ioc 0 width, Real.exp (-x / 2))

def Z (S : Set Nat.Primes) (d : ℝ) : ℝ :=
  kernel S (fun _ => 1) d - tentMoment * (Real.exp (d / 2) + Real.exp (-d / 2))

def ppAngle (θ : Nat.Primes → ℝ) (q : PPIdx) : ℝ := ppow q * θ q.1

def K (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : ℝ → ℝ :=
  fun d => kernel S (fun q => 2 * Real.cos (ppAngle θ q)) d

def polyBound (f : ℝ → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ x, 0 ≤ x → |f x| ≤ C * (1 + x) ^ n

def lap (f : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ∫ x in Set.Ioi (0 : ℝ), Real.exp (-σ * x) * f x

structure KernelFacts (S : Set Nat.Primes) : Prop where
  patch_mass : ∃ C : ℝ, 0 < C ∧ ∀ d, ∑ q ∈ patch S d, weight q ≤ C * Real.exp (d / 2)
  poly_Z : polyBound (Z S)
  lap_Z : ∃ C : ℝ, 0 < C ∧ ∀ᶠ σ in 𝓝[>] 0, |lap (Z S) σ| ≤ C

structure RadialScores (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (r : ℕ) : Prop where
  poly_K : polyBound (K S θ)
  lap_K : ∀ c : ℝ, c < r → ∀ᶠ σ in 𝓝[>] 0, σ * lap (K S θ) σ ≤ -(width ^ 2) * c

def clip (a x : ℝ) : ℝ := (|a + x| - |a - x|) / 2

abbrev gauss : Measure ℝ := gaussianReal 0 2

def pairAt (θ : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (z.1, Real.cos θ * z.1 + Real.sin θ * z.2)

def pair (θ : ℝ) : Measure (ℝ × ℝ) := (gauss.prod gauss).map (pairAt θ)

def clipCov (θ a b : ℝ) : ℝ :=
  ∫ z, clip a z.1 * clip b z.2 ∂pair θ

def mixed (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d a b : ℝ) : ℝ :=
  kernel S (fun q => clipCov (ppAngle θ q) a b) d

def MixedBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (d B : ℝ) : Prop :=
  |K S θ d| ≤ B ∧ ∀ a b, |mixed S θ d a b| ≤ B

def MixedPoly (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) : Prop :=
  ∃ (C : ℝ) (n : ℕ), 0 < C ∧ ∀ d, 0 ≤ d → MixedBound S θ d (C * (1 + d) ^ n)

section Thin
variable {ι : Type*}

def Spaced (s : Finset ι) (x : ι → ℝ) : Prop :=
  ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 100 < |x i - x j|

structure Separated (s : Finset ι) (x : ι → ℝ) : Prop where
  spaced : Spaced s x
  avoid : ∀ i ∈ s, ∀ j ∈ s, ∀ k ∈ s, i ≠ j →
    ∀ a b : ℕ, 0 < a → 0 < b → a + b ≤ 8 →
      10 < |a * x i + b * x j - ((a : ℝ) + b) * x k|

def off (s : Finset ι) (m : ι → ℝ) (F : ι → ι → ℝ) : ℝ :=
  ∑ p ∈ s.offDiag, m p.1 * m p.2 * F p.1 p.2

end Thin

abbrev RailPoint := ℝ × ℝ × ℝ

def rot (θ : ℝ) (v : ℝ × ℝ) : ℝ × ℝ :=
  (Real.cos θ * v.1 + Real.sin θ * v.2, -Real.sin θ * v.1 + Real.cos θ * v.2)

def railShift (d θ : ℝ) (z : RailPoint) : RailPoint :=
  (z.1 + d, rot θ z.2)

structure Rail (d θ : ℝ) where
  μ : Measure RailPoint
  marginal : MeasurePreserving (fun z => (z.1, z.2.1)) μ (volume.prod gauss)
  invariant : MeasurePreserving (railShift d θ) μ μ

def Rail.strip {d θ : ℝ} (R : Rail d θ) (s : Set ℝ) : Measure RailPoint :=
  R.μ.restrict (Prod.fst ⁻¹' s)

abbrev Color := Nat.Primes → Bool

def clear : Color := fun _ => false

def colored (θ : Nat.Primes → ℝ) (χ : Color) (p : Nat.Primes) : ℝ :=
  if χ p then θ p + Real.pi else θ p

def hue (χ : Color) (q : PPIdx) : ℝ :=
  (if χ q.1 then (-1 : ℝ) else 1) ^ ppow q

structure Tracks (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) where
  rail : ∀ p ∈ S, Rail (logp p) (θ p)

def Tracks.strip {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (R : Tracks S θ) (p : Nat.Primes) (s : Set ℝ) : Measure RailPoint :=
  open Classical in
  if h : p ∈ S then (R.rail p h).strip s else 0

def band : Set ℝ := Set.Ioc 0 width

def stripe (x y : ℝ) (q : PPIdx) (t : ℝ) : Set ℝ :=
  Set.Ioc (t + max x (y - shift q)) (t + min x (y - shift q) + width)

def bank (X : ℝ) : ℝ := 10 ^ 5 * X ^ 4
def jitter (X : ℝ) : ℝ := (2 * ⌈Real.exp (100 * X)⌉₊ : ℝ)⁻¹
def jitWeight (X : ℝ) : ℝ := jitter X ^ 2 / 3

abbrev Style := ℝ × ℝ
abbrev Two := Style × Style

structure Palette where
  n : ℕ
  np : 0 < n
  c : ℝ → ℝ
  meas : Measurable c
  cap : ℝ
  mem : ∀ x, c x ∈ Set.Ioc 0 cap
  base : Measure ℝ
  prob : IsProbabilityMeasure base

namespace Palette

def period (P : Palette) : ℝ := width / (P.n : ℝ)

lemma period_pos (P : Palette) : 0 < P.period :=
  div_pos width_pos (by exact_mod_cast P.np)

def wrap (P : Palette) : ℝ → ℝ := toIocMod P.period_pos 0

def unif (P : Palette) : Measure ℝ :=
  (ENNReal.ofReal P.period)⁻¹ • volume.restrict (Set.Ioc 0 P.period)

def atStyle (P : Palette) (t : ℝ) (a : Style) : Style := (P.wrap (t + a.1), a.2)
def z (P : Palette) (x : ℝ) : ℝ := Real.exp (P.wrap x / 2)
def C (P : Palette) (a : Style) : ℝ := P.z a.1 * P.c a.2
def norm (P : Palette) : ℝ := ∫ x, Real.exp (-P.wrap x) ∂P.unif
def f (P : Palette) (x : ℝ) : ℝ := Real.exp (-P.wrap x) / P.norm
def b (P : Palette) (X : ℝ) (a : Style) : ℝ := bank X * P.z a.1
def fb (P : Palette) (X : ℝ) (a : Style) : ℝ := P.f a.1 * P.b X a
def ff (P : Palette) (a : Two) : ℝ := P.f a.1.1 * P.f a.2.1

def payoff (P : Palette) (X : ℝ) (h : ℝ) (a : Two) (u v : ℝ) : ℝ :=
  P.ff a * (P.b X a.1 * P.b X a.2 +
    h * (clip (P.C a.1) u * clip (P.C a.2) v) +
    jitWeight X * (clip (P.C a.1 / jitter X) u * clip (P.C a.2 / jitter X) v))

def moment (P : Palette) (X : ℝ) (a : Style) (g : ℝ → ℝ) : ℝ :=
  ∫ z in band, P.fb X (P.atStyle z a) * g z

def charge (P : Palette) (X : ℝ) (d : ℝ) (a : Two) : ℝ :=
  Real.exp (d / 2) *
    (P.moment X a.1 (fun z => Real.exp (-z / 2)) * P.moment X a.2 (fun z => Real.exp (z / 2))) +
  Real.exp (-d / 2) *
    (P.moment X a.1 (fun z => Real.exp (z / 2)) * P.moment X a.2 (fun z => Real.exp (-z / 2)))

def reward {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (q : PPIdx) (x y i t : ℝ) (a : Two) : ℝ :=
  ∫ z, P.payoff X (i * hue χ q)
    (P.atStyle (z.1 - (t + x)) a.1, P.atStyle (z.1 + shift q - (t + y)) a.2)
    z.2.1 (rot (ppAngle θ q) z.2).1
    ∂R.strip q.1 (stripe x y q t)

def cellScore {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (x y i t : ℝ) (a : Two) : ℝ :=
  (∑ q ∈ patch S (y - x), weight q * P.reward X R χ q x y i t a) -
    P.charge X (y - x) a

def echoScore {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (ζ g x y i t : ℝ) (a : Two) : ℝ :=
  P.cellScore X R χ x y i t a + Real.exp (-g / 2) * (
    P.cellScore X R χ (x - g) y (ζ * i) t a +
    P.cellScore X R χ (y - g) x (ζ * i) t a.swap)

def sortedScore {S : Set Nat.Primes} {θ : Nat.Primes → ℝ}
    (P : Palette) (X : ℝ) (R : Tracks S θ) (χ : Color)
    (ζ g x y i t : ℝ) (a : Two) : ℝ :=
  if x < y then P.echoScore X R χ ζ g x y i t a
  else P.echoScore X R χ ζ g y x i t a.swap

end Palette

def mark (spin a b : Bool) : ℝ :=
  if spin = true ∧ a ≠ b then -1 else 1

def LayoutBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (spin : Bool)
    (P : Palette) (X U D c ζ g : ℝ) : Prop :=
  ∃ R : Tracks S θ,
    ∀ (n : ℕ) (s : Finset (Fin n)) (x m : Fin n → ℝ) (σ : Fin n → Bool),
    (∀ i ∈ s, x i ∈ Set.Icc 0 U) → Separated s x → (∀ i, 0 < m i) →
      ∀ (t : ℝ) (a : Fin n → Style),
        off s m (fun i j =>
          P.sortedScore X R χ ζ g (x i) (x j) (mark spin (σ i) (σ j)) t (a i, a j) +
          (width ^ 2 * c - X⁻¹ / 4)) ≤
          D * ∑ i ∈ s, m i ^ 2

def CellBound (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (spin : Bool)
    (P : Palette) (X U D c ζ : ℝ) : Prop :=
  ∃ T : ℝ, ∃ δ : ℝ, 0 < δ ∧
    ∀ p ∈ S, T < logp p → ∀ k : ℕ, 0 < k → |Real.cos (2 * k * θ p) - -ζ| < δ →
      LayoutBound S θ χ spin P X U D c ζ (2 * k * logp p)

def CellShort (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) : Prop :=
  ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4 * X ^ 4 → P.n ≤ Real.exp (2 * X) →
    ∀ ζ, ζ = 1 ∨ ζ = -1 → CellBound S θ χ true P X X (X ^ 10) 0 ζ

def CellLong (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (r : ℕ) : Prop :=
  ∀ c : ℝ, c < r → ∃ c' ≥ c, ∃ k : ℕ, 11 ≤ k ∧
    ∀ᶠ X in atTop, ∀ P : Palette, P.cap ≤ 4 * X ^ 4 → (∀ a, 2 * X ^ 4 ≤ P.c a) → P.n = 1 →
      CellBound S θ χ true P X (X ^ (k + 3)) (X ^ 10) 0 1 ∧
      CellBound S θ χ false P X (X ^ (k + 3)) (X ^ k) c' 1

structure CellTests (S : Set Nat.Primes) (θ : Nat.Primes → ℝ) (χ : Color) (r : ℕ) : Prop where
  raw : CellShort S θ clear
  twist : CellShort S θ χ
  long : CellLong S θ χ r

structure TraceAngle (p : Nat.Primes) (θ : ℝ) : Prop where
  large : 4 < p.val
  mem : θ ∈ Set.Icc 0 Real.pi
  integral : ∃ a : ℤ, 2 * Real.sqrt (p.val : ℝ) * Real.cos θ = a

end Window

namespace HW

def pointRank (E : WeierstrassCurve ℚ) : Cardinal.{0} := Module.rank ℤ E.toAffine.Point

def localFactor (E : WeierstrassCurve ℚ) (s : ℂ) (p : Nat.Primes) : ℂ :=
  letI : Fact (Nat.Prime (p : ℕ)) := ⟨p.property⟩
  let poly := (E.baseChange (Padic (p : ℕ))).localPolynomial (PadicInt (p : ℕ))
  (poly.eval₂ (Int.castRingHom ℂ) (((p : ℕ) : ℂ) ^ (-s)))⁻¹

def Euler (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 3 / 2 < s.re → HasProd (localFactor E s) (L s)

def IsLFunction (E : WeierstrassCurve ℚ) (L : ℂ → ℂ) : Prop :=
  Differentiable ℂ L ∧ Euler E L

def IsCompletion (E : WeierstrassCurve ℚ) (L Λ : ℂ → ℂ) : Prop :=
  IsLFunction E L ∧
  Differentiable ℂ Λ ∧
  (∃ N : ℕ, 0 < N ∧ ∀ s : ℂ, 0 < s.re →
    Λ s = (N : ℂ) ^ (s / 2) * (2 * (Real.pi : ℂ)) ^ (-s) * Complex.Gamma s * L s) ∧
  (∃ w : ℂ, (w = 1 ∨ w = -1) ∧ ∀ s : ℂ, Λ (2 - s) = w * Λ s)

def RankBound (E : WeierstrassCurve ℚ) : Prop :=
  ∀ L : ℂ → ℂ, IsLFunction E L →
    ∃ a : ℕ, analyticOrderAt L 1 = a ∧ pointRank E ≤ a

def EllipticRH (E : WeierstrassCurve ℚ) : Prop :=
  ∀ L Λ : ℂ → ℂ, IsCompletion E L Λ → ∀ s : ℂ, Λ s = 0 → s.re = 1

def Radial (E : WeierstrassCurve ℚ) : Prop :=
  ∃ L : ℂ → ℂ, Euler E L ∧
    (∀ s : ℂ, 1 < s.re → DifferentiableAt ℂ L s ∧ L s ≠ 0) ∧
    ∀ r : ℕ, (r : Cardinal) ≤ pointRank E →
      ∀ c : ℝ, c < r →
        ∀ᶠ x : ℝ in 𝓝[>] 0,
          c < x * (deriv L (1 + (x : ℂ)) / L (1 + (x : ℂ))).re

def CompletionExistence : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic → ∃ L Λ : ℂ → ℂ, IsCompletion E L Λ

def Arithmetic : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    RankBound E ∧ EllipticRH E ∧ Radial E

def Upper : Prop :=
  ∀ E : WeierstrassCurve ℚ, E.IsElliptic →
    (∃ L : ℂ → ℂ, IsLFunction E L ∧ ∀ L' : ℂ → ℂ, IsLFunction E L' → L' = L) ∧
    ∀ L : ℂ → ℂ, IsLFunction E L →
      (∀ s : ℂ, 1 < s.re → L s ≠ 0) ∧
      ∃ a : ℕ, analyticOrderAt L 1 = a ∧ pointRank E ≤ a

def lp (E : WeierstrassCurve ℚ) (p : Nat.Primes) : Polynomial ℤ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (E.baseChange (Padic p.val)).localPolynomial (PadicInt p.val)

def basePow (p : Nat.Primes) (s : ℂ) : ℂ := (p.val : ℂ) ^ (-s)

def den (E : WeierstrassCurve ℚ) (p : Nat.Primes) (s : ℂ) : ℂ :=
  (lp E p).eval₂ (Int.castRingHom ℂ) (basePow p s)

def Nice (E : WeierstrassCurve ℚ) (p : Nat.Primes) (θ : ℝ) : Prop :=
  ∀ s, den E p s =
    1 - ((2 * Real.sqrt p.val * Real.cos θ : ℝ) : ℂ) * basePow p s + p.val * (basePow p s) ^ 2

end HW

namespace HeckeWeil

structure Band where
  lo : ℝ
  hi : ℝ

def Band.len (I : Band) : ℝ := I.hi - I.lo
def Band.u (I : Band) : ℝ := Real.exp I.lo
def Band.mass (I : Band) : ℝ := Real.exp I.hi - I.u
def Band.Valid (I : Band) : Prop := I.lo < I.hi
def Band.sub (I J : Band) : Prop := J.lo ≤ I.lo ∧ I.hi ≤ J.hi
def Band.Apart (I J : Band) : Prop := I.hi ≤ J.lo ∨ J.hi ≤ I.lo
def Band.shift (I : Band) (c : ℝ) : Band := ⟨I.lo + c, I.hi + c⟩

structure Slot extends Band where
  w : ℝ

def Slot.r (s : Slot) : ℝ := s.w * s.len
def Slot.d (s : Slot) (fielddeg : ℝ) : ℝ := s.w / fielddeg * s.mass

namespace Win

def cell : Set ℝ := Set.Icc 0 1

structure IsTap (g : ℝ → ℝ) : Prop where
  measurable : Measurable g
  convex : ConvexOn ℝ cell g
  continuous : ContinuousOn g cell

def mom (r θ : ℝ) : ℝ × ℝ := (r, r * θ)
def polar (z : ℝ × ℝ) : ℝ × ℝ := (-Real.log z.1, z.2 / z.1)
def cone (S : Set ℝ) : Set (ℝ × ℝ) := {z | z = 0 ∨ (0 < z.1 ∧ z.2 / z.1 ∈ S)}
def energy (f : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ := z.1 * f (polar z)
def rear (f : ℝ → ℝ) (z : ℝ × ℝ) : ℝ := f z.2

namespace Phys

abbrev Plane := Fin 2 → ℝ

def density (x : ℝ) : ℝ := 2 / (Real.pi * (1 + x ^ 2) ^ 2)

def ray (r x : ℝ) : Plane := ![r * x, r]

structure Cell where
  a : ℝ
  b : ℝ
  slope : b ≠ 0

def Cell.coord (c : Cell) (y : ℝ) : ℝ := c.a + c.b * y
def Cell.interval (c : Cell) : Set ℝ := c.coord '' Set.Ioo 0 1
def Cell.lift (c : Cell) (r y : ℝ) : Plane := ray r (c.coord y)
def Cell.jac (c : Cell) (y : ℝ) : ℝ := |c.b| * density (c.coord y)

def Cell.tangent (c : Cell) : Plane →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap {
    toFun := fun z => (z 0 - c.a * z 1) / c.b
    map_add' := fun x y => by simp only [Pi.add_apply]; ring
    map_smul' := fun t x => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring
  }

def seg (z : Plane) : ℝ := |z 0| + |z 1|

def IsHP (f : Plane → ℝ) : Prop :=
  (∀ x y : Plane, f (x + y) ≤ f x + f y) ∧
  (∀ (t : ℝ) (x : Plane), 0 ≤ t → f (t • x) = t * f x)

structure Fold where
  D : Plane → ℝ
  Y : Plane → ℝ
  regularD : IsHP D
  regularY : IsHP Y
  nonnegY : ∀ z, 0 ≤ Y z
  upperY : ∀ z, Y z ≤ seg z
  K : ℝ
  K_nonneg : 0 ≤ K
  defect : ∀ x y : Plane, |Y (x + y) - Y x - Y y| ≤ K * (D x + D y - D (x + y))
  n : ℕ
  chart : Fin n → Cell
  disjoint : Pairwise fun i j => Disjoint (chart i).interval (chart j).interval
  d : Fin n → (Plane →L[ℝ] ℝ)
  different : Function.Injective d
  le : ∀ i z, d i z ≤ D z
  hits : ∀ i {r y : ℝ}, 0 ≤ r → y ∈ cell → D ((chart i).lift r y) = d i ((chart i).lift r y)
  lifts : ∀ i {r y : ℝ}, 0 ≤ r → y ∈ cell → Y ((chart i).lift r y) = r * y
  mass : Fin n → ℝ
  mass_nonneg : ∀ i, 0 ≤ mass i
  mass_le : ∀ i y, y ∈ cell → mass i ≤ (chart i).jac y

end Phys
end Win
end HeckeWeil

end Conjectures.Bsd.ErUpperMegaA
