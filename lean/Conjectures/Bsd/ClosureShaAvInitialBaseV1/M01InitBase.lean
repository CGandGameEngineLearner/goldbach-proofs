import Mathlib
import Conjectures.Bsd.ClosureShaAvArenaV2

/-!
ClosureShaAvInitialBaseV1 part 1/7 (15 spec modules).

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvInitialBaseV1

-- === BEGIN OAI.NumberTheory.RankCircuits.Place (SHIM -> CoarseV1) ===
namespace OAI.NumberTheory.RankCircuits
abbrev Cp (p : Nat.Primes) : Type := Conjectures.Bsd.ShaAvCoarseV1.Cp p
abbrev Arch (K : Type*) [Field K] := Conjectures.Bsd.ShaAvCoarseV1.Arch K
abbrev FinEmb (K : Type*) [Field K] (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace (K : Type*) [Field K] := Σ p : Nat.Primes, FinEmb K p
abbrev Place (K : Type*) [Field K] := Conjectures.Bsd.ShaAvCoarseV1.Place K
abbrev Place.arch {K : Type*} [Field K] := @Conjectures.Bsd.ShaAvCoarseV1.Place.arch K _
abbrev Place.fin {K : Type*} [Field K] := @Conjectures.Bsd.ShaAvCoarseV1.Place.fin K _
end OAI.NumberTheory.RankCircuits
-- === END OAI.NumberTheory.RankCircuits.Place ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Place.Height (SHIM -> CoarseV1) ===
namespace OAI.NumberTheory.RankCircuits
abbrev Place.abs {K : Type*} [Field K] (v : Place K) : AbsoluteValue K ℝ :=
  match v with
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e => (NormedField.toAbsoluteValue _).comp e.2.injective
end OAI.NumberTheory.RankCircuits
-- === END OAI.NumberTheory.RankCircuits.Place.Height ===

-- === BEGIN OAI.Algebra.Order.MultiplicationBounds ===
section
/-! Multiplicative bounds obtained by comparing one factor with (1). -/

section

namespace OAI.OrderedMultiplication

variable {M : Type*} [MonoidWithZero M] [Preorder M] {a b : M}

theorem mul_le_one_of_nonneg_right [MulPosMono M]
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b ≤ 1) : a * b ≤ 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans hb

theorem mul_lt_one_of_left_lt [PosMulMono M]
    (ha₀ : 0 ≤ a) (ha : a < 1) (hb : b ≤ 1) : a * b < 1 :=
  (mul_le_of_le_one_right ha₀ hb).trans_lt ha

theorem mul_lt_one_of_right_lt [MulPosMono M]
    (ha : a ≤ 1) (hb₀ : 0 ≤ b) (hb : b < 1) : a * b < 1 :=
  (mul_le_of_le_one_left hb₀ ha).trans_lt hb

end OAI.OrderedMultiplication
end
end
-- === END OAI.Algebra.Order.MultiplicationBounds ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta (SIG-ONLY) ===
namespace OAI.NumberTheory.ExtendedRiemannHypothesis
open NumberField IsDedekindDomain
def dedekindZeta (K : Type) [Field K] [NumberField K] (s : ℂ) : ℂ :=
  LSeries (fun n => (Nat.card {I : Ideal (𝓞 K) // I.absNorm = n} : ℂ)) s
structure IsContinuation (K : Type) [Field K] [NumberField K] (g : ℂ → ℂ) : Prop where
  entire : Differentiable ℂ g
  one_ne_zero : g 1 ≠ 0
  eqOn : ∀ s : ℂ, 1 < s.re → g s = (s - 1) * dedekindZeta K s
def meromorphicZeta (g : ℂ → ℂ) (s : ℂ) : ℂ := g s / (s - 1)
end OAI.NumberTheory.ExtendedRiemannHypothesis
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.DedekindZeta ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.EulerFactors ===
section
/-!
# Corollary 1.2: strip divisors of Hecke and Artin L-functions

These statements include
existence of the meromorphic continuations to ℂ, with the Euler products
at Re s > 1 (taken to define the L-functions there). We formulate the
results also with any finite set of factors omitted.

* `HeckeCriticalStrip`: For all finite-order Hecke characters over any number
  field, every zero of the Hecke L-function in the open critical strip
  is on the critical line. We use the idèlic definition: continuous
  characters on the idèles trivial on the principal idèles.
* `ArtinCriticalStrip`: For every finite-dimensional complex representation
  of the Galois group of a finite Galois extension of number fields,
  every zero **or pole** of the Artin L-function in the open critical
  strip is on the critical line.

We work with meromorphic functions in normal form (value 0 assigned
at poles; true value at removable singularities). This way we have
uniqueness as functions. We express the conclusion directly: analytic
and nonzero at all off-line points in the strip.

All number fields and representations in universe `Type`, as for the
critical-line statement `CriticalLine`.
-/

section

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis

open NumberField IsDedekindDomain
open scoped Classical

/-- Nonzero prime ideal of a number field. -/
abbrev FinitePrime (K : Type) [Field K] [NumberField K] :=
  HeightOneSpectrum (𝓞 K)

variable {K : Type} [Field K] [NumberField K]

/-- The Euler product, optionally omitting any finite set of factors,
and meromorphic continuation. Here `D` gives the denominators, i.e.,
the Euler factors are `(D v s)⁻¹`. -/
structure IsLFunction (D : FinitePrime K → ℂ → ℂ) (S : Finset (FinitePrime K))
    (L : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn L Set.univ
  euler (s : ℂ) (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (D v s)⁻¹) (L s)
  ne (s : ℂ) (hs : 1 < s.re) : L s ≠ 0

/-- No zero or pole in the open strip off the critical line. -/
def RegularOffCriticalLine (L : ℂ → ℂ) : Prop :=
  ∀ s : ℂ, 0 < s.re → s.re < 1 → s.re ≠ 1 / 2 → AnalyticAt ℂ L s ∧ L s ≠ 0

/-! ## Hecke -/

/-- The idèle group, units in the adèle ring. -/
abbrev Ideles (K : Type) [Field K] [NumberField K] := (AdeleRing (𝓞 K) K)ˣ

/-- Data of a finite-order Hecke character.

As the domain is a group, the image of the character lands automatically
in the nonzero complex numbers. -/
structure HeckeCharacter (K : Type) [Field K] [NumberField K] where
  character : Ideles K →ₜ* ℂ
  principal (x : Kˣ) : character (Units.map
    (algebraMap K (AdeleRing (𝓞 K) K)).toMonoidHom x) = 1
  finite_order : ∃ n : ℕ, 0 < n ∧ ∀ x, character x ^ n = 1

/-- Include the multiplicative group of the local field into the idèles. -/
def ideleSingle (v : FinitePrime K) : (v.adicCompletion K)ˣ →* Ideles K :=
  Units.map {
    toFun := fun x =>
      (1, RestrictedProduct.mulSingle (HeightOneSpectrum.adicCompletionIntegers K) v x)
    map_one' := Prod.ext rfl (RestrictedProduct.mulSingle_one _ v)
    map_mul' := fun _ _ => Prod.ext (one_mul _).symm (RestrictedProduct.mulSingle_mul _ v _ _) }

/-- Trivial on the local units. -/
def IsUnramifiedAt (χ : HeckeCharacter K) (v : FinitePrime K) : Prop :=
  ∀ x : (v.adicCompletion K)ˣ, Valued.v x.val = 1 → χ.character (ideleSingle v x) = 1

/-- The genuine Euler denominators, for *every* choice of uniformizer
(local valuation written multiplicatively, a uniformizer having
valuation `WithZero.exp (-1 : ℤ)`). -/
structure HasHeckeEulerFactors (χ : HeckeCharacter K) (D : FinitePrime K → ℂ → ℂ) : Prop where
  exists_uniformizer (v : FinitePrime K) :
    ∃ x : (v.adicCompletion K)ˣ, Valued.v x.val = WithZero.exp (-1 : ℤ)
  formula (v : FinitePrime K) (x : (v.adicCompletion K)ˣ)
    (h : Valued.v x.val = WithZero.exp (-1 : ℤ)) (s : ℂ) :
    D v s = if IsUnramifiedAt χ v then
      1 - χ.character (ideleSingle v x) * (v.asIdeal.absNorm : ℂ) ^ (-s) else 1

/-- Hecke part of Corollary 1.2. -/
def HeckeCriticalStrip : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (χ : HeckeCharacter K),
    ∃ D, HasHeckeEulerFactors χ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → AnalyticAt ℂ L s) ∧ RegularOffCriticalLine L

/-! ## Artin -/

section

variable {F : Type} [Field F] [NumberField F] [Algebra K F]
variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Invariants of the inertia subgroup. -/
def inertiaInvariants (ρ : Representation ℂ Gal(F/K) V)
    (w : FinitePrime F) : Submodule ℂ V :=
  Representation.invariants (ρ.comp (w.asIdeal.inertia Gal(F/K)).subtype)

variable [IsGalois K F]

/-- Euler denominators via determinant on inertia invariants. This
requires the formula (and existence of the restriction of `ρ g`) for
every choice of prime and arithmetic Frobenius element. -/
structure HasArtinEulerFactors (ρ : Representation ℂ Gal(F/K) V) (D : FinitePrime K → ℂ → ℂ) :
    Prop where
  exists_prime (v : FinitePrime K) : ∃ w : FinitePrime F, w.asIdeal.LiesOver v.asIdeal
  exists_frobenius (w : FinitePrime F) : ∃ g : Gal(F/K), IsArithFrobAt (𝓞 K) g w.asIdeal
  formula (v : FinitePrime K) (w : FinitePrime F) (hw : w.asIdeal.LiesOver v.asIdeal)
    (g : Gal(F/K)) (hg : IsArithFrobAt (𝓞 K) g w.asIdeal) :
    ∃ h : ∀ x ∈ inertiaInvariants ρ w, ρ g x ∈ inertiaInvariants ρ w, ∀ s : ℂ,
      D v s = LinearMap.det
        (1 - ((v.asIdeal.absNorm : ℂ) ^ (-s)) • (ρ g).restrict h)

end

/-- Artin part of Corollary 1.2. -/
def ArtinCriticalStrip : Prop :=
  ∀ (K F : Type) [Field K] [Field F] [NumberField K] [NumberField F]
    [Algebra K F] [IsGalois K F]
    (V : Type) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (ρ : Representation ℂ Gal(F/K) V),
    ∃ D, HasArtinEulerFactors ρ D ∧ ∀ S, ∃ L, IsLFunction D S L ∧ RegularOffCriticalLine L

end OAI.NumberTheory.ExtendedRiemannHypothesis
end
end
end
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.LFunction.EulerFactors ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band ===
section
/-!
# Bands

Finite unions of nondegenerate closed intervals in the positive reals, with a chosen
partition into intervals (allowed to touch at endpoints). These are used for the
regular bands of Definition a:regular and as frequency sets of low signals.
-/

section
noncomputable section

open Set

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- A band, with its partition. -/
structure Band where
  intervals : Finset (ℝ × ℝ)
  pos : ∀ i ∈ intervals, 0 < i.1
  lt : ∀ i ∈ intervals, i.1 < i.2
  separated : ∀ i ∈ intervals, ∀ j ∈ intervals, i ≠ j → i.2 ≤ j.1 ∨ j.2 ≤ i.1

namespace Band

variable (B : Band)

/-- Underlying set, union of the closed intervals. -/
def carrier : Set ℝ := ⋃ i ∈ B.intervals, Icc i.1 i.2

/-- Number of intervals in the partition. -/
def card : ℕ := B.intervals.card

/-- Length in log coordinates. -/
def logLength : ℝ := ∑ i ∈ B.intervals, (Real.log i.2 - Real.log i.1)

/-- The closed intervals cover all positive numbers up to dilation by powers of `r`. -/
def Covers (r : ℝ) : Prop := ∀ x : ℝ, 0 < x → ∃ n : ℤ, x * r ^ n ∈ B.carrier

/-- Fundamental band: covering + exact logarithmic length. -/
structure Fundamental (r : ℝ) : Prop where
  covers : B.Covers r
  length : B.logLength = Real.log r

lemma mem_carrier {x : ℝ} : x ∈ B.carrier ↔ ∃ i ∈ B.intervals, x ∈ Icc i.1 i.2 := by
  simp only [carrier, mem_iUnion, exists_prop]

lemma interval_subset {i} (hi : i ∈ B.intervals) : Icc i.1 i.2 ⊆ B.carrier :=
  fun _ hx ↦ B.mem_carrier.mpr ⟨i, hi, hx⟩

lemma pos_of_mem {x} (hx : x ∈ B.carrier) : 0 < x := by
  obtain ⟨i, hi, h⟩ := B.mem_carrier.mp hx
  exact (B.pos i hi).trans_le h.1

lemma isCompact : IsCompact B.carrier :=
  B.intervals.finite_toSet.isCompact_biUnion fun _ _ ↦ isCompact_Icc

lemma finite_primes (s : ℝ) : {p : Nat.Primes | s * p.val ∈ B.carrier}.Finite := by
  by_cases hs : 0 < s
  · obtain ⟨a, ha⟩ := B.isCompact.bddAbove
    obtain ⟨n, hn⟩ := exists_nat_gt (a / s)
    refine ((Set.finite_Iic n).preimage Nat.Primes.coe_nat_injective.injOn).subset ?_
    intro p hp
    change p.val ≤ n
    exact_mod_cast ((le_div_iff₀' hs).mpr (ha hp)).trans hn.le
  · refine Set.finite_empty.subset ?_
    intro p hp
    exact ((B.pos_of_mem hp).not_ge
      (mul_nonpos_of_nonpos_of_nonneg (not_lt.mp hs) (Nat.cast_nonneg _))).elim

/-- Primes whose scaled value lies in the band. -/
def primes (s : ℝ) : Finset Nat.Primes := (B.finite_primes s).toFinset

lemma mem_primes {s : ℝ} {p : Nat.Primes} :
    p ∈ B.primes s ↔ s * p.val ∈ B.carrier := by
  simp [primes]

/-- Total prime weight in band at scale `s`. -/
def weight (s : ℝ) (w : Nat.Primes → ℝ) : ℝ := ∑ p ∈ B.primes s, w p

end Band

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
end
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Band ===

-- === BEGIN OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet ===
section
/-!
# Prime-weight Dirichlet series: analytic interface

Following the reduction chapter 'A persistent excess of primes'.

Convention: `w p` **includes** all weights, in particular
`(p - 1) / p ^ 2 * log p`. Thus our basic Dirichlet series is

`D(z) = ∑ p, w p * p ^ (1-z)`.

It is enough to continue this to the open half-plane `1/2 < re z`.
We need no growth estimates at infinity; we will shift only across
bounded rectangles.
-/

noncomputable section

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.Primes

/-- The residue function `r` of a prime-weight Dirichlet series in
the half-plane of interest. More precisely, we exhibit a meromorphic
continuation `F` with at most simple poles. At poles `F` returns the
regular part (constant term); this convention is convenient for
taking linear combinations. -/
def HasResidues (w : Nat.Primes → ℂ) (r : ℂ → ℂ) : Prop :=
  ∃ F : ℂ → ℂ,
    (∀ z : ℂ, 1 / 2 < z.re → AnalyticAt ℂ (fun s => F s - r z / (s - z)) z) ∧
    (∀ z : ℂ, 1 < z.re → r z = 0 ∧
      HasSum (fun p => w p * Complex.exp ((1 - z) * ↑(Real.log p.val))) (F z))

open scoped Classical in
/-- Analytic properties of prime weights. The main term on the
boundary is normalized here with the field degree `d`. -/
structure PrimeAnalytic (w : Nat.Primes → ℝ) (r : ℂ → ℂ) (d : ℕ) : Prop where
  hasResidues : HasResidues (fun p => w p) r
  boundary (z : ℂ) (hz : z.re = 1) : r z = if z = 1 then 1 / (d : ℂ) else 0
  nonneg (p) : 0 ≤ w p
  le (p) : w p ≤ Real.log p.val / p.val

/-- The numerical weight `d_p log p` from the local tensor estimate. -/
def dLog (p : Nat.Primes) : ℝ := ((p.val : ℝ) - 1) / p.val ^ 2 * Real.log p.val

end OAI.NumberTheory.ExtendedRiemannHypothesis.Primes
end
end
-- === END OAI.NumberTheory.ExtendedRiemannHypothesis.Primes.Dirichlet ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Analytic.PNT (SIG-ONLY) ===
namespace OAI.NumberTheory.RankCircuits.PNT
open Filter Real
def logp (p : Nat.Primes) : ℝ := log p.val
def W (x : ℝ) : ℝ := ∑' p : Nat.Primes, if logp p ≤ x then logp p else 0
def Basic : Prop := (fun x => W x - exp x) =o[atTop] exp
def Effective : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ x : ℝ, 0 ≤ x → |W x - exp x| ≤ C * exp (x / 2) * (1 + x) ^ 2
end OAI.NumberTheory.RankCircuits.PNT
-- === END OAI.NumberTheory.RankCircuits.Analytic.PNT ===

-- === BEGIN OAI.NumberTheory.RankCircuits.GWidth ===
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

open ProbabilityTheory
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

def gwidth (s : Finset E) : ℝ :=
  Real.sqrt (2 * Real.pi) * ∫ g, ⨆ x : s, ⟪(x:E),g⟫ ∂(stdGaussian E)

end OAI.NumberTheory.RankCircuits
end
end
end
-- === END OAI.NumberTheory.RankCircuits.GWidth ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Momentum.Defs ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Momentum
open MeasureTheory ProbabilityTheory
open scoped ENNReal RealInnerProductSpace

/-- Uniform measure on the interval (0,1]. -/
def intervalLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)

/-- Rayleigh radius from a uniform variable by inverse tail. -/
def rayleigh (u : ℝ) : ℝ := Real.sqrt (-2 * Real.log u)

/-- Radial mixing law for ν. -/
def radialLaw (t : ℝ) : Measure ℝ :=
  ENNReal.ofReal (2 / t) • Measure.sum fun n : ℕ =>
    intervalLaw.map fun u => t * rayleigh u / (n + (1 : ℝ))

/-- Inverse radial coordinate formula for Λ. -/
def scaleInv (r : ℝ) : ℝ := Real.sqrt (2 * Real.pi) / r

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E]

/-- Scale standard Gaussians according to the given law,
discarding any mass at zero. -/
def blend (law : Measure ℝ) : Measure E :=
  (((stdGaussian E).prod law).map (fun p : E × ℝ => p.2 • p.1)).restrict {0}ᶜ

/-- Momentum at positive scale t. Its hinge integral at x, test
`max 0 (⟪x,z⟫ - a)` with a > 0, is
`‖x‖ * -log (1 - exp (-a/(t*‖x‖)))`. -/
def ν (t : ℝ) : Measure E :=
  blend E (radialLaw t)

/-- Homogeneous limiting momentum. -/
def Λ : Measure E :=
  (((stdGaussian E).prod (volume.restrict (Set.Ioi 0))).map
    (fun p : E × ℝ => scaleInv p.2 • p.1)).restrict {0}ᶜ

end OAI.NumberTheory.RankCircuits.Momentum
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Momentum.Defs ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Ports ===
section
section

namespace OAI.NumberTheory.RankCircuits

open Finset
open scoped BigOperators

/-- Permutation-labelled regular connected loopless multigraph on n vertices. -/
structure PortGraph (n D : ℕ) where
  perm : Fin D → Equiv.Perm (Fin n)
  symmetric (i j : Fin n) :
    #{k | perm k i = j} = #{k | perm k j = i}
  loopless (k : Fin D) (i : Fin n) : perm k i ≠ i
  connected (i j : Fin n) :
    Relation.ReflTransGen (fun x y => ∃ k, perm k x = y) i j

/-- Any class of finite tables. -/
abbrev TableClass := ∀ (S : Type) [Fintype S], (S → S → ℝ) → Prop

def PortGraph.Expands {n D : ℕ} (G : PortGraph n D) (admiss : TableClass) (C : ℝ) : Prop :=
  ∀ (S : Type) [Fintype S] (d : S → S → ℝ), admiss S d → ∀ f : Fin n → S,
    (𝔼 i, 𝔼 j, d (f i) (f j) ^ 2) ≤ C * 𝔼 i, 𝔼 k, d (f i) (f (G.perm k i)) ^ 2

def Ports (admiss : TableClass) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ D : ℕ, 0 < D ∧ ∀ K : ℕ, ∃ k ≥ K,
    ∃ G : PortGraph (2 ^ k) D, G.Expands admiss C

def NoPorts (admiss : TableClass) : Prop := ¬ Ports admiss

end OAI.NumberTheory.RankCircuits
end
end
-- === END OAI.NumberTheory.RankCircuits.Ports ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Scene ===
section
section

noncomputable section

namespace OAI.NumberTheory.RankCircuits

/-- Flat extended by the horizontal dimension (first coordinate). -/
abbrev FloorSpace (E : Type) := WithLp 2 (ℝ × E)

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

structure Scene where
  Y : Type
  [zero : Zero Y]
  [scale : SMul ℝ Y]
  IsApt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] : (E → Y) → Prop
  map_zero {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E → Y} : IsApt a → a 0 = 0
  map_smul {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {a : E → Y} : IsApt a → ∀ {t : ℝ}, 0 ≤ t →
      ∀ v, a (t • v) = t • a v
  sub {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [FiniteDimensional ℝ F] {a : E → Y} : IsApt a →
      ∀ f : F →ₗᵢ[ℝ] E, IsApt (a ∘ f)
  cover (y : Y) : ∃ a : ℝ → Y, IsApt a ∧ ∃ x, a x = y

namespace Scene

instance instSceneZero (S : Scene) : Zero S.Y := S.zero
instance instSceneScale (S : Scene) : SMul ℝ S.Y := S.scale

abbrev Site (S : Scene) := ℝ × S.Y

/-- An apartment. -/
structure Apt (S : Scene) (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] where
  y : E → S.Y
  property : S.IsApt y

variable {S : Scene}

/-- Core line. -/
def core (S : Scene) (r : ℝ) : S.Site := (r, 0)


/-- Horizontal translation. -/
def shift (r : ℝ) (x : S.Site) : S.Site := (x.1 + r, x.2)

/-- Unit horizontal vector. -/
def up (E : Type) [Zero E] : FloorSpace E := WithLp.toLp 2 (1,0)

/-- Pack coordinates. -/
abbrev xy {E : Type} (r : ℝ) (v : E) : FloorSpace E := WithLp.toLp 2 (r,v)

namespace Apt

def site (a : S.Apt E) (v : FloorSpace E) : S.Site := (v.fst, a.y v.snd)

def sub (a : S.Apt E) (f : F →ₗᵢ[ℝ] E) : S.Apt F :=
  ⟨a.y ∘ f, S.sub a.property f⟩

@[simp] theorem y_zero (a : S.Apt E) : a.y 0 = 0 := S.map_zero a.property

theorem y_smul (a : S.Apt E) {t : ℝ} (ht : 0 ≤ t) (v) :
    a.y (t • v) = t • a.y v :=
  S.map_smul a.property ht _

@[simp] theorem site_zero (a : S.Apt E) : a.site 0 = 0 :=
  Prod.ext rfl a.y_zero

theorem site_smul (a : S.Apt E) {t : ℝ} (ht : 0 ≤ t) (v) :
    a.site (t • v) = t • a.site v :=
  Prod.ext rfl (a.y_smul ht _)

theorem site_xy (a : S.Apt E) (r v) : a.site (xy r v) = (r,a.y v) := rfl

@[simp] theorem site_xy_zero (a : S.Apt E) (r) : a.site (xy r 0) = S.core r :=
  Prod.ext rfl a.y_zero


theorem site_shift (a : S.Apt E) (v r) :
    a.site (v + r • up E) = shift r (a.site v) := by
  simp [site, up, shift]

end Apt

omit [FiniteDimensional ℝ E] in
@[simp] theorem smul_up (r : ℝ) : r • up E = xy r 0 := by
  simp [xy, up, ← WithLp.toLp_smul]

theorem exists_y (y : S.Y) : ∃ (a : S.Apt ℝ) (v : ℝ), a.y v = y := by
  obtain ⟨a, h, v, hv⟩ := S.cover y
  exact ⟨⟨a,h⟩,v,hv⟩

theorem exists_site (x : S.Site) : ∃ (a : S.Apt ℝ), ∃ v, a.site v = x := by
  obtain ⟨a, v, hv⟩ := exists_y x.2
  exact ⟨a, xy x.1 v, Prod.ext rfl hv⟩

instance : Nonempty (S.Apt ℝ) := ⟨(exists_y (0:S.Y)).choose⟩

@[simp] theorem core_zero : S.core 0 = 0 := rfl

@[simp] theorem shift_core (r s : ℝ) : shift r (S.core s) = S.core (s+r) := rfl

@[simp] theorem shift_zero (x : S.Site) : shift 0 x = x := Prod.ext (add_zero _) rfl

theorem shift_shift (r s : ℝ) (x : S.Site) :
    shift s (shift r x) = shift (r+s) x :=
  Prod.ext (add_assoc ..) rfl


theorem smul_core {t : ℝ} (ht : 0 ≤ t) (s : ℝ) :
    t • S.core s = S.core (t*s) := by
  let a : S.Apt ℝ := Classical.ofNonempty
  rw [← a.site_xy_zero, ← a.site_smul ht, ← a.site_xy_zero]
  simp [xy, ← WithLp.toLp_smul]

theorem smul_shift (t r : ℝ) (x : S.Site) :
    t • shift r x = shift (t*r) (t • x) :=
  Prod.ext (mul_add ..) rfl

@[simp] theorem one_smul_site (x : S.Site) : (1:ℝ) • x = x := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul zero_le_one, one_smul]

@[simp] theorem zero_smul_site (x : S.Site) : (0:ℝ) • x = 0 := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul le_rfl, zero_smul, a.site_zero]

theorem mul_smul_site {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x : S.Site) :
    (s*t) • x = s • t • x := by
  obtain ⟨a, v, rfl⟩ := exists_site x
  rw [← a.site_smul (mul_nonneg hs ht), mul_smul, a.site_smul hs, a.site_smul ht]


/-- A nominal distance. -/
inductive Step : S.Site → S.Site → ℝ → Prop where
  | apt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a : S.Apt E) (p q : FloorSpace E) : Step (a.site p) (a.site q) (dist p q)

theorem Step.nonneg {x y : S.Site} {r} (h : Step x y r) : 0 ≤ r := by
  cases h; exact dist_nonneg

theorem Step.refl (x : S.Site) : Step x x 0 := by
  obtain ⟨a,v,rfl⟩ := exists_site x
  simpa using apt a v v

theorem Step.symm {x y : S.Site} {r} (h : Step x y r) : Step y x r := by
  cases h with
  | apt a p q =>
    rw [dist_comm]
    exact apt a q p

/-- Nominal interpolation: 0,1,t. -/
inductive Mix (t : ℝ) : S.Site → S.Site → S.Site → Prop where
  | apt {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    (a : S.Apt E) (p q : FloorSpace E) :
      Mix t (a.site p) (a.site q) (a.site ((1-t) • p + t • q))

theorem Mix.refl (t : ℝ) (x : S.Site) : Mix t x x x := by
  obtain ⟨a,v,rfl⟩ := exists_site x
  simpa [← add_smul] using apt (t:=t) a v v


theorem Step.horiz (y : S.Y) (p q : ℝ) : Step (p,y) (q,y) (dist p q) := by
  obtain ⟨a,v,rfl⟩ := exists_y y
  have := apt a (xy p v) (xy q v)
  rw [WithLp.prod_dist_eq_of_L2] at this
  simpa [Apt.site, xy, Real.sqrt_sq dist_nonneg] using this

theorem Step.core (p q : ℝ) : Step (S.core p) (S.core q) (dist p q) :=
  Step.horiz 0 p q

theorem Mix.horiz (y : S.Y) (t p q : ℝ) : Mix t (p,y) (q,y) ((1-t)*p+t*q,y) := by
  obtain ⟨a,v,rfl⟩ := exists_y y
  simpa [Apt.site, xy, ← add_mul] using apt (t:=t) a (xy p v) (xy q v)

theorem Mix.core (t p q : ℝ) :
    Mix t (S.core p) (S.core q) (S.core ((1-t)*p+t*q)) :=
  Mix.horiz 0 t p q

end Scene

end OAI.NumberTheory.RankCircuits
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Scene ===

-- === BEGIN OAI.NumberTheory.RankCircuits.Spectrum.Cell ===
section
section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectrum

open Set Filter Topology
open scoped Pointwise RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A strict halfspace; for zero normal, all or nothing. -/
def half (x : E) (b : ℝ) : Set E := {k | ⟪x, k⟫ < b}

/-- An open polyhedron, containing or at positive distance from zero. -/
inductive IsCell : Set E → Prop
| univ : IsCell univ
| empty : IsCell ∅
| cut {U : Set E} (h : IsCell U) (x : E) (b : ℝ) (hx : x ≠ 0) (hok : 0 ∈ U → b ≠ 0) :
    IsCell (U ∩ half x b)

@[simp] lemma mem_half {x k : E} {b : ℝ} : k ∈ half x b ↔ ⟪x, k⟫ < b := Iff.rfl

variable {U V : Set E}

lemma IsCell.inter_half (h : IsCell U) (x : E) (b : ℝ) (hok : 0 ∈ U → b ≠ 0) :
    IsCell (U ∩ half x b) := by
  by_cases hx : x = 0
  · by_cases hb : 0 < b <;> simp [half, hx, hb, h, IsCell.empty]
  · exact h.cut _ _ hx hok

lemma isCell_half (x : E) {b : ℝ} (hb : b ≠ 0) : IsCell (half x b) := by
  simpa using IsCell.univ.inter_half x b (fun _ => hb)

lemma IsCell.inter (h : IsCell U) (g : IsCell V) : IsCell (U ∩ V) := by
  induction g with
  | univ => simpa using h
  | empty => simp [IsCell.empty]
  | cut _ x b hx hok ih =>
    rw [← inter_assoc]
    exact ih.cut _ _ hx (fun h0 => hok h0.2)

lemma IsCell.isOpen (h : IsCell U) : IsOpen U := by
  induction h with
  | univ => exact isOpen_univ
  | empty => exact isOpen_empty
  | cut _ _ _ _ _ ih => exact ih.inter (isOpen_lt (by fun_prop) continuous_const)

lemma IsCell.closedAt_zero (h : IsCell U) : 0 ∈ closure U → 0 ∈ U := by
  induction h with
  | univ => simp
  | empty => simp
  | cut _ x b _ hok ih =>
    intro h0
    have hU := ih (closure_mono inter_subset_left h0)
    refine ⟨hU, ?_⟩
    have : (0 : E) ∈ {k | ⟪x, k⟫ ≤ b} :=
      closure_minimal (fun _ hk => le_of_lt (mem_half.mp hk))
        (isClosed_le (show Continuous (inner ℝ x) from by fun_prop) continuous_const) (closure_mono inter_subset_right h0)
    simp only [mem_ofPred_eq, mem_half, inner_zero_right] at *
    exact lt_of_le_of_ne this (hok hU).symm

lemma IsCell.convex (h : IsCell U) : Convex ℝ U := by
  induction h with
  | univ => exact convex_univ
  | empty => exact convex_empty
  | cut _ x _ _ _ ih =>
    exact ih.inter (convex_halfSpace_lt ⟨inner_add_right x, fun _ _ => inner_smul_right ..⟩ _)

lemma half_smul (x : E) (b : ℝ) {t : ℝ} (ht : 0 < t) :
    t • half x b = half x (t * b) := by
  ext k
  obtain ⟨k,rfl⟩ := show ∃ y, t • y = k from ⟨t⁻¹ • k, smul_inv_smul₀ ht.ne' _⟩
  rw [smul_mem_smul_set_iff₀ ht.ne', mem_half, mem_half,
    inner_smul_right, mul_lt_mul_iff_right₀ ht]

lemma IsCell.smul (h : IsCell U) {t : ℝ} (ht : 0 < t) : IsCell (t • U) := by
  induction h with
  | univ => rw [smul_set_univ₀ ht.ne']; exact .univ
  | empty => rw [smul_set_empty]; exact .empty
  | cut _ x b hx hok ih =>
    rw [smul_set_inter₀ ht.ne', half_smul _ _ ht]
    apply ih.cut _ _ hx
    intro h0; apply mul_ne_zero ht.ne'; apply hok
    rw [← smul_mem_smul_set_iff₀ ht.ne', smul_zero]
    exact h0

end OAI.NumberTheory.RankCircuits.Spectrum
end
end
end
-- === END OAI.NumberTheory.RankCircuits.Spectrum.Cell ===

-- === BEGIN OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===
section
/-!
# Adelic averaging by embeddings

For algebraic K/ℚ, `Emb K` indexes places with multiplicities: all embeddings at
infinity and at each rational prime. We use embeddings rather than places so one
may work in a fixed normed, algebraically closed field (`closureAt`; also its completion
`completedAt`) for each rational place. In particular finite restriction only
needs counting embeddings.

`Emb.mean K` integrates real place costs with the usual height normalization,
without having to keep track of number field of definition. It is positive on data
dominated by a summable function downstairs on places of ℚ (`Emb.light`).
We only need finite additivity and agreement on number fields.
We use no σ-additivity, to allow arbitrary bounded functions on embeddings over
a rational place without measurability hypotheses. Nor do we assume any Galois
invariance on such arbitrary functions.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.Arith

section

-- Kept local; one may re-enable in client code.
lemma primes_fact (p : Nat.Primes) : Fact p.val.Prime := ⟨p.2⟩
local instance instPrimesFact (p : Nat.Primes) : Fact p.val.Prime := primes_fact p

/-- Algebraic closure of the corresponding completion of ℚ.
Reduces to `ℂ`/`PadicAlgCl` when the place has constructor form. -/
abbrev closureAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => PadicAlgCl p.val

/-- Completed algebraic closure; reduces to `ℂ`/`PadicComplex`.
As usual with Mathlib's completion, watch out for diamonds for `SMul ℚ` and
`Algebra ℤ`. E.g., `eval₂` with `Int.castRingHom` may work better than `aeval`
for integer coefficients. -/
abbrev completedAt : Option Nat.Primes → Type
  | none => ℂ
  | some p => ℂ_[p.val]

section
variable (p : Option Nat.Primes)

instance : NontriviallyNormedField (closureAt p) := by cases p <;> infer_instance
instance : NontriviallyNormedField (completedAt p) := by cases p <;> infer_instance

instance : CharZero (closureAt p) := by cases p <;> infer_instance
instance : CharZero (completedAt p) := by cases p <;> infer_instance

instance : IsAlgClosed (closureAt p) := by cases p <;> infer_instance
instance : IsAlgClosed (completedAt p) := by cases p <;> infer_instance

instance : CompleteSpace (completedAt p) := by cases p <;> infer_instance

instance : NormedAlgebra (closureAt p) (completedAt p) := by cases p <;> infer_instance

lemma closureAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (closureAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

lemma completedAt.isUltrametricDist {p : Option Nat.Primes} (h : p ≠ none) :
    IsUltrametricDist (completedAt p) := by
  cases p with
  | none => exact (h rfl).elim
  | some _ => infer_instance

lemma closureAt.denseRange_algebraMap : DenseRange (algebraMap (closureAt p) (completedAt p)) := by
  cases p with
  | none => exact denseRange_id
  | some _ => exact UniformSpace.Completion.denseRange_coe

end

/-- Embeddings into algebraic closures of completions of ℚ. -/
structure Emb (K : Type*) [Field K] where
  base : Option Nat.Primes
  hom : K →+* closureAt base

namespace Emb

variable {K L : Type*} [Field K] [Field L] (v : Emb K)

def cHom : K →+* completedAt v.base :=
  (algebraMap _ _).comp v.hom

lemma cHom_apply (x : K) : v.cHom x = algebraMap _ _ (v.hom x) := rfl

def abv : AbsoluteValue K ℝ := NumberField.place v.hom

@[simp] lemma norm_hom (x : K) : ‖v.hom x‖ = v.abv x := rfl

@[simp] lemma norm_cHom (x : K) : ‖v.cHom x‖ = v.abv x := by
  rw [cHom_apply, norm_algebraMap', norm_hom]

lemma isNonarchimedean (h : v.base ≠ none) : IsNonarchimedean v.abv := by
  have := closureAt.isUltrametricDist h
  intro x y
  rw [← norm_hom, ← norm_hom, ← norm_hom, map_add]
  exact IsUltrametricDist.norm_add_le_max ..

/-- For losses at archimedean places only. -/
def arch (c : ℝ) : ℝ := if v.base = none then c else 0

@[simp] lemma arch_zero : v.arch 0 = 0 := by simp [arch]

lemma arch_nonneg {c : ℝ} (h : 0 ≤ c) : 0 ≤ v.arch c := by
  unfold arch
  split
  · exact h
  · exact le_rfl

lemma arch_le {c : ℝ} (h : 0 ≤ c) : v.arch c ≤ c := by
  unfold arch
  split
  · exact le_rfl
  · exact h

lemma arch_add (a b : ℝ) : v.arch (a + b) = v.arch a + v.arch b := by
  unfold arch
  split <;> simp

lemma arch_mono : Monotone v.arch := by
  intro a b h
  unfold arch
  split
  · exact h
  · exact le_rfl

def comap (f : K →+* L) (w : Emb L) : Emb K := ⟨w.base, w.hom.comp f⟩

section
variable (f : K →+* L) (w : Emb L)

@[simp] lemma base_comap : (w.comap f).base = w.base := rfl

lemma hom_comap : (w.comap f).hom = w.hom.comp f := rfl

lemma cHom_comap : (w.comap f).cHom = w.cHom.comp f := rfl

@[simp] lemma abv_comap (x : K) : (w.comap f).abv x = w.abv (f x) := rfl

@[simp] lemma arch_comap (c : ℝ) : (w.comap f).arch c = w.arch c := rfl

end

/-- The domain of monotonicity we use: place costs dominated by summable functions
on rational places. -/
def light (f : Emb K → ℝ) : Prop :=
  ∃ g : Option Nat.Primes → ℝ, Summable g ∧ ∀ w, |f w| ≤ g w.base

end Emb

end

namespace Emb

/-! ## A linear summation functional -/

open Filter Topology

section
variable {ι : Type*} (l : Filter ι) [l.NeBot]

lemma exists_limLinear :
    ∃ m : (ι → ℝ) →ₗ[ℝ] ℝ, ∀ f x, Tendsto f l (𝓝 x) → m f = x := by
  let C : Submodule ℝ (ι → ℝ) :=
    { carrier := {f | ∃ x, Tendsto f l (𝓝 x)}
      zero_mem' := ⟨_, tendsto_const_nhds⟩, add_mem' := by
        rintro f g ⟨x, hx⟩ ⟨y, hy⟩
        exact ⟨_, hx.add hy⟩
      smul_mem' := by
        rintro c f ⟨x, hx⟩
        exact ⟨_, hx.const_smul c⟩ }
  choose m₀ hm₀ using (fun f : C ↦ show ∃ x, Tendsto f.val l (𝓝 x) from f.property)
  let m₁ : C →ₗ[ℝ] ℝ :=
    { toFun := m₀
      map_add' := fun f g ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).add (hm₀ g))
      map_smul' := fun c f ↦ tendsto_nhds_unique (hm₀ _) ((hm₀ f).const_smul c) }
  obtain ⟨m, hm⟩ := m₁.exists_extend
  refine ⟨m, fun f x h ↦ ?_⟩
  have h' : f ∈ C := ⟨_, h⟩
  exact (LinearMap.congr_fun hm ⟨f, h'⟩).trans (tendsto_nhds_unique (hm₀ _) h)

def limLinear : (ι → ℝ) →ₗ[ℝ] ℝ := (exists_limLinear l).choose

lemma limLinear_eq {f : ι → ℝ} {x : ℝ} (h : Tendsto f l (𝓝 x)) : limLinear l f = x :=
  (exists_limLinear l).choose_spec _ _ h

lemma limLinear_mem (U : Ultrafilter ι) {f : ι → ℝ} {S : Set ℝ} (hS : IsCompact S)
    (h : ∀ i, f i ∈ S) : limLinear (U : Filter ι) f ∈ S := by
  obtain ⟨x, hx, ht⟩ := hS.ultrafilter_le_nhds' (U.map f)
    (show ∀ᶠ i in (U : Filter ι), f i ∈ S from .of_forall h)
  rw [limLinear_eq _ (x := x) ht]
  exact hx

end

/-! ## Restricting embeddings -/

open scoped BigOperators

section

variable {E F A : Type*} [Field E] [Field F] [Field A]

/-- An embedding into an algebraically closed field extends across an algebraic extension. -/
lemma exists_comp_eq [CharZero E] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed A]
    (i : E →+* F) (σ : E →+* A) : ∃ τ : F →+* A, τ.comp i = σ := by
  let := i.toAlgebra
  let := σ.toAlgebra
  have : Algebra.IsAlgebraic E F := Algebra.IsAlgebraic.tower_top (K := ℚ) E
  let τ : F →ₐ[E] A := IsAlgClosed.lift
  exact ⟨τ.toRingHom, τ.comp_algebraMap⟩

lemma card_fiber_comp [CharZero E] [Algebra E F] [FiniteDimensional E F] [IsAlgClosed A]
    (σ : E →+* A) :
    Nat.card {τ : F →+* A // τ.comp (algebraMap E F) = σ} = Module.finrank E F := by
  let := σ.toAlgebra
  let e : {τ : F →+* A // τ.comp (algebraMap E F) = σ} ≃ (F →ₐ[E] A) :=
    { toFun := fun τ ↦ { τ.val with commutes' := RingHom.congr_fun τ.property }
      invFun := fun τ ↦ ⟨τ.toRingHom, τ.comp_algebraMap⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, AlgHom.card]

variable [NumberField E] [NumberField F] [CharZero A] [IsAlgClosed A]

lemma expect_comp (i : E →+* F) (f : (E →+* A) → ℝ) :
    𝔼 τ : F →+* A, f (τ.comp i) = 𝔼 σ, f σ := by
  classical
  let := i.toAlgebra
  have fibers (σ : E →+* A) :
      Fintype.card {τ : F →+* A // τ.comp i = σ} = Module.finrank E F := by
    rw [Fintype.card_eq_nat_card]
    exact card_fiber_comp σ
  apply mul_left_cancel₀ (show (Fintype.card (F →+* A) : ℝ) ≠ 0 from by positivity)
  rw [Fintype.card_mul_expect, ← Fintype.sum_fiberwise' (fun τ : F →+* A ↦ τ.comp i) f]
  simp only [Finset.sum_const, Finset.card_univ, fibers, nsmul_eq_mul]
  rw [← Finset.mul_sum, ← Fintype.card_mul_expect]
  rw [NumberField.Embeddings.card, NumberField.Embeddings.card,
    ← Module.finrank_mul_finrank ℚ E F, Nat.cast_mul,
    ← mul_assoc, mul_comm (Module.finrank E F : ℝ)]

end

/-! ## Local mean via finite subextensions -/

variable (K : Type*) [Field K] [CharZero K]

structure Stage where
  field : IntermediateField ℚ K
  fd : FiniteDimensional ℚ field

namespace Stage

variable {K}

instance (s : Stage K) : NumberField s.field :=
  @NumberField.mk _ _ _ s.fd

instance : Nonempty (Stage K) := ⟨⟨⊥, inferInstance⟩⟩

instance : Preorder (Stage K) := Preorder.lift field

instance : IsDirectedOrder (Stage K) :=
  ⟨fun s t ↦ ⟨⟨s.field ⊔ t.field, inferInstance⟩,
    show s.field ≤ s.field ⊔ t.field from le_sup_left,
    show t.field ≤ s.field ⊔ t.field from le_sup_right⟩⟩

lemma eventually_contains {E : Type*} [Field E] [NumberField E] (i : E →+* K) :
    ∀ᶠ s : Stage K in atTop, ∀ x, i x ∈ s.field := by
  let j := i.toRatAlgHom
  let s₀ : Stage K := ⟨j.fieldRange, j.equivFieldRange.toLinearEquiv.finiteDimensional⟩
  exact (eventually_ge_atTop s₀).mono fun _ hs x ↦
    (show j.fieldRange ≤ _ from hs) (show i x ∈ j.fieldRange from ⟨x, rfl⟩)

variable [Algebra.IsAlgebraic ℚ K]
variable (s : Stage K) {A : Type*} [Field A] [IsAlgClosed A]

def lift (σ : s.field →+* A) : K →+* A :=
  (exists_comp_eq (algebraMap s.field K) σ).choose

lemma lift_apply (σ : s.field →+* A) (x : s.field) : s.lift σ x = σ x :=
  RingHom.congr_fun (exists_comp_eq (algebraMap s.field K) σ).choose_spec x

variable [CharZero A]

def approx : ((K →+* A) → ℝ) →ₗ[ℝ] ℝ where
  toFun f := 𝔼 τ, f (s.lift τ)
  map_add' f g := Finset.expect_add_distrib _ (fun τ ↦ f (s.lift τ)) (fun τ ↦ g (s.lift τ))
  map_smul' a f := (Finset.smul_expect a Finset.univ (fun τ ↦ f (s.lift τ))).symm

lemma approx_mem_Icc {f : (K →+* A) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : s.approx f ∈ Set.Icc a b :=
  ⟨Finset.le_expect Finset.univ_nonempty (fun _ _ ↦ (h _).1),
   Finset.expect_le Finset.univ_nonempty (fun _ _ ↦ (h _).2)⟩

lemma approx_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* A) → ℝ) (h : ∀ x, i x ∈ s.field) :
    s.approx (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  let j := i.codRestrict s.field h
  rw [← expect_comp j f]
  refine Finset.expect_congr rfl (fun τ _ ↦ congrArg f ?_)
  exact RingHom.ext fun x ↦ s.lift_apply τ (j x)

end Stage

variable [Algebra.IsAlgebraic ℚ K]

/-- Averaging over all embeddings at a fixed rational place.

For each finite subextension we average over one lift of each of its embeddings.
Pass to an ultrafilter limit over finite subextensions, giving a mean on bounded
functions. Extend linearly without any requirements to all functions.
-/
def localMean (p : Option Nat.Primes) : ((K →+* closureAt p) → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear (Ultrafilter.of (atTop : Filter (Stage K)) : Filter _)).comp
    (LinearMap.pi (fun s : Stage K ↦ s.approx))

variable {K} {p : Option Nat.Primes}

lemma localMean_mem_Icc {f : (K →+* closureAt p) → ℝ} {a b : ℝ}
    (h : ∀ σ, f σ ∈ Set.Icc a b) : localMean K p f ∈ Set.Icc a b :=
  limLinear_mem _ isCompact_Icc (fun s : Stage K ↦ s.approx_mem_Icc h)

/-- The local mean agrees with the usual probability on embeddings of any number
field in K. -/
lemma localMean_comp {E : Type*} [Field E] [NumberField E] (i : E →+* K)
    (f : (E →+* closureAt p) → ℝ) :
    localMean K p (fun σ ↦ f (σ.comp i)) = 𝔼 τ, f τ := by
  rw [localMean, LinearMap.comp_apply]
  apply limLinear_eq
  refine tendsto_const_nhds.congr' ((Ultrafilter.of_le _) ?_)
  exact (Stage.eventually_contains i).mono fun s hs ↦ (s.approx_comp i f hs).symm

/-! ## Global mean -/

/-- Contribution at the rational place p. -/
def contribution (p : Option Nat.Primes) : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (localMean K p).comp (LinearMap.funLeft ℝ ℝ (mk p))

lemma contribution_apply (p : Option Nat.Primes) (f : Emb K → ℝ) :
    contribution p f = localMean K p (fun σ ↦ f ⟨p, σ⟩) := rfl

variable (K) in
/-- A linear functional summing local means whenever these are summable. -/
def mean : (Emb K → ℝ) →ₗ[ℝ] ℝ :=
  (limLinear atTop).comp (LinearMap.pi (fun s : Finset (Option Nat.Primes) ↦
    ∑ p ∈ s, contribution p))

lemma mean_eq_of_hasSum {f : Emb K → ℝ} {x : ℝ}
    (h : HasSum (fun p ↦ contribution p f) x) : mean K f = x := by
  rw [mean, LinearMap.comp_apply]
  apply limLinear_eq
  exact (show Tendsto (fun s : Finset _ ↦ ∑ p ∈ s, contribution p f) atTop (𝓝 x)
    from h).congr (fun s ↦ (LinearMap.sum_apply ..).symm)

end Emb
end OAI.NumberTheory.Transcendence.Arith
end
end
-- === END OAI.NumberTheory.Transcendence.Arith.Adelic.Defs ===

-- === BEGIN OAI.NumberTheory.Transcendence.Arith.Place.Defs ===
section
/-! # Places of a number field

Common API for all six papers.

* `Place K` consisting of either an `InfinitePlace K` or a `FinPlace K`
  (= a height-one prime); `PPlace K p` for the latter with fixed `p`.
* `Place.abv`, normalized so as to extend the usual absolute values on ℚ;
  `Place.weight` the corresponding weight in the absolute height (local
  degree over global degree).
* `Place.Completion` wraps the completion at `abv`. Use `algebraMap` for the
  embedding (`norm_algebraMap`).
-/

section
noncomputable section

-- APIs intended for uniform use over number fields


open NumberField IsDedekindDomain
open scoped Classical

namespace OAI.NumberTheory.Transcendence.Arith

variable (K : Type*) [Field K] [NumberField K]

/-- Finite places, represented as prime ideals. Use the abbrev to
enable dot style. -/
abbrev FinPlace := HeightOneSpectrum (𝓞 K)

/-- A place of a number field. -/
inductive Place where
| inf (v : InfinitePlace K)
| fin (v : FinPlace K)

variable {K}
variable {L : Type*} [Field L] [NumberField L]

namespace FinPlace

variable (v : FinPlace K)

/-- The rational prime below a prime. -/
def resPrime : Nat.Primes :=
  ⟨Ideal.absNorm (v.asIdeal.under ℤ), Nat.absNorm_under_prime _⟩

lemma resPrime_mem : (v.resPrime.val : 𝓞 K) ∈ v.asIdeal := Int.absNorm_under_mem _

lemma intCast_mem (n : ℤ) : (n : 𝓞 K) ∈ v.asIdeal ↔ (v.resPrime.val : ℤ) ∣ n :=
  Int.cast_mem_ideal_iff

lemma natCast_mem (n : ℕ) : (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val ∣ n := by
  rw [← Int.cast_natCast, v.intCast_mem, Int.natCast_dvd_natCast]

lemma prime_mem_iff (n : ℕ) (hn : n.Prime) :
    (n : 𝓞 K) ∈ v.asIdeal ↔ v.resPrime.val = n := by
  rw [natCast_mem, Nat.prime_dvd_prime_iff_eq v.resPrime.property hn]

lemma under_int : v.asIdeal.under ℤ = Ideal.span {(v.resPrime.val : ℤ)} :=
  (Int.ideal_span_absNorm_eq_self _).symm

abbrev place : Place K := .fin v

/-- Absolute ramification index. -/
def e : ℕ := v.asIdeal.ramificationIdx ℤ

/-- Absolute inertia degree. -/
def f : ℕ := v.asIdeal.inertiaDeg ℤ

def deg : ℕ := v.e * v.f

lemma e_pos : 0 < v.e := by
  have : AddMonoid.FG (𝓞 K) := inferInstance
  exact Ideal.ramificationIdx_pos ..

lemma f_pos : 0 < v.f := by
  have : AddMonoid.FG (𝓞 K) := inferInstance
  exact Ideal.inertiaDeg_pos ..

lemma deg_pos : 0 < v.deg := Nat.mul_pos v.e_pos v.f_pos

/-- The Mathlib finite place (alternative absolute value normalization). -/
def mathlib : FinitePlace K := FinitePlace.equivHeightOneSpectrum.symm v

lemma absNorm_eq : Ideal.absNorm v.asIdeal = v.resPrime.val ^ v.f :=
  (Ideal.absNorm_pow_inertiaDeg (v.asIdeal.under ℤ) v.asIdeal).symm

lemma isNonarchimedean' :
    IsNonarchimedean (fun x => v.mathlib.val x ^ (v.deg : ℝ)⁻¹) := by
  intro x y
  rcases le_max_iff.mp (v.mathlib.add_le x y) with h | h
  · exact le_max_of_le_left (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))
  · exact le_max_of_le_right (Real.rpow_le_rpow (v.mathlib.val.nonneg _) h (by positivity))

/-- The absolute value extending the usual p-adic one. For Mathlib's
normalization `v.mathlib`, take this to the power `v.deg`. -/
def abv : AbsoluteValue K ℝ where
  toFun x := v.mathlib.val x ^ (v.deg : ℝ)⁻¹
  map_mul' x y :=
    (congrArg (fun r : ℝ => r ^ (v.deg : ℝ)⁻¹) (map_mul v.mathlib.val x y)).trans
      (Real.mul_rpow (v.mathlib.val.nonneg x) (v.mathlib.val.nonneg y))
  nonneg' x := Real.rpow_nonneg (v.mathlib.val.nonneg x) _
  eq_zero' x :=
    (Real.rpow_eq_zero_iff_of_nonneg (v.mathlib.val.nonneg x)).trans
      ⟨fun h => v.mathlib.val.eq_zero.mp h.1,
        fun h => ⟨v.mathlib.val.eq_zero.mpr h, inv_ne_zero (Nat.cast_ne_zero.mpr v.deg_pos.ne')⟩⟩ ; add_le' _ _ := v.isNonarchimedean'.add_le
    (fun x => Real.rpow_nonneg (v.mathlib.val.nonneg x) _)

lemma isNonarchimedean : IsNonarchimedean v.abv := v.isNonarchimedean'

lemma abv_pow_deg (x : K) : v.abv x ^ v.deg = v.mathlib x :=
  Real.rpow_inv_natCast_pow (v.mathlib.val.nonneg _) v.deg_pos.ne'

/-- Restrict a finite place along a field embedding. -/
def comap (g : K →+* L) (w : FinPlace L) : FinPlace K :=
  letI := g.toAlgebra
  HeightOneSpectrum.under _ w

omit [NumberField K] [NumberField L] in
lemma comap_asIdeal (g : K →+* L) (w : FinPlace L) :
    (w.comap g).asIdeal = w.asIdeal.comap (RingOfIntegers.mapRingHom g) := rfl

omit [NumberField K] [NumberField L] in
@[simp] lemma mem_comap_asIdeal (g : K →+* L) (w : FinPlace L) (x : 𝓞 K) :
    x ∈ (w.comap g).asIdeal ↔ RingOfIntegers.mapRingHom g x ∈ w.asIdeal := Iff.rfl

@[simp] lemma resPrime_comap (g : K →+* L) (w : FinPlace L) :
    (w.comap g).resPrime = w.resPrime := by
  apply Subtype.ext
  have h := (w.comap g).resPrime_mem
  rw [mem_comap_asIdeal, map_natCast,
    prime_mem_iff _ _ (w.comap g).resPrime.property] at h
  exact h.symm

end FinPlace

/-- A finite place of specified residue characteristic `p`. -/
abbrev PPlace (K : Type*) [Field K] [NumberField K] (p : ℕ) :=
  {v : FinPlace K // v.resPrime.val = p}

variable {p : ℕ}

namespace PPlace

def place (v : PPlace K p) : Place K := .fin v.val

def comap (g : K →+* L) (w : PPlace L p) : PPlace K p :=
  ⟨w.val.comap g, by simpa using w.property⟩

end PPlace

namespace Place

variable (v : Place K)

/-- Normalized to extend the usual absolute values on ℚ. -/
def abv : AbsoluteValue K ℝ := match v with
  | .inf w => w.val
  | .fin w => w.abv

def deg : ℕ := match v with
  | .inf w => w.mult
  | .fin w => w.deg

/-- The place of ℚ below this place (`none` denotes infinity). -/
def base : Option Nat.Primes := match v with
  | .inf _ => none
  | .fin w => some w.resPrime

def IsInf : Prop := v.base = none

def weight : ℝ := v.deg / (Module.finrank ℚ K : ℝ)

section
variable (w : InfinitePlace K) (z : FinPlace K)

@[simp] lemma abv_inf : (inf w).abv = w.val := rfl
@[simp] lemma abv_fin : (fin z).abv = z.abv := rfl
omit [NumberField K] in
@[simp] lemma deg_inf : (inf w).deg = w.mult := rfl
omit [NumberField K] in
@[simp] lemma deg_fin : (fin z).deg = z.deg := rfl
@[simp] lemma base_inf : (inf w).base = none := rfl
@[simp] lemma base_fin : (fin z).base = some z.resPrime := rfl
@[simp] lemma isInf_inf : (inf w).IsInf := rfl
@[simp] lemma not_isInf_fin : ¬(fin z).IsInf := Option.some_ne_none _
omit [NumberField K] in
@[simp] lemma FinPlace.place_eq : z.place = fin z := rfl

end

lemma deg_pos : 0 < v.deg := by
  cases v with
  | inf _ => exact InfinitePlace.mult_pos
  | fin w => exact w.deg_pos

lemma weight_pos : 0 < v.weight := by
  rw [weight]
  have := v.deg_pos
  have : 0 < Module.finrank ℚ K := Module.finrank_pos
  positivity

lemma isNonarchimedean (h : ¬v.IsInf) : IsNonarchimedean v.abv := by
  cases v with
  | inf _ => simp at h
  | fin w => exact w.isNonarchimedean

/-- Restrict along a field embedding. -/
def comap (f : K →+* L) (w : Place L) : Place K := match w with
  | .inf z => .inf (z.comap f)
  | .fin z => .fin (z.comap f)

omit [NumberField K] [NumberField L] in
lemma comap_inf (f : K →+* L) (z : InfinitePlace L) :
    (inf z).comap f = inf (z.comap f) := rfl
omit [NumberField K] [NumberField L] in
lemma comap_fin (f : K →+* L) (z : FinPlace L) :
    (fin z).comap f = fin (z.comap f) := rfl

@[simp] lemma base_comap (f : K →+* L) (w : Place L) :
    (w.comap f).base = w.base := by
  cases w <;> simp [comap]

@[simp] lemma isInf_comap (f : K →+* L) (w : Place L) :
    (w.comap f).IsInf ↔ w.IsInf := by
  simp [IsInf]

end Place

lemma FinPlace.abv_lt_one_iff (v : FinPlace K) (x : 𝓞 K) :
    v.abv (x:K) < 1 ↔ x ∈ v.asIdeal := by
  rw [←pow_lt_one_iff_of_nonneg (v.abv.nonneg _) v.deg_pos.ne', v.abv_pow_deg, mathlib,
    FinitePlace.equivHeightOneSpectrum_symm_apply]
  exact FinitePlace.norm_lt_one_iff_mem K v x

namespace Place

variable (v : Place K)

lemma exists_one_lt_abv : ∃ x, 1 < v.abv x := by
  cases v with
  | inf w =>
    refine ⟨((2:ℕ):K), ?_⟩
    change 1 < w _
    rw [InfinitePlace.map_natCast]
    norm_num
  | fin w =>
    refine ⟨(w.resPrime.val : K)⁻¹, ?_⟩
    have h := (w.abv_lt_one_iff _).mpr w.resPrime_mem
    have h0 := w.resPrime.property.ne_zero
    rw [map_inv₀, one_lt_inv₀]
    · simpa using h
    · exact w.abv.pos (by exact_mod_cast h0)

/-- Wrapped completion of K. -/
structure Completion where
  toRaw : (UniformSpace.Completion (WithAbs v.abv))

def completionEquivRaw : v.Completion ≃ (UniformSpace.Completion (WithAbs v.abv)) where
  toFun := Completion.toRaw
  invFun := Completion.mk
  left_inv _ := rfl
  right_inv _ := rfl

/-- The cast of a rational in place completions is defined by composing
with the map from K. This avoids a diamond for the ℚ-algebra instance in
the special case K = ℚ. -/
instance : NormedField v.Completion :=
  letI : NormedField v.Completion := v.completionEquivRaw.normedField
  let e : v.Completion ≃+* (UniformSpace.Completion (WithAbs v.abv)) :=
    { toEquiv := v.completionEquivRaw
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let f := e.symm.toRingHom.comp (algebraMap K (UniformSpace.Completion (WithAbs v.abv)))
  { (inferInstance : NormedField v.Completion) with
    ratCast := fun q => ⟨algebraMap K (UniformSpace.Completion (WithAbs v.abv)) q⟩
    ratCast_def := fun q => (map_ratCast f q).trans (Rat.cast_def q)
    qsmul := fun q y => (⟨algebraMap K (UniformSpace.Completion (WithAbs v.abv)) q⟩ : v.Completion) * y
    qsmul_def := fun _ _ => rfl }

def completionEquiv : v.Completion ≃+* (UniformSpace.Completion (WithAbs v.abv)) :=
  { toEquiv := v.completionEquivRaw
    map_mul' := fun _ _ => rfl
    map_add' := fun _ _ => rfl }

instance : Algebra K v.Completion :=
  { (v.completionEquiv.symm.toRingHom.comp (algebraMap K (UniformSpace.Completion (WithAbs v.abv)))).toAlgebra with
    smul := fun x y => (⟨algebraMap K (UniformSpace.Completion (WithAbs v.abv)) x⟩ : v.Completion) * y }

instance : CharZero v.Completion :=
  charZero_of_injective_algebraMap (algebraMap K v.Completion).injective

lemma completionEquiv_isometry : Isometry v.completionEquiv :=
  Isometry.of_dist_eq fun _ _ => rfl

instance : CompleteSpace v.Completion :=
  (v.completionEquiv_isometry.isUniformInducing.completeSpace_congr
    v.completionEquiv.surjective).mpr inferInstance

@[simp] lemma norm_algebraMap (x : K) :
    ‖algebraMap K v.Completion x‖ = v.abv x :=
  UniformSpace.Completion.norm_coe (WithAbs.toAbs v.abv x)

lemma denseRange_algebraMap : DenseRange (algebraMap K v.Completion) := by
  let e : (UniformSpace.Completion (WithAbs v.abv)) ≃ᵢ v.Completion :=
    ⟨v.completionEquiv.symm.toEquiv, Isometry.of_dist_eq fun _ _ => rfl⟩
  have h := e.surjective.denseRange.comp (@UniformSpace.Completion.denseRange_coe (WithAbs v.abv) _) e.continuous
  intro x
  apply closure_mono _ (h x)
  rintro _ ⟨y, rfl⟩
  exact ⟨y.ofAbs, rfl⟩

instance : NontriviallyNormedField v.Completion :=
  ⟨by
    obtain ⟨x, hx⟩ := v.exists_one_lt_abv
    exact ⟨algebraMap K v.Completion x, by simpa⟩⟩

lemma isUltrametricDist (h : ¬v.IsInf) : IsUltrametricDist v.Completion := by
  apply IsUltrametricDist.isUltrametricDist_of_isNonarchimedean_norm
  change ∀ x y : v.Completion, ‖x+y‖ ≤ _
  intro x y
  refine v.denseRange_algebraMap.induction_on₂ ?_ ?_ x y
  · apply isClosed_le <;> fun_prop
  · intro a b
    simpa only [← map_add, norm_algebraMap] using v.isNonarchimedean h a b

instance (z : FinPlace K) : IsUltrametricDist (fin z).Completion :=
  (fin z).isUltrametricDist (by simp)
instance (z : PPlace K p) : IsUltrametricDist z.place.Completion :=
  inferInstanceAs (IsUltrametricDist (fin z.val).Completion)

section
variable {F : Type*} [NormedField F] [CompleteSpace F] (f : K →+* F)
    (hf : ∀ x, ‖f x‖ = v.abv x)

include hf

omit [CompleteSpace F] in
lemma isometry_comp_withAbs :
    Isometry (f.comp (WithAbs.equiv v.abv).toRingHom) :=
  AddMonoidHomClass.isometry_of_norm _ (fun x => hf x.ofAbs)

/-- Extend a norm-preserving embedding to completion. -/
def extend : v.Completion →+* F :=
  (UniformSpace.Completion.extensionHom (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous).comp v.completionEquiv.toRingHom

lemma extend_isometry : Isometry (v.extend f hf) :=
  (v.isometry_comp_withAbs f hf).completion_extension.comp v.completionEquiv_isometry

@[simp] lemma extend_apply (x : K) :
    v.extend f hf (algebraMap K v.Completion x) = f x :=
  UniformSpace.Completion.extensionHom_coe (f.comp (WithAbs.equiv v.abv).toRingHom)
    (v.isometry_comp_withAbs f hf).continuous (WithAbs.toAbs v.abv x)

@[simp] lemma norm_extend (x : v.Completion) :
    ‖v.extend f hf x‖ = ‖x‖ := by
  simpa using (v.extend_isometry f hf).dist_eq x 0

end

end Place

namespace PPlace
variable (v : PPlace K p)

@[simp] lemma abv_place : v.place.abv = v.val.abv := rfl
@[simp] lemma deg_place : v.place.deg = v.val.deg := rfl
@[simp] lemma base_place : v.place.base = some v.val.resPrime := rfl
@[simp] lemma not_isInf : ¬v.place.IsInf := Option.some_ne_none _

end PPlace

end OAI.NumberTheory.Transcendence.Arith
end
end
end
-- === END OAI.NumberTheory.Transcendence.Arith.Place.Defs ===

end Conjectures.Bsd.ShaAvInitialBaseV1
