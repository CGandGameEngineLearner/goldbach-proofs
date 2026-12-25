import Mathlib
import Conjectures.Bsd.ClosureUpperAirSqvfV1

/-!
Pure signature-only interfaces for `Crystal/{Cab,Spin}` (disjoint from
`p373`'s `Crystal/{Radius,Series,Algebra,Hull,Pull,Descent}`), `Freeze/Coarse`,
and the repaired `SvStickyMeshInterval` v2 statement fixing
`Conjectures.Cuts.Refute58048407b460d9c885fa704f`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky

open Conjectures.Bsd.UpperAirSqVfV1.Ballet

/-- Lens-action matrix family indexed by iris place and Galois color
(`Crystal/Cab.lean`, disjoint from `p373`). -/
abbrev Cab (I G M : Type*) := I → G → M

/-- High-to-low color shift along `frob : I → G` (`Crystal/Cab.lean`). -/
def Cab.hiToLo {I G M : Type*} [Group G] (frob : I → G) (w : Cab I G M) : Cab I G M :=
  fun i σ => w i (σ * frob i)

/-- Low-to-high color shift along `frob : I → G` (`Crystal/Cab.lean`). -/
def Cab.loToHi {I G M : Type*} [Group G] (frob : I → G) (w : Cab I G M) : Cab I G M :=
  fun i σ => w i (σ * (frob i)⁻¹)

/-- Constant-in-place branch family (`Crystal/Cab.lean`). -/
def Cab.branch {I G M : Type*} (A : G → M) : Cab I G M := fun _ σ => A σ

/-- Constant-in-color vertical family (`Crystal/Cab.lean`). -/
def Cab.vert {I G M : Type*} (A : M) : Cab I G M := fun _ _ => A

/-- Pointwise inverse family (`Crystal/Cab.lean`). -/
def Cab.back {I G M : Type*} [Inv M] (w : Cab I G M) : Cab I G M := fun i σ => (w i σ)⁻¹

/-- Ignition predicate for a subgroup-like condition `N` (`Crystal/Cab.lean`). -/
def Cab.Ignites {I G M : Type*} (N : I → M → Prop) (w : Cab I G M) : Prop :=
  ∀ (i : I) (σ : G), N i (w i σ)

/-- Cord-level lifting of an additive automorphism (`Crystal/Spin.lean`). -/
def castCord {J D : Type*} [AddCommGroup D] (f : D ≃+ D) : (J → D) →+ (J → D) where
  toFun v j := f (v j)
  map_zero' := funext fun _ => map_zero f
  map_add' _ _ := funext fun _ => map_add f _ _

/-- Registry twirl action along a split `(block, thread)` pair (`Crystal/Spin.lean`). -/
def twirlFun {J D R : Type*} [AddCommGroup D] [AddCommGroup R]
    (block : R →+ (J → D)) (thread : (J → D) →+ R) (f : D ≃+ D) (ρ : R) : R :=
  ρ + thread (castCord f (block ρ) - block ρ)

/-- Public task 7 (`Crystal/{Cab,Spin}.lean`, non-overlapping with `p373`):
`hiToLo`/`loToHi` inverse bijection and `Ignites` subgroup closure for `Cab`,
plus exact `twirlFun` block-action, identity, composition, thread-action,
and flatness laws for `Spin`. -/
def AmCrystalCabSpinOps : Prop :=
  (∀ (I G M : Type*) [Group G] [Group M] (frob : I → G) (N : I → M → Prop)
    (w w' : Cab I G M),
    (∀ i, N i 1) →
    (∀ i x y, N i x → N i y → N i (x * y)) →
    (∀ i x, N i x → N i x⁻¹) →
    Cab.hiToLo frob (Cab.loToHi frob w) = w ∧
    Cab.loToHi frob (Cab.hiToLo frob w) = w ∧
    Cab.Ignites (G := G) N (fun _ _ => (1 : M)) ∧
    (Cab.Ignites N w → Cab.Ignites N w' → Cab.Ignites N (fun i σ => w i σ * w' i σ)) ∧
    (Cab.Ignites N w → Cab.Ignites N (Cab.back w)) ∧
    (Cab.Ignites N w → Cab.Ignites N (Cab.loToHi frob w)) ∧
    (Cab.Ignites N w → Cab.Ignites N (Cab.hiToLo frob w)) ∧
    (∀ A : G → M, (∀ i σ, N i (A σ)) → Cab.Ignites N (Cab.branch A)) ∧
    (∀ A : M, (∀ i, N i A) → Cab.Ignites N (Cab.vert (I := I) (G := G) A))) ∧
  (∀ (J D R : Type*) [AddCommGroup D] [AddCommGroup R]
    (block : R →+ (J → D)) (thread : (J → D) →+ R),
    (∀ v : J → D, block (thread v) = v) →
    ∀ (f g : D ≃+ D) (ρ : R) (v : J → D),
      block (twirlFun block thread f ρ) = castCord f (block ρ) ∧
      twirlFun block thread (AddEquiv.refl D) ρ = ρ ∧
      twirlFun block thread (g.trans f) ρ =
        twirlFun block thread f (twirlFun block thread g ρ) ∧
      twirlFun block thread f (thread v) = thread (castCord f v) ∧
      (block ρ = 0 → twirlFun block thread f ρ = ρ) ∧
      twirlFun block thread f.symm (twirlFun block thread f ρ) = ρ)

/-- Coarse budget constant (`OAI/NumberTheory/RankCircuits/Freeze/Coarse.lean`). -/
def coarseK (r ℓ ballast : ℝ) : ℝ :=
  100 * (1 + ballast + r * ℓ ^ 2)

/-- Public task 8 (`Freeze/Coarse.lean`): positivity and lower bounds for
`coarseK`, phase-to-heat coarse signal inequality, `nu ≤ mu / a` freight
conversion, and `spend` coarse-climb budget bound. -/
def AmFreezeCoarseBudget : Prop :=
  (∀ (r ℓ ballast : ℝ), 0 ≤ r → 0 ≤ ℓ → 0 ≤ ballast →
    0 < coarseK r ℓ ballast ∧
    2 * (r * ℓ ^ 2) ≤ coarseK r ℓ ballast ∧
    50 * ballast ≤ coarseK r ℓ ballast) ∧
  (∀ (r ℓ ballast a b t δ heat θ x sInv q depthChill : ℝ),
    0 ≤ r → 0 ≤ ℓ → 0 ≤ ballast →
    0 < a → a < b → b ≤ 2 * a → 0 < t →
    0 < δ → 0 < heat → heat ≤ δ → δ < heat * ℓ ^ 2 →
    0 ≤ θ → |x / Real.sqrt a| ≤ θ →
    0 ≤ sInv → sInv ≤ 1 →
    0 ≤ q → 0 ≤ depthChill → depthChill ≤ 5 * q * δ →
    x ^ 2 ≤ θ ^ 2 * a ∧
    r * x ^ 2 / heat * (1 + sInv) ≤ coarseK r ℓ ballast * θ ^ 2 / δ * a ∧
    t * (a⁻¹ - b⁻¹) ≤ t * Real.log (b / a) / a ∧
    2 * (ballast * (depthChill + (20 * q) * heat)) ≤ coarseK r ℓ ballast * q * δ)

/-- Public task 9 (REPAIRED `SvStickyMeshInterval` v2, fixing
`Conjectures.Cuts.Refute58048407b460d9c885fa704f` against upstream
`OAI/NumberTheory/RankCircuits/Torque/Sticky/Finish.lean` lines 29–37):
compact quadratic-weight mesh existence, lattice sorting interval bound
reusing merged `UpperAirSqVfV1.Ballet.SortingDist`, and supremum continuation
step with the exact left-limit closure hypothesis on `[0, c]`. -/
def AmSvStickyMeshIntervalV2 : Prop :=
  (∀ (r K : ℝ), 0 < r → 0 < K →
    ∃ V : Finset ℝ, V.Nonempty ∧ ∀ w : ℝ, ∃ v ∈ V, K * |w - v| ≤ r * (1 + w ^ 2)) ∧
  (∀ {P : Type*} [Lattice P] (S : SortingDist P) (l u x y : P),
    l ≤ x → x ≤ u → l ≤ y → y ≤ u →
    S.D x y ≤ S.D l u) ∧
  (∀ (c : ℝ) (A : Set ℝ), 0 < c → 0 ∈ A → (∀ t ∈ A, t ≤ c) →
    (∀ t : ℝ, 0 ≤ t → t ≤ c → (∀ δ : ℝ, 0 < δ → ∃ u ∈ A, u ≤ t ∧ t - δ < u) → t ∈ A) →
    (∀ t ∈ A, t < c → ∃ h > 0, t + h ≤ c ∧ t + h ∈ A) →
    sSup A = c)

end Conjectures.Bsd.UpperAirMidV1.CrystalFreezeSticky
