import Mathlib

/-!
Pure signature-only interfaces for `Square/{Stamp,STA/Halves}`,
`Lens/{Projector,Sized}`, and `Rectangle/LensOn` + `Square/STA/Fork`.

Source attribution: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0).
Zero theorems, zero lemmas, zero instances, and zero proof bodies are declared here.
-/

noncomputable section

namespace Conjectures.Bsd.UpperAirMidV1.SquareLensRect

/-- Real frequency-band stamp with positive unquantized thickness
(`OAI/NumberTheory/RankCircuits/Square/Stamp.lean`). -/
structure Stamp where
  a : ℝ
  b : ℝ
  t : ℝ
  a_pos : 0 < a
  lt : a < b
  t_pos : 0 < t
  b_le : b ≤ 2 * a

namespace Stamp

/-- Logarithmic length `log (b / a)`. -/
def ell (s : Stamp) : ℝ := Real.log (s.b / s.a)

/-- Vertical measure `t * ell`. -/
def mu (s : Stamp) : ℝ := s.t * s.ell

/-- Horizontal measure `t * (a⁻¹ - b⁻¹)`. -/
def nu (s : Stamp) : ℝ := s.t * (s.a⁻¹ - s.b⁻¹)

/-- Self-cost scale `t * nu * log (2 / ell)`. -/
def selfCost (s : Stamp) : ℝ := s.t * s.nu * Real.log (2 / s.ell)

/-- Discrete order `⌈n * t⌉₊`. -/
def m (s : Stamp) (n : ℕ) : ℕ := ⌈(n : ℝ) * s.t⌉₊

/-- Restriction / thickness ordering on stamps. -/
def le (s v : Stamp) : Prop := v.a ≤ s.a ∧ s.b ≤ v.b ∧ s.t ≤ v.t

/-- Splitting a stamp into left and right halves at frequency `c`. -/
structure Halves (s : Stamp) (c : ℝ) (l r : Stamp) : Prop where
  la : l.a = s.a
  lb : l.b = c
  lt : l.t = s.t
  ra : r.a = c
  rb : r.b = s.b
  rt : r.t = s.t

end Stamp

/-- Public task 4 (`Square/{Stamp,STA/Halves}.lean`): exact bounds on `ell`,
`mu`, `nu`, `selfCost`, and `m`, plus existence of halves, monotonicity,
additivity of `nu`, `self_part`, and `l.selfCost + r.selfCost ≤ 5 * s.selfCost`. -/
def AmSquareStampHalves : Prop :=
  (∀ s : Stamp,
    0 < s.ell ∧ s.ell < 1 ∧ 0 < s.mu ∧ 0 < s.nu ∧
    s.mu / s.b ≤ s.nu ∧ s.nu ≤ s.mu / s.a ∧
    s.t * s.nu / 2 ≤ s.selfCost ∧ s.selfCost ≤ s.t * (s.t * 2 / s.a) ∧
    0 < s.selfCost) ∧
  (∀ (s : Stamp) (n : ℕ),
    (n : ℝ) * s.t ≤ (s.m n : ℝ) ∧ (s.m n : ℝ) < (n : ℝ) * s.t + 1) ∧
  (∀ (s : Stamp) (c : ℝ), s.a < c → c < s.b → ∃ l r : Stamp, s.Halves c l r) ∧
  (∀ (s t : Stamp), t.le s →
    t.selfCost ≤ s.t * t.nu * Real.log (2 / s.ell) + 2 * s.selfCost) ∧
  (∀ (s l r : Stamp) (c : ℝ), s.Halves c l r →
    l.le s ∧ r.le s ∧ l.nu + r.nu = s.nu ∧
    l.selfCost + r.selfCost ≤ 5 * s.selfCost)

/-- Linear projector predicate (`Lens/Projector.lean`). -/
def IsProjector {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    (p : V →ₗ[K] V) : Prop :=
  p.comp p = p

/-- Sized radial slice family over a finite-dimensional space (`Lens/Sized.lean`). -/
structure RadialSized (K V : Type*) [Field K] [AddCommGroup V] [Module K V]
    (a b : ℝ) (μ : ℝ → ℝ → ℝ) (k : ℝ) where
  slice : ℝ → ℝ → (V →ₗ[K] V)
  k_nonneg : 0 ≤ k
  slice_all : slice a b = LinearMap.id
  rank_eq : ∀ l r : ℝ, a ≤ l → l ≤ r → r ≤ b →
    (Module.finrank K (LinearMap.range (slice l r)) : ℝ) = k * μ l r

/-- Public task 5 (`Lens/{Projector,Sized}.lean`): exact projector algebra
(range, kernel, complement, finite-dimensional `ℕ`-exact leak identity,
direct-sum covering and disjointness) plus `RadialSized` product additivity
and slice image dimension bound. -/
def AmLensProjectorSized : Prop :=
  (∀ (K V : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (p : V →ₗ[K] V) (U W : Submodule K V), IsProjector p →
    (∀ x : V, p (p x) = p x) ∧
    (∀ x : V, x ∈ LinearMap.range p ↔ p x = x) ∧
    (U ⊓ LinearMap.range p ≤ U.map p) ∧
    (U ⊓ U.map p = U ⊓ LinearMap.range p) ∧
    (U ≤ LinearMap.range p → U.map p = U) ∧
    IsProjector (LinearMap.id - p) ∧
    LinearMap.range (LinearMap.id - p) = LinearMap.ker p ∧
    LinearMap.ker (LinearMap.id - p) = LinearMap.range p ∧
    (Module.finrank K (U.map p) + Module.finrank K (U.map (LinearMap.id - p)) =
      Module.finrank K U + (Module.finrank K (U.map p) - Module.finrank K (U ⊓ U.map p : Submodule K V))) ∧
    (U ≤ U.map p ⊔ U.map (LinearMap.id - p)) ∧
    (U.map p ⊓ W.map (LinearMap.id - p) = ⊥)) ∧
  (∀ (K V W : Type*) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (a b : ℝ) (μ : ℝ → ℝ → ℝ) (k₁ k₂ : ℝ)
    (P : RadialSized K V a b μ k₁) (Q : RadialSized K W a b μ k₂)
    (U : Submodule K V),
    (∀ l r : ℝ, a ≤ l → l ≤ r → r ≤ b →
      (Module.finrank K (LinearMap.range ((P.slice l r).prodMap (Q.slice l r))) : ℝ) =
        (k₁ + k₂) * μ l r) ∧
    (∀ l r : ℝ, a ≤ l → l ≤ r → r ≤ b →
      (Module.finrank K (U.map (P.slice l r)) : ℝ) ≤ k₁ * μ l r))

/-- Fork splitting certificate for a pair of linear maps (`Square/STA/Fork.lean`). -/
structure ForkShows {K X Y Z : Type*} [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]
    (k : X →ₗ[K] Y × Z) (D : X →ₗ[K] X) : Prop where
  bij : Function.Bijective k
  left : k.comp D = (LinearMap.id.prodMap (0 : Z →ₗ[K] Z)).comp k

/-- Public task 6 (`Square/STA/Fork.lean` + `Rectangle/LensOn.lean`):
`Fork.combine` bijectivity and left-factorization, plus restriction-factoring
laws (`loOn_slice`, `loOn_surj`, `loOn_ey`, `le_loOn_ker`, `slice_loOn_ker_le`,
`lensOn_ey`, `beam_commOn`) for linear lens restrictions `loOn = lo.comp resL`
and `hiOn = hi.comp resH`. -/
def AmRectLensForkComm : Prop :=
  (∀ (K X Y Z : Type*) [Field K]
    [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]
    [AddCommGroup Z] [Module K Z]
    (f : X →ₗ[K] Y) (g : X →ₗ[K] Z) (D : X →ₗ[K] X),
    Function.Surjective f → Function.Surjective g →
    LinearMap.ker f = LinearMap.ker D →
    LinearMap.ker g = LinearMap.ker (LinearMap.id - D) →
    f.comp D = f → g.comp D = 0 →
    ForkShows (f.prod g) D) ∧
  (∀ (K XS Xs XT Xt Y Z : Type*) [Field K]
    [AddCommGroup XS] [Module K XS] [AddCommGroup Xs] [Module K Xs]
    [AddCommGroup XT] [Module K XT] [AddCommGroup Xt] [Module K Xt]
    [AddCommGroup Y] [Module K Y] [AddCommGroup Z] [Module K Z]
    (resL : XS →ₗ[K] Xs) (resH : XT →ₗ[K] Xt)
    (lo : Xs →ₗ[K] Y) (hi : Xt →ₗ[K] Y)
    (slS : XS →ₗ[K] XS) (slT : XT →ₗ[K] XT)
    (eyS : Z →ₗ[K] XS) (eys : Z →ₗ[K] Xs)
    (eyT : Z →ₗ[K] XT) (eyt : Z →ₗ[K] Xt)
    (RkerS : Submodule K XS) (_RkerT : Submodule K XT)
    (RKerSmallS : Submodule K Xs) (_RKerSmallT : Submodule K Xt)
    (beam : Y →ₗ[K] Y) (flyS : XS →ₗ[K] XS) (flys : Xs →ₗ[K] Xs)
    (flyT : XT →ₗ[K] XT) (flyt : Xt →ₗ[K] Xt),
    resL.comp slS = resL → Function.Surjective resL → Function.Surjective lo →
    resL.comp eyS = eys →
    resH.comp slT = resH → Function.Surjective resH → Function.Surjective hi →
    resH.comp eyT = eyt →
    lo.comp eys = hi.comp eyt →
    RkerS.map resL ≤ LinearMap.ker lo →
    (LinearMap.ker lo).map (LinearMap.id : Xs →ₗ[K] Xs) ≤ RKerSmallS →
    (∀ y : XS, resL y ∈ RKerSmallS → slS y ∈ RkerS) →
    beam.comp lo = lo.comp flys → resL.comp flyS = flys.comp resL →
    beam.comp hi = hi.comp flyt → resH.comp flyT = flyt.comp resH →
    ((lo.comp resL).comp slS = lo.comp resL) ∧
    Function.Surjective (lo.comp resL) ∧
    ((lo.comp resL).comp eyS = lo.comp eys) ∧
    ((hi.comp resH).comp slT = hi.comp resH) ∧
    Function.Surjective (hi.comp resH) ∧
    ((hi.comp resH).comp eyT = hi.comp eyt) ∧
    ((lo.comp resL).comp eyS = (hi.comp resH).comp eyT) ∧
    RkerS ≤ LinearMap.ker (lo.comp resL) ∧
    (LinearMap.ker (lo.comp resL)).map slS ≤ RkerS ∧
    beam.comp (lo.comp resL) = (lo.comp resL).comp flyS ∧
    beam.comp (hi.comp resH) = (hi.comp resH).comp flyT)

end Conjectures.Bsd.UpperAirMidV1.SquareLensRect
