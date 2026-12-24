import Mathlib
import Conjectures.Bsd.ClosureExportRadcomMegaEcMrp.EcBase

/-!
Faithful plain-term signature export for RADCOM EC/Tower and EC/Width subtrees
(EC/Tower/*.lean 42 files, 6,307 lines; EC/Width/*.lean 24 files, 4,391 lines).
-/

noncomputable section

namespace Conjectures.Bsd.MegaEcMrp

open Filter
open scoped TensorProduct

/-- Divisibility filter on natural numbers (cofinal in divisibility preorder). -/
def divFilter : Filter ℕ :=
  Filter.atTop

/-- Division tower structure (mirrors OAI EC/Tower/Defs.lean). -/
structure Tower where
  E : Curve
  A : Type
  [commRing : CommRing A]
  [algebra : Algebra KB A]
  [nontrivial : Nontrivial A]
  [countable : Countable A]
  H : HMat ℕ → Submodule KB A
  lvl : ℕ → HMat ℕ → Submodule KB A
  pull : QMat ℕ ℕ → A →ₐ[KB] A
  ren : (ℕ → ℕ) → A →ₐ[KB] A
  pts : Set (A →ₐ[KB] KB)
  sx : ℕ → A
  sy : ℕ → A
  sz : ℕ → A

namespace Tower

variable (T : Tower)

/-- Base-point freeness on tower points. -/
def Bpf (s t : T.A) : Prop :=
  ∀ p ∈ T.pts, p s ≠ 0 ∨ p t ≠ 0

/-- Pencil of two sections with no common zero. -/
structure Pencil (W : HMat ℕ) (s t : T.A) : Prop where
  left : s ∈ T.H W
  right : t ∈ T.H W
  bpf : T.Bpf s t

/-- Multiplication factored through tensor product. -/
def tensorMul (W V : HMat ℕ) :
    letI := T.commRing; letI := T.algebra
    ((T.H W) ⊗[KB] (T.H V)) →ₗ[KB] T.A := by
  letI := T.commRing
  letI := T.algebra
  exact (LinearMap.mul' KB T.A).comp (TensorProduct.map (T.H W).subtype (T.H V).subtype)

/-- Ordinary level space over KB. -/
abbrev X := T.E.powX KB colorOf

/-- Standard line at level `D` and width `W`. -/
abbrev levelLine (D : ℕ) (W : HMat ℕ) : AG.Line T.X :=
  T.E.width KB Curve.kbI colorOf (D ^ 2 • W)

/-- Strict line predicate on ordinary level space. -/
def Strict (L : AG.Line T.X) : Prop :=
  ∃ W, T.E.StrictWidth KB Curve.kbI colorOf L W

/-- Basic algebraic laws for the division tower (EC/Tower/Defs.lean). -/
class BasicLaws : Prop where
  pts_ext {s t : T.A} : (∀ p ∈ T.pts, p s = p t) → s = t
  H_zero : letI := T.commRing; letI := T.algebra; T.H 0 = 1
  mul_mem {W V : HMat ℕ} {s t : T.A} :
    letI := T.commRing; letI := T.algebra
    s ∈ T.H W → t ∈ T.H V → s * t ∈ T.H (W + V)
  pull_mem {P : QMat ℕ ℕ} {W : HMat ℕ} {s : T.A} :
    P.Allowed → s ∈ T.H W → T.pull P s ∈ T.H (W.pull P)
  pull_pts {P : QMat ℕ ℕ} :
    letI := T.commRing; letI := T.algebra
    ∀ {p : T.A →ₐ[KB] KB}, P.Allowed → p ∈ T.pts → p.comp (T.pull P) ∈ T.pts
  pull_pull {P Q : QMat ℕ ℕ} :
    Q.Allowed → P.Allowed → ∀ s, T.pull Q (T.pull P s) = T.pull (P * Q) s
  pull_diagId {W : HMat ℕ} {I : Finset ℕ} {s : T.A} :
    W.On I → s ∈ T.H W → T.pull (QMat.diagId I) s = s
  sx_mem (i : ℕ) : T.sx i ∈ T.H ((2 : ℕ) • HMat.diagId {i})
  sy_mem (i : ℕ) : T.sy i ∈ T.H ((3 : ℕ) • HMat.diagId {i})
  sz_mem (i : ℕ) : T.sz i ∈ T.H (HMat.diagId {i})
  sx_bpf (i : ℕ) : T.Bpf (T.sx i) (T.sz i)
  sy_bpf (i : ℕ) : T.Bpf (T.sy i) (T.sz i)
  s_equation (i : ℕ) :
    letI := T.commRing; letI := T.algebra
    T.sy i ^ 2 =
      T.sx i ^ 3 +
        algebraMap KB T.A (algebraMap ℚ KB T.E.a) * T.sx i * T.sz i ^ 4 +
        algebraMap KB T.A (algebraMap ℚ KB T.E.b) * T.sz i ^ 6
  tensorMul_range {W V : HMat ℕ} {I J : Finset ℕ} :
    letI := T.commRing; letI := T.algebra
    W.Width I → V.Width J → Disjoint I J → (T.tensorMul W V).range = T.H (W + V)
  tensorMul_injective {W V : HMat ℕ} {I J : Finset ℕ} :
    letI := T.commRing; letI := T.algebra
    W.Width I → V.Width J → Disjoint I J → Function.Injective (T.tensorMul W V)

/-- Full laws for the division tower (EC/Tower/Defs.lean class Laws). -/
class Laws : Prop extends T.BasicLaws where
  nonneg {W : HMat ℕ} {s : T.A} :
    letI := T.commRing; s ∈ T.H W → s ≠ 0 → 0 ≤ W
  pull_congr {P Q : QMat ℕ ℕ} {W : HMat ℕ} {s : T.A} :
    P.Allowed → Q.Allowed → s ∈ T.H W → W.mat * P = W.mat * Q → T.pull P s = T.pull Q s
  exists_pencil {W : HMat ℕ} : W.Step → ∃ s t, T.Pencil W s t
  pencil_kernel {W V : HMat ℕ} {s t a b : T.A} :
    letI := T.commRing
    T.Pencil W s t → a ∈ T.H V → b ∈ T.H V → s * b = t * a →
      ∃ u ∈ T.H (V - W), a = s * u ∧ b = t * u
  pencil_lift {W V : HMat ℕ} {s t a : T.A} :
    letI := T.commRing
    T.Pencil W s t → W.Step → a ∈ T.H V → (∃ r : ℝ, 2 < r ∧ r • W ≤ V) →
      ∃ u ∈ T.H (V - W), ∃ v ∈ T.H (V - W), a = s * u + t * v

/-- Finite levels of the division tower (EC/Tower/Levels.lean). -/
class Levels : Prop where
  level_le (D : ℕ) (W : HMat ℕ) : T.lvl D W ≤ T.H W
  eventually_level {W : HMat ℕ} {s : T.A} :
    s ∈ T.H W → ∀ᶠ D in divFilter, s ∈ T.lvl D W
  finite_level (D : ℕ) (W : HMat ℕ) :
    letI := T.commRing; letI := T.algebra
    Module.Finite KB (T.lvl D W)
  mul_level {D : ℕ} {W V : HMat ℕ} {s t : T.A} :
    letI := T.commRing
    s ∈ T.lvl D W → t ∈ T.lvl D V → s * t ∈ T.lvl D (W + V)
  level_zero {D : ℕ} :
    letI := T.commRing; letI := T.algebra
    0 < D → T.lvl D 0 = 1
  level_mono {D D' : ℕ} : 0 < D' → D ∣ D' → ∀ W, T.lvl D W ≤ T.lvl D' W
  level_standard {D : ℕ} {W : HMat ℕ} {s : T.A} :
    letI := T.commRing
    s ∈ T.lvl D W → s ≠ 0 → 0 < D ∧ (D ^ 2 • W).Standard True colorOf

/-- Core bridge between ordinary geometry and the division tower (EC/Tower/Bridge.lean). -/
structure CoreBridge where
  ofSection :
    letI := T.commRing; letI := T.algebra; letI := T.X.commRing; letI := T.X.algebra
    ℕ → AG.Line T.X → T.X.Fn →ₗ[KB] T.A
  levelSection :
    letI := T.commRing; letI := T.algebra; letI := T.X.commRing; letI := T.X.algebra
    ℕ → HMat ℕ → T.A →ₗ[KB] T.X.Fn
  ofSection_mem {D : ℕ} {L : AG.Line T.X} {W : HMat ℕ} :
    0 < D → T.E.StrictWidth KB Curve.kbI colorOf L (D ^ 2 • W) →
    ∀ s, ofSection D L s ∈ T.H W
  ofSection_inj {D : ℕ} {L : AG.Line T.X} :
    0 < D → T.Strict L → Set.InjOn (ofSection D L) (L.sects : Set T.X.Fn)
  ofSection_one {D : ℕ} :
    letI := T.commRing; letI := T.X.commRing
    0 < D → ofSection D (T.levelLine D 0) 1 = 1
  ofSection_level_mem {D : ℕ} {W : HMat ℕ} :
    0 < D → (D ^ 2 • W).Standard True colorOf →
    ∀ s, ofSection D (T.levelLine D W) s ∈ T.lvl D W
  levelSection_mem (D : ℕ) (W : HMat ℕ) (a : T.A) :
    levelSection D W a ∈ (T.levelLine D W).sects
  levelSection_ofSection {D : ℕ} {W : HMat ℕ} {s : T.X.Fn} :
    0 < D → (D ^ 2 • W).Standard True colorOf → s ∈ (T.levelLine D W).sects →
    levelSection D W (ofSection D (T.levelLine D W) s) = s
  ofSection_levelSection {D : ℕ} {W : HMat ℕ} {a : T.A} :
    a ∈ T.lvl D W → ofSection D (T.levelLine D W) (levelSection D W a) = a

/-- Full bridge extending CoreBridge with pullbacks, transitions, and renaming (EC/Tower/Bridge.lean). -/
structure Bridge extends T.CoreBridge where
  pull_level {D D' : ℕ} {P B : QMat ℕ ℕ} {W : HMat ℕ} {s : T.A} :
    0 < D' → (D ^ 2 • W).Doubled True colorOf → B.Integral True colorOf colorOf →
    D' • P = D • B → s ∈ T.lvl D W → T.pull P s ∈ T.lvl D' (W.pull P)
  sx_level {D : ℕ} : 0 < D → ∀ i, T.sx i ∈ T.lvl D ((2 : ℕ) • HMat.diagId {i})
  sy_level {D : ℕ} : 0 < D → ∀ i, T.sy i ∈ T.lvl D ((3 : ℕ) • HMat.diagId {i})
  sz_level {D : ℕ} : 0 < D → ∀ i, T.sz i ∈ T.lvl D (HMat.diagId {i})
  ren_level {D : ℕ} {W : HMat ℕ} {I : Finset ℕ} {s : T.A} {σ : ℕ → ℕ} :
    W.On I → (∀ i ∈ I, colorOf (σ i) = colorOf i) → Set.InjOn σ I →
    s ∈ T.lvl D W → T.ren σ s ∈ T.lvl D (W.renNat σ)

/-- Tower existence milestone (mirrors OAI EC/Tower/Bridge.lean class Existence). -/
class Existence : Prop where
  exists_tower (E : Curve) :
    ∃ T : Tower, T.E = E ∧ T.Laws ∧ T.Levels ∧ Nonempty T.Bridge

end Tower

end Conjectures.Bsd.MegaEcMrp
