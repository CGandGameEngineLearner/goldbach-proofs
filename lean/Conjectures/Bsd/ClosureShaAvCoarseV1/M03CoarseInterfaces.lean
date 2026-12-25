import Conjectures.Bsd.ClosureShaAvCoarseV1.M02PvAvStandard

/-!
Faithful, zero-instance, zero-theorem, zero-proxy export of the 5 pure-Mathlib
coarse blocks of OAI/NumberTheory/ShaAV/Finiteness.lean:
  1. ReembedKit         (Line/Reembed)
  2. ShiftLaw           (Line/Shift)
  5. Approximation      (Seed/Request + ShaFiniteness/Base + SF/Base + Twist/Approx)
  6. NoSimpleBad        (NoSimpleBad)
  7. NoBad              (NoBad)
plus the verbatim Poincare.Reduction and Descent.Proof glue signatures feeding
directly into Conjectures.Bsd.PatchShaFaithful.SAV.ShaFinite.

Honest audit note: ArenaTheory (SF/ArenaImpossible) and MX.Theory (MX/Theory)
are NOT approximated with proxies here because their verbatim types depend on
the full RankCircuits.NSA / Trop / Pas / Grid / ShaFiniteness.Op / Jets stack.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/ShaAV/Twist/{Action,AV}
  OAI/NumberTheory/ShaAV/Line/{Reembed,Shift}
  OAI/NumberTheory/ShaAV/{NoBad,NoSimpleBad,Poincare/Reduction,Descent/Proof}
  OAI/NumberTheory/ShaAV/Seed/Request
  OAI/NumberTheory/ShaAV/SF/Base
  OAI/NumberTheory/ShaFiniteness/{Base,Twist/Approx}
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1.SAV

open Conjectures.Bsd.ShaAvCoarseV1 Filter Module Real

/-! ## Actions, GActions, and Twists (Twist.Action, Twist.AV) -/

/-- Action of automorphisms of the complex field fixing F. -/
structure Action (F : Amb) (X : Type*) where
  act : fixer F → X → X
  act_one (x) : act 1 x = x
  act_mul (g h) (x) : act (g * h) x = act g (act h x)

def Action.Defined {F : Amb} {X : Type*} (A : Action F X) (K : Amb) (x : X) : Prop :=
  ∀ g : fixer F, Fixes g.val K → A.act g x = x

def Action.Smooth {F : Amb} {X : Type*} (A : Action F X) (x : X) : Prop :=
  ∃ K : Amb, NumberField K ∧ A.Defined K x

/-- Additive group with action. -/
structure GAction (F : Amb) (X : Type*) [AddCommGroup X] extends Action F X where
  act_add (g) (x y) : act g (x + y) = act g x + act g y

namespace GAction

def actHom {F : Amb} {X : Type*} [AddCommGroup X] (A : GAction F X) (g : fixer F) : X →+ X where
  toFun := A.act g
  map_zero' := add_left_cancel (show A.act g 0 + A.act g 0 = A.act g 0 + 0 by
    rw [← A.act_add, add_zero, add_zero])
  map_add' := A.act_add g

def boundary {F : Amb} {X : Type*} [AddCommGroup X] (A : GAction F X) :
    X →+ (fixer F → X) where
  toFun x g := A.act g x - x
  map_zero' := funext fun g => by change A.actHom g 0 - 0 = 0; simp
  map_add' x y := funext fun g => by
    change A.act g (x + y) - (x + y) = A.act g x - x + (A.act g y - y)
    rw [A.act_add]
    abel

abbrev Class {F : Amb} {X : Type*} [AddCommGroup X] (A : GAction F X) :=
  (fixer F → X) ⧸ A.boundary.range

def mkClass {F : Amb} {X : Type*} [AddCommGroup X] (A : GAction F X) :
    (fixer F → X) →+ A.Class := QuotientAddGroup.mk' _

end GAction

/-- Twisted action, locally soluble at every finite place, with chosen centers. -/
structure Twist {F : Amb} {X : Type*} [AddCommGroup X] (A : GAction F X) extends Action F X where
  act_add_auto (g) (x y) : act g (x + y) = act g x + A.act g y
  smooth_zero : toAction.Smooth 0
  ctr {p : Nat.Primes} : Pad p → X
  cov {p : Nat.Primes} (e e' : Pad p) (g : fixer F)
    (h : letI : Fact p.val.Prime := ⟨p.property⟩
         ∀ z, ‖e' (g.val z)‖ = ‖e z‖) :
    act g (ctr e) = ctr e'
  defined_ctr {p : Nat.Primes} (e : Pad p) : toAction.Defined (padQ e) (ctr e)

namespace Twist

def coc {F : Amb} {X : Type*} [AddCommGroup X] {A : GAction F X} (T : Twist A)
    (g : fixer F) : X := T.act g 0

def Killed {F : Amb} {X : Type*} [AddCommGroup X] {A : GAction F X} (T : Twist A)
    (m : ℕ) : Prop := ∀ g, m • T.coc g = 0

def toClass {F : Amb} {X : Type*} [AddCommGroup X] {A : GAction F X} (T : Twist A) :
    A.Class := A.mkClass T.coc

def period {F : Amb} {X : Type*} [AddCommGroup X] {A : GAction F X} (T : Twist A) : ℕ :=
  addOrderOf T.toClass

def Hard {F : Amb} {X : Type*} [AddCommGroup X] {A : GAction F X} (T : Twist A)
    (r : ℝ) : Prop :=
  ∀ (x : X) (S : Finset X), (∀ g, T.act g x ∈ S) → r ≤ S.card

end Twist

/-- There are twists of arbitrarily large period. -/
def GAction.Unbounded {F : Amb} {X : Type*} [AddCommGroup X] (A : GAction F X) : Prop :=
  ∀ n : ℕ, ∃ T : Twist A, n ≤ T.period

/-- Action by conjugating coordinates over a field of definition (Twist.AV). -/
def AV.auto (X : AV) {F : Amb} (d : X.Defined F) : @GAction F X.pts X.add :=
  letI : AddCommGroup X.pts := X.add
  have act_one_h : ∀ x : X.pts, X.toPV.act 1 x = x := by
    intro x
    unfold PV.act
    split
    · rename_i e
      exact X.coord_injective e.choose_spec
    · rfl
  have act_mul_h : ∀ (g h : AutC), X.toPV.Stable g → X.toPV.Stable h →
      ∀ x : X.pts, X.toPV.act (g * h) x = X.toPV.act g (X.toPV.act h x) := by
    intro g h hg hh x
    have eqc : X.coord (X.toPV.act g (X.toPV.act h x)) = (g * h) ∘ X.coord x :=
      funext fun i => by rw [hg.coord_act, hh.coord_act]; rfl
    unfold PV.act
    split
    · rename_i e
      exact X.coord_injective (e.choose_spec.trans eqc.symm)
    · rename_i he
      exact (he ⟨_, eqc⟩).elim
  { act := fun g => X.toPV.act g.val
    act_one := act_one_h
    act_mul := fun g h => act_mul_h g.val h.val (d g.property).toStable (d h.property).toStable
    act_add := fun g => (d g.property).act_add }

/-! ## Scales for Approximations (ShaFiniteness.Base, ShaAV.SF.Base, Twist.Approx) -/

/-- Base scale parameter (ShaFiniteness.Base). -/
structure Param where
  t : ℕ
  t_big : Real.exp 1e100 ≤ t

namespace Param

def a : ℕ := 200
def A : ℕ := 2000
def C : ℕ := 20000000
def B : ℕ := 200000000

/-- Transparent replacement for pow2Aux (identical type and value). -/
def pow2Aux (n : ℕ) : { x : ℕ // x = 2 ^ n } := ⟨2 ^ n, rfl⟩

def r (u : Param) : ℕ := (pow2Aux u.t).val
def X (u : Param) : ℝ := u.r
def P (u : Param) : ℝ := u.X ^ 100
def h (u : Param) : ℝ := Real.log u.X
def L (u : Param) : ℝ := u.h * 100
def D (u : Param) : ℕ := (pow2Aux ((100 * B) * u.t)).val
def d (u : Param) : ℕ := (pow2Aux (10000 * u.t)).val
def W (u : Param) : ℕ := (pow2Aux (6000100 * u.t)).val

end Param

def stepsAux (dim : ℕ) : ℕ := (100 * (1 + dim) * Param.B) * (2 * dim)

/-- Higher-dimensional scale parameter (ShaAV.SF.Base). -/
structure ParamV where
  base : Param
  dim : ℕ
  Y : ℕ
  i : ℕ
  dim_pos : 0 < dim
  t_eq' : base.t = i * dim
  y_big : Real.exp 1e100 ≤ Y
  y_small : (Y : ℝ) ≤ (base.t : ℝ) ^ (1e-8 : ℝ)
  steps_bound : stepsAux dim ≤ Y

def largeV (dim : ℕ) : Filter ParamV :=
  comap ParamV.Y atTop ⊓ principal {u | u.dim = dim}

namespace ParamV

abbrev t (u : ParamV) := u.base.t
abbrev r (u : ParamV) := u.base.r
abbrev X (u : ParamV) := u.base.X
abbrev h (u : ParamV) := u.base.h
abbrev L (u : ParamV) := u.base.L

def big (u : ParamV) : Param where
  t := u.t * (1 + u.dim)
  t_big := le_trans u.base.t_big (Nat.cast_le.mpr (Nat.le_mul_of_pos_right _ (by omega)))

def P (u : ParamV) : ℝ := u.big.P
def f (u : ParamV) : ℝ := u.X ^ 60 / u.P
def D (u : ParamV) : ℕ := u.big.D
def d (u : ParamV) : ℕ := u.big.d
def W (u : ParamV) : ℕ := u.big.W

end ParamV

/-- Frequency condition over embeddings at p (ShaFiniteness.Twist.Approx). -/
def Often (K : Amb) [NumberField K] {p : Nat.Primes}
    (r : ℝ) (f : Pad p → Prop) : Prop :=
  ∃ s : Finset (FinEmb K p),
    r * finrank ℚ K ≤ s.card ∧ ∀ e, padRes K e ∈ s → f e

/-! ## Coarse Block 1/7: ReembedKit (OAI/NumberTheory/ShaAV/Line/Reembed) -/

/-- Every AV admits a projective reembedding satisfying the Standard hypotheses. -/
class ReembedKit : Prop where
  reembed (X : AV) :
    letI : AddCommGroup X.pts := X.add
    ∃ (Y : AV),
      letI : AddCommGroup Y.pts := Y.add
      ∃ (e : X.pts ≃+ Y.pts),
        X.toPV.Reg Y.toPV e ∧ Y.toPV.Reg X.toPV e.symm ∧ Y.Standard ∧
        ∀ g, X.Stable g → Y.Stable g ∧ ∀ x, e (X.toPV.act g x) = Y.toPV.act g (e x)

/-! ## Coarse Block 2/7: ShiftLaw (OAI/NumberTheory/ShaAV/Line/Shift) -/

/-- Frame scalar for H(x)^(m+1) H(y)^(m(m+1)) / (H(x+y)^m H(x-m y)). -/
def AV.shift (X : AV) (m : ℕ) (x y : X.pts) : ℂ :=
  letI : AddCommGroup X.pts := X.add
  match m with
  | 0 => 1
  | 1 => X.para x y
  | k + 2 => X.shift (k + 1) x y ^ 2 / X.shift k x y *
      X.para (x - (k + 1) • y) y

/-- Translation scalar interface (Line/Shift). -/
class ShiftLaw : Prop where
  ne (X : AV) [X.Standard] (m : ℕ) (x y : X.pts) : X.shift m x y ≠ 0
  equivariant (X : AV) [X.Standard] {g : AutC} (hg : X.Stable g) (m : ℕ) (x y : X.pts) :
    X.shift m (X.toPV.act g x) (X.toPV.act g y) = g (X.shift m x y)
  isometry (X : AV) [X.Standard] [X.Algebraic] (w : World) (m : ℕ) (x y : X.pts) :
    letI : AddCommGroup X.pts := X.add
    w.v (X.shift m x y) * X.weight w x ^ (m + 1) * X.weight w y ^ (m * (m + 1)) =
      X.weight w (x + y) ^ m * X.weight w (x - m • y)
  left (X : AV) [X.Standard] {m : ℕ} {f h}
    (hf : f ∈ X.toPV.forms m) (hh : h ∈ X.toPV.forms 1) (y : X.pts) :
    letI : AddCommGroup X.pts := X.add
    (fun x => X.shift m x y * f (x + y) * h (x - m • y)) ∈ X.toPV.forms (m + 1)
  right (X : AV) [X.Standard] {m : ℕ} {f h}
    (hf : f ∈ X.toPV.forms m) (hh : h ∈ X.toPV.forms 1) (x : X.pts) :
    letI : AddCommGroup X.pts := X.add
    (fun y => X.shift m x y * f (x + y) * h (x - m • y)) ∈ X.toPV.forms (m * (m + 1))
  split (X : AV) [X.Standard] {m : ℕ} {f h}
    (hf : f ∈ X.toPV.forms m) (hh : h ∈ X.toPV.forms 1) :
    letI : AddCommGroup X.pts := X.add
    (fun p : X.pts × X.pts => X.shift m p.1 p.2 * f (p.1 + p.2) * h (p.1 - m • p.2)) ∈
      Submodule.span ℂ {g | ∃ s ∈ X.toPV.forms (m + 1), ∃ t ∈ X.toPV.forms (m * (m + 1)),
        g = fun p => s p.1 * t p.2}

/-! ## Coarse Block 5/7: Approximation (OAI/NumberTheory/ShaAV/Seed/Request) -/

namespace Approx

structure Input {X : AV} {F : Amb} {d : X.Defined F}
    (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes) (M : ℕ)
    (T : @Twist F X.pts X.add (X.auto d)) : Prop where
  clean : p ∉ S
  low : u.P ≤ log p.val
  high : log p.val ≤ 2 * u.P
  ple : p.val ≤ M
  logM : log M ≤ u.P ^ 103
  killed : @Twist.Killed F X.pts X.add (X.auto d) T M
  hard : @Twist.Hard F X.pts X.add (X.auto d) T (exp (u.P ^ 101))

structure Fine {X : AV} {F : Amb} {d : X.Defined F}
    (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes)
    (T : @Twist F X.pts X.add (X.auto d)) (K : Amb) [NumberField K] (z : X.pts) : Prop where
  le : F ≤ K
  grid : ∀ τ : X.pts,
    letI : AddCommGroup X.pts := X.add
    u.D • τ = 0 → X.toPV.Rat K τ
  defined : (@Twist.toAction F X.pts X.add (X.auto d) T).Defined K z
  algebraic : X.toPV.Rat alg z
  unram : Unram K p
  logdeg : log (finrank ℚ K) ≤ u.P ^ 110
  disc : rdLog K ≤ u.P ^ 900
  exc : ∀ q ∈ S, ∀ v : Pad q, localDiff K v ≤ u.L * √u.L

def Output {X : AV} {F : Amb} {d : X.Defined F}
    (S : Finset Nat.Primes) (u : ParamV) (p : Nat.Primes)
    (T : @Twist F X.pts X.add (X.auto d)) : Prop :=
  letI : AddCommGroup X.pts := X.add
  (∃ (K : Amb) (_ : NumberField K) (z : X.pts),
    Fine S u p T K z ∧ X.height z ≤ u.P ^ 2 / (u.D : ℝ) ^ 2 ∧
    Often K (1 - (u.P ^ 200)⁻¹) (fun v : Pad p =>
      ∃ τ : X.pts, u.D • τ = 0 ∧ X.toPV.chord (.fin v) z (T.ctr v + τ) < 1)) ∧
  (∀ τ : X.pts, u.D • τ = 0 → ∃ (K : Amb) (_ : NumberField K) (z : X.pts),
    Fine S u p T K z ∧ X.height z ≤ u.X ^ 20 ∧
    Often K u.f (fun v : Pad p => X.toPV.chord (.fin v) z (T.ctr v) < 1) ∧
    Often K u.f (fun v : Pad p => X.toPV.chord (.fin v) z (T.ctr v + τ) < 1))

def Requests (X : AV) : Prop :=
  ∃ F₀ : Amb, NumberField F₀ ∧
    ∀ (F : Amb) [NumberField F], F₀ ≤ F → ∀ d : X.Defined F,
    ∃ S₀, ∀ S : Finset Nat.Primes, S₀ ⊆ S →
    ∀ᶠ u in largeV X.g, ∀ p M (T : @Twist F X.pts X.add (X.auto d)),
    Input S u p M T → Output S u p T

end Approx

/-- Both point-construction requests achievable in the asymptotic regime. -/
class Approximation : Prop where
  requests (X : AV) [X.Algebraic] [X.Standard] [X.Simple] :
    Approx.Requests X

/-! ## Coarse Block 6/7: NoSimpleBad (OAI/NumberTheory/ShaAV/NoSimpleBad) -/

/-- Simple case of period boundedness. -/
class NoSimpleBad : Prop where
  ok (X : AV) [X.Simple] [X.Standard] (F : Amb) [NumberField F] (h : X.Defined F) :
    ¬ @GAction.Unbounded F X.pts X.add (X.auto h)

/-! ## Coarse Block 7/7: NoBad (OAI/NumberTheory/ShaAV/NoBad) -/

/-- Period boundedness for arbitrary abelian varieties. -/
class NoBad : Prop where
  ok (X : AV) (F : Amb) [NumberField F] (h : X.Defined F) :
    ¬ @GAction.Unbounded F X.pts X.add (X.auto h)

/-! ## Reduction & Descent Glue Interfaces (Poincare/Reduction, Descent/Proof) -/

/-- Poincare.Reduction signature: simple period boundedness implies general NoBad. -/
def PoincareReductionProp : Prop :=
  [TorusKit] → [ReembedKit] → [NoSimpleBad] → NoBad

/-- Descent.Proof signature: NoBad + background geometry implies PatchShaFaithful.SAV.ShaFinite. -/
def PoincareDescentProp : Prop :=
  [HasProjectiveModel] → [NoBad] → [TorusKit] → [MetricKit] → [ReembedKit] →
    Conjectures.Bsd.PatchShaFaithful.SAV.ShaFinite

end Conjectures.Bsd.ShaAvCoarseV1.SAV
