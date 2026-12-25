import Mathlib

/-!
Faithful, zero-instance, zero-theorem, zero-proxy export of the ambient field,
place, world, absolute summation, and padic-embedding layer used by the coarse
blocks of SAV.afterBaseChange.

Source: openai/math at 25d68c071b4859f800ddbe07a3d51f37830104d2 (Apache-2.0):
  OAI/NumberTheory/RankCircuits/Place{,/Height,/Frobenius}
  OAI/NumberTheory/RankCircuits/EC/{Atlas,World}
  OAI/NumberTheory/RankCircuits/Mist/Absolute
  OAI/NumberTheory/ShaFiniteness/Green/{Amb,Galois,World,Asum}
  OAI/NumberTheory/ShaFiniteness/Pad/Defs
  OAI/NumberTheory/ShaAV/Metric/{Sup,Slack}
  OAI/NumberTheory/ShaAV/Analytic/Defs
-/

noncomputable section

namespace Conjectures.Bsd.ShaAvCoarseV1

open Filter NumberField Module

/-! ## Ambient field conventions (Green.Amb) -/

abbrev Amb := IntermediateField ℚ ℂ
abbrev AutC := ℂ ≃+* ℂ

/-- The algebraic numbers in the ambient complex field. -/
def alg : Amb := algebraicClosure ℚ ℂ

def Fixes (g : AutC) (K : Amb) : Prop := ∀ z ∈ K, g z = z

/-- Fixing subgroup of a subfield. -/
def fixer (K : Amb) : Subgroup AutC where
  carrier := {g | Fixes g K}
  one_mem' := fun _ _ => rfl
  mul_mem' := fun {g _h} hg hh x hx => (congrArg g (hh x hx)).trans (hg x hx)
  inv_mem' := fun {g} hg x hx => g.injective ((g.apply_symm_apply x).trans (hg x hx).symm)

/-! ## Places, Frobenius, and discriminants (RankCircuits.Place) -/

abbrev Cp (p : Nat.Primes) : Type :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  PadicComplex p.val

abbrev Arch (K : Type*) [Field K] := K →+* ℂ
abbrev FinEmb (K : Type*) [Field K] (p : Nat.Primes) := K →+* Cp p
abbrev FinPlace (K : Type*) [Field K] := Σ p : Nat.Primes, FinEmb K p

inductive Place (K : Type*) [Field K]
  | arch (σ : Arch K)
  | fin (e : FinPlace K)

def Place.abs {K : Type*} [Field K] : Place K → AbsoluteValue K ℝ
  | .arch σ => (NormedField.toAbsoluteValue ℂ).comp σ.injective
  | .fin e =>
    letI : Fact e.1.val.Prime := ⟨e.1.property⟩
    (NormedField.toAbsoluteValue (Cp e.1)).comp e.2.injective

/-- Sum over places normalized by degree. -/
def psum {K : Type*} [Field K] [NumberField K] (f : Place K → ℝ) : ℝ :=
  (∑ᶠ v, f v) / Module.finrank ℚ K

/-- Unramified at p. -/
def Unram (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : Prop :=
  ¬ (p.val : ℤ) ∣ discr K

/-- Inertia predicate at a finite embedding. -/
def IsInertia {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x‖ < 1

/-- Frobenius predicate at a finite embedding. -/
def IsFrobenius {K : Type*} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) (σ : Gal(K/ℚ)) : Prop :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  ∀ x, ‖v x‖ ≤ 1 → ‖v (σ x) - v x ^ p.val‖ < 1

/-- Log root discriminant. -/
def rdLog (K : Type*) [Field K] [NumberField K] : ℝ :=
  Real.log |(discr K : ℝ)| / finrank ℚ K

/-- Local contribution to log root discriminant. -/
def diffLog (K : Type*) [Field K] [NumberField K] (p : Nat.Primes) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  0 - Real.log ‖(discr K : Cp p)‖ / finrank ℚ K

/-! ## Nonarchimedean absolute values and worlds (EC.Atlas, EC.World, Mist.Absolute) -/

class Ultra {K : Type*} [Field K] (v : AbsoluteValue K ℝ) : Prop where
  na : IsNonarchimedean v

/-- Place on the complex field. -/
inductive World
  | inf (g : ℂ ≃+* ℂ)
  | fin {p : Nat.Primes} (g : ℂ ≃+* Cp p)

def World.v : World → AbsoluteValue ℂ ℝ
  | .inf g => (NormedField.toAbsoluteValue ℂ).comp g.toRingHom.injective
  | .fin (p := p) g =>
    letI : Fact p.val.Prime := ⟨p.property⟩
    (NormedField.toAbsoluteValue (Cp p)).comp g.toRingHom.injective

/-- Archimedean loss factor. -/
def World.loss : World → ℝ → ℝ
  | .inf _, r => r
  | .fin _, _ => 1

/-- Maximum absolute value in a finite tuple (zero if empty). -/
def World.sup (w : World) {ι : Type*} (x : ι → ℂ) : ℝ :=
  ⨆ i, w.v (x i)

/-- Sup norm of Pluecker coordinates of a pair. -/
def World.wedge (w : World) {ι : Type*} (x y : ι → ℂ) : ℝ :=
  w.sup (fun p : ι × ι => x p.1 * y p.2 - x p.2 * y p.1)

/-! ## Domain of absolute summation (Green.World) -/

/-- Change world by an automorphism. -/
def wact (w : World) (g : AutC) : World :=
  match w with
  | .inf e => .inf (g.trans e)
  | .fin e => .fin (g.trans e)

/-- Restrict a world to a place (embedding) of K. -/
def place (K : Amb) (w : World) : Place K :=
  match w with
  | .inf e => .arch (e.toRingHom.comp K.val.toRingHom)
  | .fin e => .fin ⟨_, e.toRingHom.comp K.val.toRingHom⟩

/-- A function of absolute places factors through embeddings of K. -/
def Over (K : Amb) {α : Type*} (f : World → α) : Prop :=
  ∀ ⦃w w'⦄, place K w = place K w' → f w = f w'

/-- Domain of absolute summation. -/
structure WFinite (f : World → ℝ) : Prop where
  field : ∃ (K : Amb), NumberField K ∧ Over K f
  fin : ∀ᶠ p : Nat.Primes in cofinite, ∀ (w : ℂ ≃+* Cp p), f (.fin w) = 0

/-- Sum over absolute places, meaningful on WFinite functions. -/
def asum : (World → ℝ) →ₗ[ℝ] ℝ :=
  Classical.epsilon fun l =>
    ∀ (K : Amb) [NumberField K] (f : Place K → ℝ), (∀ᶠ v in cofinite, f v = 0) →
      l (fun w => f (place K w)) = psum f

/-! ## Absolute finite places in the ambient-field convention (Pad.Defs) -/

/-- A choice of isomorphism at p. -/
abbrev Pad (p : Nat.Primes) := ℂ ≃+* Cp p

def padRes (K : Amb) {p : Nat.Primes} (e : Pad p) : FinEmb K p :=
  e.toRingHom.comp K.val.toRingHom

def padMap {p : Nat.Primes} (e : Pad p) :
    (letI : Fact p.val.Prime := ⟨p.property⟩; ℚ_[p.val] →ₐ[ℚ] ℂ) :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (e.symm.toRingHom.comp (algebraMap _ _)).toRatAlgHom

/-- Copy of Q_p inside the ambient field. -/
def padQ {p : Nat.Primes} (e : Pad p) : Amb :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  (padMap e).fieldRange

/-- Contact of two embeddings on local integers, in log units. -/
def padContact {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v w : FinEmb K p) : ℝ :=
  letI : Fact p.val.Prime := ⟨p.property⟩
  0 - Real.log (⨆ x : 𝓞 K, ‖v x - w x‖)

/-- Log different at an embedding. -/
def localDiffAt {K : Type} [Field K] [NumberField K] {p : Nat.Primes}
    (v : FinEmb K p) : ℝ :=
  ∑ᶠ w, padContact v w

def localDiff (K : Amb) [NumberField K] {p : Nat.Primes} (e : Pad p) : ℝ :=
  localDiffAt (padRes K e)

/-! ## Slack functions (Metric.Slack) -/

/-- A slack factor at each place of Q, at least 1 and trivial almost everywhere. -/
structure Slack where
  toFun : World → ℝ
  one_le' : ∀ w, 1 ≤ toFun w
  wact' : ∀ w g, toFun (wact w g) = toFun w
  cofinite' : ∀ᶠ p : Nat.Primes in cofinite, ∀ e : ℂ ≃+* Cp p, toFun (.fin e) = 1

end Conjectures.Bsd.ShaAvCoarseV1
