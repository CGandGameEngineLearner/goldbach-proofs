import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.Complex.Basic

namespace LanglandsBCKit.GlobalInterfaces

/-! Alternating Arthur truncation. The full group gives the leading
term. The index P runs over proper standard parabolics. The cone uses
strict inequalities in the fundamental weight coordinates. -/

noncomputable section
namespace LanglandsBCGlobal.Arthur

open MeasureTheory
variable {P A X : Type*} {Coset : P → Type*}

def Cuts (A X : Type*) {P : Type*} (Coset : P → Type*) :=
  {d : Σ n : P → ℕ, (∀ p, Coset p → X → Fin (n p) → ℝ) × (∀ p, A → Fin (n p) → ℝ) //
    (∀ p, 0 < d.1 p) ∧
      ∀ p T x, {c : Coset p | ∀ i, d.2.2 p T i < d.2.1 p c x i}.Finite}

namespace Cuts

variable (D : Cuts A X Coset)

abbrev corank : P → ℕ := D.1.1
abbrev height : ∀ p, Coset p → X → Fin (D.corank p) → ℝ := D.1.2.1
abbrev threshold : ∀ p, A → Fin (D.corank p) → ℝ := D.1.2.2

theorem proper (p : P) : 0 < D.corank p := D.2.1 p

theorem finite (p : P) (T : A) (x : X) :
    {c : Coset p | ∀ i, D.threshold p T i < D.height p c x i}.Finite := D.2.2 p T x

def active (p : P) (T : A) (x : X) : Finset (Coset p) := (D.finite p T x).toFinset

theorem memActive (p : P) (T : A) (x : X) (d : Coset p) :
    d ∈ D.active p T x ↔ ∀ i, D.threshold p T i < D.height p d x i :=
  Set.Finite.mem_toFinset _

variable [Fintype P]

def alternate (T : A) (main : X → ℂ) (term : ∀ p, Coset p → X → ℂ) (x : X) : ℂ :=
  main x + ∑ p, (-1 : ℂ) ^ D.corank p * ∑ d ∈ D.active p T x, term p d x

theorem cancel (T : A) (main : X → ℂ) (term : ∀ p, Coset p → X → ℂ)
    (hz : ∀ p x, ∀ d ∈ D.active p T x, term p d x = 0) : D.alternate T main term = main := by
  funext x
  unfold alternate
  rw [Finset.sum_eq_zero (fun p _ => by rw [Finset.sum_eq_zero (hz p x), mul_zero]), add_zero]

theorem expand (T : A) (main main' : X → ℂ) (term term' : ∀ p, Coset p → X → ℂ) :
    D.alternate T (main + main') (fun p d x => term p d x + term' p d x) =
      D.alternate T main term + D.alternate T main' term' := by
  funext x
  simp only [alternate, Pi.add_apply, Finset.sum_add_distrib, mul_add]
  exact add_add_add_comm _ _ _ _

end Cuts

def Averages (X : Type*) {P : Type*} (Coset : P → Type*) (N : P → Type*)
    [∀ p, MeasurableSpace (N p)] :=
  {v : ∀ p, Measure (N p) // ∀ p, IsProbabilityMeasure (v p)} ×
    (∀ p, Coset p → X → N p → X)

namespace Averages

variable {N : P → Type*} [∀ p, MeasurableSpace (N p)]
  (U : Averages X Coset N) (D : Cuts A X Coset)

abbrev volume : ∀ p, Measure (N p) := U.1.1
abbrev orbit : ∀ p, Coset p → X → N p → X := U.2

theorem probability (p : P) : IsProbabilityMeasure (U.volume p) := U.1.2 p

def term (f : X → ℂ) (p : P) (d : Coset p) (x : X) : ℂ :=
  ∫ n, f (U.orbit p d x n) ∂U.volume p

def Regular (f : X → ℂ) : Prop :=
  ∀ p d x, Integrable (fun n => f (U.orbit p d x n)) (U.volume p)

def Cuspidal (f : X → ℂ) : Prop := U.Regular f ∧ ∀ p d x, U.term f p d x = 0

variable [Fintype P]

def truncate (T : A) (f : X → ℂ) := D.alternate T f (U.term f)

theorem fixed (T : A) {f : X → ℂ} (h : U.Cuspidal f) : U.truncate D T f = f :=
  D.cancel _ _ _ (fun p x d _ => h.2 p d x)

theorem add (T : A) {f g : X → ℂ} (hf : U.Regular f) (hg : U.Regular g) :
    U.truncate D T (f + g) = U.truncate D T f + U.truncate D T g := by
  have e : U.term (f + g) = fun p d x => U.term f p d x + U.term g p d x :=
    funext fun p => funext fun d => funext fun x => integral_add (hf p d x) (hg p d x)
  rw [truncate, e, D.expand]
  rfl

theorem scale (T : A) (c : ℂ) (f : X → ℂ) :
    U.truncate D T (c • f) = c • U.truncate D T f := by
  funext x
  simp only [truncate, Cuts.alternate, term, Pi.smul_apply, smul_eq_mul, integral_const_mul,
    mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun d _ => mul_left_comm _ _ _

def diagonal (T : A) (K : X → X → ℂ) (x : X) := U.truncate D T (K x) x

end Averages
end LanglandsBCGlobal.Arthur
end

end LanglandsBCKit.GlobalInterfaces
