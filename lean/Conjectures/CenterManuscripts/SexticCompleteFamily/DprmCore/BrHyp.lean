import Mathlib.NumberTheory.Dioph
import Mathlib.Computability.Reduce
import Mathlib.Algebra.MvPolynomial.Degrees

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Bridge layer for DPRM: the hypothesis supplied by the Partrec skeleton, and the
final target statements T1 to T5 written as propositions.
-/

namespace DprmCore

/-- The hypothesis provided by `dioph_of_partrec`: the graph of every
Partrec unary function is Diophantine. -/
def PartrecDiophStatement : Prop :=
  ∀ f : ℕ →. ℕ, Nat.Partrec f → Dioph {v : Fin 2 → ℕ | v 1 ∈ f (v 0)}

/-- Assignment of inputs `v` and witnesses `t` to the variables of an integer
polynomial. -/
def asg {k m : ℕ} (v : Fin k → ℕ) (t : Fin m → ℕ) : Fin k ⊕ Fin m → ℤ :=
  Sum.elim (fun i => (v i : ℤ)) (fun j => (t j : ℤ))

/-- T1: every r.e. relation of any arity is Diophantine with natural unknowns. -/
def DPRMNat : Prop :=
  ∀ (k : ℕ) (V : (Fin k → ℕ) → Prop), REPred V →
    ∃ (m : ℕ) (Q : MvPolynomial (Fin k ⊕ Fin m) ℤ),
      ∀ v : Fin k → ℕ, V v ↔ ∃ t : Fin m → ℕ, MvPolynomial.eval (asg v t) Q = 0

/-- T2: integer unknowns. -/
def DPRMInt : Prop :=
  ∀ (k : ℕ) (V : (Fin k → ℕ) → Prop), REPred V →
    ∃ (m : ℕ) (Q : MvPolynomial (Fin k ⊕ Fin m) ℤ),
      ∀ v : Fin k → ℕ, V v ↔ ∃ t : Fin m → ℤ,
        MvPolynomial.eval (Sum.elim (fun i => (v i : ℤ)) t) Q = 0

/-- T3: systems of equations of total degree at most two, integer unknowns. -/
def DPRMQuadSystem : Prop :=
  ∀ (k : ℕ) (V : (Fin k → ℕ) → Prop), REPred V →
    ∃ (m : ℕ) (Qs : List (MvPolynomial (Fin k ⊕ Fin m) ℤ)),
      (∀ q ∈ Qs, q.totalDegree ≤ 2) ∧
      ∀ v : Fin k → ℕ, V v ↔ ∃ t : Fin m → ℤ,
        ∀ q ∈ Qs, MvPolynomial.eval (Sum.elim (fun i => (v i : ℤ)) t) q = 0

/-- T4: a universal Diophantine pair. -/
def DPRMUniversal : Prop :=
  ∃ (m : ℕ) (U : MvPolynomial (Fin 2 ⊕ Fin m) ℤ),
    (∀ W : ℕ → Prop, REPred W → ∃ i : ℕ, ∀ e : ℕ,
        W e ↔ ∃ t : Fin m → ℕ, MvPolynomial.eval (asg ![i, e] t) U = 0) ∧
    REPred (fun p : ℕ => ∃ t : Fin m → ℕ,
        MvPolynomial.eval (asg ![p.unpair.1, p.unpair.2] t) U = 0)

/-- T5: a many-one complete r.e. set given by a Diophantine equation. -/
def DPRMComplete : Prop :=
  ∃ (m : ℕ) (Q : MvPolynomial (Fin 1 ⊕ Fin m) ℤ),
    let K := fun e : ℕ => ∃ t : Fin m → ℕ, MvPolynomial.eval (asg ![e] t) Q = 0
    REPred K ∧ ∀ V : ℕ → Prop, REPred V → ManyOneReducible V K

/-- T5 with quadratic equations (T5 sub 2): a finite system of integer equations of
total degree at most two whose first unknown is the parameter `e` defines a
many-one complete r.e. set. -/
def DPRMQuadComplete : Prop :=
  ∃ (n : ℕ) (Qs : List (MvPolynomial (Fin (n + 1)) ℤ)),
    (∀ q ∈ Qs, q.totalDegree ≤ 2) ∧
    let K := fun e : ℕ => ∃ z : Fin (n + 1) → ℤ, z 0 = (e : ℤ) ∧
      ∀ q ∈ Qs, MvPolynomial.eval z q = 0
    REPred K ∧ ∀ V : ℕ → Prop, REPred V → ManyOneReducible V K

end DprmCore
