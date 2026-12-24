import Conjectures.CenterManuscripts.PlaneHighDecision.Symbol

namespace Conjectures.CenterManuscripts.PlaneHighAux.Code

open Polynomial Primrec
open SystemOps (L)

abbrev R := S × S
abbrev T := R × S

def parVar (i : ℕ) := sym (Nat.pair 0 i)
def cubic : S := [(3, lit 1), (1, parVar 0), (0, parVar 1)]
def scalar (c : ℤ) : T := ((sc (lit c), []), sc (lit 1))
def prod (x y : T) : T :=
  ((times x.1.1 y.1.1 ++ times cubic (times x.1.2 y.1.2),
    times x.1.1 y.1.2 ++ times x.1.2 y.1.1), times x.2 y.2)
def plus (x y : T) : T :=
  ((times x.1.1 y.2 ++ times y.1.1 x.2, times x.1.2 y.2 ++ times y.1.2 x.2),
    times x.2 y.2)
def power (x : T) (i : ℕ) : T := (List.range i).foldr (fun _ y => prod x y) (scalar 1)
def mono (x y : T) (t : ℤ × ℕ × ℕ) : T :=
  prod (prod (scalar t.1) (power x t.2.1)) (power y t.2.2)
def total (x y : T) (l : Input) : T := l.foldr (fun t z => plus (mono x y t) z) (scalar 0)
def zeros (x : T) := equations x.1.1 ++ equations x.1.2

variable (ρ : Env)

def param (i : ℕ) := ρ (Nat.pair 0 i)
noncomputable abbrev model := curve (param ρ 0) (param ρ 1)
noncomputable def decode (x : T) : FracData Ground :=
  ⟨read ρ x.1.1, read ρ x.1.2, read ρ x.2⟩

noncomputable def act (s : S) := aeval (U (model ρ)) (read ρ s)
noncomputable def topVal (x : T) := act ρ x.1.1 + act ρ x.1.2 * V (model ρ)
def realize (x : T) (z : (model ρ).FunctionField) :=
  act ρ x.2 ≠ 0 ∧ topVal ρ x = z * act ρ x.2

theorem start (x : T) (hx : (decode ρ x).d ≠ 0) :
    realize ρ x ((decode ρ x).value (model ρ)) := by
  have h : act ρ x.2 ≠ 0 := (decode ρ x).denominator_ne _ hx
  exact ⟨h, (div_mul_cancel₀ _ h).symm⟩

theorem act_cubic : act ρ cubic = V (model ρ) ^ 2 := by
  rw [short_rel, act, cubic, read_cons, read_cons, read_cons, read_nil]
  simp only [parVar, val_lit, val_sym, ← C_mul_X_pow_eq_monomial, Int.cast_one, map_one,
    one_mul, pow_one, pow_zero, mul_one, add_zero, model, param, rhs, add_assoc]

theorem scalar_ok (c : ℤ) : realize ρ (scalar c) c := by
  simp [realize, scalar, act, topVal]

variable {ρ} {x y : T} {u v : (model ρ).FunctionField}

theorem prod_ok (hx : realize ρ x u) (hy : realize ρ y v) : realize ρ (prod x y) (u * v) := by
  have h (s t : S) : act ρ (times s t) = act ρ s * act ρ t := by simp [act]
  have ha (s t : S) : act ρ (s ++ t) = act ρ s + act ρ t := by simp [act]
  refine ⟨by rw [prod, h]; exact mul_ne_zero hx.1 hy.1, ?_⟩
  simp only [topVal, prod, h, ha, act_cubic]
  rw [mul_mul_mul_comm u v, ← hx.2, ← hy.2]
  unfold topVal
  ring

theorem plus_ok (hx : realize ρ x u) (hy : realize ρ y v) : realize ρ (plus x y) (u + v) := by
  have h (s t : S) : act ρ (times s t) = act ρ s * act ρ t := by simp [act]
  have ha (s t : S) : act ρ (s ++ t) = act ρ s + act ρ t := by simp [act]
  refine ⟨by rw [plus, h]; exact mul_ne_zero hx.1 hy.1, ?_⟩
  simp only [topVal, plus, h, ha]
  have h₁ := hx.2
  have h₂ := hy.2
  unfold topVal at h₁ h₂
  linear_combination act ρ y.2 * h₁ + act ρ x.2 * h₂

theorem power_ok (hx : realize ρ x u) (i : ℕ) : realize ρ (power x i) (u ^ i) := by
  have h (l : List ℕ) :
      realize ρ (l.foldr (fun _ y => prod x y) (scalar 1)) (u ^ l.length) := by
    induction l with
    | nil => simpa using scalar_ok ρ 1
    | cons a l ih =>
      rw [List.length_cons, pow_succ', List.foldr_cons]
      exact prod_ok hx ih
  simpa only [power, List.length_range] using h (List.range i)

theorem total_ok (hx : realize ρ x u) (hy : realize ρ y v) (l : Input) :
    realize ρ (total x y l) (MvPolynomial.aeval ![u,v] (sparse l)) := by
  induction l with
  | nil => simpa [total, sparse] using scalar_ok ρ 0
  | cons t l ih =>
    have h : sparse (t :: l) = MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 *
        MvPolynomial.X 1 ^ t.2.2 + sparse l := by simp [sparse]
    rw [h, map_add, map_mul, map_mul, map_pow, map_pow, MvPolynomial.aeval_X,
      MvPolynomial.aeval_X, MvPolynomial.aeval_C, Subsingleton.elim
        (algebraMap ℤ (model ρ).FunctionField) (Int.castRingHom _)]
    exact plus_ok (prod_ok (prod_ok (scalar_ok ρ _) (power_ok hx _)) (power_ok hy _)) ih

theorem zeros_ok (hx : realize ρ x u) : (∀ c ∈ zeros x, val ρ c = 0) ↔ u = 0 := by
  rw [zeros, List.forall_mem_append, equations_ok, equations_ok]
  constructor
  · rintro ⟨h, k⟩
    have ht := hx.2.symm
    simp only [topVal, act, h, k, map_zero, zero_mul, add_zero] at ht
    exact (mul_eq_zero.mp ht).resolve_right hx.1
  · intro h
    apply eval_lin_zero (model ρ)
    exact hx.2.trans (by rw [h, zero_mul])

end Conjectures.CenterManuscripts.PlaneHighAux.Code
