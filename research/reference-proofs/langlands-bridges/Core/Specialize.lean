import Conjectures.LanglandsBridges.DanusDiagonalTorusCycleTrace
import Conjectures.LanglandsBridges.V224Part4SupertraceSpecialization

open Conjectures.LanglandsBridges
noncomputable section
open scoped Classical
namespace LiuTrace

/-- Finite parity complex with a chain endomorphism. -/
structure ComplexData where
  V : Type
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  [fin : FiniteDimensional ℂ V]
  d : Module.End ℂ V
  P : Module.End ℂ V
  F : Module.End ℂ V
  sq : d*d = 0
  parity : P*P = 1
  odd : P*d = -(d*P)
  chain : Commute d F

attribute [instance] ComplexData.add ComplexData.mod ComplexData.fin

def str (A : ComplexData) : ℂ := LinearMap.trace ℂ A.V (A.P * A.F)

structure Specialization (A B : ComplexData) where
  s : A.V →ₗ[ℂ] B.V
  t : B.V →ₗ[ℂ] A.V
  a : Module.End ℂ A.V
  b : Module.End ℂ B.V
  h : A.V →ₗ[ℂ] B.V
  sp : s.comp A.P = B.P.comp s
  tp : t.comp B.P = A.P.comp t
  sd : s.comp A.d = B.d.comp s
  td : t.comp B.d = A.d.comp t
  left : t.comp s - 1 = A.d*a + a*A.d
  right : s.comp t - 1 = B.d*b + b*B.d
  compat : B.F.comp s - s.comp A.F = B.d.comp h + h.comp A.d

theorem Specialization.preserve {A B : ComplexData} (u : Specialization A B) : str A = str B :=
  V224Part4SupertraceSpecialization ℂ A.V B.V A.d A.P A.F u.a B.d B.P B.F u.b
    u.s u.h u.t A.sq B.sq A.parity B.parity A.odd B.odd A.chain B.chain
    u.sp u.tp u.sd u.td u.left u.right u.compat

variable {I : Type} [Fintype I]
abbrev Root (n : I → ℕ) := Σ i, Fin (n i)
def rotate (n : I → ℕ) (x : Root n) : Root n :=
  ⟨x.1,⟨(x.2.val + 1) % n x.1, Nat.mod_lt _ (Nat.zero_lt_of_lt x.2.isLt)⟩⟩
def diagonal (n : I → ℕ) (q : ℕ) (f : Root n → Bool) : ℤ :=
  if ∀ x, f (rotate n x) = f x then
    ∏ i : I, if ∃ j : Fin (n i), f ⟨i,j⟩ = true then
      (-1 : ℤ) ^ n i * (-1 : ℤ) ^ (n i - 1) else (q : ℤ) ^ n i
  else 0

structure Gluing (A B : ComplexData) where
  I : Type
  [fi : Fintype I]
  n : I → ℕ
  q : ℕ
  u : ℕ
  large : 1 < q
  pos : ∀ i, 0 < n i
  J : Type
  [fj : Fintype J]
  [dj : DecidableEq J]
  e : Module.Basis J ℂ A.V
  e' : Module.Basis (J × (Root n → Bool)) ℂ B.V
  tensor : ∀ j f,
    LinearMap.toMatrix e' e' (B.P * B.F) (j,f) (j,f) =
      LinearMap.toMatrix e e (A.P * A.F) j j *
        (((q : ℤ)^u * diagonal n q f : ℤ) : ℂ)

attribute [instance] Gluing.fi Gluing.fj Gluing.dj
set_option maxHeartbeats 1800000 in
theorem Gluing.formula {A B : ComplexData} (g : Gluing A B) :
    let m := (g.q : ℤ)^g.u * ∏ i, ((g.q : ℤ)^g.n i - 1)
    str B = str A * (m : ℂ) ∧ 0 < m := by
  let t := (g.q : ℤ)^g.u * ∑ f : Root g.n → Bool, diagonal g.n g.q f
  have ht : t = (g.q : ℤ)^g.u * ∏ i, ((g.q : ℤ)^g.n i - 1) ∧ 0 < t :=
    DanusDiagonalTorusCycleTrace g.I g.n g.q g.u g.large g.pos
  have eq : str B = str A * (t : ℂ) := by
    unfold str
    rw [LinearMap.trace_eq_matrix_trace ℂ g.e', LinearMap.trace_eq_matrix_trace ℂ g.e]
    simp only [Matrix.trace, Matrix.diag_apply, Fintype.sum_prod_type, g.tensor]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    rw [← Finset.mul_sum]
    simp only [t, Finset.mul_sum, Int.cast_sum]
  rw [ht.1] at eq
  exact ⟨eq,ht.1 ▸ ht.2⟩

theorem Gluing.nonzero {A B : ComplexData} (g : Gluing A B) (h : str A ≠ 0) :
    str B ≠ 0 := by
  rw [g.formula.1]
  exact mul_ne_zero h (Int.cast_ne_zero.mpr g.formula.2.ne')

end LiuTrace
#print axioms LiuTrace.Specialization.preserve
#print axioms LiuTrace.Gluing.nonzero
#print axioms LiuTrace.Gluing.formula
