
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.IntegralRoots
import Mathlib.LinearAlgebra.Matrix.SpecialLinearGroup
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases


/-! # Elementary root subgroups of SL₃ over an arbitrary commutative ring -/

namespace LFInfra.RootTits.A2

open Matrix

/-- Index by the ordered pair of distinct coordinates in the character lattice. -/
def index : A2 ≃ {p : Fin 3 × Fin 3 // p.1 ≠ p.2} where
  toFun
    | .r12 => ⟨(0, 1), by decide⟩
    | .r21 => ⟨(1, 0), by decide⟩
    | .r13 => ⟨(0, 2), by decide⟩
    | .r31 => ⟨(2, 0), by decide⟩
    | .r23 => ⟨(1, 2), by decide⟩
    | .r32 => ⟨(2, 1), by decide⟩
  invFun p := match p.val with
    | (0, 1) => .r12
    | (1, 0) => .r21
    | (0, 2) => .r13
    | (2, 0) => .r31
    | (1, 2) => .r23
    | (2, 1) => .r32
    | _ => .r12
  left_inv a := by cases a <;> rfl
  right_inv := by
    rintro ⟨⟨i, j⟩, h⟩
    fin_cases i <;> fin_cases j <;> first | rfl | exact (h rfl).elim

theorem index_opp (a : A2) : (index a.opp).val = (index a).val.swap := by cases a <;> rfl

variable {R : Type*} [CommRing R]

/-- Elementary matrices. Opposite labels give transposed matrices. -/
def mat (a : A2) (t : R) : Matrix (Fin 3) (Fin 3) R :=
  match a with
  | .r12 => !![1, t, 0; 0, 1, 0; 0, 0, 1]
  | .r21 => !![1, 0, 0; t, 1, 0; 0, 0, 1]
  | .r13 => !![1, 0, t; 0, 1, 0; 0, 0, 1]
  | .r31 => !![1, 0, 0; 0, 1, 0; t, 0, 1]
  | .r23 => !![1, 0, 0; 0, 1, t; 0, 0, 1]
  | .r32 => !![1, 0, 0; 0, 1, 0; 0, t, 1]

theorem mat_det (a : A2) (t : R) : (mat a t).det = 1 := by
  cases a <;> simp [mat, Matrix.det_fin_three]

/-- The root element with parameter `t` in the matrix group SL₃. -/
def x (a : A2) (t : R) : SpecialLinearGroup (Fin 3) R :=
  ⟨mat a t, mat_det a t⟩

theorem x_val (a : A2) (t : R) : (x a t).val = mat a t := rfl

theorem val_mul (g h : SpecialLinearGroup (Fin 3) R) : (g * h).val = g.val * h.val := rfl

theorem val_one : (1 : SpecialLinearGroup (Fin 3) R).val = (1 : Matrix (Fin 3) (Fin 3) R) := rfl

theorem x_zero (a : A2) : x a (0 : R) = 1 := by
  apply Subtype.ext
  cases a <;> simp only [x_val, mat, val_one, one_fin_three]

theorem x_add (a : A2) (t u : R) : x a (t + u) = x a t * x a u := by
  apply Subtype.ext
  cases a <;> simp only [val_mul, x_val, mat, mul_fin_three, one_mul, mul_one,
    zero_mul, mul_zero, add_zero, zero_add, add_comm]

theorem x_inv (a : A2) (t : R) : (x a t)⁻¹ = x a (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← x_add, add_neg_cancel, x_zero]

/-- A matrix entry recovers the parameter over any base ring. -/
def parameter (a : A2) (g : SpecialLinearGroup (Fin 3) R) : R :=
  match a with
  | .r12 => g.val 0 1
  | .r21 => g.val 1 0
  | .r13 => g.val 0 2
  | .r31 => g.val 2 0
  | .r23 => g.val 1 2
  | .r32 => g.val 2 1

theorem parameter_x (a : A2) (t : R) : parameter a (x a t) = t := by cases a <;> rfl

theorem x_injective (a : A2) : Function.Injective (x (R := R) a) :=
  Function.LeftInverse.injective (parameter_x a)

/-- The additive group of the base ring, embedded as a root subgroup. -/
def rootHom (a : A2) : Multiplicative R →* SpecialLinearGroup (Fin 3) R where
  toFun t := x a t.toAdd
  map_one' := x_zero a
  map_mul' _ _ := x_add a _ _

theorem rootHom_injective (a : A2) : Function.Injective (rootHom (R := R) a) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (x_injective a h)

def rootSubgroup (a : A2) : Subgroup (SpecialLinearGroup (Fin 3) R) := (rootHom a).range

theorem mem_rootSubgroup (a : A2) (g : SpecialLinearGroup (Fin 3) R) :
    g ∈ rootSubgroup a ↔ ∃ t : R, x a t = g :=
  ⟨fun ⟨t, h⟩ ↦ ⟨t.toAdd, h⟩, fun ⟨t, h⟩ ↦ ⟨Multiplicative.ofAdd t, h⟩⟩

/-- The Weyl representative for an invertible parameter. -/
def w (a : A2) (u : Rˣ) : SpecialLinearGroup (Fin 3) R :=
  x a (u : R) * x a.opp (-(↑(u⁻¹) : R)) * x a (u : R)

/-- The coroot evaluated at a unit of the base ring. -/
def h (a : A2) (u : Rˣ) : SpecialLinearGroup (Fin 3) R := w a u * w a (-1)

end LFInfra.RootTits.A2
