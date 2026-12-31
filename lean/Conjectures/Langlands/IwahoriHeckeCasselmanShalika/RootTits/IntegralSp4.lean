
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.IntegralRoots
import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.RootTits.MatrixFour


/-! # Elementary root subgroups of Sp₄ over an arbitrary commutative ring -/

namespace LFInfra.RootTits.C2

open Matrix


variable {R : Type*} [CommRing R]

/-- Elementary matrices. Opposite labels give transposed matrices. -/
def mat (a : C2) (t : R) : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R :=
  match a with
  | .sub => four 1 t 0 0 0 1 0 0 0 0 1 0 0 0 (-t) 1
  | .negSub => four 1 0 0 0 t 1 0 0 0 0 1 (-t) 0 0 0 1
  | .add => four 1 0 0 t 0 1 t 0 0 0 1 0 0 0 0 1
  | .negAdd => four 1 0 0 0 0 1 0 0 0 t 1 0 t 0 0 1
  | .longOne => four 1 0 t 0 0 1 0 0 0 0 1 0 0 0 0 1
  | .negLongOne => four 1 0 0 0 0 1 0 0 t 0 1 0 0 0 0 1
  | .longTwo => four 1 0 0 0 0 1 0 t 0 0 1 0 0 0 0 1
  | .negLongTwo => four 1 0 0 0 0 1 0 0 0 0 1 0 0 t 0 1

/-- Every elementary matrix preserves the standard alternating form. -/
theorem mat_mem (a : C2) (t : R) : mat a t ∈ symplecticGroup (Fin 2) R := by
  rw [SymplecticGroup.mem_iff]
  cases a <;> simp only [mat, four_J, four_transpose, four_mul, one_mul, mul_one, zero_mul,
    mul_zero, add_zero, zero_add, neg_mul, mul_neg, neg_neg, neg_add_cancel, add_neg_cancel, neg_zero]

/-- The root element with parameter `t` in the matrix group Sp₄. -/
def x (a : C2) (t : R) : symplecticGroup (Fin 2) R :=
  ⟨mat a t, mat_mem a t⟩

theorem x_val (a : C2) (t : R) : (x a t).val = mat a t := rfl

theorem val_mul (g h : symplecticGroup (Fin 2) R) : (g * h).val = g.val * h.val := rfl

theorem val_one : (1 : symplecticGroup (Fin 2) R).val = (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) R) := rfl

theorem x_zero (a : C2) : x a (0 : R) = 1 := by
  apply Subtype.ext
  cases a <;> simp only [x_val, mat, val_one, four_one, neg_zero]

theorem x_add (a : C2) (t u : R) : x a (t + u) = x a t * x a u := by
  apply Subtype.ext
  cases a <;> simp only [val_mul, x_val, mat, four_mul, one_mul, mul_one,
    zero_mul, mul_zero, add_zero, zero_add, add_comm, neg_add]

theorem x_inv (a : C2) (t : R) : (x a t)⁻¹ = x a (-t) := by
  rw [inv_eq_iff_mul_eq_one, ← x_add, add_neg_cancel, x_zero]

/-- A matrix entry recovers the parameter over any base ring. -/
def parameter (a : C2) (g : symplecticGroup (Fin 2) R) : R :=
  match a with
  | .sub => g.val (Sum.inl 0) (Sum.inl 1)
  | .negSub => g.val (Sum.inl 1) (Sum.inl 0)
  | .add => g.val (Sum.inl 0) (Sum.inr 1)
  | .negAdd => g.val (Sum.inr 1) (Sum.inl 0)
  | .longOne => g.val (Sum.inl 0) (Sum.inr 0)
  | .negLongOne => g.val (Sum.inr 0) (Sum.inl 0)
  | .longTwo => g.val (Sum.inl 1) (Sum.inr 1)
  | .negLongTwo => g.val (Sum.inr 1) (Sum.inl 1)

theorem parameter_x (a : C2) (t : R) : parameter a (x a t) = t := by cases a <;> rfl

theorem x_injective (a : C2) : Function.Injective (x (R := R) a) :=
  Function.LeftInverse.injective (parameter_x a)

/-- The additive group of the base ring, embedded as a root subgroup. -/
def rootHom (a : C2) : Multiplicative R →* symplecticGroup (Fin 2) R where
  toFun t := x a t.toAdd
  map_one' := x_zero a
  map_mul' _ _ := x_add a _ _

theorem rootHom_injective (a : C2) : Function.Injective (rootHom (R := R) a) :=
  fun _ _ h ↦ Multiplicative.toAdd.injective (x_injective a h)

def rootSubgroup (a : C2) : Subgroup (symplecticGroup (Fin 2) R) := (rootHom a).range

theorem mem_rootSubgroup (a : C2) (g : symplecticGroup (Fin 2) R) :
    g ∈ rootSubgroup a ↔ ∃ t : R, x a t = g :=
  ⟨fun ⟨t, h⟩ ↦ ⟨t.toAdd, h⟩, fun ⟨t, h⟩ ↦ ⟨Multiplicative.ofAdd t, h⟩⟩

/-- The Weyl representative for an invertible parameter. -/
def w (a : C2) (u : Rˣ) : symplecticGroup (Fin 2) R :=
  x a (u : R) * x a.opp (-(↑(u⁻¹) : R)) * x a (u : R)

/-- The coroot evaluated at a unit of the base ring. -/
def h (a : C2) (u : Rˣ) : symplecticGroup (Fin 2) R := w a u * w a (-1)

end LFInfra.RootTits.C2
