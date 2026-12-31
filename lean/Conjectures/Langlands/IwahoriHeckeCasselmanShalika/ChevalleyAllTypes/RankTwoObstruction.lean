import Conjectures.Langlands.IwahoriHeckeCasselmanShalika.ChevalleyAllTypes.SteinbergGroup
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Data.Fintype.Prod

namespace LanglandsGroups.ChevalleyAllTypes.Obstruction

/-- A₁ × A₁. First bit selects a component, second bit a sign.
There is no positive combination for independent roots. -/
def square : Table (Bool × Bool) := ⟨fun p => (p.1,!p.2), fun _ _ => []⟩
abbrev S := ZMod 2 × ZMod 2
abbrev U := square.St S
abbrev pos := (false,false)

theorem switchModel : square.Model (fun i (r : S) => square.x i r.swap) where
  add i s t := square.relations.add i s.swap t.swap
  chevall i j h k s t := square.relations.chevall i j h k s.swap t.swap

def twist : U →* U := Table.lift switchModel

theorem twist_x (i : Bool × Bool) (r : S) : twist (square.x i r) = square.x i r.swap :=
  Table.lift_x switchModel i r

theorem involutive (g : U) : twist (twist g) = g := by
  have eq : twist.comp twist = MonoidHom.id U := by
    apply Table.unique
    intro a t
    simp [twist_x]
  exact DFunLike.congr_fun eq g

def swapAut : MulAut U :=
  { twist with invFun := twist, left_inv := involutive, right_inv := involutive }

theorem detectModel : square.Model (fun i (r : S) =>
    if i = pos then Multiplicative.ofAdd r else 1) where
  add i s t := by split <;> simp
  chevall i j _ _ s t := by
    simp only [Table.comm,square,Table.rhs,List.map_nil,List.prod_nil]
    rw [mul_right_comm, mul_inv_cancel_right, mul_inv_cancel]

def detect : U →* Multiplicative S := Table.lift detectModel

theorem detect_x (i : Bool × Bool) (r : S) :
    detect (square.x i r) = if i = pos then Multiplicative.ofAdd r else 1 :=
  Table.lift_x detectModel i r

theorem units_fixed (u : Sˣ) : (u : S) = 1 := by
  have aux : ∀ x y : S, x*y = 1 → x = 1 := by decide +kernel
  exact aux u ↑(u⁻¹) (Units.mul_inv u)

theorem fixed_torus (i : Bool × Bool) (u : Sˣ) : swapAut (square.torus i u) = square.torus i u := by
  have hu : u = 1 := Units.ext (units_fixed u)
  simp [hu,Table.torus]

theorem weak_pinning_fails :
    (∀ i, swapAut (square.x i (1:S)) = square.x i 1) ∧
    (∀ i u, swapAut (square.torus i u) = square.torus i u) ∧
    swapAut ≠ 1 := by
  refine ⟨fun i => twist_x i (1:S), fixed_torus, ?_⟩
  intro e
  have he : twist (square.x pos ((1,0) : S)) = square.x pos ((1,0) : S) :=
    DFunLike.congr_fun e (square.x pos ((1,0) : S))
  rw [twist_x] at he
  have t := congrArg detect he
  rw [detect_x,detect_x,ite_eq_left rfl,ite_eq_left rfl] at t
  exact (by decide : ((1,0) : S).swap ≠ (1,0)) (congrArg Multiplicative.toAdd t)

/-- Even allowing an arbitrary output parameter on the opposite root cannot
repair the Weyl formula for the two defining families in total rank two. -/
theorem weyl_fails (s : S) :
    MulAut.conj (square.w pos (1:Sˣ)) (square.x pos 1) ≠ square.x (square.opp pos) s := by
  intro h
  have t := congrArg detect h
  rw [MulAut.conj_apply,map_mul,map_mul,map_inv,detect_x,detect_x,ite_eq_left rfl,
    ite_eq_right (by decide : square.opp pos ≠ pos),mul_right_comm,mul_inv_cancel,one_mul] at t
  exact (by decide : (1:S) ≠ 0) (congrArg Multiplicative.toAdd t)

end LanglandsGroups.ChevalleyAllTypes.Obstruction
