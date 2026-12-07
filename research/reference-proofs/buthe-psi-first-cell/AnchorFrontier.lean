import TrueHigh
import DeepFiber
import TrueTail

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

theorem low_weight {q : ℕ} (pos : 0 < q) (lim : q < R) (ok : FiberTruth q) :
    Table.supplied (R+q-1)=coeff (R+q-1) := by
  have a : R ≤ R+q-1 := by omega
  have b : R+q-1 < 1999999 := by dsimp [R] at *; omega
  refine (Table.identity _ b).trans ?_
  simp only [candidate,coeff,ite_eq_right (by omega : ¬R+q-1<R),
    show R+q-1-R+1=q by omega,show R+q-1-R+2=q+1 by omega]
  exact ok

theorem resolved_tail {q : ℕ} (lo : 707107 ≤ q) (hi : q < R) :
    Table.supplied (R+q-1)=coeff (R+q-1) :=
  low_weight (by omega) hi (tail_correct lo hi)

end ButheAnchor.Seven
