import Family16384
import Family16385
import ShortFibers

open Finset ArithmeticFunction
open scoped ArithmeticFunction.Moebius
namespace ButheAnchor.Seven

theorem coeff_quotient {q : ℕ} (h : 0 < q) : coeff (R+q-1)=mertens (A/q)-mertens (A/(q+1)) := by
  simp only [coeff,ite_eq_right (by omega : ¬R+q-1<R),
    show R+q-1-R+1=q by omega,show R+q-1-R+2=q+1 by omega]

theorem deep_coefficient : coeff (R+16384-1)=111 := by
  calc
    _ = _ := coeff_quotient (q:=16384) (by decide)
    _ = mertens 61035156-mertens 61031431 := by
      rw [show A/16384=61035156 by decide,show A/(16384+1)=61031431 by decide]
    _ = (1341:ℤ)-1230 := congrArg₂ (fun x y : ℤ => x-y) Family16384.largest Family16385.largest
    _ = 111 := by decide

theorem deep_agreement : FiberTruth 16384 := by
  have l := Family16384.family (j:=1) (by decide) (by decide)
  have r := Family16385.family (j:=1) (by decide) (by decide)
  simp only [TrueAt,Nat.mul_one] at l r
  unfold FiberTruth
  exact congrArg₂ (fun x y : ℤ => x-y) l r

end ButheAnchor.Seven
