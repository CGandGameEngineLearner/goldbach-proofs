import OuterCoset
namespace ResearchSupport.Defs.Ramanujan.C3.Reynolds
noncomputable section
open MvPolynomial
variable {m : ℕ} {F : Type} [Field F] (B : MatrixFrame F m)
open scoped Classical
attribute [local instance] DualFrame.groupDelta DualFrame.finiteDelta


open Module
def slotEntry (i j : Fin m) : Dual ℂ (End ℂ (Fin m → ℂ)) where
  toFun T := LinearMap.toMatrix' T i j
  map_add' T S := by simp
  map_smul' a T := by simp

def slotReg {n : ℕ} (s : Fin n) (p : Reg m ℂ) : TuplePolynomial (End ℂ (Fin m → ℂ)) n :=
  rename (fun i : MatrixSlot m => (s,i.1,slotEntry i.2.1 i.2.2)) p

theorem slotReg_read {n : ℕ} (s : Fin n) (p : Reg m ℂ) (x : Fin n → B.G) :
    tupleEval (slotReg s p) (fun j => (x j).val) =
      eval (entriesInv (outerMatrix B (x s))) p := by
  unfold tupleEval slotReg
  rw [eval_rename]
  congr 2
  funext i
  rcases i with ⟨b,a,c⟩
  cases b <;> rfl

theorem regular_neutral (hc : ZClosed (neutral B)) {n : ℕ} (s : Fin n) :
    (fun x : Fin n → B.G => if B.proj (x s) = 1 then (1 : ℂ) else 0) ∈ regularTuples B.G n := by
  obtain ⟨p,hp⟩ := neutral_indicator B hc
  refine ⟨slotReg s p,?_⟩
  funext x
  exact (slotReg_read B s p x).trans (hp _)
