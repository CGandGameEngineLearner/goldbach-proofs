import UniversalSection
namespace ResearchSupport.Defs.Ramanujan.C3.Whittaker
open GroupModel Filter Topology
open scoped Classical
noncomputable section
variable {F E : Type} [Field F] [Field E] {n : ℕ} {U D R : GroupModel F n}
    {Q : QuasiSplitModel F n} {k : Type} [Field k] [Finite k]
    [Algebra (RatFunc k) F] [FunctionField k F] [Algebra (RatFunc k) E] [FunctionField k E]
    {below : Ramanujan.Place E → Ramanujan.Place F}

open MvPolynomial
variable {d : ℕ}

namespace PolySection
variable (s : PolySection U d) (a : Fin d → Reg n F)

def residual : MatrixSlot n → Reg n F := fun i =>
  if i.1 then slotProduct (fun l => bind₁ a (s.poly l)) X false i.2.1 i.2.2
  else slotProduct X (fun l => bind₁ a (s.poly l)) false i.2.1 i.2.2

theorem eval_residual [Infinite F] (f : F →+* E) (r : MatGroup n E) (p : Reg n F) :
    eval₂ f (entriesInv r) (bind₁ (s.residual a) p) =
    eval₂ f (entriesInv ((s.extendTo f (coords a f r))⁻¹ * r)) p := by
  rw [eval_subst]
  apply congrArg (fun u => eval₂ f u p)
  have m (t : Bool) : slotMatrix f (entriesInv r) (fun l => bind₁ a (s.poly l)) t =
      slotMatrix f (coords a f r) s.poly t :=
    Matrix.ext fun i j => eval_subst f (entriesInv r) a _
  have g : slotMatrix f (entriesInv r) X true = r.val :=
    Matrix.ext fun i j => eval₂_X _ _ (true,i,j)
  have h : slotMatrix f (entriesInv r) X false = r.inv :=
    Matrix.ext fun i j => eval₂_X _ _ (false,i,j)
  funext ⟨b,i,j⟩
  cases b
  · simp only [residual,Bool.false_eq_true,ite_false,eval_product,Bool.not_false,h,m]
    change _ = (((s.extendTo f (coords a f r))⁻¹ * r)⁻¹).val i j
    rw [_root_.mul_inv_rev,inv_inv]
    rfl
  · simp only [residual,ite_true,eval_product,Bool.not_false,g,m]
    rfl
end PolySection
