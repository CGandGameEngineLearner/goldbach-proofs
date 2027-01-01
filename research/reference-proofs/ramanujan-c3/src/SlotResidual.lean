import TracePeriodAgreement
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

theorem eval_subst {ι κ : Type} (f : F →+* E) (x : κ → E)
    (g : ι → MvPolynomial κ F) (p : MvPolynomial ι F) :
    eval₂ f x (bind₁ g p) = eval₂ f (fun i => eval₂ f x (g i)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => rw [bind₁_C_right,eval₂_C,eval₂_C]
  | add p q hp hq => rw [map_add,eval₂_add,hp,hq,eval₂_add]
  | mul_X p i hp => rw [map_mul,bind₁_X_right,eval₂_mul,hp,eval₂_mul,eval₂_X]

def slotProduct {ι : Type} (a b : MatrixSlot n → MvPolynomial ι F)
    (t : Bool) (i j : Fin n) : MvPolynomial ι F :=
  ∑ l, a (t,i,l) * b (!t,l,j)

def slotMatrix {ι : Type} (f : F →+* E) (x : ι → E)
    (a : MatrixSlot n → MvPolynomial ι F) (t : Bool) : Matrix (Fin n) (Fin n) E :=
  Matrix.of fun i j => eval₂ f x (a (t,i,j))

theorem eval_product {ι : Type} (f : F →+* E) (x : ι → E)
    (a b : MatrixSlot n → MvPolynomial ι F) (t : Bool) (i j : Fin n) :
    eval₂ f x (slotProduct a b t i j) =
      (slotMatrix f x a t * slotMatrix f x b (!t)) i j := by
  change eval₂Hom f x (∑ l, a (t,i,l) * b (!t,l,j)) = _
  rw [map_sum,Matrix.mul_apply]
  exact Finset.sum_congr rfl fun l _ => map_mul (eval₂Hom f x) _ _

namespace PolySection
variable (s : PolySection U d)

theorem slot_id (x : Fin d → F) (t : Bool) :
    slotMatrix (RingHom.id F) x s.poly t * slotMatrix (RingHom.id F) x s.poly (!t) = 1 := by
  have h : slotMatrix (RingHom.id F) x s.poly true = (s.point x).val.val :=
    Matrix.ext fun i j => (s.spec x (true,i,j)).symm
  have g : slotMatrix (RingHom.id F) x s.poly false = (s.point x).val.inv :=
    Matrix.ext fun i j => (s.spec x (false,i,j)).symm
  cases t
  · rw [Bool.not_false,g,h]; exact Units.inv_val _
  · rw [Bool.not_true,h,g]; exact Units.val_inv _

theorem slot_inverse [Infinite F] (f : F →+* E) (x : Fin d → E) (t : Bool) :
    slotMatrix f x s.poly t * slotMatrix f x s.poly (!t) = 1 := by
  ext i j
  have h : slotProduct s.poly s.poly t i j = C ((1 : Matrix (Fin n) (Fin n) F) i j) := by
    apply MvPolynomial.funext
    intro y
    change eval₂ (RingHom.id F) y _ = eval₂ (RingHom.id F) y _
    rw [eval_product,s.slot_id,eval₂_C]; rfl
  rw [← eval_product,h,eval₂_C,Matrix.one_apply,Matrix.one_apply]
  split <;> simp
end PolySection
