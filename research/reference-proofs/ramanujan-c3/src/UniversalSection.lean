import SlotResidual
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
variable (s : PolySection U d) [Infinite F]

def extendTo (f : F →+* E) (x : Fin d → E) : MatGroup n E :=
  ⟨slotMatrix f x s.poly true, slotMatrix f x s.poly false,
    s.slot_inverse f x true,s.slot_inverse f x false⟩

theorem extend_entries (f : F →+* E) (x : Fin d → E) :
    entriesInv (s.extendTo f x) = fun i => eval₂ f x (s.poly i) := by
  funext ⟨b,i,j⟩
  cases b <;> rfl

theorem extend_eval (f : F →+* E) (x : Fin d → E) (p : Reg n F) :
    eval₂ f (entriesInv (s.extendTo f x)) p = eval₂ f x (bind₁ s.poly p) := by
  rw [s.extend_entries,eval_subst]

omit [Infinite F] in
theorem eval_point (x : Fin d → F) (p : Reg n F) :
    eval₂ (algebraMap F F) (entriesInv (s.point x).val) p = eval x (bind₁ s.poly p) := by
  change eval₂ (RingHom.id F) _ _ = eval₂ (RingHom.id F) _ _
  rw [eval_subst]
  exact congrArg (fun u => eval₂ (RingHom.id F) u p) (funext (s.spec x))

theorem extend_mem [Algebra F E] (h : ∀ x, (s.point x).val ∈ R.points F) (x : Fin d → E) :
    s.extendTo (algebraMap F E) x ∈ R.points E := by
  apply (R.cut E _).mpr
  intro p hp
  have eq : bind₁ s.poly p = 0 := by
    apply MvPolynomial.funext
    intro y
    rw [← s.eval_point,map_zero]
    exact (R.cut F _).mp (h y) p hp
  rw [s.extend_eval,eq,eval₂_zero]

def coords (a : Fin d → Reg n F) (f : F →+* E) (r : MatGroup n E) : Fin d → E :=
  fun i => eval₂ f (entriesInv r) (a i)

theorem extend_coords (a : Fin d → Reg n F)
    (h : ∀ x, coords a (algebraMap F F) (s.point x).val = x)
    (f : F →+* E) (x : Fin d → E) : coords a f (s.extendTo f x) = x := by
  funext i
  have eq : bind₁ s.poly (a i) = X i := by
    apply MvPolynomial.funext
    intro y
    rw [← s.eval_point,eval_X]
    exact congrFun (h y) i
  unfold coords
  rw [s.extend_eval,eq,eval₂_X]
end PolySection
