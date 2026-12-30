import SectorEquality
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
open MvPolynomial
variable {m : ℕ} {F : Type} [Field F] (B : MatrixFrame F m)
open scoped Classical
attribute [local instance] DualFrame.groupDelta DualFrame.finiteDelta


open Reynolds

open Field GRPoint
variable (hc : ZClosed (neutral B))


attribute [local instance] Coefficient.add Coefficient.linear
def coefficientTest {n : ℕ} (C : Coefficient B.G B.J n) : invariantTuples B.G B.J n := by
  let f := fun x : Fin n → B.G => C.l (C.ρ x C.v)
  refine ⟨f,?_,?_⟩
  · obtain ⟨p,h⟩ := C.regular C.v C.l
    exact ⟨p,funext fun x => (h x).symm⟩
  · intro a b ha hb x
    change C.l (C.ρ ((fun _ => a) * x * (fun _ => b)) C.v) = C.l (C.ρ x C.v)
    rw [map_mul,map_mul,mul_apply_eq_comp,mul_apply_eq_comp,(C.fixed b hb).1,(C.fixed a ha).2]

variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (L : ∀ n, LegMaps U (absoluteGaloisGroup F) B.G B.J n)
  (r : OperatorRelations (wordOperator L) B.sub ι)
  (h : SectorSupport B L)

theorem coefficient_read {n : ℕ} (g : Fin n → absoluteGaloisGroup F)
    (C : Coefficient B.G B.J n) :
    threeSteps (L n) g C = (r.evaluate g (coefficientTest B C)).val :=
  wordOperator_eq L (wordOfTest B.sub (coefficientTest B C) g) C
    (fun x => (congrFun (coefficientTest B C).property.1.choose_spec x).symm)

include hc r h in
theorem local_independence {v : Ramanujan.Place F} (p : PlaceLift v) {n : ℕ}
    (g : Fin n → p.weil) (C D : Coefficient B.G B.J n)
    (he : ∀ x : localSlots B p n, C.l (C.ρ x.val C.v) = D.l (D.ρ x.val D.v)) :
    threeSteps (L n) (p.toGlobal ∘ g) C = threeSteps (L n) (p.toGlobal ∘ g) D := by
  rw [coefficient_read B L r _ C,coefficient_read B L r _ D]
  apply congrArg Subtype.val
  apply sector_equality B hc L r h
  intro x hx
  exact he ⟨x,fun j => ⟨g j,(hx j).symm⟩⟩
