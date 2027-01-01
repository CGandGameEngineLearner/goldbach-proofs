import OuterSummand
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
open MvPolynomial
variable {m : ℕ} {F : Type} [Field F] (B : MatrixFrame F m)
open scoped Classical
attribute [local instance] DualFrame.groupDelta DualFrame.finiteDelta


open Reynolds

open Field GRPoint
variable (hc : ZClosed (neutral B))
def sectorCut (hc : ZClosed (neutral B)) (g : absoluteGaloisGroup F) :
    invariantTuples B.G B.J 1 := by
  let f := fun a : B.Delta => if a = B.action g then (1 : ℂ) else 0
  refine ⟨_,regular_outer_fun B hc 0 f,?_⟩
  intro a b ha hb x
  change f (B.proj (a * x 0 * b)) = f (B.proj (x 0))
  rw [map_mul,map_mul,(B.kernel a).mpr ha,(B.kernel b).mpr hb,one_mul,mul_one]

variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (L : ∀ n, LegMaps U (absoluteGaloisGroup F) B.G B.J n)
  (r : OperatorRelations (wordOperator L) B.sub ι)
  (h : SectorSupport B L)

include h in
theorem sector_one (g : absoluteGaloisGroup F) :
    r.evaluate (fun _ : Fin 1 => g) (sectorCut B hc g) = 1 := by
  have e : r.evaluate (fun _ : Fin 1 => g) (sectorCut B hc g - 1) = 0 := by
    apply Subtype.ext
    apply h g (sectorCut B hc g - 1)
    intro x hx
    change (if B.proj (x 0) = B.action g then (1 : ℂ) else 0) - 1 = 0
    simp [hx]
  rw [map_sub,map_one] at e
  exact sub_eq_zero.mp e

def tupleCut (hc : ZClosed (neutral B)) {n : ℕ} (g : Fin n → absoluteGaloisGroup F) :
    invariantTuples B.G B.J n :=
  ∏ j, LegExpr.pull B.G B.J (fun _ : Fin 1 => LegExpr.slot j) (sectorCut B hc (g j))

include h in
theorem tuple_one {n : ℕ} (g : Fin n → absoluteGaloisGroup F) :
    r.evaluate g (tupleCut B hc g) = 1 := by
  unfold tupleCut
  generalize (Finset.univ : Finset (Fin n)) = s
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,map_one]
  | @insert j s hj ih =>
    rw [Finset.prod_insert hj,map_mul,ih,mul_one]
    exact (r.substitution (fun _ : Fin 1 => LegExpr.slot j) g _).trans (sector_one B hc L r h (g j))
