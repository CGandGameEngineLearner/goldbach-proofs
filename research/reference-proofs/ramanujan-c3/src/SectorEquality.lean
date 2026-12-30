import SectorCut
namespace ResearchSupport.Defs.Ramanujan.C3.WordComparison
noncomputable section
open MvPolynomial
variable {m : ℕ} {F : Type} [Field F] (B : MatrixFrame F m)
open scoped Classical
attribute [local instance] DualFrame.groupDelta DualFrame.finiteDelta


open Reynolds

open Field GRPoint
variable (hc : ZClosed (neutral B))

theorem tuple_zero {n : ℕ} (g : Fin n → absoluteGaloisGroup F) (x : Fin n → B.G)
    (hne : ¬ ∀ j, B.proj (x j) = B.action (g j)) : (tupleCut B hc g).val x = 0 := by
  obtain ⟨j,hj⟩ := not_forall.mp hne
  let f := fun k : Fin n => LegExpr.pull B.G B.J (fun _ : Fin 1 => LegExpr.slot k) (sectorCut B hc (g k))
  let e := (Pi.evalAlgHom ℂ (fun _ : Fin n → B.G => ℂ) x).comp (invariantTuples B.G B.J n).val
  change e (∏ k, f k) = 0
  rw [map_prod]
  apply Finset.prod_eq_zero (Finset.mem_univ j)
  change (if B.proj (x j) = B.action (g j) then (1 : ℂ) else 0) = 0
  exact ite_eq_right hj

variable {U : Type} [AddCommGroup U] [Module ℂ U]
  {ℓ : ℕ} [Fact ℓ.Prime] {ι : PadicAlgCl ℓ ≃+* ℂ}
  (L : ∀ n, LegMaps U (absoluteGaloisGroup F) B.G B.J n)
  (r : OperatorRelations (wordOperator L) B.sub ι)
  (h : SectorSupport B L)


include hc h in
theorem sector_equality {n : ℕ} (g : Fin n → absoluteGaloisGroup F)
    (f k : invariantTuples B.G B.J n)
    (he : ∀ x : Fin n → B.G, (∀ j, B.proj (x j) = B.action (g j)) → f.val x = k.val x) :
    r.evaluate g f = r.evaluate g k := by
  have e : tupleCut B hc g * f = tupleCut B hc g * k := by
    apply Subtype.ext
    funext x
    change (tupleCut B hc g).val x * f.val x = (tupleCut B hc g).val x * k.val x
    by_cases hx : ∀ j, B.proj (x j) = B.action (g j)
    · rw [he x hx]
    · rw [tuple_zero B hc g x hx,zero_mul,zero_mul]
  have h' := congrArg (r.evaluate g) e
  rwa [map_mul,map_mul,tuple_one B hc L r h,one_mul,one_mul] at h'
