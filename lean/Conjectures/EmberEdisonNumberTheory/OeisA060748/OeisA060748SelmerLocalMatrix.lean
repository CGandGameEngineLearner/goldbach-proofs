import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748LambdaAnnihilatorData
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748SelmerRankCertificate
import Conjectures.EmberEdisonNumberTheory.OeisA060748.OeisA060748TameSelmerRow

/-! The λ and tame local conditions in one matrix on global exponent vectors. -/

namespace OEIS.A060748

open scoped BigOperators

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable {I V : Type*} [Fintype I] [DecidableEq I]

/-- Use two rows for the λ place and one row for each tame place supplied by the caller. -/
def selmerLocalMatrix (m : LambdaClass) (d : I → LambdaClass)
    (uniformizer : V → I) (valuation character : V → ZMod 3)
    (generatorCharacter : V → I → ZMod 3) : Matrix (Fin 2 ⊕ V) I (ZMod 3) :=
  fun i j => Sum.elim
    (fun n : Fin 2 => if n = 0 then ZMod.finEquiv 3 (lambdaClassDot (lambdaAnnihilator m).1 (d j))
      else ZMod.finEquiv 3 (lambdaClassDot (lambdaAnnihilator m).2 (d j)))
    (fun v => tameSelmerRow (uniformizer v) (valuation v) (character v) (generatorCharacter v) j) i

/-- A vector lies in the matrix kernel exactly when it satisfies both λ rows and all tame equations. -/
theorem mem_selmerLocalMatrix_kernel_iff
    (m : LambdaClass) (d : I → LambdaClass)
    (uniformizer : V → I) (valuation character : V → ZMod 3)
    (generatorCharacter : V → I → ZMod 3) (hvaluation : ∀ v, valuation v ≠ 0)
    (x : I → ZMod 3) :
    x ∈ (selmerLocalMatrix m d uniformizer valuation character generatorCharacter).mulVecLin.ker ↔
    (∑ j, ZMod.finEquiv 3 (lambdaClassDot (lambdaAnnihilator m).1 (d j)) * x j) = 0 ∧
    (∑ j, ZMod.finEquiv 3 (lambdaClassDot (lambdaAnnihilator m).2 (d j)) * x j) = 0 ∧
    ∀ v, valuation v * (∑ j ∈ Finset.univ.erase (uniformizer v), generatorCharacter v j * x j) =
      character v * x (uniformizer v) := by
  let A := selmerLocalMatrix m d uniformizer valuation character generatorCharacter
  change x ∈ A.mulVecLin.ker ↔ _
  have hfirst : (A.mulVec x) (Sum.inl 0) =
      ∑ j, ZMod.finEquiv 3 (lambdaClassDot (lambdaAnnihilator m).1 (d j)) * x j := by
    simp [A, Matrix.mulVec, dotProduct, selmerLocalMatrix]
  have hsecond : (A.mulVec x) (Sum.inl 1) =
      ∑ j, ZMod.finEquiv 3 (lambdaClassDot (lambdaAnnihilator m).2 (d j)) * x j := by
    simp [A, Matrix.mulVec, dotProduct, selmerLocalMatrix]
  have htame (v : V) : (A.mulVec x) (Sum.inr v) = 0 ↔
      valuation v * (∑ j ∈ Finset.univ.erase (uniformizer v), generatorCharacter v j * x j) =
        character v * x (uniformizer v) :=
    tameSelmerRow_eval_eq_zero_iff (uniformizer v) (hvaluation v) (character v) (generatorCharacter v) x
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
  constructor
  · intro h
    have hrow (i : Fin 2 ⊕ V) : A.mulVec x i = 0 := congrFun h i
    exact ⟨hfirst ▸ hrow (Sum.inl 0), hsecond ▸ hrow (Sum.inl 1), fun v => (htame v).mp (hrow (Sum.inr v))⟩
  · rintro ⟨h₁, h₂, hv⟩
    funext i
    change A.mulVec x i = 0
    cases i with
    | inl n =>
      fin_cases n
      · exact hfirst.trans h₁
      · exact hsecond.trans h₂
    | inr v => exact (htame v).mpr (hv v)

end OEIS.A060748

#print axioms OEIS.A060748.mem_selmerLocalMatrix_kernel_iff
