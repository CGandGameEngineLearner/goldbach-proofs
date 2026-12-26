import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildSpec
import Conjectures.CenterManuscripts.FieldValidityTest
import Conjectures.CenterManuscripts.FieldPowerInverse

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

open Computable
variable {K : Type} [Field K] [NumberField K]

/-- Substitution of a dense coordinate list into another. -/
def subA (x u : A) : A := u.foldr (fun q t => addA [q] (mulA t x)) []

lemma subAC : Computable₂ subA := by
  have h : Computable (fun t : (A × A) × ℚ × A => addA [t.2.1] (mulA t.2.2 t.1.1)) :=
    addAC.comp (list_cons.comp (fst.comp snd) (const []))
      (mulAC.comp (snd.comp snd) (fst.comp fst))
  exact foldC snd (const []) h.to₂

lemma val_nil (a : K) : val a [] = 0 := by simp [val,pol]
lemma val_single (a : K) (q : ℚ) : val a [q] = (q:K) := by simp [val_cons,val_nil]
lemma val_subA (a : K) (x u : A) :
    val a (subA x u) = val (val a x) u := by
  induction u with
  | nil => rfl
  | cons q u ih =>
    change val a (addA [q] (mulA (subA x u) x)) = _
    rw [val_addA,val_mulA,val_single,ih,val_cons];simp

lemma val_minus (a : K) (u v : A) :
    val a (DoubleCoset.minus u v) = val a u - val a v := by
  simp [DoubleCoset.minus,val_single,val_addA,val_mulA,sub_eq_add_neg]

def eqPt (l : A) (P Q : PtCode) :=
  let p := P.getD ([],[])
  let q := Q.getD ([],[])
  bif P.isSome then Q.isSome && eqA l p.1 q.1 && eqA l p.2 q.2 else !Q.isSome

lemma eqPtC : Computable fun t : A × PtCode × PtCode => eqPt t.1 t.2.1 t.2.2 := by
  have hu : Computable (fun t : A × PtCode × PtCode => t.2.1) := fst.comp snd
  have hv : Computable (fun t : A × PtCode × PtCode => t.2.2) := snd.comp snd
  have hp := option_getD hu (const ([],[]))
  have hq := option_getD hv (const ([],[]))
  have hs := Primrec.option_isSome.to_comp.comp hv
  apply (Computable.cond (Primrec.option_isSome.to_comp.comp hu)
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp hs
      (eqAC.comp (fst.pair ((fst.comp hp).pair (fst.comp hq)))))
      (eqAC.comp (fst.pair ((snd.comp hp).pair (snd.comp hq)))))
    (Primrec.not.to_comp.comp hs)).of_eq
  intro x
  rfl

lemma eqPt_iff (a : K) {l : A} (ha : minpoly ℚ a = pol l) (P Q : PtCode) :
    eqPt l P Q = true ↔ decodePt (val a) P = decodePt (val a) Q := by
  cases P <;> cases Q <;> simp [eqPt,decodePt,eqA_iff a ha]

lemma coords_injective {F : Type} [Field F] {W : Affine F} :
    Function.Injective (coords (W:=W)) := by
  intro P Q
  cases P <;> cases Q <;> simp [coords]

structure Ops where
  inv : A → A → A
  invC : Computable₂ inv
  inv_spec : ∀ {K : Type} [Field K] [NumberField K] (a : K) {l : A}, valid a l →
    ∀ x, val a (inv l x) = (val a x)⁻¹
  integral : A → A → Bool
  integralC : Computable₂ integral
  integral_iff : ∀ {K : Type} [Field K] [NumberField K] (a : K) {l : A}, valid a l →
    ∀ x, integral l x = true ↔ IsIntegral ℤ (val a x)
  legal : A → Bool
  legalC : Computable legal
  legal_iff : ∀ l, legal l = true ↔ RankPlane.Legal l
  deg : A → ℕ
  degC : Computable deg
  deg_eq : ∀ l, deg l = (pol l).natDegree

theorem ops : Nonempty Ops := by
  obtain ⟨g,cg,hg⟩ := Conjectures.CenterManuscripts.FieldPowerInverse
  obtain ⟨f,cf,hf⟩ := Conjectures.CenterManuscripts.FieldIntegralDecision
  obtain ⟨k,ck,hk⟩ := RankPlane.legal_algorithm
  obtain ⟨d,cd,hd⟩ := RankPlane.degree_algorithm
  refine ⟨⟨fun l x => bif isZeroA l x then [] else g (l,x),
    (Computable.cond (isZeroAC.comp fst snd) (const []) cg).to₂,?_,
    fun l x => f (l,x),cf.to₂,fun a _ hv => hf _ a _ hv,k,ck,hk,d,cd,hd⟩⟩
  intro K _ _ a l ha x
  by_cases hx : val a x = 0
  · rw [(isZeroA_iff a ha.1 x).mpr hx,hx];simp [val_nil]
  have hz : isZeroA l x = false := Bool.eq_false_iff.mpr (mt (isZeroA_iff a ha.1 x).mp hx)
  rw [hz,Bool.cond_false]
  exact (inv_eq_of_mul_eq_one_right (hg K a l ha x hx).1).symm

end
end PRank
