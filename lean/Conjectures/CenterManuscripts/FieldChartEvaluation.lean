import Mathlib
import Conjectures.CenterManuscripts.FieldPowerInverse
import Conjectures.CenterManuscripts.FieldSystemVerification

open Conjectures.CenterManuscripts FieldSysCommon

namespace ChartValue
noncomputable section
abbrev Chart := P × P × List P
abbrev Input := A × Chart × A × A
def den (t : Input) := evalPolyA t.2.1.2.1 t.2.2.1 t.2.2.2
def evaluateChart (inv : A × A → A) (t : Input) :=
  let r := inv (t.1,den t)
  t.2.1.2.2.map (fun p => mulA (evalPolyA p t.2.2.1 t.2.2.2) r)

open Computable in
theorem evaluateChartC {inv : A × A → A} (ci : Computable inv) : Computable (evaluateChart inv) := by
  have xy : Computable (fun t : Input => t.2.2) := snd.comp snd
  have cd : Computable den := evalPolyAC.comp xy (fst.comp (snd.comp (fst.comp snd)))
  have cr := ci.comp (Computable.fst.pair cd)
  refine mapC (g := fun (t : Input) p => mulA (evalPolyA p t.2.2.1 t.2.2.2)
    (inv (t.1,den t))) (snd.comp (snd.comp (fst.comp snd))) ?_
  exact .mk (mulAC.comp (evalPolyAC.comp (xy.comp fst) snd) (cr.comp fst))

end
end ChartValue

theorem Conjectures.CenterManuscripts.FieldChartEvaluation : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let C := P × P × List P; let ev := fun {K : Type} [Field K] [NumberField K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [NumberField K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); ∃ f : A × C × A × A →. List A, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (c : C) (x y : A), let u := (val a x,val a y); u ∈ U a c → ∃ w ∈ f (l,c,x,y), w.map (val a) = φ a c u) := by
  intro A P pol valid val Z C ev U φ good
  obtain ⟨inv,ci,hi⟩ := FieldPowerInverse
  refine ⟨fun t => Part.some (ChartValue.evaluateChart inv t), ChartValue.evaluateChartC ci, ?_⟩
  intro K _ _ a l hl c x y u hu
  let b := evalPolyA c.2.1 x y
  have hb : FieldSysCommon.val a b = ev a u c.2.1 := val_evalPolyA a _ _ _
  have hn : val a b ≠ 0 := fun h => hu.2 (hb.symm.trans h)
  have hr : val a (inv (l,b)) = (ev a u c.2.1)⁻¹ :=
    eq_inv_of_mul_eq_one_right (hb ▸ (hi K a l hl b hn).1)
  refine ⟨_,Part.mem_some_iff.mpr rfl,?_⟩
  change (c.2.2.map (fun p => mulA (evalPolyA p x y) (inv (l,b)))).map
    (FieldSysCommon.val a) = c.2.2.map (fun g => ev a u g / ev a u c.2.1)
  rw [List.map_map]
  apply List.map_congr_left
  intro p _
  rw [Function.comp_apply,val_mulA,val_evalPolyA,div_eq_mul_inv]
  exact congrArg (fun z => ev a u p * z) hr
