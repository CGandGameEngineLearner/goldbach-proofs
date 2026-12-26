import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.BuildOps

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

open DoubleCoset (minus minusC)
variable {F : Type} [Field F] [CharZero F]
def curve (v : A → F) (s : Input) : Affine F :=
  ⟨v s.2.1,v s.2.2.1,v s.2.2.2.1,v s.2.2.2.2.1,v s.2.2.2.2.2⟩

namespace Ops
variable (T : Ops)
structure Models (l : A) (v : A → F) : Prop where
  nil : v [] = 0
  lit : ∀ q : ℚ, v [q] = (q:F)
  add : ∀ x y, v (addA x y) = v x + v y
  sub : ∀ x y, v (minus x y) = v x - v y
  mul : ∀ x y, v (mulA x y) = v x * v y
  pow : ∀ x n, v (powA x n) = v x ^ n
  inv : ∀ x, v (T.inv l x) = (v x)⁻¹
  eq : ∀ x y, eqA l x y = true ↔ v x = v y

lemma models {K : Type} [Field K] [NumberField K] (a : K) {l : A} (ha : valid a l) :
    T.Models l (val a) :=
  ⟨val_nil a,val_single a,val_addA a,val_minus a,val_mulA a,val_powA a,T.inv_spec a ha,
    eqA_iff a ha.1⟩

lemma Models.map {T : Ops} {l : A} {v : A → F} (h : T.Models l v)
    {F' : Type} [Field F'] [CharZero F'] (φ : F →+* F') : T.Models l (φ ∘ v) := by
  constructor <;> simp [h.nil,h.lit,h.add,h.sub,h.mul,h.pow,h.inv,h.eq,φ.injective.eq_iff]

omit [CharZero F] in
lemma Models.point {T : Ops} {l : A} {v : A → F} (h : T.Models l v) (P Q : PtCode) :
    eqPt l P Q = true ↔ decodePt v P = decodePt v Q := by
  cases P <;> cases Q <;> simp [eqPt,decodePt,h.eq]

def negY (s : Input) (x y : A) :=
  minus (minus (minus [] y) (mulA s.2.1 x)) s.2.2.2.1

def slope (s : Input) (p q : A × A) :=
  bif eqA s.1 p.1 q.1 then
    bif eqA s.1 p.2 (negY s q.1 q.2) then [] else
      mulA (minus (addA (addA (mulA [3] (powA p.1 2)) (mulA (mulA [2] s.2.2.1) p.1))
        s.2.2.2.2.1) (mulA s.2.1 p.2)) (T.inv s.1 (minus p.2 (negY s p.1 p.2)))
  else mulA (minus p.2 q.2) (T.inv s.1 (minus p.1 q.1))

def addX (s : Input) (p q : A × A) (k : A) :=
  minus (minus (minus (addA (powA k 2) (mulA s.2.1 k)) s.2.2.1) p.1) q.1

def addAt (s : Input) (p q : A × A) :=
  let k := T.slope s p q
  let x := addX s p q k
  let y := negY s x (addA (mulA k (minus x p.1)) p.2)
  bif eqA s.1 p.1 q.1 && eqA s.1 p.2 (negY s q.1 q.2) then none else some (x,y)

def plus (s : Input) (P Q : PtCode) : PtCode :=
  bif P.isSome then bif Q.isSome then T.addAt s (P.getD ([],[])) (Q.getD ([],[])) else P else Q

def onCurve (s : Input) (P : PtCode) : Bool :=
  let x := (P.getD ([],[])).1
  let y := (P.getD ([],[])).2
  bif P.isSome then eqA s.1
    (addA (addA (powA y 2) (mulA (mulA s.2.1 x) y)) (mulA s.2.2.2.1 y))
    (addA (addA (addA (powA x 3) (mulA s.2.2.1 (powA x 2))) (mulA s.2.2.2.2.1 x))
      s.2.2.2.2.2)
  else true

namespace Models
variable {T} {v : A → F} {s : Input} (h : T.Models s.1 v)
include h

omit [CharZero F] in
lemma neg (x y : A) : v (negY s x y) = (curve v s).negY (v x) (v y) := by
  simp [negY,h.nil,h.sub,h.mul,curve]

omit [CharZero F] in
lemma slope_eq (p q : A × A) : v (T.slope s p q) =
    (curve v s).slope (v p.1) (v q.1) (v p.2) (v q.2) := by
  simp only [slope, Bool.cond_eq_ite,h.eq,h.neg,apply_ite v,h.inv,h.add,h.mul,h.sub,
    h.nil,h.lit,h.pow,Affine.slope,div_eq_mul_inv]
  norm_num
  rfl

omit [CharZero F] in
lemma x_eq (p q : A × A) (k : A) :
    v (addX s p q k) = (curve v s).addX (v p.1) (v q.1) (v k) := by
  simp only [addX,h.sub,h.add,h.mul,h.pow,Affine.addX]; rfl

omit [CharZero F] in
lemma add_some (p q : A × A)
    (hp : (curve v s).Nonsingular (v p.1) (v p.2))
    (hq : (curve v s).Nonsingular (v q.1) (v q.2)) :
    decodePt v (T.addAt s p q) =
      coords (Affine.Point.some _ _ hp + Affine.Point.some _ _ hq) := by
  by_cases e : v p.1 = v q.1 ∧ v p.2 = (curve v s).negY (v q.1) (v q.2)
  · rw [Affine.Point.add_of_Y_eq e.1 e.2]
    simp only [addAt,Bool.cond_eq_ite,Bool.and_eq_true,h.eq,h.neg,ite_eq_left e]
    rfl
  rw [Affine.Point.add_some e]
  simp only [addAt,Bool.cond_eq_ite,Bool.and_eq_true,h.eq,h.neg,ite_eq_right e,
    decodePt,Option.map_some,coords,h.add,h.mul,h.sub,h.x_eq,h.slope_eq]
  rfl

omit [CharZero F] in
lemma plus {W : Affine F} (hw : curve v s = W)
    {P Q : PtCode} {X Y : W.Point} (hx : decodePt v P = coords X)
    (hy : decodePt v Q = coords Y) : decodePt v (T.plus s P Q) = coords (X + Y) := by
  subst W
  cases P with
  | none =>
    cases X with
    | zero => exact hy
    | some => cases hx
  | some p =>
    cases Q with
    | none =>
      cases Y with
      | zero => change decodePt v (some p) = coords (X + 0);rw [add_zero]; exact hx
      | some => cases hy
    | some q =>
      cases X with
      | zero => cases hx
      | some x y hp =>
        cases Y with
        | zero => cases hy
        | some t u hq =>
          simp only [decodePt,coords,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hx hy
          obtain ⟨rfl,rfl⟩ := hx
          obtain ⟨rfl,rfl⟩ := hy
          exact h.add_some p q hp hq

omit [CharZero F] in
lemma on_curve {W : Affine F} [W.IsElliptic] (hw : curve v s = W) (P : PtCode) :
    onCurve s P = true ↔ ∃ X : W.Point, decodePt v P = coords X := by
  subst W
  cases P with
  | none => exact iff_of_true rfl ⟨0,rfl⟩
  | some p =>
    have he : onCurve s (some p) = true ↔ (curve v s).Equation (v p.1) (v p.2) := by
      simp only [onCurve,Option.getD_some,Option.isSome_some,Bool.cond_true,
        h.eq,h.add,h.mul,h.pow,Affine.equation_iff]
      rfl
    rw [he,Affine.equation_iff_nonsingular]
    refine ⟨fun hx => ⟨.some _ _ hx,rfl⟩,?_⟩
    rintro (⟨_ | ⟨x,y,hx⟩,hh⟩)
    · cases hh
    simp only [decodePt,coords,Option.map_some,Option.some.injEq,Prod.mk.injEq] at hh
    obtain ⟨rfl,rfl⟩ := hh
    exact hx
end Models

section
open Computable
variable {X : Type} [Primcodable X] {s : X → Input}
    {x y : X → A} {p q : X → A × A}

lemma negYC (hs : Computable s) (hx : Computable x) (hy : Computable y) :
    Computable fun u => negY (s u) (x u) (y u) := by
  apply (minusC.comp (minusC.comp (minusC.comp (const []) hy)
    (mulAC.comp (fst.comp (snd.comp hs)) hx))
    (fst.comp (snd.comp (snd.comp (snd.comp hs))))).of_eq
  intro; rfl

lemma slopeC (hs : Computable s) (hp : Computable p) (hq : Computable q) :
    Computable fun u => T.slope (s u) (p u) (q u) := by
  have h := fst.comp hs
  have c := snd.comp hs
  have a₁ := fst.comp c
  have a₂ := fst.comp (snd.comp c)
  have a₄ := fst.comp (snd.comp (snd.comp (snd.comp c)))
  have x := fst.comp hp
  have y := snd.comp hp
  have u := fst.comp hq
  have v := snd.comp hq
  have numer := minusC.comp (addAC.comp (addAC.comp (mulAC.comp (const [3])
    (powAC.comp x (const 2))) (mulAC.comp (mulAC.comp (const [2]) a₂) x))
    a₄) (mulAC.comp a₁ y)
  have denom := T.invC.comp h (minusC.comp y (negYC hs x y))
  apply (Computable.cond (eqAC.comp (h.pair (x.pair u)))
    (Computable.cond (eqAC.comp (h.pair (y.pair (negYC hs u v)))) (const [])
      (mulAC.comp numer denom))
    (mulAC.comp (minusC.comp y v) (T.invC.comp h (minusC.comp x u)))).of_eq
  intro; rfl

lemma addAtC (hs : Computable s) (hp : Computable p) (hq : Computable q) :
    Computable fun u => T.addAt (s u) (p u) (q u) := by
  have k := T.slopeC hs hp hq
  have l := fst.comp hs
  have a₁ := fst.comp (snd.comp hs)
  have a₂ := fst.comp (snd.comp (snd.comp hs))
  have x := fst.comp hp
  have y := snd.comp hp
  have u := fst.comp hq
  have v := snd.comp hq
  have X := minusC.comp (minusC.comp (minusC.comp (addAC.comp (powAC.comp k (const 2))
    (mulAC.comp a₁ k)) a₂) x) u
  have Y := negYC hs X (addAC.comp (mulAC.comp k (minusC.comp X x)) y)
  have h := Primrec.and.to_comp.comp (eqAC.comp (l.pair (x.pair u)))
    (eqAC.comp (l.pair (y.pair (negYC hs u v))))
  apply (Computable.cond h (const none) (option_some.comp (X.pair Y))).of_eq
  intro; rfl

lemma plusC : Computable fun u : Input × PtCode × PtCode => T.plus u.1 u.2.1 u.2.2 := by
  have hp : Computable fun u : Input × PtCode × PtCode => u.2.1 := fst.comp snd
  have hq : Computable fun u : Input × PtCode × PtCode => u.2.2 := snd.comp snd
  have x := option_getD hp (const ([],[]))
  have y := option_getD hq (const ([],[]))
  apply (Computable.cond (Primrec.option_isSome.to_comp.comp hp)
    (Computable.cond (Primrec.option_isSome.to_comp.comp hq) (T.addAtC fst x y) hp) hq).of_eq
  intro; rfl

lemma onCurveC {p : X → PtCode} (hs : Computable s) (hp : Computable p) :
    Computable fun u => onCurve (s u) (p u) := by
  have x := fst.comp (option_getD hp (const ([],[])))
  have y := snd.comp (option_getD hp (const ([],[])))
  have c := snd.comp hs
  have a₁ := fst.comp c
  have a₂ := fst.comp (snd.comp c)
  have a₃ := fst.comp (snd.comp (snd.comp c))
  have a₄ := fst.comp (snd.comp (snd.comp (snd.comp c)))
  have a₆ := snd.comp (snd.comp (snd.comp (snd.comp c)))
  have lhs := addAC.comp (addAC.comp (powAC.comp y (const 2))
    (mulAC.comp (mulAC.comp a₁ x) y)) (mulAC.comp a₃ y)
  have rhs := addAC.comp (addAC.comp (addAC.comp (powAC.comp x (const 3))
    (mulAC.comp a₂ (powAC.comp x (const 2)))) (mulAC.comp a₄ x)) a₆
  have hall := ((Computable.cond (Primrec.option_isSome.to_comp.comp hp)
    (eqAC.comp ((fst.comp hs).pair (lhs.pair rhs))) (const true)))
  refine hall.of_eq ?_
  intro u
  simp only [onCurve]
end

end Ops

end
end PRank
