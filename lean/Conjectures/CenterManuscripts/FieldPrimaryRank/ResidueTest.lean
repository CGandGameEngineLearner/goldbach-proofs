import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.ResidueField

namespace PRank
noncomputable section
open scoped Classical
open NumberField WeierstrassCurve FieldSysCommon

namespace Witness
open Adic
namespace Residue

open Build Computable DoubleCoset
variable (T : Ops)
def related (l : A) (n : ℕ) (x y : A) :=
  T.integral l (mulA (minus x y) (T.inv l (numA (modulus n))))

def distinct (l : A) (n : ℕ) (xs : List A) : Bool × List A :=
  xs.foldr (fun x t => (!t.2.any (related T l n x) && t.1, x::t.2)) (true,[])

def test (l : A) (n : ℕ) (xs : List A) :=
  xs.all (T.integral l) && (distinct T l n xs).1 &&
    xs.length == (modulus n) ^ (T.deg l)

lemma relatedC {X : Type} [Primcodable X] {l x y : X → A} {n : X → ℕ}
    (hl : Computable l) (hn : Computable n) (hx : Computable x) (hy : Computable y) :
    Computable fun t => related T (l t) (n t) (x t) (y t) :=
  T.integralC.comp hl (mulAC.comp (minusC.comp hx hy)
    (T.invC.comp hl (numAC.comp (modulusC.comp hn))))

lemma distinctC {X : Type} [Primcodable X] {l : X → A} {n : X → ℕ} {xs : X → List A}
    (hl : Computable l) (hn : Computable n) (hx : Computable xs) :
    Computable fun t => distinct T (l t) (n t) (xs t) := by
  have h : Computable fun x : X × A × Bool × List A =>
      x.2.2.2.any (related T (l x.1) (n x.1) x.2.1) :=
    anyC (snd.comp (snd.comp snd)) (relatedC T (hl.comp (fst.comp fst))
      (hn.comp (fst.comp fst)) (fst.comp (snd.comp fst)) snd).to₂
  exact foldC hx (const (true,[])) (((Primrec.and.to_comp.comp
    (Primrec.not.to_comp.comp h) (fst.comp (snd.comp snd)))).pair
    (list_cons.comp (fst.comp snd) (snd.comp (snd.comp snd)))).to₂

lemma testC : Computable fun t : A × ℕ × List A => test T t.1 t.2.1 t.2.2 := by
  have l : Computable fun t : A × ℕ × List A => t.1 := fst
  have n : Computable fun t : A × ℕ × List A => t.2.1 := fst.comp snd
  have xs : Computable fun t : A × ℕ × List A => t.2.2 := snd.comp snd
  have e := Primrec.and.to_comp.comp (allC xs (T.integralC.comp (l.comp fst) snd).to₂)
    (fst.comp (distinctC T l n xs))
  have h := Primrec.and.to_comp.comp e (Primrec.beq.to_comp.comp (list_length.comp xs)
    (expC.comp (modulusC.comp n) (T.degC.comp l)))
  refine h.of_eq ?_
  intro u;simp only [test]

variable {H : Type} [Field H] [NumberField H] {β : H} {l : A} {n : ℕ} {T}

lemma related_iff (hb : valid β l) {x y : A} (hx : IsIntegral ℤ (val β x))
    (hy : IsIntegral ℤ (val β y)) :
    related T l n x y = true ↔ res n (val β x) = res n (val β y) := by
  rw [res_iff hx hy,related,T.integral_iff β hb,Close,val_mulA,T.inv_spec β hb,
    val_minus,numA,val_single,div_eq_mul_inv]
  simp

lemma distinct_iff (hb : valid β l) (xs : List A)
    (hi : ∀ x ∈ xs, IsIntegral ℤ (val β x)) :
    ((distinct T l n xs).1 = true ↔ (xs.map (res n ∘ val β)).Nodup) ∧
      (distinct T l n xs).2 = xs := by
  induction xs with
  | nil => simp [distinct]
  | cons x xs ih =>
    have hx := hi x List.mem_cons_self
    have hy : ∀ y ∈ xs, IsIntegral ℤ (val β y) :=
      fun y h => hi y (List.mem_cons_of_mem _ h)
    specialize ih hy
    change ((!((distinct T l n xs).2.any (related T l n x)) && (distinct T l n xs).1) = true ↔ _) ∧
      x :: (distinct T l n xs).2 = _
    simp only [ih.2,Bool.and_eq_true,ih.1,List.map_cons,List.nodup_cons,List.mem_map]
    simp [Bool.eq_false_iff,List.any_eq_true,-Bool.not_eq_true]
    intro _
    exact forall_congr' fun y => forall_congr' fun h =>
      not_congr ((related_iff hb hx (hy y h)).trans eq_comm)

lemma test_iff (hb : valid β l) (xs : List A) : test T l n xs = true ↔
    ((∀ x ∈ xs, IsIntegral ℤ (val β x)) ∧ (xs.map (res n ∘ val β)).Nodup) ∧
    xs.length = Nat.card (Q H n) := by
  have he : T.deg l = Module.finrank ℚ H := (T.deg_eq _).trans (RankPlane.dim_eq hb).symm
  simp only [test,Bool.and_eq_true,List.all_eq_true,T.integral_iff β hb,beq_iff_eq,he,q_card]
  exact and_congr_left' (and_congr_right fun h => (distinct_iff hb xs h).1)

end Residue
end Witness

end
end PRank
