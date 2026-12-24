import Conjectures.CenterManuscripts.PlaneHighDecision.Variation

namespace Conjectures.CenterManuscripts.PlaneHighAux.Code

open Polynomial Primrec
open SystemOps (L mul mulP)

def raise (x : L) (i : ℕ) : L :=
  (List.range i).foldr (fun _ y => mul x y) (lit 1)

def atPoint (s : S) (x : L) : L :=
  s.flatMap fun t => mul t.2 (raise x t.1)

def gap (r : T) (u : L) : L :=
  minus (mul (atPoint r.1.1 (parVar 4) ++ mul (atPoint r.1.2 (parVar 4)) (parVar 5))
    (atPoint r.2 u)) (mul (atPoint r.1.1 u) (atPoint r.2 (parVar 4)))

def discr : L := mul (lit 4) (raise (parVar 0) 3) ++ mul (lit 27) (raise (parVar 1) 2)

def condition (r s : T) : L :=
  minus (mul (mul (mul (mul discr (atPoint r.2 (parVar 2))) (atPoint s.2 (parVar 3)))
    (gap r (parVar 2) ++ mul (parVar 6) (gap s (parVar 3)))) (parVar 7)) (lit 1)

variable (ρ : Env)

@[simp] theorem val_raise (x : L) (i : ℕ) : val ρ (raise x i) = val ρ x ^ i := by
  have h (l : List ℕ) :
      val ρ (l.foldr (fun _ y => mul x y) (lit 1)) = val ρ x ^ l.length := by
    induction l with
    | nil => simp
    | cons t l ih => rw [List.foldr_cons, val_mul, ih, List.length_cons, pow_succ']
  simpa only [raise, List.length_range] using h (List.range i)

@[simp] theorem val_atPoint (s : S) (x : L) :
    val ρ (atPoint s x) = (read ρ s).eval (val ρ x) := by
  unfold atPoint
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.flatMap_cons, val_app, val_mul, val_raise, ih, read_cons, eval_add, eval_monomial]

theorem val_gap (r : T) (u : L) :
    val ρ (gap r u) = diff (decode ρ r) (val ρ u) (param ρ 4) (param ρ 5) := by
  simp only [gap, val_minus, val_app, val_mul, val_atPoint, parVar, val_sym, diff, decode, param]

theorem condition_ok (r s : T) :
    val ρ (condition r s) = 0 ↔ testVal (decode ρ r) (decode ρ s) (param ρ 0) (param ρ 1)
      (param ρ 2) (param ρ 3) (param ρ 4) (param ρ 5) (param ρ 6) * param ρ 7 = 1 := by
  simp only [condition, val_minus, val_mul, val_app, val_gap, discr, val_atPoint, val_raise,
    val_lit, parVar, val_sym, testVal, decode, param, sub_eq_zero]
  norm_num

theorem raiseP : Primrec₂ raise :=
  (list_foldr (list_range.comp snd) (const (lit 1))
    (mulP.comp (fst.comp fst) (snd.comp snd)).to₂).to₂

theorem atPointP : Primrec₂ atPoint :=
  (list_flatMap fst (mulP.comp (snd.comp snd)
    (raiseP.comp (snd.comp fst) (fst.comp snd))).to₂).to₂

theorem gapP : Primrec₂ gap := by
  have p : Primrec (fun a : T × L => a.1.1.1) := fst.comp (fst.comp fst)
  have q : Primrec (fun a : T × L => a.1.1.2) := snd.comp (fst.comp fst)
  have d : Primrec (fun a : T × L => a.1.2) := snd.comp fst
  exact (minusP.comp (mulP.comp (list_append.comp (atPointP.comp p (const _))
    (mulP.comp (atPointP.comp q (const _)) (const _))) (atPointP.comp d snd))
    (mulP.comp (atPointP.comp p snd) (atPointP.comp d (const _)))).to₂

theorem conditionP : Primrec₂ condition :=
  (minusP.comp (mulP.comp (mulP.comp (mulP.comp
    (mulP.comp (const discr) (atPointP.comp (snd.comp fst) (const _)))
    (atPointP.comp (snd.comp snd) (const _)))
    (list_append.comp (gapP.comp fst (const _))
      (mulP.comp (const _) (gapP.comp snd (const _))))) (const _)) (const _)).to₂

end Conjectures.CenterManuscripts.PlaneHighAux.Code
