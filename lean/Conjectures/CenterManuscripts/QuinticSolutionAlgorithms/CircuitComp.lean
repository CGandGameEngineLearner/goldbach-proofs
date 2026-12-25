import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Points
import Conjectures.CenterManuscripts.QuinticSolutionAlgorithms.PolyCode
import Conjectures.CenterManuscripts.QuinticSolutionAlgorithms.IntKernel

namespace QuinticSolAlg

open Polynomial

/-- Polynomial encoding from the frozen statement: `(m, list of polynomials)`. -/
abbrev Sys := ℕ × List (List (ℤ × List ℕ))

/-- Validity predicate matching the frozen statement. -/
def validSys (s : Sys) (n : List ℤ) : Prop :=
  n.length = s.1 ∧ ∀ g ∈ s.2,
    (g.map (fun a => a.1 * ((List.range s.1).map (fun i => (n[i]?.getD 0) ^ (a.2[i]?.getD 0))).prod)).sum = 0

/-- Raw gate representation `(tag, k, i, j, c)` using only `ℕ` and `ℤ` for automatic `Primcodable`:
    - `tag = 0`: const `k := c`
    - `tag = 1`: add `k := i + j`
    - `tag = 2`: sq `k := i^2`
    - `tag = 3`: mul `k := i * j` (with `i < j`). -/
abbrev RawGate := ℕ × (ℕ × (ℕ × (ℕ × ℤ)))

abbrev CState := ℕ × List RawGate

def emitConst (st : CState) (c : ℤ) : CState × ℕ :=
  ((st.1 + 1, (0, st.1, 0, 0, c) :: st.2), st.1)

def emitAdd (st : CState) (i j : ℕ) : CState × ℕ :=
  ((st.1 + 1, (1, st.1, i, j, 0) :: st.2), st.1)

def emitProd (st : CState) (i j : ℕ) : CState × ℕ :=
  bif decide (i = j) then
    ((st.1 + 1, (2, st.1, i, 0, 0) :: st.2), st.1)
  else bif decide (i < j) then
    ((st.1 + 1, (3, st.1, i, j, 0) :: st.2), st.1)
  else
    ((st.1 + 1, (3, st.1, j, i, 0) :: st.2), st.1)

def emitPow (st : CState) (i e : ℕ) : CState × ℕ :=
  Nat.rec (emitConst st 1) (fun _ acc => emitProd acc.1 acc.2 i) e

def emitTerm (m : ℕ) (st : CState) (term : ℤ × List ℕ) : CState × ℕ :=
  (List.range m).foldl
    (fun acc i =>
      let res := emitPow acc.1 i (term.2[i]?.getD 0)
      emitProd res.1 acc.2 res.2)
    (emitConst st term.1)

def emitPoly (m : ℕ) (st : CState) (poly : List (ℤ × List ℕ)) : CState × ℕ :=
  poly.foldl
    (fun acc term =>
      let res := emitTerm m acc.1 term
      emitAdd res.1 acc.2 res.2)
    (emitConst st 0)

def compileSys (s : Sys) : CState × List ℕ :=
  s.2.foldl
    (fun acc poly =>
      let res := emitPoly s.1 acc.1 poly
      (res.1, res.2 :: acc.2))
    ((s.1, []), [])

/-! ## Primrec proofs for circuit compilation -/

lemma primrec_emitConst : Primrec₂ emitConst :=
  Primrec.pair
    (Primrec.pair
      (Primrec.succ.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 0)
          (Primrec.pair (Primrec.fst.comp Primrec.fst)
            (Primrec.pair (Primrec.const 0) (Primrec.pair (Primrec.const 0) Primrec.snd))))
        (Primrec.snd.comp Primrec.fst)))
    (Primrec.fst.comp Primrec.fst)

lemma primrec_emitAdd : Primrec (fun x : (CState × ℕ) × ℕ => emitAdd x.1.1 x.1.2 x.2) := by
  unfold emitAdd
  have hst : Primrec (fun x : (CState × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun x : (CState × ℕ) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun x : (CState × ℕ) × ℕ => x.2) := Primrec.snd
  exact Primrec.pair
    (Primrec.pair
      (Primrec.succ.comp (Primrec.fst.comp hst))
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.const 1)
          (Primrec.pair (Primrec.fst.comp hst)
            (Primrec.pair hi (Primrec.pair hj (Primrec.const (0 : ℤ))))))
        (Primrec.snd.comp hst)))
    (Primrec.fst.comp hst)

lemma primrec_emitProd : Primrec (fun x : (CState × ℕ) × ℕ => emitProd x.1.1 x.1.2 x.2) := by
  unfold emitProd
  have hst : Primrec (fun x : (CState × ℕ) × ℕ => x.1.1) := Primrec.fst.comp Primrec.fst
  have hi : Primrec (fun x : (CState × ℕ) × ℕ => x.1.2) := Primrec.snd.comp Primrec.fst
  have hj : Primrec (fun x : (CState × ℕ) × ℕ => x.2) := Primrec.snd
  have hlt : Primrec (fun x : (CState × ℕ) × ℕ => decide (x.1.2 < x.2)) :=
    PrimrecPred.decide (PrimrecRel.comp Primrec.nat_lt hi hj)
  refine Primrec.cond (primrec_decide_eq.comp hi hj) ?_ ?_
  · exact Primrec.pair
      (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp hst))
        (Primrec.list_cons.comp
          (Primrec.pair (Primrec.const 2)
            (Primrec.pair (Primrec.fst.comp hst)
              (Primrec.pair hi (Primrec.pair (Primrec.const 0) (Primrec.const (0 : ℤ))))))
          (Primrec.snd.comp hst)))
      (Primrec.fst.comp hst)
  · refine Primrec.cond hlt ?_ ?_
    · exact Primrec.pair
        (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp hst))
          (Primrec.list_cons.comp
            (Primrec.pair (Primrec.const 3)
              (Primrec.pair (Primrec.fst.comp hst)
                (Primrec.pair hi (Primrec.pair hj (Primrec.const (0 : ℤ))))))
            (Primrec.snd.comp hst)))
        (Primrec.fst.comp hst)
    · exact Primrec.pair
        (Primrec.pair (Primrec.succ.comp (Primrec.fst.comp hst))
          (Primrec.list_cons.comp
            (Primrec.pair (Primrec.const 3)
              (Primrec.pair (Primrec.fst.comp hst)
                (Primrec.pair hj (Primrec.pair hi (Primrec.const (0 : ℤ))))))
            (Primrec.snd.comp hst)))
        (Primrec.fst.comp hst)

lemma primrec_emitPow : Primrec (fun x : (CState × ℕ) × ℕ => emitPow x.1.1 x.1.2 x.2) := by
  unfold emitPow
  exact Primrec.nat_rec' Primrec.snd
    (primrec_emitConst.comp (Primrec.fst.comp Primrec.fst) (Primrec.const (1 : ℤ)))
    (primrec_emitProd.comp
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))).to₂

lemma primrec_emitTerm : Primrec (fun x : (ℕ × CState) × (ℤ × List ℕ) =>
    emitTerm x.1.1 x.1.2 x.2) := by
  have hm : Primrec (fun x : (ℕ × CState) × (ℤ × List ℕ) => x.1.1) := Primrec.fst.comp Primrec.fst
  have hst : Primrec (fun x : (ℕ × CState) × (ℤ × List ℕ) => x.1.2) := Primrec.snd.comp Primrec.fst
  have ht : Primrec (fun x : (ℕ × CState) × (ℤ × List ℕ) => x.2) := Primrec.snd
  have hres : Primrec (fun y : ((ℕ × CState) × (ℤ × List ℕ)) × ((CState × ℕ) × ℕ) =>
      emitPow y.2.1.1 y.2.2 (y.1.2.2[y.2.2]?.getD 0)) :=
    primrec_emitPow.comp
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.snd))
        (primrec_list_getElem?_getD (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd) (Primrec.const 0)))
  have hstep : Primrec₂ (fun (x : (ℕ × CState) × (ℤ × List ℕ)) (p : (CState × ℕ) × ℕ) =>
      let res := emitPow p.1.1 p.2 (x.2.2[p.2]?.getD 0)
      emitProd res.1 p.1.2 res.2) :=
    (primrec_emitProd.comp
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp hres) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp hres))).to₂
  exact (Primrec.list_foldl (Primrec.list_range.comp hm)
    (primrec_emitConst.comp hst (Primrec.fst.comp ht)) hstep).of_eq fun _ => rfl

lemma primrec_emitPoly : Primrec (fun x : (ℕ × CState) × List (ℤ × List ℕ) =>
    emitPoly x.1.1 x.1.2 x.2) := by
  have hm : Primrec (fun x : (ℕ × CState) × List (ℤ × List ℕ) => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hst : Primrec (fun x : (ℕ × CState) × List (ℤ × List ℕ) => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hres : Primrec (fun y : ((ℕ × CState) × List (ℤ × List ℕ)) × ((CState × ℕ) × (ℤ × List ℕ)) =>
      emitTerm y.1.1.1 y.2.1.1 y.2.2) :=
    primrec_emitTerm.comp
      (Primrec.pair
        (Primrec.pair (hm.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd))
  have hstep : Primrec₂ (fun (x : (ℕ × CState) × List (ℤ × List ℕ))
      (p : (CState × ℕ) × (ℤ × List ℕ)) =>
      let res := emitTerm x.1.1 p.1.1 p.2
      emitAdd res.1 p.1.2 res.2) :=
    (primrec_emitAdd.comp
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp hres) (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp hres))).to₂
  exact (Primrec.list_foldl Primrec.snd (primrec_emitConst.comp hst (Primrec.const (0 : ℤ))) hstep).of_eq
    fun _ => rfl

lemma primrec_compileSys : Primrec compileSys := by
  have hres : Primrec (fun y : Sys × ((CState × List ℕ) × List (ℤ × List ℕ)) =>
      emitPoly y.1.1 y.2.1.1 y.2.2) :=
    primrec_emitPoly.comp
      (Primrec.pair
        (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))
        (Primrec.snd.comp Primrec.snd))
  have hstep : Primrec₂ (fun (s : Sys) (p : (CState × List ℕ) × List (ℤ × List ℕ)) =>
      let res := emitPoly s.1 p.1.1 p.2
      (res.1, res.2 :: p.1.2)) :=
    (Primrec.pair (Primrec.fst.comp hres)
      (Primrec.list_cons.comp (Primrec.snd.comp hres)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))).to₂
  exact (Primrec.list_foldl (Primrec.snd : Primrec (fun s : Sys => s.2))
    (Primrec.pair (Primrec.pair (Primrec.fst : Primrec (fun s : Sys => s.1))
      (Primrec.const ([] : List RawGate)))
      (Primrec.const ([] : List ℕ))) hstep).of_eq fun _ => rfl

/-! ## Raw circuit evaluation and `fTotal` using official `QFE` polynomials -/

def evalRawGate (vals : List ℤ) (g : RawGate) : ℤ :=
  bif decide (g.1 = 0) then g.2.2.2.2
  else bif decide (g.1 = 1) then vals[g.2.2.1]?.getD 0 + vals[g.2.2.2.1]?.getD 0
  else bif decide (g.1 = 2) then vals[g.2.2.1]?.getD 0 * vals[g.2.2.1]?.getD 0
  else vals[g.2.2.1]?.getD 0 * vals[g.2.2.2.1]?.getD 0

def evalRaw (s : Sys) (n : List ℤ) : List ℤ :=
  let cs := compileSys s
  let init := (List.range s.1).map fun i => n[i]?.getD 0
  cs.1.2.reverse.foldl (fun vals g => vals ++ [evalRawGate vals g]) init

def natPow (b e : ℕ) : ℕ :=
  Nat.rec 1 (fun _ acc => acc * b) e

lemma natPow_eq (b e : ℕ) : natPow b e = b ^ e := by
  induction e with
  | zero => rfl
  | succ e ih => change natPow b e * b = b ^ (e + 1); rw [ih, pow_succ]

lemma primrec_natPow : Primrec₂ natPow := by
  unfold natPow
  exact Primrec.nat_rec' Primrec.snd (Primrec.const 1)
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂

def ddCode (N : ℕ) : ℕ := natPow 3 N + 1

lemma ddCode_eq (N : ℕ) : ddCode N = QFE.dd N := by
  unfold ddCode QFE.dd; rw [natPow_eq]

lemma primrec_ddCode : Primrec ddCode :=
  Primrec.succ.comp (primrec_natPow.comp (Primrec.const 3) Primrec.id)

def TTCode : List ℤ := [0, 17]

def JJCode (N : ℕ) : List ℤ :=
  polyAdd [10] (polyPow TTCode (ddCode N))

def GGCode (N : ℕ) : List ℤ :=
  polyAdd [12] (polyPow TTCode (ddCode N))

def FFCode (N i : ℕ) : List ℤ :=
  polyAdd [1] (polyMul (polyScale 2 (polyPow TTCode (natPow 3 i))) (JJCode N))

def uCode (N : ℕ) (v : List ℤ) : List ℤ × List ℤ :=
  (List.range N).foldl
    (fun acc i =>
      let e := v[i]?.getD 0
      let fpow := polyPow (FFCode N i) e.natAbs
      bif decide (0 ≤ e) then (polyMul acc.1 fpow, acc.2)
      else (acc.1, polyMul acc.2 fpow))
    ([2], GGCode N)

def XofCode (u : List ℤ × List ℤ) : List ℤ × List ℤ :=
  fracDiv
    (fracSub
      (fracDiv (fracMul (fracPow (fracSub u ([1], [1])) 2) (fracSub u ([2], [1]))) u)
      ([7], [1]))
    ([17], [1])

def YofCode (u : List ℤ × List ℤ) : List ℤ × List ℤ :=
  fracDiv
    (fracSub
      (fracDiv (fracMul (fracPow (fracSub u ([1], [1])) 3) (fracPow (fracSub u ([2], [1])) 2)) u)
      ([14], [1]))
    ([17], [1])

def fTotal (p : Sys × List ℤ) : (List ℤ × List ℤ) × (List ℤ × List ℤ) :=
  let N := (compileSys p.1).1.1
  let v := evalRaw p.1 p.2
  let u := uCode N v
  (XofCode u, YofCode u)

/-! ## Primrec proofs for `evalRaw` and `fTotal` -/

lemma primrec_evalRawGate : Primrec₂ evalRawGate := by
  have hvals : Primrec (fun p : List ℤ × RawGate => p.1) := Primrec.fst
  have hg : Primrec (fun p : List ℤ × RawGate => p.2) := Primrec.snd
  have htag : Primrec (fun p : List ℤ × RawGate => p.2.1) := Primrec.fst.comp hg
  have hi : Primrec (fun p : List ℤ × RawGate => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hg))
  have hj : Primrec (fun p : List ℤ × RawGate => p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hg)))
  have hc : Primrec (fun p : List ℤ × RawGate => p.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hg)))
  have hvi := primrec_list_getElem?_getD hvals hi (Primrec.const (0 : ℤ))
  have hvj := primrec_list_getElem?_getD hvals hj (Primrec.const (0 : ℤ))
  refine (Primrec.cond (primrec_decide_eq.comp htag (Primrec.const 0)) hc ?_).of_eq fun _ => rfl
  refine Primrec.cond (primrec_decide_eq.comp htag (Primrec.const 1)) (primrec_int_add.comp hvi hvj) ?_
  refine Primrec.cond (primrec_decide_eq.comp htag (Primrec.const 2)) (primrec_int_mul.comp hvi hvi)
    (primrec_int_mul.comp hvi hvj)

lemma primrec_evalRaw : Primrec₂ evalRaw := by
  have hinit : Primrec (fun p : Sys × List ℤ => (List.range p.1.1).map fun i => p.2[i]?.getD 0) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst))
      (primrec_list_getElem?_getD (Primrec.snd.comp Primrec.fst) Primrec.snd
        (Primrec.const (0 : ℤ))).to₂
  have hstep : Primrec₂ (fun (_ : Sys × List ℤ) (acc : List ℤ × RawGate) =>
      acc.1 ++ [evalRawGate acc.1 acc.2]) :=
    (Primrec.list_append.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_cons.comp
        (primrec_evalRawGate.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
        (Primrec.const ([] : List ℤ)))).to₂
  exact (Primrec.list_foldl
    (Primrec.list_reverse.comp (Primrec.snd.comp (Primrec.fst.comp (primrec_compileSys.comp Primrec.fst))))
    hinit hstep).of_eq fun _ => rfl

lemma primrec_JJCode : Primrec JJCode :=
  primrec_polyAdd.comp (Primrec.const ([10] : List ℤ))
    (primrec_polyPow.comp (Primrec.const TTCode) primrec_ddCode)

lemma primrec_GGCode : Primrec GGCode :=
  primrec_polyAdd.comp (Primrec.const ([12] : List ℤ))
    (primrec_polyPow.comp (Primrec.const TTCode) primrec_ddCode)

lemma primrec_FFCode : Primrec₂ FFCode :=
  primrec_polyAdd.comp (Primrec.const ([1] : List ℤ))
    (primrec_polyMul.comp
      (primrec_polyScale.comp (Primrec.const (2 : ℤ))
        (primrec_polyPow.comp (Primrec.const TTCode)
          (primrec_natPow.comp (Primrec.const 3) Primrec.snd)))
      (primrec_JJCode.comp Primrec.fst))

lemma primrec_uCode : Primrec₂ uCode := by
  have he : Primrec (fun y : (ℕ × List ℤ) × ((List ℤ × List ℤ) × ℕ) =>
      y.1.2[y.2.2]?.getD 0) :=
    primrec_list_getElem?_getD (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
      (Primrec.const (0 : ℤ))
  have hfpow : Primrec (fun y : (ℕ × List ℤ) × ((List ℤ × List ℤ) × ℕ) =>
      polyPow (FFCode y.1.1 y.2.2) (y.1.2[y.2.2]?.getD 0).natAbs) :=
    primrec_polyPow.comp
      (primrec_FFCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (primrec_int_natAbs.comp he)
  have hstep : Primrec₂ (fun (p : ℕ × List ℤ) (acc : (List ℤ × List ℤ) × ℕ) =>
      let e := p.2[acc.2]?.getD 0
      let fpow := polyPow (FFCode p.1 acc.2) e.natAbs
      bif decide (0 ≤ e) then (polyMul acc.1.1 fpow, acc.1.2)
      else (acc.1.1, polyMul acc.1.2 fpow)) :=
    (Primrec.cond (primrec_int_nonneg.comp he)
      (Primrec.pair (primrec_polyMul.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)) hfpow)
        (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)))
      (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
        (primrec_polyMul.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd)) hfpow))).to₂
  exact (Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.fst : Primrec (fun p : ℕ × List ℤ => p.1)))
    (Primrec.pair (Primrec.const ([2] : List ℤ))
      (primrec_GGCode.comp (Primrec.fst : Primrec (fun p : ℕ × List ℤ => p.1))))
    hstep).of_eq fun _ => rfl

lemma primrec_XofCode : Primrec XofCode := by
  unfold XofCode
  exact primrec_fracDiv.comp
    (primrec_fracSub.comp
      (primrec_fracDiv.comp
        (primrec_fracMul.comp
          (primrec_fracPow.comp (primrec_fracSub.comp Primrec.id (Primrec.const (([1] : List ℤ), ([1] : List ℤ))))
            (Primrec.const 2))
          (primrec_fracSub.comp Primrec.id (Primrec.const (([2] : List ℤ), ([1] : List ℤ)))))
        Primrec.id)
      (Primrec.const (([7] : List ℤ), ([1] : List ℤ))))
    (Primrec.const (([17] : List ℤ), ([1] : List ℤ)))

lemma primrec_YofCode : Primrec YofCode := by
  unfold YofCode
  exact primrec_fracDiv.comp
    (primrec_fracSub.comp
      (primrec_fracDiv.comp
        (primrec_fracMul.comp
          (primrec_fracPow.comp (primrec_fracSub.comp Primrec.id (Primrec.const (([1] : List ℤ), ([1] : List ℤ))))
            (Primrec.const 3))
          (primrec_fracPow.comp (primrec_fracSub.comp Primrec.id (Primrec.const (([2] : List ℤ), ([1] : List ℤ))))
            (Primrec.const 2)))
        Primrec.id)
      (Primrec.const (([14] : List ℤ), ([1] : List ℤ))))
    (Primrec.const (([17] : List ℤ), ([1] : List ℤ)))

lemma primrec_fTotal : Primrec fTotal := by
  unfold fTotal
  have hN : Primrec (fun p : Sys × List ℤ => (compileSys p.1).1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (primrec_compileSys.comp Primrec.fst))
  have hv : Primrec (fun p : Sys × List ℤ => evalRaw p.1 p.2) :=
    primrec_evalRaw.comp Primrec.fst Primrec.snd
  have hu : Primrec (fun p : Sys × List ℤ => uCode (compileSys p.1).1.1 (evalRaw p.1 p.2)) :=
    primrec_uCode.comp hN hv
  exact Primrec.pair (primrec_XofCode.comp hu) (primrec_YofCode.comp hu)

/-! ## Raw gate semantics and well-formedness of `compileSys` -/

def compiledN (s : Sys) : ℕ := (compileSys s).1.1

def rawGateHolds {N : ℕ} (v : Fin N → ℤ) (g : RawGate) : Prop :=
  if hk : g.2.1 < N then
    if g.1 = 0 then v ⟨g.2.1, hk⟩ = g.2.2.2.2
    else if g.1 = 1 then
      if hi : g.2.2.1 < N then
        if hj : g.2.2.2.1 < N then
          v ⟨g.2.1, hk⟩ = v ⟨g.2.2.1, hi⟩ + v ⟨g.2.2.2.1, hj⟩
        else True
      else True
    else if g.1 = 2 then
      if hi : g.2.2.1 < N then
        v ⟨g.2.1, hk⟩ = v ⟨g.2.2.1, hi⟩ ^ 2
      else True
    else if g.1 = 3 then
      if hi : g.2.2.1 < N then
        if hj : g.2.2.2.1 < N then
          v ⟨g.2.1, hk⟩ = v ⟨g.2.2.1, hi⟩ * v ⟨g.2.2.2.1, hj⟩
        else True
      else True
    else True
  else True

def StateWF (m : ℕ) (st : CState) : Prop :=
  m ≤ st.1 ∧
  st.2.length + m = st.1 ∧
  (∀ idx : ℕ, (hidx : idx < st.2.length) →
    let g := st.2.reverse[idx]'(by simp [hidx])
    g.2.1 = m + idx ∧
    (g.1 = 0 ∨
     (g.1 = 1 ∧ g.2.2.1 < g.2.1 ∧ g.2.2.2.1 < g.2.1) ∨
     (g.1 = 2 ∧ g.2.2.1 < g.2.1) ∨
     (g.1 = 3 ∧ g.2.2.1 < g.2.2.2.1 ∧ g.2.2.2.1 < g.2.1)))

def evalState (m : ℕ) (st : CState) (n : List ℤ) : List ℤ :=
  let init := (List.range m).map fun i => n[i]?.getD 0
  st.2.reverse.foldl (fun vals g => vals ++ [evalRawGate vals g]) init

lemma evalState_length (m : ℕ) (st : CState) (n : List ℤ) (hwf : StateWF m st) :
    (evalState m st n).length = st.1 := by
  unfold evalState
  have hfold : ∀ (gs : List RawGate) (acc : List ℤ),
      (gs.foldl (fun vals g => vals ++ [evalRawGate vals g]) acc).length = acc.length + gs.length := by
    intro gs
    induction gs with
    | nil => intro acc; simp
    | cons g gs ih =>
      intro acc
      simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]
      omega
  rw [hfold, List.length_map, List.length_range, List.length_reverse]
  have := hwf.2.1; omega

lemma evalState_cons (m : ℕ) (N : ℕ) (g : RawGate) (gs : List RawGate) (n : List ℤ) :
    evalState m (N + 1, g :: gs) n =
      evalState m (N, gs) n ++ [evalRawGate (evalState m (N, gs) n) g] := by
  unfold evalState
  simp [List.reverse_cons, List.foldl_append]

lemma evalState_prefix (m : ℕ) (st : CState) (n : List ℤ) (hwf : StateWF m st)
    (i : ℕ) (hi : i < m) :
    (evalState m st n)[i]?.getD 0 = n[i]?.getD 0 := by
  unfold evalState
  have hfold : ∀ (gs : List RawGate) (acc : List ℤ), i < acc.length →
      (gs.foldl (fun vals g => vals ++ [evalRawGate vals g]) acc)[i]?.getD 0 = acc[i]?.getD 0 := by
    intro gs
    induction gs with
    | nil => intro acc _; rfl
    | cons g gs ih =>
      intro acc hlt
      rw [List.foldl_cons, ih _ (by simp; omega), List.getElem?_append_left hlt]
  rw [hfold _ _ (by simp [hi]), List.getElem?_map, List.getElem?_range hi]
  simp

lemma StateWF_cons (m N : ℕ) (g : RawGate) (gs : List RawGate) (hwf : StateWF m (N, gs))
    (hk : g.2.1 = N)
    (hkind : g.1 = 0 ∨
      (g.1 = 1 ∧ g.2.2.1 < N ∧ g.2.2.2.1 < N) ∨
      (g.1 = 2 ∧ g.2.2.1 < N) ∨
      (g.1 = 3 ∧ g.2.2.1 < g.2.2.2.1 ∧ g.2.2.2.1 < N)) :
    StateWF m (N + 1, g :: gs) := by
  rcases hwf with ⟨hmN, hlen_eq, hgates⟩
  dsimp only at hmN hlen_eq hgates
  refine ⟨by omega, by simp only [List.length_cons]; omega, ?_⟩
  intro idx hidx
  dsimp only at hidx ⊢
  have hlen : (g :: gs).length = gs.length + 1 := List.length_cons
  have hrev_len : gs.reverse.length = gs.length := List.length_reverse
  by_cases hlt : idx < gs.length
  · have hget : (g :: gs).reverse[idx]'(by simp; omega) = gs.reverse[idx]'(by omega) := by
      simp only [List.reverse_cons]
      exact List.getElem_append_left (by omega)
    simpa only [hget] using hgates idx hlt
  · have heq : idx = gs.length := by omega
    subst heq
    have hget : (g :: gs).reverse[gs.length]'(by simp) = g := by
      simp only [List.reverse_cons]
      rw [List.getElem_append_right (by omega)]
      simp [hrev_len]
    simpa only [hget, hk] using ⟨by omega, hkind⟩

lemma emitConst_spec (m : ℕ) (st : CState) (c : ℤ) (hwf : StateWF m st) :
    let res := emitConst st c
    StateWF m res.1 ∧ st.1 ≤ res.1.1 ∧ res.2 = st.1 ∧ res.2 < res.1.1 ∧
    (∀ n, (∀ k < st.1, (evalState m res.1 n)[k]?.getD 0 = (evalState m st n)[k]?.getD 0) ∧
      (evalState m res.1 n)[res.2]?.getD 0 = c) := by
  rcases st with ⟨N, gs⟩
  dsimp only [emitConst]
  have hlen : ∀ n, (evalState m (N, gs) n).length = N := fun n => evalState_length m (N, gs) n hwf
  refine ⟨StateWF_cons m N _ gs hwf rfl (Or.inl rfl),
    Nat.le_succ N, rfl, Nat.lt_succ_self N, fun n => ?_⟩
  rw [evalState_cons]
  constructor
  · intro k hk
    rw [List.getElem?_append_left (by rw [hlen n]; exact hk)]
  · rw [List.getElem?_append_right (by rw [hlen n]), hlen n, Nat.sub_self]
    simp [evalRawGate]

lemma emitAdd_spec (m : ℕ) (st : CState) (i j : ℕ) (hwf : StateWF m st)
    (hi : i < st.1) (hj : j < st.1) :
    let res := emitAdd st i j
    StateWF m res.1 ∧ st.1 ≤ res.1.1 ∧ res.2 = st.1 ∧ res.2 < res.1.1 ∧
    (∀ n, (∀ k < st.1, (evalState m res.1 n)[k]?.getD 0 = (evalState m st n)[k]?.getD 0) ∧
      (evalState m res.1 n)[res.2]?.getD 0 =
        (evalState m st n)[i]?.getD 0 + (evalState m st n)[j]?.getD 0) := by
  rcases st with ⟨N, gs⟩
  dsimp only [emitAdd]
  have hlen : ∀ n, (evalState m (N, gs) n).length = N := fun n => evalState_length m (N, gs) n hwf
  refine ⟨StateWF_cons m N _ gs hwf rfl (Or.inr (Or.inl ⟨rfl, hi, hj⟩)),
    Nat.le_succ N, rfl, Nat.lt_succ_self N, fun n => ?_⟩
  rw [evalState_cons]
  constructor
  · intro k hk
    rw [List.getElem?_append_left (by rw [hlen n]; exact hk)]
  · rw [List.getElem?_append_right (by rw [hlen n]), hlen n, Nat.sub_self]
    simp [evalRawGate]

lemma emitProd_spec (m : ℕ) (st : CState) (i j : ℕ) (hwf : StateWF m st)
    (hi : i < st.1) (hj : j < st.1) :
    let res := emitProd st i j
    StateWF m res.1 ∧ st.1 ≤ res.1.1 ∧ res.2 = st.1 ∧ res.2 < res.1.1 ∧
    (∀ n, (∀ k < st.1, (evalState m res.1 n)[k]?.getD 0 = (evalState m st n)[k]?.getD 0) ∧
      (evalState m res.1 n)[res.2]?.getD 0 =
        (evalState m st n)[i]?.getD 0 * (evalState m st n)[j]?.getD 0) := by
  rcases st with ⟨N, gs⟩
  unfold emitProd
  have hlen : ∀ n, (evalState m (N, gs) n).length = N := fun n => evalState_length m (N, gs) n hwf
  by_cases hij : i = j
  · subst hij
    simp only [decide_true, Bool.cond_true]
    refine ⟨StateWF_cons m N (2, N, i, 0, 0) gs hwf rfl (Or.inr (Or.inr (Or.inl ⟨rfl, hi⟩))),
      Nat.le_succ N, trivial, Nat.lt_succ_self N, fun n => ?_⟩
    rw [evalState_cons]
    constructor
    · intro k hk; rw [List.getElem?_append_left (by rw [hlen n]; exact hk)]
    · rw [List.getElem?_append_right (le_of_eq (hlen n)), hlen n, Nat.sub_self]
      simp [evalRawGate]
  · simp only [decide_eq_false hij, Bool.cond_false]
    by_cases hltij : i < j
    · simp only [decide_eq_true hltij, Bool.cond_true]
      refine ⟨StateWF_cons m N (3, N, i, j, 0) gs hwf rfl (Or.inr (Or.inr (Or.inr ⟨rfl, hltij, hj⟩))),
        Nat.le_succ N, trivial, Nat.lt_succ_self N, fun n => ?_⟩
      rw [evalState_cons]
      constructor
      · intro k hk; rw [List.getElem?_append_left (by rw [hlen n]; exact hk)]
      · rw [List.getElem?_append_right (le_of_eq (hlen n)), hlen n, Nat.sub_self]
        simp [evalRawGate]
    · have hgt : j < i := by omega
      simp only [decide_eq_false hltij, Bool.cond_false]
      refine ⟨StateWF_cons m N (3, N, j, i, 0) gs hwf rfl (Or.inr (Or.inr (Or.inr ⟨rfl, hgt, hi⟩))),
        Nat.le_succ N, trivial, Nat.lt_succ_self N, fun n => ?_⟩
      rw [evalState_cons]
      constructor
      · intro k hk; rw [List.getElem?_append_left (by rw [hlen n]; exact hk)]
      · rw [List.getElem?_append_right (le_of_eq (hlen n)), hlen n, Nat.sub_self]
        simp [evalRawGate, mul_comm]

lemma emitPow_spec (m : ℕ) (st : CState) (i e : ℕ) (hwf : StateWF m st) (hi : i < st.1) :
    let res := emitPow st i e
    StateWF m res.1 ∧ st.1 ≤ res.1.1 ∧ res.2 < res.1.1 ∧
    (∀ n, (∀ k < st.1, (evalState m res.1 n)[k]?.getD 0 = (evalState m st n)[k]?.getD 0) ∧
      (evalState m res.1 n)[res.2]?.getD 0 = ((evalState m st n)[i]?.getD 0) ^ e) := by
  induction e with
  | zero =>
    obtain ⟨hw, hle, _, hlt, hev⟩ := emitConst_spec m st 1 hwf
    refine ⟨hw, hle, hlt, fun n => ⟨(hev n).1, ?_⟩⟩
    change (evalState m (emitConst st 1).1 n)[(emitConst st 1).2]?.getD 0 = _
    rw [(hev n).2]; simp
  | succ e ih =>
    obtain ⟨hw1, hle1, hlt1, hev1⟩ := ih
    obtain ⟨hw2, hle2, _, hlt2, hev2⟩ :=
      emitProd_spec m (emitPow st i e).1 (emitPow st i e).2 i hw1 hlt1 (lt_of_lt_of_le hi hle1)
    refine ⟨hw2, le_trans hle1 hle2, hlt2, fun n => ⟨?_, ?_⟩⟩
    · intro k hk
      change (evalState m (emitProd (emitPow st i e).1 (emitPow st i e).2 i).1 n)[k]?.getD 0 = _
      rw [(hev2 n).1 k (lt_of_lt_of_le hk hle1), (hev1 n).1 k hk]
    · change (evalState m (emitProd (emitPow st i e).1 (emitPow st i e).2 i).1 n)[
        (emitProd (emitPow st i e).1 (emitPow st i e).2 i).2]?.getD 0 = _
      rw [(hev2 n).2, (hev1 n).2, (hev1 n).1 i hi, pow_succ]

lemma emitTerm_spec (m : ℕ) (st : CState) (term : ℤ × List ℕ) (hwf : StateWF m st) :
    let res := emitTerm m st term
    StateWF m res.1 ∧ st.1 ≤ res.1.1 ∧ res.2 < res.1.1 ∧
    (∀ n, (∀ k < st.1, (evalState m res.1 n)[k]?.getD 0 = (evalState m st n)[k]?.getD 0) ∧
      (evalState m res.1 n)[res.2]?.getD 0 =
        term.1 * ((List.range m).map (fun i => (n[i]?.getD 0) ^ (term.2[i]?.getD 0))).prod) := by
  unfold emitTerm
  have hfold : ∀ (l : List ℕ) (acc : CState × ℕ),
      StateWF m acc.1 → acc.2 < acc.1.1 → (∀ i ∈ l, i < m) →
      let res := l.foldl (fun acc i => let r := emitPow acc.1 i (term.2[i]?.getD 0); emitProd r.1 acc.2 r.2) acc
      StateWF m res.1 ∧ acc.1.1 ≤ res.1.1 ∧ res.2 < res.1.1 ∧
      (∀ n, (∀ k < acc.1.1, (evalState m res.1 n)[k]?.getD 0 = (evalState m acc.1 n)[k]?.getD 0) ∧
        (evalState m res.1 n)[res.2]?.getD 0 =
          (evalState m acc.1 n)[acc.2]?.getD 0 *
            (l.map fun i => (n[i]?.getD 0) ^ (term.2[i]?.getD 0)).prod) := by
    intro l
    induction l with
    | nil =>
      intro acc hwf0 hlt0 _
      exact ⟨hwf0, le_rfl, hlt0, fun n => ⟨fun _ _ => rfl, by simp⟩⟩
    | cons i is ih =>
      intro acc hwf0 hlt0 hmem
      have him : i < m := hmem i List.mem_cons_self
      have hi1 : i < acc.1.1 := lt_of_lt_of_le him hwf0.1
      obtain ⟨hw1, hle1, hlt1, hev1⟩ := emitPow_spec m acc.1 i (term.2[i]?.getD 0) hwf0 hi1
      obtain ⟨hw2, hle2, _, hlt2, hev2⟩ := emitProd_spec m _ acc.2 _ hw1
        (lt_of_lt_of_le hlt0 hle1) hlt1
      obtain ⟨hw3, hle3, hlt3, hev3⟩ := ih _ hw2 hlt2 (fun j hj => hmem j (List.mem_cons_of_mem i hj))
      refine ⟨hw3, le_trans (le_trans hle1 hle2) hle3, hlt3, fun n => ⟨?_, ?_⟩⟩
      · intro k hk
        simp only [List.foldl_cons]
        rw [(hev3 n).1 k (lt_of_lt_of_le hk (le_trans hle1 hle2)),
          (hev2 n).1 k (lt_of_lt_of_le hk hle1), (hev1 n).1 k hk]
      · simp only [List.foldl_cons]
        rw [(hev3 n).2, (hev2 n).2, (hev1 n).1 acc.2 hlt0, (hev1 n).2,
          evalState_prefix m acc.1 n hwf0 i him, List.map_cons, List.prod_cons, mul_assoc]
  obtain ⟨hw0, hle0, _, hlt0, hev0⟩ := emitConst_spec m st term.1 hwf
  obtain ⟨hw1, hle1, hlt1, hev1⟩ := hfold (List.range m) (emitConst st term.1) hw0 hlt0
    (fun i hi => List.mem_range.mp hi)
  refine ⟨hw1, le_trans hle0 hle1, hlt1, fun n => ⟨?_, ?_⟩⟩
  · intro k hk
    rw [(hev1 n).1 k (lt_of_lt_of_le hk hle0), (hev0 n).1 k hk]
  · rw [(hev1 n).2, (hev0 n).2]

lemma emitPoly_spec (m : ℕ) (st : CState) (poly : List (ℤ × List ℕ)) (hwf : StateWF m st) :
    let res := emitPoly m st poly
    StateWF m res.1 ∧ st.1 ≤ res.1.1 ∧ res.2 < res.1.1 ∧
    (∀ n, (∀ k < st.1, (evalState m res.1 n)[k]?.getD 0 = (evalState m st n)[k]?.getD 0) ∧
      (evalState m res.1 n)[res.2]?.getD 0 =
        (poly.map fun a => a.1 * ((List.range m).map (fun i => (n[i]?.getD 0) ^ (a.2[i]?.getD 0))).prod).sum) := by
  unfold emitPoly
  have hfold : ∀ (ps : List (ℤ × List ℕ)) (acc : CState × ℕ),
      StateWF m acc.1 → acc.2 < acc.1.1 →
      let res := ps.foldl (fun acc term => let r := emitTerm m acc.1 term; emitAdd r.1 acc.2 r.2) acc
      StateWF m res.1 ∧ acc.1.1 ≤ res.1.1 ∧ res.2 < res.1.1 ∧
      (∀ n, (∀ k < acc.1.1, (evalState m res.1 n)[k]?.getD 0 = (evalState m acc.1 n)[k]?.getD 0) ∧
        (evalState m res.1 n)[res.2]?.getD 0 =
          (evalState m acc.1 n)[acc.2]?.getD 0 +
            (ps.map fun a => a.1 * ((List.range m).map (fun i => (n[i]?.getD 0) ^ (a.2[i]?.getD 0))).prod).sum) := by
    intro ps
    induction ps with
    | nil =>
      intro acc hwf0 hlt0
      exact ⟨hwf0, le_rfl, hlt0, fun n => ⟨fun _ _ => rfl, by simp⟩⟩
    | cons t ts ih =>
      intro acc hwf0 hlt0
      obtain ⟨hw1, hle1, hlt1, hev1⟩ := emitTerm_spec m acc.1 t hwf0
      obtain ⟨hw2, hle2, _, hlt2, hev2⟩ := emitAdd_spec m _ acc.2 _ hw1
        (lt_of_lt_of_le hlt0 hle1) hlt1
      obtain ⟨hw3, hle3, hlt3, hev3⟩ := ih _ hw2 hlt2
      refine ⟨hw3, le_trans (le_trans hle1 hle2) hle3, hlt3, fun n => ⟨?_, ?_⟩⟩
      · intro k hk
        simp only [List.foldl_cons]
        rw [(hev3 n).1 k (lt_of_lt_of_le hk (le_trans hle1 hle2)),
          (hev2 n).1 k (lt_of_lt_of_le hk hle1), (hev1 n).1 k hk]
      · simp only [List.foldl_cons]
        rw [(hev3 n).2, (hev2 n).2, (hev1 n).1 acc.2 hlt0, (hev1 n).2,
          List.map_cons, List.sum_cons, add_assoc]
  obtain ⟨hw0, hle0, _, hlt0, hev0⟩ := emitConst_spec m st 0 hwf
  obtain ⟨hw1, hle1, hlt1, hev1⟩ := hfold poly (emitConst st 0) hw0 hlt0
  refine ⟨hw1, le_trans hle0 hle1, hlt1, fun n => ⟨?_, ?_⟩⟩
  · intro k hk
    rw [(hev1 n).1 k (lt_of_lt_of_le hk hle0), (hev0 n).1 k hk]
  · rw [(hev1 n).2, (hev0 n).2, zero_add]

theorem compileSys_spec (s : Sys) :
    StateWF s.1 (compileSys s).1 ∧
    (∀ w ∈ (compileSys s).2, w < compiledN s) ∧
    (∀ n : List ℤ,
      (∀ w ∈ (compileSys s).2, (evalRaw s n)[w]?.getD 0 = 0) ↔
      (∀ g ∈ s.2,
        (g.map fun a => a.1 * ((List.range s.1).map (fun i => (n[i]?.getD 0) ^ (a.2[i]?.getD 0))).prod).sum = 0)) := by
  unfold compileSys compiledN evalRaw
  have hfold : ∀ (polys : List (List (ℤ × List ℕ))) (acc : CState × List ℕ),
      StateWF s.1 acc.1 → (∀ w ∈ acc.2, w < acc.1.1) →
      let res := polys.foldl (fun acc poly => let r := emitPoly s.1 acc.1 poly; (r.1, r.2 :: acc.2)) acc
      StateWF s.1 res.1 ∧ acc.1.1 ≤ res.1.1 ∧ (∀ w ∈ res.2, w < res.1.1) ∧
      (∀ n, (∀ k < acc.1.1, (evalState s.1 res.1 n)[k]?.getD 0 = (evalState s.1 acc.1 n)[k]?.getD 0) ∧
        ((∀ w ∈ res.2, (evalState s.1 res.1 n)[w]?.getD 0 = 0) ↔
         ((∀ w ∈ acc.2, (evalState s.1 acc.1 n)[w]?.getD 0 = 0) ∧
          (∀ g ∈ polys,
            (g.map fun a => a.1 * ((List.range s.1).map (fun i => (n[i]?.getD 0) ^ (a.2[i]?.getD 0))).prod).sum = 0)))) := by
    intro polys
    induction polys with
    | nil =>
      intro acc hwf0 hws0
      exact ⟨hwf0, le_rfl, hws0, fun n => ⟨fun _ _ => rfl, by simp⟩⟩
    | cons p ps ih =>
      intro acc hwf0 hws0
      obtain ⟨hw1, hle1, hlt1, hev1⟩ := emitPoly_spec s.1 acc.1 p hwf0
      have hws1 : ∀ w ∈ (emitPoly s.1 acc.1 p).2 :: acc.2, w < (emitPoly s.1 acc.1 p).1.1 := by
        intro w hw
        rcases List.mem_cons.mp hw with rfl | hw'
        · exact hlt1
        · exact lt_of_lt_of_le (hws0 w hw') hle1
      obtain ⟨hw2, hle2, hws2, hev2⟩ := ih ((emitPoly s.1 acc.1 p).1, (emitPoly s.1 acc.1 p).2 :: acc.2)
        hw1 hws1
      refine ⟨hw2, le_trans hle1 hle2, hws2, fun n => ⟨?_, ?_⟩⟩
      · intro k hk
        simp only [List.foldl_cons]
        rw [(hev2 n).1 k (lt_of_lt_of_le hk hle1), (hev1 n).1 k hk]
      · simp only [List.foldl_cons]
        rw [(hev2 n).2]
        simp only [List.mem_cons, forall_eq_or_imp]
        rw [(hev1 n).2]
        have hcongr : (∀ w ∈ acc.2, (evalState s.1 (emitPoly s.1 acc.1 p).1 n)[w]?.getD 0 = 0) ↔
            (∀ w ∈ acc.2, (evalState s.1 acc.1 n)[w]?.getD 0 = 0) :=
          forall₂_congr fun w hw => by rw [(hev1 n).1 w (hws0 w hw)]
        rw [hcongr]
        tauto
  have hwf0 : StateWF s.1 (s.1, []) := ⟨le_rfl, by simp, fun _ h => nomatch h⟩
  obtain ⟨hw, _, hws, hev⟩ := hfold s.2 ((s.1, []), []) hwf0 (fun _ h => nomatch h)
  refine ⟨hw, hws, fun n => ?_⟩
  simpa [compileSys, evalRaw, evalState] using (hev n).2

/-- Gate-holding characterization for `evalRaw s n` and uniqueness of wire assignments. -/
theorem rawGates_holds_iff (s : Sys) (v : Fin (compiledN s) → ℤ) :
    (∀ g ∈ (compileSys s).1.2, rawGateHolds v g) ↔
    (∀ k : Fin (compiledN s), v k = (evalRaw s ((List.range s.1).map fun i =>
      if hi : i < compiledN s then v ⟨i, hi⟩ else 0))[k.val]?.getD 0) := by
  obtain ⟨hwf, _, _⟩ := compileSys_spec s
  let N := compiledN s
  set gs := (compileSys s).1.2
  let n0 := (List.range s.1).map fun i => if hi : i < N then v ⟨i, hi⟩ else 0
  have hrev_len : gs.reverse.length = gs.length := List.length_reverse
  have heval_step : ∀ (k : ℕ) (hk : k < gs.length),
      (evalRaw s n0)[s.1 + k]?.getD 0 =
        evalRawGate (evalRaw s n0) (gs.reverse[k]'(by omega)) := by
    intro k hk
    change (evalState s.1 (compileSys s).1 n0)[s.1 + k]?.getD 0 = _
    unfold evalState
    set init := (List.range s.1).map fun i => n0[i]?.getD 0
    have hsplit : gs.reverse = gs.reverse.take k ++ [gs.reverse[k]'(by omega)] ++ gs.reverse.drop (k + 1) := by
      rw [List.take_append_getElem, List.take_append_drop]
    have hpref_len : ((gs.reverse.take k).foldl (fun vals g => vals ++ [evalRawGate vals g]) init).length = s.1 + k := by
      have hfold_len : ∀ (l : List RawGate) (acc : List ℤ),
          (l.foldl (fun vals g => vals ++ [evalRawGate vals g]) acc).length = acc.length + l.length := by
        intro l; induction l with
        | nil => intro acc; simp
        | cons _ _ ih => intro acc; simp only [List.foldl_cons, ih, List.length_append, List.length_cons, List.length_nil]; omega
      rw [hfold_len, List.length_map, List.length_range, List.length_take, hrev_len, min_eq_left (le_of_lt hk)]
    set pref := (gs.reverse.take k).foldl (fun vals g => vals ++ [evalRawGate vals g]) init
    have hfull : gs.reverse.foldl (fun vals g => vals ++ [evalRawGate vals g]) init =
        (gs.reverse.drop (k + 1)).foldl (fun vals g => vals ++ [evalRawGate vals g])
          (pref ++ [evalRawGate pref (gs.reverse[k]'(by omega))]) := by
      conv_lhs => rw [hsplit]
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, pref]
    have hmono : ∀ (l : List RawGate) (acc : List ℤ) (j : ℕ), j < acc.length →
        (l.foldl (fun vals g => vals ++ [evalRawGate vals g]) acc)[j]?.getD 0 = acc[j]?.getD 0 := by
      intro l; induction l with
      | nil => intro _ _ _; rfl
      | cons _ _ ih => intro acc j hj; rw [List.foldl_cons, ih _ _ (by simp; omega), List.getElem?_append_left hj]
    have hval_k : (gs.reverse.foldl (fun vals g => vals ++ [evalRawGate vals g]) init)[s.1 + k]?.getD 0 =
        evalRawGate pref (gs.reverse[k]'(by omega)) := by
      rw [hfull, hmono _ _ (s.1 + k) (by simp [hpref_len]), List.getElem?_append_right (by omega),
        hpref_len, Nat.sub_self]
      simp
    have hpref_agree : ∀ j < s.1 + k,
        (gs.reverse.foldl (fun vals g => vals ++ [evalRawGate vals g]) init)[j]?.getD 0 = pref[j]?.getD 0 := by
      intro j hj
      rw [hfull, hmono _ _ j (by simp [hpref_len]; omega), List.getElem?_append_left (by omega)]
    rw [hval_k]
    set rg : RawGate := gs.reverse[k]'(by omega)
    have hgk : rg.2.1 = s.1 + k ∧
        (rg.1 = 0 ∨ (rg.1 = 1 ∧ rg.2.2.1 < rg.2.1 ∧ rg.2.2.2.1 < rg.2.1) ∨
         (rg.1 = 2 ∧ rg.2.2.1 < rg.2.1) ∨ (rg.1 = 3 ∧ rg.2.2.1 < rg.2.2.2.1 ∧ rg.2.2.2.1 < rg.2.1)) :=
      hwf.2.2 k hk
    change evalRawGate pref rg = evalRawGate (gs.reverse.foldl (fun vals g => vals ++ [evalRawGate vals g]) init) rg
    rw [evalRawGate, evalRawGate]
    rcases hgk.2 with h0 | ⟨h1, hi, hj⟩ | ⟨h2, hi⟩ | ⟨h3, hij, hj⟩
    · simp only [h0, decide_true, Bool.cond_true]
    · simp only [h1, decide_eq_false (by decide : 1 ≠ 0), Bool.cond_false, decide_true, Bool.cond_true]
      rw [← hpref_agree _ (by omega), ← hpref_agree _ (by omega)]
    · simp only [h2, decide_eq_false (by decide : 2 ≠ 0), decide_eq_false (by decide : 2 ≠ 1),
        Bool.cond_false, decide_true, Bool.cond_true]
      rw [← hpref_agree _ (by omega)]
    · simp only [h3, decide_eq_false (by decide : 3 ≠ 0), decide_eq_false (by decide : 3 ≠ 1),
        decide_eq_false (by decide : 3 ≠ 2), Bool.cond_false]
      rw [← hpref_agree _ (by omega), ← hpref_agree _ (by omega)]
  have hN_eq : gs.length + s.1 = N := hwf.2.1
  have hgate_iff : ∀ (k : ℕ) (hk : k < gs.length),
      rawGateHolds v (gs.reverse[k]'(by omega)) ↔
      v ⟨s.1 + k, by omega⟩ =
        evalRawGate ((List.range N).map fun i => if hi : i < N then v ⟨i, hi⟩ else 0)
          (gs.reverse[k]'(by omega)) := by
    intro k hk
    set rg : RawGate := gs.reverse[k]'(by omega)
    have hgk : rg.2.1 = s.1 + k ∧
        (rg.1 = 0 ∨ (rg.1 = 1 ∧ rg.2.2.1 < rg.2.1 ∧ rg.2.2.2.1 < rg.2.1) ∨
         (rg.1 = 2 ∧ rg.2.2.1 < rg.2.1) ∨ (rg.1 = 3 ∧ rg.2.2.1 < rg.2.2.2.1 ∧ rg.2.2.2.1 < rg.2.1)) :=
      hwf.2.2 k hk
    have hrg_k : rg.2.1 = s.1 + k := hgk.1
    have hrg_lt : rg.2.1 < compiledN s := by omega
    have hfin_eq : (⟨rg.2.1, hrg_lt⟩ : Fin (compiledN s)) = ⟨s.1 + k, by omega⟩ := Fin.ext hrg_k
    have hv_get : ∀ j (hj : j < compiledN s),
        ((List.range N).map fun i => if hi : i < N then v ⟨i, hi⟩ else 0)[j]?.getD 0 = v ⟨j, hj⟩ := by
      intro j hj
      have hj' : j < N := hj
      rw [List.getElem?_map, List.getElem?_range hj', Option.map_some, Option.getD_some]
      simp [hj']
    unfold rawGateHolds evalRawGate
    rcases hgk.2 with h0 | ⟨h1, hi, hj⟩ | ⟨h2, hi⟩ | ⟨h3, hij, hj⟩
    · simp [hrg_lt, h0, hfin_eq]
    · have hiN : rg.2.2.1 < compiledN s := lt_trans hi hrg_lt
      have hjN : rg.2.2.2.1 < compiledN s := lt_trans hj hrg_lt
      rw [hv_get _ hiN, hv_get _ hjN]
      simp [hrg_lt, h1, hiN, hjN, hfin_eq]
    · have hiN : rg.2.2.1 < compiledN s := lt_trans hi hrg_lt
      rw [hv_get _ hiN]
      simp [hrg_lt, h2, hiN, sq, hfin_eq]
    · have hiN : rg.2.2.1 < compiledN s := lt_trans (lt_trans hij hj) hrg_lt
      have hjN : rg.2.2.2.1 < compiledN s := lt_trans hj hrg_lt
      rw [hv_get _ hiN, hv_get _ hjN]
      simp [hrg_lt, h3, hiN, hjN, hfin_eq]
  constructor
  · intro hholds
    have hnat : ∀ t : ℕ, (ht : t < N) → v ⟨t, ht⟩ = (evalRaw s n0)[t]?.getD 0 := by
      intro t
      induction t using Nat.strong_induction_on with
      | _ t ih =>
        intro ht
        by_cases htm : t < s.1
        · rw [show (evalRaw s n0)[t]?.getD 0 = n0[t]?.getD 0 from
            evalState_prefix s.1 (compileSys s).1 n0 hwf t htm]
          simp [n0, htm, ht]
        · set k := t - s.1
          have hk : k < gs.length := by omega
          have htk : s.1 + k = t := by omega
          have hmem : gs.reverse[k]'(by omega) ∈ gs := List.mem_reverse.mp (List.getElem_mem (by omega))
          have hh := (hgate_iff k hk).mp (hholds _ hmem)
          set rg : RawGate := gs.reverse[k]'(by omega)
          have hgk : rg.2.1 = s.1 + k ∧
              (rg.1 = 0 ∨ (rg.1 = 1 ∧ rg.2.2.1 < rg.2.1 ∧ rg.2.2.2.1 < rg.2.1) ∨
               (rg.1 = 2 ∧ rg.2.2.1 < rg.2.1) ∨ (rg.1 = 3 ∧ rg.2.2.1 < rg.2.2.2.1 ∧ rg.2.2.2.1 < rg.2.1)) :=
            hwf.2.2 k hk
          rw [show (⟨t, ht⟩ : Fin N) = ⟨s.1 + k, by omega⟩ from Fin.ext htk.symm, hh,
            show (evalRaw s n0)[t]?.getD 0 = (evalRaw s n0)[s.1 + k]?.getD 0 from by rw [htk],
            heval_step k hk]
          change evalRawGate ((List.range N).map fun i => if hi : i < N then v ⟨i, hi⟩ else 0) rg =
            evalRawGate (evalRaw s n0) rg
          unfold evalRawGate
          have hv_eq : ∀ j < s.1 + k,
              ((List.range N).map fun i => if hi : i < N then v ⟨i, hi⟩ else 0)[j]?.getD 0 =
              (evalRaw s n0)[j]?.getD 0 := by
            intro j hj
            rw [List.getElem?_map, List.getElem?_range (by omega)]
            simp only [Option.map_some, Option.getD_some, dif_pos (by omega : j < N)]
            exact ih j (by omega) (by omega)
          rcases hgk.2 with h0 | ⟨h1, hi, hj⟩ | ⟨h2, hi⟩ | ⟨h3, hij, hj⟩
          · simp only [h0, decide_true, Bool.cond_true]
          · simp only [h1, decide_eq_false (by decide : 1 ≠ 0), Bool.cond_false, decide_true, Bool.cond_true]
            rw [hv_eq _ (by omega), hv_eq _ (by omega)]
          · simp only [h2, decide_eq_false (by decide : 2 ≠ 0), decide_eq_false (by decide : 2 ≠ 1),
              Bool.cond_false, decide_true, Bool.cond_true]
            rw [hv_eq _ (by omega)]
          · simp only [h3, decide_eq_false (by decide : 3 ≠ 0), decide_eq_false (by decide : 3 ≠ 1),
              decide_eq_false (by decide : 3 ≠ 2), Bool.cond_false]
            rw [hv_eq _ (by omega), hv_eq _ (by omega)]
    exact fun k => hnat k.val k.isLt
  · intro hv_eq g hg
    obtain ⟨k, hk_rev, hget⟩ := List.mem_iff_getElem.mp (List.mem_reverse.mpr hg)
    have hk : k < gs.length := by omega
    rw [← hget, hgate_iff k hk, hv_eq ⟨s.1 + k, by omega⟩, heval_step k hk]
    set rg : RawGate := gs.reverse[k]'(by omega)
    have hgk : rg.2.1 = s.1 + k ∧
        (rg.1 = 0 ∨ (rg.1 = 1 ∧ rg.2.2.1 < rg.2.1 ∧ rg.2.2.2.1 < rg.2.1) ∨
         (rg.1 = 2 ∧ rg.2.2.1 < rg.2.1) ∨ (rg.1 = 3 ∧ rg.2.2.1 < rg.2.2.2.1 ∧ rg.2.2.2.1 < rg.2.1)) :=
      hwf.2.2 k hk
    unfold evalRawGate
    have hagree : ∀ j < N,
        ((List.range N).map fun i => if hi : i < N then v ⟨i, hi⟩ else 0)[j]?.getD 0 =
        (evalRaw s n0)[j]?.getD 0 := by
      intro j hj
      rw [List.getElem?_map, List.getElem?_range hj]
      simp only [Option.map_some, Option.getD_some, dif_pos hj]
      exact hv_eq ⟨j, hj⟩
    rcases hgk.2 with h0 | ⟨h1, hi, hj⟩ | ⟨h2, hi⟩ | ⟨h3, hij, hj⟩
    · simp only [h0, decide_true, Bool.cond_true]
    · simp only [h1, decide_eq_false (by decide : 1 ≠ 0), Bool.cond_false, decide_true, Bool.cond_true]
      rw [hagree _ (by omega), hagree _ (by omega)]
    · simp only [h2, decide_eq_false (by decide : 2 ≠ 0), decide_eq_false (by decide : 2 ≠ 1),
        Bool.cond_false, decide_true, Bool.cond_true]
      rw [hagree _ (by omega)]
    · simp only [h3, decide_eq_false (by decide : 3 ≠ 0), decide_eq_false (by decide : 3 ≠ 1),
        decide_eq_false (by decide : 3 ≠ 2), Bool.cond_false]
      rw [hagree _ (by omega), hagree _ (by omega)]

/-! ## Semantic correctness of `GGCode`, `FFCode`, `uCode`, `fTotal` with `QFE` -/

lemma listToPoly_TT : listToPoly TTCode = QFE.TT := by
  simp [TTCode, listToPoly, QFE.TT]; ring

lemma listToPoly_JJ (N : ℕ) : listToPoly (JJCode N) = QFE.JJ N := by
  unfold JJCode QFE.JJ
  rw [listToPoly_polyAdd, listToPoly_polyPow, listToPoly_TT, ddCode_eq]
  simp [listToPoly]

lemma listToPoly_GG (N : ℕ) : listToPoly (GGCode N) = QFE.GG N := by
  unfold GGCode QFE.GG
  rw [listToPoly_polyAdd, listToPoly_polyPow, listToPoly_TT, ddCode_eq]
  simp [listToPoly]

lemma listToPoly_FF (N i : ℕ) : listToPoly (FFCode N i) = QFE.FF N i := by
  unfold FFCode QFE.FF
  rw [listToPoly_polyAdd, listToPoly_polyMul, listToPoly_polyScale, listToPoly_polyPow,
    listToPoly_TT, listToPoly_JJ, natPow_eq]
  simp [listToPoly]

lemma GG_ne_zero (N : ℕ) : QFE.GG N ≠ 0 := by
  intro h
  have hlc := QFE.GG_lc N
  rw [h, Polynomial.leadingCoeff_zero] at hlc
  exact (by positivity : (0 : ℤ) < 17 ^ QFE.dd N).ne hlc

lemma FF_ne_zero (N i : ℕ) : QFE.FF N i ≠ 0 := by
  intro h
  have hlc := QFE.FF_lc N i
  rw [h, Polynomial.leadingCoeff_zero] at hlc
  exact (by positivity : (0 : ℤ) < 2 * 17 ^ (3 ^ i) * 17 ^ QFE.dd N).ne hlc

lemma frac_uCode (N : ℕ) (v : List ℤ) :
    frac (uCode N v) = QFE.io N (QFE.Un N (fun i => v[i.val]?.getD 0)) := by
  unfold uCode
  have hio_gU : QFE.io N (((QFE.gU N)⁻¹ : (QFE.BB N)ˣ) : QFE.BB N) = (QFE.psi (QFE.GG N))⁻¹ := by
    have hmul : (QFE.gU N : QFE.BB N) * (((QFE.gU N)⁻¹ : (QFE.BB N)ˣ) : QFE.BB N) = 1 :=
      Units.mul_inv (QFE.gU N)
    have h1 := congrArg (QFE.io N) hmul
    rw [map_mul, map_one, QFE.gU_val, QFE.iota_alg] at h1
    exact eq_inv_of_mul_eq_one_right h1
  have hio_fU : ∀ (i : Fin N) (e : ℤ),
      QFE.io N (((QFE.fU N i ^ e : (QFE.BB N)ˣ) : QFE.BB N)) = (QFE.psi (QFE.FF N i)) ^ e := by
    intro i e
    have h1 : QFE.io N (QFE.fU N i : QFE.BB N) = QFE.psi (QFE.FF N i) := by
      rw [QFE.fU_val, QFE.iota_alg]
    have hne : QFE.psi (QFE.FF N i) ≠ 0 :=
      fun h => FF_ne_zero N i (QFE.psi_inj (h.trans (map_zero _).symm))
    have hu : Units.map (QFE.io N).toMonoidHom (QFE.fU N i) = Units.mk0 (QFE.psi (QFE.FF N i)) hne := by
      ext; exact h1
    have hz : QFE.io N (((QFE.fU N i ^ e : (QFE.BB N)ˣ) : QFE.BB N)) =
        ((Units.map (QFE.io N).toMonoidHom (QFE.fU N i) ^ e : (RatFunc ℚ)ˣ) : RatFunc ℚ) := by
      rw [← map_zpow]; rfl
    rw [hz, hu]; simp
  have hUn : QFE.io N (QFE.Un N (fun i => v[i.val]?.getD 0)) =
      2 / QFE.psi (QFE.GG N) *
        ∏ i : Fin N, (QFE.psi (QFE.FF N i)) ^ (v[i.val]?.getD 0) := by
    rw [QFE.Un, QFE.vU_inv, Units.val_mul, map_mul, map_mul, map_ofNat, zpow_neg_one, hio_gU,
      show (((∏ i : Fin N, QFE.fU N i ^ (v[i.val]?.getD 0) : (QFE.BB N)ˣ) : QFE.BB N)) =
        ∏ i : Fin N, ((QFE.fU N i ^ (v[i.val]?.getD 0) : (QFE.BB N)ˣ) : QFE.BB N) from
        map_prod (Units.coeHom (QFE.BB N)) _ _,
      map_prod, div_eq_mul_inv, mul_assoc]
    congr 1
    congr 1
    refine Finset.prod_congr rfl fun i _ => hio_fU i (v[i.val]?.getD 0)
  rw [hUn]
  have hfold : ∀ (k : ℕ) (hk : k ≤ N),
      frac ((List.range k).foldl
        (fun acc i =>
          let e := v[i]?.getD 0
          let fpow := polyPow (FFCode N i) e.natAbs
          bif decide (0 ≤ e) then (polyMul acc.1 fpow, acc.2)
          else (acc.1, polyMul acc.2 fpow))
        ([2], GGCode N)) =
      2 / QFE.psi (QFE.GG N) *
        ∏ i ∈ Finset.univ.filter (fun i : Fin N => i.val < k),
          (QFE.psi (QFE.FF N i)) ^ (v[i.val]?.getD 0) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil, Nat.not_lt_zero, Finset.filter_false,
        Finset.prod_empty, mul_one, frac, val_eq_psi, listToPoly_GG]
      simp [listToPoly, map_ofNat]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      have hacc := ih (Nat.le_of_succ_le hk)
      let ik : Fin N := ⟨k, hk⟩
      have hfilt : Finset.univ.filter (fun i : Fin N => i.val < k + 1) =
          insert ik (Finset.univ.filter (fun i : Fin N => i.val < k)) := by
        ext i; simp [ik, Fin.ext_iff]; omega
      have hnotmem : ik ∉ Finset.univ.filter (fun i : Fin N => i.val < k) := by
        simp [ik]
      rw [hfilt, Finset.prod_insert hnotmem, mul_left_comm, ← hacc]
      have hf : QFE.psi (listToPoly (polyPow (FFCode N k) (v[k]?.getD 0).natAbs)) =
          (QFE.psi (QFE.FF N ik)) ^ (v[k]?.getD 0).natAbs := by
        rw [listToPoly_polyPow, listToPoly_FF N k, map_pow]
      dsimp only
      by_cases he : 0 ≤ v[k]?.getD 0
      · simp only [decide_eq_true he, Bool.cond_true, frac, val_eq_psi, listToPoly_polyMul, map_mul]
        rw [hf, ← zpow_natCast, Int.natAbs_of_nonneg he]
        ring
      · simp only [decide_eq_false he, Bool.cond_false, frac, val_eq_psi, listToPoly_polyMul, map_mul]
        rw [hf]
        have hneg : v[k]?.getD 0 = -((v[k]?.getD 0).natAbs : ℤ) := by
          have : v[k]?.getD 0 < 0 := not_le.mp he; omega
        conv_rhs => rw [hneg, zpow_neg, zpow_natCast]
        ring
  have hN := hfold N le_rfl
  have hall : Finset.univ.filter (fun i : Fin N => i.val < N) = Finset.univ := by
    ext i; simp [i.isLt]
  rwa [hall] at hN

lemma uCode_ne_zero (N : ℕ) (v : List ℤ) :
    listToPoly (uCode N v).1 ≠ 0 ∧ listToPoly (uCode N v).2 ≠ 0 := by
  unfold uCode
  have hfold : ∀ (k : ℕ) (hk : k ≤ N),
      let r := (List.range k).foldl
        (fun acc i =>
          let e := v[i]?.getD 0
          let fpow := polyPow (FFCode N i) e.natAbs
          bif decide (0 ≤ e) then (polyMul acc.1 fpow, acc.2)
          else (acc.1, polyMul acc.2 fpow))
        ([2], GGCode N)
      listToPoly r.1 ≠ 0 ∧ listToPoly r.2 ≠ 0 := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [List.range_zero, List.foldl_nil]
      refine ⟨?_, ?_⟩
      · intro h; have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h; simp [listToPoly] at this
      · rw [listToPoly_GG]; exact GG_ne_zero N
    | succ k ih =>
      intro hk
      dsimp only
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      obtain ⟨h1, h2⟩ := ih (Nat.le_of_succ_le hk)
      have hf : listToPoly (polyPow (FFCode N k) (v[k]?.getD 0).natAbs) ≠ 0 := by
        rw [listToPoly_polyPow, listToPoly_FF N k]
        exact pow_ne_zero _ (FF_ne_zero N k)
      by_cases he : 0 ≤ v[k]?.getD 0
      · simp only [decide_eq_true he, Bool.cond_true, listToPoly_polyMul]
        exact ⟨mul_ne_zero h1 hf, h2⟩
      · simp only [decide_eq_false he, Bool.cond_false, listToPoly_polyMul]
        exact ⟨h1, mul_ne_zero h2 hf⟩
  exact hfold N le_rfl

lemma frac_XofCode (u : List ℤ × List ℤ) (hu_num : listToPoly u.1 ≠ 0) (hu_den : listToPoly u.2 ≠ 0) :
    frac (XofCode u) = ((frac u - 1) ^ 2 * (frac u - 2) / frac u - 7) / 17 := by
  have h1 : listToPoly ([1] : List ℤ) ≠ 0 := by
    intro h; have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h; simp [listToPoly] at this
  have hden_sub1 : listToPoly (fracSub u ([1], [1])).2 ≠ 0 := by
    unfold fracSub; rw [listToPoly_polyMul]; exact mul_ne_zero hu_den h1
  have hden_sub2 : listToPoly (fracSub u ([2], [1])).2 ≠ 0 := by
    unfold fracSub; rw [listToPoly_polyMul]; exact mul_ne_zero hu_den h1
  have hden_div : listToPoly (fracDiv (fracMul (fracPow (fracSub u ([1], [1])) 2) (fracSub u ([2], [1]))) u).2 ≠ 0 := by
    unfold fracDiv fracMul fracPow
    rw [listToPoly_polyMul, listToPoly_polyMul, listToPoly_polyPow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hden_sub1) hden_sub2) hu_num
  unfold XofCode
  rw [frac_fracDiv, frac_fracSub _ _ hden_div h1, frac_fracDiv, frac_fracMul, frac_fracPow,
    frac_fracSub _ _ hu_den h1, frac_fracSub _ _ hu_den h1]
  have hf1 : frac ([1], [1]) = 1 := by simp [frac, val]
  have hf2 : frac ([2], [1]) = 2 := by simp [frac, val]
  have hf7 : frac ([7], [1]) = 7 := by simp [frac, val]
  have hf17 : frac ([17], [1]) = 17 := by simp [frac, val]
  rw [hf1, hf2, hf7, hf17]

lemma frac_YofCode (u : List ℤ × List ℤ) (hu_num : listToPoly u.1 ≠ 0) (hu_den : listToPoly u.2 ≠ 0) :
    frac (YofCode u) = ((frac u - 1) ^ 3 * (frac u - 2) ^ 2 / frac u - 14) / 17 := by
  have h1 : listToPoly ([1] : List ℤ) ≠ 0 := by
    intro h; have := congrArg (fun p : Polynomial ℤ => p.coeff 0) h; simp [listToPoly] at this
  have hden_sub1 : listToPoly (fracSub u ([1], [1])).2 ≠ 0 := by
    unfold fracSub; rw [listToPoly_polyMul]; exact mul_ne_zero hu_den h1
  have hden_sub2 : listToPoly (fracSub u ([2], [1])).2 ≠ 0 := by
    unfold fracSub; rw [listToPoly_polyMul]; exact mul_ne_zero hu_den h1
  have hden_div : listToPoly (fracDiv (fracMul (fracPow (fracSub u ([1], [1])) 3)
      (fracPow (fracSub u ([2], [1])) 2)) u).2 ≠ 0 := by
    unfold fracDiv fracMul fracPow
    rw [listToPoly_polyMul, listToPoly_polyMul, listToPoly_polyPow, listToPoly_polyPow]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero 3 hden_sub1) (pow_ne_zero 2 hden_sub2)) hu_num
  unfold YofCode
  rw [frac_fracDiv, frac_fracSub _ _ hden_div h1, frac_fracDiv, frac_fracMul, frac_fracPow,
    frac_fracPow, frac_fracSub _ _ hu_den h1, frac_fracSub _ _ hu_den h1]
  have hf1 : frac ([1], [1]) = 1 := by simp [frac, val]
  have hf2 : frac ([2], [1]) = 2 := by simp [frac, val]
  have hf14 : frac ([14], [1]) = 14 := by simp [frac, val]
  have hf17 : frac ([17], [1]) = 17 := by simp [frac, val]
  rw [hf1, hf2, hf14, hf17]

lemma pair_fTotal (s : Sys) (n : List ℤ) :
    pair (fTotal (s, n)) =
      (QFE.io (compiledN s) (QFE.Xn (compiledN s) (fun i => (evalRaw s n)[i.val]?.getD 0)),
       QFE.io (compiledN s) (QFE.Yn (compiledN s) (fun i => (evalRaw s n)[i.val]?.getD 0))) := by
  unfold pair fTotal
  set N := compiledN s
  set v := evalRaw s n
  set vn : Fin N → ℤ := fun i => v[i.val]?.getD 0
  obtain ⟨h1, h2⟩ := uCode_ne_zero N v
  have hu_ne : QFE.io N (QFE.Un N vn) ≠ 0 := by
    rw [← frac_uCode N v, frac]
    exact div_ne_zero (fun h => h1 ((val_eq_zero_iff _).mp h))
      (fun h => h2 ((val_eq_zero_iff _).mp h))
  have hx := congrArg (QFE.io N) (QFE.Un_x N vn)
  have hy := congrArg (QFE.io N) (QFE.Un_y N vn)
  simp only [map_mul, map_add, map_sub, map_pow, map_one, map_ofNat] at hx hy
  have hfr_u : frac (uCode N v) = QFE.io N (QFE.Un N vn) := frac_uCode N v
  change (frac (XofCode (uCode N v)), frac (YofCode (uCode N v))) = _
  rw [frac_XofCode _ h1 h2, frac_YofCode _ h1 h2, hfr_u]
  ext
  · field_simp [hu_ne]; linear_combination -hx
  · field_simp [hu_ne]; linear_combination -hy

end QuinticSolAlg
