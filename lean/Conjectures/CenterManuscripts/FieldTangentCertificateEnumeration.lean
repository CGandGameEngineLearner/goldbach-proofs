import Mathlib
import Conjectures.CenterManuscripts.IntegralFixedModelInverse

/- SPDX-License-Identifier: Apache-2.0 -/

/-!
Computable enumeration of projective curve coordinates with finite tangent-space
certificates over number fields.

Follows Section 2 of Taoyu Zhu, Hilbert Tenth Problem in Two Variables:
Number Fields and Finitely Generated Subrings (53bd725dcc).
Reuses verified Goldbach modules IntegralFixedModelInverse, FieldRationalOpenCover,
IntegralSplitExceptions, FieldAnisotropicMerge, FieldPowerCanonical, and
FieldSystemVerification.
-/

namespace TangentCertEnum

open MvPolynomial Computable RatCoverPoly FixedModelInverse
open FieldAnisotropicMergeAux (times scale timesC scaleC)
open FieldSysCommon (foldC mapC allC addA mulA isZeroA addAC mulAC isZeroAC scaleVecC)

abbrev A := SplitCert.A
abbrev P := SplitCert.P
abbrev T := FixedModelInverse.T

def dec {α : Type} [Primcodable α] [Inhabited α] (n : ℕ) : α :=
  (@Encodable.decode α (inferInstance : Primcodable α).toEncodable n).getD default

def enc {α : Type} [Primcodable α] (x : α) : ℕ :=
  @Encodable.encode α (inferInstance : Primcodable α).toEncodable x

def unp1 (n : ℕ) : ℕ := n.unpair.1
def unp2 (n : ℕ) : ℕ := n.unpair.2

def oneT : T := [([1], [])]
def varT (r : ℕ) : T := [([1], [r])]
def negT (f : T) : T := f.map (fun t => (t.1.map ((-1 : ℚ) * ·), t.2))
def subT (f g : T) : T := f ++ negT g

def mulT (f g : T) : T :=
  f.foldr (fun s acc => g.map (fun t => (mulA s.1 t.1, s.2 ++ t.2)) ++ acc) []

def allLt (m : ℕ) (f : T) : Bool :=
  f.all (fun t => t.2.all (fun i => decide (i < m)))

def degT (f : T) : ℕ :=
  f.foldr (fun t acc => max t.2.length acc) 0

def repNat (n x : ℕ) : List ℕ :=
  Nat.rec [] (fun _ acc => x :: acc) n

def homogT (j d : ℕ) (f : T) : T :=
  f.map (fun t => (t.1, t.2 ++ repNat (d - t.2.length) j))

def homogSelf (j : ℕ) (b : T) : T :=
  homogT j (degT b) b

def pderivMonoAux (r : ℕ) (xs : List ℕ) : List ℕ × List (List ℕ) :=
  xs.foldr (fun x p =>
    (x :: p.1, cond (decide (x = r)) [p.1] [] ++ p.2.map (x :: ·))) ([], [])

def pderivMono (r : ℕ) (xs : List ℕ) : List (List ℕ) :=
  (pderivMonoAux r xs).2

def pderivT (r : ℕ) (f : T) : T :=
  f.foldr (fun t acc => (pderivMono r t.2).map (fun l => (t.1, l)) ++ acc) []

def linDeriv (m offset : ℕ) (b : T) : T :=
  (List.range m).foldr (fun r acc => mulT (pderivT r b) (varT (offset + r)) ++ acc) []

def detGen (m i k : ℕ) : T :=
  subT
    (mulT (varT (3 * m))
      (subT
        (mulT (varT (m + i)) (varT (2 * m + k)))
        (mulT (varT (m + k)) (varT (2 * m + i)))))
    oneT

def countNat (xs : List ℕ) (i : ℕ) : ℕ :=
  xs.foldr (fun x acc => cond (decide (x = i)) (acc + 1) acc) 0

def expVec (m : ℕ) (xs : List ℕ) : List ℕ :=
  (List.range m).map (fun i => countNat xs i)

def sumCoeff (m : ℕ) (f : T) (e : List ℕ) : A :=
  f.foldr (fun s acc => cond (decide (expVec m s.2 = e)) (addA s.1 acc) acc) []

def isZeroT (l : A) (m : ℕ) (f : T) : Bool :=
  allLt m f && f.all (fun t => isZeroA l (sumCoeff m f (expVec m t.2)))

def dotT (xs ys : List T) : T :=
  (List.range xs.length).foldr (fun r acc => mulT (xs.getD r []) (ys.getD r []) ++ acc) []

def checkNull (l : A) (m : ℕ) (B : List T) (i k : ℕ) (ncCode : ℕ) : Bool :=
  let c1 := unp1 ncCode
  let c2 := unp2 ncCode
  let cs : List T := dec (unp1 c1)
  let ds : List T := dec (unp2 c1)
  let es : List T := dec (unp1 c2)
  let f : T := dec (unp2 c2)
  let poly :=
    dotT cs B ++
    dotT ds (B.map (linDeriv m m)) ++
    dotT es (B.map (linDeriv m (2 * m))) ++
    mulT f (detGen m i k)
  decide (cs.length = B.length) &&
  decide (ds.length = B.length) &&
  decide (es.length = B.length) &&
  isZeroT l (3 * m + 1) (subT poly oneT)

def checkChartRel (z_test : A × P → Bool) (l : A) (p : P) (zs : List P)
    (j : ℕ) (B : List T) (qs : List P) : Bool :=
  decide (qs.length = B.length) &&
  (List.range B.length).all (fun r =>
    let b := B.getD r []
    let q := qs.getD r []
    allLt zs.length b &&
    RatCoverCert.eqZ z_test l (substT zs (homogSelf j b)) (times p q))

def checkChartGrid (l : A) (m : ℕ) (B : List T) (ncCodes : List ℕ) : Bool :=
  (List.range m).all (fun i =>
    (List.range m).all (fun k =>
      checkNull l m B i k (ncCodes.getD (i * m + k) 0)))

def checkChart (z_test : A × P → Bool) (l : A) (p : P) (zs : List P)
    (j : ℕ) (ccCode : ℕ) : Bool :=
  let B : List T := dec (unp1 ccCode)
  let cRest := unp2 ccCode
  let qs : List P := dec (unp1 cRest)
  let ncCodes : List ℕ := dec (unp2 cRest)
  checkChartRel z_test l p zs j B qs &&
  checkChartGrid l zs.length B ncCodes

def checkFull (z_test : A × P → Bool) (inp : A × P) (idx : ℕ) : Bool :=
  let l := inp.1
  let p := inp.2
  let zs : List P := dec (unp1 idx)
  let rest := unp2 idx
  let invC : FixedModelInverse.Cert := dec (unp1 rest)
  let chartCodes : List ℕ := dec (unp2 rest)
  FixedModelInverse.checkCert z_test (l, p, zs) invC &&
  (List.range zs.length).all (fun j =>
    checkChart z_test l p zs j (chartCodes.getD j 0))

def runTest (z_test : A × P → Bool) (inp : A × P) (idx : ℕ) : Option (List P) :=
  cond (checkFull z_test inp idx) (some (dec (unp1 idx))) none

section Computability

private lemma condC {D R : Type} [Primcodable D] [Primcodable R]
    {b : D → Bool} {t f : D → R}
    (cb : Computable b) (ct : Computable t) (cf : Computable f) :
    Computable (fun d => cond (b d) (t d) (f d)) :=
  (Primrec.cond Primrec.fst (Primrec.fst.comp Primrec.snd)
    (Primrec.snd.comp Primrec.snd)).to_comp.comp (cb.pair (ct.pair cf))

private lemma andC {D : Type} [Primcodable D] {a b : D → Bool}
    (ca : Computable a) (cb : Computable b) : Computable (fun d => a d && b d) :=
  Primrec.and.to_comp.comp ca cb

private lemma eqNatC : Computable₂ (fun (a b : ℕ) => decide (a = b)) :=
  (PrimrecPred.decide (Primrec.eq (α := ℕ))).to_comp.to₂

private lemma ltNatC : Computable₂ (fun (a b : ℕ) => decide (a < b)) :=
  (PrimrecPred.decide Primrec.nat_lt).to_comp.to₂

private lemma eqZC {D : Type} [Primcodable D] {z : A × P → Bool} (cz : Computable z)
    {l : D → A} {p q : D → P} (cl : Computable l) (cp : Computable p) (cq : Computable q) :
    Computable (fun d => RatCoverCert.eqZ z (l d) (p d) (q d)) :=
  cz.comp (cl.pair (subPC.comp cp cq))

private lemma decC {α : Type} [Primcodable α] [Inhabited α] : Computable (dec (α := α)) :=
  (Primrec.option_getD_default.comp Primrec.decode).to_comp

private lemma unp1C : Computable unp1 := (Primrec.fst.comp Primrec.unpair).to_comp
private lemma unp2C : Computable unp2 := (Primrec.snd.comp Primrec.unpair).to_comp

lemma varTC : Computable varT :=
  list_cons.comp ((const ([1] : A)).pair (list_cons.comp Computable.id (const ([] : List ℕ))))
    (const ([] : T))

lemma negTC : Computable negT := by
  have cstep : Computable₂ (fun (_ : T) (t : A × List ℕ) => (t.1.map ((-1 : ℚ) * ·), t.2)) :=
    ((scaleVecC.comp (const (-1 : ℚ)) (fst.comp snd)).pair (snd.comp snd)).to₂
  exact mapC Computable.id cstep

lemma subTC : Computable₂ subT :=
  (list_append.comp fst (negTC.comp snd)).to₂

lemma mulTC : Computable₂ mulT := by
  let U := T × T
  have cinner : Computable₂ (fun (p : U × (A × List ℕ)) (t : A × List ℕ) =>
      (mulA p.2.1 t.1, p.2.2 ++ t.2)) :=
    ((mulAC.comp (fst.comp (snd.comp fst)) (fst.comp snd)).pair
      (list_append.comp (snd.comp (snd.comp fst)) (snd.comp snd))).to₂
  have cmap : Computable (fun p : U × (A × List ℕ) =>
      p.1.2.map (fun t => (mulA p.2.1 t.1, p.2.2 ++ t.2))) :=
    mapC (snd.comp fst) cinner
  have cstep : Computable₂ (fun (u : U) (p : (A × List ℕ) × T) =>
      u.2.map (fun t => (mulA p.1.1 t.1, p.1.2 ++ t.2)) ++ p.2) :=
    (list_append.comp (cmap.comp (fst.pair (fst.comp snd))) (snd.comp snd)).to₂
  exact (foldC fst (const ([] : T)) cstep).to₂

lemma allLtC : Computable₂ allLt := by
  let U := ℕ × T
  have cinner : Computable₂ (fun (p : U × (A × List ℕ)) (i : ℕ) => decide (i < p.1.1)) :=
    (ltNatC.comp snd (fst.comp (fst.comp fst))).to₂
  have cstep : Computable₂ (fun (u : U) (t : A × List ℕ) => t.2.all (fun i => decide (i < u.1))) :=
    (allC (snd.comp snd) cinner).to₂
  exact (allC snd cstep).to₂

lemma degTC : Computable degT := by
  have cstep : Computable₂ (fun (_ : T) (p : (A × List ℕ) × ℕ) => max p.1.2.length p.2) :=
    (RatCoverPoly.maxP.to_comp.comp
      (list_length.comp (snd.comp (fst.comp snd))) (snd.comp snd)).to₂
  exact foldC Computable.id (const (0 : ℕ)) cstep

lemma repNatC : Computable₂ repNat :=
  Computable.nat_rec fst (const ([] : List ℕ))
    (list_cons.comp (snd.comp fst) (snd.comp snd)).to₂

lemma homogTC : Computable (fun q : (ℕ × ℕ) × T => homogT q.1.1 q.1.2 q.2) := by
  let U := (ℕ × ℕ) × T
  have cstep : Computable₂ (fun (u : U) (t : A × List ℕ) =>
      (t.1, t.2 ++ repNat (u.1.2 - t.2.length) u.1.1)) :=
    ((fst.comp snd).pair
      (list_append.comp (snd.comp snd)
        (repNatC.comp
          (Primrec.nat_sub.to_comp.comp (snd.comp (fst.comp fst))
            (list_length.comp (snd.comp snd)))
          (fst.comp (fst.comp fst))))).to₂
  exact mapC snd cstep

lemma homogSelfC : Computable₂ homogSelf :=
  (homogTC.comp ((fst.pair (degTC.comp snd)).pair snd)).to₂

lemma pderivMonoC : Computable₂ pderivMono := by
  let U := ℕ × List ℕ
  let S := List ℕ × List (List ℕ)
  have cconsMap : Computable₂ (fun (x : ℕ) (ls : List (List ℕ)) => ls.map (x :: ·)) :=
    (mapC snd (list_cons.comp (fst.comp fst) snd).to₂).to₂
  have cstep : Computable₂ (fun (u : U) (xp : ℕ × S) =>
      (xp.1 :: xp.2.1,
        cond (decide (xp.1 = u.1)) [xp.2.1] [] ++ xp.2.2.map (xp.1 :: ·))) := by
    have cx : Computable (fun q : U × (ℕ × S) => q.2.1) := fst.comp snd
    have cp1 : Computable (fun q : U × (ℕ × S) => q.2.2.1) := fst.comp (snd.comp snd)
    have cp2 : Computable (fun q : U × (ℕ × S) => q.2.2.2) := snd.comp (snd.comp snd)
    have cr : Computable (fun q : U × (ℕ × S) => q.1.1) := fst.comp fst
    have c1 := list_cons.comp cx cp1
    have ccond := condC (eqNatC.comp cx cr)
      (list_cons.comp cp1 (const ([] : List (List ℕ))))
      (const ([] : List (List ℕ)))
    have c2 := list_append.comp ccond (cconsMap.comp cx cp2)
    exact (c1.pair c2).to₂
  have caux : Computable₂ pderivMonoAux :=
    (foldC snd (const (([] : List ℕ), ([] : List (List ℕ)))) cstep).to₂
  exact (snd.comp caux).to₂

lemma pderivTC : Computable₂ pderivT := by
  let U := ℕ × T
  have cpairMap : Computable₂ (fun (c : A) (ls : List (List ℕ)) => ls.map (fun l => (c, l))) :=
    (mapC snd ((fst.comp fst).pair snd).to₂).to₂
  have cstep : Computable₂ (fun (u : U) (ta : (A × List ℕ) × T) =>
      (pderivMono u.1 ta.1.2).map (fun l => (ta.1.1, l)) ++ ta.2) :=
    (list_append.comp
      (cpairMap.comp (fst.comp (fst.comp snd))
        (pderivMonoC.comp (fst.comp fst) (snd.comp (fst.comp snd))))
      (snd.comp snd)).to₂
  exact (foldC snd (const ([] : T)) cstep).to₂

set_option maxHeartbeats 800000 in
lemma linDerivC : Computable (fun q : (ℕ × ℕ) × T => linDeriv q.1.1 q.1.2 q.2) := by
  dsimp only [linDeriv]
  let U := (ℕ × ℕ) × T
  let Q := U × (ℕ × T)
  have cr : Computable (fun q : Q => q.2.1) := fst.comp snd
  have cacc : Computable (fun q : Q => q.2.2) := snd.comp snd
  have coff : Computable (fun q : Q => q.1.1.2) := snd.comp (fst.comp fst)
  have cb : Computable (fun q : Q => q.1.2) := snd.comp fst
  have cpd : Computable (fun q : Q => pderivT q.2.1 q.1.2) := pderivTC.comp cr cb
  have cvar : Computable (fun q : Q => varT (q.1.1.2 + q.2.1)) :=
    varTC.comp (Primrec.nat_add.to_comp.comp coff cr)
  have cstep : Computable₂ (fun (u : U) (ra : ℕ × T) =>
      mulT (pderivT ra.1 u.2) (varT (u.1.2 + ra.1)) ++ ra.2) :=
    (list_append.comp (mulTC.comp cpd cvar) cacc).to₂
  have crange : Computable (fun u : U => List.range u.1.1) :=
    Primrec.list_range.to_comp.comp (fst.comp fst)
  exact foldC crange (const ([] : T)) cstep

lemma detGenC : Computable (fun q : ℕ × ℕ × ℕ => detGen q.1 q.2.1 q.2.2) := by
  dsimp only [detGen]
  let U := ℕ × ℕ × ℕ
  have cm : Computable (fun u : U => u.1) := fst
  have ci : Computable (fun u : U => u.2.1) := fst.comp snd
  have ck : Computable (fun u : U => u.2.2) := snd.comp snd
  have c3m := varTC.comp (Primrec.nat_mul.to_comp.comp (const 3) cm)
  have cmi := varTC.comp (Primrec.nat_add.to_comp.comp cm ci)
  have cmk := varTC.comp (Primrec.nat_add.to_comp.comp cm ck)
  have c2m := Primrec.nat_mul.to_comp.comp (const 2) cm
  have c2mk := varTC.comp (Primrec.nat_add.to_comp.comp c2m ck)
  have c2mi := varTC.comp (Primrec.nat_add.to_comp.comp c2m ci)
  exact subTC.comp
    (mulTC.comp c3m (subTC.comp (mulTC.comp cmi c2mk) (mulTC.comp cmk c2mi)))
    (const oneT)

lemma countNatC : Computable₂ countNat := by
  let U := List ℕ × ℕ
  have cstep : Computable₂ (fun (u : U) (xa : ℕ × ℕ) =>
      cond (decide (xa.1 = u.2)) (xa.2 + 1) xa.2) :=
    (condC (eqNatC.comp (fst.comp snd) (snd.comp fst))
      (Primrec.succ.to_comp.comp (snd.comp snd))
      (snd.comp snd)).to₂
  exact (foldC fst (const (0 : ℕ)) cstep).to₂

lemma expVecC : Computable₂ expVec :=
  (mapC (Primrec.list_range.to_comp.comp fst)
    (countNatC.comp (snd.comp fst) snd).to₂).to₂

lemma sumCoeffC : Computable (fun q : ℕ × T × List ℕ => sumCoeff q.1 q.2.1 q.2.2) := by
  dsimp only [sumCoeff]
  let U := ℕ × T × List ℕ
  have heqList : Computable₂ (fun (a b : List ℕ) => decide (a = b)) :=
    (PrimrecPred.decide (Primrec.eq (α := List ℕ))).to_comp.to₂
  have cstep : Computable₂ (fun (u : U) (sa : (A × List ℕ) × A) =>
      cond (decide (expVec u.1 sa.1.2 = u.2.2)) (addA sa.1.1 sa.2) sa.2) :=
    (condC
      (heqList.comp (expVecC.comp (fst.comp fst) (snd.comp (fst.comp snd)))
        (snd.comp (snd.comp fst)))
      (addAC.comp (fst.comp (fst.comp snd)) (snd.comp snd))
      (snd.comp snd)).to₂
  exact foldC (fst.comp snd) (const ([] : A)) cstep

lemma isZeroTC : Computable (fun q : A × ℕ × T => isZeroT q.1 q.2.1 q.2.2) := by
  dsimp only [isZeroT]
  let U := A × ℕ × T
  have cl : Computable (fun u : U => u.1) := fst
  have cm : Computable (fun u : U => u.2.1) := fst.comp snd
  have cf : Computable (fun u : U => u.2.2) := snd.comp snd
  have cstep : Computable₂ (fun (u : U) (t : A × List ℕ) =>
      isZeroA u.1 (sumCoeff u.2.1 u.2.2 (expVec u.2.1 t.2))) :=
    (isZeroAC.comp (cl.comp fst)
      (sumCoeffC.comp ((cm.comp fst).pair ((cf.comp fst).pair
        (expVecC.comp (cm.comp fst) (snd.comp snd)))))).to₂
  exact andC (allLtC.comp cm cf) (allC cf cstep)

lemma dotTC : Computable₂ dotT := by
  let U := List T × List T
  have cstep : Computable₂ (fun (u : U) (ra : ℕ × T) =>
      mulT (u.1.getD ra.1 []) (u.2.getD ra.1 []) ++ ra.2) :=
    (list_append.comp
      (mulTC.comp
        ((Primrec.list_getD ([] : T)).to_comp.comp (fst.comp fst) (fst.comp snd))
        ((Primrec.list_getD ([] : T)).to_comp.comp (snd.comp fst) (fst.comp snd)))
      (snd.comp snd)).to₂
  exact (foldC (Primrec.list_range.to_comp.comp (list_length.comp fst)) (const ([] : T)) cstep).to₂

set_option maxHeartbeats 800000 in
lemma checkNullC :
    Computable (fun q : (A × ℕ × List T) × (ℕ × ℕ × ℕ) =>
      checkNull q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2) := by
  dsimp only [checkNull]
  let D := (A × ℕ × List T) × (ℕ × ℕ × ℕ)
  have cl : Computable (fun d : D => d.1.1) := fst.comp fst
  have cm : Computable (fun d : D => d.1.2.1) := fst.comp (snd.comp fst)
  have cB : Computable (fun d : D => d.1.2.2) := snd.comp (snd.comp fst)
  have ci : Computable (fun d : D => d.2.1) := fst.comp snd
  have ck : Computable (fun d : D => d.2.2.1) := fst.comp (snd.comp snd)
  have cnc : Computable (fun d : D => d.2.2.2) := snd.comp (snd.comp snd)
  have cc1 : Computable (fun d : D => unp1 d.2.2.2) := unp1C.comp cnc
  have cc2 : Computable (fun d : D => unp2 d.2.2.2) := unp2C.comp cnc
  have ccs : Computable (fun d : D => (dec (unp1 (unp1 d.2.2.2)) : List T)) :=
    decC.comp (unp1C.comp cc1)
  have cds : Computable (fun d : D => (dec (unp2 (unp1 d.2.2.2)) : List T)) :=
    decC.comp (unp2C.comp cc1)
  have ces : Computable (fun d : D => (dec (unp1 (unp2 d.2.2.2)) : List T)) :=
    decC.comp (unp1C.comp cc2)
  have cf : Computable (fun d : D => (dec (unp2 (unp2 d.2.2.2)) : T)) :=
    decC.comp (unp2C.comp cc2)
  have cBm : Computable (fun d : D => d.1.2.2.map (linDeriv d.1.2.1 d.1.2.1)) :=
    mapC cB (linDerivC.comp (((cm.comp fst).pair (cm.comp fst)).pair snd)).to₂
  have cB2m : Computable (fun d : D => d.1.2.2.map (linDeriv d.1.2.1 (2 * d.1.2.1))) :=
    mapC cB (linDerivC.comp (((cm.comp fst).pair
      (Primrec.nat_mul.to_comp.comp (const 2) (cm.comp fst))).pair snd)).to₂
  have cpoly :=
    list_append.comp
      (list_append.comp
        (list_append.comp (dotTC.comp ccs cB) (dotTC.comp cds cBm))
        (dotTC.comp ces cB2m))
      (mulTC.comp cf (detGenC.comp (cm.pair (ci.pair ck))))
  have c3m1 := Primrec.nat_add.to_comp.comp (Primrec.nat_mul.to_comp.comp (const 3) cm) (const 1)
  have c1 := eqNatC.comp (list_length.comp ccs) (list_length.comp cB)
  have c2 := eqNatC.comp (list_length.comp cds) (list_length.comp cB)
  have c3 := eqNatC.comp (list_length.comp ces) (list_length.comp cB)
  have c4 := isZeroTC.comp (cl.pair (c3m1.pair (subTC.comp cpoly (const oneT))))
  exact andC (andC (andC c1 c2) c3) c4

set_option maxHeartbeats 800000 in
lemma checkChartRelC {z_test : A × P → Bool} (cz : Computable z_test) :
    Computable (fun q : (A × P × List P) × (ℕ × List T × List P) =>
      checkChartRel z_test q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2.1 q.2.2.2) := by
  dsimp only [checkChartRel]
  let D := (A × P × List P) × (ℕ × List T × List P)
  have cl : Computable (fun d : D => d.1.1) := fst.comp fst
  have cp : Computable (fun d : D => d.1.2.1) := fst.comp (snd.comp fst)
  have czs : Computable (fun d : D => d.1.2.2) := snd.comp (snd.comp fst)
  have cj : Computable (fun d : D => d.2.1) := fst.comp snd
  have cB : Computable (fun d : D => d.2.2.1) := fst.comp (snd.comp snd)
  have cqs : Computable (fun d : D => d.2.2.2) := snd.comp (snd.comp snd)
  have cm : Computable (fun d : D => d.1.2.2.length) := list_length.comp czs
  have c1 := eqNatC.comp (list_length.comp cqs) (list_length.comp cB)
  have cstep : Computable₂ (fun (d : D) (r : ℕ) =>
      let b := d.2.2.1.getD r []
      let q := d.2.2.2.getD r []
      allLt d.1.2.2.length b &&
      RatCoverCert.eqZ z_test d.1.1 (substT d.1.2.2 (homogSelf d.2.1 b)) (times d.1.2.1 q)) := by
    have cb : Computable (fun x : D × ℕ => x.1.2.2.1.getD x.2 []) :=
      (Primrec.list_getD ([] : T)).to_comp.comp (cB.comp fst) snd
    have cq : Computable (fun x : D × ℕ => x.1.2.2.2.getD x.2 []) :=
      (Primrec.list_getD ([] : P)).to_comp.comp (cqs.comp fst) snd
    have chom : Computable (fun x : D × ℕ => homogSelf x.1.2.1 (x.1.2.2.1.getD x.2 [])) :=
      homogSelfC.comp (cj.comp fst) cb
    exact (andC
      (allLtC.comp (cm.comp fst) cb)
      (eqZC cz (cl.comp fst)
        (substTC.comp (czs.comp fst) chom)
        (timesC.comp (cp.comp fst) cq))).to₂
  have c2 := allC (Primrec.list_range.to_comp.comp (list_length.comp cB)) cstep
  exact andC c1 c2

set_option maxHeartbeats 800000 in
lemma checkChartGridC :
    Computable (fun q : (A × ℕ) × (List T × List ℕ) =>
      checkChartGrid q.1.1 q.1.2 q.2.1 q.2.2) := by
  dsimp only [checkChartGrid]
  let D := (A × ℕ) × (List T × List ℕ)
  have cl : Computable (fun d : D => d.1.1) := fst.comp fst
  have cm : Computable (fun d : D => d.1.2) := snd.comp fst
  have cB : Computable (fun d : D => d.2.1) := fst.comp snd
  have cncs : Computable (fun d : D => d.2.2) := snd.comp snd
  have cinner : Computable₂ (fun (di : D × ℕ) (k : ℕ) =>
      checkNull di.1.1.1 di.1.1.2 di.1.2.1 di.2 k (di.1.2.2.getD (di.2 * di.1.1.2 + k) 0)) := by
    have cd : Computable (fun x : (D × ℕ) × ℕ => x.1.1) := fst.comp fst
    have ci : Computable (fun x : (D × ℕ) × ℕ => x.1.2) := snd.comp fst
    have ck : Computable (fun x : (D × ℕ) × ℕ => x.2) := snd
    have cidx := Primrec.nat_add.to_comp.comp
      (Primrec.nat_mul.to_comp.comp ci (cm.comp cd)) ck
    have cnc := (Primrec.list_getD (0 : ℕ)).to_comp.comp (cncs.comp cd) cidx
    exact (checkNullC.comp
      (((cl.comp cd).pair ((cm.comp cd).pair (cB.comp cd))).pair
        (ci.pair (ck.pair cnc)))).to₂
  have couter : Computable₂ (fun (d : D) (i : ℕ) =>
      (List.range d.1.2).all (fun k =>
        checkNull d.1.1 d.1.2 d.2.1 i k (d.2.2.getD (i * d.1.2 + k) 0))) :=
    (allC (Primrec.list_range.to_comp.comp (cm.comp fst)) cinner).to₂
  exact allC (Primrec.list_range.to_comp.comp cm) couter

lemma checkChartC {z_test : A × P → Bool} (cz : Computable z_test) :
    Computable (fun q : (A × P × List P) × (ℕ × ℕ) =>
      checkChart z_test q.1.1 q.1.2.1 q.1.2.2 q.2.1 q.2.2) := by
  dsimp only [checkChart]
  let D := (A × P × List P) × (ℕ × ℕ)
  have cl : Computable (fun d : D => d.1.1) := fst.comp fst
  have czs : Computable (fun d : D => d.1.2.2) := snd.comp (snd.comp fst)
  have cj : Computable (fun d : D => d.2.1) := fst.comp snd
  have ccc : Computable (fun d : D => d.2.2) := snd.comp snd
  have cB : Computable (fun d : D => (dec (unp1 d.2.2) : List T)) := decC.comp (unp1C.comp ccc)
  have cRest : Computable (fun d : D => unp2 d.2.2) := unp2C.comp ccc
  have cqs : Computable (fun d : D => (dec (unp1 (unp2 d.2.2)) : List P)) :=
    decC.comp (unp1C.comp cRest)
  have cncs : Computable (fun d : D => (dec (unp2 (unp2 d.2.2)) : List ℕ)) :=
    decC.comp (unp2C.comp cRest)
  have c1 := (checkChartRelC cz).comp (fst.pair (cj.pair (cB.pair cqs)))
  have c2 := checkChartGridC.comp ((cl.pair (list_length.comp czs)).pair (cB.pair cncs))
  exact andC c1 c2

set_option maxHeartbeats 800000 in
lemma checkFullC {z_test : A × P → Bool} (cz : Computable z_test) :
    Computable₂ (checkFull z_test) := by
  let D := (A × P) × ℕ
  have h : Computable (fun d : D => checkFull z_test d.1 d.2) := by
    dsimp only [checkFull]
    have cl : Computable (fun d : D => d.1.1) := fst.comp fst
    have cp : Computable (fun d : D => d.1.2) := snd.comp fst
    have cidx : Computable (fun d : D => d.2) := snd
    have czs : Computable (fun d : D => (dec (unp1 d.2) : List P)) := decC.comp (unp1C.comp cidx)
    have crest : Computable (fun d : D => unp2 d.2) := unp2C.comp cidx
    have cinv : Computable (fun d : D => (dec (unp1 (unp2 d.2)) : FixedModelInverse.Cert)) :=
      decC.comp (unp1C.comp crest)
    have ccharts : Computable (fun d : D => (dec (unp2 (unp2 d.2)) : List ℕ)) :=
      decC.comp (unp2C.comp crest)
    have c1 : Computable (fun d : D =>
        FixedModelInverse.checkCert z_test (d.1.1, d.1.2, (dec (unp1 d.2) : List P))
          (dec (unp1 (unp2 d.2)) : FixedModelInverse.Cert)) :=
      (FixedModelInverse.checkCertC cz).comp (cl.pair (cp.pair czs)) cinv
    have cstep : Computable₂ (fun (d : D) (j : ℕ) =>
        checkChart z_test d.1.1 d.1.2 (dec (unp1 d.2)) j
          ((dec (unp2 (unp2 d.2)) : List ℕ).getD j 0)) :=
      ((checkChartC cz).comp
        (((cl.comp fst).pair ((cp.comp fst).pair (czs.comp fst))).pair
          (snd.pair ((Primrec.list_getD (0 : ℕ)).to_comp.comp
            (ccharts.comp fst) snd)))).to₂
    have c2 := allC (Primrec.list_range.to_comp.comp (list_length.comp czs)) cstep
    exact andC c1 c2
  exact h.to₂

lemma runTestC {z_test : A × P → Bool} (cz : Computable z_test) :
    Computable₂ (runTest z_test) := by
  have csome : Computable (fun p : (A × P) × ℕ => some (dec (unp1 p.2) : List P)) :=
    Primrec.option_some.to_comp.comp (decC.comp (unp1C.comp snd))
  exact (condC (checkFullC cz) csome (const (none : Option (List P)))).to₂

end Computability

section Algebra

noncomputable section

private lemma dec_enc {α : Type} [Primcodable α] [Inhabited α] (x : α) :
    dec (enc x) = x := by
  simp [dec, enc]

private lemma unp1_pair (a b : ℕ) : unp1 (Nat.pair a b) = a := by
  simp [unp1, Nat.unpair_pair]

private lemma unp2_pair (a b : ℕ) : unp2 (Nat.pair a b) = b := by
  simp [unp2, Nat.unpair_pair]

private lemma getD_ofFn {α : Type} {n : ℕ} (f : Fin n → α) (d : α) (i : ℕ) (hi : i < n) :
    (List.ofFn f).getD i d = f ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem _ _ (by simp [hi]), List.getElem_ofFn]

private lemma list_mul_sum {R : Type} [Semiring R] (c : R) (l : List R) :
    c * l.sum = (l.map (c * ·)).sum := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [mul_add, ih]

private lemma list_prod_flatMap {α M : Type} [Monoid M] (l : List α) (f : α → List M) :
    (l.flatMap f).prod = (l.map (fun x => (f x).prod)).prod := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [List.flatMap_cons, List.prod_append, ih]

def varEval {K : Type} [Field K] (m : ℕ) (i : ℕ) : MvPolynomial (Fin m) K :=
  if h : i < m then X ⟨i, h⟩ else 0

def monoEval {K : Type} [Field K] (m : ℕ) (xs : List ℕ) : MvPolynomial (Fin m) K :=
  (xs.map (varEval m)).prod

def evalT {K : Type} [Field K] [NumberField K] (a : K) (m : ℕ) (f : T) :
    MvPolynomial (Fin m) K :=
  (f.map (fun t => C (SplitCert.val a t.1) * monoEval m t.2)).sum

lemma allLt_iff (m : ℕ) (f : T) :
    allLt m f = true ↔ ∀ t ∈ f, ∀ i ∈ t.2, i < m := by
  simp [allLt, List.all_eq_true]

lemma repNat_eq_replicate (n x : ℕ) : repNat n x = List.replicate n x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change x :: repNat n x = List.replicate (n + 1) x
    rw [ih, List.replicate_succ]

lemma le_degT {f : T} {t : A × List ℕ} (ht : t ∈ f) : t.2.length ≤ degT f := by
  induction f with
  | nil => cases ht
  | cons x xs ih =>
    simp only [degT, List.foldr_cons]
    rcases List.mem_cons.mp ht with rfl | hmem
    · exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

lemma evalT_nil {K : Type} [Field K] [NumberField K] (a : K) (m : ℕ) :
    evalT a m [] = 0 := rfl

lemma evalT_append {K : Type} [Field K] [NumberField K] (a : K) (m : ℕ) (f g : T) :
    evalT a m (f ++ g) = evalT a m f + evalT a m g := by
  simp [evalT, List.map_append, List.sum_append]

lemma evalT_oneT {K : Type} [Field K] [NumberField K] (a : K) (m : ℕ) :
    evalT a m oneT = 1 := by
  simp [evalT, oneT, monoEval, SplitCert.val, SplitCert.pol, List.zipIdx]

lemma evalT_varT {K : Type} [Field K] [NumberField K] (a : K) {m r : ℕ} (hr : r < m) :
    evalT a m (varT r) = X ⟨r, hr⟩ := by
  simp [evalT, varT, monoEval, varEval, hr, SplitCert.val, SplitCert.pol, List.zipIdx]

lemma val_negA {K : Type} [Field K] [NumberField K] (a : K) (v : A) :
    SplitCert.val a (v.map ((-1 : ℚ) * ·)) = - SplitCert.val a v := by
  change Polynomial.aeval a (FieldSysCommon.pol (v.map ((-1 : ℚ) * ·))) =
    - Polynomial.aeval a (FieldSysCommon.pol v)
  rw [FieldSysCommon.pol_scale, map_mul, Polynomial.aeval_C]
  simp

lemma evalT_negT {K : Type} [Field K] [NumberField K] (a : K) (m : ℕ) (f : T) :
    evalT a m (negT f) = - evalT a m f := by
  induction f with
  | nil => simp [negT, evalT]
  | cons t f ih =>
    change C (SplitCert.val a (t.1.map ((-1 : ℚ) * ·))) * monoEval m t.2 + evalT a m (negT f) =
      -(C (SplitCert.val a t.1) * monoEval m t.2 + evalT a m f)
    rw [val_negA, ih, map_neg]
    ring

lemma evalT_subT {K : Type} [Field K] [NumberField K] (a : K) (m : ℕ) (f g : T) :
    evalT a m (subT f g) = evalT a m f - evalT a m g := by
  rw [subT, evalT_append, evalT_negT, sub_eq_add_neg]

lemma monoEval_append {K : Type} [Field K] (m : ℕ) (xs ys : List ℕ) :
    monoEval (K := K) m (xs ++ ys) = monoEval m xs * monoEval m ys := by
  simp [monoEval, List.map_append, List.prod_append]

lemma evalT_mulT {K : Type} [Field K] [NumberField K] (a : K) (m : ℕ) (f g : T) :
    evalT a m (mulT f g) = evalT a m f * evalT a m g := by
  induction f with
  | nil => simp [mulT, evalT]
  | cons s f ih =>
    change evalT a m (g.map (fun t => (mulA s.1 t.1, s.2 ++ t.2)) ++ mulT f g) = _
    rw [evalT_append, ih]
    have hterm : evalT a m (g.map (fun t => (mulA s.1 t.1, s.2 ++ t.2))) =
        (C (SplitCert.val a s.1) * monoEval m s.2) * evalT a m g := by
      rw [evalT, evalT, list_mul_sum, List.map_map, List.map_map]
      congr 1
      apply List.map_congr_left
      intro t _
      simp only [Function.comp_apply, monoEval_append]
      have hmul : SplitCert.val a (mulA s.1 t.1) = SplitCert.val a s.1 * SplitCert.val a t.1 :=
        FieldSysCommon.val_mulA a s.1 t.1
      rw [hmul, map_mul]
      ring
    rw [hterm]
    simp only [evalT, List.map_cons, List.sum_cons, add_mul]

lemma evalT_dotT {K : Type} [Field K] [NumberField K] (a : K) (m : ℕ) (xs ys : List T) :
    evalT a m (dotT xs ys) =
      ((List.range xs.length).map (fun r =>
        evalT a m (xs.getD r []) * evalT a m (ys.getD r []))).sum := by
  unfold dotT
  generalize List.range xs.length = rs
  induction rs with
  | nil => simp [evalT]
  | cons r rs ih =>
    simp only [List.foldr_cons, List.map_cons, List.sum_cons, evalT_append, evalT_mulT, ih]

lemma allLt_append {m : ℕ} {f g : T} (hf : allLt m f = true) (hg : allLt m g = true) :
    allLt m (f ++ g) = true := by
  rw [allLt_iff] at hf hg ⊢
  intro t ht
  rcases List.mem_append.mp ht with h | h
  · exact hf t h
  · exact hg t h

lemma allLt_oneT (m : ℕ) : allLt m oneT = true := by
  simp [allLt, oneT]

lemma allLt_varT {m r : ℕ} (hr : r < m) : allLt m (varT r) = true := by
  simp [allLt, varT, hr]

lemma allLt_negT {m : ℕ} {f : T} (hf : allLt m f = true) : allLt m (negT f) = true := by
  rw [allLt_iff] at hf ⊢
  intro t ht
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
  exact hf s hs

lemma allLt_subT {m : ℕ} {f g : T} (hf : allLt m f = true) (hg : allLt m g = true) :
    allLt m (subT f g) = true :=
  allLt_append hf (allLt_negT hg)

lemma allLt_mulT {m : ℕ} {f g : T} (hf : allLt m f = true) (hg : allLt m g = true) :
    allLt m (mulT f g) = true := by
  induction f with
  | nil => simp [mulT, allLt]
  | cons s f ih =>
    have hs : ∀ i ∈ s.2, i < m := (allLt_iff m _).mp hf s (List.mem_cons_self ..)
    have hf' : allLt m f = true :=
      (allLt_iff m _).mpr fun t ht => (allLt_iff m _).mp hf t (List.mem_cons_of_mem _ ht)
    apply allLt_append _ (ih hf')
    rw [allLt_iff]
    intro t ht
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp ht
    intro i hi
    rcases List.mem_append.mp hi with h1 | h2
    · exact hs i h1
    · exact (allLt_iff m _).mp hg u hu i h2

lemma allLt_mono {m n : ℕ} (hmn : m ≤ n) {f : T} (hf : allLt m f = true) :
    allLt n f = true := by
  rw [allLt_iff] at hf ⊢
  intro t ht i hi
  exact lt_of_lt_of_le (hf t ht i hi) hmn

lemma pderivMonoAux_fst (r : ℕ) (xs : List ℕ) : (pderivMonoAux r xs).1 = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change x :: (pderivMonoAux r xs).1 = x :: xs
    rw [ih]

lemma pderivMono_cons (r x : ℕ) (xs : List ℕ) :
    pderivMono r (x :: xs) =
      cond (decide (x = r)) [xs] [] ++ (pderivMono r xs).map (x :: ·) := by
  change (pderivMonoAux r (x :: xs)).2 = _
  simp only [pderivMonoAux, List.foldr_cons]
  rw [show (xs.foldr (fun x p => (x :: p.1,
    cond (decide (x = r)) [p.1] [] ++ p.2.map (x :: ·))) ([], [])).1 = xs from
    pderivMonoAux_fst r xs]
  rfl

lemma pderivMono_mem_subset (r : ℕ) (xs : List ℕ) {l : List ℕ} (hl : l ∈ pderivMono r xs)
    {k : ℕ} (hk : k ∈ l) : k ∈ xs := by
  induction xs generalizing l with
  | nil => simp [pderivMono, pderivMonoAux] at hl
  | cons x xs ih =>
    rw [pderivMono_cons] at hl
    rcases List.mem_append.mp hl with h1 | h2
    · by_cases hxr : x = r
      · simp [hxr] at h1
        rw [h1] at hk
        exact List.mem_cons_of_mem _ hk
      · simp [hxr] at h1
    · obtain ⟨l', hl', rfl⟩ := List.mem_map.mp h2
      rcases List.mem_cons.mp hk with rfl | hk'
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (ih hl' hk')

lemma allLt_pderivT {m r : ℕ} {f : T} (hf : allLt m f = true) :
    allLt m (pderivT r f) = true := by
  induction f with
  | nil => simp [pderivT, allLt]
  | cons t f ih =>
    have ht : ∀ i ∈ t.2, i < m := (allLt_iff m _).mp hf t (List.mem_cons_self ..)
    have hf' : allLt m f = true :=
      (allLt_iff m _).mpr fun s hs => (allLt_iff m _).mp hf s (List.mem_cons_of_mem _ hs)
    apply allLt_append _ (ih hf')
    rw [allLt_iff]
    intro u hu
    obtain ⟨l, hl, rfl⟩ := List.mem_map.mp hu
    intro k hk
    exact ht k (pderivMono_mem_subset r t.2 hl hk)

lemma allLt_linDeriv {m offset N : ℕ} (h1 : m ≤ N) (h2 : offset + m ≤ N)
    {b : T} (hb : allLt m b = true) :
    allLt N (linDeriv m offset b) = true := by
  unfold linDeriv
  have haux : ∀ rs : List ℕ, (∀ r ∈ rs, r < m) →
      allLt N (rs.foldr (fun r acc => mulT (pderivT r b) (varT (offset + r)) ++ acc) []) = true := by
    intro rs hrs
    induction rs with
    | nil => simp [allLt]
    | cons r rs ih =>
      simp only [List.foldr_cons]
      have hr : r < m := hrs r (List.mem_cons_self ..)
      apply allLt_append
      · exact allLt_mulT (allLt_mono h1 (allLt_pderivT hb)) (allLt_varT (by omega))
      · exact ih fun s hs => hrs s (List.mem_cons_of_mem _ hs)
  exact haux (List.range m) fun r hr => List.mem_range.mp hr

lemma allLt_detGen {m i k : ℕ} (hi : i < m) (hk : k < m) :
    allLt (3 * m + 1) (detGen m i k) = true := by
  unfold detGen
  exact allLt_subT
    (allLt_mulT (allLt_varT (by omega))
      (allLt_subT
        (allLt_mulT (allLt_varT (by omega)) (allLt_varT (by omega)))
        (allLt_mulT (allLt_varT (by omega)) (allLt_varT (by omega)))))
    (allLt_oneT _)

lemma allLt_dotT {N : ℕ} {xs ys : List T}
    (hx : ∀ x ∈ xs, allLt N x = true) (hy : ∀ y ∈ ys, allLt N y = true) :
    allLt N (dotT xs ys) = true := by
  unfold dotT
  have hget : ∀ (ls : List T), (∀ x ∈ ls, allLt N x = true) → ∀ r, allLt N (ls.getD r []) = true := by
    intro ls hls r
    by_cases hr : r < ls.length
    · rw [List.getD_eq_getElem _ _ hr]
      exact hls _ (List.getElem_mem hr)
    · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hr)]
      simp [allLt]
  generalize List.range xs.length = rs
  induction rs with
  | nil => simp [allLt]
  | cons r rs ih =>
    simp only [List.foldr_cons]
    exact allLt_append (allLt_mulT (hget xs hx r) (hget ys hy r)) ih

lemma pderiv_varEval {K : Type} [Field K] {m r : ℕ} (hr : r < m) (x : ℕ) :
    MvPolynomial.pderiv ⟨r, hr⟩ (varEval (K := K) m x) = if x = r then 1 else 0 := by
  unfold varEval
  split_ifs with hx hxr hxr
  · subst hxr; simp [MvPolynomial.pderiv_X]
  · simp [MvPolynomial.pderiv_X, Fin.ext_iff, Ne.symm hxr]
  · omega
  · simp

lemma pderiv_monoEval {K : Type} [Field K] {m r : ℕ} (hr : r < m) (xs : List ℕ) :
    MvPolynomial.pderiv ⟨r, hr⟩ (monoEval (K := K) m xs) =
      ((pderivMono r xs).map (monoEval m)).sum := by
  induction xs with
  | nil => simp [monoEval, pderivMono, pderivMonoAux]
  | cons x xs ih =>
    have hcons : monoEval (K := K) m (x :: xs) = varEval m x * monoEval m xs := by
      simp [monoEval]
    rw [hcons, Derivation.leibniz, pderiv_varEval hr x, ih, pderivMono_cons,
      List.map_append, List.sum_append, List.map_map]
    have h2 : varEval (K := K) m x * ((pderivMono r xs).map (monoEval m)).sum =
        ((pderivMono r xs).map (monoEval m ∘ (x :: ·))).sum := by
      rw [list_mul_sum, List.map_map]
      congr 1
    rw [smul_eq_mul, smul_eq_mul, h2]
    by_cases hxr : x = r
    · simp [hxr, mul_comm, add_comm]
    · simp [hxr]

lemma evalT_pderivT {K : Type} [Field K] [NumberField K] (a : K) {m r : ℕ} (hr : r < m) (f : T) :
    evalT a m (pderivT r f) = MvPolynomial.pderiv ⟨r, hr⟩ (evalT a m f) := by
  induction f with
  | nil => simp [pderivT, evalT]
  | cons t f ih =>
    change evalT a m ((pderivMono r t.2).map (fun l => (t.1, l)) ++ pderivT r f) = _
    rw [evalT_append, ih]
    simp only [evalT, List.map_cons, List.sum_cons, map_add, Derivation.leibniz,
      MvPolynomial.pderiv_C, smul_eq_mul, mul_zero, add_zero, pderiv_monoEval hr t.2]
    congr 1
    rw [list_mul_sum, List.map_map, List.map_map]
    rfl

def toExp (m : ℕ) (xs : List ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun i : Fin m => countNat xs i.1)

def vecOfExp {m : ℕ} (σ : Fin m →₀ ℕ) : List ℕ :=
  (List.range m).map (fun i => if h : i < m then σ ⟨i, h⟩ else 0)

lemma monoEval_eq_monomial {K : Type} [Field K] (m : ℕ) (xs : List ℕ)
    (hxs : ∀ i ∈ xs, i < m) :
    monoEval (K := K) m xs = MvPolynomial.monomial (toExp m xs) 1 := by
  induction xs with
  | nil =>
    have h0 : toExp m [] = 0 := by
      ext i
      simp [toExp, countNat]
    simp [monoEval, h0]
  | cons x xs ih =>
    have hx : x < m := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ i ∈ xs, i < m := fun i hi => hxs i (List.mem_cons_of_mem _ hi)
    have hcons : monoEval (K := K) m (x :: xs) = varEval m x * monoEval m xs := by
      simp [monoEval]
    have hvar : varEval (K := K) m x = X ⟨x, hx⟩ := by simp [varEval, hx]
    rw [hcons, ih hxs', hvar, X, MvPolynomial.monomial_mul_monomial, one_mul]
    refine congrArg (fun s => MvPolynomial.monomial s (1 : K)) ?_
    ext i
    simp only [Finsupp.add_apply, Finsupp.single_apply, toExp,
      Finsupp.equivFunOnFinite_symm_apply_apply, countNat, List.foldr_cons]
    by_cases h : x = i.1
    · simp [h, Nat.add_comm]
    · have hi : (⟨x, hx⟩ : Fin m) ≠ i := fun he => h (congrArg Fin.val he)
      simp [h, hi]

lemma expVec_eq_vecOfExp_iff {m : ℕ} (xs : List ℕ) (σ : Fin m →₀ ℕ) :
    expVec m xs = vecOfExp σ ↔ toExp m xs = σ := by
  constructor
  · intro h
    ext i
    have hget := congrArg (fun l : List ℕ => l.getD i.1 0) h
    simp only [expVec, vecOfExp, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range i.isLt, Option.map_some, Option.getD_some, i.isLt, ↓reduceDIte] at hget
    simpa [toExp] using hget
  · intro h
    unfold expVec vecOfExp
    apply List.map_congr_left
    intro i hi
    have him : i < m := List.mem_range.mp hi
    simp only [him, ↓reduceDIte]
    rw [← h]
    simp [toExp]

lemma vecOfExp_toExp (m : ℕ) (xs : List ℕ) : vecOfExp (toExp m xs) = expVec m xs :=
  ((expVec_eq_vecOfExp_iff xs (toExp m xs)).mpr rfl).symm

lemma coeff_evalT {K : Type} [Field K] [NumberField K] (a : K) {m : ℕ} {f : T}
    (hf : allLt m f = true) (σ : Fin m →₀ ℕ) :
    (evalT a m f).coeff σ = SplitCert.val a (sumCoeff m f (vecOfExp σ)) := by
  induction f with
  | nil => simp [evalT, sumCoeff, SplitCert.val, SplitCert.pol]
  | cons s f ih =>
    have hs : ∀ i ∈ s.2, i < m := (allLt_iff m _).mp hf s (List.mem_cons_self ..)
    have hf' : allLt m f = true :=
      (allLt_iff m _).mpr fun t ht => (allLt_iff m _).mp hf t (List.mem_cons_of_mem _ ht)
    change (C (SplitCert.val a s.1) * monoEval m s.2 + evalT a m f).coeff σ = _
    have hadd : (C (SplitCert.val a s.1) * monoEval m s.2 + evalT a m f).coeff σ =
        (C (SplitCert.val a s.1) * monoEval m s.2).coeff σ + (evalT a m f).coeff σ := by
      simp
    rw [hadd, ih hf', monoEval_eq_monomial m s.2 hs, MvPolynomial.C_mul_monomial, mul_one,
      MvPolynomial.coeff_monomial]
    simp only [sumCoeff, List.foldr_cons]
    by_cases he : expVec m s.2 = vecOfExp σ
    · have ht : toExp m s.2 = σ := (expVec_eq_vecOfExp_iff s.2 σ).mp he
      simp only [he, decide_true, Bool.cond_true, ht, ↓reduceIte]
      exact (FieldSysCommon.val_addA a s.1 _).symm
    · have ht : toExp m s.2 ≠ σ := fun h => he ((expVec_eq_vecOfExp_iff s.2 σ).mpr h)
      simp [he, ht]

lemma sumCoeff_eq_nil {m : ℕ} {f : T} {e : List ℕ} (h : ∀ s ∈ f, expVec m s.2 ≠ e) :
    sumCoeff m f e = [] := by
  induction f with
  | nil => rfl
  | cons s f ih =>
    have hs : expVec m s.2 ≠ e := h s (List.mem_cons_self ..)
    have hf : ∀ t ∈ f, expVec m t.2 ≠ e := fun t ht => h t (List.mem_cons_of_mem _ ht)
    change cond (decide (expVec m s.2 = e)) (addA s.1 (sumCoeff m f e)) (sumCoeff m f e) = []
    rw [ih hf]
    simp [hs]

lemma isZeroT_iff {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hmin : minpoly ℚ a = FieldSysCommon.pol l) (m : ℕ) (f : T) :
    isZeroT l m f = true ↔ allLt m f = true ∧ evalT a m f = 0 := by
  simp only [isZeroT, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨hlt, hall⟩
    refine ⟨hlt, ?_⟩
    ext σ
    rw [show (0 : MvPolynomial (Fin m) K).coeff σ = 0 from by simp, coeff_evalT a hlt σ]
    by_cases h : ∃ t ∈ f, expVec m t.2 = vecOfExp σ
    · obtain ⟨t, ht, hte⟩ := h
      have hz := hall t ht
      rw [hte] at hz
      exact (FieldSysCommon.isZeroA_iff a hmin _).mp hz
    · push Not at h
      rw [sumCoeff_eq_nil h]
      simp [SplitCert.val, SplitCert.pol]
  · rintro ⟨hlt, h0⟩
    refine ⟨hlt, fun t ht => ?_⟩
    apply (FieldSysCommon.isZeroA_iff a hmin _).mpr
    change SplitCert.val a (sumCoeff m f (expVec m t.2)) = 0
    rw [← vecOfExp_toExp m t.2, ← coeff_evalT a hlt (toExp m t.2)]
    simp [h0]

def liftT {K : Type} [Field K] [NumberField K] (a : K)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) {m : ℕ} (g : MvPolynomial (Fin m) K) : T :=
  let liftK (c : K) : A := Classical.choose (SplitCert.valCover a ha c)
  g.support.toList.map (fun s =>
    (liftK (g.coeff s), (List.finRange m).flatMap (fun i => List.replicate (s i) i.1)))

lemma allLt_liftT {K : Type} [Field K] [NumberField K] (a : K)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) {m : ℕ} (g : MvPolynomial (Fin m) K) :
    allLt m (liftT a ha g) = true := by
  rw [allLt_iff]
  intro t ht
  obtain ⟨s, _, rfl⟩ := List.mem_map.mp ht
  intro k hk
  obtain ⟨i, _, hi⟩ := List.mem_flatMap.mp hk
  rw [List.eq_of_mem_replicate hi]
  exact i.isLt

lemma evalT_liftT {K : Type} [Field K] [NumberField K] (a : K)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) {m : ℕ} (g : MvPolynomial (Fin m) K) :
    evalT a m (liftT a ha g) = g := by
  unfold evalT liftT
  rw [List.map_map]
  have hcongr : (g.support.toList.map (fun s =>
      C (SplitCert.val a (Classical.choose (SplitCert.valCover a ha (g.coeff s)))) *
        monoEval (K := K) m ((List.finRange m).flatMap (fun i => List.replicate (s i) i.1)))).sum =
      (g.support.toList.map (fun s => MvPolynomial.monomial s (g.coeff s))).sum := by
    congr 1
    apply List.map_congr_left
    intro s _
    rw [Classical.choose_spec (SplitCert.valCover a ha (g.coeff s)), MvPolynomial.monomial_eq]
    congr 1
    unfold monoEval
    rw [List.map_flatMap, list_prod_flatMap]
    have hmap : ((List.finRange m).map (fun i =>
        ((List.replicate (s i) i.1).map (varEval (K := K) m)).prod)).prod =
        ∏ i : Fin m, (X i : MvPolynomial (Fin m) K) ^ (s i) := by
      have hc : (List.finRange m).map (fun i =>
          ((List.replicate (s i) i.1).map (varEval (K := K) m)).prod) =
          (List.finRange m).map (fun i => (X i : MvPolynomial (Fin m) K) ^ (s i)) := by
        apply List.map_congr_left
        intro i _
        rw [List.map_replicate, List.prod_replicate]
        simp [varEval, i.isLt]
      rw [hc, ← Fin.prod_univ_def]
    rw [hmap, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  change (g.support.toList.map (fun s =>
      C (SplitCert.val a (Classical.choose (SplitCert.valCover a ha (g.coeff s)))) *
        monoEval (K := K) m ((List.finRange m).flatMap (fun i => List.replicate (s i) i.1)))).sum = g
  rw [hcongr]
  have hsum : (g.support.toList.map (fun s => MvPolynomial.monomial s (g.coeff s))).sum =
      ∑ s ∈ g.support, MvPolynomial.monomial s (g.coeff s) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    rfl
  rw [hsum, ← MvPolynomial.as_sum]

lemma aeval_monoEval_ratio {K F : Type} [Field K] [Field F] [Algebra K F]
    {m : ℕ} (Z : Fin m → F) (j : Fin m) (hZj : Z j ≠ 0)
    (y : List F) (hy : ∀ i : Fin m, y.getD i.1 0 = Z i)
    (xs : List ℕ) (hxs : ∀ r ∈ xs, r < m) :
    (xs.map (fun r => y.getD r 0)).prod =
      (Z j) ^ xs.length * MvPolynomial.aeval (fun i : Fin m => Z i / Z j) (monoEval (K := K) m xs) := by
  induction xs with
  | nil => simp [monoEval]
  | cons x xs ih =>
    have hx : x < m := hxs x (List.mem_cons_self ..)
    have hxs' : ∀ r ∈ xs, r < m := fun r hr => hxs r (List.mem_cons_of_mem _ hr)
    have hvar : varEval (K := K) m x = X ⟨x, hx⟩ := by simp [varEval, hx]
    simp only [List.map_cons, List.prod_cons, List.length_cons, monoEval, map_mul,
      hvar, aeval_X, pow_succ] at ih ⊢
    rw [ih hxs', hy ⟨x, hx⟩]
    have : Z ⟨x, hx⟩ = Z j * (Z ⟨x, hx⟩ / Z j) := by field_simp [hZj]
    conv_lhs => rw [this]
    ring

lemma aeval_substT_homogSelf {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (a : K) (w : Fin 2 → F) (zs : List P) (j : Fin zs.length)
    (hZj : MvPolynomial.aeval w (SplitCert.H a (zs.get j)) ≠ 0)
    (b : T) (hb : allLt zs.length b = true) :
    MvPolynomial.aeval w (SplitCert.H a (substT zs (homogSelf j.1 b))) =
      (MvPolynomial.aeval w (SplitCert.H a (zs.get j))) ^ (degT b) *
        MvPolynomial.aeval (fun i : Fin zs.length =>
          MvPolynomial.aeval w (SplitCert.H a (zs.get i)) /
            MvPolynomial.aeval w (SplitCert.H a (zs.get j))) (evalT a zs.length b) := by
  let Z := fun i : Fin zs.length => MvPolynomial.aeval w (SplitCert.H a (zs.get i))
  let y := zs.map (fun q => MvPolynomial.aeval w (SplitCert.H a q))
  have hy (i : Fin zs.length) : y.getD i.1 0 = Z i := by
    simp [y, Z, List.getD_eq_getElem?_getD, i.isLt, List.get_eq_getElem]
  have hzj : (zs.map (fun q => MvPolynomial.aeval w (SplitCert.H a q))).getD j.1 0 = Z j := hy j
  rw [homogSelf, FixedModelInverse.aeval_substT, evalT, map_list_sum, list_mul_sum,
    homogT, List.map_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  have hle : t.2.length ≤ degT b := le_degT ht
  have htlt : ∀ r ∈ t.2, r < zs.length := (allLt_iff zs.length b).mp hb t ht
  simp only [Function.comp_apply, map_mul, aeval_C, repNat_eq_replicate, List.map_append,
    List.prod_append, List.map_replicate, List.prod_replicate, hzj]
  rw [aeval_monoEval_ratio (K := K) Z j hZj y hy t.2 htlt]
  have hpow : (Z j) ^ (degT b) = (Z j) ^ t.2.length * (Z j) ^ (degT b - t.2.length) := by
    rw [← pow_add, Nat.add_sub_cancel' hle]
  rw [hpow]
  ring

lemma aeval_substT_same {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (a : K) (w : Fin 2 → F) (zs : List P) (j : Fin zs.length)
    (hZj : MvPolynomial.aeval w (SplitCert.H a (zs.get j)) ≠ 0)
    (n : ℕ) (g : T) (hg : ∀ t ∈ g, t.2.length = n ∧ ∀ i ∈ t.2, i < zs.length) :
    MvPolynomial.aeval w (SplitCert.H a (substT zs g)) =
      (MvPolynomial.aeval w (SplitCert.H a (zs.get j))) ^ n *
        MvPolynomial.aeval (fun i : Fin zs.length =>
          MvPolynomial.aeval w (SplitCert.H a (zs.get i)) /
            MvPolynomial.aeval w (SplitCert.H a (zs.get j))) (evalT a zs.length g) := by
  let Z := fun i : Fin zs.length => MvPolynomial.aeval w (SplitCert.H a (zs.get i))
  let y := zs.map (fun q => MvPolynomial.aeval w (SplitCert.H a q))
  have hy (i : Fin zs.length) : y.getD i.1 0 = Z i := by
    simp [y, Z, List.getD_eq_getElem?_getD, i.isLt, List.get_eq_getElem]
  rw [FixedModelInverse.aeval_substT, evalT, map_list_sum, list_mul_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  obtain ⟨hlen, hlt⟩ := hg t ht
  simp only [Function.comp_apply, map_mul, aeval_C]
  rw [aeval_monoEval_ratio (K := K) Z j hZj y hy t.2 hlt, hlen]
  ring

def packPoint {L : Type} {m : ℕ} (u v w : Fin m → L) (t : L) : Fin (3 * m + 1) → L :=
  fun idx =>
    if h1 : idx.1 < m then u ⟨idx.1, h1⟩
    else if h2 : idx.1 < 2 * m then v ⟨idx.1 - m, by omega⟩
    else if h3 : idx.1 < 3 * m then w ⟨idx.1 - 2 * m, by omega⟩
    else t

lemma aeval_packPoint_small {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (a : K) {m : ℕ} (u v w : Fin m → L) (t : L) {b : T} (hb : allLt m b = true) :
    MvPolynomial.aeval (packPoint u v w t) (evalT a (3 * m + 1) b) =
      MvPolynomial.aeval u (evalT a m b) := by
  unfold evalT
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro term hterm
  have hlt : ∀ r ∈ term.2, r < m := (allLt_iff m b).mp hb term hterm
  simp only [Function.comp_apply, map_mul, aeval_C]
  congr 1
  unfold monoEval
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  have hrm : r < m := hlt r hr
  have hr3 : r < 3 * m + 1 := by omega
  simp [Function.comp_apply, varEval, hrm, hr3, packPoint]

lemma aeval_packPoint_linDeriv {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (a : K) {m offset : ℕ} (hoff : offset + m ≤ 3 * m + 1)
    (u v w f : Fin m → L) (t : L)
    (hf : ∀ r : Fin m, packPoint u v w t ⟨offset + r.1, by omega⟩ = f r)
    {b : T} (hb : allLt m b = true) :
    MvPolynomial.aeval (packPoint u v w t) (evalT a (3 * m + 1) (linDeriv m offset b)) =
      ∑ r : Fin m, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a m b)) * f r := by
  have hsum : ∀ rs : List ℕ, (∀ r ∈ rs, r < m) →
      MvPolynomial.aeval (packPoint u v w t)
        (evalT a (3 * m + 1)
          (rs.foldr (fun r acc => mulT (pderivT r b) (varT (offset + r)) ++ acc) [])) =
        (rs.map (fun r =>
          if hr : r < m then
            MvPolynomial.aeval u (MvPolynomial.pderiv ⟨r, hr⟩ (evalT a m b)) * f ⟨r, hr⟩
          else 0)).sum := by
    intro rs hrs
    induction rs with
    | nil => simp [evalT]
    | cons r rs ih =>
      have hr : r < m := hrs r (List.mem_cons_self ..)
      have hrs' : ∀ s ∈ rs, s < m := fun s hs => hrs s (List.mem_cons_of_mem _ hs)
      simp only [List.foldr_cons, List.map_cons, List.sum_cons, evalT_append, evalT_mulT,
        map_add, map_mul, ih hrs', hr, ↓reduceDIte]
      congr 1
      rw [aeval_packPoint_small a u v w t (allLt_pderivT hb), evalT_pderivT a hr b,
        evalT_varT a (by omega : offset + r < 3 * m + 1), aeval_X, hf ⟨r, hr⟩]
  unfold linDeriv
  rw [hsum (List.range m) (fun r hr => List.mem_range.mp hr)]
  rw [Fin.sum_univ_def, List.finRange_eq_pmap_range]
  have hmap : ((List.range m).map (fun r =>
      if hr : r < m then
        MvPolynomial.aeval u (MvPolynomial.pderiv ⟨r, hr⟩ (evalT a m b)) * f ⟨r, hr⟩
      else 0)) =
      ((List.range m).pmap (fun r hr => (⟨r, hr⟩ : Fin m)) (fun _ hr => List.mem_range.mp hr)).map
        (fun r => MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a m b)) * f r) := by
    rw [List.map_pmap]
    apply List.ext_getElem
    · simp
    · intro idx h1 h2
      have hm : idx < m := by simpa using h1
      simp [hm]
  rw [hmap]

lemma aeval_packPoint_linDeriv_v {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (a : K) {m : ℕ} (u v w : Fin m → L) (t : L) {b : T} (hb : allLt m b = true) :
    MvPolynomial.aeval (packPoint u v w t) (evalT a (3 * m + 1) (linDeriv m m b)) =
      ∑ r : Fin m, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a m b)) * v r := by
  apply aeval_packPoint_linDeriv a (by omega) u v w v t _ hb
  intro r
  have h1 : ¬ m + r.1 < m := by omega
  have h2 : m + r.1 < 2 * m := by omega
  simp [packPoint, h1, h2]

lemma aeval_packPoint_linDeriv_w {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (a : K) {m : ℕ} (u v w : Fin m → L) (t : L) {b : T} (hb : allLt m b = true) :
    MvPolynomial.aeval (packPoint u v w t) (evalT a (3 * m + 1) (linDeriv m (2 * m) b)) =
      ∑ r : Fin m, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a m b)) * w r := by
  apply aeval_packPoint_linDeriv a (by omega) u v w w t _ hb
  intro r
  have h1 : ¬ 2 * m + r.1 < m := by omega
  have h2 : ¬ 2 * m + r.1 < 2 * m := by omega
  have h3 : 2 * m + r.1 < 3 * m := by omega
  simp [packPoint, h1, h2, h3]

lemma aeval_packPoint_detGen {K L : Type} [Field K] [NumberField K] [Field L] [Algebra K L]
    (a : K) {m : ℕ} (u v w : Fin m → L) (t : L) (i k : Fin m) :
    MvPolynomial.aeval (packPoint u v w t) (evalT a (3 * m + 1) (detGen m i.1 k.1)) =
      t * (v i * w k - v k * w i) - 1 := by
  unfold detGen
  rw [evalT_subT, evalT_mulT, evalT_subT, evalT_mulT, evalT_mulT, evalT_oneT,
    evalT_varT a (by omega : 3 * m < 3 * m + 1),
    evalT_varT a (by omega : m + i.1 < 3 * m + 1),
    evalT_varT a (by omega : 2 * m + k.1 < 3 * m + 1),
    evalT_varT a (by omega : m + k.1 < 3 * m + 1),
    evalT_varT a (by omega : 2 * m + i.1 < 3 * m + 1)]
  simp only [map_sub, map_mul, map_one, aeval_X]
  have hp3 : packPoint u v w t ⟨3 * m, by omega⟩ = t := by
    have h1 : ¬ 3 * m < m := by omega
    have h2 : ¬ 3 * m < 2 * m := by omega
    simp [packPoint, h1, h2]
  have hpi1 : packPoint u v w t ⟨m + i.1, by omega⟩ = v i := by
    have h1 : ¬ m + i.1 < m := by omega
    have h2 : m + i.1 < 2 * m := by omega
    simp [packPoint, h1, h2]
  have hpk1 : packPoint u v w t ⟨m + k.1, by omega⟩ = v k := by
    have h1 : ¬ m + k.1 < m := by omega
    have h2 : m + k.1 < 2 * m := by omega
    simp [packPoint, h1, h2]
  have hpk2 : packPoint u v w t ⟨2 * m + k.1, by omega⟩ = w k := by
    have h1 : ¬ 2 * m + k.1 < m := by omega
    have h2 : ¬ 2 * m + k.1 < 2 * m := by omega
    have h3 : 2 * m + k.1 < 3 * m := by omega
    simp [packPoint, h1, h2, h3]
  have hpi2 : packPoint u v w t ⟨2 * m + i.1, by omega⟩ = w i := by
    have h1 : ¬ 2 * m + i.1 < m := by omega
    have h2 : ¬ 2 * m + i.1 < 2 * m := by omega
    have h3 : 2 * m + i.1 < 3 * m := by omega
    simp [packPoint, h1, h2, h3]
  rw [hp3, hpi1, hpk1, hpk2, hpi2]

lemma soundNull {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hmin : minpoly ℚ a = FieldSysCommon.pol l) {m : ℕ} (B : List T)
    (hBlt : ∀ b ∈ B, allLt m b = true)
    (i k : Fin m) (ncCode : ℕ) (hnc : checkNull l m B i.1 k.1 ncCode = true) :
    let L := AlgebraicClosure K
    ∀ u : Fin m → L, (∀ b ∈ B, MvPolynomial.aeval u (evalT a m b) = 0) →
    ∀ v w : Fin m → L,
      (∀ b ∈ B, ∑ r : Fin m, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a m b)) * v r = 0) →
      (∀ b ∈ B, ∑ r : Fin m, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a m b)) * w r = 0) →
      v i * w k = v k * w i := by
  intro L u hu v w hv hw
  by_contra hne
  have hsub : v i * w k - v k * w i ≠ 0 := sub_ne_zero.mpr hne
  let t : L := (v i * w k - v k * w i)⁻¹
  let ev : Fin (3 * m + 1) → L := packPoint u v w t
  let cs : List T := dec (unp1 (unp1 ncCode))
  let ds : List T := dec (unp2 (unp1 ncCode))
  let es : List T := dec (unp1 (unp2 ncCode))
  let f : T := dec (unp2 (unp2 ncCode))
  simp only [checkNull, Bool.and_eq_true, decide_eq_true_eq, isZeroT_iff a hmin] at hnc
  rcases hnc with ⟨⟨⟨hcs, hds⟩, hes⟩, _, hzero⟩
  have hev0 : MvPolynomial.aeval ev (evalT a (3 * m + 1) (subT
      (dotT cs B ++ dotT ds (B.map (linDeriv m m)) ++
        dotT es (B.map (linDeriv m (2 * m))) ++ mulT f (detGen m i.1 k.1)) oneT)) = 0 := by
    rw [hzero, map_zero]
  have hdot0 : ∀ (xs ys : List T), xs.length = ys.length →
      (∀ y ∈ ys, MvPolynomial.aeval ev (evalT a (3 * m + 1) y) = 0) →
      MvPolynomial.aeval ev (evalT a (3 * m + 1) (dotT xs ys)) = 0 := by
    intro xs ys hlen hys
    rw [evalT_dotT, map_list_sum, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨r', hr', rfl⟩ := List.mem_map.mp hx
    dsimp only [Function.comp_apply]
    have hrlen : r' < ys.length := by rw [← hlen]; exact List.mem_range.mp hr'
    have hy0 : MvPolynomial.aeval ev (evalT a (3 * m + 1) (ys.getD r' [])) = 0 := by
      rw [List.getD_eq_getElem _ _ hrlen]
      exact hys _ (List.getElem_mem hrlen)
    rw [map_mul, hy0, mul_zero]
  have h1 : MvPolynomial.aeval ev (evalT a (3 * m + 1) (dotT cs B)) = 0 := by
    apply hdot0 _ _ hcs
    intro b hb
    rw [aeval_packPoint_small a u v w t (hBlt b hb)]
    exact hu b hb
  have h2 : MvPolynomial.aeval ev (evalT a (3 * m + 1) (dotT ds (B.map (linDeriv m m)))) = 0 := by
    apply hdot0 _ _ (by rw [List.length_map]; exact hds)
    intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    rw [aeval_packPoint_linDeriv_v a u v w t (hBlt b hb)]
    exact hv b hb
  have h3 : MvPolynomial.aeval ev (evalT a (3 * m + 1) (dotT es (B.map (linDeriv m (2 * m))))) = 0 := by
    apply hdot0 _ _ (by rw [List.length_map]; exact hes)
    intro y hy
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hy
    rw [aeval_packPoint_linDeriv_w a u v w t (hBlt b hb)]
    exact hw b hb
  have h4 : MvPolynomial.aeval ev (evalT a (3 * m + 1) (detGen m i.1 k.1)) = 0 := by
    rw [aeval_packPoint_detGen a u v w t i k]
    simp [t, inv_mul_cancel₀ hsub]
  rw [evalT_subT, evalT_append, evalT_append, evalT_append, evalT_mulT, evalT_oneT,
    map_sub, map_add, map_add, map_add, map_mul, map_one, h1, h2, h3, h4] at hev0
  simp at hev0

lemma completeNull {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hmin : minpoly ℚ a = FieldSysCommon.pol l)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    {m : ℕ} (B : List T) (hBlt : ∀ b ∈ B, allLt m b = true)
    (htan : let L := AlgebraicClosure K
      ∀ u : Fin m → L, (∀ b ∈ B, MvPolynomial.aeval u (evalT a m b) = 0) →
      ∀ v w : Fin m → L,
        (∀ b ∈ B, ∑ r : Fin m, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a m b)) * v r = 0) →
        (∀ b ∈ B, ∑ r : Fin m, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a m b)) * w r = 0) →
        ∀ i k, v i * w k = v k * w i)
    (i k : Fin m) :
    ∃ ncCode : ℕ, checkNull l m B i.1 k.1 ncCode = true := by
  classical
  let L := AlgebraicClosure K
  let N := 3 * m + 1
  let kB := B.length
  let gens : Fin (3 * kB + 1) → MvPolynomial (Fin N) K := fun idx =>
    if h1 : idx.1 < kB then evalT a N (B.getD idx.1 [])
    else if h2 : idx.1 < 2 * kB then evalT a N (linDeriv m m (B.getD (idx.1 - kB) []))
    else if h3 : idx.1 < 3 * kB then evalT a N (linDeriv m (2 * m) (B.getD (idx.1 - 2 * kB) []))
    else evalT a N (detGen m i.1 k.1)
  let I : Ideal (MvPolynomial (Fin N) K) := Ideal.span (Set.range gens)
  have hEmpty : MvPolynomial.zeroLocus L I = ∅ := by
    apply Set.eq_empty_of_forall_notMem
    intro ev hev
    let u : Fin m → L := fun r => ev ⟨r.1, by omega⟩
    let v : Fin m → L := fun r => ev ⟨m + r.1, by omega⟩
    let w : Fin m → L := fun r => ev ⟨2 * m + r.1, by omega⟩
    let t : L := ev ⟨3 * m, by omega⟩
    have hev_eq : packPoint u v w t = ev := by
      funext idx
      unfold packPoint
      split_ifs with h1 h2 h3
      · rfl
      · simp only [v]; congr 1; ext; dsimp; omega
      · simp only [w]; congr 1; ext; dsimp; omega
      · simp only [t]; congr 1; ext; dsimp; omega
    have hgen0 : ∀ idx : Fin (3 * kB + 1), MvPolynomial.aeval ev (gens idx) = 0 := fun idx =>
      (MvPolynomial.mem_zeroLocus_iff.mp hev) (gens idx) (Ideal.subset_span ⟨idx, rfl⟩)
    have hu : ∀ b ∈ B, MvPolynomial.aeval u (evalT a m b) = 0 := by
      intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hb
      have h0 := hgen0 ⟨r, by omega⟩
      have hgr : gens ⟨r, by omega⟩ = evalT a N (B.getD r []) := by
        have hrk : r < kB := hr
        simp only [gens, hrk, ↓reduceDIte]
      rw [hgr, ← hev_eq, List.getD_eq_getElem _ _ hr,
        aeval_packPoint_small a u v w t (hBlt _ (List.getElem_mem hr))] at h0
      exact h0
    have hv : ∀ b ∈ B, ∑ r : Fin m, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a m b)) * v r = 0 := by
      intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hb
      have h0 := hgen0 ⟨kB + r, by omega⟩
      have hgr : gens ⟨kB + r, by omega⟩ = evalT a N (linDeriv m m (B.getD r [])) := by
        have h1 : ¬ kB + r < kB := by omega
        have h2 : kB + r < 2 * kB := by omega
        simp [gens, h1, h2]
      rw [hgr, ← hev_eq, List.getD_eq_getElem _ _ hr,
        aeval_packPoint_linDeriv_v a u v w t (hBlt _ (List.getElem_mem hr))] at h0
      exact h0
    have hw : ∀ b ∈ B, ∑ r : Fin m, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a m b)) * w r = 0 := by
      intro b hb
      obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hb
      have h0 := hgen0 ⟨2 * kB + r, by omega⟩
      have hgr : gens ⟨2 * kB + r, by omega⟩ = evalT a N (linDeriv m (2 * m) (B.getD r [])) := by
        have h1 : ¬ 2 * kB + r < kB := by omega
        have h2 : ¬ 2 * kB + r < 2 * kB := by omega
        have h3 : 2 * kB + r < 3 * kB := by omega
        simp [gens, h1, h2, h3]
      rw [hgr, ← hev_eq, List.getD_eq_getElem _ _ hr,
        aeval_packPoint_linDeriv_w a u v w t (hBlt _ (List.getElem_mem hr))] at h0
      exact h0
    have hdet : t * (v i * w k - v k * w i) - 1 = 0 := by
      have h0 := hgen0 ⟨3 * kB, by omega⟩
      have hgr : gens ⟨3 * kB, by omega⟩ = evalT a N (detGen m i.1 k.1) := by
        have h1 : ¬ 3 * kB < kB := by omega
        have h2 : ¬ 3 * kB < 2 * kB := by omega
        simp [gens, h1, h2]
      rw [hgr, ← hev_eq, aeval_packPoint_detGen a u v w t i k] at h0
      exact h0
    have hvw := htan u hu v w hv hw i k
    rw [hvw, sub_self, mul_zero, zero_sub] at hdet
    exact neg_ne_zero.mpr one_ne_zero hdet
  have h1I : (1 : MvPolynomial (Fin N) K) ∈ I := by
    have hrad : I.radical = ⊤ := by
      rw [← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := L) I,
        hEmpty, MvPolynomial.vanishingIdeal_empty]
    have h1rad : (1 : MvPolynomial (Fin N) K) ∈ I.radical := hrad.symm ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := h1rad
    simpa using hn
  obtain ⟨coeff, hcoeff⟩ := Ideal.mem_span_range_iff_exists_fun.mp h1I
  let cs : List T := (List.finRange kB).map (fun r => liftT a ha (coeff ⟨r.1, by omega⟩))
  let ds : List T := (List.finRange kB).map (fun r => liftT a ha (coeff ⟨kB + r.1, by omega⟩))
  let es : List T := (List.finRange kB).map (fun r => liftT a ha (coeff ⟨2 * kB + r.1, by omega⟩))
  let f : T := liftT a ha (coeff ⟨3 * kB, by omega⟩)
  let ncCode : ℕ :=
    Nat.pair (Nat.pair (enc cs) (enc ds)) (Nat.pair (enc es) (enc f))
  refine ⟨ncCode, ?_⟩
  simp only [checkNull, ncCode, unp1_pair, unp2_pair, dec_enc, Bool.and_eq_true,
    decide_eq_true_eq, isZeroT_iff a hmin]
  have hcs_len : cs.length = kB := by simp [cs]
  have hds_len : ds.length = kB := by simp [ds]
  have hes_len : es.length = kB := by simp [es]
  have hlt_cs : ∀ x ∈ cs, allLt N x = true := by
    intro x hx; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; exact allLt_liftT a ha _
  have hlt_ds : ∀ x ∈ ds, allLt N x = true := by
    intro x hx; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; exact allLt_liftT a ha _
  have hlt_es : ∀ x ∈ es, allLt N x = true := by
    intro x hx; obtain ⟨r, _, rfl⟩ := List.mem_map.mp hx; exact allLt_liftT a ha _
  have hlt_B : ∀ x ∈ B, allLt N x = true := fun x hx => allLt_mono (by omega) (hBlt x hx)
  have hlt_Bm : ∀ x ∈ B.map (linDeriv m m), allLt N x = true := by
    intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact allLt_linDeriv (by omega) (by omega) (hBlt b hb)
  have hlt_B2m : ∀ x ∈ B.map (linDeriv m (2 * m)), allLt N x = true := by
    intro x hx; obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact allLt_linDeriv (by omega) (by omega) (hBlt b hb)
  refine ⟨⟨⟨hcs_len, hds_len⟩, hes_len⟩, ?_, ?_⟩
  · exact allLt_subT
      (allLt_append
        (allLt_append
          (allLt_append (allLt_dotT hlt_cs hlt_B) (allLt_dotT hlt_ds hlt_Bm))
          (allLt_dotT hlt_es hlt_B2m))
        (allLt_mulT (allLt_liftT a ha _) (allLt_detGen i.isLt k.isLt)))
      (allLt_oneT N)
  · rw [evalT_subT, evalT_append, evalT_append, evalT_append, evalT_mulT, evalT_oneT,
      evalT_liftT, sub_eq_zero]
    have hdot_eval : ∀ (g : Fin kB → MvPolynomial (Fin N) K) (ys : List T),
        evalT a N (dotT ((List.finRange kB).map (fun r => liftT a ha (g r))) ys) =
          ∑ r : Fin kB, g r * evalT a N (ys.getD r.1 []) := by
      intro g ys
      rw [evalT_dotT]
      simp only [List.length_map, List.length_finRange]
      rw [Fin.sum_univ_def, List.finRange_eq_pmap_range]
      congr 1
      apply List.ext_getElem
      · simp
      · intro idx h1 h2
        have hidx : idx < kB := by simpa using h1
        simp only [List.getElem_map, List.getElem_range, List.getElem_pmap]
        rw [List.getD_eq_getElem _ _ (by simp [hidx])]
        simp [evalT_liftT]
    have hsum1 : evalT a N (dotT cs B) =
        ∑ r : Fin kB, coeff ⟨r.1, by omega⟩ * gens ⟨r.1, by omega⟩ := by
      rw [hdot_eval _ B]
      apply Finset.sum_congr rfl
      intro r _
      simp [gens, r.isLt]
    have hsum2 : evalT a N (dotT ds (B.map (linDeriv m m))) =
        ∑ r : Fin kB, coeff ⟨kB + r.1, by omega⟩ * gens ⟨kB + r.1, by omega⟩ := by
      rw [hdot_eval _ (B.map (linDeriv m m))]
      apply Finset.sum_congr rfl
      intro r _
      have h1 : ¬ kB + r.1 < kB := by omega
      have h2 : kB + r.1 < 2 * kB := by omega
      simp only [gens, h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by simp [kB, r.isLt]), List.getElem_map,
        List.getD_eq_getElem _ _ r.isLt]
    have hsum3 : evalT a N (dotT es (B.map (linDeriv m (2 * m)))) =
        ∑ r : Fin kB, coeff ⟨2 * kB + r.1, by omega⟩ * gens ⟨2 * kB + r.1, by omega⟩ := by
      rw [hdot_eval _ (B.map (linDeriv m (2 * m)))]
      apply Finset.sum_congr rfl
      intro r _
      have h1 : ¬ 2 * kB + r.1 < kB := by omega
      have h2 : ¬ 2 * kB + r.1 < 2 * kB := by omega
      have h3 : 2 * kB + r.1 < 3 * kB := by omega
      simp only [gens, h1, h2, h3, ↓reduceDIte, Nat.add_sub_cancel_left]
      rw [List.getD_eq_getElem _ _ (by simp [kB, r.isLt]), List.getElem_map,
        List.getD_eq_getElem _ _ r.isLt]
    have hsum4 : coeff ⟨3 * kB, by omega⟩ * evalT a N (detGen m i.1 k.1) =
        coeff ⟨3 * kB, by omega⟩ * gens ⟨3 * kB, by omega⟩ := by
      have h1 : ¬ 3 * kB < kB := by omega
      have h2 : ¬ 3 * kB < 2 * kB := by omega
      simp [gens, h1, h2]
    rw [hsum1, hsum2, hsum3, hsum4, ← hcoeff]
    have hsplit : ∀ (F : Fin (3 * kB + 1) → MvPolynomial (Fin N) K),
        ∑ x : Fin (3 * kB + 1), F x =
          (∑ r : Fin kB, F ⟨r.1, by omega⟩) +
          (∑ r : Fin kB, F ⟨kB + r.1, by omega⟩) +
          (∑ r : Fin kB, F ⟨2 * kB + r.1, by omega⟩) +
          F ⟨3 * kB, by omega⟩ := by
      intro F
      rw [Fin.sum_univ_castSucc]
      congr 1
      have h3 : ∀ (G : Fin (3 * kB) → MvPolynomial (Fin N) K),
          ∑ x : Fin (3 * kB), G x =
            (∑ r : Fin kB, G ⟨r.1, by omega⟩) +
            (∑ r : Fin kB, G ⟨kB + r.1, by omega⟩) +
            (∑ r : Fin kB, G ⟨2 * kB + r.1, by omega⟩) := by
        intro G
        let e1 : Fin (2 * kB + kB) ≃ Fin (3 * kB) := finCongr (by omega)
        rw [← Equiv.sum_comp e1, Fin.sum_univ_add]
        congr 1
        let e2 : Fin (kB + kB) ≃ Fin (2 * kB) := finCongr (by omega)
        have h2 : ∑ x : Fin (2 * kB), G (e1 (Fin.castAdd kB x)) =
            ∑ x : Fin (kB + kB), G (e1 (Fin.castAdd kB (e2 x))) :=
          (Equiv.sum_comp e2 _).symm
        rw [h2, Fin.sum_univ_add]
        congr 1
      exact h3 (fun x => F x.castSucc)
    exact (hsplit (fun x => coeff x * gens x)).symm

lemma exists_function_field {K : Type} [Field K]
    (p : MvPolynomial (Fin 2) K) (hp : Irreducible p) :
    ∃ (F : Type) (_ : Field F) (_ : Algebra K F) (w : Fin 2 → F),
      IntermediateField.adjoin K (Set.range w) = ⊤ ∧
      (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ p ∣ q) := by
  have hPrime : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hp
  let I : Ideal (MvPolynomial (Fin 2) K) := Ideal.span {p}
  have : I.IsPrime := (Ideal.span_singleton_prime hp.ne_zero).mpr hPrime
  let R := MvPolynomial (Fin 2) K ⧸ I
  have : IsDomain R := Ideal.Quotient.isDomain I
  let F := FractionRing R
  let w : Fin 2 → F := fun i => algebraMap R F (Ideal.Quotient.mk I (X i))
  have haeval : MvPolynomial.aeval w = (IsScalarTower.toAlgHom K R F).comp (Ideal.Quotient.mkₐ K I) := by
    ext i
    simp [w]
    rfl
  refine ⟨F, inferInstance, inferInstance, w, ?_, ?_⟩
  · apply top_unique
    intro x _
    obtain ⟨⟨r, s⟩, hs⟩ := IsLocalization.surj (nonZeroDivisors R) x
    obtain ⟨P, hP⟩ := Ideal.Quotient.mk_surjective r
    obtain ⟨Q, hQ⟩ := Ideal.Quotient.mk_surjective s.1
    have hsne : algebraMap R F (Ideal.Quotient.mk I Q) ≠ 0 := by
      intro h0
      have hq0 : Ideal.Quotient.mk I Q = 0 :=
        (IsFractionRing.injective R F) (h0.trans (map_zero _).symm)
      exact nonZeroDivisors.ne_zero s.2 (hQ ▸ hq0)
    have hx : x = MvPolynomial.aeval w P / MvPolynomial.aeval w Q := by
      rw [haeval]
      change x = algebraMap R F (Ideal.Quotient.mk I P) / algebraMap R F (Ideal.Quotient.mk I Q)
      apply (eq_div_iff hsne).mpr
      rw [hP, hQ]
      exact hs
    exact (IntermediateField.mem_adjoin_range_iff K w x).mpr ⟨P, Q, hx⟩
  · intro q
    rw [haeval]
    change algebraMap R F (Ideal.Quotient.mk I q) = 0 ↔ p ∣ q
    rw [map_eq_zero_iff _ (IsFractionRing.injective R F),
      Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]

lemma pderiv_proj_comm {K : Type} [Field K] {m n : ℕ} (ι : Fin m → Fin n)
    (hι : Function.Injective ι) :
    let π : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin m) K :=
      MvPolynomial.aeval (fun r : Fin n =>
        if h : ∃ i : Fin m, ι i = r then X (Classical.choose h) else 0)
    ∀ (i : Fin m) (b : MvPolynomial (Fin n) K),
      MvPolynomial.pderiv i (π b) = π (MvPolynomial.pderiv (ι i) b) := by
  classical
  intro π i b
  induction b using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p r ih =>
    simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, ih, π, aeval_X,
      MvPolynomial.pderiv_X]
    by_cases h : ∃ i' : Fin m, ι i' = r
    · let i' := Classical.choose h
      have hi' : ι i' = r := Classical.choose_spec h
      simp only [h, ↓reduceDIte, MvPolynomial.pderiv_X]
      by_cases hii : i = i'
      · subst hii
        rw [hi', Pi.single_eq_same, Pi.single_eq_same, map_one]
      · have hne : ι i ≠ r := fun he => hii (hι (he.trans hi'.symm))
        rw [Pi.single_eq_of_ne (Ne.symm hii), Pi.single_eq_of_ne (Ne.symm hne), map_zero]
    · have hne : ι i ≠ r := fun he => h ⟨i, he⟩
      simp only [h, ↓reduceDIte, map_zero, Pi.single_eq_of_ne (Ne.symm hne)]

lemma invGenOfCert {K F : Type} [Field K] [NumberField K] [Field F] [Algebra K F]
    (a : K) (z_test : A × P → Bool) (l : A)
    (test : ∀ q, z_test (l, q) = true ↔ SplitCert.H a q = 0)
    (p : P) (zs : List P)
    (hAbs : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (SplitCert.H a p)))
    (w : Fin 2 → F)
    (hwGen : IntermediateField.adjoin K (Set.range w) = ⊤)
    (hwKer : ∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ SplitCert.H a p ∣ q)
    (invC : FixedModelInverse.Cert)
    (hInv : FixedModelInverse.checkCert z_test (l, p, zs) invC = true) :
    let Z := fun i : Fin zs.length => MvPolynomial.aeval w (SplitCert.H a (zs.get i))
    ∃ j : Fin zs.length, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤ := by
  intro Z
  have hs := FixedModelInverse.soundCert a z_test l test p zs hAbs invC hInv
  rcases hs with ⟨hndvd, ⟨n, _, hsame0, hsame1, hsame2⟩, hspec⟩
  have hp0 : MvPolynomial.aeval w (SplitCert.H a p) = 0 := (hwKer _).mpr dvd_rfl
  have hsp := hspec F w hp0
  rcases hsp with ⟨hev2, hev0, hev1, hexj⟩
  have hd : MvPolynomial.aeval w (SplitCert.H a (FixedModelInverse.buildOut zs invC.2.1).1) ≠ 0 :=
    fun h0 => hndvd ((hwKer _).mp h0)
  obtain ⟨j, hZj⟩ := hexj hd
  refine ⟨j, hZj, ?_⟩
  let E := IntermediateField.adjoin K (Set.range (fun i : Fin zs.length => Z i / Z j))
  let f := fun i : Fin zs.length => Z i / Z j
  have hg0 := aeval_substT_same a w zs j hZj n (invC.2.1.getD 0 []) hsame0
  have hg1 := aeval_substT_same a w zs j hZj n (invC.2.1.getD 1 []) hsame1
  have hg2 := aeval_substT_same a w zs j hZj n (invC.2.1.getD 2 []) hsame2
  have hD_ne : MvPolynomial.aeval f (evalT a zs.length (invC.2.1.getD 2 [])) ≠ 0 := by
    intro h0
    apply hd
    change MvPolynomial.aeval w (SplitCert.H a (substT zs (invC.2.1.getD 2 []))) = 0
    rw [hg2, h0, mul_zero]
  have hZjn : (Z j) ^ n ≠ 0 := pow_ne_zero n hZj
  have hw0 : w 0 ∈ E := by
    apply (IntermediateField.mem_adjoin_range_iff K f (w 0)).mpr
    refine ⟨evalT a zs.length (invC.2.1.getD 0 []),
      evalT a zs.length (invC.2.1.getD 2 []), ?_⟩
    have h0eq : (Z j) ^ n * MvPolynomial.aeval f (evalT a zs.length (invC.2.1.getD 0 [])) =
        w 0 * ((Z j) ^ n * MvPolynomial.aeval f (evalT a zs.length (invC.2.1.getD 2 []))) := by
      rw [← hg0, ← hg2, FixedModelInverse.aeval_substT]
      exact hev0
    apply (eq_div_iff hD_ne).mpr
    exact mul_left_cancel₀ hZjn (by linear_combination -h0eq)
  have hw1 : w 1 ∈ E := by
    apply (IntermediateField.mem_adjoin_range_iff K f (w 1)).mpr
    refine ⟨evalT a zs.length (invC.2.1.getD 1 []),
      evalT a zs.length (invC.2.1.getD 2 []), ?_⟩
    have h1eq : (Z j) ^ n * MvPolynomial.aeval f (evalT a zs.length (invC.2.1.getD 1 [])) =
        w 1 * ((Z j) ^ n * MvPolynomial.aeval f (evalT a zs.length (invC.2.1.getD 2 []))) := by
      rw [← hg1, ← hg2, FixedModelInverse.aeval_substT]
      exact hev1
    apply (eq_div_iff hD_ne).mpr
    exact mul_left_cancel₀ hZjn (by linear_combination -h1eq)
  apply top_unique
  rw [← hwGen]
  apply IntermediateField.adjoin_le_iff.mpr
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hw0
  · exact hw1

theorem soundFull {K : Type} [Field K] [NumberField K] (a : K)
    (z_test : A × P → Bool) (l : A)
    (hmin : minpoly ℚ a = FieldSysCommon.pol l)
    (test : ∀ q, z_test (l, q) = true ↔ SplitCert.H a q = 0)
    (p : P)
    (hAbs : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (SplitCert.H a p)))
    (idx : ℕ) (hc : checkFull z_test (l, p) idx = true) :
    let zs : List P := dec (unp1 idx)
    ∃ (F : Type) (_hF : Field F) (_hK : Algebra K F) (w : Fin 2 → F),
      (IntermediateField.adjoin K (Set.range w) = ⊤ ∧
        (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ SplitCert.H a p ∣ q)) ∧
      (let Z := fun i : Fin zs.length => MvPolynomial.aeval w (SplitCert.H a (zs.get i))
        ∃ j : Fin zs.length, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤) ∧
      (let Z := fun i : Fin zs.length => MvPolynomial.aeval w (SplitCert.H a (zs.get i))
        ∀ j, Z j ≠ 0 →
          let y := fun i => Z i / Z j
          let L := AlgebraicClosure K
          ∃ B : List (MvPolynomial (Fin zs.length) K),
            (∀ b ∈ B, MvPolynomial.aeval y b = 0) ∧
            ∀ u : Fin zs.length → L, (∀ b ∈ B, MvPolynomial.aeval u b = 0) →
              let ker := fun v : Fin zs.length → L =>
                ∀ b ∈ B, ∑ i, MvPolynomial.aeval u (MvPolynomial.pderiv i b) * v i = 0
              ∀ v w : Fin zs.length → L, ker v → ker w → ∀ i k, v i * w k = v k * w i) := by
  intro zs
  let chartCodes : List ℕ := dec (unp2 (unp2 idx))
  simp only [checkFull, Bool.and_eq_true, List.all_eq_true] at hc
  rcases hc with ⟨hInv, hCharts⟩
  have hIrred : Irreducible (SplitCert.H a p) := RatCoverGeom.irred_of_map _ hAbs
  obtain ⟨F, hF, hK, w, hwGen, hwKer⟩ := exists_function_field (SplitCert.H a p) hIrred
  refine ⟨F, hF, hK, w, ⟨hwGen, hwKer⟩,
    invGenOfCert a z_test l test p zs hAbs w hwGen hwKer _ hInv, ?_⟩
  dsimp only
  intro j hZj
  let ccCode : ℕ := chartCodes.getD j.1 0
  let B : List T := dec (unp1 ccCode)
  let qs : List P := dec (unp1 (unp2 ccCode))
  have hcj : checkChart z_test l p zs j.1 ccCode = true :=
    hCharts j.1 (List.mem_range.mpr j.isLt)
  simp only [checkChart, checkChartRel, checkChartGrid, Bool.and_eq_true,
    decide_eq_true_eq, List.all_eq_true] at hcj
  rcases hcj with ⟨⟨_, hrels⟩, hnulls⟩
  have hBlt : ∀ b ∈ B, allLt zs.length b = true := by
    intro b hb
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hb
    have hrr := (hrels r (List.mem_range.mpr hr)).1
    rw [List.getD_eq_getElem B [] hr] at hrr
    exact hrr
  refine ⟨B.map (evalT a zs.length), ?_, ?_⟩
  · intro b' hb'
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hb'
    obtain ⟨r, hr, rfl⟩ := List.mem_iff_getElem.mp hb
    have hrr := (hrels r (List.mem_range.mpr hr)).2
    rw [List.getD_eq_getElem B [] hr] at hrr
    have heq : SplitCert.H a (substT zs (homogSelf j.1 (B[r]))) =
        SplitCert.H a (times p (qs.getD r [])) :=
      (FixedModelInverse.eqZ_iff a z_test l test _ _).mp hrr
    have hzero : MvPolynomial.aeval w
        (SplitCert.H a (substT zs (homogSelf j.1 (B[r])))) = 0 := by
      rw [heq, SplitCert.H_times, map_mul, (hwKer _).mpr dvd_rfl, zero_mul]
    rw [aeval_substT_homogSelf a w zs j hZj (B[r]) (hBlt _ (List.getElem_mem hr))] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (pow_ne_zero _ hZj)
  · intro u hu v' w' hv' hw' i k
    have hu' : ∀ b ∈ B, MvPolynomial.aeval u (evalT a zs.length b) = 0 := fun b hb =>
      hu _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    have hv'' : ∀ b ∈ B,
        ∑ r : Fin zs.length, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a zs.length b)) * v' r = 0 :=
      fun b hb => hv' _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    have hw'' : ∀ b ∈ B,
        ∑ r : Fin zs.length, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a zs.length b)) * w' r = 0 :=
      fun b hb => hw' _ (List.mem_map.mpr ⟨b, hb, rfl⟩)
    have hnik := hnulls i.1 (List.mem_range.mpr i.isLt) k.1 (List.mem_range.mpr k.isLt)
    exact soundNull a hmin B hBlt i k _ hnik u hu' v' w' hv'' hw''

set_option maxHeartbeats 800000 in
theorem completeFull {K : Type} [Field K] [NumberField K] (a : K)
    (z_test : A × P → Bool) (l : A)
    (hmin : minpoly ℚ a = FieldSysCommon.pol l)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (test : ∀ q, z_test (l, q) = true ↔ SplitCert.H a q = 0)
    (p : P)
    (hAbs : Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (SplitCert.H a p)))
    (hex : ∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F]
      (p : MvPolynomial (Fin 2) K) (w : Fin 2 → F),
      Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) →
      (IntermediateField.adjoin K (Set.range w) = ⊤ ∧
        (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ p ∣ q)) →
      ∃ (n : ℕ) (Z : Fin n → F),
        (∃ j : Fin n, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤) ∧
        ∀ j, Z j ≠ 0 → let y := fun i => Z i / Z j; let L := AlgebraicClosure K;
          ∃ B : List (MvPolynomial (Fin n) K),
            (∀ b ∈ B, MvPolynomial.aeval y b = 0) ∧
            ∀ u : Fin n → L, (∀ b ∈ B, MvPolynomial.aeval u b = 0) →
              let ker := fun v : Fin n → L =>
                ∀ b ∈ B, ∑ i, MvPolynomial.aeval u (MvPolynomial.pderiv i b) * v i = 0;
              ∀ v w : Fin n → L, ker v → ker w → ∀ i k, v i * w k = v k * w i) :
    ∃ idx : ℕ, checkFull z_test (l, p) idx = true := by
  classical
  have hIrred : Irreducible (SplitCert.H a p) := RatCoverGeom.irred_of_map _ hAbs
  obtain ⟨F, hF, hK, w, hwGen, hwKer⟩ := exists_function_field (SplitCert.H a p) hIrred
  obtain ⟨n, Z0, ⟨j0, hZj0, hZ0gen⟩, hZ0tan⟩ := hex K F (SplitCert.H a p) w hAbs ⟨hwGen, hwKer⟩
  have hratio : ∀ r : Fin n, ∃ N D : MvPolynomial (Fin 2) K,
      MvPolynomial.aeval w D ≠ 0 ∧ MvPolynomial.aeval w N = Z0 r * MvPolynomial.aeval w D := by
    intro r
    by_cases hr : Z0 r = 0
    · exact ⟨0, 1, by simp, by simp [hr]⟩
    · have hmem : Z0 r ∈ IntermediateField.adjoin K (Set.range w) := by rw [hwGen]; trivial
      obtain ⟨N, D, hND⟩ := (IntermediateField.mem_adjoin_range_iff K w (Z0 r)).mp hmem
      have hD : MvPolynomial.aeval w D ≠ 0 := by
        intro h0; rw [h0, div_zero] at hND; exact hr hND
      exact ⟨N, D, hD, ((eq_div_iff hD).mp hND).symm⟩
  let Npoly : Fin n → MvPolynomial (Fin 2) K := fun r => Classical.choose (hratio r)
  let Dpoly : Fin n → MvPolynomial (Fin 2) K := fun r => Classical.choose (Classical.choose_spec (hratio r))
  have hDne : ∀ r : Fin n, MvPolynomial.aeval w (Dpoly r) ≠ 0 :=
    fun r => (Classical.choose_spec (Classical.choose_spec (hratio r))).1
  have hND : ∀ r : Fin n, MvPolynomial.aeval w (Npoly r) = Z0 r * MvPolynomial.aeval w (Dpoly r) :=
    fun r => (Classical.choose_spec (Classical.choose_spec (hratio r))).2
  let Dprod : MvPolynomial (Fin 2) K := ∏ r : Fin n, Dpoly r
  have hDprod_ne : MvPolynomial.aeval w Dprod ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun r _ => hDne r
  let Qpoly : Fin n → MvPolynomial (Fin 2) K := fun r =>
    Npoly r * ∏ s ∈ Finset.univ.erase r, Dpoly s
  have hQeval : ∀ r : Fin n, MvPolynomial.aeval w (Qpoly r) = Z0 r * MvPolynomial.aeval w Dprod := by
    intro r
    simp only [Qpoly, Dprod, map_mul, map_prod, hND r]
    rw [mul_assoc, ← Finset.mul_prod_erase Finset.univ (fun s => MvPolynomial.aeval w (Dpoly s))
      (Finset.mem_univ r)]
  let S : Finset (Fin n) := Finset.univ.filter (fun r => Z0 r ≠ 0)
  let m : ℕ := S.card
  let e : Fin m ≃ S := S.equivFin.symm
  let ι : Fin m → Fin n := fun i => (e i).1
  have hι_inj : Function.Injective ι := fun i₁ i₂ h => e.injective (Subtype.ext h)
  have hι_nz : ∀ i : Fin m, Z0 (ι i) ≠ 0 := fun i => (Finset.mem_filter.mp (e i).2).2
  let qList : Fin m → P := fun i => Classical.choose (SplitCert.ontoH a ha (Qpoly (ι i)))
  have hqList : ∀ i : Fin m, SplitCert.H a (qList i) = Qpoly (ι i) :=
    fun i => Classical.choose_spec (SplitCert.ontoH a ha (Qpoly (ι i)))
  let zs : List P := List.ofFn qList
  have hzs_len : zs.length = m := List.length_ofFn
  let castFin : Fin zs.length ≃ Fin m := finCongr hzs_len
  let ι' : Fin zs.length → Fin n := fun i => ι (castFin i)
  have hι'_inj : Function.Injective ι' := hι_inj.comp castFin.injective
  have hZ_eq : ∀ i : Fin zs.length,
      MvPolynomial.aeval w (SplitCert.H a (zs.get i)) = Z0 (ι' i) * MvPolynomial.aeval w Dprod := by
    intro i
    have hget : zs.get i = qList (castFin i) := by
      simp [zs, castFin, List.get_eq_getElem]
      rfl
    rw [hget, hqList, hQeval]
  have hZ_nz : ∀ i : Fin zs.length, MvPolynomial.aeval w (SplitCert.H a (zs.get i)) ≠ 0 := by
    intro i
    rw [hZ_eq i]
    exact mul_ne_zero (hι_nz (castFin i)) hDprod_ne
  have hZ_ratio : ∀ i j : Fin zs.length,
      MvPolynomial.aeval w (SplitCert.H a (zs.get i)) /
        MvPolynomial.aeval w (SplitCert.H a (zs.get j)) = Z0 (ι' i) / Z0 (ι' j) := by
    intro i j
    rw [hZ_eq i, hZ_eq j, mul_div_mul_right _ _ hDprod_ne]
  have hj0S : j0 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hZj0⟩
  let j0' : Fin zs.length := castFin.symm (e.symm ⟨j0, hj0S⟩)
  have hι'j0 : ι' j0' = j0 := by
    simp [ι', j0', ι]
  have hZgen : IntermediateField.adjoin K (Set.range (fun i : Fin zs.length =>
      MvPolynomial.aeval w (SplitCert.H a (zs.get i)) /
        MvPolynomial.aeval w (SplitCert.H a (zs.get j0')))) = ⊤ := by
    apply top_unique
    rw [← hZ0gen]
    apply IntermediateField.adjoin_le_iff.mpr
    rintro _ ⟨r, rfl⟩
    dsimp only
    by_cases hr : Z0 r = 0
    · rw [hr, zero_div]
      exact zero_mem _
    · have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩
      let i' : Fin zs.length := castFin.symm (e.symm ⟨r, hrS⟩)
      have hι'i : ι' i' = r := by simp [ι', i', ι]
      apply IntermediateField.subset_adjoin
      refine ⟨i', ?_⟩
      dsimp only
      rw [hZ_ratio i' j0', hι'i, hι'j0]
  obtain ⟨invC, hInvC⟩ :=
    FixedModelInverse.completeCert a z_test l test ha p zs hAbs w hwKer j0' (hZ_nz j0') hZgen
  let π : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin zs.length) K :=
    MvPolynomial.aeval (fun r : Fin n =>
      if h : ∃ i : Fin zs.length, ι' i = r then X (Classical.choose h) else 0)
  have hchart_ex : ∀ j : Fin zs.length, ∃ ccCode : ℕ, checkChart z_test l p zs j.1 ccCode = true := by
    intro j
    obtain ⟨B0, hB0zero, hB0tan⟩ := hZ0tan (ι' j) (hι_nz (castFin j))
    let B : List T := B0.map (fun b => liftT a ha (π b))
    have hBlt : ∀ b ∈ B, allLt zs.length b = true := by
      intro b hb
      obtain ⟨b0, _, rfl⟩ := List.mem_map.mp hb
      exact allLt_liftT a ha _
    have hBeval_zero : ∀ b ∈ B,
        MvPolynomial.aeval (fun i : Fin zs.length =>
          MvPolynomial.aeval w (SplitCert.H a (zs.get i)) /
            MvPolynomial.aeval w (SplitCert.H a (zs.get j))) (evalT a zs.length b) = 0 := by
      intro b hb
      obtain ⟨b0, hb0, rfl⟩ := List.mem_map.mp hb
      rw [evalT_liftT]
      let y' := fun i : Fin zs.length =>
        MvPolynomial.aeval w (SplitCert.H a (zs.get i)) /
          MvPolynomial.aeval w (SplitCert.H a (zs.get j))
      have hcomp : (MvPolynomial.aeval y').comp π =
          MvPolynomial.aeval (fun r : Fin n => Z0 r / Z0 (ι' j)) := by
        ext r
        simp only [AlgHom.comp_apply, π, aeval_X]
        split_ifs with h
        · have hi := Classical.choose_spec h
          rw [aeval_X]
          dsimp only [y']
          rw [hZ_ratio, hi]
        · have hr0 : Z0 r = 0 := by
            by_contra hrne
            have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrne⟩
            exact h ⟨castFin.symm (e.symm ⟨r, hrS⟩), by simp [ι', ι]⟩
          rw [map_zero, hr0, zero_div]
      change ((MvPolynomial.aeval y').comp π) b0 = 0
      rw [hcomp]
      exact hB0zero b0 hb0
    have hq_ex : ∀ r : Fin B.length, ∃ q : P,
        RatCoverCert.eqZ z_test l
          (substT zs (homogSelf j.1 (B.getD r.1 []))) (times p q) = true := by
      intro r
      have hr : r.1 < B.length := r.isLt
      have hbr : B.getD r.1 [] = B[r.1] := List.getD_eq_getElem _ _ hr
      have h0 : MvPolynomial.aeval w
          (SplitCert.H a (substT zs (homogSelf j.1 (B[r.1])))) = 0 := by
        rw [aeval_substT_homogSelf a w zs j (hZ_nz j) (B[r.1]) (hBlt _ (List.getElem_mem hr)),
          hBeval_zero _ (List.getElem_mem hr), mul_zero]
      obtain ⟨Q, hQ⟩ := (hwKer _).mp h0
      obtain ⟨q, hq⟩ := SplitCert.ontoH a ha Q
      refine ⟨q, ?_⟩
      rw [hbr, FixedModelInverse.eqZ_iff a z_test l test, SplitCert.H_times, hq]
      exact hQ
    let qs : List P := List.ofFn (fun r : Fin B.length => Classical.choose (hq_ex r))
    have hBtan : let L := AlgebraicClosure K
        ∀ u : Fin zs.length → L, (∀ b ∈ B, MvPolynomial.aeval u (evalT a zs.length b) = 0) →
        ∀ v' w' : Fin zs.length → L,
          (∀ b ∈ B, ∑ r : Fin zs.length, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a zs.length b)) * v' r = 0) →
          (∀ b ∈ B, ∑ r : Fin zs.length, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a zs.length b)) * w' r = 0) →
          ∀ i k, v' i * w' k = v' k * w' i := by
      intro L u hu v' w' hv' hw' i k
      let extF (f : Fin zs.length → L) : Fin n → L := fun r =>
        if h : ∃ i' : Fin zs.length, ι' i' = r then f (Classical.choose h) else 0
      have hext_at (f : Fin zs.length → L) (i' : Fin zs.length) : extF f (ι' i') = f i' := by
        have h : ∃ j' : Fin zs.length, ι' j' = ι' i' := ⟨i', rfl⟩
        simp only [extF, h, ↓reduceDIte]
        congr 1
        exact hι'_inj (Classical.choose_spec h)
      have hcomp_u : (MvPolynomial.aeval u).comp π = MvPolynomial.aeval (extF u) := by
        ext r
        simp only [AlgHom.comp_apply, π, aeval_X, extF]
        split_ifs <;> simp
      have hu0 : ∀ b0 ∈ B0, MvPolynomial.aeval (extF u) b0 = 0 := by
        intro b0 hb0
        have hb := hu (liftT a ha (π b0)) (List.mem_map.mpr ⟨b0, hb0, rfl⟩)
        rw [evalT_liftT] at hb
        rw [← hcomp_u]
        exact hb
      have hker_lift : ∀ (f : Fin zs.length → L),
          (∀ b ∈ B, ∑ r : Fin zs.length, MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a zs.length b)) * f r = 0) →
          ∀ b0 ∈ B0, ∑ r : Fin n, MvPolynomial.aeval (extF u) (MvPolynomial.pderiv r b0) * extF f r = 0 := by
        intro f hf b0 hb0
        have hsub : ∑ r : Fin n, MvPolynomial.aeval (extF u) (MvPolynomial.pderiv r b0) * extF f r =
            ∑ r ∈ Finset.univ.image ι',
              MvPolynomial.aeval (extF u) (MvPolynomial.pderiv r b0) * extF f r := by
          symm
          apply Finset.sum_subset (Finset.subset_univ _)
          intro r _ hr
          have hnex : ¬ ∃ i' : Fin zs.length, ι' i' = r := by
            rintro ⟨i', hi'⟩
            exact hr (Finset.mem_image.mpr ⟨i', Finset.mem_univ _, hi'⟩)
          simp [extF, hnex]
        rw [hsub, Finset.sum_image (fun x _ y _ h => hι'_inj h)]
        have hcongr : ∑ r : Fin zs.length,
              MvPolynomial.aeval (extF u) (MvPolynomial.pderiv (ι' r) b0) * extF f (ι' r) =
            ∑ r : Fin zs.length,
              MvPolynomial.aeval u (MvPolynomial.pderiv r (evalT a zs.length (liftT a ha (π b0)))) * f r := by
          apply Finset.sum_congr rfl
          intro r _
          rw [hext_at, evalT_liftT, pderiv_proj_comm ι' hι'_inj r b0, ← hcomp_u]
          rfl
        rw [hcongr]
        exact hf (liftT a ha (π b0)) (List.mem_map.mpr ⟨b0, hb0, rfl⟩)
      have hres := hB0tan (extF u) hu0 (extF v') (extF w') (hker_lift v' hv') (hker_lift w' hw') (ι' i) (ι' k)
      rwa [hext_at, hext_at, hext_at, hext_at] at hres
    have hnull_ex : ∀ idx : Fin (zs.length * zs.length),
        ∃ ncCode : ℕ, checkNull l zs.length B (idx.1 / zs.length) (idx.1 % zs.length) ncCode = true := by
      intro idx
      have hmpos : 0 < zs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt
      have hi : idx.1 / zs.length < zs.length := Nat.div_lt_of_lt_mul idx.isLt
      have hk : idx.1 % zs.length < zs.length := Nat.mod_lt _ hmpos
      exact completeNull a hmin ha B hBlt hBtan ⟨idx.1 / zs.length, hi⟩ ⟨idx.1 % zs.length, hk⟩
    let ncCodes : List ℕ := List.ofFn (fun idx => Classical.choose (hnull_ex idx))
    let ccCode : ℕ := Nat.pair (enc B) (Nat.pair (enc qs) (enc ncCodes))
    refine ⟨ccCode, ?_⟩
    simp only [checkChart, checkChartRel, checkChartGrid, ccCode, unp1_pair, unp2_pair, dec_enc,
      Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    refine ⟨⟨by simp [qs], ?_⟩, ?_⟩
    · intro r hr
      have hr' : r < B.length := List.mem_range.mp hr
      refine ⟨?_, ?_⟩
      · rw [List.getD_eq_getElem _ _ hr']
        exact hBlt _ (List.getElem_mem hr')
      · rw [getD_ofFn _ [] r hr']
        exact Classical.choose_spec (hq_ex ⟨r, hr'⟩)
    · intro i hi k hk
      have hi' : i < zs.length := List.mem_range.mp hi
      have hk' : k < zs.length := List.mem_range.mp hk
      have hidx : i * zs.length + k < zs.length * zs.length := by
        calc i * zs.length + k < i * zs.length + zs.length := Nat.add_lt_add_left hk' _
          _ = (i + 1) * zs.length := by ring
          _ ≤ zs.length * zs.length := Nat.mul_le_mul_right _ hi'
      rw [getD_ofFn _ 0 (i * zs.length + k) hidx]
      have hspec := Classical.choose_spec (hnull_ex ⟨i * zs.length + k, hidx⟩)
      have hmpos : 0 < zs.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hi'
      have hdiv : (i * zs.length + k) / zs.length = i := by
        rw [Nat.mul_comm, Nat.mul_add_div hmpos, Nat.div_eq_of_lt hk', Nat.add_zero]
      have hmod : (i * zs.length + k) % zs.length = k := by
        rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hk']
      simpa [hdiv, hmod] using hspec
  let chartCodes : List ℕ := List.ofFn (fun j : Fin zs.length => Classical.choose (hchart_ex j))
  let idx : ℕ := Nat.pair (enc zs) (Nat.pair (enc invC) (enc chartCodes))
  refine ⟨idx, ?_⟩
  simp only [checkFull, idx, unp1_pair, unp2_pair, dec_enc, Bool.and_eq_true, List.all_eq_true]
  refine ⟨hInvC, fun j hj => ?_⟩
  have hj' : j < zs.length := List.mem_range.mp hj
  rw [getD_ofFn _ 0 j hj']
  exact Classical.choose_spec (hchart_ex ⟨j, hj'⟩)

end

end Algebra

end TangentCertEnum

theorem Conjectures.CenterManuscripts.FieldTangentCertificateEnumeration : (by
  classical
  exact (∀ (K F : Type) [Field K] [NumberField K] [Field F] [Algebra K F] (p : MvPolynomial (Fin 2) K) (w : Fin 2 → F), Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) p) → (IntermediateField.adjoin K (Set.range w) = ⊤ ∧ (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ p ∣ q)) → ∃ (n : ℕ) (Z : Fin n → F), (∃ j : Fin n, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤) ∧ ∀ j, Z j ≠ 0 → let y := fun i => Z i / Z j; let L := AlgebraicClosure K; ∃ B : List (MvPolynomial (Fin n) K), (∀ b ∈ B, MvPolynomial.aeval y b = 0) ∧ ∀ u : Fin n → L, (∀ b ∈ B, MvPolynomial.aeval u b = 0) → let ker := fun v : Fin n → L => ∀ b ∈ B, ∑ i, MvPolynomial.aeval u (MvPolynomial.pderiv i b) * v i = 0; ∀ v w : Fin n → L, ker v → ker w → ∀ i k, v i * w k = v k * w i) → (let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let H := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => let h : MvPolynomial (Fin 2) K := (p.map (fun t => MvPolynomial.C (val a t.1) * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum; h; ∃ test : A × P → ℕ → Option (List P), Computable₂ test ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ p : P, Irreducible (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p)) → (∃ i z, z ∈ test (l,p) i) ∧ ∀ i z, z ∈ test (l,p) i → ∃ (F : Type) (_hF : Field F) (_hK : Algebra K F) (w : Fin 2 → F), (IntermediateField.adjoin K (Set.range w) = ⊤ ∧ (∀ q : MvPolynomial (Fin 2) K, MvPolynomial.aeval w q = 0 ↔ H a p ∣ q)) ∧ (let Z := fun i : Fin z.length => MvPolynomial.aeval w (H a (z.get i)); ∃ j : Fin z.length, Z j ≠ 0 ∧ IntermediateField.adjoin K (Set.range (fun i => Z i / Z j)) = ⊤) ∧ (let Z := fun i : Fin z.length => MvPolynomial.aeval w (H a (z.get i)); ∀ j, Z j ≠ 0 → let y := fun i => Z i / Z j; let L := AlgebraicClosure K; ∃ B : List (MvPolynomial (Fin z.length) K), (∀ b ∈ B, MvPolynomial.aeval y b = 0) ∧ ∀ u : Fin z.length → L, (∀ b ∈ B, MvPolynomial.aeval u b = 0) → let ker := fun v : Fin z.length → L => ∀ b ∈ B, ∑ i, MvPolynomial.aeval u (MvPolynomial.pderiv i b) * v i = 0; ∀ v w : Fin z.length → L, ker v → ker w → ∀ i k, v i * w k = v k * w i))) := by
  classical
  intro hex A P pol valid val H
  obtain ⟨z_test, cz, tz⟩ := SplitCert.identTest
  refine ⟨TangentCertEnum.runTest z_test, TangentCertEnum.runTestC cz, ?_⟩
  intro K _ _ a l hl p hAbs
  have htest : ∀ q : P, z_test (l, q) = true ↔ SplitCert.H a q = 0 := tz K a l hl
  constructor
  · obtain ⟨idx, hidx⟩ := TangentCertEnum.completeFull a z_test l hl.1 hl.2 htest p hAbs hex
    refine ⟨idx, TangentCertEnum.dec (TangentCertEnum.unp1 idx), ?_⟩
    simp [TangentCertEnum.runTest, hidx]
  · intro i z hz
    simp only [TangentCertEnum.runTest] at hz
    cases hchk : TangentCertEnum.checkFull z_test (l, p) i with
    | false => simp [hchk] at hz
    | true =>
      simp only [hchk, Bool.cond_true, Option.mem_def, Option.some.injEq] at hz
      subst hz
      exact TangentCertEnum.soundFull a z_test l hl.1 htest p hAbs i hchk
