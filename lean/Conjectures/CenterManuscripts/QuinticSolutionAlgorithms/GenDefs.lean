import Mathlib
import Conjectures.CenterManuscripts.QuinticSolutionAlgorithms.CircuitComp

namespace QuinticSolAlg

/-! ## Exact integer division by the monic polynomial `X^d + 10` -/

def divModJqStep (d : ℕ) (qr : List ℤ × List ℤ) (a : ℤ) : List ℤ × List ℤ :=
  let r1 := a :: qr.2
  let c := r1[d]?.getD 0
  let rnew := (List.range d).map fun i =>
    bif decide (i = 0) then a - 10 * c else r1[i]?.getD 0
  (c :: qr.1, rnew)

def divModJq (d : ℕ) (p : List ℤ) : List ℤ × List ℤ :=
  p.reverse.foldl (divModJqStep d) ([], [])

lemma primrec_divModJqStep :
    Primrec (fun x : (ℕ × (List ℤ × List ℤ)) × ℤ => divModJqStep x.1.1 x.1.2 x.2) := by
  have hd : Primrec (fun x : (ℕ × (List ℤ × List ℤ)) × ℤ => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hq : Primrec (fun x : (ℕ × (List ℤ × List ℤ)) × ℤ => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hr : Primrec (fun x : (ℕ × (List ℤ × List ℤ)) × ℤ => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have ha : Primrec (fun x : (ℕ × (List ℤ × List ℤ)) × ℤ => x.2) := Primrec.snd
  have hr1 : Primrec (fun x : (ℕ × (List ℤ × List ℤ)) × ℤ => x.2 :: x.1.2.2) :=
    Primrec.list_cons.comp ha hr
  have hc : Primrec (fun x : (ℕ × (List ℤ × List ℤ)) × ℤ => (x.2 :: x.1.2.2)[x.1.1]?.getD 0) :=
    primrec_list_getElem?_getD hr1 hd (Primrec.const (0 : ℤ))
  have hbody : Primrec₂ (fun (x : (ℕ × (List ℤ × List ℤ)) × ℤ) (i : ℕ) =>
      bif decide (i = 0) then x.2 - 10 * (x.2 :: x.1.2.2)[x.1.1]?.getD 0
      else (x.2 :: x.1.2.2)[i]?.getD 0) := by
    refine Primrec.cond
      (primrec_decide_eq.comp Primrec.snd (Primrec.const 0)) ?_ ?_
    · exact primrec_int_sub.comp (ha.comp Primrec.fst)
        (primrec_int_mul.comp (Primrec.const (10 : ℤ)) (hc.comp Primrec.fst))
    · exact primrec_list_getElem?_getD (hr1.comp Primrec.fst) Primrec.snd (Primrec.const (0 : ℤ))
  exact (Primrec.pair
    (Primrec.list_cons.comp hc hq)
    (Primrec.list_map (Primrec.list_range.comp hd) hbody)).of_eq fun _ => rfl

lemma primrec_divModJq : Primrec₂ divModJq := by
  have hstep : Primrec₂ (fun (p : ℕ × List ℤ) (acc : (List ℤ × List ℤ) × ℤ) =>
      divModJqStep p.1 acc.1 acc.2) :=
    (primrec_divModJqStep.comp
      (Primrec.pair (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd))).to₂
  exact (Primrec.list_foldl
    (Primrec.list_reverse.comp Primrec.snd)
    (Primrec.const (([] : List ℤ), ([] : List ℤ)))
    hstep).of_eq fun _ => by unfold divModJq; rfl

/-! ## Finite monomial basis and scaled jet polynomials -/

def JqPolyCode (d : ℕ) : List ℤ :=
  polyAdd [10] (polyPow [0, 1] d)

def gJetPoly (d : ℕ) : List ℤ :=
  let j := JqPolyCode d
  polyAdd (polySub [4] (polyScale 2 j)) (polyMul j j)

def fJetPoly (d i : ℕ) : List ℤ :=
  let j := JqPolyCode d
  let x3 := polyPow [0, 1] (natPow 3 i)
  polyAdd (polySub [1] (polyMul (polyScale 2 x3) j))
    (polyMul (polyScale 4 (polyMul x3 x3)) (polyMul j j))

def monIndex (N : ℕ) : List (ℕ × (ℕ × List ℕ)) :=
  (List.range (3 * ddCode N)).flatMap fun a =>
    (List.range 3).flatMap fun b =>
      (allTuples 3 N).map fun cs => (a, b, cs)

def monFrac (N : ℕ) (idx : ℕ × (ℕ × List ℕ)) : List ℤ × List ℤ :=
  let num := polyPow [0, 1] idx.1
  let denG := polyPow (GGCode N) idx.2.1
  let denF := (List.range N).foldl
    (fun acc i => polyMul acc (polyPow (FFCode N i) (idx.2.2[i]?.getD 0)))
    [1]
  (num, polyMul denG denF)

def monJetScaled (N : ℕ) (idx : ℕ × (ℕ × List ℕ)) : List ℤ :=
  let d := ddCode N
  let pX := polyScale (Int.ofNat (natPow 17 (3 * d - idx.1))) (polyPow [0, 1] idx.1)
  let pG := polyScale (Int.ofNat (natPow 8 (2 - idx.2.1))) (polyPow (gJetPoly d) idx.2.1)
  let pF := (List.range N).foldl
    (fun acc i => polyMul acc (polyPow (fJetPoly d i) (idx.2.2[i]?.getD 0)))
    [1]
  polyMul (polyMul pX pG) pF

def monJetDigits (N : ℕ) (idx : ℕ × (ℕ × List ℕ)) : (List ℤ × List ℤ) × List ℤ :=
  let d := ddCode N
  let p := monJetScaled N idx
  let qr0 := divModJq d p
  let qr1 := divModJq d qr0.1
  let qr2 := divModJq d qr1.1
  ((qr0.2, qr1.2), qr2.2)

def gateRow (digs : List ((List ℤ × List ℤ) × List ℤ)) (g : RawGate) : List ℤ :=
  bif decide (g.1 = 0) then
    digs.map fun d3 => d3.2[natPow 3 g.2.1]?.getD 0 + 8 * g.2.2.2.2 * d3.2[0]?.getD 0
  else bif decide (g.1 = 1) then
    digs.map fun d3 =>
      d3.2[natPow 3 g.2.1]?.getD 0 - d3.2[natPow 3 g.2.2.1]?.getD 0 -
        d3.2[natPow 3 g.2.2.2.1]?.getD 0
  else bif decide (g.1 = 2) then
    digs.map fun d3 => 2 * d3.2[natPow 3 g.2.1]?.getD 0 + d3.2[2 * natPow 3 g.2.2.1]?.getD 0
  else bif decide (g.1 = 3) then
    digs.map fun d3 =>
      4 * d3.2[natPow 3 g.2.1]?.getD 0 + d3.2[natPow 3 g.2.2.1 + natPow 3 g.2.2.2.1]?.getD 0
  else
    digs.map fun _ => (0 : ℤ)

def constraintMat (s : Sys) : List (List ℤ) :=
  let cs := compileSys s
  let N := cs.1.1
  let d := ddCode N
  let digs := (monIndex N).map (monJetDigits N)
  let r0Rows := (List.range (d - 1)).map fun t =>
    digs.map fun d3 => d3.1.1[t + 1]?.getD 0
  let r1Rows := (List.range d).map fun t =>
    digs.map fun d3 => d3.1.2[t]?.getD 0
  let gRows := cs.1.2.map (gateRow digs)
  let wRows := cs.2.map fun w =>
    digs.map fun d3 => d3.2[natPow 3 w]?.getD 0
  r0Rows ++ r1Rows ++ gRows ++ wRows

/-! ## Computable generator list `gen : Sys → List (List ℤ × List ℤ)` -/

def Y0Code (N : ℕ) : List ℤ × List ℤ :=
  YofCode (uCode N [])

def lamCode (N : ℕ) : List ℤ × List ℤ :=
  fracAdd (fracMul ([6], [1]) (Y0Code N)) ([5], [1])

def ginvCode (N : ℕ) : List ℤ × List ℤ :=
  ([1], GGCode N)

def JbCode (N : ℕ) : List ℤ × List ℤ :=
  (JJCode N, [1])

def z0Code (N : ℕ) : List ℤ × List ℤ :=
  fracAdd
    (fracAdd (ginvCode N) (fracMul (JbCode N) (fracPow (ginvCode N) 2)))
    (fracMul (fracPow (JbCode N) 2) (fracPow (ginvCode N) 3))

def aXCode (N : ℕ) : List ℤ × List ℤ :=
  fracPow
    (fracAdd (polyPow [0, 1] (ddCode N), [1])
      (fracMul ([10], [1]) (fracPow (lamCode N) (ddCode N))))
    3

def aGCode (N : ℕ) : List ℤ × List ℤ :=
  fracPow (fracSub (ginvCode N) (z0Code N)) 3

def aFCode (N i : ℕ) : List ℤ × List ℤ :=
  fracPow (fracSub ([1], FFCode N i) ([1], [1])) 3

def SgenCode (N : ℕ) : List (List ℤ × List ℤ) :=
  [Y0Code N, z0Code N, aXCode N, aGCode N] ++ (List.range N).map (aFCode N)

def IgenCode (N : ℕ) : List (List ℤ × List ℤ) :=
  [fracAdd (fracMul ([17], [1]) (Y0Code N)) ([14], [1]),
   fracSub (fracMul ([2], [1]) (z0Code N)) ([1], [1]),
   aXCode N, aGCode N] ++ (List.range N).map (aFCode N)

def idealGens (N : ℕ) : List (List ℤ × List ℤ) :=
  (IgenCode N).flatMap fun h => (monIndex N).map fun idx => fracMul h (monFrac N idx)

def linCombFrac (N : ℕ) (mons : List (ℕ × (ℕ × List ℕ))) (coeffs : List ℤ) : List ℤ × List ℤ :=
  (List.range mons.length).foldl
    (fun acc j =>
      fracAdd acc (fracMul ([coeffs[j]?.getD 0], [1]) (monFrac N (mons[j]?.getD (0, 0, [])))))
    ([0], [1])

def kerGens (s : Sys) : List (List ℤ × List ℤ) :=
  let N := compiledN s
  let mons := monIndex N
  (intKernelGens mons.length (constraintMat s)).map (linCombFrac N mons)

def gen (s : Sys) : List (List ℤ × List ℤ) :=
  SgenCode (compiledN s) ++ idealGens (compiledN s) ++ kerGens s

/-! ## `Primrec` proofs for `gen` -/

lemma primrec_JqPolyCode : Primrec JqPolyCode :=
  primrec_polyAdd.comp (Primrec.const ([10] : List ℤ))
    (primrec_polyPow.comp (Primrec.const ([0, 1] : List ℤ)) Primrec.id)

lemma primrec_gJetPoly : Primrec gJetPoly :=
  primrec_polyAdd.comp
    (primrec_polySub.comp (Primrec.const ([4] : List ℤ))
      (primrec_polyScale.comp (Primrec.const (2 : ℤ)) primrec_JqPolyCode))
    (primrec_polyMul.comp primrec_JqPolyCode primrec_JqPolyCode)

lemma primrec_fJetPoly : Primrec₂ fJetPoly := by
  have hj : Primrec (fun p : ℕ × ℕ => JqPolyCode p.1) := primrec_JqPolyCode.comp Primrec.fst
  have hx3 : Primrec (fun p : ℕ × ℕ => polyPow [0, 1] (natPow 3 p.2)) :=
    primrec_polyPow.comp (Primrec.const ([0, 1] : List ℤ))
      (primrec_natPow.comp (Primrec.const 3) Primrec.snd)
  exact (primrec_polyAdd.comp
    (primrec_polySub.comp (Primrec.const ([1] : List ℤ))
      (primrec_polyMul.comp (primrec_polyScale.comp (Primrec.const (2 : ℤ)) hx3) hj))
    (primrec_polyMul.comp
      (primrec_polyScale.comp (Primrec.const (4 : ℤ)) (primrec_polyMul.comp hx3 hx3))
      (primrec_polyMul.comp hj hj))).to₂

lemma primrec_monIndex : Primrec monIndex := by
  have hinner : Primrec₂ (fun (p : ℕ × ℕ) (b : ℕ) =>
      (allTuples 3 p.1).map fun cs => (p.2, b, cs)) := by
    have hmap : Primrec (fun q : (ℕ × ℕ) × ℕ =>
        (allTuples 3 q.1.1).map fun cs => (q.1.2, q.2, cs)) :=
      Primrec.list_map
        (primrec_allTuples.comp (Primrec.const 3) (Primrec.fst.comp Primrec.fst))
        (Primrec.pair (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂
    exact hmap.to₂
  have hmid : Primrec₂ (fun (N : ℕ) (a : ℕ) =>
      (List.range 3).flatMap fun b => (allTuples 3 N).map fun cs => (a, b, cs)) :=
    (primrec_list_flatMap (Primrec.const (List.range 3)) hinner).to₂
  exact (primrec_list_flatMap
    (Primrec.list_range.comp (Primrec.nat_mul.comp (Primrec.const 3) primrec_ddCode))
    hmid).of_eq fun _ => rfl

lemma primrec_monFrac : Primrec₂ monFrac := by
  have hnum : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) => polyPow [0, 1] p.2.1) :=
    primrec_polyPow.comp (Primrec.const ([0, 1] : List ℤ)) (Primrec.fst.comp Primrec.snd)
  have hdenG : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) => polyPow (GGCode p.1) p.2.2.1) :=
    primrec_polyPow.comp (primrec_GGCode.comp Primrec.fst)
      (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hstep : Primrec₂ (fun (p : ℕ × (ℕ × (ℕ × List ℕ))) (acc : List ℤ × ℕ) =>
      polyMul acc.1 (polyPow (FFCode p.1 acc.2) (p.2.2.2[acc.2]?.getD 0))) :=
    (primrec_polyMul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_polyPow.comp
        (primrec_FFCode.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (primrec_list_getElem?_getD
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd)
          (Primrec.const 0)))).to₂
  have hdenF : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) =>
      (List.range p.1).foldl
        (fun acc i => polyMul acc (polyPow (FFCode p.1 i) (p.2.2.2[i]?.getD 0)))
        [1]) :=
    Primrec.list_foldl (Primrec.list_range.comp Primrec.fst) (Primrec.const ([1] : List ℤ)) hstep
  exact (Primrec.pair hnum (primrec_polyMul.comp hdenG hdenF)).of_eq fun _ => rfl

lemma primrec_monJetScaled : Primrec₂ monJetScaled := by
  have hd : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) => ddCode p.1) :=
    primrec_ddCode.comp Primrec.fst
  have ha : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) => p.2.1) := Primrec.fst.comp Primrec.snd
  have hb : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hpX : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) =>
      polyScale (Int.ofNat (natPow 17 (3 * ddCode p.1 - p.2.1))) (polyPow [0, 1] p.2.1)) :=
    primrec_polyScale.comp
      (primrec_int_ofNat.comp
        (primrec_natPow.comp (Primrec.const 17)
          (Primrec.nat_sub.comp (Primrec.nat_mul.comp (Primrec.const 3) hd) ha)))
      (primrec_polyPow.comp (Primrec.const ([0, 1] : List ℤ)) ha)
  have hpG : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) =>
      polyScale (Int.ofNat (natPow 8 (2 - p.2.2.1))) (polyPow (gJetPoly (ddCode p.1)) p.2.2.1)) :=
    primrec_polyScale.comp
      (primrec_int_ofNat.comp
        (primrec_natPow.comp (Primrec.const 8)
          (Primrec.nat_sub.comp (Primrec.const 2) hb)))
      (primrec_polyPow.comp (primrec_gJetPoly.comp hd) hb)
  have hstep : Primrec₂ (fun (p : ℕ × (ℕ × (ℕ × List ℕ))) (acc : List ℤ × ℕ) =>
      polyMul acc.1 (polyPow (fJetPoly (ddCode p.1) acc.2) (p.2.2.2[acc.2]?.getD 0))) :=
    (primrec_polyMul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_polyPow.comp
        (primrec_fJetPoly.comp (hd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (primrec_list_getElem?_getD
          (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp Primrec.snd)
          (Primrec.const 0)))).to₂
  have hpF : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) =>
      (List.range p.1).foldl
        (fun acc i => polyMul acc (polyPow (fJetPoly (ddCode p.1) i) (p.2.2.2[i]?.getD 0)))
        [1]) :=
    Primrec.list_foldl (Primrec.list_range.comp Primrec.fst) (Primrec.const ([1] : List ℤ)) hstep
  exact (primrec_polyMul.comp (primrec_polyMul.comp hpX hpG) hpF).of_eq fun _ => rfl

lemma primrec_monJetDigits : Primrec₂ monJetDigits := by
  have hd : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) => ddCode p.1) :=
    primrec_ddCode.comp Primrec.fst
  have hqr0 : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) =>
      divModJq (ddCode p.1) (monJetScaled p.1 p.2)) :=
    primrec_divModJq.comp hd primrec_monJetScaled
  have hqr1 : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) =>
      divModJq (ddCode p.1) (divModJq (ddCode p.1) (monJetScaled p.1 p.2)).1) :=
    primrec_divModJq.comp hd (Primrec.fst.comp hqr0)
  have hqr2 : Primrec (fun p : ℕ × (ℕ × (ℕ × List ℕ)) =>
      divModJq (ddCode p.1)
        (divModJq (ddCode p.1) (divModJq (ddCode p.1) (monJetScaled p.1 p.2)).1).1) :=
    primrec_divModJq.comp hd (Primrec.fst.comp hqr1)
  exact (Primrec.pair (Primrec.pair (Primrec.snd.comp hqr0) (Primrec.snd.comp hqr1))
    (Primrec.snd.comp hqr2)).of_eq fun _ => rfl

lemma primrec_gateRow : Primrec₂ gateRow := by
  have hdigs : Primrec (fun p : List ((List ℤ × List ℤ) × List ℤ) × RawGate => p.1) := Primrec.fst
  have hg : Primrec (fun p : List ((List ℤ × List ℤ) × List ℤ) × RawGate => p.2) := Primrec.snd
  have htag : Primrec (fun p : List ((List ℤ × List ℤ) × List ℤ) × RawGate => p.2.1) :=
    Primrec.fst.comp hg
  have hk : Primrec (fun p : List ((List ℤ × List ℤ) × List ℤ) × RawGate => p.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hg)
  have hi : Primrec (fun p : List ((List ℤ × List ℤ) × List ℤ) × RawGate => p.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hg))
  have hj : Primrec (fun p : List ((List ℤ × List ℤ) × List ℤ) × RawGate => p.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hg)))
  have hc : Primrec (fun p : List ((List ℤ × List ℤ) × List ℤ) × RawGate => p.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hg)))
  have hr2 : Primrec (fun q : (List ((List ℤ × List ℤ) × List ℤ) × RawGate) ×
      ((List ℤ × List ℤ) × List ℤ) => q.2.2) :=
    Primrec.snd.comp Primrec.snd
  have h3k : Primrec (fun q : (List ((List ℤ × List ℤ) × List ℤ) × RawGate) ×
      ((List ℤ × List ℤ) × List ℤ) => natPow 3 q.1.2.2.1) :=
    primrec_natPow.comp (Primrec.const 3) (hk.comp Primrec.fst)
  have h3i : Primrec (fun q : (List ((List ℤ × List ℤ) × List ℤ) × RawGate) ×
      ((List ℤ × List ℤ) × List ℤ) => natPow 3 q.1.2.2.2.1) :=
    primrec_natPow.comp (Primrec.const 3) (hi.comp Primrec.fst)
  have h3j : Primrec (fun q : (List ((List ℤ × List ℤ) × List ℤ) × RawGate) ×
      ((List ℤ × List ℤ) × List ℤ) => natPow 3 q.1.2.2.2.2.1) :=
    primrec_natPow.comp (Primrec.const 3) (hj.comp Primrec.fst)
  refine (Primrec.cond (primrec_decide_eq.comp htag (Primrec.const 0)) ?_ ?_).of_eq fun _ => rfl
  · exact Primrec.list_map hdigs
      (primrec_int_add.comp
        (primrec_list_getElem?_getD hr2 h3k (Primrec.const (0 : ℤ)))
        (primrec_int_mul.comp
          (primrec_int_mul.comp (Primrec.const (8 : ℤ)) (hc.comp Primrec.fst))
          (primrec_list_getElem?_getD hr2 (Primrec.const 0) (Primrec.const (0 : ℤ))))).to₂
  · refine Primrec.cond (primrec_decide_eq.comp htag (Primrec.const 1)) ?_ ?_
    · exact Primrec.list_map hdigs
        (primrec_int_sub.comp
          (primrec_int_sub.comp
            (primrec_list_getElem?_getD hr2 h3k (Primrec.const (0 : ℤ)))
            (primrec_list_getElem?_getD hr2 h3i (Primrec.const (0 : ℤ))))
          (primrec_list_getElem?_getD hr2 h3j (Primrec.const (0 : ℤ)))).to₂
    · refine Primrec.cond (primrec_decide_eq.comp htag (Primrec.const 2)) ?_ ?_
      · exact Primrec.list_map hdigs
          (primrec_int_add.comp
            (primrec_int_mul.comp (Primrec.const (2 : ℤ))
              (primrec_list_getElem?_getD hr2 h3k (Primrec.const (0 : ℤ))))
            (primrec_list_getElem?_getD hr2
              (Primrec.nat_mul.comp (Primrec.const 2) h3i)
              (Primrec.const (0 : ℤ)))).to₂
      · refine Primrec.cond (primrec_decide_eq.comp htag (Primrec.const 3)) ?_ ?_
        · exact Primrec.list_map hdigs
            (primrec_int_add.comp
              (primrec_int_mul.comp (Primrec.const (4 : ℤ))
                (primrec_list_getElem?_getD hr2 h3k (Primrec.const (0 : ℤ))))
              (primrec_list_getElem?_getD hr2
                (Primrec.nat_add.comp h3i h3j)
                (Primrec.const (0 : ℤ)))).to₂
        · exact Primrec.list_map hdigs (Primrec.const (0 : ℤ)).to₂

lemma primrec_constraintMat : Primrec constraintMat := by
  have hcs : Primrec compileSys := primrec_compileSys
  have hN : Primrec (fun s : Sys => (compileSys s).1.1) :=
    Primrec.fst.comp (Primrec.fst.comp hcs)
  have hd : Primrec (fun s : Sys => ddCode (compileSys s).1.1) :=
    primrec_ddCode.comp hN
  have hdigs : Primrec (fun s : Sys =>
      (monIndex (compileSys s).1.1).map (monJetDigits (compileSys s).1.1)) :=
    Primrec.list_map (primrec_monIndex.comp hN)
      (primrec_monJetDigits.comp (hN.comp Primrec.fst) Primrec.snd).to₂
  have hr0 : Primrec (fun s : Sys =>
      (List.range (ddCode (compileSys s).1.1 - 1)).map fun t =>
        ((monIndex (compileSys s).1.1).map (monJetDigits (compileSys s).1.1)).map fun d3 =>
          d3.1.1[t + 1]?.getD 0) :=
    Primrec.list_map
      (Primrec.list_range.comp (Primrec.nat_sub.comp hd (Primrec.const 1)))
      (Primrec.list_map (hdigs.comp Primrec.fst)
        (primrec_list_getElem?_getD
          (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.succ.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.const (0 : ℤ))).to₂).to₂
  have hr1 : Primrec (fun s : Sys =>
      (List.range (ddCode (compileSys s).1.1)).map fun t =>
        ((monIndex (compileSys s).1.1).map (monJetDigits (compileSys s).1.1)).map fun d3 =>
          d3.1.2[t]?.getD 0) :=
    Primrec.list_map
      (Primrec.list_range.comp hd)
      (Primrec.list_map (hdigs.comp Primrec.fst)
        (primrec_list_getElem?_getD
          (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst)
          (Primrec.const (0 : ℤ))).to₂).to₂
  have hg : Primrec (fun s : Sys =>
      (compileSys s).1.2.map
        (gateRow ((monIndex (compileSys s).1.1).map (monJetDigits (compileSys s).1.1)))) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.fst.comp hcs))
      (primrec_gateRow.comp (hdigs.comp Primrec.fst) Primrec.snd).to₂
  have hw : Primrec (fun s : Sys =>
      (compileSys s).2.map fun w =>
        ((monIndex (compileSys s).1.1).map (monJetDigits (compileSys s).1.1)).map fun d3 =>
          d3.2[natPow 3 w]?.getD 0) :=
    Primrec.list_map (Primrec.snd.comp hcs)
      (Primrec.list_map (hdigs.comp Primrec.fst)
        (primrec_list_getElem?_getD
          (Primrec.snd.comp Primrec.snd)
          (primrec_natPow.comp (Primrec.const 3) (Primrec.snd.comp Primrec.fst))
          (Primrec.const (0 : ℤ))).to₂).to₂
  exact (Primrec.list_append.comp
    (Primrec.list_append.comp (Primrec.list_append.comp hr0 hr1) hg) hw).of_eq fun _ => rfl

lemma primrec_Y0Code : Primrec Y0Code :=
  primrec_YofCode.comp (primrec_uCode.comp Primrec.id (Primrec.const ([] : List ℤ)))

lemma primrec_lamCode : Primrec lamCode :=
  primrec_fracAdd.comp
    (primrec_fracMul.comp (Primrec.const ([6], [1])) primrec_Y0Code)
    (Primrec.const ([5], [1]))

lemma primrec_ginvCode : Primrec ginvCode :=
  Primrec.pair (Primrec.const ([1] : List ℤ)) primrec_GGCode

lemma primrec_JbCode : Primrec JbCode :=
  Primrec.pair primrec_JJCode (Primrec.const ([1] : List ℤ))

lemma primrec_z0Code : Primrec z0Code :=
  primrec_fracAdd.comp
    (primrec_fracAdd.comp primrec_ginvCode
      (primrec_fracMul.comp primrec_JbCode
        (primrec_fracPow.comp primrec_ginvCode (Primrec.const 2))))
    (primrec_fracMul.comp
      (primrec_fracPow.comp primrec_JbCode (Primrec.const 2))
      (primrec_fracPow.comp primrec_ginvCode (Primrec.const 3)))

lemma primrec_aXCode : Primrec aXCode :=
  primrec_fracPow.comp
    (primrec_fracAdd.comp
      (Primrec.pair (primrec_polyPow.comp (Primrec.const ([0, 1] : List ℤ)) primrec_ddCode)
        (Primrec.const ([1] : List ℤ)))
      (primrec_fracMul.comp (Primrec.const ([10], [1]))
        (primrec_fracPow.comp primrec_lamCode primrec_ddCode)))
    (Primrec.const 3)

lemma primrec_aGCode : Primrec aGCode :=
  primrec_fracPow.comp (primrec_fracSub.comp primrec_ginvCode primrec_z0Code) (Primrec.const 3)

lemma primrec_aFCode : Primrec₂ aFCode :=
  (primrec_fracPow.comp
    (primrec_fracSub.comp
      (Primrec.pair (Primrec.const ([1] : List ℤ)) primrec_FFCode)
      (Primrec.const ([1], [1])))
    (Primrec.const 3)).to₂

lemma primrec_SgenCode : Primrec SgenCode :=
  Primrec.list_append.comp
    (Primrec.list_cons.comp primrec_Y0Code
      (Primrec.list_cons.comp primrec_z0Code
        (Primrec.list_cons.comp primrec_aXCode
          (Primrec.list_cons.comp primrec_aGCode (Primrec.const [])))))
    (Primrec.list_map Primrec.list_range primrec_aFCode)

lemma primrec_IgenCode : Primrec IgenCode :=
  Primrec.list_append.comp
    (Primrec.list_cons.comp
      (primrec_fracAdd.comp
        (primrec_fracMul.comp (Primrec.const ([17], [1])) primrec_Y0Code)
        (Primrec.const ([14], [1])))
      (Primrec.list_cons.comp
        (primrec_fracSub.comp
          (primrec_fracMul.comp (Primrec.const ([2], [1])) primrec_z0Code)
          (Primrec.const ([1], [1])))
        (Primrec.list_cons.comp primrec_aXCode
          (Primrec.list_cons.comp primrec_aGCode (Primrec.const [])))))
    (Primrec.list_map Primrec.list_range primrec_aFCode)

lemma primrec_idealGens : Primrec idealGens := by
  have hmap : Primrec₂ (fun (N : ℕ) (h : List ℤ × List ℤ) =>
      (monIndex N).map fun idx => fracMul h (monFrac N idx)) :=
    (Primrec.list_map (primrec_monIndex.comp Primrec.fst)
      (primrec_fracMul.comp (Primrec.snd.comp Primrec.fst)
        (primrec_monFrac.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)).to₂).to₂
  exact (primrec_list_flatMap primrec_IgenCode hmap).of_eq fun _ => rfl

lemma primrec_linCombFrac :
    Primrec (fun x : (ℕ × List (ℕ × (ℕ × List ℕ))) × List ℤ => linCombFrac x.1.1 x.1.2 x.2) := by
  have hN : Primrec (fun x : (ℕ × List (ℕ × (ℕ × List ℕ))) × List ℤ => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hmons : Primrec (fun x : (ℕ × List (ℕ × (ℕ × List ℕ))) × List ℤ => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hcoeffs : Primrec (fun x : (ℕ × List (ℕ × (ℕ × List ℕ))) × List ℤ => x.2) := Primrec.snd
  have hstep : Primrec₂ (fun (x : (ℕ × List (ℕ × (ℕ × List ℕ))) × List ℤ)
      (acc : (List ℤ × List ℤ) × ℕ) =>
      fracAdd acc.1
        (fracMul ([x.2[acc.2]?.getD 0], [1])
          (monFrac x.1.1 (x.1.2[acc.2]?.getD (0, 0, []))))) :=
    (primrec_fracAdd.comp (Primrec.fst.comp Primrec.snd)
      (primrec_fracMul.comp
        (Primrec.pair
          (Primrec.list_cons.comp
            (primrec_list_getElem?_getD (hcoeffs.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
              (Primrec.const (0 : ℤ)))
            (Primrec.const ([] : List ℤ)))
          (Primrec.const ([1] : List ℤ)))
        (primrec_monFrac.comp (hN.comp Primrec.fst)
          (primrec_list_getElem?_getD (hmons.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)
            (Primrec.const ((0, 0, []) : ℕ × (ℕ × List ℕ))))))).to₂
  exact (Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.list_length.comp hmons))
    (Primrec.const (([0], [1]) : List ℤ × List ℤ))
    hstep).of_eq fun _ => rfl

lemma primrec_kerGens : Primrec kerGens := by
  have hN : Primrec compiledN := Primrec.fst.comp (Primrec.fst.comp primrec_compileSys)
  have hmons : Primrec (fun s : Sys => monIndex (compiledN s)) := primrec_monIndex.comp hN
  have hker : Primrec (fun s : Sys => intKernelGens (monIndex (compiledN s)).length (constraintMat s)) :=
    primrec_intKernelGens.comp (Primrec.list_length.comp hmons) primrec_constraintMat
  exact (Primrec.list_map hker
    (primrec_linCombFrac.comp
      (Primrec.pair (Primrec.pair (hN.comp Primrec.fst) (hmons.comp Primrec.fst)) Primrec.snd)).to₂).of_eq
    fun _ => rfl

lemma primrec_gen : Primrec gen := by
  have hN : Primrec compiledN := Primrec.fst.comp (Primrec.fst.comp primrec_compileSys)
  exact Primrec.list_append.comp
    (Primrec.list_append.comp (primrec_SgenCode.comp hN) (primrec_idealGens.comp hN))
    primrec_kerGens

end QuinticSolAlg
