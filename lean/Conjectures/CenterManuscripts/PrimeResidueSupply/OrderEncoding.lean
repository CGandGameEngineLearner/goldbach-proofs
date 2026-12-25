import Mathlib
import Conjectures.CenterManuscripts.FieldIntegralDecision

/-!
# OrderEncoding

Computable encoding of requests `(K, O, m, a)` (an order `O` in a number field `K`,
a positive integer `m`, and an element `a ∈ O` coprime to `m`) as a flat `List (List ℤ)`,
together with:
- `validReq : Req → Prop` with `PrimrecPred validReq`,
- `reqNorm : Req → List ℤ → ℤ` with `Primrec₂ reqNorm`,
- `req_realize` (soundness: every valid `Req` comes from a genuine `(K, O, m, a)`),
- `exists_req_of_order` (completeness: every `(K, O, m, a)` has a valid `Req`).
-/

namespace PrimeResidueSupply

open Polynomial Primrec

/-! ## Section 1: Flat Data Representation & Computable Helpers -/

/-- Flat encoding of `(K, O, m, a)` as a 10-element `List (List ℤ)`:
- `0`: `fCoeffs` (irreducible `f = qp fCoeffs` of degree `n = fCoeffs.length - 1`)
- `1`: `[D, Dinv, Cscale, m]` (four positive integers)
- `2`: `oneVec` (length `n`)
- `3`: `aVec` (length `n`)
- `4`: `uVec` (length `n`)
- `5`: `z0Vec` (length `n`)
- `6`: `B` flattened row-major (`B[i, j]` at `i * n + j`)
- `7`: `Binv` flattened row-major (`Binv[i, j]` at `i * n + j`)
- `8`: `T` flattened (`T[i, j, k]` at `(i * n + j) * n + k`)
- `9`: `Q` flattened (`Q[i, j, d]` at `(i * n + j) * (n + 1) + d`, for `d ≤ n`) -/
abbrev Req := List (List ℤ)

def listGetZ (l : List ℤ) (i : ℕ) : ℤ := l.getD i 0
def rowGet (r : Req) (idx : ℕ) : List ℤ := r.getD idx []

def reqFCoeffs (r : Req) : List ℤ := rowGet r 0
def reqDeg (r : Req) : ℕ := (reqFCoeffs r).length - 1
def reqD (r : Req) : ℤ := listGetZ (rowGet r 1) 0
def reqDinv (r : Req) : ℤ := listGetZ (rowGet r 1) 1
def reqC (r : Req) : ℤ := listGetZ (rowGet r 1) 2
def reqMInt (r : Req) : ℤ := listGetZ (rowGet r 1) 3
def reqM (r : Req) : ℕ := (reqMInt r).toNat
def reqOne (r : Req) : List ℤ := rowGet r 2
def reqA (r : Req) : List ℤ := rowGet r 3
def reqU (r : Req) : List ℤ := rowGet r 4
def reqZ0 (r : Req) : List ℤ := rowGet r 5
def reqB (r : Req) : List ℤ := rowGet r 6
def reqBinv (r : Req) : List ℤ := rowGet r 7
def reqT (r : Req) : List ℤ := rowGet r 8
def reqQ (r : Req) : List ℤ := rowGet r 9

def flatMat (n : ℕ) (M : List ℤ) (i j : ℕ) : ℤ := listGetZ M (i * n + j)
def flatTen (n : ℕ) (T : List ℤ) (i j k : ℕ) : ℤ := listGetZ T ((i * n + j) * n + k)
def flatQ (n : ℕ) (Q : List ℤ) (i j d : ℕ) : ℤ :=
  if d ≤ n then listGetZ Q ((i * n + j) * (n + 1) + d) else 0

def sumRangeZ (n : ℕ) (f : ℕ → ℤ) : ℤ :=
  ((List.range n).map f).sum

def allRangeB (n : ℕ) (f : ℕ → Bool) : Bool :=
  (List.range n).all f

def vecAddScale (n : ℕ) (aVec : List ℤ) (m : ℤ) (zVec : List ℤ) : List ℤ :=
  (List.range n).map fun i => listGetZ aVec i + m * listGetZ zVec i

/-- Flat `n × n` matrix of left-multiplication by `v` in basis `e_0, ..., e_{n-1}`:
entry `(k, j)` is `∑_{i < n} v[i] * T[i, j, k]`. -/
def leftMulFlat (n : ℕ) (T : List ℤ) (v : List ℤ) : List ℤ :=
  (List.range (n * n)).map fun idx =>
    let k := idx / n
    let j := HMod.hMod idx n
    sumRangeZ n fun i => listGetZ v i * flatTen n T i j k

/-- Flat `k × k` minor of a `(k + 1) × (k + 1)` flat matrix `M` deleting row `0` and column `j`. -/
def minorFlat (k : ℕ) (M : List ℤ) (j : ℕ) : List ℤ :=
  (List.range (k * k)).map fun idx =>
    let row := idx / k + 1
    let col0 := HMod.hMod idx k
    let col := if col0 < j then col0 else col0 + 1
    listGetZ M (row * (k + 1) + col)

def detFlat : ℕ → List ℤ → ℤ
  | 0, _ => 1
  | k + 1, M =>
    sumRangeZ (k + 1) fun j =>
      (if Nat.bodd j then (-1 : ℤ) else 1) * listGetZ M j * detFlat k (minorFlat k M j)

def reqNorm (r : Req) (zVec : List ℤ) : ℤ :=
  detFlat (reqDeg r) (leftMulFlat (reqDeg r) (reqT r) (vecAddScale (reqDeg r) (reqA r) (reqMInt r) zVec))

def checkArith (r : Req) : Bool :=
  let n := reqDeg r
  decide (0 < n) &&
  decide ((reqFCoeffs r).getLastD 0 ≠ 0) &&
  decide (0 < reqD r) &&
  decide (0 < reqDinv r) &&
  decide (0 < reqC r) &&
  decide (0 < reqMInt r) &&
  -- B * Binv = Dinv * I_n
  allRangeB n (fun i => allRangeB n (fun j =>
    decide (sumRangeZ n (fun k => flatMat n (reqB r) i k * flatMat n (reqBinv r) k j) =
      if i = j then reqDinv r else 0))) &&
  -- oneVec * B = (D, 0, ..., 0)
  allRangeB n (fun k =>
    decide (sumRangeZ n (fun i => listGetZ (reqOne r) i * flatMat n (reqB r) i k) =
      if k = 0 then reqD r else 0)) &&
  -- C * (b_i * b_j - D * ∑_k T[i,j,k] * b_k) = f * Q[i,j]
  allRangeB n (fun i => allRangeB n (fun j =>
    allRangeB (2 * n + 2) (fun d =>
      decide (reqC r *
        (sumRangeZ (d + 1) (fun t =>
          (if t < n then flatMat n (reqB r) i t else 0) *
          (if d - t < n then flatMat n (reqB r) j (d - t) else 0)) -
          reqD r * sumRangeZ n (fun k => flatTen n (reqT r) i j k *
            (if d < n then flatMat n (reqB r) k d else 0))) =
        sumRangeZ (d + 1) (fun t =>
          listGetZ (reqFCoeffs r) t * flatQ n (reqQ r) i j (d - t)))))) &&
  -- a * u = 1 + m * z0 in O
  allRangeB n (fun k =>
    decide (sumRangeZ n (fun i => sumRangeZ n (fun j =>
      listGetZ (reqA r) i * listGetZ (reqU r) j * flatTen n (reqT r) i j k)) =
      listGetZ (reqOne r) k + reqMInt r * listGetZ (reqZ0 r) k))

def validReq (r : Req) : Prop :=
  Irreducible (IntegralTest.qp (reqFCoeffs r)) ∧ checkArith r = true

/-! ## Section 2: `Primrec` Proofs for `reqNorm` and `validReq` -/

section PrimrecHelpers

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) :=
  HilbertSingularDecisionAux.primrec_int_add

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) :=
  HilbertSingularDecisionAux.primrec_int_mul

private lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp fst (primrec_int_mul.comp (const (-1 : ℤ)) snd)).of_eq fun p => by ring

private lemma primrec_int_lt : PrimrecRel ((· < ·) : ℤ → ℤ → Prop) := by
  have hpos : PrimrecPred (fun z : ℤ => 0 < z) := by
    have h := Primrec.nat_lt.comp (const 0)
      (Primrec.ite (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode (α := ℤ)) (const 2)) (const 0))
        (Primrec.nat_div.comp (Primrec.encode (α := ℤ)) (const 2)) (const 0))
    exact h.of_eq fun z => by
      cases z with
      | ofNat n =>
        change (0 < if HMod.hMod (2 * n) 2 = 0 then (2 * n) / 2 else 0) ↔ 0 < Int.ofNat n
        rw [Nat.mul_mod_right, ite_eq_left rfl, Nat.mul_div_cancel_left _ (by decide),
          Int.ofNat_eq_natCast]
        exact Nat.cast_pos.symm
      | negSucc n =>
        change (0 < if HMod.hMod (2 * n + 1) 2 = 0 then (2 * n + 1) / 2 else 0) ↔ 0 < Int.negSucc n
        have hmod : HMod.hMod (2 * n + 1) 2 ≠ 0 := by omega
        rw [if_neg hmod]
        constructor
        · intro h; omega
        · intro h; omega
  exact (hpos.comp (primrec_int_sub.comp snd fst)).of_eq fun p => sub_pos

private lemma primrec_list_range : Primrec List.range := by
  have hstep : Primrec₂ (fun (_ : Unit) (p : ℕ × List ℕ) => p.2 ++ [p.1]) :=
    Primrec.list_append.comp (snd.comp snd) (Primrec.list_cons.comp (fst.comp snd) (const []))
  have h := Primrec.nat_rec (const ([] : List ℕ)) hstep
  exact (h.comp (const ()) Primrec.id).of_eq fun n => by
    induction n with
    | zero => rfl
    | succ k ih => rw [List.range_succ, ← ih]; rfl

private lemma primrec_list_getD {α : Type} [Primcodable α] (d : α) :
    Primrec₂ (fun (l : List α) (i : ℕ) => l.getD i d) := by
  have h1 : Primrec₂ (fun (l : List α) (i : ℕ) => (l[i]?).getD d) :=
    (Primrec.option_casesOn Primrec.list_getElem? (const d) snd.to₂).of_eq fun p => by
      cases h : p.1[p.2]? <;> simp [h]
  exact h1.of_eq fun l i => (List.getD_eq_getElem?_getD).symm

private lemma primrec_list_getLastD {α : Type} [Primcodable α] (d : α) :
    Primrec (fun l : List α => l.getLastD d) := by
  have h := Primrec.list_foldl Primrec.id (const d) (snd.comp snd).to₂
  refine h.of_eq fun l => ?_
  clear h
  change List.foldl (fun _ b => b) d l = l.getLastD d
  induction l generalizing d with
  | nil => rfl
  | cons a t ih =>
    simp only [List.foldl_cons, List.getLastD_cons]
    exact ih a

private lemma primrec_list_sumZ : Primrec (List.sum : List ℤ → ℤ) := by
  have h := Primrec.list_foldr Primrec.id (const (0 : ℤ))
    (primrec_int_add.comp (fst.comp snd) (snd.comp snd)).to₂
  refine h.of_eq fun l => ?_
  clear h
  change List.foldr (· + ·) 0 l = l.sum
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.foldr_cons, ih]

private lemma primrec_list_all : Primrec (fun l : List Bool => l.all id) := by
  have h := Primrec.list_foldr Primrec.id (const true)
    (Primrec.and.comp (fst.comp snd) (snd.comp snd)).to₂
  refine h.of_eq fun l => ?_
  clear h
  change List.foldr (· && ·) true l = l.all id
  induction l with
  | nil => rfl
  | cons a t ih => simp [List.foldr_cons, ih]

private lemma primrec_sumRangeZ {α : Type} [Primcodable α]
    {n : α → ℕ} {f : α × ℕ → ℤ} (hn : Primrec n) (hf : Primrec f) :
    Primrec (fun a => sumRangeZ (n a) (fun i => f (a, i))) :=
  primrec_list_sumZ.comp (Primrec.list_map (primrec_list_range.comp hn) hf)

private lemma primrec_allRangeB {α : Type} [Primcodable α]
    {n : α → ℕ} {f : α × ℕ → Bool} (hn : Primrec n) (hf : Primrec f) :
    Primrec (fun a => allRangeB (n a) (fun i => f (a, i))) := by
  have h1 : Primrec (fun a => ((List.range (n a)).map (fun i => f (a, i))).all id) :=
    primrec_list_all.comp (Primrec.list_map (primrec_list_range.comp hn) hf)
  exact h1.of_eq fun a => by simp [allRangeB, List.all_map]

private lemma primrec_listGetZ : Primrec₂ listGetZ := primrec_list_getD (0 : ℤ)
private lemma primrec_rowGet : Primrec₂ rowGet := primrec_list_getD ([] : List ℤ)

private lemma primrec_nat_bodd : Primrec Nat.bodd := by
  have h := Primrec.nat_rec (f := fun _ : Unit => false)
    (g := fun _ p => !p.2) (const false) (Primrec.not.comp (snd.comp snd)).to₂
  refine (h.comp (const ()) Primrec.id).of_eq fun n => ?_
  clear h
  change Nat.rec false (fun _ b => !b) n = n.bodd
  induction n with
  | zero => rfl
  | succ k ih => simp [Nat.bodd_succ, ih]

private lemma primrec_flatMat :
    Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℕ) => flatMat p.1.1 p.1.2 p.2.1 p.2.2) :=
  primrec_listGetZ.comp (snd.comp fst)
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (fst.comp snd) (fst.comp fst)) (snd.comp snd))

private lemma primrec_flatTen :
    Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℕ × ℕ) => flatTen p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) :=
  primrec_listGetZ.comp (snd.comp fst)
    (Primrec.nat_add.comp
      (Primrec.nat_mul.comp
        (Primrec.nat_add.comp (Primrec.nat_mul.comp (fst.comp snd) (fst.comp fst)) (fst.comp (snd.comp snd)))
        (fst.comp fst))
      (snd.comp (snd.comp snd)))

private lemma primrec_flatQ :
    Primrec (fun p : (ℕ × List ℤ) × (ℕ × ℕ × ℕ) => flatQ p.1.1 p.1.2 p.2.1 p.2.2.1 p.2.2.2) :=
  Primrec.ite (Primrec.nat_le.comp (snd.comp (snd.comp snd)) (fst.comp fst))
    (primrec_listGetZ.comp (snd.comp fst)
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.nat_add.comp (Primrec.nat_mul.comp (fst.comp snd) (fst.comp fst)) (fst.comp (snd.comp snd)))
          (Primrec.succ.comp (fst.comp fst)))
        (snd.comp (snd.comp snd))))
    (const 0)

private lemma primrec_vecAddScale :
    Primrec (fun p : (ℕ × List ℤ) × (ℤ × List ℤ) => vecAddScale p.1.1 p.1.2 p.2.1 p.2.2) :=
  Primrec.list_map (primrec_list_range.comp (fst.comp fst))
    (primrec_int_add.comp
      (primrec_listGetZ.comp (snd.comp (fst.comp fst)) snd)
      (primrec_int_mul.comp (fst.comp (snd.comp fst))
        (primrec_listGetZ.comp (snd.comp (snd.comp fst)) snd)))

private lemma primrec_leftMulFlat :
    Primrec (fun p : (ℕ × List ℤ) × List ℤ => leftMulFlat p.1.1 p.1.2 p.2) :=
  Primrec.list_map (primrec_list_range.comp (Primrec.nat_mul.comp (fst.comp fst) (fst.comp fst)))
    (primrec_sumRangeZ (fst.comp (fst.comp fst))
      (primrec_int_mul.comp
        (primrec_listGetZ.comp (snd.comp (fst.comp fst)) snd)
        (primrec_flatTen.comp
          (Primrec.pair (fst.comp (fst.comp fst))
            (Primrec.pair snd
              (Primrec.pair
                (Primrec.nat_mod.comp (snd.comp fst) (fst.comp (fst.comp (fst.comp fst))))
                (Primrec.nat_div.comp (snd.comp fst) (fst.comp (fst.comp (fst.comp fst))))))))))

private lemma primrec_minorFlat :
    Primrec (fun p : (ℕ × List ℤ) × ℕ => minorFlat p.1.1 p.1.2 p.2) :=
  Primrec.list_map (primrec_list_range.comp (Primrec.nat_mul.comp (fst.comp fst) (fst.comp fst)))
    (primrec_listGetZ.comp (snd.comp (fst.comp fst))
      (Primrec.nat_add.comp
        (Primrec.nat_mul.comp
          (Primrec.succ.comp (Primrec.nat_div.comp snd (fst.comp (fst.comp fst))))
          (Primrec.succ.comp (fst.comp (fst.comp fst))))
        (Primrec.ite
          (Primrec.nat_lt.comp (Primrec.nat_mod.comp snd (fst.comp (fst.comp fst))) (snd.comp fst))
          (Primrec.nat_mod.comp snd (fst.comp (fst.comp fst)))
          (Primrec.succ.comp (Primrec.nat_mod.comp snd (fst.comp (fst.comp fst)))))))

private def expandFlat (k : ℕ) (Ms : List (List ℤ)) : List (List ℤ) :=
  Ms.flatMap fun M => (List.range (k + 1)).map fun j => minorFlat k M j

private def combineFlat (k : ℕ) (Ms : List (List ℤ)) (vals : List ℤ) : List ℤ :=
  (List.range Ms.length).map fun idx =>
    let M := Ms.getD idx []
    sumRangeZ (k + 1) fun j =>
      (if Nat.bodd j then (-1 : ℤ) else 1) * listGetZ M j * listGetZ vals (idx * (k + 1) + j)

private def detStackFlat : ℕ → List (List ℤ) → List (List (List ℤ))
  | 0, Ms => [Ms]
  | k + 1, Ms => Ms :: detStackFlat k (expandFlat k Ms)

private def detEvalFlat : List (List (List ℤ)) → List ℤ
  | [] => []
  | [Ms] => Ms.map fun _ => 1
  | Ms :: rest => combineFlat (rest.length - 1) Ms (detEvalFlat rest)

private lemma detStackFlat_length (n : ℕ) (Ms : List (List ℤ)) :
    (detStackFlat n Ms).length = n + 1 := by
  induction n generalizing Ms with
  | zero => rfl
  | succ k ih => simp [detStackFlat, ih]

private lemma detEvalFlat_detStackFlat (n : ℕ) (Ms : List (List ℤ)) :
    detEvalFlat (detStackFlat n Ms) = Ms.map (detFlat n) := by
  induction n generalizing Ms with
  | zero => simp [detStackFlat, detEvalFlat, detFlat]
  | succ k ih =>
    have hne : detStackFlat k (expandFlat k Ms) ≠ [] := by
      intro h; have := detStackFlat_length k (expandFlat k Ms); rw [h] at this; simp at this
    cases hst : detStackFlat k (expandFlat k Ms) with
    | nil => exact absurd hst hne
    | cons h t =>
      have hlen : (h :: t).length - 1 = k := by
        have := detStackFlat_length k (expandFlat k Ms); rw [hst] at this; omega
      simp only [detStackFlat, hst, detEvalFlat, hlen]
      rw [← hst, ih (expandFlat k Ms)]
      apply List.ext_getElem
      · simp [combineFlat]
      · intro idx h1 h2
        simp only [combineFlat, List.getElem_map, List.getElem_range]
        have hidx : idx < Ms.length := by simpa [combineFlat] using h1
        have hM : Ms.getD idx [] = Ms[idx]'hidx := by
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidx]; rfl
        rw [hM, detFlat]
        unfold sumRangeZ
        congr 1
        apply List.map_congr_left
        intro j hj
        rw [List.mem_range] at hj
        congr 1
        have hex : ∀ (L : List (List ℤ)) (a : ℕ) (ha : a < L.length),
            ((expandFlat k L).map (detFlat k)).getD (a * (k + 1) + j) 0 =
            detFlat k (minorFlat k L[a] j) := by
          intro L
          induction L with
          | nil => intro a ha; simp at ha
          | cons x xs ihL =>
            intro a ha
            cases a with
            | zero =>
              simp only [Nat.zero_mul, Nat.zero_add, List.getElem_cons_zero, expandFlat,
                List.flatMap_cons, List.map_append, List.map_map]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp [hj]),
                List.getElem?_eq_getElem (by simp [hj])]
              simp
            | succ a' =>
              simp only [Nat.succ_mul, expandFlat, List.flatMap_cons, List.map_append,
                List.getElem_cons_succ]
              rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
              rw [show (List.map (detFlat k) (List.map (fun j => minorFlat k x j) (List.range (k + 1)))).length =
                  k + 1 by simp]
              rw [show a' * (k + 1) + (k + 1) + j - (k + 1) = a' * (k + 1) + j by omega]
              rw [← List.getD_eq_getElem?_getD]
              exact ihL a' (by simpa using ha)
        exact hex Ms idx hidx

private lemma primrec_expandFlat : Primrec₂ expandFlat := by
  have h1 : Primrec (fun p : ℕ × List (List ℤ) =>
      (p.2.map fun M => (List.range (p.1 + 1)).map fun j => minorFlat p.1 M j).flatten) :=
    Primrec.list_flatten.comp
      (Primrec.list_map snd
        (Primrec.list_map (primrec_list_range.comp (Primrec.succ.comp (fst.comp fst)))
          (primrec_minorFlat.comp (Primrec.pair (Primrec.pair (fst.comp (fst.comp fst)) (snd.comp fst)) snd))))
  exact h1.of_eq fun p => by simp [expandFlat, List.flatMap_def]

private lemma primrec_combineFlat :
    Primrec (fun p : (ℕ × List ℤ) × List (List ℤ) => combineFlat p.1.1 p.2 p.1.2) :=
  Primrec.list_map (primrec_list_range.comp (Primrec.list_length.comp snd))
    (primrec_sumRangeZ (Primrec.succ.comp (fst.comp (fst.comp fst)))
      (primrec_int_mul.comp
        (primrec_int_mul.comp
          (Primrec.ite (Primrec.eq.comp (primrec_nat_bodd.comp snd) (const true)) (const (-1 : ℤ)) (const 1))
          (primrec_listGetZ.comp
            ((primrec_list_getD ([] : List ℤ)).comp (snd.comp (fst.comp fst)) (snd.comp fst))
            snd))
        (primrec_listGetZ.comp (snd.comp (fst.comp (fst.comp fst)))
          (Primrec.nat_add.comp
            (Primrec.nat_mul.comp (snd.comp fst) (Primrec.succ.comp (fst.comp (fst.comp (fst.comp fst)))))
            snd))))

private def detStackRevFlat : ℕ → ℕ × List (List (List ℤ)) → ℕ × List (List (List ℤ))
  | 0, st => st
  | t + 1, st =>
    let k := st.1 - 1
    detStackRevFlat t (k, expandFlat k (st.2.getD 0 []) :: st.2)

private lemma detStackRevFlat_eq (n : ℕ) (Ms : List (List ℤ)) :
    (detStackRevFlat n (n, [Ms])).2.reverse = detStackFlat n Ms := by
  suffices h : ∀ (t : ℕ) (acc : List (List (List ℤ))),
      (detStackRevFlat t (t, Ms :: acc)).2.reverse = acc.reverse ++ detStackFlat t Ms by
    simpa using h n []
  intro t
  induction t generalizing Ms with
  | zero => intro acc; simp [detStackRevFlat, detStackFlat]
  | succ k ih =>
    intro acc
    simp only [detStackRevFlat, Nat.add_sub_cancel, List.getD_cons_zero]
    simpa [detStackFlat, List.reverse_cons, List.append_assoc] using ih (expandFlat k Ms) (Ms :: acc)

private lemma primrec_detStackFlat : Primrec₂ detStackFlat := by
  have hstep : Primrec (fun st : ℕ × List (List (List ℤ)) =>
      (st.1 - 1, expandFlat (st.1 - 1) (st.2.getD 0 []) :: st.2)) :=
    Primrec.pair (Primrec.nat_sub.comp fst (const 1))
      (Primrec.list_cons.comp
        (primrec_expandFlat.comp (Primrec.nat_sub.comp fst (const 1))
          ((primrec_list_getD ([] : List (List ℤ))).comp snd (const 0)))
        snd)
  have hrec := Primrec.nat_rec
    (f := fun p : ℕ × List (List ℤ) => (p.1, [p.2]))
    (g := fun _ q => (q.2.1 - 1, expandFlat (q.2.1 - 1) (q.2.2.getD 0 []) :: q.2.2))
    (Primrec.pair fst (Primrec.list_cons.comp snd (const [])))
    (hstep.comp (snd.comp snd)).to₂
  have haux : Primrec (fun p : ℕ × List (List ℤ) => (detStackRevFlat p.1 (p.1, [p.2])).2) := by
    refine (Primrec.snd.comp (hrec.comp Primrec.id fst)).of_eq fun p => ?_
    have heq : ∀ (t : ℕ) (st : ℕ × List (List (List ℤ))),
        Nat.rec (motive := fun _ => ℕ × List (List (List ℤ))) st
          (fun _ s => (s.1 - 1, expandFlat (s.1 - 1) (s.2.getD 0 []) :: s.2)) t =
        detStackRevFlat t st := by
      intro t
      induction t with
      | zero => intro st; rfl
      | succ k ih =>
        intro st
        have hcomm : ∀ {α : Type} (m : ℕ) (f : α → α) (x : α),
            Nat.rec (motive := fun _ => α) (f x) (fun _ y => f y) m =
              f (Nat.rec (motive := fun _ => α) x (fun _ y => f y) m) := by
          intro α m f x
          induction m with
          | zero => rfl
          | succ j ihj => simp [ihj]
        simp only [detStackRevFlat]
        rw [← ih]
        exact (hcomm k (fun s => (s.1 - 1, expandFlat (s.1 - 1) (s.2.getD 0 []) :: s.2)) st).symm
    rw [heq]
    rfl
  exact (Primrec.list_reverse.comp haux).of_eq fun p => detStackRevFlat_eq p.1 p.2

private def detEvalFoldStep (acc : ℕ × List ℤ) (Ms : List (List ℤ)) : ℕ × List ℤ :=
  (acc.1 + 1, combineFlat acc.1 Ms acc.2)

private lemma primrec_detEvalFoldStep :
    Primrec (fun p : (ℕ × List ℤ) × List (List ℤ) => detEvalFoldStep p.1 p.2) :=
  Primrec.pair (Primrec.succ.comp (fst.comp fst)) primrec_combineFlat

private lemma detEvalFlat_eq_foldl (S : List (List (List ℤ))) (hS : S ≠ []) :
    detEvalFlat S =
      (S.reverse.tail.foldl detEvalFoldStep
        (0, (List.range (S.reverse.getD 0 []).length).map (fun _ => (1 : ℤ)))).2 := by
  have hgen : ∀ (R : List (List (List ℤ))) (k : ℕ) (vals : List ℤ),
      (R.foldl detEvalFoldStep (k, vals)).1 = k + R.length := by
    intro R
    induction R with
    | nil => intro k vals; simp
    | cons Ms rest ih =>
      intro k vals
      simp only [List.foldl_cons, detEvalFoldStep, ih, List.length_cons]
      omega
  induction S with
  | nil => exact absurd rfl hS
  | cons Ms rest ih =>
    cases rest with
    | nil =>
      simp only [detEvalFlat, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.tail_cons, List.foldl_nil, List.getD_cons_zero]
      apply List.ext_getElem <;> simp
    | cons Ms2 rest2 =>
      have hne : Ms2 :: rest2 ≠ [] := List.cons_ne_nil _ _
      have hrev_ne : (Ms2 :: rest2).reverse ≠ [] := by simp
      have htail : (Ms :: Ms2 :: rest2).reverse.tail = (Ms2 :: rest2).reverse.tail ++ [Ms] := by
        rw [List.reverse_cons]
        cases hr : (Ms2 :: rest2).reverse with
        | nil => exact absurd hr hrev_ne
        | cons x xs => simp
      have hget0 : (Ms :: Ms2 :: rest2).reverse.getD 0 [] = (Ms2 :: rest2).reverse.getD 0 [] := by
        rw [List.reverse_cons]
        cases hr : (Ms2 :: rest2).reverse with
        | nil => exact absurd hr hrev_ne
        | cons x xs => simp
      have hlen : (Ms2 :: rest2).reverse.tail.length = (Ms2 :: rest2).length - 1 := by
        simp [List.length_tail]
      simp only [detEvalFlat, htail, hget0, List.foldl_append, List.foldl_cons, List.foldl_nil,
        detEvalFoldStep]
      rw [hgen, Nat.zero_add, hlen, ih hne]

lemma primrec_detFlat : Primrec₂ detFlat := by
  have hS : Primrec₂ (fun (n : ℕ) (M : List ℤ) => (detStackFlat n [M]).reverse) :=
    Primrec.list_reverse.comp (primrec_detStackFlat.comp fst (Primrec.list_cons.comp snd (const [])))
  have hinit : Primrec (fun p : ℕ × List ℤ =>
      (0, (List.range ((detStackFlat p.1 [p.2]).reverse.getD 0 []).length).map (fun _ => (1 : ℤ)))) :=
    Primrec.pair (const 0)
      (Primrec.list_map
        (primrec_list_range.comp (Primrec.list_length.comp
          ((primrec_list_getD ([] : List (List ℤ))).comp hS (const 0))))
        (const (1 : ℤ)))
  have hfold := Primrec.list_foldl (Primrec.list_tail.comp hS) hinit
    (primrec_detEvalFoldStep.comp snd).to₂
  have h : Primrec₂ (fun (n : ℕ) (M : List ℤ) =>
      listGetZ ((detStackFlat n [M]).reverse.tail.foldl detEvalFoldStep
        (0, (List.range ((detStackFlat n [M]).reverse.getD 0 []).length).map (fun _ => (1 : ℤ)))).2 0) :=
    primrec_listGetZ.comp (Primrec.snd.comp hfold) (const 0)
  exact h.of_eq fun n M => by
    have hne : detStackFlat n [M] ≠ [] := by
      intro h0; have := detStackFlat_length n [M]; rw [h0] at this; simp at this
    rw [← detEvalFlat_eq_foldl _ hne, detEvalFlat_detStackFlat]
    rfl

private lemma pr_fCoeffs : Primrec reqFCoeffs := primrec_rowGet.comp Primrec.id (const 0)
private lemma pr_deg : Primrec reqDeg := Primrec.nat_sub.comp (Primrec.list_length.comp pr_fCoeffs) (const 1)
private lemma pr_D : Primrec reqD := primrec_listGetZ.comp (primrec_rowGet.comp Primrec.id (const 1)) (const 0)
private lemma pr_Dinv : Primrec reqDinv := primrec_listGetZ.comp (primrec_rowGet.comp Primrec.id (const 1)) (const 1)
private lemma pr_C : Primrec reqC := primrec_listGetZ.comp (primrec_rowGet.comp Primrec.id (const 1)) (const 2)
private lemma pr_mInt : Primrec reqMInt := primrec_listGetZ.comp (primrec_rowGet.comp Primrec.id (const 1)) (const 3)
private lemma pr_one : Primrec reqOne := primrec_rowGet.comp Primrec.id (const 2)
private lemma pr_a : Primrec reqA := primrec_rowGet.comp Primrec.id (const 3)
private lemma pr_u : Primrec reqU := primrec_rowGet.comp Primrec.id (const 4)
private lemma pr_z0 : Primrec reqZ0 := primrec_rowGet.comp Primrec.id (const 5)
private lemma pr_B : Primrec reqB := primrec_rowGet.comp Primrec.id (const 6)
private lemma pr_Binv : Primrec reqBinv := primrec_rowGet.comp Primrec.id (const 7)
private lemma pr_T : Primrec reqT := primrec_rowGet.comp Primrec.id (const 8)
private lemma pr_Q : Primrec reqQ := primrec_rowGet.comp Primrec.id (const 9)

lemma primrec_reqNorm : Primrec₂ reqNorm :=
  primrec_detFlat.comp (pr_deg.comp fst)
    (primrec_leftMulFlat.comp
      (Primrec.pair (Primrec.pair (pr_deg.comp fst) (pr_T.comp fst))
        (primrec_vecAddScale.comp
          (Primrec.pair (Primrec.pair (pr_deg.comp fst) (pr_a.comp fst))
            (Primrec.pair (pr_mInt.comp fst) snd)))))

private lemma primrec_hc7 : Primrec (fun r : Req =>
    allRangeB (reqDeg r) (fun i => allRangeB (reqDeg r) (fun j =>
      decide (sumRangeZ (reqDeg r) (fun k => flatMat (reqDeg r) (reqB r) i k * flatMat (reqDeg r) (reqBinv r) k j) =
        if i = j then reqDinv r else 0)))) :=
  primrec_allRangeB pr_deg (primrec_allRangeB (pr_deg.comp fst)
    (Primrec.eq.comp
      (primrec_sumRangeZ (pr_deg.comp (fst.comp fst))
        (primrec_int_mul.comp
          (primrec_flatMat.comp
            (Primrec.pair (Primrec.pair (pr_deg.comp (fst.comp (fst.comp fst))) (pr_B.comp (fst.comp (fst.comp fst))))
              (Primrec.pair (snd.comp (fst.comp fst)) snd)))
          (primrec_flatMat.comp
            (Primrec.pair (Primrec.pair (pr_deg.comp (fst.comp (fst.comp fst))) (pr_Binv.comp (fst.comp (fst.comp fst))))
              (Primrec.pair snd (snd.comp fst))))))
      (Primrec.ite (Primrec.eq.comp (snd.comp fst) snd)
        (pr_Dinv.comp (fst.comp fst)) (const 0))).decide)

private lemma primrec_hc8 : Primrec (fun r : Req =>
    allRangeB (reqDeg r) (fun k =>
      decide (sumRangeZ (reqDeg r) (fun i => listGetZ (reqOne r) i * flatMat (reqDeg r) (reqB r) i k) =
        if k = 0 then reqD r else 0))) :=
  primrec_allRangeB pr_deg
    (Primrec.eq.comp
      (primrec_sumRangeZ (pr_deg.comp fst)
        (primrec_int_mul.comp
          (primrec_listGetZ.comp (pr_one.comp (fst.comp fst)) snd)
          (primrec_flatMat.comp
            (Primrec.pair (Primrec.pair (pr_deg.comp (fst.comp fst)) (pr_B.comp (fst.comp fst)))
              (Primrec.pair snd (snd.comp fst))))))
      (Primrec.ite (Primrec.eq.comp snd (const 0)) (pr_D.comp fst) (const 0))).decide

private lemma primrec_hc9_inner : Primrec (fun p : ((Req × ℕ) × ℕ) × ℕ =>
    decide (reqC p.1.1.1 *
      (sumRangeZ (p.2 + 1) (fun t =>
        (if t < reqDeg p.1.1.1 then flatMat (reqDeg p.1.1.1) (reqB p.1.1.1) p.1.1.2 t else 0) *
        (if p.2 - t < reqDeg p.1.1.1 then flatMat (reqDeg p.1.1.1) (reqB p.1.1.1) p.1.2 (p.2 - t) else 0)) -
        reqD p.1.1.1 * sumRangeZ (reqDeg p.1.1.1) (fun k => flatTen (reqDeg p.1.1.1) (reqT p.1.1.1) p.1.1.2 p.1.2 k *
          (if p.2 < reqDeg p.1.1.1 then flatMat (reqDeg p.1.1.1) (reqB p.1.1.1) k p.2 else 0))) =
      sumRangeZ (p.2 + 1) (fun t =>
        listGetZ (reqFCoeffs p.1.1.1) t * flatQ (reqDeg p.1.1.1) (reqQ p.1.1.1) p.1.1.2 p.1.2 (p.2 - t)))) := by
  have hr : Primrec (fun p : ((Req × ℕ) × ℕ) × ℕ => p.1.1.1) := fst.comp (fst.comp fst)
  have hi : Primrec (fun p : ((Req × ℕ) × ℕ) × ℕ => p.1.1.2) := snd.comp (fst.comp fst)
  have hj : Primrec (fun p : ((Req × ℕ) × ℕ) × ℕ => p.1.2) := snd.comp fst
  have hd : Primrec (fun p : ((Req × ℕ) × ℕ) × ℕ => p.2) := snd
  have hs1 := primrec_sumRangeZ (Primrec.succ.comp hd)
    (primrec_int_mul.comp
      (Primrec.ite (Primrec.nat_lt.comp snd (pr_deg.comp (hr.comp fst)))
        (primrec_flatMat.comp
          (Primrec.pair (Primrec.pair (pr_deg.comp (hr.comp fst)) (pr_B.comp (hr.comp fst)))
            (Primrec.pair (hi.comp fst) snd)))
        (const 0))
      (Primrec.ite (Primrec.nat_lt.comp (Primrec.nat_sub.comp (hd.comp fst) snd) (pr_deg.comp (hr.comp fst)))
        (primrec_flatMat.comp
          (Primrec.pair (Primrec.pair (pr_deg.comp (hr.comp fst)) (pr_B.comp (hr.comp fst)))
            (Primrec.pair (hj.comp fst) (Primrec.nat_sub.comp (hd.comp fst) snd))))
        (const 0)))
  have hs2 := primrec_sumRangeZ (pr_deg.comp hr)
    (primrec_int_mul.comp
      (primrec_flatTen.comp
        (Primrec.pair (Primrec.pair (pr_deg.comp (hr.comp fst)) (pr_T.comp (hr.comp fst)))
          (Primrec.pair (hi.comp fst) (Primrec.pair (hj.comp fst) snd))))
      (Primrec.ite (Primrec.nat_lt.comp (hd.comp fst) (pr_deg.comp (hr.comp fst)))
        (primrec_flatMat.comp
          (Primrec.pair (Primrec.pair (pr_deg.comp (hr.comp fst)) (pr_B.comp (hr.comp fst)))
            (Primrec.pair snd (hd.comp fst))))
        (const 0)))
  have hs3 := primrec_sumRangeZ (Primrec.succ.comp hd)
    (primrec_int_mul.comp
      (primrec_listGetZ.comp (pr_fCoeffs.comp (hr.comp fst)) snd)
      (primrec_flatQ.comp
        (Primrec.pair (Primrec.pair (pr_deg.comp (hr.comp fst)) (pr_Q.comp (hr.comp fst)))
          (Primrec.pair (hi.comp fst) (Primrec.pair (hj.comp fst) (Primrec.nat_sub.comp (hd.comp fst) snd))))))
  exact (Primrec.eq.comp
    (primrec_int_mul.comp (pr_C.comp hr) (primrec_int_sub.comp hs1 (primrec_int_mul.comp (pr_D.comp hr) hs2)))
    hs3).decide

private lemma primrec_hc9 : Primrec (fun r : Req =>
    allRangeB (reqDeg r) (fun i => allRangeB (reqDeg r) (fun j =>
      allRangeB (2 * reqDeg r + 2) (fun d =>
        decide (reqC r *
          (sumRangeZ (d + 1) (fun t =>
            (if t < reqDeg r then flatMat (reqDeg r) (reqB r) i t else 0) *
            (if d - t < reqDeg r then flatMat (reqDeg r) (reqB r) j (d - t) else 0)) -
            reqD r * sumRangeZ (reqDeg r) (fun k => flatTen (reqDeg r) (reqT r) i j k *
              (if d < reqDeg r then flatMat (reqDeg r) (reqB r) k d else 0))) =
          sumRangeZ (d + 1) (fun t =>
            listGetZ (reqFCoeffs r) t * flatQ (reqDeg r) (reqQ r) i j (d - t))))))) :=
  primrec_allRangeB pr_deg (primrec_allRangeB (pr_deg.comp fst)
    (primrec_allRangeB
      (Primrec.nat_add.comp (Primrec.nat_mul.comp (const 2) (pr_deg.comp (fst.comp fst))) (const 2))
      primrec_hc9_inner))

private lemma primrec_hc10 : Primrec (fun r : Req =>
    allRangeB (reqDeg r) (fun k =>
      decide (sumRangeZ (reqDeg r) (fun i => sumRangeZ (reqDeg r) (fun j =>
        listGetZ (reqA r) i * listGetZ (reqU r) j * flatTen (reqDeg r) (reqT r) i j k)) =
        listGetZ (reqOne r) k + reqMInt r * listGetZ (reqZ0 r) k))) :=
  primrec_allRangeB pr_deg
    (Primrec.eq.comp
      (primrec_sumRangeZ (pr_deg.comp fst)
        (primrec_sumRangeZ (pr_deg.comp (fst.comp fst))
          (primrec_int_mul.comp
            (primrec_int_mul.comp
              (primrec_listGetZ.comp (pr_a.comp (fst.comp (fst.comp fst))) (snd.comp fst))
              (primrec_listGetZ.comp (pr_u.comp (fst.comp (fst.comp fst))) snd))
            (primrec_flatTen.comp
              (Primrec.pair (Primrec.pair (pr_deg.comp (fst.comp (fst.comp fst))) (pr_T.comp (fst.comp (fst.comp fst))))
                (Primrec.pair (snd.comp fst) (Primrec.pair snd (snd.comp (fst.comp fst)))))))))
      (primrec_int_add.comp
        (primrec_listGetZ.comp (pr_one.comp fst) snd)
        (primrec_int_mul.comp (pr_mInt.comp fst) (primrec_listGetZ.comp (pr_z0.comp fst) snd)))).decide

lemma primrec_checkArith : Primrec checkArith := by
  have hc1 : Primrec (fun r : Req => decide (0 < reqDeg r)) :=
    (Primrec.nat_lt.comp (const 0) pr_deg).decide
  have hc2 : Primrec (fun r : Req => decide ((reqFCoeffs r).getLastD 0 ≠ 0)) :=
    (Primrec.eq.comp ((primrec_list_getLastD (0 : ℤ)).comp pr_fCoeffs) (const 0)).not.decide
  have hc3 : Primrec (fun r : Req => decide (0 < reqD r)) :=
    (primrec_int_lt.comp (const (0 : ℤ)) pr_D).decide
  have hc4 : Primrec (fun r : Req => decide (0 < reqDinv r)) :=
    (primrec_int_lt.comp (const (0 : ℤ)) pr_Dinv).decide
  have hc5 : Primrec (fun r : Req => decide (0 < reqC r)) :=
    (primrec_int_lt.comp (const (0 : ℤ)) pr_C).decide
  have hc6 : Primrec (fun r : Req => decide (0 < reqMInt r)) :=
    (primrec_int_lt.comp (const (0 : ℤ)) pr_mInt).decide
  exact Primrec.and.comp
    (Primrec.and.comp
      (Primrec.and.comp
        (Primrec.and.comp
          (Primrec.and.comp
            (Primrec.and.comp
              (Primrec.and.comp
                (Primrec.and.comp (Primrec.and.comp hc1 hc2) hc3) hc4) hc5) hc6)
            primrec_hc7) primrec_hc8) primrec_hc9) primrec_hc10

lemma validReq_primrec : PrimrecPred validReq :=
  (IntegralTest.irrP.comp pr_fCoeffs).and
    (Primrec.eq.comp primrec_checkArith (const true))

end PrimrecHelpers

end PrimeResidueSupply
