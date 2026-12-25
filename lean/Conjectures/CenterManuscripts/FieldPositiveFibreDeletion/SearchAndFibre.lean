import Mathlib
import Conjectures.CenterManuscripts.FieldZeroDimensionalList

/- Taoyu Zhu, Hilbert's Tenth Problem in Two Variables: Number Fields and
   Finitely Generated Subrings, §4 (53bd725dcc), paper/sections/existence.tex.
   Computable witness search, shear encoding, and deleted-fibre listing for
   FieldPositiveFibreDeletion, reusing FieldSysCommon and ZeroCode from
   Conjectures.CenterManuscripts.FieldZeroDimensionalList. -/

namespace Conjectures.CenterManuscripts.FieldPositiveFibreDeletionAux

open MvPolynomial Computable
open FieldSysCommon (A P pol val addA mulA powA evalZero
  addAC mulAC powAC evalZeroC foldC mapC allC)
open ZeroCode (N times timesC isZero isZeroC)

noncomputable section

abbrev Lst := List (A × A)
abbrev CutInp := A × P × List A
abbrev Wit := List A × A × N × N × N × N × N

def H {K : Type} [Field K] [NumberField K] (a : K) (p : P) : MvPolynomial (Fin 2) K :=
  (p.map (fun t => C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2)).sum

def ev {K : Type} [Field K] [NumberField K] (a : K) (b : List A) (x : K) : K :=
  (b.zipIdx.map (fun t => val a t.1 * x ^ t.2)).sum

def polyU {K : Type} [Field K] [NumberField K] (a : K) (b : List A) : Polynomial K :=
  (b.zipIdx.map (fun t => Polynomial.C (val a t.1) * Polynomial.X ^ t.2)).sum

def pts {K : Type} [Field K] [NumberField K] (a : K) (w : Lst) : List (K × K) :=
  w.map (fun x => (val a x.1, val a x.2))

def Zset {K : Type} [Field K] [NumberField K] (a : K) (p : P) : Set (K × K) :=
  {u : K × K | (p.map (fun t => val a t.1 * u.1 ^ t.2.1 * u.2 ^ t.2.2)).sum = 0}

lemma H_cons {K : Type} [Field K] [NumberField K] (a : K) (t : A × ℕ × ℕ) (p : P) :
    H a (t :: p) = C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2 + H a p := by
  simp [H]

lemma H_append {K : Type} [Field K] [NumberField K] (a : K) (p q : P) :
    H a (p ++ q) = H a p + H a q := by
  simp [H]

lemma aeval_H_eq_sum {K : Type} [Field K] [NumberField K] (a : K) (p : P) (x y : K) :
    MvPolynomial.aeval ![x, y] (H a p) =
      (p.map (fun t => val a t.1 * x ^ t.2.1 * y ^ t.2.2)).sum := by
  induction p with
  | nil => simp [H]
  | cons t p ih =>
    rw [H_cons, map_add, map_mul, map_mul, aeval_C, map_pow, map_pow, aeval_X, aeval_X, ih]
    simp

lemma mem_Zset_iff {K : Type} [Field K] [NumberField K] (a : K) (p : P) (u : K × K) :
    u ∈ Zset a p ↔ MvPolynomial.aeval ![u.1, u.2] (H a p) = 0 := by
  simp [Zset, aeval_H_eq_sum]

lemma polyU_cons {K : Type} [Field K] [NumberField K] (a : K) (c : A) (b : List A) :
    polyU a (c :: b) = Polynomial.C (val a c) + polyU a b * Polynomial.X := by
  unfold polyU
  rw [List.zipIdx_cons', List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_right]
  simp [Function.comp_def, pow_succ, mul_assoc]

lemma ev_cons {K : Type} [Field K] [NumberField K] (a : K) (c : A) (b : List A) (x : K) :
    ev a (c :: b) x = val a c + ev a b x * x := by
  unfold ev
  rw [List.zipIdx_cons', List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_right]
  simp [Function.comp_def, pow_succ, mul_assoc]

lemma eval_polyU {K : Type} [Field K] [NumberField K] (a : K) (b : List A) (x : K) :
    Polynomial.eval x (polyU a b) = ev a b x := by
  induction b with
  | nil => simp [polyU, ev]
  | cons c b ih =>
    rw [polyU_cons, ev_cons, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_mul,
      Polynomial.eval_X, ih]

lemma polyU_coeff {K : Type} [Field K] [NumberField K] (a : K) (b : List A) :
    ∀ i : ℕ, (polyU a b).coeff i = val a (b.getD i []) := by
  induction b with
  | nil =>
    intro i
    simp [polyU, val, pol]
  | cons c b ih =>
    intro i
    rw [polyU_cons]
    cases i with
    | zero => simp
    | succ i => simp [ih]

lemma polyU_onto {K : Type} [Field K] [NumberField K] (a : K)
    (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤) (h : Polynomial K) :
    ∃ b : List A, polyU a b = h := by
  classical
  have hcov : ∀ i : ℕ, ∃ v : A, val a v = h.coeff i := fun i => ZSearch.valCover a ha (h.coeff i)
  choose cf hcf using hcov
  refine ⟨List.ofFn (fun i : Fin (h.natDegree + 1) => cf i.1), ?_⟩
  ext i
  rw [polyU_coeff]
  by_cases hi : i < h.natDegree + 1
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp [hi])]
    simp only [Option.getD_some, List.getElem_ofFn, hcf]
  · have hlt : h.natDegree < i := by omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]
    simp [val, pol, Polynomial.coeff_eq_zero_of_natDegree_lt hlt]

lemma aeval_X0_injective {K : Type} [Field K] :
    Function.Injective (Polynomial.aeval (R := K) (X 0 : MvPolynomial (Fin 2) K)) := by
  intro f g hfg
  have hev : ∀ p : Polynomial K,
      MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) p) = p := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp [hp, hq]
    | monomial n c => simp [Polynomial.C_mul_X_pow_eq_monomial]
  have h1 := congrArg (MvPolynomial.aeval ![Polynomial.X, (0 : Polynomial K)]) hfg
  rw [hev, hev] at h1
  exact h1

def uniToP (b : List A) : P :=
  (List.range b.length).map (fun i => (b.getD i [], i, 0))

lemma uniToP_eq_zipIdx (b : List A) :
    uniToP b = b.zipIdx.map (fun t => (t.1, t.2, 0)) := by
  refine List.ext_getElem (by simp [uniToP]) ?_
  intro i hi1 hi2
  have hib : i < b.length := by simpa [uniToP] using hi1
  simp [uniToP, List.getD_eq_getElem?_getD, hib]

lemma H_uniToP {K : Type} [Field K] [NumberField K] (a : K) (b : List A) :
    H a (uniToP b) = Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a b) := by
  rw [uniToP_eq_zipIdx]
  unfold H polyU
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  ext t
  simp [Function.comp_def]

lemma evalZero_uniToP_iff {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hl : minpoly ℚ a = pol l) (b : List A) (x : A) :
    evalZero l (uniToP b) x [] = true ↔ ev a b (val a x) = 0 := by
  rw [FieldSysCommon.evalZero_iff a hl, uniToP_eq_zipIdx, List.map_map]
  simp [ev, Function.comp_def]

def toN (p : P) : N :=
  p.map (fun t => (t.1, List.replicate t.2.1 0 ++ List.replicate t.2.2 1))

lemma toN_ok (p : P) : ∀ t ∈ toN p, ∀ i ∈ t.2, i < 2 := by
  intro t ht i hi
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp ht
  rcases List.mem_append.mp hi with h0 | h1
  · have := List.eq_of_mem_replicate h0
    omega
  · have := List.eq_of_mem_replicate h1
    omega

private lemma prod_replicate_lt {K : Type} [Field K] (k j : ℕ) (hj : j < 2) :
    ((List.replicate k j).map (fun i =>
      if h : i < 2 then (X (⟨i, h⟩ : Fin 2) : MvPolynomial (Fin 2) K) else 0)).prod =
      X (⟨j, hj⟩ : Fin 2) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.replicate_succ, List.map_cons, List.prod_cons, dite_eq_left hj, ih, pow_succ']

lemma poly_toN {K : Type} [Field K] [NumberField K] (a : K) (p : P) :
    ZeroCode.poly a 2 (toN p) = H a p := by
  unfold ZeroCode.poly H toN
  rw [List.map_map]
  congr 1
  refine List.map_congr_left fun t _ => ?_
  simp only [Function.comp_def, List.map_append, List.prod_append,
    prod_replicate_lt t.2.1 0 (by decide), prod_replicate_lt t.2.2 1 (by decide), mul_assoc]
  rfl

def dx (p : P) : P :=
  p.flatMap fun t => List.replicate t.2.1 (t.1, t.2.1 - 1, t.2.2)

def dy (p : P) : P :=
  p.flatMap fun t => List.replicate t.2.2 (t.1, t.2.1, t.2.2 - 1)

private lemma pderiv_X_pow_same {K : Type} [Field K] (k : Fin 2) (n : ℕ) :
    pderiv k ((X k : MvPolynomial (Fin 2) K) ^ n) =
      (n : MvPolynomial (Fin 2) K) * X k ^ (n - 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    cases n with
    | zero => simp [pderiv_X]
    | succ m =>
      rw [pow_succ, pderiv_mul, ih, pderiv_X_self]
      push_cast
      ring

private lemma pderiv_X_pow_other {K : Type} [Field K] {k l : Fin 2} (hne : l ≠ k) (n : ℕ) :
    pderiv k ((X l : MvPolynomial (Fin 2) K) ^ n) = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, pderiv_mul, ih, pderiv_X, Pi.single_eq_of_ne hne]
    ring

lemma H_dx {K : Type} [Field K] [NumberField K] (a : K) (p : P) :
    H a (dx p) = pderiv 0 (H a p) := by
  induction p with
  | nil => simp [dx, H]
  | cons t p ih =>
    rcases t with ⟨c, i, j⟩
    change H a (List.replicate i (c, i - 1, j) ++ dx p) = _
    rw [H_append, ih, H_cons, map_add]
    congr 1
    have hrep : H a (List.replicate i (c, i - 1, j)) =
        (i : MvPolynomial (Fin 2) K) * (C (val a c) * X 0 ^ (i - 1) * X 1 ^ j) := by
      simp [H, nsmul_eq_mul]
    rw [hrep, pderiv_mul, pderiv_mul, pderiv_C, pderiv_X_pow_same,
      pderiv_X_pow_other (by decide : (1 : Fin 2) ≠ 0)]
    ring

lemma H_dy {K : Type} [Field K] [NumberField K] (a : K) (p : P) :
    H a (dy p) = pderiv 1 (H a p) := by
  induction p with
  | nil => simp [dy, H]
  | cons t p ih =>
    rcases t with ⟨c, i, j⟩
    change H a (List.replicate j (c, i, j - 1) ++ dy p) = _
    rw [H_append, ih, H_cons, map_add]
    congr 1
    have hrep : H a (List.replicate j (c, i, j - 1)) =
        (j : MvPolynomial (Fin 2) K) * (C (val a c) * X 0 ^ i * X 1 ^ (j - 1)) := by
      simp [H, nsmul_eq_mul]
    rw [hrep, pderiv_mul, pderiv_mul, pderiv_C, pderiv_X_pow_same,
      pderiv_X_pow_other (by decide : (0 : Fin 2) ≠ 1)]
    ring

def evalAtC (p : P) (c : A) : P :=
  p.map (fun t => (mulA t.1 (powA c t.2.2), t.2.1, 0))

lemma H_evalAtC {K : Type} [Field K] [NumberField K] (a : K) (p : P) (c : A) :
    H a (evalAtC p c) = MvPolynomial.aeval ![X 0, C (val a c)] (H a p) := by
  induction p with
  | nil => simp [evalAtC, H]
  | cons t p ih =>
    rcases t with ⟨coeff, i, j⟩
    change H a ((mulA coeff (powA c j), i, 0) :: evalAtC p c) = _
    rw [H_cons, H_cons, map_add, map_mul, map_mul, aeval_C, map_pow, map_pow, aeval_X, aeval_X]
    rw [ih, FieldSysCommon.val_mulA, FieldSysCommon.val_powA]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, pow_zero, mul_one,
      map_mul, map_pow, algebraMap_eq]
    ring

def mulP (p q : P) : P :=
  p.foldr (fun u r =>
    q.map (fun v => (mulA u.1 v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)) ++ r) []

lemma H_mulP {K : Type} [Field K] [NumberField K] (a : K) (p q : P) :
    H a (mulP p q) = H a p * H a q := by
  have hrow : ∀ u : A × ℕ × ℕ,
      H a (q.map (fun v => (mulA u.1 v.1, u.2.1 + v.2.1, u.2.2 + v.2.2))) =
        (C (val a u.1) * X 0 ^ u.2.1 * X 1 ^ u.2.2) * H a q := by
    intro u
    induction q with
    | nil => simp [H]
    | cons v q ih =>
      rw [List.map_cons, H_cons, H_cons, ih, mul_add, FieldSysCommon.val_mulA,
        map_mul, pow_add, pow_add]
      ring
  induction p with
  | nil => simp [mulP, H]
  | cons u p ih =>
    change H a (q.map (fun v => (mulA u.1 v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)) ++ mulP p q) = _
    rw [H_append, hrow u, ih, H_cons, add_mul]

def powP (y : P) (n : ℕ) : P :=
  Nat.rec (motive := fun _ => P) [([1], 0, 0)] (fun _ r => mulP r y) n

lemma H_powP {K : Type} [Field K] [NumberField K] (a : K) (y : P) (n : ℕ) :
    H a (powP y n) = H a y ^ n := by
  induction n with
  | zero => simp [powP, H, val, pol]
  | succ n ih =>
    change H a (mulP (powP y n) y) = _
    rw [H_mulP, ih, pow_succ]

def shearedY (hb : List A) (c : A) : P :=
  (c, 0, 0) :: (uniToP hb).map (fun t => (t.1, t.2.1, t.2.2 + 1))

lemma H_shearedY {K : Type} [Field K] [NumberField K] (a : K) (hb : List A) (c : A) :
    H a (shearedY hb c) =
      C (val a c) + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a hb) * X 1 := by
  unfold shearedY
  rw [H_cons, ← H_uniToP]
  simp only [pow_zero, mul_one]
  congr 1
  have hmul : ∀ q : P, H a (q.map (fun t => (t.1, t.2.1, t.2.2 + 1))) = H a q * X 1 := by
    intro q
    induction q with
    | nil => simp [H]
    | cons t q ih =>
      rw [List.map_cons, H_cons, H_cons, ih, add_mul, pow_succ]
      ring
  exact hmul (uniToP hb)

def shearP (hb : List A) (c : A) (p : P) : P :=
  p.foldr (fun t r => mulP [(t.1, t.2.1, 0)] (powP (shearedY hb c) t.2.2) ++ r) []

lemma H_shearP {K : Type} [Field K] [NumberField K] (a : K) (hb : List A) (c : A) (p : P) :
    H a (shearP hb c p) =
      MvPolynomial.aeval
        ![X 0, C (val a c) + Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a hb) * X 1]
        (H a p) := by
  induction p with
  | nil => simp [shearP, H]
  | cons t p ih =>
    change H a (mulP [(t.1, t.2.1, 0)] (powP (shearedY hb c) t.2.2) ++ shearP hb c p) = _
    rw [H_append, H_mulP, H_powP, H_shearedY, ih,
      show H a (t :: p) = C (val a t.1) * X 0 ^ t.2.1 * X 1 ^ t.2.2 + H a p from H_cons a t p,
      map_add, map_mul, map_mul, aeval_C, map_pow, map_pow, aeval_X, aeval_X]
    simp [H, algebraMap_eq]

section Programs

private lemma replicateP {α : Type} [Primcodable α] :
    Primrec₂ (fun (x : α) (n : ℕ) => List.replicate n x) := by
  have h := Primrec.nat_rec
    (g := fun (x : α) (u : ℕ × List α) => x :: u.2)
    (Primrec.const ([] : List α))
    (Primrec.list_cons.comp Primrec.fst (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun x n => ?_
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    exact congrArg (List.cons x) ih

lemma uniToP_C : Computable uniToP := by
  have h : Primrec uniToP :=
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (((Primrec.list_getD ([] : A)).comp Primrec.fst Primrec.snd).pair
        (Primrec.snd.pair (Primrec.const 0))).to₂
  exact h.to_comp

lemma toN_C : Computable toN := by
  have h0 : Primrec (fun t : A × ℕ × ℕ => List.replicate t.2.1 0) :=
    replicateP.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)
  have h1 : Primrec (fun t : A × ℕ × ℕ => List.replicate t.2.2 1) :=
    replicateP.comp (Primrec.const 1) (Primrec.snd.comp Primrec.snd)
  have hterm : Primrec (fun t : A × ℕ × ℕ =>
      (t.1, List.replicate t.2.1 0 ++ List.replicate t.2.2 1)) :=
    Primrec.fst.pair (Primrec.list_append.comp h0 h1)
  exact (Primrec.list_map Primrec.id (hterm.comp Primrec.snd).to₂).to_comp

lemma dxC : Computable dx := by
  have hterm : Primrec (fun t : A × ℕ × ℕ =>
      List.replicate t.2.1 (t.1, t.2.1 - 1, t.2.2)) :=
    replicateP.comp
      (Primrec.fst.pair ((Primrec.nat_sub.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)).pair
        (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)
  exact (Primrec.list_flatMap Primrec.id (hterm.comp Primrec.snd).to₂).to_comp

lemma dyC : Computable dy := by
  have hterm : Primrec (fun t : A × ℕ × ℕ =>
      List.replicate t.2.2 (t.1, t.2.1, t.2.2 - 1)) :=
    replicateP.comp
      (Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1))))
      (Primrec.snd.comp Primrec.snd)
  exact (Primrec.list_flatMap Primrec.id (hterm.comp Primrec.snd).to₂).to_comp

lemma evalAtCC : Computable₂ evalAtC := by
  have hterm : Computable₂ (fun (pc : P × A) (t : A × ℕ × ℕ) =>
      (mulA t.1 (powA pc.2 t.2.2), t.2.1, 0)) :=
    ((mulAC.comp (fst.comp snd)
      (powAC.comp (snd.comp fst) (snd.comp (snd.comp snd)))).pair
      ((fst.comp (snd.comp snd)).pair (const 0))).to₂
  exact (mapC fst hterm).to₂

lemma mulPC : Computable₂ mulP := by
  have hpair : Computable₂ (fun (u v : A × ℕ × ℕ) =>
      (mulA u.1 v.1, u.2.1 + v.2.1, u.2.2 + v.2.2)) :=
    ((mulAC.comp (fst.comp fst) (fst.comp snd)).pair
      ((Primrec.nat_add.to_comp.comp (fst.comp (snd.comp fst)) (fst.comp (snd.comp snd))).pair
        (Primrec.nat_add.to_comp.comp (snd.comp (snd.comp fst)) (snd.comp (snd.comp snd))))).to₂
  have hrow : Computable₂ (fun (pq : P × P) (ur : (A × ℕ × ℕ) × P) =>
      pq.2.map (fun v => (mulA ur.1.1 v.1, ur.1.2.1 + v.2.1, ur.1.2.2 + v.2.2)) ++ ur.2) :=
    (list_append.comp
      (mapC (snd.comp fst) (hpair.comp (fst.comp (snd.comp fst)) snd).to₂)
      (snd.comp snd)).to₂
  exact (foldC fst (const []) hrow).to₂

lemma powPC : Computable₂ powP :=
  (Computable.nat_rec (h := fun (yn : P × ℕ) (kr : ℕ × P) => mulP kr.2 yn.1)
    snd (const [([1], 0, 0)]) (mulPC.comp (snd.comp snd) (fst.comp fst)).to₂).to₂

lemma shearedYC : Computable₂ shearedY := by
  have hshift : Primrec (fun t : A × ℕ × ℕ => (t.1, t.2.1, t.2.2 + 1)) :=
    Primrec.fst.pair ((Primrec.fst.comp Primrec.snd).pair
      (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))
  have hmap : Computable (fun q : P => q.map (fun t => (t.1, t.2.1, t.2.2 + 1))) :=
    (Primrec.list_map Primrec.id (hshift.comp Primrec.snd).to₂).to_comp
  exact (list_cons.comp (snd.pair (const (0, 0))) (hmap.comp (uniToP_C.comp fst))).to₂

lemma shearPC : Computable (fun inp : List A × A × P => shearP inp.1 inp.2.1 inp.2.2) := by
  have hsingle : Computable (fun t : A × ℕ × ℕ => [(t.1, t.2.1, 0)]) :=
    list_cons.comp (fst.pair ((fst.comp snd).pair (const 0))) (const [])
  have hstep : Computable₂ (fun (inp : List A × A × P) (tr : (A × ℕ × ℕ) × P) =>
      mulP [(tr.1.1, tr.1.2.1, 0)] (powP (shearedY inp.1 inp.2.1) tr.1.2.2) ++ tr.2) :=
    (list_append.comp
      (mulPC.comp
        (hsingle.comp (fst.comp snd))
        (powPC.comp
          (shearedYC.comp (fst.comp fst) (fst.comp (snd.comp fst)))
          (snd.comp (snd.comp (fst.comp snd)))))
      (snd.comp snd)).to₂
  exact foldC (snd.comp snd) (const []) hstep

end Programs

def probe1 (inp : CutInp) (wit : Wit) : Bool :=
  !(isZero (inp.1, 2, toN (uniToP wit.1)))

def probe2 (inp : CutInp) (wit : Wit) : Bool :=
  inp.2.2.all (fun x => evalZero inp.1 (uniToP wit.1) x [])

def probe3 (inp : CutInp) (wit : Wit) : Bool :=
  isZero (inp.1, 2,
    times [([-1], [])] (toN (uniToP wit.1)) ++
    times wit.2.2.1 (toN inp.2.1) ++
    times wit.2.2.2.1 (toN (dx inp.2.1)) ++
    times wit.2.2.2.2.1 (toN (dy inp.2.1)))

def probe4 (inp : CutInp) (wit : Wit) : Bool :=
  isZero (inp.1, 2,
    times [([-1], [])] [([1], [])] ++
    times wit.2.2.2.2.2.1 (toN (uniToP wit.1)) ++
    times wit.2.2.2.2.2.2 (toN (evalAtC inp.2.1 wit.2.1)))

def probe (inp : CutInp) (wit : Wit) : Bool :=
  probe1 inp wit && probe2 inp wit && probe3 inp wit && probe4 inp wit

lemma probeC : Computable₂ probe := by
  let V := CutInp × Wit
  have fl : Computable (fun t : V => t.1.1) := fst.comp fst
  have fp : Computable (fun t : V => t.1.2.1) := fst.comp (snd.comp fst)
  have fB : Computable (fun t : V => t.1.2.2) := snd.comp (snd.comp fst)
  have fhb : Computable (fun t : V => t.2.1) := fst.comp snd
  have fc : Computable (fun t : V => t.2.2.1) := fst.comp (snd.comp snd)
  have fu : Computable (fun t : V => t.2.2.2.1) := fst.comp (snd.comp (snd.comp snd))
  have fv : Computable (fun t : V => t.2.2.2.2.1) := fst.comp (snd.comp (snd.comp (snd.comp snd)))
  have fw1 : Computable (fun t : V => t.2.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp snd))))
  have fb : Computable (fun t : V => t.2.2.2.2.2.2.1) :=
    fst.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
  have fd : Computable (fun t : V => t.2.2.2.2.2.2.2) :=
    snd.comp (snd.comp (snd.comp (snd.comp (snd.comp (snd.comp snd)))))
  have fhP : Computable (fun t : V => uniToP t.2.1) := uniToP_C.comp fhb
  have fhN : Computable (fun t : V => toN (uniToP t.2.1)) := toN_C.comp fhP
  have fpN : Computable (fun t : V => toN t.1.2.1) := toN_C.comp fp
  have fdxN : Computable (fun t : V => toN (dx t.1.2.1)) := toN_C.comp (dxC.comp fp)
  have fdyN : Computable (fun t : V => toN (dy t.1.2.1)) := toN_C.comp (dyC.comp fp)
  have fpcN : Computable (fun t : V => toN (evalAtC t.1.2.1 t.2.2.1)) :=
    toN_C.comp (evalAtCC.comp fp fc)
  have c1 : Computable (fun t : V => probe1 t.1 t.2) :=
    Primrec.not.to_comp.comp (isZeroC.comp (fl.pair ((const 2).pair fhN)))
  have c2 : Computable (fun t : V => probe2 t.1 t.2) :=
    allC fB (evalZeroC.comp ((fl.comp fst).pair ((fhP.comp fst).pair (snd.pair (const []))))).to₂
  have s3 : Computable (fun t : V =>
      times [([-1], [])] (toN (uniToP t.2.1)) ++
      times t.2.2.2.1 (toN t.1.2.1) ++
      times t.2.2.2.2.1 (toN (dx t.1.2.1)) ++
      times t.2.2.2.2.2.1 (toN (dy t.1.2.1))) :=
    list_append.comp
      (list_append.comp
        (list_append.comp
          (timesC.comp (const [([-1], [])]) fhN)
          (timesC.comp fu fpN))
        (timesC.comp fv fdxN))
      (timesC.comp fw1 fdyN)
  have c3 : Computable (fun t : V => probe3 t.1 t.2) :=
    isZeroC.comp (fl.pair ((const 2).pair s3))
  have s4 : Computable (fun t : V =>
      times [([-1], [])] [([1], [])] ++
      times t.2.2.2.2.2.2.1 (toN (uniToP t.2.1)) ++
      times t.2.2.2.2.2.2.2 (toN (evalAtC t.1.2.1 t.2.2.1))) :=
    list_append.comp
      (list_append.comp
        (timesC.comp (const [([-1], [])]) (const [([1], [])]))
        (timesC.comp fb fhN))
      (timesC.comp fd fpcN)
  have c4 : Computable (fun t : V => probe4 t.1 t.2) :=
    isZeroC.comp (fl.pair ((const 2).pair s4))
  exact (Primrec.and.to_comp.comp
    (Primrec.and.to_comp.comp (Primrec.and.to_comp.comp c1 c2) c3) c4).to₂

private lemma poly_negOne {K : Type} [Field K] [NumberField K] (a : K) :
    ZeroCode.poly a 2 [([-1], [])] = (-1 : MvPolynomial (Fin 2) K) := by
  simp [ZeroCode.poly, ZeroCode.val, ZeroCode.pol]

private lemma poly_oneN {K : Type} [Field K] [NumberField K] (a : K) :
    ZeroCode.poly a 2 [([1], [])] = (1 : MvPolynomial (Fin 2) K) := by
  simp [ZeroCode.poly, ZeroCode.val, ZeroCode.pol]

private lemma poly_append2 {K : Type} [Field K] [NumberField K] (a : K) (f g : N) :
    ZeroCode.poly a 2 (f ++ g) = ZeroCode.poly a 2 f + ZeroCode.poly a 2 g := by
  simp [ZeroCode.poly]

private lemma probe1_iff {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hl : minpoly ℚ a = pol l) (p : P) (B : List A) (wit : Wit) :
    probe1 (l, p, B) wit = true ↔ polyU a wit.1 ≠ 0 := by
  unfold probe1
  rw [Bool.not_eq_true', Bool.eq_false_iff, ne_eq, ZeroCode.isZero_spec a l hl 2, poly_toN,
    H_uniToP]
  exact ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h (aeval_X0_injective (by simpa using h0))⟩

private lemma probe2_iff {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hl : minpoly ℚ a = pol l) (p : P) (B : List A) (wit : Wit) :
    probe2 (l, p, B) wit = true ↔ ∀ x ∈ B, ev a wit.1 (val a x) = 0 := by
  simp [probe2, List.all_eq_true, evalZero_uniToP_iff a hl]

private lemma probe3_iff {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hl : minpoly ℚ a = pol l) (p : P) (B : List A) (wit : Wit) :
    probe3 (l, p, B) wit = true ↔
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a wit.1) =
        ZeroCode.poly a 2 wit.2.2.1 * H a p +
        ZeroCode.poly a 2 wit.2.2.2.1 * pderiv 0 (H a p) +
        ZeroCode.poly a 2 wit.2.2.2.2.1 * pderiv 1 (H a p) := by
  have hlin (A0 B0 C0 D0 : MvPolynomial (Fin 2) K) :
      (-1) * A0 + B0 + C0 + D0 = 0 ↔ A0 = B0 + C0 + D0 := by
    rw [show (-1) * A0 + B0 + C0 + D0 = (B0 + C0 + D0) - A0 by ring, sub_eq_zero, eq_comm]
  unfold probe3
  rw [ZeroCode.isZero_spec a l hl 2, poly_append2, poly_append2, poly_append2,
    ZeroCode.poly_times, ZeroCode.poly_times, ZeroCode.poly_times, ZeroCode.poly_times,
    poly_negOne, poly_toN, poly_toN, poly_toN, poly_toN, H_uniToP, H_dx, H_dy]
  exact hlin _ _ _ _

private lemma probe4_iff {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hl : minpoly ℚ a = pol l) (p : P) (B : List A) (wit : Wit) :
    probe4 (l, p, B) wit = true ↔
      (1 : MvPolynomial (Fin 2) K) =
        ZeroCode.poly a 2 wit.2.2.2.2.2.1 *
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a wit.1) +
        ZeroCode.poly a 2 wit.2.2.2.2.2.2 *
          MvPolynomial.aeval ![X 0, C (val a wit.2.1)] (H a p) := by
  have hlin (A0 B0 C0 : MvPolynomial (Fin 2) K) :
      (-1) * A0 + B0 + C0 = 0 ↔ A0 = B0 + C0 := by
    rw [show (-1) * A0 + B0 + C0 = (B0 + C0) - A0 by ring, sub_eq_zero, eq_comm]
  unfold probe4
  rw [ZeroCode.isZero_spec a l hl 2, poly_append2, poly_append2,
    ZeroCode.poly_times, ZeroCode.poly_times, ZeroCode.poly_times,
    poly_negOne, poly_oneN, poly_toN, poly_toN, H_uniToP, H_evalAtC]
  exact hlin _ _ _

lemma probe_iff {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hl : minpoly ℚ a = pol l) (p : P) (B : List A) (wit : Wit) :
    probe (l, p, B) wit = true ↔
      polyU a wit.1 ≠ 0 ∧
      (∀ x ∈ B, ev a wit.1 (val a x) = 0) ∧
      Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a wit.1) =
        ZeroCode.poly a 2 wit.2.2.1 * H a p +
        ZeroCode.poly a 2 wit.2.2.2.1 * pderiv 0 (H a p) +
        ZeroCode.poly a 2 wit.2.2.2.2.1 * pderiv 1 (H a p) ∧
      (1 : MvPolynomial (Fin 2) K) =
        ZeroCode.poly a 2 wit.2.2.2.2.2.1 *
          Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a wit.1) +
        ZeroCode.poly a 2 wit.2.2.2.2.2.2 *
          MvPolynomial.aeval ![X 0, C (val a wit.2.1)] (H a p) := by
  simp only [probe, Bool.and_eq_true, probe1_iff a hl, probe2_iff a hl, probe3_iff a hl,
    probe4_iff a hl]
  tauto

lemma exists_probe_wit {K : Type} [Field K] [NumberField K] (a : K) {l : A}
    (hl : minpoly ℚ a = pol l) (ha : Algebra.adjoin ℚ ({a} : Set K) = ⊤)
    (p : P) (B : List A)
    (h : Polynomial K) (c : K) (u v w1 b d : MvPolynomial (Fin 2) K)
    (hn : h ≠ 0) (hB : ∀ x ∈ B, Polynomial.eval (val a x) h = 0)
    (hsing : Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h =
      u * H a p + v * pderiv 0 (H a p) + w1 * pderiv 1 (H a p))
    (havoid : (1 : MvPolynomial (Fin 2) K) =
      b * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) h +
      d * MvPolynomial.aeval ![X 0, C c] (H a p)) :
    ∃ wit : Wit, probe (l, p, B) wit = true := by
  obtain ⟨hb, hhb⟩ := polyU_onto a ha h
  obtain ⟨cA, hcA⟩ := ZSearch.valCover a ha c
  obtain ⟨uN, huN⟩ := ZSearch.poly_onto a 2 ha u
  obtain ⟨vN, hvN⟩ := ZSearch.poly_onto a 2 ha v
  obtain ⟨w1N, hw1N⟩ := ZSearch.poly_onto a 2 ha w1
  obtain ⟨bN, hbN⟩ := ZSearch.poly_onto a 2 ha b
  obtain ⟨dN, hdN⟩ := ZSearch.poly_onto a 2 ha d
  refine ⟨(hb, cA, uN, vN, w1N, bN, dN), (probe_iff a hl p B _).mpr ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simpa [hhb] using hn
  · intro x hx
    rw [← eval_polyU, hhb]
    exact hB x hx
  · change Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a hb) =
      ZSearch.poly a 2 uN * H a p + ZSearch.poly a 2 vN * pderiv 0 (H a p) +
        ZSearch.poly a 2 w1N * pderiv 1 (H a p)
    rw [hhb, huN, hvN, hw1N]
    exact hsing
  · change (1 : MvPolynomial (Fin 2) K) =
      ZSearch.poly a 2 bN * Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a hb) +
      ZSearch.poly a 2 dN * MvPolynomial.aeval ![X 0, C (val a cA)] (H a p)
    rw [hhb, hcA, hbN, hdN]
    exact havoid

def toPair (xs : List A) : A × A := (xs.getD 0 [], xs.getD 1 [])

lemma toPairC : Computable toPair :=
  (((Primrec.list_getD ([] : A)).comp Primrec.id (Primrec.const 0)).pair
    ((Primrec.list_getD ([] : A)).comp Primrec.id (Primrec.const 1))).to_comp

private lemma aeval_eq_eval_K {K : Type} [Field K] (x : K) (f : Polynomial K) :
    Polynomial.aeval x f = Polynomial.eval x f := by
  simp

lemma fibre_list_spec {K : Type} [Field K] [NumberField K] [DecidableEq K] (a : K)
    (p : P) (hb : List A) (z : List (List A))
    (hnodup : (z.map (List.map (val a))).Nodup)
    (hset : ((z.map (List.map (val a))).toFinset : Set (List K)) =
      {w : List K | ∃ u : Fin 2 → K, w = List.ofFn u ∧
        ∀ f ∈ ([toN p, toN (uniToP hb)] : List N),
          MvPolynomial.eval u (ZeroCode.poly a 2 f) = 0}) :
    (pts a (z.map toPair)).Nodup ∧
      ∀ u : K × K, u ∈ pts a (z.map toPair) ↔ u ∈ Zset a p ∧ ev a hb u.1 = 0 := by
  have hlen : ∀ xs ∈ z, xs.length = 2 := by
    intro xs hxs
    have hmem : xs.map (val a) ∈ ((z.map (List.map (val a))).toFinset : Set (List K)) := by
      simp
      exact ⟨xs, hxs, rfl⟩
    rw [hset] at hmem
    obtain ⟨u, hu, _⟩ := hmem
    have hml : (xs.map (val a)).length = 2 := by rw [hu]; simp
    simpa using hml
  have hmap_pair : ∀ xs ∈ z,
      xs.map (val a) = [val a (toPair xs).1, val a (toPair xs).2] := by
    intro xs hxs
    have hl := hlen xs hxs
    rcases xs with _ | ⟨x0, _ | ⟨x1, _ | ⟨x2, rest⟩⟩⟩ <;> simp [toPair] at hl ⊢
  have hconv : z.map (List.map (val a)) =
      (pts a (z.map toPair)).map (fun u : K × K => [u.1, u.2]) := by
    unfold pts
    rw [List.map_map, List.map_map]
    refine List.map_congr_left ?_
    intro xs hxs
    exact hmap_pair xs hxs
  have hinj : Function.Injective (fun u : K × K => ([u.1, u.2] : List K)) := by
    rintro ⟨x1, y1⟩ ⟨x2, y2⟩ heq
    simp at heq
    exact Prod.ext heq.1 heq.2
  have hnodup' : (pts a (z.map toPair)).Nodup := by
    rw [hconv] at hnodup
    exact List.Nodup.of_map _ hnodup
  refine ⟨hnodup', ?_⟩
  intro u
  have hiff_list : u ∈ pts a (z.map toPair) ↔ [u.1, u.2] ∈ z.map (List.map (val a)) := by
    rw [hconv, List.mem_map]
    constructor
    · intro hu
      exact ⟨u, hu, rfl⟩
    · rintro ⟨v, hv, hvu⟩
      exact hinj hvu ▸ hv
  rw [hiff_list]
  have hfin : [u.1, u.2] ∈ z.map (List.map (val a)) ↔
      [u.1, u.2] ∈ ((z.map (List.map (val a))).toFinset : Set (List K)) := by
    simp
  rw [hfin, hset]
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨v, hv, hzero⟩
    have hv0 : u.1 = v 0 := by
      have := congrArg (fun l => l.getD 0 0) hv
      simpa [List.ofFn_succ] using this
    have hv1 : u.2 = v 1 := by
      have := congrArg (fun l => l.getD 1 0) hv
      simpa [List.ofFn_succ] using this
    have hveq : v = ![u.1, u.2] := by
      funext i
      fin_cases i
      · exact hv0.symm
      · exact hv1.symm
    have hp0 := hzero (toN p) (by simp)
    have hh0 := hzero (toN (uniToP hb)) (by simp)
    rw [poly_toN, hveq, ← aeval_eq_eval] at hp0
    rw [poly_toN, H_uniToP, hveq, ← aeval_eq_eval] at hh0
    refine ⟨(mem_Zset_iff a p u).mpr hp0, ?_⟩
    rw [← eval_polyU]
    have hev0 : MvPolynomial.aeval ![u.1, u.2]
        (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a hb)) =
        Polynomial.eval u.1 (polyU a hb) := by
      rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
      exact aeval_eq_eval_K u.1 (polyU a hb)
    exact hev0.symm.trans hh0
  · rintro ⟨hup, huh⟩
    refine ⟨![u.1, u.2], ?_, ?_⟩
    · simp [List.ofFn_succ]
    · intro f hf
      rcases List.mem_cons.mp hf with rfl | hf2
      · rw [poly_toN, ← aeval_eq_eval]
        exact (mem_Zset_iff a p u).mp hup
      · rcases List.mem_singleton.mp hf2 with rfl
        rw [poly_toN, H_uniToP, ← aeval_eq_eval]
        rw [← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X, aeval_eq_eval_K, eval_polyU]
        exact huh

theorem exists_cut_engine :
    ∃ cut : CutInp →. P × List A × A × Lst,
      Partrec cut ∧
      ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A),
        (minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤) →
        ∀ (p : P) (B : List A),
          (∃ wit : Wit, probe (l, p, B) wit = true) →
          (∀ wit : Wit, probe (l, p, B) wit = true →
            ringKrullDim (MvPolynomial (Fin 2) (AlgebraicClosure K) ⧸
              Ideal.span ({MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p),
                MvPolynomial.map (algebraMap K (AlgebraicClosure K))
                  (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a wit.1))} :
                Set (MvPolynomial (Fin 2) (AlgebraicClosure K)))) ≤ 0) →
          ∃ wit : Wit,
            probe (l, p, B) wit = true ∧
            ∃ w : Lst,
              (shearP wit.1 wit.2.1 p, wit.1, wit.2.1, w) ∈ cut (l, p, B) ∧
              (pts a w).Nodup ∧
              ∀ u : K × K, u ∈ pts a w ↔ u ∈ Zset a p ∧ ev a wit.1 u.1 = 0 := by
  classical
  obtain ⟨seek, seekC, seek_spec⟩ := FieldSysCommon.search probeC
  obtain ⟨enumZ, enumZC, enumZ_spec⟩ := Conjectures.CenterManuscripts.FieldZeroDimensionalList
  let makeSys : CutInp × Wit → A × ℕ × List N := fun t =>
    (t.1.1, 2, [toN t.1.2.1, toN (uniToP t.2.1)])
  have makeSysC : Computable makeSys :=
    (fst.comp fst).pair
      ((const 2).pair
        (list_cons.comp
          (toN_C.comp (fst.comp (snd.comp fst)))
          (list_cons.comp
            (toN_C.comp (uniToP_C.comp (fst.comp snd)))
            (const []))))
  let pack : (CutInp × Wit) × List (List A) → P × List A × A × Lst := fun t =>
    (shearP t.1.2.1 t.1.2.2.1 t.1.1.2.1, t.1.2.1, t.1.2.2.1, t.2.map toPair)
  have packC : Computable pack :=
    (shearPC.comp
      ((fst.comp (snd.comp fst)).pair
        ((fst.comp (snd.comp (snd.comp fst))).pair
          (fst.comp (snd.comp (fst.comp fst)))))).pair
      ((fst.comp (snd.comp fst)).pair
        ((fst.comp (snd.comp (snd.comp fst))).pair
          (mapC snd (toPairC.comp snd).to₂)))
  let cut : CutInp →. P × List A × A × Lst := fun inp =>
    (seek inp).bind fun wit =>
      (enumZ (makeSys (inp, wit))).map fun z => pack ((inp, wit), z)
  have cutC : Partrec cut := by
    have hinner : Partrec (fun tw : CutInp × Wit =>
        (enumZ (makeSys tw)).map fun z => pack (tw, z)) :=
      (enumZC.comp makeSysC).map packC.to₂
    exact seekC.bind hinner.to₂
  refine ⟨cut, cutC, ?_⟩
  intro K _ _ a l hv p B hex hdim
  obtain ⟨wit, hwit_mem, hwit_ok⟩ := seek_spec (l, p, B) hex
  let s : List N := [toN p, toN (uniToP wit.1)]
  have hok : ∀ f ∈ s, ∀ t ∈ f, ∀ i ∈ t.2, i < 2 := by
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hf2
    · exact toN_ok p
    · rcases List.mem_singleton.mp hf2 with rfl
      exact toN_ok (uniToP wit.1)
  have hdim_s :
      ringKrullDim (MvPolynomial (Fin 2) (AlgebraicClosure K) ⧸
        Ideal.span ((MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘ ZeroCode.poly a 2) ''
          (s.toFinset : Set N))) ≤ 0 := by
    have himg :
        (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) ∘ ZeroCode.poly a 2) ''
          (s.toFinset : Set N) =
        ({MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (H a p),
          MvPolynomial.map (algebraMap K (AlgebraicClosure K))
            (Polynomial.aeval (X 0 : MvPolynomial (Fin 2) K) (polyU a wit.1))} :
          Set (MvPolynomial (Fin 2) (AlgebraicClosure K))) := by
      ext x
      simp only [s, List.toFinset_cons, List.toFinset_nil, insert_empty_eq, Finset.coe_insert,
        Finset.coe_singleton, Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff,
        Function.comp_apply]
      constructor
      · rintro ⟨f, rfl | rfl, rfl⟩
        · left; rw [poly_toN]
        · right; rw [poly_toN, H_uniToP]
      · rintro (rfl | rfl)
        · exact ⟨toN p, Or.inl rfl, by rw [poly_toN]⟩
        · exact ⟨toN (uniToP wit.1), Or.inr rfl, by rw [poly_toN, H_uniToP]⟩
    rw [himg]
    exact hdim wit hwit_ok
  obtain ⟨z, hz_mem, hnodup, hset⟩ := enumZ_spec K a l hv 2 s hok hdim_s
  have hmem_cut : (shearP wit.1 wit.2.1 p, wit.1, wit.2.1, z.map toPair) ∈ cut (l, p, B) := by
    refine Part.mem_bind_iff.mpr ⟨wit, hwit_mem, ?_⟩
    exact Part.mem_map (fun z' => pack (((l, p, B), wit), z')) hz_mem
  have hfib := fibre_list_spec a p wit.1 z hnodup hset
  exact ⟨wit, hwit_ok, z.map toPair, hmem_cut, hfib.1, hfib.2⟩

end

end Conjectures.CenterManuscripts.FieldPositiveFibreDeletionAux
