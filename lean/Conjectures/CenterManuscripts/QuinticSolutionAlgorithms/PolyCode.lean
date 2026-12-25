import Mathlib
import Conjectures.CenterManuscripts.QuinticFixedEquation.Local

namespace QuinticSolAlg

open Polynomial

/-- Decode an ascending coefficient list as a rational function (matches frozen statement). -/
noncomputable def val (a : List ℤ) : RatFunc ℚ :=
  a.foldr (fun z t => (z : RatFunc ℚ) + RatFunc.X * t) 0

noncomputable def frac (a : List ℤ × List ℤ) : RatFunc ℚ :=
  val a.1 / val a.2

noncomputable def pair (a : (List ℤ × List ℤ) × (List ℤ × List ℤ)) : RatFunc ℚ × RatFunc ℚ :=
  (frac a.1, frac a.2)

/-- Decode an ascending coefficient list as an integer polynomial. -/
noncomputable def listToPoly (a : List ℤ) : Polynomial ℤ :=
  a.foldr (fun z p => Polynomial.C z + Polynomial.X * p) 0

lemma val_eq_psi (a : List ℤ) : val a = QFE.psi (listToPoly a) := by
  induction a with
  | nil =>
    simp [val, listToPoly, QFE.psi]
  | cons z zs ih =>
    change (z : RatFunc ℚ) + RatFunc.X * val zs = QFE.psi (Polynomial.C z + Polynomial.X * listToPoly zs)
    rw [ih, map_add, map_mul]
    have hC : QFE.psi (Polynomial.C z) = (z : RatFunc ℚ) := by simp [QFE.psi]
    rw [hC, QFE.psi_X]

lemma listToPoly_coeff (a : List ℤ) (k : ℕ) :
    (listToPoly a).coeff k = a[k]?.getD 0 := by
  induction a generalizing k with
  | nil => simp [listToPoly]
  | cons z zs ih =>
    change (Polynomial.C z + Polynomial.X * listToPoly zs).coeff k = (z :: zs)[k]?.getD 0
    rw [Polynomial.coeff_add, Polynomial.coeff_C]
    cases k with
    | zero => simp
    | succ k => simp [Polynomial.coeff_X_mul, ih k]

lemma listToPoly_eq_zero_iff (a : List ℤ) :
    listToPoly a = 0 ↔ ∀ z ∈ a, z = 0 := by
  constructor
  · intro h z hz
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hz
    have hc := congrArg (fun p : Polynomial ℤ => p.coeff k) h
    rw [listToPoly_coeff, Polynomial.coeff_zero, List.getElem?_eq_getElem hk] at hc
    exact hc
  · intro h
    ext k
    rw [listToPoly_coeff, Polynomial.coeff_zero]
    cases hget : a[k]? with
    | none => rfl
    | some z =>
      exact h z (List.mem_of_getElem? hget)

/-! ## Primrec helpers for `ℤ`, `Bool`, `Option`, `List` -/

lemma encode_int_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Nat.bit false n = 2 * n
  exact congrFun Nat.bit_false n

lemma encode_int_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Nat.bit true n = 2 * n + 1
  exact congrFun Nat.bit_true n

lemma primrec_int_ofNat : Primrec (Int.ofNat : ℕ → ℤ) := by
  rw [← Primrec.encode_iff]
  exact (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n => (encode_int_ofNat n).symm

lemma primrec_int_negSucc : Primrec (Int.negSucc : ℕ → ℤ) := by
  rw [← Primrec.encode_iff]
  exact (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id)).of_eq fun n =>
    (encode_int_negSucc n).symm

lemma primrec_int_natAbs : Primrec (Int.natAbs : ℤ → ℕ) := by
  have h : Primrec (fun z : ℤ => Nat.div (Encodable.encode z + 1) 2) :=
    Primrec.nat_div.comp (Primrec.succ.comp Primrec.encode) (Primrec.const 2)
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat]
    change (2 * n + 1) / 2 = n
    omega
  | negSucc n =>
    rw [encode_int_negSucc]
    change (2 * n + 1 + 1) / 2 = n + 1
    omega

lemma primrec_int_nonneg : Primrec (fun z : ℤ => decide (0 ≤ z)) := by
  have h : Primrec (fun z : ℤ => decide (Nat.mod (Encodable.encode z) 2 = 0)) :=
    PrimrecPred.decide (Primrec.eq.comp
      (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    rw [encode_int_ofNat]
    have h1 : Nat.mod (2 * n) 2 = 0 := Nat.mul_mod_right 2 n
    simp [h1]
  | negSucc n =>
    rw [encode_int_negSucc]
    have h1 : Nat.mod (2 * n + 1) 2 = 1 := Nat.mul_add_mod 2 n 1
    simp [h1]

lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  have h : Primrec (fun z : ℤ =>
      bif decide (z = 0) then (0 : ℤ)
      else bif decide (0 ≤ z) then Int.negSucc (Nat.pred z.natAbs)
      else Int.ofNat z.natAbs) :=
    Primrec.cond (PrimrecPred.decide (Primrec.eq.comp Primrec.id (Primrec.const (0 : ℤ))))
      (Primrec.const (0 : ℤ))
      (Primrec.cond primrec_int_nonneg
        (primrec_int_negSucc.comp (Primrec.pred.comp primrec_int_natAbs))
        (primrec_int_ofNat.comp primrec_int_natAbs))
  refine h.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => simp; omega
  | negSucc n => simp

lemma primrec_int_ofNat_sub : Primrec₂ (fun a b : ℕ => (a : ℤ) - (b : ℤ)) := by
  have h : Primrec₂ (fun a b : ℕ =>
      bif decide (b ≤ a) then Int.ofNat (a - b) else Int.negSucc (Nat.pred (b - a))) :=
    Primrec.cond (PrimrecPred.decide (PrimrecRel.comp Primrec.nat_le Primrec.snd Primrec.fst))
      (primrec_int_ofNat.comp (Primrec.nat_sub.comp Primrec.fst Primrec.snd))
      (primrec_int_negSucc.comp
        (Primrec.pred.comp (Primrec.nat_sub.comp Primrec.snd Primrec.fst)))
  refine h.of_eq fun a b => ?_
  by_cases hba : b ≤ a
  · simp [hba]
  · simp [hba]; omega

lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have h : Primrec₂ (fun x y : ℤ =>
      bif decide (0 ≤ x) then
        bif decide (0 ≤ y) then Int.ofNat (x.natAbs + y.natAbs)
        else (x.natAbs : ℤ) - (y.natAbs : ℤ)
      else
        bif decide (0 ≤ y) then (y.natAbs : ℤ) - (x.natAbs : ℤ)
        else -(Int.ofNat (x.natAbs + y.natAbs))) :=
    Primrec.cond (primrec_int_nonneg.comp Primrec.fst)
      (Primrec.cond (primrec_int_nonneg.comp Primrec.snd)
        (primrec_int_ofNat.comp
          (Primrec.nat_add.comp (primrec_int_natAbs.comp Primrec.fst)
            (primrec_int_natAbs.comp Primrec.snd)))
        (primrec_int_ofNat_sub.comp (primrec_int_natAbs.comp Primrec.fst)
          (primrec_int_natAbs.comp Primrec.snd)))
      (Primrec.cond (primrec_int_nonneg.comp Primrec.snd)
        (primrec_int_ofNat_sub.comp (primrec_int_natAbs.comp Primrec.snd)
          (primrec_int_natAbs.comp Primrec.fst))
        (primrec_int_neg.comp
          (primrec_int_ofNat.comp
            (Primrec.nat_add.comp (primrec_int_natAbs.comp Primrec.fst)
              (primrec_int_natAbs.comp Primrec.snd)))))
  refine h.of_eq fun x y => ?_
  cases x <;> cases y <;> simp <;> omega

lemma primrec_int_sub : Primrec₂ ((· - ·) : ℤ → ℤ → ℤ) :=
  (primrec_int_add.comp Primrec.fst (primrec_int_neg.comp Primrec.snd)).of_eq fun p => by
    simp [sub_eq_add_neg]

lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hprod : Primrec₂ (fun x y : ℤ => Int.ofNat (x.natAbs * y.natAbs)) :=
    primrec_int_ofNat.comp
      (Primrec.nat_mul.comp (primrec_int_natAbs.comp Primrec.fst)
        (primrec_int_natAbs.comp Primrec.snd))
  have h : Primrec₂ (fun x y : ℤ =>
      bif decide (0 ≤ x) then
        bif decide (0 ≤ y) then Int.ofNat (x.natAbs * y.natAbs)
        else -(Int.ofNat (x.natAbs * y.natAbs))
      else
        bif decide (0 ≤ y) then -(Int.ofNat (x.natAbs * y.natAbs))
        else Int.ofNat (x.natAbs * y.natAbs)) :=
    Primrec.cond (primrec_int_nonneg.comp Primrec.fst)
      (Primrec.cond (primrec_int_nonneg.comp Primrec.snd) hprod (primrec_int_neg.comp hprod))
      (Primrec.cond (primrec_int_nonneg.comp Primrec.snd) (primrec_int_neg.comp hprod) hprod)
  refine h.of_eq fun x y => ?_
  by_cases hx : 0 ≤ x <;> by_cases hy : 0 ≤ y
  · simp only [decide_eq_true hx, decide_eq_true hy, Bool.cond_true, Int.ofNat_eq_natCast,
      Nat.cast_mul, Int.natAbs_of_nonneg hx, Int.natAbs_of_nonneg hy]
  · simp only [decide_eq_true hx, decide_eq_false hy, Bool.cond_true, Bool.cond_false,
      Int.ofNat_eq_natCast, Nat.cast_mul]
    have hx' : (x.natAbs : ℤ) = x := Int.natAbs_of_nonneg hx
    have hy' : (y.natAbs : ℤ) = -y := by omega
    rw [hx', hy']; ring
  · simp only [decide_eq_false hx, decide_eq_true hy, Bool.cond_true, Bool.cond_false,
      Int.ofNat_eq_natCast, Nat.cast_mul]
    have hx' : (x.natAbs : ℤ) = -x := by omega
    have hy' : (y.natAbs : ℤ) = y := Int.natAbs_of_nonneg hy
    rw [hx', hy']; ring
  · simp only [decide_eq_false hx, decide_eq_false hy, Bool.cond_false, Int.ofNat_eq_natCast,
      Nat.cast_mul]
    have hx' : (x.natAbs : ℤ) = -x := by omega
    have hy' : (y.natAbs : ℤ) = -y := by omega
    rw [hx', hy']; ring

lemma primrec_option_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → Option β} {g : α → β} (hf : Primrec f) (hg : Primrec g) :
    Primrec (fun a => (f a).getD (g a)) := by
  have h := Primrec.option_casesOn hf hg (Primrec.snd.to₂)
  refine h.of_eq fun a => ?_
  cases f a <;> rfl

lemma primrec_list_getElem?_getD {α β : Type*} [Primcodable α] [Primcodable β]
    {f : α → List β} {g : α → ℕ} {d : α → β}
    (hf : Primrec f) (hg : Primrec g) (hd : Primrec d) :
    Primrec (fun a => (f a)[g a]?.getD (d a)) :=
  primrec_option_getD (Primrec.list_getElem?.comp hf hg) hd

lemma primrec_list_sum_int : Primrec (List.sum : List ℤ → ℤ) := by
  have h : Primrec (fun l : List ℤ => l.foldl (· + ·) 0) :=
    Primrec.list_foldl Primrec.id (Primrec.const 0)
      (primrec_int_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)).to₂
  refine h.of_eq fun l => ?_
  have hfold : ∀ (l : List ℤ) (acc : ℤ), l.foldl (· + ·) acc = acc + l.sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, List.sum_cons, ih]
      ring
  simpa using hfold l 0

lemma primrec_bool_and : Primrec₂ (fun a b : Bool => a && b) := by
  refine (Primrec.cond Primrec.fst Primrec.snd (Primrec.const false)).of_eq fun p => ?_
  cases p.1 <;> rfl

lemma primrec_bool_or : Primrec₂ (fun a b : Bool => a || b) := by
  refine (Primrec.cond Primrec.fst (Primrec.const true) Primrec.snd).of_eq fun p => ?_
  cases p.1 <;> rfl

lemma primrec_bool_not : Primrec (fun a : Bool => !a) := by
  refine (Primrec.cond Primrec.id (Primrec.const false) (Primrec.const true)).of_eq fun a => ?_
  cases a <;> rfl

lemma primrec_nat_max : Primrec₂ (max : ℕ → ℕ → ℕ) := by
  have h := Primrec.ite (PrimrecRel.comp Primrec.nat_le Primrec.fst Primrec.snd)
    Primrec.snd Primrec.fst
  refine h.of_eq fun p => ?_
  by_cases hp : p.1 ≤ p.2
  · simp [hp]
  · simp [hp, max_eq_left (le_of_not_ge hp)]

lemma primrec_decide_eq {α : Type*} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun a b : α => decide (a = b)) :=
  PrimrecPred.decide Primrec.eq

/-! ## Computable polynomial arithmetic on `List ℤ` -/

def polyAdd (a b : List ℤ) : List ℤ :=
  (List.range (max a.length b.length)).map fun k => a[k]?.getD 0 + b[k]?.getD 0

def polyNeg (a : List ℤ) : List ℤ :=
  a.map fun z => -z

def polySub (a b : List ℤ) : List ℤ :=
  polyAdd a (polyNeg b)

def polyScale (c : ℤ) (a : List ℤ) : List ℤ :=
  a.map fun z => c * z

def polyMul (a b : List ℤ) : List ℤ :=
  (List.range (a.length + b.length)).map fun k =>
    ((List.range (k + 1)).map fun i => a[i]?.getD 0 * b[k - i]?.getD 0).sum

def polyPow (a : List ℤ) (n : ℕ) : List ℤ :=
  Nat.rec [1] (fun _ acc => polyMul acc a) n

def polyTrunc (K : ℕ) (a : List ℤ) : List ℤ :=
  (List.range K).map fun k => a[k]?.getD 0

def polyIsZero (a : List ℤ) : Bool :=
  a.foldl (fun acc z => acc && decide (z = 0)) true

def polyEq (a b : List ℤ) : Bool :=
  polyIsZero (polySub a b)

lemma primrec_polyAdd : Primrec₂ polyAdd := by
  unfold polyAdd
  refine Primrec.list_map
    (Primrec.list_range.comp
      (primrec_nat_max.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))) ?_
  exact primrec_int_add.comp
    (primrec_list_getElem?_getD (Primrec.fst.comp Primrec.fst) Primrec.snd (Primrec.const 0))
    (primrec_list_getElem?_getD (Primrec.snd.comp Primrec.fst) Primrec.snd (Primrec.const 0))

lemma primrec_polyNeg : Primrec polyNeg :=
  Primrec.list_map Primrec.id (primrec_int_neg.comp Primrec.snd)

lemma primrec_polySub : Primrec₂ polySub :=
  primrec_polyAdd.comp Primrec.fst (primrec_polyNeg.comp Primrec.snd)

lemma primrec_polyScale : Primrec₂ polyScale :=
  Primrec.list_map Primrec.snd (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

lemma primrec_polyMul : Primrec₂ polyMul := by
  unfold polyMul
  refine Primrec.list_map
    (Primrec.list_range.comp
      (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
        (Primrec.list_length.comp Primrec.snd))) ?_
  refine primrec_list_sum_int.comp (Primrec.list_map
    (Primrec.list_range.comp (Primrec.succ.comp Primrec.snd)) ?_)
  exact primrec_int_mul.comp
    (primrec_list_getElem?_getD (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
      Primrec.snd (Primrec.const 0))
    (primrec_list_getElem?_getD (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
      (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 0))

lemma primrec_polyPow : Primrec₂ polyPow := by
  unfold polyPow
  exact Primrec.nat_rec' Primrec.snd (Primrec.const ([1] : List ℤ))
    (primrec_polyMul.comp (Primrec.snd.comp Primrec.snd) (Primrec.fst.comp Primrec.fst)).to₂

lemma primrec_polyTrunc : Primrec₂ polyTrunc :=
  Primrec.list_map (Primrec.list_range.comp Primrec.fst)
    (primrec_list_getElem?_getD (Primrec.snd.comp Primrec.fst) Primrec.snd (Primrec.const 0))

lemma primrec_polyIsZero : Primrec polyIsZero := by
  unfold polyIsZero
  exact Primrec.list_foldl Primrec.id (Primrec.const true)
    (primrec_bool_and.comp (Primrec.fst.comp Primrec.snd)
      (primrec_decide_eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const (0 : ℤ)))).to₂

lemma primrec_polyEq : Primrec₂ polyEq :=
  primrec_polyIsZero.comp primrec_polySub

/-! ## Semantic correctness of polynomial operations -/

lemma listToPoly_polyAdd (a b : List ℤ) :
    listToPoly (polyAdd a b) = listToPoly a + listToPoly b := by
  ext k
  rw [Polynomial.coeff_add, listToPoly_coeff, listToPoly_coeff, listToPoly_coeff]
  unfold polyAdd
  by_cases hk : k < max a.length b.length
  · rw [List.getElem?_map, List.getElem?_range hk]
    simp
  · rw [List.getElem?_eq_none (by simp; omega)]
    have hka : a.length ≤ k := by omega
    have hkb : b.length ≤ k := by omega
    rw [List.getElem?_eq_none hka, List.getElem?_eq_none hkb]
    simp

lemma listToPoly_polyNeg (a : List ℤ) :
    listToPoly (polyNeg a) = -listToPoly a := by
  ext k
  rw [Polynomial.coeff_neg, listToPoly_coeff, listToPoly_coeff]
  unfold polyNeg
  rw [List.getElem?_map]
  cases a[k]? <;> simp

lemma listToPoly_polySub (a b : List ℤ) :
    listToPoly (polySub a b) = listToPoly a - listToPoly b := by
  rw [polySub, listToPoly_polyAdd, listToPoly_polyNeg, sub_eq_add_neg]

lemma listToPoly_polyScale (c : ℤ) (a : List ℤ) :
    listToPoly (polyScale c a) = Polynomial.C c * listToPoly a := by
  ext k
  rw [Polynomial.coeff_C_mul, listToPoly_coeff, listToPoly_coeff]
  unfold polyScale
  rw [List.getElem?_map]
  cases a[k]? <;> simp

lemma listToPoly_polyMul (a b : List ℤ) :
    listToPoly (polyMul a b) = listToPoly a * listToPoly b := by
  ext k
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (listToPoly a).coeff i * (listToPoly b).coeff j), listToPoly_coeff]
  unfold polyMul
  have hsum : ∀ n : ℕ,
      ((List.range n).map fun i => a[i]?.getD 0 * b[k - i]?.getD 0).sum =
      ∑ i ∈ Finset.range n, (listToPoly a).coeff i * (listToPoly b).coeff (k - i) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finset.sum_range_succ, ih, listToPoly_coeff, listToPoly_coeff]
  by_cases hk : k < a.length + b.length
  · rw [List.getElem?_map, List.getElem?_range hk]
    simp [hsum]
  · rw [List.getElem?_eq_none (by simp; omega)]
    simp only [Option.getD_none]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    rw [listToPoly_coeff, listToPoly_coeff]
    by_cases hia : i < a.length
    · have hkb : b.length ≤ k - i := by omega
      rw [List.getElem?_eq_none hkb]; simp
    · rw [List.getElem?_eq_none (by omega)]; simp

lemma listToPoly_polyPow (a : List ℤ) (n : ℕ) :
    listToPoly (polyPow a n) = (listToPoly a) ^ n := by
  induction n with
  | zero => simp [polyPow, listToPoly]
  | succ n ih =>
    change listToPoly (polyMul (polyPow a n) a) = (listToPoly a) ^ (n + 1)
    rw [listToPoly_polyMul, ih, pow_succ]

lemma polyIsZero_eq_true_iff (a : List ℤ) :
    polyIsZero a = true ↔ listToPoly a = 0 := by
  rw [listToPoly_eq_zero_iff]
  unfold polyIsZero
  have hfold : ∀ (l : List ℤ) (acc : Bool),
      l.foldl (fun b z => b && decide (z = 0)) acc = true ↔ (acc = true ∧ ∀ z ∈ l, z = 0) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons x xs ih =>
      intro acc
      simp only [List.foldl_cons, ih, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons,
        forall_eq_or_imp, and_assoc]
  simpa using hfold a true

lemma polyEq_eq_true_iff (a b : List ℤ) :
    polyEq a b = true ↔ listToPoly a = listToPoly b := by
  rw [polyEq, polyIsZero_eq_true_iff, listToPoly_polySub, sub_eq_zero]

/-! ## Computable rational function operations on `List ℤ × List ℤ` -/

def fracAdd (a b : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (polyAdd (polyMul a.1 b.2) (polyMul b.1 a.2), polyMul a.2 b.2)

def fracSub (a b : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (polySub (polyMul a.1 b.2) (polyMul b.1 a.2), polyMul a.2 b.2)

def fracMul (a b : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (polyMul a.1 b.1, polyMul a.2 b.2)

def fracDiv (a b : List ℤ × List ℤ) : List ℤ × List ℤ :=
  (polyMul a.1 b.2, polyMul a.2 b.1)

def fracPow (a : List ℤ × List ℤ) (n : ℕ) : List ℤ × List ℤ :=
  (polyPow a.1 n, polyPow a.2 n)

def fracEq (a b : List ℤ × List ℤ) : Bool :=
  (polyIsZero a.2 && polyIsZero b.2) ||
  (polyIsZero a.2 && polyIsZero b.1) ||
  (polyIsZero a.1 && polyIsZero b.2) ||
  (!polyIsZero a.2 && !polyIsZero b.2 && polyEq (polyMul a.1 b.2) (polyMul b.1 a.2))

lemma primrec_fracAdd : Primrec₂ fracAdd :=
  Primrec.pair
    (primrec_polyAdd.comp
      (primrec_polyMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (primrec_polyMul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
    (primrec_polyMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

lemma primrec_fracSub : Primrec₂ fracSub :=
  Primrec.pair
    (primrec_polySub.comp
      (primrec_polyMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (primrec_polyMul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))
    (primrec_polyMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

lemma primrec_fracMul : Primrec₂ fracMul :=
  Primrec.pair
    (primrec_polyMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (primrec_polyMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

lemma primrec_fracDiv : Primrec₂ fracDiv :=
  Primrec.pair
    (primrec_polyMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (primrec_polyMul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))

lemma primrec_fracPow : Primrec₂ fracPow :=
  Primrec.pair
    (primrec_polyPow.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
    (primrec_polyPow.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

lemma primrec_fracEq : Primrec₂ fracEq := by
  unfold fracEq
  have ha1 : Primrec (fun p : (List ℤ × List ℤ) × (List ℤ × List ℤ) => polyIsZero p.1.1) :=
    primrec_polyIsZero.comp (Primrec.fst.comp Primrec.fst)
  have ha2 : Primrec (fun p : (List ℤ × List ℤ) × (List ℤ × List ℤ) => polyIsZero p.1.2) :=
    primrec_polyIsZero.comp (Primrec.snd.comp Primrec.fst)
  have hb1 : Primrec (fun p : (List ℤ × List ℤ) × (List ℤ × List ℤ) => polyIsZero p.2.1) :=
    primrec_polyIsZero.comp (Primrec.fst.comp Primrec.snd)
  have hb2 : Primrec (fun p : (List ℤ × List ℤ) × (List ℤ × List ℤ) => polyIsZero p.2.2) :=
    primrec_polyIsZero.comp (Primrec.snd.comp Primrec.snd)
  have hcross : Primrec (fun p : (List ℤ × List ℤ) × (List ℤ × List ℤ) =>
      polyEq (polyMul p.1.1 p.2.2) (polyMul p.2.1 p.1.2)) :=
    primrec_polyEq.comp
      (primrec_polyMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
      (primrec_polyMul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
  exact primrec_bool_or.comp
    (primrec_bool_or.comp
      (primrec_bool_or.comp (primrec_bool_and.comp ha2 hb2) (primrec_bool_and.comp ha2 hb1))
      (primrec_bool_and.comp ha1 hb2))
    (primrec_bool_and.comp
      (primrec_bool_and.comp (primrec_bool_not.comp ha2) (primrec_bool_not.comp hb2)) hcross)

lemma val_eq_zero_iff (a : List ℤ) : val a = 0 ↔ listToPoly a = 0 := by
  rw [val_eq_psi]
  exact ⟨fun h => QFE.psi_inj (h.trans (map_zero _).symm),
    fun h => by rw [h, map_zero]⟩

lemma frac_fracAdd (a b : List ℤ × List ℤ) (ha : listToPoly a.2 ≠ 0) (hb : listToPoly b.2 ≠ 0) :
    frac (fracAdd a b) = frac a + frac b := by
  have ha' : val a.2 ≠ 0 := fun h => ha ((val_eq_zero_iff a.2).mp h)
  have hb' : val b.2 ≠ 0 := fun h => hb ((val_eq_zero_iff b.2).mp h)
  unfold frac fracAdd
  simp only [val_eq_psi, listToPoly_polyAdd, listToPoly_polyMul, map_add, map_mul]
  rw [val_eq_psi] at ha' hb'
  field_simp [ha', hb']

lemma frac_fracSub (a b : List ℤ × List ℤ) (ha : listToPoly a.2 ≠ 0) (hb : listToPoly b.2 ≠ 0) :
    frac (fracSub a b) = frac a - frac b := by
  have ha' : val a.2 ≠ 0 := fun h => ha ((val_eq_zero_iff a.2).mp h)
  have hb' : val b.2 ≠ 0 := fun h => hb ((val_eq_zero_iff b.2).mp h)
  unfold frac fracSub
  simp only [val_eq_psi, listToPoly_polySub, listToPoly_polyMul, map_sub, map_mul]
  rw [val_eq_psi] at ha' hb'
  field_simp [ha', hb']

lemma frac_fracMul (a b : List ℤ × List ℤ) :
    frac (fracMul a b) = frac a * frac b := by
  unfold frac fracMul
  simp only [val_eq_psi, listToPoly_polyMul, map_mul]
  ring

lemma frac_fracDiv (a b : List ℤ × List ℤ) :
    frac (fracDiv a b) = frac a / frac b := by
  unfold frac fracDiv
  simp only [val_eq_psi, listToPoly_polyMul, map_mul]
  rw [div_div_eq_mul_div, mul_div_mul_comm]
  ring

lemma frac_fracPow (a : List ℤ × List ℤ) (n : ℕ) :
    frac (fracPow a n) = (frac a) ^ n := by
  unfold frac fracPow
  simp only [val_eq_psi, listToPoly_polyPow, map_pow, div_pow]

lemma fracEq_eq_true_iff (a b : List ℤ × List ℤ) :
    fracEq a b = true ↔ frac a = frac b := by
  unfold fracEq frac
  have h1 : ∀ l : List ℤ, (!polyIsZero l) = true ↔ listToPoly l ≠ 0 := by
    intro l
    rw [Bool.not_eq_true', Bool.eq_false_iff]
    exact not_congr (polyIsZero_eq_true_iff l)
  simp only [Bool.or_eq_true, Bool.and_eq_true, h1, polyIsZero_eq_true_iff, polyEq_eq_true_iff,
    listToPoly_polyMul]
  by_cases ha2 : listToPoly a.2 = 0
  · have hva2 : val a.2 = 0 := (val_eq_zero_iff a.2).mpr ha2
    by_cases hb2 : listToPoly b.2 = 0
    · have hvb2 : val b.2 = 0 := (val_eq_zero_iff b.2).mpr hb2
      simp [ha2, hb2, hva2, hvb2]
    · have hvb2 : val b.2 ≠ 0 := fun h => hb2 ((val_eq_zero_iff b.2).mp h)
      simp only [ha2, hb2, hva2, div_zero, true_and, and_false, or_false, false_and, false_or,
        ne_eq, not_true_eq_false]
      rw [eq_comm (a := (0 : RatFunc ℚ)), div_eq_zero_iff, or_iff_left hvb2, val_eq_zero_iff]
  · have hva2 : val a.2 ≠ 0 := fun h => ha2 ((val_eq_zero_iff a.2).mp h)
    by_cases hb2 : listToPoly b.2 = 0
    · have hvb2 : val b.2 = 0 := (val_eq_zero_iff b.2).mpr hb2
      simp [ha2, hb2, hvb2, div_eq_zero_iff, hva2, val_eq_zero_iff]
    · have hvb2 : val b.2 ≠ 0 := fun h => hb2 ((val_eq_zero_iff b.2).mp h)
      simp only [ha2, hb2, ne_eq, not_false_eq_true, and_self, true_and, false_and, and_false,
        false_or, or_false]
      rw [div_eq_div_iff hva2 hvb2, val_eq_psi, val_eq_psi, val_eq_psi, val_eq_psi,
        ← map_mul, ← map_mul, QFE.psi_inj.eq_iff]

end QuinticSolAlg
