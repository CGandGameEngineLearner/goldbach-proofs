import Mathlib

namespace ModelInverseTestAux

open scoped Classical

abbrev PolyList := List (ℤ × ℕ × ℕ)
abbrev MapTriple := PolyList × PolyList × PolyList
abbrev Inp := PolyList × PolyList × MapTriple × MapTriple
abbrev Frac := ℤ × ℕ
abbrev Monom := List ℕ
abbrev SPoly := List (Frac × Monom)

/-! ## Section 1: Primrec integer arithmetic and Bool helpers -/

lemma int_encode_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Nat.bit false n = 2 * n
  simp

lemma int_encode_natCast (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n :=
  int_encode_ofNat n

lemma int_encode_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Nat.bit true n = 2 * n + 1
  simp

lemma int_natAbs_eq_encode (z : ℤ) : z.natAbs = (Encodable.encode z + 1) / 2 := by
  cases z with
  | ofNat n =>
    rw [int_encode_ofNat]
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    omega
  | negSucc n =>
    rw [int_encode_negSucc]
    simp only [Int.natAbs_negSucc]
    omega

lemma primrec_int_natAbs : Primrec Int.natAbs :=
  (Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.encode (Primrec.const 1))
    (Primrec.const 2)).of_eq fun z => (int_natAbs_eq_encode z).symm

lemma primrec_int_ofNat : Primrec (Int.ofNat : ℕ → ℤ) :=
  Primrec.encode_iff.mp <|
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n => (int_encode_ofNat n).symm

lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
  refine Primrec.encode_iff.mp ?_
  have h1 : Primrec (fun z : ℤ =>
      if Encodable.encode z = 0 then 0
      else if Encodable.encode z % 2 = 0 then Encodable.encode z - 1
      else Encodable.encode z + 1) := by
    refine Primrec.ite (Primrec.eq.comp Primrec.encode (Primrec.const 0)) (Primrec.const 0) ?_
    refine Primrec.ite
      (Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 0))
      (Primrec.nat_sub.comp Primrec.encode (Primrec.const 1))
      (Primrec.nat_add.comp Primrec.encode (Primrec.const 1))
  refine h1.of_eq fun z => ?_
  cases z with
  | ofNat n =>
    cases n with
    | zero =>
      have h0 : Encodable.encode (0 : ℤ) = 0 := by simpa using int_encode_natCast 0
      simp [h0]
    | succ k =>
      have hneg : -(Int.ofNat (k + 1)) = Int.negSucc k := rfl
      rw [hneg, int_encode_ofNat, int_encode_negSucc]
      have hne : 2 * (k + 1) ≠ 0 := by omega
      have hmod : 2 * (k + 1) % 2 = 0 := by omega
      simp [hne, hmod]
      omega
  | negSucc k =>
    have hneg : -(Int.negSucc k) = Int.ofNat (k + 1) := rfl
    rw [hneg, int_encode_negSucc, int_encode_ofNat]
    have hne : 2 * k + 1 ≠ 0 := by omega
    have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
    simp only [hne, hmod, ↓reduceIte]
    omega

lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have hA : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
  have hB : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
  have hS1 : PrimrecPred (fun p : ℤ × ℤ => Encodable.encode p.1 % 2 = 1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2))
      (Primrec.const 1)
  have hS2 : PrimrecPred (fun p : ℤ × ℤ => Encodable.encode p.2 % 2 = 1) :=
    Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.snd) (Primrec.const 2))
      (Primrec.const 1)
  have h : Primrec (fun p : ℤ × ℤ =>
      if Encodable.encode p.1 % 2 = 1 then
        if Encodable.encode p.2 % 2 = 1 then
          -(Int.ofNat (p.1.natAbs + p.2.natAbs))
        else if p.1.natAbs ≤ p.2.natAbs then
          Int.ofNat (p.2.natAbs - p.1.natAbs)
        else
          -(Int.ofNat (p.1.natAbs - p.2.natAbs))
      else
        if Encodable.encode p.2 % 2 = 1 then
          if p.2.natAbs ≤ p.1.natAbs then
            Int.ofNat (p.1.natAbs - p.2.natAbs)
          else
            -(Int.ofNat (p.2.natAbs - p.1.natAbs))
        else
          Int.ofNat (p.1.natAbs + p.2.natAbs)) := by
    refine Primrec.ite hS1 ?_ ?_
    · refine Primrec.ite hS2 (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_add.comp hA hB))) ?_
      exact Primrec.ite (Primrec.nat_le.comp hA hB)
        (primrec_int_ofNat.comp (Primrec.nat_sub.comp hB hA))
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp hA hB)))
    · refine Primrec.ite hS2 ?_ (primrec_int_ofNat.comp (Primrec.nat_add.comp hA hB))
      exact Primrec.ite (Primrec.nat_le.comp hB hA)
        (primrec_int_ofNat.comp (Primrec.nat_sub.comp hA hB))
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp hB hA)))
  refine h.of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, Int.natAbs_natCast]
      have h1 : 2 * a % 2 ≠ 1 := by omega
      have h2 : 2 * b % 2 ≠ 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      omega
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      have h1 : 2 * a % 2 ≠ 1 := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      split_ifs with hle <;> omega
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : 2 * b % 2 ≠ 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      split_ifs with hle <;> omega
    | negSucc b =>
      simp only [int_encode_negSucc, Int.ofNat_eq_natCast, Int.natAbs_negSucc]
      have h1 : (2 * a + 1) % 2 = 1 := by omega
      have h2 : (2 * b + 1) % 2 = 1 := by omega
      simp only [h1, h2, ↓reduceIte]
      omega

lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
  have hA : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
  have hB : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
  have hprod : Primrec (fun p : ℤ × ℤ => Int.ofNat (p.1.natAbs * p.2.natAbs)) :=
    primrec_int_ofNat.comp (Primrec.nat_mul.comp hA hB)
  have h : Primrec (fun p : ℤ × ℤ =>
      if Encodable.encode p.1 % 2 = Encodable.encode p.2 % 2 then
        Int.ofNat (p.1.natAbs * p.2.natAbs)
      else
        -(Int.ofNat (p.1.natAbs * p.2.natAbs))) :=
    Primrec.ite
      (Primrec.eq.comp
        (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.fst) (Primrec.const 2))
        (Primrec.nat_mod.comp (Primrec.encode.comp Primrec.snd) (Primrec.const 2)))
      hprod (primrec_int_neg.comp hprod)
  refine h.of_eq fun p => ?_
  rcases p with ⟨x, y⟩
  cases x with
  | ofNat a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, Int.natAbs_natCast]
      have hmod : 2 * a % 2 = 2 * b % 2 := by omega
      simp [hmod]
    | negSucc b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      have hmod : 2 * a % 2 ≠ (2 * b + 1) % 2 := by omega
      simp only [hmod, ↓reduceIte, Int.negSucc_eq]
      push_cast
      ring
  | negSucc a =>
    cases y with
    | ofNat b =>
      simp only [Int.ofNat_eq_natCast, int_encode_natCast, int_encode_negSucc, Int.natAbs_natCast,
        Int.natAbs_negSucc]
      have hmod : (2 * a + 1) % 2 ≠ 2 * b % 2 := by omega
      simp only [hmod, ↓reduceIte, Int.negSucc_eq]
      push_cast
      ring
    | negSucc b =>
      simp only [int_encode_negSucc, Int.ofNat_eq_natCast, Int.natAbs_negSucc]
      have hmod : (2 * a + 1) % 2 = (2 * b + 1) % 2 := by omega
      simp only [hmod, ↓reduceIte, Int.negSucc_eq]
      push_cast
      ring

lemma primrec_bool_and : Primrec₂ (fun a b : Bool => a && b) :=
  (Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) Primrec.snd (Primrec.const false)).of_eq
    fun p => by cases p.1 <;> rfl

lemma primrec_decide {α : Type} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec (fun x => decide (p x)) :=
  (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun x => by
    by_cases h : p x <;> simp [h]

/-! ## Section 2: Unreduced fraction and sparse multivariate Q-polynomial engine -/

def ofRat (q : ℚ) : Frac := (q.num, q.den - 1)

def fracVal (x : Frac) : ℚ := (x.1 : ℚ) / ((x.2 + 1 : ℕ) : ℚ)

def fracZero : Frac := (0, 0)
def fracOne : Frac := (1, 0)
def fracNeg (x : Frac) : Frac := (-x.1, x.2)

def fracAdd (x y : Frac) : Frac :=
  (x.1 * Int.ofNat (y.2 + 1) + y.1 * Int.ofNat (x.2 + 1), (x.2 + 1) * (y.2 + 1) - 1)

def fracMul (x y : Frac) : Frac :=
  (x.1 * y.1, (x.2 + 1) * (y.2 + 1) - 1)

def fracIsZero (x : Frac) : Bool := decide (x.1 = 0)

lemma fracVal_ofRat (q : ℚ) : fracVal (ofRat q) = q := by
  unfold fracVal ofRat
  have hsub : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.pos
  rw [hsub]
  exact Rat.num_div_den q

lemma fracVal_zero : fracVal fracZero = 0 := by simp [fracVal, fracZero]
lemma fracVal_one : fracVal fracOne = 1 := by simp [fracVal, fracOne]
lemma fracVal_neg (x : Frac) : fracVal (fracNeg x) = -fracVal x := by
  simp [fracVal, fracNeg, neg_div]

lemma fracVal_add (x y : Frac) : fracVal (fracAdd x y) = fracVal x + fracVal y := by
  unfold fracVal fracAdd
  have hx : ((x.2 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hy : ((y.2 + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero _)
  have hsub : (x.2 + 1) * (y.2 + 1) - 1 + 1 = (x.2 + 1) * (y.2 + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  rw [hsub]
  simp only [Int.ofNat_eq_natCast]
  push_cast
  field_simp [hx, hy]

lemma fracVal_mul (x y : Frac) : fracVal (fracMul x y) = fracVal x * fracVal y := by
  unfold fracVal fracMul
  have hsub : (x.2 + 1) * (y.2 + 1) - 1 + 1 = (x.2 + 1) * (y.2 + 1) :=
    Nat.sub_add_cancel (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _))
  rw [hsub, div_mul_div_comm]
  push_cast
  rfl

lemma fracIsZero_iff (x : Frac) : fracIsZero x = true ↔ fracVal x = 0 := by
  unfold fracIsZero fracVal
  have hx : ((x.2 : ℚ) + 1) ≠ 0 := by positivity
  simp only [decide_eq_true_eq, div_eq_zero_iff, Int.cast_eq_zero, Nat.cast_add, Nat.cast_one]
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right hx⟩

lemma primrec_fracNeg : Primrec fracNeg :=
  Primrec.pair (primrec_int_neg.comp Primrec.fst) Primrec.snd

lemma primrec_fracAdd : Primrec₂ fracAdd := by
  have hd1 : Primrec (fun p : Frac × Frac => p.1.2 + 1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)
  have hd2 : Primrec (fun p : Frac × Frac => p.2.2 + 1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
  have hnum : Primrec (fun p : Frac × Frac =>
      p.1.1 * Int.ofNat (p.2.2 + 1) + p.2.1 * Int.ofNat (p.1.2 + 1)) :=
    primrec_int_add.comp
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) (primrec_int_ofNat.comp hd2))
      (primrec_int_mul.comp (Primrec.fst.comp Primrec.snd) (primrec_int_ofNat.comp hd1))
  have hden : Primrec (fun p : Frac × Frac => (p.1.2 + 1) * (p.2.2 + 1) - 1) :=
    Primrec.nat_sub.comp (Primrec.nat_mul.comp hd1 hd2) (Primrec.const 1)
  exact Primrec.pair hnum hden

lemma primrec_fracMul : Primrec₂ fracMul := by
  have hd1 : Primrec (fun p : Frac × Frac => p.1.2 + 1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) (Primrec.const 1)
  have hd2 : Primrec (fun p : Frac × Frac => p.2.2 + 1) :=
    Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
  exact Primrec.pair
    (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
    (Primrec.nat_sub.comp (Primrec.nat_mul.comp hd1 hd2) (Primrec.const 1))

lemma primrec_fracIsZero : Primrec fracIsZero :=
  primrec_decide (Primrec.eq.comp Primrec.fst (Primrec.const (0 : ℤ)))

/-! ### Monomials and SPoly -/

def monEq (m1 m2 : Monom) : Bool :=
  (List.range (max m1.length m2.length)).all (fun k => decide (m1.getD k 0 = m2.getD k 0))

def monAdd (m1 m2 : Monom) : Monom :=
  (List.range (max m1.length m2.length)).map (fun k => m1.getD k 0 + m2.getD k 0)

def monVar (idx : ℕ) : Monom :=
  (List.range (idx + 1)).map (fun k => if k = idx then 1 else 0)

noncomputable def monToFinsupp (m : Monom) : ℕ →₀ ℕ :=
  ((List.range m.length).map (fun k => Finsupp.single k (m.getD k 0))).sum

lemma monToFinsupp_apply (m : Monom) (k : ℕ) : monToFinsupp m k = m.getD k 0 := by
  unfold monToFinsupp
  have hgen : ∀ (n : ℕ),
      (((List.range n).map (fun i => Finsupp.single i (m.getD i 0))).sum : ℕ →₀ ℕ) k =
        if k < n then m.getD k 0 else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Finsupp.add_apply, ih, Finsupp.single_apply]
      by_cases hkn : k < n
      · have hne : n ≠ k := by omega
        have hlt : k < n + 1 := by omega
        simp [hkn, hne, hlt]
      · by_cases hke : k = n
        · subst hke; simp
        · have hlt : ¬ k < n + 1 := by omega
          have hne : n ≠ k := fun h => hke h.symm
          simp [hkn, hne, hlt]
  rw [hgen m.length]
  split_ifs with hlt
  · rfl
  · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hlt)]

lemma monEq_iff (m1 m2 : Monom) :
    monEq m1 m2 = true ↔ monToFinsupp m1 = monToFinsupp m2 := by
  unfold monEq
  simp only [List.all_eq_true, List.mem_range, decide_eq_true_eq, Finsupp.ext_iff, monToFinsupp_apply]
  constructor
  · intro h k
    by_cases hk : k < max m1.length m2.length
    · exact h k hk
    · have h1 : m1.length ≤ k := le_trans (le_max_left _ _) (Nat.le_of_not_lt hk)
      have h2 : m2.length ≤ k := le_trans (le_max_right _ _) (Nat.le_of_not_lt hk)
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]
  · intro h k _
    exact h k

lemma monToFinsupp_monAdd (m1 m2 : Monom) :
    monToFinsupp (monAdd m1 m2) = monToFinsupp m1 + monToFinsupp m2 := by
  ext k
  rw [Finsupp.add_apply, monToFinsupp_apply, monToFinsupp_apply, monToFinsupp_apply]
  unfold monAdd
  by_cases hk : k < max m1.length m2.length
  · simp [List.getD_eq_getElem?_getD, hk]
  · have h1 : m1.length ≤ k := le_trans (le_max_left _ _) (Nat.le_of_not_lt hk)
    have h2 : m2.length ≤ k := le_trans (le_max_right _ _) (Nat.le_of_not_lt hk)
    have hlen : ((List.range (max m1.length m2.length)).map
        (fun k => m1.getD k 0 + m2.getD k 0)).length ≤ k := by
      simp only [List.length_map, List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none h1,
      List.getD_eq_getElem?_getD, List.getElem?_eq_none h2]
    rfl

lemma monToFinsupp_monVar (idx : ℕ) :
    monToFinsupp (monVar idx) = Finsupp.single idx 1 := by
  ext k
  rw [monToFinsupp_apply, Finsupp.single_apply]
  unfold monVar
  by_cases hk : k < idx + 1
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.getD_some]
    by_cases heq : idx = k
    · subst heq; simp
    · have hne : k ≠ idx := fun h => heq h.symm
      simp [heq, hne]
  · have hne : idx ≠ k := by omega
    have hlen : ((List.range (idx + 1)).map (fun k => if k = idx then 1 else 0)).length ≤ k := by
      simp only [List.length_map, List.length_range]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, hne]

lemma exists_monToFinsupp (μ : ℕ →₀ ℕ) : ∃ m : Monom, monToFinsupp m = μ := by
  let N := μ.support.sup id + 1
  refine ⟨(List.range N).map (fun k => μ k), ?_⟩
  ext k
  rw [monToFinsupp_apply]
  by_cases hk : k < N
  · simp [List.getD_eq_getElem?_getD, hk]
  · have hlen : ((List.range N).map (fun k => μ k)).length ≤ k := by
      simp only [List.length_map, List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hlen, Option.getD_none]
    by_contra hne
    have hmem : k ∈ μ.support := Finsupp.mem_support_iff.mpr (Ne.symm hne)
    have hle : k ≤ μ.support.sup id := Finset.le_sup (f := id) hmem
    omega

lemma primrec_monEq : Primrec₂ monEq := by
  have hmax : Primrec (fun p : Monom × Monom => max p.1.length p.2.length) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have hpred : Primrec (fun t : (Monom × Monom) × ℕ =>
      decide (t.1.1.getD t.2 0 = t.1.2.getD t.2 0)) :=
    primrec_decide (Primrec.eq.comp
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact Primrec.list_all (Primrec.list_range.comp hmax) hpred

lemma primrec_monAdd : Primrec₂ monAdd := by
  have hmax : Primrec (fun p : Monom × Monom => max p.1.length p.2.length) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have hbody : Primrec₂ (fun (p : Monom × Monom) (k : ℕ) => p.1.getD k 0 + p.2.getD k 0) :=
    Primrec.nat_add.comp
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
  exact Primrec.list_map (Primrec.list_range.comp hmax) hbody

lemma primrec_monVar : Primrec monVar :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
    (Primrec.ite (Primrec.eq.comp Primrec.snd Primrec.fst) (Primrec.const 1) (Primrec.const 0))

/-! ### SPoly operations and semantics -/

def spZero : SPoly := []
def spOne : SPoly := [(fracOne, [])]
def spVar (idx : ℕ) : SPoly := [(fracOne, monVar idx)]
def spAdd (p q : SPoly) : SPoly := p ++ q
def spNeg (p : SPoly) : SPoly := p.map (fun t => (fracNeg t.1, t.2))
def spScale (c : Frac) (p : SPoly) : SPoly := p.map (fun t => (fracMul c t.1, t.2))

def spMul (p q : SPoly) : SPoly :=
  (p.map (fun t1 => q.map (fun t2 => (fracMul t1.1 t2.1, monAdd t1.2 t2.2)))).flatten

def spPow (p : SPoly) : ℕ → SPoly
  | 0 => spOne
  | k + 1 => spMul p (spPow p k)

def spDot (qs ps : List SPoly) : SPoly :=
  ((List.range qs.length).map (fun k => spMul (qs.getD k []) (ps.getD k []))).flatten

def spCoeff (p : SPoly) (m : Monom) : Frac :=
  p.foldl (fun acc t => if monEq t.2 m then fracAdd acc t.1 else acc) fracZero

def spIsZero (p : SPoly) : Bool :=
  p.all (fun t => fracIsZero (spCoeff p t.2))

def spEq (p q : SPoly) : Bool := spIsZero (spAdd p (spNeg q))

def spOfListF (v : List Frac) : SPoly :=
  (List.range v.length).map (fun k => (v.getD k fracZero, [k]))

def spOfPoly01 (l : PolyList) : SPoly :=
  l.map (fun t => ((t.1, 0), [t.2.1, t.2.2]))

def spOfPoly34 (l : PolyList) : SPoly :=
  l.map (fun t => ((t.1, 0), [0, 0, 0, t.2.1, t.2.2]))

def spSubstMon (m : Monom) (As : List (List Frac)) : SPoly :=
  (List.range m.length).foldl
    (fun acc k => spMul acc (spPow (spOfListF (As.getD k [])) (m.getD k 0)))
    spOne

def spSubst (p : SPoly) (As : List (List Frac)) : SPoly :=
  (p.map (fun t => spScale t.1 (spSubstMon t.2 As))).flatten

noncomputable def toMvPoly (p : SPoly) : MvPolynomial ℕ ℚ :=
  (p.map (fun t => MvPolynomial.monomial (monToFinsupp t.2) (fracVal t.1))).sum

lemma toMvPoly_nil : toMvPoly [] = 0 := rfl

lemma toMvPoly_one : toMvPoly spOne = 1 := by
  simp [toMvPoly, spOne, monToFinsupp, fracVal_one]

lemma toMvPoly_var (idx : ℕ) : toMvPoly (spVar idx) = MvPolynomial.X idx := by
  simp [toMvPoly, spVar, monToFinsupp_monVar, fracVal_one, MvPolynomial.X]

lemma toMvPoly_add (p q : SPoly) : toMvPoly (spAdd p q) = toMvPoly p + toMvPoly q := by
  simp [toMvPoly, spAdd]

lemma toMvPoly_flatten (ps : List SPoly) :
    toMvPoly ps.flatten = (ps.map toMvPoly).sum := by
  induction ps with
  | nil => simp [toMvPoly]
  | cons hd tl ih =>
    simp only [List.flatten_cons, List.map_cons, List.sum_cons]
    change toMvPoly (spAdd hd tl.flatten) = toMvPoly hd + (tl.map toMvPoly).sum
    rw [toMvPoly_add, ih]

lemma toMvPoly_neg (p : SPoly) : toMvPoly (spNeg p) = -toMvPoly p := by
  induction p with
  | nil => simp [toMvPoly, spNeg]
  | cons hd tl ih =>
    simp only [toMvPoly, spNeg, List.map_cons, List.sum_cons] at ih ⊢
    rw [fracVal_neg, map_neg, ih, neg_add]

lemma toMvPoly_scale (c : Frac) (p : SPoly) :
    toMvPoly (spScale c p) = MvPolynomial.C (fracVal c) * toMvPoly p := by
  induction p with
  | nil => simp [toMvPoly, spScale]
  | cons hd tl ih =>
    simp only [toMvPoly, spScale, List.map_cons, List.sum_cons] at ih ⊢
    rw [fracVal_mul, ← MvPolynomial.C_mul_monomial, ih, mul_add]

lemma toMvPoly_mul (p q : SPoly) : toMvPoly (spMul p q) = toMvPoly p * toMvPoly q := by
  unfold spMul
  rw [toMvPoly_flatten]
  induction p with
  | nil => simp [toMvPoly]
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons, toMvPoly] at ih ⊢
    rw [add_mul, ← ih]
    congr 1
    clear ih tl
    induction q with
    | nil => simp
    | cons h2 t2 ih2 =>
      simp only [List.map_cons, List.sum_cons] at ih2 ⊢
      rw [mul_add, ← ih2, fracVal_mul, monToFinsupp_monAdd, MvPolynomial.monomial_mul_monomial]

lemma toMvPoly_pow (p : SPoly) (k : ℕ) : toMvPoly (spPow p k) = (toMvPoly p) ^ k := by
  induction k with
  | zero => exact toMvPoly_one
  | succ k ih =>
    simp only [spPow, toMvPoly_mul, ih, pow_succ']

lemma toMvPoly_dot (qs ps : List SPoly) :
    toMvPoly (spDot qs ps) =
      ((List.range qs.length).map (fun k => toMvPoly (qs.getD k []) * toMvPoly (ps.getD k []))).sum := by
  unfold spDot
  rw [toMvPoly_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  exact toMvPoly_mul _ _

lemma spCoeff_eq_coeff (p : SPoly) (m : Monom) :
    fracVal (spCoeff p m) = (toMvPoly p).coeff (monToFinsupp m) := by
  unfold spCoeff toMvPoly
  have gen : ∀ (l : SPoly) (acc : Frac),
      fracVal (l.foldl (fun a t => if monEq t.2 m then fracAdd a t.1 else a) acc) =
        fracVal acc + ((l.map (fun t => MvPolynomial.monomial (monToFinsupp t.2) (fracVal t.1))).sum).coeff (monToFinsupp m) := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add,
        Finsupp.add_apply, MvPolynomial.coeff_monomial]
      rw [ih]
      by_cases h : monToFinsupp hd.2 = monToFinsupp m
      · have htrue : monEq hd.2 m = true := (monEq_iff hd.2 m).mpr h
        simp [htrue, h, fracVal_add, add_assoc]
      · have hfalse : monEq hd.2 m = false := by
          cases hb : monEq hd.2 m
          · rfl
          · exact absurd ((monEq_iff hd.2 m).mp hb) h
        simp [hfalse, h]
  simpa [fracVal_zero] using gen p fracZero

lemma spIsZero_iff (p : SPoly) : spIsZero p = true ↔ toMvPoly p = 0 := by
  unfold spIsZero
  simp only [List.all_eq_true, fracIsZero_iff, spCoeff_eq_coeff]
  constructor
  · intro h
    ext μ
    simp only [AddMonoidAlgebra.coeff_zero, Finsupp.zero_apply]
    by_cases hex : ∃ t ∈ p, monToFinsupp t.2 = μ
    · rcases hex with ⟨t, ht, rfl⟩
      exact h t ht
    · unfold toMvPoly
      have hnone : ∀ t ∈ p, monToFinsupp t.2 ≠ μ := fun t ht heq => hex ⟨t, ht, heq⟩
      clear h hex
      induction p with
      | nil => simp
      | cons hd tl ih =>
        simp only [List.map_cons, List.sum_cons, AddMonoidAlgebra.coeff_add, Finsupp.add_apply,
          MvPolynomial.coeff_monomial]
        have hhd : monToFinsupp hd.2 ≠ μ := hnone hd (by simp)
        rw [ite_eq_right_iff.mpr (fun h => absurd h hhd), zero_add]
        exact ih (fun t ht => hnone t (by simp [ht]))
  · intro h t _
    rw [h]
    simp

lemma spEq_iff (p q : SPoly) : spEq p q = true ↔ toMvPoly p = toMvPoly q := by
  unfold spEq
  rw [spIsZero_iff, toMvPoly_add, toMvPoly_neg, add_neg_eq_zero]

lemma exists_toMvPoly (P : MvPolynomial ℕ ℚ) : ∃ s : SPoly, toMvPoly s = P := by
  let supp := P.support.toList
  choose mkM hmkM using exists_monToFinsupp
  refine ⟨supp.map (fun μ => (ofRat (P.coeff μ), mkM μ)), ?_⟩
  unfold toMvPoly
  rw [List.map_map]
  have hfn : (fun μ => MvPolynomial.monomial (monToFinsupp (mkM μ)) (fracVal (ofRat (P.coeff μ)))) =
      (fun μ => MvPolynomial.monomial μ (P.coeff μ)) := by
    funext μ
    rw [hmkM μ, fracVal_ofRat]
  change (supp.map (fun μ => MvPolynomial.monomial (monToFinsupp (mkM μ)) (fracVal (ofRat (P.coeff μ))))).sum = P
  rw [hfn]
  have hsum : (supp.map (fun μ => MvPolynomial.monomial μ (P.coeff μ))).sum =
      ∑ μ ∈ P.support, MvPolynomial.monomial μ (P.coeff μ) := by
    rw [← Multiset.sum_coe, ← Multiset.map_coe]
    change ((P.support.toList : Multiset (ℕ →₀ ℕ)).map (fun μ => MvPolynomial.monomial μ (P.coeff μ))).sum = _
    rw [Finset.coe_toList]
    rfl
  rw [hsum]
  exact P.as_sum.symm

/-! ### Primrec proofs for SPoly operations -/

lemma primrec_spNeg : Primrec spNeg :=
  Primrec.list_map Primrec.id
    (Primrec.pair (primrec_fracNeg.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

lemma primrec_spScale : Primrec₂ spScale :=
  Primrec.list_map Primrec.snd
    (Primrec.pair
      (primrec_fracMul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd))

lemma primrec_spMul : Primrec₂ spMul := by
  have hinner : Primrec₂ (fun (p : SPoly × SPoly) (t1 : Frac × Monom) =>
      p.2.map (fun t2 => (fracMul t1.1 t2.1, monAdd t1.2 t2.2))) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.pair
        (primrec_fracMul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.fst.comp Primrec.snd))
        (primrec_monAdd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_flatten.comp (Primrec.list_map Primrec.fst hinner)

lemma primrec_spPow : Primrec₂ spPow := by
  have hstep : Primrec₂ (fun (p : SPoly) (t : ℕ × SPoly) => spMul p t.2) :=
    primrec_spMul.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hrec : Primrec₂ (fun (p : SPoly) (k : ℕ) =>
      k.rec (motive := fun _ => SPoly) spOne (fun _ acc => spMul p acc)) :=
    Primrec.nat_rec (Primrec.const spOne) hstep
  refine hrec.of_eq fun p k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simpa [spPow] using congrArg (spMul p) ih

lemma primrec_spDot : Primrec₂ spDot :=
  Primrec.list_flatten.comp <|
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (primrec_spMul.comp
        ((Primrec.list_getD ([] : SPoly)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD ([] : SPoly)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma primrec_spCoeff : Primrec₂ spCoeff := by
  have hstep : Primrec₂ (fun (x : SPoly × Monom) (st : Frac × (Frac × Monom)) =>
      if monEq st.2.2 x.2 = true then fracAdd st.1 st.2.1 else st.1) :=
    Primrec.ite
      (Primrec.eq.comp
        (primrec_monEq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.const true))
      (primrec_fracAdd.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.fst (Primrec.const fracZero) hstep

lemma primrec_spIsZero : Primrec spIsZero :=
  Primrec.list_all Primrec.id
    (primrec_fracIsZero.comp (primrec_spCoeff.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))

lemma primrec_spEq : Primrec₂ spEq :=
  primrec_spIsZero.comp (Primrec.list_append.comp Primrec.fst (primrec_spNeg.comp Primrec.snd))

lemma primrec_spOfListF : Primrec spOfListF :=
  Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
    (Primrec.pair
      ((Primrec.list_getD fracZero).comp Primrec.fst Primrec.snd)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))

lemma primrec_spOfPoly01 : Primrec spOfPoly01 :=
  Primrec.list_map Primrec.id
    (Primrec.pair
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const []))))

lemma primrec_spOfPoly34 : Primrec spOfPoly34 :=
  Primrec.list_map Primrec.id
    (Primrec.pair
      (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.const 0))
      (Primrec.list_cons.comp (Primrec.const 0)
        (Primrec.list_cons.comp (Primrec.const 0)
          (Primrec.list_cons.comp (Primrec.const 0)
            (Primrec.list_cons.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
              (Primrec.list_cons.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
                (Primrec.const [])))))))

lemma primrec_spSubstMon : Primrec₂ spSubstMon := by
  have hstep : Primrec₂ (fun (x : Monom × List (List Frac)) (st : SPoly × ℕ) =>
      spMul st.1 (spPow (spOfListF (x.2.getD st.2 [])) (x.1.getD st.2 0))) :=
    primrec_spMul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_spPow.comp
        (primrec_spOfListF.comp
          ((Primrec.list_getD ([] : List Frac)).comp
            (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
        ((Primrec.list_getD (0 : ℕ)).comp
          (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl
    (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
    (Primrec.const spOne) hstep

lemma primrec_spSubst : Primrec₂ spSubst :=
  Primrec.list_flatten.comp <|
    Primrec.list_map Primrec.fst
      (primrec_spScale.comp (Primrec.fst.comp Primrec.snd)
        (primrec_spSubstMon.comp (Primrec.snd.comp Primrec.snd) (Primrec.snd.comp Primrec.fst)))

/-! ## Section 3: Polynomial systems and certificate checkers + Primrec -/

def sysNonempty (l : PolyList) (p : MapTriple) : List SPoly :=
  [spOfPoly01 l, spAdd (spMul (spVar 2) (spOfPoly01 p.1)) (spNeg spOne)]

def baseEqs (l : PolyList) (p : MapTriple) : List SPoly :=
  [spOfPoly01 l,
   spAdd (spMul (spVar 2) (spOfPoly01 p.1)) (spNeg spOne),
   spAdd (spMul (spOfPoly01 p.1) (spVar 3)) (spNeg (spOfPoly01 p.2.1)),
   spAdd (spMul (spOfPoly01 p.1) (spVar 4)) (spNeg (spOfPoly01 p.2.2))]

def dirSystems (l w : PolyList) (p q : MapTriple) : List (List SPoly) :=
  let b := baseEqs l p
  [b ++ [spAdd (spMul (spVar 5) (spOfPoly34 w)) (spNeg spOne)],
   b ++ [spOfPoly34 q.1],
   b ++ [spAdd (spMul (spVar 5)
     (spAdd (spOfPoly34 q.2.1) (spNeg (spMul (spVar 0) (spOfPoly34 q.1))))) (spNeg spOne)],
   b ++ [spAdd (spMul (spVar 5)
     (spAdd (spOfPoly34 q.2.2) (spNeg (spMul (spVar 1) (spOfPoly34 q.1))))) (spNeg spOne)]]

def allUniversalSystems (inp : Inp) : List (List SPoly) :=
  dirSystems inp.1 inp.2.1 inp.2.2.1 inp.2.2.2 ++
  dirSystems inp.2.1 inp.1 inp.2.2.2 inp.2.2.1

abbrev CertZero := (ℕ × List Frac) × (List (List Frac) × List SPoly)
abbrev CertNoZero := List SPoly
abbrev CertTrue := (CertZero × CertZero) × List CertNoZero
abbrev CertFalse := ℕ × (CertNoZero × CertZero)
abbrev Cert := Bool × (CertTrue × CertFalse)

def checkHasZero (eqs : List SPoly) (cz : CertZero) : Bool :=
  let m := cz.1.1
  let g := cz.1.2
  let As := cz.2.1
  let Qs := cz.2.2
  let gsp := spOfListF g
  decide (1 ≤ m) &&
  decide (g.length = m + 1) &&
  fracIsZero (fracAdd (g.getD m fracZero) (fracNeg fracOne)) &&
  decide (Qs.length = eqs.length) &&
  (List.range eqs.length).all (fun idx =>
    spEq (spSubst (eqs.getD idx []) As) (spMul gsp (Qs.getD idx [])))

def checkNoZero (eqs : List SPoly) (qs : CertNoZero) : Bool :=
  decide (qs.length = eqs.length) && spEq (spDot qs eqs) spOne

def checkTrue (inp : Inp) (ct : CertTrue) : Bool :=
  let l := inp.1
  let w := inp.2.1
  let p := inp.2.2.1
  let q := inp.2.2.2
  let usys := allUniversalSystems inp
  checkHasZero (sysNonempty l p) ct.1.1 &&
  checkHasZero (sysNonempty w q) ct.1.2 &&
  decide (ct.2.length = usys.length) &&
  (List.range usys.length).all (fun idx =>
    checkNoZero (usys.getD idx []) (ct.2.getD idx []))

def checkFalse (inp : Inp) (cf : CertFalse) : Bool :=
  let l := inp.1
  let w := inp.2.1
  let p := inp.2.2.1
  let q := inp.2.2.2
  let tag := cf.1
  let qs := cf.2.1
  let cz := cf.2.2
  let usys := allUniversalSystems inp
  if tag = 0 then checkNoZero (sysNonempty l p) qs
  else if tag = 1 then checkNoZero (sysNonempty w q) qs
  else
    let idx := tag - 2
    decide (idx < usys.length) && checkHasZero (usys.getD idx []) cz

def verify (inp : Inp) (c : Cert) : Bool :=
  if c.1 then checkTrue inp c.2.1 else checkFalse inp c.2.2

lemma primrec_sysNonempty : Primrec₂ sysNonempty := by
  have hl : Primrec (fun x : PolyList × MapTriple => spOfPoly01 x.1) :=
    primrec_spOfPoly01.comp Primrec.fst
  have hp1 : Primrec (fun x : PolyList × MapTriple => spOfPoly01 x.2.1) :=
    primrec_spOfPoly01.comp (Primrec.fst.comp Primrec.snd)
  have he1 := Primrec.list_append.comp
    (primrec_spMul.comp (Primrec.const (spVar 2)) hp1) (Primrec.const (spNeg spOne))
  exact Primrec.list_cons.comp hl (Primrec.list_cons.comp he1 (Primrec.const []))

lemma primrec_baseEqs : Primrec₂ baseEqs := by
  have hl : Primrec (fun x : PolyList × MapTriple => spOfPoly01 x.1) :=
    primrec_spOfPoly01.comp Primrec.fst
  have hp1 : Primrec (fun x : PolyList × MapTriple => spOfPoly01 x.2.1) :=
    primrec_spOfPoly01.comp (Primrec.fst.comp Primrec.snd)
  have hp21 : Primrec (fun x : PolyList × MapTriple => spOfPoly01 x.2.2.1) :=
    primrec_spOfPoly01.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hp22 : Primrec (fun x : PolyList × MapTriple => spOfPoly01 x.2.2.2) :=
    primrec_spOfPoly01.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have he1 := Primrec.list_append.comp
    (primrec_spMul.comp (Primrec.const (spVar 2)) hp1) (Primrec.const (spNeg spOne))
  have he2 := Primrec.list_append.comp
    (primrec_spMul.comp hp1 (Primrec.const (spVar 3))) (primrec_spNeg.comp hp21)
  have he3 := Primrec.list_append.comp
    (primrec_spMul.comp hp1 (Primrec.const (spVar 4))) (primrec_spNeg.comp hp22)
  exact Primrec.list_cons.comp hl
    (Primrec.list_cons.comp he1
      (Primrec.list_cons.comp he2
        (Primrec.list_cons.comp he3 (Primrec.const []))))

lemma primrec_dirSystems :
    Primrec (fun x : Inp => dirSystems x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hl : Primrec (fun x : Inp => x.1) := Primrec.fst
  have hw : Primrec (fun x : Inp => x.2.1) := Primrec.fst.comp Primrec.snd
  have hp : Primrec (fun x : Inp => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hq : Primrec (fun x : Inp => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hb := primrec_baseEqs.comp hl hp
  have hw34 := primrec_spOfPoly34.comp hw
  have hq1 := primrec_spOfPoly34.comp (Primrec.fst.comp hq)
  have hq21 := primrec_spOfPoly34.comp (Primrec.fst.comp (Primrec.snd.comp hq))
  have hq22 := primrec_spOfPoly34.comp (Primrec.snd.comp (Primrec.snd.comp hq))
  have hs1 := Primrec.list_append.comp hb
    (Primrec.list_cons.comp
      (Primrec.list_append.comp (primrec_spMul.comp (Primrec.const (spVar 5)) hw34)
        (Primrec.const (spNeg spOne)))
      (Primrec.const []))
  have hs2 := Primrec.list_append.comp hb
    (Primrec.list_cons.comp hq1 (Primrec.const []))
  have hs3 := Primrec.list_append.comp hb
    (Primrec.list_cons.comp
      (Primrec.list_append.comp
        (primrec_spMul.comp (Primrec.const (spVar 5))
          (Primrec.list_append.comp hq21
            (primrec_spNeg.comp (primrec_spMul.comp (Primrec.const (spVar 0)) hq1))))
        (Primrec.const (spNeg spOne)))
      (Primrec.const []))
  have hs4 := Primrec.list_append.comp hb
    (Primrec.list_cons.comp
      (Primrec.list_append.comp
        (primrec_spMul.comp (Primrec.const (spVar 5))
          (Primrec.list_append.comp hq22
            (primrec_spNeg.comp (primrec_spMul.comp (Primrec.const (spVar 1)) hq1))))
        (Primrec.const (spNeg spOne)))
      (Primrec.const []))
  exact Primrec.list_cons.comp hs1
    (Primrec.list_cons.comp hs2
      (Primrec.list_cons.comp hs3
        (Primrec.list_cons.comp hs4 (Primrec.const []))))

lemma primrec_allUniversalSystems : Primrec allUniversalSystems := by
  have hswap : Primrec (fun x : Inp => (x.2.1, x.1, x.2.2.2, x.2.2.1)) :=
    Primrec.pair (Primrec.fst.comp Primrec.snd)
      (Primrec.pair Primrec.fst
        (Primrec.pair (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_append.comp primrec_dirSystems (primrec_dirSystems.comp hswap)

set_option synthInstance.maxSize 1024 in
lemma primrec_checkHasZero : Primrec₂ checkHasZero := by
  have heqs : Primrec (fun x : List SPoly × CertZero => x.1) := Primrec.fst
  have hm : Primrec (fun x : List SPoly × CertZero => x.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hg : Primrec (fun x : List SPoly × CertZero => x.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hAs : Primrec (fun x : List SPoly × CertZero => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hQs : Primrec (fun x : List SPoly × CertZero => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hgsp := primrec_spOfListF.comp hg
  have c1 := primrec_decide (Primrec.nat_le.comp (Primrec.const 1) hm)
  have c2 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hg)
    (Primrec.nat_add.comp hm (Primrec.const 1)))
  have c3 := primrec_fracIsZero.comp
    (primrec_fracAdd.comp ((Primrec.list_getD fracZero).comp hg hm) (Primrec.const (fracNeg fracOne)))
  have c4 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hQs) (Primrec.list_length.comp heqs))
  have c5 : Primrec (fun x : List SPoly × CertZero =>
      (List.range x.1.length).all (fun idx =>
        spEq (spSubst (x.1.getD idx []) x.2.2.1) (spMul (spOfListF x.2.1.2) (x.2.2.2.getD idx [])))) :=
    Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp heqs))
      (primrec_spEq.comp
        (primrec_spSubst.comp
          ((Primrec.list_getD ([] : SPoly)).comp (heqs.comp Primrec.fst) Primrec.snd)
          (hAs.comp Primrec.fst))
        (primrec_spMul.comp (hgsp.comp Primrec.fst)
          ((Primrec.list_getD ([] : SPoly)).comp (hQs.comp Primrec.fst) Primrec.snd)))
  exact primrec_bool_and.comp
    (primrec_bool_and.comp (primrec_bool_and.comp (primrec_bool_and.comp c1 c2) c3) c4) c5

lemma primrec_checkNoZero : Primrec₂ checkNoZero :=
  primrec_bool_and.comp
    (primrec_decide (Primrec.eq.comp (Primrec.list_length.comp Primrec.snd)
      (Primrec.list_length.comp Primrec.fst)))
    (primrec_spEq.comp (primrec_spDot.comp Primrec.snd Primrec.fst) (Primrec.const spOne))

set_option synthInstance.maxSize 2048 in
lemma primrec_checkTrue : Primrec₂ checkTrue := by
  have hinp : Primrec (fun x : Inp × CertTrue => x.1) := Primrec.fst
  have hl := Primrec.fst.comp hinp
  have hw := Primrec.fst.comp (Primrec.snd.comp hinp)
  have hp := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hinp))
  have hq := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hinp))
  have husys := primrec_allUniversalSystems.comp hinp
  have hc11 : Primrec (fun x : Inp × CertTrue => x.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hc12 : Primrec (fun x : Inp × CertTrue => x.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hc2 : Primrec (fun x : Inp × CertTrue => x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have b1 := primrec_checkHasZero.comp (primrec_sysNonempty.comp hl hp) hc11
  have b2 := primrec_checkHasZero.comp (primrec_sysNonempty.comp hw hq) hc12
  have b3 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hc2)
    (Primrec.list_length.comp husys))
  have b4 : Primrec (fun x : Inp × CertTrue =>
      (List.range (allUniversalSystems x.1).length).all (fun idx =>
        checkNoZero ((allUniversalSystems x.1).getD idx []) (x.2.2.getD idx []))) :=
    Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp husys))
      (primrec_checkNoZero.comp
        ((Primrec.list_getD ([] : List SPoly)).comp (husys.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD ([] : CertNoZero)).comp (hc2.comp Primrec.fst) Primrec.snd))
  exact primrec_bool_and.comp (primrec_bool_and.comp (primrec_bool_and.comp b1 b2) b3) b4

set_option synthInstance.maxSize 2048 in
lemma primrec_checkFalse : Primrec₂ checkFalse := by
  have hinp : Primrec (fun x : Inp × CertFalse => x.1) := Primrec.fst
  have hl := Primrec.fst.comp hinp
  have hw := Primrec.fst.comp (Primrec.snd.comp hinp)
  have hp := Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp hinp))
  have hq := Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp hinp))
  have husys := primrec_allUniversalSystems.comp hinp
  have htag : Primrec (fun x : Inp × CertFalse => x.2.1) := Primrec.fst.comp Primrec.snd
  have hqs : Primrec (fun x : Inp × CertFalse => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hcz : Primrec (fun x : Inp × CertFalse => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hidx := Primrec.nat_sub.comp htag (Primrec.const 2)
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 0))
    (primrec_checkNoZero.comp (primrec_sysNonempty.comp hl hp) hqs) ?_
  refine Primrec.ite (Primrec.eq.comp htag (Primrec.const 1))
    (primrec_checkNoZero.comp (primrec_sysNonempty.comp hw hq) hqs) ?_
  exact primrec_bool_and.comp
    (primrec_decide (Primrec.nat_lt.comp hidx (Primrec.list_length.comp husys)))
    (primrec_checkHasZero.comp
      ((Primrec.list_getD ([] : List SPoly)).comp husys hidx) hcz)

set_option synthInstance.maxSize 2048 in
lemma primrec_verify : Primrec₂ verify :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
    (primrec_checkTrue.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (primrec_checkFalse.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

/-! ## Section 4: Algebraic bridge lemmas -/

noncomputable def polF (v : List Frac) : Polynomial ℚ :=
  ((List.range v.length).map (fun k => Polynomial.C (fracVal (v.getD k fracZero)) * Polynomial.X ^ k)).sum

lemma polF_coeff (v : List Frac) (k : ℕ) :
    (polF v).coeff k = if k < v.length then fracVal (v.getD k fracZero) else 0 := by
  unfold polF
  have hgen : ∀ n : ℕ,
      (((List.range n).map (fun i => Polynomial.C (fracVal (v.getD i fracZero)) * Polynomial.X ^ i)).sum).coeff k =
        if k < n then fracVal (v.getD k fracZero) else 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton,
        Polynomial.coeff_add, ih, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      by_cases hkn : k < n
      · have hne : k ≠ n := by omega
        have hlt : k < n + 1 := by omega
        simp [hkn, hne, hlt]
      · by_cases hke : k = n
        · subst hke; simp
        · have hlt : ¬ k < n + 1 := by omega
          simp [hkn, hke, hlt]
  exact hgen v.length

lemma toMvPoly_spOfListF (v : List Frac) :
    toMvPoly (spOfListF v) = Polynomial.aeval (MvPolynomial.X 0) (polF v) := by
  unfold spOfListF toMvPoly polF
  rw [map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
  have hmon : monToFinsupp [k] = Finsupp.single 0 k := by
    ext j
    rw [monToFinsupp_apply, Finsupp.single_apply]
    cases j with
    | zero => simp
    | succ j => simp
  rw [hmon, MvPolynomial.X_pow_eq_monomial, MvPolynomial.algebraMap_eq,
    MvPolynomial.C_mul_monomial, mul_one]

lemma aeval_toMvPoly_spOfListF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (v : List Frac) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spOfListF v)) = Polynomial.aeval (val 0) (polF v) := by
  rw [toMvPoly_spOfListF, ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval val) (MvPolynomial.X 0) (polF v),
    MvPolynomial.aeval_X]

lemma polF_monic_of_cert (g : List Frac) (m : ℕ)
    (hlen : g.length = m + 1)
    (hlead : fracVal (g.getD m fracZero) = 1) :
    (polF g).natDegree = m ∧ (polF g).Monic := by
  have hdeg_le : (polF g).natDegree ≤ m := by
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
    rw [polF_coeff, ite_eq_right_iff.mpr (fun h => by omega)]
  have hcm : (polF g).coeff m = 1 := by
    rw [polF_coeff, ite_eq_left_iff.mpr (fun h => by omega), hlead]
  have hne : (polF g).coeff m ≠ 0 := by rw [hcm]; exact one_ne_zero
  have hdeg : (polF g).natDegree = m := le_antisymm hdeg_le (Polynomial.le_natDegree_of_ne_zero hne)
  refine ⟨hdeg, ?_⟩
  rw [Polynomial.Monic, Polynomial.leadingCoeff, hdeg, hcm]

lemma exists_listF_of_poly (q : Polynomial ℚ) : ∃ v : List Frac, polF v = q := by
  refine ⟨(List.range (q.natDegree + 1)).map (fun k => ofRat (q.coeff k)), ?_⟩
  ext k
  rw [polF_coeff]
  simp only [List.length_map, List.length_range]
  by_cases hk : k < q.natDegree + 1
  · rw [ite_eq_left_iff.mpr (fun h => absurd hk h)]
    have hgd : ((List.range (q.natDegree + 1)).map (fun j => ofRat (q.coeff j))).getD k fracZero =
        ofRat (q.coeff k) := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hgd, fracVal_ofRat]
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hk)]
    exact (Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)).symm

noncomputable def polSubstMon (m : Monom) (As : List (List Frac)) : Polynomial ℚ :=
  (List.range m.length).foldl
    (fun acc k => acc * (polF (As.getD k [])) ^ (m.getD k 0))
    1

noncomputable def polSubst (p : SPoly) (As : List (List Frac)) : Polynomial ℚ :=
  (p.map (fun t => Polynomial.C (fracVal t.1) * polSubstMon t.2 As)).sum

lemma toMvPoly_spSubstMon (m : Monom) (As : List (List Frac)) :
    toMvPoly (spSubstMon m As) = Polynomial.aeval (MvPolynomial.X 0) (polSubstMon m As) := by
  unfold spSubstMon polSubstMon
  have hgen : ∀ (l : List ℕ) (accS : SPoly) (accP : Polynomial ℚ),
      toMvPoly accS = Polynomial.aeval (MvPolynomial.X 0) accP →
      toMvPoly (l.foldl (fun acc k => spMul acc (spPow (spOfListF (As.getD k [])) (m.getD k 0))) accS) =
        Polynomial.aeval (MvPolynomial.X 0)
          (l.foldl (fun acc k => acc * (polF (As.getD k [])) ^ (m.getD k 0)) accP) := by
    intro l
    induction l with
    | nil => intro accS accP h; exact h
    | cons k tl ih =>
      intro accS accP h
      simp only [List.foldl_cons]
      refine ih _ _ ?_
      rw [toMvPoly_mul, toMvPoly_pow, toMvPoly_spOfListF, h, map_mul, map_pow]
  exact hgen (List.range m.length) spOne 1 (by rw [toMvPoly_one, map_one])

lemma toMvPoly_spSubst (p : SPoly) (As : List (List Frac)) :
    toMvPoly (spSubst p As) = Polynomial.aeval (MvPolynomial.X 0) (polSubst p As) := by
  unfold spSubst polSubst
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, toMvPoly_scale, toMvPoly_spSubstMon, map_mul, Polynomial.aeval_C,
    MvPolynomial.algebraMap_eq]

lemma aeval_polSubstMon {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (β : Ω) (m : Monom) (As : List (List Frac)) :
    Polynomial.aeval β (polSubstMon m As) =
      (monToFinsupp m).prod (fun k e => (Polynomial.aeval β (polF (As.getD k []))) ^ e) := by
  unfold polSubstMon
  have hgen : ∀ (n : ℕ),
      Polynomial.aeval β
        ((List.range n).foldl (fun acc k => acc * (polF (As.getD k [])) ^ (m.getD k 0)) 1) =
        ∏ k ∈ Finset.range n, (Polynomial.aeval β (polF (As.getD k []))) ^ (m.getD k 0) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
        map_mul, map_pow, ih, Finset.prod_range_succ]
  rw [hgen m.length]
  symm
  have hsub : (monToFinsupp m).support ⊆ Finset.range m.length := by
    intro k hk
    rw [Finset.mem_range]
    rw [Finsupp.mem_support_iff, monToFinsupp_apply] at hk
    by_contra hge
    have hle : m.length ≤ k := Nat.le_of_not_lt hge
    have h0 : m.getD k 0 = 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hle]
    exact hk h0
  rw [Finsupp.prod_of_support_subset _ hsub _ (fun _ _ => pow_zero _)]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [monToFinsupp_apply]

lemma aeval_polSubst {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (β : Ω) (p : SPoly) (As : List (List Frac)) :
    Polynomial.aeval β (polSubst p As) =
      MvPolynomial.aeval (fun k => Polynomial.aeval β (polF (As.getD k []))) (toMvPoly p) := by
  unfold polSubst toMvPoly
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, map_mul, Polynomial.aeval_C, aeval_polSubstMon,
    MvPolynomial.aeval_monomial]

lemma aeval_toMvPoly_eq_of_eq_lt {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (e : SPoly) (N : ℕ) (hN : ∀ t ∈ e, t.2.length ≤ N)
    (x x' : ℕ → Ω) (hEq : ∀ k < N, x' k = x k) :
    MvPolynomial.aeval x' (toMvPoly e) = MvPolynomial.aeval x (toMvPoly e) := by
  unfold toMvPoly
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t ht
  simp only [Function.comp_def, MvPolynomial.aeval_monomial]
  congr 1
  refine Finsupp.prod_congr fun k hk => ?_
  rw [Finsupp.mem_support_iff, monToFinsupp_apply] at hk
  have hlt : k < t.2.length := by
    by_contra hge
    have h0 : t.2.getD k 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hge)]
    exact hk h0
  rw [hEq k (lt_of_lt_of_le hlt (hN t ht))]

noncomputable def polyZ (l : PolyList) : MvPolynomial (Fin 2) ℤ :=
  (l.map (fun t => MvPolynomial.C t.1 * MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum

lemma monToFinsupp_two (i j : ℕ) :
    monToFinsupp [i, j] = Finsupp.single 0 i + Finsupp.single 1 j := by
  ext k
  rw [monToFinsupp_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  match k with
  | 0 => simp
  | 1 => simp
  | k + 2 => simp

lemma monToFinsupp_five (i j : ℕ) :
    monToFinsupp [0, 0, 0, i, j] = Finsupp.single 3 i + Finsupp.single 4 j := by
  ext k
  rw [monToFinsupp_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
  match k with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | 3 => simp
  | 4 => simp
  | k + 5 => simp

lemma aeval_toMvPoly_spOfPoly01 {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (l : PolyList) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spOfPoly01 l)) =
      MvPolynomial.aeval ![val 0, val 1] (polyZ l) := by
  unfold spOfPoly01 toMvPoly polyZ
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, MvPolynomial.aeval_monomial, monToFinsupp_two, fracVal,
    Nat.zero_add, Nat.cast_one, div_one, map_intCast, map_mul, map_pow,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [Finsupp.prod_single_index, mul_assoc]

lemma aeval_toMvPoly_spOfPoly34 {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (l : PolyList) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spOfPoly34 l)) =
      MvPolynomial.aeval ![val 3, val 4] (polyZ l) := by
  unfold spOfPoly34 toMvPoly polyZ
  rw [map_list_sum, map_list_sum, List.map_map, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, MvPolynomial.aeval_monomial, monToFinsupp_five, fracVal,
    Nat.zero_add, Nat.cast_one, div_one, map_intCast, map_mul, map_pow,
    MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, eq_intCast]
  rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
  simp [Finsupp.prod_single_index, mul_assoc]

end ModelInverseTestAux
