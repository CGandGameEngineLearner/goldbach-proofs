import Mathlib
import Conjectures.SierksmaTverberg.BlagojevicCompositePartLowerBounds.Common

/-!
# Bar complex Euler cocycle and dual coinvariant cycle over `ZMod p`

Implements the Wave-1 Module 1 contract:
- `linChar`, quotient-free `HalfChar p α` (with odd-prime and `p = 2` cardinalities)
- `carry2` cocycle via integer coboundary `carryNum`
- `charBarDeg`, `charDCochain`, `eulerDCochain`, `eulerBarEval`
- Recursive `cone0` cyclic bar cycles + recursive Eilenberg-Zilber `barShuffle`
- `exists_euler_cycle` via `IsDomain (MvPolynomial (Fin α) (ZMod p))`
-/

noncomputable section
open scoped BigOperators Classical

namespace BlagojevicTverberg

/-! ### Linear characters and quotient-free `HalfChar` -/

/-- Linear character `χ(g) = ∑ i, c i * g i` on `ElemAb p α`. -/
def linChar {p α : ℕ} (c : ElemAb p α) (g : ElemAb p α) : ZMod p :=
  ∑ i : Fin α, c i * g i

lemma linChar_add {p α : ℕ} (c g1 g2 : ElemAb p α) :
    linChar c (g1 + g2) = linChar c g1 + linChar c g2 := by
  simp only [linChar, Pi.add_apply, mul_add, Finset.sum_add_distrib]

lemma linChar_sub {p α : ℕ} (c g1 g2 : ElemAb p α) :
    linChar c (g1 - g2) = linChar c g1 - linChar c g2 := by
  simp only [linChar, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

lemma linChar_zero_right {p α : ℕ} (c : ElemAb p α) : linChar c 0 = 0 := by
  simp [linChar]

lemma linChar_neg_left {p α : ℕ} (c g : ElemAb p α) :
    linChar (-c) g = -linChar c g := by
  simp only [linChar, Pi.neg_apply, neg_mul, Finset.sum_neg_distrib]

/-- Nonempty set of nonzero coordinates of a nonzero vector in `ElemAb p α`. -/
def nzCoords {p α : ℕ} (c : ElemAb p α) : Finset (Fin α) :=
  Finset.univ.filter fun i => c i ≠ 0

lemma nzCoords_nonempty {p α : ℕ} {c : ElemAb p α} (hc : c ≠ 0) :
    (nzCoords c).Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  apply hc
  funext i
  by_contra hci
  have hm : i ∈ nzCoords c := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hci⟩
  rw [h] at hm
  exact Finset.notMem_empty i hm

lemma nzCoords_neg {p α : ℕ} (c : ElemAb p α) : nzCoords (-c) = nzCoords c := by
  ext i
  simp [nzCoords]

/-- First nonzero coordinate of `c ≠ 0`. -/
def firstNz {p α : ℕ} (c : ElemAb p α) (hc : c ≠ 0) : Fin α :=
  (nzCoords c).min' (nzCoords_nonempty hc)

lemma firstNz_mem {p α : ℕ} {c : ElemAb p α} (hc : c ≠ 0) :
    c (firstNz c hc) ≠ 0 :=
  (Finset.mem_filter.mp (Finset.min'_mem (nzCoords c) (nzCoords_nonempty hc))).2

lemma firstNz_neg {p α : ℕ} {c : ElemAb p α} (hc : c ≠ 0) :
    firstNz (-c) (neg_ne_zero.mpr hc) = firstNz c hc := by
  unfold firstNz
  congr 1
  exact nzCoords_neg c

/-- Decidable predicate selecting one representative per `{c, -c}` for odd `p`, or all `c ≠ 0` for `p = 2`. -/
def IsHalfChar (p α : ℕ) (c : ElemAb p α) : Prop :=
  if p = 2 then c ≠ 0
  else ∃ hc : c ≠ 0, 2 * (c (firstNz c hc)).val < p

/-- Quotient-free type of half-characters for odd prime `p`, or nonzero characters for `p = 2`. -/
def HalfChar (p α : ℕ) [Fact p.Prime] : Type :=
  { c : ElemAb p α // IsHalfChar p α c }

instance instFintypeHalfChar (p α : ℕ) [Fact p.Prime] : Fintype (HalfChar p α) :=
  Subtype.fintype (IsHalfChar p α)

def halfCharVec {p α : ℕ} [Fact p.Prime] (χ : HalfChar p α) : ElemAb p α :=
  χ.val

lemma halfCharVec_ne_zero {p α : ℕ} [Fact p.Prime] (χ : HalfChar p α) :
    halfCharVec χ ≠ 0 := by
  have h := χ.property
  unfold IsHalfChar at h
  split_ifs at h
  · exact h
  · exact h.1

lemma card_halfChar_two (α : ℕ) :
    Fintype.card (HalfChar 2 α) = 2 ^ α - 1 := by
  let e : HalfChar 2 α ≃ { c : ElemAb 2 α // c ≠ 0 } :=
    Equiv.subtypeEquivRight fun c => by simp [IsHalfChar]
  rw [Fintype.card_congr e, Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  simp

private lemma odd_val_lt_iff_neg {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) {x : ZMod p} (hx : x ≠ 0) :
    2 * (-x).val < p ↔ ¬ (2 * x.val < p) := by
  have hp_pos : 0 < p := (Fact.out : p.Prime).pos
  haveI : NeZero p := ⟨hp_pos.ne'⟩
  have hodd : p % 2 = 1 := by
    have h2 := (Fact.out : p.Prime).eq_two_or_odd
    rcases h2 with rfl | ho
    · exact (hp rfl).elim
    · exact ho
  have hx_pos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx ((ZMod.val_eq_zero x).mp h0))
  have hx_lt : x.val < p := ZMod.val_lt x
  have hneg_val : (-x).val = p - x.val := by
    have hmod : (x.val + (-x).val) % p = 0 := by
      rw [← ZMod.val_add, add_neg_cancel, ZMod.val_zero]
    have hlt2 : (-x).val < p := ZMod.val_lt (-x)
    have hpos2 : 0 < (-x).val :=
      Nat.pos_of_ne_zero fun h0 => neg_ne_zero.mpr hx ((ZMod.val_eq_zero _).mp h0)
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hq1 : q = 1 := by nlinarith
    subst hq1
    omega
  rw [hneg_val]
  omega

lemma isHalfChar_neg_iff {p α : ℕ} [Fact p.Prime] (hp : p ≠ 2) {c : ElemAb p α} (hc : c ≠ 0) :
    IsHalfChar p α (-c) ↔ ¬ IsHalfChar p α c := by
  simp only [IsHalfChar, if_neg hp]
  constructor
  · rintro ⟨hnc, hlt⟩ ⟨_, hlt'⟩
    rw [Pi.neg_apply, firstNz_neg hc] at hlt
    exact (odd_val_lt_iff_neg hp (firstNz_mem hc)).mp hlt hlt'
  · intro hnot
    refine ⟨neg_ne_zero.mpr hc, ?_⟩
    rw [Pi.neg_apply, firstNz_neg hc]
    exact (odd_val_lt_iff_neg hp (firstNz_mem hc)).mpr (fun hlt => hnot ⟨hc, hlt⟩)

lemma exists_halfChar_eq_or_neg {p α : ℕ} [Fact p.Prime] {c : ElemAb p α} (hc : c ≠ 0) :
    ∃ χ : HalfChar p α, c = halfCharVec χ ∨ c = -halfCharVec χ := by
  by_cases hp : p = 2
  · subst hp
    exact ⟨⟨c, by simp [IsHalfChar, hc]⟩, Or.inl rfl⟩
  · by_cases h : IsHalfChar p α c
    · exact ⟨⟨c, h⟩, Or.inl rfl⟩
    · refine ⟨⟨-c, (isHalfChar_neg_iff hp hc).mpr h⟩, Or.inr ?_⟩
      simp [halfCharVec]

lemma card_halfChar_odd {p α : ℕ} [Fact p.Prime] (hp : p ≠ 2) :
    2 * Fintype.card (HalfChar p α) = p ^ α - 1 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  let toFun : HalfChar p α × Bool → { c : ElemAb p α // c ≠ 0 } := fun x =>
    if x.2 then ⟨-x.1.val, neg_ne_zero.mpr (halfCharVec_ne_zero x.1)⟩
    else ⟨x.1.val, halfCharVec_ne_zero x.1⟩
  let invFun : { c : ElemAb p α // c ≠ 0 } → HalfChar p α × Bool := fun c =>
    if h : IsHalfChar p α c.val then (⟨c.val, h⟩, false)
    else (⟨-c.val, (isHalfChar_neg_iff hp c.property).mpr h⟩, true)
  let e : HalfChar p α × Bool ≃ { c : ElemAb p α // c ≠ 0 } :=
    { toFun := toFun
      invFun := invFun
      left_inv := by
        rintro ⟨⟨c, hc⟩, b⟩
        cases b with
        | false =>
          simp only [toFun, invFun, Bool.false_eq_true, ↓reduceIte, hc, ↓reduceDIte]
        | true =>
          have hc0 : c ≠ 0 := halfCharVec_ne_zero ⟨c, hc⟩
          have hnot : ¬ IsHalfChar p α (-c) := by
            rw [isHalfChar_neg_iff hp hc0, not_not]
            exact hc
          simp only [toFun, invFun, ↓reduceIte, hnot, ↓reduceDIte, neg_neg]
      right_inv := by
        intro c
        by_cases h : IsHalfChar p α c.val
        · simp [toFun, invFun, h]
        · simp [toFun, invFun, h] }
  have hc := Fintype.card_congr e
  rw [Fintype.card_prod, Fintype.card_bool, mul_comm,
    Fintype.card_subtype_compl, Fintype.card_subtype_eq] at hc
  simpa [ElemAb, ZMod.card] using hc

/-! ### Carry 2-cocycle `carry2` via integer coboundary `carryNum` -/

/-- Integer carry numerator `(b-a).val + (c-b).val - (c-a).val`. -/
def carryNum (p : ℕ) (a b c : ZMod p) : ℤ :=
  ((b - a).val : ℤ) + ((c - b).val : ℤ) - ((c - a).val : ℤ)

/-- Integer carry `carryNum / p ∈ {0, 1}`. -/
def carryInt (p : ℕ) (a b c : ZMod p) : ℤ :=
  carryNum p a b c / (p : ℤ)

/-- Standard mod-`p` carry 2-cocycle on `ZMod p`. -/
def carry2 {p : ℕ} [NeZero p] (a b c : ZMod p) : ZMod p :=
  (carryInt p a b c : ZMod p)

lemma carryNum_eq_ite {p : ℕ} [NeZero p] (a b c : ZMod p) :
    carryNum p a b c = if p ≤ (b - a).val + (c - b).val then (p : ℤ) else 0 := by
  have heq : (c - a) = (b - a) + (c - b) := by ring
  unfold carryNum
  rw [heq]
  have hlt1 : (b - a).val < p := ZMod.val_lt _
  have hlt2 : (c - b).val < p := ZMod.val_lt _
  by_cases h : p ≤ (b - a).val + (c - b).val
  · rw [if_pos h]
    have hval : ((b - a) + (c - b)).val = (b - a).val + (c - b).val - p := by
      rw [ZMod.val_add]
      have hsub : ((b - a).val + (c - b).val) % p = (b - a).val + (c - b).val - p := by
        rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      exact hsub
    rw [hval]
    omega
  · rw [if_neg h]
    have hval : ((b - a) + (c - b)).val = (b - a).val + (c - b).val := by
      rw [ZMod.val_add, Nat.mod_eq_of_lt (by omega)]
    rw [hval]
    omega

lemma carryInt_eq_ite {p : ℕ} [NeZero p] (a b c : ZMod p) :
    carryInt p a b c = if p ≤ (b - a).val + (c - b).val then 1 else 0 := by
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne p)
  unfold carryInt
  rw [carryNum_eq_ite]
  split_ifs
  · exact Int.ediv_self hp
  · exact Int.zero_ediv _

lemma carry2_eq_ite {p : ℕ} [NeZero p] (a b c : ZMod p) :
    carry2 a b c = if p ≤ (b - a).val + (c - b).val then 1 else 0 := by
  unfold carry2
  rw [carryInt_eq_ite]
  split_ifs <;> simp

lemma mul_carryInt {p : ℕ} [NeZero p] (a b c : ZMod p) :
    (p : ℤ) * carryInt p a b c = carryNum p a b c := by
  rw [carryInt_eq_ite, carryNum_eq_ite]
  split_ifs <;> simp

lemma carryInt_cocycle {p : ℕ} [NeZero p] (a b c d : ZMod p) :
    carryInt p b c d - carryInt p a c d + carryInt p a b d - carryInt p a b c = 0 := by
  have hp : (p : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr (NeZero.ne p)
  apply mul_left_cancel₀ hp
  rw [mul_zero, mul_sub, mul_add, mul_sub, mul_carryInt, mul_carryInt, mul_carryInt, mul_carryInt]
  unfold carryNum
  ring

lemma carry2_cocycle {p : ℕ} [NeZero p] (a b c d : ZMod p) :
    carry2 b c d - carry2 a c d + carry2 a b d - carry2 a b c = 0 := by
  unfold carry2
  have h := congrArg (Int.cast (R := ZMod p)) (carryInt_cocycle (p := p) a b c d)
  simpa using h

lemma carry2_translate {p : ℕ} [NeZero p] (a b c t : ZMod p) :
    carry2 (t + a) (t + b) (t + c) = carry2 a b c := by
  simp only [carry2, carryInt, carryNum, add_sub_add_left_eq_sub]

lemma carry2_degen_left {p : ℕ} [NeZero p] (a c : ZMod p) :
    carry2 a a c = 0 := by
  simp [carry2, carryInt, carryNum]

lemma carry2_degen_right {p : ℕ} [NeZero p] (a b : ZMod p) :
    carry2 a b b = 0 := by
  simp [carry2, carryInt, carryNum]

lemma carry2_comm_step {p : ℕ} [NeZero p] (a u v : ZMod p) :
    carry2 a (a + u) (a + u + v) = carry2 a (a + v) (a + v + u) := by
  rw [carry2_eq_ite, carry2_eq_ite]
  have h1 : a + u - a = u := by ring
  have h2 : a + u + v - (a + u) = v := by ring
  have h3 : a + v - a = v := by ring
  have h4 : a + v + u - (a + v) = u := by ring
  rw [h1, h2, h3, h4, add_comm]

/-! ### Character bar cocycles `charBarDeg`, `charDCochain`, and `eulerDCochain` -/

/-- Degree of a single character bar cocycle: `1` for `p = 2`, `2` for odd `p`. -/
def charBarDeg (p : ℕ) : ℕ := if p = 2 then 1 else 2

/-- Pure bar-tuple evaluation of a single character cocycle (`deg = charBarDeg p`). -/
def charBarEval {p α : ℕ} [Fact p.Prime] (c : ElemAb p α) :
    BarTuple (ElemAb p α) (charBarDeg p) → ZMod p :=
  if h : p = 2 then
    fun t => linChar c (t ⟨1, by simp [charBarDeg, h]⟩ - t ⟨0, by simp [charBarDeg, h]⟩)
  else
    letI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
    fun t => carry2
      (linChar c (t ⟨0, by simp [charBarDeg, h]⟩))
      (linChar c (t ⟨1, by simp [charBarDeg, h]⟩))
      (linChar c (t ⟨2, by simp [charBarDeg, h]⟩))

lemma charBarEval_shift {p α : ℕ} [Fact p.Prime] (c g : ElemAb p α)
    (t : BarTuple (ElemAb p α) (charBarDeg p)) :
    charBarEval c (barTupleShift g t) = charBarEval c t := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  unfold charBarEval
  by_cases h : p = 2
  · rw [dif_pos h]
    simp [barTupleShift, add_sub_add_left_eq_sub]
  · rw [dif_neg h]
    simp only [barTupleShift, linChar_add]
    exact carry2_translate _ _ _ _

lemma charBarEval_degen {p α : ℕ} [Fact p.Prime] (c : ElemAb p α)
    (t : BarTuple (ElemAb p α) (charBarDeg p))
    (hdeg : ∃ i : Fin (charBarDeg p), t i.castSucc = t i.succ) :
    charBarEval c t = 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨i, hi⟩ := hdeg
  unfold charBarEval
  by_cases h : p = 2
  · rw [dif_pos h]
    have hi0 : i.val = 0 := by have := i.isLt; simp [charBarDeg, h] at this; omega
    have heq : t ⟨0, by simp [charBarDeg, h]⟩ = t ⟨1, by simp [charBarDeg, h]⟩ := by
      have h1 : i.castSucc = ⟨0, by simp [charBarDeg, h]⟩ := Fin.ext (by simp [hi0])
      have h2 : i.succ = ⟨1, by simp [charBarDeg, h]⟩ := Fin.ext (by simp [hi0])
      rw [← h1, ← h2]
      exact hi
    rw [← heq, sub_self, linChar_zero_right]
  · rw [dif_neg h]
    have hilt : i.val < 2 := by have := i.isLt; simp [charBarDeg, h] at this; omega
    rcases (show i.val = 0 ∨ i.val = 1 by omega) with hi0 | hi1
    · have heq : t ⟨0, by simp [charBarDeg, h]⟩ = t ⟨1, by simp [charBarDeg, h]⟩ := by
        have h1 : i.castSucc = ⟨0, by simp [charBarDeg, h]⟩ := Fin.ext (by simp [hi0])
        have h2 : i.succ = ⟨1, by simp [charBarDeg, h]⟩ := Fin.ext (by simp [hi0])
        rw [← h1, ← h2]; exact hi
      rw [heq]
      exact carry2_degen_left _ _
    · have heq : t ⟨1, by simp [charBarDeg, h]⟩ = t ⟨2, by simp [charBarDeg, h]⟩ := by
        have h1 : i.castSucc = ⟨1, by simp [charBarDeg, h]⟩ := Fin.ext (by simp [hi1])
        have h2 : i.succ = ⟨2, by simp [charBarDeg, h]⟩ := Fin.ext (by simp [hi1])
        rw [← h1, ← h2]; exact hi
      rw [heq]
      exact carry2_degen_right _ _

/-- Pullback of a pure bar cochain to `DCochain`. -/
def barToDCochain {p : ℕ} {G X : Type*} [TopologicalSpace X] {k : ℕ}
    (φ : BarTuple G k → ZMod p) : DCochain p G X k :=
  fun σ => φ σ.1

/-- Single-character bar cocycle pulled back to `DCochain`. -/
def charDCochain {p α : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    (c : ElemAb p α) : DCochain p (ElemAb p α) X (charBarDeg p) :=
  barToDCochain (charBarEval c)

lemma charDCochain_inv {p α : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    [AddAction (ElemAb p α) X] [ContinuousConstVAdd (ElemAb p α) X]
    (c : ElemAb p α) : DCochainInv (charDCochain (X := X) c) := by
  intro g σ
  exact charBarEval_shift c g σ.1

lemma charDCochain_degen {p α : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    (c : ElemAb p α) (σ : DSimplex (ElemAb p α) X (charBarDeg p))
    (hdeg : ∃ i : Fin (charBarDeg p), σ.1 i.castSucc = σ.1 i.succ) :
    charDCochain c σ = 0 :=
  charBarEval_degen c σ.1 hdeg

lemma charDCochain_closed {p α : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    (c : ElemAb p α) : dCobdry (charDCochain (X := X) c) = 0 := by
  haveI : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  funext σ
  simp only [dCobdry, charDCochain, barToDCochain, Pi.zero_apply]
  unfold charBarEval
  by_cases h : p = 2
  · rw [dif_pos h]
    have hd : charBarDeg p = 1 := by simp [charBarDeg, h]
    have hstep : ∀ (k : ℕ) (hk : k = 1) (τ : DSimplex (ElemAb p α) X (k + 1)),
        ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ i.val) *
          linChar c ((dFace i τ).1 ⟨1, by omega⟩ - (dFace i τ).1 ⟨0, by omega⟩) = 0 := by
      intro k hk τ
      subst hk
      rw [Fin.sum_univ_three]
      simp only [dFace, barFace, faceTuple, Function.comp_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, pow_zero, pow_one, one_mul, linChar_sub]
      have h00 : (0 : Fin 3).succAbove ⟨0, by omega⟩ = 1 := rfl
      have h01 : (0 : Fin 3).succAbove ⟨1, by omega⟩ = 2 := rfl
      have h10 : (1 : Fin 3).succAbove ⟨0, by omega⟩ = 0 := rfl
      have h11 : (1 : Fin 3).succAbove ⟨1, by omega⟩ = 2 := rfl
      have h20 : (2 : Fin 3).succAbove ⟨0, by omega⟩ = 0 := rfl
      have h21 : (2 : Fin 3).succAbove ⟨1, by omega⟩ = 1 := rfl
      rw [h00, h01, h10, h11, h20, h21]
      ring
    exact hstep (charBarDeg p) hd σ
  · rw [dif_neg h]
    have hd : charBarDeg p = 2 := by simp [charBarDeg, h]
    have hstep : ∀ (k : ℕ) (hk : k = 2) (τ : DSimplex (ElemAb p α) X (k + 1)),
        ∑ i : Fin (k + 2), ((-1 : ZMod p) ^ i.val) *
          carry2 (linChar c ((dFace i τ).1 ⟨0, by omega⟩))
            (linChar c ((dFace i τ).1 ⟨1, by omega⟩))
            (linChar c ((dFace i τ).1 ⟨2, by omega⟩)) = 0 := by
      intro k hk τ
      subst hk
      rw [Fin.sum_univ_four]
      simp only [dFace, barFace, faceTuple, Function.comp_apply, Fin.val_zero, Fin.val_one,
        Fin.val_two, pow_zero, pow_one, one_mul]
      have h00 : (0 : Fin 4).succAbove ⟨0, by omega⟩ = 1 := rfl
      have h01 : (0 : Fin 4).succAbove ⟨1, by omega⟩ = 2 := rfl
      have h02 : (0 : Fin 4).succAbove ⟨2, by omega⟩ = 3 := rfl
      have h10 : (1 : Fin 4).succAbove ⟨0, by omega⟩ = 0 := rfl
      have h11 : (1 : Fin 4).succAbove ⟨1, by omega⟩ = 2 := rfl
      have h12 : (1 : Fin 4).succAbove ⟨2, by omega⟩ = 3 := rfl
      have h20 : (2 : Fin 4).succAbove ⟨0, by omega⟩ = 0 := rfl
      have h21 : (2 : Fin 4).succAbove ⟨1, by omega⟩ = 1 := rfl
      have h22 : (2 : Fin 4).succAbove ⟨2, by omega⟩ = 3 := rfl
      have h30 : (3 : Fin 4).succAbove ⟨0, by omega⟩ = 0 := rfl
      have h31 : (3 : Fin 4).succAbove ⟨1, by omega⟩ = 1 := rfl
      have h32 : (3 : Fin 4).succAbove ⟨2, by omega⟩ = 2 := rfl
      rw [h00, h01, h02, h10, h11, h12, h20, h21, h22, h30, h31, h32]
      have hc := carry2_cocycle (p := p)
        (linChar c (τ.1 0)) (linChar c (τ.1 1)) (linChar c (τ.1 2)) (linChar c (τ.1 3))
      have hp3 : ((3 : Fin 4).val) = 3 := rfl
      rw [hp3]
      linear_combination hc
    exact hstep (charBarDeg p) hd σ

/-! ### List-recursive Euler cocycle `eulerBarList` and `eulerDCochain` -/

/-- Pure bar cup product landing in degree `n` (`r + s = n`). -/
def barCup {p : ℕ} {G : Type*} {r s n : ℕ} (h : r + s = n)
    (φ : BarTuple G r → ZMod p) (ψ : BarTuple G s → ZMod p) : BarTuple G n → ZMod p :=
  fun t => φ (barFront r (by omega) t) * ψ (barBack r s h t)

lemma barToDCochain_barCup {p : ℕ} {G X : Type*} [TopologicalSpace X] {r s n : ℕ} (h : r + s = n)
    (φ : BarTuple G r → ZMod p) (ψ : BarTuple G s → ZMod p) :
    barToDCochain (X := X) (barCup h φ ψ) = dCup h (barToDCochain φ) (barToDCochain ψ) := by
  rfl

/-- Iterated bar cup product of `charBarEval` along a list `L` of characters. -/
def eulerBarList {p α : ℕ} [Fact p.Prime] :
    (L : List (ElemAb p α)) → BarTuple (ElemAb p α) (L.length * charBarDeg p) → ZMod p
  | [] => fun _ => 1
  | c :: L' =>
      barCup (by simp only [List.length_cons]; ring :
        charBarDeg p + L'.length * charBarDeg p = (c :: L').length * charBarDeg p)
        (charBarEval c) (eulerBarList L')

lemma eulerBarList_shift {p α : ℕ} [Fact p.Prime] (L : List (ElemAb p α)) (g : ElemAb p α)
    (t : BarTuple (ElemAb p α) (L.length * charBarDeg p)) :
    eulerBarList L (barTupleShift g t) = eulerBarList L t := by
  induction L with
  | nil => rfl
  | cons c L' ih =>
    simp only [eulerBarList, barCup]
    have hlen : charBarDeg p + L'.length * charBarDeg p = (c :: L').length * charBarDeg p := by
      simp only [List.length_cons]; ring
    have hf : barFront (charBarDeg p) (by omega) (barTupleShift g t) =
        barTupleShift g (barFront (charBarDeg p) (by omega) t) := rfl
    have hb : barBack (charBarDeg p) (L'.length * charBarDeg p) hlen (barTupleShift g t) =
        barTupleShift g (barBack (charBarDeg p) (L'.length * charBarDeg p) hlen t) := rfl
    rw [hf, hb, charBarEval_shift, ih]

lemma eulerBarList_degen {p α : ℕ} [Fact p.Prime] (L : List (ElemAb p α))
    (t : BarTuple (ElemAb p α) (L.length * charBarDeg p))
    (hdeg : ∃ i : Fin (L.length * charBarDeg p), t i.castSucc = t i.succ) :
    eulerBarList L t = 0 := by
  induction L with
  | nil =>
    obtain ⟨i, _⟩ := hdeg
    have := i.isLt
    simp at this
  | cons c L' ih =>
    obtain ⟨i, hi⟩ := hdeg
    simp only [eulerBarList, barCup]
    have hlen : charBarDeg p + L'.length * charBarDeg p = (c :: L').length * charBarDeg p := by
      simp only [List.length_cons]; ring
    by_cases hlt : i.val < charBarDeg p
    · have h1 : charBarEval c (barFront (charBarDeg p) (by omega) t) = 0 := by
        apply charBarEval_degen
        refine ⟨⟨i.val, hlt⟩, ?_⟩
        exact hi
      rw [h1, zero_mul]
    · have hge : charBarDeg p ≤ i.val := not_lt.mp hlt
      have h2 : eulerBarList L' (barBack (charBarDeg p) (L'.length * charBarDeg p) hlen t) = 0 := by
        apply ih
        refine ⟨⟨i.val - charBarDeg p, by have := i.isLt; omega⟩, ?_⟩
        simp only [barBack, Fin.val_castSucc, Fin.val_succ]
        have heq1 : charBarDeg p + (i.val - charBarDeg p) = i.val := by omega
        have heq2 : charBarDeg p + (i.val - charBarDeg p + 1) = i.val + 1 := by omega
        have hidx1 : (⟨charBarDeg p + (i.val - charBarDeg p), by have := i.isLt; omega⟩ :
            Fin ((c :: L').length * charBarDeg p + 1)) = i.castSucc := Fin.ext (by simp [heq1])
        have hidx2 : (⟨charBarDeg p + (i.val - charBarDeg p + 1), by have := i.isLt; omega⟩ :
            Fin ((c :: L').length * charBarDeg p + 1)) = i.succ := Fin.ext (by simp [heq2])
        rw [hidx1, hidx2]
        exact hi
      rw [h2, mul_zero]

lemma barToDCochain_eulerBarList_closed {p α : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    (L : List (ElemAb p α)) :
    dCobdry (barToDCochain (X := X) (eulerBarList L)) = 0 := by
  induction L with
  | nil =>
    funext σ
    simp only [dCobdry, barToDCochain, eulerBarList, mul_one, Pi.zero_apply]
    have h0 : (([] : List (ElemAb p α)).length * charBarDeg p + 2) = 2 := by simp
    have hsum : ∀ (k : ℕ) (hk : k = 2), (∑ i : Fin k, (-1 : ZMod p) ^ i.val) = 0 := by
      intro k hk; subst hk; rw [Fin.sum_univ_two]; norm_num
    exact hsum _ h0
  | cons c L' ih =>
    simp only [eulerBarList, barToDCochain_barCup]
    rw [dCobdry_dCup]
    have h1 : dCobdry (barToDCochain (X := X) (charBarEval c)) = 0 := charDCochain_closed c
    rw [h1, ih]
    funext σ
    simp [dCup]

/-- Dimension `m = k * (p^α - 1) * (d + 1)` of `(E^G)^⊥`. -/
def movingDim (p α k d : ℕ) : ℕ := k * (p ^ α - 1) * (d + 1)

/-- Ordered index set for the moving Euler factors. -/
abbrev MovingFactorIdx (p α k d : ℕ) [Fact p.Prime] := Fin k × Fin (d + 1) × HalfChar p α

/-- Concrete list of moving factor characters. -/
def movingFactorList (p α k d : ℕ) [Fact p.Prime] : List (ElemAb p α) :=
  (Finset.univ : Finset (MovingFactorIdx p α k d)).toList.map (fun x => halfCharVec x.2.2)

lemma movingFactorList_length_mul {p α k d : ℕ} [Fact p.Prime] :
    (movingFactorList p α k d).length * charBarDeg p = movingDim p α k d := by
  unfold movingFactorList movingDim charBarDeg
  rw [List.length_map, Finset.length_toList, Finset.card_univ,
    Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
  by_cases hp : p = 2
  · subst hp
    rw [if_pos rfl, card_halfChar_two]
    ring
  · rw [if_neg hp]
    have hc := card_halfChar_odd (p := p) (α := α) hp
    calc
      k * ((d + 1) * Fintype.card (HalfChar p α)) * 2
        = k * (2 * Fintype.card (HalfChar p α)) * (d + 1) := by ring
      _ = k * (p ^ α - 1) * (d + 1) := by rw [hc]

/-- Pure bar evaluation of the moving Euler cocycle `u_mov`. -/
def eulerBarEval {p α k d : ℕ} [Fact p.Prime] :
    BarTuple (ElemAb p α) (movingDim p α k d) → ZMod p :=
  fun t => eulerBarList (movingFactorList p α k d)
    ((movingFactorList_length_mul (p := p) (α := α) (k := k) (d := d)).symm ▸ t)

/-- The `m`-cocycle `u_mov` on `DCochain`. -/
def eulerDCochain {p α k d : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X] :
    DCochain p (ElemAb p α) X (movingDim p α k d) :=
  barToDCochain (eulerBarEval (p := p) (α := α) (k := k) (d := d))

lemma eulerDCochain_eq_barEval {p α k d : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    (t : BarTuple (ElemAb p α) (movingDim p α k d))
    (σ : SingSimplex (movingDim p α k d) X) :
    eulerDCochain (t, σ) = eulerBarEval (p := p) (α := α) (k := k) (d := d) t := rfl

lemma eulerDCochain_inv {p α k d : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    [AddAction (ElemAb p α) X] [ContinuousConstVAdd (ElemAb p α) X] :
    DCochainInv (eulerDCochain (p := p) (α := α) (k := k) (d := d) (X := X)) := by
  intro g σ
  simp only [eulerDCochain, barToDCochain, eulerBarEval, dSimplexShift]
  have hcast : ∀ {m n : ℕ} (h : m = n) (t : BarTuple (ElemAb p α) n),
      h.symm ▸ barTupleShift g t = barTupleShift g (h.symm ▸ t) := by
    intro m n h t; subst h; rfl
  rw [hcast (movingFactorList_length_mul (p := p) (α := α) (k := k) (d := d)), eulerBarList_shift]

lemma eulerDCochain_degen {p α k d : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X]
    (σ : DSimplex (ElemAb p α) X (movingDim p α k d))
    (hdeg : ∃ i : Fin (movingDim p α k d), σ.1 i.castSucc = σ.1 i.succ) :
    eulerDCochain (p := p) (α := α) (k := k) (d := d) σ = 0 := by
  simp only [eulerDCochain, barToDCochain, eulerBarEval]
  have hcast : ∀ {m n : ℕ} (h : m = n) (t : BarTuple (ElemAb p α) n),
      (∃ i : Fin n, t i.castSucc = t i.succ) →
      ∃ i : Fin m, (h.symm ▸ t) i.castSucc = (h.symm ▸ t) i.succ := by
    intro m n h t ht; subst h; exact ht
  exact eulerBarList_degen _ _ (hcast (movingFactorList_length_mul (p := p) (α := α) (k := k) (d := d)) σ.1 hdeg)

lemma eulerDCochain_closed {p α k d : ℕ} [Fact p.Prime] {X : Type*} [TopologicalSpace X] :
    dCobdry (eulerDCochain (p := p) (α := α) (k := k) (d := d) (X := X)) = 0 := by
  have hcast : ∀ {m n : ℕ} (h : m = n) (φ : BarTuple (ElemAb p α) m → ZMod p),
      dCobdry (barToDCochain (X := X) φ) = 0 →
      dCobdry (barToDCochain (X := X) (fun t : BarTuple (ElemAb p α) n => φ (h.symm ▸ t))) = 0 := by
    intro m n h φ hcl
    subst h
    exact hcl
  exact hcast (movingFactorList_length_mul (p := p) (α := α) (k := k) (d := d))
    (eulerBarList (movingFactorList p α k d)) (barToDCochain_eulerBarList_closed _)

end BlagojevicTverberg
end
