import Mathlib.Data.List.GetD
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Data.Rat.Denumerable
import Mathlib.Computability.Partrec
import Mathlib.Computability.Primrec.List
import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/- Rational codes and polynomial arithmetic adapted from
   goldbach-proofs, Conjectures.CenterManuscripts.FieldSystemVerification
   by @wuumark (Apache-2.0). Only the required routines are included. -/
namespace ShiftArithmetic

section PrimrecRat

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

lemma primrec_int_isNeg : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 1) :=
  Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)

lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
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
    have hA : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
    have hB : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
    refine Primrec.ite (primrec_int_isNeg.comp Primrec.fst) ?_ ?_
    · refine Primrec.ite (primrec_int_isNeg.comp Primrec.snd)
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_add.comp hA hB))) ?_
      exact Primrec.ite (Primrec.nat_le.comp hA hB)
        (primrec_int_ofNat.comp (Primrec.nat_sub.comp hB hA))
        (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_sub.comp hA hB)))
    · refine Primrec.ite (primrec_int_isNeg.comp Primrec.snd) ?_
        (primrec_int_ofNat.comp (Primrec.nat_add.comp hA hB))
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
      simp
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

lemma pos_coprime_iff_forall (a b : ℕ) :
    (0 < b ∧ a.Coprime b) ↔
      0 < b ∧ ∀ d ∈ List.range (b + 1), ¬ (2 ≤ d ∧ a % d = 0 ∧ b % d = 0) := by
  constructor
  · rintro ⟨hb, hcop⟩
    refine ⟨hb, fun d _ ⟨hd2, hda, hdb⟩ => ?_⟩
    have hd_dvd : d ∣ Nat.gcd a b :=
      Nat.dvd_gcd (Nat.dvd_of_mod_eq_zero hda) (Nat.dvd_of_mod_eq_zero hdb)
    rw [hcop.gcd_eq_one] at hd_dvd
    have := Nat.le_of_dvd Nat.one_pos hd_dvd
    omega
  · rintro ⟨hb, hall⟩
    refine ⟨hb, ?_⟩
    rw [Nat.Coprime]
    by_contra hg1
    set g := Nat.gcd a b
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right a hb
    have hg_le : g ≤ b := Nat.le_of_dvd hb (Nat.gcd_dvd_right a b)
    have hg_mem : g ∈ List.range (b + 1) := List.mem_range.mpr (by omega)
    exact hall g hg_mem ⟨by omega, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩

lemma primrec_pos_coprime : PrimrecRel (fun a b : ℕ => 0 < b ∧ a.Coprime b) := by
  have hR : PrimrecRel (fun (d : ℕ) (p : ℕ × ℕ) => ¬ (2 ≤ d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) := by
    refine PrimrecPred.not ?_
    refine PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.fst) ?_
    refine PrimrecPred.and
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.snd) Primrec.fst)
        (Primrec.const 0))
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.snd) Primrec.fst)
        (Primrec.const 0))
  have hall : PrimrecPred (fun p : ℕ × ℕ =>
      ∀ d ∈ List.range (p.2 + 1), ¬ (2 ≤ d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) :=
    (PrimrecRel.forall_mem_list hR).comp
      (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      Primrec.id
  have hboth : PrimrecPred (fun p : ℕ × ℕ =>
      0 < p.2 ∧ ∀ d ∈ List.range (p.2 + 1), ¬ (2 ≤ d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) :=
    PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd) hall
  exact hboth.of_eq fun p => (pos_coprime_iff_forall p.1 p.2).symm

lemma rat_mem_range_raw_iff (n : ℕ) :
    n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) ↔
      0 < (Nat.unpair n).2 ∧ (((Nat.unpair n).1 + 1) / 2).Coprime (Nat.unpair n).2 := by
  constructor
  · rintro ⟨q, rfl⟩
    have hq_enc : @Encodable.encode ℚ Rat.instEncodable q = Nat.pair (Encodable.encode q.num) q.den :=
      rfl
    rw [hq_enc, Nat.unpair_pair]
    refine ⟨q.pos, ?_⟩
    rw [← int_natAbs_eq_encode q.num]
    exact q.reduced
  · rintro ⟨hd, hcop⟩
    let num : ℤ := Denumerable.ofNat ℤ (Nat.unpair n).1
    let den : ℕ := (Nat.unpair n).2
    have hnum_enc : Encodable.encode num = (Nat.unpair n).1 := Denumerable.encode_ofNat (α := ℤ) _
    have hcop' : num.natAbs.Coprime den := by
      rw [int_natAbs_eq_encode, hnum_enc]
      exact hcop
    refine ⟨⟨num, den, Nat.pos_iff_ne_zero.mp hd, hcop'⟩, ?_⟩
    change Nat.pair (Encodable.encode num) den = n
    rw [hnum_enc]
    exact Nat.pair_unpair n

lemma primrec_rat_range :
    PrimrecPred (fun n : ℕ => n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable)) := by
  have h : PrimrecPred (fun n : ℕ =>
      0 < (Nat.unpair n).2 ∧ (((Nat.unpair n).1 + 1) / 2).Coprime (Nat.unpair n).2) :=
    primrec_pos_coprime.comp
      (Primrec.nat_div.comp
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
        (Primrec.const 2))
      (Primrec.snd.comp Primrec.unpair)
  exact h.of_eq fun n => (rat_mem_range_raw_iff n).symm

def mkRatSafe (p : ℤ × ℕ) : ℚ :=
  if h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2 then
    ⟨p.1, p.2, Nat.pos_iff_ne_zero.mp h.1, h.2⟩
  else 0

lemma mkRatSafe_num {p : ℤ × ℕ} (h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :
    (mkRatSafe p).num = p.1 := by
  unfold mkRatSafe
  split_ifs
  rfl

lemma mkRatSafe_den {p : ℤ × ℕ} (h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :
    (mkRatSafe p).den = p.2 := by
  unfold mkRatSafe
  split_ifs
  rfl

lemma mkRatSafe_eq_div {p : ℤ × ℕ} (h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :
    mkRatSafe p = (p.1 : ℚ) / (p.2 : ℚ) := by
  have hq := (Rat.num_div_den (mkRatSafe p)).symm
  rw [mkRatSafe_num h, mkRatSafe_den h] at hq
  exact hq

lemma mkRatSafe_rat (q : ℚ) : mkRatSafe (q.num, q.den) = q := by
  have h : 0 < q.den ∧ q.num.natAbs.Coprime q.den := ⟨q.pos, q.reduced⟩
  unfold mkRatSafe
  split_ifs with h'
  · cases q
    rfl
  · exact absurd h h'

lemma rat_encode_eq_length_filter (q : ℚ) :
    @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable q =
      ((List.range (@Encodable.encode ℚ Rat.instEncodable q)).filter
        (fun n => @decide (n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable))
          (Classical.propDecidable _))).length := by
  let _ := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
  have hrfl : @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable q =
      (List.range (@Encodable.encode ℚ Rat.instEncodable q)).countP
        (fun n => @decide (n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable))
          (@Encodable.decidableRangeEncode ℚ Rat.instEncodable n)) := rfl
  rw [hrfl, List.countP_eq_length_filter]
  congr 1
  apply List.filter_congr
  intro n _
  by_cases hn : n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) <;> simp [hn]

lemma primrec_mkRatSafe : Primrec mkRatSafe := by
  classical
  refine Primrec.encode_iff.mp ?_
  have hraw : Primrec (fun p : ℤ × ℕ => @Encodable.encode ℚ Rat.instEncodable (mkRatSafe p)) := by
    have hcond : PrimrecPred (fun p : ℤ × ℕ => 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :=
      primrec_pos_coprime.comp (primrec_int_natAbs.comp Primrec.fst) Primrec.snd
    have hite : Primrec (fun p : ℤ × ℕ =>
        if 0 < p.2 ∧ p.1.natAbs.Coprime p.2 then
          Nat.pair (Encodable.encode p.1) p.2
        else
          @Encodable.encode ℚ Rat.instEncodable 0) :=
      Primrec.ite hcond
        (Primrec₂.natPair.comp (Primrec.encode.comp Primrec.fst) Primrec.snd)
        (Primrec.const _)
    refine hite.of_eq fun p => ?_
    unfold mkRatSafe
    split_ifs <;> rfl
  have hlen : Primrec (fun m : ℕ =>
      ((List.range m).filter
        (fun n => decide (n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable)))).length) :=
    Primrec.list_length.comp ((Primrec.listFilter primrec_rat_range).comp Primrec.list_range)
  exact (hlen.comp hraw).of_eq fun p => (rat_encode_eq_length_filter (mkRatSafe p)).symm

end PrimrecRat

section ComputableHelpers
open Computable
noncomputable section

variable {U V R : Type} [Primcodable U] [Primcodable V] [Primcodable R]

lemma search [Inhabited V] {test : U → V → Bool} (ht : Computable₂ test) :
    ∃ s : U →. V, Partrec s ∧ ∀ u, (∃ v, test u v) → ∃ v ∈ s u, test u v := by
  let d := fun n => (Encodable.decode (α := V) n).getD default
  have cd : Computable d := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  have ct : Computable₂ (fun u n => test u (d n)) := (ht.comp fst (cd.comp snd)).to₂
  refine ⟨fun u => (Nat.rfind (fun n => test u (d n))).map d,
    (Partrec.rfind ct.partrec₂).map (cd.comp snd).to₂, ?_⟩
  rintro u ⟨v, hv⟩
  have h : test u (d (Encodable.encode v)) = true := by simp [d, hv]
  obtain ⟨n, hn, _⟩ := Nat.rfind_min' (p := fun n => test u (d n)) (m := Encodable.encode v) h
  exact ⟨d n, Part.mem_map d hn, (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm⟩

lemma foldC [Inhabited V] {l : U → List V} {z : U → R} {b : U → V × R → R}
    (cl : Computable l) (cz : Computable z) (cb : Computable₂ b) :
    Computable (fun u => (l u).foldr (fun v r => b u (v, r)) (z u)) := by
  let a := fun u => (l u).reverse
  have ca : Computable a := list_reverse.comp cl
  let step := fun u (t : ℕ × R) => b u ((a u).getD t.1 default, t.2)
  have cs : Computable₂ step := (cb.comp fst
    (((Primrec.list_getD default).to_comp.comp (ca.comp fst) (fst.comp snd)).pair
      (snd.comp snd))).to₂
  apply (Computable.nat_rec (list_length.comp ca) cz cs).of_eq
  intro u
  have aux (i : ℕ) (hi : i ≤ (a u).length) :
      Nat.rec (motive := fun _ => R) (z u) (fun n w => step u (n, w)) i =
      ((a u).take i).foldl (fun r v => b u (v, r)) (z u) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i < (a u).length := hi
      have hd : (a u).getD i default = (a u)[i] := by
        simp [List.getD_eq_getElem?_getD, lt]
      rw [List.take_succ_eq_append_getElem lt, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih (le_of_lt lt), step, hd]
  rw [aux _ le_rfl, List.take_length, List.foldr_eq_foldl_reverse]

lemma mapC [Inhabited V] {l : U → List V} {g : U → V → R}
    (cl : Computable l) (cg : Computable₂ g) : Computable (fun u => (l u).map (g u)) := by
  have c : Computable₂ (fun u (p : V × List R) => g u p.1 :: p.2) :=
    (list_cons.comp (cg.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  apply (foldC cl (const []) c).of_eq
  intro u
  induction l u <;> simp [*]

abbrev Raw := ℤ × ℕ
def good (v : Raw) := 0 < v.2 ∧ v.1.natAbs.Coprime v.2
def mulOK (a b c : Raw) :=
  good a ∧ good b ∧ good c ∧
  a.1 * b.1 * (c.2 : ℤ) = c.1 * (a.2 : ℤ) * (b.2 : ℤ)
def addOK (a b c : Raw) :=
  good a ∧ good b ∧ good c ∧
  (a.1 * (b.2 : ℤ) + b.1 * (a.2 : ℤ)) * (c.2 : ℤ) = c.1 * (a.2 : ℤ) * (b.2 : ℤ)

lemma mulOK_iff (a b c : Raw) (ha : good a) (hb : good b) (hc : good c) :
    mulOK a b c ↔ mkRatSafe a * mkRatSafe b = mkRatSafe c := by
  simp only [mulOK, ha, hb, hc, true_and, mkRatSafe_eq_div ha, mkRatSafe_eq_div hb,
    mkRatSafe_eq_div hc]
  have aa : (a.2 : ℚ) ≠ 0 := by exact_mod_cast ha.1.ne'
  have bb : (b.2 : ℚ) ≠ 0 := by exact_mod_cast hb.1.ne'
  have cc : (c.2 : ℚ) ≠ 0 := by exact_mod_cast hc.1.ne'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero aa bb) cc, ← mul_assoc (c.1 : ℚ)]
  norm_cast

lemma addOK_iff (a b c : Raw) (ha : good a) (hb : good b) (hc : good c) :
    addOK a b c ↔ mkRatSafe a + mkRatSafe b = mkRatSafe c := by
  simp only [addOK, ha, hb, hc, true_and, mkRatSafe_eq_div ha, mkRatSafe_eq_div hb,
    mkRatSafe_eq_div hc]
  have aa : (a.2 : ℚ) ≠ 0 := by exact_mod_cast ha.1.ne'
  have bb : (b.2 : ℚ) ≠ 0 := by exact_mod_cast hb.1.ne'
  have cc : (c.2 : ℚ) ≠ 0 := by exact_mod_cast hc.1.ne'
  rw [div_add_div _ _ aa bb, div_eq_div_iff (mul_ne_zero aa bb) cc, ← mul_assoc (c.1 : ℚ)]
  norm_cast
  rw [mul_comm (a.2 : ℤ) b.1]

abbrev Triple := Raw × Raw × Raw
def prodTest (x : ℚ × ℚ) (p : Triple) :=
  mkRatSafe p.1 = x.1 ∧ mkRatSafe p.2.1 = x.2 ∧ mulOK p.1 p.2.1 p.2.2
def addTest (x : ℚ × ℚ) (p : Triple) :=
  mkRatSafe p.1 = x.1 ∧ mkRatSafe p.2.1 = x.2 ∧ addOK p.1 p.2.1 p.2.2

lemma prodP : PrimrecRel prodTest := by
  have cg : PrimrecPred good :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp .fst) .snd
  have fstP : Primrec (fun p : (ℚ × ℚ) × Triple => p.2.1) := Primrec.fst.comp .snd
  have midP : Primrec (fun p : (ℚ × ℚ) × Triple => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have lstP : Primrec (fun p : (ℚ × ℚ) × Triple => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have num : Primrec (fun p : Raw => p.1) := .fst
  have den : Primrec (fun p : Raw => (p.2 : ℤ)) := primrec_int_ofNat.comp .snd
  exact (Primrec.eq.comp (primrec_mkRatSafe.comp fstP) (Primrec.fst.comp .fst)).and
    ((Primrec.eq.comp (primrec_mkRatSafe.comp midP) (Primrec.snd.comp .fst)).and
    ((cg.comp fstP).and ((cg.comp midP).and ((cg.comp lstP).and
    (Primrec.eq.comp
      (primrec_int_mul.comp (primrec_int_mul.comp (num.comp fstP) (num.comp midP)) (den.comp lstP))
      (primrec_int_mul.comp (primrec_int_mul.comp (num.comp lstP) (den.comp fstP)) (den.comp midP)))))))

lemma addP : PrimrecRel addTest := by
  have cg : PrimrecPred good :=
    primrec_pos_coprime.comp (primrec_int_natAbs.comp .fst) .snd
  have fstP : Primrec (fun p : (ℚ × ℚ) × Triple => p.2.1) := Primrec.fst.comp .snd
  have midP : Primrec (fun p : (ℚ × ℚ) × Triple => p.2.2.1) := Primrec.fst.comp (Primrec.snd.comp .snd)
  have lstP : Primrec (fun p : (ℚ × ℚ) × Triple => p.2.2.2) := Primrec.snd.comp (Primrec.snd.comp .snd)
  have num : Primrec (fun p : Raw => p.1) := .fst
  have den : Primrec (fun p : Raw => (p.2 : ℤ)) := primrec_int_ofNat.comp .snd
  exact (Primrec.eq.comp (primrec_mkRatSafe.comp fstP) (Primrec.fst.comp .fst)).and
    ((Primrec.eq.comp (primrec_mkRatSafe.comp midP) (Primrec.snd.comp .fst)).and
    ((cg.comp fstP).and ((cg.comp midP).and ((cg.comp lstP).and
    (Primrec.eq.comp
      (primrec_int_mul.comp
        (primrec_int_add.comp
          (primrec_int_mul.comp (num.comp fstP) (den.comp midP))
          (primrec_int_mul.comp (num.comp midP) (den.comp fstP)))
        (den.comp lstP))
      (primrec_int_mul.comp (primrec_int_mul.comp (num.comp lstP) (den.comp fstP)) (den.comp midP)))))))

lemma qmul : Computable₂ ((· * ·) : ℚ → ℚ → ℚ) := by
  classical
  obtain ⟨s, cs, hs⟩ := search prodP.decide.to_comp
  have c : Computable (fun p : Triple => mkRatSafe p.2.2) :=
    (primrec_mkRatSafe.comp (Primrec.snd.comp Primrec.snd)).to_comp
  refine (cs.map (c.comp snd).to₂).of_eq_tot ?_
  rintro ⟨x, y⟩
  let r := fun q : ℚ => (q.num, q.den)
  have gr (q : ℚ) : good (r q) := ⟨q.pos, q.reduced⟩
  have h : prodTest (x, y) (r x, r y, r (x * y)) :=
    ⟨mkRatSafe_rat x, mkRatSafe_rat y,
      (mulOK_iff _ _ _ (gr x) (gr y) (gr (x * y))).mpr (by simp [r, mkRatSafe_rat])⟩
  obtain ⟨⟨a, b, d⟩, hm, hp⟩ := hs (x, y) ⟨_, decide_eq_true h⟩
  obtain ⟨e, f, hg⟩ := of_decide_eq_true hp
  have he := (mulOK_iff a b d hg.1 hg.2.1 hg.2.2.1).mp hg
  rw [e, f] at he
  change x * y ∈ (s (x, y)).map (fun t => mkRatSafe t.2.2)
  rw [he]
  exact Part.mem_map _ hm

lemma qadd : Computable₂ ((· + ·) : ℚ → ℚ → ℚ) := by
  classical
  obtain ⟨s, cs, hs⟩ := search addP.decide.to_comp
  have c : Computable (fun p : Triple => mkRatSafe p.2.2) :=
    (primrec_mkRatSafe.comp (Primrec.snd.comp Primrec.snd)).to_comp
  refine (cs.map (c.comp snd).to₂).of_eq_tot ?_
  rintro ⟨x, y⟩
  let r := fun q : ℚ => (q.num, q.den)
  have gr (q : ℚ) : good (r q) := ⟨q.pos, q.reduced⟩
  have h : addTest (x, y) (r x, r y, r (x + y)) :=
    ⟨mkRatSafe_rat x, mkRatSafe_rat y,
      (addOK_iff _ _ _ (gr x) (gr y) (gr (x + y))).mpr (by simp [r, mkRatSafe_rat])⟩
  obtain ⟨⟨a, b, d⟩, hm, hp⟩ := hs (x, y) ⟨_, decide_eq_true h⟩
  obtain ⟨e, f, hg⟩ := of_decide_eq_true hp
  have he := (addOK_iff a b d hg.1 hg.2.1 hg.2.2.1).mp hg
  rw [e, f] at he
  change x + y ∈ (s (x, y)).map (fun t => mkRatSafe t.2.2)
  rw [he]
  exact Part.mem_map _ hm

end
end ComputableHelpers

section Canonical
open Computable Polynomial
noncomputable section

abbrev A := List ℚ

def pol (v : A) : Polynomial ℚ :=
  (v.zipIdx.map (fun t => C t.1 * X ^ t.2 : ℚ × ℕ → Polynomial ℚ)).sum

lemma pol_cons (q : ℚ) (v : A) : pol (q :: v) = C q + pol v * X := by
  unfold pol
  rw [List.zipIdx_cons', List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_right]
  simp [Function.comp_def, pow_succ, mul_assoc]

lemma pol_coeff (v : A) : ∀ i : ℕ, (pol v).coeff i = v.getD i 0 := by
  induction v with
  | nil => intro i; simp [pol]
  | cons q v ih =>
    intro i
    rw [pol_cons]
    cases i with
    | zero => simp
    | succ i => simp [ih]

lemma pol_scale (q : ℚ) (v : A) : pol (v.map (q * ·)) = C q * pol v := by
  induction v with
  | nil => simp [pol]
  | cons c v ih =>
    rw [List.map_cons, pol_cons, pol_cons, ih, map_mul]
    ring

lemma scaleVecC : Computable₂ (fun (q : ℚ) (v : A) => v.map (q * ·)) :=
  (mapC snd (qmul.comp (fst.comp fst) snd).to₂).to₂

abbrev P := List (A × ℕ × ℕ)

def addA (u v : A) : A :=
  (List.range (max u.length v.length)).map (fun i => u.getD i 0 + v.getD i 0)

lemma addA_getD (u v : A) (i : ℕ) :
    (addA u v).getD i 0 = if i < max u.length v.length then u.getD i 0 + v.getD i 0 else 0 := by
  unfold addA
  split_ifs with hi
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hge : (List.range (max u.length v.length)).length ≤ i := by
      simpa using Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

lemma pol_addA (u v : A) : pol (addA u v) = pol u + pol v := by
  ext i
  rw [Polynomial.coeff_add, pol_coeff, pol_coeff, pol_coeff, addA_getD]
  split_ifs with hi
  · rfl
  · have h1 : u.length ≤ i := le_trans (le_max_left _ _) (Nat.le_of_not_lt hi)
    have h2 : v.length ≤ i := le_trans (le_max_right _ _) (Nat.le_of_not_lt hi)
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h1, List.getElem?_eq_none h2]

def mulA (u v : A) : A :=
  u.foldr (fun c r => addA (v.map (c * ·)) (0 :: r)) []

lemma pol_mulA (u v : A) : pol (mulA u v) = pol u * pol v := by
  induction u with
  | nil => simp [mulA, pol]
  | cons c u ih =>
    unfold mulA
    rw [List.foldr_cons]
    change pol (addA (v.map (c * ·)) (0 :: mulA u v)) = pol (c :: u) * pol v
    rw [pol_addA, pol_scale, pol_cons, pol_cons, ih]
    simp only [map_zero, zero_add]
    ring

lemma addAC : Computable₂ addA := by
  have hmax : Primrec (fun p : A × A => max p.1.length p.2.length) := by
    have h1 := Primrec.list_length.comp (Primrec.fst (α := A) (β := A))
    have h2 := Primrec.list_length.comp (Primrec.snd (α := A) (β := A))
    exact (Primrec.ite (Primrec.nat_le.comp h1 h2) h2 h1).of_eq fun p => by
      simp [max_def]
  have hget1 : Computable₂ (fun (p : A × A) (i : ℕ) => p.1.getD i 0) :=
    ((Primrec.list_getD 0).to_comp.comp (fst.comp fst) snd).to₂
  have hget2 : Computable₂ (fun (p : A × A) (i : ℕ) => p.2.getD i 0) :=
    ((Primrec.list_getD 0).to_comp.comp (snd.comp fst) snd).to₂
  exact (mapC (Primrec.list_range.to_comp.comp hmax.to_comp)
    (qadd.comp hget1 hget2).to₂).to₂

lemma mulAC : Computable₂ mulA := by
  have ch : Computable₂ (fun (uv : A × A) (cr : ℚ × A) =>
      addA (uv.2.map (cr.1 * ·)) (0 :: cr.2)) :=
    (addAC.comp
      (scaleVecC.comp (fst.comp snd) (snd.comp fst))
      (list_cons.comp (const (0 : ℚ)) (snd.comp snd))).to₂
  exact (foldC fst (const []) ch).to₂

end
end Canonical

end ShiftArithmetic
noncomputable section
namespace SShift
open ShiftArithmetic Polynomial
abbrev Ch := P × P × List P
def scale (v : A) (p : P) : P := p.map fun t => (mulA v t.1, t.2)
def shift (x : Ch × List A × ℕ) : Ch :=
  (x.1.1, (List.replicate x.2.2 x.1.2.1).flatten,
  (x.1.2.2.zip x.2.1).map fun t => t.1 ++ scale [-1] (scale t.2 x.1.2.1))
variable {K : Type} [Field K] [Algebra ℚ K]
def V (a : K) (v : A) := aeval a (pol v)
def E (a : K) (u : K × K) (p : P) : K :=
  (p.map fun t => V a t.1 * u.1^t.2.1 * u.2^t.2.2).sum
lemma sc (a : K) (u : K × K) (v : A) (p : P) :
    E a u (scale v p) = V a v * E a u p := by
  induction p with
  | nil => simp [E, scale]
  | cons t p ih =>
    simp only [E, scale, List.map_cons, List.sum_cons, mul_add] at ih ⊢
    rw [ih]
    simp only [V, pol_mulA, map_mul, mul_assoc]
lemma rep (a : K) (u : K × K) (p : P) (m : ℕ) :
    E a u (List.replicate m p).flatten = (m : K) * E a u p := by
  induction m with
  | zero => simp [E]
  | succ m ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.cast_succ, add_mul, one_mul, ← ih]
    simp [E, add_comm]
def tr (m : ℕ) (x v : List K) := (x.zip v).map fun t => (t.1-t.2)/(m : K)
lemma tr_inj (m : ℕ) (hm : (m : K) ≠ 0) (v x y : List K)
    (hx : x.length = v.length) (hy : y.length = v.length)
    (he : tr m x v = tr m y v) : x = y := by
  induction v generalizing x y with
  | nil => simp_all
  | cons t v ih =>
    cases x with
    | nil => simp at hx
    | cons b x =>
      cases y with
      | nil => simp at hy
      | cons c y =>
        change (b-t)/(m : K) :: tr m x v = (c-t)/(m : K) :: tr m y v at he
        obtain ⟨h,h'⟩ := List.cons.inj he
        exact congrArg₂ List.cons (sub_left_inj.mp ((div_left_inj₀ hm).mp h)) (ih x y (by simpa using hx) (by simpa using hy) h')
lemma point (a : K) (u : K × K) (q : P) (m : ℕ) (hq : E a u q ≠ 0)
    (w : List P) (v : List A) :
    (((w.zip v).map fun t => t.1 ++ scale [-1] (scale t.2 q)).map fun p =>
      E a u p / E a u (List.replicate m q).flatten) =
      tr m (w.map fun p => E a u p / E a u q) (v.map (V a)) := by
  have neg : V a [-1] = -1 := by simp [V, pol]
  induction w generalizing v with
  | nil => simp [tr]
  | cons p w ih =>
    cases v with
    | nil => simp [tr]
    | cons b v =>
      simp only [List.zip_cons_cons, List.map_cons, tr, List.cons.injEq] at *
      refine ⟨?_, ih v⟩
      have add (x y : P) : E a u (x ++ y) = E a u x + E a u y := by simp [E]
      rw [add, sc, sc, neg, rep, neg_one_mul, div_mul_eq_div_div_swap, add_div, neg_div, mul_div_cancel_right₀ _ hq, sub_eq_add_neg]




open Computable
lemma scaleC : Computable₂ scale :=
  mapC snd ((mulAC.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂

lemma shiftZipC : Computable₂ (fun (gs : List P) (vs : List A) => gs.zip vs) := by
  have hmin : Primrec (fun p : List P × List A => min p.1.length p.2.length) := by
    have h1 := Primrec.list_length.comp (Primrec.fst (α := List P) (β := List A))
    have h2 := Primrec.list_length.comp (Primrec.snd (α := List P) (β := List A))
    exact (Primrec.ite (Primrec.nat_le.comp h1 h2) h1 h2).of_eq fun p => by
      simp [min_def]
  have hbody : Computable₂ (fun (p : List P × List A) (i : ℕ) =>
      (p.1.getD i [], p.2.getD i [])) :=
    (((Primrec.list_getD []).to_comp.comp (fst.comp fst) snd).pair
      ((Primrec.list_getD []).to_comp.comp (snd.comp fst) snd)).to₂
  have hz : Computable (fun p : List P × List A => p.1.zip p.2) := by
    apply (mapC (Primrec.list_range.to_comp.comp hmin.to_comp) hbody).of_eq
    intro p
    apply List.ext_getElem (by simp)
    intro i _ hi
    rw [List.getElem_map, List.getElem_range, List.getElem_zip]
    exact Prod.ext (List.getD_eq_getElem _ _ (List.lt_length_left_of_zip hi))
      (List.getD_eq_getElem _ _ (List.lt_length_right_of_zip hi))
  exact hz.to₂

lemma shiftC : Computable shift := by
  let S := Ch × List A × ℕ
  have cp : Computable (fun x : S => x.1.2.1) := fst.comp (snd.comp fst)
  have cr : Computable (fun x : S => List.replicate x.2.2 x.1.2.1) := by
    have ct : Computable₂ (fun (x : S) (_ : ℕ) => x.1.2.1) := (cp.comp fst).to₂
    apply (mapC (Primrec.list_range.to_comp.comp (snd.comp snd)) ct).of_eq
    intro x
    rw [List.map_const', List.length_range]
  have cz : Computable (fun x : S => x.1.2.2.zip x.2.1) :=
    shiftZipC.comp (snd.comp (snd.comp fst)) (fst.comp snd)
  have cb : Computable₂ (fun (x : S) (t : P × A) =>
      t.1 ++ scale [-1] (scale t.2 x.1.2.1)) :=
    (list_append.comp (fst.comp snd)
      (scaleC.comp (const [-1]) (scaleC.comp (snd.comp snd) (cp.comp fst)))).to₂
  exact (fst.comp fst).pair ((Primrec.list_flatten.to_comp.comp cr).pair (mapC cz cb))


end SShift
open SShift


theorem Conjectures.CenterManuscripts.SubringUniversalShift : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let val := fun {K : Type} [Field K] [Algebra ℚ K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [Algebra ℚ K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let C := P × P × List P; let ev := fun {K : Type} [Field K] [Algebra ℚ K] (a : K) (u : K × K) (p : P) => (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum; let U := fun {K : Type} [Field K] [Algebra ℚ K] (a : K) (c : C) => Z a c.1 \ Z a c.2.1; let φ := fun {K : Type} [Field K] [Algebra ℚ K] (a : K) (c : C) (u : K × K) => c.2.2.map (fun g => ev a u g / ev a u c.2.1); let good := fun {K : Type} [Field K] [Algebra ℚ K] (a : K) (c : C) => (Z a c.1 ∩ Z a c.2.1).Finite ∧ Set.InjOn (φ a c) (U a c); ∃ f : C × List A × ℕ → C, Computable f ∧ ∀ (c : C) (v : List A) (m : ℕ), v.length = c.2.2.length → 0 < m → let d := f (c,v,m); d.1 = c.1 ∧ ∀ (K : Type) [Field K] [Algebra ℚ K] (a : K), Z a d.2.1 = Z a c.2.1 ∧ U a d = U a c ∧ (good a c → good a d) ∧ ∀ u ∈ U a c, φ a d u = ((φ a c u).zip (v.map (val a))).map (fun t => (t.1-t.2)/(m : K))) := by
  classical
  intro A P pol val Z C ev U φ good
  refine ⟨shift, shiftC, ?_⟩
  intro c v m hv hm d
  refine ⟨rfl, ?_⟩
  intro K _ _ a
  letI : CharZero K := charZero_of_injective_algebraMap (algebraMap ℚ K).injective
  have m0 : (m : K) ≠ 0 := by exact_mod_cast hm.ne'
  have hZ : Z a d.2.1 = Z a c.2.1 := by
    ext u
    change E a u (List.replicate m c.2.1).flatten = 0 ↔ E a u c.2.1 = 0
    rw [rep, mul_eq_zero, or_iff_right m0]
  have hU : U a d = U a c := by
    unfold U
    rw [hZ]
    rfl
  have hφ (u : K × K) (hu : u ∈ U a c) :
      φ a d u = tr m (φ a c u) (v.map (val a)) :=
    point a u c.2.1 m hu.2 c.2.2 v
  refine ⟨hZ,hU,?_,hφ⟩
  rintro ⟨hf,hi⟩
  unfold good
  rw [hZ,hU]
  refine ⟨hf,?_⟩
  intro x hx y hy he
  rw [hφ x hx, hφ y hy] at he
  exact hi hx hy (tr_inj m m0 _ _ _ (by simp [φ,hv]) (by simp [φ,hv]) he)


