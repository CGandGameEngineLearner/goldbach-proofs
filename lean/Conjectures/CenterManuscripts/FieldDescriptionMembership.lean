import Mathlib

namespace FieldSysCommon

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

lemma pol_degree_lt (v : A) : (pol v).degree < v.length := by
  rw [Polynomial.degree_lt_iff_coeff_zero]
  intro m hm
  rw [pol_coeff]
  simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hm]

lemma eq_of_pol_eq_of_length_eq {u v : A} (hlen : u.length = v.length) (hpol : pol u = pol v) :
    u = v := by
  refine List.ext_getElem hlen fun i hi1 hi2 => ?_
  have h1 : u.getD i 0 = u[i] := by simp [List.getD_eq_getElem?_getD, hi1]
  have h2 : v.getD i 0 = v[i] := by simp [List.getD_eq_getElem?_getD, hi2]
  rw [← h1, ← h2, ← pol_coeff, ← pol_coeff, hpol]

def dropZeros (v : A) : A :=
  v.foldr (fun q r => if q = 0 ∧ r = [] then [] else q :: r) []

lemma pol_dropZeros (v : A) : pol (dropZeros v) = pol v := by
  induction v with
  | nil => rfl
  | cons q v ih =>
    unfold dropZeros
    rw [List.foldr_cons]
    change pol (if q = 0 ∧ dropZeros v = [] then [] else q :: dropZeros v) = pol (q :: v)
    split_ifs with h
    · rcases h with ⟨rfl, hnil⟩
      rw [pol_cons, ← ih, hnil]
      simp [pol]
    · rw [pol_cons, pol_cons, ih]

lemma dropZeros_last_ne_zero (v : A) :
    dropZeros v = [] ∨ (dropZeros v).getD ((dropZeros v).length - 1) 0 ≠ 0 := by
  induction v with
  | nil => exact Or.inl rfl
  | cons q v ih =>
    have heq : dropZeros (q :: v) = if q = 0 ∧ dropZeros v = [] then [] else q :: dropZeros v := rfl
    rw [heq]
    split_ifs with h
    · exact Or.inl rfl
    · right
      rcases ih with hnil | hlast
      · have hq : q ≠ 0 := fun hq0 => h ⟨hq0, hnil⟩
        simp [hnil, hq]
      · have hne : dropZeros v ≠ [] := by
          intro hnil
          simp [hnil] at hlast
        have hpos : 0 < (dropZeros v).length := List.length_pos_iff.mpr hne
        have hlen : (q :: dropZeros v).length - 1 = (dropZeros v).length - 1 + 1 := by
          simp only [List.length_cons]
          omega
        rw [hlen]
        simpa using hlast

lemma dropZeros_length {l : A} (hne : pol l ≠ 0) :
    (dropZeros l).length = (pol l).natDegree + 1 := by
  have hpol : pol (dropZeros l) = pol l := pol_dropZeros l
  have hne' : dropZeros l ≠ [] := by
    intro hnil
    apply hne
    rw [← hpol, hnil]
    simp [pol]
  have hpos : 0 < (dropZeros l).length := List.length_pos_iff.mpr hne'
  have hlast : (dropZeros l).getD ((dropZeros l).length - 1) 0 ≠ 0 :=
    (dropZeros_last_ne_zero l).resolve_left hne'
  have hle1 : (pol l).natDegree ≤ (dropZeros l).length - 1 := by
    have hlt : (pol l).degree < (dropZeros l).length := by
      rw [← hpol]
      exact pol_degree_lt (dropZeros l)
    rw [Polynomial.degree_eq_natDegree hne] at hlt
    have hlt' : (pol l).natDegree < (dropZeros l).length := WithBot.coe_lt_coe.mp hlt
    omega
  have hle2 : (dropZeros l).length - 1 ≤ (pol l).natDegree := by
    rw [← hpol]
    exact Polynomial.le_natDegree_of_ne_zero (by rw [pol_coeff]; exact hlast)
  omega

def takePad (d : ℕ) (v : A) : A :=
  (List.range d).map (fun i => v.getD i 0)

@[simp] lemma takePad_length (d : ℕ) (v : A) : (takePad d v).length = d := by
  simp [takePad]

lemma takePad_getD (d : ℕ) (v : A) (i : ℕ) :
    (takePad d v).getD i 0 = if i < d then v.getD i 0 else 0 := by
  unfold takePad
  split_ifs with hi
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hge : (List.range d).length ≤ i := by simpa using Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

def vecAdd (u v : A) : A :=
  (List.range (min u.length v.length)).map (fun i => u.getD i 0 + v.getD i 0)

@[simp] lemma vecAdd_length (u v : A) : (vecAdd u v).length = min u.length v.length := by
  simp [vecAdd]

lemma vecAdd_getD (u v : A) (i : ℕ) :
    (vecAdd u v).getD i 0 = if i < min u.length v.length then u.getD i 0 + v.getD i 0 else 0 := by
  unfold vecAdd
  split_ifs with hi
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hge : (List.range (min u.length v.length)).length ≤ i := by simpa using Nat.le_of_not_lt hi
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

lemma pol_vecAdd {u v : A} (h : u.length = v.length) :
    pol (vecAdd u v) = pol u + pol v := by
  ext i
  rw [Polynomial.coeff_add, pol_coeff, pol_coeff, pol_coeff, vecAdd_getD, h, min_self]
  split_ifs with hi
  · rfl
  · have hge : v.length ≤ i := Nat.le_of_not_lt hi
    have hge' : u.length ≤ i := by omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, List.getElem?_eq_none hge']

lemma pol_scale (q : ℚ) (v : A) : pol (v.map (q * ·)) = C q * pol v := by
  induction v with
  | nil => simp [pol]
  | cons c v ih =>
    rw [List.map_cons, pol_cons, pol_cons, ih, map_mul]
    ring

def stepRed (d : ℕ) (m : A) (c : ℚ) (r : A) : A :=
  vecAdd (takePad d (c :: r)) (m.map ((c :: r).getD d 0 * ·))

def canon (inp : A × A) : A :=
  let l' := dropZeros inp.1
  let d := l'.length - 1
  let m := (takePad d l').map ((-1 : ℚ) * ·)
  inp.2.foldr (stepRed d m) (takePad d [])

lemma dropZerosC : Computable dropZeros := by
  have hcond : PrimrecPred (fun p : A × (ℚ × A) => p.2.1 = 0 ∧ p.2.2 = []) :=
    (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 0)).and
      (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const []))
  have hbody : Primrec (fun p : A × (ℚ × A) =>
      if p.2.1 = 0 ∧ p.2.2 = [] then ([] : A) else p.2.1 :: p.2.2) :=
    Primrec.ite hcond (Primrec.const [])
      (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
  exact foldC Computable.id (const []) hbody.to_comp.to₂

lemma takePadC : Computable₂ takePad :=
  (mapC (Primrec.list_range.to_comp.comp fst)
    ((Primrec.list_getD 0).to_comp.comp (snd.comp fst) snd).to₂).to₂

lemma vecAddC : Computable₂ vecAdd := by
  have hmin : Primrec (fun p : A × A => min p.1.length p.2.length) := by
    have h1 := Primrec.list_length.comp (Primrec.fst (α := A) (β := A))
    have h2 := Primrec.list_length.comp (Primrec.snd (α := A) (β := A))
    exact (Primrec.ite (Primrec.nat_le.comp h1 h2) h1 h2).of_eq fun p => by
      simp [min_def]
  have hget1 : Computable₂ (fun (p : A × A) (i : ℕ) => p.1.getD i 0) :=
    ((Primrec.list_getD 0).to_comp.comp (fst.comp fst) snd).to₂
  have hget2 : Computable₂ (fun (p : A × A) (i : ℕ) => p.2.getD i 0) :=
    ((Primrec.list_getD 0).to_comp.comp (snd.comp fst) snd).to₂
  exact (mapC (Primrec.list_range.to_comp.comp hmin.to_comp)
    (qadd.comp hget1 hget2).to₂).to₂

lemma scaleVecC : Computable₂ (fun (q : ℚ) (v : A) => v.map (q * ·)) :=
  (mapC snd (qmul.comp (fst.comp fst) snd).to₂).to₂

lemma stepRedC : Computable₂ (fun (dm : ℕ × A) (p : ℚ × A) => stepRed dm.1 dm.2 p.1 p.2) := by
  have hcr : Computable (fun q : (ℕ × A) × (ℚ × A) => q.2.1 :: q.2.2) :=
    list_cons.comp (fst.comp snd) (snd.comp snd)
  have htop : Computable (fun q : (ℕ × A) × (ℚ × A) => (q.2.1 :: q.2.2).getD q.1.1 0) :=
    (Primrec.list_getD 0).to_comp.comp hcr (fst.comp fst)
  exact (vecAddC.comp
    (takePadC.comp (fst.comp fst) hcr)
    (scaleVecC.comp htop (snd.comp fst))).to₂

lemma canonC : Computable canon := by
  have hl' : Computable (fun inp : A × A => dropZeros inp.1) := dropZerosC.comp fst
  have hd : Computable (fun inp : A × A => (dropZeros inp.1).length - 1) :=
    Primrec.nat_sub.to_comp.comp (list_length.comp hl') (const 1)
  have hm : Computable (fun inp : A × A =>
      (takePad ((dropZeros inp.1).length - 1) (dropZeros inp.1)).map ((-1 : ℚ) * ·)) :=
    scaleVecC.comp (const (-1)) (takePadC.comp hd hl')
  have hdm : Computable (fun inp : A × A =>
      ((dropZeros inp.1).length - 1,
       (takePad ((dropZeros inp.1).length - 1) (dropZeros inp.1)).map ((-1 : ℚ) * ·))) :=
    hd.pair hm
  have hzero : Computable (fun inp : A × A => takePad ((dropZeros inp.1).length - 1) []) :=
    takePadC.comp hd (const [])
  have hstep : Computable₂ (fun (inp : A × A) (p : ℚ × A) =>
      stepRed ((dropZeros inp.1).length - 1)
        ((takePad ((dropZeros inp.1).length - 1) (dropZeros inp.1)).map ((-1 : ℚ) * ·))
        p.1 p.2) :=
    (stepRedC.comp (hdm.comp fst) snd).to₂
  exact (foldC snd hzero hstep).of_eq fun _ => rfl

variable {K : Type} [Field K] [NumberField K] (a : K)

def val (v : A) : K := aeval a (pol v)

lemma val_cons (q : ℚ) (v : A) :
    val a (q :: v) = algebraMap ℚ K q + val a v * a := by
  simp [val, pol_cons]

lemma pol_split_top {d : ℕ} {v : A} (hlen : v.length = d + 1) :
    pol v = pol (takePad d v) + C (v.getD d 0) * X ^ d := by
  ext i
  rw [Polynomial.coeff_add, pol_coeff, pol_coeff, takePad_getD, Polynomial.coeff_C_mul_X_pow]
  by_cases hi : i < d
  · have hne : i ≠ d := Nat.ne_of_lt hi
    simp [hi, hne]
  · by_cases heq : i = d
    · subst heq
      simp
    · have hgt : d + 1 ≤ i := by omega
      have hge : v.length ≤ i := by omega
      simp [hi, heq, List.getD_eq_getElem?_getD, List.getElem?_eq_none hge]

lemma canon_spec {l : A} (hmin : minpoly ℚ a = pol l) (x : A) :
    val a (canon (l, x)) = val a x ∧ (canon (l, x)).length = (pol l).natDegree := by
  have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
  have hmonic : (pol l).Monic := hmin ▸ minpoly.monic hint
  have hne : pol l ≠ 0 := hmonic.ne_zero
  set l' := dropZeros l
  set d := l'.length - 1
  set m := (takePad d l').map ((-1 : ℚ) * ·)
  have hl'len : l'.length = (pol l).natDegree + 1 := dropZeros_length hne
  have hd_eq : d = (pol l).natDegree := by omega
  have hpol_l' : pol l' = pol l := pol_dropZeros l
  have hl'top : l'.getD d 0 = 1 := by
    rw [← pol_coeff, hpol_l', hd_eq]
    exact hmonic.leadingCoeff
  have hm_len : m.length = d := by simp [m]
  have hpol_m : pol m = X ^ d - pol l := by
    have hsplit := pol_split_top (d := d) (v := l') (by omega)
    rw [hpol_l', hl'top, map_one, one_mul] at hsplit
    rw [show m = (takePad d l').map ((-1 : ℚ) * ·) from rfl, pol_scale, map_neg, map_one]
    linear_combination hsplit
  have hval_l : val a l = 0 := by
    simp [val, ← hmin]
  have hval_m : val a m = a ^ d := by
    simp [val, hpol_m, ← hmin]
  have haux : ∀ y : A,
      val a (y.foldr (stepRed d m) (takePad d [])) = val a y ∧
      (y.foldr (stepRed d m) (takePad d [])).length = d := by
    intro y
    induction y with
    | nil =>
      refine ⟨?_, by simp⟩
      have hpol0 : pol (takePad d []) = 0 := by
        ext i
        rw [pol_coeff, takePad_getD]
        simp
      simp only [List.foldr_nil, val, hpol0, map_zero]
      simp [pol]
    | cons c y ih =>
      rcases ih with ⟨ihv, ihl⟩
      set r := y.foldr (stepRed d m) (takePad d [])
      rw [List.foldr_cons]
      have hcr_len : (c :: r).length = d + 1 := by simp [ihl]
      have hlen_step : (stepRed d m c r).length = d := by
        simp [stepRed, hm_len]
      refine ⟨?_, hlen_step⟩
      have hpol_step : pol (stepRed d m c r) =
          pol (takePad d (c :: r)) + C ((c :: r).getD d 0) * pol m := by
        unfold stepRed
        rw [pol_vecAdd (by simp [hm_len]), pol_scale]
      have hval_step : val a (stepRed d m c r) = val a (c :: r) := by
        have hsplit := pol_split_top (d := d) (v := c :: r) hcr_len
        have h1 : val a (stepRed d m c r) =
            val a (takePad d (c :: r)) + algebraMap ℚ K ((c :: r).getD d 0) * val a m := by
          simp [val, hpol_step]
        have h2 : val a (c :: r) =
            val a (takePad d (c :: r)) + algebraMap ℚ K ((c :: r).getD d 0) * a ^ d := by
          simp [val, hsplit]
        rw [h1, h2, hval_m]
      rw [hval_step, val_cons, val_cons, ihv]
  simpa [canon, l', d, m, hd_eq] using haux x

lemma canon_eq_iff {l : A} (hmin : minpoly ℚ a = pol l) (x y : A) :
    canon (l, x) = canon (l, y) ↔ val a x = val a y := by
  have hx := canon_spec a hmin x
  have hy := canon_spec a hmin y
  constructor
  · intro heq
    rw [← hx.1, ← hy.1, heq]
  · intro hval
    have hdiff : aeval a (pol (canon (l, x)) - pol (canon (l, y))) = 0 := by
      rw [map_sub]
      change val a (canon (l, x)) - val a (canon (l, y)) = 0
      rw [hx.1, hy.1, hval, sub_self]
    have hdvd : pol l ∣ pol (canon (l, x)) - pol (canon (l, y)) := by
      rw [← hmin]
      exact minpoly.dvd ℚ a hdiff
    have hdeg_lt : (pol (canon (l, x)) - pol (canon (l, y))).degree < (pol l).degree := by
      have hdeg_l : (pol l).degree = ((pol l).natDegree : WithBot ℕ) := by
        have hint : IsIntegral ℚ a := Algebra.IsIntegral.isIntegral a
        have hne : pol l ≠ 0 := (hmin ▸ minpoly.monic hint).ne_zero
        exact Polynomial.degree_eq_natDegree hne
      rw [hdeg_l]
      have hxdeg : (pol (canon (l, x))).degree < ((pol l).natDegree : WithBot ℕ) := by
        rw [← hx.2]
        exact pol_degree_lt _
      have hydeg : (pol (canon (l, y))).degree < ((pol l).natDegree : WithBot ℕ) := by
        rw [← hy.2]
        exact pol_degree_lt _
      exact lt_of_le_of_lt (Polynomial.degree_sub_le _ _) (max_lt hxdeg hydeg)
    have hzero : pol (canon (l, x)) - pol (canon (l, y)) = 0 :=
      Polynomial.eq_zero_of_dvd_of_degree_lt hdvd hdeg_lt
    exact eq_of_pol_eq_of_length_eq (hx.2.trans hy.2.symm) (sub_eq_zero.mp hzero)

abbrev P := List (A × ℕ × ℕ)

lemma anyC {U V : Type} [Primcodable U] [Primcodable V] [Inhabited V]
    {l : U → List V} {g : U → V → Bool}
    (cl : Computable l) (cg : Computable₂ g) : Computable (fun u => (l u).any (g u)) := by
  have c : Primrec (fun a : List Bool => a.any id) :=
    Primrec.list_any Primrec.id Primrec.snd.to₂
  apply (c.to_comp.comp (mapC cl cg)).of_eq
  intro u
  simp

lemma allC {U V : Type} [Primcodable U] [Primcodable V] [Inhabited V]
    {l : U → List V} {g : U → V → Bool}
    (cl : Computable l) (cg : Computable₂ g) : Computable (fun u => (l u).all (g u)) := by
  have hnot : Computable (fun b : Bool => !b) := Primrec.not.to_comp
  have cg' : Computable₂ (fun u v => !(g u v)) := (hnot.comp (cg.comp fst snd)).to₂
  apply (hnot.comp (anyC cl cg')).of_eq
  intro u
  induction l u with
  | nil => simp
  | cons x xs ih => simp [ih]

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

lemma val_addA (u v : A) : val a (addA u v) = val a u + val a v := by
  simp [val, pol_addA]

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

lemma val_mulA (u v : A) : val a (mulA u v) = val a u * val a v := by
  simp [val, pol_mulA]

def powA (u : A) (n : ℕ) : A :=
  Nat.rec (motive := fun _ => A) [1] (fun _ r => mulA r u) n

lemma val_powA (u : A) (n : ℕ) : val a (powA u n) = (val a u) ^ n := by
  induction n with
  | zero => simp [powA, val, pol_cons, pol]
  | succ n ih =>
    change val a (mulA (powA u n) u) = _
    rw [val_mulA, ih, pow_succ]

def evalTerm (x y : A) (t : A × ℕ × ℕ) : A :=
  mulA (mulA t.1 (powA x t.2.1)) (powA y t.2.2)

lemma val_evalTerm (x y : A) (t : A × ℕ × ℕ) :
    val a (evalTerm x y t) = val a t.1 * (val a x) ^ t.2.1 * (val a y) ^ t.2.2 := by
  simp [evalTerm, val_mulA, val_powA]

def evalPolyA (p : P) (x y : A) : A :=
  p.foldr (fun t r => addA (evalTerm x y t) r) []

lemma val_evalPolyA (p : P) (x y : A) :
    val a (evalPolyA p x y) =
      (p.map (fun t => val a t.1 * (val a x) ^ t.2.1 * (val a y) ^ t.2.2)).sum := by
  induction p with
  | nil => simp [evalPolyA, val, pol]
  | cons t p ih =>
    unfold evalPolyA
    rw [List.foldr_cons]
    change val a (addA (evalTerm x y t) (evalPolyA p x y)) = _
    rw [val_addA, val_evalTerm, ih]
    simp

def eqA (l u v : A) : Bool := decide (canon (l, u) = canon (l, v))
def isZeroA (l v : A) : Bool := eqA l v []
def evalZero (l : A) (p : P) (x y : A) : Bool := isZeroA l (evalPolyA p x y)
def verifySys (inp : A × List P × A × A) : Bool :=
  inp.2.1.all (fun p => evalZero inp.1 p inp.2.2.1 inp.2.2.2)

lemma eqA_iff {l : A} (hmin : minpoly ℚ a = pol l) (u v : A) :
    eqA l u v = true ↔ val a u = val a v := by
  simp [eqA, canon_eq_iff a hmin]

lemma isZeroA_iff {l : A} (hmin : minpoly ℚ a = pol l) (v : A) :
    isZeroA l v = true ↔ val a v = 0 := by
  rw [isZeroA, eqA_iff a hmin]
  simp [val, pol]

lemma evalZero_iff {l : A} (hmin : minpoly ℚ a = pol l) (p : P) (x y : A) :
    evalZero l p x y = true ↔
      (p.map (fun t => val a t.1 * (val a x) ^ t.2.1 * (val a y) ^ t.2.2)).sum = 0 := by
  rw [evalZero, isZeroA_iff a hmin, val_evalPolyA]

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

lemma powAC : Computable₂ powA := by
  have ch : Computable₂ (fun (un : A × ℕ) (kr : ℕ × A) => mulA kr.2 un.1) :=
    (mulAC.comp (snd.comp snd) (fst.comp fst)).to₂
  exact (Computable.nat_rec snd (const [1]) ch).to₂

lemma evalTermC : Computable₂ (fun (xy : A × A) (t : A × ℕ × ℕ) => evalTerm xy.1 xy.2 t) :=
  (mulAC.comp
    (mulAC.comp (fst.comp snd) (powAC.comp (fst.comp fst) (fst.comp (snd.comp snd))))
    (powAC.comp (snd.comp fst) (snd.comp (snd.comp snd)))).to₂

lemma evalPolyAC : Computable₂ (fun (xy : A × A) (p : P) => evalPolyA p xy.1 xy.2) := by
  have ch : Computable₂ (fun (xyp : (A × A) × P) (tr : (A × ℕ × ℕ) × A) =>
      addA (evalTerm xyp.1.1 xyp.1.2 tr.1) tr.2) :=
    (addAC.comp (evalTermC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact (foldC snd (const []) ch).to₂

lemma eqAC : Computable (fun t : A × A × A => eqA t.1 t.2.1 t.2.2) :=
  (Primrec.eq.decide.to_comp.comp
    (canonC.comp (fst.pair (fst.comp snd)))
    (canonC.comp (fst.pair (snd.comp snd)))).of_eq fun _ => rfl

lemma isZeroAC : Computable₂ isZeroA :=
  (eqAC.comp (fst.pair (snd.pair (const [])))).to₂

lemma evalZeroC : Computable (fun t : A × P × A × A => evalZero t.1 t.2.1 t.2.2.1 t.2.2.2) :=
  isZeroAC.comp fst (evalPolyAC.comp (snd.comp snd) (fst.comp snd))

lemma verifySysC : Computable verifySys := by
  have cg : Computable₂ (fun (inp : A × List P × A × A) (p : P) =>
      evalZero inp.1 p inp.2.2.1 inp.2.2.2) :=
    (evalZeroC.comp ((fst.comp fst).pair (snd.pair (snd.comp (snd.comp fst))))).to₂
  exact allC (fst.comp snd) cg

abbrev B := List (A × A) × List (P × A × A)

def memDesc (inp : A × B × A × A) : Bool :=
  inp.2.1.1.any (fun u => eqA inp.1 u.1 inp.2.2.1 && eqA inp.1 u.2 inp.2.2.2) ||
  inp.2.1.2.any (fun t => evalZero inp.1 t.1 inp.2.2.1 inp.2.2.2)

lemma boolAndC : Computable₂ (· && ·) :=
  (Computable.cond fst snd (const false)).of_eq fun p => by cases p.1 <;> rfl

lemma boolOrC : Computable₂ (· || ·) :=
  (Computable.cond fst (const true) snd).of_eq fun p => by cases p.1 <;> rfl

lemma memDescC : Computable memDesc := by
  have hl : Computable (fun inp : A × B × A × A => inp.1) := fst
  have hx : Computable (fun inp : A × B × A × A => inp.2.2.1) := fst.comp (snd.comp snd)
  have hy : Computable (fun inp : A × B × A × A => inp.2.2.2) := snd.comp (snd.comp snd)
  have cg1 : Computable₂ (fun (inp : A × B × A × A) (u : A × A) =>
      eqA inp.1 u.1 inp.2.2.1 && eqA inp.1 u.2 inp.2.2.2) :=
    (boolAndC.comp
      (eqAC.comp ((hl.comp fst).pair ((fst.comp snd).pair (hx.comp fst))))
      (eqAC.comp ((hl.comp fst).pair ((snd.comp snd).pair (hy.comp fst))))).to₂
  have cg2 : Computable₂ (fun (inp : A × B × A × A) (t : P × A × A) =>
      evalZero inp.1 t.1 inp.2.2.1 inp.2.2.2) :=
    (evalZeroC.comp ((hl.comp fst).pair ((fst.comp snd).pair ((hx.comp fst).pair (hy.comp fst))))).to₂
  exact boolOrC.comp
    (anyC (fst.comp (fst.comp snd)) cg1)
    (anyC (snd.comp (fst.comp snd)) cg2)

end
end Canonical

end FieldSysCommon

theorem Conjectures.CenterManuscripts.FieldDescriptionMembership : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List (A × A) × List (P × A × A); let spec := fun {K : Type} [Field K] [NumberField K] (a : K) (X : Set (K × K)) (v : B) => let w := v.1.map (fun u => (val a u.1,val a u.2)); w.Nodup ∧ (∀ t ∈ v.2, (Z a t.1).Infinite ∧ Z a t.1 ≠ Set.univ ∧ (val a t.2.1,val a t.2.2) ∈ Z a t.1) ∧ X = (↑w.toFinset : Set (K × K)) ∪ ⋃ t ∈ v.2.toFinset, Z a t.1; ∃ f : A × B × A × A → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ (X : Set (K × K)) (v : B), spec a X v → ∀ x y : A, (f (l,v,x,y) = true ↔ (val a x,val a y) ∈ X)) := by
  classical
  refine ⟨FieldSysCommon.memDesc, FieldSysCommon.memDescC, ?_⟩
  intro K _ _ a l hvalid X v hspec x y
  rcases hspec with ⟨_, _, hX⟩
  rw [hX]
  simp only [FieldSysCommon.memDesc, Bool.or_eq_true, List.any_eq_true, Bool.and_eq_true,
    Set.mem_union, Finset.mem_coe, List.mem_toFinset, List.mem_map, Set.mem_iUnion,
    FieldSysCommon.eqA_iff a hvalid.1, FieldSysCommon.evalZero_iff a hvalid.1]
  constructor
  · rintro (⟨u, hu, h1, h2⟩ | ⟨t, ht, h0⟩)
    · exact Or.inl ⟨u, hu, Prod.ext h1 h2⟩
    · exact Or.inr ⟨t, ht, h0⟩
  · rintro (⟨u, hu, hprod⟩ | ⟨t, ht, h0⟩)
    · exact Or.inl ⟨u, hu, congrArg Prod.fst hprod, congrArg Prod.snd hprod⟩
    · exact Or.inr ⟨t, ht, h0⟩
