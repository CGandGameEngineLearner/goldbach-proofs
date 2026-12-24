import Mathlib

namespace CmsmAux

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

lemma scaleVecC : Computable₂ (fun (q : ℚ) (v : A) => v.map (q * ·)) :=
  (mapC snd (qmul.comp (fst.comp fst) snd).to₂).to₂

def addL (u v : A) : A :=
  (List.range (max u.length v.length)).map (fun i => u.getD i 0 + v.getD i 0)

lemma pol_addL (u v : A) : pol (addL u v) = pol u + pol v := by
  ext i
  rw [Polynomial.coeff_add, pol_coeff, pol_coeff, pol_coeff]
  unfold addL
  by_cases hi : i < max u.length v.length
  · simp [List.getD_eq_getElem?_getD, hi]
  · have hm : max u.length v.length ≤ i := Nat.le_of_not_lt hi
    have hu : u.length ≤ i := le_trans (le_max_left _ _) hm
    have hv : v.length ≤ i := le_trans (le_max_right _ _) hm
    have hge : (List.range (max u.length v.length)).length ≤ i := by simpa using hm
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, List.getElem?_eq_none hu,
      List.getElem?_eq_none hv]

lemma addLC : Computable₂ addL := by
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

def mulL (u v : A) : A := u.foldr (fun q r => addL (v.map (q * ·)) (0 :: r)) []

lemma pol_mulL (u v : A) : pol (mulL u v) = pol u * pol v := by
  induction u with
  | nil => simp [mulL, pol]
  | cons q u ih =>
    show pol (addL (v.map (q * ·)) (0 :: mulL u v)) = _
    rw [pol_addL, pol_scale, pol_cons, pol_cons, ih]
    simp only [map_zero, zero_add]
    ring

lemma mulLC : Computable₂ mulL := by
  have hb : Computable₂ (fun (u : A × A) (p : ℚ × A) => addL (u.2.map (p.1 * ·)) (0 :: p.2)) :=
    (addLC.comp (scaleVecC.comp (fst.comp snd) (snd.comp fst))
      (list_cons.comp (const 0) (snd.comp snd))).to₂
  exact (foldC fst (const []) hb).of_eq fun _ => rfl

def prodL (ls : List A) : A := ls.foldr mulL [1]

lemma prodLC : Computable prodL := by
  have hb : Computable₂ (fun (_ : List A) (p : A × A) => mulL p.1 p.2) :=
    (mulLC.comp (fst.comp snd) (snd.comp snd)).to₂
  exact (foldC Computable.id (const [1]) hb).of_eq fun _ => rfl

lemma intCastP : Primrec (fun z : ℤ => (z:ℚ)) := by
  apply (primrec_mkRatSafe.comp (Primrec.id.pair (Primrec.const 1))).of_eq
  intro z
  simpa using mkRatSafe_eq_div (p:=(z,1)) (by simp)

def termL (s : List A) (t : ℤ × List ℕ) : A :=
  (prodL (t.2.map (fun i => s.getD i []))).map (((t.1 : ℚ)) * ·)

lemma termLC : Computable₂ termL := by
  have hm : Computable (fun st : List A × (ℤ × List ℕ) => st.2.2.map (fun i => st.1.getD i [])) :=
    mapC (snd.comp snd) ((Primrec.list_getD []).to_comp.comp (fst.comp fst) snd).to₂
  exact (scaleVecC.comp (intCastP.to_comp.comp (fst.comp snd)) (prodLC.comp hm)).of_eq
    fun _ => rfl

def evalL (s : List A) (w : List (ℤ × List ℕ)) : A :=
  w.foldr (fun t r => addL (termL s t) r) []

lemma evalLC : Computable₂ evalL := by
  have hb : Computable₂ (fun (u : List A × List (ℤ × List ℕ)) (p : (ℤ × List ℕ) × A) =>
      addL (termL u.1 p.1) p.2) :=
    (addLC.comp (termLC.comp (fst.comp fst) (fst.comp snd)) (snd.comp snd)).to₂
  exact (foldC snd (const []) hb).of_eq fun _ => rfl

lemma natInvC : Computable (fun n : ℕ => ((n:ℚ))⁻¹) := by
  let ok := fun (n : ℕ) (q : ℚ) => bif decide (n = 0) then decide (q = 0)
    else decide (q * ((Int.ofNat n : ℤ) : ℚ) = 1)
  have h : Computable₂ ok :=
    (Computable.cond (Primrec.eq.decide.to_comp.comp fst (const 0))
      (Primrec.eq.decide.to_comp.comp snd (const 0))
      (Primrec.eq.decide.to_comp.comp
        (qmul.comp snd (intCastP.to_comp.comp (primrec_int_ofNat.to_comp.comp fst)))
        (const 1))).to₂
  have he (n : ℕ) (q : ℚ) : ok n q = true ↔ q = ((n:ℚ))⁻¹ := by
    by_cases hz : n = 0
    · simp [ok, hz]
    · have hn : (n:ℚ) ≠ 0 := by exact_mod_cast hz
      have h2 : ok n q = decide (q * (n:ℚ) = 1) := by simp [ok, hz]
      rw [h2, decide_eq_true_iff]
      constructor
      · intro h; exact eq_inv_of_mul_eq_one_left h
      · rintro rfl; exact inv_mul_cancel₀ hn
  obtain ⟨s, c, hs⟩ := search h
  refine c.of_eq_tot ?_
  intro n
  obtain ⟨q, hq, ho⟩ := hs n ⟨_, (he n _).mpr rfl⟩
  exact (he n q |>.mp ho) ▸ hq

def query (c : ℕ) (x : A) (s : List A) (t : List (ℤ × List ℕ)) : A :=
  (addL x ((evalL s t).map ((-1:ℚ) * ·))).map (((c:ℚ))⁻¹ * ·)

lemma queryC : Computable (fun z : (ℕ × A) × (List A × List (ℤ × List ℕ)) =>
    query z.1.1 z.1.2 z.2.1 z.2.2) :=
  (scaleVecC.comp (natInvC.comp (fst.comp fst)) (addLC.comp (snd.comp fst)
    (scaleVecC.comp (const (-1)) (evalLC.comp (fst.comp snd) (snd.comp snd))))).of_eq
    fun _ => rfl

abbrev TT := List (List (ℤ × List ℕ))

def Qf (G : A × List A × A →. Bool) (l : A) (s : List A) (x : A) (p : ℕ × TT) (n : ℕ) :
    Part Bool :=
  (G (l, s, query p.1 x s (p.2.getD n []))).map (fun b => b || decide (p.2.length ≤ n))

def Pfun (F : A × List A →. ℕ × TT) (G : A × List A × A →. Bool) (u : A × List A × A) :
    Part Bool :=
  (F (u.1, u.2.1)).bind (fun p => (Nat.rfind (Qf G u.1 u.2.1 u.2.2 p)).map
    (fun n => decide (n < p.2.length)))

lemma PC {F : A × List A →. ℕ × TT} {G : A × List A × A →. Bool}
    (hF : Partrec F) (hG : Partrec G) : Partrec (Pfun F G) := by
  have c1 : Computable (fun z : ((A × List A × A) × (ℕ × TT)) × ℕ => z.1.1.1) :=
    fst.comp (fst.comp fst)
  have c2 : Computable (fun z : ((A × List A × A) × (ℕ × TT)) × ℕ => z.1.1.2.1) :=
    fst.comp (snd.comp (fst.comp fst))
  have c3 : Computable (fun z : ((A × List A × A) × (ℕ × TT)) × ℕ => z.1.1.2.2) :=
    snd.comp (snd.comp (fst.comp fst))
  have cp1 : Computable (fun z : ((A × List A × A) × (ℕ × TT)) × ℕ => z.1.2.1) :=
    fst.comp (snd.comp fst)
  have cpl : Computable (fun z : ((A × List A × A) × (ℕ × TT)) × ℕ => z.1.2.2.getD z.2 []) :=
    (Primrec.list_getD []).to_comp.comp (snd.comp (snd.comp fst)) snd
  have cq := queryC.comp ((cp1.pair c3).pair (c2.pair cpl))
  dsimp only at cq
  have harg := c1.pair (c2.pair cq)
  have hor : Computable₂ (fun (z : ((A × List A × A) × (ℕ × TT)) × ℕ) (b : Bool) =>
      b || decide (z.1.2.2.length ≤ z.2)) :=
    (Primrec.or.to_comp.comp snd (Primrec.nat_le.decide.to_comp.comp
      (list_length.comp (snd.comp (snd.comp (fst.comp fst)))) (snd.comp fst))).to₂
  have hQ0 := (hG.comp harg).map hor
  have hQ : Partrec₂ (fun (y : (A × List A × A) × (ℕ × TT)) (n : ℕ) =>
      Qf G y.1.1 y.1.2.1 y.1.2.2 y.2 n) := by
    unfold Qf
    exact hQ0
  have hdec : Computable₂ (fun (y : (A × List A × A) × (ℕ × TT)) (n : ℕ) =>
      decide (n < y.2.2.length)) :=
    (Primrec.nat_lt.decide.to_comp.comp snd (list_length.comp (snd.comp (snd.comp fst)))).to₂
  have hF' : Partrec (fun u : A × List A × A => F (u.1, u.2.1)) :=
    hF.comp (fst.pair (fst.comp snd))
  have hR : Partrec₂ (fun (u : A × List A × A) (p : ℕ × TT) =>
      (Nat.rfind (Qf G u.1 u.2.1 u.2.2 p)).map (fun n => decide (n < p.2.length))) :=
    (Partrec.rfind hQ).map hdec
  have hB := hF'.bind hR
  unfold Pfun
  exact hB

variable {K : Type} [Field K] [NumberField K] (a : K)

def evK (s : List A) (w : List (ℤ × List ℕ)) : K :=
  (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (fun v => aeval a (pol v))).getD i 0)).prod)).sum

lemma ev_addL (u v : A) : aeval a (pol (addL u v)) = aeval a (pol u) + aeval a (pol v) := by
  rw [pol_addL, map_add]

lemma ev_scale (q : ℚ) (v : A) :
    aeval a (pol (v.map (q * ·))) = algebraMap ℚ K q * aeval a (pol v) := by
  rw [pol_scale, map_mul, Polynomial.aeval_C]

lemma ev_prodL (ls : List A) :
    aeval a (pol (prodL ls)) = (ls.map (fun v => aeval a (pol v))).prod := by
  induction ls with
  | nil => simp [prodL, pol]
  | cons v ls ih =>
    show aeval a (pol (mulL v (prodL ls))) = _
    rw [pol_mulL, map_mul, ih, List.map_cons, List.prod_cons]

lemma ev_getD (s : List A) (i : ℕ) :
    aeval a (pol (s.getD i [])) = (s.map (fun v => aeval a (pol v))).getD i 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases s[i]? <;> simp [pol]

lemma ev_evalL (s : List A) (w : List (ℤ × List ℕ)) :
    aeval a (pol (evalL s w)) = evK a s w := by
  induction w with
  | nil => simp [evalL, evK, pol]
  | cons t w ih =>
    show aeval a (pol (addL (termL s t) (evalL s w))) = _
    rw [ev_addL, ih]
    unfold evK
    rw [List.map_cons, List.sum_cons]
    congr 1
    unfold termL
    rw [ev_scale, ev_prodL, List.map_map]
    congr 1
    · simp
    · congr 1
      apply List.map_congr_left
      intro i _
      exact ev_getD a s i

lemma ev_query (c : ℕ) (x : A) (s : List A) (t : List (ℤ × List ℕ)) :
    aeval a (pol (query c x s t)) = ((c:K))⁻¹ * (aeval a (pol x) - evK a s t) := by
  unfold query
  rw [ev_scale, ev_addL, ev_scale, ev_evalL]
  simp only [map_inv₀, map_natCast, map_neg, map_one]
  ring

theorem main_spec (F : A × List A →. ℕ × TT) (G : A × List A × A →. Bool)
    (Om Rm : Set K) (l : A) (s : List A) (x : A) (p : ℕ × TT) (hp : p ∈ F (l, s))
    (hpos : 0 < p.1)
    (hR : ∀ y : K, y ∈ Rm ↔ ∃ r ∈ p.2.map (evK a s), ∃ z ∈ Om, y = r + (p.1:K) * z)
    (hG : ∀ y : A, ∃ b ∈ G (l, s, y), (b = true ↔ aeval a (pol y) ∈ Om)) :
    ∃ b ∈ Pfun F G (l, s, x), (b = true ↔ aeval a (pol x) ∈ Rm) := by
  have hc : (p.1 : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hval (n : ℕ) : aeval a (pol (query p.1 x s (p.2.getD n []))) =
      ((p.1:K))⁻¹ * (aeval a (pol x) - evK a s (p.2.getD n [])) := ev_query a _ _ _ _
  have hdom : (Nat.rfind (Qf G l s x p)).Dom := by
    refine Nat.rfind_dom.mpr ⟨p.2.length, ?_, ?_⟩
    · obtain ⟨b, hb, -⟩ := hG (query p.1 x s (p.2.getD p.2.length []))
      unfold Qf
      exact (Part.mem_map_iff _).mpr ⟨b, hb, by simp⟩
    · intro m _
      obtain ⟨b, hb, -⟩ := hG (query p.1 x s (p.2.getD m []))
      exact Part.dom_iff_mem.mpr ⟨_, Part.mem_map _ hb⟩
  have hn0 := Part.get_mem hdom
  set n0 := (Nat.rfind (Qf G l s x p)).get hdom
  refine ⟨decide (n0 < p.2.length), Part.mem_bind hp (Part.mem_map _ hn0), ?_⟩
  rw [decide_eq_true_iff]
  constructor
  · intro hlt
    have ht := Nat.rfind_spec hn0
    obtain ⟨b, hb, hbiff⟩ := hG (query p.1 x s (p.2.getD n0 []))
    have hm := Part.mem_unique ht (Part.mem_map (fun b => b || decide (p.2.length ≤ n0)) hb)
    have hle : decide (p.2.length ≤ n0) = false := decide_eq_false (by omega)
    rw [hle, Bool.or_false] at hm
    have hz := hbiff.mp hm.symm
    rw [hval] at hz
    have hmem : p.2.getD n0 [] ∈ p.2 := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]
      exact List.getElem_mem hlt
    refine (hR _).mpr ⟨evK a s (p.2.getD n0 []), List.mem_map.mpr ⟨_, hmem, rfl⟩, _, hz, ?_⟩
    rw [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    ring
  · intro hx
    obtain ⟨r, hr, z, hz, hxe⟩ := (hR _).mp hx
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hr
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp ht
    have hgetD : p.2.getD k [] = p.2[k] := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, Option.getD_some]
    obtain ⟨b, hb, hbiff⟩ := hG (query p.1 x s (p.2.getD k []))
    have hqv : aeval a (pol (query p.1 x s (p.2.getD k []))) = z := by
      rw [hval, hgetD, hxe, add_sub_cancel_left, inv_mul_cancel_left₀ hc]
    have hbt : b = true := hbiff.mpr (hqv ▸ hz)
    have htk : true ∈ Qf G l s x p k := by
      unfold Qf
      exact (Part.mem_map_iff _).mpr ⟨b, hb, by simp [hbt]⟩
    by_contra hge
    have hge' : p.2.length ≤ n0 := Nat.le_of_not_lt hge
    have hf := Nat.rfind_min hn0 (lt_of_lt_of_le hk hge')
    have := Part.mem_unique htk hf
    simp at this

end
end Canonical

end CmsmAux

theorem Conjectures.CenterManuscripts.SubringMembershipFromResidues : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; let B := List A; let T := List (ℤ × List ℕ); let S := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => (↑(s.map (val a)).toFinset : Set K); let R := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s); let O := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) => Algebra.adjoin ℤ (S a s ∪ {x : K | IsIntegral ℤ x}); let evalT := fun {K : Type} [Field K] [NumberField K] (a : K) (s : B) (w : T) => (w.map (fun t => (t.1 : K) * (t.2.map (fun i => (s.map (val a)).getD i 0)).prod)).sum; let legal := fun (s : B) (w : T) => ∀ t ∈ w, ∀ i ∈ t.2, i < s.length; (∃ f : A × B →. (ℕ × List T), Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∃ p ∈ f (l,s), let c := (p.1 : K); let w := p.2.map (evalT a s); 0 < p.1 ∧ (∀ t ∈ p.2, legal s t) ∧ w.Nodup ∧ (∀ z ∈ O a s, c*z ∈ R a s) ∧ (∀ x : K, x ∈ R a s ↔ ∃ r ∈ w, ∃ z ∈ O a s, x = r+c*z) ∧ ∀ r ∈ w, ∀ t ∈ w, (∃ z ∈ O a s, r-t = c*z) → r = t) → (∃ f : A × B × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ x : A, ∃ b ∈ f (l,s,x), (b = true ↔ val a x ∈ O a s)) → (∃ f : A × B × A →. Bool, Partrec f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ s : B, Algebra.adjoin ℚ (S a s) = ⊤ → ∀ x : A, ∃ b ∈ f (l,s,x), (b = true ↔ val a x ∈ R a s))) := by
  intro A P pol valid val Z B T S R O evalT legal hf hg
  obtain ⟨F, hF, hFs⟩ := hf
  obtain ⟨G, hG, hGs⟩ := hg
  refine ⟨CmsmAux.Pfun F G, CmsmAux.PC hF hG, ?_⟩
  intro K _ _ a l hv s hs x
  obtain ⟨p, hp, hrest⟩ := hFs K a l hv s hs
  obtain ⟨hpos, -, -, -, hR, -⟩ := hrest
  exact CmsmAux.main_spec a F G (O a s : Set K) (R a s : Set K) l s x p hp hpos hR
    (fun y => hGs K a l hv s hs y)
