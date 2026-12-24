import Mathlib

namespace FieldWholePlaneTestAux

open Computable

section IntRatPrimrec

private lemma int_encode_ofNat (n : ℕ) : Encodable.encode (Int.ofNat n) = 2 * n := by
  change Nat.bit false n = 2 * n
  simp

private lemma int_encode_natCast (n : ℕ) : Encodable.encode (n : ℤ) = 2 * n :=
  int_encode_ofNat n

private lemma int_encode_negSucc (n : ℕ) : Encodable.encode (Int.negSucc n) = 2 * n + 1 := by
  change Nat.bit true n = 2 * n + 1
  simp

private lemma int_natAbs_eq_encode (z : ℤ) : z.natAbs = (Encodable.encode z + 1) / 2 := by
  cases z with
  | ofNat n =>
    rw [int_encode_ofNat]
    simp only [Int.ofNat_eq_natCast, Int.natAbs_natCast]
    omega
  | negSucc n =>
    rw [int_encode_negSucc]
    simp only [Int.natAbs_negSucc]
    omega

private lemma primrec_int_natAbs : Primrec Int.natAbs :=
  (Primrec.nat_div.comp (Primrec.nat_add.comp Primrec.encode (Primrec.const 1))
    (Primrec.const 2)).of_eq fun z => (int_natAbs_eq_encode z).symm

private lemma primrec_int_ofNat : Primrec (Int.ofNat : ℕ → ℤ) :=
  Primrec.encode_iff.mp <|
    (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id).of_eq fun n => (int_encode_ofNat n).symm

private lemma primrec_int_neg : Primrec (Neg.neg : ℤ → ℤ) := by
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

private lemma primrec_int_isNeg : PrimrecPred (fun z : ℤ => Encodable.encode z % 2 = 1) :=
  Primrec.eq.comp (Primrec.nat_mod.comp Primrec.encode (Primrec.const 2)) (Primrec.const 1)

private lemma primrec_int_add : Primrec₂ ((· + ·) : ℤ → ℤ → ℤ) := by
  have hA : Primrec (fun p : ℤ × ℤ => p.1.natAbs) := primrec_int_natAbs.comp Primrec.fst
  have hB : Primrec (fun p : ℤ × ℤ => p.2.natAbs) := primrec_int_natAbs.comp Primrec.snd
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

private lemma primrec_int_mul : Primrec₂ ((· * ·) : ℤ → ℤ → ℤ) := by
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

private lemma pos_coprime_iff_forall (a b : ℕ) :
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

private lemma primrec_pos_coprime : PrimrecRel (fun a b : ℕ => 0 < b ∧ a.Coprime b) := by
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

private lemma rat_mem_range_raw_iff (n : ℕ) :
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

private lemma primrec_rat_range :
    PrimrecPred (fun n : ℕ => n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable)) := by
  have h : PrimrecPred (fun n : ℕ =>
      0 < (Nat.unpair n).2 ∧ (((Nat.unpair n).1 + 1) / 2).Coprime (Nat.unpair n).2) :=
    primrec_pos_coprime.comp
      (Primrec.nat_div.comp
        (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1))
        (Primrec.const 2))
      (Primrec.snd.comp Primrec.unpair)
  exact h.of_eq fun n => (rat_mem_range_raw_iff n).symm

private def mkRatSafe (p : ℤ × ℕ) : ℚ :=
  if h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2 then
    ⟨p.1, p.2, Nat.pos_iff_ne_zero.mp h.1, h.2⟩
  else 0

private lemma mkRatSafe_num {p : ℤ × ℕ} (h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :
    (mkRatSafe p).num = p.1 := by
  unfold mkRatSafe
  split_ifs
  rfl

private lemma mkRatSafe_den {p : ℤ × ℕ} (h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :
    (mkRatSafe p).den = p.2 := by
  unfold mkRatSafe
  split_ifs
  rfl

private lemma mkRatSafe_rat (q : ℚ) : mkRatSafe (q.num, q.den) = q := by
  have h : 0 < q.den ∧ q.num.natAbs.Coprime q.den := ⟨q.pos, q.reduced⟩
  unfold mkRatSafe
  split_ifs with h'
  · cases q
    rfl
  · exact absurd h h'

private lemma rat_encode_eq_length_filter (q : ℚ) :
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

private lemma primrec_mkRatSafe : Primrec mkRatSafe := by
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

end IntRatPrimrec

section CompHelpers

variable {U V R : Type} [Primcodable U] [Primcodable V] [Primcodable R]

private lemma foldlC [Inhabited V] {l : U → List V} {z : U → R} {b : U → R × V → R}
    (cl : Computable l) (cz : Computable z) (cb : Computable₂ b) :
    Computable (fun u => (l u).foldl (fun r v => b u (r, v)) (z u)) := by
  let step := fun u (t : ℕ × R) => b u (t.2, (l u).getD t.1 default)
  have cs : Computable₂ step := (cb.comp fst
    ((snd.comp snd).pair
      (((Primrec.list_getD default).to_comp.comp (cl.comp fst) (fst.comp snd))))).to₂
  apply (Computable.nat_rec (list_length.comp cl) cz cs).of_eq
  intro u
  have aux (i : ℕ) (hi : i ≤ (l u).length) :
      Nat.rec (motive := fun _ => R) (z u) (fun n w => step u (n, w)) i =
      ((l u).take i).foldl (fun r v => b u (r, v)) (z u) := by
    induction i with
    | zero => simp
    | succ i ih =>
      have lt : i < (l u).length := hi
      have hd : (l u).getD i default = (l u)[i] := by
        simp [List.getD_eq_getElem?_getD, lt]
      rw [List.take_succ_eq_append_getElem lt, List.foldl_append]
      simp only [List.foldl_cons, List.foldl_nil, ih (le_of_lt lt), step, hd]
  rw [aux _ le_rfl, List.take_length]

private lemma foldrC [Inhabited V] {l : U → List V} {z : U → R} {b : U → V × R → R}
    (cl : Computable l) (cz : Computable z) (cb : Computable₂ b) :
    Computable (fun u => (l u).foldr (fun v r => b u (v, r)) (z u)) := by
  have c : Computable (fun u => (l u).reverse.foldl (fun r v => b u (v, r)) (z u)) :=
    foldlC (list_reverse.comp cl) cz (cb.comp fst ((snd.comp snd).pair (fst.comp snd))).to₂
  exact c.of_eq fun u => (List.foldr_eq_foldl_reverse (f := fun v r => b u (v, r))).symm

private lemma mapC [Inhabited V] {l : U → List V} {g : U → V → R}
    (cl : Computable l) (cg : Computable₂ g) : Computable (fun u => (l u).map (g u)) := by
  have c : Computable₂ (fun u (p : V × List R) => g u p.1 :: p.2) :=
    (list_cons.comp (cg.comp fst (fst.comp snd)) (snd.comp snd)).to₂
  refine (foldrC cl (const []) c).of_eq fun u => ?_
  induction l u <;> simp [*]

private lemma anyC [Inhabited V] {l : U → List V} {g : U → V → Bool}
    (cl : Computable l) (cg : Computable₂ g) : Computable (fun u => (l u).any (g u)) := by
  have c : Primrec (fun a : List Bool => a.any id) :=
    Primrec.list_any Primrec.id Primrec.snd.to₂
  refine (c.to_comp.comp (mapC cl cg)).of_eq fun u => ?_
  simp

private lemma condC {c : U → Bool} {t f : U → R}
    (hc : Computable c) (ht : Computable t) (hf : Computable f) :
    Computable (fun u => if c u = true then t u else f u) := by
  have hp : Primrec (fun p : Bool × R × R => if p.1 = true then p.2.1 else p.2.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true))
      (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)
  exact hp.to_comp.comp (hc.pair (ht.pair hf))

private lemma primrec_bool_or : Primrec (fun p : Bool × Bool => p.1 || p.2) := by
  have h : Primrec (fun p : Bool × Bool => if p.1 = true then true else p.2) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) (Primrec.const true) Primrec.snd
  exact h.of_eq fun p => by cases p.1 <;> simp

private lemma primrec_bool_and : Primrec (fun p : Bool × Bool => p.1 && p.2) := by
  have h : Primrec (fun p : Bool × Bool => if p.1 = true then p.2 else false) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const true)) Primrec.snd (Primrec.const false)
  exact h.of_eq fun p => by cases p.1 <;> simp

private lemma primrec_nat_max : Primrec (fun p : ℕ × ℕ => max p.1 p.2) := by
  have h : Primrec (fun p : ℕ × ℕ => if p.1 ≤ p.2 then p.2 else p.1) :=
    Primrec.ite Primrec.nat_le Primrec.snd Primrec.fst
  exact h.of_eq fun p => by
    split_ifs with hle
    · exact (max_eq_right hle).symm
    · exact (max_eq_left (Nat.le_of_not_le hle)).symm

private lemma primrec_nat_ble : Primrec (fun p : ℕ × ℕ => decide (p.1 ≤ p.2)) := by
  have h : Primrec (fun p : ℕ × ℕ => if p.1 ≤ p.2 then true else false) :=
    Primrec.ite Primrec.nat_le (Primrec.const true) (Primrec.const false)
  exact h.of_eq fun p => by by_cases hp : p.1 ≤ p.2 <;> simp [hp]

private lemma primrec_nat_beq : Primrec (fun p : ℕ × ℕ => decide (p.1 = p.2)) := by
  have h : Primrec (fun p : ℕ × ℕ => if p.1 = p.2 then true else false) :=
    Primrec.ite Primrec.eq (Primrec.const true) (Primrec.const false)
  exact h.of_eq fun p => by by_cases hp : p.1 = p.2 <;> simp [hp]

end CompHelpers

/-! ### Section 1: Raw Rational Arithmetic -/

private abbrev Raw := ℤ × ℕ

private def rawZero : Raw := (0, 1)
private def rawOne : Raw := (1, 1)
private def rawValid (r : Raw) : Prop := 0 < r.2
private def rawVal (r : Raw) : ℚ := (r.1 : ℚ) / (r.2 : ℚ)

private def rawNeg (r : Raw) : Raw := (-r.1, r.2)
private def rawAdd (r s : Raw) : Raw := (r.1 * (s.2 : ℤ) + s.1 * (r.2 : ℤ), r.2 * s.2)
private def rawMul (r s : Raw) : Raw := (r.1 * s.1, r.2 * s.2)
private def rawIsZero (r : Raw) : Bool := decide (r.1 = 0)
private def ratToRaw (q : ℚ) : Raw := (q.num, q.den)

private lemma rawValid_zero : rawValid rawZero := Nat.zero_lt_one
private lemma rawValid_one : rawValid rawOne := Nat.zero_lt_one
private lemma rawVal_zero : rawVal rawZero = 0 := by norm_num [rawVal, rawZero]
private lemma rawVal_one : rawVal rawOne = 1 := by norm_num [rawVal, rawOne]

private lemma rawValid_neg {r : Raw} (hr : rawValid r) : rawValid (rawNeg r) := hr

private lemma rawVal_neg (r : Raw) : rawVal (rawNeg r) = -rawVal r := by
  simp [rawVal, rawNeg, neg_div]

private lemma rawValid_add {r s : Raw} (hr : rawValid r) (hs : rawValid s) :
    rawValid (rawAdd r s) := Nat.mul_pos hr hs

private lemma rawVal_add {r s : Raw} (hr : rawValid r) (hs : rawValid s) :
    rawVal (rawAdd r s) = rawVal r + rawVal s := by
  have hr' : (r.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr)
  have hs' : (s.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hs)
  simp only [rawVal, rawAdd]
  push_cast
  field_simp [hr', hs']

private lemma rawValid_mul {r s : Raw} (hr : rawValid r) (hs : rawValid s) :
    rawValid (rawMul r s) := Nat.mul_pos hr hs

private lemma rawVal_mul (r s : Raw) : rawVal (rawMul r s) = rawVal r * rawVal s := by
  simp only [rawVal, rawMul]
  push_cast
  ring

private lemma rawIsZero_iff {r : Raw} (hr : rawValid r) :
    rawIsZero r = true ↔ rawVal r = 0 := by
  have hr' : (r.2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hr)
  simp [rawIsZero, rawVal, div_eq_zero_iff, hr']

private lemma rawValid_ratToRaw (q : ℚ) : rawValid (ratToRaw q) := q.pos

private lemma rawVal_ratToRaw (q : ℚ) : rawVal (ratToRaw q) = q := by
  simpa [rawVal, ratToRaw] using Rat.num_div_den q

private lemma primrec_rawNeg : Primrec rawNeg :=
  (primrec_int_neg.comp Primrec.fst).pair Primrec.snd

private lemma primrec_rawAdd : Primrec (fun p : Raw × Raw => rawAdd p.1 p.2) := by
  have h1 : Primrec (fun p : Raw × Raw => p.1.1 * (p.2.2 : ℤ)) :=
    primrec_int_mul.comp (Primrec.fst.comp Primrec.fst)
      (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.snd))
  have h2 : Primrec (fun p : Raw × Raw => p.2.1 * (p.1.2 : ℤ)) :=
    primrec_int_mul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_int_ofNat.comp (Primrec.snd.comp Primrec.fst))
  exact (primrec_int_add.comp h1 h2).pair
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

private lemma primrec_rawMul : Primrec (fun p : Raw × Raw => rawMul p.1 p.2) :=
  (primrec_int_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp Primrec.snd)).pair
    (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))

private lemma primrec_rawIsZero : Primrec rawIsZero := by
  have h : Primrec (fun r : Raw => if r.1 = 0 then true else false) :=
    Primrec.ite (Primrec.eq.comp Primrec.fst (Primrec.const (0 : ℤ)))
      (Primrec.const true) (Primrec.const false)
  exact h.of_eq fun r => by
    simp only [rawIsZero]
    by_cases h0 : r.1 = 0 <;> simp [h0]

private lemma computable_ratToRaw : Computable ratToRaw := by
  let test : ℚ → Raw → Bool := fun q p =>
    if 0 < p.2 ∧ p.1.natAbs.Coprime p.2 ∧ mkRatSafe p = q then true else false
  have htest_pred : PrimrecPred (fun qp : ℚ × Raw =>
      0 < qp.2.2 ∧ qp.2.1.natAbs.Coprime qp.2.2 ∧ mkRatSafe qp.2 = qp.1) := by
    have h1 : PrimrecPred (fun qp : ℚ × Raw => 0 < qp.2.2 ∧ qp.2.1.natAbs.Coprime qp.2.2) :=
      primrec_pos_coprime.comp
        (primrec_int_natAbs.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.snd.comp Primrec.snd)
    have h2 : PrimrecPred (fun qp : ℚ × Raw => mkRatSafe qp.2 = qp.1) :=
      Primrec.eq.comp (primrec_mkRatSafe.comp Primrec.snd) Primrec.fst
    exact (h1.and h2).of_eq fun qp => by
      simp [and_assoc]
  have htest : Computable₂ test :=
    (Primrec.ite htest_pred (Primrec.const true) (Primrec.const false)).to_comp.to₂
  let d : ℕ → Raw := fun n => (Encodable.decode (α := Raw) n).getD default
  have cd : Computable d := (Primrec.option_getD_default.comp Primrec.decode).to_comp
  have ct : Computable₂ (fun q n => test q (d n)) := (htest.comp fst (cd.comp snd)).to₂
  let s : ℚ →. Raw := fun q => (Nat.rfind (fun n => test q (d n))).map d
  have hs : Partrec s := (Partrec.rfind ct.partrec₂).map (cd.comp snd).to₂
  refine hs.of_eq fun q => ?_
  have hex : test q (d (Encodable.encode (ratToRaw q))) = true := by
    have hd : d (Encodable.encode (ratToRaw q)) = (q.num, q.den) := by
      simp only [d, Encodable.encodek, Option.getD_some, ratToRaw]
    rw [hd]
    have hcond : 0 < q.den ∧ q.num.natAbs.Coprime q.den ∧ mkRatSafe (q.num, q.den) = q :=
      ⟨q.pos, q.reduced, mkRatSafe_rat q⟩
    dsimp only [test]
    split_ifs
    rfl
  obtain ⟨n, hn, _⟩ := Nat.rfind_min' (p := fun n => test q (d n))
    (m := Encodable.encode (ratToRaw q)) hex
  have htn : test q (d n) = true := (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
  have hcond : 0 < (d n).2 ∧ (d n).1.natAbs.Coprime (d n).2 ∧ mkRatSafe (d n) = q := by
    dsimp only [test] at htn
    split_ifs at htn with h
    exact h
  have hdn : d n = ratToRaw q := by
    have hcop : 0 < (d n).2 ∧ (d n).1.natAbs.Coprime (d n).2 := ⟨hcond.1, hcond.2.1⟩
    ext
    · rw [← mkRatSafe_num hcop, hcond.2.2]; rfl
    · rw [← mkRatSafe_den hcop, hcond.2.2]; rfl
  exact Part.eq_some_iff.mpr (hdn ▸ Part.mem_map d hn)

/-! ### Section 2: Raw Univariate Polynomials -/

private abbrev RPoly := List Raw

private def rpolyValid (p : RPoly) : Prop := ∀ r ∈ p, rawValid r

private noncomputable def rpolyVal : RPoly → Polynomial ℚ
  | [] => 0
  | c :: cs => Polynomial.C (rawVal c) + Polynomial.X * rpolyVal cs

private lemma rawValid_getD {p : RPoly} (hp : rpolyValid p) (i : ℕ) :
    rawValid (p.getD i rawZero) := by
  by_cases hi : i < p.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some]
    exact hp _ (List.getElem_mem hi)
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hi), Option.getD_none]
    exact rawValid_zero

private lemma getD_of_length_le (p : RPoly) {i : ℕ} (hi : p.length ≤ i) :
    p.getD i rawZero = rawZero := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi, Option.getD_none]

private lemma coeff_rpolyVal (p : RPoly) : ∀ i : ℕ,
    (rpolyVal p).coeff i = rawVal (p.getD i rawZero) := by
  induction p with
  | nil =>
    intro i
    simp [rpolyVal, rawVal_zero]
  | cons c cs ih =>
    intro i
    cases i with
    | zero =>
      simp [rpolyVal]
    | succ k =>
      simp [rpolyVal, Polynomial.coeff_X_mul, ih k]

private lemma coeff_rpolyVal_eq_zero_of_length_le (p : RPoly) {i : ℕ} (hi : p.length ≤ i) :
    (rpolyVal p).coeff i = 0 := by
  rw [coeff_rpolyVal, getD_of_length_le p hi, rawVal_zero]

private def rawList (v : List ℚ) : RPoly := v.map ratToRaw

private lemma rpolyValid_rawList (v : List ℚ) : rpolyValid (rawList v) := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨q, _, rfl⟩
  exact rawValid_ratToRaw q

private lemma zipIdx_sum_succ (v : List ℚ) : ∀ k : ℕ,
    ((v.zipIdx (k + 1)).map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2 : ℚ × ℕ → Polynomial ℚ)).sum =
    Polynomial.X * ((v.zipIdx k).map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2 : ℚ × ℕ → Polynomial ℚ)).sum := by
  induction v with
  | nil => intro k; simp
  | cons a t ih =>
    intro k
    simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, ih (k + 1), mul_add]
    congr 1
    rw [pow_succ']
    ring

private lemma rpolyVal_rawList (v : List ℚ) :
    rpolyVal (rawList v) =
      (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2 : ℚ × ℕ → Polynomial ℚ)).sum := by
  induction v with
  | nil => simp [rawList, rpolyVal]
  | cons a t ih =>
    rw [rawList, List.map_cons, rpolyVal, rawVal_ratToRaw]
    change Polynomial.C a + Polynomial.X * rpolyVal (rawList t) = _
    rw [ih, List.zipIdx_cons, List.map_cons, List.sum_cons, pow_zero, mul_one, zipIdx_sum_succ t 0]

private def rpolyAdd (p q : RPoly) : RPoly :=
  (List.range (max p.length q.length)).map fun i =>
    rawAdd (p.getD i rawZero) (q.getD i rawZero)

private def rpolyNeg (p : RPoly) : RPoly := p.map rawNeg
private def rpolySub (p q : RPoly) : RPoly := rpolyAdd p (rpolyNeg q)

private def rpolyMulCoeff (p q : RPoly) (k : ℕ) : Raw :=
  (List.range (k + 1)).foldl
    (fun acc i => rawAdd acc (rawMul (p.getD i rawZero) (q.getD (k - i) rawZero)))
    rawZero

private def rpolyMul (p q : RPoly) : RPoly :=
  (List.range (p.length + q.length)).map (rpolyMulCoeff p q)

private def rpolyPow (p : RPoly) (n : ℕ) : RPoly :=
  (List.range n).foldl (fun acc _ => rpolyMul acc p) [rawOne]

private lemma rpolyValid_add {p q : RPoly} (hp : rpolyValid p) (hq : rpolyValid q) :
    rpolyValid (rpolyAdd p q) := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨i, _, rfl⟩
  exact rawValid_add (rawValid_getD hp i) (rawValid_getD hq i)

private lemma rpolyVal_add {p q : RPoly} (hp : rpolyValid p) (hq : rpolyValid q) :
    rpolyVal (rpolyAdd p q) = rpolyVal p + rpolyVal q := by
  ext i
  rw [Polynomial.coeff_add, coeff_rpolyVal, coeff_rpolyVal, coeff_rpolyVal]
  by_cases hi : i < max p.length q.length
  · have hlen : i < (rpolyAdd p q).length := by simpa [rpolyAdd] using hi
    have hget : (rpolyAdd p q).getD i rawZero = rawAdd (p.getD i rawZero) (q.getD i rawZero) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      simp [rpolyAdd]
    rw [hget, rawVal_add (rawValid_getD hp i) (rawValid_getD hq i)]
  · have hge : max p.length q.length ≤ i := Nat.le_of_not_lt hi
    have hp' : p.length ≤ i := le_trans (le_max_left _ _) hge
    have hq' : q.length ≤ i := le_trans (le_max_right _ _) hge
    have hlen : (rpolyAdd p q).length ≤ i := by simpa [rpolyAdd] using hge
    rw [getD_of_length_le _ hlen, getD_of_length_le _ hp', getD_of_length_le _ hq', rawVal_zero]
    ring

private lemma rpolyValid_neg {p : RPoly} (hp : rpolyValid p) : rpolyValid (rpolyNeg p) := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨c, hc, rfl⟩
  exact rawValid_neg (hp c hc)

private lemma rpolyVal_neg (p : RPoly) : rpolyVal (rpolyNeg p) = -rpolyVal p := by
  induction p with
  | nil => simp [rpolyNeg, rpolyVal]
  | cons c cs ih =>
    rw [rpolyNeg, List.map_cons, rpolyVal, rawVal_neg]
    change Polynomial.C (-rawVal c) + Polynomial.X * rpolyVal (rpolyNeg cs) = _
    rw [ih, rpolyVal, map_neg]
    ring

private lemma rpolyValid_sub {p q : RPoly} (hp : rpolyValid p) (hq : rpolyValid q) :
    rpolyValid (rpolySub p q) := rpolyValid_add hp (rpolyValid_neg hq)

private lemma rpolyVal_sub {p q : RPoly} (hp : rpolyValid p) (hq : rpolyValid q) :
    rpolyVal (rpolySub p q) = rpolyVal p - rpolyVal q := by
  rw [rpolySub, rpolyVal_add hp (rpolyValid_neg hq), rpolyVal_neg, sub_eq_add_neg]

private lemma rpolyMulCoeff_aux {p q : RPoly} (hp : rpolyValid p) (hq : rpolyValid q) (k : ℕ) :
    ∀ m : ℕ,
      let acc := (List.range m).foldl
        (fun acc i => rawAdd acc (rawMul (p.getD i rawZero) (q.getD (k - i) rawZero)))
        rawZero
      rawValid acc ∧
        rawVal acc = ∑ i ∈ Finset.range m, (rpolyVal p).coeff i * (rpolyVal q).coeff (k - i) := by
  intro m
  induction m with
  | zero =>
    simp [rawValid_zero, rawVal_zero]
  | succ m ih =>
    rcases ih with ⟨hv, hval⟩
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    have hterm : rawValid (rawMul (p.getD m rawZero) (q.getD (k - m) rawZero)) :=
      rawValid_mul (rawValid_getD hp m) (rawValid_getD hq (k - m))
    refine ⟨rawValid_add hv hterm, ?_⟩
    rw [rawVal_add hv hterm, hval, rawVal_mul, ← coeff_rpolyVal, ← coeff_rpolyVal,
      Finset.sum_range_succ]

private lemma rpolyValid_mul {p q : RPoly} (hp : rpolyValid p) (hq : rpolyValid q) :
    rpolyValid (rpolyMul p q) := by
  intro r hr
  rcases List.mem_map.mp hr with ⟨k, _, rfl⟩
  exact (rpolyMulCoeff_aux hp hq k (k + 1)).1

private lemma rpolyVal_mul {p q : RPoly} (hp : rpolyValid p) (hq : rpolyValid q) :
    rpolyVal (rpolyMul p q) = rpolyVal p * rpolyVal q := by
  ext k
  rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => (rpolyVal p).coeff i * (rpolyVal q).coeff j) k]
  rw [coeff_rpolyVal]
  by_cases hk : k < p.length + q.length
  · have hlen : k < (rpolyMul p q).length := by simpa [rpolyMul] using hk
    have hget : (rpolyMul p q).getD k rawZero = rpolyMulCoeff p q k := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlen, Option.getD_some]
      simp [rpolyMul]
    rw [hget]
    exact (rpolyMulCoeff_aux hp hq k (k + 1)).2
  · have hlen : (rpolyMul p q).length ≤ k := by simpa [rpolyMul] using Nat.le_of_not_lt hk
    rw [getD_of_length_le _ hlen, rawVal_zero]
    symm
    apply Finset.sum_eq_zero
    intro i hi
    have hge : p.length + q.length ≤ k := Nat.le_of_not_lt hk
    by_cases hip : p.length ≤ i
    · rw [coeff_rpolyVal_eq_zero_of_length_le p hip, zero_mul]
    · have hiq : q.length ≤ k - i := by omega
      rw [coeff_rpolyVal_eq_zero_of_length_le q hiq, mul_zero]

private lemma rpolyValid_one : rpolyValid [rawOne] := by
  intro r hr
  simp only [List.mem_singleton] at hr
  rw [hr]
  exact rawValid_one

private lemma rpolyVal_one : rpolyVal [rawOne] = 1 := by
  simp [rpolyVal, rawVal_one]

private lemma rpolyPow_spec {p : RPoly} (hp : rpolyValid p) : ∀ n : ℕ,
    rpolyValid (rpolyPow p n) ∧ rpolyVal (rpolyPow p n) = (rpolyVal p) ^ n := by
  intro n
  induction n with
  | zero =>
    exact ⟨rpolyValid_one, by simp [rpolyPow, rpolyVal_one]⟩
  | succ n ih =>
    rcases ih with ⟨hv, hval⟩
    rw [rpolyPow, List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    change rpolyValid (rpolyMul (rpolyPow p n) p) ∧
      rpolyVal (rpolyMul (rpolyPow p n) p) = (rpolyVal p) ^ (n + 1)
    refine ⟨rpolyValid_mul hv hp, ?_⟩
    rw [rpolyVal_mul hv hp, hval, pow_succ]

/-! ### Section 3: Monic Remainder and Divisibility -/

private def rpolyLen (p : RPoly) : ℕ :=
  (List.range p.length).foldl
    (fun acc i => if rawIsZero (p.getD i rawZero) then acc else i + 1)
    0

private lemma rpolyLen_aux {p : RPoly} (hp : rpolyValid p) : ∀ m : ℕ, m ≤ p.length →
    let L := (List.range m).foldl
      (fun acc i => if rawIsZero (p.getD i rawZero) then acc else i + 1) 0
    L ≤ m ∧
      (∀ i, L ≤ i → i < m → (rpolyVal p).coeff i = 0) ∧
      (0 < L → (rpolyVal p).coeff (L - 1) ≠ 0) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [List.range_zero, List.foldl_nil]
    exact ⟨le_rfl, fun i _ hi => by omega, fun h => by omega⟩
  | succ m ih =>
    intro hm
    rcases ih (Nat.le_of_succ_le hm) with ⟨hle, hzero, hnz⟩
    dsimp only
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    by_cases hz : rawIsZero (p.getD m rawZero) = true
    · simp only [hz, ↓reduceIte]
      refine ⟨Nat.le_succ_of_le hle, ?_, hnz⟩
      intro i hi1 hi2
      by_cases him : i = m
      · rw [him, coeff_rpolyVal]
        exact (rawIsZero_iff (rawValid_getD hp m)).mp hz
      · exact hzero i hi1 (by omega)
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      refine ⟨le_rfl, fun i hi1 hi2 => by omega, ?_⟩
      intro _
      simp only [Nat.add_sub_cancel, coeff_rpolyVal]
      intro hval0
      exact hz ((rawIsZero_iff (rawValid_getD hp m)).mpr hval0)

private lemma rpolyLen_le_length {p : RPoly} (hp : rpolyValid p) :
    rpolyLen p ≤ p.length := (rpolyLen_aux hp p.length le_rfl).1

private lemma coeff_eq_zero_of_rpolyLen_le {p : RPoly} (hp : rpolyValid p) {i : ℕ}
    (hi : rpolyLen p ≤ i) : (rpolyVal p).coeff i = 0 := by
  by_cases hlt : i < p.length
  · exact (rpolyLen_aux hp p.length le_rfl).2.1 i hi hlt
  · exact coeff_rpolyVal_eq_zero_of_length_le p (Nat.le_of_not_lt hlt)

private lemma coeff_rpolyLen_sub_one_ne_zero {p : RPoly} (hp : rpolyValid p)
    (hpos : 0 < rpolyLen p) : (rpolyVal p).coeff (rpolyLen p - 1) ≠ 0 :=
  (rpolyLen_aux hp p.length le_rfl).2.2 hpos

private lemma rpolyLen_eq_zero_iff {p : RPoly} (hp : rpolyValid p) :
    rpolyLen p = 0 ↔ rpolyVal p = 0 := by
  constructor
  · intro h0
    ext i
    rw [Polynomial.coeff_zero]
    exact coeff_eq_zero_of_rpolyLen_le hp (by omega)
  · intro hp0
    by_contra hne
    have hpos : 0 < rpolyLen p := Nat.pos_of_ne_zero hne
    have hnz := coeff_rpolyLen_sub_one_ne_zero hp hpos
    rw [hp0, Polynomial.coeff_zero] at hnz
    exact hnz rfl

private lemma natDegree_eq_rpolyLen_sub_one {p : RPoly} (hp : rpolyValid p)
    (hpos : 0 < rpolyLen p) : (rpolyVal p).natDegree = rpolyLen p - 1 := by
  apply le_antisymm
  · rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro n hn
    exact coeff_eq_zero_of_rpolyLen_le hp (by omega)
  · exact Polynomial.le_natDegree_of_ne_zero (coeff_rpolyLen_sub_one_ne_zero hp hpos)

private lemma rpolyLen_le_of_forall_coeff_zero {p : RPoly} (hp : rpolyValid p) (k : ℕ)
    (h : ∀ i, k ≤ i → (rpolyVal p).coeff i = 0) : rpolyLen p ≤ k := by
  by_contra hgt
  have hpos : 0 < rpolyLen p := by omega
  have hnz := coeff_rpolyLen_sub_one_ne_zero hp hpos
  exact hnz (h (rpolyLen p - 1) (by omega))

private def rpolyShiftScale (c : Raw) (s : ℕ) (L : RPoly) : RPoly :=
  (List.range s).map (fun _ => rawZero) ++ L.map (rawMul c)

private lemma rpolyValid_shiftScale {c : Raw} {L : RPoly} (hc : rawValid c) (hL : rpolyValid L)
    (s : ℕ) : rpolyValid (rpolyShiftScale c s L) := by
  intro r hr
  rcases List.mem_append.mp hr with h1 | h2
  · rcases List.mem_map.mp h1 with ⟨_, _, rfl⟩
    exact rawValid_zero
  · rcases List.mem_map.mp h2 with ⟨x, hx, rfl⟩
    exact rawValid_mul hc (hL x hx)

private lemma rpolyVal_map_rawMul (c : Raw) (L : RPoly) :
    rpolyVal (L.map (rawMul c)) = Polynomial.C (rawVal c) * rpolyVal L := by
  induction L with
  | nil => simp [rpolyVal]
  | cons a t ih =>
    simp only [List.map_cons, rpolyVal, rawVal_mul, ih, map_mul]
    ring

private lemma rpolyVal_append_zeros (s : ℕ) (q : RPoly) :
    rpolyVal ((List.range s).map (fun _ => rawZero) ++ q) = Polynomial.X ^ s * rpolyVal q := by
  induction s generalizing q with
  | zero => simp
  | succ s ih =>
    rw [List.range_succ, List.map_append, List.append_assoc]
    simp only [List.map_cons, List.map_nil, List.singleton_append]
    rw [ih (rawZero :: q)]
    simp only [rpolyVal, rawVal_zero, map_zero, zero_add]
    rw [pow_succ]
    ring

private lemma rpolyVal_shiftScale (c : Raw) (s : ℕ) (L : RPoly) :
    rpolyVal (rpolyShiftScale c s L) = Polynomial.C (rawVal c) * Polynomial.X ^ s * rpolyVal L := by
  rw [rpolyShiftScale, rpolyVal_append_zeros, rpolyVal_map_rawMul]
  ring

private def rpolyStep (L : RPoly) (d : ℕ) (cur : RPoly) : RPoly :=
  if decide (rpolyLen cur ≤ d) = true then cur
  else rpolySub cur (rpolyShiftScale (cur.getD (rpolyLen cur - 1) rawZero) (rpolyLen cur - 1 - d) L)

private def rpolyRem (L q : RPoly) : RPoly :=
  let d := rpolyLen L - 1
  (List.range q.length).foldl (fun cur _ => rpolyStep L d cur) q

private lemma rpolyStep_spec {L cur : RPoly} (hL : rpolyValid L) (hcur : rpolyValid cur)
    (hmon : (rpolyVal L).Monic) :
    let d := rpolyLen L - 1
    let nxt := rpolyStep L d cur
    rpolyValid nxt ∧
      (rpolyVal L ∣ rpolyVal nxt ↔ rpolyVal L ∣ rpolyVal cur) ∧
      rpolyLen nxt ≤ max d (rpolyLen cur - 1) := by
  have hLpos : 0 < rpolyLen L :=
    Nat.pos_of_ne_zero fun h0 => hmon.ne_zero ((rpolyLen_eq_zero_iff hL).mp h0)
  have hd : (rpolyVal L).natDegree = rpolyLen L - 1 := natDegree_eq_rpolyLen_sub_one hL hLpos
  dsimp only
  unfold rpolyStep
  set d := rpolyLen L - 1
  split_ifs with hdec
  · have hle : rpolyLen cur ≤ d := of_decide_eq_true hdec
    exact ⟨hcur, Iff.rfl, le_trans hle (le_max_left _ _)⟩
  · have hle : ¬ rpolyLen cur ≤ d := fun h => hdec (decide_eq_true h)
    set k := rpolyLen cur - 1
    set c := cur.getD k rawZero
    have hc : rawValid c := rawValid_getD hcur k
    have hshift_v : rpolyValid (rpolyShiftScale c (k - d) L) := rpolyValid_shiftScale hc hL (k - d)
    have hsub_v : rpolyValid (rpolySub cur (rpolyShiftScale c (k - d) L)) :=
      rpolyValid_sub hcur hshift_v
    have hsub_val :
        rpolyVal (rpolySub cur (rpolyShiftScale c (k - d) L)) =
          rpolyVal cur - Polynomial.C (rawVal c) * Polynomial.X ^ (k - d) * rpolyVal L := by
      rw [rpolyVal_sub hcur hshift_v, rpolyVal_shiftScale]
    refine ⟨hsub_v, ?_, ?_⟩
    · rw [hsub_val]
      have hdvd : rpolyVal L ∣ Polynomial.C (rawVal c) * Polynomial.X ^ (k - d) * rpolyVal L :=
        dvd_mul_left _ _
      constructor
      · intro h1
        have h2 := dvd_add h1 hdvd
        simpa using h2
      · intro h1
        exact dvd_sub h1 hdvd
    · apply le_trans _ (le_max_right d k)
      apply rpolyLen_le_of_forall_coeff_zero hsub_v k
      intro i hi
      rw [hsub_val, Polynomial.coeff_sub]
      have hshift_coeff :
          (Polynomial.C (rawVal c) * Polynomial.X ^ (k - d) * rpolyVal L).coeff i =
            rawVal c * (rpolyVal L).coeff (i - (k - d)) := by
        rw [mul_assoc, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
        have hge : k - d ≤ i := by omega
        simp [hge]
      rw [hshift_coeff]
      by_cases hik : i = k
      · rw [hik]
        have hkd : k - (k - d) = d := by omega
        rw [hkd, ← hd]
        have hlc : (rpolyVal L).coeff (rpolyVal L).natDegree = 1 := hmon.coeff_natDegree
        rw [hlc, mul_one, coeff_rpolyVal]
        exact sub_self _
      · have hilt : rpolyLen cur ≤ i := by omega
        have h1 : (rpolyVal cur).coeff i = 0 := coeff_eq_zero_of_rpolyLen_le hcur hilt
        have h2 : (rpolyVal L).coeff (i - (k - d)) = 0 :=
          coeff_eq_zero_of_rpolyLen_le hL (by omega)
        rw [h1, h2, mul_zero, sub_self]

private lemma rpolyRem_iter_spec {L q : RPoly} (hL : rpolyValid L) (hq : rpolyValid q)
    (hmon : (rpolyVal L).Monic) : ∀ n : ℕ,
    let d := rpolyLen L - 1
    let res := (List.range n).foldl (fun cur _ => rpolyStep L d cur) q
    rpolyValid res ∧
      (rpolyVal L ∣ rpolyVal res ↔ rpolyVal L ∣ rpolyVal q) ∧
      rpolyLen res ≤ max d (rpolyLen q - n) := by
  intro n
  induction n with
  | zero =>
    simp [hq]
  | succ n ih =>
    rcases ih with ⟨hv, hdvd, hlen⟩
    dsimp only
    rw [List.range_succ, List.foldl_append]
    simp only [List.foldl_cons, List.foldl_nil]
    set d := rpolyLen L - 1
    rcases rpolyStep_spec hL hv hmon with ⟨hv', hdvd', hlen'⟩
    refine ⟨hv', hdvd'.trans hdvd, ?_⟩
    exact le_trans hlen' (by omega)

private def polyDivides (L q : RPoly) : Bool :=
  decide (rpolyLen (rpolyRem L q) = 0)

private lemma polyDivides_iff {L q : RPoly} (hL : rpolyValid L) (hq : rpolyValid q)
    (hmon : (rpolyVal L).Monic) :
    polyDivides L q = true ↔ rpolyVal L ∣ rpolyVal q := by
  have hLpos : 0 < rpolyLen L :=
    Nat.pos_of_ne_zero fun h0 => hmon.ne_zero ((rpolyLen_eq_zero_iff hL).mp h0)
  have hd : (rpolyVal L).natDegree = rpolyLen L - 1 := natDegree_eq_rpolyLen_sub_one hL hLpos
  rcases rpolyRem_iter_spec hL hq hmon q.length with ⟨hrem_v, hrem_dvd, hrem_len⟩
  have hqlen : rpolyLen q ≤ q.length := rpolyLen_le_length hq
  have hrem_le : rpolyLen (rpolyRem L q) ≤ rpolyLen L - 1 := by
    change rpolyLen ((List.range q.length).foldl (fun cur _ => rpolyStep L (rpolyLen L - 1) cur) q) ≤ _
    omega
  rw [polyDivides, decide_eq_true_eq, ← hrem_dvd]
  constructor
  · intro h0
    rw [(rpolyLen_eq_zero_iff hrem_v).mp h0]
    exact dvd_zero _
  · intro hdvd
    by_contra hne
    have hpos : 0 < rpolyLen (rpolyRem L q) := Nat.pos_of_ne_zero hne
    have hnz : rpolyVal (rpolyRem L q) ≠ 0 := fun h0 => hne ((rpolyLen_eq_zero_iff hrem_v).mpr h0)
    have hdeg_le := Polynomial.natDegree_le_of_dvd hdvd hnz
    have hdeg_rem := natDegree_eq_rpolyLen_sub_one hrem_v hpos
    omega

/-! ### Section 4: Computability of Polynomial Operations -/

private lemma computable_rawList : Computable rawList :=
  mapC Computable.id (computable_ratToRaw.comp snd).to₂

private lemma computable_rpolyAdd : Computable (fun pq : RPoly × RPoly => rpolyAdd pq.1 pq.2) := by
  have hlen : Computable (fun pq : RPoly × RPoly => List.range (max pq.1.length pq.2.length)) :=
    (Computable.comp Primrec.list_range.to_comp
      (Computable.comp primrec_nat_max.to_comp
        ((list_length.comp fst).pair (list_length.comp snd)))).of_eq fun _ => rfl
  have hg : Computable (fun p : (RPoly × RPoly) × ℕ =>
      rawAdd (p.1.1.getD p.2 rawZero) (p.1.2.getD p.2 rawZero)) := by
    have h1 : Computable (fun p : (RPoly × RPoly) × ℕ => p.1.1.getD p.2 rawZero) :=
      (Primrec.list_getD rawZero).to_comp.comp (fst.comp fst) snd
    have h2 : Computable (fun p : (RPoly × RPoly) × ℕ => p.1.2.getD p.2 rawZero) :=
      (Primrec.list_getD rawZero).to_comp.comp (snd.comp fst) snd
    exact (Computable.comp primrec_rawAdd.to_comp (h1.pair h2)).of_eq fun _ => rfl
  exact (mapC hlen hg.to₂).of_eq fun _ => rfl

private lemma computable_rpolyNeg : Computable rpolyNeg :=
  (mapC Computable.id (Computable.comp primrec_rawNeg.to_comp snd).to₂).of_eq fun _ => rfl

private lemma computable_rpolySub : Computable (fun pq : RPoly × RPoly => rpolySub pq.1 pq.2) :=
  (Computable.comp computable_rpolyAdd (fst.pair (Computable.comp computable_rpolyNeg snd))).of_eq
    fun _ => rfl

private lemma computable_rpolyMulCoeff :
    Computable (fun x : (RPoly × RPoly) × ℕ => rpolyMulCoeff x.1.1 x.1.2 x.2) := by
  have hrange : Computable (fun x : (RPoly × RPoly) × ℕ => List.range (x.2 + 1)) :=
    (Computable.comp Primrec.list_range.to_comp
      (Primrec.nat_add.to_comp.comp snd (const 1))).of_eq fun _ => rfl
  have hb : Computable (fun y : ((RPoly × RPoly) × ℕ) × (Raw × ℕ) =>
      rawAdd y.2.1 (rawMul (y.1.1.1.getD y.2.2 rawZero) (y.1.1.2.getD (y.1.2 - y.2.2) rawZero))) := by
    have hp : Computable (fun y : ((RPoly × RPoly) × ℕ) × (Raw × ℕ) =>
        y.1.1.1.getD y.2.2 rawZero) :=
      (Primrec.list_getD rawZero).to_comp.comp (fst.comp (fst.comp fst)) (snd.comp snd)
    have hq : Computable (fun y : ((RPoly × RPoly) × ℕ) × (Raw × ℕ) =>
        y.1.1.2.getD (y.1.2 - y.2.2) rawZero) :=
      (Primrec.list_getD rawZero).to_comp.comp
        (snd.comp (fst.comp fst))
        (Primrec.nat_sub.to_comp.comp (snd.comp fst) (snd.comp snd))
    have hm : Computable (fun y : ((RPoly × RPoly) × ℕ) × (Raw × ℕ) =>
        rawMul (y.1.1.1.getD y.2.2 rawZero) (y.1.1.2.getD (y.1.2 - y.2.2) rawZero)) :=
      (Computable.comp primrec_rawMul.to_comp (hp.pair hq)).of_eq fun _ => rfl
    exact (Computable.comp primrec_rawAdd.to_comp ((fst.comp snd).pair hm)).of_eq fun _ => rfl
  exact (foldlC hrange (const rawZero) hb.to₂).of_eq fun _ => rfl

private lemma computable_rpolyMul : Computable (fun pq : RPoly × RPoly => rpolyMul pq.1 pq.2) := by
  have hrange : Computable (fun pq : RPoly × RPoly => List.range (pq.1.length + pq.2.length)) :=
    (Computable.comp Primrec.list_range.to_comp
      (Primrec.nat_add.to_comp.comp (list_length.comp fst) (list_length.comp snd))).of_eq
      fun _ => rfl
  exact (mapC hrange computable_rpolyMulCoeff.to₂).of_eq fun _ => rfl

private lemma computable_rpolyPow : Computable (fun pn : RPoly × ℕ => rpolyPow pn.1 pn.2) := by
  have hrange : Computable (fun pn : RPoly × ℕ => List.range pn.2) :=
    (Computable.comp Primrec.list_range.to_comp snd).of_eq fun _ => rfl
  have hb : Computable (fun y : (RPoly × ℕ) × (RPoly × ℕ) => rpolyMul y.2.1 y.1.1) :=
    (Computable.comp computable_rpolyMul ((fst.comp snd).pair (fst.comp fst))).of_eq fun _ => rfl
  exact (foldlC hrange (const [rawOne]) hb.to₂).of_eq fun _ => rfl

private lemma computable_rpolyLen : Computable rpolyLen := by
  have hrange : Computable (fun p : RPoly => List.range p.length) :=
    (Computable.comp Primrec.list_range.to_comp list_length).of_eq fun _ => rfl
  have hb : Computable (fun y : RPoly × (ℕ × ℕ) =>
      if rawIsZero (y.1.getD y.2.2 rawZero) = true then y.2.1 else y.2.2 + 1) := by
    have hcond : Computable (fun y : RPoly × (ℕ × ℕ) => rawIsZero (y.1.getD y.2.2 rawZero)) :=
      (Computable.comp primrec_rawIsZero.to_comp
        ((Primrec.list_getD rawZero).to_comp.comp fst (snd.comp snd))).of_eq fun _ => rfl
    have ht : Computable (fun y : RPoly × (ℕ × ℕ) => y.2.1) := fst.comp snd
    have hf : Computable (fun y : RPoly × (ℕ × ℕ) => y.2.2 + 1) :=
      Primrec.nat_add.to_comp.comp (snd.comp snd) (const 1)
    exact condC hcond ht hf
  exact (foldlC hrange (const 0) hb.to₂).of_eq fun _ => rfl

private lemma computable_rpolyShiftScale :
    Computable (fun x : (Raw × ℕ) × RPoly => rpolyShiftScale x.1.1 x.1.2 x.2) := by
  have hzeros : Computable (fun x : (Raw × ℕ) × RPoly =>
      (List.range x.1.2).map (fun _ => rawZero)) :=
    mapC (Computable.comp Primrec.list_range.to_comp (snd.comp fst)) (const rawZero).to₂
  have hscale : Computable (fun x : (Raw × ℕ) × RPoly => x.2.map (rawMul x.1.1)) :=
    mapC snd ((Computable.comp primrec_rawMul.to_comp
      ((fst.comp (fst.comp fst)).pair snd)).of_eq fun _ => rfl).to₂
  exact (Primrec.list_append.to_comp.comp hzeros hscale).of_eq fun _ => rfl

private lemma computable_rpolyStep :
    Computable (fun x : (RPoly × ℕ) × RPoly => rpolyStep x.1.1 x.1.2 x.2) := by
  have hlen : Computable (fun x : (RPoly × ℕ) × RPoly => rpolyLen x.2) :=
    (Computable.comp computable_rpolyLen snd).of_eq fun _ => rfl
  have hcond : Computable (fun x : (RPoly × ℕ) × RPoly => decide (rpolyLen x.2 ≤ x.1.2)) :=
    (Computable.comp primrec_nat_ble.to_comp (hlen.pair (snd.comp fst))).of_eq fun _ => rfl
  have hk : Computable (fun x : (RPoly × ℕ) × RPoly => rpolyLen x.2 - 1) :=
    Primrec.nat_sub.to_comp.comp hlen (const 1)
  have hc : Computable (fun x : (RPoly × ℕ) × RPoly => x.2.getD (rpolyLen x.2 - 1) rawZero) :=
    (Primrec.list_getD rawZero).to_comp.comp snd hk
  have hs : Computable (fun x : (RPoly × ℕ) × RPoly => rpolyLen x.2 - 1 - x.1.2) :=
    Primrec.nat_sub.to_comp.comp hk (snd.comp fst)
  have hshift : Computable (fun x : (RPoly × ℕ) × RPoly =>
      rpolyShiftScale (x.2.getD (rpolyLen x.2 - 1) rawZero) (rpolyLen x.2 - 1 - x.1.2) x.1.1) :=
    (Computable.comp computable_rpolyShiftScale ((hc.pair hs).pair (fst.comp fst))).of_eq
      fun _ => rfl
  have helse : Computable (fun x : (RPoly × ℕ) × RPoly =>
      rpolySub x.2 (rpolyShiftScale (x.2.getD (rpolyLen x.2 - 1) rawZero) (rpolyLen x.2 - 1 - x.1.2) x.1.1)) :=
    (Computable.comp computable_rpolySub (snd.pair hshift)).of_eq fun _ => rfl
  exact (condC hcond snd helse).of_eq fun _ => rfl

private lemma computable_rpolyRem : Computable (fun Lq : RPoly × RPoly => rpolyRem Lq.1 Lq.2) := by
  have hrange : Computable (fun Lq : RPoly × RPoly => List.range Lq.2.length) :=
    (Computable.comp Primrec.list_range.to_comp (list_length.comp snd)).of_eq fun _ => rfl
  have hb : Computable (fun y : (RPoly × RPoly) × (RPoly × ℕ) =>
      rpolyStep y.1.1 (rpolyLen y.1.1 - 1) y.2.1) := by
    have hd : Computable (fun y : (RPoly × RPoly) × (RPoly × ℕ) => rpolyLen y.1.1 - 1) :=
      Primrec.nat_sub.to_comp.comp
        ((Computable.comp computable_rpolyLen (fst.comp fst)).of_eq fun _ => rfl) (const 1)
    exact (Computable.comp computable_rpolyStep (((fst.comp fst).pair hd).pair (fst.comp snd))).of_eq
      fun _ => rfl
  exact (foldlC hrange snd hb.to₂).of_eq fun _ => rfl

private lemma computable_polyDivides :
    Computable (fun Lq : RPoly × RPoly => polyDivides Lq.1 Lq.2) :=
  (Computable.comp primrec_nat_beq.to_comp
    ((Computable.comp computable_rpolyLen computable_rpolyRem).pair (const 0))).of_eq fun _ => rfl

/-! ### Section 5: Whole-Plane Test and Correctness -/

private abbrev A := List ℚ
private abbrev P := List (A × ℕ × ℕ)

private lemma primrec_bool_not : Primrec Bool.not := by
  have h : Primrec (fun b : Bool => if b = true then false else true) :=
    Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true))
      (Primrec.const false) (Primrec.const true)
  exact h.of_eq fun b => by cases b <;> simp

private lemma allC {U V : Type} [Primcodable U] [Primcodable V] [Inhabited V]
    {l : U → List V} {g : U → V → Bool}
    (cl : Computable l) (cg : Computable₂ g) : Computable (fun u => (l u).all (g u)) := by
  have hneg : Computable (fun p : U × V => !(g p.1 p.2)) :=
    (Computable.comp primrec_bool_not.to_comp cg).of_eq fun _ => rfl
  have hany : Computable (fun u => (l u).any (fun v => !(g u v))) := anyC cl hneg.to₂
  refine (Computable.comp primrec_bool_not.to_comp hany).of_eq fun u => ?_
  induction l u with
  | nil => rfl
  | cons a t ih =>
    simp only [List.any_cons, List.all_cons, Bool.not_or, Bool.not_not]
    rw [ih]

private def coeffSum (p : P) (i j : ℕ) : RPoly :=
  p.foldl
    (fun acc t => if decide (t.2.1 = i) && decide (t.2.2 = j) then rpolyAdd acc (rawList t.1) else acc)
    []

private def polyIsZero (L : RPoly) (p : P) : Bool :=
  p.all fun t => polyDivides L (coeffSum p t.2.1 t.2.2)

private def decideWholePlane (input : A × List P) : Bool :=
  let L := rawList input.1
  input.2.all fun p => polyIsZero L p

private lemma computable_coeffSum :
    Computable (fun x : P × ℕ × ℕ => coeffSum x.1 x.2.1 x.2.2) := by
  have hb : Computable (fun y : (P × ℕ × ℕ) × (RPoly × (A × ℕ × ℕ)) =>
      if (decide (y.2.2.2.1 = y.1.2.1) && decide (y.2.2.2.2 = y.1.2.2)) = true then
        rpolyAdd y.2.1 (rawList y.2.2.1)
      else y.2.1) := by
    have hc1 : Computable (fun y : (P × ℕ × ℕ) × (RPoly × (A × ℕ × ℕ)) =>
        decide (y.2.2.2.1 = y.1.2.1)) :=
      (Computable.comp primrec_nat_beq.to_comp
        ((fst.comp (snd.comp (snd.comp snd))).pair (fst.comp (snd.comp fst)))).of_eq fun _ => rfl
    have hc2 : Computable (fun y : (P × ℕ × ℕ) × (RPoly × (A × ℕ × ℕ)) =>
        decide (y.2.2.2.2 = y.1.2.2)) :=
      (Computable.comp primrec_nat_beq.to_comp
        ((snd.comp (snd.comp (snd.comp snd))).pair (snd.comp (snd.comp fst)))).of_eq fun _ => rfl
    have hcond : Computable (fun y : (P × ℕ × ℕ) × (RPoly × (A × ℕ × ℕ)) =>
        decide (y.2.2.2.1 = y.1.2.1) && decide (y.2.2.2.2 = y.1.2.2)) :=
      (Computable.comp primrec_bool_and.to_comp (hc1.pair hc2)).of_eq fun _ => rfl
    have hr : Computable (fun y : (P × ℕ × ℕ) × (RPoly × (A × ℕ × ℕ)) => rawList y.2.2.1) :=
      (Computable.comp computable_rawList (fst.comp (snd.comp snd))).of_eq fun _ => rfl
    have ht : Computable (fun y : (P × ℕ × ℕ) × (RPoly × (A × ℕ × ℕ)) =>
        rpolyAdd y.2.1 (rawList y.2.2.1)) :=
      (Computable.comp computable_rpolyAdd ((fst.comp snd).pair hr)).of_eq fun _ => rfl
    have hf : Computable (fun y : (P × ℕ × ℕ) × (RPoly × (A × ℕ × ℕ)) => y.2.1) := fst.comp snd
    exact condC hcond ht hf
  exact (foldlC fst (const []) hb.to₂).of_eq fun _ => rfl

private lemma computable_polyIsZero :
    Computable (fun Lp : RPoly × P => polyIsZero Lp.1 Lp.2) := by
  have hcs : Computable (fun y : (RPoly × P) × (A × ℕ × ℕ) =>
      coeffSum y.1.2 y.2.2.1 y.2.2.2) :=
    (Computable.comp computable_coeffSum
      ((snd.comp fst).pair (snd.comp snd))).of_eq fun _ => rfl
  have hg : Computable (fun y : (RPoly × P) × (A × ℕ × ℕ) =>
      polyDivides y.1.1 (coeffSum y.1.2 y.2.2.1 y.2.2.2)) :=
    (Computable.comp computable_polyDivides ((fst.comp fst).pair hcs)).of_eq fun _ => rfl
  exact (allC snd hg.to₂).of_eq fun _ => rfl

private lemma computable_decideWholePlane : Computable decideWholePlane := by
  have hL : Computable (fun y : (A × List P) × P => rawList y.1.1) :=
    (Computable.comp computable_rawList (fst.comp fst)).of_eq fun _ => rfl
  have hg : Computable (fun y : (A × List P) × P => polyIsZero (rawList y.1.1) y.2) :=
    (Computable.comp computable_polyIsZero (hL.pair snd)).of_eq fun _ => rfl
  exact (allC snd hg.to₂).of_eq fun _ => rfl

private noncomputable def asPolyX {K : Type} [Field K] [NumberField K] (a : K) (j : ℕ) (p : P) :
    Polynomial K :=
  (p.map (fun t =>
    if t.2.2 = j then
      Polynomial.C (Polynomial.aeval a (rpolyVal (rawList t.1))) * Polynomial.X ^ t.2.1
    else 0)).sum

private noncomputable def asPolyY {K : Type} [Field K] [NumberField K] (a : K) (x : K) (p : P) :
    Polynomial K :=
  (p.map (fun t =>
    Polynomial.C (Polynomial.aeval a (rpolyVal (rawList t.1)) * x ^ t.2.1) *
      Polynomial.X ^ t.2.2)).sum

private lemma eval_asPolyY {K : Type} [Field K] [NumberField K] (a x y : K) (p : P) :
    Polynomial.eval y (asPolyY a x p) =
      (p.map (fun t =>
        Polynomial.aeval a (rpolyVal (rawList t.1)) * x ^ t.2.1 * y ^ t.2.2)).sum := by
  induction p with
  | nil => simp [asPolyY]
  | cons t ts ih =>
    simp only [asPolyY, List.map_cons, List.sum_cons, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    exact congrArg _ ih

private lemma coeff_asPolyY {K : Type} [Field K] [NumberField K] (a x : K) (j : ℕ) (p : P) :
    (asPolyY a x p).coeff j = Polynomial.eval x (asPolyX a j p) := by
  induction p with
  | nil => simp [asPolyY, asPolyX]
  | cons t ts ih =>
    simp only [asPolyY, asPolyX, List.map_cons, List.sum_cons, Polynomial.coeff_add,
      Polynomial.eval_add]
    change _ + (asPolyY a x ts).coeff j = _ + Polynomial.eval x (asPolyX a j ts)
    rw [ih]
    congr 1
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases h : t.2.2 = j
    · subst h
      simp [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]
    · have h' : j ≠ t.2.2 := fun heq => h heq.symm
      simp [h, h']

private lemma coeffSum_foldl_spec {K : Type} [Field K] [NumberField K] (a : K) (i j : ℕ) :
    ∀ (p : P) (acc : RPoly), rpolyValid acc →
      let res := p.foldl
        (fun acc t => if decide (t.2.1 = i) && decide (t.2.2 = j) then rpolyAdd acc (rawList t.1) else acc)
        acc
      rpolyValid res ∧
        Polynomial.aeval a (rpolyVal res) =
          Polynomial.aeval a (rpolyVal acc) + (asPolyX a j p).coeff i := by
  intro p
  induction p with
  | nil =>
    intro acc hacc
    exact ⟨hacc, by simp [asPolyX]⟩
  | cons t ts ih =>
    intro acc hacc
    dsimp only
    simp only [List.foldl_cons, asPolyX, List.map_cons, List.sum_cons, Polynomial.coeff_add]
    by_cases hij : t.2.1 = i ∧ t.2.2 = j
    · rcases hij with ⟨hi, hj⟩
      have hcond : (decide (t.2.1 = i) && decide (t.2.2 = j)) = true := by simp [hi, hj]
      simp only [hcond, ↓reduceIte]
      have hnxt := rpolyValid_add hacc (rpolyValid_rawList t.1)
      rcases ih _ hnxt with ⟨hv, hval⟩
      refine ⟨hv, ?_⟩
      rw [hval, rpolyVal_add hacc (rpolyValid_rawList t.1), map_add, add_assoc]
      congr 1
      simp only [hj, ↓reduceIte, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hi, mul_one]
      rfl
    · have hcond : (decide (t.2.1 = i) && decide (t.2.2 = j)) = false := by
        cases h1 : decide (t.2.1 = i) <;> cases h2 : decide (t.2.2 = j) <;> simp_all
      simp only [hcond, Bool.false_eq_true, ↓reduceIte]
      rcases ih acc hacc with ⟨hv, hval⟩
      refine ⟨hv, ?_⟩
      rw [hval]
      have hterm0 : (if t.2.2 = j then
          Polynomial.C (Polynomial.aeval a (rpolyVal (rawList t.1))) * Polynomial.X ^ t.2.1
        else 0).coeff i = 0 := by
        by_cases hj : t.2.2 = j
        · have hi : i ≠ t.2.1 := fun h => hij ⟨h.symm, hj⟩
          simp [hj, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hi]
        · simp [hj]
      rw [hterm0, zero_add]
      rfl

private lemma coeffSum_spec {K : Type} [Field K] [NumberField K] (a : K) (p : P) (i j : ℕ) :
    rpolyValid (coeffSum p i j) ∧
      Polynomial.aeval a (rpolyVal (coeffSum p i j)) = (asPolyX a j p).coeff i := by
  have hnil : rpolyValid ([] : RPoly) := fun _ h => nomatch h
  rcases coeffSum_foldl_spec a i j p [] hnil with ⟨hv, hval⟩
  refine ⟨hv, ?_⟩
  simpa [coeffSum, rpolyVal] using hval

private lemma coeff_asPolyX_eq_zero_of_not_mem {K : Type} [Field K] [NumberField K] (a : K)
    (p : P) (i j : ℕ) (hnot : ∀ t ∈ p, ¬ (t.2.1 = i ∧ t.2.2 = j)) :
    (asPolyX a j p).coeff i = 0 := by
  induction p with
  | nil => simp [asPolyX]
  | cons t ts ih =>
    simp only [asPolyX, List.map_cons, List.sum_cons, Polynomial.coeff_add]
    have hts : (asPolyX a j ts).coeff i = 0 :=
      ih fun s hs => hnot s (List.mem_cons_of_mem t hs)
    change _ + (asPolyX a j ts).coeff i = 0
    rw [hts]
    have hnot_t := hnot t List.mem_cons_self
    by_cases hj : t.2.2 = j
    · have hi : i ≠ t.2.1 := fun h => hnot_t ⟨h.symm, hj⟩
      simp [hj, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hi]
    · simp [hj]

private lemma poly_eq_zero_of_eval_zero {K : Type} [Field K] [Infinite K] (f : Polynomial K)
    (hf : ∀ x : K, Polynomial.eval x f = 0) : f = 0 := by
  classical
  by_contra hne
  obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset f.roots.toFinset
  have hroot : x ∈ f.roots := (Polynomial.mem_roots hne).mpr (hf x)
  exact hx (Multiset.mem_toFinset.mpr hroot)

end FieldWholePlaneTestAux

theorem Conjectures.CenterManuscripts.FieldWholePlaneTest : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A × List P → Bool, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ S : List P, let X := {u : K × K | ∀ p ∈ S, u ∈ Z a p}; (f (l,S) = true ↔ X = Set.univ)) := by
  classical
  refine ⟨FieldWholePlaneTestAux.decideWholePlane,
    FieldWholePlaneTestAux.computable_decideWholePlane, ?_⟩
  intro K _ _ a l hvalid S
  dsimp only at hvalid ⊢
  rcases hvalid with ⟨hmin, _⟩
  have hmon : (FieldWholePlaneTestAux.rpolyVal (FieldWholePlaneTestAux.rawList l)).Monic := by
    rw [FieldWholePlaneTestAux.rpolyVal_rawList, ← hmin]
    exact minpoly.monic (Algebra.IsIntegral.isIntegral a)
  have hL_v := FieldWholePlaneTestAux.rpolyValid_rawList l
  have hdiv_zero : ∀ q : FieldWholePlaneTestAux.RPoly,
      FieldWholePlaneTestAux.rpolyValid q →
      (FieldWholePlaneTestAux.polyDivides (FieldWholePlaneTestAux.rawList l) q = true ↔
        Polynomial.aeval a (FieldWholePlaneTestAux.rpolyVal q) = 0) := by
    intro q hq
    rw [FieldWholePlaneTestAux.polyDivides_iff hL_v hq hmon,
      FieldWholePlaneTestAux.rpolyVal_rawList, ← hmin, minpoly.dvd_iff]
  have hp_iff : ∀ p : FieldWholePlaneTestAux.P,
      FieldWholePlaneTestAux.polyIsZero (FieldWholePlaneTestAux.rawList l) p = true ↔
        ∀ x y : K, (p.map (fun t =>
          Polynomial.aeval a ((t.1.zipIdx.map (fun s => Polynomial.C s.1 * Polynomial.X ^ s.2 : ℚ × ℕ → Polynomial ℚ)).sum) *
            x ^ t.2.1 * y ^ t.2.2)).sum = 0 := by
    intro p
    simp only [FieldWholePlaneTestAux.polyIsZero, List.all_eq_true]
    constructor
    · intro hall x y
      have heval := FieldWholePlaneTestAux.eval_asPolyY a x y p
      have hzeroY : FieldWholePlaneTestAux.asPolyY a x p = 0 := by
        ext j
        rw [Polynomial.coeff_zero, FieldWholePlaneTestAux.coeff_asPolyY]
        have hzeroX : FieldWholePlaneTestAux.asPolyX a j p = 0 := by
          ext i
          rw [Polynomial.coeff_zero]
          by_cases hmem : ∃ t ∈ p, t.2.1 = i ∧ t.2.2 = j
          · rcases hmem with ⟨t, ht, hi, hj⟩
            have hdiv := hall t ht
            rcases FieldWholePlaneTestAux.coeffSum_spec a p t.2.1 t.2.2 with ⟨hv, hval⟩
            have h0 := (hdiv_zero _ hv).mp hdiv
            rw [hval, hi, hj] at h0
            exact h0
          · push Not at hmem
            exact FieldWholePlaneTestAux.coeff_asPolyX_eq_zero_of_not_mem a p i j
              fun t ht ⟨hi, hj⟩ => hmem t ht hi hj
        rw [hzeroX, Polynomial.eval_zero]
      rw [hzeroY, Polynomial.eval_zero] at heval
      simpa only [FieldWholePlaneTestAux.rpolyVal_rawList] using heval.symm
    · intro hall t ht
      rcases FieldWholePlaneTestAux.coeffSum_spec a p t.2.1 t.2.2 with ⟨hv, hval⟩
      rw [hdiv_zero _ hv, hval]
      have hzeroX : FieldWholePlaneTestAux.asPolyX a t.2.2 p = 0 := by
        apply FieldWholePlaneTestAux.poly_eq_zero_of_eval_zero
        intro x
        rw [← FieldWholePlaneTestAux.coeff_asPolyY]
        have hzeroY : FieldWholePlaneTestAux.asPolyY a x p = 0 := by
          apply FieldWholePlaneTestAux.poly_eq_zero_of_eval_zero
          intro y
          rw [FieldWholePlaneTestAux.eval_asPolyY]
          simpa only [FieldWholePlaneTestAux.rpolyVal_rawList] using hall x y
        rw [hzeroY, Polynomial.coeff_zero]
      rw [hzeroX, Polynomial.coeff_zero]
  simp only [FieldWholePlaneTestAux.decideWholePlane, List.all_eq_true, Set.eq_univ_iff_forall,
    Set.mem_ofPred_eq]
  constructor
  · intro h u p hp
    exact (hp_iff p).mp (h p hp) u.1 u.2
  · intro h p hp
    exact (hp_iff p).mpr fun x y => h (x, y) p hp
