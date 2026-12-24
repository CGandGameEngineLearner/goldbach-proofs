import Mathlib

namespace FieldGeometricFactorTestAux

open scoped Classical

abbrev AType := List ℚ
abbrev PType := List (AType × ℕ × ℕ)
abbrev Frac := ℤ × ℕ
abbrev Monom := List ℕ
abbrev SPoly := List (Frac × Monom)
abbrev PFType := List (List Frac × ℕ × ℕ)

/-! ## Section 1: Primrec integer arithmetic and Computable Rat-to-Frac conversion -/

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

lemma primrec_bool_not : Primrec (fun a : Bool => !a) :=
  (Primrec.ite (Primrec.eq.comp Primrec.id (Primrec.const true)) (Primrec.const false) (Primrec.const true)).of_eq
    fun a => by cases a <;> rfl

lemma primrec_decide {α : Type} [Primcodable α] {p : α → Prop} [DecidablePred p]
    (hp : PrimrecPred p) : Primrec (fun x => decide (p x)) :=
  (Primrec.ite hp (Primrec.const true) (Primrec.const false)).of_eq fun x => by
    by_cases h : p x <;> simp [h]

lemma pos_coprime_iff_all (a b : ℕ) :
    (0 < b ∧ a.Coprime b) ↔
      (0 < b ∧ (List.range (b + 1)).all (fun d => !decide (2 ≤ d ∧ a % d = 0 ∧ b % d = 0)) = true) := by
  simp only [List.all_eq_true, List.mem_range, Bool.not_eq_true', decide_eq_false_iff_not]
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
    exact hall g (by omega) ⟨by omega, Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b),
      Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b)⟩

lemma primrec_pos_coprime : PrimrecRel (fun a b : ℕ => 0 < b ∧ a.Coprime b) := by
  have hbad : PrimrecPred (fun t : (ℕ × ℕ) × ℕ =>
      2 ≤ t.2 ∧ t.1.1 % t.2 = 0 ∧ t.1.2 % t.2 = 0) :=
    PrimrecPred.and (Primrec.nat_le.comp (Primrec.const 2) Primrec.snd)
      (PrimrecPred.and
        (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) Primrec.snd) (Primrec.const 0))
        (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) Primrec.snd) (Primrec.const 0)))
  have hall : Primrec (fun p : ℕ × ℕ =>
      (List.range (p.2 + 1)).all (fun d => !decide (2 ≤ d ∧ p.1 % d = 0 ∧ p.2 % d = 0))) :=
    Primrec.list_all
      (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      (primrec_bool_not.comp (primrec_decide hbad))
  have hboth : PrimrecPred (fun p : ℕ × ℕ =>
      0 < p.2 ∧ (List.range (p.2 + 1)).all (fun d => !decide (2 ≤ d ∧ p.1 % d = 0 ∧ p.2 % d = 0)) = true) :=
    PrimrecPred.and (Primrec.nat_lt.comp (Primrec.const 0) Primrec.snd)
      (Primrec.eq.comp hall (Primrec.const true))
  exact hboth.of_eq fun p => (pos_coprime_iff_all p.1 p.2).symm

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

lemma mkRatSafe_rat (q : ℚ) : mkRatSafe (q.num, q.den) = q := by
  have h : 0 < q.den ∧ q.num.natAbs.Coprime q.den := ⟨q.pos, q.reduced⟩
  unfold mkRatSafe
  split_ifs with h'
  · cases q; rfl
  · exact absurd h h'

lemma countP_eq_foldl {α : Type} (l : List α) (p : α → Bool) :
    l.countP p = l.foldl (fun acc x => if p x then acc + 1 else acc) 0 := by
  have gen : ∀ (l : List α) (acc : ℕ),
      l.foldl (fun a x => if p x then a + 1 else a) acc = acc + l.countP p := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.countP_cons]
      rw [ih]
      cases p hd <;> simp <;> omega
  simpa using (gen l 0).symm

lemma rat_encode_eq_foldl (q : ℚ) :
    @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable q =
      (List.range (@Encodable.encode ℚ Rat.instEncodable q)).foldl
        (fun acc n => if n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) then acc + 1 else acc) 0 := by
  let _ := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
  have hrfl : @Encodable.encode ℚ (inferInstance : Primcodable ℚ).toEncodable q =
      (List.range (@Encodable.encode ℚ Rat.instEncodable q)).countP
        (fun n => @decide (n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable))
          (@Encodable.decidableRangeEncode ℚ Rat.instEncodable n)) := rfl
  rw [hrfl, countP_eq_foldl]
  congr 1
  funext acc n
  by_cases hn : n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) <;> simp [hn]

lemma primrec_mkRatSafe : Primrec mkRatSafe := by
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
  have hstep : Primrec₂ (fun (_ : ℕ) (t : ℕ × ℕ) =>
      if t.2 ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) then t.1 + 1 else t.1) :=
    Primrec.ite (primrec_rat_range.comp (Primrec.snd.comp Primrec.snd))
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.fst.comp Primrec.snd)
  have hcnt : Primrec (fun m : ℕ =>
      (List.range m).foldl
        (fun acc n => if n ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) then acc + 1 else acc) 0) :=
    Primrec.list_foldl Primrec.list_range (Primrec.const 0) hstep
  exact (hcnt.comp hraw).of_eq fun p => (rat_encode_eq_foldl (mkRatSafe p)).symm

def ofRat (q : ℚ) : Frac := (q.num, q.den - 1)

lemma computable_ofRat : Computable ofRat := by
  let decPair : ℕ → ℤ × ℕ := fun n => (Encodable.decode (α := ℤ × ℕ) n).getD (0, 1)
  have hdec : Primrec decPair :=
    (Primrec.option_getD.comp Primrec.decode (Primrec.const (0, 1)))
  let test : ℚ → ℕ → Bool := fun q n =>
    let p := decPair n
    decide ((0 < p.2 ∧ p.1.natAbs.Coprime p.2) ∧ mkRatSafe p = q)
  have htest : Primrec₂ test := by
    refine primrec_decide ?_
    have hp : Primrec (fun t : ℚ × ℕ => decPair t.2) := hdec.comp Primrec.snd
    refine PrimrecPred.and
      (primrec_pos_coprime.comp (primrec_int_natAbs.comp (Primrec.fst.comp hp)) (Primrec.snd.comp hp))
      (Primrec.eq.comp (primrec_mkRatSafe.comp hp) Primrec.fst)
  have hout : Primrec (fun t : ℚ × ℕ => ((decPair t.2).1, (decPair t.2).2 - 1)) :=
    Primrec.pair (Primrec.fst.comp (hdec.comp Primrec.snd))
      (Primrec.nat_sub.comp (Primrec.snd.comp (hdec.comp Primrec.snd)) (Primrec.const 1))
  have hpart : Partrec (fun q : ℚ => (Nat.rfind (fun n => test q n)).map (fun n => ((decPair n).1, (decPair n).2 - 1))) :=
    (Partrec.rfind htest.to_comp.partrec₂).map hout.to_comp.to₂
  change Partrec (fun q : ℚ => Part.some (ofRat q))
  refine hpart.of_eq fun q => ?_
  have hdec_enc : decPair (Encodable.encode (q.num, q.den)) = (q.num, q.den) := by
    show (Encodable.decode (α := ℤ × ℕ) (Encodable.encode (q.num, q.den))).getD (0, 1) = (q.num, q.den)
    rw [Encodable.encodek]
    rfl
  have hex : test q (Encodable.encode (q.num, q.den)) = true := by
    change decide ((0 < (decPair (Encodable.encode (q.num, q.den))).2 ∧
      (decPair (Encodable.encode (q.num, q.den))).1.natAbs.Coprime
        (decPair (Encodable.encode (q.num, q.den))).2) ∧
      mkRatSafe (decPair (Encodable.encode (q.num, q.den))) = q) = true
    rw [hdec_enc, decide_eq_true_eq]
    exact ⟨⟨q.pos, q.reduced⟩, mkRatSafe_rat q⟩
  obtain ⟨n, hn, _⟩ := Nat.rfind_min' (p := fun n => test q n) (m := Encodable.encode (q.num, q.den)) hex
  have hspec : test q n = true := (Part.mem_some_iff.mp (Nat.rfind_spec hn)).symm
  simp only [test, decide_eq_true_eq] at hspec
  rcases hspec with ⟨⟨hpos, hcop⟩, hmk⟩
  have hqeq : (decPair n).1 = q.num ∧ (decPair n).2 = q.den := by
    unfold mkRatSafe at hmk
    have hcond : 0 < (decPair n).2 ∧ (decPair n).1.natAbs.Coprime (decPair n).2 := ⟨hpos, hcop⟩
    split_ifs at hmk
    exact ⟨congrArg Rat.num hmk, congrArg Rat.den hmk⟩
  have hmem : ofRat q ∈ (Nat.rfind (fun n => test q n)).map (fun n => ((decPair n).1, (decPair n).2 - 1)) := by
    have hm := Part.mem_map (fun n => ((decPair n).1, (decPair n).2 - 1)) hn
    have heq : ((decPair n).1, (decPair n).2 - 1) = ofRat q := by simp [ofRat, hqeq.1, hqeq.2]
    rwa [heq] at hm
  exact Part.eq_some_iff.mpr hmem

lemma computable_list_map {α β γ : Type} [Primcodable α] [Primcodable β] [Primcodable γ]
    [Inhabited β] {f : α → List β} {g : α → β → γ}
    (hf : Computable f) (hg : Computable₂ g) :
    Computable (fun x => (f x).map (g x)) := by
  let rev := fun x => (f x).reverse
  have hrev : Computable rev := Computable.list_reverse.comp hf
  let step : α → ℕ × List γ → List γ := fun x t => g x ((rev x).getD t.1 default) :: t.2
  have hstep : Computable₂ step := by
    have hget : Computable (fun p : α × (ℕ × List γ) => (rev p.1).getD p.2.1 default) :=
      (Primrec.list_getD default).to_comp.comp (hrev.comp Computable.fst)
        (Computable.fst.comp Computable.snd)
    exact (Computable.list_cons.comp (hg.comp Computable.fst hget)
      (Computable.snd.comp Computable.snd)).to₂
  refine (Computable.nat_rec (Computable.list_length.comp hrev) (Computable.const []) hstep).of_eq fun x => ?_
  have aux : ∀ k ≤ (rev x).length,
      Nat.rec (motive := fun _ => List γ) [] (fun n acc => step x (n, acc)) k =
        (((rev x).take k).reverse).map (g x) := by
    intro k
    induction k with
    | zero => intro _; simp
    | succ k ih =>
      intro hk
      have hlt : k < (rev x).length := hk
      simp only [step]
      rw [ih (Nat.le_of_lt hlt)]
      rw [List.take_succ_eq_append_getElem hlt, List.reverse_append, List.reverse_singleton,
        List.singleton_append, List.map_cons]
      have hgd : (rev x).getD k default = (rev x)[k] := by
        simp [List.getD_eq_getElem?_getD, hlt]
      rw [hgd]
  rw [aux (rev x).length le_rfl, List.take_length]
  simp [rev]

def convA (v : AType) : List Frac := v.map ofRat

def convP (p : PType) : PFType := p.map (fun t => (convA t.1, t.2))

lemma computable_convA : Computable convA :=
  computable_list_map Computable.id (computable_ofRat.comp Computable.snd).to₂

lemma computable_convP : Computable convP :=
  computable_list_map Computable.id
    ((computable_convA.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)).to₂

/-! ## Section 2: Unreduced fraction and sparse multivariate Q-polynomial engine -/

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

def spEvalUnivF (v : List Frac) (A : SPoly) : SPoly :=
  ((List.range v.length).map (fun k => spScale (v.getD k fracZero) (spPow A k))).flatten

def spCoeffIJ (p : PFType) (i j : ℕ) : SPoly :=
  (p.map (fun t => if t.2.1 = i ∧ t.2.2 = j then spOfListF t.1 else [])).flatten

def spOfPF (p : PFType) : SPoly :=
  (p.map (fun t => spMul (spOfListF t.1) [(fracOne, [0, t.2.1, t.2.2])])).flatten

def spOfPFSub (p : PFType) (A : SPoly) : SPoly :=
  (p.map (fun t => spMul (spEvalUnivF t.1 A) [(fracOne, [0, t.2.1, t.2.2])])).flatten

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

lemma primrec_spVar : Primrec spVar :=
  Primrec.list_cons.comp
    (Primrec.pair (Primrec.const fracOne) primrec_monVar)
    (Primrec.const [])

lemma primrec_spOfListF : Primrec spOfListF :=
  Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
    (Primrec.pair
      ((Primrec.list_getD fracZero).comp Primrec.fst Primrec.snd)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))

lemma primrec_spEvalUnivF : Primrec₂ spEvalUnivF :=
  Primrec.list_flatten.comp <|
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (primrec_spScale.comp
        ((Primrec.list_getD fracZero).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (primrec_spPow.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma primrec_spCoeffIJ : Primrec (fun x : PFType × ℕ × ℕ => spCoeffIJ x.1 x.2.1 x.2.2) := by
  have hcond : PrimrecPred (fun u : (PFType × ℕ × ℕ) × (List Frac × ℕ × ℕ) =>
      u.2.2.1 = u.1.2.1 ∧ u.2.2.2 = u.1.2.2) :=
    PrimrecPred.and
      (Primrec.eq.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
      (Primrec.eq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
        (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
  exact Primrec.list_flatten.comp <|
    Primrec.list_map Primrec.fst
      (Primrec.ite hcond
        (primrec_spOfListF.comp (Primrec.fst.comp Primrec.snd))
        (Primrec.const []))

lemma primrec_spOfPF : Primrec spOfPF := by
  have hmon : Primrec (fun t : List Frac × ℕ × ℕ => [(fracOne, [0, t.2.1, t.2.2])]) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const fracOne)
        (Primrec.list_cons.comp (Primrec.const 0)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))))
      (Primrec.const [])
  exact Primrec.list_flatten.comp <|
    Primrec.list_map Primrec.id
      (primrec_spMul.comp (primrec_spOfListF.comp (Primrec.fst.comp Primrec.snd))
        (hmon.comp Primrec.snd))

lemma primrec_spOfPFSub : Primrec₂ spOfPFSub := by
  have hmon : Primrec (fun t : List Frac × ℕ × ℕ => [(fracOne, [0, t.2.1, t.2.2])]) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const fracOne)
        (Primrec.list_cons.comp (Primrec.const 0)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))))
      (Primrec.const [])
  exact Primrec.list_flatten.comp <|
    Primrec.list_map Primrec.fst
      (primrec_spMul.comp
        (primrec_spEvalUnivF.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
        (hmon.comp Primrec.snd))

/-! ## Section 3: True and False certificate checkers + Primrec -/

def uIdx (d1 a b : ℕ) : ℕ := 1 + a * (d1 + 1) + b
def vIdx (d1 d2 c e : ℕ) : ℕ := 1 + (d1 + 1) * (d1 + 1) + c * (d2 + 1) + e

lemma uIdx_ne_zero (d1 a b : ℕ) : uIdx d1 a b ≠ 0 := by unfold uIdx; omega
lemma vIdx_ne_zero (d1 d2 c e : ℕ) : vIdx d1 d2 c e ≠ 0 := by unfold vIdx; omega

lemma uIdx_lt_vIdx (d1 d2 a b c e : ℕ) (ha : a ≤ d1) (hb : b ≤ d1) :
    uIdx d1 a b < vIdx d1 d2 c e := by
  unfold uIdx vIdx
  have h1 : a * (d1 + 1) + b < (d1 + 1) * (d1 + 1) := by
    have : a * (d1 + 1) ≤ d1 * (d1 + 1) := Nat.mul_le_mul_right _ ha
    nlinarith
  omega

lemma uIdx_inj {d1 a1 b1 a2 b2 : ℕ} (hb1 : b1 ≤ d1) (hb2 : b2 ≤ d1)
    (h : uIdx d1 a1 b1 = uIdx d1 a2 b2) : a1 = a2 ∧ b1 = b2 := by
  unfold uIdx at h
  have h1 : (d1 + 1) * a1 + b1 = (d1 + 1) * a2 + b2 := by
    have : a1 * (d1 + 1) + b1 = a2 * (d1 + 1) + b2 := by omega
    linarith
  have hq : ((d1 + 1) * a1 + b1) / (d1 + 1) = ((d1 + 1) * a2 + b2) / (d1 + 1) := by rw [h1]
  have hr : ((d1 + 1) * a1 + b1) % (d1 + 1) = ((d1 + 1) * a2 + b2) % (d1 + 1) := by rw [h1]
  have hp : 0 < d1 + 1 := Nat.succ_pos _
  rw [Nat.mul_add_div hp, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hr
  omega

lemma vIdx_inj {d1 d2 c1 e1 c2 e2 : ℕ} (he1 : e1 ≤ d2) (he2 : e2 ≤ d2)
    (h : vIdx d1 d2 c1 e1 = vIdx d1 d2 c2 e2) : c1 = c2 ∧ e1 = e2 := by
  unfold vIdx at h
  have h1 : (d2 + 1) * c1 + e1 = (d2 + 1) * c2 + e2 := by
    have : c1 * (d2 + 1) + e1 = c2 * (d2 + 1) + e2 := by omega
    linarith
  have hq : ((d2 + 1) * c1 + e1) / (d2 + 1) = ((d2 + 1) * c2 + e2) / (d2 + 1) := by rw [h1]
  have hr : ((d2 + 1) * c1 + e1) % (d2 + 1) = ((d2 + 1) * c2 + e2) % (d2 + 1) := by rw [h1]
  have hp : 0 < d2 + 1 := Nat.succ_pos _
  rw [Nat.mul_add_div hp, Nat.mul_add_div hp, Nat.div_eq_of_lt (by omega), Nat.div_eq_of_lt (by omega)] at hq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hr
  omega

def splits (d : ℕ) : List (ℕ × ℕ) :=
  ((List.range d).map (fun d1 =>
    if 1 ≤ d1 then (List.range (d1 + 1)).map (fun k => (d1, k)) else [])).flatten

def prodTerm (d d1 I J : ℕ) : SPoly :=
  let d2 := d - d1
  ((List.range (I + 1)).map (fun a =>
    ((List.range (J + 1)).map (fun b =>
      if a + b ≤ d1 ∧ (I - a) + (J - b) ≤ d2 then
        spMul (spVar (uIdx d1 a b)) (spVar (vIdx d1 d2 (I - a) (J - b)))
      else [])).flatten)).flatten

def degPairs (d : ℕ) : List (ℕ × ℕ) :=
  ((List.range (d + 1)).map (fun I =>
    ((List.range (d + 1)).map (fun J =>
      if I + J ≤ d then [(I, J)] else [])).flatten)).flatten

def sysEqs (l : List Frac) (p : PFType) (d d1 k : ℕ) : List SPoly :=
  spOfListF l ::
  spAdd (spVar (uIdx d1 k (d1 - k))) (spNeg spOne) ::
  (degPairs d).map (fun t => spAdd (prodTerm d d1 t.1 t.2) (spNeg (spCoeffIJ p t.1 t.2)))

abbrev CertTrue :=
  ((ℕ × List SPoly) × (ℕ × ℕ)) × ((SPoly × SPoly) × List (List SPoly))

def checkTrue (inp : List Frac × PFType) (ct : CertTrue) : Bool :=
  let l := inp.1
  let p := inp.2
  let d := ct.1.1.1
  let hiQ := ct.1.1.2
  let i0 := ct.1.2.1
  let j0 := ct.1.2.2
  let u0 := ct.2.1.1
  let v0 := ct.2.1.2
  let certs := ct.2.2
  let fsp := spOfListF l
  let sp := splits d
  decide (1 ≤ d) &&
  decide (hiQ.length = p.length) &&
  (List.range p.length).all (fun idx =>
    let t := p.getD idx ([], 0, 0)
    let q := hiQ.getD idx []
    if d < t.2.1 + t.2.2 then spEq (spCoeffIJ p t.2.1 t.2.2) (spMul fsp q) else true) &&
  decide (i0 + j0 = d) &&
  spEq (spAdd (spMul u0 (spCoeffIJ p i0 j0)) (spMul v0 fsp)) spOne &&
  decide (certs.length = sp.length) &&
  (List.range sp.length).all (fun idx =>
    let dk := sp.getD idx (0, 0)
    let qs := certs.getD idx []
    let eqs := sysEqs l p d dk.1 dk.2
    decide (qs.length = eqs.length) && spEq (spDot qs eqs) spOne)

abbrev CertFalse :=
  (((ℕ × List Frac) × (List Frac × SPoly)) × ((PFType × PFType) × SPoly)) ×
  (((ℕ × ℕ) × (SPoly × SPoly)) × ((ℕ × ℕ) × (SPoly × SPoly)))

def checkFalse (inp : List Frac × PFType) (cf : CertFalse) : Bool :=
  let l := inp.1
  let p := inp.2
  let m := cf.1.1.1.1
  let g := cf.1.1.1.2
  let A := cf.1.1.2.1
  let Q0 := cf.1.1.2.2
  let R := cf.1.2.1.1
  let S := cf.1.2.1.2
  let Q1 := cf.1.2.2
  let i1 := cf.2.1.1.1
  let j1 := cf.2.1.1.2
  let u1 := cf.2.1.2.1
  let v1 := cf.2.1.2.2
  let i2 := cf.2.2.1.1
  let j2 := cf.2.2.1.2
  let u2 := cf.2.2.2.1
  let v2 := cf.2.2.2.2
  let gsp := spOfListF g
  let Asp := spOfListF A
  decide (1 ≤ m) &&
  decide (g.length = m + 1) &&
  fracIsZero (fracAdd (g.getD m fracZero) (fracNeg fracOne)) &&
  spEq (spEvalUnivF l Asp) (spMul gsp Q0) &&
  spEq (spAdd (spMul (spOfPF R) (spOfPF S)) (spNeg (spOfPFSub p Asp))) (spMul gsp Q1) &&
  decide (1 ≤ i1 + j1) &&
  spEq (spAdd (spMul u1 (spCoeffIJ R i1 j1)) (spMul v1 gsp)) spOne &&
  decide (1 ≤ i2 + j2) &&
  spEq (spAdd (spMul u2 (spCoeffIJ S i2 j2)) (spMul v2 gsp)) spOne

abbrev Cert := Bool × (CertTrue × CertFalse)

def verifyF (inp : List Frac × PFType) (c : Cert) : Bool :=
  if c.1 then checkTrue inp c.2.1 else checkFalse inp c.2.2

lemma primrec_uIdx : Primrec (fun x : ℕ × ℕ × ℕ => uIdx x.1 x.2.1 x.2.2) :=
  Primrec.nat_add.comp
    (Primrec.nat_add.comp (Primrec.const 1)
      (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))))
    (Primrec.snd.comp Primrec.snd)

lemma primrec_vIdx : Primrec (fun x : ℕ × ℕ × ℕ × ℕ => vIdx x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hd1 : Primrec (fun x : ℕ × ℕ × ℕ × ℕ => x.1 + 1) :=
    Primrec.nat_add.comp Primrec.fst (Primrec.const 1)
  have hd2 : Primrec (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1 + 1) :=
    Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1)
  exact Primrec.nat_add.comp
    (Primrec.nat_add.comp
      (Primrec.nat_add.comp (Primrec.const 1) (Primrec.nat_mul.comp hd1 hd1))
      (Primrec.nat_mul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)) hd2))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

lemma primrec_splits : Primrec splits :=
  Primrec.list_flatten.comp <|
    Primrec.list_map Primrec.list_range
      (Primrec.ite (Primrec.nat_le.comp (Primrec.const 1) Primrec.snd)
        (Primrec.list_map
          (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
          (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))
        (Primrec.const []))

lemma primrec_degPairs : Primrec degPairs :=
  Primrec.list_flatten.comp <|
    Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
      (Primrec.list_flatten.comp <|
        Primrec.list_map
          (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
          (Primrec.ite
            (Primrec.nat_le.comp
              (Primrec.nat_add.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
              (Primrec.fst.comp Primrec.fst))
            (Primrec.list_cons.comp
              (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)
              (Primrec.const []))
            (Primrec.const [])))

lemma primrec_prodTerm : Primrec (fun x : ℕ × ℕ × ℕ × ℕ => prodTerm x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hinner : Primrec (fun u : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ =>
      if u.1.2 + u.2 ≤ u.1.1.2.1 ∧ (u.1.1.2.2.1 - u.1.2) + (u.1.1.2.2.2 - u.2) ≤ u.1.1.1 - u.1.1.2.1 then
        spMul (spVar (uIdx u.1.1.2.1 u.1.2 u.2))
          (spVar (vIdx u.1.1.2.1 (u.1.1.1 - u.1.1.2.1) (u.1.1.2.2.1 - u.1.2) (u.1.1.2.2.2 - u.2)))
      else []) := by
    have hd : Primrec (fun u : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => u.1.1.1) :=
      Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
    have hd1 : Primrec (fun u : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => u.1.1.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
    have hI : Primrec (fun u : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => u.1.1.2.2.1) :=
      Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    have hJ : Primrec (fun u : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => u.1.1.2.2.2) :=
      Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
    have ha : Primrec (fun u : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => u.1.2) :=
      Primrec.snd.comp Primrec.fst
    have hb : Primrec (fun u : ((ℕ × ℕ × ℕ × ℕ) × ℕ) × ℕ => u.2) := Primrec.snd
    have hd2 := Primrec.nat_sub.comp hd hd1
    have hIa := Primrec.nat_sub.comp hI ha
    have hJb := Primrec.nat_sub.comp hJ hb
    have hcond := PrimrecPred.and
      (Primrec.nat_le.comp (Primrec.nat_add.comp ha hb) hd1)
      (Primrec.nat_le.comp (Primrec.nat_add.comp hIa hJb) hd2)
    have hu := primrec_spVar.comp (primrec_uIdx.comp (Primrec.pair hd1 (Primrec.pair ha hb)))
    have hv := primrec_spVar.comp
      (primrec_vIdx.comp (Primrec.pair hd1 (Primrec.pair hd2 (Primrec.pair hIa hJb))))
    exact Primrec.ite hcond (primrec_spMul.comp hu hv) (Primrec.const [])
  have hmid : Primrec (fun v : (ℕ × ℕ × ℕ × ℕ) × ℕ =>
      ((List.range (v.1.2.2.2 + 1)).map (fun b =>
        if v.2 + b ≤ v.1.2.1 ∧ (v.1.2.2.1 - v.2) + (v.1.2.2.2 - b) ≤ v.1.1 - v.1.2.1 then
          spMul (spVar (uIdx v.1.2.1 v.2 b))
            (spVar (vIdx v.1.2.1 (v.1.1 - v.1.2.1) (v.1.2.2.1 - v.2) (v.1.2.2.2 - b)))
        else [])).flatten) :=
    Primrec.list_flatten.comp <|
      Primrec.list_map
        (Primrec.list_range.comp
          (Primrec.nat_add.comp
            (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
            (Primrec.const 1)))
        hinner
  exact Primrec.list_flatten.comp <|
    Primrec.list_map
      (Primrec.list_range.comp
        (Primrec.nat_add.comp
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.const 1)))
      hmid

lemma primrec_sysEqs :
    Primrec (fun x : (List Frac × PFType) × ℕ × ℕ × ℕ => sysEqs x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  have hl : Primrec (fun x : (List Frac × PFType) × ℕ × ℕ × ℕ => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun x : (List Frac × PFType) × ℕ × ℕ × ℕ => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hd : Primrec (fun x : (List Frac × PFType) × ℕ × ℕ × ℕ => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hd1 : Primrec (fun x : (List Frac × PFType) × ℕ × ℕ × ℕ => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hk : Primrec (fun x : (List Frac × PFType) × ℕ × ℕ × ℕ => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have heq0 := primrec_spOfListF.comp hl
  have heq1 : Primrec (fun x : (List Frac × PFType) × ℕ × ℕ × ℕ =>
      spAdd (spVar (uIdx x.2.2.1 x.2.2.2 (x.2.2.1 - x.2.2.2))) (spNeg spOne)) :=
    Primrec.list_append.comp
      (primrec_spVar.comp
        (primrec_uIdx.comp (Primrec.pair hd1 (Primrec.pair hk (Primrec.nat_sub.comp hd1 hk)))))
      (Primrec.const (spNeg spOne))
  have hbody : Primrec₂ (fun (a : (List Frac × PFType) × ℕ × ℕ × ℕ) (t : ℕ × ℕ) =>
      spAdd (prodTerm a.2.1 a.2.2.1 t.1 t.2) (spNeg (spCoeffIJ a.1.2 t.1 t.2))) :=
    Primrec.list_append.comp
      (primrec_prodTerm.comp
        (Primrec.pair (hd.comp Primrec.fst)
          (Primrec.pair (hd1.comp Primrec.fst)
            (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))))
      (primrec_spNeg.comp
        (primrec_spCoeffIJ.comp
          (Primrec.pair (hp.comp Primrec.fst)
            (Primrec.pair (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)))))
  have hrest := Primrec.list_map (primrec_degPairs.comp hd) hbody
  exact Primrec.list_cons.comp heq0 (Primrec.list_cons.comp heq1 hrest)

lemma primrec_checkTrue : Primrec₂ checkTrue := by
  have hl : Primrec (fun x : (List Frac × PFType) × CertTrue => x.1.1) := Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun x : (List Frac × PFType) × CertTrue => x.1.2) := Primrec.snd.comp Primrec.fst
  have hc1 : Primrec (fun x : (List Frac × PFType) × CertTrue => x.2.1) := Primrec.fst.comp Primrec.snd
  have hc2 : Primrec (fun x : (List Frac × PFType) × CertTrue => x.2.2) := Primrec.snd.comp Primrec.snd
  have hd : Primrec (fun x : (List Frac × PFType) × CertTrue => x.2.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp hc1)
  have hhiQ : Primrec (fun x : (List Frac × PFType) × CertTrue => x.2.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp hc1)
  have hi0 : Primrec (fun x : (List Frac × PFType) × CertTrue => x.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp hc1)
  have hj0 : Primrec (fun x : (List Frac × PFType) × CertTrue => x.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp hc1)
  have hu0 : Primrec (fun x : (List Frac × PFType) × CertTrue => x.2.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp hc2)
  have hv0 : Primrec (fun x : (List Frac × PFType) × CertTrue => x.2.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp hc2)
  have hcerts : Primrec (fun x : (List Frac × PFType) × CertTrue => x.2.2.2) :=
    Primrec.snd.comp hc2
  have hfsp := primrec_spOfListF.comp hl
  have hsp := primrec_splits.comp hd
  have c1 := primrec_decide (Primrec.nat_le.comp (Primrec.const 1) hd)
  have c2 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hhiQ) (Primrec.list_length.comp hp))
  have c3 : Primrec (fun x : (List Frac × PFType) × CertTrue =>
      (List.range x.1.2.length).all (fun idx =>
        let t := x.1.2.getD idx ([], 0, 0)
        let q := x.2.1.1.2.getD idx []
        if x.2.1.1.1 < t.2.1 + t.2.2 then spEq (spCoeffIJ x.1.2 t.2.1 t.2.2) (spMul (spOfListF x.1.1) q) else true)) := by
    have ht : Primrec (fun u : ((List Frac × PFType) × CertTrue) × ℕ => u.1.1.2.getD u.2 ([], 0, 0)) :=
      (Primrec.list_getD (([], 0, 0) : List Frac × ℕ × ℕ)).comp (hp.comp Primrec.fst) Primrec.snd
    have hq : Primrec (fun u : ((List Frac × PFType) × CertTrue) × ℕ => u.1.2.1.1.2.getD u.2 []) :=
      (Primrec.list_getD ([] : SPoly)).comp (hhiQ.comp Primrec.fst) Primrec.snd
    have hti := Primrec.fst.comp (Primrec.snd.comp ht)
    have htj := Primrec.snd.comp (Primrec.snd.comp ht)
    exact Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp hp))
      (Primrec.ite (Primrec.nat_lt.comp (hd.comp Primrec.fst) (Primrec.nat_add.comp hti htj))
        (primrec_spEq.comp
          (primrec_spCoeffIJ.comp (Primrec.pair (hp.comp Primrec.fst) (Primrec.pair hti htj)))
          (primrec_spMul.comp (hfsp.comp Primrec.fst) hq))
        (Primrec.const true))
  have c4 := primrec_decide (Primrec.eq.comp (Primrec.nat_add.comp hi0 hj0) hd)
  have c5 := primrec_spEq.comp
    (Primrec.list_append.comp
      (primrec_spMul.comp hu0 (primrec_spCoeffIJ.comp (Primrec.pair hp (Primrec.pair hi0 hj0))))
      (primrec_spMul.comp hv0 hfsp))
    (Primrec.const spOne)
  have c6 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hcerts) (Primrec.list_length.comp hsp))
  have c7 : Primrec (fun x : (List Frac × PFType) × CertTrue =>
      (List.range (splits x.2.1.1.1).length).all (fun idx =>
        let dk := (splits x.2.1.1.1).getD idx (0, 0)
        let qs := x.2.2.2.getD idx []
        let eqs := sysEqs x.1.1 x.1.2 x.2.1.1.1 dk.1 dk.2
        decide (qs.length = eqs.length) && spEq (spDot qs eqs) spOne)) := by
    have hdk : Primrec (fun u : ((List Frac × PFType) × CertTrue) × ℕ => (splits u.1.2.1.1.1).getD u.2 (0, 0)) :=
      (Primrec.list_getD ((0, 0) : ℕ × ℕ)).comp (hsp.comp Primrec.fst) Primrec.snd
    have hqs : Primrec (fun u : ((List Frac × PFType) × CertTrue) × ℕ => u.1.2.2.2.getD u.2 []) :=
      (Primrec.list_getD ([] : List SPoly)).comp (hcerts.comp Primrec.fst) Primrec.snd
    have heqs : Primrec (fun u : ((List Frac × PFType) × CertTrue) × ℕ =>
        sysEqs u.1.1.1 u.1.1.2 u.1.2.1.1.1 ((splits u.1.2.1.1.1).getD u.2 (0, 0)).1
          ((splits u.1.2.1.1.1).getD u.2 (0, 0)).2) :=
      primrec_sysEqs.comp
        (Primrec.pair (Primrec.fst.comp Primrec.fst)
          (Primrec.pair (hd.comp Primrec.fst)
            (Primrec.pair (Primrec.fst.comp hdk) (Primrec.snd.comp hdk))))
    exact Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp hsp))
      (primrec_bool_and.comp
        (primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hqs) (Primrec.list_length.comp heqs)))
        (primrec_spEq.comp (primrec_spDot.comp hqs heqs) (Primrec.const spOne)))
  exact primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp
          (primrec_bool_and.comp (primrec_bool_and.comp c1 c2) c3) c4) c5) c6) c7

set_option synthInstance.maxSize 1024 in
lemma primrec_checkFalse : Primrec₂ checkFalse := by
  have hl : Primrec (fun x : (List Frac × PFType) × CertFalse => x.1.1) := Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun x : (List Frac × PFType) × CertFalse => x.1.2) := Primrec.snd.comp Primrec.fst
  have hf1 : Primrec (fun x : (List Frac × PFType) × CertFalse => x.2.1) := Primrec.fst.comp Primrec.snd
  have hf2 : Primrec (fun x : (List Frac × PFType) × CertFalse => x.2.2) := Primrec.snd.comp Primrec.snd
  have hf11 := Primrec.fst.comp hf1
  have hf12 := Primrec.snd.comp hf1
  have hf21 := Primrec.fst.comp hf2
  have hf22 := Primrec.snd.comp hf2
  have hm := Primrec.fst.comp (Primrec.fst.comp hf11)
  have hg := Primrec.snd.comp (Primrec.fst.comp hf11)
  have hA := Primrec.fst.comp (Primrec.snd.comp hf11)
  have hQ0 := Primrec.snd.comp (Primrec.snd.comp hf11)
  have hR := Primrec.fst.comp (Primrec.fst.comp hf12)
  have hS := Primrec.snd.comp (Primrec.fst.comp hf12)
  have hQ1 := Primrec.snd.comp hf12
  have hi1 := Primrec.fst.comp (Primrec.fst.comp hf21)
  have hj1 := Primrec.snd.comp (Primrec.fst.comp hf21)
  have hu1 := Primrec.fst.comp (Primrec.snd.comp hf21)
  have hv1 := Primrec.snd.comp (Primrec.snd.comp hf21)
  have hi2 := Primrec.fst.comp (Primrec.fst.comp hf22)
  have hj2 := Primrec.snd.comp (Primrec.fst.comp hf22)
  have hu2 := Primrec.fst.comp (Primrec.snd.comp hf22)
  have hv2 := Primrec.snd.comp (Primrec.snd.comp hf22)
  have hgsp := primrec_spOfListF.comp hg
  have hAsp := primrec_spOfListF.comp hA
  have c1 := primrec_decide (Primrec.nat_le.comp (Primrec.const 1) hm)
  have c2 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hg)
    (Primrec.nat_add.comp hm (Primrec.const 1)))
  have c3 := primrec_fracIsZero.comp
    (primrec_fracAdd.comp ((Primrec.list_getD fracZero).comp hg hm) (Primrec.const (fracNeg fracOne)))
  have c4 := primrec_spEq.comp (primrec_spEvalUnivF.comp hl hAsp) (primrec_spMul.comp hgsp hQ0)
  have c5 := primrec_spEq.comp
    (Primrec.list_append.comp
      (primrec_spMul.comp (primrec_spOfPF.comp hR) (primrec_spOfPF.comp hS))
      (primrec_spNeg.comp (primrec_spOfPFSub.comp hp hAsp)))
    (primrec_spMul.comp hgsp hQ1)
  have c6 := primrec_decide (Primrec.nat_le.comp (Primrec.const 1) (Primrec.nat_add.comp hi1 hj1))
  have c7 := primrec_spEq.comp
    (Primrec.list_append.comp
      (primrec_spMul.comp hu1 (primrec_spCoeffIJ.comp (Primrec.pair hR (Primrec.pair hi1 hj1))))
      (primrec_spMul.comp hv1 hgsp))
    (Primrec.const spOne)
  have c8 := primrec_decide (Primrec.nat_le.comp (Primrec.const 1) (Primrec.nat_add.comp hi2 hj2))
  have c9 := primrec_spEq.comp
    (Primrec.list_append.comp
      (primrec_spMul.comp hu2 (primrec_spCoeffIJ.comp (Primrec.pair hS (Primrec.pair hi2 hj2))))
      (primrec_spMul.comp hv2 hgsp))
    (Primrec.const spOne)
  exact primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp
          (primrec_bool_and.comp
            (primrec_bool_and.comp
              (primrec_bool_and.comp (primrec_bool_and.comp c1 c2) c3) c4) c5) c6) c7) c8) c9

set_option synthInstance.maxSize 2048 in
lemma primrec_verifyF : Primrec₂ verifyF :=
  Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
    (primrec_checkTrue.comp Primrec.fst (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (primrec_checkFalse.comp Primrec.fst (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

def verify (u : AType × PType) (c : Cert) : Bool :=
  verifyF (convA u.1, convP u.2) c

set_option synthInstance.maxSize 2048 in
lemma computable_verify : Computable₂ verify :=
  (primrec_verifyF.to_comp.comp
    ((computable_convA.comp (Computable.fst.comp Computable.fst)).pair
      (computable_convP.comp (Computable.snd.comp Computable.fst)))
    Computable.snd).to₂

/-! ## Section 4: Algebraic bridge lemmas -/

noncomputable def polQ (v : AType) : Polynomial ℚ :=
  (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2)).sum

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

lemma polF_convA (v : AType) : polF (convA v) = polQ v := by
  unfold polF polQ convA
  have hzip : ∀ (l : List ℚ) (s : ℕ),
      ((l.zipIdx s).map (fun t => Polynomial.C t.1 * Polynomial.X ^ t.2)).sum =
      ((List.range l.length).map (fun k => Polynomial.C (l.getD k 0) * Polynomial.X ^ (s + k))).sum := by
    intro l
    induction l with
    | nil => intro s; simp
    | cons hd tl ih =>
      intro s
      simp only [List.zipIdx_cons, List.map_cons, List.sum_cons, List.length_cons,
        List.range_succ_eq_map, List.map_map, Function.comp_def, add_zero, List.getD_cons_zero]
      rw [ih (s + 1)]
      congr 1
      congr 1
      apply List.map_congr_left
      intro k _
      simp only [List.getD_cons_succ]
      congr 2
      omega
  rw [hzip v 0]
  simp only [List.length_map, zero_add]
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [List.mem_range] at hk
  have hgd : (v.map ofRat).getD k fracZero = ofRat (v.getD k 0) := by
    simp [List.getD_eq_getElem?_getD, hk]
  rw [hgd, fracVal_ofRat]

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

lemma toMvPoly_spEvalUnivF (v : List Frac) (A : SPoly) :
    toMvPoly (spEvalUnivF v A) = Polynomial.aeval (toMvPoly A) (polF v) := by
  unfold spEvalUnivF polF
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, toMvPoly_scale, toMvPoly_pow, map_mul, map_pow,
    Polynomial.aeval_C, Polynomial.aeval_X, MvPolynomial.algebraMap_eq]

lemma aeval_toMvPoly_spOfListF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (v : List Frac) (val : ℕ → Ω) :
    MvPolynomial.aeval val (toMvPoly (spOfListF v)) = Polynomial.aeval (val 0) (polF v) := by
  rw [toMvPoly_spOfListF, ← Polynomial.aeval_algHom_apply (MvPolynomial.aeval val) (MvPolynomial.X 0) (polF v),
    MvPolynomial.aeval_X]

noncomputable def evalPF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (α : Ω) (p : PFType) : MvPolynomial (Fin 2) Ω :=
  (p.map (fun t => MvPolynomial.C (Polynomial.aeval α (polF t.1)) *
    MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum

lemma evalPF_convP {K : Type} [Field K] [Algebra ℚ K] (a : K) (p : PType) :
    evalPF a (convP p) =
      (p.map (fun t => MvPolynomial.C (Polynomial.aeval a (polQ t.1)) *
        MvPolynomial.X 0 ^ t.2.1 * MvPolynomial.X 1 ^ t.2.2)).sum := by
  induction p with
  | nil => rfl
  | cons hd tl ih =>
    unfold evalPF convP at ih ⊢
    simp only [List.map_cons, List.sum_cons]
    rw [ih, polF_convA]

lemma map_evalPF {Ω₁ Ω₂ : Type} [CommRing Ω₁] [CommRing Ω₂]
    [Algebra ℚ Ω₁] [Algebra ℚ Ω₂] (φ : Ω₁ →+* Ω₂)
    (hφ : ∀ q : ℚ, φ (algebraMap ℚ Ω₁ q) = algebraMap ℚ Ω₂ q)
    (α : Ω₁) (p : PFType) :
    MvPolynomial.map φ (evalPF α p) = evalPF (φ α) p := by
  unfold evalPF
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, map_mul, map_pow, MvPolynomial.map_C, MvPolynomial.map_X]
  congr 2
  have hhom : φ.comp (algebraMap ℚ Ω₁) = algebraMap ℚ Ω₂ := RingHom.ext hφ
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂, hhom]

lemma coeff_evalPF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (α : Ω) (p : PFType) (i j : ℕ) (val : ℕ → Ω) (hval0 : val 0 = α) :
    (evalPF α p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      MvPolynomial.aeval val (toMvPoly (spCoeffIJ p i j)) := by
  unfold evalPF spCoeffIJ
  rw [toMvPoly_flatten, map_list_sum, List.map_map]
  have hsum_coeff : ∀ l : List (MvPolynomial (Fin 2) Ω),
      l.sum.coeff (Finsupp.single 0 i + Finsupp.single 1 j) =
      (l.map (fun x => x.coeff (Finsupp.single 0 i + Finsupp.single 1 j))).sum := by
    intro l
    induction l with
    | nil => simp
    | cons hd tl ih => simp [AddMonoidAlgebra.coeff_add, ih]
  rw [hsum_coeff, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def]
  have hmon : MvPolynomial.C (Polynomial.aeval α (polF t.1)) *
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) Ω) ^ t.2.1 *
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) Ω) ^ t.2.2 =
      MvPolynomial.monomial (Finsupp.single 0 t.2.1 + Finsupp.single 1 t.2.2)
        (Polynomial.aeval α (polF t.1)) := by
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
  have hmc : (MvPolynomial.C (Polynomial.aeval α (polF t.1)) *
      (MvPolynomial.X (0 : Fin 2) : MvPolynomial (Fin 2) Ω) ^ t.2.1 *
      (MvPolynomial.X (1 : Fin 2) : MvPolynomial (Fin 2) Ω) ^ t.2.2).coeff
        (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) =
      (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single (1 : Fin 2) t.2.2)
        (Polynomial.aeval α (polF t.1))).coeff (Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) :=
    congrArg (fun x : MvPolynomial (Fin 2) Ω => x.coeff (Finsupp.single 0 i + Finsupp.single 1 j)) hmon
  rw [hmc, MvPolynomial.coeff_monomial]
  have heq_iff : (Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single (1 : Fin 2) t.2.2 =
      Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j) ↔ (t.2.1 = i ∧ t.2.2 = j) := by
    constructor
    · intro h
      have h0 := congrArg (fun f => f 0) h
      have h1 := congrArg (fun f => f 1) h
      simp at h0 h1
      exact ⟨h0, h1⟩
    · rintro ⟨rfl, rfl⟩; rfl
  by_cases h : t.2.1 = i ∧ t.2.2 = j
  · have hm : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single (1 : Fin 2) t.2.2 =
        Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j := heq_iff.mpr h
    rw [ite_eq_left_iff.mpr (fun hn => absurd hm hn), ite_eq_left_iff.mpr (fun hn => absurd h hn),
      aeval_toMvPoly_spOfListF, hval0]
  · have hm : Finsupp.single (0 : Fin 2) t.2.1 + Finsupp.single (1 : Fin 2) t.2.2 ≠
        Finsupp.single (0 : Fin 2) i + Finsupp.single (1 : Fin 2) j := mt heq_iff.mp h
    rw [ite_eq_right_iff.mpr (fun he => absurd he hm), ite_eq_right_iff.mpr (fun he => absurd he h),
      toMvPoly_nil, map_zero]

lemma fin2_finsupp_eq (μ : Fin 2 →₀ ℕ) :
    μ = Finsupp.single 0 (μ 0) + Finsupp.single 1 (μ 1) := by
  ext k
  fin_cases k <;> simp

lemma fin2_finsupp_sum_degree (μ : Fin 2 →₀ ℕ) :
    μ.sum (fun _ n => n) = μ 0 + μ 1 := by
  rw [Finsupp.sum_fintype]
  · simp [Fin.sum_univ_two]
  · intro _; rfl

lemma coeff_evalPF_zero_of_not_mem {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (α : Ω) (p : PFType) (i j : ℕ)
    (hnone : ∀ t ∈ p, ¬ (t.2.1 = i ∧ t.2.2 = j)) :
    (evalPF α p).coeff (Finsupp.single 0 i + Finsupp.single 1 j) = 0 := by
  rw [coeff_evalPF α p i j (fun _ => α) rfl]
  unfold spCoeffIJ
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  apply List.sum_eq_zero
  intro x hx
  rw [List.mem_map] at hx
  rcases hx with ⟨t, ht, rfl⟩
  simp [hnone t ht, toMvPoly_nil]

noncomputable def evalZXY {Ω : Type} [CommRing Ω] [Algebra ℚ Ω] (β : Ω) :
    MvPolynomial ℕ ℚ →+* MvPolynomial (Fin 2) Ω :=
  MvPolynomial.eval₂Hom (MvPolynomial.C.comp (algebraMap ℚ Ω))
    (fun k => match k with
      | 0 => MvPolynomial.C β
      | 1 => MvPolynomial.X 0
      | 2 => MvPolynomial.X 1
      | _ => 0)

lemma evalZXY_mon012 {Ω : Type} [CommRing Ω] [Algebra ℚ Ω] (β : Ω) (i j : ℕ) :
    evalZXY β (toMvPoly [(fracOne, [0, i, j])]) = MvPolynomial.X 0 ^ i * MvPolynomial.X 1 ^ j := by
  have hmon : monToFinsupp [0, i, j] = Finsupp.single 1 i + Finsupp.single 2 j := by
    ext k
    rw [monToFinsupp_apply, Finsupp.add_apply, Finsupp.single_apply, Finsupp.single_apply]
    match k with
    | 0 => simp
    | 1 => simp
    | 2 => simp
    | k + 3 => simp
  unfold evalZXY toMvPoly
  simp only [List.map_singleton, List.sum_singleton, hmon, fracVal_one]
  rw [MvPolynomial.eval₂Hom_monomial, map_one, one_mul, Finsupp.prod_add_index']
  · simp [Finsupp.prod_single_index]
  · intro _; simp
  · intro _ _ _; simp [pow_add]

lemma evalZXY_aeval_X0 {Ω : Type} [CommRing Ω] [Algebra ℚ Ω] (β : Ω) (q : Polynomial ℚ) :
    evalZXY β (Polynomial.aeval (MvPolynomial.X 0) q) = MvPolynomial.C (Polynomial.aeval β q) := by
  rw [Polynomial.aeval_def, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have h1 : (evalZXY β).comp (algebraMap ℚ (MvPolynomial ℕ ℚ)) =
      MvPolynomial.C.comp (algebraMap ℚ Ω) :=
    RingHom.ext fun r => MvPolynomial.eval₂Hom_C _ _ r
  have h2 : evalZXY β (MvPolynomial.X 0) = MvPolynomial.C β :=
    MvPolynomial.eval₂Hom_X' _ _ 0
  rw [h1, h2, ← Polynomial.hom_eval₂]

lemma evalZXY_spOfListF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω] (β : Ω) (v : List Frac) :
    evalZXY β (toMvPoly (spOfListF v)) = MvPolynomial.C (Polynomial.aeval β (polF v)) := by
  rw [toMvPoly_spOfListF, evalZXY_aeval_X0]

lemma evalZXY_spEvalUnivF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (β : Ω) (v A : List Frac) :
    evalZXY β (toMvPoly (spEvalUnivF v (spOfListF A))) =
      MvPolynomial.C (Polynomial.aeval (Polynomial.aeval β (polF A)) (polF v)) := by
  rw [toMvPoly_spEvalUnivF, Polynomial.aeval_def, Polynomial.hom_eval₂]
  have h1 : (evalZXY β).comp (algebraMap ℚ (MvPolynomial ℕ ℚ)) =
      MvPolynomial.C.comp (algebraMap ℚ Ω) :=
    RingHom.ext fun r => MvPolynomial.eval₂Hom_C _ _ r
  rw [h1, evalZXY_spOfListF, ← Polynomial.hom_eval₂, ← Polynomial.aeval_def]

lemma evalZXY_spOfPF {Ω : Type} [CommRing Ω] [Algebra ℚ Ω] (β : Ω) (R : PFType) :
    evalZXY β (toMvPoly (spOfPF R)) = evalPF β R := by
  unfold spOfPF evalPF
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, toMvPoly_mul, map_mul, evalZXY_spOfListF, evalZXY_mon012, mul_assoc]

lemma evalZXY_spOfPFSub {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (β : Ω) (p : PFType) (A : List Frac) :
    evalZXY β (toMvPoly (spOfPFSub p (spOfListF A))) =
      evalPF (Polynomial.aeval β (polF A)) p := by
  unfold spOfPFSub evalPF
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro t _
  simp only [Function.comp_def, toMvPoly_mul, map_mul, evalZXY_spEvalUnivF, evalZXY_mon012, mul_assoc]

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

end FieldGeometricFactorTestAux
