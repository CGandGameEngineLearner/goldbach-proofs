import Mathlib

namespace IntegralGeometricRationalityAux

open scoped Classical

abbrev AType := List ℚ
abbrev PType := List (AType × ℕ × ℕ)
abbrev Frac := ℤ × ℕ
abbrev Monom := List ℕ
abbrev SPoly := List (Frac × Monom)
abbrev PFType := List (List Frac × ℕ × ℕ)
abbrev TPoly := List SPoly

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

/-! ## Section 2: Unreduced fraction, SPoly, and TPoly engine -/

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

lemma primrec_spVar : Primrec spVar :=
  Primrec.list_cons.comp (Primrec.pair (Primrec.const fracOne) primrec_monVar) (Primrec.const [])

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

/-! ## Section 3: TPoly (univariate polynomials over SPoly) and ratSys + Primrec -/

def tpAdd (A B : TPoly) : TPoly :=
  (List.range (max A.length B.length)).map (fun k => spAdd (A.getD k []) (B.getD k []))

def tpMul (A B : TPoly) : TPoly :=
  (List.range (A.length + B.length)).map (fun k =>
    ((List.range (k + 1)).map (fun i => spMul (A.getD i []) (B.getD (k - i) []))).flatten)

def tpPow (A : TPoly) : ℕ → TPoly
  | 0 => [spOne]
  | k + 1 => tpMul A (tpPow A k)

def tpScale (c : SPoly) (A : TPoly) : TPoly :=
  A.map (fun s => spMul c s)

def evalTP (A : TPoly) (pt : SPoly) : SPoly :=
  ((List.range A.length).map (fun k => spMul (A.getD k []) (spPow pt k))).flatten

def maxDeg (pf : PFType) : ℕ :=
  pf.foldl (fun acc t => max acc (max t.2.1 t.2.2)) 0

def pxIdx (k : ℕ) : ℕ := 7 + k
def dxIdx (D k : ℕ) : ℕ := 7 + (D + 1) + k
def pyIdx (D k : ℕ) : ℕ := 7 + 2 * (D + 1) + k
def dyIdx (D k : ℕ) : ℕ := 7 + 3 * (D + 1) + k

def pxTP (D : ℕ) : TPoly := (List.range (D + 1)).map (fun k => spVar (pxIdx k))
def dxTP (D : ℕ) : TPoly := (List.range (D + 1)).map (fun k => spVar (dxIdx D k))
def pyTP (D : ℕ) : TPoly := (List.range (D + 1)).map (fun k => spVar (pyIdx D k))
def dyTP (D : ℕ) : TPoly := (List.range (D + 1)).map (fun k => spVar (dyIdx D k))

def clearedPoly (pf : PFType) (D : ℕ) : TPoly :=
  pf.foldl (fun acc t =>
    tpAdd acc
      (tpScale (spOfListF t.1)
        (tpMul
          (tpMul (tpPow (pxTP D) t.2.1) (tpPow (dxTP D) (D - t.2.1)))
          (tpMul (tpPow (pyTP D) t.2.2) (tpPow (dyTP D) (D - t.2.2)))))) []

def condEq (D : ℕ) : SPoly :=
  let u := spVar 1
  let v := spVar 2
  let w := spVar 3
  let z := spVar 4
  let c := spVar 5
  let inv := spVar 6
  let dxu := evalTP (dxTP D) u
  let dxw := evalTP (dxTP D) w
  let pxu := evalTP (pxTP D) u
  let pxw := evalTP (pxTP D) w
  let dyv := evalTP (dyTP D) v
  let dyz := evalTP (dyTP D) z
  let pyv := evalTP (pyTP D) v
  let pyz := evalTP (pyTP D) z
  let gapX := spAdd (spMul pxu dxw) (spNeg (spMul pxw dxu))
  let gapY := spAdd (spMul pyv dyz) (spNeg (spMul pyz dyv))
  spAdd (spMul inv (spMul dxu (spMul dyv (spAdd gapX (spMul c gapY))))) (spNeg spOne)

def ratSys (lf : List Frac) (pf : PFType) : List SPoly :=
  let D := maxDeg pf
  spOfListF lf :: condEq D :: clearedPoly pf D

abbrev CertZero := (ℕ × List Frac) × (List (List Frac) × List SPoly)
abbrev CertNoZero := List SPoly
abbrev Cert := Bool × (CertZero × CertNoZero)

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

def verifyF (inp : List Frac × PFType) (c : Cert) : Bool :=
  let eqs := ratSys inp.1 inp.2
  if c.1 then checkHasZero eqs c.2.1 else checkNoZero eqs c.2.2

def verify (u : AType × PType) (c : Cert) : Bool :=
  verifyF (convA u.1, convP u.2) c

lemma primrec_tpAdd : Primrec₂ tpAdd := by
  have hmax : Primrec (fun p : TPoly × TPoly => max p.1.length p.2.length) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  exact Primrec.list_map (Primrec.list_range.comp hmax)
    (Primrec.list_append.comp
      ((Primrec.list_getD ([] : SPoly)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD ([] : SPoly)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma primrec_tpMul : Primrec₂ tpMul := by
  have hlen : Primrec (fun p : TPoly × TPoly => p.1.length + p.2.length) :=
    Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  have hinner : Primrec₂ (fun (u : (TPoly × TPoly) × ℕ) (i : ℕ) =>
      spMul (u.1.1.getD i []) (u.1.2.getD (u.2 - i) [])) :=
    primrec_spMul.comp
      ((Primrec.list_getD ([] : SPoly)).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd)
      ((Primrec.list_getD ([] : SPoly)).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))
  exact Primrec.list_map (Primrec.list_range.comp hlen)
    (Primrec.list_flatten.comp <|
      Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))) hinner)

lemma primrec_tpPow : Primrec₂ tpPow := by
  have hstep : Primrec₂ (fun (A : TPoly) (t : ℕ × TPoly) => tpMul A t.2) :=
    primrec_tpMul.comp Primrec.fst (Primrec.snd.comp Primrec.snd)
  have hrec : Primrec₂ (fun (A : TPoly) (k : ℕ) =>
      k.rec (motive := fun _ => TPoly) [spOne] (fun _ acc => tpMul A acc)) :=
    Primrec.nat_rec (Primrec.const [spOne]) hstep
  refine hrec.of_eq fun A k => ?_
  induction k with
  | zero => rfl
  | succ k ih => simpa [tpPow] using congrArg (tpMul A) ih

lemma primrec_tpScale : Primrec₂ tpScale :=
  Primrec.list_map Primrec.snd (primrec_spMul.comp (Primrec.fst.comp Primrec.fst) Primrec.snd)

lemma primrec_evalTP : Primrec₂ evalTP :=
  Primrec.list_flatten.comp <|
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.fst))
      (primrec_spMul.comp
        ((Primrec.list_getD ([] : SPoly)).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
        (primrec_spPow.comp (Primrec.snd.comp Primrec.fst) Primrec.snd))

lemma primrec_maxDeg : Primrec maxDeg := by
  have hstep : Primrec₂ (fun (_ : PFType) (st : ℕ × (List Frac × ℕ × ℕ)) =>
      max st.1 (max st.2.2.1 st.2.2.2)) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.nat_max.comp
        (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
        (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

lemma primrec_pxTP : Primrec pxTP :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
    (primrec_spVar.comp (Primrec.nat_add.comp (Primrec.const 7) Primrec.snd))

lemma primrec_dxTP : Primrec dxTP :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
    (primrec_spVar.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 7) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1)))
        Primrec.snd))

lemma primrec_pyTP : Primrec pyTP :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
    (primrec_spVar.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 7)
          (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))))
        Primrec.snd))

lemma primrec_dyTP : Primrec dyTP :=
  Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
    (primrec_spVar.comp
      (Primrec.nat_add.comp
        (Primrec.nat_add.comp (Primrec.const 7)
          (Primrec.nat_mul.comp (Primrec.const 3) (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))))
        Primrec.snd))

lemma primrec_clearedPoly : Primrec₂ clearedPoly := by
  have hD : Primrec (fun u : (PFType × ℕ) × (TPoly × (List Frac × ℕ × ℕ)) => u.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hacc : Primrec (fun u : (PFType × ℕ) × (TPoly × (List Frac × ℕ × ℕ)) => u.2.1) :=
    Primrec.fst.comp Primrec.snd
  have ht1 : Primrec (fun u : (PFType × ℕ) × (TPoly × (List Frac × ℕ × ℕ)) => u.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hti : Primrec (fun u : (PFType × ℕ) × (TPoly × (List Frac × ℕ × ℕ)) => u.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have htj : Primrec (fun u : (PFType × ℕ) × (TPoly × (List Frac × ℕ × ℕ)) => u.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hterm := primrec_tpScale.comp (primrec_spOfListF.comp ht1)
    (primrec_tpMul.comp
      (primrec_tpMul.comp
        (primrec_tpPow.comp (primrec_pxTP.comp hD) hti)
        (primrec_tpPow.comp (primrec_dxTP.comp hD) (Primrec.nat_sub.comp hD hti)))
      (primrec_tpMul.comp
        (primrec_tpPow.comp (primrec_pyTP.comp hD) htj)
        (primrec_tpPow.comp (primrec_dyTP.comp hD) (Primrec.nat_sub.comp hD htj))))
  exact Primrec.list_foldl Primrec.fst (Primrec.const ([] : TPoly))
    (primrec_tpAdd.comp hacc hterm).to₂

lemma primrec_condEq : Primrec condEq := by
  have hdxu := primrec_evalTP.comp primrec_dxTP (Primrec.const (spVar 1))
  have hdxw := primrec_evalTP.comp primrec_dxTP (Primrec.const (spVar 3))
  have hpxu := primrec_evalTP.comp primrec_pxTP (Primrec.const (spVar 1))
  have hpxw := primrec_evalTP.comp primrec_pxTP (Primrec.const (spVar 3))
  have hdyv := primrec_evalTP.comp primrec_dyTP (Primrec.const (spVar 2))
  have hdyz := primrec_evalTP.comp primrec_dyTP (Primrec.const (spVar 4))
  have hpyv := primrec_evalTP.comp primrec_pyTP (Primrec.const (spVar 2))
  have hpyz := primrec_evalTP.comp primrec_pyTP (Primrec.const (spVar 4))
  have hgapX := Primrec.list_append.comp (primrec_spMul.comp hpxu hdxw)
    (primrec_spNeg.comp (primrec_spMul.comp hpxw hdxu))
  have hgapY := Primrec.list_append.comp (primrec_spMul.comp hpyv hdyz)
    (primrec_spNeg.comp (primrec_spMul.comp hpyz hdyv))
  exact Primrec.list_append.comp
    (primrec_spMul.comp (Primrec.const (spVar 6))
      (primrec_spMul.comp hdxu
        (primrec_spMul.comp hdyv
          (Primrec.list_append.comp hgapX (primrec_spMul.comp (Primrec.const (spVar 5)) hgapY)))))
    (Primrec.const (spNeg spOne))

lemma primrec_ratSys : Primrec₂ ratSys := by
  have hl : Primrec (fun x : List Frac × PFType => spOfListF x.1) :=
    primrec_spOfListF.comp Primrec.fst
  have hD : Primrec (fun x : List Frac × PFType => maxDeg x.2) :=
    primrec_maxDeg.comp Primrec.snd
  exact Primrec.list_cons.comp hl
    (Primrec.list_cons.comp (primrec_condEq.comp hD)
      (primrec_clearedPoly.comp Primrec.snd hD))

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
lemma primrec_verifyF : Primrec₂ verifyF := by
  have heqs : Primrec (fun x : (List Frac × PFType) × Cert => ratSys x.1.1 x.1.2) :=
    primrec_ratSys.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)
  exact Primrec.ite (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true))
    (primrec_checkHasZero.comp heqs (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
    (primrec_checkNoZero.comp heqs (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))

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

/-! ### TPoly algebraic lemmas -/

noncomputable def toTPoly {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (val : ℕ → Ω) (A : TPoly) : Polynomial Ω :=
  ((List.range A.length).map (fun k =>
    Polynomial.C (MvPolynomial.aeval val (toMvPoly (A.getD k []))) * Polynomial.X ^ k)).sum

lemma toTPoly_coeff {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (val : ℕ → Ω) (A : TPoly) (k : ℕ) :
    (toTPoly val A).coeff k = MvPolynomial.aeval val (toMvPoly (A.getD k [])) := by
  unfold toTPoly
  have hgen : ∀ n : ℕ,
      (((List.range n).map (fun i =>
        Polynomial.C (MvPolynomial.aeval val (toMvPoly (A.getD i []))) * Polynomial.X ^ i)).sum).coeff k =
        if k < n then MvPolynomial.aeval val (toMvPoly (A.getD k [])) else 0 := by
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
  rw [hgen A.length]
  split_ifs with hk
  · rfl
  · have hgd : A.getD k [] = [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
    rw [hgd, toMvPoly_nil, map_zero]

lemma toTPoly_eq_zero_iff {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (val : ℕ → Ω) (A : TPoly) :
    toTPoly val A = 0 ↔ ∀ e ∈ A, MvPolynomial.aeval val (toMvPoly e) = 0 := by
  constructor
  · intro h e he
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem he
    have hc := congrArg (fun p => p.coeff k) h
    rw [toTPoly_coeff, Polynomial.coeff_zero] at hc
    have hgd : A.getD k [] = A[k] := by simp [List.getD_eq_getElem?_getD, hk]
    rwa [hgd] at hc
  · intro h
    ext k
    rw [toTPoly_coeff, Polynomial.coeff_zero]
    by_cases hk : k < A.length
    · exact h _ (by simp [List.getD_eq_getElem?_getD, hk])
    · have hgd : A.getD k [] = [] := by
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hk)]
      rw [hgd, toMvPoly_nil, map_zero]

lemma toTPoly_nil {Ω : Type} [CommRing Ω] [Algebra ℚ Ω] (val : ℕ → Ω) :
    toTPoly val [] = 0 := rfl

lemma toTPoly_one {Ω : Type} [CommRing Ω] [Algebra ℚ Ω] (val : ℕ → Ω) :
    toTPoly val [spOne] = 1 := by
  simp [toTPoly, toMvPoly_one]

lemma toTPoly_add {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (val : ℕ → Ω) (A B : TPoly) :
    toTPoly val (tpAdd A B) = toTPoly val A + toTPoly val B := by
  ext k
  rw [Polynomial.coeff_add, toTPoly_coeff, toTPoly_coeff, toTPoly_coeff]
  unfold tpAdd
  by_cases hk : k < max A.length B.length
  · have hgd : ((List.range (max A.length B.length)).map
        (fun i => spAdd (A.getD i []) (B.getD i []))).getD k [] =
        spAdd (A.getD k []) (B.getD k []) := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hgd, toMvPoly_add, map_add]
  · have hA : A.length ≤ k := le_trans (le_max_left _ _) (Nat.le_of_not_lt hk)
    have hB : B.length ≤ k := le_trans (le_max_right _ _) (Nat.le_of_not_lt hk)
    have hL : ((List.range (max A.length B.length)).map
        (fun i => spAdd (A.getD i []) (B.getD i []))).length ≤ k := by
      simp only [List.length_map, List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hL]
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hA,
      List.getElem?_eq_none hB, toMvPoly_nil]

lemma toTPoly_scale {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (val : ℕ → Ω) (c : SPoly) (A : TPoly) :
    toTPoly val (tpScale c A) =
      Polynomial.C (MvPolynomial.aeval val (toMvPoly c)) * toTPoly val A := by
  ext k
  rw [Polynomial.coeff_C_mul, toTPoly_coeff, toTPoly_coeff]
  unfold tpScale
  by_cases hk : k < A.length
  · have hgd : (A.map (fun s => spMul c s)).getD k [] = spMul c (A.getD k []) := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hgd, toMvPoly_mul, map_mul]
  · have hL : (A.map (fun s => spMul c s)).length ≤ k := by simp only [List.length_map]; omega
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hL,
      List.getElem?_eq_none (Nat.le_of_not_lt hk), toMvPoly_nil]

lemma toTPoly_mul {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (val : ℕ → Ω) (A B : TPoly) :
    toTPoly val (tpMul A B) = toTPoly val A * toTPoly val B := by
  ext k
  rw [Polynomial.coeff_mul, toTPoly_coeff]
  unfold tpMul
  by_cases hk : k < A.length + B.length
  · have hgd : ((List.range (A.length + B.length)).map (fun j =>
        ((List.range (j + 1)).map (fun i => spMul (A.getD i []) (B.getD (j - i) []))).flatten)).getD k [] =
        ((List.range (k + 1)).map (fun i => spMul (A.getD i []) (B.getD (k - i) []))).flatten := by
      simp [List.getD_eq_getElem?_getD, hk]
    rw [hgd, toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
    have hrange : ∀ n : ℕ, ∀ f : ℕ → Ω, ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
      intro n f
      induction n with
      | zero => simp
      | succ n ih =>
        rw [List.range_succ, List.map_append, List.sum_append, Finset.sum_range_succ, ih]; simp
    rw [hrange, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (toTPoly val A).coeff i * (toTPoly val B).coeff j)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Function.comp_def, toMvPoly_mul, map_mul, toTPoly_coeff]
  · have hL : ((List.range (A.length + B.length)).map (fun j =>
        ((List.range (j + 1)).map (fun i => spMul (A.getD i []) (B.getD (j - i) []))).flatten)).length ≤ k := by
      simp only [List.length_map, List.length_range]; omega
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hL, Option.getD_none, toMvPoly_nil, map_zero]
    symm
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [toTPoly_coeff, toTPoly_coeff]
    by_cases hp1 : p.1 < A.length
    · have hp2 : B.length ≤ p.2 := by omega
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none hp2, toMvPoly_nil]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (Nat.le_of_not_lt hp1), toMvPoly_nil]

lemma toTPoly_pow {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (val : ℕ → Ω) (A : TPoly) (n : ℕ) :
    toTPoly val (tpPow A n) = (toTPoly val A) ^ n := by
  induction n with
  | zero => exact toTPoly_one val
  | succ n ih => simp only [tpPow, toTPoly_mul, ih, pow_succ']

lemma aeval_toMvPoly_evalTP {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (val : ℕ → Ω) (A : TPoly) (pt : SPoly) :
    MvPolynomial.aeval val (toMvPoly (evalTP A pt)) =
      (toTPoly val A).eval (MvPolynomial.aeval val (toMvPoly pt)) := by
  unfold evalTP toTPoly
  rw [toMvPoly_flatten, map_list_sum, List.map_map, List.map_map]
  change _ = Polynomial.evalRingHom (MvPolynomial.aeval val (toMvPoly pt)) _
  rw [map_list_sum, List.map_map]
  congr 1
  apply List.map_congr_left
  intro k _
  simp only [Function.comp_def, toMvPoly_mul, toMvPoly_pow, map_mul, map_pow,
    Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]

lemma maxDeg_le (pf : PFType) :
    ∀ t ∈ pf, t.2.1 ≤ maxDeg pf ∧ t.2.2 ≤ maxDeg pf := by
  unfold maxDeg
  have hgen : ∀ (l : PFType) (acc : ℕ),
      (∀ t ∈ l, t.2.1 ≤ l.foldl (fun a s => max a (max s.2.1 s.2.2)) acc ∧
        t.2.2 ≤ l.foldl (fun a s => max a (max s.2.1 s.2.2)) acc) ∧
      acc ≤ l.foldl (fun a s => max a (max s.2.1 s.2.2)) acc := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons]
      have htl := ih (max acc (max hd.2.1 hd.2.2))
      refine ⟨fun t ht => ?_, le_trans (le_max_left _ _) htl.2⟩
      simp only [List.mem_cons] at ht
      rcases ht with rfl | hmem
      · exact ⟨le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) htl.2,
          le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) htl.2⟩
      · exact htl.1 t hmem
  exact (hgen pf 0).1

lemma toTPoly_clearedPoly {Ω : Type} [CommRing Ω] [Algebra ℚ Ω]
    (val : ℕ → Ω) (pf : PFType) (D : ℕ) :
    toTPoly val (clearedPoly pf D) =
      (pf.map (fun t =>
        Polynomial.C (Polynomial.aeval (val 0) (polF t.1)) *
        ((toTPoly val (pxTP D)) ^ t.2.1 * (toTPoly val (dxTP D)) ^ (D - t.2.1) *
         ((toTPoly val (pyTP D)) ^ t.2.2 * (toTPoly val (dyTP D)) ^ (D - t.2.2))))).sum := by
  unfold clearedPoly
  have hgen : ∀ (l : PFType) (acc : TPoly),
      toTPoly val (l.foldl (fun a t =>
        tpAdd a (tpScale (spOfListF t.1)
          (tpMul
            (tpMul (tpPow (pxTP D) t.2.1) (tpPow (dxTP D) (D - t.2.1)))
            (tpMul (tpPow (pyTP D) t.2.2) (tpPow (dyTP D) (D - t.2.2)))))) acc) =
      toTPoly val acc +
        (l.map (fun t =>
          Polynomial.C (Polynomial.aeval (val 0) (polF t.1)) *
          ((toTPoly val (pxTP D)) ^ t.2.1 * (toTPoly val (dxTP D)) ^ (D - t.2.1) *
           ((toTPoly val (pyTP D)) ^ t.2.2 * (toTPoly val (dyTP D)) ^ (D - t.2.2))))).sum := by
    intro l
    induction l with
    | nil => intro acc; simp
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih, toTPoly_add, toTPoly_scale, toTPoly_mul, toTPoly_mul, toTPoly_mul,
        toTPoly_pow, toTPoly_pow, toTPoly_pow, toTPoly_pow, aeval_toMvPoly_spOfListF, add_assoc]
  simpa [toTPoly_nil] using hgen pf []

end IntegralGeometricRationalityAux
