import Mathlib

namespace FieldCurveAtlasAux

open scoped Classical

abbrev AType := List ℚ
abbrev PType := List (AType × ℕ × ℕ)
abbrev NType := List (AType × List ℕ)
abbrev CType := PType × PType × List PType
abbrev InpType := AType × ℕ × List NType

abbrev Frac := ℤ × ℕ
abbrev AFType := List Frac
abbrev PFType := List (AFType × ℕ × ℕ)
abbrev NFType := List (AFType × List ℕ)
abbrev CFType := PFType × PFType × List PFType
abbrev InpFType := AFType × ℕ × List NFType

abbrev Monom := List ℕ
abbrev SPoly := List (Frac × Monom)

abbrev FinCert :=
  ((List AFType × ℕ) × (SPoly × SPoly)) × ((SPoly × SPoly) × SPoly)
abbrev ChartCert :=
  (CFType × (FinCert × FinCert)) ×
  ((NFType × NFType) × ((SPoly × SPoly) × (SPoly × SPoly))) ×
  (List (SPoly × SPoly) × (NFType × List (ℕ × (List SPoly × SPoly))))
abbrev WeilRemCert := List SPoly × SPoly
abbrev BoundCert := (ℕ × List ℤ) × List SPoly
abbrev Cert := (ℕ × List ChartCert) × (List WeilRemCert × List BoundCert)

set_option synthInstance.maxSize 2048 in
instance instPrimcodableSPoly : Primcodable SPoly := inferInstance
set_option synthInstance.maxSize 2048 in
instance instPrimcodableCFType : Primcodable CFType := inferInstance
set_option synthInstance.maxSize 2048 in
instance instPrimcodableInpFType : Primcodable InpFType := inferInstance
set_option synthInstance.maxSize 2048 in
instance instPrimcodableFinCert : Primcodable FinCert := inferInstance
set_option synthInstance.maxSize 2048 in
instance instPrimcodableChartCert : Primcodable ChartCert := inferInstance
set_option synthInstance.maxSize 2048 in
instance instPrimcodableWeilRemCert : Primcodable WeilRemCert := inferInstance
set_option synthInstance.maxSize 2048 in
instance instPrimcodableBoundCert : Primcodable BoundCert := inferInstance
set_option synthInstance.maxSize 2048 in
instance instPrimcodableCert : Primcodable Cert := inferInstance

/-! ## Section 1: Primrec integer arithmetic, mkRatSafe, and Computable ofRat -/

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

lemma mkRatSafe_val {p : ℤ × ℕ} (h : 0 < p.2 ∧ p.1.natAbs.Coprime p.2) :
    mkRatSafe p = (p.1 : ℚ) / (p.2 : ℚ) := by
  unfold mkRatSafe
  split_ifs
  exact (Rat.num_div_den ⟨p.1, p.2, Nat.pos_iff_ne_zero.mp h.1, h.2⟩).symm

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
      cases p hd
      · simp
      · simp; omega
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
    Primrec.option_getD.comp Primrec.decode (Primrec.const (0, 1))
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

def convA (v : AType) : AFType := v.map ofRat
def convN (f : NType) : NFType := f.map (fun t => (convA t.1, t.2))
def convS (s : List NType) : List NFType := s.map convN
def convInp (inp : InpType) : InpFType := (convA inp.1, inp.2.1, convS inp.2.2)

lemma computable_convA : Computable convA :=
  computable_list_map Computable.id (computable_ofRat.comp Computable.snd).to₂

lemma computable_convN : Computable convN :=
  computable_list_map Computable.id
    ((computable_convA.comp (Computable.fst.comp Computable.snd)).pair
      (Computable.snd.comp Computable.snd)).to₂

lemma computable_convS : Computable convS :=
  computable_list_map Computable.id (computable_convN.comp Computable.snd).to₂

lemma computable_convInp : Computable convInp :=
  (computable_convA.comp Computable.fst).pair
    ((Computable.fst.comp Computable.snd).pair
      (computable_convS.comp (Computable.snd.comp Computable.snd)))

/-! ## Section 2: Unreduced fractions, reduced conversions, and sparse multivariate Q-polynomials -/

def fracVal (x : Frac) : ℚ := (x.1 : ℚ) / ((x.2 + 1 : ℕ) : ℚ)
def fracZero : Frac := (0, 0)
def fracOne : Frac := (1, 0)
def fracNeg (x : Frac) : Frac := (-x.1, x.2)
def fracAdd (x y : Frac) : Frac :=
  (x.1 * Int.ofNat (y.2 + 1) + y.1 * Int.ofNat (x.2 + 1), (x.2 + 1) * (y.2 + 1) - 1)
def fracMul (x y : Frac) : Frac :=
  (x.1 * y.1, (x.2 + 1) * (y.2 + 1) - 1)
def fracIsZero (x : Frac) : Bool := decide (x.1 = 0)
def fracIsRed (x : Frac) : Bool := decide (0 < x.2 + 1 ∧ x.1.natAbs.Coprime (x.2 + 1))

def backFrac (x : Frac) : ℚ := mkRatSafe (x.1, x.2 + 1)
def backA (v : AFType) : AType := v.map backFrac
def backP (p : PFType) : PType := p.map (fun t => (backA t.1, t.2))
def backC (c : CFType) : CType := (backP c.1, backP c.2.1, c.2.2.map backP)

def allRedAF (v : AFType) : Bool := v.all fracIsRed
def allRedPF (p : PFType) : Bool := p.all (fun t => allRedAF t.1)
def allRedCF (c : CFType) : Bool :=
  allRedPF c.1 && allRedPF c.2.1 && c.2.2.all allRedPF

lemma fracVal_ofRat (q : ℚ) : fracVal (ofRat q) = q := by
  unfold fracVal ofRat
  have hsub : q.den - 1 + 1 = q.den := Nat.sub_add_cancel q.pos
  rw [hsub]
  exact Rat.num_div_den q

lemma fracIsRed_ofRat (q : ℚ) : fracIsRed (ofRat q) = true := by
  unfold fracIsRed ofRat
  rw [decide_eq_true_eq, Nat.sub_add_cancel q.pos]
  exact ⟨q.pos, q.reduced⟩

lemma backFrac_eq_fracVal {x : Frac} (h : fracIsRed x = true) : backFrac x = fracVal x := by
  unfold fracIsRed at h
  rw [decide_eq_true_eq] at h
  exact mkRatSafe_val h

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

lemma primrec_fracIsRed : Primrec fracIsRed :=
  (primrec_decide (primrec_pos_coprime.comp (primrec_int_natAbs.comp Primrec.fst)
    (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))).of_eq fun _ => rfl

lemma primrec_backFrac : Primrec backFrac :=
  (primrec_mkRatSafe.comp (Primrec.pair Primrec.fst (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))).of_eq
    fun _ => rfl

lemma primrec_backA : Primrec backA :=
  (Primrec.list_map Primrec.id (primrec_backFrac.comp Primrec.snd).to₂).of_eq fun _ => rfl

lemma primrec_backP : Primrec backP :=
  (Primrec.list_map Primrec.id
    (Primrec.pair (primrec_backA.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.snd.comp Primrec.snd)).to₂).of_eq fun _ => rfl

lemma primrec_backC : Primrec backC :=
  (Primrec.pair (primrec_backP.comp Primrec.fst)
    (Primrec.pair (primrec_backP.comp (Primrec.fst.comp Primrec.snd))
      (Primrec.list_map (Primrec.snd.comp Primrec.snd) (primrec_backP.comp Primrec.snd).to₂))).of_eq
    fun _ => rfl

lemma primrec_allRedAF : Primrec allRedAF :=
  (Primrec.list_all Primrec.id (primrec_fracIsRed.comp Primrec.snd).to₂).of_eq fun _ => rfl

lemma primrec_allRedPF : Primrec allRedPF :=
  (Primrec.list_all Primrec.id (primrec_allRedAF.comp (Primrec.fst.comp Primrec.snd)).to₂).of_eq
    fun _ => rfl

lemma primrec_allRedCF : Primrec allRedCF :=
  (primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_allRedPF.comp Primrec.fst)
      (primrec_allRedPF.comp (Primrec.fst.comp Primrec.snd)))
    (Primrec.list_all (Primrec.snd.comp Primrec.snd) (primrec_allRedPF.comp Primrec.snd).to₂)).of_eq
    fun _ => rfl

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

def spNoVar0 (p : SPoly) : Bool :=
  p.all (fun t => decide (t.2.getD 0 0 = 0))

noncomputable def toMvPoly (p : SPoly) : MvPolynomial ℕ ℚ :=
  (p.map (fun t => MvPolynomial.monomial (monToFinsupp t.2) (fracVal t.1))).sum

lemma toMvPoly_nil : toMvPoly [] = 0 := rfl
lemma toMvPoly_one : toMvPoly spOne = 1 := by simp [toMvPoly, spOne, monToFinsupp, fracVal_one]
lemma toMvPoly_var (idx : ℕ) : toMvPoly (spVar idx) = MvPolynomial.X idx := by
  simp [toMvPoly, spVar, monToFinsupp_monVar, fracVal_one, MvPolynomial.X]
lemma toMvPoly_add (p q : SPoly) : toMvPoly (spAdd p q) = toMvPoly p + toMvPoly q := by
  simp [toMvPoly, spAdd]

lemma toMvPoly_flatten (ps : List SPoly) : toMvPoly ps.flatten = (ps.map toMvPoly).sum := by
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
  | succ k ih => simp only [spPow, toMvPoly_mul, ih, pow_succ']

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

lemma exists_toMvPoly_noVar0 (P : MvPolynomial ℕ ℚ) (h0 : ∀ μ ∈ P.support, μ 0 = 0) :
    ∃ s : SPoly, toMvPoly s = P ∧ spNoVar0 s = true := by
  let supp := P.support.toList
  choose mkM hmkM using exists_monToFinsupp
  refine ⟨supp.map (fun μ => (ofRat (P.coeff μ), mkM μ)), ?_, ?_⟩
  · unfold toMvPoly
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
  · unfold spNoVar0
    simp only [List.all_eq_true, List.mem_map, decide_eq_true_eq]
    rintro _ ⟨μ, hμ, rfl⟩
    have hmem : μ ∈ P.support := Finset.mem_toList.mp hμ
    rw [← monToFinsupp_apply, hmkM μ]
    exact h0 μ hmem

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
  have hstep2 : Primrec₂ (fun (x : SPoly × Monom) (st : Frac × (Frac × Monom)) =>
      if monEq st.2.2 x.2 = true then fracAdd st.1 st.2.1 else st.1) :=
    Primrec.ite
      (Primrec.eq.comp
        (primrec_monEq.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
          (Primrec.snd.comp Primrec.fst))
        (Primrec.const true))
      (primrec_fracAdd.comp (Primrec.fst.comp Primrec.snd)
        (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
      (Primrec.fst.comp Primrec.snd)
  exact Primrec.list_foldl Primrec.fst (Primrec.const fracZero) hstep2

lemma primrec_spIsZero : Primrec spIsZero :=
  Primrec.list_all Primrec.id
    (primrec_fracIsZero.comp (primrec_spCoeff.comp Primrec.fst (Primrec.snd.comp Primrec.snd)))

lemma primrec_spEq : Primrec₂ spEq :=
  primrec_spIsZero.comp (Primrec.list_append.comp Primrec.fst (primrec_spNeg.comp Primrec.snd))

lemma primrec_spNoVar0 : Primrec spNoVar0 :=
  Primrec.list_all Primrec.id
    (primrec_decide (Primrec.eq.comp
      ((Primrec.list_getD (0 : ℕ)).comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const 0)))

/-! ## Section 3: Polynomial builders for Spaces 1, 2, 3 and Primrec proofs -/

def spOfAF (v : AFType) : SPoly :=
  (List.range v.length).map (fun k => (v.getD k fracZero, [k]))

def spOfPF (p : PFType) : SPoly :=
  (p.map (fun t => spMul (spOfAF t.1) [(fracOne, [0, t.2.1, t.2.2])])).flatten

def spOfUnivX (R : List AFType) : SPoly :=
  ((List.range R.length).map (fun k => spMul (spOfAF (R.getD k [])) [(fracOne, [0, k, 0])])).flatten

def spOfUnivY (R : List AFType) : SPoly :=
  ((List.range R.length).map (fun k => spMul (spOfAF (R.getD k [])) [(fracOne, [0, 0, k])])).flatten

def maxTermLen (f : NFType) : ℕ :=
  f.foldl (fun m t => max m t.2.length) 0

def okNF (n : ℕ) (f : NFType) : Bool :=
  f.all (fun t => t.2.all (fun i => decide (i < n)))

def spProdVarsShift (idxs : List ℕ) : SPoly :=
  idxs.foldl (fun acc i => spMul acc (spVar (i + 1))) spOne

def spOfNF (f : NFType) : SPoly :=
  (f.map (fun t => spMul (spOfAF t.1) (spProdVarsShift t.2))).flatten

def spProdGS (gs : List PFType) (idxs : List ℕ) : SPoly :=
  idxs.foldl (fun acc i => spMul acc (spOfPF (gs.getD i []))) spOne

def spSubstNF (f : NFType) (gs : List PFType) (q : PFType) : SPoly :=
  let df := maxTermLen f
  let qsp := spOfPF q
  (f.map (fun t => spMul (spOfAF t.1) (spMul (spProdGS gs t.2) (spPow qsp (df - t.2.length))))).flatten

def spComposePF (p : PFType) (h0 h1 : NFType) : SPoly :=
  let s0 := spOfNF h0
  let s1 := spOfNF h1
  (p.map (fun t => spMul (spOfAF t.1) (spMul (spPow s0 t.2.1) (spPow s1 t.2.2)))).flatten

def chartU (v : NFType) (q : PFType) (h0 h1 : NFType) : SPoly :=
  spMul (spOfNF v) (spComposePF q h0 h1)

def chartB (n : ℕ) (c : CFType) (h0 h1 : NFType) : List SPoly :=
  let qcomp := spComposePF c.2.1 h0 h1
  spComposePF c.1 h0 h1 ::
    (List.range n).map (fun k =>
      spAdd (spComposePF (c.2.2.getD k []) h0 h1) (spNeg (spMul (spVar (k + 1)) qcomp)))

def spWeilZ (e i : ℕ) : SPoly :=
  ((List.range e).map (fun t => spMul (spVar (1 + i * e + t)) (spPow (spVar 0) t))).flatten

def spSubstWeilMon (e : ℕ) (m : Monom) : SPoly :=
  (List.range m.length).foldl (fun acc k =>
    spMul acc (spPow (if k = 0 then spVar 0 else spWeilZ e (k - 1)) (m.getD k 0))) spOne

def spSubstWeil (e : ℕ) (F : SPoly) : SPoly :=
  (F.map (fun t => spScale t.1 (spSubstWeilMon e t.2))).flatten

def spSumT (Gs : List SPoly) : SPoly :=
  ((List.range Gs.length).map (fun r => spMul (Gs.getD r []) (spPow (spVar 0) r))).flatten

def spOfIntShift (v k : ℕ) (Q : List ℤ) : SPoly :=
  ((List.range Q.length).map (fun i => spScale (Q.getD i 0, 0) (spPow (spVar v) (k + i)))).flatten

lemma primrec_spOfAF : Primrec spOfAF :=
  Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
    (Primrec.pair
      ((Primrec.list_getD fracZero).comp Primrec.fst Primrec.snd)
      (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))

lemma primrec_spOfPF : Primrec spOfPF := by
  have hmon : Primrec (fun t : AFType × ℕ × ℕ => [(fracOne, [0, t.2.1, t.2.2])]) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const fracOne)
        (Primrec.list_cons.comp (Primrec.const 0)
          (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd)
            (Primrec.list_cons.comp (Primrec.snd.comp Primrec.snd) (Primrec.const [])))))
      (Primrec.const [])
  exact Primrec.list_flatten.comp <|
    Primrec.list_map Primrec.id
      (primrec_spMul.comp (primrec_spOfAF.comp (Primrec.fst.comp Primrec.snd))
        (hmon.comp Primrec.snd))

lemma primrec_spOfUnivX : Primrec spOfUnivX := by
  have hmon : Primrec (fun k : ℕ => [(fracOne, [0, k, 0])]) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const fracOne)
        (Primrec.list_cons.comp (Primrec.const 0)
          (Primrec.list_cons.comp Primrec.id
            (Primrec.list_cons.comp (Primrec.const 0) (Primrec.const [])))))
      (Primrec.const [])
  exact Primrec.list_flatten.comp <|
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (primrec_spMul.comp
        (primrec_spOfAF.comp ((Primrec.list_getD ([] : AFType)).comp Primrec.fst Primrec.snd))
        (hmon.comp Primrec.snd))

lemma primrec_spOfUnivY : Primrec spOfUnivY := by
  have hmon : Primrec (fun k : ℕ => [(fracOne, [0, 0, k])]) :=
    Primrec.list_cons.comp
      (Primrec.pair (Primrec.const fracOne)
        (Primrec.list_cons.comp (Primrec.const 0)
          (Primrec.list_cons.comp (Primrec.const 0)
            (Primrec.list_cons.comp Primrec.id (Primrec.const [])))))
      (Primrec.const [])
  exact Primrec.list_flatten.comp <|
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (primrec_spMul.comp
        (primrec_spOfAF.comp ((Primrec.list_getD ([] : AFType)).comp Primrec.fst Primrec.snd))
        (hmon.comp Primrec.snd))

lemma primrec_maxTermLen : Primrec maxTermLen := by
  have hstep : Primrec₂ (fun (_ : NFType) (st : ℕ × (AFType × List ℕ)) => max st.1 st.2.2.length) :=
    Primrec.nat_max.comp (Primrec.fst.comp Primrec.snd)
      (Primrec.list_length.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl Primrec.id (Primrec.const 0) hstep

lemma primrec_okNF : Primrec₂ okNF := by
  have hinner : Primrec (fun u : (ℕ × NFType) × (AFType × List ℕ) =>
      u.2.2.all (fun i => decide (i < u.1.1))) :=
    Primrec.list_all (Primrec.snd.comp Primrec.snd)
      (primrec_decide (Primrec.nat_lt.comp Primrec.snd (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
  exact (Primrec.list_all Primrec.snd hinner.to₂).of_eq fun _ => rfl

lemma primrec_spProdVarsShift : Primrec spProdVarsShift := by
  have hstep : Primrec₂ (fun (_ : List ℕ) (st : SPoly × ℕ) => spMul st.1 (spVar (st.2 + 1))) :=
    primrec_spMul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_spVar.comp (Primrec.nat_add.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))
  exact Primrec.list_foldl Primrec.id (Primrec.const spOne) hstep

lemma primrec_spOfNF : Primrec spOfNF :=
  Primrec.list_flatten.comp <|
    Primrec.list_map Primrec.id
      (primrec_spMul.comp
        (primrec_spOfAF.comp (Primrec.fst.comp Primrec.snd))
        (primrec_spProdVarsShift.comp (Primrec.snd.comp Primrec.snd)))

lemma primrec_spProdGS : Primrec₂ spProdGS := by
  have hstep : Primrec₂ (fun (x : List PFType × List ℕ) (st : SPoly × ℕ) =>
      spMul st.1 (spOfPF (x.1.getD st.2 []))) :=
    primrec_spMul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_spOfPF.comp ((Primrec.list_getD ([] : PFType)).comp
        (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))
  exact Primrec.list_foldl Primrec.snd (Primrec.const spOne) hstep

lemma primrec_spSubstNF :
    Primrec (fun x : NFType × List PFType × PFType => spSubstNF x.1 x.2.1 x.2.2) := by
  have hterm : Primrec (fun u : (NFType × List PFType × PFType) × (AFType × List ℕ) =>
      spMul (spOfAF u.2.1)
        (spMul (spProdGS u.1.2.1 u.2.2)
          (spPow (spOfPF u.1.2.2) (maxTermLen u.1.1 - u.2.2.length)))) :=
    primrec_spMul.comp
      (primrec_spOfAF.comp (Primrec.fst.comp Primrec.snd))
      (primrec_spMul.comp
        (primrec_spProdGS.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))
        (primrec_spPow.comp
          (primrec_spOfPF.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.nat_sub.comp (primrec_maxTermLen.comp (Primrec.fst.comp Primrec.fst))
            (Primrec.list_length.comp (Primrec.snd.comp Primrec.snd)))))
  exact (Primrec.list_flatten.comp (Primrec.list_map Primrec.fst hterm.to₂)).of_eq fun _ => rfl

lemma primrec_spComposePF :
    Primrec (fun x : PFType × NFType × NFType => spComposePF x.1 x.2.1 x.2.2) := by
  have hterm : Primrec (fun u : (PFType × NFType × NFType) × (AFType × ℕ × ℕ) =>
      spMul (spOfAF u.2.1)
        (spMul (spPow (spOfNF u.1.2.1) u.2.2.1) (spPow (spOfNF u.1.2.2) u.2.2.2))) :=
    primrec_spMul.comp
      (primrec_spOfAF.comp (Primrec.fst.comp Primrec.snd))
      (primrec_spMul.comp
        (primrec_spPow.comp (primrec_spOfNF.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
        (primrec_spPow.comp (primrec_spOfNF.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)))
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact (Primrec.list_flatten.comp (Primrec.list_map Primrec.fst hterm.to₂)).of_eq fun _ => rfl

lemma primrec_chartU :
    Primrec (fun x : (NFType × PFType) × (NFType × NFType) => chartU x.1.1 x.1.2 x.2.1 x.2.2) :=
  (primrec_spMul.comp
    (primrec_spOfNF.comp (Primrec.fst.comp Primrec.fst))
    (primrec_spComposePF.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd))).of_eq
    fun _ => rfl

lemma primrec_chartB :
    Primrec (fun x : (ℕ × CFType) × (NFType × NFType) => chartB x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hn : Primrec (fun x : (ℕ × CFType) × (NFType × NFType) => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun x : (ℕ × CFType) × (NFType × NFType) => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun x : (ℕ × CFType) × (NFType × NFType) => x.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hgs : Primrec (fun x : (ℕ × CFType) × (NFType × NFType) => x.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hh : Primrec (fun x : (ℕ × CFType) × (NFType × NFType) => x.2) := Primrec.snd
  have hpcomp := primrec_spComposePF.comp (Primrec.pair hp hh)
  have hqcomp := primrec_spComposePF.comp (Primrec.pair hq hh)
  have hbody : Primrec (fun u : ((ℕ × CFType) × (NFType × NFType)) × ℕ =>
      spAdd (spComposePF (u.1.1.2.2.2.getD u.2 []) u.1.2.1 u.1.2.2)
        (spNeg (spMul (spVar (u.2 + 1)) (spComposePF u.1.1.2.2.1 u.1.2.1 u.1.2.2)))) :=
    Primrec.list_append.comp
      (primrec_spComposePF.comp
        (Primrec.pair ((Primrec.list_getD ([] : PFType)).comp (hgs.comp Primrec.fst) Primrec.snd)
          (hh.comp Primrec.fst)))
      (primrec_spNeg.comp
        (primrec_spMul.comp (primrec_spVar.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
          (hqcomp.comp Primrec.fst)))
  exact (Primrec.list_cons.comp hpcomp
    (Primrec.list_map (Primrec.list_range.comp hn) hbody.to₂)).of_eq fun _ => rfl

lemma primrec_spWeilZ : Primrec₂ spWeilZ := by
  have hterm : Primrec (fun u : (ℕ × ℕ) × ℕ =>
      spMul (spVar (1 + u.1.2 * u.1.1 + u.2)) (spPow (spVar 0) u.2)) :=
    primrec_spMul.comp
      (primrec_spVar.comp
        (Primrec.nat_add.comp
          (Primrec.nat_add.comp (Primrec.const 1)
            (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst) (Primrec.fst.comp Primrec.fst)))
          Primrec.snd))
      (primrec_spPow.comp (Primrec.const (spVar 0)) Primrec.snd)
  exact (Primrec.list_flatten.comp
    (Primrec.list_map (Primrec.list_range.comp Primrec.fst) hterm.to₂)).of_eq fun _ => rfl

lemma primrec_spSubstWeilMon : Primrec₂ spSubstWeilMon := by
  have hbase : Primrec (fun u : (ℕ × Monom) × (SPoly × ℕ) =>
      if u.2.2 = 0 then spVar 0 else spWeilZ u.1.1 (u.2.2 - 1)) :=
    Primrec.ite (Primrec.eq.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 0))
      (Primrec.const (spVar 0))
      (primrec_spWeilZ.comp (Primrec.fst.comp Primrec.fst)
        (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)))
  have hstep : Primrec (fun u : (ℕ × Monom) × (SPoly × ℕ) =>
      spMul u.2.1 (spPow (if u.2.2 = 0 then spVar 0 else spWeilZ u.1.1 (u.2.2 - 1))
        (u.1.2.getD u.2.2 0))) :=
    primrec_spMul.comp (Primrec.fst.comp Primrec.snd)
      (primrec_spPow.comp hbase
        ((Primrec.list_getD (0 : ℕ)).comp (Primrec.snd.comp Primrec.fst)
          (Primrec.snd.comp Primrec.snd)))
  exact (Primrec.list_foldl (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
    (Primrec.const spOne) hstep.to₂).of_eq fun _ => rfl

lemma primrec_spSubstWeil : Primrec₂ spSubstWeil :=
  (Primrec.list_flatten.comp <|
    Primrec.list_map Primrec.snd
      (primrec_spScale.comp (Primrec.fst.comp Primrec.snd)
        (primrec_spSubstWeilMon.comp (Primrec.fst.comp Primrec.fst)
          (Primrec.snd.comp Primrec.snd))).to₂).of_eq fun _ => rfl

lemma primrec_spSumT : Primrec spSumT :=
  (Primrec.list_flatten.comp <|
    Primrec.list_map (Primrec.list_range.comp Primrec.list_length)
      (primrec_spMul.comp
        ((Primrec.list_getD ([] : SPoly)).comp Primrec.fst Primrec.snd)
        (primrec_spPow.comp (Primrec.const (spVar 0)) Primrec.snd)).to₂).of_eq fun _ => rfl

lemma primrec_spOfIntShift : Primrec (fun x : (ℕ × ℕ) × List ℤ => spOfIntShift x.1.1 x.1.2 x.2) :=
  (Primrec.list_flatten.comp <|
    Primrec.list_map (Primrec.list_range.comp (Primrec.list_length.comp Primrec.snd))
      (primrec_spScale.comp
        (Primrec.pair
          ((Primrec.list_getD (0 : ℤ)).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)
          (Primrec.const 0))
        (primrec_spPow.comp
          (primrec_spVar.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)))
          (Primrec.nat_add.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)) Primrec.snd))).to₂).of_eq
    fun _ => rfl

/-! ## Section 4: Certificate verifier and Primrec proofs -/

def checkFinX (l : AFType) (p q : PFType) (fc : FinCert) : Bool :=
  let R := fc.1.1.1
  let idx := fc.1.1.2
  let u := fc.1.2.1
  let v := fc.1.2.2
  let A := fc.2.1.1
  let B := fc.2.1.2
  let C := fc.2.2
  spEq (spAdd (spAdd (spMul A (spOfPF p)) (spMul B (spOfPF q))) (spMul C (spOfAF l)))
    (spOfUnivX R) &&
  spEq (spAdd (spMul u (spOfAF (R.getD idx []))) (spMul v (spOfAF l))) spOne

def checkFinY (l : AFType) (p q : PFType) (fc : FinCert) : Bool :=
  let R := fc.1.1.1
  let idx := fc.1.1.2
  let u := fc.1.2.1
  let v := fc.1.2.2
  let A := fc.2.1.1
  let B := fc.2.1.2
  let C := fc.2.2
  spEq (spAdd (spAdd (spMul A (spOfPF p)) (spMul B (spOfPF q))) (spMul C (spOfAF l)))
    (spOfUnivY R) &&
  spEq (spAdd (spMul u (spOfAF (R.getD idx []))) (spMul v (spOfAF l))) spOne

def checkFCert (l : AFType) (c : CFType) (f : NFType) (hc : SPoly × SPoly) : Bool :=
  spEq (spSubstNF f c.2.2 c.2.1)
    (spAdd (spMul hc.1 (spOfPF c.1)) (spMul hc.2 (spOfAF l)))

def checkBCert (l : AFType) (sSP : List SPoly) (uSP bSP : SPoly)
    (bc : ℕ × (List SPoly × SPoly)) : Bool :=
  decide (1 ≤ bc.1) &&
  decide (bc.2.1.length = sSP.length) &&
  spEq (spPow (spMul uSP bSP) bc.1) (spAdd (spDot bc.2.1 sSP) (spMul bc.2.2 (spOfAF l)))

def checkChart1 (inp : InpFType) (cc : ChartCert) : Bool :=
  let l := inp.1
  let n := inp.2.1
  let c := cc.1.1
  let finX := cc.1.2.1
  let finY := cc.1.2.2
  let h0 := cc.2.1.1.1
  let h1 := cc.2.1.1.2
  let H0 := cc.2.1.2.1.1
  let H0l := cc.2.1.2.1.2
  let H1 := cc.2.1.2.2.1
  let H1l := cc.2.1.2.2.2
  let v := cc.2.2.2.1
  allRedCF c &&
  decide (c.2.2.length = n) &&
  okNF n h0 && okNF n h1 && okNF n v &&
  checkFinX l c.1 c.2.1 finX &&
  checkFinY l c.1 c.2.1 finY &&
  spEq (spAdd (spSubstNF h0 c.2.2 c.2.1) (spNeg (spMul (spVar 1) (spPow (spOfPF c.2.1) (maxTermLen h0)))))
    (spAdd (spMul H0 (spOfPF c.1)) (spMul H0l (spOfAF l))) &&
  spEq (spAdd (spSubstNF h1 c.2.2 c.2.1) (spNeg (spMul (spVar 2) (spPow (spOfPF c.2.1) (maxTermLen h1)))))
    (spAdd (spMul H1 (spOfPF c.1)) (spMul H1l (spOfAF l)))

def checkChart2 (inp : InpFType) (cc : ChartCert) : Bool :=
  let l := inp.1
  let n := inp.2.1
  let s := inp.2.2
  let c := cc.1.1
  let h0 := cc.2.1.1.1
  let h1 := cc.2.1.1.2
  let fCerts := cc.2.2.1
  let v := cc.2.2.2.1
  let bCerts := cc.2.2.2.2
  let sSP := s.map spOfNF
  let uSP := chartU v c.2.1 h0 h1
  let bSPs := chartB n c h0 h1
  decide (fCerts.length = s.length) &&
  (List.range s.length).all (fun idx =>
    checkFCert l c (s.getD idx []) (fCerts.getD idx ([], []))) &&
  decide (bCerts.length = bSPs.length) &&
  (List.range bSPs.length).all (fun idx =>
    checkBCert l sSP uSP (bSPs.getD idx []) (bCerts.getD idx (0, ([], []))))

def checkChart (inp : InpFType) (cc : ChartCert) : Bool :=
  checkChart1 inp cc && checkChart2 inp cc

def checkWeilRem (l : AFType) (e : ℕ) (F : SPoly) (wc : WeilRemCert) : Bool :=
  decide (wc.1.length = e) &&
  wc.1.all spNoVar0 &&
  spEq (spSubstWeil e F) (spAdd (spSumT wc.1) (spMul wc.2 (spOfAF l)))

def checkBound (G_all : List SPoly) (idx : ℕ) (bc : BoundCert) : Bool :=
  let k := bc.1.1
  let Q := bc.1.2
  let As := bc.2
  decide (1 ≤ Q.length) &&
  decide (Q.getD 0 0 ≠ 0) &&
  decide (Q.getD (Q.length - 1) 0 ≠ 0) &&
  decide (As.length = G_all.length) &&
  spEq (spDot As G_all) (spOfIntShift (1 + idx) k Q)

def checkDeg (l : AFType) (e : ℕ) : Bool :=
  decide (1 ≤ e) &&
  fracIsZero (fracAdd (l.getD e fracZero) (fracNeg fracOne)) &&
  (List.range l.length).all (fun k => if e < k then fracIsZero (l.getD k fracZero) else true)

def allSysSP (s : List NFType) (ccs : List ChartCert) : List SPoly :=
  s.map spOfNF ++ ccs.map (fun cc => chartU cc.2.2.2.1 cc.1.1.2.1 cc.2.1.1.1 cc.2.1.1.2)

def checkCert (inp : InpFType) (cert : Cert) : Bool :=
  let l := inp.1
  let n := inp.2.1
  let s := inp.2.2
  let e := cert.1.1
  let ccs := cert.1.2
  let wcs := cert.2.1
  let bcs := cert.2.2
  let sAll := allSysSP s ccs
  let gAll := (wcs.map Prod.fst).flatten
  checkDeg l e &&
  ccs.all (fun cc => checkChart inp cc) &&
  decide (wcs.length = sAll.length) &&
  (List.range sAll.length).all (fun idx =>
    checkWeilRem l e (sAll.getD idx []) (wcs.getD idx ([], []))) &&
  decide (bcs.length = n * e) &&
  (List.range (n * e)).all (fun idx =>
    checkBound gAll idx (bcs.getD idx ((0, []), [])))

lemma primrec_checkFinX :
    Primrec (fun x : (AFType × PFType × PFType) × FinCert => checkFinX x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have hl : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.1.1) := Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hR : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hidx : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hu : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hv : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hA : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hB : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hC : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have c1 := primrec_spEq.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (primrec_spMul.comp hA (primrec_spOfPF.comp hp))
        (primrec_spMul.comp hB (primrec_spOfPF.comp hq)))
      (primrec_spMul.comp hC (primrec_spOfAF.comp hl)))
    (primrec_spOfUnivX.comp hR)
  have c2 := primrec_spEq.comp
    (Primrec.list_append.comp
      (primrec_spMul.comp hu (primrec_spOfAF.comp ((Primrec.list_getD ([] : AFType)).comp hR hidx)))
      (primrec_spMul.comp hv (primrec_spOfAF.comp hl)))
    (Primrec.const spOne)
  exact (primrec_bool_and.comp c1 c2).of_eq fun _ => rfl

lemma primrec_checkFinY :
    Primrec (fun x : (AFType × PFType × PFType) × FinCert => checkFinY x.1.1 x.1.2.1 x.1.2.2 x.2) := by
  have hl : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.1.1) := Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hR : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hidx : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))
  have hu : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hv : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hA : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hB : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
  have hC : Primrec (fun x : (AFType × PFType × PFType) × FinCert => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have c1 := primrec_spEq.comp
    (Primrec.list_append.comp
      (Primrec.list_append.comp
        (primrec_spMul.comp hA (primrec_spOfPF.comp hp))
        (primrec_spMul.comp hB (primrec_spOfPF.comp hq)))
      (primrec_spMul.comp hC (primrec_spOfAF.comp hl)))
    (primrec_spOfUnivY.comp hR)
  have c2 := primrec_spEq.comp
    (Primrec.list_append.comp
      (primrec_spMul.comp hu (primrec_spOfAF.comp ((Primrec.list_getD ([] : AFType)).comp hR hidx)))
      (primrec_spMul.comp hv (primrec_spOfAF.comp hl)))
    (Primrec.const spOne)
  exact (primrec_bool_and.comp c1 c2).of_eq fun _ => rfl

lemma primrec_checkFCert :
    Primrec (fun x : (AFType × CFType) × (NFType × (SPoly × SPoly)) =>
      checkFCert x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hl : Primrec (fun x : (AFType × CFType) × (NFType × (SPoly × SPoly)) => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hp : Primrec (fun x : (AFType × CFType) × (NFType × (SPoly × SPoly)) => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hq : Primrec (fun x : (AFType × CFType) × (NFType × (SPoly × SPoly)) => x.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hgs : Primrec (fun x : (AFType × CFType) × (NFType × (SPoly × SPoly)) => x.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.fst))
  have hf : Primrec (fun x : (AFType × CFType) × (NFType × (SPoly × SPoly)) => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have h1 : Primrec (fun x : (AFType × CFType) × (NFType × (SPoly × SPoly)) => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have h2 : Primrec (fun x : (AFType × CFType) × (NFType × (SPoly × SPoly)) => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  exact (primrec_spEq.comp
    (primrec_spSubstNF.comp (Primrec.pair hf (Primrec.pair hgs hq)))
    (Primrec.list_append.comp
      (primrec_spMul.comp h1 (primrec_spOfPF.comp hp))
      (primrec_spMul.comp h2 (primrec_spOfAF.comp hl)))).of_eq fun _ => rfl

lemma primrec_checkBCert :
    Primrec (fun x : ((AFType × List SPoly) × (SPoly × SPoly)) × (ℕ × (List SPoly × SPoly)) =>
      checkBCert x.1.1.1 x.1.1.2 x.1.2.1 x.1.2.2 x.2) := by
  have hl : Primrec (fun x : ((AFType × List SPoly) × (SPoly × SPoly)) × (ℕ × (List SPoly × SPoly)) =>
      x.1.1.1) := Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have hs : Primrec (fun x : ((AFType × List SPoly) × (SPoly × SPoly)) × (ℕ × (List SPoly × SPoly)) =>
      x.1.1.2) := Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hu : Primrec (fun x : ((AFType × List SPoly) × (SPoly × SPoly)) × (ℕ × (List SPoly × SPoly)) =>
      x.1.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hb : Primrec (fun x : ((AFType × List SPoly) × (SPoly × SPoly)) × (ℕ × (List SPoly × SPoly)) =>
      x.1.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hN : Primrec (fun x : ((AFType × List SPoly) × (SPoly × SPoly)) × (ℕ × (List SPoly × SPoly)) =>
      x.2.1) := Primrec.fst.comp Primrec.snd
  have hcs : Primrec (fun x : ((AFType × List SPoly) × (SPoly × SPoly)) × (ℕ × (List SPoly × SPoly)) =>
      x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hcl : Primrec (fun x : ((AFType × List SPoly) × (SPoly × SPoly)) × (ℕ × (List SPoly × SPoly)) =>
      x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have c1 := primrec_decide (Primrec.nat_le.comp (Primrec.const 1) hN)
  have c2 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hcs) (Primrec.list_length.comp hs))
  have c3 := primrec_spEq.comp
    (primrec_spPow.comp (primrec_spMul.comp hu hb) hN)
    (Primrec.list_append.comp (primrec_spDot.comp hcs hs) (primrec_spMul.comp hcl (primrec_spOfAF.comp hl)))
  exact (primrec_bool_and.comp (primrec_bool_and.comp c1 c2) c3).of_eq fun _ => rfl

set_option synthInstance.maxSize 2048 in
lemma primrec_checkChart1 : Primrec₂ checkChart1 := by
  have hl : Primrec (fun x : InpFType × ChartCert => x.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun x : InpFType × ChartCert => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun x : InpFType × ChartCert => x.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hp : Primrec (fun x : InpFType × ChartCert => x.2.1.1.1) := Primrec.fst.comp hc
  have hq : Primrec (fun x : InpFType × ChartCert => x.2.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hc)
  have hgs : Primrec (fun x : InpFType × ChartCert => x.2.1.1.2.2) := Primrec.snd.comp (Primrec.snd.comp hc)
  have hfx : Primrec (fun x : InpFType × ChartCert => x.2.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hfy : Primrec (fun x : InpFType × ChartCert => x.2.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
  have hh0 : Primrec (fun x : InpFType × ChartCert => x.2.2.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hh1 : Primrec (fun x : InpFType × ChartCert => x.2.2.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hH0 : Primrec (fun x : InpFType × ChartCert => x.2.2.1.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  have hH0l : Primrec (fun x : InpFType × ChartCert => x.2.2.1.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  have hH1 : Primrec (fun x : InpFType × ChartCert => x.2.2.1.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  have hH1l : Primrec (fun x : InpFType × ChartCert => x.2.2.1.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))
  have hv : Primrec (fun x : InpFType × ChartCert => x.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have b1 := primrec_allRedCF.comp hc
  have b2 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hgs) hn)
  have b3 := primrec_okNF.comp hn hh0
  have b4 := primrec_okNF.comp hn hh1
  have b5 := primrec_okNF.comp hn hv
  have b6 := primrec_checkFinX.comp (Primrec.pair (Primrec.pair hl (Primrec.pair hp hq)) hfx)
  have b7 := primrec_checkFinY.comp (Primrec.pair (Primrec.pair hl (Primrec.pair hp hq)) hfy)
  have b8 := primrec_spEq.comp
    (Primrec.list_append.comp
      (primrec_spSubstNF.comp (Primrec.pair hh0 (Primrec.pair hgs hq)))
      (primrec_spNeg.comp (primrec_spMul.comp (Primrec.const (spVar 1))
        (primrec_spPow.comp (primrec_spOfPF.comp hq) (primrec_maxTermLen.comp hh0)))))
    (Primrec.list_append.comp (primrec_spMul.comp hH0 (primrec_spOfPF.comp hp))
      (primrec_spMul.comp hH0l (primrec_spOfAF.comp hl)))
  have b9 := primrec_spEq.comp
    (Primrec.list_append.comp
      (primrec_spSubstNF.comp (Primrec.pair hh1 (Primrec.pair hgs hq)))
      (primrec_spNeg.comp (primrec_spMul.comp (Primrec.const (spVar 2))
        (primrec_spPow.comp (primrec_spOfPF.comp hq) (primrec_maxTermLen.comp hh1)))))
    (Primrec.list_append.comp (primrec_spMul.comp hH1 (primrec_spOfPF.comp hp))
      (primrec_spMul.comp hH1l (primrec_spOfAF.comp hl)))
  have hall := primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp
        (primrec_bool_and.comp
          (primrec_bool_and.comp
            (primrec_bool_and.comp
              (primrec_bool_and.comp (primrec_bool_and.comp b1 b2) b3) b4) b5) b6) b7) b8) b9
  exact hall.of_eq fun _ => rfl

def checkFCerts (l : AFType) (c : CFType) (s : List NFType) (fcs : List (SPoly × SPoly)) : Bool :=
  decide (fcs.length = s.length) &&
  (List.range s.length).all (fun idx =>
    checkFCert l c (s.getD idx []) (fcs.getD idx ([], [])))

def checkBCerts (l : AFType) (sSP : List SPoly) (uSP : SPoly) (bSPs : List SPoly)
    (bcs : List (ℕ × (List SPoly × SPoly))) : Bool :=
  decide (bcs.length = bSPs.length) &&
  (List.range bSPs.length).all (fun idx =>
    checkBCert l sSP uSP (bSPs.getD idx []) (bcs.getD idx (0, ([], []))))

lemma primrec_checkFCerts :
    Primrec (fun x : (AFType × CFType) × (List NFType × List (SPoly × SPoly)) =>
      checkFCerts x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hl : Primrec (fun x : (AFType × CFType) × (List NFType × List (SPoly × SPoly)) => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hc : Primrec (fun x : (AFType × CFType) × (List NFType × List (SPoly × SPoly)) => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hs : Primrec (fun x : (AFType × CFType) × (List NFType × List (SPoly × SPoly)) => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hfcs : Primrec (fun x : (AFType × CFType) × (List NFType × List (SPoly × SPoly)) => x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have b1 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hfcs) (Primrec.list_length.comp hs))
  have hstep :=
    primrec_checkFCert.comp
      (Primrec.pair
        (Primrec.pair (hl.comp Primrec.fst) (hc.comp Primrec.fst))
        (Primrec.pair
          ((Primrec.list_getD ([] : NFType)).comp (hs.comp Primrec.fst) Primrec.snd)
          ((Primrec.list_getD (([], []) : SPoly × SPoly)).comp (hfcs.comp Primrec.fst) Primrec.snd)))
  have b2 := Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp hs)) hstep.to₂
  exact (primrec_bool_and.comp b1 b2).of_eq fun _ => rfl

lemma primrec_checkBCerts :
    Primrec (fun x : (AFType × List SPoly) × (SPoly × (List SPoly × List (ℕ × (List SPoly × SPoly)))) =>
      checkBCerts x.1.1 x.1.2 x.2.1 x.2.2.1 x.2.2.2) := by
  have hl : Primrec (fun x : (AFType × List SPoly) × (SPoly × (List SPoly × List (ℕ × (List SPoly × SPoly)))) => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hsSP : Primrec (fun x : (AFType × List SPoly) × (SPoly × (List SPoly × List (ℕ × (List SPoly × SPoly)))) => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have huSP : Primrec (fun x : (AFType × List SPoly) × (SPoly × (List SPoly × List (ℕ × (List SPoly × SPoly)))) => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hbSPs : Primrec (fun x : (AFType × List SPoly) × (SPoly × (List SPoly × List (ℕ × (List SPoly × SPoly)))) => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hbcs : Primrec (fun x : (AFType × List SPoly) × (SPoly × (List SPoly × List (ℕ × (List SPoly × SPoly)))) => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have b1 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hbcs) (Primrec.list_length.comp hbSPs))
  have hstep :=
    primrec_checkBCert.comp
      (Primrec.pair
        (Primrec.pair
          (Primrec.pair (hl.comp Primrec.fst) (hsSP.comp Primrec.fst))
          (Primrec.pair (huSP.comp Primrec.fst)
            ((Primrec.list_getD ([] : SPoly)).comp (hbSPs.comp Primrec.fst) Primrec.snd)))
        ((Primrec.list_getD ((0, ([], [])) : ℕ × (List SPoly × SPoly))).comp (hbcs.comp Primrec.fst) Primrec.snd))
  have b2 := Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp hbSPs)) hstep.to₂
  exact (primrec_bool_and.comp b1 b2).of_eq fun _ => rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
lemma primrec_checkChart2 : Primrec₂ checkChart2 := by
  have hl : Primrec (fun x : InpFType × ChartCert => x.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun x : InpFType × ChartCert => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun x : InpFType × ChartCert => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have hc : Primrec (fun x : InpFType × ChartCert => x.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hq : Primrec (fun x : InpFType × ChartCert => x.2.1.1.2.1) := Primrec.fst.comp (Primrec.snd.comp hc)
  have hh0 : Primrec (fun x : InpFType × ChartCert => x.2.2.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hh1 : Primrec (fun x : InpFType × ChartCert => x.2.2.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd)))
  have hfcs : Primrec (fun x : InpFType × ChartCert => x.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
  have hv : Primrec (fun x : InpFType × ChartCert => x.2.2.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hbcs : Primrec (fun x : InpFType × ChartCert => x.2.2.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
  have hsSP := Primrec.list_map hs (primrec_spOfNF.comp Primrec.snd).to₂
  have huSP := primrec_chartU.comp (Primrec.pair (Primrec.pair hv hq) (Primrec.pair hh0 hh1))
  have hbSPs := primrec_chartB.comp (Primrec.pair (Primrec.pair hn hc) (Primrec.pair hh0 hh1))
  have p1 := primrec_checkFCerts.comp (Primrec.pair (Primrec.pair hl hc) (Primrec.pair hs hfcs))
  have p2 := primrec_checkBCerts.comp (Primrec.pair (Primrec.pair hl hsSP) (Primrec.pair huSP (Primrec.pair hbSPs hbcs)))
  refine (primrec_bool_and.comp p1 p2).of_eq fun x => ?_
  unfold checkChart2 checkFCerts checkBCerts
  simp only [Bool.and_assoc]

set_option synthInstance.maxSize 2048 in
lemma primrec_checkChart : Primrec₂ checkChart :=
  (primrec_bool_and.comp primrec_checkChart1 primrec_checkChart2).of_eq fun _ => rfl

lemma primrec_checkWeilRem :
    Primrec (fun x : ((AFType × ℕ) × SPoly) × WeilRemCert =>
      checkWeilRem x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have hl : Primrec (fun x : ((AFType × ℕ) × SPoly) × WeilRemCert => x.1.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.fst)
  have he : Primrec (fun x : ((AFType × ℕ) × SPoly) × WeilRemCert => x.1.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.fst)
  have hF : Primrec (fun x : ((AFType × ℕ) × SPoly) × WeilRemCert => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hGs : Primrec (fun x : ((AFType × ℕ) × SPoly) × WeilRemCert => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hQ : Primrec (fun x : ((AFType × ℕ) × SPoly) × WeilRemCert => x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have c1 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hGs) he)
  have c2 := Primrec.list_all hGs (primrec_spNoVar0.comp Primrec.snd).to₂
  have c3 := primrec_spEq.comp
    (primrec_spSubstWeil.comp he hF)
    (Primrec.list_append.comp (primrec_spSumT.comp hGs) (primrec_spMul.comp hQ (primrec_spOfAF.comp hl)))
  exact (primrec_bool_and.comp (primrec_bool_and.comp c1 c2) c3).of_eq fun _ => rfl

lemma primrec_checkBound :
    Primrec (fun x : (List SPoly × ℕ) × BoundCert => checkBound x.1.1 x.1.2 x.2) := by
  have hG : Primrec (fun x : (List SPoly × ℕ) × BoundCert => x.1.1) := Primrec.fst.comp Primrec.fst
  have hidx : Primrec (fun x : (List SPoly × ℕ) × BoundCert => x.1.2) := Primrec.snd.comp Primrec.fst
  have hk : Primrec (fun x : (List SPoly × ℕ) × BoundCert => x.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hQ : Primrec (fun x : (List SPoly × ℕ) × BoundCert => x.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hAs : Primrec (fun x : (List SPoly × ℕ) × BoundCert => x.2.2) := Primrec.snd.comp Primrec.snd
  have hlen := Primrec.list_length.comp hQ
  have c1 := primrec_decide (Primrec.nat_le.comp (Primrec.const 1) hlen)
  have c2 := primrec_decide (PrimrecPred.not (Primrec.eq.comp
    ((Primrec.list_getD (0 : ℤ)).comp hQ (Primrec.const 0)) (Primrec.const (0 : ℤ))))
  have c3 := primrec_decide (PrimrecPred.not (Primrec.eq.comp
    ((Primrec.list_getD (0 : ℤ)).comp hQ (Primrec.nat_sub.comp hlen (Primrec.const 1)))
    (Primrec.const (0 : ℤ))))
  have c4 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hAs) (Primrec.list_length.comp hG))
  have c5 := primrec_spEq.comp
    (primrec_spDot.comp hAs hG)
    (primrec_spOfIntShift.comp (Primrec.pair (Primrec.pair (Primrec.nat_add.comp (Primrec.const 1) hidx) hk) hQ))
  exact (primrec_bool_and.comp
    (primrec_bool_and.comp
      (primrec_bool_and.comp (primrec_bool_and.comp c1 c2) c3) c4) c5).of_eq fun _ => rfl

lemma primrec_checkDeg : Primrec₂ checkDeg := by
  have hl : Primrec (fun x : AFType × ℕ => x.1) := Primrec.fst
  have he : Primrec (fun x : AFType × ℕ => x.2) := Primrec.snd
  have c1 := primrec_decide (Primrec.nat_le.comp (Primrec.const 1) he)
  have c2 := primrec_fracIsZero.comp
    (primrec_fracAdd.comp ((Primrec.list_getD fracZero).comp hl he)
      (Primrec.const (fracNeg fracOne)))
  have hstep := Primrec.ite
    (Primrec.nat_lt.comp (he.comp Primrec.fst) Primrec.snd)
    (primrec_fracIsZero.comp ((Primrec.list_getD fracZero).comp (hl.comp Primrec.fst) Primrec.snd))
    (Primrec.const true)
  have c3 := Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp hl)) hstep.to₂
  refine (primrec_bool_and.comp (primrec_bool_and.comp c1 c2) c3).of_eq fun x => ?_
  unfold checkDeg
  rfl

set_option synthInstance.maxSize 2048 in
lemma primrec_allSysSP : Primrec₂ allSysSP :=
  (Primrec.list_append.comp
    (Primrec.list_map Primrec.fst (primrec_spOfNF.comp Primrec.snd).to₂)
    (Primrec.list_map Primrec.snd
      (primrec_chartU.comp
        (Primrec.pair
          (Primrec.pair
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
            (Primrec.fst.comp (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd)))))
          (Primrec.fst.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))))).to₂)).of_eq
    fun _ => rfl

def checkCharts (inp : InpFType) (ccs : List ChartCert) : Bool :=
  ccs.all (fun cc => checkChart inp cc)

def checkWeilRems (l : AFType) (e : ℕ) (sAll : List SPoly) (wcs : List WeilRemCert) : Bool :=
  decide (wcs.length = sAll.length) &&
  (List.range sAll.length).all (fun idx =>
    checkWeilRem l e (sAll.getD idx []) (wcs.getD idx ([], [])))

def checkBounds (gAll : List SPoly) (ne : ℕ) (bcs : List BoundCert) : Bool :=
  decide (bcs.length = ne) &&
  (List.range ne).all (fun idx =>
    checkBound gAll idx (bcs.getD idx ((0, []), [])))

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
lemma primrec_checkCharts : Primrec₂ checkCharts :=
  (Primrec.list_all Primrec.snd (primrec_checkChart.comp (Primrec.fst.comp Primrec.fst) Primrec.snd).to₂).of_eq
    fun _ => rfl

lemma primrec_checkWeilRems :
    Primrec (fun x : (AFType × ℕ) × (List SPoly × List WeilRemCert) =>
      checkWeilRems x.1.1 x.1.2 x.2.1 x.2.2) := by
  have hl : Primrec (fun x : (AFType × ℕ) × (List SPoly × List WeilRemCert) => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have he : Primrec (fun x : (AFType × ℕ) × (List SPoly × List WeilRemCert) => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hsAll : Primrec (fun x : (AFType × ℕ) × (List SPoly × List WeilRemCert) => x.2.1) :=
    Primrec.fst.comp Primrec.snd
  have hwcs : Primrec (fun x : (AFType × ℕ) × (List SPoly × List WeilRemCert) => x.2.2) :=
    Primrec.snd.comp Primrec.snd
  have b1 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hwcs) (Primrec.list_length.comp hsAll))
  have hstep :=
    primrec_checkWeilRem.comp
      (Primrec.pair
        (Primrec.pair (Primrec.pair (hl.comp Primrec.fst) (he.comp Primrec.fst))
          ((Primrec.list_getD ([] : SPoly)).comp (hsAll.comp Primrec.fst) Primrec.snd))
        ((Primrec.list_getD (([], []) : WeilRemCert)).comp (hwcs.comp Primrec.fst) Primrec.snd))
  have b2 := Primrec.list_all (Primrec.list_range.comp (Primrec.list_length.comp hsAll)) hstep.to₂
  exact (primrec_bool_and.comp b1 b2).of_eq fun _ => rfl

lemma primrec_checkBounds :
    Primrec (fun x : (List SPoly × ℕ) × List BoundCert =>
      checkBounds x.1.1 x.1.2 x.2) := by
  have hgAll : Primrec (fun x : (List SPoly × ℕ) × List BoundCert => x.1.1) :=
    Primrec.fst.comp Primrec.fst
  have hne : Primrec (fun x : (List SPoly × ℕ) × List BoundCert => x.1.2) :=
    Primrec.snd.comp Primrec.fst
  have hbcs : Primrec (fun x : (List SPoly × ℕ) × List BoundCert => x.2) := Primrec.snd
  have b1 := primrec_decide (Primrec.eq.comp (Primrec.list_length.comp hbcs) hne)
  have hstep :=
    primrec_checkBound.comp
      (Primrec.pair (Primrec.pair (hgAll.comp Primrec.fst) Primrec.snd)
        ((Primrec.list_getD (((0, []), []) : BoundCert)).comp (hbcs.comp Primrec.fst) Primrec.snd))
  have b2 := Primrec.list_all (Primrec.list_range.comp hne) hstep.to₂
  exact (primrec_bool_and.comp b1 b2).of_eq fun _ => rfl

set_option maxHeartbeats 800000 in
set_option synthInstance.maxSize 2048 in
lemma primrec_checkCert : Primrec₂ checkCert := by
  have hl : Primrec (fun x : InpFType × Cert => x.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun x : InpFType × Cert => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun x : InpFType × Cert => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have he : Primrec (fun x : InpFType × Cert => x.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hccs : Primrec (fun x : InpFType × Cert => x.2.1.2) :=
    Primrec.snd.comp (Primrec.fst.comp Primrec.snd)
  have hwcs : Primrec (fun x : InpFType × Cert => x.2.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hbcs : Primrec (fun x : InpFType × Cert => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hsAll := primrec_allSysSP.comp hs hccs
  have hgAll := Primrec.list_flatten.comp (Primrec.list_map hwcs (Primrec.fst.comp Primrec.snd).to₂)
  have hne := Primrec.nat_mul.comp hn he
  have p1 := primrec_checkDeg.comp hl he
  have p2 := primrec_checkCharts.comp Primrec.fst hccs
  have p3 := primrec_checkWeilRems.comp (Primrec.pair (Primrec.pair hl he) (Primrec.pair hsAll hwcs))
  have p4 := primrec_checkBounds.comp (Primrec.pair (Primrec.pair hgAll hne) hbcs)
  refine (primrec_bool_and.comp (primrec_bool_and.comp (primrec_bool_and.comp p1 p2) p3) p4).of_eq fun x => ?_
  unfold checkCert checkCharts checkWeilRems checkBounds
  simp only [Bool.and_assoc]

/-! ## Section 5: Univariate poly mod l, candidate enumeration, and main Partrec function -/

def afAdd (p q : AFType) : AFType :=
  (List.range (max p.length q.length)).map (fun k => fracAdd (p.getD k fracZero) (q.getD k fracZero))

def afMul (p q : AFType) : AFType :=
  (List.range (p.length + q.length)).map (fun k =>
    (List.range (k + 1)).foldl (fun acc i =>
      fracAdd acc (fracMul (p.getD i fracZero) (q.getD (k - i) fracZero))) fracZero)

def polyModStep (l : AFType) (e : ℕ) (r : AFType) : AFType :=
  if r.length ≤ e then r
  else
    let m := r.length - 1
    let c := r.getD m fracZero
    (List.range m).map (fun k =>
      if m - e ≤ k then fracAdd (r.getD k fracZero) (fracNeg (fracMul c (l.getD (k - (m - e)) fracZero)))
      else r.getD k fracZero)

def polyMod (l : AFType) (e : ℕ) (r : AFType) : AFType :=
  r.length.rec (motive := fun _ => AFType) r (fun _ acc => polyModStep l e acc)

def evalTermAF (w : List AFType) (idxs : List ℕ) : AFType :=
  idxs.foldl (fun p i => afMul p (w.getD i [])) [fracOne]

def evalNFAtAF (f : NFType) (w : List AFType) : AFType :=
  f.foldl (fun acc t => afAdd acc (afMul t.1 (evalTermAF w t.2))) []

def pointSatisfiesS (l : AFType) (e : ℕ) (s : List NFType) (w : List AFType) : Bool :=
  s.all (fun f => (polyMod l e (evalNFAtAF f w)).all fracIsZero)

def nums (N : ℕ) : List ℤ :=
  (List.range (N + 1)).map Int.ofNat ++
  (List.range N).map (fun k => -(Int.ofNat (k + 1)))

def dens (D : ℕ) : List ℕ :=
  (List.range D).map (fun k => k + 1)

def redFracs (N D : ℕ) : List Frac :=
  ((nums N).map (fun z =>
    ((dens D).map (fun b =>
      if 0 < b ∧ z.natAbs.Coprime b then [(z, b - 1)] else [])).flatten)).flatten

def boundFracs (bc : BoundCert) : List Frac :=
  let Q := bc.1.2
  redFracs (Q.getD 0 0).natAbs (Q.getD (Q.length - 1) 0).natAbs

def prodLists (ls : List (List Frac)) : List (List Frac) :=
  ls.foldl (fun acc cs =>
    (acc.map (fun row => cs.map (fun c => row ++ [c]))).flatten) [[]]

def chunkPoint (n e : ℕ) (y : List Frac) : List AFType :=
  (List.range n).map (fun i => (List.range e).map (fun t => y.getD (i * e + t) fracZero))

def consPointIf (b : Bool) (w : List AFType) (acc : List (List AFType)) : List (List AFType) :=
  if b = true then w :: acc else acc

def enumPtsF (inp : InpFType) (cert : Cert) : List (List AFType) :=
  let l := inp.1
  let n := inp.2.1
  let s := inp.2.2
  let e := cert.1.1
  let cands := prodLists (cert.2.2.map boundFracs)
  cands.foldl (fun acc y =>
    let w := chunkPoint n e y
    consPointIf (pointSatisfiesS l e s w) w acc) []

def buildOutput (inp : InpFType) (cert : Cert) : List (List AType) × List CType :=
  ((enumPtsF inp cert).map (fun w => w.map backA),
   cert.1.2.map (fun cc => backC cc.1.1))

def defaultCert : Cert := ((0, []), ([], []))

set_option synthInstance.maxSize 2048 in
def decCert (n : ℕ) : Cert :=
  (Encodable.decode (α := Cert) n).getD defaultCert

def checkAt (inp : InpFType) (n : ℕ) : Bool :=
  checkCert inp (decCert n)

def searchCert (inp : InpFType) : Part ℕ :=
  Nat.rfind (fun n => checkAt inp n)

def solveF (inp : InpFType) : Part (List (List AType) × List CType) :=
  (searchCert inp).map (fun n => buildOutput inp (decCert n))

def solveMain (inp : InpType) : Part (List (List AType) × List CType) :=
  solveF (convInp inp)

lemma primrec_afAdd : Primrec₂ afAdd := by
  have hmax : Primrec (fun p : AFType × AFType => max p.1.length p.2.length) :=
    Primrec.nat_max.comp (Primrec.list_length.comp Primrec.fst) (Primrec.list_length.comp Primrec.snd)
  exact (Primrec.list_map (Primrec.list_range.comp hmax)
    (primrec_fracAdd.comp
      ((Primrec.list_getD fracZero).comp (Primrec.fst.comp Primrec.fst) Primrec.snd)
      ((Primrec.list_getD fracZero).comp (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂).of_eq fun _ => rfl

lemma primrec_afMul : Primrec₂ afMul := by
  have hstep : Primrec (fun u : ((AFType × AFType) × ℕ) × (Frac × ℕ) =>
      fracAdd u.2.1 (fracMul (u.1.1.1.getD u.2.2 fracZero) (u.1.1.2.getD (u.1.2 - u.2.2) fracZero))) :=
    primrec_fracAdd.comp (Primrec.fst.comp Primrec.snd)
      (primrec_fracMul.comp
        ((Primrec.list_getD fracZero).comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.snd.comp Primrec.snd))
        ((Primrec.list_getD fracZero).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
          (Primrec.nat_sub.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))))
  have hcoeff : Primrec (fun u : (AFType × AFType) × ℕ =>
      (List.range (u.2 + 1)).foldl (fun acc i =>
        fracAdd acc (fracMul (u.1.1.getD i fracZero) (u.1.2.getD (u.2 - i) fracZero))) fracZero) :=
    Primrec.list_foldl
      (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))
      (Primrec.const fracZero) hstep.to₂
  exact (Primrec.list_map
    (Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.list_length.comp Primrec.fst)
      (Primrec.list_length.comp Primrec.snd)))
    hcoeff.to₂).of_eq fun _ => rfl

lemma primrec_polyModStep : Primrec (fun x : (AFType × ℕ) × AFType => polyModStep x.1.1 x.1.2 x.2) := by
  have hl : Primrec (fun x : (AFType × ℕ) × AFType => x.1.1) := Primrec.fst.comp Primrec.fst
  have he : Primrec (fun x : (AFType × ℕ) × AFType => x.1.2) := Primrec.snd.comp Primrec.fst
  have hr : Primrec (fun x : (AFType × ℕ) × AFType => x.2) := Primrec.snd
  have hm := Primrec.nat_sub.comp (Primrec.list_length.comp hr) (Primrec.const 1)
  have hc := (Primrec.list_getD fracZero).comp hr hm
  have hcond := Primrec.nat_le.comp (Primrec.list_length.comp hr) he
  have hm_e : Primrec (fun u : ((AFType × ℕ) × AFType) × ℕ => u.1.2.length - 1 - u.1.1.2) :=
    Primrec.nat_sub.comp (hm.comp Primrec.fst) (he.comp Primrec.fst)
  have hbody := Primrec.ite (Primrec.nat_le.comp hm_e Primrec.snd)
    (primrec_fracAdd.comp
      ((Primrec.list_getD fracZero).comp (hr.comp Primrec.fst) Primrec.snd)
      (primrec_fracNeg.comp
        (primrec_fracMul.comp (hc.comp Primrec.fst)
          ((Primrec.list_getD fracZero).comp (hl.comp Primrec.fst)
            (Primrec.nat_sub.comp Primrec.snd hm_e)))))
    ((Primrec.list_getD fracZero).comp (hr.comp Primrec.fst) Primrec.snd)
  refine (Primrec.ite hcond hr (Primrec.list_map (Primrec.list_range.comp hm) hbody.to₂)).of_eq fun x => ?_
  unfold polyModStep
  by_cases h1 : x.2.length ≤ x.1.2
  · simp [h1]
  · simp [h1]

lemma primrec_polyMod : Primrec (fun x : (AFType × ℕ) × AFType => polyMod x.1.1 x.1.2 x.2) := by
  have hstep : Primrec (fun u : ((AFType × ℕ) × AFType) × (ℕ × AFType) =>
      polyModStep u.1.1.1 u.1.1.2 u.2.2) :=
    primrec_polyModStep.comp (Primrec.pair (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact ((Primrec.nat_rec Primrec.snd hstep.to₂).comp Primrec.id
    (Primrec.list_length.comp Primrec.snd)).of_eq fun _ => rfl

lemma primrec_evalTermAF : Primrec₂ evalTermAF := by
  have hstep : Primrec (fun u : (List AFType × List ℕ) × (AFType × ℕ) =>
      afMul u.2.1 (u.1.1.getD u.2.2 [])) :=
    primrec_afMul.comp (Primrec.fst.comp Primrec.snd)
      ((Primrec.list_getD ([] : AFType)).comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
  exact (Primrec.list_foldl Primrec.snd (Primrec.const [fracOne]) hstep.to₂).of_eq fun _ => rfl

lemma primrec_evalNFAtAF : Primrec₂ evalNFAtAF := by
  have hfoldStep : Primrec (fun u : (NFType × List AFType) × (AFType × (AFType × List ℕ)) =>
      afAdd u.2.1 (afMul u.2.2.1 (evalTermAF u.1.2 u.2.2.2))) :=
    primrec_afAdd.comp (Primrec.fst.comp Primrec.snd)
      (primrec_afMul.comp (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
        (primrec_evalTermAF.comp (Primrec.snd.comp Primrec.fst)
          (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))))
  exact (Primrec.list_foldl Primrec.fst (Primrec.const ([] : AFType)) hfoldStep.to₂).of_eq fun _ => rfl

lemma primrec_pointSatisfiesS :
    Primrec (fun x : ((AFType × ℕ) × List NFType) × List AFType =>
      pointSatisfiesS x.1.1.1 x.1.1.2 x.1.2 x.2) := by
  have hstep : Primrec (fun u : (((AFType × ℕ) × List NFType) × List AFType) × NFType =>
      (polyMod u.1.1.1.1 u.1.1.1.2 (evalNFAtAF u.2 u.1.2)).all fracIsZero) :=
    Primrec.list_all
      (primrec_polyMod.comp
        (Primrec.pair (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))
          (primrec_evalNFAtAF.comp Primrec.snd (Primrec.snd.comp Primrec.fst))))
      (primrec_fracIsZero.comp Primrec.snd)
  exact (Primrec.list_all (Primrec.snd.comp Primrec.fst) hstep.to₂).of_eq fun _ => rfl

lemma primrec_nums : Primrec nums :=
  Primrec.list_append.comp
    (Primrec.list_map (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1)))
      (primrec_int_ofNat.comp Primrec.snd))
    (Primrec.list_map Primrec.list_range
      (primrec_int_neg.comp (primrec_int_ofNat.comp (Primrec.nat_add.comp Primrec.snd (Primrec.const 1)))))

lemma primrec_dens : Primrec dens :=
  Primrec.list_map Primrec.list_range (Primrec.nat_add.comp Primrec.snd (Primrec.const 1))

lemma primrec_redFracs : Primrec₂ redFracs := by
  have hinner : Primrec (fun u : ((ℕ × ℕ) × ℤ) × ℕ =>
      if 0 < u.2 ∧ u.1.2.natAbs.Coprime u.2 then [(u.1.2, u.2 - 1)] else []) :=
    Primrec.ite
      (primrec_pos_coprime.comp (primrec_int_natAbs.comp (Primrec.snd.comp Primrec.fst)) Primrec.snd)
      (Primrec.list_cons.comp
        (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.nat_sub.comp Primrec.snd (Primrec.const 1)))
        (Primrec.const []))
      (Primrec.const [])
  have hmid : Primrec (fun v : (ℕ × ℕ) × ℤ =>
      ((dens v.1.2).map (fun b =>
        if 0 < b ∧ v.2.natAbs.Coprime b then [(v.2, b - 1)] else [])).flatten) :=
    Primrec.list_flatten.comp
      (Primrec.list_map (primrec_dens.comp (Primrec.snd.comp Primrec.fst)) hinner)
  exact (Primrec.list_flatten.comp (Primrec.list_map (primrec_nums.comp Primrec.fst) hmid.to₂)).of_eq
    fun _ => rfl

lemma primrec_boundFracs : Primrec boundFracs := by
  have hQ : Primrec (fun bc : BoundCert => bc.1.2) := Primrec.snd.comp Primrec.fst
  exact (primrec_redFracs.comp
    (primrec_int_natAbs.comp ((Primrec.list_getD (0 : ℤ)).comp hQ (Primrec.const 0)))
    (primrec_int_natAbs.comp ((Primrec.list_getD (0 : ℤ)).comp hQ
      (Primrec.nat_sub.comp (Primrec.list_length.comp hQ) (Primrec.const 1))))).of_eq fun _ => rfl

lemma primrec_prodLists : Primrec prodLists := by
  have hrow : Primrec (fun u : (List (List Frac) × List Frac) × List Frac =>
      u.1.2.map (fun c => u.2 ++ [c])) :=
    Primrec.list_map (Primrec.snd.comp Primrec.fst)
      (Primrec.list_append.comp (Primrec.snd.comp Primrec.fst)
        (Primrec.list_cons.comp Primrec.snd (Primrec.const [])))
  have hstep : Primrec (fun x : List (List Frac) × (List (List Frac) × List Frac) =>
      (x.2.1.map (fun row => x.2.2.map (fun c => row ++ [c]))).flatten) :=
    Primrec.list_flatten.comp
      (Primrec.list_map (Primrec.fst.comp Primrec.snd) (hrow.comp (Primrec.pair (Primrec.snd.comp Primrec.fst) Primrec.snd)).to₂)
  exact (Primrec.list_foldl Primrec.id (Primrec.const [[]]) hstep.to₂).of_eq fun _ => rfl

lemma primrec_chunkPoint : Primrec (fun x : (ℕ × ℕ) × List Frac => chunkPoint x.1.1 x.1.2 x.2) := by
  have hinner : Primrec (fun u : ((ℕ × ℕ) × List Frac) × ℕ =>
      (List.range u.1.1.2).map (fun t => u.1.2.getD (u.2 * u.1.1.2 + t) fracZero)) :=
    Primrec.list_map (Primrec.list_range.comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst)))
      ((Primrec.list_getD fracZero).comp (Primrec.snd.comp (Primrec.fst.comp Primrec.fst))
        (Primrec.nat_add.comp
          (Primrec.nat_mul.comp (Primrec.snd.comp Primrec.fst)
            (Primrec.snd.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.fst))))
          Primrec.snd))
  exact (Primrec.list_map (Primrec.list_range.comp (Primrec.fst.comp Primrec.fst)) hinner.to₂).of_eq
    fun _ => rfl

lemma primrec_consPointIf :
    Primrec (fun t : Bool × (List AFType × List (List AFType)) => consPointIf t.1 t.2.1 t.2.2) := by
  have hcond : PrimrecPred (fun t : Bool × (List AFType × List (List AFType)) => t.1 = true) :=
    Primrec.eq.comp Primrec.fst (Primrec.const true)
  refine (Primrec.ite hcond
    (Primrec.list_cons.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp Primrec.snd)).of_eq fun t => ?_
  unfold consPointIf
  cases t.1 <;> simp

set_option synthInstance.maxSize 2048 in
lemma primrec_enumPtsF : Primrec₂ enumPtsF := by
  have hl : Primrec (fun x : InpFType × Cert => x.1.1) := Primrec.fst.comp Primrec.fst
  have hn : Primrec (fun x : InpFType × Cert => x.1.2.1) :=
    Primrec.fst.comp (Primrec.snd.comp Primrec.fst)
  have hs : Primrec (fun x : InpFType × Cert => x.1.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.fst)
  have he : Primrec (fun x : InpFType × Cert => x.2.1.1) :=
    Primrec.fst.comp (Primrec.fst.comp Primrec.snd)
  have hbcs : Primrec (fun x : InpFType × Cert => x.2.2.2) :=
    Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hcands := primrec_prodLists.comp (Primrec.list_map hbcs (primrec_boundFracs.comp Primrec.snd).to₂)
  have hw : Primrec (fun u : (InpFType × Cert) × (List (List AFType) × List Frac) =>
      chunkPoint u.1.1.2.1 u.1.2.1.1 u.2.2) :=
    primrec_chunkPoint.comp
      (Primrec.pair (Primrec.pair (hn.comp Primrec.fst) (he.comp Primrec.fst))
        (Primrec.snd.comp Primrec.snd))
  have hsat : Primrec (fun u : (InpFType × Cert) × (List (List AFType) × List Frac) =>
      pointSatisfiesS u.1.1.1 u.1.2.1.1 u.1.1.2.2 (chunkPoint u.1.1.2.1 u.1.2.1.1 u.2.2)) :=
    primrec_pointSatisfiesS.comp
      (Primrec.pair
        (Primrec.pair (Primrec.pair (hl.comp Primrec.fst) (he.comp Primrec.fst)) (hs.comp Primrec.fst))
        hw)
  have hstep : Primrec (fun u : (InpFType × Cert) × (List (List AFType) × List Frac) =>
      consPointIf (pointSatisfiesS u.1.1.1 u.1.2.1.1 u.1.1.2.2 (chunkPoint u.1.1.2.1 u.1.2.1.1 u.2.2))
        (chunkPoint u.1.1.2.1 u.1.2.1.1 u.2.2) u.2.1) :=
    primrec_consPointIf.comp (Primrec.pair hsat (Primrec.pair hw (Primrec.fst.comp Primrec.snd)))
  exact (Primrec.list_foldl hcands (Primrec.const ([] : List (List AFType))) hstep.to₂).of_eq fun _ => rfl

set_option synthInstance.maxSize 2048 in
lemma primrec_buildOutput : Primrec₂ buildOutput := by
  have hpts : Primrec (fun x : InpFType × Cert => (enumPtsF x.1 x.2).map (fun w => w.map backA)) :=
    Primrec.list_map primrec_enumPtsF
      (Primrec.list_map Primrec.snd (primrec_backA.comp Primrec.snd).to₂).to₂
  have hcharts : Primrec (fun x : InpFType × Cert => x.2.1.2.map (fun cc => backC cc.1.1)) :=
    Primrec.list_map (Primrec.snd.comp (Primrec.fst.comp Primrec.snd))
      (primrec_backC.comp (Primrec.fst.comp (Primrec.fst.comp Primrec.snd))).to₂
  exact (Primrec.pair hpts hcharts).of_eq fun _ => rfl

set_option synthInstance.maxSize 2048 in
lemma primrec_decCert : Primrec decCert :=
  (Primrec.option_getD.comp Primrec.decode (Primrec.const defaultCert)).of_eq fun _ => rfl

set_option synthInstance.maxSize 2048 in
lemma primrec_checkAt : Primrec₂ checkAt :=
  (primrec_checkCert.comp Primrec.fst (primrec_decCert.comp Primrec.snd)).of_eq fun _ => rfl

lemma partrec_searchCert : Partrec searchCert :=
  (Partrec.rfind primrec_checkAt.to_comp.partrec₂).of_eq fun _ => rfl

set_option synthInstance.maxSize 2048 in
lemma partrec_solveF : Partrec solveF := by
  have hout : Primrec₂ (fun (inp : InpFType) (n : ℕ) => buildOutput inp (decCert n)) :=
    (primrec_buildOutput.comp Primrec.fst (primrec_decCert.comp Primrec.snd)).of_eq fun _ => rfl
  exact (partrec_searchCert.map hout.to_comp.to₂).of_eq fun _ => rfl

lemma partrec_solveMain : Partrec solveMain :=
  (partrec_solveF.comp computable_convInp).of_eq fun _ => rfl

end FieldCurveAtlasAux
