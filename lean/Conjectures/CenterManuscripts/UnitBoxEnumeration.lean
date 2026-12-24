import Mathlib

namespace UnitBoxEnumerationAux

def isCoprimeB (a b : ℕ) : Bool :=
  (List.range (a + b + 1)).foldl
    (fun acc d => acc && (decide (d ≤ 1) || decide (a % d ≠ 0) || decide (b % d ≠ 0)))
    true

def isValidCode (m : ℕ) : Bool :=
  let a := m.unpair.1
  let b := m.unpair.2
  decide (0 < b) && isCoprimeB ((a + 1) / 2) b

def countValid (m : ℕ) : ℕ :=
  (List.range m).foldl (fun acc x => if isValidCode x then acc + 1 else acc) 0

def qList (n : ℕ) : List ℚ :=
  (List.range (2 * n + 1)).flatMap fun a =>
    (List.range (n + 1)).flatMap fun b =>
      if isValidCode (Nat.pair a b) then
        [Denumerable.ofNat ℚ (countValid (Nat.pair a b))]
      else []

def listsOfLen (qs : List ℚ) : ℕ → List (List ℚ)
  | 0 => [[]]
  | k + 1 => (listsOfLen qs k).flatMap fun l => qs.map fun q => q :: l

def enumBox (n : ℕ) : List (List ℚ) :=
  (List.range (n + 1)).flatMap fun k => listsOfLen (qList n) k

lemma foldl_and_true {α : Type*} (l : List α) (p : α → Bool) (init : Bool) :
    l.foldl (fun acc x => acc && p x) init = (init && l.all p) := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp [List.foldl_cons, ih, Bool.and_assoc]

lemma isCoprimeB_eq_true {a b : ℕ} (hb : 0 < b) :
    isCoprimeB a b = true ↔ a.Coprime b := by
  unfold isCoprimeB
  rw [foldl_and_true]
  simp only [Bool.true_and, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · intro h
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    have hg0 : Nat.gcd a b ≠ 0 := by
      intro h0
      have := Nat.gcd_eq_zero_iff.mp h0
      omega
    have hg1 : 1 < Nat.gcd a b := by omega
    have hgle : Nat.gcd a b < a + b + 1 := by
      have := Nat.gcd_le_right a hb
      omega
    have := h (Nat.gcd a b) hgle
    rcases this with (h1 | h2) | h3
    · omega
    · exact h2 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_left a b))
    · exact h3 (Nat.mod_eq_zero_of_dvd (Nat.gcd_dvd_right a b))
  · intro h d _
    by_cases hd : d ≤ 1
    · exact Or.inl (Or.inl hd)
    · by_cases ha : a % d = 0
      · by_cases hb' : b % d = 0
        · exfalso
          have hda : d ∣ a := Nat.dvd_of_mod_eq_zero ha
          have hdb : d ∣ b := Nat.dvd_of_mod_eq_zero hb'
          have hdg : d ∣ Nat.gcd a b := Nat.dvd_gcd hda hdb
          rw [h.gcd_eq_one] at hdg
          have := Nat.le_of_dvd (by omega) hdg
          omega
        · exact Or.inr hb'
      · exact Or.inl (Or.inr ha)

lemma int_natAbs_eq_encode (z : ℤ) : z.natAbs = (Encodable.encode z + 1) / 2 := by
  cases z with
  | ofNat n =>
    change n = ((Sum.elim (fun x => 2 * x) (fun x => 2 * x + 1) (Sum.inl n)) + 1) / 2
    simp only [Sum.elim_inl]
    omega
  | negSucc n =>
    change n + 1 = ((Sum.elim (fun x => 2 * x) (fun x => 2 * x + 1) (Sum.inr n)) + 1) / 2
    simp only [Sum.elim_inr]
    omega

lemma encode_int_le (z : ℤ) : Encodable.encode z ≤ 2 * z.natAbs := by
  have h := int_natAbs_eq_encode z
  omega

lemma rat_enc_eq (q : ℚ) :
    @Encodable.encode ℚ Rat.instEncodable q = Nat.pair (Encodable.encode q.num) q.den := rfl

lemma isValidCode_iff_mem_range (m : ℕ) :
    isValidCode m = true ↔ m ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable) := by
  unfold isValidCode
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hb, hcop⟩
    rw [isCoprimeB_eq_true hb] at hcop
    let z : ℤ := Equiv.intEquivNat.symm m.unpair.1
    have hz : Encodable.encode z = m.unpair.1 := by
      change Equiv.intEquivNat (Equiv.intEquivNat.symm m.unpair.1) = m.unpair.1
      simp
    have hna : z.natAbs = (m.unpair.1 + 1) / 2 := by
      rw [int_natAbs_eq_encode, hz]
    rw [← hna] at hcop
    refine ⟨⟨z, m.unpair.2, Nat.ne_of_gt hb, hcop⟩, ?_⟩
    rw [rat_enc_eq]
    simp [hz, Nat.pair_unpair]
  · rintro ⟨q, rfl⟩
    rw [rat_enc_eq, Nat.unpair_pair]
    refine ⟨q.pos, ?_⟩
    rw [isCoprimeB_eq_true q.pos, ← int_natAbs_eq_encode]
    exact q.reduced

lemma foldl_count_eq {α : Type*} (l : List α) (p : α → Bool) (k : ℕ) :
    l.foldl (fun acc x => if p x then acc + 1 else acc) k = k + l.countP p := by
  induction l generalizing k with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.countP_cons, ih]
    cases p x <;> simp [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm]

lemma countValid_eq_rat_encode (q : ℚ) :
    countValid (@Encodable.encode ℚ Rat.instEncodable q) =
      @Encodable.encode ℚ (Primcodable.ofDenumerable ℚ).toEncodable q := by
  unfold countValid
  rw [foldl_count_eq, Nat.zero_add]
  let _ := @Encodable.decidableRangeEncode ℚ Rat.instEncodable
  have h1 : @Encodable.encode ℚ (Primcodable.ofDenumerable ℚ).toEncodable q =
      (List.range (@Encodable.encode ℚ Rat.instEncodable q)).countP
        (· ∈ Set.range (@Encodable.encode ℚ Rat.instEncodable)) := rfl
  rw [h1]
  congr 1
  funext m
  exact Bool.eq_iff_iff.mpr (by simpa using isValidCode_iff_mem_range m)

lemma ofNat_countValid_rat_enc (q : ℚ) :
    Denumerable.ofNat ℚ (countValid (@Encodable.encode ℚ Rat.instEncodable q)) = q := by
  rw [countValid_eq_rat_encode]
  exact @Denumerable.ofNat_encode ℚ Rat.instDenumerable q

lemma ofNat_countValid_of_valid {m : ℕ} (hm : isValidCode m = true) :
    @Encodable.encode ℚ Rat.instEncodable (Denumerable.ofNat ℚ (countValid m)) = m := by
  obtain ⟨q, rfl⟩ := (isValidCode_iff_mem_range m).mp hm
  rw [ofNat_countValid_rat_enc]

-- Primrec proofs
lemma primrec_nat_pair : Primrec₂ Nat.pair := by
  have h : (fun p : ℕ × ℕ => Nat.pair p.1 p.2) = Encodable.encode := rfl
  exact Primrec.encode

lemma primrec_isCoprimeB : Primrec₂ isCoprimeB := by
  unfold isCoprimeB
  have hrange : Primrec (fun p : ℕ × ℕ => List.range (p.1 + p.2 + 1)) :=
    Primrec.list_range.comp ((Primrec.nat_add.comp (Primrec.nat_add.comp Primrec.fst Primrec.snd) (Primrec.const 1)))
  have hstep : Primrec₂ (fun (p : ℕ × ℕ) (sd : Bool × ℕ) =>
      sd.1 && (decide (sd.2 ≤ 1) || decide (p.1 % sd.2 ≠ 0) || decide (p.2 % sd.2 ≠ 0))) := by
    have h1 : PrimrecPred (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.2.2 ≤ 1) :=
      Primrec.nat_le.comp (Primrec.snd.comp Primrec.snd) (Primrec.const 1)
    have h2 : PrimrecPred (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.1.1 % x.2.2 ≠ 0) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 0)).not
    have h3 : PrimrecPred (fun x : (ℕ × ℕ) × (Bool × ℕ) => x.1.2 % x.2.2 ≠ 0) :=
      (Primrec.eq.comp (Primrec.nat_mod.comp (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
        (Primrec.const 0)).not
    have hpred : PrimrecPred (fun x : (ℕ × ℕ) × (Bool × ℕ) =>
        x.2.1 = true ∧ ((x.2.2 ≤ 1 ∨ x.1.1 % x.2.2 ≠ 0) ∨ x.1.2 % x.2.2 ≠ 0)) :=
      (Primrec.eq.comp (Primrec.fst.comp Primrec.snd) (Primrec.const true)).and ((h1.or h2).or h3)
    have hite : Primrec (fun x : (ℕ × ℕ) × (Bool × ℕ) =>
        if x.2.1 = true ∧ ((x.2.2 ≤ 1 ∨ x.1.1 % x.2.2 ≠ 0) ∨ x.1.2 % x.2.2 ≠ 0) then true else false) :=
      Primrec.ite hpred (Primrec.const true) (Primrec.const false)
    refine hite.of_eq fun x => ?_
    by_cases h1 : x.2.2 ≤ 1 <;> by_cases h2 : x.1.1 % x.2.2 = 0 <;>
      by_cases h3 : x.1.2 % x.2.2 = 0 <;> cases hx : x.2.1 <;> simp [h1, h2, h3, hx]
  exact Primrec.list_foldl hrange (Primrec.const true) hstep

lemma primrec_isValidCode : Primrec isValidCode := by
  unfold isValidCode
  have h1 : PrimrecPred (fun m : ℕ => 0 < m.unpair.2) :=
    Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp Primrec.unpair)
  have h2 : Primrec (fun m : ℕ => isCoprimeB ((m.unpair.1 + 1) / 2) m.unpair.2) :=
    primrec_isCoprimeB.comp
      (Primrec.nat_div.comp (Primrec.nat_add.comp (Primrec.fst.comp Primrec.unpair) (Primrec.const 1)) (Primrec.const 2))
      (Primrec.snd.comp Primrec.unpair)
  have hpred : PrimrecPred (fun m : ℕ => 0 < m.unpair.2 ∧ isCoprimeB ((m.unpair.1 + 1) / 2) m.unpair.2 = true) :=
    h1.and (Primrec.eq.comp h2 (Primrec.const true))
  refine (Primrec.ite hpred (Primrec.const true) (Primrec.const false)).of_eq fun m => ?_
  by_cases hb : 0 < m.unpair.2 <;> cases hc : isCoprimeB ((m.unpair.1 + 1) / 2) m.unpair.2 <;> simp [hb, hc]

lemma primrec_countValid : Primrec countValid := by
  unfold countValid
  have hpred : PrimrecPred (fun x : ℕ × (ℕ × ℕ) => isValidCode x.2.2 = true) :=
    Primrec.eq.comp (primrec_isValidCode.comp (Primrec.snd.comp Primrec.snd)) (Primrec.const true)
  have hstep : Primrec₂ (fun (_ : ℕ) (p : ℕ × ℕ) => if isValidCode p.2 then p.1 + 1 else p.1) :=
    (Primrec.ite hpred
      (Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) (Primrec.const 1))
      (Primrec.fst.comp Primrec.snd)).of_eq fun x => by
        cases h : isValidCode x.2.2 <;> simp [h]
  exact Primrec.list_foldl Primrec.list_range (Primrec.const 0) hstep

lemma primrec_qList : Primrec qList := by
  unfold qList
  have houter : Primrec (fun n : ℕ => List.range (2 * n + 1)) :=
    Primrec.list_range.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) Primrec.id) (Primrec.const 1))
  refine Primrec.list_flatMap houter ?_
  have hinner_range : Primrec (fun p : ℕ × ℕ => List.range (p.1 + 1)) :=
    Primrec.list_range.comp (Primrec.nat_add.comp Primrec.fst (Primrec.const 1))
  refine Primrec.list_flatMap hinner_range ?_
  have hpair : Primrec (fun x : (ℕ × ℕ) × ℕ => Nat.pair x.1.2 x.2) :=
    primrec_nat_pair.comp (Primrec.snd.comp Primrec.fst) Primrec.snd
  have hpred : PrimrecPred (fun x : (ℕ × ℕ) × ℕ => isValidCode (Nat.pair x.1.2 x.2) = true) :=
    Primrec.eq.comp (primrec_isValidCode.comp hpair) (Primrec.const true)
  have hval : Primrec (fun x : (ℕ × ℕ) × ℕ => [Denumerable.ofNat ℚ (countValid (Nat.pair x.1.2 x.2))]) :=
    Primrec.list_cons.comp ((Primrec.ofNat ℚ).comp (primrec_countValid.comp hpair)) (Primrec.const [])
  exact Primrec.ite hpred hval (Primrec.const [])

lemma listsOfLen_eq_foldl (qs : List ℚ) (k : ℕ) :
    listsOfLen qs k =
      (List.range k).foldl (fun acc _ => acc.flatMap fun l => qs.map fun q => q :: l) [[]] := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, ← ih]
    rfl

lemma primrec_listsOfLen : Primrec₂ listsOfLen := by
  have hstep : Primrec₂ (fun (p : List ℚ × ℕ) (acc : List (List ℚ) × ℕ) =>
      acc.1.flatMap fun l => p.1.map fun q => q :: l) := by
    refine Primrec.list_flatMap (Primrec.fst.comp Primrec.snd) ?_
    refine Primrec.list_map (Primrec.fst.comp (Primrec.fst.comp Primrec.fst)) ?_
    exact Primrec.list_cons.comp Primrec.snd (Primrec.snd.comp Primrec.fst)
  have h : Primrec (fun p : List ℚ × ℕ =>
      (List.range p.2).foldl (fun acc _ => acc.flatMap fun l => p.1.map fun q => q :: l) [[]]) :=
    Primrec.list_foldl (Primrec.list_range.comp Primrec.snd) (Primrec.const ([[]] : List (List ℚ))) hstep
  exact h.of_eq fun p => (listsOfLen_eq_foldl p.1 p.2).symm

lemma primrec_enumBox : Primrec enumBox := by
  unfold enumBox
  refine Primrec.list_flatMap (Primrec.list_range.comp (Primrec.nat_add.comp Primrec.id (Primrec.const 1))) ?_
  exact primrec_listsOfLen.comp (primrec_qList.comp Primrec.fst) Primrec.snd

-- Correctness proofs
lemma mem_qList_iff (n : ℕ) (z : ℚ) :
    z ∈ qList n ↔ z.num.natAbs ≤ n ∧ z.den ≤ n := by
  unfold qList
  simp only [List.mem_flatMap, List.mem_range]
  constructor
  · rintro ⟨a, ha, b, hb, hz⟩
    split_ifs at hz with hval
    · simp only [List.mem_singleton] at hz
      subst hz
      have henc := ofNat_countValid_of_valid hval
      rw [rat_enc_eq] at henc
      have hpair := congrArg Nat.unpair henc
      simp only [Nat.unpair_pair] at hpair
      have h1 : Encodable.encode (Denumerable.ofNat ℚ (countValid (Nat.pair a b))).num = a :=
        congrArg Prod.fst hpair
      have h2 : (Denumerable.ofNat ℚ (countValid (Nat.pair a b))).den = b :=
        congrArg Prod.snd hpair
      rw [int_natAbs_eq_encode, h1, h2]
      omega
    · simp at hz
  · rintro ⟨hnum, hden⟩
    refine ⟨Encodable.encode z.num, ?_, z.den, by omega, ?_⟩
    · have := encode_int_le z.num
      omega
    · have hval : isValidCode (Nat.pair (Encodable.encode z.num) z.den) = true := by
        rw [isValidCode_iff_mem_range]
        exact ⟨z, rfl⟩
      rw [if_pos hval]
      simp only [List.mem_singleton]
      exact (ofNat_countValid_rat_enc z).symm

lemma nodup_qList (n : ℕ) : (qList n).Nodup := by
  unfold qList
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro a _
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro b _
      split_ifs <;> simp
    · refine (List.nodup_range).imp_of_mem ?_
      intro b1 b2 _ _ hne q hq1 hq2
      dsimp only at hq1 hq2
      split_ifs at hq1 hq2 with hv1 hv2
      · simp only [List.mem_singleton] at hq1 hq2
        subst hq1
        have h1 := ofNat_countValid_of_valid hv1
        have h2 := ofNat_countValid_of_valid hv2
        rw [hq2] at h1
        have hpair : Nat.pair a b1 = Nat.pair a b2 := h1.symm.trans h2
        have hb := congrArg (Prod.snd ∘ Nat.unpair) hpair
        simp at hb
        exact hne hb
      all_goals simp at hq1 hq2
  · refine (List.nodup_range).imp_of_mem ?_
    intro a1 a2 _ _ hne q hq1 hq2
    simp only [List.mem_flatMap, List.mem_range] at hq1 hq2
    rcases hq1 with ⟨b1, _, hq1⟩
    rcases hq2 with ⟨b2, _, hq2⟩
    split_ifs at hq1 hq2 with hv1 hv2
    · simp only [List.mem_singleton] at hq1 hq2
      subst hq1
      have h1 := ofNat_countValid_of_valid hv1
      have h2 := ofNat_countValid_of_valid hv2
      rw [hq2] at h1
      have hpair : Nat.pair a1 b1 = Nat.pair a2 b2 := h1.symm.trans h2
      have ha := congrArg (Prod.fst ∘ Nat.unpair) hpair
      simp at ha
      exact hne ha
    all_goals simp at hq1 hq2

lemma mem_listsOfLen_iff (qs : List ℚ) (k : ℕ) (v : List ℚ) :
    v ∈ listsOfLen qs k ↔ v.length = k ∧ ∀ z ∈ v, z ∈ qs := by
  induction k generalizing v with
  | zero =>
    simp only [listsOfLen, List.mem_singleton, List.length_eq_zero_iff]
    constructor
    · rintro rfl; simp
    · rintro ⟨rfl, _⟩; rfl
  | succ k ih =>
    simp only [listsOfLen, List.mem_flatMap, List.mem_map]
    constructor
    · rintro ⟨l, hl, q, hq, rfl⟩
      rw [ih] at hl
      refine ⟨by simp [hl.1], ?_⟩
      intro z hz
      simp only [List.mem_cons] at hz
      rcases hz with rfl | hz
      · exact hq
      · exact hl.2 z hz
    · rintro ⟨hlen, hmem⟩
      cases v with
      | nil => simp at hlen
      | cons q l =>
        simp only [List.length_cons, Nat.succ.injEq] at hlen
        refine ⟨l, (ih l).mpr ⟨hlen, fun z hz => hmem z (List.mem_cons_of_mem q hz)⟩,
          q, hmem q List.mem_cons_self, rfl⟩

lemma nodup_listsOfLen {qs : List ℚ} (hqs : qs.Nodup) (k : ℕ) :
    (listsOfLen qs k).Nodup := by
  induction k with
  | zero => simp [listsOfLen]
  | succ k ih =>
    simp only [listsOfLen]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro l _
      exact hqs.map (fun _ _ h => List.cons.inj h |>.1)
    · refine ih.imp_of_mem ?_
      intro l1 l2 _ _ hne v hv1 hv2
      simp only [List.mem_map] at hv1 hv2
      rcases hv1 with ⟨q1, _, rfl⟩
      rcases hv2 with ⟨q2, _, heq⟩
      exact hne (List.cons.inj heq).2.symm

lemma nodup_enumBox (n : ℕ) : (enumBox n).Nodup := by
  unfold enumBox
  rw [List.nodup_flatMap]
  refine ⟨?_, ?_⟩
  · intro k _
    exact nodup_listsOfLen (nodup_qList n) k
  · refine (List.nodup_range).imp_of_mem ?_
    intro k1 k2 _ _ hne v hv1 hv2
    rw [mem_listsOfLen_iff] at hv1 hv2
    exact hne (hv1.1.symm.trans hv2.1)

lemma mem_enumBox_iff (n : ℕ) (v : List ℚ) :
    v ∈ enumBox n ↔ v.length ≤ n ∧ ∀ z ∈ v, z.num.natAbs ≤ n ∧ z.den ≤ n := by
  unfold enumBox
  simp only [List.mem_flatMap, List.mem_range, mem_listsOfLen_iff, mem_qList_iff]
  constructor
  · rintro ⟨k, hk, hlen, hmem⟩
    exact ⟨by omega, hmem⟩
  · rintro ⟨hlen, hmem⟩
    exact ⟨v.length, by omega, rfl, hmem⟩

end UnitBoxEnumerationAux

theorem Conjectures.CenterManuscripts.UnitBoxEnumeration : (by
  classical
  exact let A := List ℚ; let small := fun (n : ℕ) (v : A) => v.length ≤ n ∧ ∀ z ∈ v, z.num.natAbs ≤ n ∧ z.den ≤ n; ∃ f : ℕ → List A, Computable f ∧ ∀ n, (f n).Nodup ∧ ∀ v, (v ∈ f n ↔ small n v)) := by
  refine ⟨UnitBoxEnumerationAux.enumBox, UnitBoxEnumerationAux.primrec_enumBox.to_comp, fun n => ?_⟩
  exact ⟨UnitBoxEnumerationAux.nodup_enumBox n, UnitBoxEnumerationAux.mem_enumBox_iff n⟩
