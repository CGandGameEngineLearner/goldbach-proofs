import Mathlib

namespace FieldAnisotropicMergeAux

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

lemma mulOK_iff (a b c : Raw) (ha : good a) (hb : good b) (hc : good c) :
    mulOK a b c ↔ mkRatSafe a * mkRatSafe b = mkRatSafe c := by
  simp only [mulOK, ha, hb, hc, true_and, mkRatSafe_eq_div ha, mkRatSafe_eq_div hb,
    mkRatSafe_eq_div hc]
  have aa : (a.2 : ℚ) ≠ 0 := by exact_mod_cast ha.1.ne'
  have bb : (b.2 : ℚ) ≠ 0 := by exact_mod_cast hb.1.ne'
  have cc : (c.2 : ℚ) ≠ 0 := by exact_mod_cast hc.1.ne'
  rw [div_mul_div_comm, div_eq_div_iff (mul_ne_zero aa bb) cc, ← mul_assoc (c.1 : ℚ)]
  norm_cast

abbrev Triple := Raw × Raw × Raw
def prodTest (x : ℚ × ℚ) (p : Triple) :=
  mkRatSafe p.1 = x.1 ∧ mkRatSafe p.2.1 = x.2 ∧ mulOK p.1 p.2.1 p.2.2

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

end
end ComputableHelpers

section PolyAlg
open Computable Polynomial
noncomputable section

abbrev A := List ℚ
abbrev T := A × ℕ × ℕ
abbrev P := List T

def pol (v : A) : Polynomial ℚ :=
  (v.zipIdx.map (fun t => C t.1 * X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum

lemma pol_cons (q : ℚ) (v : A) : pol (q :: v) = C q + pol v * X := by
  unfold pol
  rw [List.zipIdx_cons', List.map_cons, List.sum_cons, List.map_map, ← List.sum_map_mul_right]
  simp [Function.comp_def, pow_succ, mul_assoc]

variable {K : Type} [Field K] [NumberField K] (a : K)

def val (v : A) : K := aeval a (pol v)
def evalP (p : P) (x y : K) : K :=
  (p.map (fun t => val a t.1 * x^t.2.1 * y^t.2.2)).sum

@[simp] lemma val_nil : val a [] = 0 := by simp [val, pol]
lemma val_cons (q : ℚ) (v : A) :
    val a (q :: v) = algebraMap ℚ K q + val a v * a := by
  simp [val, pol_cons]
lemma val_scale (q : ℚ) (v : A) :
    val a (v.map (q * ·)) = algebraMap ℚ K q * val a v := by
  induction v with
  | nil => simp
  | cons t v ih =>
    rw [List.map_cons, val_cons, val_cons, ih, map_mul]; ring

@[simp] lemma eval_nil (x y : K) : evalP a [] x y = 0 := by simp [evalP]
@[simp] lemma eval_cons (t : T) (p : P) (x y : K) :
    evalP a (t :: p) x y =
    val a t.1 * x^t.2.1 * y^t.2.2 + evalP a p x y := by simp [evalP]
@[simp] lemma eval_add (p q : P) (x y : K) :
    evalP a (p ++ q) x y = evalP a p x y + evalP a q x y := by simp [evalP]

def shift (p : P) : P := p.map (fun t => (0 :: t.1, t.2))
def scale (c : ℚ) (p : P) : P := p.map (fun t => (t.1.map (c * ·), t.2))
def scaleA (v : A) (p : P) : P := v.foldr (fun c r => scale c p ++ shift r) []
def bump (i : ℕ × ℕ) (p : P) : P :=
  p.map (fun t => (t.1, i.1 + t.2.1, i.2 + t.2.2))
def times (p q : P) : P :=
  p.foldr (fun t r => bump t.2 (scaleA t.1 q) ++ r) []

lemma eval_shift (p : P) (x y : K) : evalP a (shift p) x y = evalP a p x y * a := by
  unfold shift
  induction p with
  | nil => simp
  | cons t p ih => simp [val_cons, ih]; ring

lemma eval_scale (c : ℚ) (p : P) (x y : K) :
    evalP a (scale c p) x y = algebraMap ℚ K c * evalP a p x y := by
  unfold scale
  induction p with
  | nil => simp
  | cons t p ih => simp only [List.map_cons, eval_cons, val_scale, ih]; ring

lemma eval_scaleA (v : A) (p : P) (x y : K) :
    evalP a (scaleA v p) x y = val a v * evalP a p x y := by
  unfold scaleA
  induction v with
  | nil => simp
  | cons c v ih => rw [List.foldr_cons, eval_add, eval_scale, eval_shift, ih, val_cons]; ring

lemma eval_bump (i : ℕ × ℕ) (p : P) (x y : K) :
    evalP a (bump i p) x y = x^i.1 * y^i.2 * evalP a p x y := by
  unfold bump
  induction p with
  | nil => simp
  | cons t p ih => simp only [List.map_cons, eval_cons, ih, pow_add]; ring

@[simp] lemma eval_times (p q : P) (x y : K) :
    evalP a (times p q) x y = evalP a p x y * evalP a q x y := by
  unfold times
  induction p with
  | nil => simp
  | cons t p ih =>
    rw [List.foldr_cons, eval_add, eval_bump, eval_scaleA, ih, eval_cons]; ring

def merge (inp : A × A × P × P) : P :=
  times inp.2.2.1 inp.2.2.1 ++ scale (-1) (scaleA inp.2.1 (times inp.2.2.2 inp.2.2.2))

lemma eval_merge (l d : A) (p q : P) (x y : K) :
    evalP a (merge (l, d, p, q)) x y =
      evalP a p x y * evalP a p x y - val a d * (evalP a q x y * evalP a q x y) := by
  simp only [merge, eval_add, eval_times, eval_scale, eval_scaleA, map_neg, map_one]
  ring

lemma shiftC : Computable shift :=
  mapC .id (((list_cons.comp (const 0) (fst.comp snd)).pair (snd.comp snd))).to₂

lemma scaleC : Computable₂ scale := by
  have q : Computable₂ (fun c (v : A) => v.map (c * ·)) :=
    (mapC snd (qmul.comp (fst.comp fst) snd).to₂).to₂
  exact (mapC snd ((q.comp (fst.comp fst) (fst.comp snd)).pair (snd.comp snd)).to₂).to₂

lemma scaleAC : Computable₂ scaleA := by
  have ch : Computable₂ (fun x : A × P => fun y : ℚ × P => scale y.1 x.2 ++ shift y.2) :=
    (list_append.comp (scaleC.comp (fst.comp snd) (snd.comp fst)) (shiftC.comp (snd.comp snd))).to₂
  exact (foldC fst (const []) ch).to₂

lemma bumpC : Computable₂ bump := by
  have add := Primrec.nat_add.to_comp
  exact (mapC snd ((fst.comp snd).pair
    ((add.comp (fst.comp (fst.comp fst)) (fst.comp (snd.comp snd))).pair
     (add.comp (snd.comp (fst.comp fst)) (snd.comp (snd.comp snd))))).to₂).to₂

lemma timesC : Computable₂ times := by
  have ch : Computable₂ (fun x : P × P => fun y : T × P =>
      bump y.1.2 (scaleA y.1.1 x.2) ++ y.2) :=
    (list_append.comp (bumpC.comp (snd.comp (fst.comp snd))
      (scaleAC.comp (fst.comp (fst.comp snd)) (snd.comp fst))) (snd.comp snd)).to₂
  exact (foldC fst (const []) ch).to₂

lemma mergeC : Computable merge := by
  have dp : Computable (fun inp : A × A × P × P => inp.2.1) := fst.comp snd
  have pp : Computable (fun inp : A × A × P × P => inp.2.2.1) := fst.comp (snd.comp snd)
  have qp : Computable (fun inp : A × A × P × P => inp.2.2.2) := snd.comp (snd.comp snd)
  exact list_append.comp (timesC.comp pp pp)
    (scaleC.comp (const (-1)) (scaleAC.comp dp (timesC.comp qp qp)))

omit [NumberField K] in
lemma anisotropic_zero_iff {c x y : K} (hc : ¬ IsSquare c) :
    x * x - c * (y * y) = 0 ↔ x = 0 ∧ y = 0 := by
  constructor
  · intro h
    by_cases hy : y = 0
    · subst hy
      simp only [mul_zero, sub_zero, mul_eq_zero, or_self] at h
      exact ⟨h, rfl⟩
    · exfalso
      apply hc
      refine ⟨x / y, ?_⟩
      field_simp [hy]
      linear_combination -h
  · rintro ⟨rfl, rfl⟩
    ring

end
end PolyAlg

end FieldAnisotropicMergeAux

theorem Conjectures.CenterManuscripts.FieldAnisotropicMerge : (by
  classical
  exact let A := List ℚ; let P := List (A × ℕ × ℕ); let pol := fun v : A => (v.zipIdx.map (fun t => Polynomial.C t.1 * Polynomial.X^t.2 : ℚ × ℕ → Polynomial ℚ)).sum; let valid := fun {K : Type} [Field K] [NumberField K] (a : K) (l : A) => minpoly ℚ a = pol l ∧ Algebra.adjoin ℚ ({a} : Set K) = ⊤; let val := fun {K : Type} [Field K] [NumberField K] (a : K) (v : A) => Polynomial.aeval a (pol v); let Z := fun {K : Type} [Field K] [NumberField K] (a : K) (p : P) => {u : K × K | (p.map (fun t => val a t.1 * u.1^t.2.1 * u.2^t.2.2)).sum = 0}; ∃ f : A × A × P × P → P, Computable f ∧ ∀ (K : Type) [Field K] [NumberField K] (a : K) (l : A), valid a l → ∀ d : A, ¬ IsSquare (val a d) → ∀ p q : P, Z a (f (l,d,p,q)) = Z a p ∩ Z a q) := by
  classical
  refine ⟨FieldAnisotropicMergeAux.merge, FieldAnisotropicMergeAux.mergeC, ?_⟩
  intro K _ _ a l _ d hd p q
  ext ⟨x, y⟩
  change FieldAnisotropicMergeAux.evalP a (FieldAnisotropicMergeAux.merge (l, d, p, q)) x y = 0 ↔
    FieldAnisotropicMergeAux.evalP a p x y = 0 ∧ FieldAnisotropicMergeAux.evalP a q x y = 0
  rw [FieldAnisotropicMergeAux.eval_merge]
  exact FieldAnisotropicMergeAux.anisotropic_zero_iff hd
