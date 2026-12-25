import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Nth
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.List.Sort
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Conjectures.TriangleLogSaving.Jg13.PrimeConst
import Conjectures.TriangleLogSaving.Jg13.ColChecks0
import Conjectures.TriangleLogSaving.Jg13.ColChecks1
import Conjectures.TriangleLogSaving.Jg13.ColChecks2
import Conjectures.TriangleLogSaving.Jg13.ColChecks3

/- Adapted from KTTwo / KT04 / JD05 / JR06 proof architecture in goldbach-proofs (Apache-2.0).
   Generalized for arbitrary NP, per-row rational denominators, and B167 prime encoding for Jg13. -/
namespace JG13KPrime
open Finset BigOperators

lemma rangeAll_eq_true_iff (n : Nat) (f : Nat -> Bool) :
    rangeAll n f = true ↔ ∀ i, i < n -> f i = true := by
  unfold rangeAll
  induction n with
  | zero => simp [rangeAll.loop]
  | succ k ih =>
    simp only [rangeAll.loop, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hr⟩ i hi
      by_cases e : i = k
      · subst e; exact hk
      · exact hr i (by omega)
    · intro h; exact ⟨h k (by omega), fun i hi => h i (by omega)⟩

lemma rangeSliceAll_eq_true_iff (lo len : Nat) (f : Nat -> Bool) :
    rangeSliceAll lo len f = true ↔ ∀ i, lo ≤ i -> i < lo + len -> f i = true := by
  induction len with
  | zero => simp [rangeSliceAll]; intro i h1 h2; omega
  | succ k ih =>
    simp only [rangeSliceAll, Bool.and_eq_true, ih]
    constructor
    · rintro ⟨hk, hr⟩ i h1 h2
      by_cases e : i = lo + k
      · subst e; exact hk
      · exact hr i h1 (by omega)
    · intro h; exact ⟨h (lo + k) (by omega) (by omega), fun i h1 h2 => h i h1 (by omega)⟩

lemma strictAsc_pairwise : ∀ l : List Nat, strictAsc l = true -> l.Pairwise (· < ·) := by
  intro l
  induction l with
  | nil => intro _; exact List.Pairwise.nil
  | cons a t ih =>
    cases t with
    | nil => intro _; simp
    | cons b u =>
      intro h
      simp only [strictAsc, Bool.and_eq_true, decide_eq_true_eq] at h
      have hpw := ih h.2
      rw [List.pairwise_cons] at hpw ⊢
      refine ⟨?_, List.pairwise_cons.mpr hpw⟩
      intro x hx
      rcases List.mem_cons.mp hx with rfl | hxu
      · exact h.1
      · exact lt_trans h.1 (hpw.1 x hxu)

lemma strictAsc_nodup (l : List Nat) (h : strictAsc l = true) : l.Nodup :=
  (strictAsc_pairwise l h).imp ne_of_lt

lemma listMask_testBit : ∀ (l : List Nat) (acc x : Nat),
    (listMask l acc).testBit x = (acc.testBit x || l.contains x) := by
  intro l
  induction l with
  | nil => intro acc x; simp [listMask]
  | cons a t ih =>
    intro acc x
    simp only [listMask, ih, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
      List.contains_cons, Bool.or_assoc]
    by_cases e : x = a
    · subst e; simp
    · have h2 : (x == a) = false := by simp [e]
      have hne : (decide (a = x)) = false := by simp [Ne.symm e]
      simp [h2, hne]

lemma listMask_zero_testBit (l : List Nat) (x : Nat) :
    (listMask l 0).testBit x = l.contains x := by
  rw [listMask_testBit]; simp

def rowsQ (N : Nat) : Finset Nat :=
  (Finset.range N).filter fun q =>
    N < 2 * q ∧ Nat.Prime q ∧ Odd q ∧ Nat.Prime (N - q) ∧ Odd (N - q)
def nonres0 (q p : Nat) : Prop := ¬ ∃ x : Nat, x < q ∧ (x * x) % q = p % q
noncomputable def bit0 (q j : Nat) : Nat :=
  by classical exact if nonres0 q (Nat.nth Nat.Prime j) then 1 else 0
def Q0 : Finset Nat := rowsQ 16814
noncomputable def cut0 (V : Finset Nat) : Finset Nat :=
  Q0.filter fun q => Odd (∑ j ∈ V, bit0 q j)
def idx0 (q : Nat) : Nat := (Q0.filter fun x => x < q).card

lemma powModAux_eq_prime (base mod : Nat) (hmod : 0 < mod) :
    ∀ fuel exp acc, acc < mod -> exp < 2 ^ fuel ->
      powModAux base mod fuel exp acc = (acc * base ^ exp) % mod := by
  intro fuel
  induction fuel generalizing base with
  | zero =>
    intro exp acc hacc h
    have : exp = 0 := by omega
    subst this; simp [powModAux, Nat.mod_eq_of_lt hacc]
  | succ f ih =>
    intro exp acc hacc h
    unfold powModAux
    by_cases he : exp = 0
    · subst he; simp [Nat.mod_eq_of_lt hacc]
    · have hne0 : (exp == 0) = false := by simp [he]
      simp only [hne0, Bool.false_eq_true, ite_false]
      have hhalf : exp >>> 1 < 2 ^ f := by
        rw [Nat.shiftRight_eq_div_pow, pow_one]
        have : 2 ^ (f + 1) = 2 ^ f * 2 := pow_succ 2 f
        omega
      have hacc' : (if exp &&& 1 == 1 then (acc * base) % mod else acc) < mod := by
        split_ifs
        · exact Nat.mod_lt _ hmod
        · exact hacc
      rw [ih ((base * base) % mod) (exp >>> 1) _ hacc' hhalf]
      have hbit : exp &&& 1 = exp % 2 := Nat.and_two_pow_sub_one_eq_mod exp 1
      have hdiv : exp >>> 1 = exp / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
      rw [hdiv]
      have hpow : base ^ exp = base ^ (exp % 2) * (base * base) ^ (exp / 2) := by
        have := (Nat.div_add_mod exp 2).symm
        conv_lhs => rw [this, add_comm, pow_add, pow_mul, pow_two]
      rw [hpow]
      by_cases hp : exp % 2 = 1
      · have h1 : (exp &&& 1 == 1) = true := by simp [hbit, hp]
        simp only [h1, ite_true, hp, pow_one]
        rw [Nat.mul_mod, Nat.mod_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod, Nat.mul_assoc]
      · have hp0 : exp % 2 = 0 := by omega
        have h0 : (exp &&& 1 == 1) = false := by simp [hbit, hp0]
        simp only [h0, Bool.false_eq_true, ite_false, hp0, pow_zero, one_mul]
        rw [Nat.mul_mod, Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod, ← Nat.mul_mod]

lemma powModFast_eq_prime (base exp mod : Nat) (hmod : 1 < mod) (hexp : exp < 2 ^ 32) :
    powModFast base exp mod = (base ^ exp) % mod := by
  unfold powModFast
  rw [powModAux_eq_prime (base % mod) mod (by omega) 32 exp 1 hmod hexp, one_mul,
    Nat.pow_mod, Nat.mod_mod, ← Nat.pow_mod]

lemma isPrimeTrial_iff (n : Nat) (hn : n < 19600) : isPrimeTrial n = true ↔ Nat.Prime n := by
  have hloop : ∀ fuel d, d * d ≤ n -> n < (d + fuel) * (d + fuel) ->
      (isPrimeTrial.loop n fuel d = true ↔ ∀ k, d ≤ k -> k * k ≤ n -> n % k ≠ 0) := by
    intro fuel
    induction fuel with
    | zero => intro d _ h2; simp at h2; omega
    | succ f ih =>
      intro d h1 h2
      unfold isPrimeTrial.loop
      by_cases hgt : d * d > n
      · omega
      · simp only [show ¬ (n < d * d) from by omega, ite_false]
        by_cases hdv : n % d = 0
        · simp only [hdv, beq_self_eq_true, ite_true, Bool.false_eq_true, false_iff, not_forall, not_not]
          exact ⟨d, le_refl d, h1, hdv⟩
        · have hnb : (n % d == 0) = false := by simp [hdv]
          rw [hnb]; simp only [Bool.false_eq_true, ite_false]
          by_cases hnxt : (d + 1) * (d + 1) > n
          · have hbase : isPrimeTrial.loop n f (d + 1) = true := by
              cases f with
              | zero => rfl
              | succ g => simp [isPrimeTrial.loop, hnxt]
            rw [hbase]; simp only [true_iff]
            intro k hk1 hk2
            have : k = d := by nlinarith
            subst this; exact hdv
          · rw [ih (d + 1) (by omega) (by rwa [show d + 1 + f = d + (f + 1) by omega])]
            constructor
            · intro h k hk1 hk2
              by_cases e : k = d
              · subst e; exact hdv
              · exact h k (by omega) hk2
            · intro h k hk1 hk2; exact h k (by omega) hk2
  unfold isPrimeTrial
  by_cases h2 : n < 2
  · simp [h2]; exact fun hp => by have := hp.two_le; omega
  · simp only [h2, ite_false]
    have hge2 : 2 ≤ n := by omega
    by_cases h4 : n < 4
    · have : n = 2 ∨ n = 3 := by omega
      rcases this with rfl | rfl <;> decide
    · rw [hloop 140 2 (by omega) (by omega), Nat.prime_def_lt']
      constructor
      · intro h
        refine ⟨hge2, fun m hm2 hmlt hdvd => ?_⟩
        by_cases hsq : m * m ≤ n
        · exact h m hm2 hsq (Nat.mod_eq_zero_of_dvd hdvd)
        · obtain ⟨q, hq⟩ := hdvd
          have hq2 : 2 ≤ q := by nlinarith
          have hqsq : q * q ≤ n := by nlinarith
          exact h q hq2 hqsq (Nat.mod_eq_zero_of_dvd ⟨m, by rw [mul_comm]; exact hq⟩)
      · intro ⟨_, h⟩ k hk2 _ hmod
        exact h k hk2 (by nlinarith) (Nat.dvd_of_mod_eq_zero hmod)

lemma nonres0_iff_powMod (q p : Nat) (hq : Nat.Prime q) (hqOdd : Odd q) (hqLt : q < 16814)
    (hp0 : 0 < p) (hpq : p < q) :
    nonres0 q p ↔ powModFast p ((q - 1) >>> 1) q = q - 1 := by
  have : Fact (Nat.Prime q) := ⟨hq⟩
  have hdiv2 : (q - 1) >>> 1 = (q - 1) / 2 := by rw [Nat.shiftRight_eq_div_pow, pow_one]
  have hlt32 : (q - 1) >>> 1 < 2 ^ 32 := by rw [hdiv2]; omega
  rw [powModFast_eq_prime p ((q - 1) >>> 1) q hq.one_lt hlt32, hdiv2]
  have hne : (p : ZMod q) ≠ 0 := by
    intro h
    have hd : q ∣ p := (ZMod.natCast_eq_zero_iff p q).mp h
    exact absurd (Nat.le_of_dvd hp0 hd) (not_le_of_gt hpq)
  have hq2 : q ≠ 2 := by rintro rfl; rcases hqOdd with ⟨t, ht⟩; omega
  have hsq : (∃ x : Nat, x < q ∧ (x * x) % q = p % q) ↔ IsSquare (p : ZMod q) := by
    constructor
    · rintro ⟨x, _, hx⟩
      refine ⟨(x : ZMod q), ?_⟩
      have := congrArg (fun n : Nat => (n : ZMod q)) hx
      simpa [ZMod.natCast_mod, Nat.cast_mul] using this.symm
    · rintro ⟨r, hr⟩
      refine ⟨r.val, r.val_lt, ?_⟩
      have : ((r.val * r.val : Nat) : ZMod q) = (p : ZMod q) := by
        simpa [Nat.cast_mul, ZMod.natCast_zmod_val] using hr.symm
      exact (ZMod.natCast_eq_natCast_iff' (r.val * r.val) p q).mp this
  rw [nonres0, hsq]
  have hleg : legendreSym q (p : Int) = -1 ↔ ¬ IsSquare (p : ZMod q) := by
    rw [legendreSym.eq_neg_one_iff]; simp [Int.cast_natCast]
  rw [← hleg]
  have hcast : ((p : Int) : ZMod q) ^ (q / 2) = (((p ^ ((q - 1) / 2) % q : Nat) : ZMod q)) := by
    have hqdiv : q / 2 = (q - 1) / 2 := by rcases hqOdd with ⟨t, ht⟩; rw [ht]; omega
    rw [hqdiv, Int.cast_natCast, ZMod.natCast_mod, Nat.cast_pow]
  have hne1 : (p ^ ((q - 1) / 2) % q : Nat) < q := Nat.mod_lt _ hq.pos
  have hqm1 : q - 1 < q := Nat.sub_lt hq.pos (by decide)
  have heq : (((p ^ ((q - 1) / 2) % q : Nat) : ZMod q) = ((-1 : Int) : ZMod q)) ↔
      p ^ ((q - 1) / 2) % q = q - 1 := by
    rw [show ((-1 : Int) : ZMod q) = ((q - 1 : Nat) : ZMod q) by
      push_cast [hq.one_le]; rw [ZMod.natCast_self, zero_sub]]
    constructor
    · intro h
      have := (ZMod.natCast_eq_natCast_iff' _ _ q).mp h
      rwa [Nat.mod_eq_of_lt hne1, Nat.mod_eq_of_lt hqm1] at this
    · intro h; rw [h]
  have hcond : (p ^ ((q - 1) / 2) % q = q - 1) ↔ ((p : Int) : ZMod q) ^ (q / 2) = -1 := by
    rw [hcast, ← heq]; simp
  rw [hcond]
  have hpm1 : legendreSym q (p : Int) = 1 ∨ legendreSym q (p : Int) = -1 :=
    legendreSym.eq_one_or_neg_one q (by simpa using hne)
  rcases hpm1 with h1 | hm1
  · simp only [h1, show (1 : Int) ≠ -1 by decide, false_iff]
    intro heq2
    have hpw := legendreSym.eq_pow q (p : Int)
    rw [h1, Int.cast_one] at hpw
    have h20 : ((2 : Nat) : ZMod q) = 0 := by
      have := congrArg (fun x : ZMod q => x + 1) (hpw.trans heq2)
      simpa [show (1 : ZMod q) + 1 = (2 : ZMod q) by norm_num] using this
    exact hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 q).mp h20))
  · simp only [hm1, true_iff]
    have hpw := legendreSym.eq_pow q (p : Int)
    rw [hm1, Int.cast_neg, Int.cast_one] at hpw
    exact hpw.symm

lemma qList_toFinset_eq_Q0 : qList.toFinset = Q0 := by
  have hmask : listMask (qList.map (fun q => q - 8408)) 0 = qMaskVal := eq_of_beq h_qMaskMatch
  have hqcomp : ∀ q, 8408 ≤ q -> q < 16814 -> checkQCompleteAt q = true := by
    intro q h1 h2
    by_cases s0 : q < 11210
    · exact (rangeSliceAll_eq_true_iff 8408 2802 checkQCompleteAt).mp h_qComplete0 q h1 (by omega)
    · by_cases s1 : q < 14012
      · exact (rangeSliceAll_eq_true_iff 11210 2802 checkQCompleteAt).mp h_qComplete1 q (by omega) (by omega)
      · exact (rangeSliceAll_eq_true_iff 14012 2802 checkQCompleteAt).mp h_qComplete2 q (by omega) (by omega)
  ext q
  rw [List.mem_toFinset, Q0, rowsQ, Finset.mem_filter, Finset.mem_range]
  constructor
  · intro hmem
    have hb := List.all_eq_true.mp h_qBounds q hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hb
    have htb : qMaskVal.testBit (q - 8408) = true := by
      rw [← hmask, listMask_zero_testBit, List.contains_iff_mem]
      exact List.mem_map.mpr ⟨q, hmem, rfl⟩
    have hc := hqcomp q hb.1 hb.2
    unfold checkQCompleteAt at hc
    rw [htb, beq_iff_eq] at hc
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨hodd, hqP⟩, hqNP⟩ := hc
    refine ⟨hb.2, by omega, (isPrimeTrial_iff q (by omega)).mp hqP,
      Nat.odd_iff.mpr hodd, (isPrimeTrial_iff (16814 - q) (by omega)).mp hqNP,
      Nat.odd_iff.mpr (by omega)⟩
  · rintro ⟨hqlt, hqgt, hqP, hqOdd, hNP, _⟩
    have h1 : 8408 ≤ q := by omega
    have hc := hqcomp q h1 hqlt
    unfold checkQCompleteAt at hc
    have hgold : ((q % 2 == 1) && isPrimeTrial q && isPrimeTrial (16814 - q)) = true := by
      simp only [Bool.and_eq_true, beq_iff_eq]
      exact ⟨⟨Nat.odd_iff.mp hqOdd, (isPrimeTrial_iff q (by omega)).mpr hqP⟩,
        (isPrimeTrial_iff (16814 - q) (by omega)).mpr hNP⟩
    rw [hgold] at hc
    have htb : qMaskVal.testBit (q - 8408) = true := (eq_of_beq hc).symm
    rw [← hmask, listMask_zero_testBit, List.contains_iff_mem] at htb
    obtain ⟨q', hq'mem, hq'eq⟩ := List.mem_map.mp htb
    have hq'b := List.all_eq_true.mp h_qBounds q' hq'mem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hq'b
    have : q' = q := by omega
    subst this; exact hq'mem

lemma qAt_eq_getElem (x : Nat) (hx : x < nPts) :
    qAt x = qList[x]'(by have := eq_of_beq h_qLen; omega) := by
  have h1 := eq_of_beq ((rangeAll_eq_true_iff nPts _).mp h_qAtMatch x hx)
  have hlen : qList.length = nPts := eq_of_beq h_qLen
  simpa [List.getD_eq_getElem?_getD, hlen, hx] using h1

lemma qAt_mem_Q0 (x : Nat) (hx : x < nPts) : qAt x ∈ Q0 := by
  rw [← qList_toFinset_eq_Q0, List.mem_toFinset, qAt_eq_getElem x hx]
  exact List.getElem_mem _

lemma idx0_qAt (x : Nat) (hx : x < nPts) : idx0 (qAt x) = x := by
  have hlen : qList.length = nPts := eq_of_beq h_qLen
  have hpw := strictAsc_pairwise _ h_qAsc
  unfold idx0
  rw [← qList_toFinset_eq_Q0]
  have heq : qList.toFinset.filter (fun q => q < qAt x) = (qList.take x).toFinset := by
    ext q
    rw [Finset.mem_filter, List.mem_toFinset, List.mem_toFinset, qAt_eq_getElem x hx]
    constructor
    · rintro ⟨hqm, hqlt⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hqm
      have hkx : k < x := by
        by_contra hge; push Not at hge
        rcases eq_or_lt_of_le hge with rfl | hgt
        · omega
        · have := (List.pairwise_iff_getElem.mp hpw) x k (by omega) hk hgt; omega
      exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_take]; omega, by simp⟩
    · intro hqm
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hqm
      have hkx : k < x := by rw [List.length_take] at hk; omega
      have hkl : k < qList.length := by omega
      have he : (qList.take x)[k]'hk = qList[k]'hkl := by simp
      rw [he]
      exact ⟨List.getElem_mem hkl, (List.pairwise_iff_getElem.mp hpw) k x hkl (by omega) hkx⟩
  rw [heq, List.toFinset_card_of_nodup (hpw.take.imp ne_of_lt), List.length_take]
  omega

lemma primeAt_eq_nth (j : Nat) (hj : j < kPrimes) : primeAt j = Nat.nth Nat.Prime j := by
  have hlen : primesK.length = kPrimes := eq_of_beq h_primesLen
  have hpw := strictAsc_pairwise _ h_primesAsc
  have hallLt : ∀ p ∈ primesK, 0 < p ∧ p < pBound := by
    intro p hp; have := List.all_eq_true.mp h_primesLt p hp; simpa [decide_eq_true_eq] using this
  have hallP : ∀ p ∈ primesK, Nat.Prime p := by
    intro p hp; have := List.all_eq_true.mp h_primesAll p hp
    have hlt : p < 19600 := by have := (hallLt p hp).2; unfold pBound at this; omega
    exact (isPrimeTrial_iff p hlt).mp this
  have hcomp : ∀ n < pBound, Nat.Prime n -> n ∈ primesK := by
    intro n hn hp; have hc := (rangeAll_eq_true_iff pBound _).mp h_primesComplete n hn
    have hlt : n < 19600 := by unfold pBound at hn; omega
    rw [(isPrimeTrial_iff n hlt).mpr hp] at hc; simpa [List.contains_iff_mem] using hc
  have hget : primeAt j = primesK[j]'(by omega) := by
    have h1 := eq_of_beq ((rangeAll_eq_true_iff kPrimes _).mp h_primeAtMatch j hj)
    simpa [List.getD_eq_getElem?_getD, hlen, hj] using h1
  rw [hget]
  have hpj_lt : primesK[j]'(by omega) < pBound := (hallLt _ (List.getElem_mem _)).2
  have hcnt : Nat.count Nat.Prime (primesK[j]'(by omega)) = j := by
    rw [Nat.count_eq_card_filter_range]
    have heq : (Finset.range (primesK[j]'(by omega))).filter Nat.Prime = (primesK.take j).toFinset := by
      ext n; rw [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
      constructor
      · rintro ⟨hnl, hnp⟩
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hcomp n (by omega) hnp)
        have hkj : k < j := by
          by_contra hge; push Not at hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · omega
          · have := (List.pairwise_iff_getElem.mp hpw) j k (by omega) hk hgt; omega
        exact List.mem_iff_getElem.mpr ⟨k, by rw [List.length_take]; omega, by simp⟩
      · intro hm
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hm
        have hkj : k < j := by rw [List.length_take] at hk; omega
        have hkl : k < primesK.length := by omega
        have he : (primesK.take j)[k]'hk = primesK[k]'hkl := by simp
        rw [he]
        exact ⟨(List.pairwise_iff_getElem.mp hpw) k j hkl (by omega) hkj, hallP _ (List.getElem_mem hkl)⟩
    rw [heq, List.toFinset_card_of_nodup (hpw.take.imp ne_of_lt), List.length_take]; omega
  have hnth := (Nat.nth_count (hallP _ (List.getElem_mem (l := primesK) (n := j) (by omega)))).symm
  rwa [hcnt] at hnth

lemma colMask_testBit_iff (j x : Nat) (hj : j < kPrimes) (hx : x < nPts) :
    (colMask j).testBit x = true ↔ bit0 (qAt x) j = 1 := by
  have hc : checkColMask j = true := by
    by_cases h0 : j < 43
    · exact (rangeSliceAll_eq_true_iff 0 43 checkColMask).mp h_colMask0 j (by omega) (by omega)
    · by_cases h1 : j < 85
      · exact (rangeSliceAll_eq_true_iff 43 42 checkColMask).mp h_colMask1 j (by omega) (by omega)
      · by_cases h2 : j < 127
        · exact (rangeSliceAll_eq_true_iff 85 42 checkColMask).mp h_colMask2 j (by omega) (by omega)
        · exact (rangeSliceAll_eq_true_iff 127 40 checkColMask).mp h_colMask3 j (by omega) (by unfold kPrimes at hj; omega)
  unfold checkColMask at hc
  have hloop : ∀ n, checkColMask.loop (primeAt j) (colMask j) n = true -> ∀ k, k < n ->
      (colMask j).testBit k = (powModFast (primeAt j) ((qAt k - 1) >>> 1) (qAt k) == qAt k - 1) := by
    intro n; induction n with
    | zero => intro _ k hk; omega
    | succ m ih =>
      intro hm k hk
      simp only [checkColMask.loop, Bool.and_eq_true, beq_iff_eq] at hm
      by_cases e : k = m
      · subst e; simpa using hm.1
      · exact ih hm.2 k (by omega)
  rw [hloop nPts hc x hx, beq_iff_eq]
  have hqm := qAt_mem_Q0 x hx
  unfold Q0 rowsQ at hqm
  simp only [Finset.mem_filter, Finset.mem_range] at hqm
  obtain ⟨hqlt, hqgt, hqP, hqOdd, _, _⟩ := hqm
  have hpb := List.all_eq_true.mp h_primesLt (primeAt j) (by
    have h1 := eq_of_beq ((rangeAll_eq_true_iff kPrimes _).mp h_primeAtMatch j hj)
    have hlen : primesK.length = kPrimes := eq_of_beq h_primesLen
    have hget : primeAt j = primesK[j]'(by omega) := by simpa [List.getD_eq_getElem?_getD, hlen, hj] using h1
    rw [hget]; exact List.getElem_mem _)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hpb
  have hpq : primeAt j < qAt x := by have := hpb.2; unfold pBound at this; omega
  rw [← nonres0_iff_powMod (qAt x) (primeAt j) hqP hqOdd hqlt hpb.1 hpq, primeAt_eq_nth j hj]
  unfold bit0; by_cases hnr : nonres0 (qAt x) (Nat.nth Nat.Prime j) <;> simp [hnr]

lemma xorColMask_testBit_iff : ∀ (l : List Nat) (acc x : Nat),
    l.Nodup -> (∀ j ∈ l, j < kPrimes) -> x < nPts ->
    ((xorColMask l acc).testBit x = true ↔
      (acc.testBit x = true) ≠ Odd (∑ j ∈ l.toFinset, bit0 (qAt x) j)) := by
  intro l
  induction l with
  | nil => intro acc x _ _ _; simp [xorColMask]
  | cons a t ih =>
    intro acc x hnd hb hx
    obtain ⟨hat, htnd⟩ := List.nodup_cons.mp hnd
    have ha : a < kPrimes := hb a (List.mem_cons_self ..)
    have ht : ∀ j ∈ t, j < kPrimes := fun j hj => hb j (List.mem_cons_of_mem _ hj)
    simp only [xorColMask]
    have hxor : ((acc.testBit x ^^ (colMask a).testBit x) = true) ↔ ((acc.testBit x = true) ≠ ((colMask a).testBit x = true)) := by
      cases acc.testBit x <;> cases (colMask a).testBit x <;> decide
    rw [ih (acc ^^^ colMask a) x htnd ht hx, List.toFinset_cons,
      Finset.sum_insert (by rwa [List.mem_toFinset]), Nat.testBit_xor, hxor,
      colMask_testBit_iff a x ha hx]
    have h01 : bit0 (qAt x) a = 0 ∨ bit0 (qAt x) a = 1 := by unfold bit0; split_ifs <;> simp
    have hodd : ∀ m : Nat, Odd (1 + m) ↔ ¬ Odd m := fun m => by
      constructor
      · rintro ⟨k, hk⟩ ⟨r, hr⟩; omega
      · intro hn; rw [Nat.not_odd_iff_even] at hn; rcases hn with ⟨r, hr⟩; exact ⟨r, by omega⟩
    rcases h01 with h0 | h1
    · simp only [h0, show (0 : Nat) ≠ 1 by decide, zero_add]
      cases acc.testBit x <;> simp
    · simp only [h1, hodd]
      cases acc.testBit x <;> by_cases ho : Odd (∑ j ∈ t.toFinset, bit0 (qAt x) j) <;> simp [ho]

lemma cut0_of_xorColMask (l : List Nat) (hnd : l.Nodup) (hb : ∀ j ∈ l, j < kPrimes)
    (target : Nat) (htarget : xorColMask l 0 = target) :
    ∀ x < nPts, qAt x ∈ cut0 l.toFinset ↔ target.testBit x = true := by
  intro x hx
  unfold cut0
  rw [Finset.mem_filter, and_iff_right (qAt_mem_Q0 x hx)]
  have hiff := xorColMask_testBit_iff l 0 x hnd hb hx
  rw [htarget] at hiff
  simpa using hiff.symm

end JG13KPrime
