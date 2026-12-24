import Conjectures.ArxivProblems.HoweOrderTwo.Part001
import Mathlib.Data.Nat.Sqrt
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Squarefree
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.RingTheory.Coprime.Lemmas

/-
Adapted from the Mikhail Ivanov formal Baillie–PSW proof.
MIT License

Copyright (c) 2026 Mikhail Ivanov

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the “Software”), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED “AS IS”, WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/- Adapted from BPSW.Executable in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem oddPart_decomposition_bounds {m s d : ℕ}
    (hm : m = 2 ^ s * d) (hd : Odd d) : s ≤ m ∧ d ≤ m := by
  have hdpos : 0 < d := by
    obtain ⟨a, ha⟩ := hd
    omega
  have hp : 0 < (2 : ℕ) ^ s := pow_pos (by norm_num) s
  have hs : s < 2 ^ s := s.lt_two_pow_self
  constructor <;> rw [hm] <;> nlinarith

def fermat2Bool (n : ℕ) : Bool := decide ((2 : ZMod n) ^ (n - 1) = 1)

def ordinaryLucasBool (n : ℕ) (P Q : ZMod n) : Bool :=
  decide (lucasU P Q (n + 1) = 0)

def strongMR2Bool (n : ℕ) : Bool :=
  decide (∃ s : Fin (n - 1 + 1), ∃ d : Fin (n - 1 + 1),
    n - 1 = 2 ^ (s : ℕ) * (d : ℕ) ∧ Odd (d : ℕ) ∧
    ((2 : ZMod n) ^ (d : ℕ) = 1 ∨
      ∃ r : Fin (s : ℕ), (2 : ZMod n) ^ (2 ^ (r : ℕ) * (d : ℕ)) = -1))

def strongLucasBool (n : ℕ) (P Q : ZMod n) : Bool :=
  decide (∃ t : Fin (n + 1 + 1), ∃ e : Fin (n + 1 + 1),
    n + 1 = 2 ^ (t : ℕ) * (e : ℕ) ∧ Odd (e : ℕ) ∧
    (lucasU P Q (e : ℕ) = 0 ∨
      ∃ r : Fin (t : ℕ), lucasV P Q (2 ^ (r : ℕ) * (e : ℕ)) = 0))

theorem fermat2Bool_spec (n : ℕ) : fermat2Bool n = true ↔ Fermat2 n := by
  simp [fermat2Bool, Fermat2]

theorem ordinaryLucasBool_spec (n : ℕ) (P Q : ZMod n) :
    ordinaryLucasBool n P Q = true ↔ OrdinaryLucas n P Q := by
  simp [ordinaryLucasBool, OrdinaryLucas]

theorem strongMR2Bool_spec (n : ℕ) : strongMR2Bool n = true ↔ StrongMR2 n := by
  simp only [strongMR2Bool, decide_eq_true_eq]
  constructor
  · rintro ⟨s, d, hm, hd, hc⟩
    refine ⟨s, d, hm, hd, ?_⟩
    rcases hc with h | ⟨r, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, r.isLt, hr⟩
  · rintro ⟨s, d, hm, hd, hc⟩
    obtain ⟨hs, hdb⟩ := oddPart_decomposition_bounds hm hd
    refine ⟨⟨s, Nat.lt_succ_of_le hs⟩, ⟨d, Nat.lt_succ_of_le hdb⟩, hm, hd, ?_⟩
    rcases hc with h | ⟨r, hrs, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨r, hrs⟩, hr⟩

theorem strongLucasBool_spec (n : ℕ) (P Q : ZMod n) :
    strongLucasBool n P Q = true ↔ StrongLucas n P Q := by
  simp only [strongLucasBool, decide_eq_true_eq]
  constructor
  · rintro ⟨t, e, hm, he, hc⟩
    refine ⟨t, e, hm, he, ?_⟩
    rcases hc with h | ⟨r, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨r, r.isLt, hr⟩
  · rintro ⟨t, e, hm, he, hc⟩
    obtain ⟨ht, heb⟩ := oddPart_decomposition_bounds hm he
    refine ⟨⟨t, Nat.lt_succ_of_le ht⟩, ⟨e, Nat.lt_succ_of_le heb⟩, hm, he, ?_⟩
    rcases hc with h | ⟨r, hrs, hr⟩
    · exact Or.inl h
    · exact Or.inr ⟨⟨r, hrs⟩, hr⟩

theorem sqrt_guard_iff (n : ℕ) : n ≠ n.sqrt ^ 2 ↔ ∀ a : ℕ, n ≠ a ^ 2 := by
  constructor
  · intro hn a ha
    apply hn
    simp [ha, Nat.sqrt_eq']
  · intro hn
    exact hn n.sqrt

def selectedStopGuardsBool (n k : ℕ) : Bool :=
  decide (¬ (1 < (selfridgeD k).natAbs.gcd n ∧ (selfridgeD k).natAbs.gcd n < n) ∧
    (selfridgeQ k).natAbs.gcd n = 1)

theorem selectedStopGuardsBool_spec (n k : ℕ) :
    selectedStopGuardsBool n k = true ↔
      NoProperFactorAt n k ∧ (selfridgeQ k).natAbs.gcd n = 1 := by
  simp only [selectedStopGuardsBool, decide_eq_true_eq, NoProperFactorAt]

def guardedBool (base : ℕ → Bool)
    (lucas : (n : ℕ) → ZMod n → ZMod n → Bool) (n : ℕ) : Bool :=
  if n = 2 then true
  else if 3 ≤ n ∧ Odd n ∧ n ≠ n.sqrt ^ 2 then
    match boundedFirstStop n with
    | none => false
    | some k => selectedStopGuardsBool n k && base n &&
        lucas n 1 (selfridgeQ k : ZMod n)
  else false

theorem guardedBool_spec (base : ℕ → Bool)
    (lucas : (n : ℕ) → ZMod n → ZMod n → Bool)
    (baseP : ℕ → Prop) (lucasP : (n : ℕ) → ZMod n → ZMod n → Prop)
    (hb : ∀ n, base n = true ↔ baseP n)
    (hl : ∀ n P Q, lucas n P Q = true ↔ lucasP n P Q) (n : ℕ) :
    guardedBool base lucas n = true ↔ GuardedAccepts baseP lucasP n := by
  by_cases htwo : n = 2
  · subst n
    simp [guardedBool, GuardedAccepts]
  · unfold guardedBool
    rw [if_neg htwo]
    by_cases hg : 3 ≤ n ∧ Odd n ∧ n ≠ n.sqrt ^ 2
    · rw [if_pos hg]
      have hnsq : ∀ a : ℕ, n ≠ a ^ 2 := (sqrt_guard_iff n).mp hg.2.2
      have hneq : n ≠ 9 := by
        intro hnine
        apply hnsq 3
        norm_num [hnine]
      cases hs : boundedFirstStop n with
      | none =>
          exact False.elim ((boundedFirstStop_ne_none hg.1 hg.2.1 hneq) hs)
      | some k =>
          simp only [Bool.and_eq_true, selectedStopGuardsBool_spec, hb, hl]
          constructor
          · rintro ⟨⟨⟨hproper, hQ⟩, hbase⟩, hLucas⟩
            have hselected : Selected n k := selected_of_boundedFirstStop hs hproper
            exact Or.inr ⟨k, ⟨hg.1, hg.2.1, hnsq, hselected, hQ⟩, hbase, hLucas⟩
          · rintro (h2 | ⟨j, hinput, hbase, hLucas⟩)
            · exact False.elim (htwo h2)
            · obtain ⟨hj, hproper⟩ := (selected_iff_boundedFirstStop hg.1 hg.2.1 hneq).mp
                hinput.2.2.2.1
              have hjk : j = k := by rw [hs] at hj; exact Option.some.inj hj.symm
              subst j
              exact ⟨⟨⟨hproper, hinput.2.2.2.2⟩, hbase⟩, hLucas⟩
    · rw [if_neg hg]
      simp only [Bool.false_eq_true, false_iff]
      rintro (h2 | ⟨k, hinput, _hbase, _hLucas⟩)
      · exact htwo h2
      · exact hg ⟨hinput.1, hinput.2.1, (sqrt_guard_iff n).mpr hinput.2.2.1⟩

def bpswWW (n : ℕ) : Bool := guardedBool fermat2Bool ordinaryLucasBool n
def bpswSW (n : ℕ) : Bool := guardedBool strongMR2Bool ordinaryLucasBool n
def bpswWS (n : ℕ) : Bool := guardedBool fermat2Bool strongLucasBool n
def bpswSS (n : ℕ) : Bool := guardedBool strongMR2Bool strongLucasBool n

theorem bpswWW_spec (n : ℕ) : bpswWW n = true ↔ AcceptsWW n :=
  guardedBool_spec fermat2Bool ordinaryLucasBool Fermat2 OrdinaryLucas
    fermat2Bool_spec ordinaryLucasBool_spec n

theorem bpswSW_spec (n : ℕ) : bpswSW n = true ↔ AcceptsSW n :=
  guardedBool_spec strongMR2Bool ordinaryLucasBool StrongMR2 OrdinaryLucas
    strongMR2Bool_spec ordinaryLucasBool_spec n

theorem bpswWS_spec (n : ℕ) : bpswWS n = true ↔ AcceptsWS n :=
  guardedBool_spec fermat2Bool strongLucasBool Fermat2 StrongLucas
    fermat2Bool_spec strongLucasBool_spec n

theorem bpswSS_spec (n : ℕ) : bpswSS n = true ↔ AcceptsSS n :=
  guardedBool_spec strongMR2Bool strongLucasBool StrongMR2 StrongLucas
    strongMR2Bool_spec strongLucasBool_spec n

theorem executable_small_checks :
    ([0, 1, 2, 4].map fun n =>
      (bpswWW n, bpswSW n, bpswWS n, bpswSS n)) =
    [(false, false, false, false), (false, false, false, false),
     (true, true, true, true), (false, false, false, false)] := by
  decide

end BPSW
end

/- Adapted from BPSW.WeakLocalCriterion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

def lucasPrimeIndex (Q : ℤ) (p : ℕ) : ℕ :=
  if jacobiSym (1 - 4 * Q) p = 1 then p - 1 else p + 1

theorem lucasPrimeIndex_coprime (Q : ℤ) {p : ℕ} (hp : Nat.Prime p) :
    (lucasPrimeIndex Q p).Coprime p := by
  unfold lucasPrimeIndex
  split
  · exact (Nat.coprime_self_sub_left hp.one_le).mpr (Nat.coprime_one_left p)
  · exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left p)

theorem prime_lucas_at_primeIndex {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p) :
    lucasU (1 : ZMod p) (Q : ZMod p) (lucasPrimeIndex Q p) = 0 := by
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  unfold lucasPrimeIndex
  split_ifs with hJ
  · exact prime_lucas_split hp hp2 Q hQ hJ
  · have hminus := (jacobiSym.eq_one_or_neg_one hDgcd).resolve_left hJ
    exact prime_ordinaryLucas_of_jacobi hp hp2 Q hminus

theorem prime_lucasRank_dvd_primeIndex {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p) :
    lucasRankMod 1 Q p hQ ∣ lucasPrimeIndex Q p := by
  apply (lucasU_mod_eq_zero_iff_rank_dvd 1 Q p
    (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)) hQ _).mp
  simpa only [Int.cast_one] using prime_lucas_at_primeIndex hp hp2 Q hQ hD

theorem lucasRank_primePower_eq_of_primeIndex_lift {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hE : 0 < E)
    (hlift : lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E))
      (lucasPrimeIndex Q p) = 0) :
    lucasRankMod 1 Q (p ^ E) (hQ.pow_right E) = lucasRankMod 1 Q p hQ := by
  apply lucasRankMod_primePower_eq_of_zero hp hp2 1 Q hQ
    (lucasPrimeIndex_coprime Q hp) hE
  simpa only [Int.cast_one] using hlift

theorem lucas_eq_zero_of_local_conditions {p E m : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q : ℤ)
    (hQ : Q.natAbs.Coprime p) (hE : 0 < E)
    (horder : lucasRankMod 1 Q p hQ ∣ m)
    (hlift : lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E))
      (lucasPrimeIndex Q p) = 0) :
    lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) m = 0 := by
  have hh : lucasRankMod 1 Q (p ^ E) (hQ.pow_right E) ∣ m := by
    rw [lucasRank_primePower_eq_of_primeIndex_lift hp hp2 Q hQ hE hlift]
    exact horder
  simpa only [Int.cast_one] using (lucasU_mod_eq_zero_iff_rank_dvd 1 Q (p ^ E)
    ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right E)
    (hQ.pow_right E) m).mpr hh

theorem intCast_eq_zero_of_primePower (a : ℤ) (n : ℕ)
    (h : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n →
      (a : ZMod (p ^ E)) = 0) : (a : ZMod n) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd a n).mpr
  rw [Int.natCast_dvd]
  apply (Nat.dvd_iff_prime_pow_dvd_dvd a.natAbs n).mpr
  intro p E hp hdiv
  cases E with
  | zero => simp
  | succ e =>
      apply Int.natCast_dvd.mp
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd a (p ^ (e + 1))).mp
        (h p (e + 1) hp (by omega) hdiv)

def WeakLocalConditions (n b : ℕ) (Q : ℤ) (hQ : Q.natAbs.Coprime n) : Prop :=
  ∀ (p E : ℕ) (_hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n),
    let hQp := hQ.of_dvd_right ((dvd_pow_self p hE.ne').trans hdiv)
    orderOf (b : ZMod p) ∣ n - 1 ∧
    lucasRankMod 1 Q p hQp ∣ n + 1 ∧
    (b : ZMod (p ^ E)) ^ (p - 1) = 1 ∧
    lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (lucasPrimeIndex Q p) = 0

theorem weak_tests_iff_local_conditions (n b : ℕ) (Q : ℤ)
    (hn : 1 < n) (ho : Odd n) (hb : b.Coprime n)
    (hQ : Q.natAbs.Coprime n) (hD : (1 - 4 * Q).natAbs.Coprime n) :
    ((b : ZMod n) ^ (n - 1) = 1 ∧ OrdinaryLucas n 1 (Q : ZMod n)) ↔
      WeakLocalConditions n b Q hQ := by
  constructor
  · rintro ⟨hF, hL⟩ p E hp hE hdiv
    have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
    have hp2 : p ≠ 2 := by
      intro heq
      subst p
      obtain ⟨a, ha⟩ := ho
      obtain ⟨c, hc⟩ := hpn
      omega
    have hQp := hQ.of_dvd_right hpn
    have hDp := hD.of_dvd_right hpn
    have hFres := congrArg (ZMod.castHom hpn (ZMod p)) hF
    simp only [map_pow, map_natCast, map_one] at hFres
    have hLres := congrArg (ZMod.castHom hpn (ZMod p)) hL
    simp only [map_lucasU, map_one, map_intCast, map_zero] at hLres
    refine ⟨orderOf_dvd_of_pow_eq_one hFres, ?_,
      ProofBranch.fermat_primePower_lift hn hp hE hdiv hF, ?_⟩
    · apply (lucasU_mod_eq_zero_iff_rank_dvd 1 Q p
        (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)) hQp _).mp
      simpa only [Int.cast_one] using hLres
    · have hm : lucasU ((1 : ℤ) : ZMod n) (Q : ZMod n) (n + 1) = 0 := by
        simpa only [OrdinaryLucas, Int.cast_one] using hL
      have hr : lucasU ((1 : ℤ) : ZMod p) (Q : ZMod p) (lucasPrimeIndex Q p) = 0 := by
        simpa only [Int.cast_one] using prime_lucas_at_primeIndex hp hp2 Q hQp hDp
      simpa only [Int.cast_one] using ordinaryLucas_primePower_lift hp hp2 hE hdiv
        1 Q hQp hm hr
  · intro hlocal
    have hFpowers : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n →
        (b : ZMod (p ^ E)) ^ (n - 1) = 1 := by
      intro p E hp hE hdiv
      have hh := hlocal p E hp hE hdiv
      have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
      have hbp : (b : ℤ).natAbs.Coprime p := by
        simpa only [Int.natAbs_natCast] using hb.of_dvd_right hpn
      have hord : orderOf ((b : ℤ) : ZMod p) ∣ n - 1 := by
        simpa only [Int.cast_natCast] using hh.1
      have hlift : ((b : ℤ) : ZMod (p ^ E)) ^ (p - 1) = 1 := by
        simpa only [Int.cast_natCast] using hh.2.2.1
      simpa only [Int.cast_natCast] using
        base_pow_eq_one_of_local_conditions hp (b : ℤ) hbp hE hord hlift
    have hLpowers : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n →
        lucasU (1 : ZMod (p ^ E)) (Q : ZMod (p ^ E)) (n + 1) = 0 := by
      intro p E hp hE hdiv
      have hh := hlocal p E hp hE hdiv
      have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
      have hp2 : p ≠ 2 := by
        intro heq
        subst p
        obtain ⟨a, ha⟩ := ho
        obtain ⟨c, hc⟩ := hpn
        omega
      exact lucas_eq_zero_of_local_conditions hp hp2 Q (hQ.of_dvd_right hpn)
        hE hh.2.1 hh.2.2.2
    constructor
    · have hz : ((((b : ℤ) ^ (n - 1) - 1 : ℤ)) : ZMod n) = 0 := by
        apply intCast_eq_zero_of_primePower
        intro p E hp hE hdiv
        push_cast
        exact sub_eq_zero.mpr (hFpowers p E hp hE hdiv)
      push_cast at hz
      exact sub_eq_zero.mp hz
    · change lucasU (1 : ZMod n) (Q : ZMod n) (n + 1) = 0
      have hz : ((lucasU (1 : ℤ) Q (n + 1) : ℤ) : ZMod n) = 0 := by
        apply intCast_eq_zero_of_primePower
        intro p E hp hE hdiv
        rw [intCast_lucasU, Int.cast_one]
        exact hLpowers p E hp hE hdiv
      rwa [intCast_lucasU, Int.cast_one] at hz

theorem guarded_weak_tests_iff_local_conditions {n k : ℕ} (hg : InputGuards n k) :
    (Fermat2 n ∧ OrdinaryLucas n 1 (selfridgeQ k : ZMod n)) ↔
      WeakLocalConditions n 2 (selfridgeQ k) hg.2.2.2.2 := by
  have hn : 1 < n := by have := hg.1; omega
  have hnz : n ≠ 0 := by omega
  letI : NeZero n := ⟨hnz⟩
  have hDgcd : (selfridgeD k).gcd n = 1 := by
    by_contra hbad
    have hz := jacobiSym.eq_zero_iff_not_coprime.mpr hbad
    rw [hg.2.2.2.1.1.1] at hz
    norm_num at hz
  have hD : (1 - 4 * selfridgeQ k).natAbs.Coprime n := by
    rw [selfridge_discriminant]
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hDgcd
  exact weak_tests_iff_local_conditions n 2 (selfridgeQ k) hn hg.2.1
    (Nat.coprime_two_left.mpr hg.2.1) hg.2.2.2.2 hD

theorem acceptsWW_iff_primePower_local (n : ℕ) :
    AcceptsWW n ↔ n = 2 ∨ ∃ (k : ℕ) (hg : InputGuards n k),
      WeakLocalConditions n 2 (selfridgeQ k) hg.2.2.2.2 := by
  constructor
  · rintro (htwo | ⟨k, hg, hF, hL⟩)
    · exact Or.inl htwo
    · exact Or.inr ⟨k, hg, (guarded_weak_tests_iff_local_conditions hg).mp ⟨hF, hL⟩⟩
  · rintro (htwo | ⟨k, hg, hlocal⟩)
    · exact Or.inl htwo
    · obtain ⟨hF, hL⟩ := (guarded_weak_tests_iff_local_conditions hg).mpr hlocal
      exact Or.inr ⟨k, hg, hF, hL⟩

theorem bpswWW_iff_primePower_local (n : ℕ) :
    bpswWW n = true ↔ n = 2 ∨ ∃ (k : ℕ) (hg : InputGuards n k),
      WeakLocalConditions n 2 (selfridgeQ k) hg.2.2.2.2 := by
  rw [bpswWW_spec, acceptsWW_iff_primePower_local]

end BPSW
end

/- Adapted from BPSW.FastLucas in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem npowBinRec_eq_pow {R : Type*} [Monoid R] (a : R) (k : ℕ) :
    npowBinRec k a = a ^ k := by
  induction k with
  | zero => simp [npowBinRec_zero]
  | succ k ih => rw [npowBinRec_succ, ih, pow_succ]

def fastLucasU (n : ℕ) (Q : ℤ) (k : ℕ) : ZMod n :=
  (npowBinRec k (QuadraticAlgebra.omega :
    QuadraticAlgebra (ZMod n) (-(Q : ZMod n)) 1)).im

theorem fastLucasU_spec (n : ℕ) (Q : ℤ) (k : ℕ) :
    fastLucasU n Q k = lucasU (1 : ZMod n) (Q : ZMod n) k := by
  unfold fastLucasU
  rw [npowBinRec_eq_pow, lucasU_eq_im_omega_pow]

theorem selfridgeQ_even (m : ℕ) : selfridgeQ (2 * m) = -(m : ℤ) - 1 := by
  have h := selfridge_discriminant (2 * m)
  rw [selfridgeD_even] at h
  omega

theorem selfridgeQ_odd (m : ℕ) : selfridgeQ (2 * m + 1) = (m : ℤ) + 2 := by
  have h := selfridge_discriminant (2 * m + 1)
  rw [selfridgeD_odd] at h
  omega

def fastSelfridgeQ (k : ℕ) : ℤ :=
  if k % 2 = 0 then -((k / 2 : ℕ) : ℤ) - 1 else ((k / 2 : ℕ) : ℤ) + 2

theorem fastSelfridgeQ_spec (k : ℕ) : fastSelfridgeQ k = selfridgeQ k := by
  by_cases he : k % 2 = 0
  · have hk : k = 2 * (k / 2) := by omega
    have h := selfridgeQ_even (k / 2)
    rw [← hk] at h
    simp only [fastSelfridgeQ, if_pos he]
    exact h.symm
  · have hk : k = 2 * (k / 2) + 1 := by omega
    have h := selfridgeQ_odd (k / 2)
    rw [← hk] at h
    simp only [fastSelfridgeQ, if_neg he]
    exact h.symm

set_option maxRecDepth 100000 in
set_option maxHeartbeats 3000000 in
theorem fibonacci_square_1093_residue :
    fastLucasU (1093 ^ 2) (-1) 1094 = 841610 := by
  decide

end BPSW
end

/- Adapted from BPSW.D5ProductCertificate in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open scoped BigOperators

theorem distinct_prime_product_dvd (s : Finset ℕ) (a : ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hd : ∀ p ∈ s, p ∣ a) :
    (∏ p ∈ s, p) ∣ a := by
  by_cases ha : a = 0
  · subst a
    exact dvd_zero _
  have hs : s ⊆ a.primeFactors := by
    intro p hps
    exact Nat.mem_primeFactors.mpr ⟨hp p hps, hd p hps, ha⟩
  exact (Finset.prod_dvd_prod_of_subset s a.primeFactors id hs).trans
    (Nat.prod_primeFactors_dvd a)

theorem intCast_zero_of_distinct_primes (s : Finset ℕ) (a : ℤ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hz : ∀ p ∈ s, (a : ZMod p) = 0) :
    (a : ZMod (∏ p ∈ s, p)) = 0 := by
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd a _).mpr
  rw [Int.natCast_dvd]
  apply distinct_prime_product_dvd s a.natAbs hp
  intro p hps
  exact Int.natCast_dvd.mp ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp (hz p hps))

theorem jacobi_prime_product_all_neg_one (s : Finset ℕ) (D : ℤ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hJ : ∀ p ∈ s, jacobiSym D p = -1) :
    jacobiSym D (∏ p ∈ s, p) = (-1 : ℤ) ^ s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s hps ih =>
      have hp₀ := hp p (Finset.mem_insert_self p s)
      have hsp : ∀ q ∈ s, Nat.Prime q := fun q hq => hp q (Finset.mem_insert_of_mem hq)
      have hsJ : ∀ q ∈ s, jacobiSym D q = -1 := fun q hq => hJ q (Finset.mem_insert_of_mem hq)
      have hsnz : (∏ q ∈ s, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr
        (fun q hq => (hsp q hq).ne_zero)
      rw [Finset.prod_insert hps, jacobiSym.mul_right' D hp₀.ne_zero hsnz,
        hJ p (Finset.mem_insert_self p s), ih hsp hsJ, Finset.card_insert_of_notMem hps,
        pow_succ]
      ring

theorem d5_inputGuards_of_jacobi_neg_one {n : ℕ} (hn : 3 ≤ n) (ho : Odd n)
    (hJ : jacobiSym 5 n = -1) : InputGuards n 0 := by
  letI : NeZero n := ⟨by omega⟩
  have hcore : SelectedCore n 0 := by
    constructor
    · simpa [selfridgeD] using hJ
    · intro j hj
      omega
  have hgcd : (5 : ℤ).gcd n = 1 := by
    by_contra hbad
    have hz := jacobiSym.eq_zero_iff_not_coprime.mpr hbad
    rw [hJ] at hz
    norm_num at hz
  have hselected : Selected n 0 := by
    refine ⟨hcore, ?_⟩
    intro j hj
    have hj0 : j = 0 := by omega
    subst j
    change ¬ (1 < (selfridgeD 0).natAbs.gcd n ∧ (selfridgeD 0).natAbs.gcd n < n)
    have hh : (selfridgeD 0).natAbs.gcd n = 1 := by
      simpa [selfridgeD, Int.gcd_eq_natAbs] using hgcd
    rw [hh]
    omega
  refine ⟨hn, ho, selectedCore_input_ne_square hcore, hselected, ?_⟩
  norm_num [selfridgeQ, selfridgeD]

theorem distinct_prime_product_not_prime (s : Finset ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hcard : 2 ≤ s.card) :
    ¬ Nat.Prime (∏ p ∈ s, p) := by
  obtain ⟨p, hps, q, hqs, hpq⟩ := Finset.one_lt_card.mp (by omega : 1 < s.card)
  intro hn
  have hpd : p ∣ ∏ r ∈ s, r := Finset.dvd_prod_of_mem id hps
  have hqd : q ∣ ∏ r ∈ s, r := Finset.dvd_prod_of_mem id hqs
  have hpN := (Nat.prime_dvd_prime_iff_eq (hp p hps) hn).mp hpd
  have hqN := (Nat.prime_dvd_prime_iff_eq (hp q hqs) hn).mp hqd
  exact hpq (hpN.trans hqN.symm)

theorem d5_prime_product_accepts_of_local_orders (s : Finset ℕ) (H Z : ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hp2 : ∀ p ∈ s, p ≠ 2)
    (hJ : ∀ p ∈ s, jacobiSym 5 p = -1)
    (hcard : 3 ≤ s.card) (hoddcard : Odd s.card)
    (hbase : ∀ p ∈ s, orderOf (2 : ZMod p) ∣ H)
    (hlucas : ∀ p ∈ s, lucasRankMod 1 (-1) p (by simp) ∣ Z)
    (hminus : H ∣ (∏ p ∈ s, p) - 1) (hplus : Z ∣ (∏ p ∈ s, p) + 1) :
    bpswWW (∏ p ∈ s, p) = true := by
  let n := ∏ p ∈ s, p
  have hnpos : 0 < n := Finset.prod_pos (fun p hps => (hp p hps).pos)
  have ho : Odd n := by
    apply Nat.coprime_two_left.mp
    exact Nat.Coprime.prod_right (fun p hps =>
      Nat.coprime_two_left.mpr ((hp p hps).odd_of_ne_two (hp2 p hps)))
  have hn3 : 3 ≤ n := by
    obtain ⟨p, hps⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hpd : p ∣ n := Finset.dvd_prod_of_mem id hps
    have hple := Nat.le_of_dvd hnpos hpd
    have hpodd := (hp p hps).odd_of_ne_two (hp2 p hps)
    obtain ⟨a, ha⟩ := hpodd
    have := (hp p hps).two_le
    omega
  have hJn : jacobiSym 5 n = -1 := by
    rw [show n = ∏ p ∈ s, p from rfl, jacobi_prime_product_all_neg_one s 5 hp hJ,
      hoddcard.neg_one_pow]
  have hg : InputGuards n 0 := d5_inputGuards_of_jacobi_neg_one hn3 ho hJn
  have hF : Fermat2 n := by
    have hz : ((((2 : ℤ) ^ (n - 1) - 1 : ℤ)) : ZMod n) = 0 := by
      apply intCast_zero_of_distinct_primes s _ hp
      intro p hps
      push_cast
      apply sub_eq_zero.mpr
      exact orderOf_dvd_iff_pow_eq_one.mp ((hbase p hps).trans hminus)
    push_cast at hz
    exact sub_eq_zero.mp hz
  have hL : OrdinaryLucas n 1 (-1 : ZMod n) := by
    have hz : ((lucasU (1 : ℤ) (-1) (n + 1) : ℤ) : ZMod n) = 0 := by
      apply intCast_zero_of_distinct_primes s _ hp
      intro p hps
      rw [intCast_lucasU]
      exact (lucasU_mod_eq_zero_iff_rank_dvd 1 (-1) p
        (Nat.coprime_two_left.mpr ((hp p hps).odd_of_ne_two (hp2 p hps)))
        (by simp) _).mpr ((hlucas p hps).trans hplus)
    simpa only [intCast_lucasU, Int.cast_one, Int.cast_neg, OrdinaryLucas] using hz
  apply (bpswWW_spec n).mpr
  refine Or.inr ⟨0, hg, hF, ?_⟩
  simpa [selfridgeQ, selfridgeD] using hL

theorem d5_prime_product_accepts_of_local_periods (s : Finset ℕ) (H Z : ℕ)
    (h z : ℕ → ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hp2 : ∀ p ∈ s, p ≠ 2)
    (hJ : ∀ p ∈ s, jacobiSym 5 p = -1)
    (hcard : 3 ≤ s.card) (hoddcard : Odd s.card)
    (hbase : ∀ p ∈ s, (2 : ZMod p) ^ h p = 1)
    (hlucas : ∀ p ∈ s, lucasU (1 : ZMod p) (-1) (z p) = 0)
    (hH : ∀ p ∈ s, h p ∣ H) (hZ : ∀ p ∈ s, z p ∣ Z)
    (hminus : H ∣ (∏ p ∈ s, p) - 1) (hplus : Z ∣ (∏ p ∈ s, p) + 1) :
    bpswWW (∏ p ∈ s, p) = true := by
  apply d5_prime_product_accepts_of_local_orders s H Z hp hp2 hJ hcard hoddcard
    _ _ hminus hplus
  · intro p hps
    exact (orderOf_dvd_of_pow_eq_one (hbase p hps)).trans (hH p hps)
  · intro p hps
    have hrank : lucasRankMod 1 (-1) p (by simp) ∣ z p := by
      apply (lucasU_mod_eq_zero_iff_rank_dvd 1 (-1) p
        (Nat.coprime_two_left.mpr ((hp p hps).odd_of_ne_two (hp2 p hps)))
        (by simp) _).mp
      simpa only [Int.cast_one, Int.cast_neg] using hlucas p hps
    exact hrank.trans (hZ p hps)

theorem d5_prime_product_accepts_of_binary_certificates (s : Finset ℕ) (H Z : ℕ)
    (h z : ℕ → ℕ)
    (hp : ∀ p ∈ s, Nat.Prime p) (hp2 : ∀ p ∈ s, p ≠ 2)
    (hJ : ∀ p ∈ s, jacobiSym 5 p = -1)
    (hcard : 3 ≤ s.card) (hoddcard : Odd s.card)
    (hbase : ∀ p ∈ s, npowBinRec (h p) (2 : ZMod p) = 1)
    (hlucas : ∀ p ∈ s, fastLucasU p (-1) (z p) = 0)
    (hH : ∀ p ∈ s, h p ∣ H) (hZ : ∀ p ∈ s, z p ∣ Z)
    (hminus : H ∣ (∏ p ∈ s, p) - 1) (hplus : Z ∣ (∏ p ∈ s, p) + 1) :
    bpswWW (∏ p ∈ s, p) = true := by
  apply d5_prime_product_accepts_of_local_periods s H Z h z hp hp2 hJ hcard hoddcard
    _ _ hH hZ hminus hplus
  · intro p hps
    simpa only [npowBinRec_eq_pow] using hbase p hps
  · intro p hps
    simpa only [fastLucasU_spec, Int.cast_neg, Int.cast_one] using hlucas p hps

end BPSW
end

/- Adapted from BPSW.StrongLocalCriterion in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open QuadraticAlgebra

theorem lucasV_eq_trace_omega_pow {R : Type*} [CommRing R] (P Q : R) (m : ℕ) :
    lucasV P Q m = 2 * ((omega : QuadraticAlgebra R (-Q) P) ^ m).re +
      P * ((omega : QuadraticAlgebra R (-Q) P) ^ m).im := by
  cases m with
  | zero => simp
  | succ k =>
      rw [(lucas_omega_pow_components P Q k).1, (lucas_omega_pow_components P Q k).2,
        lucasV_eq, lucasU_step]
      ring

theorem omega_pow_add_star_eq_lucasV {R : Type*} [CommRing R] (P Q : R) (m : ℕ) :
    (omega : QuadraticAlgebra R (-Q) P) ^ m + star (omega ^ m) =
      algebraMap R _ (lucasV P Q m) := by
  ext
  · simp only [re_add, re_star, algebraMap_eq, re_C]
    rw [lucasV_eq_trace_omega_pow]
    ring
  · simp only [im_add, im_star, algebraMap_eq, im_C, add_neg_cancel]

theorem lucasV_eq_zero_iff_ratio_pow_eq_neg_one {R : Type*} [CommRing R]
    (P Q : R) (hQ : IsUnit Q) (m : ℕ) :
    lucasV P Q m = 0 ↔ lucasRatio P Q hQ ^ m = -1 := by
  rw [lucasRatio, div_pow, div_eq_iff_eq_mul, neg_one_mul]
  constructor
  · intro hm
    apply Units.ext
    simp only [Units.val_pow_eq_pow_val, Units.val_neg,
      coe_lucasOmegaUnit, coe_lucasStarOmegaUnit]
    rw [← star_pow]
    apply eq_neg_iff_add_eq_zero.mpr
    rw [omega_pow_add_star_eq_lucasV, hm, map_zero]
  · intro hm
    have hv := congrArg (fun u : (QuadraticAlgebra R (-Q) P)ˣ =>
      (u : QuadraticAlgebra R (-Q) P)) hm
    simp only [Units.val_pow_eq_pow_val, Units.val_neg,
      coe_lucasOmegaUnit, coe_lucasStarOmegaUnit] at hv
    rw [← star_pow] at hv
    have hsum := eq_neg_iff_add_eq_zero.mp hv
    rw [omega_pow_add_star_eq_lucasV] at hsum
    apply QuadraticAlgebra.algebraMap_injective
    simpa only [map_zero] using hsum

theorem map_lucasV {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S)
    (P Q : R) (m : ℕ) : f (lucasV P Q m) = lucasV (f P) (f Q) m := by
  simp only [lucasV_eq, map_sub, map_mul, map_ofNat, map_lucasU]

theorem intCast_lucasV (P Q : ℤ) (N m : ℕ) :
    ((lucasV P Q m : ℤ) : ZMod N) = lucasV (P : ZMod N) (Q : ZMod N) m :=
  map_lucasV (Int.castRingHom (ZMod N)) P Q m

theorem pow_involution_unique {G : Type*} [Monoid G] (g : G) (a b : ℕ)
    (ha2 : (g ^ a) ^ 2 = 1) (ha1 : g ^ a ≠ 1)
    (hb2 : (g ^ b) ^ 2 = 1) (hb1 : g ^ b ≠ 1) : g ^ a = g ^ b := by
  have ha : 0 < a := by
    by_contra h
    have : a = 0 := by omega
    exact ha1 (by simp [this])
  have hfin : IsOfFinOrder g := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨a * 2, by omega, by simpa only [pow_mul] using ha2⟩
  have hpos : 0 < orderOf g := hfin.orderOf_pos
  have half : ∀ k : ℕ, (g ^ k) ^ 2 = 1 → g ^ k ≠ 1 →
      2 * (k % orderOf g) = orderOf g := by
    intro k hk2 hk1
    have hrlt : k % orderOf g < orderOf g := Nat.mod_lt k hpos
    have hrpos : 0 < k % orderOf g := by
      by_contra hbad
      have hrzero : k % orderOf g = 0 := by omega
      have hp := pow_mod_orderOf g k
      rw [hrzero, pow_zero] at hp
      exact hk1 hp.symm
    have hdiv : orderOf g ∣ 2 * (k % orderOf g) := by
      apply orderOf_dvd_of_pow_eq_one
      rw [Nat.mul_comm 2, pow_mul, pow_mod_orderOf]
      exact hk2
    obtain ⟨c, hc⟩ := hdiv
    have hcpos : 0 < c := by nlinarith
    have hclt : c < 2 := by nlinarith
    have hc1 : c = 1 := by omega
    simpa only [hc1, mul_one] using hc
  have hab : a % orderOf g = b % orderOf g := by
    have hh₁ := half a ha2 ha1
    have hh₂ := half b hb2 hb1
    omega
  rw [← pow_mod_orderOf g a, ← pow_mod_orderOf g b, hab]

theorem strong_power_of_involution_in_powers {G : Type*} [Monoid G]
    (g ε : G) (hε2 : ε ^ 2 = 1) (hε1 : ε ≠ 1) (hε : ∃ k : ℕ, g ^ k = ε)
    (s d : ℕ) (h : g ^ (2 ^ s * d) = 1) :
    g ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ g ^ (2 ^ r * d) = ε := by
  obtain ⟨k, hk⟩ := hε
  induction s with
  | zero => exact Or.inl (by simpa only [pow_zero, one_mul] using h)
  | succ s ih =>
      have hsq : (g ^ (2 ^ s * d)) ^ 2 = 1 := by
        rw [← pow_mul, show 2 ^ s * d * 2 = 2 ^ (s + 1) * d by
          rw [pow_succ]; ring]
        exact h
      by_cases hprev : g ^ (2 ^ s * d) = 1
      · rcases ih hprev with hd | ⟨r, hrs, hr⟩
        · exact Or.inl hd
        · exact Or.inr ⟨r, by omega, hr⟩
      · refine Or.inr ⟨s, by omega, ?_⟩
        have hh := pow_involution_unique g (2 ^ s * d) k hsq hprev
          (by rw [hk]; exact hε2) (by rw [hk]; exact hε1)
        exact hh.trans hk

theorem strong_power_transfer {G : Type*} [Monoid G] (g ε : G)
    (hε2 : ε ^ 2 = 1) (hε1 : ε ≠ 1) (s d t e : ℕ) (hd : Odd d)
    (hold : g ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ g ^ (2 ^ r * d) = ε)
    (hnew : g ^ (2 ^ t * e) = 1) :
    g ^ e = 1 ∨ ∃ r : ℕ, r < t ∧ g ^ (2 ^ r * e) = ε := by
  rcases hold with hodd | ⟨r, _hrs, hr⟩
  · left
    have hod : orderOf g ∣ d := orderOf_dvd_of_pow_eq_one hodd
    have ho2 : (orderOf g).Coprime 2 := (Nat.coprime_two_right.mpr hd).of_dvd_left hod
    have hot : orderOf g ∣ 2 ^ t * e := orderOf_dvd_of_pow_eq_one hnew
    exact orderOf_dvd_iff_pow_eq_one.mp ((ho2.pow_right t).dvd_mul_left.mp hot)
  · exact strong_power_of_involution_in_powers g ε hε2 hε1 ⟨_, hr⟩ t e hnew

theorem strongLucas_iff_ratio_strong {n : ℕ} (P Q : ZMod n)
    (h2 : IsUnit (2 : ZMod n)) (hQ : IsUnit Q) :
    StrongLucas n P Q ↔ ∃ t e : ℕ, n + 1 = 2 ^ t * e ∧ Odd e ∧
      (lucasRatio P Q hQ ^ e = 1 ∨ ∃ r : ℕ,
        r < t ∧ lucasRatio P Q hQ ^ (2 ^ r * e) = -1) := by
  unfold StrongLucas
  simp_rw [lucasU_eq_zero_iff_ratio_pow_eq_one P Q h2 hQ,
    lucasV_eq_zero_iff_ratio_pow_eq_neg_one P Q hQ]

theorem strongLucas_descends_of_ordinary {m n : ℕ}
    (hm : 1 < m) (hom : Odd m) (hmn : m ∣ n) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime m)
    (hold : StrongLucas n (P : ZMod n) (Q : ZMod n))
    (hnew : OrdinaryLucas m (P : ZMod m) (Q : ZMod m)) :
    StrongLucas m (P : ZMod m) (Q : ZMod m) := by
  let R := ZMod m
  let A := QuadraticAlgebra R (-(Q : R)) (P : R)
  have hQR : IsUnit (Q : R) := intCast_isUnit_of_coprime Q m hQ
  have h2R : IsUnit (2 : R) :=
    (ZMod.isUnit_iff_coprime 2 m).mpr (Nat.coprime_two_left.mpr hom)
  let g : Aˣ := lucasRatio (P : R) (Q : R) hQR
  have hm2 : 2 < m := by obtain ⟨a, ha⟩ := hom; omega
  letI : Fact (2 < m) := ⟨hm2⟩
  have hminus : (-1 : Aˣ) ≠ 1 := by
    intro heq
    have hre := congrArg (fun u : Aˣ => (u : A).re) heq
    change (-1 : ZMod m) = 1 at hre
    exact ZMod.neg_one_ne_one hre
  obtain ⟨s, d, _hnd, hd, hbranch⟩ := hold
  have holdg : g ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ g ^ (2 ^ r * d) = -1 := by
    rcases hbranch with hU | ⟨r, hrs, hV⟩
    · left
      have hdown := congrArg (ZMod.castHom hmn (ZMod m)) hU
      simp only [map_lucasU, map_intCast, map_zero] at hdown
      exact (lucasU_eq_zero_iff_ratio_pow_eq_one (P : R) (Q : R) h2R hQR d).mp hdown
    · right
      have hdown := congrArg (ZMod.castHom hmn (ZMod m)) hV
      simp only [map_lucasV, map_intCast, map_zero] at hdown
      exact ⟨r, hrs,
        (lucasV_eq_zero_iff_ratio_pow_eq_neg_one (P : R) (Q : R) hQR _).mp hdown⟩
  obtain ⟨t, e, he, hme⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : m + 1 ≠ 0)
  have hnewg : g ^ (2 ^ t * e) = 1 := by
    rw [← hme]
    exact (lucasU_eq_zero_iff_ratio_pow_eq_one (P : R) (Q : R) h2R hQR _).mp hnew
  have hminus2 : (-1 : Aˣ) ^ 2 = 1 := by rw [pow_two, neg_mul_neg, one_mul]
  have hh := strong_power_transfer g (-1) hminus2 hminus s d t e hd holdg hnewg
  apply (strongLucas_iff_ratio_strong (P : ZMod m) (Q : ZMod m) h2R hQR).mpr
  exact ⟨t, e, hme, he, hh⟩

noncomputable def lucasRatioMod (P Q : ℤ) (N : ℕ)
    (hQ : Q.natAbs.Coprime N) :
    (QuadraticAlgebra (ZMod N) (-(Q : ZMod N)) (P : ZMod N))ˣ :=
  lucasRatio (P : ZMod N) (Q : ZMod N) (intCast_isUnit_of_coprime Q N hQ)

theorem lucasU_mod_zero_iff_local_ratio (P Q : ℤ) (n : ℕ)
    (ho : Odd n) (hQ : Q.natAbs.Coprime n) (m : ℕ) :
    lucasU (P : ZMod n) (Q : ZMod n) m = 0 ↔
      ∀ (p E : ℕ) (_hp : Nat.Prime p) (_hE : 0 < E) (hdiv : p ^ E ∣ n),
        lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ m = 1 := by
  have h2 : Nat.Coprime 2 n := Nat.coprime_two_left.mpr ho
  constructor
  · intro hz p E _hp _hE hdiv
    have hd := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hz
    simp only [map_lucasU, map_intCast, map_zero] at hd
    exact (lucasU_eq_zero_iff_ratio_pow_eq_one _ _
      ((ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr (h2.of_dvd_right hdiv))
      (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv)) m).mp hd
  · intro hlocal
    have hz : ((lucasU P Q m : ℤ) : ZMod n) = 0 := by
      apply intCast_eq_zero_of_primePower
      intro p E hp hE hdiv
      rw [intCast_lucasU]
      exact (lucasU_eq_zero_iff_ratio_pow_eq_one _ _
        ((ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr (h2.of_dvd_right hdiv))
        (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv)) m).mpr
        (hlocal p E hp hE hdiv)
    rwa [intCast_lucasU] at hz

theorem lucasV_mod_zero_iff_local_ratio (P Q : ℤ) (n : ℕ)
    (hQ : Q.natAbs.Coprime n) (m : ℕ) :
    lucasV (P : ZMod n) (Q : ZMod n) m = 0 ↔
      ∀ (p E : ℕ) (_hp : Nat.Prime p) (_hE : 0 < E) (hdiv : p ^ E ∣ n),
        lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ m = -1 := by
  constructor
  · intro hz p E _hp _hE hdiv
    have hd := congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) hz
    simp only [map_lucasV, map_intCast, map_zero] at hd
    exact (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _
      (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv)) m).mp hd
  · intro hlocal
    have hz : ((lucasV P Q m : ℤ) : ZMod n) = 0 := by
      apply intCast_eq_zero_of_primePower
      intro p E hp hE hdiv
      rw [intCast_lucasV]
      exact (lucasV_eq_zero_iff_ratio_pow_eq_neg_one _ _
        (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv)) m).mpr
        (hlocal p E hp hE hdiv)
    rwa [intCast_lucasV] at hz

def StrongLucasLocalConditions (n : ℕ) (P Q : ℤ)
    (hQ : Q.natAbs.Coprime n) : Prop :=
  ∃ t e : ℕ, n + 1 = 2 ^ t * e ∧ Odd e ∧
    ((∀ (p E : ℕ) (_hp : Nat.Prime p) (_hE : 0 < E) (hdiv : p ^ E ∣ n),
      lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ e = 1) ∨
    ∃ r : ℕ, r < t ∧
      ∀ (p E : ℕ) (_hp : Nat.Prime p) (_hE : 0 < E) (hdiv : p ^ E ∣ n),
        lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ (2 ^ r * e) = -1)

theorem strongLucas_iff_local_common_stage (n : ℕ) (P Q : ℤ)
    (ho : Odd n) (hQ : Q.natAbs.Coprime n) :
    StrongLucas n (P : ZMod n) (Q : ZMod n) ↔ StrongLucasLocalConditions n P Q hQ := by
  unfold StrongLucas StrongLucasLocalConditions
  simp_rw [lucasU_mod_zero_iff_local_ratio P Q n ho hQ,
    lucasV_mod_zero_iff_local_ratio P Q n hQ]

end BPSW
end

/- Adapted from BPSW.NormOneInvolution in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open QuadraticAlgebra

theorem primePower_isUnit_of_reduction_ne_zero {p E : ℕ}
    (hp : Nat.Prime p) (hE : 0 < E) (x : ZMod (p ^ E))
    (hx : ZMod.castHom (dvd_pow_self p hE.ne') (ZMod p) x ≠ 0) : IsUnit x := by
  letI : NeZero (p ^ E) := ⟨pow_ne_zero E hp.ne_zero⟩
  have hrep : (x.val : ZMod (p ^ E)) = x := ZMod.natCast_zmod_val x
  have hnd : ¬ p ∣ x.val := by
    intro hd
    have hh := congrArg (ZMod.castHom (dvd_pow_self p hE.ne') (ZMod p)) hrep
    rw [map_natCast, (ZMod.natCast_eq_zero_iff x.val p).mpr hd] at hh
    exact hx hh.symm
  rw [← hrep]
  exact (ZMod.isUnit_natCast_iff_not_dvd_pow hp hE).mpr hnd

theorem primePower_sq_eq_one_iff {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) (x : ZMod (p ^ E)) :
    x ^ 2 = 1 ↔ x = 1 ∨ x = -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let f := ZMod.castHom (dvd_pow_self p hE.ne') (ZMod p)
  have htwo : (2 : ZMod p) ≠ 0 :=
    ((ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))).ne_zero
  constructor
  · intro hsq
    have hres : (f x) ^ 2 = 1 := by simpa only [map_pow, map_one] using congrArg f hsq
    have hprod : (x - 1) * (x + 1) = 0 := by
      calc
        (x - 1) * (x + 1) = x ^ 2 - 1 := by ring
        _ = 0 := by rw [hsq, sub_self]
    rcases sq_eq_one_iff.mp hres with hplus | hminus
    · left
      have hu : IsUnit (x + 1) := by
        apply primePower_isUnit_of_reduction_ne_zero hp hE
        change f (x + 1) ≠ 0
        rw [map_add, map_one, hplus]
        simpa only [one_add_one_eq_two] using htwo
      have hz : x - 1 = 0 := by
        apply hu.mul_right_cancel
        rw [zero_mul]
        exact hprod
      exact sub_eq_zero.mp hz
    · right
      have hu : IsUnit (x - 1) := by
        apply primePower_isUnit_of_reduction_ne_zero hp hE
        change f (x - 1) ≠ 0
        rw [map_sub, map_one, hminus]
        have hh : (-1 : ZMod p) - 1 = -(2 : ZMod p) := by ring
        rw [hh]
        exact neg_ne_zero.mpr htwo
      have hz : x + 1 = 0 := by
        apply hu.mul_left_cancel
        rw [mul_zero]
        exact hprod
      exact eq_neg_iff_add_eq_zero.mpr hz
  · rintro (rfl | rfl) <;> simp

theorem quad_eq_scalar_of_norm_one_sq_one {R : Type*} [CommRing R] {a b : R}
    (h2 : IsUnit (2 : R)) (y : QuadraticAlgebra R a b)
    (hnorm : y.norm = 1) (hsq : y ^ 2 = 1) :
    y = algebraMap R _ y.re := by
  have hy : IsUnit y := QuadraticAlgebra.isUnit_iff_norm_isUnit.mpr
    (by rw [hnorm]; exact isUnit_one)
  have hstar : y * star y = 1 := by
    rw [← algebraMap_norm_eq_mul_star, hnorm, map_one]
  have heq : y = star y := by
    apply hy.mul_left_cancel
    rw [← pow_two, hsq, hstar]
  have hi : y.im = 0 := quad_im_zero_of_eq_star h2 y heq
  ext <;> simp [hi]

theorem primePower_norm_one_sq_eq_one {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    {a b : ZMod (p ^ E)} (y : QuadraticAlgebra (ZMod (p ^ E)) a b)
    (hnorm : y.norm = 1) (hsq : y ^ 2 = 1) : y = 1 ∨ y = -1 := by
  have h2 : IsUnit (2 : ZMod (p ^ E)) :=
    (ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr
      ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right E)
  have hy := quad_eq_scalar_of_norm_one_sq_one h2 y hnorm hsq
  have hre : y.re ^ 2 = 1 := by
    apply QuadraticAlgebra.algebraMap_injective (a := a) (b := b)
    rw [map_pow, map_one, ← hy]
    exact hsq
  rcases (primePower_sq_eq_one_iff hp hp2 hE y.re).mp hre with hplus | hminus
  · left
    rw [hy, hplus, map_one]
  · right
    rw [hy, hminus, map_neg, map_one]

theorem lucasRatio_norm {R : Type*} [CommRing R] (P Q : R) (hQ : IsUnit Q) :
    QuadraticAlgebra.norm (lucasRatio P Q hQ : QuadraticAlgebra R (-Q) P) = 1 := by
  let A := QuadraticAlgebra R (-Q) P
  have hmul : (lucasRatio P Q hQ : A) * star (omega : A) = omega := by
    have hh := congrArg (fun u : Aˣ => (u : A))
      (div_mul_cancel (lucasOmegaUnit P Q hQ) (lucasStarOmegaUnit P Q hQ))
    simpa only [lucasRatio, Units.val_mul, coe_lucasOmegaUnit, coe_lucasStarOmegaUnit] using hh
  have hw : QuadraticAlgebra.norm (omega : A) = Q := by
    simp [QuadraticAlgebra.norm_def, omega]
  apply hQ.mul_right_cancel
  rw [one_mul]
  calc
    QuadraticAlgebra.norm (lucasRatio P Q hQ : A) * Q =
        QuadraticAlgebra.norm ((lucasRatio P Q hQ : A) * star (omega : A)) := by
      rw [map_mul, QuadraticAlgebra.norm_star, hw]
    _ = Q := by rw [hmul, hw]

end BPSW
end

/- Adapted from BPSW.PrimePowerStrong in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open QuadraticAlgebra

theorem power_implies_strong_of_square_dichotomy {G : Type*} [Monoid G]
    (g ε : G)
    (hdich : ∀ k : ℕ, (g ^ k) ^ 2 = 1 → g ^ k = 1 ∨ g ^ k = ε)
    (s d : ℕ) (h : g ^ (2 ^ s * d) = 1) :
    g ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ g ^ (2 ^ r * d) = ε := by
  induction s with
  | zero => exact Or.inl (by simpa only [pow_zero, one_mul] using h)
  | succ s ih =>
      have hsq : (g ^ (2 ^ s * d)) ^ 2 = 1 := by
        rw [← pow_mul, show 2 ^ s * d * 2 = 2 ^ (s + 1) * d by
          rw [pow_succ]; ring]
        exact h
      rcases hdich _ hsq with hprev | heps
      · rcases ih hprev with hbase | ⟨r, hrs, hr⟩
        · exact Or.inl hbase
        · exact Or.inr ⟨r, by omega, hr⟩
      · exact Or.inr ⟨s, by omega, heps⟩

theorem primePower_power_implies_strong {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    (x : ZMod (p ^ E)) (s d : ℕ) (h : x ^ (2 ^ s * d) = 1) :
    x ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ x ^ (2 ^ r * d) = -1 :=
  power_implies_strong_of_square_dichotomy x (-1)
    (fun k hk => (primePower_sq_eq_one_iff hp hp2 hE (x ^ k)).mp hk) s d h

theorem primePower_norm_one_power_implies_strong {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    {a b : ZMod (p ^ E)} (y : QuadraticAlgebra (ZMod (p ^ E)) a b)
    (hnorm : y.norm = 1) (s d : ℕ) (h : y ^ (2 ^ s * d) = 1) :
    y ^ d = 1 ∨ ∃ r : ℕ, r < s ∧ y ^ (2 ^ r * d) = -1 := by
  apply power_implies_strong_of_square_dichotomy y (-1) _ s d h
  intro k hk
  apply primePower_norm_one_sq_eq_one hp hp2 hE (y ^ k) _ hk
  rw [map_pow, hnorm, one_pow]

theorem primePower_strongMR2_iff_fermat2 {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    StrongMR2 (p ^ E) ↔ Fermat2 (p ^ E) := by
  constructor
  · exact strongMR2_implies_fermat2
  · intro hF
    have hn : 1 < p ^ E := one_lt_pow₀ hp.one_lt hE.ne'
    obtain ⟨s, d, hd, hnd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p ^ E - 1 ≠ 0)
    refine ⟨s, d, hnd, hd, ?_⟩
    apply primePower_power_implies_strong hp hp2 hE (2 : ZMod (p ^ E)) s d
    change (2 : ZMod (p ^ E)) ^ (p ^ E - 1) = 1 at hF
    rwa [hnd] at hF

theorem primePower_strongLucas_iff_ordinaryLucas {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    (P Q : ZMod (p ^ E)) (hQ : IsUnit Q) :
    StrongLucas (p ^ E) P Q ↔ OrdinaryLucas (p ^ E) P Q := by
  constructor
  · exact strongLucas_implies_ordinaryLucas
  · intro hL
    let A := QuadraticAlgebra (ZMod (p ^ E)) (-Q) P
    let g : Aˣ := lucasRatio P Q hQ
    have h2 : IsUnit (2 : ZMod (p ^ E)) :=
      (ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr
        ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right E)
    have hgnorm : QuadraticAlgebra.norm (g : A) = 1 := lucasRatio_norm P Q hQ
    obtain ⟨t, e, he, hne⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : p ^ E + 1 ≠ 0)
    have hgpow : g ^ (2 ^ t * e) = 1 := by
      rw [← hne]
      exact (lucasU_eq_zero_iff_ratio_pow_eq_one P Q h2 hQ _).mp hL
    have hvpow : (g : A) ^ (2 ^ t * e) = 1 := by
      have hh := congrArg (fun u : Aˣ => (u : A)) hgpow
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hh
    have hstrong := primePower_norm_one_power_implies_strong hp hp2 hE (g : A)
      hgnorm t e hvpow
    apply (strongLucas_iff_ratio_strong P Q h2 hQ).mpr
    refine ⟨t, e, hne, he, ?_⟩
    rcases hstrong with hbase | ⟨r, hrt, hr⟩
    · left
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using hbase
    · right
      refine ⟨r, hrt, ?_⟩
      apply Units.ext
      simpa only [Units.val_pow_eq_pow_val, Units.coe_neg_one] using hr

theorem primePower_acceptsSS_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    AcceptsSS (p ^ E) ↔ AcceptsWW (p ^ E) := by
  constructor
  · exact acceptsSS_implies_WW
  · rintro (htwo | ⟨k, hg, hF, hL⟩)
    · exact Or.inl htwo
    · refine Or.inr ⟨k, hg, (primePower_strongMR2_iff_fermat2 hp hp2 hE).mpr hF, ?_⟩
      exact (primePower_strongLucas_iff_ordinaryLucas hp hp2 hE 1 (selfridgeQ k)
        (intCast_isUnit_of_coprime (selfridgeQ k) (p ^ E) hg.2.2.2.2)).mpr hL

theorem primePower_acceptsSW_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    AcceptsSW (p ^ E) ↔ AcceptsWW (p ^ E) :=
  ⟨acceptsSW_implies_WW,
    fun h => acceptsSS_implies_SW ((primePower_acceptsSS_iff_WW hp hp2 hE).mpr h)⟩

theorem primePower_acceptsWS_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    AcceptsWS (p ^ E) ↔ AcceptsWW (p ^ E) :=
  ⟨acceptsWS_implies_WW,
    fun h => acceptsSS_implies_WS ((primePower_acceptsSS_iff_WW hp hp2 hE).mpr h)⟩

theorem primePower_bpswSS_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    bpswSS (p ^ E) = true ↔ bpswWW (p ^ E) = true := by
  rw [bpswSS_spec, bpswWW_spec, primePower_acceptsSS_iff_WW hp hp2 hE]

theorem primePower_bpswSW_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    bpswSW (p ^ E) = true ↔ bpswWW (p ^ E) = true := by
  rw [bpswSW_spec, bpswWW_spec, primePower_acceptsSW_iff_WW hp hp2 hE]

theorem primePower_bpswWS_iff_WW {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E) :
    bpswWS (p ^ E) = true ↔ bpswWW (p ^ E) = true := by
  rw [bpswWS_spec, bpswWW_spec, primePower_acceptsWS_iff_WW hp hp2 hE]

end BPSW
end

/- Adapted from BPSW.TwoAdicSynchronization in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

theorem power_eq_involution_iff_orderOf {G : Type*} [Monoid G]
    (g ε : G) (hε : ε ≠ 1) (hεsq : ε ^ 2 = 1)
    (hdich : ∀ k : ℕ, (g ^ k) ^ 2 = 1 → g ^ k = 1 ∨ g ^ k = ε)
    (r : ℕ) : g ^ (2 ^ r) = ε ↔ orderOf g = 2 ^ (r + 1) := by
  constructor
  · intro h
    apply orderOf_eq_prime_pow (p := 2)
    · rwa [h]
    · rw [pow_succ, pow_mul, h, hεsq]
  · intro h
    have hsq : (g ^ (2 ^ r)) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_succ, ← h, pow_orderOf_eq_one]
    rcases hdich (2 ^ r) hsq with hone | hneg
    · have hdiv := orderOf_dvd_of_pow_eq_one hone
      rw [h] at hdiv
      have hle : 2 ^ (r + 1) ≤ 2 ^ r := Nat.le_of_dvd (by positivity) hdiv
      have hlt : 2 ^ r < 2 ^ (r + 1) := Nat.pow_lt_pow_right (by decide) (by omega)
      omega
    · exact hneg

theorem orderOf_odd_power_twoPart {G : Type*} [Monoid G]
    (g : G) {t d : ℕ} (hd : Odd d) (hpow : g ^ (2 ^ t * d) = 1) :
    orderOf (g ^ d) = 2 ^ ((orderOf g).factorization 2) := by
  have hdpos : 0 < d := Nat.pos_of_ne_zero (fun hz => by simp [hz] at hd)
  have hgd : (g ^ d) ^ (2 ^ t) = 1 := by
    rw [← pow_mul, Nat.mul_comm]
    exact hpow
  obtain ⟨v, _, hv⟩ := (Nat.dvd_prime_pow Nat.prime_two).mp
    (orderOf_dvd_of_pow_eq_one hgd)
  have hgcdodd : ¬ 2 ∣ Nat.gcd (orderOf g) d := by
    intro hh
    exact (Nat.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr
      (hh.trans (Nat.gcd_dvd_right _ _)))
  have hval : (orderOf (g ^ d)).factorization 2 = (orderOf g).factorization 2 := by
    rw [orderOf_pow' g hdpos.ne', Nat.factorization_div (Nat.gcd_dvd_left _ _)]
    simp [Nat.factorization_eq_zero_of_not_dvd hgcdodd]
  rw [hv, Nat.factorization_pow_self Nat.prime_two] at hval
  rw [hv, hval]

theorem primePower_ratio_power_eq_neg_one_iff_order {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    (P Q : ZMod (p ^ E)) (hQ : IsUnit Q) (d r : ℕ) :
    lucasRatio P Q hQ ^ (2 ^ r * d) = -1 ↔
      orderOf (lucasRatio P Q hQ ^ d) = 2 ^ (r + 1) := by
  let A := QuadraticAlgebra (ZMod (p ^ E)) (-Q) P
  let g : Aˣ := lucasRatio P Q hQ
  have hn : 1 < p ^ E := one_lt_pow₀ hp.one_lt hE.ne'
  letI : NeZero (p ^ E) := ⟨by omega⟩
  letI : Fact (1 < p ^ E) := ⟨hn⟩
  have hε : (-1 : Aˣ) ≠ 1 := by
    intro h
    have hs := congrArg (fun u : Aˣ => (u : A).re) h
    change (-(1 : QuadraticAlgebra (ZMod (p ^ E)) (-Q) P)).re =
      (1 : QuadraticAlgebra (ZMod (p ^ E)) (-Q) P).re at hs
    have htwo : (2 : ZMod (p ^ E)) = 0 := by
      have hsign : (-1 : ZMod (p ^ E)) = 1 := by
        simpa only [QuadraticAlgebra.re_neg, QuadraticAlgebra.re_one] using hs
      linear_combination -hsign
    have hu : IsUnit (2 : ZMod (p ^ E)) := (ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr
      ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right E)
    exact hu.ne_zero htwo
  have hdich : ∀ k : ℕ, ((g ^ d) ^ k) ^ 2 = 1 →
      (g ^ d) ^ k = 1 ∨ (g ^ d) ^ k = -1 := by
    intro k hk
    have hsq : (((g ^ d) ^ k : Aˣ) : A) ^ 2 = 1 := by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun u : Aˣ => (u : A)) hk
    have hnorm : QuadraticAlgebra.norm (((g ^ d) ^ k : Aˣ) : A) = 1 := by
      simp only [Units.val_pow_eq_pow_val, map_pow]
      rw [show QuadraticAlgebra.norm (g : A) = 1 from lucasRatio_norm P Q hQ,
        one_pow, one_pow]
    rcases primePower_norm_one_sq_eq_one hp hp2 hE _ hnorm hsq with hpos | hneg
    · exact Or.inl (Units.ext (by simpa only [Units.val_one] using hpos))
    · exact Or.inr (Units.ext (by simpa only [Units.coe_neg_one] using hneg))
  have hsignsq : (-1 : Aˣ) ^ 2 = 1 := by
    apply Units.ext
    change (-1 : QuadraticAlgebra (ZMod (p ^ E)) (-Q) P) ^ 2 = 1
    ring
  have hh := power_eq_involution_iff_orderOf (g ^ d) (-1) hε hsignsq hdich r
  rw [← pow_mul, Nat.mul_comm d (2 ^ r)] at hh
  exact hh

theorem ordinaryLucas_local_twoPart {n p E t d : ℕ}
    (P Q : ℤ) (ho : Odd n) (hQ : Q.natAbs.Coprime n)
    (hL : OrdinaryLucas n (P : ZMod n) (Q : ZMod n))
    (hnd : n + 1 = 2 ^ t * d) (hd : Odd d)
    (hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n) :
    orderOf (lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ d) =
      2 ^ ((lucasRankMod P Q (p ^ E) (hQ.of_dvd_right hdiv)).factorization 2) := by
  apply orderOf_odd_power_twoPart _ hd
  rw [← hnd]
  exact (lucasU_mod_zero_iff_local_ratio P Q n ho hQ (n + 1)).mp hL p E hp hE hdiv

def LucasTwoAdicConditions (n : ℕ) (P Q : ℤ) (hQ : Q.natAbs.Coprime n) : Prop :=
  ∃ v : ℕ, ∀ (p E : ℕ) (_hp : Nat.Prime p) (_hE : 0 < E) (hdiv : p ^ E ∣ n),
    (lucasRankMod P Q (p ^ E) (hQ.of_dvd_right hdiv)).factorization 2 = v

theorem strongLucas_iff_ordinary_and_twoAdic {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (P Q : ℤ) (hQ : Q.natAbs.Coprime n) :
    StrongLucas n (P : ZMod n) (Q : ZMod n) ↔
      OrdinaryLucas n (P : ZMod n) (Q : ZMod n) ∧ LucasTwoAdicConditions n P Q hQ := by
  have hoddprime : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n → p ≠ 2 := by
    intro p E _ hE hdiv hp2
    have hd : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
    rw [hp2] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  constructor
  · intro hS
    have hL := strongLucas_implies_ordinaryLucas hS
    refine ⟨hL, ?_⟩
    obtain ⟨t, d, hnd, hd, hstage⟩ :=
      (strongLucas_iff_local_common_stage n P Q ho hQ).mp hS
    rcases hstage with hbase | ⟨r, _hrt, hneg⟩
    · refine ⟨0, ?_⟩
      intro p E hp hE hdiv
      have hh := ordinaryLucas_local_twoPart P Q ho hQ hL hnd hd hp hE hdiv
      rw [hbase p E hp hE hdiv, orderOf_one] at hh
      apply Nat.pow_right_injective (by decide : 2 ≤ 2)
      simpa using hh.symm
    · refine ⟨r + 1, ?_⟩
      intro p E hp hE hdiv
      have hh := (primePower_ratio_power_eq_neg_one_iff_order hp
        (hoddprime p E hp hE hdiv) hE (P : ZMod (p ^ E)) (Q : ZMod (p ^ E))
        (intCast_isUnit_of_coprime Q (p ^ E) (hQ.of_dvd_right hdiv)) d r).mp
        (hneg p E hp hE hdiv)
      change orderOf (lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ d) = _ at hh
      rw [ordinaryLucas_local_twoPart P Q ho hQ hL hnd hd hp hE hdiv] at hh
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hh
  · rintro ⟨hL, v, hv⟩
    obtain ⟨t, d, hd, hnd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n + 1 ≠ 0)
    apply (strongLucas_iff_local_common_stage n P Q ho hQ).mpr
    refine ⟨t, d, hnd, hd, ?_⟩
    have hord : ∀ (p E : ℕ) (hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n),
        orderOf (lucasRatioMod P Q (p ^ E) (hQ.of_dvd_right hdiv) ^ d) = 2 ^ v := by
      intro p E hp hE hdiv
      rw [ordinaryLucas_local_twoPart P Q ho hQ hL hnd hd hp hE hdiv, hv p E hp hE hdiv]
    cases v with
    | zero =>
        left
        intro p E hp hE hdiv
        apply orderOf_eq_one_iff.mp
        simpa only [pow_zero] using hord p E hp hE hdiv
    | succ r =>
        right
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        have hdiv : p ^ 1 ∣ n := by simpa only [pow_one] using hpn
        have hlocal := (lucasU_mod_zero_iff_local_ratio P Q n ho hQ (n + 1)).mp
          hL p 1 hp (by omega) hdiv
        rw [hnd] at hlocal
        have hpower : (lucasRatioMod P Q (p ^ 1) (hQ.of_dvd_right hdiv) ^ d) ^ (2 ^ t) = 1 := by
          rw [← pow_mul, Nat.mul_comm]
          exact hlocal
        have horderdiv := orderOf_dvd_of_pow_eq_one hpower
        rw [hord p 1 hp (by omega) hdiv] at horderdiv
        have hle : 2 ^ (r + 1) ≤ 2 ^ t := Nat.le_of_dvd (by positivity) horderdiv
        have hrt : r < t := by
          have hst := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
          omega
        refine ⟨r, hrt, ?_⟩
        intro q E hq hE hqdiv
        apply (primePower_ratio_power_eq_neg_one_iff_order hq
          (hoddprime q E hq hE hqdiv) hE (P : ZMod (q ^ E)) (Q : ZMod (q ^ E))
          (intCast_isUnit_of_coprime Q (q ^ E) (hQ.of_dvd_right hqdiv)) d r).mpr
        exact hord q E hq hE hqdiv

theorem intPower_eq_iff_primePower_local (b c : ℤ) (n m : ℕ) :
    (b : ZMod n) ^ m = (c : ZMod n) ↔
      ∀ (p E : ℕ), Nat.Prime p → 0 < E → p ^ E ∣ n →
        (b : ZMod (p ^ E)) ^ m = (c : ZMod (p ^ E)) := by
  constructor
  · intro h p E _hp _hE hdiv
    simpa only [map_pow, map_intCast] using congrArg (ZMod.castHom hdiv (ZMod (p ^ E))) h
  · intro h
    have hz : ((b ^ m - c : ℤ) : ZMod n) = 0 := by
      apply intCast_eq_zero_of_primePower
      intro p E hp hE hdiv
      simpa only [Int.cast_sub, Int.cast_pow, sub_eq_zero] using h p E hp hE hdiv
    simpa only [Int.cast_sub, Int.cast_pow, sub_eq_zero] using hz

theorem primePower_scalar_power_eq_neg_one_iff_order {p E : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (hE : 0 < E)
    (b : ZMod (p ^ E)) (d r : ℕ) :
    b ^ (2 ^ r * d) = -1 ↔ orderOf (b ^ d) = 2 ^ (r + 1) := by
  letI : Fact (1 < p ^ E) := ⟨one_lt_pow₀ hp.one_lt hE.ne'⟩
  have hε : (-1 : ZMod (p ^ E)) ≠ 1 := by
    intro h
    have htwo : (2 : ZMod (p ^ E)) = 0 := by linear_combination -h
    have hu : IsUnit (2 : ZMod (p ^ E)) := (ZMod.isUnit_iff_coprime 2 (p ^ E)).mpr
      ((Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2)).pow_right E)
    exact hu.ne_zero htwo
  have hh := power_eq_involution_iff_orderOf (b ^ d) (-1) hε (by ring)
    (fun k hk => (primePower_sq_eq_one_iff hp hp2 hE ((b ^ d) ^ k)).mp hk) r
  rwa [← pow_mul, Nat.mul_comm d (2 ^ r)] at hh

def BaseTwoAdicConditions (n : ℕ) : Prop :=
  ∃ v : ℕ, ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n →
    (orderOf (2 : ZMod (p ^ E))).factorization 2 = v

theorem strongMR2_iff_fermat2_and_twoAdic {n : ℕ} (hn : 1 < n) (ho : Odd n) :
    StrongMR2 n ↔ Fermat2 n ∧ BaseTwoAdicConditions n := by
  have hone (m : ℕ) : (2 : ZMod n) ^ m = 1 ↔
      ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n → (2 : ZMod (p ^ E)) ^ m = 1 := by
    simpa only [Int.cast_ofNat, Int.cast_one] using intPower_eq_iff_primePower_local 2 1 n m
  have hneg (m : ℕ) : (2 : ZMod n) ^ m = -1 ↔
      ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n → (2 : ZMod (p ^ E)) ^ m = -1 := by
    simpa only [Int.cast_ofNat, Int.cast_neg, Int.cast_one] using intPower_eq_iff_primePower_local 2 (-1) n m
  have hoddprime : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n → p ≠ 2 := by
    intro p E _ hE hdiv hp2
    have hd : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
    rw [hp2] at hd
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hd)
  have hlocal (hF : Fermat2 n) {s d : ℕ} (hnd : n - 1 = 2 ^ s * d) (hd : Odd d)
      {p E : ℕ} (hp : Nat.Prime p) (hE : 0 < E) (hdiv : p ^ E ∣ n) :
      orderOf ((2 : ZMod (p ^ E)) ^ d) =
        2 ^ ((orderOf (2 : ZMod (p ^ E))).factorization 2) := by
    apply orderOf_odd_power_twoPart _ hd
    rw [← hnd]
    exact (hone (n - 1)).mp hF p E hp hE hdiv
  constructor
  · intro hS
    have hF := strongMR2_implies_fermat2 hS
    refine ⟨hF, ?_⟩
    obtain ⟨s, d, hnd, hd, hstage⟩ := hS
    rcases hstage with hbase | ⟨r, _hrs, hr⟩
    · refine ⟨0, ?_⟩
      intro p E hp hE hdiv
      have hh := hlocal hF hnd hd hp hE hdiv
      rw [(hone d).mp hbase p E hp hE hdiv, orderOf_one] at hh
      apply Nat.pow_right_injective (by decide : 2 ≤ 2)
      simpa using hh.symm
    · refine ⟨r + 1, ?_⟩
      intro p E hp hE hdiv
      have hh := (primePower_scalar_power_eq_neg_one_iff_order hp
        (hoddprime p E hp hE hdiv) hE (2 : ZMod (p ^ E)) d r).mp
        ((hneg (2 ^ r * d)).mp hr p E hp hE hdiv)
      rw [hlocal hF hnd hd hp hE hdiv] at hh
      exact Nat.pow_right_injective (by decide : 2 ≤ 2) hh
  · rintro ⟨hF, v, hv⟩
    obtain ⟨s, d, hd, hnd⟩ := Nat.exists_eq_two_pow_mul_odd (by omega : n - 1 ≠ 0)
    refine ⟨s, d, hnd, hd, ?_⟩
    have hord : ∀ p E : ℕ, Nat.Prime p → 0 < E → p ^ E ∣ n →
        orderOf ((2 : ZMod (p ^ E)) ^ d) = 2 ^ v := by
      intro p E hp hE hdiv
      rw [hlocal hF hnd hd hp hE hdiv, hv p E hp hE hdiv]
    cases v with
    | zero =>
        left
        apply (hone d).mpr
        intro p E hp hE hdiv
        apply orderOf_eq_one_iff.mp
        simpa only [pow_zero] using hord p E hp hE hdiv
    | succ r =>
        right
        obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
        have hdiv : p ^ 1 ∣ n := by simpa only [pow_one] using hpn
        have hpow := (hone (n - 1)).mp hF p 1 hp (by omega) hdiv
        rw [hnd] at hpow
        have hpower : ((2 : ZMod (p ^ 1)) ^ d) ^ (2 ^ s) = 1 := by
          rw [← pow_mul, Nat.mul_comm]
          exact hpow
        have horderdiv := orderOf_dvd_of_pow_eq_one hpower
        rw [hord p 1 hp (by omega) hdiv] at horderdiv
        have hle : 2 ^ (r + 1) ≤ 2 ^ s := Nat.le_of_dvd (by positivity) horderdiv
        have hrs : r < s := by
          have hst := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle
          omega
        refine ⟨r, hrs, (hneg (2 ^ r * d)).mpr ?_⟩
        intro q E hq hE hqdiv
        apply (primePower_scalar_power_eq_neg_one_iff_order hq
          (hoddprime q E hq hE hqdiv) hE (2 : ZMod (q ^ E)) d r).mpr
        exact hord q E hq hE hqdiv

def BasePrimeTwoAdicConditions (n : ℕ) : Prop :=
  ∃ v : ℕ, ∀ p : ℕ, Nat.Prime p → p ∣ n →
    (orderOf (2 : ZMod p)).factorization 2 = v

def LucasPrimeTwoAdicConditions (n : ℕ) (P Q : ℤ) (hQ : Q.natAbs.Coprime n) : Prop :=
  ∃ v : ℕ, ∀ (p : ℕ) (_hp : Nat.Prime p) (hdiv : p ∣ n),
    (lucasRankMod P Q p (hQ.of_dvd_right hdiv)).factorization 2 = v

theorem fermat2_order_primePower_eq {n p E : ℕ}
    (hn : 1 < n) (ho : Odd n) (hp : Nat.Prime p) (hE : 0 < E)
    (hdiv : p ^ E ∣ n) (hF : Fermat2 n) :
    orderOf (2 : ZMod (p ^ E)) = orderOf (2 : ZMod p) := by
  have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
  have h2 : Nat.Coprime 2 p := (Nat.coprime_two_left.mpr ho).of_dvd_right hpn
  have hlift := ProofBranch.fermat2_primePower_lift hn hp hE hdiv hF
  simpa only [Int.cast_ofNat] using
    baseOrder_primePower_eq_of_fermat_lift hp 2 h2 hE
      (by simpa only [Int.cast_ofNat] using hlift)

theorem baseTwoAdic_iff_prime_of_fermat2 {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (hF : Fermat2 n) :
    BaseTwoAdicConditions n ↔ BasePrimeTwoAdicConditions n := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    intro p hp hpn
    have hd : p ^ 1 ∣ n := by simpa only [pow_one] using hpn
    have hh := hv p 1 hp (by omega) hd
    have heq := congrArg (fun N : ℕ => (orderOf (2 : ZMod N)).factorization 2) (pow_one p)
    exact heq.symm.trans hh
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    intro p E hp hE hdiv
    rw [fermat2_order_primePower_eq hn ho hp hE hdiv hF]
    exact hv p hp ((dvd_pow_self p hE.ne').trans hdiv)

theorem lucasTwoAdic_iff_prime_of_ordinary {n : ℕ}
    (ho : Odd n) (P Q : ℤ) (hQ : Q.natAbs.Coprime n)
    (hL : OrdinaryLucas n (P : ZMod n) (Q : ZMod n)) :
    LucasTwoAdicConditions n P Q hQ ↔ LucasPrimeTwoAdicConditions n P Q hQ := by
  constructor
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    intro p hp hpn
    have hd : p ^ 1 ∣ n := by simpa only [pow_one] using hpn
    simpa only [pow_one] using hv p 1 hp (by omega) hd
  · rintro ⟨v, hv⟩
    refine ⟨v, ?_⟩
    intro p E hp hE hdiv
    have hpn : p ∣ n := (dvd_pow_self p hE.ne').trans hdiv
    have hp2 : p ≠ 2 := by
      intro hh
      rw [hh] at hpn
      exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hpn)
    have hh := ordinaryLucas_rank_primePower_eq hp hp2 hE hdiv P Q
      (hQ.of_dvd_right hpn) hL
    rw [show lucasRankMod P Q (p ^ E) (hQ.of_dvd_right hdiv) =
      lucasRankMod P Q p (hQ.of_dvd_right hpn) from hh]
    exact hv p hp hpn

theorem strongMR2_iff_fermat2_and_prime_twoAdic {n : ℕ}
    (hn : 1 < n) (ho : Odd n) :
    StrongMR2 n ↔ Fermat2 n ∧ BasePrimeTwoAdicConditions n := by
  rw [strongMR2_iff_fermat2_and_twoAdic hn ho]
  exact and_congr_right fun hF => baseTwoAdic_iff_prime_of_fermat2 hn ho hF

theorem strongLucas_iff_ordinary_and_prime_twoAdic {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (P Q : ℤ) (hQ : Q.natAbs.Coprime n) :
    StrongLucas n (P : ZMod n) (Q : ZMod n) ↔
      OrdinaryLucas n (P : ZMod n) (Q : ZMod n) ∧ LucasPrimeTwoAdicConditions n P Q hQ := by
  rw [strongLucas_iff_ordinary_and_twoAdic hn ho P Q hQ]
  exact and_congr_right fun hL => lucasTwoAdic_iff_prime_of_ordinary ho P Q hQ hL

theorem bpswSS_iff_ordinary_and_prime_twoAdic (n : ℕ) :
    bpswSS n = true ↔ n = 2 ∨ ∃ k : ℕ, ∃ hg : InputGuards n k,
      Fermat2 n ∧ OrdinaryLucas n 1 (selfridgeQ k : ZMod n) ∧
      BasePrimeTwoAdicConditions n ∧
      LucasPrimeTwoAdicConditions n 1 (selfridgeQ k) hg.2.2.2.2 := by
  rw [bpswSS_spec]
  constructor
  · rintro (htwo | ⟨k, hg, hM, hS⟩)
    · exact Or.inl htwo
    · have hbase := (strongMR2_iff_fermat2_and_prime_twoAdic (by have := hg.1; omega)
        hg.2.1).mp hM
      have hlu := (strongLucas_iff_ordinary_and_prime_twoAdic (by have := hg.1; omega)
        hg.2.1 1 (selfridgeQ k) hg.2.2.2.2).mp (by simpa only [Int.cast_one] using hS)
      exact Or.inr ⟨k, hg, hbase.1, by simpa only [Int.cast_one] using hlu.1,
        hbase.2, hlu.2⟩
  · rintro (htwo | ⟨k, hg, hF, hL, hB, hC⟩)
    · exact Or.inl htwo
    · refine Or.inr ⟨k, hg, ?_, ?_⟩
      · exact (strongMR2_iff_fermat2_and_prime_twoAdic (by have := hg.1; omega)
          hg.2.1).mpr ⟨hF, hB⟩
      · have hh := (strongLucas_iff_ordinary_and_prime_twoAdic (by have := hg.1; omega)
          hg.2.1 1 (selfridgeQ k) hg.2.2.2.2).mpr
          ⟨by simpa only [Int.cast_one] using hL, hC⟩
        simpa only [Int.cast_one] using hh

end BPSW
end

/- Adapted from BPSW.LucasHalfPeriod in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open QuadraticAlgebra

theorem prime_omega_frobenius_twice {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) :
    2 * (omega : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) ^ p =
      1 + algebraMap (ZMod p) _ (jacobiSym (1 - 4 * Q) p : ZMod p) *
        (2 * omega - 1) := by
  letI : Fact p.Prime := ⟨hp⟩
  let q : ZMod p := Q
  let A := QuadraticAlgebra (ZMod p) (-q) 1
  let f : ZMod p →+* A := algebraMap (ZMod p) A
  letI : CharP A p := charP_of_injective_algebraMap
    (R := ZMod p) (A := A) QuadraticAlgebra.algebraMap_injective p
  let w : A := omega
  let x : A := 2 * w - 1
  have hw2 : w ^ 2 = w - f q := by
    ext <;> simp [w, f, A, pow_two]
  have hx2 : x ^ 2 = f (1 - 4 * q) := by
    calc
      x ^ 2 = 4 * w ^ 2 - 4 * w + 1 := by dsimp [x]; ring
      _ = f (1 - 4 * q) := by
        rw [hw2]
        simp only [map_sub, map_mul, map_ofNat, map_one]
        ring
  have hEuler : (1 - 4 * q) ^ (p / 2) = (jacobiSym (1 - 4 * Q) p : ZMod p) := by
    have he := legendreSym.eq_pow p (1 - 4 * Q)
    rw [jacobiSym.legendreSym.to_jacobiSym] at he
    simpa [q] using he.symm
  have hpodd : p = 2 * (p / 2) + 1 := by
    have hmod := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hxp : x ^ p = f (jacobiSym (1 - 4 * Q) p : ZMod p) * x := by
    calc
      x ^ p = x ^ (2 * (p / 2) + 1) := by rw [← hpodd]
      _ = (x ^ 2) ^ (p / 2) * x := by rw [pow_add, pow_mul, pow_one]
      _ = (f (1 - 4 * q)) ^ (p / 2) * x := by rw [hx2]
      _ = f ((1 - 4 * q) ^ (p / 2)) * x := by rw [map_pow]
      _ = _ := by rw [hEuler]
  have htwoP : (2 : A) ^ p = 2 := by
    have hh := congrArg f (ZMod.pow_card (2 : ZMod p))
    simpa only [map_pow, map_ofNat] using hh
  change 2 * w ^ p = 1 + f (jacobiSym (1 - 4 * Q) p : ZMod p) * x
  calc
    2 * w ^ p = (2 * w - 1) ^ p + 1 := by
      rw [sub_pow_char, mul_pow, htwoP, one_pow]
      ring
    _ = _ := by rw [show 2 * w - 1 = x from rfl, hxp]; ring

theorem prime_omega_pow_split {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hJ : jacobiSym (1 - 4 * Q) p = 1) :
    (omega : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) ^ (p - 1) = 1 := by
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  have h2 : IsUnit (2 : A) := by
    have hh := ((ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))).map (algebraMap (ZMod p) A)
    simpa only [Nat.cast_ofNat, map_ofNat] using hh
  have hf := prime_omega_frobenius_twice hp hp2 Q
  rw [hJ] at hf
  norm_num at hf
  have hw : (omega : A) ^ p = omega := by
    apply h2.mul_left_cancel
    linear_combination hf
  have hwU := lucasOmega_isUnit (1 : ZMod p) (Q : ZMod p)
    (intCast_isUnit_of_coprime Q p hQ)
  apply hwU.mul_right_cancel
  rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ p from hp.one_lt.le), hw, one_mul]

theorem prime_omega_pow_inert {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    (omega : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) ^ (p + 1) =
      algebraMap (ZMod p) _ (Q : ZMod p) := by
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  have h2 : IsUnit (2 : A) := by
    have hh := ((ZMod.isUnit_iff_coprime 2 p).mpr
      (Nat.coprime_two_left.mpr (hp.odd_of_ne_two hp2))).map (algebraMap (ZMod p) A)
    simpa only [Nat.cast_ofNat, map_ofNat] using hh
  have hf := prime_omega_frobenius_twice hp hp2 Q
  rw [hJ] at hf
  norm_num at hf
  have hw : (omega : A) ^ p = 1 - omega := by
    apply h2.mul_left_cancel
    linear_combination hf
  have hw2 : (omega : A) ^ 2 = omega - algebraMap (ZMod p) A (Q : ZMod p) := by
    ext <;> simp [A, pow_two]
  calc
    (omega : A) ^ (p + 1) = (1 - omega) * omega := by rw [pow_succ, hw]
    _ = omega - omega ^ 2 := by ring
    _ = _ := by rw [hw2]; ring

theorem lucasRatio_pow_mul_scalar {R : Type*} [CommRing R] (P Q : R)
    (hQ : IsUnit Q) (m : ℕ) :
    (lucasRatio P Q hQ ^ m : QuadraticAlgebra R (-Q) P) *
        algebraMap R _ (Q ^ m) = (omega : QuadraticAlgebra R (-Q) P) ^ (2 * m) := by
  let A := QuadraticAlgebra R (-Q) P
  have hmul : (lucasRatio P Q hQ : A) * star (omega : A) = omega := by
    have hh := congrArg (fun u : Aˣ => (u : A))
      (div_mul_cancel (lucasOmegaUnit P Q hQ) (lucasStarOmegaUnit P Q hQ))
    simpa only [lucasRatio, Units.val_mul, coe_lucasOmegaUnit, coe_lucasStarOmegaUnit] using hh
  have hnorm : (omega : A) * star omega = algebraMap R A Q := by
    ext <;> simp [A, omega]
  have hrel : (lucasRatio P Q hQ : A) * algebraMap R A Q = (omega : A) ^ 2 := by
    rw [← hnorm]
    calc
      (lucasRatio P Q hQ : A) * (omega * star omega) =
          omega * ((lucasRatio P Q hQ : A) * star omega) := by ring
      _ = omega ^ 2 := by rw [hmul, pow_two]
  calc
    (lucasRatio P Q hQ ^ m : A) * algebraMap R A (Q ^ m) =
        ((lucasRatio P Q hQ : A) * algebraMap R A Q) ^ m := by
      rw [mul_pow, map_pow]
    _ = ((omega : A) ^ 2) ^ m := by rw [hrel]
    _ = _ := (pow_mul _ _ _).symm

theorem prime_lucasRatio_half_split {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hJ : jacobiSym (1 - 4 * Q) p = 1) :
    (lucasRatio (1 : ZMod p) (Q : ZMod p) (intCast_isUnit_of_coprime Q p hQ) ^
        ((p - 1) / 2) : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) =
      algebraMap (ZMod p) _ (jacobiSym Q p : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  let f : ZMod p →+* A := algebraMap (ZMod p) A
  let m := (p - 1) / 2
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hm : 2 * m = p - 1 := by dsimp [m]; omega
  have hEuler : (Q : ZMod p) ^ m = (jacobiSym Q p : ZMod p) := by
    have he := legendreSym.eq_pow p Q
    rw [jacobiSym.legendreSym.to_jacobiSym] at he
    have heq : m = p / 2 := by dsimp [m]; omega
    simpa only [heq] using he.symm
  have hJQ : Q.gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
  have hsq : (f (jacobiSym Q p : ZMod p)) ^ 2 = 1 := by
    have hh := congrArg (fun z : ℤ => f (z : ZMod p)) (jacobiSym.sq_one hJQ)
    simpa only [Int.cast_pow, Int.cast_one, map_pow, map_one] using hh
  apply ((intCast_isUnit_of_coprime Q p hQ).map f |>.pow m).mul_right_cancel
  change _ * (f (Q : ZMod p)) ^ m = _ * (f (Q : ZMod p)) ^ m
  rw [← map_pow]
  calc
    _ = (omega : A) ^ (2 * m) := lucasRatio_pow_mul_scalar _ _ _ m
    _ = 1 := by rw [hm]; exact prime_omega_pow_split hp hp2 Q hQ hJ
    _ = f (jacobiSym Q p : ZMod p) * f ((Q : ZMod p) ^ m) := by
      rw [hEuler, ← pow_two, hsq]

theorem prime_lucasRatio_half_inert {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    (lucasRatio (1 : ZMod p) (Q : ZMod p) (intCast_isUnit_of_coprime Q p hQ) ^
        ((p + 1) / 2) : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) =
      algebraMap (ZMod p) _ (jacobiSym Q p : ZMod p) := by
  letI : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  let f : ZMod p →+* A := algebraMap (ZMod p) A
  let m := (p + 1) / 2
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hm : 2 * m = p + 1 := by dsimp [m]; omega
  have hEuler : (Q : ZMod p) ^ m = (Q : ZMod p) * (jacobiSym Q p : ZMod p) := by
    have he := legendreSym.eq_pow p Q
    rw [jacobiSym.legendreSym.to_jacobiSym] at he
    have heq : m = p / 2 + 1 := by dsimp [m]; omega
    rw [heq, pow_succ, ← he]
    ring
  have hJQ : Q.gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ
  have hsq : (f (jacobiSym Q p : ZMod p)) ^ 2 = 1 := by
    have hh := congrArg (fun z : ℤ => f (z : ZMod p)) (jacobiSym.sq_one hJQ)
    simpa only [Int.cast_pow, Int.cast_one, map_pow, map_one] using hh
  apply ((intCast_isUnit_of_coprime Q p hQ).map f |>.pow m).mul_right_cancel
  change _ * (f (Q : ZMod p)) ^ m = _ * (f (Q : ZMod p)) ^ m
  rw [← map_pow]
  calc
    _ = (omega : A) ^ (2 * m) := lucasRatio_pow_mul_scalar _ _ _ m
    _ = f (Q : ZMod p) := by rw [hm]; exact prime_omega_pow_inert hp hp2 Q hJ
    _ = f (jacobiSym Q p : ZMod p) * f ((Q : ZMod p) ^ m) := by
      rw [hEuler, map_mul]
      calc
        _ = f (Q : ZMod p) * (f (jacobiSym Q p : ZMod p)) ^ 2 := by rw [hsq, mul_one]
        _ = _ := by ring

theorem prime_lucasRatio_half_period {p : ℕ} (hp : Nat.Prime p) (hp2 : p ≠ 2)
    (Q : ℤ) (hQ : Q.natAbs.Coprime p) (hD : (1 - 4 * Q).natAbs.Coprime p) :
    (lucasRatio (1 : ZMod p) (Q : ZMod p) (intCast_isUnit_of_coprime Q p hQ) ^
        (((p : ℤ) - jacobiSym (1 - 4 * Q) p).toNat / 2) :
          QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1) =
      algebraMap (ZMod p) _ (jacobiSym Q p : ZMod p) := by
  have hDgcd : (1 - 4 * Q).gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hD
  rcases jacobiSym.eq_one_or_neg_one hDgcd with hplus | hminus
  · have hi : ((p : ℤ) - jacobiSym (1 - 4 * Q) p).toNat = p - 1 := by
      rw [hplus]
      omega
    rw [hi]
    exact prime_lucasRatio_half_split hp hp2 Q hQ hplus
  · have hi : ((p : ℤ) - jacobiSym (1 - 4 * Q) p).toNat = p + 1 := by
      rw [hminus]
      omega
    rw [hi]
    exact prime_lucasRatio_half_inert hp hp2 Q hQ hminus

theorem orderOf_even_power_twoPart_zero {G : Type*} [Group G]
    (g : G) {m : ℕ} (hm : 0 < m) (he : 2 ∣ m) (hg : 0 < orderOf g)
    (hs : (orderOf g).factorization 2 = 1) :
    (orderOf (g ^ m)).factorization 2 = 0 := by
  have h2g : 2 ∣ orderOf g := (Nat.prime_two.dvd_iff_one_le_factorization hg.ne').mpr
    (by omega)
  have hgd : 2 ∣ Nat.gcd (orderOf g) m := Nat.dvd_gcd h2g he
  have hgdpos : Nat.gcd (orderOf g) m ≠ 0 := by
    exact (Nat.gcd_pos_of_pos_left m hg).ne'
  have hf : 1 ≤ (Nat.gcd (orderOf g) m).factorization 2 :=
    (Nat.prime_two.dvd_iff_one_le_factorization hgdpos).mp hgd
  rw [orderOf_pow' g hm.ne', Nat.factorization_div (Nat.gcd_dvd_left _ _),
    Finsupp.tsub_apply, hs]
  omega

theorem inert_neg_square_rank_twoPart_ne_one {p : ℕ}
    (hp : Nat.Prime p) (hp2 : p ≠ 2) (Q a : ℤ) (ha : Q = -(a ^ 2))
    (hQ : Q.natAbs.Coprime p) (hJ : jacobiSym (1 - 4 * Q) p = -1) :
    (lucasRankMod 1 Q p hQ).factorization 2 ≠ 1 := by
  letI : Fact p.Prime := ⟨hp⟩
  let A := QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1
  let g : Aˣ := lucasRatio (1 : ZMod p) (Q : ZMod p) (intCast_isUnit_of_coprime Q p hQ)
  let m := (p + 1) / 2
  have hodd := hp.odd_of_ne_two hp2
  have hpodd := hp.eq_two_or_odd.resolve_left hp2
  have haQ : a.natAbs ∣ Q.natAbs := by
    rw [ha, Int.natAbs_neg, Int.natAbs_pow]
    exact dvd_pow_self _ (by decide : 2 ≠ 0)
  have haC : a.gcd p = 1 := by
    simpa only [Int.gcd_eq_natAbs, Int.natAbs_natCast] using hQ.of_dvd_left haQ
  have hQchi : jacobiSym Q p = ZMod.χ₄ p := by
    rw [ha, jacobiSym.neg _ hodd, jacobiSym.sq_one' haC, mul_one]
  have hhalf := prime_lucasRatio_half_inert hp hp2 Q hQ hJ
  have heq : lucasRankMod 1 Q p hQ = orderOf g := by
    unfold lucasRankMod
    rw [Int.cast_one]
    rfl
  have hgpos : 0 < orderOf g := by
    rw [← heq]
    exact lucasRankMod_pos 1 Q p hp.ne_zero hQ
  intro hs
  have hsg : (orderOf g).factorization 2 = 1 := by
    rwa [← heq]
  have htwoG : 2 ∣ orderOf g := (Nat.prime_two.dvd_iff_one_le_factorization hgpos.ne').mpr
    (by omega)
  rcases Nat.odd_mod_four_iff.mp (Nat.odd_iff.mp hodd) with h1 | h3
  · have hχ : jacobiSym Q p = 1 := by rw [hQchi, ZMod.χ₄_nat_one_mod_four h1]
    have hpow : g ^ m = 1 := by
      apply Units.ext
      simpa only [g, m, hχ, Int.cast_one, map_one, Units.val_one,
        Units.val_pow_eq_pow_val] using hhalf
    have hdiv : orderOf g ∣ m := orderOf_dvd_of_pow_eq_one hpow
    have h2m := htwoG.trans hdiv
    dsimp [m] at h2m
    omega
  · have hχ : jacobiSym Q p = -1 := by rw [hQchi, ZMod.χ₄_nat_three_mod_four h3]
    have hpow : g ^ m = -1 := by
      apply Units.ext
      simpa only [g, m, hχ, Int.cast_neg, Int.cast_one, map_neg, map_one,
        Units.coe_neg_one, Units.val_pow_eq_pow_val] using hhalf
    have hneg : (-1 : Aˣ) ≠ 1 := by
      intro hh
      have hre := congrArg (fun u : Aˣ => (u : A).re) hh
      change (-(1 : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1)).re =
        (1 : QuadraticAlgebra (ZMod p) (-(Q : ZMod p)) 1).re at hre
      have htwo : (2 : ZMod p) = 0 := by
        have hh' : (-1 : ZMod p) = 1 := by
          simpa only [re_neg, re_one] using hre
        linear_combination -hh'
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa only [Nat.cast_ofNat] using htwo)
      exact hp2 (Nat.le_antisymm (Nat.le_of_dvd (by decide) hd) hp.two_le)
    have horder : orderOf (g ^ m) = 2 := by
      apply orderOf_eq_prime (p := 2)
      · rw [hpow]
        apply Units.ext
        change (-1 : A) ^ 2 = 1
        ring
      · rw [hpow]
        exact hneg
    have hmpos : 0 < m := by dsimp [m]; have := hp.two_le; omega
    have hme : 2 ∣ m := by dsimp [m]; omega
    have hz := orderOf_even_power_twoPart_zero g hmpos hme hgpos hsg
    rw [horder] at hz
    rw [Nat.prime_two.factorization_self] at hz
    omega

theorem strongLucas_neg_square_prime_rank_twoPart_ne_one {n : ℕ}
    (hn : 1 < n) (ho : Odd n) (Q a : ℤ) (ha : Q = -(a ^ 2))
    (hQ : Q.natAbs.Coprime n) (hJ : jacobiSym (1 - 4 * Q) n = -1)
    (hS : StrongLucas n 1 (Q : ZMod n))
    {p : ℕ} (hp : Nat.Prime p) (hpn : p ∣ n) :
    (lucasRankMod 1 Q p (hQ.of_dvd_right hpn)).factorization 2 ≠ 1 := by
  obtain ⟨v, hv⟩ := ((strongLucas_iff_ordinary_and_prime_twoAdic hn ho 1 Q hQ).mp
    (by simpa only [Int.cast_one] using hS)).2
  obtain ⟨q, hq, hqn, hqJ⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one hJ
  have hq2 : q ≠ 2 := by
    intro heq
    rw [heq] at hqn
    exact (Nat.not_even_iff_odd.mpr ho) (even_iff_two_dvd.mpr hqn)
  have hh := inert_neg_square_rank_twoPart_ne_one hq hq2 Q a ha
    (hQ.of_dvd_right hqn) hqJ
  rw [hv q hq hqn] at hh
  rwa [hv p hp hpn]

theorem guarded_neg_square_prime_rank_twoPart_ne_one {n k p : ℕ}
    (hg : InputGuards n k) (a : ℤ) (ha : selfridgeQ k = -(a ^ 2))
    (hS : StrongLucas n 1 (selfridgeQ k : ZMod n))
    (hp : Nat.Prime p) (hpn : p ∣ n) :
    (lucasRankMod 1 (selfridgeQ k) p
      ((show (selfridgeQ k).natAbs.Coprime n from hg.2.2.2.2).of_dvd_right hpn)).factorization 2 ≠ 1 := by
  apply strongLucas_neg_square_prime_rank_twoPart_ne_one (by have := hg.1; omega)
    hg.2.1 (selfridgeQ k) a ha hg.2.2.2.2 _ hS hp hpn
  rw [selfridge_discriminant]
  exact hg.2.2.2.1.1.1

theorem bpswWS_neg_square_reject_of_prime_rank_twoPart_one {n k p : ℕ}
    (hg : InputGuards n k) (a : ℤ) (ha : selfridgeQ k = -(a ^ 2))
    (hp : Nat.Prime p) (hpn : p ∣ n)
    (hr : (lucasRankMod 1 (selfridgeQ k) p
      ((show (selfridgeQ k).natAbs.Coprime n from hg.2.2.2.2).of_dvd_right hpn)).factorization 2 = 1) :
    bpswWS n = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  rcases (bpswWS_spec n).mp hh with hn2 | ⟨j, hj, _hF, hS⟩
  · have := hg.1
    omega
  · have heq := selected_unique hj.2.2.2.1 hg.2.2.2.1
    subst j
    exact guarded_neg_square_prime_rank_twoPart_ne_one hg a ha hS hp hpn hr

theorem bpswSS_neg_square_reject_of_prime_rank_twoPart_one {n k p : ℕ}
    (hg : InputGuards n k) (a : ℤ) (ha : selfridgeQ k = -(a ^ 2))
    (hp : Nat.Prime p) (hpn : p ∣ n)
    (hr : (lucasRankMod 1 (selfridgeQ k) p
      ((show (selfridgeQ k).natAbs.Coprime n from hg.2.2.2.2).of_dvd_right hpn)).factorization 2 = 1) :
    bpswSS n = false := by
  apply Bool.eq_false_iff.mpr
  intro hh
  have hw := (bpswWS_spec n).mpr (acceptsSS_implies_WS ((bpswSS_spec n).mp hh))
  rw [bpswWS_neg_square_reject_of_prime_rank_twoPart_one hg a ha hp hpn hr] at hw
  contradiction

end BPSW
end

/- Adapted from BPSW.FibonacciQuotientRank in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.FibonacciQuotientRank

theorem cast_fib_eq_lucasU (N k : ℕ) :
    (Nat.fib k : ZMod N) = lucasU 1 (-1) k := by
  induction k using Nat.twoStepInduction with
  | zero => simp
  | one => simp
  | more m ih ih' =>
      rw [Nat.fib_add_two, Nat.cast_add, ih, ih', lucasU_step]
      ring

private theorem divisor_le_half_of_ne {m g : ℕ} (hm : 0 < m)
    (hd : g ∣ m) (hne : g ≠ m) : g ≤ m / 2 := by
  obtain ⟨k, hk⟩ := hd
  have hk2 : 2 ≤ k := by
    by_contra hb
    rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
    · simp at hk
      omega
    · simp at hk
      exact hne hk.symm
  have hTwo : g * 2 ≤ m := by
    rw [hk]
    exact Nat.mul_le_mul_left g hk2
  omega

theorem fib_quotient_index_dvd {N u t s : ℕ} (hu : 5 ≤ u) (ht : 0 < t)
    (hProduct : N * Nat.fib t = Nat.fib (u * t)) (hDvd : N ∣ Nat.fib s) :
    u * t ∣ s := by
  let m := u * t
  let g := m.gcd s
  have hmt : 5 * t ≤ m := Nat.mul_le_mul_right t hu
  have hm : 0 < m := by omega
  have hg : 0 < g := Nat.gcd_pos_of_pos_left s hm
  have hgDvd : g ∣ m := Nat.gcd_dvd_left _ _
  have hGcdFib : N ∣ Nat.fib g := by
    dsimp [g]
    rw [Nat.fib_gcd]
    exact Nat.dvd_gcd ⟨Nat.fib t, hProduct.symm⟩ hDvd
  by_contra hb
  have hgNe : g ≠ m := by
    intro he
    have h := Nat.gcd_dvd_right m s
    change g ∣ s at h
    rw [he] at h
    exact hb h
  have hHalf := divisor_le_half_of_ne hm hgDvd hgNe
  have hNle : N ≤ Nat.fib (m / 2) :=
    (Nat.le_of_dvd (Nat.fib_pos.mpr hg) hGcdFib).trans (Nat.fib_mono hHalf)
  have hPositive : 0 < Nat.fib (t + 1) * Nat.fib (m / 2 + 1) :=
    Nat.mul_pos (Nat.fib_pos.mpr (by omega)) (Nat.fib_pos.mpr (by omega))
  have hStrict : Nat.fib t * Nat.fib (m / 2) < Nat.fib m := by
    apply lt_of_lt_of_le _ (Nat.fib_mono (show t + m / 2 + 1 ≤ m by omega))
    rw [Nat.fib_add]
    omega
  have hWeak := Nat.mul_le_mul_left (Nat.fib t) hNle
  rw [mul_comm (Nat.fib t) N, hProduct] at hWeak
  exact hStrict.not_ge hWeak

theorem fib_quotient_dvd_iff_index_multiple {N u t s : ℕ} (hu : 5 ≤ u) (ht : 0 < t)
    (hProduct : N * Nat.fib t = Nat.fib (u * t)) :
    N ∣ Nat.fib s ↔ u * t ∣ s := by
  refine ⟨fib_quotient_index_dvd hu ht hProduct, ?_⟩
  intro hs
  exact (show N ∣ Nat.fib (u * t) from ⟨Nat.fib t, hProduct.symm⟩).trans
    (Nat.fib_dvd (u * t) s hs)

theorem fib_quotient_ne_two {N u t : ℕ} (hu : 5 ≤ u) (ht : 0 < t)
    (hProduct : N * Nat.fib t = Nat.fib (u * t)) : N ≠ 2 := by
  intro hN
  have hDvd : N ∣ Nat.fib 3 := hN ▸ (by decide : 2 ∣ Nat.fib 3)
  have hIndex := fib_quotient_index_dvd hu ht hProduct hDvd
  have hLower := Nat.mul_le_mul_right t hu
  have hUpper := Nat.le_of_dvd (by decide) hIndex
  omega

theorem fib_quotient_index_dvd_succ_of_ordinary_lucas {N u t : ℕ}
    (hu : 5 ≤ u) (ht : 0 < t) (hProduct : N * Nat.fib t = Nat.fib (u * t))
    (hL : OrdinaryLucas N 1 (-1)) : u * t ∣ N + 1 := by
  apply fib_quotient_index_dvd hu ht hProduct
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  rw [cast_fib_eq_lucasU]
  exact hL

theorem fib_quotient_index_dvd_succ_of_original_WW_first_five {N u t : ℕ}
    (hu : 5 ≤ u) (ht : 0 < t) (hProduct : N * Nat.fib t = Nat.fib (u * t))
    (hk : Selected N 0) (hWW : bpswWW N = true) : u * t ∣ N + 1 := by
  rcases (bpswWW_spec N).mp hWW with ht2 | ⟨k, hg, _, hL⟩
  · exact (fib_quotient_ne_two hu ht hProduct ht2).elim
  have he := selected_unique hg.2.2.2.1 hk
  subst k
  apply fib_quotient_index_dvd_succ_of_ordinary_lucas hu ht hProduct
  simpa only [show selfridgeQ 0 = -1 by decide, Int.cast_neg, Int.cast_one] using hL

end BPSW.FibonacciQuotientRank
end

/- Adapted from BPSW.LucasPellSquareRoot in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW

open QuadraticAlgebra

section Ring

variable {R : Type*} [CommRing R]

set_option maxHeartbeats 3000000 in
theorem lucas_pell_identity (P Q : R) (k : ℕ) :
    lucasV P Q k ^ 2 - (P ^ 2 - 4 * Q) * lucasU P Q k ^ 2 = 4 * Q ^ k := by
  let z : QuadraticAlgebra R (-Q) P := omega ^ k
  have hz : z.norm = Q ^ k := by
    change norm ((omega : QuadraticAlgebra R (-Q) P) ^ k) = Q ^ k
    rw [map_pow]
    congr 1
    simp [norm_def]
  rw [lucasV_eq_trace_omega_pow, lucasU_eq_im_omega_pow]
  change (2 * z.re + P * z.im) ^ 2 - (P ^ 2 - 4 * Q) * z.im ^ 2 = 4 * Q ^ k
  calc
    (2 * z.re + P * z.im) ^ 2 - (P ^ 2 - 4 * Q) * z.im ^ 2 = 4 * z.norm := by
      rw [norm_def]
      ring
    _ = 4 * Q ^ k := by rw [hz]

set_option maxHeartbeats 3000000 in
theorem lucasV_zero_units (P Q : R) (h2 : IsUnit (2 : R)) (hQ : IsUnit Q)
    (k : ℕ) (hV : lucasV P Q k = 0) :
    IsUnit (lucasU P Q k) ∧ IsUnit (P ^ 2 - 4 * Q) := by
  have hprod : (P ^ 2 - 4 * Q) * lucasU P Q k ^ 2 = -(4 * Q ^ k) := by
    have hh := lucas_pell_identity P Q k
    rw [hV] at hh
    linear_combination -hh
  have hfour : IsUnit (4 : R) := by
    convert h2.pow 2 using 1
    ring
  have hu : IsUnit ((P ^ 2 - 4 * Q) * lucasU P Q k ^ 2) := by
    rw [hprod]
    exact (hfour.mul (hQ.pow k)).neg
  have hUsq : IsUnit (lucasU P Q k ^ 2) := isUnit_of_mul_isUnit_right hu
  have hU : IsUnit (lucasU P Q k) := by
    rw [pow_two] at hUsq
    exact isUnit_of_mul_isUnit_left hUsq
  exact ⟨hU, isUnit_of_mul_isUnit_left hu⟩

set_option maxHeartbeats 3000000 in
theorem lucas_pell_root_of_even_V_zero (P Q : R) (t : ℕ) (a : R)
    (hV : lucasV P Q (2 * t) = 0) (ha : lucasU P Q (2 * t) * a = 1) :
    (2 * Q ^ t * a) ^ 2 = -(P ^ 2 - 4 * Q) := by
  have hh := lucas_pell_identity P Q (2 * t)
  have hpow : Q ^ (2 * t) = (Q ^ t) ^ 2 := by rw [Nat.mul_comm 2, pow_mul]
  rw [hV, hpow] at hh
  linear_combination -a ^ 2 * hh - (P ^ 2 - 4 * Q) * (lucasU P Q (2 * t) * a + 1) * ha

end Ring

set_option maxHeartbeats 3000000 in
theorem strongLucas_mersenne_even_V_stage {n m : ℕ} (hn : 1 < n)
    (hshape : n + 1 = 2 ^ m) (Q : ZMod n) (hS : StrongLucas n 1 Q) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ lucasV 1 Q (2 ^ r) = 0 := by
  letI : Fact (1 < n) := ⟨hn⟩
  obtain ⟨t, e, hdec, he, hbranch⟩ := hS
  have hediv : e ∣ 2 ^ m := by
    rw [← hshape, hdec]
    exact dvd_mul_left e (2 ^ t)
  have heone : e = 1 := Nat.eq_one_of_dvd_coprimes
    ((Nat.coprime_two_right.mpr he).pow_right m) (dvd_refl e) hediv
  subst e
  simp only [mul_one] at hdec hbranch
  have htm : t = m := Nat.pow_right_injective (by decide : 2 ≤ 2) (hdec.symm.trans hshape)
  subst t
  rcases hbranch with hU | ⟨r, hr, hV⟩
  · simp only [lucasU_one] at hU
    exact False.elim (one_ne_zero hU)
  · refine ⟨r, ?_, hr, hV⟩
    by_contra hbad
    have hr0 : r = 0 := by omega
    simp only [hr0, pow_zero, lucasV_one] at hV
    exact one_ne_zero hV

set_option maxHeartbeats 3000000 in
theorem strongLucas_mersenne_pell_root_formula {n m : ℕ}
    (hn : 1 < n) (ho : Odd n) (hshape : n + 1 = 2 ^ m)
    (Q : ZMod n) (hQ : IsUnit Q) (hS : StrongLucas n 1 Q) :
    ∃ r : ℕ, 1 ≤ r ∧ r < m ∧ lucasV 1 Q (2 ^ r) = 0 ∧
      IsUnit (lucasU 1 Q (2 ^ r)) ∧
      (2 * Q ^ (2 ^ (r - 1)) * (lucasU 1 Q (2 ^ r))⁻¹) ^ 2 = -(1 - 4 * Q) := by
  obtain ⟨r, hr1, hrm, hV⟩ := strongLucas_mersenne_even_V_stage hn hshape Q hS
  have h2 : IsUnit (2 : ZMod n) :=
    (ZMod.isUnit_iff_coprime 2 n).mpr (Nat.coprime_two_left.mpr ho)
  have hU := (lucasV_zero_units 1 Q h2 hQ (2 ^ r) hV).1
  have hi : 2 * (2 ^ (r - 1)) = 2 ^ r := by
    rw [← pow_succ', Nat.sub_add_cancel hr1]
  refine ⟨r, hr1, hrm, hV, hU, ?_⟩
  have hh := lucas_pell_root_of_even_V_zero 1 Q (2 ^ (r - 1))
    (lucasU 1 Q (2 ^ r))⁻¹ (by simpa only [hi] using hV)
    (by simpa only [hi] using ZMod.mul_inv_of_unit (lucasU 1 Q (2 ^ r)) hU)
  simpa only [one_pow] using hh

set_option maxHeartbeats 3000000 in
theorem strongLucas_mersenne_neg_discriminant_isSquare {n m : ℕ}
    (hn : 1 < n) (ho : Odd n) (hshape : n + 1 = 2 ^ m)
    (Q : ZMod n) (hQ : IsUnit Q) (hS : StrongLucas n 1 Q) :
    IsSquare (-(1 - 4 * Q)) := by
  obtain ⟨r, _hr1, _hrm, _hV, _hU, hroot⟩ :=
    strongLucas_mersenne_pell_root_formula hn ho hshape Q hQ hS
  exact ⟨2 * Q ^ (2 ^ (r - 1)) * (lucasU 1 Q (2 ^ r))⁻¹, by rw [← pow_two, hroot]⟩

end BPSW
end

/- Adapted from BPSW.InertPrimeResidual in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
namespace BPSW.InertPrimeResidual

open FibonacciQuotientRank (cast_fib_eq_lucasU)

set_option maxHeartbeats 1500000 in
private theorem half_successor {n : ℕ} (h4 : n % 4 = 1) :
    n + 1 = 2 * ((n + 1) / 2) := by omega

set_option maxHeartbeats 1500000 in
private theorem odd_half_successor {n : ℕ} (h4 : n % 4 = 1) :
    Odd ((n + 1) / 2) := Nat.odd_iff.mpr (by omega)

set_option maxHeartbeats 1500000 in
private theorem odd_of_mod_four {n : ℕ} (h4 : n % 4 = 1) : Odd n :=
  Nat.odd_iff.mpr (by omega)

set_option maxHeartbeats 1500000 in
theorem inert_prime_no_odd_lucasV {p e : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hChar : jacobiSym 5 p = -1) (he : Odd e) : lucasV (1 : ZMod p) (-1) e ≠ 0 := by
  letI : Fact p.Prime := ⟨hp⟩
  have h4 : (4 : ZMod p) ≠ 0 := by
    intro hz
    have hLe := Nat.le_of_dvd (by decide : 0 < 4) ((ZMod.natCast_eq_zero_iff 4 p).mp hz)
    have hMin := hp.two_le
    omega
  intro hV
  let u := lucasU (1 : ZMod p) (-1) e
  have hPell := lucas_pell_identity (1 : ZMod p) (-1) e
  rw [hV, he.neg_one_pow] at hPell
  have hU : (5 : ZMod p) * u ^ 2 = 4 := by
    dsimp [u]
    linear_combination -hPell
  have hu0 : u ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), mul_zero] at hU
    exact h4 hU.symm
  have hLeg : legendreSym p 5 = -1 := (jacobiSym.legendreSym.to_jacobiSym p 5).trans hChar
  apply (legendreSym.eq_neg_one_iff p).mp hLeg
  apply (isSquare_iff_exists_sq _).mpr
  refine ⟨(2 : ZMod p) / u, ?_⟩
  rw [div_pow, show (2 : ZMod p) ^ 2 = 4 by ring]
  apply (eq_div_iff (pow_ne_zero _ hu0)).mpr
  simpa only [Int.cast_ofNat] using hU

set_option maxHeartbeats 1500000 in
theorem inert_prime_fibonacci_half_successor {p : ℕ} (hp : p.Prime) (hp4 : p % 4 = 1)
    (hChar : jacobiSym 5 p = -1) : p ∣ Nat.fib ((p + 1) / 2) := by
  letI : Fact p.Prime := ⟨hp⟩
  have hJ : jacobiSym (1 - 4 * (-1)) p = -1 := by
    norm_num
    exact hChar
  have hOrd := prime_ordinaryLucas_of_jacobi hp (by omega : p ≠ 2) (-1) hJ
  unfold OrdinaryLucas at hOrd
  rw [Int.cast_neg, Int.cast_one, half_successor hp4, lucasU_double] at hOrd
  have hV := inert_prime_no_odd_lucasV hp hp4 hChar (odd_half_successor hp4)
  have hU := (mul_eq_zero.mp hOrd).resolve_right hV
  rw [← cast_fib_eq_lucasU, ZMod.natCast_eq_zero_iff] at hU
  exact hU

set_option maxHeartbeats 1500000 in
private theorem strong_five_iff_half_U {N p : ℕ} (hN4 : N % 4 = 1)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hChar : jacobiSym 5 p = -1) (hpN : p ∣ N) :
    StrongLucas N 1 (-1) ↔ lucasU (1 : ZMod N) (-1) ((N + 1) / 2) = 0 := by
  constructor
  · rintro ⟨t, e, hNe, he, hU | ⟨r, hr, hV⟩⟩
    all_goals
      have ht0 : t ≠ 0 := by
        intro h
        rw [h, pow_zero, one_mul] at hNe
        have hOdd := Nat.odd_iff.mp he
        omega
      have ht2 : t < 2 := by
        by_contra hb
        have hd : (4 : ℕ) ∣ N + 1 := by
          rw [hNe]
          exact (pow_dvd_pow 2 (show 2 ≤ t by omega)).trans (dvd_mul_right _ _)
        obtain ⟨w, hw⟩ := hd
        omega
      have ht : t = 1 := by omega
      subst t
      rw [pow_one] at hNe
      have heHalf : e = (N + 1) / 2 := by omega
      subst e
    · exact hU
    · have hR : r = 0 := by omega
      subst r
      rw [pow_zero, one_mul] at hV
      have hpV : lucasV (1 : ZMod p) (-1) ((N + 1) / 2) = 0 := by
        simpa only [map_lucasV, map_one, map_neg, map_zero] using
          congrArg (ZMod.castHom hpN (ZMod p)) hV
      exact (inert_prime_no_odd_lucasV hp hp4 hChar he hpV).elim
  · intro hU
    exact ⟨1, (N + 1) / 2, by simpa only [pow_one] using half_successor hN4,
      odd_half_successor hN4, Or.inl hU⟩

set_option maxHeartbeats 1500000 in
private theorem guarded_iff_first_five {N : ℕ} {scalar : ℕ → Prop}
    {lucasPred : (n : ℕ) → ZMod n → ZMod n → Prop}
    (hg : InputGuards N 0) (hScalar : scalar N) :
    GuardedAccepts scalar lucasPred N ↔ lucasPred N 1 (-1) := by
  have hQ : selfridgeQ 0 = -1 := by norm_num [selfridgeQ, selfridgeD]
  constructor
  · rintro (htwo | ⟨k, hk, _, hNative⟩)
    · have hN := hg.1
      omega
    have hk0 := selected_unique hk.2.2.2.1 hg.2.2.2.1
    subst k
    simpa only [hQ, Int.cast_neg, Int.cast_one] using hNative
  · intro hNative
    exact Or.inr ⟨0, hg, hScalar, by simpa only [hQ, Int.cast_neg, Int.cast_one] using hNative⟩

set_option maxHeartbeats 1500000 in
private theorem input_guards_first_five {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N)
    (hChar : jacobiSym 5 N = -1) : InputGuards N 0 := by
  have hGcd : Int.gcd 5 N = 1 := by
    by_contra hb
    have hh := jacobiSym.eq_zero_iff.mpr ⟨show N ≠ 0 by omega, hb⟩
    rw [hChar] at hh
    norm_num at hh
  have hSel : Selected N 0 := by
    refine ⟨⟨?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩, ?_⟩
    · simpa only [show selfridgeD 0 = 5 by decide] using hChar
    · intro j hj
      have hj0 := Nat.eq_zero_of_le_zero hj
      subst j
      have hGcdNat : Nat.gcd 5 N = 1 := by simpa [Int.gcd_eq_natAbs] using hGcd
      simp only [NoProperFactorAt, selfridgeD_natAbs, show 2 * 0 + 5 = 5 by decide, hGcdNat]
      simp
  refine ⟨hN, hOdd, selectedCore_input_ne_square hSel.1, hSel, ?_⟩
  rw [show (selfridgeQ 0).natAbs = 1 by decide, Nat.gcd_one_left]

set_option maxHeartbeats 1500000 in
private theorem residual_divisibility {N p C n : ℕ} (hNC : N = p * C)
    (hCop : p.Coprime C) (hp : p ∣ Nat.fib n) :
    lucasU (1 : ZMod N) (-1) n = 0 ↔ C ∣ Nat.fib n := by
  rw [← cast_fib_eq_lucasU, ZMod.natCast_eq_zero_iff, hNC]
  exact ⟨fun h => (dvd_mul_left C p).trans h, fun h => hCop.mul_dvd_of_dvd_of_dvd hp h⟩

set_option maxHeartbeats 1500000 in
theorem original_bools_iff_inert_prime_residual {N p C : ℕ}
    (hNC : N = p * C) (hp : p.Prime) (hp4 : p % 4 = 1)
    (hChar : jacobiSym 5 p = -1) (hC : 0 < C) (hCop : p.Coprime C)
    (hCPeriod : C ≡ 1 [MOD p + 1]) (hC4 : C ≡ 1 [MOD 4])
    (hC5 : C ≡ 1 [MOD 5]) (hScalar : StrongMR2 N) :
    (bpswWW N = true ↔ C ∣ Nat.fib (N + 1)) ∧
      (bpswSW N = true ↔ C ∣ Nat.fib (N + 1)) ∧
      (bpswWS N = true ↔ C ∣ Nat.fib ((N + 1) / 2)) ∧
      (bpswSS N = true ↔ C ∣ Nat.fib ((N + 1) / 2)) := by
  have hC4' : C % 4 = 1 := hC4
  have hN4 : N % 4 = 1 := by rw [hNC, Nat.mul_mod, hp4, hC4']
  have hpN : p ∣ N := hNC.symm ▸ dvd_mul_right p C
  have hNCong : N + 1 ≡ p + 1 [MOD p + 1] := by
    rw [hNC]
    simpa only [mul_one] using (hCPeriod.mul_left p).add_right 1
  have hDvd : p + 1 ∣ N + 1 := (hNCong.dvd_iff (dvd_refl _)).mpr (dvd_refl _)
  have hIndex : (p + 1) / 2 ∣ (N + 1) / 2 :=
    Nat.div_dvd_div (⟨(p + 1) / 2, half_successor hp4⟩ : 2 ∣ p + 1) hDvd
  have hFibHalf := (inert_prime_fibonacci_half_successor hp hp4 hChar).trans (Nat.fib_dvd _ _ hIndex)
  have hHalfDvd : (N + 1) / 2 ∣ N + 1 :=
    ⟨2, (half_successor hN4).trans (Nat.mul_comm _ _)⟩
  have hFibFull := hFibHalf.trans (Nat.fib_dvd _ _ hHalfDvd)
  have hJacC : jacobiSym 5 C = 1 := by
    have hRec : jacobiSym 5 C = jacobiSym (C : ℤ) 5 :=
      jacobiSym.quadratic_reciprocity_one_mod_four (by decide : (5 : ℕ) % 4 = 1)
        (odd_of_mod_four hC4')
    have hCong : (C : ℤ) % 5 = (1 : ℤ) % 5 := by
      change C % 5 = 1 % 5 at hC5
      exact_mod_cast hC5
    exact hRec.trans ((jacobiSym.mod_left' hCong).trans (by norm_num))
  have hJacN : jacobiSym 5 N = -1 := by
    rw [hNC, jacobiSym.mul_right' 5 hp.ne_zero hC.ne', hChar, hJacC, mul_one]
  have hN3 : 3 ≤ N := calc
    3 ≤ p := by have := hp.two_le; omega
    _ ≤ p * C := Nat.le_mul_of_pos_right _ hC
    _ = N := hNC.symm
  have hg := input_guards_first_five hN3 (odd_of_mod_four hN4) hJacN
  have hOrd : OrdinaryLucas N 1 (-1) ↔ C ∣ Nat.fib (N + 1) :=
    residual_divisibility hNC hCop hFibFull
  have hStrong := (strong_five_iff_half_U hN4 hp hp4 hChar hpN).trans
    (residual_divisibility hNC hCop hFibHalf)
  have hF := strongMR2_implies_fermat2 hScalar
  exact ⟨(bpswWW_spec N).trans ((guarded_iff_first_five (lucasPred := OrdinaryLucas) hg hF).trans hOrd),
    (bpswSW_spec N).trans ((guarded_iff_first_five (lucasPred := OrdinaryLucas) hg hScalar).trans hOrd),
    (bpswWS_spec N).trans ((guarded_iff_first_five (lucasPred := StrongLucas) hg hF).trans hStrong),
    (bpswSS_spec N).trans ((guarded_iff_first_five (lucasPred := StrongLucas) hg hScalar).trans hStrong)⟩

set_option maxHeartbeats 1500000 in
theorem not_correct_of_exists_inert_prime_residual
    (h : ∃ p C : ℕ, p.Prime ∧ p % 4 = 1 ∧ jacobiSym 5 p = -1 ∧ 1 < C ∧
      p.Coprime C ∧ C ≡ 1 [MOD p + 1] ∧ C ≡ 1 [MOD 4] ∧ C ≡ 1 [MOD 5] ∧
      StrongMR2 (p * C) ∧ C ∣ Nat.fib ((p * C + 1) / 2)) :
    ¬ Correct AcceptsWW ∧ ¬ Correct AcceptsSW ∧ ¬ Correct AcceptsWS ∧ ¬ Correct AcceptsSS := by
  obtain ⟨p, C, hp, hp4, hChar, hC, hCop, hPeriod, hC4, hC5, hScalar, hFib⟩ := h
  obtain ⟨_, _, _, hSS⟩ := original_bools_iff_inert_prime_residual rfl hp hp4 hChar
    (zero_lt_one.trans hC) hCop hPeriod hC4 hC5 hScalar
  have hAccept := (bpswSS_spec (p * C)).mp (hSS.mpr hFib)
  have hComposite : ¬ (p * C).Prime := Nat.not_prime_mul hp.ne_one hC.ne'
  exact ⟨fun hc => hComposite ((hc _).mp (acceptsSS_implies_WW hAccept)),
    fun hc => hComposite ((hc _).mp (acceptsSS_implies_SW hAccept)),
    fun hc => hComposite ((hc _).mp (acceptsSS_implies_WS hAccept)),
    fun hc => hComposite ((hc _).mp hAccept)⟩

set_option maxHeartbeats 1500000 in
theorem not_correct_weak_of_exists_inert_prime_residual
    (h : ∃ p C : ℕ, p.Prime ∧ p % 4 = 1 ∧ jacobiSym 5 p = -1 ∧ 1 < C ∧
      p.Coprime C ∧ C ≡ 1 [MOD p + 1] ∧ C ≡ 1 [MOD 4] ∧ C ≡ 1 [MOD 5] ∧
      StrongMR2 (p * C) ∧ C ∣ Nat.fib (p * C + 1)) :
    ¬ Correct AcceptsWW ∧ ¬ Correct AcceptsSW := by
  obtain ⟨p, C, hp, hp4, hChar, hC, hCop, hPeriod, hC4, hC5, hScalar, hFib⟩ := h
  obtain ⟨_, hSW, _, _⟩ := original_bools_iff_inert_prime_residual rfl hp hp4 hChar
    (zero_lt_one.trans hC) hCop hPeriod hC4 hC5 hScalar
  have hAccept := (bpswSW_spec (p * C)).mp (hSW.mpr hFib)
  have hComposite : ¬ (p * C).Prime := Nat.not_prime_mul hp.ne_one hC.ne'
  exact ⟨fun hc => hComposite ((hc _).mp (acceptsSW_implies_WW hAccept)),
    fun hc => hComposite ((hc _).mp hAccept)⟩

end BPSW.InertPrimeResidual
end

/- Adapted from BPSW.InertPrefixResidual in upstream commit abe71f253aeb301fbc12f47b8e624fccdc6270bc. -/
section
open scoped BigOperators

namespace BPSW.InertPrefixResidual

open FibonacciQuotientRank (cast_fib_eq_lucasU)
open InertPrimeResidual (inert_prime_no_odd_lucasV inert_prime_fibonacci_half_successor)

set_option maxHeartbeats 1500000 in
private theorem half_successor {n : ℕ} (h4 : n % 4 = 1) :
    n + 1 = 2 * ((n + 1) / 2) := by omega

set_option maxHeartbeats 1500000 in
private theorem odd_half_successor {n : ℕ} (h4 : n % 4 = 1) :
    Odd ((n + 1) / 2) := Nat.odd_iff.mpr (by omega)

set_option maxHeartbeats 1500000 in
private theorem odd_of_mod_four {n : ℕ} (h4 : n % 4 = 1) : Odd n :=
  Nat.odd_iff.mpr (by omega)

set_option maxHeartbeats 1500000 in
private theorem strong_five_iff_half_U {N p : ℕ} (hN4 : N % 4 = 1)
    (hp : p.Prime) (hp4 : p % 4 = 1) (hChar : jacobiSym 5 p = -1) (hpN : p ∣ N) :
    StrongLucas N 1 (-1) ↔ lucasU (1 : ZMod N) (-1) ((N + 1) / 2) = 0 := by
  constructor
  · rintro ⟨t, e, hNe, he, hU | ⟨r, hr, hV⟩⟩
    all_goals
      have ht0 : t ≠ 0 := by
        intro h
        rw [h, pow_zero, one_mul] at hNe
        have hOdd := Nat.odd_iff.mp he
        omega
      have ht2 : t < 2 := by
        by_contra hb
        have hd : (4 : ℕ) ∣ N + 1 := by
          rw [hNe]
          exact (pow_dvd_pow 2 (show 2 ≤ t by omega)).trans (dvd_mul_right _ _)
        obtain ⟨w, hw⟩ := hd
        omega
      have ht : t = 1 := by omega
      subst t
      rw [pow_one] at hNe
      have heHalf : e = (N + 1) / 2 := by omega
      subst e
    · exact hU
    · have hR : r = 0 := by omega
      subst r
      rw [pow_zero, one_mul] at hV
      have hpV : lucasV (1 : ZMod p) (-1) ((N + 1) / 2) = 0 := by
        simpa only [map_lucasV, map_one, map_neg, map_zero] using
          congrArg (ZMod.castHom hpN (ZMod p)) hV
      exact (inert_prime_no_odd_lucasV hp hp4 hChar he hpV).elim
  · intro hU
    exact ⟨1, (N + 1) / 2, by simpa only [pow_one] using half_successor hN4,
      odd_half_successor hN4, Or.inl hU⟩

set_option maxHeartbeats 1500000 in
private theorem guarded_iff_first_five {N : ℕ} {scalar : ℕ → Prop}
    {lucasPred : (n : ℕ) → ZMod n → ZMod n → Prop}
    (hg : InputGuards N 0) (hScalar : scalar N) :
    GuardedAccepts scalar lucasPred N ↔ lucasPred N 1 (-1) := by
  have hQ : selfridgeQ 0 = -1 := by norm_num [selfridgeQ, selfridgeD]
  constructor
  · rintro (htwo | ⟨k, hk, _, hNative⟩)
    · have hN := hg.1
      omega
    have hk0 := selected_unique hk.2.2.2.1 hg.2.2.2.1
    subst k
    simpa only [hQ, Int.cast_neg, Int.cast_one] using hNative
  · intro hNative
    exact Or.inr ⟨0, hg, hScalar, by simpa only [hQ, Int.cast_neg, Int.cast_one] using hNative⟩

set_option maxHeartbeats 1500000 in
private theorem input_guards_first_five {N : ℕ} (hN : 3 ≤ N) (hOdd : Odd N)
    (hChar : jacobiSym 5 N = -1) : InputGuards N 0 := by
  have hGcd : Int.gcd 5 N = 1 := by
    by_contra hb
    have hh := jacobiSym.eq_zero_iff.mpr ⟨show N ≠ 0 by omega, hb⟩
    rw [hChar] at hh
    norm_num at hh
  have hSel : Selected N 0 := by
    refine ⟨⟨?_, fun j hj => (Nat.not_lt_zero j hj).elim⟩, ?_⟩
    · simpa only [show selfridgeD 0 = 5 by decide] using hChar
    · intro j hj
      have hj0 := Nat.eq_zero_of_le_zero hj
      subst j
      have hGcdNat : Nat.gcd 5 N = 1 := by simpa [Int.gcd_eq_natAbs] using hGcd
      simp only [NoProperFactorAt, selfridgeD_natAbs, show 2 * 0 + 5 = 5 by decide, hGcdNat]
      simp
  refine ⟨hN, hOdd, selectedCore_input_ne_square hSel.1, hSel, ?_⟩
  rw [show (selfridgeQ 0).natAbs = 1 by decide, Nat.gcd_one_left]

set_option maxHeartbeats 1500000 in
theorem inert_prefix_dvd_fib_half_successor {N : ℕ} {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ jacobiSym 5 p = -1 ∧ p + 1 ∣ N + 1) :
    (∏ p ∈ S, p) ∣ Nat.fib ((N + 1) / 2) := by
  apply Int.natCast_dvd_natCast.mp
  rw [Nat.cast_prod]
  apply Finset.prod_dvd_of_coprime
  · intro p hp q hq hNe
    exact Nat.isCoprime_iff_coprime.mpr
      ((Nat.coprime_primes (hPrime p hp).1 (hPrime q hq).1).mpr hNe)
  · intro p hp
    obtain ⟨hpPrime, hp4, hpChar, hpPeriod⟩ := hPrime p hp
    have hIndex : (p + 1) / 2 ∣ (N + 1) / 2 :=
      Nat.div_dvd_div (⟨(p + 1) / 2, half_successor hp4⟩ : 2 ∣ p + 1) hpPeriod
    exact Int.natCast_dvd_natCast.mpr
      ((inert_prime_fibonacci_half_successor hpPrime hp4 hpChar).trans (Nat.fib_dvd _ _ hIndex))

set_option maxHeartbeats 1500000 in
private theorem residual_quotient_iff {N M C w : ℕ} (hNC : N = M * C)
    (hM : M ∣ Nat.fib w) :
    lucasU (1 : ZMod N) (-1) w = 0 ↔ C ∣ Nat.fib w / M := by
  rw [← cast_fib_eq_lucasU, ZMod.natCast_eq_zero_iff, hNC, Nat.dvd_div_iff_mul_dvd hM]

set_option maxHeartbeats 1500000 in
private theorem prefix_product_pos {S : Finset ℕ}
    (hPrime : ∀ p ∈ S, p.Prime) : 0 < ∏ p ∈ S, p :=
  Finset.prod_pos (fun p hp => (hPrime p hp).pos)

set_option maxHeartbeats 1500000 in
theorem original_bools_iff_inert_prefix_residual {N C : ℕ} {S : Finset ℕ}
    (hS : S.Nonempty)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ jacobiSym 5 p = -1 ∧ p + 1 ∣ N + 1)
    (hNC : N = (∏ p ∈ S, p) * C) (hC : 0 < C) (hN4 : N % 4 = 1)
    (hChar : jacobiSym 5 N = -1) (hScalar : StrongMR2 N) :
    let M := ∏ p ∈ S, p
    M ∣ Nat.fib ((N + 1) / 2) ∧
      (bpswWW N = true ↔ C ∣ Nat.fib (N + 1) / M) ∧
      (bpswSW N = true ↔ C ∣ Nat.fib (N + 1) / M) ∧
      (bpswWS N = true ↔ C ∣ Nat.fib ((N + 1) / 2) / M) ∧
      (bpswSS N = true ↔ C ∣ Nat.fib ((N + 1) / 2) / M) := by
  dsimp only
  have hMhalf := inert_prefix_dvd_fib_half_successor hPrime
  have hIndex : (N + 1) / 2 ∣ N + 1 := ⟨2, (half_successor hN4).trans (Nat.mul_comm _ _)⟩
  have hMfull := hMhalf.trans (Nat.fib_dvd _ _ hIndex)
  obtain ⟨p, hpS⟩ := hS
  obtain ⟨hp, hp4, hpChar, _⟩ := hPrime p hpS
  have hpN : p ∣ N := by
    rw [hNC]
    exact (Finset.dvd_prod_of_mem _ hpS).trans (dvd_mul_right _ _)
  have hMpos := prefix_product_pos (fun p hp => (hPrime p hp).1)
  have hNpos : 0 < N := by rw [hNC]; exact Nat.mul_pos hMpos hC
  have hN3 : 3 ≤ N := calc
    3 ≤ p := by have := hp.two_le; omega
    _ ≤ N := Nat.le_of_dvd hNpos hpN
  have hg := input_guards_first_five hN3 (odd_of_mod_four hN4) hChar
  have hOrd : OrdinaryLucas N 1 (-1) ↔ C ∣ Nat.fib (N + 1) / (∏ p ∈ S, p) :=
    residual_quotient_iff hNC hMfull
  have hStrong := (strong_five_iff_half_U hN4 hp hp4 hpChar hpN).trans
    (residual_quotient_iff hNC hMhalf)
  have hF := strongMR2_implies_fermat2 hScalar
  exact ⟨hMhalf,
    (bpswWW_spec N).trans ((guarded_iff_first_five (lucasPred := OrdinaryLucas) hg hF).trans hOrd),
    (bpswSW_spec N).trans ((guarded_iff_first_five (lucasPred := OrdinaryLucas) hg hScalar).trans hOrd),
    (bpswWS_spec N).trans ((guarded_iff_first_five (lucasPred := StrongLucas) hg hF).trans hStrong),
    (bpswSS_spec N).trans ((guarded_iff_first_five (lucasPred := StrongLucas) hg hScalar).trans hStrong)⟩

set_option maxHeartbeats 1500000 in
theorem not_correct_of_inert_prefix_residual {N C : ℕ} {S : Finset ℕ}
    (hS : S.Nonempty)
    (hPrime : ∀ p ∈ S, p.Prime ∧ p % 4 = 1 ∧ jacobiSym 5 p = -1 ∧ p + 1 ∣ N + 1)
    (hNC : N = (∏ p ∈ S, p) * C) (hC : 1 < C) (hN4 : N % 4 = 1)
    (hChar : jacobiSym 5 N = -1) (hScalar : StrongMR2 N) :
    let M := ∏ p ∈ S, p
    (C ∣ Nat.fib (N + 1) / M → ¬ Correct AcceptsWW ∧ ¬ Correct AcceptsSW) ∧
      (C ∣ Nat.fib ((N + 1) / 2) / M →
        ¬ Correct AcceptsWW ∧ ¬ Correct AcceptsSW ∧ ¬ Correct AcceptsWS ∧ ¬ Correct AcceptsSS) := by
  dsimp only
  obtain ⟨_, _, hSW, _, hSS⟩ :=
    original_bools_iff_inert_prefix_residual hS hPrime hNC (zero_lt_one.trans hC) hN4 hChar hScalar
  have hMpos := prefix_product_pos (fun p hp => (hPrime p hp).1)
  obtain ⟨p, hp⟩ := hS
  have hM : 1 < ∏ q ∈ S, q :=
    (hPrime p hp).1.one_lt.trans_le (Nat.le_of_dvd hMpos (Finset.dvd_prod_of_mem _ hp))
  have hComposite : ¬ N.Prime := by
    rw [hNC]
    exact Nat.not_prime_mul hM.ne' hC.ne'
  constructor
  · intro hResidual
    have hAccept := (bpswSW_spec N).mp (hSW.mpr hResidual)
    exact ⟨fun h => hComposite ((h N).mp (acceptsSW_implies_WW hAccept)),
      fun h => hComposite ((h N).mp hAccept)⟩
  · intro hResidual
    have hAccept := (bpswSS_spec N).mp (hSS.mpr hResidual)
    exact ⟨fun h => hComposite ((h N).mp (acceptsSS_implies_WW hAccept)),
      fun h => hComposite ((h N).mp (acceptsSS_implies_SW hAccept)),
      fun h => hComposite ((h N).mp (acceptsSS_implies_WS hAccept)),
      fun h => hComposite ((h N).mp hAccept)⟩

end BPSW.InertPrefixResidual
end

