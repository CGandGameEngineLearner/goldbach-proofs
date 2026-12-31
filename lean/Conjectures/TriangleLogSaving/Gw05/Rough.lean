import Mathlib
import Conjectures.TriangleLogSaving.Gw05.Basic

namespace GW5
open Finset

-- Each pair (p,k) gives a period p repeated 2^k times.
private def roughPeriods : List (ℕ × ℕ) :=
  [(2,22), (3,22), (5,21), (7,21), (11,20), (13,20), (17,19),
    (19,19), (23,19), (29,19), (31,18), (37,18), (41,18), (43,18),
    (47,18), (53,18), (59,18), (61,18)]

private def roughRepeat (p r : ℕ) : ℕ → ℕ
  | 0 => 2^r
  | k+1 =>
    let z := roughRepeat p r k
    z ||| (z <<< (p * 2^k))

private lemma roughRepeat_off {p r i : ℕ} (k : ℕ) (hr : r < p)
    (hi : r ≠ i % p) : (roughRepeat p r k).testBit i = false := by
  induction k generalizing i with
  | zero =>
    rw [roughRepeat]
    apply Nat.testBit_two_pow_of_ne
    rintro rfl
    exact hi (Nat.mod_eq_of_lt hr).symm
  | succ k ih =>
    rw [roughRepeat, Nat.testBit_or, Nat.testBit_shiftLeft, ih hi]
    by_cases le : p * 2^k ≤ i
    · have hm : (i - p * 2^k) % p = i % p := by
        rw [← Nat.add_mul_mod_self_left (i - p * 2^k) p (2^k), Nat.sub_add_cancel le]
      have hne : r ≠ (i - p * 2^k) % p := by rwa [hm]
      simp [ih hne]
    · simp [le]

private def roughUnion (f : ℕ → ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | t :: ts => roughRepeat t.1 (f t.1) t.2 ||| roughUnion f ts

private lemma roughUnion_off {f : ℕ → ℕ} {i : ℕ}
    (hf : ∀ p : ℕ, 2 ≤ p → p ≤ 61 → f p < p ∧ f p ≠ i % p)
    (ts : List (ℕ × ℕ)) (hs : ∀ t ∈ ts, 2 ≤ t.1 ∧ t.1 ≤ 61) :
    (roughUnion f ts).testBit i = false := by
  induction ts with
  | nil => exact Nat.zero_testBit _
  | cons t ts ih =>
    obtain ⟨hlo,hhi⟩ := hs t List.mem_cons_self
    obtain ⟨hr,hne⟩ := hf t.1 hlo hhi
    have ht := ih (fun u hu => hs u (List.mem_cons_of_mem _ hu))
    rw [roughUnion, Nat.testBit_or, roughRepeat_off t.2 hr hne, ht] <;> rfl

private def roughKeep (f : ℕ → ℕ) : ℕ :=
  let full := ((1 : ℕ) <<< 8000000)-1
  full ^^^ (full &&& roughUnion f roughPeriods)

private lemma roughKeep_on {f : ℕ → ℕ} {i : ℕ} (hi : i < 8000000)
    (hf : ∀ p : ℕ, 2 ≤ p → p ≤ 61 → f p < p ∧ f p ≠ i % p) :
    (roughKeep f).testBit i = true := by
  have hk : (((1 : ℕ) <<< 8000000)-1).testBit i = true := by
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  have hb := roughUnion_off hf roughPeriods (by decide +kernel)
  simp only [roughKeep, Nat.testBit_xor, Nat.testBit_and, hk, hb] <;> rfl

def lowAllowed : ℕ := roughKeep (fun p => 24000000 % p)
def highAllowed : ℕ := roughKeep (fun p => (p - 16000932 % p) % p)

private lemma roughFacts {w : ℕ} (hw : w ∈ U) :
    8000000 ≤ w ∧ w < 16000000 ∧
      ∀ p : ℕ, 2 ≤ p → p ≤ 61 → ¬ p ∣ 32000000 - w := by
  unfold U I n at hw
  obtain ⟨hi,hm⟩ := mem_filter.mp hw
  obtain ⟨_,hl,hu⟩ := mem_filter.mp hi
  refine ⟨by omega, by omega, ?_⟩
  intro p hp hq hd
  exact (not_le_of_gt hm) ((Nat.minFac_le_of_dvd hp hd).trans hq)

theorem low_bit {w : ℕ} (hw : w ∈ U) :
    lowAllowed.testBit (w - 8000000) = true := by
  obtain ⟨hl,hu,nd⟩ := roughFacts hw
  unfold lowAllowed
  refine roughKeep_on (by omega) ?_
  intro p hp hq
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  intro he
  apply nd p hp hq
  rw [show 32000000 - w = 24000000 - (w - 8000000) by omega]
  exact (Nat.modEq_iff_dvd' (show w - 8000000 ≤ 24000000 by omega)).mp he.symm

theorem high_bit {w : ℕ} (hw : w ∈ U) (hu : w ≤ 15999068) :
    highAllowed.testBit (15999068 - w) = true := by
  obtain ⟨hl,_,nd⟩ := roughFacts hw
  unfold highAllowed
  refine roughKeep_on (by omega) ?_
  intro p hp hq
  refine ⟨Nat.mod_lt _ (by omega), ?_⟩
  intro he
  apply nd p hp hq
  have hlt := Nat.mod_lt 16000932 (show 0 < p by omega)
  rw [Nat.dvd_iff_mod_eq_zero, show 32000000 - w = 16000932 + (15999068 - w) by omega,
    Nat.add_mod, ← he, Nat.add_mod_mod, Nat.add_sub_of_le hlt.le, Nat.mod_self]

end GW5
