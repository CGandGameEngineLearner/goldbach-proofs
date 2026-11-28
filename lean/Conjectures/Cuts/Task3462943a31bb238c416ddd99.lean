import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Nat.Prime.Int
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace ChenFourLocal

def prod4 (n h k a : ℤ) := a*(a+h)*(n-a)*(n-a+k)
def atPrime (l : ℕ) (n h k : ℤ) := ∃ a : ℤ, ¬(l:ℤ) ∣ prod4 n h k a
def locallyOK (n h k : ℤ) := ∀ l : ℕ, l.Prime → atPrime l n h k
def modThree (n h k : ℤ) := (3 ∣ h ∧ 3 ∣ k) ∨
  (3 ∣ h ∧ ¬3 ∣ k ∧ ¬3 ∣ (n-k)) ∨
  (¬3 ∣ h ∧ 3 ∣ k ∧ ¬3 ∣ (n-h)) ∨
  (¬3 ∣ h ∧ ¬3 ∣ k ∧ 3 ∣ (n-h-k))

private theorem at_two (n h k : ℤ) :
    atPrime 2 n h k ↔ Even n ∧ Even h ∧ Even k := by
  have hp : Prime (2:ℤ) := by norm_num
  simp only [atPrime,prod4,Nat.cast_ofNat,hp.dvd_mul,not_or,even_iff_two_dvd]
  constructor
  · rintro ⟨a,ha⟩
    omega
  · intro hh
    exact ⟨1,by omega⟩

private theorem at_three (n h k : ℤ) : atPrime 3 n h k ↔ modThree n h k := by
  have table : ∀ n h k : ZMod 3, (∃ a : ZMod 3, a*(a+h)*(n-a)*(n-a+k) ≠ 0) ↔
      (h = 0 ∧ k = 0) ∨ (h = 0 ∧ k ≠ 0 ∧ n-k ≠ 0) ∨
      (h ≠ 0 ∧ k = 0 ∧ n-h ≠ 0) ∨ (h ≠ 0 ∧ k ≠ 0 ∧ n-h-k = 0) := by decide +kernel
  have cast_dvd (z : ℤ) : (3:ℤ) ∣ z ↔ (z:ZMod 3)=0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).symm
  simp only [modThree,cast_dvd,Int.cast_sub]
  rw [← table (n:ZMod 3) (h:ZMod 3) (k:ZMod 3)]
  simp only [atPrime,Nat.cast_ofNat,cast_dvd,prod4,Int.cast_mul,Int.cast_add,Int.cast_sub]
  constructor
  · rintro ⟨a,ha⟩
    exact ⟨a,ha⟩
  · rintro ⟨a,ha⟩
    exact ⟨a.val,by simpa only [Int.cast_natCast,ZMod.natCast_zmod_val] using ha⟩

private theorem at_large (n h k : ℤ) (l : ℕ) (hp : l.Prime) (hl : 5≤l) :
    atPrime l n h k := by
  letI : Fact l.Prime := ⟨hp⟩
  let bad : Finset (ZMod l) := {0,-(h:ZMod l),(n:ZMod l),(n:ZMod l)+(k:ZMod l)}
  have hb : bad.card ≤ 4 := by
    dsimp [bad]
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
    apply (Finset.card_insert_le _ _).trans
    simp
  have exists_out : ∃ r : ZMod l, r ∉ bad := by
    by_contra! hh
    have he : bad = Finset.univ := Finset.eq_univ_of_forall hh
    rw [he,Finset.card_univ,ZMod.card] at hb
    omega
  obtain ⟨r,hr⟩ := exists_out
  simp only [bad,Finset.mem_insert,Finset.mem_singleton,not_or] at hr
  obtain ⟨r0,rh,rn,rk⟩ := hr
  refine ⟨(r.val:ℤ),?_⟩
  intro hdiv
  have he := (ZMod.intCast_zmod_eq_zero_iff_dvd _ l).mpr hdiv
  dsimp only [prod4] at he
  push_cast at he
  simp only [ZMod.natCast_zmod_val,mul_eq_zero] at he
  rcases he with ((h0|h1)|h2)|h3
  · exact r0 h0
  · exact rh (eq_neg_of_add_eq_zero_left h1)
  · exact rn (sub_eq_zero.mp h2).symm
  · apply rk
    linear_combination -h3

theorem local_characterization (n h k : ℤ) :
    locallyOK n h k ↔ Even n ∧ Even h ∧ Even k ∧ modThree n h k := by
  constructor
  · intro hh
    obtain ⟨hn,hh',hk⟩ := (at_two n h k).mp (hh 2 Nat.prime_two)
    exact ⟨hn,hh',hk,(at_three n h k).mp (hh 3 Nat.prime_three)⟩
  · rintro ⟨hn,hh,hk,hm⟩ l hp
    by_cases hsmall : 5≤l
    · exact at_large n h k l hp hsmall
    have hlo := hp.two_le
    interval_cases l
    · exact (at_two n h k).mpr ⟨hn,hh,hk⟩
    · exact (at_three n h k).mpr hm
    · norm_num at hp

end ChenFourLocal

theorem Conjectures.Cuts.Task3462943a31bb238c416ddd99 : ∀ n h k : ℤ, (∀ l : ℕ, l.Prime → ∃ a : ℤ, ¬(l:ℤ) ∣ a*(a+h)*(n-a)*(n-a+k)) ↔
    Even n ∧ Even h ∧ Even k ∧ ((3 ∣ h ∧ 3 ∣ k) ∨ (3 ∣ h ∧ ¬3 ∣ k ∧ ¬3 ∣ (n-k)) ∨
      (¬3 ∣ h ∧ 3 ∣ k ∧ ¬3 ∣ (n-h)) ∨ (¬3 ∣ h ∧ ¬3 ∣ k ∧ 3 ∣ (n-h-k))) :=
  ChenFourLocal.local_characterization
