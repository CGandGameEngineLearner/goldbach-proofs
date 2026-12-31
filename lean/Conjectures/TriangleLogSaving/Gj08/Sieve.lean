import Conjectures.TriangleLogSaving.Gj08.Base

open Finset GV01
open scoped Classical
noncomputable section
namespace JG8

namespace Sieve
-- The marking formula generalizes the verified GV01.sift to arbitrary
-- divisor lists, so that the two-adic condition uses the same pass.
def bits (off : ℕ → ℕ) (ps : List ℕ) (L o : ℕ) : ℕ :=
  let u := Nat.shiftLeft 1 L
  Nat.shiftLeft (Nat.sub (Nat.sub u 1) (Nat.mod (mark off L ps) u)) o

def forward (p : ℕ) := (p - 8000000 % p) % p
def backward (p : ℕ) := 24000000 % p

lemma test (off : ℕ → ℕ) (ps : List ℕ) (L o x : ℕ)
    (ho : ∀ p ∈ ps, off p < p) :
    (bits off ps L o).testBit x = true ↔ o ≤ x ∧ x < o+L ∧
      ¬∃ p ∈ ps, (x-o) % p = off p := by
  change ((1 <<< L - 1 - (mark off L ps) % (1 <<< L) : ℕ) <<< o).testBit x = true ↔ _
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, Nat.one_mul, Nat.sub_sub, Nat.add_comm 1,
    Nat.testBit_two_pow_sub_succ (Nat.mod_lt _ (Nat.two_pow_pos _)), Nat.testBit_mod_two_pow]
  by_cases ha : o ≤ x
  · by_cases hb : x-o < L
    · have hx : x < o+L := by omega
      rw [← mark_test ho hb]
      simp [ha,hb,hx]
    · have hx : ¬x < o+L := by omega
      simp [hb,hx]
  · simp [ha]

lemma wheel2 {p : ℕ} (hp : p ∈ 2 :: wheel) : 0 < p := by
  rcases List.mem_cons.mp hp with rfl | hm
  · decide
  · exact lt_trans (by decide) (wheel_spec _ hm).1

lemma prime {y : ℕ} (h0 : 4900 ≤ y) (h1 : y < 4900^2) :
    (¬∃ p ∈ 2 :: wheel, p ∣ y) ↔ y.Prime := by
  have e : (¬∃ p ∈ 2 :: wheel, p ∣ y) ↔ ¬ 2 ∣ y ∧ ¬∃ p ∈ wheel, p ∣ y := by
    simp only [List.mem_cons]
    grind
  rw [e, Nat.dvd_iff_mod_eq_zero]
  by_cases ho : y % 2 = 1
  · rw [prime_iff_wheel h0 h1 ho,ho]
    simp
  · constructor
    · rintro ⟨h,_⟩
      omega
    · intro h
      rcases h.eq_two_or_odd with h | h <;> omega

lemma forwards {x p : ℕ} (hx : 8000000 ≤ x) (hp : 0 < p) :
    (x-8000000) % p = forward p ↔ p ∣ x := by
  have he : 8000000 + (p - 8000000 % p) ≡ 0 [MOD p] := by
    calc
      _ ≡ 8000000 % p + (p - 8000000 % p) [MOD p] :=
        (show 8000000 % p ≡ 8000000 [MOD p] from Nat.mod_mod _ _).symm.add_right _
      _ = p := Nat.add_sub_of_le (Nat.mod_lt _ hp).le
      _ ≡ 0 [MOD p] := (dvd_refl p).modEq_zero_nat
  change x-8000000 ≡ p - 8000000 % p [MOD p] ↔ _
  rw [← Nat.modEq_zero_iff_dvd]
  constructor
  · intro h
    have t := (h.add_left 8000000).trans he
    rwa [Nat.add_sub_of_le hx] at t
  · intro h
    apply Nat.ModEq.add_left_cancel' 8000000
    rw [Nat.add_sub_of_le hx]
    exact h.trans he.symm

lemma backwards {x p : ℕ} (hx : 8000000 ≤ x) (hu : x < 16000000) :
    (x-8000000) % p = backward p ↔ p ∣ n-x := by
  change x-8000000 ≡ 24000000 [MOD p] ↔ _
  rw [Nat.modEq_iff_dvd' (by omega : x-8000000 ≤ 24000000)]
  rw [show 24000000 - (x-8000000) = n-x by unfold n; omega]

lemma rough {y : ℕ} (h0 : 2 ≤ y) :
    (¬∃ p ∈ List.range' 2 60, p ∣ y) ↔ 61 < y.minFac := by
  constructor
  · intro h
    by_contra! hb
    exact h ⟨y.minFac,List.mem_range'_1.mpr
      ⟨(Nat.minFac_prime (by omega : y ≠ 1)).two_le,by omega⟩,Nat.minFac_dvd _⟩
  · rintro h ⟨p,hp,hd⟩
    obtain ⟨ha,hb⟩ := List.mem_range'_1.mp hp
    have := Nat.minFac_le_of_dvd ha hd
    omega
end Sieve

def bmA := Sieve.bits Sieve.forward (2 :: wheel) 8000000 8000000
def bmB := Sieve.bits Sieve.backward (2 :: wheel) 8000000 8000000
def bmU := Sieve.bits Sieve.backward (List.range' 2 60) 8000000 8000000

lemma specA : bitsOf bmA A := by
  intro x
  unfold A bmA
  rw [Finset.mem_filter, memI, Sieve.test Sieve.forward _ _ _ _
    (fun p hp => Nat.mod_lt _ (Sieve.wheel2 hp)), ← and_assoc]
  apply and_congr_right
  rintro ⟨hl,hu⟩
  rw [← Sieve.prime (by omega : 4900 ≤ x) (by omega)]
  exact not_congr (exists_congr fun _ => and_congr_right
    fun hp => Sieve.forwards hl (Sieve.wheel2 hp))

lemma specB : bitsOf bmB B := by
  intro x
  unfold B bmB
  rw [Finset.mem_filter, memI, Sieve.test Sieve.backward _ _ _ _
    (fun p hp => Nat.mod_lt _ (Sieve.wheel2 hp)), ← and_assoc]
  apply and_congr_right
  rintro ⟨hl,hu⟩
  rw [← Sieve.prime (by unfold n; omega : 4900 ≤ n-x) (by unfold n; omega)]
  exact not_congr (exists_congr fun _ => and_congr_right fun _ => Sieve.backwards hl hu)

lemma specU : bitsOf bmU U := by
  intro x
  unfold U bmU
  have ho : ∀ p ∈ List.range' 2 60, Sieve.backward p < p :=
    fun _ hp => Nat.mod_lt _ (lt_of_lt_of_le (by decide) (List.mem_range'_1.mp hp).1)
  rw [Finset.mem_filter, memI, Sieve.test _ _ _ _ _ ho, ← and_assoc]
  apply and_congr_right
  rintro ⟨hl,hu⟩
  rw [← Sieve.rough (by unfold n; omega : 2 ≤ n-x)]
  exact not_congr (exists_congr fun _ => and_congr_right fun _ => Sieve.backwards hl hu)

end JG8
end
