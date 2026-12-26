import Mathlib

/- General form of the EvenBand prime-power bounds. See the community
   EvenBandCoprimeChooseDvd and EvenBand1594323DvdChoose for the divisibility
   reduction. The uniform lifting argument uses Mathlib's LTE theorem. -/
namespace TernaryBand

theorem lift {r k m : ℕ} (h : r % (2 * 3^m) = 3^m + 1)
    (hk : 2 < k) (hco : k.Coprime (2^r+2)) :
    3^(m+1) ∣ Nat.choose (2^r+2) k := by
  let a := r / (2 * 3^m)
  have he : r = 3^m * (2*a+1) + 1 := by
    have e := Nat.mod_add_div r (2*3^m)
    rw [h] at e
    exact e.symm.trans (by dsimp [a]; ring)
  let u := 3^m * (2*a+1)
  have hu : Odd u := (show Odd 3 by decide).pow.mul (show Odd (2*a+1) from ⟨a,rfl⟩)
  have hd : 3^(m+1) ∣ 2^u + 1 := by
    have E := Nat.emultiplicity_pow_add_pow Nat.prime_three (by decide)
      (x:=2) (y:=1) (by decide) (by decide) hu
    rw [one_pow, show (2:ℕ)+1 = 3 by rfl, Nat.Prime.emultiplicity_self Nat.prime_three] at E
    rw [pow_dvd_iff_le_emultiplicity, E, Nat.cast_add, Nat.cast_one, add_comm (m : ℕ∞)]
    exact add_le_add_right (pow_dvd_iff_le_emultiplicity.mp (dvd_mul_right (3^m) (2*a+1))) _
  have hn : 3^(m+1) ∣ 2^r+2 := by
    rw [show r = u+1 from he, pow_succ 2, show 2^u*2+2 = (2^u+1)*2 by ring]
    exact dvd_mul_of_dvd_left hd _
  apply dvd_trans hn
  refine hco.symm.dvd_of_dvd_mul_left ⟨Nat.choose (2^r+2-1) (k-1), ?_⟩
  simpa [Nat.choose_one_right, mul_comm] using
    (Nat.choose_mul (n := 2^r+2) (k := k) (s := 1) (by omega))

end TernaryBand
theorem Conjectures.ArxivProblems.EvenBand43046721DvdChoose : (∀ r k : ℕ, r % 28697814 = 14348908 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 43046721 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk _ hc
  exact TernaryBand.lift (m := 15) hr hk hc
