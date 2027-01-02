import Mathlib

theorem Conjectures.Yuziyi.EvenPalindromeDivEleven : (by
      exact ∀ n : ℕ, (Nat.digits 10 n).reverse = Nat.digits 10 n →
        (Nat.digits 10 n).length % 2 = 0 → 11 ∣ n) := by
  intro n hpal hlen
  have hp : (Nat.digits 10 n).Palindrome := List.Palindrome.of_reverse_eq hpal
  have he : Even (Nat.digits 10 n).length := ⟨(Nat.digits 10 n).length / 2, by omega⟩
  exact Nat.eleven_dvd_of_palindrome hp he
