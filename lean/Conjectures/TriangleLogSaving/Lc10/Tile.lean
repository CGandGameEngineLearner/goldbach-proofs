import Mathlib
import Conjectures.TriangleLogSaving.Lc10.Sieve
import Conjectures.TriangleLogSaving.Lc10.Band
import Conjectures.TriangleLogSaving.Lc10.Core

namespace LCTen

theorem receipt (r h n z b : ℕ)
    (hf : fills (sieve.mask r) (marks h n z) = true)
    (hv : valid r h n z = true)
    (hp : Nat.Coprime (total r h n z) core)
    (hc : cost h n z = b) : band r 1 ≤ b :=
  tile_bound sieve_ok hf hv (core_ok hp) hc

/-- Keep the endpoint arithmetic in a separate decidable equality. -/
theorem combine (w v : ℕ) {r a m s b n : ℕ} (h : band r a ≤ m) (g : band s b ≤ n)
    (he : s = r + 1155*(184000*a) ∧ w = a+b ∧ v = m+n) : band r w ≤ v := by
  obtain ⟨rfl,rfl,rfl⟩ := he
  exact band_join h g

theorem mergeAccounts (v : ℕ) {l k : List ℕ} {m n : ℕ} (h : account l ≤ m)
    (g : account k ≤ n) (he : v = m+n) : account (l++k) ≤ v := by
  subst v
  exact account_join h g

end LCTen
