import Mathlib
import Conjectures.ArxivProblems.EvenBandCoprimeChooseDvd

-- Modular reduction adapted from Conjectures.ArxivProblems.EvenBand4782969DvdChoose (Apache-2.0).

theorem Conjectures.ArxivProblems.EvenBand841DvdChoose : (∀ r k : ℕ, r % 812 = 407 → 2 < k → k < 2 ^ r → Nat.Coprime k (2 ^ r + 2) → 841 ∣ Nat.choose (2 ^ r + 2) k) := by
  intro r k hr hk hkn hcop
  have hm : r = 812 * (r / 812) + 407 := by
    simpa only [hr] using (Nat.div_add_mod r 812).symm
  have hcast : ((2 ^ r + 2 : ℕ) : ZMod 841) = 0 := by
    push_cast
    have h1 : (2 : ZMod 841) ^ 812 = 1 := by decide
    have h2 : (2 : ZMod 841) ^ 407 = -2 := by decide
    rw [hm, pow_add, pow_mul, h1, h2]
    simp
  have hdiv : 841 ∣ 2 ^ r + 2 := (ZMod.natCast_eq_zero_iff _ _).mp hcast
  exact hdiv.trans (Conjectures.ArxivProblems.EvenBandCoprimeChooseDvd
    (2 ^ r + 2) k (by omega) (by omega) hcop)
