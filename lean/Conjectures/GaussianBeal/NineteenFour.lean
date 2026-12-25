import Mathlib
import Conjectures.GaussianBeal.NineteenFour.D

open G19.Cb in
theorem Conjectures.GaussianBeal.NineteenFour : (by
  classical
  exact ∀ a b c : GaussianInt,
    let N := fun z : GaussianInt => z.norm.natAbs
    2 ≤ N a → 2 ≤ N b → 2 ≤ N c →
    IsCoprime a b → IsCoprime a c → IsCoprime b c →
    N c ∈ ([776, 784, 800, 808, 820, 832, 848, 872] : List ℕ) →
    N b ≤ 3366101259563687 →
    a ^ 3 + b ^ 5 ≠ c ^ 19) :=
  reduceToSmallPrimes proof0 proof1 proof2 proof3 proof4 proof5 proof6 proof7 proof8 proof9
