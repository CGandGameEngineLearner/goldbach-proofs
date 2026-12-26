import Conjectures.Goldbach.GouFunctionFieldGoldbach.BundledS.GouSafeMathlibImports

-- Adapted from Conjectures.Goldbach.TgfqtWindow by @quietsmile 7d0f3647e8.
-- Apache-2.0, goldbach-proofs. Adjusted dependencies and names for the signed divisor proof.
-- https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/53837a8b617e21b50c4237a3c887909701492d3b/lean/Conjectures/Goldbach/TgfqtWindow.lean

theorem SignedSupport.TgfqtWindow : (by
  classical
  exact
    ∀ n j k : ℕ, 101*n/200 < j → 2*k ≤ n → n < 200*(j-k)) := by
  intro n j k hj hk
  omega
