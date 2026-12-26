import Mathlib

theorem Conjectures.PrimeCertificates.Foursquareap60806609462719543925285147536 : ∃ a r : ℕ, a ^ 2 + (a + r) ^ 2 + (a + 2 * r) ^ 2 + (a + 3 * r) ^ 2 = 60806609462719543925285147536 ∧ 10000000000000 < r :=
  ⟨32601008221706, 51104076833628, by norm_num, by norm_num⟩
