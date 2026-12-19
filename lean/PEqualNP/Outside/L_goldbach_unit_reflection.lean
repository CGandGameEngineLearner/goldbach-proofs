import Mathlib

theorem PEqualNP.Outside.L_goldbach_unit_reflection :
    let U := fun q n : ℕ => (Finset.range q).filter (fun a => Nat.Coprime a q ∧ Nat.Coprime (n + q - a) q);
    ∀ q n a, a ∈ U q n → (n + q - a) % q ∈ U q n := by
  dsimp only
  intro q n a ha
  simp only [Finset.mem_filter, Finset.mem_range] at ha ⊢
  obtain ⟨ha_lt, hcop_a, hcop_na⟩ := ha
  have hq : 0 < q := Nat.lt_of_le_of_lt (Nat.zero_le a) ha_lt
  have hb_lt : (n + q - a) % q < q := Nat.mod_lt _ hq
  have hb_le : (n + q - a) % q ≤ n + q := by omega
  have hbmod : (n + q - a) % q ≡ n + q - a [MOD q] := Nat.mod_modEq _ _
  have hsub : n + q - ((n + q - a) % q) ≡ n + q - (n + q - a) [MOD q] :=
    hbmod.sub_left hb_le (by omega)
  have hna : n + q - ((n + q - a) % q) ≡ a [MOD q] := by
    have h : n + q - (n + q - a) = a := by omega
    simpa [h] using hsub
  refine ⟨hb_lt, ?_, ?_⟩
  · rw [Nat.Coprime, hbmod.gcd_eq]
    simpa [Nat.Coprime] using hcop_na
  · rw [Nat.Coprime, hna.gcd_eq]
    simpa [Nat.Coprime] using hcop_a
