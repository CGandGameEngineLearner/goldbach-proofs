import Mathlib

theorem Conjectures.Goldbach.RoughLteOddPrimeAndCrtUnitRoot : (by
  classical
  exact
    (∀ q Q d : ℕ, Nat.Prime q → 3 ≤ q → 2 ≤ Q → 1 ≤ d → q ∣ (Q - 1) →
      padicValNat q (Q ^ d - 1) = padicValNat q (Q - 1) + padicValNat q d) ∧
    (∀ (G : Type) [CommGroup G] (M t u v : ℕ) (a : G),
      Nat.Coprime M t → 1 ≤ M → 1 ≤ t → a ^ (M * t) = 1 →
      (t * u) % M = 1 % M → (M * v) % t = 1 % t →
      let aq : G := a ^ (t * u)
      let at1 : G := a ^ (M * v)
      aq * at1 = a ∧ aq ^ M = 1 ∧ at1 ^ t = 1) ∧
    (∀ (G : Type) [CommGroup G] (q t w : ℕ) (b : G),
      1 ≤ t → (q * w) % t = 1 % t → b ^ t = 1 → (b ^ w) ^ q = b) ∧
    (∀ (G : Type) [CommMonoid G] (q l : ℕ) (u aq : G),
      1 ≤ q → q ∣ l → aq = u ^ l → (u ^ (l / q)) ^ q = aq)) := by
  classical
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q Q d hq hq3 hQ hd hdiv
    letI : Fact (Nat.Prime q) := ⟨hq⟩
    have hnq : ¬ q ∣ Q := by
      intro hh
      have h1 : q ∣ 1 := by
        convert Nat.dvd_sub hh hdiv using 1 <;> omega
      exact hq.not_dvd_one h1
    simpa [Nat.padicValNat_def] using Nat.multiplicity_pow_sub_pow (x := Q) (y := 1) (p := q) (n := d)
      (hq.odd_of_ne_two (by omega)) (by omega) hdiv hnq (by omega)
  · intro G _ M t u v a hcop hM ht ha hu hv
    dsimp
    have hU : t * u ≡ 1 [MOD M] := hu
    have hV : M * v ≡ 1 [MOD t] := hv
    have hzM : M * v ≡ 0 [MOD M] := by simp [Nat.ModEq]
    have hzt : t * u ≡ 0 [MOD t] := by simp [Nat.ModEq]
    have hsM : t*u+M*v ≡ 1 [MOD M] := by simpa using hU.add hzM
    have hst : t*u+M*v ≡ 1 [MOD t] := by simpa using hzt.add hV
    have hs : t*u+M*v ≡ 1 [MOD M*t] :=
      (Nat.modEq_and_modEq_iff_modEq_mul (a := t*u+M*v) (b := 1) hcop).mp ⟨hsM, hst⟩
    refine ⟨?_, ?_, ?_⟩
    · rw [← pow_add]
      simpa using pow_eq_pow_of_modEq hs ha
    · rw [← pow_mul, show (t * u) * M = (M * t) * u by ac_rfl, pow_mul, ha, one_pow]
    · rw [← pow_mul, show (M * v) * t = (M * t) * v by ac_rfl, pow_mul, ha, one_pow]
  · intro G _ q t w b ht hm hb
    rw [← pow_mul, mul_comm w q]
    have he : q*w ≡ 1 [MOD t] := hm
    simpa using pow_eq_pow_of_modEq he hb
  · intro G _ q l u aq hq hd ha
    rw [← pow_mul, Nat.div_mul_cancel hd, ← ha]
