import Conjectures.Goldbach.SurplusAffineHingeMove.HElementary
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.FieldTheory.Finite.Basic

namespace NianAffineMove.HS
open Finset Filter
noncomputable section

def V (n y : ℕ) : ℝ :=
  ∏ p ∈ y.primesLE, (1 - (if p ∣ n then (1:ℝ) else 2) / p)

def live (a B m y : ℕ) :=
  (range m).filter (fun i => ∀ p ∈ y.primesLE, ¬p ∣ a+i ∧ (a+i) % p ≠ B % p)

def Standard : Prop :=
  ∀ᶠ m : ℕ in atTop, ∃ y : ℕ, 2 ≤ y ∧ 3*y^3 ≤ m ∧
    ∀ a B d : ℕ, 0 < B → Even B → 1 ≤ d → d ≤ 2 →
      (((live a B m y).card:ℝ) + y) * (Real.log m)^d ≤
        (2048*(V B y * (Real.log ((y:ℝ)+1))^d)+18)*m

def DimOne : Prop := ∀ y : ℕ, 2 ≤ y → V y.factorial y * Real.log ((y:ℝ)+1) ≤ 1

def DimTwo : Prop := ∀ n y : ℕ, 0 < n → Even n →
  V n y * (Real.log ((y:ℝ)+1))^2 ≤ 2 * oddEuler n

private lemma non_dvd {y p q : ℕ} (hq : q.Prime) (h : y < q) (hp : p ∈ y.primesLE) :
    ¬ p ∣ q := by
  obtain ⟨hp',hp₁⟩ := Nat.mem_primesLE.mp hp
  exact fun hd => (Nat.prime_dvd_prime_iff_eq hp₁ hq).mp hd |>.not_lt (hp'.trans_lt h)

lemma unit_model {y q : ℕ} (hq : q.Prime) (h : y < q) :
    ∀ p ∈ y.primesLE, ¬p ∣ q ∧ q % p ≠ y.factorial % p := by
  intro p hp
  obtain ⟨h₁,h₂⟩ := Nat.mem_primesLE.mp hp
  have hn := non_dvd hq h hp
  refine ⟨hn,?_⟩
  rw [Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial h₂.pos h₁)]
  exact mt Nat.dvd_of_mod_eq_zero hn

lemma pair_model {N A y : ℕ} (hN : 0 < N) (he : Even N) (hA : 0 < A)
    (hy : 2 ≤ y) (hyN : y^3 ≤ N) :
    ∃ B : ℕ, 0 < B ∧ Even B ∧ V B y = V (N*A) y ∧
      ∀ q : ℕ, q.Prime → y < q → (∀ p : ℕ, p.Prime → p ∣ N-A*q → N < p^3) →
        ∀ p ∈ y.primesLE, ¬ p ∣ q ∧ q % p ≠ B % p := by
  let j := y.factorial - 1
  have hfac : 2 ≤ y.factorial := Nat.factorial_le hy
  have hj : j ≠ 0 := by unfold j; omega
  refine ⟨N*A^j,by positivity,he.mul_right _,?_,?_⟩
  · refine prod_congr rfl fun p hp => ?_
    have h := Nat.prime_of_mem_primesLE hp
    have hh : p ∣ N*A^j ↔ p ∣ N*A := by
      rw [h.dvd_mul,h.dvd_mul]
      exact or_congr_right ⟨h.dvd_of_dvd_pow,fun ha => ha.pow hj⟩
    simp only [hh]
  intro q hq hqy hf p hp
  have hpd := non_dvd hq hqy hp
  refine ⟨hpd,?_⟩
  obtain ⟨hpy,hpP⟩ := Nat.mem_primesLE.mp hp
  by_cases hpa : p ∣ A
  · have hd : p ∣ N*A^j := dvd_mul_of_dvd_right (hpa.pow hj) _
    rw [Nat.mod_eq_zero_of_dvd hd]
    exact mt Nat.dvd_of_mod_eq_zero hpd
  intro heq
  have hmp : Nat.ModEq p q (N*A^j) := heq
  have hp₂ := hpP.two_le
  have ha : Nat.ModEq p (A^y.factorial) 1 := by
    obtain ⟨u,hu⟩ := Nat.dvd_factorial (show 0<p-1 by omega) (show p-1≤y by omega)
    rw [hu,pow_mul]
    simpa using (Nat.ModEq.pow_card_sub_one_eq_one hpP
      (hpP.coprime_iff_not_dvd.mpr hpa).symm).pow u
  have hres : Nat.ModEq p (A*q) N := by
    refine (hmp.mul_left A).trans ?_
    rw [show A*(N*A^j) = N*(A^j*A) by ring,← pow_succ,
      show j+1 = y.factorial by unfold j; omega]
    simpa using ha.mul_left N
  exact (not_lt_of_ge ((Nat.pow_le_pow_left hpy 3).trans hyN)) (hf p hpP hres.dvd')

end
end NianAffineMove.HS
