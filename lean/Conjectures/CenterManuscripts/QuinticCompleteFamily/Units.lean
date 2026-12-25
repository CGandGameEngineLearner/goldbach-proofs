import Mathlib
import Conjectures.CenterManuscripts.CuspCongruenceDescent
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Polys
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Local

/-! Divisors of 4 in B = Z[X][1/FA k] (P4), and 17 is not a unit. -/

open Polynomial

namespace QCF
noncomputable section

theorem dvd_prod_prime_pow {ι : Type} [DecidableEq ι] (s : Finset ι) (p : ι → ℤ[X])
    (hp : ∀ i, Prime (p i)) (e : ι → ℕ) (P : ℤ[X]) (h : P ∣ ∏ i ∈ s, p i ^ e i) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ e i) ∧ Associated P (∏ i ∈ s, p i ^ c i) := by
  induction s using Finset.induction_on generalizing P with
  | empty =>
    refine ⟨0, fun i => Nat.zero_le _, ?_⟩
    rw [Finset.prod_empty] at h ⊢
    exact associated_one_iff_isUnit.mpr (isUnit_of_dvd_one h)
  | insert j s hj ih =>
    rw [Finset.prod_insert hj] at h
    obtain ⟨P1, P2, h1, h2, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h
    obtain ⟨c, hc, hP2⟩ := ih P2 h2
    obtain ⟨i, hi, hP1⟩ := (dvd_prime_pow (hp j) (e j)).1 h1
    refine ⟨Function.update c j i, ?_, ?_⟩
    · intro l
      by_cases hl : l = j
      · subst hl; simp [hi]
      · simp [hl, hc l]
    · rw [Finset.prod_insert hj, Function.update_self]
      have : ∏ l ∈ s, p l ^ Function.update c j i l = ∏ l ∈ s, p l ^ c l :=
        Finset.prod_congr rfl (fun l hl => by
          rw [Function.update_of_ne (fun h : l = j => hj (h ▸ hl))])
      rw [this]
      exact hP1.mul_mul hP2

theorem not_unit_17 (F : ℤ[X]) (prim : F.IsPrimitive) : ¬ IsUnit (17 : Localization.Away F) := by
  haveI : Fact (Nat.Prime 17) := ⟨by norm_num⟩
  intro h
  have h2 := h.map (CuspReduction.reduce F 17 prim)
  have z : (17 : RatFunc (ZMod 17)) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 17) (RatFunc (ZMod 17))) 17]
    rw [show (OfNat.ofNat 17 : ZMod 17) = 0 from rfl, map_zero]
  rw [map_ofNat, z] at h2
  exact not_isUnit_zero h2

abbrev BB (k : ℕ) := Localization.Away (FA k)

theorem alg_inj (k : ℕ) : Function.Injective (algebraMap ℤ[X] (BB k)) :=
  IsLocalization.injective (BB k) (powers_le_nonZeroDivisors_of_noZeroDivisors (FA_ne k))

theorem FA_unit (k : ℕ) : IsUnit (algebraMap ℤ[X] (BB k) (FA k)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem GG_unit (k : ℕ) : IsUnit (algebraMap ℤ[X] (BB k) (GG k)) :=
  isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right _ _)) (FA_unit k)

theorem FF_unit (k : ℕ) (i : Fin k) : IsUnit (algebraMap ℤ[X] (BB k) (FF k i)) :=
  isUnit_of_dvd_unit (map_dvd _ (dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun j : Fin k => FF k j) (Finset.mem_univ i)) _)) (FA_unit k)

def gU (k : ℕ) : (BB k)ˣ := (GG_unit k).unit

def fU (k : ℕ) (i : Fin k) : (BB k)ˣ := (FF_unit k i).unit

theorem gU_val (k : ℕ) : ((gU k : (BB k)ˣ) : BB k) = algebraMap ℤ[X] (BB k) (GG k) := rfl

theorem fU_val (k : ℕ) (i : Fin k) : ((fU k i : (BB k)ˣ) : BB k) = algebraMap ℤ[X] (BB k) (FF k i) :=
  rfl

theorem FA_val (k : ℕ) :
    algebraMap ℤ[X] (BB k) (FA k) = ((gU k * ∏ i, fU k i : (BB k)ˣ) : BB k) := by
  show algebraMap ℤ[X] (BB k) (GG k * ∏ i : Fin k, FF k (i : ℕ)) = _
  rw [map_mul, map_prod, Units.val_mul, Units.coe_prod]
  rfl

theorem units_combine (k : ℕ) (b N : ℕ) (c : Fin k → ℕ) :
    ((gU k ^ (b : ℤ) * ∏ i, fU k i ^ (c i : ℤ)) * (gU k * ∏ i, fU k i) ^ (-(N : ℤ)) : (BB k)ˣ) =
      gU k ^ ((b : ℤ) - N) * ∏ i, fU k i ^ ((c i : ℤ) - N) := by
  have h1 : ∀ i, fU k i ^ ((c i : ℤ) - N) = fU k i ^ (c i : ℤ) * fU k i ^ (-(N : ℤ)) :=
    fun i => by rw [sub_eq_add_neg, zpow_add]
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib, mul_zpow,
    ← Finset.prod_zpow, sub_eq_add_neg, zpow_add, mul_mul_mul_comm]

theorem int_poly_unit (w : ℤ[X]) (h : IsUnit w) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w = C s := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp h
  exact ⟨r, Int.isUnit_iff.mp hr, rfl⟩

theorem C2_sq : (C 2 : ℤ[X]) ^ 2 = 4 := by
  rw [← C_pow, show (2:ℤ) ^ 2 = 4 by norm_num, C_ofNat]

theorem divisor_four (k : ℕ) (u v : BB k) (h : u * v = 4) :
    ∃ (s : ℤ) (_ : s = 1 ∨ s = -1) (a : ℕ) (_ : a ≤ 2) (kk : ℤ) (n : Fin k → ℤ),
      u = (s : BB k) * 2 ^ a * ((gU k ^ kk * ∏ i, fU k i ^ n i : (BB k)ˣ) : BB k) := by
  classical
  obtain ⟨N, P, hP⟩ := IsLocalization.Away.surj (FA k) u
  obtain ⟨M, Q, hQ⟩ := IsLocalization.Away.surj (FA k) v
  have hPQ : P * Q = C 2 ^ 2 * (GG k ^ (N + M) * ∏ i : Fin k, FF k i ^ (N + M)) := by
    apply alg_inj k
    have e : C (2:ℤ) ^ 2 * (GG k ^ (N + M) * ∏ i : Fin k, FF k i ^ (N + M)) =
        4 * FA k ^ (N + M) := by
      rw [show FA k = GG k * ∏ i : Fin k, FF k i from rfl, mul_pow, Finset.prod_pow, C2_sq]
    rw [map_mul, ← hP, ← hQ, e, map_mul, map_ofNat, map_pow, ← h]
    ring
  have hdvd : P ∣ C 2 ^ 2 * (GG k ^ (N + M) * ∏ i : Fin k, FF k i ^ (N + M)) := ⟨Q, hPQ.symm⟩
  obtain ⟨P1, P23, h1, h23, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  obtain ⟨P2, P3, h2, h3, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h23
  obtain ⟨a, ha, e1⟩ := (dvd_prime_pow two_prime 2).1 h1
  obtain ⟨b, hb, e2⟩ := (dvd_prime_pow (GG_prime k) _).1 h2
  obtain ⟨c, hc, e3⟩ := dvd_prod_prime_pow Finset.univ (fun i : Fin k => FF k i)
    (fun i => FF_prime k i) (fun _ => N + M) P3 h3
  obtain ⟨w, hw⟩ := (e1.mul_mul (e2.mul_mul e3)).symm
  obtain ⟨s, hs, hws⟩ := int_poly_unit (w : ℤ[X]) w.isUnit
  refine ⟨s, hs, a, ha, (b : ℤ) - N, fun i => (c i : ℤ) - N, ?_⟩
  rw [← units_combine, Units.val_mul]
  have hu : u = algebraMap ℤ[X] (BB k) (P1 * (P2 * P3)) *
      (((gU k * ∏ i, fU k i) ^ (-(N : ℤ)) : (BB k)ˣ) : BB k) := by
    rw [← hP, FA_val, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg,
      zpow_natCast, mul_inv_cancel, Units.val_one, mul_one]
  rw [hu, ← hw, hws, Units.val_mul, Units.coe_prod]
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, gU_val, fU_val, map_mul, map_pow, map_prod,
    C_ofNat, map_ofNat]
  have hcs : algebraMap ℤ[X] (BB k) (C s) = (s : BB k) := by
    rw [show (C s : ℤ[X]) = (s : ℤ[X]) by simp, map_intCast]
  rw [hcs]
  ring

end
end QCF
