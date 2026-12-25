import Mathlib
import Conjectures.CenterManuscripts.SexticCompleteFamily.Local

/-! Divisors of 8 in BB P k and mod-17 classification of (s, a, kk). -/

open Polynomial

namespace SCF
noncomputable section

theorem alg_inj (P : Cfg) (k : ℕ) : Function.Injective (algebraMap ℤ[X] (BB P k)) :=
  IsLocalization.injective (BB P k) (powers_le_nonZeroDivisors_of_noZeroDivisors (FA_ne P k))

theorem FA_unit (P : Cfg) (k : ℕ) : IsUnit (algebraMap ℤ[X] (BB P k) (FA P k)) :=
  IsLocalization.Away.algebraMap_isUnit _

theorem GG_unit (P : Cfg) (k : ℕ) : IsUnit (algebraMap ℤ[X] (BB P k) (GG P k)) :=
  isUnit_of_dvd_unit (map_dvd _ (dvd_mul_right _ _)) (FA_unit P k)

theorem FF_unit (P : Cfg) (k : ℕ) (i : Fin k) : IsUnit (algebraMap ℤ[X] (BB P k) (FF P k i)) :=
  isUnit_of_dvd_unit (map_dvd _ (dvd_mul_of_dvd_right
    (Finset.dvd_prod_of_mem (fun j : Fin k => FF P k j) (Finset.mem_univ i)) _)) (FA_unit P k)

def gU (P : Cfg) (k : ℕ) : (BB P k)ˣ := (GG_unit P k).unit

def fU (P : Cfg) (k : ℕ) (i : Fin k) : (BB P k)ˣ := (FF_unit P k i).unit

theorem gU_val (P : Cfg) (k : ℕ) :
    ((gU P k : (BB P k)ˣ) : BB P k) = algebraMap ℤ[X] (BB P k) (GG P k) := rfl

theorem fU_val (P : Cfg) (k : ℕ) (i : Fin k) :
    ((fU P k i : (BB P k)ˣ) : BB P k) = algebraMap ℤ[X] (BB P k) (FF P k i) := rfl

theorem FA_val (P : Cfg) (k : ℕ) :
    algebraMap ℤ[X] (BB P k) (FA P k) = ((gU P k * ∏ i, fU P k i : (BB P k)ˣ) : BB P k) := by
  show algebraMap ℤ[X] (BB P k) (GG P k * ∏ i : Fin k, FF P k (i : ℕ)) = _
  rw [map_mul, map_prod, Units.val_mul, Units.coe_prod]
  rfl

theorem dvd_prod_prime_pow {ι : Type} [DecidableEq ι] (s : Finset ι) (p : ι → ℤ[X])
    (hp : ∀ i, Prime (p i)) (e : ι → ℕ) (Q : ℤ[X]) (h : Q ∣ ∏ i ∈ s, p i ^ e i) :
    ∃ c : ι → ℕ, (∀ i, c i ≤ e i) ∧ Associated Q (∏ i ∈ s, p i ^ c i) := by
  induction s using Finset.induction_on generalizing Q with
  | empty =>
    refine ⟨0, fun _ => Nat.zero_le _, ?_⟩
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
        Finset.prod_congr rfl fun l hl => by
          rw [Function.update_of_ne (fun h : l = j => hj (h ▸ hl))]
      rw [this]
      exact hP1.mul_mul hP2

theorem units_combine (P : Cfg) (k : ℕ) (b N : ℕ) (c : Fin k → ℕ) :
    ((gU P k ^ (b : ℤ) * ∏ i, fU P k i ^ (c i : ℤ)) *
      (gU P k * ∏ i, fU P k i) ^ (-(N : ℤ)) : (BB P k)ˣ) =
      gU P k ^ ((b : ℤ) - N) * ∏ i, fU P k i ^ ((c i : ℤ) - N) := by
  have h1 : ∀ i, fU P k i ^ ((c i : ℤ) - N) = fU P k i ^ (c i : ℤ) * fU P k i ^ (-(N : ℤ)) :=
    fun i => by rw [sub_eq_add_neg, zpow_add]
  rw [Finset.prod_congr rfl (fun i _ => h1 i), Finset.prod_mul_distrib, mul_zpow,
    ← Finset.prod_zpow, sub_eq_add_neg, zpow_add, mul_mul_mul_comm]

theorem int_poly_unit (w : ℤ[X]) (h : IsUnit w) : ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ w = C s := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp h
  exact ⟨r, Int.isUnit_iff.mp hr, rfl⟩

theorem C2_cube : (C 2 : ℤ[X]) ^ 3 = 8 := by
  rw [← C_pow, show (2 : ℤ) ^ 3 = 8 by norm_num, C_ofNat]

theorem divisor_eight (P : Cfg) (k : ℕ) (u v : BB P k) (h : u * v = 8) :
    ∃ (s : ℤ) (_ : s = 1 ∨ s = -1) (a : ℕ) (_ : a ≤ 3) (kk : ℤ) (n : Fin k → ℤ),
      u = (s : BB P k) * 2 ^ a * ((gU P k ^ kk * ∏ i, fU P k i ^ n i : (BB P k)ˣ) : BB P k) := by
  classical
  obtain ⟨N, Q, hQ⟩ := IsLocalization.Away.surj (FA P k) u
  obtain ⟨M, R, hR⟩ := IsLocalization.Away.surj (FA P k) v
  have hQR : Q * R = C 2 ^ 3 * (GG P k ^ (N + M) * ∏ i : Fin k, FF P k i ^ (N + M)) := by
    apply alg_inj P k
    have e : C (2 : ℤ) ^ 3 * (GG P k ^ (N + M) * ∏ i : Fin k, FF P k i ^ (N + M)) =
        8 * FA P k ^ (N + M) := by
      rw [show FA P k = GG P k * ∏ i : Fin k, FF P k i from rfl, mul_pow, Finset.prod_pow, C2_cube]
    rw [map_mul, ← hQ, ← hR, e, map_mul, map_ofNat, map_pow, ← h]
    ring
  have hdvd : Q ∣ C 2 ^ 3 * (GG P k ^ (N + M) * ∏ i : Fin k, FF P k i ^ (N + M)) := ⟨R, hQR.symm⟩
  obtain ⟨P1, P23, h1, h23, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul hdvd
  obtain ⟨P2, P3, h2, h3, rfl⟩ := exists_dvd_and_dvd_of_dvd_mul h23
  obtain ⟨a, ha, e1⟩ := (dvd_prime_pow two_prime 3).1 h1
  obtain ⟨b, hb, e2⟩ := (dvd_prime_pow (GG_prime P k) _).1 h2
  obtain ⟨c, hc, e3⟩ := dvd_prod_prime_pow Finset.univ (fun i : Fin k => FF P k i)
    (fun i => FF_prime P k i) (fun _ => N + M) P3 h3
  obtain ⟨w, hw⟩ := (e1.mul_mul (e2.mul_mul e3)).symm
  obtain ⟨s, hs, hws⟩ := int_poly_unit (w : ℤ[X]) w.isUnit
  refine ⟨s, hs, a, ha, (b : ℤ) - N, fun i => (c i : ℤ) - N, ?_⟩
  rw [← units_combine, Units.val_mul]
  have hu : u = algebraMap ℤ[X] (BB P k) (P1 * (P2 * P3)) *
      (((gU P k * ∏ i, fU P k i) ^ (-(N : ℤ)) : (BB P k)ˣ) : BB P k) := by
    rw [← hQ, FA_val, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_mul, zpow_neg,
      zpow_natCast, mul_inv_cancel, Units.val_one, mul_one]
  rw [hu, ← hw, hws, Units.val_mul, Units.coe_prod]
  simp only [zpow_natCast, Units.val_pow_eq_pow_val, gU_val, fU_val, map_mul, map_pow, map_prod,
    map_ofNat]
  have hcs : algebraMap ℤ[X] (BB P k) (C s) = (s : BB P k) := by
    rw [show (C s : ℤ[X]) = (s : ℤ[X]) by simp, map_intCast]
  rw [hcs]
  ring

theorem red17_gU (P : Cfg) (k : ℕ) : red17 P k (gU P k) = 10 := by
  rw [gU_val, red17_alg, GG_eval0, c0_zmod17]

theorem red17_fU (P : Cfg) (k : ℕ) (i : Fin k) : red17 P k (fU P k i) = 1 := by
  rw [fU_val, red17_alg, FF_eval0]; norm_num

def u10 : (ZMod 17)ˣ := ⟨10, 12, by decide, by decide⟩

theorem red17_unit_zpow (P : Cfg) (k : ℕ) (u : (BB P k)ˣ) (z : ℤ) :
    red17 P k ((u ^ z : (BB P k)ˣ) : BB P k) =
      (((Units.map (red17 P k).toMonoidHom u) ^ z : (ZMod 17)ˣ) : ZMod 17) :=
  congrArg Units.val (map_zpow (Units.map (red17 P k).toMonoidHom) u z)

theorem red17_map_gU (P : Cfg) (k : ℕ) : Units.map (red17 P k).toMonoidHom (gU P k) = u10 :=
  Units.ext (red17_gU P k)

theorem red17_map_fU (P : Cfg) (k : ℕ) (i : Fin k) :
    Units.map (red17 P k).toMonoidHom (fU P k i) = 1 :=
  Units.ext (red17_fU P k i)

theorem cong17 (P : Cfg) (k : ℕ) (s : ℤ) (a : ℕ) (kk : ℤ) (n : Fin k → ℤ)
    (hd : ((P.d : ℤ) : BB P k) ∣
      (s : BB P k) * 2 ^ a * ((gU P k ^ kk * ∏ i, fU P k i ^ n i : (BB P k)ˣ) : BB P k) - 7) :
    (s : ZMod 17) * 2 ^ a * ((u10 ^ kk : (ZMod 17)ˣ) : ZMod 17) = 7 := by
  obtain ⟨q, hq⟩ := hd
  have hr := congrArg (red17 P k) hq
  have hd0 : red17 P k (P.d : BB P k) = 0 := by
    rw [map_intCast]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 17).mpr P.dvd17_d
  simp only [map_sub, map_mul, hd0, zero_mul, map_ofNat, sub_eq_zero, map_intCast, map_pow,
    Units.val_mul, red17_unit_zpow, red17_map_gU, red17_map_fU, Units.coe_prod, map_prod,
    one_zpow, Units.val_one, Finset.prod_const_one, mul_one] at hr
  exact hr

theorem zmod_case0 (s : ℤ) (hs : s = 1 ∨ s = -1) (a : ℕ) (ha : a ≤ 3)
    (h : (s : ZMod 17) * 2 ^ a * ((u10 ^ (0 : ℤ) : (ZMod 17)ˣ) : ZMod 17) = 7) : False := by
  rw [zpow_zero, Units.val_one, mul_one] at h
  rcases hs with rfl | rfl <;> interval_cases a <;> revert h <;> decide

theorem zmod_case1 (a : ℕ) (ha : a ≤ 3)
    (h : ((1 : ℤ) : ZMod 17) * 2 ^ a * ((u10 ^ (-(a : ℤ)) : (ZMod 17)ˣ) : ZMod 17) = 7) : a = 1 := by
  rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val, Int.cast_one, one_mul] at h
  have h12 : ((u10⁻¹ : (ZMod 17)ˣ) : ZMod 17) = 12 := rfl
  rw [h12] at h
  interval_cases a <;> first | rfl | (revert h; decide)

theorem zmod_case2 (a : ℕ) (ha : a ≤ 3)
    (h : ((1 : ℤ) : ZMod 17) * 2 ^ a * ((u10 ^ (1 - (a : ℤ)) : (ZMod 17)ˣ) : ZMod 17) = 7) : False := by
  rw [sub_eq_add_neg, zpow_add, zpow_one, zpow_neg, zpow_natCast, ← inv_pow,
    Units.val_mul, Units.val_pow_eq_pow_val, Int.cast_one, one_mul] at h
  have h10 : (u10 : ZMod 17) = 10 := rfl
  have h12 : ((u10⁻¹ : (ZMod 17)ˣ) : ZMod 17) = 12 := rfl
  rw [h10, h12] at h
  interval_cases a <;> revert h <;> decide

theorem w_one_of_one_or_two (s : ℤ) (hs : s = 1 ∨ s = -1) (a : ℕ) (ha : a ≤ 3) (kk : ℤ)
    (hw : (s : ℚ) * 2 ^ a * 2 ^ kk = 1 ∨ (s : ℚ) * 2 ^ a * 2 ^ kk = 2)
    (hc : (s : ZMod 17) * 2 ^ a * ((u10 ^ kk : (ZMod 17)ˣ) : ZMod 17) = 7) :
    s = 1 ∧ a = 1 ∧ kk = -1 := by
  have hp : (0 : ℚ) < 2 ^ a * 2 ^ kk := by positivity
  rcases hs with rfl | rfl
  · rcases hw with hw | hw
    · have hkk : kk = -(a : ℤ) := by
        rw [Int.cast_one, one_mul, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
          zpow_eq_one_iff_right₀ (by norm_num) (by norm_num)] at hw
        omega
      subst hkk
      have ha1 := zmod_case1 a ha hc
      subst ha1
      exact ⟨rfl, rfl, rfl⟩
    · exfalso
      have hkk : kk = 1 - (a : ℤ) := by
        rw [Int.cast_one, one_mul, ← zpow_natCast, ← zpow_add₀ two_ne_zero,
          show (2 : ℚ) = 2 ^ (1 : ℤ) by norm_num] at hw
        have hinj := zpow_right_injective₀ (by norm_num : (0 : ℚ) < 2) (by norm_num : (2 : ℚ) ≠ 1) hw
        omega
      subst hkk
      exact zmod_case2 a ha hc
  · exfalso
    rw [Int.cast_neg, Int.cast_one, neg_one_mul, neg_mul] at hw
    rcases hw with hw | hw <;> linarith

end
end SCF
