import Mathlib
import Conjectures.CenterManuscripts.PrimeQuadraticDecision.RankLift

/-!
# Rank3Lift

Reduces rank ≥ 3 quadratics (`I.card ≥ 3`, `minorDet M I ≠ 0`, `ℓ ∈ col(M)`) to
`exists_prime_lift_conic2`, and combines with `exists_prime_lift_rank2` into
`exists_prime_lift_nonsplit`.
-/

namespace PrimeQuadraticDecision

section NonSquarePoly

/-- A rational square that equals an integer `n : ℤ` must be an integer square. -/
lemma int_eq_rat_sq_iff {n : ℤ} : (∃ r : ℚ, r ^ 2 = (n : ℚ)) ↔ ∃ s : ℤ, s ^ 2 = n := by
  constructor
  · rintro ⟨r, hr⟩
    have hden1 : r.den = 1 := by
      have h1 : (r.num : ℚ) ^ 2 = (n : ℚ) * (r.den : ℚ) ^ 2 := by
        have hm := Rat.mul_den_eq_num r
        linear_combination (r.num + r * r.den) * hm.symm + (r.den : ℚ) ^ 2 * hr
      have hZ : r.num ^ 2 = n * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
      by_contra hne1
      obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne1
      have hp_num2 : (p : ℤ) ∣ r.num ^ 2 := by
        rw [hZ]; exact dvd_mul_of_dvd_right (dvd_pow (Int.natCast_dvd_natCast.mpr hpd) (by decide : 2 ≠ 0)) n
      have hp_num : (p : ℤ) ∣ r.num := (Nat.prime_iff_prime_int.mp hp).dvd_of_dvd_pow hp_num2
      have h1' : p ∣ Nat.gcd r.num.natAbs r.den :=
        Nat.dvd_gcd (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hp_num)) hpd
      rw [r.reduced] at h1'; exact hp.not_dvd_one h1'
    refine ⟨r.num, ?_⟩
    apply Int.cast_injective (α := ℚ); push_cast
    have hm : (r.num : ℚ) = r := by rw [← Rat.mul_den_eq_num r, hden1]; simp
    rw [hm, hr]
  · rintro ⟨s, hs⟩
    exact ⟨(s : ℚ), by exact_mod_cast hs⟩

/-- If `A ≠ 0` and either `A` is not a square in `ℤ` or `L^2 - 4 * A * C ≠ 0`, then
there exists `t : ℤ` such that `A * t^2 + L * t + C` is not a square in `ℚ`. -/
lemma exists_nonsquare_quad_poly (A L C : ℤ) (hA : A ≠ 0)
    (hcond : (∀ k : ℤ, k ^ 2 ≠ A) ∨ L ^ 2 - 4 * A * C ≠ 0) :
    ∃ t : ℤ, ∀ r : ℚ, r ^ 2 ≠ ((A * t ^ 2 + L * t + C : ℤ) : ℚ) := by
  by_cases hAneg : A < 0
  · -- For large t, A * t^2 + L * t + C < 0
    let t : ℤ := L.natAbs + C.natAbs + 2
    refine ⟨t, fun r hr => ?_⟩
    have hlt : A * t ^ 2 + L * t + C < 0 := by
      have hA1 : A ≤ -1 := by omega
      have hL1 : L ≤ (L.natAbs : ℤ) := Int.le_natAbs
      have hC1 : C ≤ (C.natAbs : ℤ) := Int.le_natAbs
      have ht : (2 : ℤ) ≤ t := by dsimp [t]; omega
      nlinarith
    have hltQ : ((A * t ^ 2 + L * t + C : ℤ) : ℚ) < 0 := by exact_mod_cast hlt
    nlinarith [sq_nonneg r]
  · have hApos : 0 < A := by omega
    by_cases hAsq : ∃ k : ℤ, k ^ 2 = A
    · obtain ⟨k0, hk0⟩ := hAsq
      let k : ℤ := k0.natAbs
      have hk_pos : 0 < k := Int.natCast_pos.mpr (Int.natAbs_pos.mpr (fun h0 => hA (by rw [← hk0, h0]; simp)))
      have hk_sq : k ^ 2 = A := by dsimp [k]; rw [Int.natAbs_sq, hk0]
      have hΔ : L ^ 2 - 4 * A * C ≠ 0 := hcond.resolve_left (fun h => h k hk_sq)
      let Δ : ℤ := L ^ 2 - 4 * A * C
      -- 4 * A * (A * t^2 + L * t + C) = (2 * A * t + L)^2 - Δ
      let t : ℤ := (Δ.natAbs + L.natAbs + 2 : ℕ)
      refine ⟨t, fun r hr => ?_⟩
      obtain ⟨s0, hs0⟩ := int_eq_rat_sq_iff.mp ⟨r, hr⟩
      let m : ℤ := 2 * A * t + L
      let u : ℤ := (2 * k * s0).natAbs
      have hu_sq : u ^ 2 = m ^ 2 - Δ := by
        dsimp [u, m, Δ]; rw [Int.natAbs_sq]
        linear_combination 4 * A * hs0 + 4 * s0 ^ 2 * hk_sq
      have hm_gt : (Δ.natAbs : ℤ) + 1 < m := by
        dsimp [m, t]
        have hL1 : -(L.natAbs : ℤ) ≤ L := by have := Int.le_natAbs (a := -L); rw [Int.natAbs_neg] at this; omega
        nlinarith
      have hΔ_le : -(Δ.natAbs : ℤ) ≤ Δ ∧ Δ ≤ (Δ.natAbs : ℤ) :=
        ⟨by have := Int.le_natAbs (a := -Δ); rw [Int.natAbs_neg] at this; omega, Int.le_natAbs⟩
      have hu_nonneg : 0 ≤ u := Int.natCast_nonneg _
      by_cases hΔpos : 0 < Δ
      · -- (m - 1)^2 < m^2 - Δ < m^2
        have h1 : (m - 1) ^ 2 < u ^ 2 := by rw [hu_sq]; nlinarith
        have h2 : u ^ 2 < m ^ 2 := by rw [hu_sq]; linarith
        have hu1 : m - 1 < u := by nlinarith
        have hu2 : u < m := by nlinarith
        omega
      · have hΔneg : Δ < 0 := lt_of_le_of_ne (not_lt.mp hΔpos) hΔ
        -- m^2 < m^2 - Δ < (m + 1)^2
        have h1 : m ^ 2 < u ^ 2 := by rw [hu_sq]; linarith
        have h2 : u ^ 2 < (m + 1) ^ 2 := by rw [hu_sq]; nlinarith
        have hu1 : m < u := by nlinarith
        have hu2 : u < m + 1 := by nlinarith
        omega
    · -- A > 0 is not a square in ℤ: find k : ℕ with k^2 < A < (k + 1)^2
      push Not at hAsq
      let k : ℕ := Nat.sqrt A.toNat
      have hA_nat : (A.toNat : ℤ) = A := Int.toNat_of_nonneg hApos.le
      have hk_le : (k : ℤ) ^ 2 < A := by
        have h1 : k * k ≤ A.toNat := Nat.sqrt_le A.toNat
        have h2 : (k : ℤ) ^ 2 ≤ A := by rw [← hA_nat]; exact_mod_cast (by simpa [sq] using h1)
        exact lt_of_le_of_ne h2 (hAsq k)
      have hk_gt : A < ((k : ℤ) + 1) ^ 2 := by
        have h1 : A.toNat < (k + 1) * (k + 1) := Nat.lt_succ_sqrt A.toNat
        rw [← hA_nat]; exact_mod_cast (by simpa [sq] using h1)
      -- For large t, s_t^2 = A t^2 + L t + C and s_{t+1}^2 = A (t+1)^2 + L (t+1) + C cannot BOTH be squares!
      let T : ℤ := (8 * (k + 1) ^ 2 * (A.natAbs + L.natAbs + C.natAbs + 4) + 10 : ℕ)
      by_contra hall; push Not at hall
      obtain ⟨r0, hr0⟩ := hall T
      obtain ⟨r1, hr1⟩ := hall (T + 1)
      obtain ⟨s0', hs0'⟩ := int_eq_rat_sq_iff.mp ⟨r0, hr0⟩
      obtain ⟨s1', hs1'⟩ := int_eq_rat_sq_iff.mp ⟨r1, hr1⟩
      let s0 : ℤ := s0'.natAbs
      let s1 : ℤ := s1'.natAbs
      have hs0 : s0 ^ 2 = A * T ^ 2 + L * T + C := by dsimp [s0]; rw [Int.natAbs_sq, hs0']
      have hs1 : s1 ^ 2 = A * (T + 1) ^ 2 + L * (T + 1) + C := by dsimp [s1]; rw [Int.natAbs_sq, hs1']
      have hL_bd : -(L.natAbs : ℤ) ≤ L ∧ L ≤ (L.natAbs : ℤ) :=
        ⟨by have := Int.le_natAbs (a := -L); rw [Int.natAbs_neg] at this; omega, Int.le_natAbs⟩
      have hC_bd : -(C.natAbs : ℤ) ≤ C ∧ C ≤ (C.natAbs : ℤ) :=
        ⟨by have := Int.le_natAbs (a := -C); rw [Int.natAbs_neg] at this; omega, Int.le_natAbs⟩
      let M_b : ℤ := A + (L.natAbs : ℤ) + (C.natAbs : ℤ) + 4
      have hMb_pos : 4 ≤ M_b := by dsimp [M_b]; omega
      have hT_ge : 8 * ((k : ℤ) + 1) ^ 2 * M_b + 10 ≤ T := by
        dsimp [T, M_b]
        have hM : A + (L.natAbs : ℤ) + (C.natAbs : ℤ) + 4 ≤ (A.natAbs : ℤ) + (L.natAbs : ℤ) + (C.natAbs : ℤ) + 4 := by
          have := Int.le_natAbs (a := A); omega
        have hmul := mul_le_mul_of_nonneg_left hM (by positivity : (0 : ℤ) ≤ 8 * ((k : ℤ) + 1) ^ 2)
        push_cast at hmul ⊢
        linarith
      have hT_pos : 0 < T := by
        have h1 : (0 : ℤ) ≤ 8 * ((k : ℤ) + 1) ^ 2 * M_b := by positivity
        linarith
      have hs0_nn : 0 ≤ s0 := Int.natCast_nonneg _
      have hs1_nn : 0 ≤ s1 := Int.natCast_nonneg _
      have hK_nn : (0 : ℤ) ≤ (k : ℤ) := Int.natCast_nonneg k
      by_cases hdiff : s1 - s0 ≤ (k : ℤ)
      · have hle1 : s1 ^ 2 ≤ (s0 + (k : ℤ)) ^ 2 := pow_le_pow_left₀ hs1_nn (by omega) 2
        have hlin : 2 * A * T + A + L - (k : ℤ) ^ 2 ≤ 2 * (k : ℤ) * s0 := by
          linarith [hs0, hs1, hle1,
            show (s0 + (k : ℤ)) ^ 2 = s0 ^ 2 + 2 * (k : ℤ) * s0 + (k : ℤ) ^ 2 by ring,
            show A * (T + 1) ^ 2 + L * (T + 1) + C = (A * T ^ 2 + L * T + C) + 2 * A * T + A + L by ring]
        have hpos_lhs : 0 ≤ 2 * A * T + A + L - (k : ℤ) ^ 2 := by
          have h1 : (1 : ℤ) ≤ ((k : ℤ) + 1) ^ 2 := by
            have : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
            simpa using pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ 1) this 2
          have h2 : 4 * M_b ≤ 4 * ((k : ℤ) + 1) ^ 2 * M_b := by
            have := mul_le_mul_of_nonneg_right h1 (by omega : 0 ≤ M_b); linarith
          have h3 : (L.natAbs : ℤ) ≤ T := by
            have hM_le : (L.natAbs : ℤ) ≤ M_b := by dsimp [M_b]; omega
            linarith
          have h4 : (L.natAbs : ℤ) ≤ A * T := by
            have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ A) hT_pos.le; linarith
          have h5 : (k : ℤ) ^ 2 ≤ A := hk_le.le
          linarith
        have hsq_ineq : (2 * A * T + A + L - (k : ℤ) ^ 2) ^ 2 ≤ (2 * (k : ℤ) * s0) ^ 2 :=
          pow_le_pow_left₀ hpos_lhs hlin 2
        have h4 : (2 * (k : ℤ) * s0) ^ 2 = 4 * (k : ℤ) ^ 2 * (A * T ^ 2 + L * T + C) := by
          linear_combination 4 * (k : ℤ) ^ 2 * hs0
        rw [h4] at hsq_ineq
        have hgap : (1 : ℤ) ≤ A - (k : ℤ) ^ 2 := by omega
        have h1 : 4 * A * T ^ 2 ≤ 4 * A * (A - (k : ℤ) ^ 2) * T ^ 2 := by
          have := mul_le_mul_of_nonneg_left hgap (by positivity : (0 : ℤ) ≤ 4 * A)
          have := mul_le_mul_of_nonneg_right this (sq_nonneg T)
          linarith
        have h2 : -8 * ((k : ℤ) + 1) ^ 2 * M_b * T ≤ 4 * T * (A * (A + L - (k : ℤ) ^ 2) - (k : ℤ) ^ 2 * L) := by
          have hcoef : -2 * ((k : ℤ) + 1) ^ 2 * M_b ≤ A * (A + L - (k : ℤ) ^ 2) - (k : ℤ) ^ 2 * L := by
            have hL1 : A * (-(L.natAbs : ℤ)) ≤ A * L := mul_le_mul_of_nonneg_left hL_bd.1 hApos.le
            have hL2 : -(k : ℤ) ^ 2 * (L.natAbs : ℤ) ≤ -(k : ℤ) ^ 2 * L := by
              have := mul_le_mul_of_nonneg_left hL_bd.2 (sq_nonneg (k : ℤ)); linarith
            have hAK : 0 ≤ A * (A - (k : ℤ) ^ 2) := mul_nonneg hApos.le (by omega)
            have hL3 : (A + (k : ℤ) ^ 2) * (L.natAbs : ℤ) ≤ 2 * ((k : ℤ) + 1) ^ 2 * M_b := by
              have hle1 : A + (k : ℤ) ^ 2 ≤ 2 * ((k : ℤ) + 1) ^ 2 := by linarith [hk_le, hk_gt]
              have hle2 : (L.natAbs : ℤ) ≤ M_b := by dsimp [M_b]; omega
              calc (A + (k : ℤ) ^ 2) * (L.natAbs : ℤ)
                  ≤ (2 * ((k : ℤ) + 1) ^ 2) * (L.natAbs : ℤ) := mul_le_mul_of_nonneg_right hle1 (Int.natCast_nonneg _)
                _ ≤ (2 * ((k : ℤ) + 1) ^ 2) * M_b := mul_le_mul_of_nonneg_left hle2 (by positivity)
            linarith
          have := mul_le_mul_of_nonneg_left hcoef (by linarith : 0 ≤ 4 * T)
          linarith
        have h3 : -4 * ((k : ℤ) + 1) ^ 2 * M_b ≤ (A + L - (k : ℤ) ^ 2) ^ 2 - 4 * (k : ℤ) ^ 2 * C := by
          have hsq0 : 0 ≤ (A + L - (k : ℤ) ^ 2) ^ 2 := sq_nonneg _
          have hC1 : -4 * (k : ℤ) ^ 2 * (C.natAbs : ℤ) ≤ -4 * (k : ℤ) ^ 2 * C := by
            have := mul_le_mul_of_nonneg_left hC_bd.2 (by positivity : (0 : ℤ) ≤ 4 * (k : ℤ) ^ 2); linarith
          have hC2 : (k : ℤ) ^ 2 * (C.natAbs : ℤ) ≤ ((k : ℤ) + 1) ^ 2 * M_b := by
            have hle1 : (k : ℤ) ^ 2 ≤ ((k : ℤ) + 1) ^ 2 := pow_le_pow_left₀ hK_nn (by omega) 2
            have hle2 : (C.natAbs : ℤ) ≤ M_b := by dsimp [M_b]; omega
            calc (k : ℤ) ^ 2 * (C.natAbs : ℤ)
                ≤ ((k : ℤ) + 1) ^ 2 * (C.natAbs : ℤ) := mul_le_mul_of_nonneg_right hle1 (Int.natCast_nonneg _)
              _ ≤ ((k : ℤ) + 1) ^ 2 * M_b := mul_le_mul_of_nonneg_left hle2 (sq_nonneg _)
          linarith
        have hexp : (2 * A * T + A + L - (k : ℤ) ^ 2) ^ 2 - 4 * (k : ℤ) ^ 2 * (A * T ^ 2 + L * T + C) =
            4 * A * (A - (k : ℤ) ^ 2) * T ^ 2 + 4 * T * (A * (A + L - (k : ℤ) ^ 2) - (k : ℤ) ^ 2 * L) +
            ((A + L - (k : ℤ) ^ 2) ^ 2 - 4 * (k : ℤ) ^ 2 * C) := by ring
        have hbig : 8 * ((k : ℤ) + 1) ^ 2 * M_b * T + 4 * ((k : ℤ) + 1) ^ 2 * M_b < 4 * A * T ^ 2 := by
          have h1' : 8 * ((k : ℤ) + 1) ^ 2 * M_b * (T + 1) < T * (T + 1) :=
            mul_lt_mul_of_pos_right (by linarith) (by linarith)
          have h2' : T * (T + 1) ≤ 4 * A * T ^ 2 := by
            have h2a : T + 1 ≤ 4 * T := by linarith
            have h2b : T * (T + 1) ≤ T * (4 * T) := mul_le_mul_of_nonneg_left h2a hT_pos.le
            have h2c : 4 * T ^ 2 ≤ 4 * A * T ^ 2 := by
              have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ A) (by positivity : 0 ≤ 4 * T ^ 2); linarith
            linarith
          have h3' : 0 ≤ 4 * ((k : ℤ) + 1) ^ 2 * M_b := by positivity
          linarith
        linarith
      · have hge1 : (k : ℤ) + 1 ≤ s1 - s0 := by omega
        have hle1 : (s0 + (k : ℤ) + 1) ^ 2 ≤ s1 ^ 2 := pow_le_pow_left₀ (by linarith) (by omega) 2
        have hlin : 2 * ((k : ℤ) + 1) * s0 ≤ 2 * A * T + A + L - ((k : ℤ) + 1) ^ 2 := by
          linarith [hs0, hs1, hle1,
            show (s0 + (k : ℤ) + 1) ^ 2 = s0 ^ 2 + 2 * ((k : ℤ) + 1) * s0 + ((k : ℤ) + 1) ^ 2 by ring,
            show A * (T + 1) ^ 2 + L * (T + 1) + C = (A * T ^ 2 + L * T + C) + 2 * A * T + A + L by ring]
        have hsq_ineq : (2 * ((k : ℤ) + 1) * s0) ^ 2 ≤ (2 * A * T + A + L - ((k : ℤ) + 1) ^ 2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hlin 2
        have h4 : (2 * ((k : ℤ) + 1) * s0) ^ 2 = 4 * ((k : ℤ) + 1) ^ 2 * (A * T ^ 2 + L * T + C) := by
          linear_combination 4 * ((k : ℤ) + 1) ^ 2 * hs0
        rw [h4] at hsq_ineq
        have hgap : (1 : ℤ) ≤ ((k : ℤ) + 1) ^ 2 - A := by omega
        have h1 : 4 * T ^ 2 ≤ 4 * A * (((k : ℤ) + 1) ^ 2 - A) * T ^ 2 := by
          have ha : (1 : ℤ) ≤ A * (((k : ℤ) + 1) ^ 2 - A) := by
            have := mul_le_mul_of_nonneg_left hgap hApos.le; linarith
          have := mul_le_mul_of_nonneg_right ha (by positivity : 0 ≤ 4 * T ^ 2); linarith
        have h2 : -T ^ 2 ≤ 4 * T * (((k : ℤ) + 1) ^ 2 * L - A * (A + L - ((k : ℤ) + 1) ^ 2)) := by
          have hcoef : -T ≤ 4 * (((k : ℤ) + 1) ^ 2 * L - A * (A + L - ((k : ℤ) + 1) ^ 2)) := by
            have hL1 : -A * (L.natAbs : ℤ) ≤ -A * L := by
              have := mul_le_mul_of_nonneg_left hL_bd.2 hApos.le; linarith
            have hL2 : -((k : ℤ) + 1) ^ 2 * (L.natAbs : ℤ) ≤ ((k : ℤ) + 1) ^ 2 * L := by
              have := mul_le_mul_of_nonneg_left hL_bd.1 (sq_nonneg ((k : ℤ) + 1)); linarith
            have hA2 : 0 ≤ A * (((k : ℤ) + 1) ^ 2 - A) := mul_nonneg hApos.le (by omega)
            have hL3 : (A + ((k : ℤ) + 1) ^ 2) * (L.natAbs : ℤ) ≤ 2 * ((k : ℤ) + 1) ^ 2 * M_b := by
              have hle1 : A + ((k : ℤ) + 1) ^ 2 ≤ 2 * ((k : ℤ) + 1) ^ 2 := by linarith [hk_gt]
              have hle2 : (L.natAbs : ℤ) ≤ M_b := by dsimp [M_b]; omega
              calc (A + ((k : ℤ) + 1) ^ 2) * (L.natAbs : ℤ)
                  ≤ (2 * ((k : ℤ) + 1) ^ 2) * (L.natAbs : ℤ) := mul_le_mul_of_nonneg_right hle1 (Int.natCast_nonneg _)
                _ ≤ (2 * ((k : ℤ) + 1) ^ 2) * M_b := mul_le_mul_of_nonneg_left hle2 (by positivity)
            linarith
          have := mul_le_mul_of_nonneg_right hcoef hT_pos.le; linarith
        have h3 : -2 * T ^ 2 ≤ 4 * ((k : ℤ) + 1) ^ 2 * C - (A + L - ((k : ℤ) + 1) ^ 2) ^ 2 := by
          have hC1 : -T ^ 2 ≤ 4 * ((k : ℤ) + 1) ^ 2 * C := by
            have hca : 4 * ((k : ℤ) + 1) ^ 2 * (C.natAbs : ℤ) ≤ T := by
              have hle2 : (C.natAbs : ℤ) ≤ M_b := by dsimp [M_b]; omega
              have := mul_le_mul_of_nonneg_left hle2 (by positivity : (0 : ℤ) ≤ 4 * ((k : ℤ) + 1) ^ 2); linarith
            have hcb : -4 * ((k : ℤ) + 1) ^ 2 * (C.natAbs : ℤ) ≤ 4 * ((k : ℤ) + 1) ^ 2 * C := by
              have := mul_le_mul_of_nonneg_left hC_bd.1 (by positivity : (0 : ℤ) ≤ 4 * ((k : ℤ) + 1) ^ 2); linarith
            have hTle : T ≤ T ^ 2 := by
              have := mul_le_mul_of_nonneg_left (by omega : (1 : ℤ) ≤ T) hT_pos.le; linarith
            linarith
          have hkp_le_T : ((k : ℤ) + 1) ^ 2 + (L.natAbs : ℤ) ≤ T := by
            have h1' : (1 : ℤ) ≤ ((k : ℤ) + 1) ^ 2 := by
              have : (1 : ℤ) ≤ (k : ℤ) + 1 := by omega
              simpa using pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ 1) this 2
            have h2' : 4 * ((k : ℤ) + 1) ^ 2 * 4 ≤ 4 * ((k : ℤ) + 1) ^ 2 * M_b :=
              mul_le_mul_of_nonneg_left hMb_pos (by positivity)
            have h3' : 4 * M_b ≤ 4 * ((k : ℤ) + 1) ^ 2 * M_b := by
              have := mul_le_mul_of_nonneg_right h1' (by omega : 0 ≤ M_b); linarith
            dsimp [M_b] at h3'; linarith
          have hB1 : -T ≤ A + L - ((k : ℤ) + 1) ^ 2 := by linarith
          have hB2 : A + L - ((k : ℤ) + 1) ^ 2 ≤ T := by linarith
          have hB3 : (A + L - ((k : ℤ) + 1) ^ 2) ^ 2 ≤ T ^ 2 := by
            have hmul := mul_nonneg (by linarith : 0 ≤ T - (A + L - ((k : ℤ) + 1) ^ 2))
              (by linarith : 0 ≤ T + (A + L - ((k : ℤ) + 1) ^ 2))
            linarith [show (T - (A + L - ((k : ℤ) + 1) ^ 2)) * (T + (A + L - ((k : ℤ) + 1) ^ 2)) =
              T ^ 2 - (A + L - ((k : ℤ) + 1) ^ 2) ^ 2 by ring]
          linarith
        have hexp : 4 * ((k : ℤ) + 1) ^ 2 * (A * T ^ 2 + L * T + C) - (2 * A * T + A + L - ((k : ℤ) + 1) ^ 2) ^ 2 =
            4 * A * (((k : ℤ) + 1) ^ 2 - A) * T ^ 2 +
            4 * T * (((k : ℤ) + 1) ^ 2 * L - A * (A + L - ((k : ℤ) + 1) ^ 2)) +
            (4 * ((k : ℤ) + 1) ^ 2 * C - (A + L - ((k : ℤ) + 1) ^ 2) ^ 2) := by ring
        have hT2_pos : 0 < T ^ 2 := by positivity
        linarith

end NonSquarePoly

section OrthBasisRank3

/-- Elementary linear algebra: if `M : Fin n → Fin n → ℤ` is symmetric with `I.card ≥ 3` and
`minorDet M I ≠ 0`, and `e₁ : Fin n → ℤ` satisfies `e₁^T M e₁ ≠ 0`, then there exist
`w₁, w₂ : Fin n → ℤ` supported on `I` such that:
- `e₁^T M w₁ = 0`, `e₁^T M w₂ = 0`, `w₁^T M w₂ = 0`,
- `w₁^T M w₁ ≠ 0`, `w₂^T M w₂ ≠ 0`. -/
lemma exists_orth_pair_rank3 {n : ℕ} (M : Fin n → Fin n → ℤ) (hMsym : ∀ i j, M i j = M j i)
    (I : Finset (Fin n)) (hI_card : 3 ≤ I.card) (hI_det : minorDet M I ≠ 0)
    (hker : ∀ k : Fin n, ∀ i : Fin n, ∑ j : Fin n, M i j * kerVec M I k j = 0)
    (e₁ : Fin n → ℤ) (he₁ : ∑ i : Fin n, ∑ j : Fin n, M i j * e₁ i * e₁ j ≠ 0) :
    ∃ w₁ w₂ : Fin n → ℤ,
      (∑ i : Fin n, ∑ j : Fin n, M i j * e₁ i * w₁ j = 0) ∧
      (∑ i : Fin n, ∑ j : Fin n, M i j * e₁ i * w₂ j = 0) ∧
      (∑ i : Fin n, ∑ j : Fin n, M i j * w₁ i * w₂ j = 0) ∧
      (∑ i : Fin n, ∑ j : Fin n, M i j * w₁ i * w₁ j ≠ 0) ∧
      (∑ i : Fin n, ∑ j : Fin n, M i j * w₂ i * w₂ j ≠ 0) := by
  classical
  let B : (Fin n → ℤ) → (Fin n → ℤ) → ℤ := fun u v => ∑ i : Fin n, ∑ j : Fin n, M i j * u i * v j
  have hB_sym : ∀ u v, B u v = B v u := fun u v => by
    dsimp [B]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hMsym i j]; ring
  have hB_add_r : ∀ u v w, B u (fun j => v j + w j) = B u v + B u w := fun u v w => by
    dsimp [B]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hB_smul_r : ∀ (c : ℤ) u v, B u (fun j => c * v j) = c * B u v := fun c u v => by
    dsimp [B]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hB_smul_l : ∀ (c : ℤ) u v, B (fun i => c * u i) v = c * B u v := fun c u v => by
    rw [hB_sym, hB_smul_r, hB_sym]
  have hB_sub_r : ∀ u v w, B u (fun j => v j - w j) = B u v - B u w := fun u v w => by
    dsimp [B]; simp_rw [mul_sub, Finset.sum_sub_distrib]
  -- Projection orthogonal to a non-isotropic vector v (B v v ≠ 0): proj v x = (B v v) • x - (B v x) • v
  let proj : (Fin n → ℤ) → (Fin n → ℤ) → (Fin n → ℤ) := fun v x j => B v v * x j - B v x * v j
  have hB_proj_orth : ∀ v x, B v (proj v x) = 0 := fun v x => by
    dsimp [proj]; rw [hB_sub_r, hB_smul_r, hB_smul_r]; ring
  have hB_proj_pres : ∀ u v x, B u v = 0 → B u x = 0 → B u (proj v x) = 0 := fun u v x huv hux => by
    dsimp [proj]; rw [hB_sub_r, hB_smul_r, hB_smul_r, hux, huv]; ring
  -- Nondegeneracy on I: for any 1 or 2 vectors (v1, v2) with B v1 v1 ≠ 0, the orthogonal complement in ℤ^I
  -- contains a vector w with B w w ≠ 0!
  -- Helper: if S ⊆ ℤ^n is a subspace with all vectors in S orthogonal to e₁ and we have 2 linearly independent
  -- vectors in H = {u supported on I : B e₁ u = 0}, can B vanish identically on H?
  -- No! Because dim(H) ≥ 2 and if B|_H = 0, then M_I maps H into H^⊥ (dim ≤ 1), contradicting det(M_I) ≠ 0!
  -- Even better: project the 3 basis vectors e_{i₁}, e_{i₂}, e_{i₃} (i₁, i₂, i₃ ∈ I distinct) onto e₁^⊥!
  -- Their span in ℚ^I has dimension ≥ 2!
  have h3 : ∃ i₁ i₂ i₃ : Fin n, i₁ ∈ I ∧ i₂ ∈ I ∧ i₃ ∈ I ∧ i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₂ ≠ i₃ := by
    obtain ⟨i₁, hi₁⟩ := Finset.card_pos.mp (by omega : 0 < I.card)
    have hc2 : 2 ≤ (I.erase i₁).card := by rw [Finset.card_erase_of_mem hi₁]; omega
    obtain ⟨i₂, hi₂'⟩ := Finset.card_pos.mp (by omega : 0 < (I.erase i₁).card)
    have hc3 : 1 ≤ ((I.erase i₁).erase i₂).card := by rw [Finset.card_erase_of_mem hi₂']; omega
    obtain ⟨i₃, hi₃'⟩ := Finset.card_pos.mp (by omega : 0 < ((I.erase i₁).erase i₂).card)
    obtain ⟨h21, hi₂⟩ := Finset.mem_erase.mp hi₂'
    obtain ⟨h32, hi₃''⟩ := Finset.mem_erase.mp hi₃'
    obtain ⟨h31, hi₃⟩ := Finset.mem_erase.mp hi₃''
    exact ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, h21.symm, h31.symm, h32.symm⟩
  -- Nondegeneracy helper: if u : Fin n → ℤ is supported on I and u ≠ 0, then ∃ j ∈ I, B u e_j ≠ 0!
  have hnondeg_I : ∀ u : Fin n → ℤ, (∀ k, k ∉ I → u k = 0) → (∃ i ∈ I, u i ≠ 0) →
      ∃ j ∈ I, B u (fun k => if k = j then 1 else 0) ≠ 0 := by
    intro u hu_out ⟨i₀, hi₀, hui₀⟩
    by_contra hall; push Not at hall
    let uI : I → ℚ := fun i => (u i.1 : ℚ)
    have huI_ne : uI ≠ 0 := fun h0 => hui₀ (by
      have := congrFun h0 ⟨i₀, hi₀⟩; dsimp [uI] at this; exact_mod_cast this)
    have huI_ker : (Matrix.of (fun i j : I => (M i.1 j.1 : ℚ))).mulVec uI = 0 := by
      funext j
      simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply, uI]
      have hj := hall j.1 j.2
      dsimp [B] at hj
      have hj' : ∑ i : Fin n, M i j.1 * u i = 0 := by
        simpa [Finset.sum_ite_eq'] using hj
      have hsub : ∑ i : Fin n, (M i j.1 : ℚ) * (u i : ℚ) = ∑ i : I, (M j.1 i.1 : ℚ) * (u i.1 : ℚ) := by
        rw [show ∑ i : Fin n, (M i j.1 : ℚ) * (u i : ℚ) = ∑ i ∈ I, (M i j.1 : ℚ) * (u i : ℚ) from
          (Finset.sum_subset (Finset.subset_univ _) (fun i _ hi => by simp [hu_out i hi])).symm,
          ← Finset.sum_coe_sort I]
        refine Finset.sum_congr rfl fun i _ => by rw [hMsym j.1 i.1]
      rw [← hsub]; exact_mod_cast hj'
    have hdetQ : (Matrix.of (fun i j : I => (M i.1 j.1 : ℚ))).det ≠ 0 := by
      have hmap : Matrix.of (fun i j : I => (M i.1 j.1 : ℚ)) = (Int.castRingHom ℚ).mapMatrix (minorMat M I) := rfl
      rw [hmap, ← RingHom.map_det]; exact Int.cast_ne_zero.mpr hI_det
    exact hdetQ (Matrix.exists_mulVec_eq_zero_iff.mp ⟨uI, huI_ne, huI_ker⟩)
  -- Step 1: Find w₁ with B e₁ w₁ = 0 and B w₁ w₁ ≠ 0!
  -- Look at all p_i := proj e₁ e_i (i ∈ I). Every p_i has B e₁ p_i = 0.
  -- If B p_i p_i = 0 for all i ∈ I AND B (p_i + p_j) (p_i + p_j) = 0 for all i, j ∈ I,
  -- then B p_i p_j = 0 for all i, j ∈ I!
  -- That means for every i ∈ I, B p_i (B e₁ e₁ • e_j - B e₁ e_j • e₁) = 0, so B p_i e_j = 0 for ALL j ∈ I!
  -- Wait: p_i might have support outside I (from e₁), so instead of proj e₁ e_i, work with u supported on I
  -- directly: u_{i,j} = (B e₁ e_j) • e_i - (B e₁ e_i) • e_j IS SUPPORTED ON I AND HAS B e₁ u_{i,j} = 0!!
  let e_vec : Fin n → (Fin n → ℤ) := fun i k => if k = i then 1 else 0
  let u_pair : Fin n → Fin n → (Fin n → ℤ) := fun i j k =>
    B e₁ (e_vec j) * e_vec i k - B e₁ (e_vec i) * e_vec j k
  have hu_pair_orth : ∀ i j, B e₁ (u_pair i j) = 0 := fun i j => by
    dsimp [u_pair]; rw [hB_sub_r, hB_smul_r, hB_smul_r]; ring
  have hu_pair_supp : ∀ i ∈ I, ∀ j ∈ I, ∀ k, k ∉ I → u_pair i j k = 0 := fun i hi j hj k hk => by
    have hki : k ≠ i := fun h => hk (h ▸ hi)
    have hkj : k ≠ j := fun h => hk (h ▸ hj)
    simp [u_pair, e_vec, hki, hkj]
  -- Step 1: ∃ w₁ supported on I, B e₁ w₁ = 0 ∧ B w₁ w₁ ≠ 0
  have hw₁_ex : ∃ w₁ : Fin n → ℤ, (∀ k, k ∉ I → w₁ k = 0) ∧ B e₁ w₁ = 0 ∧ B w₁ w₁ ≠ 0 := by
    by_contra hall; push Not at hall
    -- Every u ∈ H_I = {u supported on I : B e₁ u = 0} has B u u = 0, hence by polarization B u v = 0 for all u, v ∈ H_I!
    have hB_H0 : ∀ u v : Fin n → ℤ, (∀ k, k ∉ I → u k = 0) → (∀ k, k ∉ I → v k = 0) →
        B e₁ u = 0 → B e₁ v = 0 → B u v = 0 := by
      intro u v hu hv heu hev
      have h1 := hall u hu heu
      have h2 := hall v hv hev
      have h3 := hall (fun k => u k + v k) (fun k hk => by simp [hu k hk, hv k hk]) (by rw [hB_add_r, heu, hev, add_zero])
      have hexp : B (fun k => u k + v k) (fun k => u k + v k) = B u u + 2 * B u v + B v v := by
        rw [hB_add_r, hB_sym (fun k => u k + v k) u, hB_sym (fun k => u k + v k) v, hB_add_r, hB_add_r, hB_sym v u]; ring
      rw [hexp, h1, h2] at h3; linarith
    obtain ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, h12, h13, h23⟩ := h3
    by_cases h0 : ∀ i ∈ I, B e₁ (e_vec i) = 0
    · obtain ⟨j, hj, hne⟩ := hnondeg_I (e_vec i₁) (fun k hk => by simp [e_vec, show k ≠ i₁ from fun h => hk (h ▸ hi₁)])
        ⟨i₁, hi₁, by simp [e_vec]⟩
      exact hne (hB_H0 (e_vec i₁) (e_vec j) (fun k hk => by simp [e_vec, show k ≠ i₁ from fun h => hk (h ▸ hi₁)])
        (fun k hk => by simp [e_vec, show k ≠ j from fun h => hk (h ▸ hj)]) (h0 i₁ hi₁) (h0 j hj))
    · push Not at h0
      obtain ⟨j₀, hj₀, hBej₀⟩ := h0
      -- Pick two distinct a, b ∈ I \ {j₀}
      have hc : 2 ≤ (I.erase j₀).card := by rw [Finset.card_erase_of_mem hj₀]; omega
      obtain ⟨a, ha'⟩ := Finset.card_pos.mp (by omega : 0 < (I.erase j₀).card)
      have hc2 : 1 ≤ ((I.erase j₀).erase a).card := by rw [Finset.card_erase_of_mem ha']; omega
      obtain ⟨b, hb'⟩ := Finset.card_pos.mp (by omega : 0 < ((I.erase j₀).erase a).card)
      obtain ⟨haj₀, ha⟩ := Finset.mem_erase.mp ha'
      obtain ⟨hba, hb''⟩ := Finset.mem_erase.mp hb'
      obtain ⟨hbj₀, hb⟩ := Finset.mem_erase.mp hb''
      let ua := u_pair a j₀
      let ub := u_pair b j₀
      -- Form linear combination w = (B ub (e_vec j₀)) • ua - (B ua (e_vec j₀)) • ub ∈ H_I!
      -- Then B w (e_vec j₀) = 0 AND for every j ∈ I, B w (u_pair j j₀) = 0, so B w (e_vec j) = 0 for ALL j ∈ I!
      let w : Fin n → ℤ := fun k => B ub (e_vec j₀) * ua k - B ua (e_vec j₀) * ub k
      have hw_supp : ∀ k, k ∉ I → w k = 0 := fun k hk => by
        simp [w, ua, ub, hu_pair_supp a ha j₀ hj₀ k hk, hu_pair_supp b hb j₀ hj₀ k hk]
      have hw_orth : B e₁ w = 0 := by
        dsimp [w]; rw [hB_sub_r, hB_smul_r, hB_smul_r, hu_pair_orth, hu_pair_orth]; ring
      have hw_j0 : B w (e_vec j₀) = 0 := by
        rw [hB_sym w (e_vec j₀)]; dsimp [w]; rw [hB_sub_r, hB_smul_r, hB_smul_r, hB_sym (e_vec j₀) ua, hB_sym (e_vec j₀) ub]; ring
      have hw_all : ∀ j ∈ I, B w (e_vec j) = 0 := by
        intro j hj
        have h1 : B w (u_pair j j₀) = 0 :=
          hB_H0 w (u_pair j j₀) hw_supp (hu_pair_supp j hj j₀ hj₀) hw_orth (hu_pair_orth j j₀)
        dsimp [u_pair] at h1
        rw [hB_sub_r, hB_smul_r, hB_smul_r, hw_j0, mul_zero, sub_zero] at h1
        exact (mul_eq_zero.mp h1).resolve_left hBej₀
      -- Therefore w = 0 on I by hnondeg_I!
      have hw_zero_a : w a = 0 := by
        by_contra hne; obtain ⟨j, hj, hjne⟩ := hnondeg_I w hw_supp ⟨a, ha, hne⟩; exact hjne (hw_all j hj)
      have hw_zero_b : w b = 0 := by
        by_contra hne; obtain ⟨j, hj, hjne⟩ := hnondeg_I w hw_supp ⟨b, hb, hne⟩; exact hjne (hw_all j hj)
      have hua_a : ua a = B e₁ (e_vec j₀) := by simp [ua, u_pair, e_vec, haj₀]
      have hub_a : ub a = 0 := by simp [ub, u_pair, e_vec, hba.symm, haj₀]
      have hua_b : ua b = 0 := by simp [ua, u_pair, e_vec, hba, hbj₀]
      have hub_b : ub b = B e₁ (e_vec j₀) := by simp [ub, u_pair, e_vec, hbj₀]
      rw [show w a = B ub (e_vec j₀) * B e₁ (e_vec j₀) by dsimp [w]; rw [hua_a, hub_a]; ring] at hw_zero_a
      rw [show w b = -(B ua (e_vec j₀) * B e₁ (e_vec j₀)) by dsimp [w]; rw [hua_b, hub_b]; ring] at hw_zero_b
      have hBub : B ub (e_vec j₀) = 0 := (mul_eq_zero.mp hw_zero_a).resolve_right hBej₀
      have hBua : B ua (e_vec j₀) = 0 := (mul_eq_zero.mp (neg_eq_zero.mp hw_zero_b)).resolve_right hBej₀
      -- Then B ua (e_vec j) = 0 for all j ∈ I, contradicting ua a = B e₁ (e_vec j₀) ≠ 0!
      obtain ⟨j, hj, hjne⟩ := hnondeg_I ua (hu_pair_supp a ha j₀ hj₀) ⟨a, ha, by rw [hua_a]; exact hBej₀⟩
      have h1 : B ua (u_pair j j₀) = 0 :=
        hB_H0 ua (u_pair j j₀) (hu_pair_supp a ha j₀ hj₀) (hu_pair_supp j hj j₀ hj₀) (hu_pair_orth a j₀) (hu_pair_orth j j₀)
      dsimp [u_pair] at h1
      rw [hB_sub_r, hB_smul_r, hB_smul_r, hBua, mul_zero, sub_zero] at h1
      exact hjne ((mul_eq_zero.mp h1).resolve_left hBej₀)
  obtain ⟨w₁, hw₁_supp, hw₁_e1, hw₁_ne⟩ := hw₁_ex
  -- Step 2: Find w₂ supported on I with B e₁ w₂ = 0, B w₁ w₂ = 0, and B w₂ w₂ ≠ 0!
  -- Every v = proj w₁ (u_pair i j) (i, j ∈ I) is supported on I and satisfies B e₁ v = 0 ∧ B w₁ v = 0!
  -- Suppose for contradiction B v v = 0 for all such v (hence B v₁ v₂ = 0 for all v₁, v₂ in H₂ = {v supported on I : B e₁ v = 0 ∧ B w₁ v = 0}).
  have hw₂_ex : ∃ w₂ : Fin n → ℤ, (∀ k, k ∉ I → w₂ k = 0) ∧ B e₁ w₂ = 0 ∧ B w₁ w₂ = 0 ∧ B w₂ w₂ ≠ 0 := by
    by_contra hall; push Not at hall
    -- Pick a nonzero vector v₀ supported on I with B e₁ v₀ = 0 ∧ B w₁ v₀ = 0!
    -- Since I.card ≥ 3, pick i₁, i₂, i₃ ∈ I distinct. Consider the 3 vectors v_m = proj w₁ (e_vec i_m) (m = 1,2,3)?
    -- No, we need B e₁ v = 0 ∧ B w₁ v = 0 AND v supported on I.
    -- Form 3 linear combinations of e_{i₁}, e_{i₂}, e_{i₃} orthogonal to e₁ and w₁ (2 equations in 3 unknowns)!
    obtain ⟨i₁, i₂, i₃, hi₁, hi₂, hi₃, h12, h13, h23⟩ := h3
    let a1 := B e₁ (e_vec i₁); let a2 := B e₁ (e_vec i₂); let a3 := B e₁ (e_vec i₃)
    let b1 := B w₁ (e_vec i₁); let b2 := B w₁ (e_vec i₂); let b3 := B w₁ (e_vec i₃)
    -- Cross product (c₁, c₂, c₃) = (a₂ b₃ - a₃ b₂, a₃ b₁ - a₁ b₃, a₁ b₂ - a₂ b₁)
    let c1 := a2 * b3 - a3 * b2
    let c2 := a3 * b1 - a1 * b3
    let c3 := a1 * b2 - a2 * b1
    let v₀ : Fin n → ℤ := fun k => c1 * e_vec i₁ k + c2 * e_vec i₂ k + c3 * e_vec i₃ k
    -- If (c1, c2, c3) = (0, 0, 0), then rows (a1, a2, a3) and (b1, b2, b3) are proportional;
    -- pick a nonzero (d1, d2, d3) orthogonal to both!
    have hex_nz : ∃ v : Fin n → ℤ, (∀ k, k ∉ I → v k = 0) ∧ (∃ i ∈ I, v i ≠ 0) ∧ B e₁ v = 0 ∧ B w₁ v = 0 := by
      by_cases hc : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0
      · refine ⟨v₀, fun k hk => ?_, ?_, ?_, ?_⟩
        · have h1 : k ≠ i₁ := fun h => hk (h ▸ hi₁)
          have h2 : k ≠ i₂ := fun h => hk (h ▸ hi₂)
          have h3' : k ≠ i₃ := fun h => hk (h ▸ hi₃)
          simp [v₀, e_vec, h1, h2, h3']
        · rcases hc with h | h | h
          · exact ⟨i₁, hi₁, by simp [v₀, e_vec, h12, h13, h]⟩
          · exact ⟨i₂, hi₂, by simp [v₀, e_vec, h12.symm, h23, h]⟩
          · exact ⟨i₃, hi₃, by simp [v₀, e_vec, h13.symm, h23.symm, h]⟩
        · dsimp [v₀]; rw [hB_add_r, hB_add_r, hB_smul_r, hB_smul_r, hB_smul_r]
          change c1 * a1 + c2 * a2 + c3 * a3 = 0; dsimp [c1, c2, c3]; ring
        · dsimp [v₀]; rw [hB_add_r, hB_add_r, hB_smul_r, hB_smul_r, hB_smul_r]
          change c1 * b1 + c2 * b2 + c3 * b3 = 0; dsimp [c1, c2, c3]; ring
      · push Not at hc
        by_cases ha1 : a1 ≠ 0
        · refine ⟨fun k => a2 * e_vec i₁ k - a1 * e_vec i₂ k,
            fun k hk => by simp [e_vec, show k ≠ i₁ from fun h => hk (h ▸ hi₁), show k ≠ i₂ from fun h => hk (h ▸ hi₂)],
            ⟨i₂, hi₂, by simp [e_vec, h12.symm, ha1]⟩,
            by rw [hB_sub_r, hB_smul_r, hB_smul_r]; change a2 * a1 - a1 * a2 = 0; ring,
            by rw [hB_sub_r, hB_smul_r, hB_smul_r]; change a2 * b1 - a1 * b2 = 0; linarith [hc.2.2]⟩
        · push Not at ha1
          by_cases hb1 : b1 ≠ 0
          · refine ⟨fun k => b2 * e_vec i₁ k - b1 * e_vec i₂ k,
              fun k hk => by simp [e_vec, show k ≠ i₁ from fun h => hk (h ▸ hi₁), show k ≠ i₂ from fun h => hk (h ▸ hi₂)],
              ⟨i₂, hi₂, by simp [e_vec, h12.symm, hb1]⟩,
              by
                rw [hB_sub_r, hB_smul_r, hB_smul_r]; change b2 * a1 - b1 * a2 = 0
                have hc3 : a1 * b2 - a2 * b1 = 0 := hc.2.2
                rw [ha1] at hc3 ⊢; linarith,
              by rw [hB_sub_r, hB_smul_r, hB_smul_r]; change b2 * b1 - b1 * b2 = 0; ring⟩
          · push Not at hb1
            exact ⟨e_vec i₁, fun k hk => by simp [e_vec, show k ≠ i₁ from fun h => hk (h ▸ hi₁)],
              ⟨i₁, hi₁, by simp [e_vec]⟩, ha1, hb1⟩
    obtain ⟨v, hv_supp, hv_nz, hv_e1, hv_w1⟩ := hex_nz
    -- Now for EVERY j ∈ I, let u_j := proj w₁ (proj e₁ (e_vec j)) — WAIT: u_j is NOT supported on I if e₁ isn't!
    -- Even better: for EVERY j ∈ I, compute B v (e_vec j)!
    -- Look at z_j := B e₁ e₁ * B w₁ w₁ • e_vec j - (B e₁ (e_vec j) * B w₁ w₁) • e₁ - (B w₁ (e_vec j) * B e₁ e₁) • w₁!
    -- Notice B v z_j = B e₁ e₁ * B w₁ w₁ * B v (e_vec j) (since B v e₁ = B v w₁ = 0)!
    -- Wait: we only know hall for vectors SUPPORTED ON I!
    -- For ANY j ∈ I, does proj w₁ (u_pair j j₀) live in H₂ (supported on I)? YES!
    -- Let's check: for any u supported on I with B e₁ u = 0, proj w₁ u IS supported on I (since w₁ is!) AND has B e₁ (proj w₁ u) = 0 ∧ B w₁ (proj w₁ u) = 0!
    -- So by polarization on H₂, B v (proj w₁ u) = 0 for EVERY u supported on I with B e₁ u = 0!
    have hB_v_H2 : ∀ u : Fin n → ℤ, (∀ k, k ∉ I → u k = 0) → B e₁ u = 0 → B w₁ u = 0 → B v u = 0 := by
      intro u hu hue huw
      have h1 := hall v hv_supp hv_e1 hv_w1
      have h2 := hall u hu hue huw
      have h3 := hall (fun k => v k + u k) (fun k hk => by simp [hv_supp k hk, hu k hk])
        (by rw [hB_add_r, hv_e1, hue, add_zero]) (by rw [hB_add_r, hv_w1, huw, add_zero])
      have hexp : B (fun k => v k + u k) (fun k => v k + u k) = B v v + 2 * B v u + B u u := by
        rw [hB_add_r, hB_sym (fun k => v k + u k) v, hB_sym (fun k => v k + u k) u, hB_add_r, hB_add_r, hB_sym u v]; ring
      rw [hexp, h1, h2] at h3; linarith
    have hB_v_H1 : ∀ u : Fin n → ℤ, (∀ k, k ∉ I → u k = 0) → B e₁ u = 0 → B v u = 0 := by
      intro u hu hue
      have h1 := hB_v_H2 (proj w₁ u) (fun k hk => by simp [proj, hu k hk, hw₁_supp k hk])
        (hB_proj_pres e₁ w₁ u hw₁_e1 hue) (hB_proj_orth w₁ u)
      dsimp [proj] at h1
      rw [hB_sub_r, hB_smul_r, hB_smul_r, hB_sym v w₁, hv_w1, mul_zero, sub_zero] at h1
      exact (mul_eq_zero.mp h1).resolve_left hw₁_ne
    by_cases h0 : ∀ j ∈ I, B e₁ (e_vec j) = 0
    · obtain ⟨j, hj, hjne⟩ := hnondeg_I v hv_supp hv_nz
      exact hjne (hB_v_H1 (e_vec j) (fun k hk => by simp [e_vec, show k ≠ j from fun h => hk (h ▸ hj)]) (h0 j hj))
    · push Not at h0
      obtain ⟨j₀, hj₀, hBej₀⟩ := h0
      -- Then for ALL j ∈ I, B e₁ (e_vec j₀) * B v (e_vec j) = B e₁ (e_vec j) * B v (e_vec j₀)!
      -- Wait: e₁ might NOT be supported on I, so define e₁_I = projection of e₁ onto I!
      -- Even simpler: B (B e₁ (e_vec j₀) • v - B v (e_vec j₀) • e₁) (e_vec j) = 0 for all j ∈ I,
      -- AND wait: B e₁ v = 0, so take B (e₁_I) ... actually we can just dot with e₁!
      -- No: we only know B (e_vec j) for j ∈ I!
      -- Let e₁_proj be the unique vector in ℚ^I with M_I * e₁_proj = (M e₁)_I; then e₁ - e₁_proj ∈ ker(M),
      -- so B (e₁_proj) u = B e₁ u for ALL u!
      -- Explicitly in ℤ: e₁_I j := Δ * e₁ j - ∑ k ∉ I, e₁ k * kerVec M I k j!
      -- WAIT A SECOND: we don't have hker here (only minorDet M I ≠ 0)!
      -- No problem! Compute B v (e₁_I) using minorMat M I adjugate!
      let Δ : ℤ := minorDet M I
      let e₁_I : Fin n → ℤ := fun j =>
        Δ * e₁ j - ∑ k : Fin n, if k ∈ I then 0 else e₁ k * kerVec M I k j
      have he₁I_supp : ∀ k, k ∉ I → e₁_I k = 0 := fun k hk => by
        dsimp [e₁_I]; rw [Finset.sum_eq_single k]
        · simp [hk, kerVec, Δ]; ring
        · intro r _ hrk; by_cases hr : r ∈ I <;> simp [hr, kerVec, hrk.symm, hk]
        · intro h; exact absurd (Finset.mem_univ k) h
      have he₁I_B_any : ∀ u : Fin n → ℤ, B e₁_I u = Δ * B e₁ u := by
        intro u
        have hMe1I : ∀ i : Fin n, ∑ j : Fin n, M i j * e₁_I j = Δ * ∑ j : Fin n, M i j * e₁ j := by
          intro i; dsimp [e₁_I]; simp_rw [mul_sub, Finset.sum_sub_distrib]
          have h1 : ∑ j : Fin n, M i j * (Δ * e₁ j) = Δ * ∑ j : Fin n, M i j * e₁ j := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
          have h2 : ∑ j : Fin n, M i j * (∑ k : Fin n, if k ∈ I then 0 else e₁ k * kerVec M I k j) = 0 := by
            simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
            apply Finset.sum_eq_zero; intro k _
            by_cases hk : k ∈ I
            · simp [hk]
            · simp only [hk, ↓reduceIte]
              have : ∑ j : Fin n, M i j * (e₁ k * kerVec M I k j) = e₁ k * ∑ j : Fin n, M i j * kerVec M I k j := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              rw [this, hker k i, mul_zero]
          rw [h1, h2, sub_zero]
        dsimp [B]
        calc ∑ i : Fin n, ∑ j : Fin n, M i j * e₁_I i * u j
            = ∑ j : Fin n, u j * ∑ i : Fin n, M j i * e₁_I i := by
              rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by rw [hMsym i j]; ring
          _ = ∑ j : Fin n, u j * (Δ * ∑ i : Fin n, M j i * e₁ i) := by
              refine Finset.sum_congr rfl fun j _ => by rw [hMe1I j]
          _ = Δ * ∑ i : Fin n, ∑ j : Fin n, M i j * e₁ i * u j := by
              simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [hMsym i j]; ring
      let w : Fin n → ℤ := fun k => (Δ * B e₁ (e_vec j₀)) * v k - B v (e_vec j₀) * e₁_I k
      have hw_supp : ∀ k, k ∉ I → w k = 0 := fun k hk => by simp [w, hv_supp k hk, he₁I_supp k hk]
      have hw_all : ∀ j ∈ I, B w (e_vec j) = 0 := by
        intro j hj
        have h1 : B v (u_pair j j₀) = 0 :=
          hB_v_H1 (u_pair j j₀) (hu_pair_supp j hj j₀ hj₀) (hu_pair_orth j j₀)
        dsimp [u_pair] at h1
        rw [hB_sub_r, hB_smul_r, hB_smul_r] at h1
        dsimp [w]; rw [hB_sym, hB_sub_r, hB_smul_r, hB_smul_r, hB_sym (e_vec j) v, hB_sym (e_vec j) e₁_I, he₁I_B_any]
        linear_combination Δ * h1
      have hw_zero : ∀ k ∈ I, w k = 0 := by
        intro k hk; by_contra hne
        obtain ⟨j, hj, hjne⟩ := hnondeg_I w hw_supp ⟨k, hk, hne⟩
        exact hjne (hw_all j hj)
      have hB_e1_w : B e₁ w = 0 := by
        dsimp [B]; apply Finset.sum_eq_zero; intro i _; apply Finset.sum_eq_zero; intro j _
        by_cases hj : j ∈ I
        · rw [hw_zero j hj, mul_zero]
        · rw [hw_supp j hj, mul_zero]
      have hBe1_w_val : B e₁ w = -(B v (e_vec j₀) * (Δ * B e₁ e₁)) := by
        dsimp [w]; rw [hB_sub_r, hB_smul_r, hB_smul_r, hv_e1, mul_zero, zero_sub, hB_sym e₁ e₁_I, he₁I_B_any]
      rw [hBe1_w_val, neg_eq_zero] at hB_e1_w
      have hBv_j0 : B v (e_vec j₀) = 0 :=
        (mul_eq_zero.mp hB_e1_w).resolve_right (mul_ne_zero hI_det he₁)
      -- Then B v (e_vec j) = 0 for ALL j ∈ I, contradicting hnondeg_I!
      obtain ⟨j, hj, hjne⟩ := hnondeg_I v hv_supp hv_nz
      have h1 : B v (u_pair j j₀) = 0 :=
        hB_v_H1 (u_pair j j₀) (hu_pair_supp j hj j₀ hj₀) (hu_pair_orth j j₀)
      dsimp [u_pair] at h1
      rw [hB_sub_r, hB_smul_r, hB_smul_r, hBv_j0, mul_zero, sub_zero] at h1
      exact hjne ((mul_eq_zero.mp h1).resolve_left hBej₀)
  obtain ⟨w₂, _, hw₂_e1, hw₂_w1, hw₂_ne⟩ := hw₂_ex
  exact ⟨w₁, w₂, hw₁_e1, hw₂_e1, hw₂_w1, hw₁_ne, hw₂_ne⟩

end OrthBasisRank3

section Rank3Lift

/-- `2 ∣ e^T M e` for any integer vector `e` and `M = quadMat p` (since diagonal entries of `quadMat p` are even). -/
lemma two_dvd_quadMat_form (p : QuadInput) (e : Fin p.1 → ℤ) :
    2 ∣ (∑ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * e i * e j) := by
  have h1 : ∑ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * e i * e j =
      (∑ i : Fin p.1, quadMat p i i * e i ^ 2) +
      2 * (∑ i : Fin p.1, ∑ j : Fin p.1, if i.1 < j.1 then quadMat p i j * e i * e j else 0) := by
    have hsplit : ∀ i j : Fin p.1,
        quadMat p i j * e i * e j =
        (if i = j then quadMat p i i * e i ^ 2 else 0) +
        (if i.1 < j.1 then quadMat p i j * e i * e j else 0) +
        (if j.1 < i.1 then quadMat p j i * e j * e i else 0) := by
      intro i j
      by_cases hij : i = j
      · subst hij; simp; ring
      · rcases lt_or_gt_of_ne (fun h => hij (Fin.ext h)) with hlt | hgt
        · simp [hij, hlt, not_lt.mpr hlt.le]
        · rw [if_neg hij, if_neg (not_lt.mpr hgt.le), if_pos hgt, quadMat_symm p i j]; ring
    trans ∑ i : Fin p.1, ∑ j : Fin p.1,
        ((if i = j then quadMat p i i * e i ^ 2 else 0) +
         (if i.1 < j.1 then quadMat p i j * e i * e j else 0) +
         (if j.1 < i.1 then quadMat p j i * e j * e i else 0))
    · exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => hsplit i j
    simp_rw [Finset.sum_add_distrib]
    have hdiag : ∑ i : Fin p.1, ∑ j : Fin p.1, (if i = j then quadMat p i i * e i ^ 2 else 0) =
        ∑ i : Fin p.1, quadMat p i i * e i ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single i]
      · rw [if_pos rfl]
      · intro j _ hj; rw [if_neg (Ne.symm hj)]
      · intro h; exact absurd (Finset.mem_univ i) h
    have hsym : ∑ i : Fin p.1, ∑ j : Fin p.1, (if j.1 < i.1 then quadMat p j i * e j * e i else 0) =
        ∑ i : Fin p.1, ∑ j : Fin p.1, (if i.1 < j.1 then quadMat p i j * e i * e j else 0) := by
      rw [Finset.sum_comm]
    rw [hdiag, hsym]; ring
  rw [h1]
  refine dvd_add (Finset.dvd_sum fun i _ => dvd_mul_of_dvd_left (two_dvd_quadMat_diag p i) _) (dvd_mul_right 2 _)

/-- Lifting a rank ≥ 3 quadratic `p` (`I.card ≥ 3`, `minorDet M I ≠ 0`, `ℓ ∈ col(M)`) given a
smooth `ℚ`-point `x_Q` and smooth local solutions at every prime `q ∉ SList`. -/
theorem exists_prime_lift_rank3 (p : QuadInput) (I : Finset (Fin p.1))
    (hI_card : 3 ≤ I.card) (hI_det : minorDet (quadMat p) I ≠ 0)
    (hker : ∀ k : Fin p.1, ∀ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * kerVec (quadMat p) I k j = 0)
    (hin : ∀ k : Fin p.1, ∑ j : Fin p.1, quadLin p j * kerVec (quadMat p) I k j = 0)
    (x_Q : Fin p.1 → ℚ) (hx_Q : quadEval p 1 x_Q = 0)
    (hsmooth : ∃ j : Fin p.1, ∑ r : Fin p.1, (quadMat p j r : ℚ) * x_Q r + (quadLin p j : ℚ) ≠ 0)
    (SList : List ℕ) (hSList : ∀ q ∈ SList, q.Prime ∧ Odd q)
    (F : List (ℕ × ℕ)) (hF : ∀ pr ∈ F, pr.1.Prime ∧ Odd pr.2 ∧ pr.1 ∉ SList)
    (hloc : ∀ q : ℕ, q.Prime → q ∉ SList →
      ∃ (k : ℕ) (z : Fin p.1 → ℤ) (j : Fin p.1),
        ((q : ℤ) ^ (2 * k + 1)) ∣ quadEvalInt p z ∧
        ¬ ((q : ℤ) ^ (k + 1)) ∣ (∑ r : Fin p.1, quadMat p j r * z r + quadLin p j))
    (N_bound : ℕ) :
    ∃ (q : ℕ), q.Prime ∧ Odd q ∧ N_bound < q ∧
      (∀ pr ∈ F, ∃ r : ZMod pr.1, r ^ pr.2 = (q : ZMod pr.1)) ∧
      quadSol (Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' ({q} ∪ (SList.toFinset : Set ℕ)))) p := by
  classical
  let Bf : (Fin p.1 → ℤ) → (Fin p.1 → ℤ) → ℤ := fun u v =>
    ∑ i : Fin p.1, ∑ j : Fin p.1, quadMat p i j * u i * v j
  have hBf_sym : ∀ u v, Bf u v = Bf v u := fun u v => by
    dsimp [Bf]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by rw [quadMat_symm p i j]; ring
  have hBf_add_r : ∀ u v w, Bf u (fun j => v j + w j) = Bf u v + Bf u w := fun u v w => by
    dsimp [Bf]; simp_rw [mul_add, Finset.sum_add_distrib]
  have hBf_sub_r : ∀ u v w, Bf u (fun j => v j - w j) = Bf u v - Bf u w := fun u v w => by
    dsimp [Bf]; simp_rw [mul_sub, Finset.sum_sub_distrib]
  have hBf_smul_r : ∀ (c : ℤ) u v, Bf u (fun j => c * v j) = c * Bf u v := fun c u v => by
    dsimp [Bf]; simp_rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  -- 1. Clear denominators of x_Q
  let B : ℕ := ∏ i : Fin p.1, (x_Q i).den
  have hB_pos : 0 < B := Finset.prod_pos fun i _ => (x_Q i).pos
  have hB_neQ : (B : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hB_pos.ne'
  let y_Q : Fin p.1 → ℤ := fun i => (x_Q i).num * ((Nat.div B (x_Q i).den : ℕ) : ℤ)
  have hyQ_eq : ∀ i : Fin p.1, (y_Q i : ℚ) = (B : ℚ) * x_Q i := by
    intro i; dsimp [y_Q]
    have hdvd : (x_Q i).den ∣ B := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
    have hmul : (x_Q i).den * Nat.div B (x_Q i).den = B := Nat.mul_div_cancel' hdvd
    have h1 := Rat.mul_den_eq_num (x_Q i)
    have h2 : ((x_Q i).den : ℚ) * ((Nat.div B (x_Q i).den : ℕ) : ℚ) = (B : ℚ) := by exact_mod_cast hmul
    rw [Int.cast_mul, Int.cast_natCast]; linear_combination ((Nat.div B (x_Q i).den : ℕ) : ℚ) * h1.symm + x_Q i * h2
  -- Integer gradient g_Q = B * gradQ p x_Q
  let g_Q : Fin p.1 → ℤ := fun j => ∑ r : Fin p.1, quadMat p j r * y_Q r + (B : ℤ) * quadLin p j
  have hgQ_eq : ∀ j : Fin p.1, (g_Q j : ℚ) = (B : ℚ) * (∑ r : Fin p.1, (quadMat p j r : ℚ) * x_Q r + (quadLin p j : ℚ)) := by
    intro j; dsimp [g_Q]; push_cast; simp_rw [hyQ_eq, mul_add, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun r _ => by ring
  obtain ⟨j_s, hj_s⟩ := hsmooth
  have hgQ_js : g_Q j_s ≠ 0 := fun h0 => hj_s (by
    have h1 := hgQ_eq j_s; rw [h0, Int.cast_zero] at h1
    exact (mul_eq_zero.mp h1.symm).resolve_left hB_neQ)
  -- 2. CRT over P_0 = primes dividing 2 * B * (F.map fst).prod outside SList
  have hF_prod_pos : 0 < (F.map Prod.fst).prod := by
    apply List.prod_pos; intro r hr; obtain ⟨pr, hpr, rfl⟩ := List.mem_map.mp hr; exact (hF pr hpr).1.pos
  let B_0 : ℕ := 2 * B * (F.map Prod.fst).prod
  have hB0_pos : 0 < B_0 := by positivity
  let P_0 : List ℕ := (B_0.primeFactors.filter (fun q => q ∉ SList)).toList
  have hP0_nd : P_0.Nodup := Finset.nodup_toList _
  have hP0_mem : ∀ q, q ∈ P_0 ↔ q.Prime ∧ q ∣ B_0 ∧ q ∉ SList := fun q => by
    simp only [P_0, Finset.mem_toList, Finset.mem_filter, Nat.mem_primeFactors, ne_eq,
      hB0_pos.ne', not_false_eq_true, and_true, and_assoc]
  let kq_of : ℕ → ℕ := fun q => if hq : q ∈ P_0 then (hloc q ((hP0_mem q).mp hq).1 ((hP0_mem q).mp hq).2.2).choose else 0
  let zq_of : ℕ → (Fin p.1 → ℤ) := fun q =>
    if hq : q ∈ P_0 then (hloc q ((hP0_mem q).mp hq).1 ((hP0_mem q).mp hq).2.2).choose_spec.choose else 0
  let jq_of : ℕ → Fin p.1 := fun q =>
    if hq : q ∈ P_0 then (hloc q ((hP0_mem q).mp hq).1 ((hP0_mem q).mp hq).2.2).choose_spec.choose_spec.choose else j_s
  have hloc_spec : ∀ q (hq : q ∈ P_0),
      ((q : ℤ) ^ (2 * kq_of q + 1)) ∣ quadEvalInt p (zq_of q) ∧
      ¬ ((q : ℤ) ^ (kq_of q + 1)) ∣ (∑ r : Fin p.1, quadMat p (jq_of q) r * zq_of q r + quadLin p (jq_of q)) := by
    intro q hq; simp only [kq_of, zq_of, jq_of, hq, ↓reduceDIte]
    exact (hloc q ((hP0_mem q).mp hq).1 ((hP0_mem q).mp hq).2.2).choose_spec.choose_spec.choose_spec
  have hpw_P0 : ∀ (e : ℕ → ℕ) (f : ℕ → (Fin p.1 → ℤ)),
      (P_0.map fun q => (f q, q ^ e q)).Pairwise (fun x y => Nat.Coprime x.2 y.2) := by
    intro e f; rw [List.pairwise_map]
    have hsub : ∀ l : List ℕ, l.Nodup → (∀ q ∈ l, q.Prime) →
        l.Pairwise (fun q1 q2 => Nat.Coprime (q1 ^ e q1) (q2 ^ e q2)) := by
      intro l hnd hpr; induction l with
      | nil => exact List.Pairwise.nil
      | cons x tl ih =>
        obtain ⟨hx_not, htl_nd⟩ := List.nodup_cons.mp hnd
        refine List.pairwise_cons.mpr ⟨fun y hy => ?_, ih htl_nd (fun q hq => hpr q (List.mem_cons_of_mem x hq))⟩
        have hne : x ≠ y := fun h => hx_not (h ▸ hy)
        exact (((Nat.coprime_primes (hpr x List.mem_cons_self) (hpr y (List.mem_cons_of_mem x hy))).mpr hne).pow_left _).pow_right _
    exact hsub P_0 hP0_nd (fun q hq => ((hP0_mem q).mp hq).1)
  obtain ⟨z₀, hz₀_crt⟩ := crt_vec_list (P_0.map fun q => (zq_of q, q ^ (2 * kq_of q + 1)))
    (fun x hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact pow_pos ((hP0_mem q).mp hq).1.pos _)
    (hpw_P0 (fun q => 2 * kq_of q + 1) zq_of)
  let M_0 : ℕ := (P_0.map fun q => q ^ (2 * kq_of q + 1)).prod
  have hM0_pos : 0 < M_0 := by
    apply List.prod_pos; intro m hm; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact pow_pos ((hP0_mem q).mp hq).1.pos _
  -- 3. Find u_dir : Fin p.1 → ℤ with Bf u_dir u_dir ≠ 0 and ∑ i, g_Q i * u_dir i ≠ 0
  have hu_dir_ex : ∃ u : Fin p.1 → ℤ, Bf u u ≠ 0 ∧ ∑ i : Fin p.1, g_Q i * u i ≠ 0 := by
    have hv0_ex : ∃ v : Fin p.1 → ℤ, Bf v v ≠ 0 := by
      by_cases hd : ∃ i ∈ I, quadMat p i i ≠ 0
      · obtain ⟨i, _, hi⟩ := hd
        refine ⟨fun k => if k = i then 1 else 0, ?_⟩
        dsimp [Bf]; rw [Finset.sum_eq_single i]
        · rw [Finset.sum_eq_single i]
          · simp [hi]
          · intro b _ hb; simp [hb]
          · intro h; exact absurd (Finset.mem_univ i) h
        · intro a _ ha; simp [ha]
        · intro h; exact absurd (Finset.mem_univ i) h
      · push Not at hd
        have hoff : ∃ i ∈ I, ∃ j ∈ I, quadMat p i j ≠ 0 := by
          by_contra hall; push Not at hall
          have hM0' : minorMat (quadMat p) I = 0 := by ext i j; exact hall i.1 i.2 j.1 j.2
          have : Nonempty I := let ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < I.card); ⟨⟨i, hi⟩⟩
          exact hI_det (by dsimp [minorDet]; rw [hM0', Matrix.det_zero])
        obtain ⟨i, hi, j, hj, hij⟩ := hoff
        have hne : i ≠ j := fun h => by subst h; exact hij (hd i hi)
        refine ⟨fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0), ?_⟩
        have hval : Bf (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0))
            (fun k => (if k = i then 1 else 0) + (if k = j then 1 else 0)) = 2 * quadMat p i j := by
          dsimp [Bf]
          have hsub : ∀ f : Fin p.1 → ℤ, (∀ k, k ≠ i → k ≠ j → f k = 0) → ∑ k : Fin p.1, f k = f i + f j := by
            intro f hf
            rw [show ∑ k : Fin p.1, f k = ∑ k ∈ ({i, j} : Finset (Fin p.1)), f k from
              (Finset.sum_subset (Finset.subset_univ _) (fun k _ hk =>
                hf k (fun h => hk (h ▸ Finset.mem_insert_self _ _))
                     (fun h => hk (Finset.mem_insert_of_mem (Finset.mem_singleton.mpr h))))).symm,
              Finset.sum_pair hne]
          rw [hsub _ (fun a ha1 ha2 => by simp [ha1, ha2]),
              hsub _ (fun b hb1 hb2 => by simp [hb1, hb2]),
              hsub _ (fun b hb1 hb2 => by simp [hb1, hb2])]
          simp [hne, hne.symm, hd i hi, hd j hj, quadMat_symm p j i]; ring
        rw [hval]; exact mul_ne_zero (by decide) hij
    obtain ⟨v0, hv0⟩ := hv0_ex
    let e_js : Fin p.1 → ℤ := fun k => if k = j_s then 1 else 0
    let u_t : ℤ → (Fin p.1 → ℤ) := fun t k => e_js k + t * v0 k
    have hBf_ut : ∀ t : ℤ, Bf (u_t t) (u_t t) = Bf e_js e_js + 2 * t * Bf e_js v0 + t ^ 2 * Bf v0 v0 := fun t => by
      dsimp [u_t]
      rw [hBf_add_r, hBf_smul_r, hBf_sym (fun k => e_js k + t * v0 k) e_js,
        hBf_sym (fun k => e_js k + t * v0 k) v0, hBf_add_r, hBf_add_r, hBf_smul_r, hBf_smul_r, hBf_sym v0 e_js]; ring
    have hlin_ut : ∀ t : ℤ, ∑ k : Fin p.1, g_Q k * u_t t k = g_Q j_s + t * ∑ k : Fin p.1, g_Q k * v0 k := fun t => by
      dsimp [u_t, e_js]; simp_rw [mul_add, Finset.sum_add_distrib]
      have h1 : ∑ k : Fin p.1, g_Q k * (if k = j_s then 1 else 0) = g_Q j_s := by
        rw [Finset.sum_eq_single j_s]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ j_s) h
      have h2 : ∑ k : Fin p.1, g_Q k * (t * v0 k) = t * ∑ k : Fin p.1, g_Q k * v0 k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      rw [h1, h2]
    by_contra hall; push Not at hall
    have hnz : ∀ t : ℤ,
        (Bf e_js e_js + 2 * t * Bf e_js v0 + t ^ 2 * Bf v0 v0 = 0) ∨
        (g_Q j_s + t * ∑ k : Fin p.1, g_Q k * v0 k = 0) := fun t => by
      by_cases h : Bf (u_t t) (u_t t) = 0
      · left; rwa [← hBf_ut t]
      · right; rw [← hlin_ut t]; exact hall (u_t t) h
    rcases hnz 0 with h0 | h0 <;> rcases hnz 1 with h1 | h1 <;>
    rcases hnz 2 with h2 | h2 <;> rcases hnz 3 with h3 | h3
    all_goals first | (apply hv0; linarith) | (apply hgQ_js; linarith)
  obtain ⟨u_dir, hu_Bf, hu_gQ⟩ := hu_dir_ex
  -- 4. Pick t ∈ {0, 1, 2, 3} so z = z₀ + (M_0 * t) • u_dir gives e₁ = y_Q - B • z with Bf e₁ e₁ ≠ 0 and e₁ · g_Q ≠ 0
  let z_t : ℤ → (Fin p.1 → ℤ) := fun t k => z₀ k + (M_0 : ℤ) * t * u_dir k
  let e1_t : ℤ → (Fin p.1 → ℤ) := fun t k => y_Q k - (B : ℤ) * z_t t k
  have ht_ex : ∃ t : ℤ, Bf (e1_t t) (e1_t t) ≠ 0 ∧ ∑ k : Fin p.1, g_Q k * e1_t t k ≠ 0 := by
    let e1_0 : Fin p.1 → ℤ := fun k => y_Q k - (B : ℤ) * z₀ k
    let cM : ℤ := (B : ℤ) * (M_0 : ℤ)
    have hcM : cM ≠ 0 := mul_ne_zero (Nat.cast_ne_zero.mpr hB_pos.ne') (Nat.cast_ne_zero.mpr hM0_pos.ne')
    have he1_eq : ∀ t, e1_t t = fun k => e1_0 k - (cM * t) * u_dir k := fun t => by
      funext k; dsimp [e1_t, z_t, e1_0, cM]; ring
    have hBf_e : ∀ t, Bf (e1_t t) (e1_t t) =
        Bf e1_0 e1_0 - 2 * cM * t * Bf e1_0 u_dir + (cM ^ 2 * Bf u_dir u_dir) * t ^ 2 := fun t => by
      have hlin : ∀ u, Bf u (e1_t t) = Bf u e1_0 - (cM * t) * Bf u u_dir := fun u => by
        rw [he1_eq t, hBf_sub_r, hBf_smul_r]
      rw [hlin (e1_t t), hBf_sym (e1_t t) e1_0, hBf_sym (e1_t t) u_dir,
        hlin e1_0, hlin u_dir, hBf_sym u_dir e1_0]; ring
    have hlin_e : ∀ t, ∑ k : Fin p.1, g_Q k * e1_t t k =
        (∑ k : Fin p.1, g_Q k * e1_0 k) - (cM * ∑ k : Fin p.1, g_Q k * u_dir k) * t := fun t => by
      rw [he1_eq t]; simp_rw [mul_sub, Finset.sum_sub_distrib]
      congr 1; rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => by ring
    have hleadQ : cM ^ 2 * Bf u_dir u_dir ≠ 0 := mul_ne_zero (pow_ne_zero 2 hcM) hu_Bf
    have hleadL : cM * ∑ k : Fin p.1, g_Q k * u_dir k ≠ 0 := mul_ne_zero hcM hu_gQ
    by_contra hall; push Not at hall
    have hnz : ∀ t : ℤ,
        (Bf e1_0 e1_0 - 2 * cM * t * Bf e1_0 u_dir + (cM ^ 2 * Bf u_dir u_dir) * t ^ 2 = 0) ∨
        ((∑ k : Fin p.1, g_Q k * e1_0 k) - (cM * ∑ k : Fin p.1, g_Q k * u_dir k) * t = 0) := fun t => by
      by_cases h : Bf (e1_t t) (e1_t t) = 0
      · left; rwa [← hBf_e t]
      · right; rw [← hlin_e t]; exact hall t h
    rcases hnz 0 with h0 | h0 <;> rcases hnz 1 with h1 | h1 <;>
    rcases hnz 2 with h2 | h2 <;> rcases hnz 3 with h3 | h3
    all_goals first | (apply hleadQ; linarith) | (apply hleadL; linarith)
  obtain ⟨t_z, ha_ne, he1_gQ⟩ := ht_ex
  let z : Fin p.1 → ℤ := z_t t_z
  let e₁ : Fin p.1 → ℤ := e1_t t_z
  -- 5. Orthogonal pair (w₁, w₂) to e₁
  obtain ⟨w₁, w₂, hw1_e1, hw2_e1, hw1_w2, hw1_ne, hw2_ne⟩ :=
    exists_orth_pair_rank3 (quadMat p) (quadMat_symm p) I hI_card hI_det hker e₁ ha_ne
  -- 6. CRT for e₂₀ mod q^(kq_of q + 1)
  obtain ⟨e₂₀, he20_crt⟩ := crt_vec_list
    (P_0.map fun q => ((fun i => if i = jq_of q then 1 else 0), q ^ (kq_of q + 1)))
    (fun x hx => by obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx; exact pow_pos ((hP0_mem q).mp hq).1.pos _)
    (hpw_P0 (fun q => kq_of q + 1) (fun q i => if i = jq_of q then 1 else 0))
  let M1_0 : ℕ := (P_0.map fun q => q ^ (kq_of q + 1)).prod
  have hM10_pos : 0 < M1_0 := by
    apply List.prod_pos; intro m hm; obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
    exact pow_pos ((hP0_mem q).mp hq).1.pos _
  -- 7. Pick s ∈ {0, 1, 2} and t : ℤ so e₂ = e₂₀ + M1_0 * s • w₂ + M1_0 * t • w₁ has D = (Bf e₁ e₂)^2 - a * Bf e₂ e₂ non-square!
  let a : ℤ := Bf e₁ e₁
  let e2_st : ℤ → ℤ → (Fin p.1 → ℤ) := fun s t k => e₂₀ k + (M1_0 : ℤ) * s * w₂ k + (M1_0 : ℤ) * t * w₁ k
  have hD_poly : ∀ s t : ℤ,
      (Bf e₁ (e2_st s t)) ^ 2 - a * Bf (e2_st s t) (e2_st s t) =
      (-a * (M1_0 : ℤ) ^ 2 * Bf w₁ w₁) * t ^ 2 +
      (-2 * a * (M1_0 : ℤ) * Bf e₂₀ w₁) * t +
      ((Bf e₁ e₂₀) ^ 2 - a * (Bf e₂₀ e₂₀ + 2 * (M1_0 : ℤ) * s * Bf e₂₀ w₂ + (M1_0 : ℤ) ^ 2 * s ^ 2 * Bf w₂ w₂)) := by
    intro s t
    have he1_e2 : Bf e₁ (e2_st s t) = Bf e₁ e₂₀ := by
      have hw1' : Bf e₁ w₁ = 0 := hw1_e1
      have hw2' : Bf e₁ w₂ = 0 := hw2_e1
      dsimp [e2_st]; rw [hBf_add_r, hBf_add_r, hBf_smul_r, hBf_smul_r, hw1', hw2']; ring
    have he2_e2 : Bf (e2_st s t) (e2_st s t) =
        Bf e₂₀ e₂₀ + 2 * (M1_0 : ℤ) * s * Bf e₂₀ w₂ + (M1_0 : ℤ) ^ 2 * s ^ 2 * Bf w₂ w₂ +
        2 * (M1_0 : ℤ) * t * Bf e₂₀ w₁ + (M1_0 : ℤ) ^ 2 * t ^ 2 * Bf w₁ w₁ := by
      have hw12' : Bf w₁ w₂ = 0 := hw1_w2
      have hlin : ∀ u : Fin p.1 → ℤ, Bf u (e2_st s t) =
          Bf u e₂₀ + (M1_0 : ℤ) * s * Bf u w₂ + (M1_0 : ℤ) * t * Bf u w₁ := fun u => by
        dsimp [e2_st]; rw [hBf_add_r, hBf_add_r, hBf_smul_r, hBf_smul_r]
      rw [hlin (e2_st s t), hBf_sym (e2_st s t) e₂₀, hBf_sym (e2_st s t) w₂, hBf_sym (e2_st s t) w₁,
        hlin e₂₀, hlin w₂, hlin w₁, hBf_sym w₂ e₂₀, hBf_sym w₁ e₂₀, hBf_sym w₂ w₁, hw12']
      ring
    rw [he1_e2, he2_e2]; ring
  let A_p : ℤ := -a * (M1_0 : ℤ) ^ 2 * Bf w₁ w₁
  have hAp_ne : A_p ≠ 0 := mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr ha_ne) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hM10_pos.ne'))) hw1_ne
  let L_p : ℤ := -2 * a * (M1_0 : ℤ) * Bf e₂₀ w₁
  let C_s : ℤ → ℤ := fun s =>
    (Bf e₁ e₂₀) ^ 2 - a * (Bf e₂₀ e₂₀ + 2 * (M1_0 : ℤ) * s * Bf e₂₀ w₂ + (M1_0 : ℤ) ^ 2 * s ^ 2 * Bf w₂ w₂)
  have hs_ex : ∃ s : ℤ, L_p ^ 2 - 4 * A_p * C_s s ≠ 0 := by
    have hlead : 4 * A_p * a * (M1_0 : ℤ) ^ 2 * Bf w₂ w₂ ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by decide) hAp_ne) ha_ne)
        (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hM10_pos.ne'))) hw2_ne
    by_contra hall; push Not at hall
    have h0 := hall 0; have h1 := hall 1; have h2 := hall 2
    dsimp [C_s] at h0 h1 h2
    apply hlead; linarith
  obtain ⟨s_e2, hs_disc⟩ := hs_ex
  obtain ⟨t_e2, hD_nsq_e2⟩ := exists_nonsquare_quad_poly A_p L_p (C_s s_e2) hAp_ne (Or.inr hs_disc)
  let e₂ : Fin p.1 → ℤ := e2_st s_e2 t_e2
  let b : ℤ := Bf e₁ e₂
  let c : ℤ := Bf e₂ e₂
  have hD_nsq : ∀ r : ℚ, r ^ 2 ≠ ((b ^ 2 - a * c : ℤ) : ℚ) := by
    intro r hr; apply hD_nsq_e2 r
    have h1 := hD_poly s_e2 t_e2
    dsimp [b, c, e₂, A_p, L_p, C_s] at hr h1 ⊢
    rw [← h1]; exact hr
  -- 8. Compute the 2-variable conic 2 * quadEval p 1 (z + s • e₁ + t • e₂)
  let d₁ : ℤ := ∑ i : Fin p.1, (∑ j : Fin p.1, quadMat p i j * z j + quadLin p i) * e₁ i
  let d₂ : ℤ := ∑ i : Fin p.1, (∑ j : Fin p.1, quadMat p i j * z j + quadLin p i) * e₂ i
  let f₀ : ℤ := quadEvalInt p z
  let x_st : ℚ → ℚ → (Fin p.1 → ℚ) := fun s t k => (z k : ℚ) + s * (e₁ k : ℚ) + t * (e₂ k : ℚ)
  have h2f_st : ∀ s t : ℚ,
      2 * quadEval p 1 (x_st s t) =
      (a : ℚ) * s ^ 2 + 2 * (b : ℚ) * s * t + (c : ℚ) * t ^ 2 +
        2 * (d₁ : ℚ) * s + 2 * (d₂ : ℚ) * t + 2 * (f₀ : ℚ) := by
    intro s t
    rw [quadEval_one_eq, mul_add, mul_add, two_mul_quadEval_zero]
    have hf0 : 2 * (f₀ : ℚ) =
        (∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (z i : ℚ) * (z j : ℚ)) +
        2 * ∑ i : Fin p.1, (quadLin p i : ℚ) * (z i : ℚ) + 2 * (quadConst p : ℚ) := by
      dsimp [f₀]; rw [quadEvalInt_cast, quadEval_one_eq, mul_add, mul_add, two_mul_quadEval_zero]
    rw [hf0]
    have hQexp : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * x_st s t i * x_st s t j =
        (∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (z i : ℚ) * (z j : ℚ)) +
        (a : ℚ) * s ^ 2 + 2 * (b : ℚ) * s * t + (c : ℚ) * t ^ 2 +
        2 * (∑ i : Fin p.1, (∑ j : Fin p.1, (quadMat p i j : ℚ) * (z j : ℚ)) * (e₁ i : ℚ)) * s +
        2 * (∑ i : Fin p.1, (∑ j : Fin p.1, (quadMat p i j : ℚ) * (z j : ℚ)) * (e₂ i : ℚ)) * t := by
      have hsp : ∀ i j : Fin p.1,
          (quadMat p i j : ℚ) * x_st s t i * x_st s t j =
          (quadMat p i j : ℚ) * (z i : ℚ) * (z j : ℚ) +
          s ^ 2 * ((quadMat p i j : ℚ) * (e₁ i : ℚ) * (e₁ j : ℚ)) +
          s * t * ((quadMat p i j : ℚ) * (e₁ i : ℚ) * (e₂ j : ℚ)) +
          s * t * ((quadMat p j i : ℚ) * (e₁ j : ℚ) * (e₂ i : ℚ)) +
          t ^ 2 * ((quadMat p i j : ℚ) * (e₂ i : ℚ) * (e₂ j : ℚ)) +
          s * ((quadMat p i j : ℚ) * (z j : ℚ) * (e₁ i : ℚ)) +
          s * ((quadMat p j i : ℚ) * (z i : ℚ) * (e₁ j : ℚ)) +
          t * ((quadMat p i j : ℚ) * (z j : ℚ) * (e₂ i : ℚ)) +
          t * ((quadMat p j i : ℚ) * (z i : ℚ) * (e₂ j : ℚ)) := by
        intro i j; dsimp [x_st]; rw [quadMat_symm p j i]; ring
      simp_rw [hsp, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hsym1 : ∀ f : Fin p.1 → Fin p.1 → ℚ, ∑ i : Fin p.1, ∑ j : Fin p.1, f j i = ∑ i : Fin p.1, ∑ j : Fin p.1, f i j :=
        fun f => Finset.sum_comm
      rw [hsym1 (fun i j => (quadMat p i j : ℚ) * (e₁ i : ℚ) * (e₂ j : ℚ)),
          hsym1 (fun i j => (quadMat p i j : ℚ) * (z j : ℚ) * (e₁ i : ℚ)),
          hsym1 (fun i j => (quadMat p i j : ℚ) * (z j : ℚ) * (e₂ i : ℚ))]
      have haQ : (a : ℚ) = ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (e₁ i : ℚ) * (e₁ j : ℚ) := by
        dsimp [a, Bf]; push_cast; rfl
      have hbQ : (b : ℚ) = ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (e₁ i : ℚ) * (e₂ j : ℚ) := by
        dsimp [b, Bf]; push_cast; rfl
      have hcQ : (c : ℚ) = ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (e₂ i : ℚ) * (e₂ j : ℚ) := by
        dsimp [c, Bf]; push_cast; rfl
      have hlin1 : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (z j : ℚ) * (e₁ i : ℚ) =
          ∑ i : Fin p.1, (∑ j : Fin p.1, (quadMat p i j : ℚ) * (z j : ℚ)) * (e₁ i : ℚ) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      have hlin2 : ∑ i : Fin p.1, ∑ j : Fin p.1, (quadMat p i j : ℚ) * (z j : ℚ) * (e₂ i : ℚ) =
          ∑ i : Fin p.1, (∑ j : Fin p.1, (quadMat p i j : ℚ) * (z j : ℚ)) * (e₂ i : ℚ) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul _ _ _).symm
      rw [← haQ, ← hbQ, ← hcQ, hlin1, hlin2]; ring
    have hLexp : ∑ i : Fin p.1, (quadLin p i : ℚ) * x_st s t i =
        (∑ i : Fin p.1, (quadLin p i : ℚ) * (z i : ℚ)) +
        (∑ i : Fin p.1, (quadLin p i : ℚ) * (e₁ i : ℚ)) * s +
        (∑ i : Fin p.1, (quadLin p i : ℚ) * (e₂ i : ℚ)) * t := by
      dsimp [x_st]; simp_rw [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
      congr 1; · congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      · refine Finset.sum_congr rfl fun i _ => by ring
    have hd1Q : (d₁ : ℚ) = (∑ i : Fin p.1, (∑ j : Fin p.1, (quadMat p i j : ℚ) * (z j : ℚ)) * (e₁ i : ℚ)) +
        ∑ i : Fin p.1, (quadLin p i : ℚ) * (e₁ i : ℚ) := by
      dsimp [d₁]; push_cast; simp_rw [add_mul, Finset.sum_add_distrib]
    have hd2Q : (d₂ : ℚ) = (∑ i : Fin p.1, (∑ j : Fin p.1, (quadMat p i j : ℚ) * (z j : ℚ)) * (e₂ i : ℚ)) +
        ∑ i : Fin p.1, (quadLin p i : ℚ) * (e₂ i : ℚ) := by
      dsimp [d₂]; push_cast; simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hQexp, hLexp, hd1Q, hd2Q]; ring
  -- ℚ-solution (1/B, 0)
  have hxQ_st : x_st ((B : ℚ)⁻¹) 0 = x_Q := by
    funext k; dsimp [x_st, e₁, e1_t]; rw [zero_mul, add_zero]; push_cast
    rw [hyQ_eq k]; field_simp [hB_neQ]; ring
  have hQ_conic : (a : ℚ) * ((B : ℚ)⁻¹) ^ 2 + 2 * (b : ℚ) * ((B : ℚ)⁻¹) * 0 + (c : ℚ) * 0 ^ 2 +
      2 * (d₁ : ℚ) * ((B : ℚ)⁻¹) + 2 * (d₂ : ℚ) * 0 + 2 * (f₀ : ℚ) = 0 := by
    rw [← h2f_st, hxQ_st, hx_Q, mul_zero]
  -- Check N_c ≠ 0 (since v_Q = D * (a/B + d₁) = D * (e₁ · g_Q) / B ≠ 0 and D is non-square!)
  let D : ℤ := b ^ 2 - a * c
  let N_c : ℤ := D ^ 2 * (d₁ ^ 2 - 2 * a * f₀) - D * (a * d₂ - b * d₁) ^ 2
  have hNc_ne : N_c ≠ 0 := by
    intro h0
    let v_Q : ℚ := (D : ℚ) * ((a : ℚ) * (B : ℚ)⁻¹ + (d₁ : ℚ))
    let u_Q : ℚ := (a : ℚ) * (d₂ : ℚ) - (b : ℚ) * (d₁ : ℚ)
    have hvu : v_Q ^ 2 - (D : ℚ) * u_Q ^ 2 = 0 := by
      have hid : v_Q ^ 2 - (D : ℚ) * u_Q ^ 2 =
          (a : ℚ) * (D : ℚ) ^ 2 * ((a : ℚ) * ((B : ℚ)⁻¹) ^ 2 + 2 * (b : ℚ) * ((B : ℚ)⁻¹) * 0 + (c : ℚ) * 0 ^ 2 +
            2 * (d₁ : ℚ) * ((B : ℚ)⁻¹) + 2 * (d₂ : ℚ) * 0 + 2 * (f₀ : ℚ)) + (N_c : ℚ) := by
        dsimp [v_Q, u_Q, D, N_c]; push_cast; ring
      rw [hid, hQ_conic, h0]; simp
    have hvQ_ne : v_Q ≠ 0 := by
      have hD_ne : (D : ℚ) ≠ 0 := fun hD0 => hD_nsq 0 (by simp [D, hD0])
      have hsum_eq : (B : ℚ) * ((a : ℚ) * (B : ℚ)⁻¹ + (d₁ : ℚ)) = ((∑ k : Fin p.1, g_Q k * e₁ k : ℤ) : ℚ) := by
        have h1 : (a : ℚ) * (B : ℚ)⁻¹ + (d₁ : ℚ) =
            ∑ i : Fin p.1, (∑ j : Fin p.1, (quadMat p i j : ℚ) * x_Q j + (quadLin p i : ℚ)) * (e₁ i : ℚ) := by
          have ha1 : (a : ℚ) * (B : ℚ)⁻¹ =
              ∑ i : Fin p.1, (∑ j : Fin p.1, (quadMat p i j : ℚ) * ((B : ℚ)⁻¹ * (e₁ j : ℚ))) * (e₁ i : ℚ) := by
            dsimp [a, Bf]; push_cast; rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
          have hd1' : (d₁ : ℚ) = ∑ i : Fin p.1, (∑ j : Fin p.1, (quadMat p i j : ℚ) * (z j : ℚ) + (quadLin p i : ℚ)) * (e₁ i : ℚ) := by
            dsimp [d₁]; push_cast; rfl
          rw [ha1, hd1', ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← add_mul]; congr 1
          have h2 : ∑ j : Fin p.1, (quadMat p i j : ℚ) * ((B : ℚ)⁻¹ * (e₁ j : ℚ)) +
              ∑ j : Fin p.1, (quadMat p i j : ℚ) * (z j : ℚ) =
              ∑ j : Fin p.1, (quadMat p i j : ℚ) * x_Q j := by
            rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_add]; congr 1
            dsimp [e₁, e1_t]; push_cast; rw [hyQ_eq j]; field_simp [hB_neQ]; ring
          linarith
        rw [h1, Finset.mul_sum]; push_cast
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [hgQ_eq i]; ring
      intro hv0
      have hlin0 : (a : ℚ) * (B : ℚ)⁻¹ + (d₁ : ℚ) = 0 := (mul_eq_zero.mp hv0).resolve_left hD_ne
      rw [hlin0, mul_zero] at hsum_eq
      exact he1_gQ (by exact_mod_cast hsum_eq.symm)
    rcases eq_or_ne u_Q 0 with hu0 | hu0
    · rw [hu0] at hvu; simp at hvu; exact hvQ_ne hvu
    · exact hD_nsq (v_Q / u_Q) (by rw [div_pow, div_eq_iff (pow_ne_zero 2 hu0)]; linarith)
  -- 9. Local solutions mod q^m for every q ∉ SList
  have hloc_conic : ∀ q : ℕ, q.Prime → q ∉ SList →
      q ∣ (2 * D.natAbs * N_c.natAbs * a.natAbs * (F.map Prod.fst).prod) →
      ∀ m : ℕ, ∃ s t : ℤ,
        ((q : ℤ) ^ m) ∣ (a * s ^ 2 + 2 * b * s * t + c * t ^ 2 + 2 * d₁ * s + 2 * d₂ * t + 2 * f₀) := by
    intro q hq hqS _ m
    by_cases hqP0 : q ∈ P_0
    · -- q ∈ P_0: lift (0, 0) along t using hensel_quad_int on (c/2) t^2 + d₂ t + f₀!
      obtain ⟨c_half, hc_half⟩ := two_dvd_quadMat_form p e₂
      have hc_eq : c = 2 * c_half := hc_half
      have hzq_diff : ∀ k : Fin p.1, ((q : ℤ) ^ (2 * kq_of q + 1)) ∣ (z k - zq_of q k) := by
        intro k
        have h1 : ((q : ℤ) ^ (2 * kq_of q + 1)) ∣ (z₀ k - zq_of q k) := by
          simpa using hz₀_crt (zq_of q, q ^ (2 * kq_of q + 1)) (List.mem_map.mpr ⟨q, hqP0, rfl⟩) k
        have h2 : ((q : ℤ) ^ (2 * kq_of q + 1)) ∣ (M_0 : ℤ) :=
          Int.natCast_dvd_natCast.mpr (List.dvd_prod (List.mem_map.mpr ⟨q, hqP0, rfl⟩))
        have heq : z k - zq_of q k = (z₀ k - zq_of q k) + t_z * u_dir k * (M_0 : ℤ) := by dsimp [z, z_t]; ring
        rw [heq]; exact dvd_add h1 (dvd_mul_of_dvd_right h2 _)
      have hf0_dvd : ((q : ℤ) ^ (2 * kq_of q + 1)) ∣ f₀ := by
        have h1 := (hloc_spec q hqP0).1
        have hmod_eq : (f₀ : ZMod (q ^ (2 * kq_of q + 1))) = (quadEvalInt p (zq_of q) : ZMod (q ^ (2 * kq_of q + 1))) := by
          have hz_eq : ∀ k : Fin p.1, (z k : ZMod (q ^ (2 * kq_of q + 1))) = (zq_of q k : ZMod (q ^ (2 * kq_of q + 1))) := fun k =>
            sub_eq_zero.mp (by
              have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (z k - zq_of q k) (q ^ (2 * kq_of q + 1))).mpr (by simpa using hzq_diff k)
              simpa using h)
          dsimp [f₀]; unfold quadEvalInt; simp only [Int.cast_list_sum, List.map_map]
          congr 1; apply List.map_congr_left; intro t _
          simp only [Function.comp_apply, Int.cast_mul]; congr 1
          · congr 1; split_ifs with h0 h1' <;> simp [hz_eq]
          · split_ifs with h0 h1' <;> simp [hz_eq]
        have h0 : (f₀ : ZMod (q ^ (2 * kq_of q + 1))) = 0 := by
          rw [hmod_eq]; exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using h1)
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      have hd2_ndvd : ¬ ((q : ℤ) ^ (kq_of q + 1)) ∣ d₂ := by
        have h1 := (hloc_spec q hqP0).2
        have he2_diff : ∀ k : Fin p.1, ((q : ℤ) ^ (kq_of q + 1)) ∣ (e₂ k - if k = jq_of q then 1 else 0) := by
          intro k
          have hc1 : ((q : ℤ) ^ (kq_of q + 1)) ∣ (e₂₀ k - if k = jq_of q then 1 else 0) := by
            simpa using he20_crt ((fun i => if i = jq_of q then 1 else 0), q ^ (kq_of q + 1))
              (List.mem_map.mpr ⟨q, hqP0, rfl⟩) k
          have hc2 : ((q : ℤ) ^ (kq_of q + 1)) ∣ (M1_0 : ℤ) :=
            Int.natCast_dvd_natCast.mpr (List.dvd_prod (List.mem_map.mpr ⟨q, hqP0, rfl⟩))
          have heq : e₂ k - (if k = jq_of q then 1 else 0) =
              (e₂₀ k - if k = jq_of q then 1 else 0) + (s_e2 * w₂ k + t_e2 * w₁ k) * (M1_0 : ℤ) := by
            dsimp [e₂, e2_st]; ring
          rw [heq]; exact dvd_add hc1 (dvd_mul_of_dvd_right hc2 _)
        have hd2_mod : (d₂ : ZMod (q ^ (kq_of q + 1))) =
            ((∑ r : Fin p.1, quadMat p (jq_of q) r * zq_of q r + quadLin p (jq_of q) : ℤ) : ZMod (q ^ (kq_of q + 1))) := by
          have hz_eq : ∀ k : Fin p.1, (z k : ZMod (q ^ (kq_of q + 1))) = (zq_of q k : ZMod (q ^ (kq_of q + 1))) := fun k =>
            sub_eq_zero.mp (by
              have hd := dvd_trans (pow_dvd_pow (q : ℤ) (show kq_of q + 1 ≤ 2 * kq_of q + 1 by omega)) (hzq_diff k)
              have h := (ZMod.intCast_zmod_eq_zero_iff_dvd (z k - zq_of q k) (q ^ (kq_of q + 1))).mpr (by simpa using hd)
              simpa using h)
          have he_eq : ∀ k : Fin p.1, (e₂ k : ZMod (q ^ (kq_of q + 1))) =
              ((if k = jq_of q then (1 : ℤ) else 0 : ℤ) : ZMod (q ^ (kq_of q + 1))) := fun k =>
            sub_eq_zero.mp (by
              have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ (kq_of q + 1))).mpr (by simpa using he2_diff k)
              simpa using h)
          dsimp [d₂]; push_cast; simp_rw [hz_eq, he_eq]
          rw [Finset.sum_eq_single (jq_of q)]
          · simp
          · intro k _ hk; simp [hk]
          · intro h; exact absurd (Finset.mem_univ _) h
        intro hd; apply h1
        have h0 : (d₂ : ZMod (q ^ (kq_of q + 1))) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (by simpa using hd)
        rw [hd2_mod] at h0
        simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h0
      obtain ⟨t, _, ht⟩ := hensel_quad_int hq c_half d₂ f₀ (kq_of q) hf0_dvd hd2_ndvd m
      refine ⟨0, t, ?_⟩
      have heq : a * 0 ^ 2 + 2 * b * 0 * t + c * t ^ 2 + 2 * d₁ * 0 + 2 * d₂ * t + 2 * f₀ =
          2 * (c_half * t ^ 2 + d₂ * t + f₀) := by rw [hc_eq]; ring
      rw [heq]; exact dvd_mul_of_dvd_right ht 2
    · -- q ∉ P_0 and q ∉ SList, so q ∤ B! Thus (invB, 0) solves the conic mod q^m!
      have hqB : ¬ q ∣ B := fun hd => hqP0 ((hP0_mem q).mpr ⟨hq, dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hd 2) _, hqS⟩)
      have hcop : Nat.Coprime (q ^ m) B := (hq.coprime_iff_not_dvd.mpr hqB).pow_left m
      obtain ⟨u_inv, v_inv, huv⟩ := Nat.isCoprime_iff_coprime.mpr hcop
      refine ⟨v_inv, 0, ?_⟩
      have hB2_eq : a + 2 * (B : ℤ) * d₁ + 2 * (B : ℤ) ^ 2 * f₀ = 0 := by
        apply Int.cast_injective (α := ℚ); push_cast
        have h1 := hQ_conic
        have h2 : (B : ℚ) ^ 2 * ((a : ℚ) * ((B : ℚ)⁻¹) ^ 2 + 2 * (b : ℚ) * ((B : ℚ)⁻¹) * 0 + (c : ℚ) * 0 ^ 2 +
            2 * (d₁ : ℚ) * ((B : ℚ)⁻¹) + 2 * (d₂ : ℚ) * 0 + 2 * (f₀ : ℚ)) =
            (a : ℚ) + 2 * (B : ℚ) * (d₁ : ℚ) + 2 * (B : ℚ) ^ 2 * (f₀ : ℚ) := by
          field_simp [hB_neQ]; ring
        rw [← h2, h1, mul_zero]
      have hBv : ((q : ℤ) ^ m) ∣ ((B : ℤ) * v_inv - 1) :=
        ⟨-u_inv, by rw [Int.natCast_pow] at huv; linear_combination huv⟩
      have hmod : ((a * v_inv ^ 2 + 2 * b * v_inv * 0 + c * 0 ^ 2 + 2 * d₁ * v_inv + 2 * d₂ * 0 + 2 * f₀ : ℤ) : ZMod (q ^ m)) = 0 := by
        have hBv1 : (B : ZMod (q ^ m)) * (v_inv : ZMod (q ^ m)) = 1 :=
          sub_eq_zero.mp (by
            have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ m)).mpr (by simpa using hBv)
            simpa using h)
        have h0 := congrArg (Int.cast (R := ZMod (q ^ m))) hB2_eq
        push_cast at h0 ⊢
        calc (a : ZMod (q ^ m)) * (v_inv : ZMod (q ^ m)) ^ 2 + 2 * (b : ZMod (q ^ m)) * (v_inv : ZMod (q ^ m)) * 0 +
              (c : ZMod (q ^ m)) * 0 + 2 * (d₁ : ZMod (q ^ m)) * (v_inv : ZMod (q ^ m)) +
              2 * (d₂ : ZMod (q ^ m)) * 0 + 2 * (f₀ : ZMod (q ^ m))
            = (a : ZMod (q ^ m)) * (v_inv : ZMod (q ^ m)) ^ 2 +
              2 * (d₁ : ZMod (q ^ m)) * (v_inv : ZMod (q ^ m)) * ((B : ZMod (q ^ m)) * (v_inv : ZMod (q ^ m))) +
              2 * (f₀ : ZMod (q ^ m)) * ((B : ZMod (q ^ m)) * (v_inv : ZMod (q ^ m))) ^ 2 := by
                rw [hBv1]; ring
          _ = ((a : ZMod (q ^ m)) + 2 * (B : ZMod (q ^ m)) * (d₁ : ZMod (q ^ m)) +
              2 * (B : ZMod (q ^ m)) ^ 2 * (f₀ : ZMod (q ^ m))) * (v_inv : ZMod (q ^ m)) ^ 2 := by ring
          _ = 0 := by rw [h0, zero_mul]
      simpa using (ZMod.intCast_zmod_eq_zero_iff_dvd _ (q ^ m)).mp hmod
  obtain ⟨q, s, t, hq_pr, hq_odd, hq_gt, hq_F, hst_eq, hsL, htL⟩ :=
    exists_prime_lift_conic2 a b c d₁ d₂ f₀ ha_ne hD_nsq hNc_ne ((B : ℚ)⁻¹) 0 hQ_conic SList hSList F hF hloc_conic N_bound
  refine ⟨q, hq_pr, hq_odd, hq_gt, hq_F, x_st s t, ?_, ?_⟩
  · intro k; dsimp [x_st]
    let L' := Algebra.adjoin ℤ ((fun r : ℕ => (r : ℚ)⁻¹) '' ({q} ∪ (SList.toFinset : Set ℕ)))
    have h1 : (z k : ℚ) ∈ L' := L'.intCast_mem _
    have h2 : s * (e₁ k : ℚ) ∈ L' := L'.mul_mem hsL (L'.intCast_mem _)
    have h3 : t * (e₂ k : ℚ) ∈ L' := L'.mul_mem htL (L'.intCast_mem _)
    exact (((⟨_, h1⟩ : L') + ⟨_, h2⟩) + ⟨_, h3⟩).2
  · have h2 := h2f_st s t; rw [hst_eq] at h2; linarith

end Rank3Lift

end PrimeQuadraticDecision
