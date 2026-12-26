import Mathlib

theorem Conjectures.Goldbach.RoughS0ApMellinScaleInvarianceAndWall22LocCore : (by
  classical
  exact
    (∀ (δ : ℝ) (g : ℝ → ℂ), 0 < δ →
      (∫ t : ℝ, ‖(δ : ℂ) * g (δ * t)‖) = ∫ u : ℝ, ‖g u‖) ∧
    (∀ (r d N : ℕ) (b : ℤ),
      1 ≤ r → 1 ≤ d → Nat.Coprime r d →
      Nat.Coprime b.natAbs r → Nat.Coprime (2 * N) d →
      ∃ c : ℤ, 0 ≤ c ∧ c < ((r * d : ℕ) : ℤ) ∧
        (r : ℤ) ∣ (c - b) ∧ (d : ℤ) ∣ (c - (2 * N : ℤ)) ∧
        Nat.Coprime c.natAbs (r * d) ∧
        (∀ c2 : ℤ, 0 ≤ c2 → c2 < ((r * d : ℕ) : ℤ) →
          (r : ℤ) ∣ (c2 - b) → (d : ℤ) ∣ (c2 - (2 * N : ℤ)) → c2 = c)) ∧
    (∀ (X0 H Y L E : ℝ),
      0 < X0 → 0 < H → 0 < Y → 0 < L → 0 < E →
      ((X0 / H) * Real.sqrt ((H / (Y * L)) * ((H / X0) * X0 * Y * E)) =
        X0 * Real.sqrt (E / L)) ∧
      ((X0 / H) * Real.sqrt ((X0 / (Y * L)) * ((H / X0) ^ 2 * X0 * Y * E)) =
        X0 * Real.sqrt (E / L))) ∧
    (∀ (c δ : ℝ), 0 < c → 0 < δ →
      ∃ L0 : ℝ, 1 ≤ L0 ∧ ∀ L : ℝ, L0 ≤ L → c * Real.sqrt L * Real.log L < δ * L)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro δ g hδ
    have hnorm : ∀ t : ℝ, ‖(δ : ℂ) * g (δ * t)‖ = δ * ‖g (δ * t)‖ := by
      intro t
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hδ.le]
    simp_rw [hnorm]
    rw [MeasureTheory.integral_const_mul,
      MeasureTheory.Measure.integral_comp_mul_left (fun u : ℝ => ‖g u‖) δ]
    rw [abs_of_pos (inv_pos.mpr hδ), smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
  · intro r d N b hr hd hcop hbr hNd
    let x := Nat.chineseRemainder hcop ((b % (r : ℤ)).toNat) ((2 * N) % d)
    let c : ℤ := ((x.val % (r * d) : ℕ) : ℤ)
    have hrd_pos : 0 < r * d := Nat.mul_pos (by omega) (by omega)
    have hc_nonneg : 0 ≤ c := Nat.cast_nonneg _
    have hc_lt : c < ((r * d : ℕ) : ℤ) := Nat.cast_lt.mpr (Nat.mod_lt _ hrd_pos)
    have hcr : (r : ℤ) ∣ (c - b) := by
      have hmod_nat : x.val % (r * d) % r = ((b % (r : ℤ)).toNat) % r := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right r d)]
        exact x.property.1
      have hbm : ((b % (r : ℤ)).toNat : ℤ) = b % (r : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg b (by positivity))
      have hmod_int : c % (r : ℤ) = b % (r : ℤ) := by
        change (((x.val % (r * d) : ℕ) : ℤ)) % (r : ℤ) = b % (r : ℤ)
        rw [← Int.natCast_emod, hmod_nat, Int.natCast_emod, hbm, Int.emod_emod]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_int, sub_self, Int.zero_emod])
    have hcd : (d : ℤ) ∣ (c - (2 * N : ℤ)) := by
      have hmod_nat : x.val % (r * d) % d = (2 * N) % d := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left d r)]
        have hx2 : x.val % d = ((2 * N) % d) % d := x.property.2
        simpa [Nat.mod_mod] using hx2
      have hmod_int : c % (d : ℤ) = (2 * N : ℤ) % (d : ℤ) := by
        change (((x.val % (r * d) : ℕ) : ℤ)) % (d : ℤ) = ((2 * N : ℕ) : ℤ) % (d : ℤ)
        rw [← Int.natCast_emod, hmod_nat, Int.natCast_emod]
      exact Int.dvd_of_emod_eq_zero (by rw [Int.sub_emod, hmod_int, sub_self, Int.zero_emod])
    have hc_cop_r : Nat.Coprime c.natAbs r := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : (Nat.gcd c.natAbs r : ℤ) ∣ c := by
        simpa [Int.natAbs_dvd_natAbs] using
          Int.natCast_dvd.mpr (Nat.gcd_dvd_left c.natAbs r)
      have h2 : (Nat.gcd c.natAbs r : ℤ) ∣ (r : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right c.natAbs r)
      have h3 : (Nat.gcd c.natAbs r : ℤ) ∣ b := by
        have := dvd_sub h1 (dvd_trans h2 hcr)
        simpa [sub_sub_cancel] using this
      have h4 : Nat.gcd c.natAbs r ∣ b.natAbs := Int.natCast_dvd.mp h3
      exact Nat.dvd_one.mp (hbr.gcd_eq_one ▸ Nat.dvd_gcd h4 (Nat.gcd_dvd_right _ _))
    have hc_cop_d : Nat.Coprime c.natAbs d := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have h1 : (Nat.gcd c.natAbs d : ℤ) ∣ c := by
        simpa [Int.natAbs_dvd_natAbs] using
          Int.natCast_dvd.mpr (Nat.gcd_dvd_left c.natAbs d)
      have h2 : (Nat.gcd c.natAbs d : ℤ) ∣ (d : ℤ) :=
        Int.natCast_dvd_natCast.mpr (Nat.gcd_dvd_right c.natAbs d)
      have h3 : (Nat.gcd c.natAbs d : ℤ) ∣ (2 * N : ℤ) := by
        have := dvd_sub h1 (dvd_trans h2 hcd)
        simpa [sub_sub_cancel] using this
      have h4 : Nat.gcd c.natAbs d ∣ 2 * N := by
        exact_mod_cast h3
      exact Nat.dvd_one.mp (hNd.gcd_eq_one ▸ Nat.dvd_gcd h4 (Nat.gcd_dvd_right _ _))
    refine ⟨c, hc_nonneg, hc_lt, hcr, hcd, hc_cop_r.mul_right hc_cop_d, ?_⟩
    intro c2 hc2_nonneg hc2_lt h2r h2d
    have hr_sub : (r : ℤ) ∣ (c2 - c) := by
      have : c2 - c = (c2 - b) - (c - b) := by ring
      rw [this]; exact dvd_sub h2r hcr
    have hd_sub : (d : ℤ) ∣ (c2 - c) := by
      have : c2 - c = (c2 - (2 * N : ℤ)) - (c - (2 * N : ℤ)) := by ring
      rw [this]; exact dvd_sub h2d hcd
    have hrd_sub : ((r * d : ℕ) : ℤ) ∣ (c2 - c) := by
      have hiz : IsCoprime (r : ℤ) (d : ℤ) := Int.isCoprime_iff_nat_coprime.mpr hcop
      simpa [Nat.cast_mul] using hiz.mul_dvd hr_sub hd_sub
    rcases hrd_sub with ⟨k, hk⟩
    have hk0 : k = 0 := by nlinarith
    rw [hk0, mul_zero] at hk
    linarith
  · intro X0 H Y L E hX0 hH hY hL hE
    have hXH : 0 ≤ X0 / H := (div_pos hX0 hH).le
    have hX0' : 0 ≤ X0 := hX0.le
    constructor
    · rw [← Real.sqrt_sq hXH, ← Real.sqrt_mul (sq_nonneg _)]
      have hsub : (X0 / H) ^ 2 * (H / (Y * L) * (H / X0 * X0 * Y * E)) = X0 ^ 2 * (E / L) := by
        field_simp
      rw [hsub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hX0']
    · rw [← Real.sqrt_sq hXH, ← Real.sqrt_mul (sq_nonneg _)]
      have hsub : (X0 / H) ^ 2 * (X0 / (Y * L) * ((H / X0) ^ 2 * X0 * Y * E)) = X0 ^ 2 * (E / L) := by
        field_simp
      rw [hsub, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hX0']
  · intro c δ hc hδ
    let A : ℝ := 4 * c / δ + 1
    have hA_pos : 0 < A := by positivity
    refine ⟨max 1 (A ^ 4), le_max_left _ _, ?_⟩
    intro L hL
    have hL1 : 1 ≤ L := le_trans (le_max_left _ _) hL
    have hLA : A ^ 4 ≤ L := le_trans (le_max_right _ _) hL
    let s : ℝ := Real.sqrt (Real.sqrt L)
    have hL_pos : 0 < L := by linarith
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL_pos)
    have hs2 : s ^ 2 = Real.sqrt L := Real.sq_sqrt (Real.sqrt_nonneg L)
    have hs4 : s ^ 4 = L := by
      calc
        s ^ 4 = (s ^ 2) ^ 2 := by ring
        _ = (Real.sqrt L) ^ 2 := by rw [hs2]
        _ = L := Real.sq_sqrt hL_pos.le
    have hAs : A ≤ s := by
      by_contra h
      have hlt : s < A := lt_of_not_ge h
      have h1 : s ^ 2 < A ^ 2 := by nlinarith
      have h2 : s ^ 4 < A ^ 4 := by nlinarith [sq_nonneg s, sq_nonneg A]
      linarith
    have h4c : 4 * c < δ * s := by
      have : 4 * c / δ < s := by linarith
      linarith [(div_lt_iff₀ hδ).mp this]
    have hlog : Real.log L = 4 * Real.log s := by
      rw [← hs4, Real.log_pow]; norm_num
    have hlogs : Real.log s < s := by
      linarith [Real.log_le_sub_one_of_pos hs_pos]
    calc
      c * Real.sqrt L * Real.log L = c * s ^ 2 * (4 * Real.log s) := by rw [hs2, hlog]
      _ < c * s ^ 2 * (4 * s) := by
        have hcs2 : 0 < c * s ^ 2 := by positivity
        nlinarith
      _ = (4 * c) * s ^ 3 := by ring
      _ < (δ * s) * s ^ 3 := by
        have hs3 : 0 < s ^ 3 := by positivity
        nlinarith
      _ = δ * s ^ 4 := by ring
      _ = δ * L := by rw [hs4]
