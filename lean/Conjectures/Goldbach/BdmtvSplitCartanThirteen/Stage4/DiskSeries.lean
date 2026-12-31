import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.KhuriMakdisi

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Foundation 4: Convergent `ℤ_[7]` Disk Parametrizations & Tiny Integrals on All 11 Disks

Constructs for all 11 residue disks `Q ∈ {P0..P6, V0..V3}` of `Q_f(ℤ_[7])`:
1. Exact `ℤ_[7]` unit, divisibility, valuation (`multiplicity 7 k`), and `scaleDiv7Pow` helpers,
   together with the convergent power-series evaluation ring homomorphism
   `evalPS t ht : PowerSeries ℤ_[7] →+* ℤ_[7]` (`7 ∣ t`) and term-by-term antiderivative
   `intPS : PowerSeries ℤ_[7] → ℤ_[7] → ℤ_[7]`.
2. Unified smooth implicit-function power series engine `(xPS, yPS, zPS)` on `Q_f(ℤ_[7])`,
   proving `qfPoly (xPS S) (yPS S) (zPS S) = 0` in `PowerSeries ℤ_[7]`, surjectivity and
   uniqueness onto every residue disk via `hensels_lemma`, and global 11-disk partitioning of
   all primitive `ℤ_[7]`-points on `Q_f`.
3. Exact convergent pullbacks `omegaPull Q i`, `etaPull Q j` (regular on every disk since
   `L₁ = X + Y + Z = 0` misses all 11 `𝔽₇`-points) and their antiderivatives `intOmega Q i`,
   `intEta Q j` satisfying the exact `UltrametricRoots` norm-decay hypotheses, together with
   verified mod `7^5` Taylor expansions (`O(t^4)`) on all 11 disks.
-/

namespace BdmtvSplitCartan13.Stage4

open Filter Topology

/-! ## Section 1: `ℤ_[7]` Units, Divisibility, Valuation Bounds, and `scaleDiv7Pow` -/

theorem norm_lt_one_iff_dvd_seven (x : ℤ_[7]) :
    ‖x‖ < 1 ↔ (7 : ℤ_[7]) ∣ x := by
  simpa using PadicInt.norm_lt_one_iff_dvd (p := 7) x

theorem toZMod_eq_zero_iff_not_isUnit (x : ℤ_[7]) :
    PadicInt.toZMod x = 0 ↔ ¬ IsUnit x := by
  rw [toZMod_eq_zero_iff_dvd_seven, ← norm_lt_one_iff_dvd_seven, PadicInt.isUnit_iff]
  have hle : ‖x‖ ≤ 1 := PadicInt.norm_le_one x
  constructor
  · intro hlt heq; linarith
  · intro hne; exact lt_of_le_of_ne hle hne

theorem isUnit_iff_toZMod_ne_zero (x : ℤ_[7]) :
    IsUnit x ↔ PadicInt.toZMod x ≠ 0 := by
  have h := (toZMod_eq_zero_iff_not_isUnit x).not
  simpa using h.symm

/-- Multiplicative inverse in `ℤ_[7]` of any element with nonzero mod `7` reduction. -/
noncomputable def invOfToZModNeZero (x : ℤ_[7]) (hx : PadicInt.toZMod x ≠ 0) : ℤ_[7] :=
  ((isUnit_iff_toZMod_ne_zero x).mpr hx).unit⁻¹.1

theorem mul_invOfToZModNeZero (x : ℤ_[7]) (hx : PadicInt.toZMod x ≠ 0) :
    x * invOfToZModNeZero x hx = 1 := by
  unfold invOfToZModNeZero
  exact ((isUnit_iff_toZMod_ne_zero x).mpr hx).mul_val_inv

theorem invOfToZModNeZero_mul (x : ℤ_[7]) (hx : PadicInt.toZMod x ≠ 0) :
    invOfToZModNeZero x hx * x = 1 := by
  rw [mul_comm, mul_invOfToZModNeZero]

theorem toZMod_invOfToZModNeZero (x : ℤ_[7]) (hx : PadicInt.toZMod x ≠ 0) :
    PadicInt.toZMod (invOfToZModNeZero x hx) = (PadicInt.toZMod x)⁻¹ := by
  have h1 : PadicInt.toZMod x * PadicInt.toZMod (invOfToZModNeZero x hx) = 1 := by
    rw [← map_mul, mul_invOfToZModNeZero, map_one]
  exact eq_inv_of_mul_eq_one_right h1

theorem toZModPow_eq_zero_iff_dvd_seven_pow (n : ℕ) (x : ℤ_[7]) :
    PadicInt.toZModPow n x = 0 ↔ (7 : ℤ_[7]) ^ n ∣ x := by
  rw [← RingHom.mem_ker, PadicInt.ker_toZModPow, Ideal.mem_span_singleton]
  simp

theorem norm_le_seven_neg_pow_iff_dvd (n : ℕ) (x : ℤ_[7]) :
    ‖x‖ ≤ (7 : ℝ) ^ (-(n : ℤ)) ↔ (7 : ℤ_[7]) ^ n ∣ x := by
  have h := PadicInt.norm_le_pow_iff_mem_span_pow (p := 7) x n
  rw [Ideal.mem_span_singleton] at h
  simpa using h

theorem toZMod_comp_toZModPow (n : ℕ) (hn : 1 ≤ n) (x : ℤ_[7]) :
    ZMod.castHom (dvd_pow_self 7 (by omega : n ≠ 0)) (ZMod 7) (PadicInt.toZModPow n x) =
      PadicInt.toZMod x := by
  set k : ℕ := (PadicInt.toZModPow n x).val
  have hker : PadicInt.toZModPow n (x - (k : ℤ_[7])) = 0 := by
    rw [map_sub, map_natCast, ZMod.natCast_zmod_val, sub_self]
  have hdvdn : (7 : ℤ_[7]) ^ n ∣ (x - (k : ℤ_[7])) :=
    (toZModPow_eq_zero_iff_dvd_seven_pow n _).mp hker
  have hdvd1 : (7 : ℤ_[7]) ∣ (x - (k : ℤ_[7])) :=
    dvd_trans (dvd_pow_self (7 : ℤ_[7]) (by omega : n ≠ 0)) hdvdn
  have h0 : PadicInt.toZMod (x - (k : ℤ_[7])) = 0 :=
    (toZMod_eq_zero_iff_dvd_seven _).mpr hdvd1
  rw [map_sub, map_natCast, sub_eq_zero] at h0
  rw [h0]
  have hcast : PadicInt.toZModPow n x = (k : ZMod (7 ^ n)) := (ZMod.natCast_zmod_val _).symm
  rw [hcast, map_natCast]

/-- Exact quotient `x / 7` in `ℤ_[7]` for any `x` divisible by `7`. -/
noncomputable def divSeven {x : ℤ_[7]} (h : (7 : ℤ_[7]) ∣ x) : ℤ_[7] :=
  Classical.choose h

theorem seven_mul_divSeven {x : ℤ_[7]} (h : (7 : ℤ_[7]) ∣ x) :
    (7 : ℤ_[7]) * divSeven h = x :=
  (Classical.choose_spec h).symm

theorem divSeven_unique {x y : ℤ_[7]} (h : (7 : ℤ_[7]) * y = x) :
    divSeven ⟨y, h.symm⟩ = y := by
  have h7 : (7 : ℤ_[7]) ≠ 0 := by
    intro h0
    have := congrArg (fun z : ℤ_[7] => (z : ℚ_[7])) h0
    norm_num at this
  exact mul_left_cancel₀ h7 ((seven_mul_divSeven ⟨y, h.symm⟩).trans h.symm)

theorem seven_pow_gt_mul_six (v : ℕ) : 1 + 6 * v ≤ 7 ^ v := by
  induction v with
  | zero => norm_num
  | succ v ih =>
    rw [pow_succ]
    omega

theorem seven_pow_le_of_dvd {k v : ℕ} (hk : 1 ≤ k) (hdvd : 7 ^ v ∣ k) : 7 ^ v ≤ k :=
  Nat.le_of_dvd (by omega) hdvd

/-- Crucial `7`-adic valuation inequality: for every `k ≥ 1`, `v_7(k) < k`, and for every
  `N ≤ 6` and `k ≥ N`, `v_7(k) + N ≤ k`. -/
theorem multiplicity_seven_add_le {k N : ℕ} (hk : 1 ≤ k) (hN : N ≤ 6) (hkN : N ≤ k) :
    multiplicity 7 k + N ≤ k := by
  set v : ℕ := multiplicity 7 k
  have hdvd : 7 ^ v ∣ k := pow_multiplicity_dvd 7 k
  have hle : 7 ^ v ≤ k := seven_pow_le_of_dvd hk hdvd
  by_cases hv0 : v = 0
  · omega
  · by_cases hv1 : v = 1
    · have : 7 ≤ k := by rw [hv1, pow_one] at hle; exact hle
      omega
    · have hgt : 1 + 6 * v ≤ 7 ^ v := seven_pow_gt_mul_six v
      have hv2 : 2 ≤ v := by omega
      omega

theorem multiplicity_seven_lt {k : ℕ} (hk : 1 ≤ k) : multiplicity 7 k < k := by
  have h := multiplicity_seven_add_le hk (by norm_num : 1 ≤ 6) hk
  omega

theorem padic_norm_natCast_inv_le (k : ℕ) (hk : 1 ≤ k) :
    ‖((k : ℚ_[7])⁻¹)‖ ≤ (k : ℝ) := by
  have hk0 : (k : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [norm_inv, Padic.norm_eq_zpow_neg_valuation hk0, Padic.valuation_natCast]
  rw [zpow_neg, inv_inv, zpow_natCast]
  have hdvd : 7 ^ multiplicity 7 k ∣ k := pow_multiplicity_dvd 7 k
  have hle : (7 ^ multiplicity 7 k : ℕ) ≤ k := seven_pow_le_of_dvd hk hdvd
  exact_mod_cast hle

theorem padic_norm_seven_pow (k : ℕ) :
    ‖(7 : ℚ_[7]) ^ k‖ = (7 : ℝ) ^ (-(k : ℤ)) := by
  simpa using Padic.norm_p_pow (p := 7) k

theorem padic_norm_seven_pow_div_nat (k : ℕ) (hk : 1 ≤ k) :
    ‖(7 : ℚ_[7]) ^ k / (k : ℚ_[7])‖ = (7 : ℝ) ^ (-(k - multiplicity 7 k : ℤ)) := by
  have hk0 : (k : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h7r : ((7 : ℕ) : ℝ) = (7 : ℝ) := by norm_num
  rw [div_eq_mul_inv, norm_mul, norm_inv, padic_norm_seven_pow,
    Padic.norm_eq_zpow_neg_valuation hk0, Padic.valuation_natCast, h7r,
    ← zpow_neg, neg_neg, ← zpow_add₀ (by norm_num : (7 : ℝ) ≠ 0)]
  congr 1
  omega

theorem padic_norm_seven_pow_div_nat_le_one (k : ℕ) (hk : 1 ≤ k) :
    ‖(7 : ℚ_[7]) ^ k / (k : ℚ_[7])‖ ≤ 1 := by
  rw [padic_norm_seven_pow_div_nat k hk]
  have hlt : multiplicity 7 k < k := multiplicity_seven_lt hk
  have hexp : (-(k - multiplicity 7 k : ℤ)) ≤ 0 := by omega
  exact zpow_le_one_of_nonpos₀ (by norm_num : (1 : ℝ) ≤ 7) hexp

/-- Exact `ℤ_[7]` element representing `(a : ℚ_[7]) * 7^k / k` for any `k ≥ 1` and `a : ℤ_[7]`. -/
noncomputable def scaleDiv7Pow (k : ℕ) (hk : 1 ≤ k) (a : ℤ_[7]) : ℤ_[7] :=
  ⟨(a : ℚ_[7]) * ((7 : ℚ_[7]) ^ k / (k : ℚ_[7])), by
    change ‖(a : ℚ_[7]) * ((7 : ℚ_[7]) ^ k / (k : ℚ_[7]))‖ ≤ 1
    rw [norm_mul]
    calc ‖(a : ℚ_[7])‖ * ‖(7 : ℚ_[7]) ^ k / (k : ℚ_[7])‖
        ≤ 1 * 1 := mul_le_mul (by rw [PadicInt.norm_coe]; exact PadicInt.norm_le_one a)
          (padic_norm_seven_pow_div_nat_le_one k hk) (norm_nonneg _) (by norm_num)
      _ = 1 := mul_one 1⟩

theorem coe_scaleDiv7Pow (k : ℕ) (hk : 1 ≤ k) (a : ℤ_[7]) :
    (scaleDiv7Pow k hk a : ℚ_[7]) = (a : ℚ_[7]) * (7 : ℚ_[7]) ^ k / (k : ℚ_[7]) := by
  simp [scaleDiv7Pow, mul_div_assoc]

theorem scaleDiv7Pow_zero (k : ℕ) (hk : 1 ≤ k) : scaleDiv7Pow k hk 0 = 0 := by
  apply PadicInt.coe_inj.mp
  simp [coe_scaleDiv7Pow]

theorem scaleDiv7Pow_add (k : ℕ) (hk : 1 ≤ k) (a b : ℤ_[7]) :
    scaleDiv7Pow k hk (a + b) = scaleDiv7Pow k hk a + scaleDiv7Pow k hk b := by
  apply PadicInt.coe_inj.mp
  simp only [coe_scaleDiv7Pow, PadicInt.coe_add]
  ring

theorem scaleDiv7Pow_mul_left (k : ℕ) (hk : 1 ≤ k) (c a : ℤ_[7]) :
    scaleDiv7Pow k hk (c * a) = c * scaleDiv7Pow k hk a := by
  apply PadicInt.coe_inj.mp
  simp only [coe_scaleDiv7Pow, PadicInt.coe_mul]
  ring

theorem norm_scaleDiv7Pow (k : ℕ) (hk : 1 ≤ k) (a : ℤ_[7]) :
    ‖scaleDiv7Pow k hk a‖ = ‖a‖ * (7 : ℝ) ^ (-(k - multiplicity 7 k : ℤ)) := by
  rw [PadicInt.norm_def, coe_scaleDiv7Pow, mul_div_assoc, norm_mul,
    PadicInt.norm_coe, padic_norm_seven_pow_div_nat k hk]

theorem norm_scaleDiv7Pow_le (k : ℕ) (hk : 1 ≤ k) (a : ℤ_[7]) :
    ‖scaleDiv7Pow k hk a‖ ≤ (7 : ℝ) ^ (-(k - multiplicity 7 k : ℤ)) := by
  rw [norm_scaleDiv7Pow]
  calc ‖a‖ * (7 : ℝ) ^ (-(k - multiplicity 7 k : ℤ))
      ≤ 1 * (7 : ℝ) ^ (-(k - multiplicity 7 k : ℤ)) :=
        mul_le_mul_of_nonneg_right (PadicInt.norm_le_one a) (by positivity)
    _ = (7 : ℝ) ^ (-(k - multiplicity 7 k : ℤ)) := one_mul _

theorem norm_scaleDiv7Pow_le_linear_geom (k : ℕ) (hk : 1 ≤ k) (a : ℤ_[7]) :
    ‖scaleDiv7Pow k hk a‖ ≤ (k : ℝ) * ((7 : ℝ)⁻¹) ^ k := by
  rw [PadicInt.norm_def, coe_scaleDiv7Pow, div_eq_mul_inv, norm_mul, norm_mul,
    PadicInt.norm_coe, padic_norm_seven_pow]
  have ha : ‖a‖ ≤ 1 := PadicInt.norm_le_one a
  have hkinv : ‖((k : ℚ_[7])⁻¹)‖ ≤ (k : ℝ) := padic_norm_natCast_inv_le k hk
  have h7 : (7 : ℝ) ^ (-(k : ℤ)) = ((7 : ℝ)⁻¹) ^ k := by
    rw [zpow_neg, zpow_natCast, inv_pow]
  rw [h7]
  calc ‖a‖ * ((7 : ℝ)⁻¹) ^ k * ‖((k : ℚ_[7])⁻¹)‖
      ≤ 1 * ((7 : ℝ)⁻¹) ^ k * (k : ℝ) := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right ha (by positivity)) hkinv (norm_nonneg _) (by positivity)
    _ = (k : ℝ) * ((7 : ℝ)⁻¹) ^ k := by ring

theorem seven_pow_dvd_scaleDiv7Pow {k N : ℕ} (hk : 1 ≤ k) (hN : N ≤ 6) (hkN : N ≤ k) (a : ℤ_[7]) :
    (7 : ℤ_[7]) ^ N ∣ scaleDiv7Pow k hk a := by
  rw [← norm_le_seven_neg_pow_iff_dvd]
  refine le_trans (norm_scaleDiv7Pow_le k hk a) ?_
  have hle : multiplicity 7 k + N ≤ k := multiplicity_seven_add_le hk hN hkN
  exact zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 7) (by omega)

theorem toZModPow_scaleDiv7Pow_eq_zero {k N : ℕ} (hk : 1 ≤ k) (hN : N ≤ 6) (hkN : N ≤ k) (a : ℤ_[7]) :
    PadicInt.toZModPow N (scaleDiv7Pow k hk a) = 0 :=
  (toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr (seven_pow_dvd_scaleDiv7Pow hk hN hkN a)

theorem padicInt_coe_ofNat (n : ℕ) [n.AtLeastTwo] :
    ((OfNat.ofNat n : ℤ_[7]) : ℚ_[7]) = OfNat.ofNat n := by
  exact_mod_cast PadicInt.coe_natCast (p := 7) n

theorem natCast_mul_scaleDiv7Pow (k : ℕ) (hk : 1 ≤ k) (a : ℤ_[7]) :
    (k : ℤ_[7]) * scaleDiv7Pow k hk a = a * (7 : ℤ_[7]) ^ k := by
  apply PadicInt.coe_inj.mp
  have hk0 : (k : ℚ_[7]) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h7coe : ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) := padicInt_coe_ofNat 7
  simp only [PadicInt.coe_mul, PadicInt.coe_natCast, PadicInt.coe_pow, h7coe, coe_scaleDiv7Pow]
  field_simp [hk0]

theorem toZModPow_scaleDiv7Pow_small {k N : ℕ} (hk : 1 ≤ k) (a : ℤ_[7])
    (invk : ZMod (7 ^ N)) (hinvk : (k : ZMod (7 ^ N)) * invk = 1) :
    PadicInt.toZModPow N (scaleDiv7Pow k hk a) =
      invk * PadicInt.toZModPow N a * (7 : ZMod (7 ^ N)) ^ k := by
  have hmul := congrArg (PadicInt.toZModPow N) (natCast_mul_scaleDiv7Pow k hk a)
  simp only [map_mul, map_natCast, map_pow, map_ofNat] at hmul
  have hleft := congrArg (fun z => invk * z) hmul
  rw [← mul_assoc, mul_comm invk (k : ZMod (7 ^ N)), hinvk, one_mul] at hleft
  rw [hleft]; ring

/-! ## Section 2: Convergent Power Series Evaluation `evalPS` and Integration `intPS` -/

theorem summable_geom_seven_inv : Summable (fun n : ℕ => ((7 : ℝ)⁻¹) ^ n) :=
  summable_geometric_of_lt_one (by positivity) (by norm_num)

theorem summable_nat_mul_geom_seven_inv :
    Summable (fun n : ℕ => ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n + 1)) := by
  have hbound : Summable (fun n : ℕ => ((2 : ℝ) / 7) ^ n) :=
    summable_geometric_of_lt_one (by positivity) (by norm_num)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbound
  have h2pow : (n + 1 : ℝ) ≤ 2 ^ n := by
    induction n with
    | zero => norm_num
    | succ k ih =>
      have hk1 : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)
      push_cast at ih ⊢
      rw [pow_succ]
      linarith
  calc ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n + 1)
      = ((n + 1 : ℝ) * ((7 : ℝ)⁻¹) ^ n) * (7 : ℝ)⁻¹ := by push_cast; rw [pow_succ]; ring
    _ ≤ (2 ^ n * ((7 : ℝ)⁻¹) ^ n) * 1 := by
        apply mul_le_mul (mul_le_mul_of_nonneg_right h2pow (by positivity))
          (by norm_num) (by positivity) (by positivity)
    _ = ((2 : ℝ) / 7) ^ n := by rw [mul_one, ← mul_pow]; ring_nf

theorem summable_powerSeries_term (f : PowerSeries ℤ_[7]) {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) :
    Summable (fun n : ℕ => PowerSeries.coeff n f * t ^ n) := by
  have ht_norm : ‖t‖ ≤ (7 : ℝ)⁻¹ :=
    (toZMod_eq_zero_iff_norm_le t).mp ((toZMod_eq_zero_iff_dvd_seven t).mpr ht)
  refine Summable.of_norm_bounded summable_geom_seven_inv (fun n => ?_)
  rw [norm_mul, norm_pow]
  calc ‖PowerSeries.coeff n f‖ * ‖t‖ ^ n
      ≤ 1 * ((7 : ℝ)⁻¹) ^ n :=
        mul_le_mul (PadicInt.norm_le_one _) (pow_le_pow_left₀ (norm_nonneg t) ht_norm n)
          (pow_nonneg (norm_nonneg t) n) (by norm_num)
    _ = ((7 : ℝ)⁻¹) ^ n := one_mul _

/-- Continuous reduction mod `7^N` kills any `tsum` whose terms vanish mod `7^N` beyond `N`. -/
theorem toZModPow_tsum_range {N : ℕ} {g : ℕ → ℤ_[7]} (hsum : Summable g)
    (htail : ∀ n : ℕ, N ≤ n → (7 : ℤ_[7]) ^ N ∣ g n) :
    PadicInt.toZModPow N (∑' n : ℕ, g n) = ∑ n ∈ Finset.range N, PadicInt.toZModPow N (g n) := by
  have hsplit : (∑' n : ℕ, g n) = (∑ n ∈ Finset.range N, g n) + ∑' n : ℕ, g (n + N) :=
    (hsum.sum_add_tsum_nat_add N).symm
  have hsum_tail : Summable (fun n : ℕ => g (n + N)) := (summable_nat_add_iff N).mpr hsum
  have htail_norm : ‖∑' n : ℕ, g (n + N)‖ ≤ (7 : ℝ) ^ (-(N : ℤ)) := by
    refine norm_tsum_le_of_forall_norm_le (by positivity) hsum_tail (fun n => ?_)
    exact (norm_le_seven_neg_pow_iff_dvd N _).mpr (htail (n + N) (by omega))
  have htail_zero : PadicInt.toZModPow N (∑' n : ℕ, g (n + N)) = 0 :=
    (toZModPow_eq_zero_iff_dvd_seven_pow N _).mpr ((norm_le_seven_neg_pow_iff_dvd N _).mp htail_norm)
  rw [hsplit, map_add, htail_zero, add_zero, map_sum]

/-- Evaluation of a formal power series `f ∈ ℤ_[7][[T]]` at `t ∈ 7 ℤ_[7]`. -/
noncomputable def evalPSFun (t : ℤ_[7]) (f : PowerSeries ℤ_[7]) : ℤ_[7] :=
  ∑' n : ℕ, PowerSeries.coeff n f * t ^ n

theorem toZModPow_evalPSFun (N : ℕ) (f : PowerSeries ℤ_[7]) {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) :
    PadicInt.toZModPow N (evalPSFun t f) =
      ∑ n ∈ Finset.range N, PadicInt.toZModPow N (PowerSeries.coeff n f) * (PadicInt.toZModPow N t) ^ n := by
  rw [evalPSFun, toZModPow_tsum_range (summable_powerSeries_term f ht)]
  · refine Finset.sum_congr rfl fun n _ => ?_
    simp [map_mul, map_pow]
  · intro n hn
    rcases ht with ⟨m, rfl⟩
    have hpow : (7 : ℤ_[7]) ^ N ∣ (7 : ℤ_[7]) ^ n := pow_dvd_pow 7 hn
    rw [mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_left hpow _) _

theorem evalPSFun_zero_arg (f : PowerSeries ℤ_[7]) :
    evalPSFun 0 f = PowerSeries.constantCoeff f := by
  rw [evalPSFun, (summable_powerSeries_term f (dvd_zero 7)).tsum_eq_zero_add]
  have htail : (∑' n : ℕ, PowerSeries.coeff (n + 1) f * (0 : ℤ_[7]) ^ (n + 1)) = 0 := by
    simp [zero_pow (Nat.succ_ne_zero _)]
  rw [htail, add_zero, pow_zero, mul_one, PowerSeries.coeff_zero_eq_constantCoeff]

theorem evalPSFun_one {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) : evalPSFun t 1 = 1 := by
  rw [evalPSFun, (summable_powerSeries_term 1 ht).tsum_eq_zero_add]
  have htail : (∑' n : ℕ, PowerSeries.coeff (n + 1) (1 : PowerSeries ℤ_[7]) * t ^ (n + 1)) = 0 := by
    simp [PowerSeries.coeff_one]
  rw [htail, add_zero, PowerSeries.coeff_one]
  simp

theorem evalPSFun_add {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) (f g : PowerSeries ℤ_[7]) :
    evalPSFun t (f + g) = evalPSFun t f + evalPSFun t g := by
  rw [evalPSFun, evalPSFun, evalPSFun,
    ← (summable_powerSeries_term f ht).tsum_add (summable_powerSeries_term g ht)]
  congr 1; ext n; rw [map_add, add_mul]

private theorem zmodPow_mul_finset_sum_trunc {N : ℕ} (a b : ℕ → ZMod (7 ^ N))
    (τ : ZMod (7 ^ N)) (hτ : τ ^ N = 0) :
    (∑ i ∈ Finset.range N, a i * τ ^ i) * (∑ j ∈ Finset.range N, b j * τ ^ j) =
      ∑ n ∈ Finset.range N,
        (∑ k ∈ Finset.range (n + 1), a k * b (n - k)) * τ ^ n := by
  rw [Finset.sum_mul_sum, ← Finset.sum_product']
  have hpow0 : ∀ k : ℕ, N ≤ k → τ ^ k = 0 := by
    intro k hk
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hτ, zero_mul]
  have hprod :
      (∑ x ∈ Finset.range N ×ˢ Finset.range N, a x.1 * τ ^ x.1 * (b x.2 * τ ^ x.2)) =
      ∑ x ∈ Finset.range N ×ˢ Finset.range N, a x.1 * b x.2 * τ ^ (x.1 + x.2) :=
    Finset.sum_congr rfl fun x _ => by rw [pow_add]; ring
  rw [hprod]
  have hsplit :
      (∑ x ∈ Finset.range N ×ˢ Finset.range N, a x.1 * b x.2 * τ ^ (x.1 + x.2)) =
      ∑ x ∈ (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N),
        a x.1 * b x.2 * τ ^ (x.1 + x.2) := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun x hx hnot => ?_
    simp only [Finset.mem_filter, not_and, not_lt] at hnot
    rw [hpow0 _ (hnot hx), mul_zero]
  rw [hsplit]
  have hbi : (Finset.range N ×ˢ Finset.range N).filter (fun p => p.1 + p.2 < N) =
      (Finset.range N).biUnion (fun n => Finset.image (fun k => (k, n - k)) (Finset.range (n + 1))) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
      Finset.mem_image]
    constructor
    · rintro ⟨⟨_, _⟩, hij⟩
      refine ⟨i + j, hij, i, by omega, ?_⟩
      ext <;> dsimp
      omega
    · rintro ⟨n, hn, k, hk, hpair⟩
      have hi : k = i := congrArg Prod.fst hpair
      have hj : n - k = j := congrArg Prod.snd hpair
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  rw [hbi, Finset.sum_biUnion]
  · refine Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_image (fun x _ y _ hxy => congrArg Prod.fst hxy), Finset.sum_mul]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkn : k + (n - k) = n := Nat.add_sub_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    rw [hkn]
  · intro m _ n _ hmn
    rw [Function.onFun, Finset.disjoint_left]
    intro p hm hn
    rw [Finset.mem_image] at hm hn
    rcases hm with ⟨k1, hk1, rfl⟩
    rcases hn with ⟨k2, hk2, heq⟩
    have h1 : k2 = k1 := congrArg Prod.fst heq
    have h2 : n - k2 = m - k1 := congrArg Prod.snd heq
    have hlt1 : k1 ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk1)
    have hlt2 : k2 ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk2)
    omega

theorem evalPSFun_mul {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) (f g : PowerSeries ℤ_[7]) :
    evalPSFun t (f * g) = evalPSFun t f * evalPSFun t g := by
  rw [← PadicInt.ext_of_toZModPow]
  intro N
  rw [map_mul, toZModPow_evalPSFun N (f * g) ht, toZModPow_evalPSFun N f ht,
    toZModPow_evalPSFun N g ht]
  have hτ : (PadicInt.toZModPow N t) ^ N = 0 := by
    rw [← map_pow, toZModPow_eq_zero_iff_dvd_seven_pow]
    rcases ht with ⟨m, rfl⟩
    rw [mul_pow]
    exact dvd_mul_right _ _
  rw [zmodPow_mul_finset_sum_trunc _ _ _ hτ]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g),
    map_sum]
  congr 1
  refine Finset.sum_congr rfl fun k _ => by rw [map_mul]

/-- Convergent evaluation ring homomorphism `PowerSeries ℤ_[7] →+* ℤ_[7]` at any `t ∈ 7 ℤ_[7]`. -/
noncomputable def evalPS (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) : PowerSeries ℤ_[7] →+* ℤ_[7] where
  toFun := evalPSFun t
  map_one' := evalPSFun_one ht
  map_mul' := evalPSFun_mul ht
  map_zero' := by
    have h0 := evalPSFun_add ht 0 0
    rw [add_zero] at h0
    linear_combination -h0
  map_add' := evalPSFun_add ht

theorem evalPS_C {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) (c : ℤ_[7]) :
    evalPS t ht (PowerSeries.C c) = c := by
  change evalPSFun t (PowerSeries.C c) = c
  rw [evalPSFun, (summable_powerSeries_term (PowerSeries.C c) ht).tsum_eq_zero_add]
  have htail : (∑' n : ℕ, PowerSeries.coeff (n + 1) (PowerSeries.C c) * t ^ (n + 1)) = 0 := by
    simp
  rw [htail, add_zero, PowerSeries.coeff_C]
  simp

theorem evalPS_X {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) :
    evalPS t ht PowerSeries.X = t := by
  change evalPSFun t PowerSeries.X = t
  have h1 := summable_powerSeries_term PowerSeries.X ht
  rw [evalPSFun, h1.tsum_eq_zero_add, ((summable_nat_add_iff 1).mpr h1).tsum_eq_zero_add]
  have h0 : PowerSeries.coeff 0 (PowerSeries.X : PowerSeries ℤ_[7]) = 0 := by simp
  have h1c : PowerSeries.coeff 1 (PowerSeries.X : PowerSeries ℤ_[7]) = 1 := by simp
  have htail : (∑' n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X : PowerSeries ℤ_[7]) * t ^ (n + 2)) = 0 := by
    have hfun : ∀ n : ℕ, PowerSeries.coeff (n + 2) (PowerSeries.X : PowerSeries ℤ_[7]) * t ^ (n + 2) = 0 := by
      intro n
      have hc : PowerSeries.coeff (n + 2) (PowerSeries.X : PowerSeries ℤ_[7]) = 0 := by
        have := PowerSeries.coeff_X_pow (R := ℤ_[7]) (n + 2) 1
        simpa using this
      simp [hc]
    simp_rw [hfun]
    exact tsum_zero
  rw [h0, h1c, htail]; ring

theorem toZMod_evalPS {t : ℤ_[7]} (ht : (7 : ℤ_[7]) ∣ t) (f : PowerSeries ℤ_[7]) :
    PadicInt.toZMod (evalPS t ht f) = PadicInt.toZMod (PowerSeries.constantCoeff f) := by
  have h1 := toZMod_comp_toZModPow 1 le_rfl (evalPS t ht f)
  rw [← h1]
  change ZMod.castHom _ (ZMod 7) (PadicInt.toZModPow 1 (evalPSFun t f)) = _
  rw [toZModPow_evalPSFun 1 f ht, Finset.sum_range_one, pow_zero, mul_one,
    PowerSeries.coeff_zero_eq_constantCoeff, toZMod_comp_toZModPow 1 le_rfl]

/-- Term-by-term integral coefficients of `f(T) dT` evaluated on `T = 7 * m`:
  `intPSCoeff f 0 = 0`, `intPSCoeff f (n + 1) = (f.coeff n) * 7^(n + 1) / (n + 1) ∈ ℤ_[7]`. -/
noncomputable def intPSCoeff (f : PowerSeries ℤ_[7]) : ℕ → ℤ_[7]
  | 0 => 0
  | n + 1 => scaleDiv7Pow (n + 1) (Nat.succ_pos n) (PowerSeries.coeff n f)

theorem intPSCoeff_zero (f : PowerSeries ℤ_[7]) : intPSCoeff f 0 = 0 := rfl

theorem seven_dvd_intPSCoeff (f : PowerSeries ℤ_[7]) (n : ℕ) :
    (7 : ℤ_[7]) ∣ intPSCoeff f n := by
  cases n with
  | zero => exact dvd_zero 7
  | succ k =>
    simpa [intPSCoeff, pow_one] using
      seven_pow_dvd_scaleDiv7Pow (k := k + 1) (N := 1) (Nat.succ_pos k) (by norm_num) (Nat.succ_pos k)
        (PowerSeries.coeff k f)

theorem seven_sq_dvd_intPSCoeff_ge_two (f : PowerSeries ℤ_[7]) {n : ℕ} (hn : 2 ≤ n) :
    (7 : ℤ_[7]) ^ 2 ∣ intPSCoeff f n := by
  cases n with
  | zero => omega
  | succ k =>
    exact seven_pow_dvd_scaleDiv7Pow (k := k + 1) (N := 2) (Nat.succ_pos k) (by norm_num) hn
      (PowerSeries.coeff k f)

theorem norm_intPSCoeff_le (f : PowerSeries ℤ_[7]) {n : ℕ} (hn : 1 ≤ n) :
    ‖intPSCoeff f n‖ ≤ (7 : ℝ) ^ (-(n - multiplicity 7 n : ℤ)) := by
  cases n with
  | zero => omega
  | succ k => exact norm_scaleDiv7Pow_le (k + 1) (Nat.succ_pos k) (PowerSeries.coeff k f)

theorem summable_intPS_term (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    Summable (fun n : ℕ => intPSCoeff f n * m ^ n) := by
  rw [← summable_nat_add_iff 1]
  refine Summable.of_norm_bounded summable_nat_mul_geom_seven_inv (fun n => ?_)
  rw [norm_mul, norm_pow]
  calc ‖intPSCoeff f (n + 1)‖ * ‖m‖ ^ (n + 1)
      ≤ ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n + 1) * 1 := by
        apply mul_le_mul (norm_scaleDiv7Pow_le_linear_geom (n + 1) (Nat.succ_pos n) _)
          (pow_le_one₀ (norm_nonneg m) (PadicInt.norm_le_one m)) (by positivity) (by positivity)
    _ = ((n + 1 : ℕ) : ℝ) * ((7 : ℝ)⁻¹) ^ (n + 1) := mul_one _

/-- Convergent term-by-term antiderivative `∫_0^{7m} f(T) dT ∈ ℤ_[7]` of `f ∈ ℤ_[7][[T]]`. -/
noncomputable def intPS (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) : ℤ_[7] :=
  ∑' n : ℕ, intPSCoeff f n * m ^ n

/-- Convergent antiderivative evaluated at any `t ∈ 7 ℤ_[7]`. -/
noncomputable def intPSAt (f : PowerSeries ℤ_[7]) (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) : ℤ_[7] :=
  intPS f (divSeven ht)

theorem intPSAt_seven_mul (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    intPSAt f (7 * m) (dvd_mul_right 7 m) = intPS f m := by
  unfold intPSAt
  rw [divSeven_unique rfl]

theorem intPS_zero (f : PowerSeries ℤ_[7]) : intPS f 0 = 0 := by
  rw [intPS, (summable_intPS_term f 0).tsum_eq_zero_add, intPSCoeff_zero, zero_mul, zero_add]
  have hfun : ∀ n : ℕ, intPSCoeff f (n + 1) * (0 : ℤ_[7]) ^ (n + 1) = 0 := fun n => by
    simp [zero_pow (Nat.succ_ne_zero n)]
  simp_rw [hfun]
  exact tsum_zero

theorem seven_dvd_intPS (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    (7 : ℤ_[7]) ∣ intPS f m := by
  have h1 : (7 : ℤ_[7]) ^ 1 ∣ intPS f m := by
    rw [← norm_le_seven_neg_pow_iff_dvd 1]
    refine norm_tsum_le_of_forall_norm_le (by positivity) (summable_intPS_term f m) (fun n => ?_)
    have hd : (7 : ℤ_[7]) ^ 1 ∣ intPSCoeff f n * m ^ n := by
      rw [pow_one]; exact dvd_mul_of_dvd_left (seven_dvd_intPSCoeff f n) _
    exact (norm_le_seven_neg_pow_iff_dvd 1 _).mpr hd
  simpa using h1

theorem intPS_add (f g : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    intPS (f + g) m = intPS f m + intPS g m := by
  rw [intPS, intPS, intPS, ← (summable_intPS_term f m).tsum_add (summable_intPS_term g m)]
  congr 1; ext n
  cases n with
  | zero => simp [intPSCoeff]
  | succ k => simp [intPSCoeff, map_add, scaleDiv7Pow_add, add_mul]

theorem intPS_C_mul (c : ℤ_[7]) (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    intPS (PowerSeries.C c * f) m = c * intPS f m := by
  rw [intPS, intPS, ← (summable_intPS_term f m).tsum_mul_left c]
  congr 1; ext n
  cases n with
  | zero => simp [intPSCoeff]
  | succ k =>
    simp only [intPSCoeff, PowerSeries.coeff_C_mul, scaleDiv7Pow_mul_left, mul_assoc]

theorem toZModPow3_intPS (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    PadicInt.toZModPow 3 (intPS f m) =
      7 * PadicInt.toZModPow 3 (PowerSeries.coeff 0 f) * PadicInt.toZModPow 3 m
      + 196 * PadicInt.toZModPow 3 (PowerSeries.coeff 1 f) * (PadicInt.toZModPow 3 m) ^ 2 := by
  rw [intPS, toZModPow_tsum_range (N := 3) (summable_intPS_term f m)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp only [intPSCoeff, map_zero, zero_mul, zero_add, pow_one, map_mul, map_pow]
    have h1 := toZModPow_scaleDiv7Pow_small (k := 1) (N := 3) (by norm_num)
      (PowerSeries.coeff 0 f) 1 (by decide)
    have h2 := toZModPow_scaleDiv7Pow_small (k := 2) (N := 3) (by norm_num)
      (PowerSeries.coeff 1 f) 172 (by decide)
    rw [h1, h2]
    have hc : (172 : ZMod (7 ^ 3)) * (7 : ZMod (7 ^ 3)) ^ 2 = 196 := by decide
    have h7 : (1 : ZMod (7 ^ 3)) * (7 : ZMod (7 ^ 3)) ^ 1 = 7 := by decide
    linear_combination (PadicInt.toZModPow 3 (PowerSeries.coeff 0 f) * PadicInt.toZModPow 3 m) * h7
      + (PadicInt.toZModPow 3 (PowerSeries.coeff 1 f) * (PadicInt.toZModPow 3 m) ^ 2) * hc
  · intro n hn
    cases n with
    | zero => omega
    | succ k =>
      exact dvd_mul_of_dvd_left
        (seven_pow_dvd_scaleDiv7Pow (k := k + 1) (N := 3) (Nat.succ_pos k) (by norm_num) hn _) _

theorem toZModPow5_intPS (f : PowerSeries ℤ_[7]) (m : ℤ_[7]) :
    PadicInt.toZModPow 5 (intPS f m) =
      7 * PadicInt.toZModPow 5 (PowerSeries.coeff 0 f) * PadicInt.toZModPow 5 m
      + 8428 * PadicInt.toZModPow 5 (PowerSeries.coeff 1 f) * (PadicInt.toZModPow 5 m) ^ 2
      + 11319 * PadicInt.toZModPow 5 (PowerSeries.coeff 2 f) * (PadicInt.toZModPow 5 m) ^ 3
      + 4802 * PadicInt.toZModPow 5 (PowerSeries.coeff 3 f) * (PadicInt.toZModPow 5 m) ^ 4 := by
  rw [intPS, toZModPow_tsum_range (N := 5) (summable_intPS_term f m)]
  · rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_one]
    simp only [intPSCoeff, map_zero, zero_mul, zero_add, pow_one, map_mul, map_pow]
    have h1 := toZModPow_scaleDiv7Pow_small (k := 1) (N := 5) (by norm_num)
      (PowerSeries.coeff 0 f) 1 (by decide)
    have h2 := toZModPow_scaleDiv7Pow_small (k := 2) (N := 5) (by norm_num)
      (PowerSeries.coeff 1 f) 8404 (by decide)
    have h3 := toZModPow_scaleDiv7Pow_small (k := 3) (N := 5) (by norm_num)
      (PowerSeries.coeff 2 f) 11205 (by decide)
    have h4 := toZModPow_scaleDiv7Pow_small (k := 4) (N := 5) (by norm_num)
      (PowerSeries.coeff 3 f) 4202 (by decide)
    rw [h1, h2, h3, h4]
    have c1 : (1 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 1 = 7 := by decide
    have c2 : (8404 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 2 = 8428 := by decide
    have c3 : (11205 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 3 = 11319 := by decide
    have c4 : (4202 : ZMod (7 ^ 5)) * (7 : ZMod (7 ^ 5)) ^ 4 = 4802 := by decide
    linear_combination
      (PadicInt.toZModPow 5 (PowerSeries.coeff 0 f) * PadicInt.toZModPow 5 m) * c1
      + (PadicInt.toZModPow 5 (PowerSeries.coeff 1 f) * (PadicInt.toZModPow 5 m) ^ 2) * c2
      + (PadicInt.toZModPow 5 (PowerSeries.coeff 2 f) * (PadicInt.toZModPow 5 m) ^ 3) * c3
      + (PadicInt.toZModPow 5 (PowerSeries.coeff 3 f) * (PadicInt.toZModPow 5 m) ^ 4) * c4
  · intro n hn
    cases n with
    | zero => omega
    | succ k =>
      exact dvd_mul_of_dvd_left
        (seven_pow_dvd_scaleDiv7Pow (k := k + 1) (N := 5) (Nat.succ_pos k) (by norm_num) hn _) _

/-! ## Section 3: Truncated Power Series `ModSer5` Over `ZMod (7^5)` for Fast Verification -/

/-- Truncated power series `c0 + c1 T + c2 T^2 + c3 T^3 + c4 T^4` over `ZMod (7^5)`. -/
structure ModSer5 where
  c0 : ZMod (7 ^ 5)
  c1 : ZMod (7 ^ 5)
  c2 : ZMod (7 ^ 5)
  c3 : ZMod (7 ^ 5)
  c4 : ZMod (7 ^ 5)
  deriving DecidableEq

theorem ModSer5.ext {x y : ModSer5} (h0 : x.c0 = y.c0) (h1 : x.c1 = y.c1) (h2 : x.c2 = y.c2) (h3 : x.c3 = y.c3) (h4 : x.c4 = y.c4) : x = y := by
  cases x; cases y; cases h0; cases h1; cases h2; cases h3; cases h4; rfl

namespace ModSer5

def zero : ModSer5 := ⟨0, 0, 0, 0, 0⟩
def one : ModSer5 := ⟨1, 0, 0, 0, 0⟩
def ofConst (a : ZMod (7 ^ 5)) : ModSer5 := ⟨a, 0, 0, 0, 0⟩
def lin (a : ZMod (7 ^ 5)) : ModSer5 := ⟨a, 1, 0, 0, 0⟩
def neg (a : ModSer5) : ModSer5 := ⟨-a.c0, -a.c1, -a.c2, -a.c3, -a.c4⟩
def sum (a b : ModSer5) : ModSer5 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4⟩
def diff (a b : ModSer5) : ModSer5 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4⟩
def mul (a b : ModSer5) : ModSer5 :=
  ⟨a.c0 * b.c0,
   a.c0 * b.c1 + a.c1 * b.c0,
   a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0,
   a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0,
   a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0⟩

instance : Zero ModSer5 := ⟨zero⟩
instance : One ModSer5 := ⟨one⟩
instance : Add ModSer5 := ⟨sum⟩
instance : Neg ModSer5 := ⟨neg⟩
instance : Sub ModSer5 := ⟨diff⟩
instance : Mul ModSer5 := ⟨mul⟩
instance : NatCast ModSer5 := ⟨fun n => ofConst n⟩
instance : IntCast ModSer5 := ⟨fun z => ofConst z⟩

@[simp] lemma zero_c0 : (0 : ModSer5).c0 = 0 := rfl
@[simp] lemma zero_c1 : (0 : ModSer5).c1 = 0 := rfl
@[simp] lemma zero_c2 : (0 : ModSer5).c2 = 0 := rfl
@[simp] lemma zero_c3 : (0 : ModSer5).c3 = 0 := rfl
@[simp] lemma zero_c4 : (0 : ModSer5).c4 = 0 := rfl
@[simp] lemma one_c0 : (1 : ModSer5).c0 = 1 := rfl
@[simp] lemma one_c1 : (1 : ModSer5).c1 = 0 := rfl
@[simp] lemma one_c2 : (1 : ModSer5).c2 = 0 := rfl
@[simp] lemma one_c3 : (1 : ModSer5).c3 = 0 := rfl
@[simp] lemma one_c4 : (1 : ModSer5).c4 = 0 := rfl
@[simp] lemma sum_c0 (a b : ModSer5) : (a + b).c0 = a.c0 + b.c0 := rfl
@[simp] lemma sum_c1 (a b : ModSer5) : (a + b).c1 = a.c1 + b.c1 := rfl
@[simp] lemma sum_c2 (a b : ModSer5) : (a + b).c2 = a.c2 + b.c2 := rfl
@[simp] lemma sum_c3 (a b : ModSer5) : (a + b).c3 = a.c3 + b.c3 := rfl
@[simp] lemma sum_c4 (a b : ModSer5) : (a + b).c4 = a.c4 + b.c4 := rfl
@[simp] lemma neg_c0 (a : ModSer5) : (-a).c0 = -a.c0 := rfl
@[simp] lemma neg_c1 (a : ModSer5) : (-a).c1 = -a.c1 := rfl
@[simp] lemma neg_c2 (a : ModSer5) : (-a).c2 = -a.c2 := rfl
@[simp] lemma neg_c3 (a : ModSer5) : (-a).c3 = -a.c3 := rfl
@[simp] lemma neg_c4 (a : ModSer5) : (-a).c4 = -a.c4 := rfl
@[simp] lemma sub_c0 (a b : ModSer5) : (a - b).c0 = a.c0 - b.c0 := rfl
@[simp] lemma sub_c1 (a b : ModSer5) : (a - b).c1 = a.c1 - b.c1 := rfl
@[simp] lemma sub_c2 (a b : ModSer5) : (a - b).c2 = a.c2 - b.c2 := rfl
@[simp] lemma sub_c3 (a b : ModSer5) : (a - b).c3 = a.c3 - b.c3 := rfl
@[simp] lemma sub_c4 (a b : ModSer5) : (a - b).c4 = a.c4 - b.c4 := rfl
@[simp] lemma mul_c0 (a b : ModSer5) : (a * b).c0 = a.c0 * b.c0 := rfl
@[simp] lemma mul_c1 (a b : ModSer5) : (a * b).c1 = a.c0 * b.c1 + a.c1 * b.c0 := rfl
@[simp] lemma mul_c2 (a b : ModSer5) : (a * b).c2 = a.c0 * b.c2 + a.c1 * b.c1 + a.c2 * b.c0 := rfl
@[simp] lemma mul_c3 (a b : ModSer5) : (a * b).c3 = a.c0 * b.c3 + a.c1 * b.c2 + a.c2 * b.c1 + a.c3 * b.c0 := rfl
@[simp] lemma mul_c4 (a b : ModSer5) : (a * b).c4 = a.c0 * b.c4 + a.c1 * b.c3 + a.c2 * b.c2 + a.c3 * b.c1 + a.c4 * b.c0 := rfl
@[simp] lemma ofConst_c0 (a : ZMod (7 ^ 5)) : (ofConst a).c0 = a := rfl
@[simp] lemma ofConst_c1 (a : ZMod (7 ^ 5)) : (ofConst a).c1 = 0 := rfl
@[simp] lemma ofConst_c2 (a : ZMod (7 ^ 5)) : (ofConst a).c2 = 0 := rfl
@[simp] lemma ofConst_c3 (a : ZMod (7 ^ 5)) : (ofConst a).c3 = 0 := rfl
@[simp] lemma ofConst_c4 (a : ZMod (7 ^ 5)) : (ofConst a).c4 = 0 := rfl
@[simp] lemma natCast_c0 (n : ℕ) : (n : ModSer5).c0 = n := rfl
@[simp] lemma natCast_c1 (n : ℕ) : (n : ModSer5).c1 = 0 := rfl
@[simp] lemma natCast_c2 (n : ℕ) : (n : ModSer5).c2 = 0 := rfl
@[simp] lemma natCast_c3 (n : ℕ) : (n : ModSer5).c3 = 0 := rfl
@[simp] lemma natCast_c4 (n : ℕ) : (n : ModSer5).c4 = 0 := rfl
@[simp] lemma intCast_c0 (z : ℤ) : (z : ModSer5).c0 = z := rfl
@[simp] lemma intCast_c1 (z : ℤ) : (z : ModSer5).c1 = 0 := rfl
@[simp] lemma intCast_c2 (z : ℤ) : (z : ModSer5).c2 = 0 := rfl
@[simp] lemma intCast_c3 (z : ℤ) : (z : ModSer5).c3 = 0 := rfl
@[simp] lemma intCast_c4 (z : ℤ) : (z : ModSer5).c4 = 0 := rfl

instance : CommRing ModSer5 :=
  { zero_add := fun a => by apply ModSer5.ext <;> simp, add_zero := fun a => by apply ModSer5.ext <;> simp,
    nsmul := nsmulRec, add_assoc := fun a b c => by apply ModSer5.ext <;> simp <;> ring,
    zsmul := zsmulRec, add_comm := fun a b => by apply ModSer5.ext <;> simp <;> ring,
    natCast := Nat.cast, natCast_zero := by apply ModSer5.ext <;> simp, natCast_succ := fun n => by apply ModSer5.ext <;> simp,
    intCast := Int.cast, intCast_ofNat := fun n => by apply ModSer5.ext <;> simp, intCast_negSucc := fun n => by apply ModSer5.ext <;> simp,
    neg_add_cancel := fun a => by apply ModSer5.ext <;> simp,
    left_distrib := fun a b c => by apply ModSer5.ext <;> simp <;> ring,
    right_distrib := fun a b c => by apply ModSer5.ext <;> simp <;> ring,
    zero_mul := fun a => by apply ModSer5.ext <;> simp, mul_zero := fun a => by apply ModSer5.ext <;> simp,
    mul_assoc := fun a b c => by apply ModSer5.ext <;> simp <;> ring,
    one_mul := fun a => by apply ModSer5.ext <;> simp, mul_one := fun a => by apply ModSer5.ext <;> simp,
    mul_comm := fun a b => by apply ModSer5.ext <;> simp <;> ring,
    sub_eq_add_neg := fun a b => by apply ModSer5.ext <;> simp [sub_eq_add_neg] }

end ModSer5

private theorem coeff_mul_expand {R : Type*} [CommRing R] (f g : PowerSeries R) :
    PowerSeries.coeff 0 (f * g) = PowerSeries.coeff 0 f * PowerSeries.coeff 0 g ∧
    PowerSeries.coeff 1 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 1 g + PowerSeries.coeff 1 f * PowerSeries.coeff 0 g ∧
    PowerSeries.coeff 2 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 2 g + PowerSeries.coeff 1 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 0 g ∧
    PowerSeries.coeff 3 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 3 g + PowerSeries.coeff 1 f * PowerSeries.coeff 2 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 1 g + PowerSeries.coeff 3 f * PowerSeries.coeff 0 g ∧
    PowerSeries.coeff 4 (f * g) =
      PowerSeries.coeff 0 f * PowerSeries.coeff 4 g + PowerSeries.coeff 1 f * PowerSeries.coeff 3 g +
      PowerSeries.coeff 2 f * PowerSeries.coeff 2 g + PowerSeries.coeff 3 f * PowerSeries.coeff 1 g +
      PowerSeries.coeff 4 f * PowerSeries.coeff 0 g := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    rw [PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i f * PowerSeries.coeff j g)] <;>
    simp [Finset.sum_range_succ]

/-- Canonical truncation ring homomorphism `PowerSeries ℤ_[7] →+* ModSer5`. -/
noncomputable def toModSer5 : PowerSeries ℤ_[7] →+* ModSer5 where
  toFun f :=
    ⟨PadicInt.toZModPow 5 (PowerSeries.coeff 0 f),
     PadicInt.toZModPow 5 (PowerSeries.coeff 1 f),
     PadicInt.toZModPow 5 (PowerSeries.coeff 2 f),
     PadicInt.toZModPow 5 (PowerSeries.coeff 3 f),
     PadicInt.toZModPow 5 (PowerSeries.coeff 4 f)⟩
  map_one' := by
    apply ModSer5.ext <;> simp [PowerSeries.coeff_one]
  map_mul' f g := by
    rcases coeff_mul_expand f g with ⟨h0, h1, h2, h3, h4⟩
    apply ModSer5.ext
    · change PadicInt.toZModPow 5 (PowerSeries.coeff 0 (f * g)) = _; rw [h0, map_mul]; rfl
    · change PadicInt.toZModPow 5 (PowerSeries.coeff 1 (f * g)) = _; rw [h1, map_add, map_mul, map_mul]; rfl
    · change PadicInt.toZModPow 5 (PowerSeries.coeff 2 (f * g)) = _; rw [h2, map_add, map_add, map_mul, map_mul, map_mul]; rfl
    · change PadicInt.toZModPow 5 (PowerSeries.coeff 3 (f * g)) = _
      rw [h3, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul]; rfl
    · change PadicInt.toZModPow 5 (PowerSeries.coeff 4 (f * g)) = _
      rw [h4, map_add, map_add, map_add, map_add, map_mul, map_mul, map_mul, map_mul, map_mul]; rfl
  map_zero' := by apply ModSer5.ext <;> simp
  map_add' f g := by apply ModSer5.ext <;> simp

theorem toModSer5_C (c : ℤ_[7]) :
    toModSer5 (PowerSeries.C c) = ModSer5.ofConst (PadicInt.toZModPow 5 c) := by
  apply ModSer5.ext <;> simp [toModSer5, ModSer5.ofConst]

theorem toModSer5_C_add_X (c : ℤ_[7]) :
    toModSer5 (PowerSeries.C c + PowerSeries.X) = ModSer5.lin (PadicInt.toZModPow 5 c) := by
  apply ModSer5.ext <;> simp [toModSer5, PowerSeries.coeff_X, ModSer5.lin]

theorem modSer5_eq_of_mul_eq_one {a b c : ModSer5} (hab : a * b = 1) (hcb : c * b = 1) :
    a = c := by
  calc a = a * 1 := (mul_one a).symm
    _ = a * (c * b) := by rw [hcb]
    _ = (a * b) * c := by ring
    _ = 1 * c := by rw [hab]
    _ = c := one_mul c

/-! ## Section 4: Unified Implicit Function Power Series Engine on `Q_f(ℤ_[7])` -/

/-- Exact coefficient-difference lemma for power series agreeing below degree `n`. -/
theorem coeff_mul_sub_of_agree_lt {R : Type*} [CommRing R] {A B C : PowerSeries R} {n : ℕ}
    (hagree : ∀ k < n, PowerSeries.coeff k A = PowerSeries.coeff k B) :
    (∀ k < n, PowerSeries.coeff k (A * C) = PowerSeries.coeff k (B * C)) ∧
    PowerSeries.coeff n (A * C) - PowerSeries.coeff n (B * C) =
      (PowerSeries.coeff n A - PowerSeries.coeff n B) * PowerSeries.coeff 0 C := by
  constructor
  · intro k hk
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i A * PowerSeries.coeff j C),
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i B * PowerSeries.coeff j C)]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i < n := lt_of_le_of_lt (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hk
    rw [hagree i hi']
  · rw [← map_sub, ← sub_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => PowerSeries.coeff i (A - B) * PowerSeries.coeff j C),
      Finset.sum_range_succ, Nat.sub_self]
    have hprev : ∑ k ∈ Finset.range n, PowerSeries.coeff k (A - B) * PowerSeries.coeff (n - k) C = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      rw [map_sub, hagree k (Finset.mem_range.mp hk), sub_self, zero_mul]
    rw [hprev, zero_add, map_sub]

theorem coeff_pow_sub_of_agree_lt {R : Type*} [CommRing R] {A B : PowerSeries R} {n : ℕ}
    (hn : 1 ≤ n) (hagree : ∀ k < n, PowerSeries.coeff k A = PowerSeries.coeff k B) (m : ℕ) :
    (∀ k < n, PowerSeries.coeff k (A ^ m) = PowerSeries.coeff k (B ^ m)) ∧
    PowerSeries.coeff n (A ^ m) - PowerSeries.coeff n (B ^ m) =
      (m : R) * (PowerSeries.coeff 0 A) ^ (m - 1) * (PowerSeries.coeff n A - PowerSeries.coeff n B) := by
  have h0 : PowerSeries.coeff 0 A = PowerSeries.coeff 0 B := hagree 0 (by omega)
  induction m with
  | zero =>
    constructor
    · intro k _; rfl
    · simp
  | succ m ih =>
    rcases ih with ⟨ih_lt, ih_n⟩
    have hpow0 : PowerSeries.coeff 0 (A ^ m) = (PowerSeries.coeff 0 A) ^ m := by
      simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
    have h1 := coeff_mul_sub_of_agree_lt (C := A ^ m) hagree
    have h2 := coeff_mul_sub_of_agree_lt (C := B) ih_lt
    constructor
    · intro k hk
      rw [pow_succ', pow_succ', h1.1 k hk]
      have hcomm : PowerSeries.coeff k (B * A ^ m) = PowerSeries.coeff k (A ^ m * B) := by rw [mul_comm]
      have hcomm2 : PowerSeries.coeff k (B * B ^ m) = PowerSeries.coeff k (B ^ m * B) := by rw [mul_comm]
      rw [hcomm, h2.1 k hk, ← hcomm2]
    · have hsub : A ^ (m + 1) - B ^ (m + 1) = (A * A ^ m - B * A ^ m) + (A ^ m * B - B ^ m * B) := by
        rw [pow_succ', pow_succ']; ring
      rw [← map_sub, hsub, map_add, map_sub, map_sub, h1.2, h2.2, hpow0, ← h0, ih_n]
      cases m with
      | zero => simp
      | succ m' =>
        simp only [Nat.succ_sub_one, Nat.cast_succ]
        rw [pow_succ']
        ring

private lemma coeff0_ofNat {R : Type*} [CommRing R] (n : ℕ) [n.AtLeastTwo] :
    PowerSeries.coeff 0 (OfNat.ofNat n : PowerSeries R) = OfNat.ofNat n := by
  rw [PowerSeries.coeff_zero_eq_constantCoeff, map_ofNat]

/-- Linearization of `qfPoly` in the `Z` slot at degree `n ≥ 1`. -/
theorem coeff_qfPoly_sub_Z {R : Type*} [CommRing R] {X Y Z1 Z2 : PowerSeries R} {n : ℕ}
    (hn : 1 ≤ n) (hagree : ∀ k < n, PowerSeries.coeff k Z1 = PowerSeries.coeff k Z2) :
    PowerSeries.coeff n (qfPoly X Y Z1) - PowerSeries.coeff n (qfPoly X Y Z2) =
      qfDz (PowerSeries.coeff 0 X) (PowerSeries.coeff 0 Y) (PowerSeries.coeff 0 Z1) *
        (PowerSeries.coeff n Z1 - PowerSeries.coeff n Z2) := by
  have h2 := coeff_pow_sub_of_agree_lt hn hagree 2
  have h3 := coeff_pow_sub_of_agree_lt hn hagree 3
  have h4 := coeff_pow_sub_of_agree_lt hn hagree 4
  have hc0 : ∀ P : PowerSeries R, PowerSeries.coeff 0 (P ^ 2) = (PowerSeries.coeff 0 P) ^ 2 := fun P => by
    simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have hc03 : ∀ P : PowerSeries R, PowerSeries.coeff 0 (P ^ 3) = (PowerSeries.coeff 0 P) ^ 3 := fun P => by
    simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have hm := fun (P : PowerSeries R) {A B : PowerSeries R} (h : ∀ k < n, PowerSeries.coeff k A = PowerSeries.coeff k B) =>
    (coeff_mul_sub_of_agree_lt (C := P) h).2
  have hterm : ∀ (P A B : PowerSeries R),
      PowerSeries.coeff n (P * A) - PowerSeries.coeff n (P * B) =
      PowerSeries.coeff n (A * P) - PowerSeries.coeff n (B * P) := by
    intro P A B; rw [mul_comm P A, mul_comm P B]
  simp only [qfPoly, map_add, map_sub]
  have e31 : PowerSeries.coeff n (X ^ 3 * Z1) - PowerSeries.coeff n (X ^ 3 * Z2) =
      (PowerSeries.coeff n Z1 - PowerSeries.coeff n Z2) * (PowerSeries.coeff 0 X) ^ 3 := by
    rw [hterm, hm _ hagree, hc03]
  have e22 : PowerSeries.coeff n (3 * X ^ 2 * Z1 ^ 2) - PowerSeries.coeff n (3 * X ^ 2 * Z2 ^ 2) =
      (2 * PowerSeries.coeff 0 Z1 * (PowerSeries.coeff n Z1 - PowerSeries.coeff n Z2)) *
        (3 * (PowerSeries.coeff 0 X) ^ 2) := by
    rw [hterm, hm _ h2.1, h2.2]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have e112 : PowerSeries.coeff n (2 * X * Y * Z1 ^ 2) - PowerSeries.coeff n (2 * X * Y * Z2 ^ 2) =
      (2 * PowerSeries.coeff 0 Z1 * (PowerSeries.coeff n Z1 - PowerSeries.coeff n Z2)) *
        (2 * PowerSeries.coeff 0 X * PowerSeries.coeff 0 Y) := by
    rw [hterm, hm _ h2.1, h2.2]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, map_ofNat]
  have e13 : PowerSeries.coeff n (X * Z1 ^ 3) - PowerSeries.coeff n (X * Z2 ^ 3) =
      (3 * (PowerSeries.coeff 0 Z1) ^ 2 * (PowerSeries.coeff n Z1 - PowerSeries.coeff n Z2)) *
        PowerSeries.coeff 0 X := by
    rw [hterm, hm _ h3.1, h3.2]; norm_num
  have e022 : PowerSeries.coeff n (Y ^ 2 * Z1 ^ 2) - PowerSeries.coeff n (Y ^ 2 * Z2 ^ 2) =
      (2 * PowerSeries.coeff 0 Z1 * (PowerSeries.coeff n Z1 - PowerSeries.coeff n Z2)) *
        (PowerSeries.coeff 0 Y) ^ 2 := by
    rw [hterm, hm _ h2.1, h2.2, hc0]; norm_num
  have e013 : PowerSeries.coeff n (3 * Y * Z1 ^ 3) - PowerSeries.coeff n (3 * Y * Z2 ^ 3) =
      (3 * (PowerSeries.coeff 0 Z1) ^ 2 * (PowerSeries.coeff n Z1 - PowerSeries.coeff n Z2)) *
        (3 * PowerSeries.coeff 0 Y) := by
    rw [hterm, hm _ h3.1, h3.2]
    simp [PowerSeries.coeff_zero_eq_constantCoeff]
  have e04 : PowerSeries.coeff n (Z1 ^ 4) - PowerSeries.coeff n (Z2 ^ 4) =
      4 * (PowerSeries.coeff 0 Z1) ^ 3 * (PowerSeries.coeff n Z1 - PowerSeries.coeff n Z2) := by
    rw [h4.2]; norm_num
  unfold qfDz
  linear_combination e31 - e22 + e112 + e13 + e022 - e013 + e04

/-- Linearization of `qfPoly` in the `Y` slot at degree `n ≥ 1`. -/
theorem coeff_qfPoly_sub_Y {R : Type*} [CommRing R] {X Y1 Y2 Z : PowerSeries R} {n : ℕ}
    (hn : 1 ≤ n) (hagree : ∀ k < n, PowerSeries.coeff k Y1 = PowerSeries.coeff k Y2) :
    PowerSeries.coeff n (qfPoly X Y1 Z) - PowerSeries.coeff n (qfPoly X Y2 Z) =
      qfDy (PowerSeries.coeff 0 X) (PowerSeries.coeff 0 Y1) (PowerSeries.coeff 0 Z) *
        (PowerSeries.coeff n Y1 - PowerSeries.coeff n Y2) := by
  have h2 := coeff_pow_sub_of_agree_lt hn hagree 2
  have h3 := coeff_pow_sub_of_agree_lt hn hagree 3
  have hm := fun (P : PowerSeries R) {A B : PowerSeries R} (h : ∀ k < n, PowerSeries.coeff k A = PowerSeries.coeff k B) =>
    (coeff_mul_sub_of_agree_lt (C := P) h).2
  have hterm : ∀ (P A B : PowerSeries R),
      PowerSeries.coeff n (P * A) - PowerSeries.coeff n (P * B) =
      PowerSeries.coeff n (A * P) - PowerSeries.coeff n (B * P) := by
    intro P A B; rw [mul_comm P A, mul_comm P B]
  simp only [qfPoly, map_add, map_sub]
  have e22 : PowerSeries.coeff n (X ^ 2 * Y1 ^ 2) - PowerSeries.coeff n (X ^ 2 * Y2 ^ 2) =
      (2 * PowerSeries.coeff 0 Y1 * (PowerSeries.coeff n Y1 - PowerSeries.coeff n Y2)) *
        (PowerSeries.coeff 0 X) ^ 2 := by
    rw [hterm, hm _ h2.1, h2.2]; simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have e13 : PowerSeries.coeff n (X * Y1 ^ 3) - PowerSeries.coeff n (X * Y2 ^ 3) =
      (3 * (PowerSeries.coeff 0 Y1) ^ 2 * (PowerSeries.coeff n Y1 - PowerSeries.coeff n Y2)) *
        PowerSeries.coeff 0 X := by
    rw [hterm, hm _ h3.1, h3.2]; norm_num
  have e112 : PowerSeries.coeff n (2 * X * Y1 * Z ^ 2) - PowerSeries.coeff n (2 * X * Y2 * Z ^ 2) =
      (PowerSeries.coeff n Y1 - PowerSeries.coeff n Y2) *
        (2 * PowerSeries.coeff 0 X * (PowerSeries.coeff 0 Z) ^ 2) := by
    have hr1 : 2 * X * Y1 * Z ^ 2 = Y1 * (2 * X * Z ^ 2) := by ring
    have hr2 : 2 * X * Y2 * Z ^ 2 = Y2 * (2 * X * Z ^ 2) := by ring
    rw [hr1, hr2, hm _ hagree]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_ofNat]
  have e022 : PowerSeries.coeff n (Y1 ^ 2 * Z ^ 2) - PowerSeries.coeff n (Y2 ^ 2 * Z ^ 2) =
      (2 * PowerSeries.coeff 0 Y1 * (PowerSeries.coeff n Y1 - PowerSeries.coeff n Y2)) *
        (PowerSeries.coeff 0 Z) ^ 2 := by
    rw [hm _ h2.1, h2.2]; simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have e013 : PowerSeries.coeff n (3 * Y1 * Z ^ 3) - PowerSeries.coeff n (3 * Y2 * Z ^ 3) =
      (PowerSeries.coeff n Y1 - PowerSeries.coeff n Y2) * (3 * (PowerSeries.coeff 0 Z) ^ 3) := by
    have hr1 : 3 * Y1 * Z ^ 3 = Y1 * (3 * Z ^ 3) := by ring
    have hr2 : 3 * Y2 * Z ^ 3 = Y2 * (3 * Z ^ 3) := by ring
    rw [hr1, hr2, hm _ hagree]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  unfold qfDy
  linear_combination -e22 + e13 + e112 + e022 - e013

/-- Linearization of `qfPoly` in the `X` slot at degree `n ≥ 1`. -/
theorem coeff_qfPoly_sub_X {R : Type*} [CommRing R] {X1 X2 Y Z : PowerSeries R} {n : ℕ}
    (hn : 1 ≤ n) (hagree : ∀ k < n, PowerSeries.coeff k X1 = PowerSeries.coeff k X2) :
    PowerSeries.coeff n (qfPoly X1 Y Z) - PowerSeries.coeff n (qfPoly X2 Y Z) =
      qfDx (PowerSeries.coeff 0 X1) (PowerSeries.coeff 0 Y) (PowerSeries.coeff 0 Z) *
        (PowerSeries.coeff n X1 - PowerSeries.coeff n X2) := by
  have h2 := coeff_pow_sub_of_agree_lt hn hagree 2
  have h3 := coeff_pow_sub_of_agree_lt hn hagree 3
  have hm := fun (P : PowerSeries R) {A B : PowerSeries R} (h : ∀ k < n, PowerSeries.coeff k A = PowerSeries.coeff k B) =>
    (coeff_mul_sub_of_agree_lt (C := P) h).2
  simp only [qfPoly, map_add, map_sub]
  have e31 : PowerSeries.coeff n (X1 ^ 3 * Z) - PowerSeries.coeff n (X2 ^ 3 * Z) =
      (3 * (PowerSeries.coeff 0 X1) ^ 2 * (PowerSeries.coeff n X1 - PowerSeries.coeff n X2)) *
        PowerSeries.coeff 0 Z := by
    rw [hm _ h3.1, h3.2]; norm_num
  have e22 : PowerSeries.coeff n (X1 ^ 2 * Y ^ 2) - PowerSeries.coeff n (X2 ^ 2 * Y ^ 2) =
      (2 * PowerSeries.coeff 0 X1 * (PowerSeries.coeff n X1 - PowerSeries.coeff n X2)) *
        (PowerSeries.coeff 0 Y) ^ 2 := by
    rw [hm _ h2.1, h2.2]; simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have e202 : PowerSeries.coeff n (3 * X1 ^ 2 * Z ^ 2) - PowerSeries.coeff n (3 * X2 ^ 2 * Z ^ 2) =
      (2 * PowerSeries.coeff 0 X1 * (PowerSeries.coeff n X1 - PowerSeries.coeff n X2)) *
        (3 * (PowerSeries.coeff 0 Z) ^ 2) := by
    have hr1 : 3 * X1 ^ 2 * Z ^ 2 = X1 ^ 2 * (3 * Z ^ 2) := by ring
    have hr2 : 3 * X2 ^ 2 * Z ^ 2 = X2 ^ 2 * (3 * Z ^ 2) := by ring
    rw [hr1, hr2, hm _ h2.1, h2.2]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have e13 : PowerSeries.coeff n (X1 * Y ^ 3) - PowerSeries.coeff n (X2 * Y ^ 3) =
      (PowerSeries.coeff n X1 - PowerSeries.coeff n X2) * (PowerSeries.coeff 0 Y) ^ 3 := by
    rw [hm _ hagree]; simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  have e112 : PowerSeries.coeff n (2 * X1 * Y * Z ^ 2) - PowerSeries.coeff n (2 * X2 * Y * Z ^ 2) =
      (PowerSeries.coeff n X1 - PowerSeries.coeff n X2) *
        (2 * PowerSeries.coeff 0 Y * (PowerSeries.coeff 0 Z) ^ 2) := by
    have hr1 : 2 * X1 * Y * Z ^ 2 = X1 * (2 * Y * Z ^ 2) := by ring
    have hr2 : 2 * X2 * Y * Z ^ 2 = X2 * (2 * Y * Z ^ 2) := by ring
    rw [hr1, hr2, hm _ hagree]
    simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, map_ofNat]
  have e103 : PowerSeries.coeff n (X1 * Z ^ 3) - PowerSeries.coeff n (X2 * Z ^ 3) =
      (PowerSeries.coeff n X1 - PowerSeries.coeff n X2) * (PowerSeries.coeff 0 Z) ^ 3 := by
    rw [hm _ hagree]; simp [PowerSeries.coeff_zero_eq_constantCoeff, map_pow]
  unfold qfDx
  linear_combination e31 - e22 - e202 + e13 + e112 + e103

/-- Helper univariate polynomials for Hensel lifting in each coordinate of `qfPoly`. -/
noncomputable def qfPolyInZ (x y : ℤ_[7]) : Polynomial ℤ_[7] :=
  Polynomial.C 1 * Polynomial.X ^ 4
  + Polynomial.C (x - 3 * y) * Polynomial.X ^ 3
  + Polynomial.C (-3 * x ^ 2 + 2 * x * y + y ^ 2) * Polynomial.X ^ 2
  + Polynomial.C (x ^ 3) * Polynomial.X
  + Polynomial.C (-x ^ 2 * y ^ 2 + x * y ^ 3)

theorem aeval_qfPolyInZ (x y z : ℤ_[7]) :
    Polynomial.aeval z (qfPolyInZ x y) = qfPoly x y z := by
  simp [qfPolyInZ, qfPoly]; ring

theorem aeval_deriv_qfPolyInZ (x y z : ℤ_[7]) :
    Polynomial.aeval z (Polynomial.derivative (qfPolyInZ x y)) = qfDz x y z := by
  simp [qfPolyInZ, qfDz, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_pow, Polynomial.derivative_X]
  ring

noncomputable def qfPolyInY (x z : ℤ_[7]) : Polynomial ℤ_[7] :=
  Polynomial.C x * Polynomial.X ^ 3
  + Polynomial.C (-x ^ 2 + z ^ 2) * Polynomial.X ^ 2
  + Polynomial.C (2 * x * z ^ 2 - 3 * z ^ 3) * Polynomial.X
  + Polynomial.C (x ^ 3 * z - 3 * x ^ 2 * z ^ 2 + x * z ^ 3 + z ^ 4)

theorem aeval_qfPolyInY (x y z : ℤ_[7]) :
    Polynomial.aeval y (qfPolyInY x z) = qfPoly x y z := by
  simp [qfPolyInY, qfPoly]; ring

theorem aeval_deriv_qfPolyInY (x y z : ℤ_[7]) :
    Polynomial.aeval y (Polynomial.derivative (qfPolyInY x z)) = qfDy x y z := by
  simp [qfPolyInY, qfDy, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_pow, Polynomial.derivative_X]
  ring

noncomputable def qfPolyInX (y z : ℤ_[7]) : Polynomial ℤ_[7] :=
  Polynomial.C z * Polynomial.X ^ 3
  + Polynomial.C (-y ^ 2 - 3 * z ^ 2) * Polynomial.X ^ 2
  + Polynomial.C (y ^ 3 + 2 * y * z ^ 2 + z ^ 3) * Polynomial.X
  + Polynomial.C (y ^ 2 * z ^ 2 - 3 * y * z ^ 3 + z ^ 4)

theorem aeval_qfPolyInX (x y z : ℤ_[7]) :
    Polynomial.aeval x (qfPolyInX y z) = qfPoly x y z := by
  simp [qfPolyInX, qfPoly]; ring

theorem aeval_deriv_qfPolyInX (x y z : ℤ_[7]) :
    Polynomial.aeval x (Polynomial.derivative (qfPolyInX y z)) = qfDx x y z := by
  simp [qfPolyInX, qfDx, Polynomial.derivative_add, Polynomial.derivative_mul,
    Polynomial.derivative_C, Polynomial.derivative_pow, Polynomial.derivative_X]
  ring

theorem hensel_unique_root {F : Polynomial ℤ_[7]} {w1 w2 : ℤ_[7]}
    (h1 : Polynomial.aeval w1 F = 0) (h2 : Polynomial.aeval w2 F = 0)
    (hd : PadicInt.toZMod (Polynomial.aeval w1 (Polynomial.derivative F)) ≠ 0)
    (hmod : PadicInt.toZMod w1 = PadicInt.toZMod w2) : w1 = w2 := by
  have hd_norm : ‖Polynomial.aeval w1 (Polynomial.derivative F)‖ = 1 :=
    (PadicInt.isUnit_iff).mp ((isUnit_iff_toZMod_ne_zero _).mpr hd)
  have hlt : ‖Polynomial.aeval w1 F‖ < ‖Polynomial.aeval w1 (Polynomial.derivative F)‖ ^ 2 := by
    rw [h1, norm_zero, hd_norm]; norm_num
  rcases hensels_lemma hlt with ⟨z, _, _, _, huniq⟩
  have hw1 : w1 = z := huniq w1 h1 (by rw [sub_self, norm_zero, hd_norm]; norm_num)
  have hdiff_mod : PadicInt.toZMod (w2 - w1) = 0 := by rw [map_sub, hmod, sub_self]
  have hdiff_norm : ‖w2 - w1‖ < 1 :=
    (norm_lt_one_iff_dvd_seven _).mpr ((toZMod_eq_zero_iff_dvd_seven _).mp hdiff_mod)
  have hw2 : w2 = z := huniq w2 h2 (by rw [hd_norm]; exact hdiff_norm)
  exact hw1.trans hw2.symm

/-- The three chart / parameter choices covering all 11 residue disks of `Q_f(ℤ_[7])`. -/
inductive DiskChart
  | chartXParamY  -- X = 1, Y = y0 + T, Z = w(T), sign = +1, dQ_imp = qfDz
  | chartXParamZ  -- X = 1, Z = z0 + T, Y = w(T), sign = -1, dQ_imp = qfDy
  | chartYParamZ  -- Y = 1, Z = z0 + T, X = w(T), sign = +1, dQ_imp = qfDx
  deriving DecidableEq

/-- Specification of a smooth `ℤ_[7]` basepoint and chart for a residue disk of `Q_f`. -/
structure DiskSpec where
  chart : DiskChart
  x0 : ℤ_[7]
  y0 : ℤ_[7]
  z0 : ℤ_[7]
  hOn : qfPoly x0 y0 z0 = 0
  hChart : match chart with
    | .chartXParamY => x0 = 1
    | .chartXParamZ => x0 = 1
    | .chartYParamZ => y0 = 1
  hSmooth : PadicInt.toZMod (match chart with
    | .chartXParamY => qfDz x0 y0 z0
    | .chartXParamZ => qfDy x0 y0 z0
    | .chartYParamZ => qfDx x0 y0 z0) ≠ 0

namespace DiskSpec

noncomputable def dQImp (S : DiskSpec) (x y z : ℤ_[7]) : ℤ_[7] :=
  match S.chart with
  | .chartXParamY => qfDz x y z
  | .chartXParamZ => qfDy x y z
  | .chartYParamZ => qfDx x y z

noncomputable def dQImpPS (S : DiskSpec) (x y z : PowerSeries ℤ_[7]) : PowerSeries ℤ_[7] :=
  match S.chart with
  | .chartXParamY => qfDz x y z
  | .chartXParamZ => qfDy x y z
  | .chartYParamZ => qfDx x y z

noncomputable def sign (S : DiskSpec) : ℤ_[7] :=
  match S.chart with
  | .chartXParamY => 1
  | .chartXParamZ => -1
  | .chartYParamZ => 1

def w0 (S : DiskSpec) : ℤ_[7] :=
  match S.chart with
  | .chartXParamY => S.z0
  | .chartXParamZ => S.y0
  | .chartYParamZ => S.x0

theorem dQImp_ne_zero (S : DiskSpec) : PadicInt.toZMod (S.dQImp S.x0 S.y0 S.z0) ≠ 0 :=
  S.hSmooth

noncomputable def invDQ0 (S : DiskSpec) : ℤ_[7] :=
  invOfToZModNeZero (S.dQImp S.x0 S.y0 S.z0) S.dQImp_ne_zero

theorem dQImp_mul_invDQ0 (S : DiskSpec) :
    S.dQImp S.x0 S.y0 S.z0 * S.invDQ0 = 1 :=
  mul_invOfToZModNeZero (S.dQImp S.x0 S.y0 S.z0) S.dQImp_ne_zero

theorem invDQ0_mul_dQImp (S : DiskSpec) :
    S.invDQ0 * S.dQImp S.x0 S.y0 S.z0 = 1 :=
  invOfToZModNeZero_mul (S.dQImp S.x0 S.y0 S.z0) S.dQImp_ne_zero

/-- Assemble the coordinate triple `(X(T), Y(T), Z(T))` in `PowerSeries ℤ_[7]` from an implicit series `w`. -/
noncomputable def coordsFromW (S : DiskSpec) (w : PowerSeries ℤ_[7]) :
    PowerSeries ℤ_[7] × PowerSeries ℤ_[7] × PowerSeries ℤ_[7] :=
  match S.chart with
  | .chartXParamY => (1, PowerSeries.C S.y0 + PowerSeries.X, w)
  | .chartXParamZ => (1, w, PowerSeries.C S.z0 + PowerSeries.X)
  | .chartYParamZ => (w, 1, PowerSeries.C S.z0 + PowerSeries.X)

/-- Recursive construction of the unique implicit formal power series `w(T) = ∑ w_n T^n ∈ ℤ_[7][[T]]`. -/
noncomputable def implicitCoeff (S : DiskSpec) : ℕ → ℤ_[7] :=
  WellFounded.fix Nat.lt_wfRel.wf fun n ih =>
    match n with
    | 0 => S.w0
    | k + 1 =>
      -S.invDQ0 * PowerSeries.coeff (k + 1)
        (qfPoly
          (S.coordsFromW (PowerSeries.mk (fun j => if hj : j < k + 1 then ih j hj else 0))).1
          (S.coordsFromW (PowerSeries.mk (fun j => if hj : j < k + 1 then ih j hj else 0))).2.1
          (S.coordsFromW (PowerSeries.mk (fun j => if hj : j < k + 1 then ih j hj else 0))).2.2)

theorem implicitCoeff_zero (S : DiskSpec) : S.implicitCoeff 0 = S.w0 := by
  unfold implicitCoeff
  rw [WellFounded.fix_eq]

theorem implicitCoeff_succ (S : DiskSpec) (k : ℕ) :
    S.implicitCoeff (k + 1) =
      -S.invDQ0 * PowerSeries.coeff (k + 1)
        (qfPoly
          (S.coordsFromW (PowerSeries.mk (fun j => if j < k + 1 then S.implicitCoeff j else 0))).1
          (S.coordsFromW (PowerSeries.mk (fun j => if j < k + 1 then S.implicitCoeff j else 0))).2.1
          (S.coordsFromW (PowerSeries.mk (fun j => if j < k + 1 then S.implicitCoeff j else 0))).2.2) := by
  conv_lhs => unfold implicitCoeff; rw [WellFounded.fix_eq]
  rfl

noncomputable def implicitPS (S : DiskSpec) : PowerSeries ℤ_[7] :=
  PowerSeries.mk S.implicitCoeff

noncomputable def xPS (S : DiskSpec) : PowerSeries ℤ_[7] := (S.coordsFromW S.implicitPS).1
noncomputable def yPS (S : DiskSpec) : PowerSeries ℤ_[7] := (S.coordsFromW S.implicitPS).2.1
noncomputable def zPS (S : DiskSpec) : PowerSeries ℤ_[7] := (S.coordsFromW S.implicitPS).2.2

theorem coeff0_coords (S : DiskSpec) :
    PowerSeries.coeff 0 S.xPS = S.x0 ∧
    PowerSeries.coeff 0 S.yPS = S.y0 ∧
    PowerSeries.coeff 0 S.zPS = S.z0 := by
  have hhc := S.hChart
  cases hc : S.chart <;> simp only [hc] at hhc <;>
    simp [xPS, yPS, zPS, coordsFromW, implicitPS, implicitCoeff_zero, w0, hc, hhc,
      PowerSeries.coeff_one]

/-- The formal power series `(xPS S, yPS S, zPS S)` satisfies `Q_f = 0` identically in `PowerSeries ℤ_[7]`. -/
theorem qfPoly_PS (S : DiskSpec) : qfPoly S.xPS S.yPS S.zPS = 0 := by
  apply PowerSeries.ext
  intro n
  rw [map_zero]
  cases n with
  | zero =>
    rw [PowerSeries.coeff_zero_eq_constantCoeff, Stage2.map_qfPoly]
    rcases S.coeff0_coords with ⟨hx0, hy0, hz0⟩
    simp only [← PowerSeries.coeff_zero_eq_constantCoeff, hx0, hy0, hz0, S.hOn]
  | succ k =>
    set wPrev : PowerSeries ℤ_[7] :=
      PowerSeries.mk (fun j => if j < k + 1 then S.implicitCoeff j else 0)
    have hagree : ∀ j < k + 1, PowerSeries.coeff j S.implicitPS = PowerSeries.coeff j wPrev := by
      intro j hj
      rw [implicitPS, PowerSeries.coeff_mk, PowerSeries.coeff_mk]
      exact (ite_eq_left_iff.mpr (fun h => absurd hj h)).symm
    have hprev_k : PowerSeries.coeff (k + 1) wPrev = 0 := by
      simp [wPrev]
    have himp_k : PowerSeries.coeff (k + 1) S.implicitPS =
        -S.invDQ0 * PowerSeries.coeff (k + 1)
          (qfPoly (S.coordsFromW wPrev).1 (S.coordsFromW wPrev).2.1 (S.coordsFromW wPrev).2.2) := by
      rw [implicitPS, PowerSeries.coeff_mk, implicitCoeff_succ]
    have hmul : S.dQImp S.x0 S.y0 S.z0 * S.invDQ0 = 1 := S.dQImp_mul_invDQ0
    have hhc := S.hChart
    cases hc : S.chart
    · simp only [hc] at hhc
      have hlin := coeff_qfPoly_sub_Z (X := (1 : PowerSeries ℤ_[7]))
        (Y := PowerSeries.C S.y0 + PowerSeries.X)
        (Z1 := S.implicitPS) (Z2 := wPrev) (Nat.succ_pos k) hagree
      have hx0 : PowerSeries.coeff 0 (1 : PowerSeries ℤ_[7]) = S.x0 := by
        simp [hhc, PowerSeries.coeff_one]
      have hy0 : PowerSeries.coeff 0 (PowerSeries.C S.y0 + PowerSeries.X) = S.y0 := by
        simp
      have hz0 : PowerSeries.coeff 0 S.implicitPS = S.z0 := by
        simp [implicitPS, implicitCoeff_zero, w0, hc]
      rw [hx0, hy0, hz0, hprev_k, sub_zero, himp_k] at hlin
      simp only [dQImp, hc] at hmul
      simp only [xPS, yPS, zPS, coordsFromW, hc] at hlin ⊢
      set qv : ℤ_[7] := PowerSeries.coeff (k + 1) (qfPoly (1 : PowerSeries ℤ_[7]) (PowerSeries.C S.y0 + PowerSeries.X) wPrev)
      have hlin' : PowerSeries.coeff (k + 1) (qfPoly (1 : PowerSeries ℤ_[7]) (PowerSeries.C S.y0 + PowerSeries.X) S.implicitPS) - qv =
          qfDz S.x0 S.y0 S.z0 * (-S.invDQ0 * qv) := hlin
      calc PowerSeries.coeff (k + 1) (qfPoly (1 : PowerSeries ℤ_[7]) (PowerSeries.C S.y0 + PowerSeries.X) S.implicitPS)
          = (PowerSeries.coeff (k + 1) (qfPoly (1 : PowerSeries ℤ_[7]) (PowerSeries.C S.y0 + PowerSeries.X) S.implicitPS) - qv) + qv := by ring
        _ = qfDz S.x0 S.y0 S.z0 * (-S.invDQ0 * qv) + qv := by rw [hlin']
        _ = -(qfDz S.x0 S.y0 S.z0 * S.invDQ0) * qv + qv := by ring
        _ = -1 * qv + qv := by rw [hmul]
        _ = 0 := by ring
    · simp only [hc] at hhc
      have hlin := coeff_qfPoly_sub_Y (X := (1 : PowerSeries ℤ_[7])) (Y1 := S.implicitPS) (Y2 := wPrev)
        (Z := PowerSeries.C S.z0 + PowerSeries.X) (Nat.succ_pos k) hagree
      have hx0 : PowerSeries.coeff 0 (1 : PowerSeries ℤ_[7]) = S.x0 := by
        simp [hhc, PowerSeries.coeff_one]
      have hy0 : PowerSeries.coeff 0 S.implicitPS = S.y0 := by
        simp [implicitPS, implicitCoeff_zero, w0, hc]
      have hz0 : PowerSeries.coeff 0 (PowerSeries.C S.z0 + PowerSeries.X) = S.z0 := by
        simp
      rw [hx0, hy0, hz0, hprev_k, sub_zero, himp_k] at hlin
      simp only [dQImp, hc] at hmul
      simp only [xPS, yPS, zPS, coordsFromW, hc] at hlin ⊢
      set qv : ℤ_[7] := PowerSeries.coeff (k + 1) (qfPoly (1 : PowerSeries ℤ_[7]) wPrev (PowerSeries.C S.z0 + PowerSeries.X))
      have hlin' : PowerSeries.coeff (k + 1) (qfPoly (1 : PowerSeries ℤ_[7]) S.implicitPS (PowerSeries.C S.z0 + PowerSeries.X)) - qv =
          qfDy S.x0 S.y0 S.z0 * (-S.invDQ0 * qv) := hlin
      calc PowerSeries.coeff (k + 1) (qfPoly (1 : PowerSeries ℤ_[7]) S.implicitPS (PowerSeries.C S.z0 + PowerSeries.X))
          = (PowerSeries.coeff (k + 1) (qfPoly (1 : PowerSeries ℤ_[7]) S.implicitPS (PowerSeries.C S.z0 + PowerSeries.X)) - qv) + qv := by ring
        _ = qfDy S.x0 S.y0 S.z0 * (-S.invDQ0 * qv) + qv := by rw [hlin']
        _ = -(qfDy S.x0 S.y0 S.z0 * S.invDQ0) * qv + qv := by ring
        _ = -1 * qv + qv := by rw [hmul]
        _ = 0 := by ring
    · simp only [hc] at hhc
      have hlin := coeff_qfPoly_sub_X (X1 := S.implicitPS) (X2 := wPrev) (Y := (1 : PowerSeries ℤ_[7]))
        (Z := PowerSeries.C S.z0 + PowerSeries.X) (Nat.succ_pos k) hagree
      have hx0 : PowerSeries.coeff 0 S.implicitPS = S.x0 := by
        simp [implicitPS, implicitCoeff_zero, w0, hc]
      have hy0 : PowerSeries.coeff 0 (1 : PowerSeries ℤ_[7]) = S.y0 := by
        simp [hhc, PowerSeries.coeff_one]
      have hz0 : PowerSeries.coeff 0 (PowerSeries.C S.z0 + PowerSeries.X) = S.z0 := by
        simp
      rw [hx0, hy0, hz0, hprev_k, sub_zero, himp_k] at hlin
      simp only [dQImp, hc] at hmul
      simp only [xPS, yPS, zPS, coordsFromW, hc] at hlin ⊢
      set qv : ℤ_[7] := PowerSeries.coeff (k + 1) (qfPoly wPrev (1 : PowerSeries ℤ_[7]) (PowerSeries.C S.z0 + PowerSeries.X))
      have hlin' : PowerSeries.coeff (k + 1) (qfPoly S.implicitPS (1 : PowerSeries ℤ_[7]) (PowerSeries.C S.z0 + PowerSeries.X)) - qv =
          qfDx S.x0 S.y0 S.z0 * (-S.invDQ0 * qv) := hlin
      calc PowerSeries.coeff (k + 1) (qfPoly S.implicitPS (1 : PowerSeries ℤ_[7]) (PowerSeries.C S.z0 + PowerSeries.X))
          = (PowerSeries.coeff (k + 1) (qfPoly S.implicitPS (1 : PowerSeries ℤ_[7]) (PowerSeries.C S.z0 + PowerSeries.X)) - qv) + qv := by ring
        _ = qfDx S.x0 S.y0 S.z0 * (-S.invDQ0 * qv) + qv := by rw [hlin']
        _ = -(qfDx S.x0 S.y0 S.z0 * S.invDQ0) * qv + qv := by ring
        _ = -1 * qv + qv := by rw [hmul]
        _ = 0 := by ring

/-- Uniqueness of truncated `ModSer5` solutions to `Q_f = 0` on a `DiskSpec`. -/
theorem toModSer5_implicitPS_eq (S : DiskSpec) (w5 : ModSer5)
    (hc0 : w5.c0 = PadicInt.toZModPow 5 S.w0)
    (hQ5 :
      match S.chart with
      | .chartXParamY => qfPoly 1 (ModSer5.lin (PadicInt.toZModPow 5 S.y0)) w5 = 0
      | .chartXParamZ => qfPoly 1 w5 (ModSer5.lin (PadicInt.toZModPow 5 S.z0)) = 0
      | .chartYParamZ => qfPoly w5 1 (ModSer5.lin (PadicInt.toZModPow 5 S.z0)) = 0) :
    toModSer5 S.implicitPS = w5 := by
  set a := toModSer5 S.implicitPS
  have hQ_a :
      match S.chart with
      | .chartXParamY => qfPoly 1 (ModSer5.lin (PadicInt.toZModPow 5 S.y0)) a = 0
      | .chartXParamZ => qfPoly 1 a (ModSer5.lin (PadicInt.toZModPow 5 S.z0)) = 0
      | .chartYParamZ => qfPoly a 1 (ModSer5.lin (PadicInt.toZModPow 5 S.z0)) = 0 := by
    have h0 := congrArg toModSer5 S.qfPoly_PS
    rw [Stage2.map_qfPoly, map_zero] at h0
    cases hc : S.chart <;> simp only [hc, xPS, yPS, zPS, coordsFromW, map_one, toModSer5_C_add_X] at h0 ⊢ <;>
      exact h0
  have ha0 : a.c0 = w5.c0 := by
    rw [hc0]; simp [a, toModSer5, implicitPS, implicitCoeff_zero]
  have hdq_unit : IsUnit (PadicInt.toZModPow 5 (S.dQImp S.x0 S.y0 S.z0)) := by
    refine ⟨⟨PadicInt.toZModPow 5 (S.dQImp S.x0 S.y0 S.z0),
      PadicInt.toZModPow 5 S.invDQ0, ?_, ?_⟩, rfl⟩
    · rw [← map_mul, S.dQImp_mul_invDQ0, map_one]
    · rw [← map_mul, S.invDQ0_mul_dQImp, map_one]
  let liftPS (s : ModSer5) : PowerSeries (ZMod (7 ^ 5)) :=
    PowerSeries.mk fun n => match n with
      | 0 => s.c0 | 1 => s.c1 | 2 => s.c2 | 3 => s.c3 | 4 => s.c4 | _ => 0
  let proj5 : PowerSeries (ZMod (7 ^ 5)) →+* ModSer5 :=
    { toFun := fun f => ⟨PowerSeries.coeff 0 f, PowerSeries.coeff 1 f, PowerSeries.coeff 2 f,
        PowerSeries.coeff 3 f, PowerSeries.coeff 4 f⟩
      map_one' := by apply ModSer5.ext <;> simp [PowerSeries.coeff_one]
      map_mul' := fun f g => by
        rcases coeff_mul_expand f g with ⟨h0, h1, h2, h3, h4⟩
        apply ModSer5.ext
        · exact h0
        · exact h1
        · exact h2
        · exact h3
        · exact h4
      map_zero' := by apply ModSer5.ext <;> simp
      map_add' := fun f g => by apply ModSer5.ext <;> simp }
  have hproj_lift : ∀ s : ModSer5, proj5 (liftPS s) = s := fun s => by
    apply ModSer5.ext <;> simp [proj5, liftPS]
  have hstep : ∀ n : ℕ, 1 ≤ n → n ≤ 4 →
      (∀ k < n, PowerSeries.coeff k (liftPS a) = PowerSeries.coeff k (liftPS w5)) →
      PowerSeries.coeff n (liftPS a) = PowerSeries.coeff n (liftPS w5) := by
    intro n hn hn4 hagree
    have hqeq : PowerSeries.coeff n
        (match S.chart with
         | .chartXParamY => qfPoly 1 (liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.y0))) (liftPS a)
         | .chartXParamZ => qfPoly 1 (liftPS a) (liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.z0)))
         | .chartYParamZ => qfPoly (liftPS a) 1 (liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.z0)))) =
      PowerSeries.coeff n
        (match S.chart with
         | .chartXParamY => qfPoly 1 (liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.y0))) (liftPS w5)
         | .chartXParamZ => qfPoly 1 (liftPS w5) (liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.z0)))
         | .chartYParamZ => qfPoly (liftPS w5) 1 (liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.z0)))) := by
      have hproj_eq : ∀ P Q : PowerSeries (ZMod (7 ^ 5)), proj5 P = proj5 Q →
          PowerSeries.coeff n P = PowerSeries.coeff n Q := by
        intro P Q hPQ
        have h0 := congrArg ModSer5.c0 hPQ
        have h1 := congrArg ModSer5.c1 hPQ
        have h2 := congrArg ModSer5.c2 hPQ
        have h3 := congrArg ModSer5.c3 hPQ
        have h4 := congrArg ModSer5.c4 hPQ
        interval_cases n <;> assumption
      apply hproj_eq
      cases hc : S.chart <;> simp only [hc] at hQ_a hQ5 ⊢ <;>
        simp only [Stage2.map_qfPoly, map_one, hproj_lift, hQ_a, hQ5]
    have hhc := S.hChart
    cases hc : S.chart
    · simp only [hc] at hhc hqeq hdq_unit
      have hlin := coeff_qfPoly_sub_Z
        (X := (1 : PowerSeries (ZMod (7 ^ 5))))
        (Y := liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.y0)))
        (Z1 := liftPS a) (Z2 := liftPS w5) hn hagree
      rw [hqeq, sub_self] at hlin
      have hdx : qfDz (PowerSeries.coeff 0 (1 : PowerSeries (ZMod (7 ^ 5))))
          (PowerSeries.coeff 0 (liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.y0))))
          (PowerSeries.coeff 0 (liftPS a)) =
          PadicInt.toZModPow 5 (S.dQImp S.x0 S.y0 S.z0) := by
        simp [dQImp, hc, Stage2.map_qfDz, hhc, a, toModSer5, implicitPS, implicitCoeff_zero, w0, liftPS,
          PowerSeries.coeff_one, ModSer5.lin]
      rw [hdx] at hlin
      have hzero : PowerSeries.coeff n (liftPS a) - PowerSeries.coeff n (liftPS w5) = 0 :=
        hdq_unit.mul_right_eq_zero.mp hlin.symm
      exact sub_eq_zero.mp hzero
    · simp only [hc] at hhc hqeq hdq_unit
      have hlin := coeff_qfPoly_sub_Y
        (X := (1 : PowerSeries (ZMod (7 ^ 5))))
        (Y1 := liftPS a) (Y2 := liftPS w5)
        (Z := liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.z0))) hn hagree
      rw [hqeq, sub_self] at hlin
      have hdy : qfDy (PowerSeries.coeff 0 (1 : PowerSeries (ZMod (7 ^ 5))))
          (PowerSeries.coeff 0 (liftPS a))
          (PowerSeries.coeff 0 (liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.z0)))) =
          PadicInt.toZModPow 5 (S.dQImp S.x0 S.y0 S.z0) := by
        simp [dQImp, hc, Stage2.map_qfDy, hhc, a, toModSer5, implicitPS, implicitCoeff_zero, w0, liftPS,
          PowerSeries.coeff_one, ModSer5.lin]
      rw [hdy] at hlin
      have hzero : PowerSeries.coeff n (liftPS a) - PowerSeries.coeff n (liftPS w5) = 0 :=
        hdq_unit.mul_right_eq_zero.mp hlin.symm
      exact sub_eq_zero.mp hzero
    · simp only [hc] at hhc hqeq hdq_unit
      have hlin := coeff_qfPoly_sub_X
        (X1 := liftPS a) (X2 := liftPS w5)
        (Y := (1 : PowerSeries (ZMod (7 ^ 5))))
        (Z := liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.z0))) hn hagree
      rw [hqeq, sub_self] at hlin
      have hdx : qfDx (PowerSeries.coeff 0 (liftPS a))
          (PowerSeries.coeff 0 (1 : PowerSeries (ZMod (7 ^ 5))))
          (PowerSeries.coeff 0 (liftPS (ModSer5.lin (PadicInt.toZModPow 5 S.z0)))) =
          PadicInt.toZModPow 5 (S.dQImp S.x0 S.y0 S.z0) := by
        simp [dQImp, hc, Stage2.map_qfDx, hhc, a, toModSer5, implicitPS, implicitCoeff_zero, w0, liftPS,
          PowerSeries.coeff_one, ModSer5.lin]
      rw [hdx] at hlin
      have hzero : PowerSeries.coeff n (liftPS a) - PowerSeries.coeff n (liftPS w5) = 0 :=
        hdq_unit.mul_right_eq_zero.mp hlin.symm
      exact sub_eq_zero.mp hzero
  have e0 : PowerSeries.coeff 0 (liftPS a) = PowerSeries.coeff 0 (liftPS w5) := by
    simpa [liftPS] using ha0
  have e1 : PowerSeries.coeff 1 (liftPS a) = PowerSeries.coeff 1 (liftPS w5) :=
    hstep 1 le_rfl (by omega) (fun k hk => by interval_cases k; exact e0)
  have e2 : PowerSeries.coeff 2 (liftPS a) = PowerSeries.coeff 2 (liftPS w5) :=
    hstep 2 (by omega) (by omega) (fun k hk => by interval_cases k; exact e0; exact e1)
  have e3 : PowerSeries.coeff 3 (liftPS a) = PowerSeries.coeff 3 (liftPS w5) :=
    hstep 3 (by omega) (by omega) (fun k hk => by interval_cases k; exact e0; exact e1; exact e2)
  have e4 : PowerSeries.coeff 4 (liftPS a) = PowerSeries.coeff 4 (liftPS w5) :=
    hstep 4 (by omega) (by omega) (fun k hk => by interval_cases k; exact e0; exact e1; exact e2; exact e3)
  exact ModSer5.ext ha0
    (by simpa [liftPS] using e1)
    (by simpa [liftPS] using e2)
    (by simpa [liftPS] using e3)
    (by simpa [liftPS] using e4)

/-- Convergent `ℤ_[7]` curve parametrization at parameter `t = 7 * m` (`m : ℤ_[7]`). -/
noncomputable def param (S : DiskSpec) (m : ℤ_[7]) : ℤ_[7] × ℤ_[7] × ℤ_[7] :=
  let φ := evalPS (7 * m) (dvd_mul_right 7 m)
  (φ S.xPS, φ S.yPS, φ S.zPS)

/-- Convergent `ℤ_[7]` curve parametrization at any `t ∈ 7 ℤ_[7]`. -/
noncomputable def paramAt (S : DiskSpec) (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) :
    ℤ_[7] × ℤ_[7] × ℤ_[7] :=
  let φ := evalPS t ht
  (φ S.xPS, φ S.yPS, φ S.zPS)

theorem paramAt_seven_mul (S : DiskSpec) (m : ℤ_[7]) :
    S.paramAt (7 * m) (dvd_mul_right 7 m) = S.param m := rfl

theorem param_zero (S : DiskSpec) : S.param 0 = (S.x0, S.y0, S.z0) := by
  rcases S.coeff0_coords with ⟨hx0, hy0, hz0⟩
  simp only [param, mul_zero, evalPS, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    evalPSFun_zero_arg, ← PowerSeries.coeff_zero_eq_constantCoeff, hx0, hy0, hz0]

theorem qfPoly_paramAt (S : DiskSpec) (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) :
    let P := S.paramAt t ht
    qfPoly P.1 P.2.1 P.2.2 = 0 := by
  dsimp only [paramAt]
  rw [← Stage2.map_qfPoly, S.qfPoly_PS, map_zero]

theorem qfPoly_param (S : DiskSpec) (m : ℤ_[7]) :
    let P := S.param m
    qfPoly P.1 P.2.1 P.2.2 = 0 :=
  S.qfPoly_paramAt (7 * m) (dvd_mul_right 7 m)

theorem paramAt_toZMod (S : DiskSpec) (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) :
    let P := S.paramAt t ht
    PadicInt.toZMod P.1 = PadicInt.toZMod S.x0 ∧
    PadicInt.toZMod P.2.1 = PadicInt.toZMod S.y0 ∧
    PadicInt.toZMod P.2.2 = PadicInt.toZMod S.z0 := by
  rcases S.coeff0_coords with ⟨hx0, hy0, hz0⟩
  dsimp only [paramAt]
  rw [toZMod_evalPS, toZMod_evalPS, toZMod_evalPS]
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff, hx0, hy0, hz0, and_self]

/-- **Surjectivity and Uniqueness onto a Residue Disk**:
  Every `ℤ_[7]`-point `(x, y, z)` on `Q_f` whose mod `7` reduction is projectively equal to
  `(S.x0 : S.y0 : S.z0)` is projectively equal over `ℤ_[7]ˣ` to `S.param m` for a UNIQUE `m : ℤ_[7]`. -/
theorem param_surj_unique (S : DiskSpec) {x y z : ℤ_[7]}
    (hQ : qfPoly x y z = 0)
    (hred : ProjEq (PadicInt.toZMod x) (PadicInt.toZMod y) (PadicInt.toZMod z)
      (PadicInt.toZMod S.x0) (PadicInt.toZMod S.y0) (PadicInt.toZMod S.z0)) :
    ∃! m : ℤ_[7], ∃ u : ℤ_[7]ˣ,
      x = u.1 * (S.param m).1 ∧ y = u.1 * (S.param m).2.1 ∧ z = u.1 * (S.param m).2.2 := by
  rcases hred with ⟨τ, hτ, hrx, hry, hrz⟩
  have hhc := S.hChart
  cases hc : S.chart
  · simp only [hc] at hhc
    have hx_ne : PadicInt.toZMod x ≠ 0 := by
      rw [hrx, hhc, map_one, mul_one]; exact hτ
    set u : ℤ_[7]ˣ := ((isUnit_iff_toZMod_ne_zero x).mpr hx_ne).unit
    have hu_val : u.1 = x := rfl
    set y' : ℤ_[7] := u⁻¹.1 * y
    set z' : ℤ_[7] := u⁻¹.1 * z
    have hQ' : qfPoly 1 y' z' = 0 := by
      have h1 : u⁻¹.1 * x = 1 := u.inv_mul
      rw [← h1, Stage2.qfPoly_homog, hQ, mul_zero]
    have hu_mod : PadicInt.toZMod u.1 = τ := by rw [hu_val, hrx, hhc, map_one, mul_one]
    have huinv_mod : PadicInt.toZMod u⁻¹.1 = τ⁻¹ := by
      have h1 : PadicInt.toZMod u.1 * PadicInt.toZMod u⁻¹.1 = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hu_mod] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hy'_mod : PadicInt.toZMod y' = PadicInt.toZMod S.y0 := by
      rw [map_mul, huinv_mod, hry, inv_mul_cancel_left₀ hτ]
    have hz'_mod : PadicInt.toZMod z' = PadicInt.toZMod S.z0 := by
      rw [map_mul, huinv_mod, hrz, inv_mul_cancel_left₀ hτ]
    have hdvd : (7 : ℤ_[7]) ∣ (y' - S.y0) :=
      (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [map_sub, hy'_mod, sub_self])
    set m : ℤ_[7] := divSeven hdvd
    have hm_y : S.y0 + 7 * m = y' := by
      rw [seven_mul_divSeven hdvd]; ring
    have hpy : (S.param m).2.1 = y' := by
      simp only [param, yPS, coordsFromW, hc, map_add, evalPS_C, evalPS_X, hm_y]
    have hpx : (S.param m).1 = 1 := by simp only [param, xPS, coordsFromW, hc, map_one]
    have hpz_mod : PadicInt.toZMod (S.param m).2.2 = PadicInt.toZMod z' := by
      rw [hz'_mod]
      exact (S.paramAt_toZMod (7 * m) (dvd_mul_right 7 m)).2.2
    have hpz_eq : (S.param m).2.2 = z' := by
      apply hensel_unique_root (F := qfPolyInZ 1 y')
      · rw [aeval_qfPolyInZ, ← hpx, ← hpy]; exact S.qfPoly_param m
      · rw [aeval_qfPolyInZ]; exact hQ'
      · rw [aeval_deriv_qfPolyInZ, Stage2.map_qfDz, ← hpx, ← hpy]
        rcases S.paramAt_toZMod (7 * m) (dvd_mul_right 7 m) with ⟨e1, e2, e3⟩
        rw [S.paramAt_seven_mul] at e1 e2 e3
        rw [e1, e2, e3, ← Stage2.map_qfDz]
        have hs := S.hSmooth; simp only [hc] at hs; exact hs
      · exact hpz_mod
    refine ⟨m, ⟨u, ?_, ?_, ?_⟩, ?_⟩
    · rw [hpx, mul_one, hu_val]
    · rw [hpy]; simp [y', ← mul_assoc]
    · rw [hpz_eq]; simp [z', ← mul_assoc]
    · rintro m' ⟨u', hx', hy', _⟩
      have hpx' : (S.param m').1 = 1 := by simp only [param, xPS, coordsFromW, hc, map_one]
      have hpy' : (S.param m').2.1 = S.y0 + 7 * m' := by
        simp only [param, yPS, coordsFromW, hc, map_add, evalPS_C, evalPS_X]
      rw [hpx', mul_one] at hx'
      have huu : u' = u := Units.ext (hx'.symm.trans hu_val.symm)
      subst huu
      have hy_eq : S.y0 + 7 * m' = S.y0 + 7 * m := by
        calc S.y0 + 7 * m' = (S.param m').2.1 := hpy'.symm
          _ = u⁻¹.1 * (u.1 * (S.param m').2.1) := by simp [← mul_assoc]
          _ = u⁻¹.1 * y := by rw [← hy']
          _ = S.y0 + 7 * m := hm_y.symm
      have h7m : (7 : ℤ_[7]) * m' = 7 * m := add_left_cancel hy_eq
      have h7ne : (7 : ℤ_[7]) ≠ 0 := by
        intro h0; have := congrArg (fun a : ℤ_[7] => (a : ℚ_[7])) h0; norm_num at this
      exact mul_left_cancel₀ h7ne h7m
  · simp only [hc] at hhc
    have hx_ne : PadicInt.toZMod x ≠ 0 := by
      rw [hrx, hhc, map_one, mul_one]; exact hτ
    set u : ℤ_[7]ˣ := ((isUnit_iff_toZMod_ne_zero x).mpr hx_ne).unit
    have hu_val : u.1 = x := rfl
    set y' : ℤ_[7] := u⁻¹.1 * y
    set z' : ℤ_[7] := u⁻¹.1 * z
    have hQ' : qfPoly 1 y' z' = 0 := by
      have h1 : u⁻¹.1 * x = 1 := u.inv_mul
      rw [← h1, Stage2.qfPoly_homog, hQ, mul_zero]
    have hu_mod : PadicInt.toZMod u.1 = τ := by rw [hu_val, hrx, hhc, map_one, mul_one]
    have huinv_mod : PadicInt.toZMod u⁻¹.1 = τ⁻¹ := by
      have h1 : PadicInt.toZMod u.1 * PadicInt.toZMod u⁻¹.1 = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hu_mod] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hy'_mod : PadicInt.toZMod y' = PadicInt.toZMod S.y0 := by
      rw [map_mul, huinv_mod, hry, inv_mul_cancel_left₀ hτ]
    have hz'_mod : PadicInt.toZMod z' = PadicInt.toZMod S.z0 := by
      rw [map_mul, huinv_mod, hrz, inv_mul_cancel_left₀ hτ]
    have hdvd : (7 : ℤ_[7]) ∣ (z' - S.z0) :=
      (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [map_sub, hz'_mod, sub_self])
    set m : ℤ_[7] := divSeven hdvd
    have hm_z : S.z0 + 7 * m = z' := by
      rw [seven_mul_divSeven hdvd]; ring
    have hpz : (S.param m).2.2 = z' := by
      simp only [param, zPS, coordsFromW, hc, map_add, evalPS_C, evalPS_X, hm_z]
    have hpx : (S.param m).1 = 1 := by simp only [param, xPS, coordsFromW, hc, map_one]
    have hpy_mod : PadicInt.toZMod (S.param m).2.1 = PadicInt.toZMod y' := by
      rw [hy'_mod]
      exact (S.paramAt_toZMod (7 * m) (dvd_mul_right 7 m)).2.1
    have hpy_eq : (S.param m).2.1 = y' := by
      apply hensel_unique_root (F := qfPolyInY 1 z')
      · rw [aeval_qfPolyInY, ← hpx, ← hpz]; exact S.qfPoly_param m
      · rw [aeval_qfPolyInY]; exact hQ'
      · rw [aeval_deriv_qfPolyInY, Stage2.map_qfDy, ← hpx, ← hpz]
        rcases S.paramAt_toZMod (7 * m) (dvd_mul_right 7 m) with ⟨e1, e2, e3⟩
        rw [S.paramAt_seven_mul] at e1 e2 e3
        rw [e1, e2, e3, ← Stage2.map_qfDy]
        have hs := S.hSmooth; simp only [hc] at hs; exact hs
      · exact hpy_mod
    refine ⟨m, ⟨u, ?_, ?_, ?_⟩, ?_⟩
    · rw [hpx, mul_one, hu_val]
    · rw [hpy_eq]; simp [y', ← mul_assoc]
    · rw [hpz]; simp [z', ← mul_assoc]
    · rintro m' ⟨u', hx', _, hz'⟩
      have hpx' : (S.param m').1 = 1 := by simp only [param, xPS, coordsFromW, hc, map_one]
      have hpz' : (S.param m').2.2 = S.z0 + 7 * m' := by
        simp only [param, zPS, coordsFromW, hc, map_add, evalPS_C, evalPS_X]
      rw [hpx', mul_one] at hx'
      have huu : u' = u := Units.ext (hx'.symm.trans hu_val.symm)
      subst huu
      have hz_eq : S.z0 + 7 * m' = S.z0 + 7 * m := by
        calc S.z0 + 7 * m' = (S.param m').2.2 := hpz'.symm
          _ = u⁻¹.1 * (u.1 * (S.param m').2.2) := by simp [← mul_assoc]
          _ = u⁻¹.1 * z := by rw [← hz']
          _ = S.z0 + 7 * m := hm_z.symm
      have h7m : (7 : ℤ_[7]) * m' = 7 * m := add_left_cancel hz_eq
      have h7ne : (7 : ℤ_[7]) ≠ 0 := by
        intro h0; have := congrArg (fun a : ℤ_[7] => (a : ℚ_[7])) h0; norm_num at this
      exact mul_left_cancel₀ h7ne h7m
  · simp only [hc] at hhc
    have hy_ne : PadicInt.toZMod y ≠ 0 := by
      rw [hry, hhc, map_one, mul_one]; exact hτ
    set u : ℤ_[7]ˣ := ((isUnit_iff_toZMod_ne_zero y).mpr hy_ne).unit
    have hu_val : u.1 = y := rfl
    set x' : ℤ_[7] := u⁻¹.1 * x
    set z' : ℤ_[7] := u⁻¹.1 * z
    have hQ' : qfPoly x' 1 z' = 0 := by
      have h1 : u⁻¹.1 * y = 1 := u.inv_mul
      rw [← h1, Stage2.qfPoly_homog, hQ, mul_zero]
    have hu_mod : PadicInt.toZMod u.1 = τ := by rw [hu_val, hry, hhc, map_one, mul_one]
    have huinv_mod : PadicInt.toZMod u⁻¹.1 = τ⁻¹ := by
      have h1 : PadicInt.toZMod u.1 * PadicInt.toZMod u⁻¹.1 = 1 := by
        rw [← map_mul, Units.mul_inv, map_one]
      rw [hu_mod] at h1
      exact eq_inv_of_mul_eq_one_right h1
    have hx'_mod : PadicInt.toZMod x' = PadicInt.toZMod S.x0 := by
      rw [map_mul, huinv_mod, hrx, inv_mul_cancel_left₀ hτ]
    have hz'_mod : PadicInt.toZMod z' = PadicInt.toZMod S.z0 := by
      rw [map_mul, huinv_mod, hrz, inv_mul_cancel_left₀ hτ]
    have hdvd : (7 : ℤ_[7]) ∣ (z' - S.z0) :=
      (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [map_sub, hz'_mod, sub_self])
    set m : ℤ_[7] := divSeven hdvd
    have hm_z : S.z0 + 7 * m = z' := by
      rw [seven_mul_divSeven hdvd]; ring
    have hpz : (S.param m).2.2 = z' := by
      simp only [param, zPS, coordsFromW, hc, map_add, evalPS_C, evalPS_X, hm_z]
    have hpy : (S.param m).2.1 = 1 := by simp only [param, yPS, coordsFromW, hc, map_one]
    have hpx_mod : PadicInt.toZMod (S.param m).1 = PadicInt.toZMod x' := by
      rw [hx'_mod]
      exact (S.paramAt_toZMod (7 * m) (dvd_mul_right 7 m)).1
    have hpx_eq : (S.param m).1 = x' := by
      apply hensel_unique_root (F := qfPolyInX 1 z')
      · rw [aeval_qfPolyInX, ← hpy, ← hpz]; exact S.qfPoly_param m
      · rw [aeval_qfPolyInX]; exact hQ'
      · rw [aeval_deriv_qfPolyInX, Stage2.map_qfDx, ← hpy, ← hpz]
        rcases S.paramAt_toZMod (7 * m) (dvd_mul_right 7 m) with ⟨e1, e2, e3⟩
        rw [S.paramAt_seven_mul] at e1 e2 e3
        rw [e1, e2, e3, ← Stage2.map_qfDx]
        have hs := S.hSmooth; simp only [hc] at hs; exact hs
      · exact hpx_mod
    refine ⟨m, ⟨u, ?_, ?_, ?_⟩, ?_⟩
    · rw [hpx_eq]; simp [x', ← mul_assoc]
    · rw [hpy, mul_one, hu_val]
    · rw [hpz]; simp [z', ← mul_assoc]
    · rintro m' ⟨u', _, hy', hz'⟩
      have hpy' : (S.param m').2.1 = 1 := by simp only [param, yPS, coordsFromW, hc, map_one]
      have hpz' : (S.param m').2.2 = S.z0 + 7 * m' := by
        simp only [param, zPS, coordsFromW, hc, map_add, evalPS_C, evalPS_X]
      rw [hpy', mul_one] at hy'
      have huu : u' = u := Units.ext (hy'.symm.trans hu_val.symm)
      subst huu
      have hz_eq : S.z0 + 7 * m' = S.z0 + 7 * m := by
        calc S.z0 + 7 * m' = (S.param m').2.2 := hpz'.symm
          _ = u⁻¹.1 * (u.1 * (S.param m').2.2) := by simp [← mul_assoc]
          _ = u⁻¹.1 * z := by rw [← hz']
          _ = S.z0 + 7 * m := hm_z.symm
      have h7m : (7 : ℤ_[7]) * m' = 7 * m := add_left_cancel hz_eq
      have h7ne : (7 : ℤ_[7]) ≠ 0 := by
        intro h0; have := congrArg (fun a : ℤ_[7] => (a : ℚ_[7])) h0; norm_num at this
      exact mul_left_cancel₀ h7ne h7m

/-- Characterization of `m = 0`: `S.param m` is projectively equal over `ℚ_[7]` to `(S.x0, S.y0, S.z0)`
  if and only if `m = 0`. -/
theorem param_zero_iff_projEq (S : DiskSpec) (m : ℤ_[7]) :
    ProjEq ((S.param m).1 : ℚ_[7]) ((S.param m).2.1 : ℚ_[7]) ((S.param m).2.2 : ℚ_[7])
      (S.x0 : ℚ_[7]) (S.y0 : ℚ_[7]) (S.z0 : ℚ_[7]) ↔ m = 0 := by
  constructor
  · rintro ⟨t, _, hx, hy, hz⟩
    have hhc := S.hChart
    have h7coe : ((7 : ℤ_[7]) : ℚ_[7]) = (7 : ℚ_[7]) := padicInt_coe_ofNat 7
    have h7ne : (7 : ℚ_[7]) ≠ 0 := by norm_num
    cases hc : S.chart
    · simp only [hc] at hhc
      have hpx : (S.param m).1 = 1 := by simp [param, xPS, coordsFromW, hc]
      have hpy : (S.param m).2.1 = S.y0 + 7 * m := by
        simp [param, yPS, coordsFromW, hc, evalPS_C, evalPS_X]
      rw [hpx, hhc, PadicInt.coe_one, mul_one] at hx
      rw [hpy, ← hx, one_mul, PadicInt.coe_add, PadicInt.coe_mul, h7coe] at hy
      have h7m : (7 : ℚ_[7]) * (m : ℚ_[7]) = 0 := by linear_combination hy
      have hm0 : (m : ℚ_[7]) = 0 := (mul_eq_zero.mp h7m).resolve_left h7ne
      exact PadicInt.coe_eq_zero.mp hm0
    · simp only [hc] at hhc
      have hpx : (S.param m).1 = 1 := by simp [param, xPS, coordsFromW, hc]
      have hpz : (S.param m).2.2 = S.z0 + 7 * m := by
        simp [param, zPS, coordsFromW, hc, evalPS_C, evalPS_X]
      rw [hpx, hhc, PadicInt.coe_one, mul_one] at hx
      rw [hpz, ← hx, one_mul, PadicInt.coe_add, PadicInt.coe_mul, h7coe] at hz
      have h7m : (7 : ℚ_[7]) * (m : ℚ_[7]) = 0 := by linear_combination hz
      have hm0 : (m : ℚ_[7]) = 0 := (mul_eq_zero.mp h7m).resolve_left h7ne
      exact PadicInt.coe_eq_zero.mp hm0
    · simp only [hc] at hhc
      have hpy : (S.param m).2.1 = 1 := by simp [param, yPS, coordsFromW, hc]
      have hpz : (S.param m).2.2 = S.z0 + 7 * m := by
        simp [param, zPS, coordsFromW, hc, evalPS_C, evalPS_X]
      rw [hpy, hhc, PadicInt.coe_one, mul_one] at hy
      rw [hpz, ← hy, one_mul, PadicInt.coe_add, PadicInt.coe_mul, h7coe] at hz
      have h7m : (7 : ℚ_[7]) * (m : ℚ_[7]) = 0 := by linear_combination hz
      have hm0 : (m : ℚ_[7]) = 0 := (mul_eq_zero.mp h7m).resolve_left h7ne
      exact PadicInt.coe_eq_zero.mp hm0
  · rintro rfl
    rw [S.param_zero]
    exact Stage2.projEq_refl _ _ _

/-- Invertibility of `dQ_imp(xPS, yPS, zPS)` in `PowerSeries ℤ_[7]`. -/
theorem isUnit_dQImpPS (S : DiskSpec) :
    IsUnit (S.dQImpPS S.xPS S.yPS S.zPS) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_toZMod_ne_zero]
  rcases S.coeff0_coords with ⟨hx0, hy0, hz0⟩
  cases hc : S.chart <;>
    simp only [dQImpPS, hc]
  · rw [Stage2.map_qfDz, ← PowerSeries.coeff_zero_eq_constantCoeff, hx0, hy0, hz0]
    have hs := S.hSmooth; simp only [hc] at hs; exact hs
  · rw [Stage2.map_qfDy, ← PowerSeries.coeff_zero_eq_constantCoeff, hx0, hy0, hz0]
    have hs := S.hSmooth; simp only [hc] at hs; exact hs
  · rw [Stage2.map_qfDx, ← PowerSeries.coeff_zero_eq_constantCoeff, hx0, hy0, hz0]
    have hs := S.hSmooth; simp only [hc] at hs; exact hs

/-- Invertibility of `L₁(xPS, yPS, zPS) = xPS + yPS + zPS` in `PowerSeries ℤ_[7]`
  (automatic on EVERY disk of `Q_f(ℤ_[7])` by `DeRhamBasis.qfPoly_L1_no_f7_proj`!). -/
theorem isUnit_L1PS (S : DiskSpec) :
    IsUnit (S.xPS + S.yPS + S.zPS) := by
  rw [PowerSeries.isUnit_iff_constantCoeff, isUnit_iff_toZMod_ne_zero]
  rcases S.coeff0_coords with ⟨hx0, hy0, hz0⟩
  simp only [← PowerSeries.coeff_zero_eq_constantCoeff, map_add, hx0, hy0, hz0]
  intro hL1
  have hQ7 : qfPoly (PadicInt.toZMod S.x0) (PadicInt.toZMod S.y0) (PadicInt.toZMod S.z0) = 0 := by
    rw [← Stage2.map_qfPoly, S.hOn, map_zero]
  have hne : PadicInt.toZMod S.x0 ≠ 0 ∨ PadicInt.toZMod S.y0 ≠ 0 ∨ PadicInt.toZMod S.z0 ≠ 0 := by
    have hhc := S.hChart
    cases hc : S.chart <;> simp only [hc] at hhc
    · left; rw [hhc, map_one]; decide
    · left; rw [hhc, map_one]; decide
    · right; left; rw [hhc, map_one]; decide
  exact qfPoly_L1_no_f7_proj _ _ _ hne hL1 hQ7

noncomputable def invDQPS (S : DiskSpec) : PowerSeries ℤ_[7] :=
  (S.isUnit_dQImpPS).unit⁻¹.1

noncomputable def invL1PS (S : DiskSpec) : PowerSeries ℤ_[7] :=
  (S.isUnit_L1PS).unit⁻¹.1

theorem invDQPS_mul (S : DiskSpec) :
    S.invDQPS * S.dQImpPS S.xPS S.yPS S.zPS = 1 :=
  (S.isUnit_dQImpPS).val_inv_mul

theorem invL1PS_mul (S : DiskSpec) :
    S.invL1PS * (S.xPS + S.yPS + S.zPS) = 1 :=
  (S.isUnit_L1PS).val_inv_mul

/-- Multiplicative inverse of `etaDen = 1529349` in `ℤ_[7]`. -/
noncomputable def invEtaDenZ7 : ℤ_[7] :=
  invOfToZModNeZero (etaDen : ℤ_[7]) (by
    rw [map_natCast]; decide)

theorem toZModPow5_invEtaDenZ7 :
    PadicInt.toZModPow 5 invEtaDenZ7 = 16616 := by
  have h1 : (etaDen : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 invEtaDenZ7 = 1 := by
    have hm := congrArg (PadicInt.toZModPow 5) (mul_invOfToZModNeZero (etaDen : ℤ_[7]) (by rw [map_natCast]; decide))
    simpa [invEtaDenZ7] using hm
  have h2 : (etaDen : ZMod (7 ^ 5)) * 16616 = 1 := by decide
  have h3 : (16616 : ZMod (7 ^ 5)) * ((etaDen : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 invEtaDenZ7) = 16616 := by
    rw [h1, mul_one]
  rw [← mul_assoc, mul_comm 16616, h2, one_mul] at h3
  exact h3

/-- Holomorphic differential pullback `ω_i` as a formal power series in `ℤ_[7][[T]]`. -/
noncomputable def omegaPullPS (S : DiskSpec) (i : Fin 3) : PowerSeries ℤ_[7] :=
  PowerSeries.C S.sign *
    (match i with
     | 0 => S.xPS
     | 1 => S.yPS
     | 2 => S.zPS) * S.invDQPS

/-- 2nd-kind differential pullback `η_j = P_{η_j} / (etaDen * L₁^3) * ω_unit` in `ℤ_[7][[T]]`. -/
noncomputable def etaPullPS (S : DiskSpec) (j : Fin 3) : PowerSeries ℤ_[7] :=
  PowerSeries.C (S.sign * invEtaDenZ7) *
    pEtaNum j S.xPS S.yPS S.zPS * S.invL1PS ^ 3 * S.invDQPS

end DiskSpec

/-! ## Section 5: The 11 Residue Disks `P₀..P₆, V₀..V₃` of `Q_f(ℤ_[7])` -/

/-- Enumeration of all 11 `𝔽₇`-residue disks of `Q_f(ℤ_[7])`:
  7 occupied rational disks `P0..P6` and 4 vacant disks `V0..V3`. -/
inductive Disk11
  | P0 | P1 | P2 | P3 | P4 | P5 | P6 | V0 | V1 | V2 | V3
  deriving DecidableEq

/-- Exact `𝔽₇`-point representative of each of the 11 disks (matching `Stage2.IsF7Pt`). -/
def diskF7Pt : Disk11 → ZMod 7 × ZMod 7 × ZMod 7
  | .P0 => (1, 0, 0)
  | .P1 => (0, 1, 0)
  | .P2 => (1, 1, 0)
  | .P3 => (1, 0, 1)
  | .P4 => (1, 1, 1)
  | .P5 => (1, 6, 1)
  | .P6 => (5, 3, 2)
  | .V0 => (1, 0, 2)
  | .V1 => (1, 0, 3)
  | .V2 => (1, 3, 4)
  | .V3 => (1, 6, 3)

/-- Exact rational coordinates `(x, y, z) ∈ ℚ³` of the 7 occupied disks `P0..P6`. -/
def ratDiskPt : Disk11 → ℚ × ℚ × ℚ
  | .P0 => (1, 0, 0)
  | .P1 => (0, 1, 0)
  | .P2 => (1, 1, 0)
  | .P3 => (1, 0, 1)
  | .P4 => (1, 1, 1)
  | .P5 => (1, -1, 1)
  | .P6 => (5, 3, 2)
  | _ => (1, 0, 0)

/-- Hensel lift of a smooth `Z`-coordinate on the affine chart `X = 1` for the 4 vacant disks `V0..V3`. -/
private noncomputable def liftVacZ (y0 z0 : ℤ_[7])
    (hQ7 : PadicInt.toZMod (qfPoly 1 y0 z0) = 0)
    (hDz7 : PadicInt.toZMod (qfDz 1 y0 z0) ≠ 0) :
    { z : ℤ_[7] // qfPoly 1 y0 z = 0 ∧ PadicInt.toZMod z = PadicInt.toZMod z0 } := by
  have hnorm_Q : ‖Polynomial.aeval z0 (qfPolyInZ 1 y0)‖ < 1 := by
    rw [aeval_qfPolyInZ, norm_lt_one_iff_dvd_seven, ← toZMod_eq_zero_iff_dvd_seven]
    exact hQ7
  have hnorm_dQ : ‖Polynomial.aeval z0 (Polynomial.derivative (qfPolyInZ 1 y0))‖ = 1 := by
    rw [aeval_deriv_qfPolyInZ]
    exact (PadicInt.isUnit_iff).mp ((isUnit_iff_toZMod_ne_zero _).mpr hDz7)
  have hlt : ‖Polynomial.aeval z0 (qfPolyInZ 1 y0)‖ <
      ‖Polynomial.aeval z0 (Polynomial.derivative (qfPolyInZ 1 y0))‖ ^ 2 := by
    rw [hnorm_dQ, one_pow]; exact hnorm_Q
  let z := Classical.choose (hensels_lemma hlt)
  have hz := Classical.choose_spec (hensels_lemma hlt)
  refine ⟨z, ?_, ?_⟩
  · rw [← aeval_qfPolyInZ]; exact hz.1
  · have hd : ‖z - z0‖ < 1 := by rw [← hnorm_dQ]; exact hz.2.1
    have h0 : PadicInt.toZMod (z - z0) = 0 :=
      (toZMod_eq_zero_iff_dvd_seven _).mpr ((norm_lt_one_iff_dvd_seven _).mp hd)
    rw [map_sub, sub_eq_zero] at h0
    exact h0

private theorem liftVacZ_toZModPow5 {y0 z0 : ℤ_[7]}
    {hQ7 : PadicInt.toZMod (qfPoly 1 y0 z0) = 0}
    {hDz7 : PadicInt.toZMod (qfDz 1 y0 z0) ≠ 0}
    {c : ℕ} (hcQ : qfPoly (1 : ZMod (7 ^ 5)) (PadicInt.toZModPow 5 y0) (c : ZMod (7 ^ 5)) = 0)
    (hc7 : (c : ZMod 7) = PadicInt.toZMod z0) :
    PadicInt.toZModPow 5 (liftVacZ y0 z0 hQ7 hDz7).1 = (c : ZMod (7 ^ 5)) := by
  set z := (liftVacZ y0 z0 hQ7 hDz7).1
  have hzQ : qfPoly 1 y0 z = 0 := (liftVacZ y0 z0 hQ7 hDz7).2.1
  have hz7 : PadicInt.toZMod z = (c : ZMod 7) := ((liftVacZ y0 z0 hQ7 hDz7).2.2).trans hc7.symm
  have hdvd1 : (7 : ℤ_[7]) ∣ (z - (c : ℤ_[7])) :=
    (toZMod_eq_zero_iff_dvd_seven _).mp (by rw [map_sub, map_natCast, hz7, sub_self])
  have hstep : ∀ k : ℕ, 1 ≤ k → k < 5 → (7 : ℤ_[7]) ^ k ∣ (z - (c : ℤ_[7])) →
      (7 : ℤ_[7]) ^ (k + 1) ∣ (z - (c : ℤ_[7])) := by
    intro k hk hk5 hdk
    rcases hdk with ⟨d, hd⟩
    have hz_eq : z = (c : ℤ_[7]) + (7 : ℤ_[7]) ^ k * d := by linear_combination hd
    have hpow2 : (7 : ℤ_[7]) ^ (k + 1) ∣ (7 : ℤ_[7]) ^ (2 * k) := pow_dvd_pow 7 (by omega)
    have hdiff : qfPoly 1 y0 ((c : ℤ_[7]) + (7 : ℤ_[7]) ^ k * d) - qfPoly 1 y0 (c : ℤ_[7]) =
        qfDz 1 y0 (c : ℤ_[7]) * ((7 : ℤ_[7]) ^ k * d) +
        ((7 : ℤ_[7]) ^ k * d) ^ 2 *
          (-3 + 2 * y0 + y0 ^ 2 + (1 - 3 * y0) * (3 * (c : ℤ_[7]) + (7 : ℤ_[7]) ^ k * d) +
            6 * (c : ℤ_[7]) ^ 2 + 4 * (c : ℤ_[7]) * ((7 : ℤ_[7]) ^ k * d) + ((7 : ℤ_[7]) ^ k * d) ^ 2) := by
      unfold qfPoly qfDz; ring
    have hcQ_dvd : (7 : ℤ_[7]) ^ (k + 1) ∣ qfPoly 1 y0 (c : ℤ_[7]) := by
      have hd5 : (7 : ℤ_[7]) ^ 5 ∣ qfPoly 1 y0 (c : ℤ_[7]) := by
        rw [← toZModPow_eq_zero_iff_dvd_seven_pow, Stage2.map_qfPoly, map_one, map_natCast]
        exact hcQ
      exact dvd_trans (pow_dvd_pow 7 (by omega)) hd5
    have hsq_dvd : (7 : ℤ_[7]) ^ (k + 1) ∣ ((7 : ℤ_[7]) ^ k * d) ^ 2 := by
      rw [mul_pow, ← pow_mul, mul_comm k 2]
      exact dvd_mul_of_dvd_left hpow2 _
    have hlin_dvd : (7 : ℤ_[7]) ^ (k + 1) ∣ qfDz 1 y0 (c : ℤ_[7]) * ((7 : ℤ_[7]) ^ k * d) := by
      rw [← hz_eq, hzQ, zero_sub] at hdiff
      have hrew : qfDz 1 y0 (c : ℤ_[7]) * ((7 : ℤ_[7]) ^ k * d) =
          -qfPoly 1 y0 (c : ℤ_[7]) - ((7 : ℤ_[7]) ^ k * d) ^ 2 *
            (-3 + 2 * y0 + y0 ^ 2 + (1 - 3 * y0) * (3 * (c : ℤ_[7]) + (7 : ℤ_[7]) ^ k * d) +
              6 * (c : ℤ_[7]) ^ 2 + 4 * (c : ℤ_[7]) * ((7 : ℤ_[7]) ^ k * d) + ((7 : ℤ_[7]) ^ k * d) ^ 2) := by
        linear_combination -hdiff
      rw [hrew]
      exact dvd_sub (dvd_neg.mpr hcQ_dvd) (dvd_mul_of_dvd_left hsq_dvd _)
    have hdz_unit : IsUnit (qfDz 1 y0 (c : ℤ_[7])) := by
      rw [isUnit_iff_toZMod_ne_zero, Stage2.map_qfDz, map_natCast, hc7]
      have hdz' : qfDz (PadicInt.toZMod (1 : ℤ_[7])) (PadicInt.toZMod y0) (PadicInt.toZMod z0) ≠ 0 := by
        rw [← Stage2.map_qfDz]; exact hDz7
      exact hdz'
    have hlin2 : (7 : ℤ_[7]) ^ (k + 1) ∣ (7 : ℤ_[7]) ^ k * d :=
      hdz_unit.dvd_mul_left.mp hlin_dvd
    rw [← hd] at hlin2
    exact hlin2
  have hd1 : (7 : ℤ_[7]) ^ 1 ∣ (z - (c : ℤ_[7])) := by simpa using hdvd1
  have hd2 := hstep 1 (by omega) (by omega) hd1
  have hd3 := hstep 2 (by omega) (by omega) hd2
  have hd4 := hstep 3 (by omega) (by omega) hd3
  have hd5 := hstep 4 (by omega) (by omega) hd4
  have hz0 := (toZModPow_eq_zero_iff_dvd_seven_pow 5 _).mpr hd5
  rw [map_sub, map_natCast, sub_eq_zero] at hz0
  exact hz0

/-- Multiplicative inverse of `5` in `ℤ_[7]` (for normalizing `P₆ = (5 : 3 : 2) = (1 : 3/5 : 2/5)`). -/
noncomputable def inv5Z7 : ℤ_[7] :=
  invOfToZModNeZero (5 : ℤ_[7]) (by rw [map_ofNat]; decide)

theorem five_mul_inv5Z7 : (5 : ℤ_[7]) * inv5Z7 = 1 :=
  mul_invOfToZModNeZero (5 : ℤ_[7]) (by rw [map_ofNat]; decide)

theorem toZMod_inv5Z7 : PadicInt.toZMod inv5Z7 = 3 := by
  have h1 : (5 : ZMod 7) * PadicInt.toZMod inv5Z7 = 1 := by
    have hm := congrArg PadicInt.toZMod five_mul_inv5Z7
    simpa only [map_mul, map_ofNat, map_one] using hm
  have h2 : (3 : ZMod 7) * 5 = 1 := by decide
  calc PadicInt.toZMod inv5Z7 = 1 * PadicInt.toZMod inv5Z7 := (one_mul _).symm
    _ = ((3 : ZMod 7) * 5) * PadicInt.toZMod inv5Z7 := by rw [h2]
    _ = 3 * (5 * PadicInt.toZMod inv5Z7) := by ring
    _ = 3 * 1 := by rw [h1]
    _ = 3 := mul_one 3

theorem toZModPow5_inv5Z7 : PadicInt.toZModPow 5 inv5Z7 = 6723 := by
  have h1 : (5 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 inv5Z7 = 1 := by
    have hm := congrArg (PadicInt.toZModPow 5) five_mul_inv5Z7
    simpa only [map_mul, map_ofNat, map_one] using hm
  have h2 : (5 : ZMod (7 ^ 5)) * 6723 = 1 := by decide
  have h3 : (6723 : ZMod (7 ^ 5)) * ((5 : ZMod (7 ^ 5)) * PadicInt.toZModPow 5 inv5Z7) = 6723 := by
    rw [h1, mul_one]
  rw [← mul_assoc, mul_comm 6723, h2, one_mul] at h3
  exact h3

private noncomputable def vacZ_V0 :=
  liftVacZ (0 : ℤ_[7]) 2
    (by rw [Stage2.map_qfPoly, map_one, map_zero, map_ofNat]; decide)
    (by rw [Stage2.map_qfDz, map_one, map_zero, map_ofNat]; decide)
private noncomputable def vacZ_V1 :=
  liftVacZ (0 : ℤ_[7]) 3
    (by rw [Stage2.map_qfPoly, map_one, map_zero, map_ofNat]; decide)
    (by rw [Stage2.map_qfDz, map_one, map_zero, map_ofNat]; decide)
private noncomputable def vacZ_V2 :=
  liftVacZ (3 : ℤ_[7]) 4
    (by rw [Stage2.map_qfPoly, map_one, map_ofNat, map_ofNat]; decide)
    (by rw [Stage2.map_qfDz, map_one, map_ofNat, map_ofNat]; decide)
private noncomputable def vacZ_V3 :=
  liftVacZ (6 : ℤ_[7]) 3
    (by rw [Stage2.map_qfPoly, map_one, map_ofNat, map_ofNat]; decide)
    (by rw [Stage2.map_qfDz, map_one, map_ofNat, map_ofNat]; decide)

theorem toZModPow5_vacZ_V0 : PadicInt.toZModPow 5 vacZ_V0.1 = 4566 :=
  liftVacZ_toZModPow5 (c := 4566) (by simp only [map_zero]; decide) (by rw [map_ofNat]; decide)

theorem toZModPow5_vacZ_V1 : PadicInt.toZModPow 5 vacZ_V1.1 = 12239 :=
  liftVacZ_toZModPow5 (c := 12239) (by simp only [map_zero]; decide) (by rw [map_ofNat]; decide)

theorem toZModPow5_vacZ_V2 : PadicInt.toZModPow 5 vacZ_V2.1 = 11995 :=
  liftVacZ_toZModPow5 (c := 11995) (by simp only [map_ofNat]; decide) (by rw [map_ofNat]; decide)

theorem toZModPow5_vacZ_V3 : PadicInt.toZModPow 5 vacZ_V3.1 = 14920 :=
  liftVacZ_toZModPow5 (c := 14920) (by simp only [map_ofNat]; decide) (by rw [map_ofNat]; decide)

/-- Exact `DiskSpec` for each of the 11 residue disks of `Q_f(ℤ_[7])`, matching `proto_all11_clean.py`. -/
noncomputable def diskSpec : Disk11 → DiskSpec
  | .P0 => ⟨.chartXParamY, 1, 0, 0, by norm_num [qfPoly], rfl,
      by rw [Stage2.map_qfDz, map_one, map_zero]; decide⟩
  | .P1 => ⟨.chartYParamZ, 0, 1, 0, by norm_num [qfPoly], rfl,
      by rw [Stage2.map_qfDx, map_one, map_zero]; decide⟩
  | .P2 => ⟨.chartXParamY, 1, 1, 0, by norm_num [qfPoly], rfl,
      by rw [Stage2.map_qfDz, map_one, map_zero]; decide⟩
  | .P3 => ⟨.chartXParamY, 1, 0, 1, by norm_num [qfPoly], rfl,
      by rw [Stage2.map_qfDz, map_one, map_zero]; decide⟩
  | .P4 => ⟨.chartXParamY, 1, 1, 1, by norm_num [qfPoly], rfl,
      by rw [Stage2.map_qfDz, map_one]; decide⟩
  | .P5 => ⟨.chartXParamY, 1, -1, 1, by norm_num [qfPoly], rfl,
      by rw [Stage2.map_qfDz, map_neg, map_one]; decide⟩
  | .P6 =>
    ⟨.chartXParamZ, 1, 3 * inv5Z7, 2 * inv5Z7, by
      have h := Stage2.qfPoly_homog inv5Z7 5 3 2
      have h5 : inv5Z7 * 5 = 1 := by rw [mul_comm, five_mul_inv5Z7]
      have h532 : qfPoly (5 : ℤ_[7]) 3 2 = 0 := by norm_num [qfPoly]
      rw [h5, mul_comm inv5Z7 3, mul_comm inv5Z7 2, h532, mul_zero] at h
      exact h, rfl, by
      rw [Stage2.map_qfDy, map_one, map_mul, map_mul, map_ofNat, map_ofNat, toZMod_inv5Z7]
      decide⟩
  | .V0 => ⟨.chartXParamY, 1, 0, vacZ_V0.1, vacZ_V0.2.1, rfl, by
      rw [Stage2.map_qfDz, vacZ_V0.2.2, map_one, map_zero, map_ofNat]; decide⟩
  | .V1 => ⟨.chartXParamY, 1, 0, vacZ_V1.1, vacZ_V1.2.1, rfl, by
      rw [Stage2.map_qfDz, vacZ_V1.2.2, map_one, map_zero, map_ofNat]; decide⟩
  | .V2 => ⟨.chartXParamY, 1, 3, vacZ_V2.1, vacZ_V2.2.1, rfl, by
      rw [Stage2.map_qfDz, vacZ_V2.2.2, map_one, map_ofNat, map_ofNat]; decide⟩
  | .V3 => ⟨.chartXParamY, 1, 6, vacZ_V3.1, vacZ_V3.2.1, rfl, by
      rw [Stage2.map_qfDz, vacZ_V3.2.2, map_one, map_ofNat, map_ofNat]; decide⟩

/-- The convergent 7-adic parametrization `diskParam Q m` (at `t = 7 * m`) on disk `Q : Disk11`. -/
noncomputable def diskParam (Q : Disk11) (m : ℤ_[7]) : ℤ_[7] × ℤ_[7] × ℤ_[7] :=
  (diskSpec Q).param m

/-- The convergent 7-adic parametrization `diskParamAt Q t ht` at any `t ∈ 7 ℤ_[7]`. -/
noncomputable def diskParamAt (Q : Disk11) (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) :
    ℤ_[7] × ℤ_[7] × ℤ_[7] :=
  (diskSpec Q).paramAt t ht

theorem qfPoly_diskParam (Q : Disk11) (m : ℤ_[7]) :
    let P := diskParam Q m
    qfPoly P.1 P.2.1 P.2.2 = 0 :=
  (diskSpec Q).qfPoly_param m

theorem qfPoly_diskParamAt (Q : Disk11) (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) :
    let P := diskParamAt Q t ht
    qfPoly P.1 P.2.1 P.2.2 = 0 :=
  (diskSpec Q).qfPoly_paramAt t ht

theorem diskSpec_toZMod_projEq_diskF7Pt (Q : Disk11) :
    let S := diskSpec Q
    let P7 := diskF7Pt Q
    ProjEq (PadicInt.toZMod S.x0) (PadicInt.toZMod S.y0) (PadicInt.toZMod S.z0) P7.1 P7.2.1 P7.2.2 := by
  cases Q
  · exact ⟨1, by decide, by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt]⟩
  · exact ⟨1, by decide, by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt]⟩
  · exact ⟨1, by decide, by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt]⟩
  · exact ⟨1, by decide, by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt]⟩
  · exact ⟨1, by decide, by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt]⟩
  · exact ⟨1, by decide, by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt]; decide, by simp [diskSpec, diskF7Pt]⟩
  · refine ⟨3, by decide, ?_, ?_, ?_⟩
    · simp only [diskSpec, diskF7Pt, map_one]; decide
    · simp only [diskSpec, diskF7Pt, map_mul, map_ofNat, toZMod_inv5Z7]
    · simp only [diskSpec, diskF7Pt, map_mul, map_ofNat, toZMod_inv5Z7]; decide
  · refine ⟨1, by decide, by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt], ?_⟩
    simp [diskSpec, diskF7Pt, vacZ_V0.2.2, map_ofNat]
  · refine ⟨1, by decide, by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt], ?_⟩
    simp [diskSpec, diskF7Pt, vacZ_V1.2.2, map_ofNat]
  · refine ⟨1, by decide, by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt, map_ofNat], ?_⟩
    simp [diskSpec, diskF7Pt, vacZ_V2.2.2, map_ofNat]
  · refine ⟨1, by decide, by simp [diskSpec, diskF7Pt], by simp [diskSpec, diskF7Pt, map_ofNat], ?_⟩
    simp [diskSpec, diskF7Pt, vacZ_V3.2.2, map_ofNat]

/-- **Surjectivity and Uniqueness on Disk `Q`**: every primitive `ℤ_[7]`-point on `Q_f`
  reducing projectively to `diskF7Pt Q` mod `7` is projectively equal over `ℤ_[7]ˣ` to
  `diskParam Q m` for a unique `m : ℤ_[7]`. -/
theorem diskParam_surj_unique (Q : Disk11) {x y z : ℤ_[7]}
    (hQ : qfPoly x y z = 0)
    (hred : ProjEq (PadicInt.toZMod x) (PadicInt.toZMod y) (PadicInt.toZMod z)
      (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2) :
    ∃! m : ℤ_[7], ∃ u : ℤ_[7]ˣ,
      x = u.1 * (diskParam Q m).1 ∧ y = u.1 * (diskParam Q m).2.1 ∧ z = u.1 * (diskParam Q m).2.2 := by
  exact (diskSpec Q).param_surj_unique hQ
    (Stage2.projEq_trans hred (Stage2.projEq_symm (diskSpec_toZMod_projEq_diskF7Pt Q)))

/-- All 11 `𝔽₇`-points `diskF7Pt Q` are pairwise projectively distinct. -/
theorem diskF7Pt_projEq_iff (Q1 Q2 : Disk11) :
    ProjEq (diskF7Pt Q1).1 (diskF7Pt Q1).2.1 (diskF7Pt Q1).2.2
      (diskF7Pt Q2).1 (diskF7Pt Q2).2.1 (diskF7Pt Q2).2.2 ↔ Q1 = Q2 := by
  constructor
  · intro h
    cases Q1 <;> cases Q2 <;>
      first | rfl | (exfalso; rcases h with ⟨t, ht, h1, h2, h3⟩; revert t ht h1 h2 h3; decide)
  · rintro rfl; exact Stage2.projEq_refl _ _ _

/-- **Global 11-Disk Partition of `Q_f(ℤ_[7])`**: every primitive `ℤ_[7]`-point `(x, y, z)` on `Q_f`
  lies in `diskParam Q m` for a UNIQUE disk `Q : Disk11` and UNIQUE `m : ℤ_[7]`. -/
theorem qf_padic_existsUnique_disk {x y z : ℤ_[7]}
    (hprim : PadicInt.toZMod x ≠ 0 ∨ PadicInt.toZMod y ≠ 0 ∨ PadicInt.toZMod z ≠ 0)
    (hQ : qfPoly x y z = 0) :
    ∃! Q : Disk11, ∃! m : ℤ_[7], ∃ u : ℤ_[7]ˣ,
      x = u.1 * (diskParam Q m).1 ∧ y = u.1 * (diskParam Q m).2.1 ∧ z = u.1 * (diskParam Q m).2.2 := by
  have hQ7 : qfPoly (PadicInt.toZMod x) (PadicInt.toZMod y) (PadicInt.toZMod z) = 0 := by
    rw [← Stage2.map_qfPoly, hQ, map_zero]
  have hf7 : Stage2.IsF7Pt (PadicInt.toZMod x) (PadicInt.toZMod y) (PadicInt.toZMod z) :=
    (Stage2.qf_F7_points_iff hprim).mp hQ7
  have hexQ : ∃ Q : Disk11, ProjEq (PadicInt.toZMod x) (PadicInt.toZMod y) (PadicInt.toZMod z)
      (diskF7Pt Q).1 (diskF7Pt Q).2.1 (diskF7Pt Q).2.2 := by
    rcases hf7 with h | h | h | h | h | h | h | h | h | h | h
    · exact ⟨.P0, h⟩
    · exact ⟨.P1, h⟩
    · exact ⟨.P2, h⟩
    · exact ⟨.P3, h⟩
    · exact ⟨.P4, h⟩
    · exact ⟨.P5, h⟩
    · exact ⟨.P6, h⟩
    · exact ⟨.V0, h⟩
    · exact ⟨.V1, h⟩
    · exact ⟨.V2, h⟩
    · exact ⟨.V3, h⟩
  rcases hexQ with ⟨Q, hQred⟩
  refine ⟨Q, diskParam_surj_unique Q hQ hQred, ?_⟩
  intro Q' hQ'
  rcases hQ'.exists with ⟨m', u', hx', hy', hz'⟩
  have hu' : PadicInt.toZMod u'.1 ≠ 0 := (isUnit_iff_toZMod_ne_zero _).mp u'.isUnit
  have hpm := (diskSpec Q').paramAt_toZMod (7 * m') (dvd_mul_right 7 m')
  have hred' : ProjEq (PadicInt.toZMod x) (PadicInt.toZMod y) (PadicInt.toZMod z)
      (diskF7Pt Q').1 (diskF7Pt Q').2.1 (diskF7Pt Q').2.2 := by
    refine Stage2.projEq_trans ⟨PadicInt.toZMod u'.1, hu', ?_, ?_, ?_⟩
      (diskSpec_toZMod_projEq_diskF7Pt Q')
    · rw [hx', map_mul]; exact congrArg (PadicInt.toZMod u'.1 * ·) hpm.1
    · rw [hy', map_mul]; exact congrArg (PadicInt.toZMod u'.1 * ·) hpm.2.1
    · rw [hz', map_mul]; exact congrArg (PadicInt.toZMod u'.1 * ·) hpm.2.2
  exact (diskF7Pt_projEq_iff Q' Q).mp (Stage2.projEq_trans (Stage2.projEq_symm hred') hQred)

/-- On each of the 7 rational disks `P0..P6`, `m = 0` iff `diskParam Q m` equals the rational point. -/
theorem diskParam_zero_iff_ratPt (Q : Disk11)
    (hQ : Q = .P0 ∨ Q = .P1 ∨ Q = .P2 ∨ Q = .P3 ∨ Q = .P4 ∨ Q = .P5 ∨ Q = .P6) (m : ℤ_[7]) :
    ProjEq ((diskParam Q m).1 : ℚ_[7]) ((diskParam Q m).2.1 : ℚ_[7]) ((diskParam Q m).2.2 : ℚ_[7])
      ((ratDiskPt Q).1 : ℚ_[7]) ((ratDiskPt Q).2.1 : ℚ_[7]) ((ratDiskPt Q).2.2 : ℚ_[7]) ↔ m = 0 := by
  have hbase : ProjEq ((diskSpec Q).x0 : ℚ_[7]) ((diskSpec Q).y0 : ℚ_[7]) ((diskSpec Q).z0 : ℚ_[7])
      ((ratDiskPt Q).1 : ℚ_[7]) ((ratDiskPt Q).2.1 : ℚ_[7]) ((ratDiskPt Q).2.2 : ℚ_[7]) := by
    rcases hQ with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Stage2.projEq_refl _ _ _
    · exact Stage2.projEq_refl _ _ _
    · exact Stage2.projEq_refl _ _ _
    · exact Stage2.projEq_refl _ _ _
    · exact Stage2.projEq_refl _ _ _
    · exact ⟨1, one_ne_zero, by simp [diskSpec, ratDiskPt], by simp [diskSpec, ratDiskPt], by simp [diskSpec, ratDiskPt]⟩
    · have h5coe : ((5 : ℤ_[7]) : ℚ_[7]) = (5 : ℚ_[7]) := padicInt_coe_ofNat 5
      have h3coe : ((3 : ℤ_[7]) : ℚ_[7]) = (3 : ℚ_[7]) := padicInt_coe_ofNat 3
      have h2coe : ((2 : ℤ_[7]) : ℚ_[7]) = (2 : ℚ_[7]) := padicInt_coe_ofNat 2
      have h5inv : (inv5Z7 : ℚ_[7]) * 5 = 1 := by
        have h := congrArg (fun a : ℤ_[7] => (a : ℚ_[7])) five_mul_inv5Z7
        simpa [PadicInt.coe_mul, h5coe, mul_comm] using h
      refine ⟨(inv5Z7 : ℚ_[7]), ?_, ?_, ?_, ?_⟩
      · intro h0; rw [h0, zero_mul] at h5inv; exact zero_ne_one h5inv
      · simp [diskSpec, ratDiskPt, h5inv]
      · simp [diskSpec, ratDiskPt, h3coe]; ring
      · simp [diskSpec, ratDiskPt, h2coe]; ring
  constructor
  · intro h
    exact ((diskSpec Q).param_zero_iff_projEq m).mp
      (Stage2.projEq_trans h (Stage2.projEq_symm hbase))
  · intro hm
    exact Stage2.projEq_trans (((diskSpec Q).param_zero_iff_projEq m).mpr hm) hbase

/-! ## Section 6: Convergent Pullbacks `omegaPull`, `etaPull` and Integrals `intOmega`, `intEta` -/

/-- Pullback of the holomorphic 1-form `ω_i` (`i ∈ Fin 3`) evaluated at `t = 7 * m` on disk `Q`. -/
noncomputable def omegaPull (Q : Disk11) (i : Fin 3) (m : ℤ_[7]) : ℤ_[7] :=
  evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec Q).omegaPullPS i)

/-- Pullback of the 2nd-kind 1-form `η_j` (`j ∈ Fin 3`) evaluated at `t = 7 * m` on disk `Q`. -/
noncomputable def etaPull (Q : Disk11) (j : Fin 3) (m : ℤ_[7]) : ℤ_[7] :=
  evalPS (7 * m) (dvd_mul_right 7 m) ((diskSpec Q).etaPullPS j)

/-- Tiny 7-adic integral `∫_{Q}^{diskParam Q m} ω_i ∈ ℤ_[7]` (`t = 7 * m`). -/
noncomputable def intOmega (Q : Disk11) (i : Fin 3) (m : ℤ_[7]) : ℤ_[7] :=
  intPS ((diskSpec Q).omegaPullPS i) m

/-- Tiny 7-adic integral `∫_{Q}^{diskParam Q m} η_j ∈ ℤ_[7]` (`t = 7 * m`). -/
noncomputable def intEta (Q : Disk11) (j : Fin 3) (m : ℤ_[7]) : ℤ_[7] :=
  intPS ((diskSpec Q).etaPullPS j) m

/-- Tiny 7-adic integrals parameterized directly by `t ∈ 7 ℤ_[7]`. -/
noncomputable def intOmegaAt (Q : Disk11) (i : Fin 3) (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) : ℤ_[7] :=
  intPSAt ((diskSpec Q).omegaPullPS i) t ht

noncomputable def intEtaAt (Q : Disk11) (j : Fin 3) (t : ℤ_[7]) (ht : (7 : ℤ_[7]) ∣ t) : ℤ_[7] :=
  intPSAt ((diskSpec Q).etaPullPS j) t ht

theorem intOmega_zero (Q : Disk11) (i : Fin 3) : intOmega Q i 0 = 0 :=
  intPS_zero _

theorem intEta_zero (Q : Disk11) (j : Fin 3) : intEta Q j 0 = 0 :=
  intPS_zero _

theorem seven_dvd_intOmega (Q : Disk11) (i : Fin 3) (m : ℤ_[7]) :
    (7 : ℤ_[7]) ∣ intOmega Q i m :=
  seven_dvd_intPS _ m

theorem seven_dvd_intEta (Q : Disk11) (j : Fin 3) (m : ℤ_[7]) :
    (7 : ℤ_[7]) ∣ intEta Q j m :=
  seven_dvd_intPS _ m

/-- `intOmega Q i` is a convergent power series `∑' n, c n * m ^ n` satisfying the exact
  `UltrametricRoots` norm-decay and divisibility hypotheses (`c 0 = 0`, `7 ∣ c n`, `7^2 ∣ c n` for `n ≥ 2`). -/
theorem intOmega_ultrametric_series (Q : Disk11) (i : Fin 3) :
    let c := intPSCoeff ((diskSpec Q).omegaPullPS i)
    (∀ m : ℤ_[7], Summable (fun n : ℕ => c n * m ^ n)) ∧
    (∀ m : ℤ_[7], intOmega Q i m = ∑' n : ℕ, c n * m ^ n) ∧
    c 0 = 0 ∧
    (∀ n : ℕ, (7 : ℤ_[7]) ∣ c n) ∧
    (∀ n : ℕ, 2 ≤ n → (7 : ℤ_[7]) ^ 2 ∣ c n) ∧
    (∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ (7 : ℝ) ^ (-(n - multiplicity 7 n : ℤ))) :=
  ⟨fun m => summable_intPS_term _ m,
   fun _ => rfl,
   rfl,
   fun n => seven_dvd_intPSCoeff _ n,
   fun _ hn => seven_sq_dvd_intPSCoeff_ge_two _ hn,
   fun _ hn => norm_intPSCoeff_le _ hn⟩

/-- `intEta Q j` is a convergent power series `∑' n, c n * m ^ n` satisfying the exact
  `UltrametricRoots` norm-decay and divisibility hypotheses. -/
theorem intEta_ultrametric_series (Q : Disk11) (j : Fin 3) :
    let c := intPSCoeff ((diskSpec Q).etaPullPS j)
    (∀ m : ℤ_[7], Summable (fun n : ℕ => c n * m ^ n)) ∧
    (∀ m : ℤ_[7], intEta Q j m = ∑' n : ℕ, c n * m ^ n) ∧
    c 0 = 0 ∧
    (∀ n : ℕ, (7 : ℤ_[7]) ∣ c n) ∧
    (∀ n : ℕ, 2 ≤ n → (7 : ℤ_[7]) ^ 2 ∣ c n) ∧
    (∀ n : ℕ, 1 ≤ n → ‖c n‖ ≤ (7 : ℝ) ^ (-(n - multiplicity 7 n : ℤ))) :=
  ⟨fun m => summable_intPS_term _ m,
   fun _ => rfl,
   rfl,
   fun n => seven_dvd_intPSCoeff _ n,
   fun _ hn => seven_sq_dvd_intPSCoeff_ge_two _ hn,
   fun _ hn => norm_intPSCoeff_le _ hn⟩

/-! ## Section 7: Exact Mod `7^5` Taylor Expansions Through `O(t^4)` on All 11 Disks -/

/-- Exact truncated implicit series `w(T)` mod `7^5` through `O(T^4)` for all 11 disks. -/
def diskW5 : Disk11 → ModSer5
  | .P0 => ⟨0, 0, 1, 16806, 3⟩
  | .P1 => ⟨0, 0, 16806, 3, 2⟩
  | .P2 => ⟨0, 16806, 16805, 16800, 16774⟩
  | .P3 => ⟨1, 8404, 8404, 13655, 7353⟩
  | .P4 => ⟨1, 2, 1, 0, 2⟩
  | .P5 => ⟨1, 9337, 10490, 9148, 5694⟩
  | .P6 => ⟨3362, 13447, 4427, 1739, 5926⟩
  | .V0 => ⟨4566, 13383, 12419, 12307, 12260⟩
  | .V1 => ⟨12239, 11830, 12790, 7653, 13998⟩
  | .V2 => ⟨11995, 9312, 10536, 11193, 1036⟩
  | .V3 => ⟨14920, 16119, 6454, 1922, 11565⟩

/-- Exact truncated inverse coord derivative `dQ_imp(T)^{-1}` mod `7^5` through `O(T^4)`. -/
def diskInvDQ5 : Disk11 → ModSer5
  | .P0 => ⟨1, 0, 6, 16797, 53⟩
  | .P1 => ⟨1, 0, 16803, 5, 14⟩
  | .P2 => ⟨1, 0, 14, 55, 424⟩
  | .P3 => ⟨8404, 12605, 7352, 4205, 9585⟩
  | .P4 => ⟨16806, 1, 16800, 16806, 16760⟩
  | .P5 => ⟨3735, 13787, 7581, 4453, 10211⟩
  | .P6 => ⟨5, 9989, 1833, 12334, 8596⟩
  | .V0 => ⟨10321, 8592, 8190, 11690, 10135⟩
  | .V1 => ⟨14888, 12417, 1259, 922, 13841⟩
  | .V2 => ⟨2550, 11237, 2409, 4929, 7609⟩
  | .V3 => ⟨16795, 4024, 733, 7445, 11526⟩

/-- Exact truncated inverse `L₁(T)^{-1}` mod `7^5` through `O(T^4)`. -/
def diskInvL1_5 : Disk11 → ModSer5
  | .P0 => ⟨1, 16806, 0, 2, 16801⟩
  | .P1 => ⟨1, 16806, 2, 16801, 9⟩
  | .P2 => ⟨8404, 0, 8404, 12607, 12614⟩
  | .P3 => ⟨8404, 10504, 6828, 9848, 1083⟩
  | .P4 => ⟨11205, 5602, 7470, 13072, 10582⟩
  | .P5 => ⟨1, 7469, 9845, 13763, 14356⟩
  | .P6 => ⟨8404, 13445, 3768, 8977, 10963⟩
  | .V0 => ⟨10687, 10115, 1116, 11252, 14715⟩
  | .V1 => ⟨6120, 2488, 5184, 2393, 12058⟩
  | .V2 => ⟨7603, 2209, 8219, 6825, 6292⟩
  | .V3 => ⟨1636, 16531, 13334, 1127, 8792⟩

def diskX5 (Q : Disk11) : ModSer5 :=
  match Q with
  | .P1 => diskW5 .P1
  | _ => 1

def diskY5 (Q : Disk11) : ModSer5 :=
  match Q with
  | .P0 => ModSer5.lin 0
  | .P1 => 1
  | .P2 => ModSer5.lin 1
  | .P3 => ModSer5.lin 0
  | .P4 => ModSer5.lin 1
  | .P5 => ModSer5.lin 16806
  | .P6 => diskW5 .P6
  | .V0 => ModSer5.lin 0
  | .V1 => ModSer5.lin 0
  | .V2 => ModSer5.lin 3
  | .V3 => ModSer5.lin 6

def diskZ5 (Q : Disk11) : ModSer5 :=
  match Q with
  | .P1 => ModSer5.lin 0
  | .P6 => ModSer5.lin 13446
  | _ => diskW5 Q

def diskSign5 (Q : Disk11) : ZMod (7 ^ 5) :=
  match Q with
  | .P6 => -1
  | _ => 1

def diskOmega5 (Q : Disk11) (i : Fin 3) : ModSer5 :=
  ModSer5.ofConst (diskSign5 Q) *
    (match i with
     | 0 => diskX5 Q
     | 1 => diskY5 Q
     | 2 => diskZ5 Q) * diskInvDQ5 Q

def diskEta5 (Q : Disk11) (j : Fin 3) : ModSer5 :=
  ModSer5.ofConst (diskSign5 Q * 16616) *
    pEtaNum j (diskX5 Q) (diskY5 Q) (diskZ5 Q) * (diskInvL1_5 Q) ^ 3 * diskInvDQ5 Q

theorem toModSer5_implicitPS (Q : Disk11) :
    toModSer5 (diskSpec Q).implicitPS = diskW5 Q := by
  cases Q
  · exact (diskSpec .P0).toModSer5_implicitPS_eq (diskW5 .P0)
      (by simp [diskSpec, DiskSpec.w0, diskW5])
      (by simp only [diskSpec, map_zero]; decide)
  · exact (diskSpec .P1).toModSer5_implicitPS_eq (diskW5 .P1)
      (by simp [diskSpec, DiskSpec.w0, diskW5])
      (by simp only [diskSpec, map_zero]; decide)
  · exact (diskSpec .P2).toModSer5_implicitPS_eq (diskW5 .P2)
      (by simp [diskSpec, DiskSpec.w0, diskW5])
      (by simp only [diskSpec, map_one]; decide)
  · exact (diskSpec .P3).toModSer5_implicitPS_eq (diskW5 .P3)
      (by simp [diskSpec, DiskSpec.w0, diskW5])
      (by simp only [diskSpec, map_zero]; decide)
  · exact (diskSpec .P4).toModSer5_implicitPS_eq (diskW5 .P4)
      (by simp [diskSpec, DiskSpec.w0, diskW5])
      (by simp only [diskSpec, map_one]; decide)
  · exact (diskSpec .P5).toModSer5_implicitPS_eq (diskW5 .P5)
      (by simp [diskSpec, DiskSpec.w0, diskW5])
      (by simp only [diskSpec, map_neg, map_one]; decide)
  · exact (diskSpec .P6).toModSer5_implicitPS_eq (diskW5 .P6)
      (by simp only [diskSpec, DiskSpec.w0, diskW5, map_mul, map_ofNat, toZModPow5_inv5Z7]; decide)
      (by simp only [diskSpec, map_mul, map_ofNat, toZModPow5_inv5Z7]; decide)
  · exact (diskSpec .V0).toModSer5_implicitPS_eq (diskW5 .V0)
      (by simp only [diskSpec, DiskSpec.w0, diskW5, toZModPow5_vacZ_V0])
      (by simp only [diskSpec, map_zero]; decide)
  · exact (diskSpec .V1).toModSer5_implicitPS_eq (diskW5 .V1)
      (by simp only [diskSpec, DiskSpec.w0, diskW5, toZModPow5_vacZ_V1])
      (by simp only [diskSpec, map_zero]; decide)
  · exact (diskSpec .V2).toModSer5_implicitPS_eq (diskW5 .V2)
      (by simp only [diskSpec, DiskSpec.w0, diskW5, toZModPow5_vacZ_V2])
      (by simp only [diskSpec, map_ofNat]; decide)
  · exact (diskSpec .V3).toModSer5_implicitPS_eq (diskW5 .V3)
      (by simp only [diskSpec, DiskSpec.w0, diskW5, toZModPow5_vacZ_V3])
      (by simp only [diskSpec, map_ofNat]; decide)

theorem toModSer5_coords (Q : Disk11) :
    toModSer5 (diskSpec Q).xPS = diskX5 Q ∧
    toModSer5 (diskSpec Q).yPS = diskY5 Q ∧
    toModSer5 (diskSpec Q).zPS = diskZ5 Q := by
  have hw := toModSer5_implicitPS Q
  have hS : ∀ S : DiskSpec,
      match S.chart with
      | .chartXParamY =>
          toModSer5 S.xPS = 1 ∧
          toModSer5 S.yPS = ModSer5.lin (PadicInt.toZModPow 5 S.y0) ∧
          toModSer5 S.zPS = toModSer5 S.implicitPS
      | .chartXParamZ =>
          toModSer5 S.xPS = 1 ∧
          toModSer5 S.yPS = toModSer5 S.implicitPS ∧
          toModSer5 S.zPS = ModSer5.lin (PadicInt.toZModPow 5 S.z0)
      | .chartYParamZ =>
          toModSer5 S.xPS = toModSer5 S.implicitPS ∧
          toModSer5 S.yPS = 1 ∧
          toModSer5 S.zPS = ModSer5.lin (PadicInt.toZModPow 5 S.z0) := by
    intro S
    cases hc : S.chart <;>
      simp [DiskSpec.xPS, DiskSpec.yPS, DiskSpec.zPS, DiskSpec.coordsFromW, hc, toModSer5_C_add_X]
  have hQ := hS (diskSpec Q)
  cases Q <;>
    simp only [diskSpec, diskX5, diskY5, diskZ5] at hQ hw ⊢ <;>
    rcases hQ with ⟨hx, hy, hz⟩ <;>
    rw [hx, hy, hz, hw] <;>
    refine ⟨?_, ?_, ?_⟩ <;>
    simp only [map_zero, map_one, map_neg, map_ofNat, map_mul, toZModPow5_inv5Z7] <;>
    rfl

theorem toModSer5_invDQPS (Q : Disk11) :
    toModSer5 (diskSpec Q).invDQPS = diskInvDQ5 Q := by
  have h1 := congrArg toModSer5 (diskSpec Q).invDQPS_mul
  rw [map_mul, map_one] at h1
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  refine modSer5_eq_of_mul_eq_one h1 ?_
  cases Q <;>
    simp only [diskSpec, DiskSpec.dQImpPS, Stage2.map_qfDz, Stage2.map_qfDy, Stage2.map_qfDx] at hx hy hz ⊢ <;>
    rw [hx, hy, hz] <;>
    decide

theorem toModSer5_invL1PS (Q : Disk11) :
    toModSer5 (diskSpec Q).invL1PS = diskInvL1_5 Q := by
  have h1 := congrArg toModSer5 (diskSpec Q).invL1PS_mul
  rw [map_mul, map_add, map_add, map_one] at h1
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  rw [hx, hy, hz] at h1
  refine modSer5_eq_of_mul_eq_one h1 ?_
  cases Q <;> decide

theorem toModSer5_omegaPullPS (Q : Disk11) (i : Fin 3) :
    toModSer5 ((diskSpec Q).omegaPullPS i) = diskOmega5 Q i := by
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  have hid := toModSer5_invDQPS Q
  have hsign : PadicInt.toZModPow 5 (diskSpec Q).sign = diskSign5 Q := by
    cases Q <;> simp [diskSpec, DiskSpec.sign, diskSign5]
  unfold DiskSpec.omegaPullPS diskOmega5
  rw [map_mul, map_mul, toModSer5_C, hsign, hid]
  fin_cases i
  · rw [hx]
  · rw [hy]
  · rw [hz]

theorem toModSer5_etaPullPS (Q : Disk11) (j : Fin 3) :
    toModSer5 ((diskSpec Q).etaPullPS j) = diskEta5 Q j := by
  rcases toModSer5_coords Q with ⟨hx, hy, hz⟩
  have hid := toModSer5_invDQPS Q
  have hl1 := toModSer5_invL1PS Q
  have hsign : PadicInt.toZModPow 5 (diskSpec Q).sign = diskSign5 Q := by
    cases Q <;> simp [diskSpec, DiskSpec.sign, diskSign5]
  have hmap_pEta : toModSer5 (pEtaNum j (diskSpec Q).xPS (diskSpec Q).yPS (diskSpec Q).zPS) =
      pEtaNum j (diskX5 Q) (diskY5 Q) (diskZ5 Q) := by
    fin_cases j <;>
      simp only [pEtaNum, pEtaNum0, pEtaNum1, pEtaNum2, map_add, map_sub, map_mul, map_pow,
        map_neg, map_ofNat, hx, hy, hz]
  unfold DiskSpec.etaPullPS diskEta5
  rw [map_mul, map_mul, map_mul, map_pow, toModSer5_C, map_mul, hsign,
    DiskSpec.toZModPow5_invEtaDenZ7, hmap_pEta, hl1, hid]

/-- Exact mod `7^5` formula for `intOmega Q i m` on ANY of the 11 disks `Q : Disk11`. -/
theorem toZModPow5_intOmega (Q : Disk11) (i : Fin 3) (m : ℤ_[7]) :
    let om := diskOmega5 Q i
    let mm := PadicInt.toZModPow 5 m
    PadicInt.toZModPow 5 (intOmega Q i m) =
      (7 * om.c0) * mm + (8428 * om.c1) * mm ^ 2 + (11319 * om.c2) * mm ^ 3
        + (4802 * om.c3) * mm ^ 4 := by
  have hom := toModSer5_omegaPullPS Q i
  have h0 : PadicInt.toZModPow 5 (PowerSeries.coeff 0 ((diskSpec Q).omegaPullPS i)) = (diskOmega5 Q i).c0 :=
    congrArg ModSer5.c0 hom
  have h1 : PadicInt.toZModPow 5 (PowerSeries.coeff 1 ((diskSpec Q).omegaPullPS i)) = (diskOmega5 Q i).c1 :=
    congrArg ModSer5.c1 hom
  have h2 : PadicInt.toZModPow 5 (PowerSeries.coeff 2 ((diskSpec Q).omegaPullPS i)) = (diskOmega5 Q i).c2 :=
    congrArg ModSer5.c2 hom
  have h3 : PadicInt.toZModPow 5 (PowerSeries.coeff 3 ((diskSpec Q).omegaPullPS i)) = (diskOmega5 Q i).c3 :=
    congrArg ModSer5.c3 hom
  rw [intOmega, toZModPow5_intPS, h0, h1, h2, h3]

/-- Exact mod `7^3` formula for `intOmega Q i m` on ANY of the 11 disks `Q : Disk11`. -/
theorem toZModPow3_intOmega (Q : Disk11) (i : Fin 3) (m : ℤ_[7]) :
    let cast53 := ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3))
    let om := diskOmega5 Q i
    let mm := PadicInt.toZModPow 3 m
    PadicInt.toZModPow 3 (intOmega Q i m) =
      (7 * cast53 om.c0) * mm + (196 * cast53 om.c1) * mm ^ 2 := by
  have hcomp := fun x : ℤ_[7] => congrArg (fun f : ℤ_[7] →+* ZMod (7 ^ 3) => f x)
    (PadicInt.zmod_cast_comp_toZModPow (p := 7) 3 5 (by omega))
  have hom := toModSer5_omegaPullPS Q i
  have h0 : PadicInt.toZModPow 3 (PowerSeries.coeff 0 ((diskSpec Q).omegaPullPS i)) =
      ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (diskOmega5 Q i).c0 := by
    rw [← hcomp]; exact congrArg (ZMod.castHom _ _) (congrArg ModSer5.c0 hom)
  have h1 : PadicInt.toZModPow 3 (PowerSeries.coeff 1 ((diskSpec Q).omegaPullPS i)) =
      ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (diskOmega5 Q i).c1 := by
    rw [← hcomp]; exact congrArg (ZMod.castHom _ _) (congrArg ModSer5.c1 hom)
  rw [intOmega, toZModPow3_intPS, h0, h1]

/-- Exact mod `7^3` formula for `intEta Q j m` on ANY of the 11 disks `Q : Disk11`. -/
theorem toZModPow3_intEta (Q : Disk11) (j : Fin 3) (m : ℤ_[7]) :
    let cast53 := ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3))
    let et := diskEta5 Q j
    let mm := PadicInt.toZModPow 3 m
    PadicInt.toZModPow 3 (intEta Q j m) =
      (7 * cast53 et.c0) * mm + (196 * cast53 et.c1) * mm ^ 2 := by
  have hcomp := fun x : ℤ_[7] => congrArg (fun f : ℤ_[7] →+* ZMod (7 ^ 3) => f x)
    (PadicInt.zmod_cast_comp_toZModPow (p := 7) 3 5 (by omega))
  have het := toModSer5_etaPullPS Q j
  have h0 : PadicInt.toZModPow 3 (PowerSeries.coeff 0 ((diskSpec Q).etaPullPS j)) =
      ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (diskEta5 Q j).c0 := by
    rw [← hcomp]; exact congrArg (ZMod.castHom _ _) (congrArg ModSer5.c0 het)
  have h1 : PadicInt.toZModPow 3 (PowerSeries.coeff 1 ((diskSpec Q).etaPullPS j)) =
      ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3)) (diskEta5 Q j).c1 := by
    rw [← hcomp]; exact congrArg (ZMod.castHom _ _) (congrArg ModSer5.c1 het)
  rw [intEta, toZModPow3_intPS, h0, h1]

/-- Exact mod `7^5` coefficients `(c1, c2, c3, c4)` of `intOmega Q i m = c1*m + c2*m^2 + c3*m^3 + c4*m^4 (mod 7^5)`
  on all 11 disks `P0..P6, V0..V3`, matching `proto_all11_clean.py`. -/
def intOmegaCoeffs5 (Q : Disk11) (i : Fin 3) :
    ZMod (7 ^ 5) × ZMod (7 ^ 5) × ZMod (7 ^ 5) × ZMod (7 ^ 5) :=
  let om := diskOmega5 Q i
  (7 * om.c0, 8428 * om.c1, 11319 * om.c2, 4802 * om.c3)

theorem intOmegaCoeffs5_P0 :
    intOmegaCoeffs5 .P0 0 = (7, 0, 686, 2401) ∧
    intOmegaCoeffs5 .P0 1 = (0, 8428, 0, 12005) ∧
    intOmegaCoeffs5 .P0 2 = (0, 0, 11319, 12005) := by decide

theorem intOmegaCoeffs5_P1 :
    intOmegaCoeffs5 .P1 0 = (0, 0, 5488, 14406) ∧
    intOmegaCoeffs5 .P1 1 = (7, 0, 5145, 7203) ∧
    intOmegaCoeffs5 .P1 2 = (0, 8428, 0, 14406) := by decide

theorem intOmegaCoeffs5_P2 :
    intOmegaCoeffs5 .P2 0 = (7, 0, 7203, 12005) ∧
    intOmegaCoeffs5 .P2 1 = (7, 8428, 7203, 12005) ∧
    intOmegaCoeffs5 .P2 2 = (0, 8379, 10976, 0) := by decide

theorem intOmegaCoeffs5_P3 :
    intOmegaCoeffs5 .P3 0 = (8407, 14700, 5831, 7203) ∧
    intOmegaCoeffs5 .P3 1 = (0, 4214, 1372, 9604) ∧
    intOmegaCoeffs5 .P3 2 = (8407, 0, 5145, 2401) := by decide

theorem intOmegaCoeffs5_P4 :
    intOmegaCoeffs5 .P4 0 = (16800, 8428, 4802, 12005) ∧
    intOmegaCoeffs5 .P4 1 = (16800, 0, 16121, 12005) ∧
    intOmegaCoeffs5 .P4 2 = (16800, 8379, 16121, 0) := by decide

theorem intOmegaCoeffs5_P5 :
    intOmegaCoeffs5 .P5 0 = (9338, 10045, 9604, 4802) ∧
    intOmegaCoeffs5 .P5 1 = (7469, 5831, 9261, 12005) ∧
    intOmegaCoeffs5 .P5 2 = (9338, 6517, 8575, 12005) := by decide

theorem intOmegaCoeffs5_P6 :
    intOmegaCoeffs5 .P6 0 = (16772, 15778, 8918, 0) ∧
    intOmegaCoeffs5 .P6 1 = (16786, 10976, 11319, 12005) ∧
    intOmegaCoeffs5 .P6 2 = (16793, 4508, 5488, 4802) := by decide

theorem intOmegaCoeffs5_V0 :
    intOmegaCoeffs5 .V0 0 = (5019, 8820, 12005, 0) ∧
    intOmegaCoeffs5 .V0 1 = (0, 9163, 7546, 0) ∧
    intOmegaCoeffs5 .V0 2 = (8813, 7105, 7203, 12005) := by decide

theorem intOmegaCoeffs5_V1 :
    intOmegaCoeffs5 .V1 0 = (3374, 10094, 15092, 7203) ∧
    intOmegaCoeffs5 .V1 1 = (0, 11809, 7889, 12005) ∧
    intOmegaCoeffs5 .V1 2 = (16394, 9702, 9947, 7203) := by decide

theorem intOmegaCoeffs5_V2 :
    intOmegaCoeffs5 .V2 0 = (1043, 14798, 6517, 4802) ∧
    intOmegaCoeffs5 .V2 1 = (3129, 6027, 15778, 2401) ∧
    intOmegaCoeffs5 .V2 2 = (6377, 12985, 343, 4802) := by decide

theorem intOmegaCoeffs5_V3 :
    intOmegaCoeffs5 .V3 0 = (16723, 14553, 10976, 2401) ∧
    intOmegaCoeffs5 .V3 1 = (16303, 2989, 16121, 4802) ∧
    intOmegaCoeffs5 .V3 2 = (7245, 1715, 12348, 14406) := by decide

/-- Exact mod `7^3` coefficients `(c1, c2)` of `intEta Q j m = c1*m + c2*m^2 (mod 7^3)`
  on all 11 disks `P0..P6, V0..V3`. -/
def intEtaCoeffs3 (Q : Disk11) (j : Fin 3) : ZMod (7 ^ 3) × ZMod (7 ^ 3) :=
  let cast53 := ZMod.castHom (show 7 ^ 3 ∣ 7 ^ 5 by decide) (ZMod (7 ^ 3))
  let et := diskEta5 Q j
  (7 * cast53 et.c0, 196 * cast53 et.c1)

theorem intEtaCoeffs3_all11 :
    (intEtaCoeffs3 .P0 0 = (0, 0) ∧ intEtaCoeffs3 .P0 1 = (49, 0) ∧ intEtaCoeffs3 .P0 2 = (0, 147)) ∧
    (intEtaCoeffs3 .P1 0 = (56, 98) ∧ intEtaCoeffs3 .P1 1 = (245, 147) ∧ intEtaCoeffs3 .P1 2 = (266, 245)) ∧
    (intEtaCoeffs3 .P2 0 = (7, 98) ∧ intEtaCoeffs3 .P2 1 = (294, 196) ∧ intEtaCoeffs3 .P2 2 = (70, 0)) ∧
    (intEtaCoeffs3 .P3 0 = (14, 196) ∧ intEtaCoeffs3 .P3 1 = (147, 245) ∧ intEtaCoeffs3 .P3 2 = (105, 98)) ∧
    (intEtaCoeffs3 .P4 0 = (98, 245) ∧ intEtaCoeffs3 .P4 1 = (28, 245) ∧ intEtaCoeffs3 .P4 2 = (294, 245)) ∧
    (intEtaCoeffs3 .P5 0 = (28, 0) ∧ intEtaCoeffs3 .P5 1 = (217, 294) ∧ intEtaCoeffs3 .P5 2 = (294, 98)) ∧
    (intEtaCoeffs3 .P6 0 = (105, 196) ∧ intEtaCoeffs3 .P6 1 = (70, 0) ∧ intEtaCoeffs3 .P6 2 = (329, 147)) ∧
    (intEtaCoeffs3 .V0 0 = (189, 294) ∧ intEtaCoeffs3 .V0 1 = (119, 196) ∧ intEtaCoeffs3 .V0 2 = (168, 0)) ∧
    (intEtaCoeffs3 .V1 0 = (91, 196) ∧ intEtaCoeffs3 .V1 1 = (49, 294) ∧ intEtaCoeffs3 .V1 2 = (315, 147)) ∧
    (intEtaCoeffs3 .V2 0 = (224, 0) ∧ intEtaCoeffs3 .V2 1 = (70, 294) ∧ intEtaCoeffs3 .V2 2 = (182, 294)) ∧
    (intEtaCoeffs3 .V3 0 = (154, 294) ∧ intEtaCoeffs3 .V3 1 = (196, 196) ∧ intEtaCoeffs3 .V3 2 = (105, 98)) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide⟩

end BdmtvSplitCartan13.Stage4
