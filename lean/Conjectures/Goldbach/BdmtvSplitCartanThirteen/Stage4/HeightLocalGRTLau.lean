import Mathlib
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DeRhamBasis
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.Divisors
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage2.FiniteFields
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.DiskSeries
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.PadicIntegrals
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.ThirdKindDiff
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalBaseChange
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalCore
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalShift
import Conjectures.Goldbach.BdmtvSplitCartanThirteen.Stage4.HeightLocalDecomp

-- SPDX-License-Identifier: Apache-2.0

/-!
# Stage 4 Local Height GRT Laurent & Annulus Core

Formal Laurent derivative, composition, residue change-of-variables `laurent_res_comp`,
polynomial fraction decompositions, and Cauchy residue theorem in `Ann7`.
-/

namespace BdmtvSplitCartan13.Stage4

open scoped Classical

/-! ## Section 1: Formal Power-Series / Laurent Derivative, Composition, and Residue Invariance -/

theorem ofPS_coeff_zero {K : Type*} [Field K] (s : PowerSeries K) :
    (HahnSeries.ofPowerSeries ℤ K s).coeff 0 = PowerSeries.coeff 0 s :=
  ofPS_coeff_nat s 0

theorem ps_coeff_mul_eq_sum {K : Type*} [CommRing K] (f g : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (f * g) =
      ∑ i ∈ Finset.range (n + 1), PowerSeries.coeff i f * PowerSeries.coeff (n - i) g := by
  rw [PowerSeries.coeff_mul]
  exact Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b => PowerSeries.coeff a f * PowerSeries.coeff b g) n

/-- Formal derivative on `PowerSeries K` over any commutative ring `K`. -/
noncomputable def psDeriv {K : Type*} [CommRing K] (f : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => ((n + 1 : ℕ) : K) * PowerSeries.coeff (n + 1) f

@[simp] theorem coeff_psDeriv {K : Type*} [CommRing K] (f : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (psDeriv f) = ((n + 1 : ℕ) : K) * PowerSeries.coeff (n + 1) f :=
  PowerSeries.coeff_mk n _

theorem psDeriv_eq_derivPS (f : PowerSeries ℤ_[7]) : psDeriv f = derivPS f := by
  apply PowerSeries.ext; intro n; simp [derivPS]

theorem psDeriv_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (f : PowerSeries R) :
    psDeriv (PowerSeries.map φ f) = PowerSeries.map φ (psDeriv f) := by
  apply PowerSeries.ext; intro n; simp

theorem psDeriv_zero {K : Type*} [CommRing K] : psDeriv (0 : PowerSeries K) = 0 := by
  apply PowerSeries.ext; intro n; simp

theorem psDeriv_C {K : Type*} [CommRing K] (c : K) : psDeriv (PowerSeries.C c) = 0 := by
  apply PowerSeries.ext; intro n; simp

theorem psDeriv_one {K : Type*} [CommRing K] : psDeriv (1 : PowerSeries K) = 0 := by
  rw [← map_one PowerSeries.C]; exact psDeriv_C 1

theorem psDeriv_X {K : Type*} [CommRing K] : psDeriv (PowerSeries.X : PowerSeries K) = 1 := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [PowerSeries.coeff_X, PowerSeries.coeff_one]
  | succ k => simp [PowerSeries.coeff_X, PowerSeries.coeff_one]

theorem psDeriv_add {K : Type*} [CommRing K] (f g : PowerSeries K) :
    psDeriv (f + g) = psDeriv f + psDeriv g := by
  apply PowerSeries.ext; intro n; simp [mul_add]

theorem psDeriv_neg {K : Type*} [CommRing K] (f : PowerSeries K) :
    psDeriv (-f) = -psDeriv f := by
  apply PowerSeries.ext; intro n; simp

theorem psDeriv_sub {K : Type*} [CommRing K] (f g : PowerSeries K) :
    psDeriv (f - g) = psDeriv f - psDeriv g := by
  apply PowerSeries.ext; intro n; simp [mul_sub]

theorem psDeriv_mul {K : Type*} [CommRing K] (f g : PowerSeries K) :
    psDeriv (f * g) = psDeriv f * g + f * psDeriv g := by
  apply PowerSeries.ext; intro n
  simp only [coeff_psDeriv, map_add, ps_coeff_mul_eq_sum]
  rw [Finset.mul_sum]
  have hsplit : (∑ i ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : K) * (PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g)) =
      (∑ i ∈ Finset.range (n + 2),
        ((i : ℕ) : K) * PowerSeries.coeff i f * PowerSeries.coeff (n + 1 - i) g) +
      (∑ i ∈ Finset.range (n + 2),
        PowerSeries.coeff i f * (((n + 1 - i : ℕ) : K) * PowerSeries.coeff (n + 1 - i) g)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcast : ((n + 1 : ℕ) : K) = ((i : ℕ) : K) + ((n + 1 - i : ℕ) : K) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le hi_le]
    rw [hcast]; ring
  rw [hsplit]
  congr 1
  · rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero, Nat.succ_sub_succ_eq_sub]
  · rw [Finset.sum_range_succ]
    simp only [Nat.sub_self, Nat.cast_zero, zero_mul, mul_zero, add_zero]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    rw [show n + 1 - i = (n - i) + 1 by omega]

theorem psDeriv_pow {K : Type*} [CommRing K] (f : PowerSeries K) (k : ℕ) :
    psDeriv (f ^ k) = PowerSeries.C (k : K) * f ^ (k - 1) * psDeriv f := by
  induction k with
  | zero => simp [psDeriv_one]
  | succ m ih =>
    rw [pow_succ, psDeriv_mul, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, map_add, map_one]
      rw [pow_succ]; ring

/-- Formal derivative `(laurentDeriv f).coeff n = (n + 1) * f.coeff (n + 1)` on `LaurentSeries K`. -/
noncomputable def laurentDeriv {K : Type*} [CommRing K] (f : LaurentSeries K) : LaurentSeries K where
  coeff n := ((n + 1 : ℤ) : K) * f.coeff (n + 1)
  isPWO_support' := by
    have hsub : Function.support (fun n : ℤ => ((n + 1 : ℤ) : K) * f.coeff (n + 1)) ⊆
        (fun m : ℤ => m - 1) '' f.support := by
      intro n hn
      simp only [Function.mem_support, ne_eq] at hn
      have hf : f.coeff (n + 1) ≠ 0 := fun h0 => hn (by rw [h0, mul_zero])
      exact ⟨n + 1, hf, by ring⟩
    exact (f.isPWO_support.image_of_monotone (fun _ _ h => sub_le_sub_right h 1)).mono hsub

@[simp] theorem laurentDeriv_coeff {K : Type*} [CommRing K] (f : LaurentSeries K) (n : ℤ) :
    (laurentDeriv f).coeff n = ((n + 1 : ℤ) : K) * f.coeff (n + 1) := rfl

theorem laurentDeriv_coeff_neg_one {K : Type*} [CommRing K] (f : LaurentSeries K) :
    (laurentDeriv f).coeff (-1) = 0 := by simp [laurentDeriv]

theorem laurentDeriv_zero {K : Type*} [CommRing K] : laurentDeriv (0 : LaurentSeries K) = 0 := by
  ext n; simp

theorem laurentDeriv_C {K : Type*} [CommRing K] (c : K) :
    laurentDeriv (HahnSeries.C (Γ := ℤ) c) = 0 := by
  ext n; simp only [laurentDeriv_coeff, HahnSeries.C_apply, HahnSeries.coeff_single, HahnSeries.coeff_zero]
  split_ifs with h
  · have : n = -1 := by omega
    subst this; simp
  · simp

theorem laurentDeriv_one {K : Type*} [CommRing K] : laurentDeriv (1 : LaurentSeries K) = 0 := by
  rw [← HahnSeries.C_one]; exact laurentDeriv_C 1

theorem laurentDeriv_add {K : Type*} [CommRing K] (f g : LaurentSeries K) :
    laurentDeriv (f + g) = laurentDeriv f + laurentDeriv g := by
  ext n; simp [mul_add]

theorem laurentDeriv_neg {K : Type*} [CommRing K] (f : LaurentSeries K) :
    laurentDeriv (-f) = -laurentDeriv f := by
  ext n; simp

theorem laurentDeriv_sub {K : Type*} [CommRing K] (f g : LaurentSeries K) :
    laurentDeriv (f - g) = laurentDeriv f - laurentDeriv g := by
  ext n; simp [mul_sub]

theorem laurentDeriv_single_mul {K : Type*} [CommRing K] (m : ℤ) (c : K) (f : LaurentSeries K) :
    laurentDeriv (HahnSeries.single m c * f) =
      HahnSeries.single (m - 1) ((m : K) * c) * f + HahnSeries.single m c * laurentDeriv f := by
  ext n
  simp only [laurentDeriv_coeff, HahnSeries.coeff_add, HahnSeries.coeff_single_mul]
  have h1 : n - (m - 1) = n + 1 - m := by ring
  have h2 : n - m + 1 = n + 1 - m := by ring
  rw [h1, h2]
  have hcast : ((n + 1 : ℤ) : K) = (m : K) + ((n + 1 - m : ℤ) : K) := by
    rw [← Int.cast_add]; congr 1; ring
  rw [hcast]; ring

theorem laurentDeriv_ofPS {K : Type*} [Field K] (f : PowerSeries K) :
    laurentDeriv (HahnSeries.ofPowerSeries ℤ K f) =
      HahnSeries.ofPowerSeries ℤ K (psDeriv f) := by
  ext n
  cases n with
  | ofNat k =>
    simp only [laurentDeriv_coeff, Int.ofNat_eq_natCast, show (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) by omega,
      ofPS_coeff_nat, coeff_psDeriv, Int.cast_natCast]
  | negSucc k =>
    cases k with
    | zero =>
      change (laurentDeriv (HahnSeries.ofPowerSeries ℤ K f)).coeff (-1) =
        (HahnSeries.ofPowerSeries ℤ K (psDeriv f)).coeff (-1)
      rw [laurentDeriv_coeff_neg_one, ofPS_coeff_neg _ (by omega)]
    | succ r =>
      rw [laurentDeriv_coeff, ofPS_coeff_neg _ (by omega), ofPS_coeff_neg _ (by omega), mul_zero]

/-- Extract the nonnegative-index `PowerSeries K` from a `LaurentSeries K`. -/
noncomputable def laurentToPS {K : Type*} [CommRing K] (f : LaurentSeries K) : PowerSeries K :=
  PowerSeries.mk fun n => f.coeff (n : ℤ)

theorem ofPS_laurentToPS_of_nonneg {K : Type*} [Field K] (f : LaurentSeries K)
    (hf : ∀ n : ℤ, n < 0 → f.coeff n = 0) :
    HahnSeries.ofPowerSeries ℤ K (laurentToPS f) = f := by
  ext n
  cases n with
  | ofNat k => simp [laurentToPS]
  | negSucc k => rw [ofPS_coeff_neg _ (by omega), hf _ (by omega)]

theorem exists_single_mul_ofPS {K : Type*} [Field K] (f : LaurentSeries K) :
    ∃ (m : ℕ) (F : PowerSeries K),
      f = HahnSeries.single (-(m : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K F := by
  by_cases h0 : f = 0
  · subst h0; exact ⟨0, 0, by simp⟩
  · let m : ℕ := (-f.order).toNat
    let g : LaurentSeries K := HahnSeries.single (m : ℤ) 1 * f
    have hg : ∀ n : ℤ, n < 0 → g.coeff n = 0 := fun n hn => by
      simp only [g, HahnSeries.coeff_single_mul, one_mul]
      apply HahnSeries.coeff_eq_zero_of_lt_order
      have hm : -f.order ≤ (m : ℤ) := Int.self_le_toNat (-f.order)
      omega
    refine ⟨m, laurentToPS g, ?_⟩
    rw [ofPS_laurentToPS_of_nonneg g hg, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel,
      mul_one, HahnSeries.single_zero_one, one_mul]

theorem laurentDeriv_mul {K : Type*} [Field K] (f g : LaurentSeries K) :
    laurentDeriv (f * g) = laurentDeriv f * g + f * laurentDeriv g := by
  obtain ⟨mf, F, rfl⟩ := exists_single_mul_ofPS f
  obtain ⟨mg, G, rfl⟩ := exists_single_mul_ofPS g
  have hprod : (HahnSeries.single (-(mf : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K F) *
      (HahnSeries.single (-(mg : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K G) =
      HahnSeries.single (-((mf : ℤ) + (mg : ℤ))) (1 : K) *
        HahnSeries.ofPowerSeries ℤ K (F * G) := by
    rw [map_mul (HahnSeries.ofPowerSeries ℤ K)]
    have hsm : HahnSeries.single (-(mf : ℤ)) (1 : K) * HahnSeries.single (-(mg : ℤ)) (1 : K) =
        HahnSeries.single (-((mf : ℤ) + (mg : ℤ))) (1 : K) := by
      rw [HahnSeries.single_mul_single, mul_one]; congr 1; ring
    calc (HahnSeries.single (-(mf : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K F) *
          (HahnSeries.single (-(mg : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K G)
        = (HahnSeries.single (-(mf : ℤ)) (1 : K) * HahnSeries.single (-(mg : ℤ)) (1 : K)) *
          (HahnSeries.ofPowerSeries ℤ K F * HahnSeries.ofPowerSeries ℤ K G) := by ring
      _ = _ := by rw [hsm]
  rw [hprod, laurentDeriv_single_mul, laurentDeriv_single_mul, laurentDeriv_single_mul,
    laurentDeriv_ofPS, laurentDeriv_ofPS, laurentDeriv_ofPS, psDeriv_mul,
    map_add (HahnSeries.ofPowerSeries ℤ K), map_mul (HahnSeries.ofPowerSeries ℤ K),
    map_mul (HahnSeries.ofPowerSeries ℤ K), map_mul (HahnSeries.ofPowerSeries ℤ K)]
  have hs1 : HahnSeries.single (-((mf : ℤ) + (mg : ℤ)) - 1) (((-((mf : ℤ) + (mg : ℤ)) : ℤ) : K) * 1) =
      HahnSeries.single (-(mf : ℤ) - 1) (((-(mf : ℤ) : ℤ) : K) * 1) * HahnSeries.single (-(mg : ℤ)) 1 +
      HahnSeries.single (-(mf : ℤ)) 1 * HahnSeries.single (-(mg : ℤ) - 1) (((-(mg : ℤ) : ℤ) : K) * 1) := by
    rw [HahnSeries.single_mul_single, HahnSeries.single_mul_single,
      show -(mf : ℤ) - 1 + -(mg : ℤ) = -((mf : ℤ) + (mg : ℤ)) - 1 by ring,
      show -(mf : ℤ) + (-(mg : ℤ) - 1) = -((mf : ℤ) + (mg : ℤ)) - 1 by ring,
      ← HahnSeries.single_add]
    congr 1; push_cast; ring
  have hs2 : HahnSeries.single (-((mf : ℤ) + (mg : ℤ))) (1 : K) =
      HahnSeries.single (-(mf : ℤ)) 1 * HahnSeries.single (-(mg : ℤ)) 1 := by
    rw [HahnSeries.single_mul_single, mul_one]; congr 1; ring
  rw [hs1, hs2]; ring

theorem laurentDeriv_pow {K : Type*} [Field K] (f : LaurentSeries K) (k : ℕ) :
    laurentDeriv (f ^ k) = HahnSeries.C (k : K) * f ^ (k - 1) * laurentDeriv f := by
  induction k with
  | zero => simp [laurentDeriv_one]
  | succ m ih =>
    rw [pow_succ, laurentDeriv_mul, ih]
    cases m with
    | zero => simp
    | succ m' =>
      simp only [Nat.succ_sub_one, Nat.cast_succ, map_add, map_one]
      rw [pow_succ]; ring

theorem laurentDeriv_inv {K : Type*} [Field K] {f : LaurentSeries K} (hf : f ≠ 0) :
    laurentDeriv (f⁻¹) = -laurentDeriv f / (f ^ 2) := by
  have h1 : laurentDeriv (f * f⁻¹) = 0 := by rw [mul_inv_cancel₀ hf, laurentDeriv_one]
  rw [laurentDeriv_mul] at h1
  have h2 : f * laurentDeriv f⁻¹ = -(laurentDeriv f * f⁻¹) := eq_neg_of_add_eq_zero_right h1
  have h3 := congrArg (· * f⁻¹) h2
  have hf2 : f ^ 2 ≠ 0 := pow_ne_zero 2 hf
  field_simp [hf, hf2] at h3 ⊢
  linear_combination h3

theorem laurentDeriv_div {K : Type*} [Field K] (f : LaurentSeries K) {g : LaurentSeries K} (hg : g ≠ 0) :
    laurentDeriv (f / g) = (laurentDeriv f * g - f * laurentDeriv g) / (g ^ 2) := by
  rw [div_eq_mul_inv, laurentDeriv_mul, laurentDeriv_inv hg]
  field_simp [hg]; ring

/-- Formal power-series composition `(psComp f φ)(T) = f(φ(T))` (valid whenever `coeff 0 φ = 0`). -/
noncomputable def psComp {K : Type*} [CommRing K] (f φ : PowerSeries K) : PowerSeries K :=
  PowerSeries.mk fun n =>
    ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (φ ^ k)

theorem coeff_pow_eq_zero_of_lt {K : Type*} [CommRing K] {φ : PowerSeries K}
    (hφ : PowerSeries.coeff 0 φ = 0) :
    ∀ k n : ℕ, n < k → PowerSeries.coeff n (φ ^ k) = 0 := by
  intro k
  induction k with
  | zero => intro n hn; omega
  | succ k ih =>
    intro n hn
    rw [pow_succ, ps_coeff_mul_eq_sum]
    refine Finset.sum_eq_zero fun i hi => ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    by_cases hlast : i = n
    · subst hlast; simp [hφ]
    · rw [ih i (by omega), zero_mul]

theorem coeff_psComp {K : Type*} [CommRing K] (f φ : PowerSeries K) (n : ℕ) :
    PowerSeries.coeff n (psComp f φ) =
      ∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k f * PowerSeries.coeff n (φ ^ k) :=
  PowerSeries.coeff_mk n _

theorem coeff_psComp_eq_sum_of_ge {K : Type*} [CommRing K] {φ : PowerSeries K}
    (hφ : PowerSeries.coeff 0 φ = 0) (f : PowerSeries K) {n M : ℕ} (hM : n ≤ M) :
    PowerSeries.coeff n (psComp f φ) =
      ∑ k ∈ Finset.range (M + 1), PowerSeries.coeff k f * PowerSeries.coeff n (φ ^ k) := by
  rw [coeff_psComp]
  refine Finset.sum_subset (Finset.range_mono (show n + 1 ≤ M + 1 by omega)) fun k _ hk => ?_
  have hlt : n < k := by simp only [Finset.mem_range, not_lt] at hk; omega
  rw [coeff_pow_eq_zero_of_lt hφ k n hlt, mul_zero]

theorem psComp_C {K : Type*} [CommRing K] (c : K) (φ : PowerSeries K) :
    psComp (PowerSeries.C c) φ = PowerSeries.C c := by
  apply PowerSeries.ext; intro n
  rw [coeff_psComp, Finset.sum_eq_single 0]
  · simp [PowerSeries.coeff_C, PowerSeries.coeff_one]
  · intro k _ hk; simp [PowerSeries.coeff_C, hk]
  · simp

theorem psComp_X {K : Type*} [CommRing K] {φ : PowerSeries K} (hφ : PowerSeries.coeff 0 φ = 0) :
    psComp PowerSeries.X φ = φ := by
  apply PowerSeries.ext; intro n
  cases n with
  | zero => simp [coeff_psComp, PowerSeries.coeff_X, hφ]
  | succ m =>
    rw [coeff_psComp, Finset.sum_eq_single 1]
    · simp [PowerSeries.coeff_X]
    · intro k _ hk; simp [PowerSeries.coeff_X, hk]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

theorem psComp_add {K : Type*} [CommRing K] (f g φ : PowerSeries K) :
    psComp (f + g) φ = psComp f φ + psComp g φ := by
  apply PowerSeries.ext; intro n
  simp only [coeff_psComp, map_add, add_mul, Finset.sum_add_distrib]

theorem psComp_mul {K : Type*} [CommRing K] {φ : PowerSeries K} (hφ : PowerSeries.coeff 0 φ = 0)
    (f g : PowerSeries K) :
    psComp (f * g) φ = psComp f φ * psComp g φ := by
  apply PowerSeries.ext; intro n
  rw [ps_coeff_mul_eq_sum]
  have hL : (∑ i ∈ Finset.range (n + 1),
      PowerSeries.coeff i (psComp f φ) * PowerSeries.coeff (n - i) (psComp g φ)) =
      ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
        (PowerSeries.coeff a f * PowerSeries.coeff b g) *
          (∑ i ∈ Finset.range (n + 1),
            PowerSeries.coeff i (φ ^ a) * PowerSeries.coeff (n - i) (φ ^ b)) := by
    have h1 : ∀ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (psComp f φ) * PowerSeries.coeff (n - i) (psComp g φ) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1),
          (PowerSeries.coeff a f * PowerSeries.coeff b g) *
            (PowerSeries.coeff i (φ ^ a) * PowerSeries.coeff (n - i) (φ ^ b)) := fun i hi => by
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [coeff_psComp_eq_sum_of_ge hφ f hi_le, coeff_psComp_eq_sum_of_ge hφ g (Nat.sub_le n i),
        Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => by rw [← Finset.mul_sum]
  rw [hL]
  have hpow : ∀ a b : ℕ,
      (∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (φ ^ a) * PowerSeries.coeff (n - i) (φ ^ b)) =
      PowerSeries.coeff n (φ ^ (a + b)) := fun a b => by
    rw [pow_add, ps_coeff_mul_eq_sum]
  simp_rw [hpow]
  rw [coeff_psComp]
  have hR : (∑ k ∈ Finset.range (n + 1), PowerSeries.coeff k (f * g) * PowerSeries.coeff n (φ ^ k)) =
      ∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1),
        (PowerSeries.coeff a f * PowerSeries.coeff (k - a) g) * PowerSeries.coeff n (φ ^ k) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [ps_coeff_mul_eq_sum, Finset.sum_mul]
  rw [hR]
  symm
  trans (∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a),
      (PowerSeries.coeff a f * PowerSeries.coeff b g) * PowerSeries.coeff n (φ ^ (a + b)))
  · refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    symm
    refine Finset.sum_subset (Finset.range_mono (show n + 1 - a ≤ n + 1 by omega)) fun b _ hb => ?_
    have hlt : n < a + b := by simp only [Finset.mem_range, not_lt] at hb; omega
    rw [coeff_pow_eq_zero_of_lt hφ (a + b) n hlt, mul_zero]
  · symm
    have hswap : ∀ (F : ℕ → ℕ → K),
        (∑ k ∈ Finset.range (n + 1), ∑ a ∈ Finset.range (k + 1), F a (k - a)) =
        ∑ a ∈ Finset.range (n + 1), ∑ b ∈ Finset.range (n + 1 - a), F a b := fun F => by
      clear * -
      induction n with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ (fun k => ∑ a ∈ Finset.range (k + 1), F a (k - a)), ih,
          Finset.sum_range_succ (fun a => ∑ b ∈ Finset.range (m + 1 + 1 - a), F a b)]
        have hstep : (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 + 1 - a), F a b) =
            (∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1 - a), F a b) +
            ∑ a ∈ Finset.range (m + 1), F a (m + 1 - a) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a ha => ?_
          have ha_le : a ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
          rw [show m + 1 + 1 - a = (m + 1 - a) + 1 by omega, Finset.sum_range_succ]
        rw [hstep, Finset.sum_range_succ (fun a => F a (m + 1 - a)), Nat.sub_self]
        simp only [show m + 1 + 1 - (m + 1) = 1 by omega, Finset.sum_range_one]
        ring
    have h1 := hswap (fun a b => (PowerSeries.coeff a f * PowerSeries.coeff b g) *
      PowerSeries.coeff n (φ ^ (a + b)))
    convert h1 using 2 with k hk
    refine Finset.sum_congr rfl fun a ha => ?_
    have ha_le : a ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    rw [Nat.add_sub_of_le ha_le]

theorem psComp_pow {K : Type*} [CommRing K] {φ : PowerSeries K} (hφ : PowerSeries.coeff 0 φ = 0)
    (f : PowerSeries K) (k : ℕ) :
    psComp (f ^ k) φ = (psComp f φ) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, ← map_one PowerSeries.C, psComp_C, map_one]
  | succ m ih => rw [pow_succ, pow_succ, psComp_mul hφ, ih]

theorem psDeriv_psComp {K : Type*} [CommRing K] {φ : PowerSeries K} (hφ : PowerSeries.coeff 0 φ = 0)
    (f : PowerSeries K) :
    psDeriv (psComp f φ) = psComp (psDeriv f) φ * psDeriv φ := by
  apply PowerSeries.ext; intro n
  rw [coeff_psDeriv, coeff_psComp, Finset.mul_sum]
  have h1 : ∀ k ∈ Finset.range (n + 2),
      ((n + 1 : ℕ) : K) * (PowerSeries.coeff k f * PowerSeries.coeff (n + 1) (φ ^ k)) =
      PowerSeries.coeff k f * PowerSeries.coeff n (psDeriv (φ ^ k)) := fun k _ => by
    rw [coeff_psDeriv]; ring
  rw [Finset.sum_congr rfl h1, Finset.sum_range_succ']
  simp only [pow_zero, psDeriv_one, map_zero, mul_zero, add_zero]
  have h2 : ∀ k ∈ Finset.range (n + 1),
      PowerSeries.coeff (k + 1) f * PowerSeries.coeff n (psDeriv (φ ^ (k + 1))) =
      (((k + 1 : ℕ) : K) * PowerSeries.coeff (k + 1) f) *
        PowerSeries.coeff n (φ ^ k * psDeriv φ) := fun k _ => by
    rw [psDeriv_pow, Nat.add_sub_cancel, mul_assoc, PowerSeries.coeff_C_mul]; ring
  rw [Finset.sum_congr rfl h2, ps_coeff_mul_eq_sum]
  simp_rw [ps_coeff_mul_eq_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [coeff_psComp_eq_sum_of_ge hφ (psDeriv f) hi_le, Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [coeff_psDeriv]; ring

/-- Composition ring homomorphism `laurentComp φ : LaurentSeries K →+* LaurentSeries K`
for any nonzero `φ ∈ PowerSeries K` with `coeff 0 φ = 0`. -/
noncomputable def laurentCompFun {K : Type*} [Field K] (φ : PowerSeries K) (f : LaurentSeries K) :
    LaurentSeries K :=
  let m : ℕ := (-f.order).toNat
  let F : PowerSeries K := laurentToPS (HahnSeries.single (m : ℤ) 1 * f)
  (HahnSeries.ofPowerSeries ℤ K φ)⁻¹ ^ m * HahnSeries.ofPowerSeries ℤ K (psComp F φ)

theorem laurentCompFun_eq_of_decomp {K : Type*} [Field K] {φ : PowerSeries K}
    (hφ0 : PowerSeries.coeff 0 φ = 0) (hφ_ne : φ ≠ 0)
    (f : LaurentSeries K) (m : ℕ) (F : PowerSeries K)
    (hf : f = HahnSeries.single (-(m : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K F) :
    laurentCompFun φ f =
      (HahnSeries.ofPowerSeries ℤ K φ)⁻¹ ^ m * HahnSeries.ofPowerSeries ℤ K (psComp F φ) := by
  have hφL : HahnSeries.ofPowerSeries ℤ K φ ≠ 0 :=
    fun h0 => hφ_ne (ofPS_injective (by rwa [map_zero]))
  let m0 : ℕ := (-f.order).toNat
  let F0 : PowerSeries K := laurentToPS (HahnSeries.single (m0 : ℤ) 1 * f)
  have hf0 : f = HahnSeries.single (-(m0 : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K F0 := by
    by_cases hz : f = 0
    · subst hz
      have hF0 : F0 = 0 := by apply PowerSeries.ext; intro n; simp [F0, laurentToPS]
      rw [hF0, map_zero, mul_zero]
    · have hg : ∀ n : ℤ, n < 0 → (HahnSeries.single (m0 : ℤ) 1 * f).coeff n = 0 := fun n hn => by
        simp only [HahnSeries.coeff_single_mul, one_mul]
        apply HahnSeries.coeff_eq_zero_of_lt_order
        have hm : -f.order ≤ (m0 : ℤ) := Int.self_le_toNat (-f.order)
        omega
      rw [ofPS_laurentToPS_of_nonneg _ hg, ← mul_assoc, HahnSeries.single_mul_single, neg_add_cancel,
        mul_one, HahnSeries.single_zero_one, one_mul]
  have hXeq : PowerSeries.X ^ m * F0 = PowerSeries.X ^ m0 * F := by
    apply ofPS_injective
    have hL : HahnSeries.single ((m0 : ℤ) + (m : ℤ)) (1 : K) * (HahnSeries.single (-(m0 : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K F0) =
        HahnSeries.single ((m0 : ℤ) + (m : ℤ)) (1 : K) * (HahnSeries.single (-(m : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K F) := by
      rw [← hf0, ← hf]
    have hs1 : HahnSeries.single ((m0 : ℤ) + (m : ℤ)) (1 : K) * HahnSeries.single (-(m0 : ℤ)) 1 =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ m) := by
      rw [HahnSeries.single_mul_single, mul_one, add_neg_cancel_comm, map_pow,
        HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]; simp
    have hs2 : HahnSeries.single ((m0 : ℤ) + (m : ℤ)) (1 : K) * HahnSeries.single (-(m : ℤ)) 1 =
        HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ m0) := by
      rw [HahnSeries.single_mul_single, mul_one, add_neg_cancel_right, map_pow,
        HahnSeries.ofPowerSeries_X, HahnSeries.single_pow]; simp
    rw [← mul_assoc, ← mul_assoc, hs1, hs2, ← map_mul, ← map_mul] at hL
    exact hL
  have hcomp := congrArg (fun g => HahnSeries.ofPowerSeries ℤ K (psComp g φ)) hXeq
  rw [psComp_mul hφ0, psComp_mul hφ0, psComp_pow hφ0, psComp_pow hφ0, psComp_X hφ0,
    map_mul, map_mul, map_pow, map_pow] at hcomp
  change (HahnSeries.ofPowerSeries ℤ K φ)⁻¹ ^ m0 * HahnSeries.ofPowerSeries ℤ K (psComp F0 φ) = _
  have hm0 : HahnSeries.ofPowerSeries ℤ K φ ^ m0 ≠ 0 := pow_ne_zero m0 hφL
  have hm1 : HahnSeries.ofPowerSeries ℤ K φ ^ m ≠ 0 := pow_ne_zero m hφL
  rw [inv_pow, inv_pow]
  field_simp [hm0, hm1]
  linear_combination hcomp

/-- Ring homomorphism `laurentComp φ : LaurentSeries K →+* LaurentSeries K`. -/
noncomputable def laurentComp {K : Type*} [Field K]
    (φ : PowerSeries K) (hφ0 : PowerSeries.coeff 0 φ = 0) (hφ_ne : φ ≠ 0) :
    LaurentSeries K →+* LaurentSeries K where
  toFun := laurentCompFun φ
  map_one' := by
    rw [laurentCompFun_eq_of_decomp hφ0 hφ_ne 1 0 1 (by simp [HahnSeries.single_zero_one])]
    rw [pow_zero, one_mul, ← map_one PowerSeries.C, psComp_C, map_one, map_one]
  map_zero' := by
    rw [laurentCompFun_eq_of_decomp hφ0 hφ_ne 0 0 0 (by simp)]
    rw [pow_zero, one_mul, ← map_zero PowerSeries.C, psComp_C, map_zero, map_zero]
  map_add' f g := by
    obtain ⟨mf, F, rfl⟩ := exists_single_mul_ofPS f
    obtain ⟨mg, G, rfl⟩ := exists_single_mul_ofPS g
    have hsum : HahnSeries.single (-(mf : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K F +
        HahnSeries.single (-(mg : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K G =
        HahnSeries.single (-((mf + mg : ℕ) : ℤ)) 1 *
          HahnSeries.ofPowerSeries ℤ K (PowerSeries.X ^ mg * F + PowerSeries.X ^ mf * G) := by
      rw [map_add, map_mul, map_mul, map_pow, map_pow, HahnSeries.ofPowerSeries_X,
        HahnSeries.single_pow, HahnSeries.single_pow, mul_add, ← mul_assoc, ← mul_assoc,
        HahnSeries.single_mul_single, HahnSeries.single_mul_single]
      simp [Nat.cast_add]
    rw [hsum, laurentCompFun_eq_of_decomp hφ0 hφ_ne _ (mf + mg) _ rfl,
      laurentCompFun_eq_of_decomp hφ0 hφ_ne _ mf F rfl,
      laurentCompFun_eq_of_decomp hφ0 hφ_ne _ mg G rfl,
      psComp_add, psComp_mul hφ0, psComp_mul hφ0, psComp_pow hφ0, psComp_pow hφ0, psComp_X hφ0,
      map_add, map_mul, map_mul, map_pow, map_pow]
    have hφL : HahnSeries.ofPowerSeries ℤ K φ ≠ 0 :=
      fun h0 => hφ_ne (ofPS_injective (by rwa [map_zero]))
    rw [pow_add, inv_pow, inv_pow]
    field_simp [pow_ne_zero mf hφL, pow_ne_zero mg hφL]
  map_mul' f g := by
    obtain ⟨mf, F, rfl⟩ := exists_single_mul_ofPS f
    obtain ⟨mg, G, rfl⟩ := exists_single_mul_ofPS g
    have hprod : (HahnSeries.single (-(mf : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K F) *
        (HahnSeries.single (-(mg : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K G) =
        HahnSeries.single (-((mf + mg : ℕ) : ℤ)) 1 * HahnSeries.ofPowerSeries ℤ K (F * G) := by
      rw [map_mul]
      calc (HahnSeries.single (-(mf : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K F) *
            (HahnSeries.single (-(mg : ℤ)) (1 : K) * HahnSeries.ofPowerSeries ℤ K G)
          = (HahnSeries.single (-(mf : ℤ)) (1 : K) * HahnSeries.single (-(mg : ℤ)) (1 : K)) *
            (HahnSeries.ofPowerSeries ℤ K F * HahnSeries.ofPowerSeries ℤ K G) := by ring
        _ = _ := by rw [HahnSeries.single_mul_single, mul_one]; congr 2; push_cast; ring
    rw [hprod, laurentCompFun_eq_of_decomp hφ0 hφ_ne _ (mf + mg) _ rfl,
      laurentCompFun_eq_of_decomp hφ0 hφ_ne _ mf F rfl,
      laurentCompFun_eq_of_decomp hφ0 hφ_ne _ mg G rfl,
      psComp_mul hφ0, map_mul, pow_add]; ring

theorem laurentComp_ofPS {K : Type*} [Field K] {φ : PowerSeries K}
    (hφ0 : PowerSeries.coeff 0 φ = 0) (hφ_ne : φ ≠ 0) (F : PowerSeries K) :
    laurentComp φ hφ0 hφ_ne (HahnSeries.ofPowerSeries ℤ K F) =
      HahnSeries.ofPowerSeries ℤ K (psComp F φ) := by
  change laurentCompFun φ (HahnSeries.ofPowerSeries ℤ K F) = _
  rw [laurentCompFun_eq_of_decomp hφ0 hφ_ne _ 0 F (by simp [HahnSeries.single_zero_one])]
  simp

theorem laurentComp_C {K : Type*} [Field K] {φ : PowerSeries K}
    (hφ0 : PowerSeries.coeff 0 φ = 0) (hφ_ne : φ ≠ 0) (c : K) :
    laurentComp φ hφ0 hφ_ne (HahnSeries.C (Γ := ℤ) c) = HahnSeries.C (Γ := ℤ) c := by
  rw [← ofPS_C, laurentComp_ofPS, psComp_C, ofPS_C]

theorem laurentComp_single_one {K : Type*} [Field K] {φ : PowerSeries K}
    (hφ0 : PowerSeries.coeff 0 φ = 0) (hφ_ne : φ ≠ 0) :
    laurentComp φ hφ0 hφ_ne (HahnSeries.single (1 : ℤ) 1) = HahnSeries.ofPowerSeries ℤ K φ := by
  rw [← HahnSeries.ofPowerSeries_X, laurentComp_ofPS, psComp_X hφ0]

theorem laurentComp_single_neg_one {K : Type*} [Field K] {φ : PowerSeries K}
    (hφ0 : PowerSeries.coeff 0 φ = 0) (hφ_ne : φ ≠ 0) :
    laurentComp φ hφ0 hφ_ne (HahnSeries.single (-1 : ℤ) 1) = (HahnSeries.ofPowerSeries ℤ K φ)⁻¹ := by
  have hinv : (HahnSeries.single (1 : ℤ) (1 : K))⁻¹ = HahnSeries.single (-1 : ℤ) 1 := by
    apply inv_eq_of_mul_eq_one_right
    rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one]
  rw [← hinv, map_inv₀, laurentComp_single_one]

theorem laurentDeriv_laurentComp {K : Type*} [Field K] {φ : PowerSeries K}
    (hφ0 : PowerSeries.coeff 0 φ = 0) (hφ_ne : φ ≠ 0) (f : LaurentSeries K) :
    laurentDeriv (laurentComp φ hφ0 hφ_ne f) =
      laurentComp φ hφ0 hφ_ne (laurentDeriv f) * HahnSeries.ofPowerSeries ℤ K (psDeriv φ) := by
  obtain ⟨m, F, rfl⟩ := exists_single_mul_ofPS f
  have hφL : HahnSeries.ofPowerSeries ℤ K φ ≠ 0 :=
    fun h0 => hφ_ne (ofPS_injective (by rwa [map_zero]))
  have hsm : laurentComp φ hφ0 hφ_ne (HahnSeries.single (-(m : ℤ)) (1 : K)) =
      (HahnSeries.ofPowerSeries ℤ K φ)⁻¹ ^ m := by
    have h1 : HahnSeries.single (-(m : ℤ)) (1 : K) = (HahnSeries.single (-1 : ℤ) 1) ^ m := by
      rw [HahnSeries.single_pow]; simp
    rw [h1, map_pow, laurentComp_single_neg_one]
  have hsm1 : laurentComp φ hφ0 hφ_ne (HahnSeries.single (-(m : ℤ) - 1) (((-(m : ℤ) : ℤ) : K) * 1)) =
      HahnSeries.C (-(m : ℤ) : K) * (HahnSeries.ofPowerSeries ℤ K φ)⁻¹ ^ (m + 1) := by
    have h1 : HahnSeries.single (-(m : ℤ) - 1) (((-(m : ℤ) : ℤ) : K) * 1) =
        HahnSeries.C (-(m : ℤ) : K) * (HahnSeries.single (-1 : ℤ) 1) ^ (m + 1) := by
      rw [HahnSeries.single_pow, HahnSeries.C_apply, HahnSeries.single_mul_single]
      simp [show -(m : ℤ) - 1 = -((m : ℤ) + 1) by ring]
    rw [h1, map_mul, map_pow, laurentComp_C, laurentComp_single_neg_one]
  rw [map_mul (laurentComp φ hφ0 hφ_ne), hsm, laurentComp_ofPS, laurentDeriv_mul, laurentDeriv_pow,
    laurentDeriv_inv hφL, laurentDeriv_ofPS, laurentDeriv_ofPS, psDeriv_psComp hφ0,
    map_mul (HahnSeries.ofPowerSeries ℤ K),
    laurentDeriv_single_mul, map_add (laurentComp φ hφ0 hφ_ne),
    map_mul (laurentComp φ hφ0 hφ_ne), map_mul (laurentComp φ hφ0 hφ_ne),
    hsm1, hsm, laurentDeriv_ofPS, laurentComp_ofPS, laurentComp_ofPS]
  cases m with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_sub_one, Int.cast_neg, Int.cast_natCast, map_neg]
    have hr : HahnSeries.ofPowerSeries ℤ K φ ^ (r + 1) ≠ 0 := pow_ne_zero _ hφL
    have hr2 : HahnSeries.ofPowerSeries ℤ K φ ^ (r + 2) ≠ 0 := pow_ne_zero _ hφL
    rw [inv_pow, inv_pow, inv_pow]
    field_simp [hφL, hr, hr2]
    ring

/-- **Residue Change-of-Variables Formula**:
For `φ = X^e * u` (`e ≥ 1`, `coeff 0 u ≠ 0`) over any field `K` of characteristic `0`,
`coeff (-1) (laurentComp φ f * ofPS (psDeriv φ)) = e * coeff (-1) f`. -/
theorem laurent_res_comp {K : Type*} [Field K] [CharZero K]
    (φ : PowerSeries K) (hφ0 : PowerSeries.coeff 0 φ = 0) (e : ℕ) (he : 1 ≤ e)
    (u : PowerSeries K) (hu0 : PowerSeries.coeff 0 u ≠ 0) (hφ : φ = PowerSeries.X ^ e * u)
    (f : LaurentSeries K) :
    (laurentComp φ hφ0 (by
      rw [hφ]; exact mul_ne_zero (pow_ne_zero e PowerSeries.X_ne_zero)
        (fun h0 => hu0 (by rw [h0, map_zero]))) f *
      HahnSeries.ofPowerSeries ℤ K (psDeriv φ)).coeff (-1) = (e : K) * f.coeff (-1) := by
  have hφ_ne : φ ≠ 0 := by
    rw [hφ]; exact mul_ne_zero (pow_ne_zero e PowerSeries.X_ne_zero)
      (fun h0 => hu0 (by rw [h0, map_zero]))
  set c : K := f.coeff (-1)
  let g : LaurentSeries K := f - HahnSeries.single (-1) c
  have hg_m1 : g.coeff (-1) = 0 := by simp [g, c]
  let G : LaurentSeries K :=
    { coeff := fun n => if n = 0 then 0 else ((n : ℤ) : K)⁻¹ * g.coeff (n - 1)
      isPWO_support' := by
        have hsub : Function.support (fun n : ℤ => if n = 0 then (0 : K) else ((n : ℤ) : K)⁻¹ * g.coeff (n - 1)) ⊆
            (fun m : ℤ => m + 1) '' g.support := by
          intro n hn
          simp only [Function.mem_support, ne_eq] at hn
          split_ifs at hn with h0
          · exact absurd rfl hn
          · have hg0 : g.coeff (n - 1) ≠ 0 := fun hz => hn (by rw [hz, mul_zero])
            exact ⟨n - 1, hg0, by ring⟩
        exact (g.isPWO_support.image_of_monotone (f := fun m : ℤ => m + 1)
          (fun _ _ h => add_le_add_left h 1)).mono hsub }
  have hdG : laurentDeriv G = g := by
    ext n
    simp only [laurentDeriv_coeff, G]
    by_cases hn : n + 1 = 0
    · have : n = -1 := by omega
      subst this; simp [hg_m1]
    · simp only [hn, ↓reduceIte, add_sub_cancel_right]
      have hne : ((n + 1 : ℤ) : K) ≠ 0 := Int.cast_ne_zero.mpr hn
      rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
  have hf_eq : f = HahnSeries.single (-1) c + g := by simp [g]
  have hg_res : (laurentComp φ hφ0 hφ_ne g * HahnSeries.ofPowerSeries ℤ K (psDeriv φ)).coeff (-1) = 0 := by
    rw [← hdG, ← laurentDeriv_laurentComp hφ0 hφ_ne G, laurentDeriv_coeff_neg_one]
  rw [hf_eq, map_add, add_mul, HahnSeries.coeff_add, hg_res, add_zero]
  have hsingle : HahnSeries.single (-1 : ℤ) c = HahnSeries.C c * HahnSeries.single (-1 : ℤ) 1 := by
    rw [HahnSeries.C_apply, HahnSeries.single_mul_single, zero_add, mul_one]
  rw [hsingle, map_mul, laurentComp_C, laurentComp_single_neg_one, mul_assoc]
  have hu_unit : IsUnit u := PowerSeries.isUnit_iff_constantCoeff.mpr
    (isUnit_iff_ne_zero.mpr (by rwa [← PowerSeries.coeff_zero_eq_constantCoeff]))
  let uInv : PowerSeries K := hu_unit.unit⁻¹.1
  have hu_inv : u * uInv = 1 := hu_unit.mul_val_inv
  have hφ_dlog : (HahnSeries.ofPowerSeries ℤ K φ)⁻¹ * HahnSeries.ofPowerSeries ℤ K (psDeriv φ) =
      HahnSeries.single (-1 : ℤ) (e : K) + HahnSeries.ofPowerSeries ℤ K (uInv * psDeriv u) := by
    have hφL : HahnSeries.ofPowerSeries ℤ K φ ≠ 0 :=
      fun h0 => hφ_ne (ofPS_injective (by rwa [map_zero]))
    have hu_invL : HahnSeries.ofPowerSeries ℤ K u * HahnSeries.ofPowerSeries ℤ K uInv = 1 := by
      rw [← map_mul, hu_inv, map_one]
    have hdφ : psDeriv φ = PowerSeries.C (e : K) * PowerSeries.X ^ (e - 1) * u +
        PowerSeries.X ^ e * psDeriv u := by
      rw [hφ, psDeriv_mul, psDeriv_pow, psDeriv_X, mul_one]
    have he1 : (e : ℤ) + (-1 : ℤ) = ((e - 1 : ℕ) : ℤ) := by omega
    apply mul_left_cancel₀ hφL
    rw [← mul_assoc, mul_inv_cancel₀ hφL, one_mul, mul_add, hdφ, hφ, map_add, map_mul, map_mul,
      map_mul, map_mul, map_pow, map_pow, ofPS_C, HahnSeries.ofPowerSeries_X]
    congr 1
    · rw [HahnSeries.single_pow, HahnSeries.single_pow, HahnSeries.C_apply]
      have hss : HahnSeries.single (e • (1 : ℤ)) ((1 : K) ^ e) * HahnSeries.single (-1 : ℤ) (e : K) =
          HahnSeries.single ((e - 1) • (1 : ℤ)) (e : K) := by
        rw [HahnSeries.single_mul_single, one_pow, one_mul]
        congr 2; simp only [nsmul_eq_mul, mul_one]; exact he1
      have hss2 : HahnSeries.single 0 (e : K) * HahnSeries.single ((e - 1) • (1 : ℤ)) ((1 : K) ^ (e - 1)) =
          HahnSeries.single ((e - 1) • (1 : ℤ)) (e : K) := by
        rw [HahnSeries.single_mul_single, zero_add, one_pow, mul_one]
      calc HahnSeries.single 0 (e : K) * HahnSeries.single ((e - 1) • (1 : ℤ)) ((1 : K) ^ (e - 1)) *
            HahnSeries.ofPowerSeries ℤ K u
          = HahnSeries.single ((e - 1) • (1 : ℤ)) (e : K) * HahnSeries.ofPowerSeries ℤ K u := by rw [hss2]
        _ = (HahnSeries.single (e • (1 : ℤ)) ((1 : K) ^ e) * HahnSeries.single (-1 : ℤ) (e : K)) *
            HahnSeries.ofPowerSeries ℤ K u := by rw [hss]
        _ = _ := by ring
    · rw [map_mul]
      calc HahnSeries.single (1 : ℤ) 1 ^ e * HahnSeries.ofPowerSeries ℤ K (psDeriv u)
          = HahnSeries.single (1 : ℤ) 1 ^ e *
            (HahnSeries.ofPowerSeries ℤ K u * HahnSeries.ofPowerSeries ℤ K uInv) *
            HahnSeries.ofPowerSeries ℤ K (psDeriv u) := by rw [hu_invL, mul_one]
        _ = _ := by ring
  rw [hφ_dlog, mul_add, HahnSeries.coeff_add, HahnSeries.C_apply, HahnSeries.coeff_single_mul,
    HahnSeries.coeff_single_mul, sub_zero, HahnSeries.coeff_single_same,
    ofPS_coeff_neg _ (by omega), mul_zero, add_zero, mul_comm]

/-! ## Section 2: Partial Fractions and Cauchy Residue Theorem in `Ann7` -/

theorem Ann7.res0_ofPS (G : PowerSeries ℤ_[7]) : Ann7.res0 (Ann7.ofPS G) = 0 := by
  simp [Ann7.res0, Ann7.ofPS]

theorem Ann7.res0_ofQ7_mul (q : ℚ_[7]) (a : Ann7) : Ann7.res0 (Ann7.ofQ7 q * a) = q * Ann7.res0 a := by
  simp only [Ann7.res0, Ann7.mul_coeff, Ann7.ofQ7_coeff]
  rw [tsum_eq_single (0 : ℤ)] <;> simp +contextual

theorem Ann7.res0_sum {ι : Type*} (s : Finset ι) (f : ι → Ann7) :
    Ann7.res0 (∑ i ∈ s, f i) = ∑ i ∈ s, Ann7.res0 (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Ann7.res0]
  | insert a s ha ih => rw [Finset.sum_insert ha, Ann7.res0_add, ih, Finset.sum_insert ha]

theorem Ann7.ofPS_C (c : ℤ_[7]) : Ann7.ofPS (PowerSeries.C c) = Ann7.ofQ7 (c : ℚ_[7]) := by
  apply Ann7.ext; funext n
  simp only [Ann7.ofPS, Ann7.ofQ7_coeff]
  by_cases h0 : n = 0
  · subst h0; simp [PowerSeries.coeff_C]
  · by_cases hnn : 0 ≤ n
    · have hne : n.toNat ≠ 0 := by omega
      simp [hnn, h0, PowerSeries.coeff_C, hne]
    · simp [hnn, h0]

theorem Ann7.ofPS_X_sub_sevenMul (m : ℤ_[7]) :
    Ann7.ofPS (PowerSeries.X - PowerSeries.C (7 * m)) = Ann7.linSubSevenMul m := by
  apply Ann7.ext; funext n
  simp only [Ann7.ofPS, Ann7.linSubSevenMul]
  by_cases h1 : n = 1
  · subst h1; simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
  · by_cases h0 : n = 0
    · subst h0; simp [PowerSeries.coeff_X, PowerSeries.coeff_C]
    · by_cases hnn : 0 ≤ n
      · have hne0 : n.toNat ≠ 0 := by omega
        have hne1 : n.toNat ≠ 1 := by omega
        simp [hnn, h1, h0, PowerSeries.coeff_X, PowerSeries.coeff_C, hne0, hne1]
      · simp [hnn, h1, h0]

theorem Ann7.ofPS_add (f g : PowerSeries ℤ_[7]) : Ann7.ofPS (f + g) = Ann7.ofPS f + Ann7.ofPS g := by
  apply Ann7.ext; funext n; simp only [Ann7.ofPS, Ann7.sum_coeff]; split_ifs <;> simp

theorem Ann7.ofPS_pow (f : PowerSeries ℤ_[7]) (k : ℕ) : Ann7.ofPS (f ^ k) = (Ann7.ofPS f) ^ k := by
  induction k with
  | zero => rw [pow_zero, pow_zero, Ann7.ofPS_one]
  | succ m ih => rw [pow_succ, pow_succ, Ann7.ofPS_mul, ih]

theorem Ann7.ofPS_sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ_[7]) :
    Ann7.ofPS (∑ i ∈ s, f i) = ∑ i ∈ s, Ann7.ofPS (f i) := by
  induction s using Finset.induction_on with
  | empty => simp; apply Ann7.ext; funext n; simp [Ann7.ofPS]
  | insert a s ha ih => rw [Finset.sum_insert ha, Ann7.ofPS_add, ih, Finset.sum_insert ha]

theorem Ann7.ofPS_prod {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℤ_[7]) :
    Ann7.ofPS (∏ i ∈ s, f i) = ∏ i ∈ s, Ann7.ofPS (f i) := by
  induction s using Finset.induction_on with
  | empty => simp [Ann7.ofPS_one]
  | insert a s ha ih => rw [Finset.prod_insert ha, Ann7.ofPS_mul, ih, Finset.prod_insert ha]

theorem Ann7.invSubSevenMul_pow_coeff_zero_of_gt (m : ℤ_[7]) :
    ∀ (k : ℕ) (n : ℤ), -(k : ℤ) < n → (Ann7.invSubSevenMul m ^ k).coeff n = 0 := by
  intro k
  induction k with
  | zero =>
    intro n hn; rw [pow_zero, Ann7.one_coeff]
    split_ifs with h
    · omega
    · rfl
  | succ r ih =>
    intro n hn
    rw [pow_succ, Ann7.mul_coeff]
    have h0 : ∀ j : ℤ, (Ann7.invSubSevenMul m ^ r).coeff j * (Ann7.invSubSevenMul m).coeff (n - j) = 0 := fun j => by
      by_cases hj : -(r : ℤ) < j
      · rw [ih j hj, zero_mul]
      · have hgt : ¬ (n - j ≤ -1) := by omega
        simp [Ann7.invSubSevenMul, hgt]
    simp [h0]

theorem Ann7.res0_invSubSevenMul_pow (m : ℤ_[7]) (k : ℕ) :
    Ann7.res0 (Ann7.invSubSevenMul m ^ k) = if k = 1 then 1 else 0 := by
  cases k with
  | zero => simp [Ann7.res0, Ann7.one_coeff]
  | succ r =>
    cases r with
    | zero => simp [Ann7.res0, Ann7.invSubSevenMul]
    | succ s =>
      simp only [show s + 1 + 1 ≠ 1 by omega, ↓reduceIte]
      exact Ann7.invSubSevenMul_pow_coeff_zero_of_gt m (s + 2) (-1) (by omega)

/-- **Single-Pole Cauchy Residue in `Ann7`**:
`Ann7.res0 (invSubSevenMul m ^ e * ofPS G)` equals `coeff (e - 1) (shiftPS m G)` (for `e ≥ 1`). -/
theorem Ann7.res0_invSubSevenMul_pow_mul_ofPS (m : ℤ_[7]) (e : ℕ) (G : PowerSeries ℤ_[7]) :
    Ann7.res0 (Ann7.invSubSevenMul m ^ e * Ann7.ofPS G) =
      if e = 0 then 0 else ((PowerSeries.coeff (e - 1) (shiftPS m G) : ℤ_[7]) : ℚ_[7]) := by
  let H : PowerSeries ℤ_[7] := shiftPS m G
  let K : PowerSeries ℤ_[7] := PowerSeries.mk fun n => PowerSeries.coeff (n + e) H
  have hH_split : H = (∑ j ∈ Finset.range e, PowerSeries.C (PowerSeries.coeff j H) * PowerSeries.X ^ j) +
      PowerSeries.X ^ e * K := by
    apply PowerSeries.ext; intro n
    rw [map_add, map_sum, PowerSeries.coeff_X_pow_mul']
    by_cases hn : n < e
    · have hge : ¬ (e ≤ n) := by omega
      simp only [hge, ↓reduceIte, add_zero]
      rw [Finset.sum_eq_single n]
      · simp [PowerSeries.coeff_C_mul_X_pow]
      · intro j _ hj; simp [PowerSeries.coeff_C_mul_X_pow, Ne.symm hj]
      · intro h; exfalso; exact h (Finset.mem_range.mpr hn)
    · have hge : e ≤ n := by omega
      simp only [hge, ↓reduceIte]
      have hsum0 : ∑ j ∈ Finset.range e,
          PowerSeries.coeff n (PowerSeries.C (PowerSeries.coeff j H) * PowerSeries.X ^ j) = 0 :=
        Finset.sum_eq_zero fun j hj => by
          have hjlt : j < e := Finset.mem_range.mp hj
          simp [PowerSeries.coeff_C_mul_X_pow, show n ≠ j by omega]
      rw [hsum0, zero_add, PowerSeries.coeff_mk, Nat.sub_add_cancel hge]
  have hG_split : G =
      (∑ j ∈ Finset.range e, PowerSeries.C (PowerSeries.coeff j H) * (PowerSeries.X - PowerSeries.C (7 * m)) ^ j) +
      (PowerSeries.X - PowerSeries.C (7 * m)) ^ e * shiftPS (-m) K := by
    have h1 := congrArg (shiftPS (-m)) hH_split
    rw [shiftPS_neg_cancel, map_add, map_sum, map_mul, map_pow, shiftPS_X] at h1
    have hXsub : PowerSeries.X + PowerSeries.C (7 * -m) = PowerSeries.X - PowerSeries.C (7 * m) := by
      rw [mul_neg, map_neg, sub_eq_add_neg]
    rw [hXsub] at h1
    rw [h1]; congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_mul, shiftPS_C, map_pow, shiftPS_X, hXsub]
  conv_lhs => rw [hG_split]
  rw [Ann7.ofPS_add, Ann7.ofPS_sum, Ann7.ofPS_mul, Ann7.ofPS_pow, Ann7.ofPS_X_sub_sevenMul,
    mul_add, Ann7.res0_add]
  have hrem : Ann7.res0 (Ann7.invSubSevenMul m ^ e * (Ann7.linSubSevenMul m ^ e * Ann7.ofPS (shiftPS (-m) K))) = 0 := by
    rw [← mul_assoc, ← mul_pow, mul_comm (Ann7.invSubSevenMul m), Ann7.linSubSevenMul_mul_inv,
      one_pow, one_mul, Ann7.res0_ofPS]
  rw [hrem, add_zero, Finset.mul_sum, Ann7.res0_sum]
  have hterm : ∀ j ∈ Finset.range e,
      Ann7.res0 (Ann7.invSubSevenMul m ^ e *
        Ann7.ofPS (PowerSeries.C (PowerSeries.coeff j H) * (PowerSeries.X - PowerSeries.C (7 * m)) ^ j)) =
      if j + 1 = e then ((PowerSeries.coeff j H : ℤ_[7]) : ℚ_[7]) else 0 := fun j hj => by
    have hj_lt : j < e := Finset.mem_range.mp hj
    rw [Ann7.ofPS_mul, Ann7.ofPS_C, Ann7.ofPS_pow, Ann7.ofPS_X_sub_sevenMul]
    have hpow_cancel : Ann7.invSubSevenMul m ^ e * Ann7.linSubSevenMul m ^ j =
        Ann7.invSubSevenMul m ^ (e - j) := by
      have he : e = (e - j) + j := by omega
      nth_rewrite 1 [he]
      rw [pow_add, mul_assoc, ← mul_pow,
        mul_comm (Ann7.invSubSevenMul m), Ann7.linSubSevenMul_mul_inv, one_pow, mul_one]
    calc Ann7.res0 (Ann7.invSubSevenMul m ^ e *
            (Ann7.ofQ7 ((PowerSeries.coeff j H : ℤ_[7]) : ℚ_[7]) * Ann7.linSubSevenMul m ^ j))
        = Ann7.res0 (Ann7.ofQ7 ((PowerSeries.coeff j H : ℤ_[7]) : ℚ_[7]) *
            (Ann7.invSubSevenMul m ^ e * Ann7.linSubSevenMul m ^ j)) := by congr 1; ring
      _ = ((PowerSeries.coeff j H : ℤ_[7]) : ℚ_[7]) * Ann7.res0 (Ann7.invSubSevenMul m ^ (e - j)) := by
          rw [hpow_cancel, Ann7.res0_ofQ7_mul]
      _ = _ := by
          rw [Ann7.res0_invSubSevenMul_pow]
          split_ifs with h1 h2
          · simp
          · omega
          · omega
          · simp
  rw [Finset.sum_congr rfl hterm]
  cases e with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [Finset.sum_eq_single r]
    · simp only [↓reduceIte]; rfl
    · intro j _ hj; rw [if_neg (by omega)]
    · intro h; exfalso; exact h (Finset.mem_range.mpr (by omega))

/-- Polynomial fraction decomposition for pairwise distinct linear factors over a field `K`. -/
theorem poly_partial_fraction_linear {K : Type*} [Field K] {ι : Type*} (S : Finset ι)
    (r : ι → K) (hr : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → r i ≠ r j) (e : ι → ℕ) :
    ∃ (q : Polynomial K) (c : ι → ℕ → K),
      (1 : Polynomial K) = q * (∏ i ∈ S, (Polynomial.X - Polynomial.C (r i)) ^ e i) +
        ∑ i ∈ S,
          (∑ j ∈ Finset.range (e i),
            Polynomial.C (c i j) * (Polynomial.X - Polynomial.C (r i)) ^ (e i - 1 - j)) *
          (∏ k ∈ S.erase i, (Polynomial.X - Polynomial.C (r k)) ^ e k) := by
  -- First build Bezout cofactors `P i` with `1 = ∑ i ∈ S, P i * ∏_{k ≠ i} (X - r k)^{e k}`!
  have hbez : ∃ (q0 : Polynomial K) (P : ι → Polynomial K),
      (1 : Polynomial K) = q0 * (∏ i ∈ S, (Polynomial.X - Polynomial.C (r i)) ^ e i) +
        ∑ i ∈ S, P i * (∏ k ∈ S.erase i, (Polynomial.X - Polynomial.C (r k)) ^ e k) := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1, fun _ => 0, by simp⟩
    | insert a s ha ih =>
      obtain ⟨q0, P0, h0⟩ := ih (fun i hi j hj hij =>
        hr i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      have hcop : IsCoprime ((Polynomial.X - Polynomial.C (r a)) ^ e a)
          (∏ k ∈ s, (Polynomial.X - Polynomial.C (r k)) ^ e k) := by
        refine IsCoprime.prod_right fun k hk => IsCoprime.pow ?_
        have hne : r a ≠ r k := hr a (Finset.mem_insert_self a s) k (Finset.mem_insert_of_mem hk)
          (fun h => ha (h ▸ hk))
        refine ⟨Polynomial.C ((r k - r a)⁻¹), Polynomial.C (-(r k - r a)⁻¹), ?_⟩
        have hne' : r k - r a ≠ 0 := sub_ne_zero.mpr hne.symm
        calc Polynomial.C (r k - r a)⁻¹ * (Polynomial.X - Polynomial.C (r a)) +
              Polynomial.C (-(r k - r a)⁻¹) * (Polynomial.X - Polynomial.C (r k))
            = Polynomial.C ((r k - r a)⁻¹ * (r k - r a)) := by
              simp only [map_neg, map_mul, map_sub]; ring
          _ = 1 := by rw [inv_mul_cancel₀ hne', map_one]
      rcases hcop with ⟨u, v, huv⟩
      -- `1 = u * A + v * B`, and `1 = q0 * B + ∑_{i ∈ s} P0 i * B_i`!
      -- Multiply `h0` by `u * A` and add `v * B`: `1 = (u * q0) * (A * B) + v * B + ∑_{i ∈ s} (u * P0 i) * (A * B_i)`!
      refine ⟨u * q0, fun i => if i = a then v else u * P0 i, ?_⟩
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
      simp only [↓reduceIte]
      have hsum_s : ∑ i ∈ s, (if i = a then v else u * P0 i) *
            (∏ k ∈ (insert a s).erase i, (Polynomial.X - Polynomial.C (r k)) ^ e k) =
          u * (Polynomial.X - Polynomial.C (r a)) ^ e a *
            ∑ i ∈ s, P0 i * (∏ k ∈ s.erase i, (Polynomial.X - Polynomial.C (r k)) ^ e k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hia : i ≠ a := fun h => ha (h ▸ hi)
        rw [if_neg hia, Finset.erase_insert_of_ne hia.symm,
          Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
        ring
      rw [hsum_s]
      have h1 : (u * (Polynomial.X - Polynomial.C (r a)) ^ e a) *
          (q0 * (∏ k ∈ s, (Polynomial.X - Polynomial.C (r k)) ^ e k) +
            ∑ i ∈ s, P0 i * (∏ k ∈ s.erase i, (Polynomial.X - Polynomial.C (r k)) ^ e k)) +
          v * (∏ k ∈ s, (Polynomial.X - Polynomial.C (r k)) ^ e k) = 1 := by
        rw [← h0, mul_one, huv]
      linear_combination -h1
  rcases hbez with ⟨q0, P, h0⟩
  -- For each `i ∈ S`, divide `P i` by `(X - r i)^{e i}` and expand remainder in powers of `(X - r i)`!
  have hexp : ∀ i ∈ S, ∃ (qi : Polynomial K) (ci : ℕ → K),
      P i = qi * (Polynomial.X - Polynomial.C (r i)) ^ e i +
        ∑ j ∈ Finset.range (e i), Polynomial.C (ci j) * (Polynomial.X - Polynomial.C (r i)) ^ (e i - 1 - j) := by
    intro i _
    let fi : Polynomial K := (Polynomial.X - Polynomial.C (r i)) ^ e i
    have hfi_mon : fi.Monic := (Polynomial.monic_X_sub_C (r i)).pow (e i)
    let qi : Polynomial K := P i /ₘ fi
    let rem : Polynomial K := P i %ₘ fi
    have hdiv : rem + fi * qi = P i := Polynomial.modByMonic_add_div (P i) fi
    -- Shift `rem` by `+ r i` (`rem(X + r i)` has degree `< e i`), extract its coefficients!
    let remSh : Polynomial K := rem.comp (Polynomial.X + Polynomial.C (r i))
    have hdeg_rem : remSh.natDegree < e i ∨ e i = 0 := by
      cases he : e i with
      | zero => right; rfl
      | succ d =>
        left
        have hlt : rem.degree < fi.degree := Polynomial.degree_modByMonic_lt (P i) hfi_mon
        have hfi_deg : fi.degree = ((d + 1 : ℕ) : WithBot ℕ) := by
          rw [Polynomial.degree_eq_natDegree hfi_mon.ne_zero]
          simp [fi, he, Polynomial.natDegree_pow]
        rw [hfi_deg] at hlt
        have hdeg_sh : remSh.degree = rem.degree := by
          by_cases hr0 : rem = 0
          · simp [remSh, hr0]
          · have h1 : (Polynomial.X + Polynomial.C (r i)).degree = 1 := Polynomial.degree_X_add_C (r i)
            have h2 : (Polynomial.X + Polynomial.C (r i)).natDegree = 1 := Polynomial.natDegree_X_add_C (r i)
            have hne : remSh ≠ 0 := by
              intro h0; apply hr0
              have : rem = remSh.comp (Polynomial.X - Polynomial.C (r i)) := by
                dsimp only [remSh]
                rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
                  sub_add_cancel, Polynomial.comp_X]
              rw [this, h0, Polynomial.zero_comp]
            rw [Polynomial.degree_eq_natDegree hne, Polynomial.degree_eq_natDegree hr0]
            simp [remSh, Polynomial.natDegree_comp, h2]
        have hlt' : remSh.degree < ((d + 1 : ℕ) : WithBot ℕ) := hdeg_sh.symm ▸ hlt
        by_cases hr0 : remSh = 0
        · rw [hr0]; simp
        · exact WithBot.coe_lt_coe.mp (by rwa [Polynomial.degree_eq_natDegree hr0] at hlt')
    refine ⟨qi, fun j => remSh.coeff (e i - 1 - j), ?_⟩
    have hrem_eq : rem = ∑ j ∈ Finset.range (e i),
        Polynomial.C (remSh.coeff (e i - 1 - j)) * (Polynomial.X - Polynomial.C (r i)) ^ (e i - 1 - j) := by
      cases hdeg_rem with
      | inr he0 =>
        have hfi1 : fi = 1 := by simp [fi, he0]
        simp [rem, hfi1, he0]
      | inl hlt =>
        have hcomp_id : rem = remSh.comp (Polynomial.X - Polynomial.C (r i)) := by
          dsimp only [remSh]
          rw [Polynomial.comp_assoc, Polynomial.add_comp, Polynomial.X_comp, Polynomial.C_comp,
            sub_add_cancel, Polynomial.comp_X]
        conv_lhs => rw [hcomp_id, Polynomial.as_sum_range' remSh (e i) hlt]
        simp only [Polynomial.sum_comp, Polynomial.monomial_comp]
        have hrev : ∀ (f : ℕ → Polynomial K) (n : ℕ),
            ∑ k ∈ Finset.range n, f k = ∑ j ∈ Finset.range n, f (n - 1 - j) := fun f n => by
          refine Finset.sum_bij (fun k _ => n - 1 - k)
            (fun k hk => Finset.mem_range.mpr (by have := Finset.mem_range.mp hk; omega))
            (fun k1 hk1 k2 hk2 h => by
              have := Finset.mem_range.mp hk1; have := Finset.mem_range.mp hk2; omega)
            (fun j hj => ⟨n - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
              by have := Finset.mem_range.mp hj; omega⟩)
            (fun k hk => by congr 1; have := Finset.mem_range.mp hk; omega)
        exact hrev (fun k => Polynomial.C (remSh.coeff k) * (Polynomial.X - Polynomial.C (r i)) ^ k) (e i)
    rw [← hdiv, hrem_eq]; ring
  let q_of : ι → Polynomial K := fun i => if h : i ∈ S then Classical.choose (hexp i h) else 0
  let c_of : ι → ℕ → K := fun i => if h : i ∈ S then Classical.choose (Classical.choose_spec (hexp i h)) else fun _ => 0
  refine ⟨q0 + ∑ i ∈ S, q_of i, c_of, ?_⟩
  rw [add_mul, Finset.sum_mul, add_assoc]
  rw [h0]
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hPi : P i = q_of i * (Polynomial.X - Polynomial.C (r i)) ^ e i +
      ∑ j ∈ Finset.range (e i), Polynomial.C (c_of i j) * (Polynomial.X - Polynomial.C (r i)) ^ (e i - 1 - j) := by
    simp only [q_of, c_of, dif_pos hi]
    exact Classical.choose_spec (Classical.choose_spec (hexp i hi))
  have hmul : (Polynomial.X - Polynomial.C (r i)) ^ e i *
      (∏ k ∈ S.erase i, (Polynomial.X - Polynomial.C (r k)) ^ e k) =
      ∏ k ∈ S, (Polynomial.X - Polynomial.C (r k)) ^ e k :=
    Finset.mul_prod_erase S (fun k => (Polynomial.X - Polynomial.C (r k)) ^ e k) hi
  rw [hPi, add_mul, mul_assoc, hmul]

/-- **Multi-Pole Cauchy Residue Theorem in `Ann7`**:
For any finite set `S : Finset ℤ_[7]`, multiplicities `e : ℤ_[7] → ℕ`, and `G : PowerSeries ℤ_[7]`,
`Ann7.res0 ((∏ m ∈ S, invSubSevenMul m ^ e m) * ofPS G)` equals the sum over `m ∈ S` of the local
Laurent `-1`-coefficients around `T = 7 * m`! -/
theorem Ann7.res0_prod_invSubSevenMul_pow_mul_ofPS
    (S : Finset ℤ_[7]) (e : ℤ_[7] → ℕ) (G : PowerSeries ℤ_[7]) :
    Ann7.res0 ((∏ m ∈ S, Ann7.invSubSevenMul m ^ e m) * Ann7.ofPS G) =
      ∑ m ∈ S,
        ((HahnSeries.single (-(e m : ℤ)) (1 : ℚ_[7])) *
          (∏ m' ∈ S.erase m,
            (HahnSeries.ofPowerSeries ℤ ℚ_[7]
              (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
                (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m') *
          HahnSeries.ofPowerSeries ℤ ℚ_[7]
            (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m G))).coeff (-1) := by
  have hr : ∀ m1 ∈ S, ∀ m2 ∈ S, m1 ≠ m2 → ((7 * m1 : ℤ_[7]) : ℚ_[7]) ≠ ((7 * m2 : ℤ_[7]) : ℚ_[7]) := by
    intro m1 _ m2 _ hne heq
    apply hne
    have h1 : (7 : ℤ_[7]) * m1 = 7 * m2 := PadicInt.coe_inj.mp heq
    exact mul_left_cancel₀ (show (7 : ℤ_[7]) ≠ 0 by norm_num) h1
  obtain ⟨q, c, hpf⟩ := poly_partial_fraction_linear S (fun m => ((7 * m : ℤ_[7]) : ℚ_[7])) hr e
  -- Step 1: Evaluate `hpf` in `Ann7` (sending `X ↦ linSubSevenMul 0`) to compute the LHS!
  let evAnn : Polynomial ℚ_[7] →+* Ann7 :=
    Polynomial.eval₂RingHom
      { toFun := Ann7.ofQ7
        map_one' := by apply Ann7.ext; funext n; simp [Ann7.ofQ7_coeff, Ann7.one_coeff]
        map_mul' := fun a b => by
          apply Ann7.ext; funext n; simp only [Ann7.mul_coeff, Ann7.ofQ7_coeff]
          rw [tsum_eq_single (0 : ℤ)] <;> simp +contextual
        map_zero' := by apply Ann7.ext; funext n; simp [Ann7.ofQ7_coeff, Ann7.zero_coeff]
        map_add' := fun a b => by
          apply Ann7.ext; funext n; simp only [Ann7.sum_coeff, Ann7.ofQ7_coeff]; split_ifs <;> simp }
      (Ann7.linSubSevenMul 0)
  have hev_lin : ∀ m : ℤ_[7],
      evAnn (Polynomial.X - Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) = Ann7.linSubSevenMul m := fun m => by
    rw [map_sub]
    have hX : evAnn Polynomial.X = Ann7.linSubSevenMul 0 := Polynomial.eval₂_X _ _
    have hC : evAnn (Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) = Ann7.ofQ7 ((7 * m : ℤ_[7]) : ℚ_[7]) :=
      Polynomial.eval₂_C _ _
    rw [hX, hC]
    apply Ann7.ext; funext n; simp only [Ann7.sub_coeff, Ann7.linSubSevenMul, Ann7.ofQ7_coeff]
    by_cases h1 : n = 1
    · subst h1; simp
    · by_cases h0 : n = 0
      · subst h0; simp
      · simp [h1, h0]
  have hAnn_id : (∏ m ∈ S, Ann7.invSubSevenMul m ^ e m) =
      evAnn q + ∑ m ∈ S, ∑ j ∈ Finset.range (e m),
        Ann7.ofQ7 (c m j) * Ann7.invSubSevenMul m ^ (j + 1) := by
    have h1 := congrArg evAnn hpf
    rw [map_one, map_add, map_mul, map_prod, map_sum] at h1
    have h1' := congrArg (· * (∏ m ∈ S, Ann7.invSubSevenMul m ^ e m)) h1
    rw [one_mul, add_mul, mul_assoc, ← Finset.prod_mul_distrib] at h1'
    have hprod1 : ∏ m ∈ S, evAnn ((Polynomial.X - Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) ^ e m) *
        Ann7.invSubSevenMul m ^ e m = 1 := by
      refine Finset.prod_eq_one fun m _ => ?_
      rw [map_pow, hev_lin, ← mul_pow, Ann7.linSubSevenMul_mul_inv, one_pow]
    rw [hprod1, mul_one, Finset.sum_mul] at h1'
    rw [h1']; congr 1
    refine Finset.sum_congr rfl fun m hm => ?_
    rw [map_mul, map_sum, map_prod]
    have hmul_prod : (∏ k ∈ S.erase m, evAnn ((Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k)) *
        (∏ k ∈ S, Ann7.invSubSevenMul k ^ e k) = Ann7.invSubSevenMul m ^ e m := by
      rw [← Finset.mul_prod_erase S (fun k => Ann7.invSubSevenMul k ^ e k) hm,
        mul_left_comm, ← Finset.prod_mul_distrib]
      have hpe : ∏ k ∈ S.erase m, evAnn ((Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k) *
          Ann7.invSubSevenMul k ^ e k = 1 :=
        Finset.prod_eq_one fun k _ => by rw [map_pow, hev_lin, ← mul_pow, Ann7.linSubSevenMul_mul_inv, one_pow]
      rw [hpe, mul_one]
    rw [mul_assoc, hmul_prod, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_lt : j < e m := Finset.mem_range.mp hj
    rw [map_mul, map_pow, hev_lin]
    have hC : evAnn (Polynomial.C (c m j)) = Ann7.ofQ7 (c m j) := Polynomial.eval₂_C _ _
    rw [hC, mul_assoc]
    congr 1
    have hpow_c : Ann7.linSubSevenMul m ^ (e m - 1 - j) * Ann7.invSubSevenMul m ^ e m =
        Ann7.invSubSevenMul m ^ (j + 1) := by
      have hem : e m = (e m - 1 - j) + (j + 1) := by omega
      nth_rewrite 2 [hem]
      rw [pow_add, ← mul_assoc, ← mul_pow,
        Ann7.linSubSevenMul_mul_inv, one_pow, one_mul]
    exact hpow_c
  -- Note `evAnn q` has zero coeffs at `n < 0` (it's a polynomial in `T`), so `res0 (evAnn q * ofPS G) = 0`!
  have hevAnn_nn : ∀ (p : Polynomial ℚ_[7]) (n : ℤ), n < 0 → (evAnn p).coeff n = 0 := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 => intro n hn; rw [map_add, Ann7.sum_coeff, ih1 n hn, ih2 n hn, add_zero]
    | monomial k a =>
      intro n hn
      have hmon : Polynomial.monomial k a = Polynomial.C a * Polynomial.X ^ k :=
        (Polynomial.C_mul_X_pow_eq_monomial).symm
      rw [hmon, map_mul, map_pow]
      have hC : evAnn (Polynomial.C a) = Ann7.ofQ7 a := Polynomial.eval₂_C _ _
      have hX : evAnn Polynomial.X = Ann7.linSubSevenMul 0 := Polynomial.eval₂_X _ _
      rw [hC, hX]
      have hlin0 : Ann7.linSubSevenMul 0 = Ann7.ofPS PowerSeries.X := by
        rw [← Ann7.ofPS_X_sub_sevenMul 0]; simp
      rw [hlin0, ← Ann7.ofPS_pow]
      simp only [Ann7.mul_coeff, Ann7.ofQ7_coeff]
      rw [tsum_eq_single (0 : ℤ)]
      · simp [Ann7.ofPS, show ¬ (0 ≤ n) by omega]
      · intro b hb; simp [hb]
  have hq_res0 : Ann7.res0 (evAnn q * Ann7.ofPS G) = 0 := by
    simp only [Ann7.res0, Ann7.mul_coeff]
    have h0 : ∀ k : ℤ, (evAnn q).coeff k * (Ann7.ofPS G).coeff (-1 - k) = 0 := fun k => by
      by_cases hk : k < 0
      · rw [hevAnn_nn q k hk, zero_mul]
      · simp [Ann7.ofPS]; omega
    simp [h0]
  have hLHS : Ann7.res0 ((∏ m ∈ S, Ann7.invSubSevenMul m ^ e m) * Ann7.ofPS G) =
      ∑ m ∈ S, ∑ j ∈ Finset.range (e m),
        c m j * ((PowerSeries.coeff j (shiftPS m G) : ℤ_[7]) : ℚ_[7]) := by
    rw [hAnn_id, add_mul, Ann7.res0_add, hq_res0, zero_add, Finset.sum_mul, Ann7.res0_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.sum_mul, Ann7.res0_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, Ann7.res0_ofQ7_mul, Ann7.res0_invSubSevenMul_pow_mul_ofPS]
    simp
  -- Step 2: For each `m ∈ S`, evaluate `hpf` in `LaurentSeries ℚ_[7]` at `X ↦ C(7m) + T`!
  rw [hLHS]
  refine Finset.sum_congr rfl fun m hm => ?_
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  let evL : Polynomial ℚ_[7] →+* LaurentSeries ℚ_[7] :=
    Polynomial.eval₂RingHom (HahnSeries.C (Γ := ℤ))
      (ofPSQ (PowerSeries.X + PowerSeries.C ((7 * m : ℤ_[7]) : ℚ_[7])))
  have hevL_X : evL Polynomial.X = ofPSQ (PowerSeries.X + PowerSeries.C ((7 * m : ℤ_[7]) : ℚ_[7])) :=
    Polynomial.eval₂_X _ _
  have hevL_C : ∀ a : ℚ_[7], evL (Polynomial.C a) = HahnSeries.C a := fun a => Polynomial.eval₂_C _ _
  have hevL_lin : ∀ m' : ℤ_[7],
      evL (Polynomial.X - Polynomial.C ((7 * m' : ℤ_[7]) : ℚ_[7])) =
        ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))) := fun m' => by
    dsimp only [ofPSQ]
    rw [map_sub, hevL_X, hevL_C, map_add (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])),
      PowerSeries.map_X, PowerSeries.map_C, map_add, map_add, Stage4.ofPS_C, Stage4.ofPS_C]
    have hsub : HahnSeries.C (Γ := ℤ) ((7 * m : ℤ_[7]) : ℚ_[7]) - HahnSeries.C (Γ := ℤ) ((7 * m' : ℤ_[7]) : ℚ_[7]) =
        HahnSeries.C (Γ := ℤ) ((7 * (m - m') : ℤ_[7]) : ℚ_[7]) := by
      rw [← map_sub]; congr 1; push_cast; ring
    change HahnSeries.ofPowerSeries ℤ ℚ_[7] PowerSeries.X + HahnSeries.C (Γ := ℤ) ((7 * m : ℤ_[7]) : ℚ_[7]) -
        HahnSeries.C (Γ := ℤ) ((7 * m' : ℤ_[7]) : ℚ_[7]) =
      HahnSeries.ofPowerSeries ℤ ℚ_[7] PowerSeries.X + HahnSeries.C (Γ := ℤ) ((7 * (m - m') : ℤ_[7]) : ℚ_[7])
    linear_combination hsub
  have hevL_self : evL (Polynomial.X - Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) =
      HahnSeries.single (1 : ℤ) 1 := by
    rw [hevL_lin m, sub_self, mul_zero, map_zero, add_zero, PowerSeries.map_X,
      HahnSeries.ofPowerSeries_X]
  have hunit_other : ∀ m' ∈ S.erase m,
      ∃ u : PowerSeries ℚ_[7],
        (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ =
          ofPSQ u := fun m' hm' => by
    have hne : m' ≠ m := Finset.ne_of_mem_erase hm'
    have hc_ne : ((7 * (m - m') : ℤ_[7]) : ℚ_[7]) ≠ 0 := by
      intro h0
      have h1 : (7 : ℤ_[7]) * (m - m') = 0 := PadicInt.coe_inj.mp h0
      exact hne (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))).symm
    let p : PowerSeries ℚ_[7] := PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))
    have hp_u : IsUnit p := PowerSeries.isUnit_iff_constantCoeff.mpr
      (isUnit_iff_ne_zero.mpr (by simpa [p] using hc_ne))
    refine ⟨hp_u.unit⁻¹.1, ?_⟩
    apply inv_eq_of_mul_eq_one_right
    rw [← map_mul, hp_u.mul_val_inv, map_one]
  -- Multiply `evL hpf` by `single (-e m) 1 * ∏_{m' ≠ m} (X + 7(m-m'))^{-e m'}`!
  have hL_id : HahnSeries.single (-(e m : ℤ)) (1 : ℚ_[7]) *
      (∏ m' ∈ S.erase m,
        (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m') =
      evL q +
      (∑ j ∈ Finset.range (e m), HahnSeries.single (-((j + 1 : ℕ) : ℤ)) (c m j)) +
      ∑ m' ∈ S.erase m,
        (∑ j ∈ Finset.range (e m'), HahnSeries.C (c m' j) *
          (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ (j + 1)) := by
    have h1 := congrArg evL hpf
    rw [map_one, map_add, map_mul, map_prod, map_sum] at h1
    set invAll : LaurentSeries ℚ_[7] := HahnSeries.single (-(e m : ℤ)) (1 : ℚ_[7]) *
      (∏ m' ∈ S.erase m,
        (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m')
    have hinv_m : evL ((Polynomial.X - Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) ^ e m) *
        HahnSeries.single (-(e m : ℤ)) (1 : ℚ_[7]) = 1 := by
      rw [map_pow, hevL_self, HahnSeries.single_pow, HahnSeries.single_mul_single]
      simp [HahnSeries.single_zero_one]
    have hinv_other : ∀ m' ∈ S.erase m,
        evL ((Polynomial.X - Polynomial.C ((7 * m' : ℤ_[7]) : ℚ_[7])) ^ e m') *
        (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m' = 1 := fun m' hm' => by
      have hne0 : ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))) ≠ 0 := by
        intro h0
        have h1 : (7 * (m - m') : ℤ_[7]) = 0 := by
          have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0
          rw [ofPS_coeff_zero, HahnSeries.coeff_zero] at hc
          simp only [map_add, PowerSeries.map_X, PowerSeries.map_C, PowerSeries.coeff_X,
            PowerSeries.coeff_C] at hc
          simpa using PadicInt.coe_inj.mp (by simpa using hc)
        exact (Finset.ne_of_mem_erase hm') (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))).symm
      rw [map_pow, hevL_lin, ← mul_pow, mul_inv_cancel₀ hne0, one_pow]
    have hprod_all : (∏ k ∈ S, evL ((Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k)) * invAll = 1 := by
      dsimp only [invAll]
      rw [← Finset.mul_prod_erase S (fun k => evL ((Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k)) hm]
      calc (evL ((Polynomial.X - Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) ^ e m) *
            ∏ k ∈ S.erase m, evL ((Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k)) *
            (HahnSeries.single (-(e m : ℤ)) 1 *
            ∏ k ∈ S.erase m, (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - k)))))⁻¹ ^ e k)
          = (evL ((Polynomial.X - Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) ^ e m) * HahnSeries.single (-(e m : ℤ)) 1) *
            ∏ k ∈ S.erase m, (evL ((Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k) *
              (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - k)))))⁻¹ ^ e k) := by
              rw [Finset.prod_mul_distrib]; ring
        _ = 1 := by rw [hinv_m, Finset.prod_eq_one hinv_other, one_mul]
    have h1' := congrArg (· * invAll) h1
    rw [one_mul, add_mul, mul_assoc, hprod_all, mul_one, ← Finset.add_sum_erase _ _ hm, add_mul,
      Finset.sum_mul] at h1'
    rw [h1', add_assoc]
    congr 1
    -- Term `m`:
    have hm_term : evL ((∑ j ∈ Finset.range (e m),
          Polynomial.C (c m j) * (Polynomial.X - Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) ^ (e m - 1 - j)) *
          ∏ k ∈ S.erase m, (Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k) * invAll =
        ∑ j ∈ Finset.range (e m), HahnSeries.single (-((j + 1 : ℕ) : ℤ)) (c m j) := by
      rw [map_mul, map_sum, map_prod, mul_assoc]
      have hpe : (∏ k ∈ S.erase m, evL ((Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k)) * invAll =
          HahnSeries.single (-(e m : ℤ)) 1 := by
        dsimp only [invAll]
        rw [mul_left_comm, ← Finset.prod_mul_distrib, Finset.prod_eq_one hinv_other, mul_one]
      rw [hpe, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < e m := Finset.mem_range.mp hj
      rw [map_mul, hevL_C, map_pow, hevL_self, HahnSeries.single_pow,
        HahnSeries.C_apply, HahnSeries.single_mul_single, HahnSeries.single_mul_single]
      simp [show ((e m - 1 - j : ℕ) : ℤ) + -(e m : ℤ) = -((j + 1 : ℕ) : ℤ) by omega]
    -- Terms `m' ∈ S.erase m`:
    have hm'_term : ∀ m' ∈ S.erase m,
        evL ((∑ j ∈ Finset.range (e m'),
          Polynomial.C (c m' j) * (Polynomial.X - Polynomial.C ((7 * m' : ℤ_[7]) : ℚ_[7])) ^ (e m' - 1 - j)) *
          ∏ k ∈ S.erase m', (Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k) * invAll =
        ∑ j ∈ Finset.range (e m'), HahnSeries.C (c m' j) *
          (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ (j + 1) := by
      intro m' hm'
      have hne : m ≠ m' := (Finset.ne_of_mem_erase hm').symm
      rw [map_mul, map_sum, map_prod, mul_assoc]
      have hpe : (∏ k ∈ S.erase m', evL ((Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k)) * invAll =
          (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m' := by
        have hm_in : m ∈ S.erase m' := Finset.mem_erase.mpr ⟨hne, hm⟩
        rw [← Finset.mul_prod_erase (S.erase m') _ hm_in]
        dsimp only [invAll]
        rw [← Finset.mul_prod_erase (S.erase m) _ hm']
        have herase_eq : (S.erase m').erase m = (S.erase m).erase m' := Finset.erase_right_comm
        rw [herase_eq]
        calc (evL ((Polynomial.X - Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) ^ e m) *
              ∏ k ∈ (S.erase m).erase m', evL ((Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k)) *
              (HahnSeries.single (-(e m : ℤ)) 1 *
                ((ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m' *
                ∏ k ∈ (S.erase m).erase m',
                  (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - k)))))⁻¹ ^ e k))
            = (evL ((Polynomial.X - Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) ^ e m) * HahnSeries.single (-(e m : ℤ)) 1) *
              (∏ k ∈ (S.erase m).erase m',
                (evL ((Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k) *
                  (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - k)))))⁻¹ ^ e k)) *
              (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m' := by
                rw [Finset.prod_mul_distrib]; ring
          _ = _ := by
              rw [hinv_m, Finset.prod_eq_one (fun k hk => hinv_other k (Finset.mem_of_mem_erase hk)),
                one_mul, one_mul]
      rw [hpe, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < e m' := Finset.mem_range.mp hj
      rw [map_mul, hevL_C, map_pow, hevL_lin, mul_assoc]
      congr 1
      have hne0 : ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))) ≠ 0 := by
        intro h0
        have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0
        rw [ofPS_coeff_zero, HahnSeries.coeff_zero] at hc
        simp only [map_add, PowerSeries.map_X, PowerSeries.map_C, PowerSeries.coeff_X, PowerSeries.coeff_C] at hc
        have h1 : (7 : ℤ_[7]) * (m - m') = 0 := PadicInt.coe_inj.mp (by simpa using hc)
        exact hne (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num)))
      have hem' : e m' = (e m' - 1 - j) + (j + 1) := by omega
      nth_rewrite 2 [hem']
      rw [pow_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hne0, one_pow, one_mul]
    have h1_sub : evL (∑ i ∈ Finset.range (e m),
          Polynomial.C (c m i) * (Polynomial.X - Polynomial.C ((7 * m : ℤ_[7]) : ℚ_[7])) ^ (e m - 1 - i) *
            ∏ k ∈ S.erase m, (Polynomial.X - Polynomial.C ((7 * k : ℤ_[7]) : ℚ_[7])) ^ e k) * invAll =
        ∑ j ∈ Finset.range (e m), HahnSeries.single (-((j + 1 : ℕ) : ℤ)) (c m j) := by
      rw [← Finset.sum_mul]; exact hm_term
    rw [h1_sub]
    congr 1
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl hm'_term
  -- Every term except `∑ j, single (-(j+1)) (c m j)` lies in `ofPSQ`, so its `(-1)` coeff is `0`!
  have hevL_ps : ∀ p : Polynomial ℚ_[7], ∃ P : PowerSeries ℚ_[7], evL p = ofPSQ P := by
    intro p
    induction p using Polynomial.induction_on' with
    | add p1 p2 ih1 ih2 =>
      rcases ih1 with ⟨P1, h1⟩; rcases ih2 with ⟨P2, h2⟩
      exact ⟨P1 + P2, by rw [map_add, h1, h2, map_add]⟩
    | monomial k a =>
      refine ⟨PowerSeries.C a * (PowerSeries.X + PowerSeries.C ((7 * m : ℤ_[7]) : ℚ_[7])) ^ k, ?_⟩
      rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, hevL_C, hevL_X]
      dsimp only [ofPSQ]
      rw [map_mul, map_pow, Stage4.ofPS_C]
  rcases hevL_ps q with ⟨Pq, hPq⟩
  have hother_ps : ∃ Poth : PowerSeries ℚ_[7],
      (∑ m' ∈ S.erase m, ∑ j ∈ Finset.range (e m'), HahnSeries.C (c m' j) *
        (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ (j + 1)) =
      ofPSQ Poth := by
    let u_of : ℤ_[7] → PowerSeries ℚ_[7] := fun m' =>
      if hm' : m' ∈ S.erase m then Classical.choose (hunit_other m' hm') else 0
    refine ⟨∑ m' ∈ S.erase m, ∑ j ∈ Finset.range (e m'), PowerSeries.C (c m' j) * (u_of m') ^ (j + 1), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun m' hm' => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hu : (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ =
        ofPSQ (u_of m') := by
      have h1 : u_of m' = Classical.choose (hunit_other m' hm') := dif_pos hm'
      rw [h1]; exact Classical.choose_spec (hunit_other m' hm')
    rw [hu]
    dsimp only [ofPSQ]
    rw [map_mul, map_pow, Stage4.ofPS_C]
  rcases hother_ps with ⟨Poth, hPoth⟩
  rw [hL_id, hPq, hPoth, add_mul, add_mul, HahnSeries.coeff_add, HahnSeries.coeff_add,
    ← map_mul, ← map_mul, ofPS_coeff_neg _ (by omega), ofPS_coeff_neg _ (by omega),
    zero_add, add_zero, Finset.sum_mul, HahnSeries.coeff_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [HahnSeries.coeff_single_mul, show (-1 : ℤ) - -((j + 1 : ℕ) : ℤ) = (j : ℤ) by omega,
    ofPS_coeff_nat, PowerSeries.coeff_map]
  rfl

/-- Direct application of `Ann7.res0_prod_invSubSevenMul_pow_mul_ofPS` to a decomposed function
`f_func = toFuncField d AQ7 / toFuncField d BQ7` on any disk `Q : Disk11`. -/
theorem Ann7.res0_fQ_pow_mul_ofPS {ι : Type*} (I : Finset ι) (Q_d : ι → Disk11) (m₁ m₀ : ι → ℤ_[7])
    (d : ℕ) (A B : Stage2.V d ℤ_[7]) (Q : Disk11)
    (uA uB : PowerSeries ℤ_[7])
    (huB : PadicInt.toZMod (PowerSeries.constantCoeff uB) ≠ 0)
    (hA : evalV_PS d A Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA)
    (hB : evalV_PS d B Q = (∏ k ∈ I.filter (fun k => Q_d k = Q), (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB)
    (r : ℕ) (ω : PowerSeries ℤ_[7]) :
    let IQ := I.filter (fun k => Q_d k = Q)
    let uBInv : PowerSeries ℤ_[7] := (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr huB)).unit⁻¹.1
    let fQ : Ann7 := (∏ k ∈ IQ, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) * Ann7.ofPS (uA * uBInv)
    let f_func : Stage2.QfFuncField ℚ_[7] :=
      Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) A) /
      Stage2.toFuncField d (Stage2.mapV d (algebraMap ℤ_[7] ℚ_[7]) B)
    let S_Q : Finset ℤ_[7] := IQ.image m₀
    Ann7.res0 (fQ ^ r * Ann7.ofPS ω) =
      ∑ m ∈ S_Q,
        (ptLaurentEmb Q m (f_func ^ r) *
          HahnSeries.ofPowerSeries ℤ ℚ_[7] (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m ω))).coeff (-1) := by
  intro IQ uBInv fQ f_func S_Q
  let e : ℤ_[7] → ℕ := fun m => r * (IQ.filter (fun k => m₀ k = m)).card
  let G : PowerSeries ℤ_[7] :=
    ((∏ k ∈ IQ, (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * (uA * uBInv)) ^ r * ω
  have hfQ_eq : fQ ^ r * Ann7.ofPS ω = (∏ m ∈ S_Q, Ann7.invSubSevenMul m ^ e m) * Ann7.ofPS G := by
    have hprod_split : (∏ k ∈ IQ, (Ann7.linSubSevenMul (m₁ k) * Ann7.invSubSevenMul (m₀ k))) =
        (∏ k ∈ IQ, Ann7.linSubSevenMul (m₁ k)) * (∏ k ∈ IQ, Ann7.invSubSevenMul (m₀ k)) :=
      Finset.prod_mul_distrib
    have hinv_grp : (∏ k ∈ IQ, Ann7.invSubSevenMul (m₀ k)) ^ r =
        ∏ m ∈ S_Q, Ann7.invSubSevenMul m ^ e m := by
      have hfib : (∏ k ∈ IQ, Ann7.invSubSevenMul (m₀ k)) =
          ∏ m ∈ S_Q, ∏ k ∈ IQ.filter (fun k => m₀ k = m), Ann7.invSubSevenMul (m₀ k) :=
        (Finset.prod_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem m₀ hk) _).symm
      rw [hfib, ← Finset.prod_pow]
      refine Finset.prod_congr rfl fun m _ => ?_
      have hconst : (∏ k ∈ IQ.filter (fun k => m₀ k = m), Ann7.invSubSevenMul (m₀ k)) =
          Ann7.invSubSevenMul m ^ (IQ.filter (fun k => m₀ k = m)).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hconst, ← pow_mul, mul_comm]
    dsimp only [fQ, G]
    have hprod_ps : (∏ k ∈ IQ, Ann7.linSubSevenMul (m₁ k)) =
        Ann7.ofPS (∏ k ∈ IQ, (PowerSeries.X - PowerSeries.C (7 * m₁ k))) := by
      rw [Ann7.ofPS_prod]; exact Finset.prod_congr rfl fun k _ => (Ann7.ofPS_X_sub_sevenMul (m₁ k)).symm
    rw [hprod_split, mul_assoc, mul_left_comm (∏ k ∈ IQ, Ann7.linSubSevenMul (m₁ k)),
      mul_pow, hinv_grp, mul_assoc, hprod_ps, ← Ann7.ofPS_mul, ← Ann7.ofPS_pow, ← Ann7.ofPS_mul]
  rw [hfQ_eq, Ann7.res0_prod_invSubSevenMul_pow_mul_ofPS S_Q e G]
  refine Finset.sum_congr rfl fun m hm => ?_
  -- Identify the local Laurent expansion of `f_func ^ r * ω` at `m`!
  let ofPSQ := HahnSeries.ofPowerSeries ℤ ℚ_[7]
  have huB_inv : uB * uBInv = 1 :=
    (PowerSeries.isUnit_iff_constantCoeff.mpr ((isUnit_iff_toZMod_ne_zero _).mpr huB)).mul_val_inv
  have hshift_prod : ∀ (n : ι → ℤ_[7]),
      shiftPS m (∏ k ∈ IQ, (PowerSeries.X - PowerSeries.C (7 * n k))) =
        ∏ k ∈ IQ, (PowerSeries.X + PowerSeries.C (7 * (m - n k))) := fun n => by
    rw [map_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [map_sub, shiftPS_X, shiftPS_C, add_sub_assoc, ← map_sub, ← mul_sub]
  have hpt_f : ptLaurentEmb Q m f_func =
      ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d A Q))) /
      ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (evalV_PS d B Q))) := by
    dsimp only [f_func]
    rw [map_div₀, ptLaurentEmb_toFuncField_Z7, ptLaurentEmb_toFuncField_Z7,
      shiftPS_evalV_PS, shiftPS_evalV_PS]
    have hz_ne : (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS))) ^ d ≠ 0 := by
      have hz0 : PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m (diskSpec Q).zPS) ≠ 0 := by
        intro h0
        have h1 : shiftPS m (diskSpec Q).zPS = 0 := by
          apply PowerSeries.ext; intro k
          exact PadicInt.coe_inj.mp (by simpa using congrArg (PowerSeries.coeff k) h0)
        have h2 := congrArg (shiftPS (-m)) h1
        rw [shiftPS_neg_cancel, map_zero] at h2
        have h3 := congrArg (PowerSeries.map PadicInt.toZMod) h2
        rw [map_zero] at h3
        exact disk_yz_not_proportional_mod7 Q 0 1 (Or.inr one_ne_zero)
          (by simp [h3])
      exact pow_ne_zero d (fun h0 => hz0 (ofPS_injective (by rwa [map_zero])))
    exact div_div_div_cancel_right₀ hz_ne _ _
  have hB_grp : ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
      (shiftPS m (∏ k ∈ IQ, (PowerSeries.X - PowerSeries.C (7 * m₀ k))))) ^ r =
      HahnSeries.single (e m : ℤ) (1 : ℚ_[7]) *
      ∏ m' ∈ S_Q.erase m,
        (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
          (PowerSeries.X + PowerSeries.C (7 * (m - m'))))) ^ e m' := by
    rw [hshift_prod m₀]
    have hfib : (∏ k ∈ IQ, (PowerSeries.X + PowerSeries.C (7 * (m - m₀ k)))) =
        ∏ m' ∈ S_Q, ∏ k ∈ IQ.filter (fun k => m₀ k = m'), (PowerSeries.X + PowerSeries.C (7 * (m - m₀ k))) :=
      (Finset.prod_fiberwise_of_maps_to (fun k hk => Finset.mem_image_of_mem m₀ hk) _).symm
    rw [hfib, map_prod, map_prod, ← Finset.prod_pow, ← Finset.mul_prod_erase S_Q _ hm]
    congr 1
    · have hself : (∏ k ∈ IQ.filter (fun k => m₀ k = m),
          (PowerSeries.X + PowerSeries.C (7 * (m - m₀ k)))) =
          PowerSeries.X ^ (IQ.filter (fun k => m₀ k = m)).card := by
        rw [← Finset.prod_const]
        refine Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2, sub_self, mul_zero, map_zero, add_zero]
      rw [hself, map_pow, PowerSeries.map_X, map_pow, HahnSeries.ofPowerSeries_X, ← pow_mul,
        mul_comm, HahnSeries.single_pow]; simp [e]
    · refine Finset.prod_congr rfl fun m' _ => ?_
      have hconst : (∏ k ∈ IQ.filter (fun k => m₀ k = m'),
          (PowerSeries.X + PowerSeries.C (7 * (m - m₀ k)))) =
          (PowerSeries.X + PowerSeries.C (7 * (m - m'))) ^ (IQ.filter (fun k => m₀ k = m')).card := by
        rw [← Finset.prod_const]
        exact Finset.prod_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
      rw [hconst, map_pow, map_pow, ← pow_mul, mul_comm _ r]
  have huB_L : ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m uB)) *
      ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (shiftPS m uBInv)) = 1 := by
    rw [← map_mul, ← map_mul, ← map_mul, huB_inv, map_one, map_one, map_one]
  have hinv_grp : (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
      (shiftPS m (∏ k ∈ IQ, (PowerSeries.X - PowerSeries.C (7 * m₀ k))))) ^ r)⁻¹ =
      HahnSeries.single (-(e m : ℤ)) (1 : ℚ_[7]) *
      ∏ m' ∈ S_Q.erase m,
        (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
          (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m' := by
    apply inv_eq_of_mul_eq_one_right
    rw [hB_grp]
    calc (HahnSeries.single (e m : ℤ) (1 : ℚ_[7]) *
          ∏ m' ∈ S_Q.erase m, (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m'))))) ^ e m') *
          (HahnSeries.single (-(e m : ℤ)) (1 : ℚ_[7]) *
          ∏ m' ∈ S_Q.erase m, (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m')
        = (HahnSeries.single (e m : ℤ) (1 : ℚ_[7]) * HahnSeries.single (-(e m : ℤ)) 1) *
          ∏ m' ∈ S_Q.erase m, ((ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m'))))) ^ e m' *
            (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m') := by
            rw [Finset.prod_mul_distrib]; ring
      _ = 1 := by
          rw [HahnSeries.single_mul_single, add_neg_cancel, mul_one, HahnSeries.single_zero_one, one_mul]
          refine Finset.prod_eq_one fun m' hm' => ?_
          rw [← mul_pow, mul_inv_cancel₀, one_pow]
          intro h0
          have hc := congrArg (fun s : LaurentSeries ℚ_[7] => s.coeff 0) h0
          rw [ofPS_coeff_zero, HahnSeries.coeff_zero] at hc
          simp only [map_add, PowerSeries.map_X, PowerSeries.map_C, PowerSeries.coeff_X, PowerSeries.coeff_C] at hc
          have h1 : (7 : ℤ_[7]) * (m - m') = 0 := PadicInt.coe_inj.mp (by simpa using hc)
          exact (Finset.ne_of_mem_erase hm') (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left (by norm_num))).symm
  congr 1
  let ψ : PowerSeries ℤ_[7] →+* LaurentSeries ℚ_[7] :=
    ofPSQ.comp ((PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])).comp (shiftPS m))
  have huB_inv_eq : (ψ uB ^ r)⁻¹ = ψ uBInv ^ r := by
    apply inv_eq_of_mul_eq_one_right
    rw [← mul_pow]; exact (by simpa [ψ] using huB_L : ψ uB * ψ uBInv = 1).symm ▸ one_pow r
  have hinv_grp' : (ψ (∏ k ∈ IQ, (PowerSeries.X - PowerSeries.C (7 * m₀ k))) ^ r)⁻¹ =
      HahnSeries.single (-(e m : ℤ)) (1 : ℚ_[7]) *
      ∏ m' ∈ S_Q.erase m,
        (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7])
          (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m' := hinv_grp
  rw [map_pow, hpt_f, hA, hB]
  change (HahnSeries.single (-(e m : ℤ)) (1 : ℚ_[7]) *
      ∏ m' ∈ S_Q.erase m, (ofPSQ (PowerSeries.map (algebraMap ℤ_[7] ℚ_[7]) (PowerSeries.X + PowerSeries.C (7 * (m - m')))))⁻¹ ^ e m') *
      ψ (((∏ k ∈ IQ, (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * (uA * uBInv)) ^ r * ω) =
    (ψ ((∏ k ∈ IQ, (PowerSeries.X - PowerSeries.C (7 * m₁ k))) * uA) /
     ψ ((∏ k ∈ IQ, (PowerSeries.X - PowerSeries.C (7 * m₀ k))) * uB)) ^ r * ψ ω
  rw [← hinv_grp', map_mul ψ, map_pow ψ, map_mul ψ, map_mul ψ, map_mul ψ, map_mul ψ,
    div_pow, mul_pow, mul_pow, mul_pow, mul_pow, div_eq_mul_inv, mul_inv, huB_inv_eq]
  ring


end BdmtvSplitCartan13.Stage4
