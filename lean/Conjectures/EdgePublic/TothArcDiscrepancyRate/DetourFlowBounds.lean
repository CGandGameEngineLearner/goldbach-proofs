import Mathlib
import Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy

namespace Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowBounds

open Finset
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TorusModel
open Conjectures.EdgePublic.TothArcDiscrepancyRate.LatticeNashFlows
open Conjectures.EdgePublic.TothArcDiscrepancyRate.TreeSparsity
  (ZPt linfDist boxZ linfDist_self linfDist_comm linfDist_triangle mem_boxZ_iff card_boxZ)
open Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowEnergy

/-!
# Section 4.2 Bounds: Pointwise Near/Far Bounds, `Z_edge` Moment (eq 12), and Cutoff Error (eq 13)

Pure Mathlib finite-sum formalization importing `DetourFlowEnergy`:
1. Dyadic shell sums, weighted Cauchy-Schwarz, and discrete integration by parts on `X d l`.
2. Near/far pointwise bounds for `detourUnitFlow` and `Z_edge` second moment (eq 12).
3. Divergence cutoff error (eq 13) and helper bounds for `torusDetourFlow`.
-/

/-! ## Section 1: Dyadic Shell Sums, Weighted Cauchy-Schwarz, and Torus Integration by Parts -/

lemma sum_boxZ_outer_sq_le {d : ℕ} (hd : 3 ≤ d) (z₀ : ZPt d)
    (F : Finset (ZPt d)) (R : ℕ) :
    ∑ x ∈ F.filter (fun x => R ≤ linfDist z₀ x),
        (1 + (linfDist z₀ x : ℝ)) ^ (2 - 2 * (d : ℝ)) ≤
      (4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * (1 + (R : ℝ)) ^ (2 - (d : ℝ)) := by
  set k₀ := Nat.log 2 (1 + R)
  set K := max k₀ (F.sup (fun x => Nat.log 2 (1 + linfDist z₀ x)))
  let layer : ℕ → Finset (ZPt d) := fun k =>
    F.filter (fun x => 2 ^ k ≤ 1 + linfDist z₀ x ∧ 1 + linfDist z₀ x < 2 ^ (k + 1))
  have hcover : F.filter (fun x => R ≤ linfDist z₀ x) ⊆ (Icc k₀ K).biUnion layer := fun x hx => by
    rcases mem_filter.mp hx with ⟨hxF, hge⟩
    set k := Nat.log 2 (1 + linfDist z₀ x)
    exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨Nat.log_mono_right (by omega),
      le_trans (le_sup (f := fun y => Nat.log 2 (1 + linfDist z₀ y)) hxF) (le_max_right _ _)⟩,
      mem_filter.mpr ⟨hxF, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩⟩
  let q : ℝ := (2 : ℝ) ^ (2 - (d : ℝ))
  have hd3 : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hq_le : q ≤ 1 / 2 := by
    dsimp only [q]
    rw [show (2 : ℝ) - (d : ℝ) = -(((d - 2 : ℕ) : ℝ)) by
          rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, ← one_div, ← one_div_pow]
    exact le_trans (pow_le_pow_of_le_one (by positivity) (by norm_num) (show 1 ≤ d - 2 by omega)) (by norm_num)
  have hlayer : ∀ k : ℕ,
      ∑ x ∈ layer k, (1 + (linfDist z₀ x : ℝ)) ^ (2 - 2 * (d : ℝ)) ≤ (4 : ℝ) ^ d * q ^ k := fun k => by
    have hterm : ∀ x ∈ layer k,
        (1 + (linfDist z₀ x : ℝ)) ^ (2 - 2 * (d : ℝ)) ≤ ((2 : ℝ) ^ k) ^ (2 - 2 * (d : ℝ)) := fun x hx =>
      Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (mem_filter.mp hx).2.1) (by linarith)
    calc ∑ x ∈ layer k, (1 + (linfDist z₀ x : ℝ)) ^ (2 - 2 * (d : ℝ))
        ≤ ((layer k).card : ℝ) * ((2 : ℝ) ^ k) ^ (2 - 2 * (d : ℝ)) := by simpa using sum_le_sum hterm
      _ ≤ ((4 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d) * ((2 : ℝ) ^ k) ^ (2 - 2 * (d : ℝ)) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast card_boxZ_dyadic_layer z₀ F k)
            (Real.rpow_nonneg (by positivity) _)
      _ = (4 : ℝ) ^ d * q ^ k := by
          rw [mul_assoc, ← Real.rpow_natCast ((2 : ℝ) ^ k) d, ← Real.rpow_add (by positivity),
            show (d : ℝ) + (2 - 2 * (d : ℝ)) = 2 - (d : ℝ) by ring]
          congr 1; dsimp only [q]
          rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_mul (by norm_num),
            ← Real.rpow_natCast ((2 : ℝ) ^ (2 - (d : ℝ))) k, ← Real.rpow_mul (by norm_num), mul_comm]
  have hIcc : ∑ k ∈ Icc k₀ K, q ^ k = q ^ k₀ * ∑ j ∈ range (K - k₀ + 1), q ^ j := by
    have hbij : Icc k₀ K = (range (K - k₀ + 1)).image (fun j => k₀ + j) := by
      ext k; simp only [mem_Icc, mem_image, mem_range]
      exact ⟨fun ⟨h1, h2⟩ => ⟨k - k₀, by omega, by omega⟩, fun ⟨j, hj, hkj⟩ => by omega⟩
    rw [hbij, sum_image (fun _ _ _ _ h => Nat.add_left_cancel h)]; simp_rw [pow_add]; rw [← mul_sum]
  have hqk0 : q ^ k₀ ≤ (2 : ℝ) ^ (d - 2) * (1 + (R : ℝ)) ^ (2 - (d : ℝ)) := by
    have hgt : 1 + R < 2 ^ (k₀ + 1) := Nat.lt_pow_succ_log_self (by norm_num) (1 + R)
    have hleR : (1 + (R : ℝ)) / 2 ≤ (2 : ℝ) ^ k₀ := by
      have : (1 + (R : ℝ)) ≤ 2 * (2 : ℝ) ^ k₀ := by exact_mod_cast (show 1 + R ≤ 2 * 2 ^ k₀ by rw [pow_succ'] at hgt; omega)
      linarith
    have hp := Real.rpow_le_rpow_of_nonpos (z := 2 - (d : ℝ)) (by positivity) hleR (by linarith)
    have hlhs : q ^ k₀ = ((2 : ℝ) ^ k₀) ^ (2 - (d : ℝ)) := by
      dsimp only [q]
      rw [← Real.rpow_natCast _ k₀, ← Real.rpow_mul (by norm_num),
        ← Real.rpow_natCast (2 : ℝ) k₀, ← Real.rpow_mul (by norm_num), mul_comm]
    have hrhs : ((1 + (R : ℝ)) / 2) ^ (2 - (d : ℝ)) = (2 : ℝ) ^ (d - 2) * (1 + (R : ℝ)) ^ (2 - (d : ℝ)) := by
      rw [Real.div_rpow (by positivity) (by norm_num)]
      rw [show (2 : ℝ) ^ (2 - (d : ℝ)) = ((2 : ℝ) ^ (d - 2))⁻¹ by
        rw [show (2 : ℝ) - (d : ℝ) = -(((d - 2 : ℕ) : ℝ)) by
              rw [Nat.cast_sub (by omega : 2 ≤ d), Nat.cast_ofNat]; ring,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast], div_inv_eq_mul, mul_comm]
    rw [hlhs, ← hrhs]; exact hp
  have hqsum : ∑ j ∈ range (K - k₀ + 1), q ^ j ≤ 2 :=
    (geom_sum_le_of_le (by positivity) (by linarith) _).trans (by rw [div_le_iff₀ (by linarith)]; linarith)
  calc ∑ x ∈ F.filter (fun x => R ≤ linfDist z₀ x), (1 + (linfDist z₀ x : ℝ)) ^ (2 - 2 * (d : ℝ))
      ≤ ∑ x ∈ (Icc k₀ K).biUnion layer, (1 + (linfDist z₀ x : ℝ)) ^ (2 - 2 * (d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Real.rpow_nonneg (by positivity) _)
    _ ≤ ∑ k ∈ Icc k₀ K, ∑ x ∈ layer k, (1 + (linfDist z₀ x : ℝ)) ^ (2 - 2 * (d : ℝ)) :=
        sum_biUnion_le_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
    _ ≤ ∑ k ∈ Icc k₀ K, (4 : ℝ) ^ d * q ^ k := sum_le_sum (fun k _ => hlayer k)
    _ = (4 : ℝ) ^ d * (q ^ k₀ * ∑ j ∈ range (K - k₀ + 1), q ^ j) := by rw [← mul_sum, hIcc]
    _ ≤ (4 : ℝ) ^ d * (q ^ k₀ * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hqsum (by positivity)) (by positivity)
    _ ≤ (4 : ℝ) ^ d * ((2 : ℝ) ^ (d - 2) * (1 + (R : ℝ)) ^ (2 - (d : ℝ)) * 2) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqk0 (by norm_num)) (by positivity)
    _ = (4 : ℝ) ^ d * (2 : ℝ) ^ (d - 1) * (1 + (R : ℝ)) ^ (2 - (d : ℝ)) := by
        rw [show (4 : ℝ) ^ d * ((2 : ℝ) ^ (d - 2) * (1 + (R : ℝ)) ^ (2 - (d : ℝ)) * 2) =
            (4 : ℝ) ^ d * ((2 : ℝ) ^ (d - 2) * 2) * (1 + (R : ℝ)) ^ (2 - (d : ℝ)) by ring,
          ← pow_succ, show d - 2 + 1 = d - 1 by omega]

lemma sum_boxZ_inner_two_le {d : ℕ} (hd : 3 ≤ d) (z₀ : ZPt d)
    (F : Finset (ZPt d)) (R : ℕ) :
    ∑ x ∈ F.filter (fun x => linfDist z₀ x ≤ R), (1 + (linfDist z₀ x : ℝ)) ^ (2 - (d : ℝ)) ≤
      2 * (4 : ℝ) ^ d * (1 + (R : ℝ)) ^ 2 := by
  set K := Nat.log 2 (1 + R)
  have hK_le : 2 ^ K ≤ 1 + R := Nat.pow_log_le_self 2 (by omega)
  let layer : ℕ → Finset (ZPt d) := fun k =>
    F.filter (fun x => 2 ^ k ≤ 1 + linfDist z₀ x ∧ 1 + linfDist z₀ x < 2 ^ (k + 1))
  have hcover : F.filter (fun x => linfDist z₀ x ≤ R) ⊆ (range (K + 1)).biUnion layer := fun x hx => by
    rcases mem_filter.mp hx with ⟨hxF, hle⟩
    set k := Nat.log 2 (1 + linfDist z₀ x)
    have hkK : k < K + 1 := by have : k ≤ K := Nat.log_mono_right (by omega); omega
    exact mem_biUnion.mpr ⟨k, mem_range.mpr hkK, mem_filter.mpr ⟨hxF,
      Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) _⟩⟩
  have hd2 : (2 : ℝ) - (d : ℝ) ≤ 0 := by have : (3 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd); linarith
  calc ∑ x ∈ F.filter (fun x => linfDist z₀ x ≤ R), (1 + (linfDist z₀ x : ℝ)) ^ (2 - (d : ℝ))
      ≤ ∑ x ∈ (range (K + 1)).biUnion layer, (1 + (linfDist z₀ x : ℝ)) ^ (2 - (d : ℝ)) :=
        sum_le_sum_of_subset_of_nonneg hcover (fun _ _ _ => Real.rpow_nonneg (by positivity) _)
    _ ≤ ∑ k ∈ range (K + 1), ∑ x ∈ layer k, (1 + (linfDist z₀ x : ℝ)) ^ (2 - (d : ℝ)) :=
        sum_biUnion_le_nonneg (fun _ => Real.rpow_nonneg (by positivity) _)
    _ ≤ ∑ k ∈ range (K + 1), (4 : ℝ) ^ d * (4 : ℝ) ^ k := sum_le_sum (fun k _ => by
        have hterm : ∀ x ∈ layer k,
            (1 + (linfDist z₀ x : ℝ)) ^ (2 - (d : ℝ)) ≤ ((2 : ℝ) ^ k) ^ (2 - (d : ℝ)) := fun x hx =>
          Real.rpow_le_rpow_of_nonpos (by positivity) (by exact_mod_cast (mem_filter.mp hx).2.1) hd2
        calc ∑ x ∈ layer k, (1 + (linfDist z₀ x : ℝ)) ^ (2 - (d : ℝ))
            ≤ ((layer k).card : ℝ) * ((2 : ℝ) ^ k) ^ (2 - (d : ℝ)) := by simpa using sum_le_sum hterm
          _ ≤ ((4 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d) * ((2 : ℝ) ^ k) ^ (2 - (d : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast card_boxZ_dyadic_layer z₀ F k)
                (Real.rpow_nonneg (by positivity) _)
          _ = (4 : ℝ) ^ d * (4 : ℝ) ^ k := by
              rw [mul_assoc, ← Real.rpow_natCast ((2 : ℝ) ^ k) d, ← Real.rpow_add (by positivity),
                show (d : ℝ) + (2 - (d : ℝ)) = (2 : ℝ) by ring, Real.rpow_two,
                ← pow_mul, mul_comm k 2, pow_mul]; norm_num)
    _ = (4 : ℝ) ^ d * ∑ k ∈ range (K + 1), (4 : ℝ) ^ k := (mul_sum _ _ _).symm
    _ ≤ (4 : ℝ) ^ d * (2 * (4 : ℝ) ^ K) := mul_le_mul_of_nonneg_left (sum_geom_ge_two (by norm_num) K) (by positivity)
    _ ≤ 2 * (4 : ℝ) ^ d * (1 + (R : ℝ)) ^ 2 := by
        have h4K : (4 : ℝ) ^ K = ((2 : ℝ) ^ K) ^ 2 := by
          rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, mul_comm 2 K, pow_mul]
        have hKR := pow_le_pow_left₀ (by positivity) (by exact_mod_cast hK_le : (2 : ℝ) ^ K ≤ 1 + (R : ℝ)) 2
        rw [h4K]; have h4 : (0 : ℝ) ≤ (4 : ℝ) ^ d := by positivity
        nlinarith

lemma weighted_cs {ι : Type*} (s : Finset ι) (w a b : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (ha : ∀ i ∈ s, 0 ≤ a i) (hb : ∀ i ∈ s, 0 ≤ b i) :
    ∑ i ∈ s, w i * (a i * b i) ≤
      Real.sqrt (∑ i ∈ s, w i * (a i) ^ 2) * Real.sqrt (∑ i ∈ s, w i * (b i) ^ 2) := by
  have h1 : ∑ i ∈ s, w i * (a i * b i) =
      ∑ i ∈ s, (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i) :=
    sum_congr rfl (fun i hi => by
      have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i hi)
      calc w i * (a i * b i) = (Real.sqrt (w i) * Real.sqrt (w i)) * (a i * b i) := by rw [hsq]
        _ = (Real.sqrt (w i) * a i) * (Real.sqrt (w i) * b i) := by ring)
  have h2 : ∑ i ∈ s, (Real.sqrt (w i) * a i) ^ 2 = ∑ i ∈ s, w i * (a i) ^ 2 :=
    sum_congr rfl (fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)])
  have h3 : ∑ i ∈ s, (Real.sqrt (w i) * b i) ^ 2 = ∑ i ∈ s, w i * (b i) ^ 2 :=
    sum_congr rfl (fun i hi => by rw [mul_pow, Real.sq_sqrt (hw i hi)])
  have hcs := sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (w i) * a i) (fun i => Real.sqrt (w i) * b i)
  rw [h2, h3] at hcs
  have hnn : 0 ≤ ∑ i ∈ s, w i * (a i * b i) := sum_nonneg (fun i hi => mul_nonneg (hw i hi) (mul_nonneg (ha i hi) (hb i hi)))
  have hsqA : 0 ≤ ∑ i ∈ s, w i * (a i) ^ 2 := sum_nonneg (fun i hi => mul_nonneg (hw i hi) (sq_nonneg _))
  rw [← Real.sqrt_mul hsqA, ← Real.sqrt_sq hnn, h1]
  exact Real.sqrt_le_sqrt hcs

lemma weighted_cs_ite {Ω : Type*} [Fintype Ω] (w a b : Ω → ℝ) (G : Ω → Prop) [DecidablePred G]
    (hw : ∀ ω, 0 ≤ w ω) (ha : ∀ ω, 0 ≤ a ω) (hb : ∀ ω, 0 ≤ b ω) :
    ∑ ω : Ω, w ω * (if G ω then a ω * b ω else 0) ≤
      Real.sqrt (∑ ω : Ω, w ω * (if G ω then (a ω) ^ 2 else 0)) *
        Real.sqrt (∑ ω : Ω, w ω * (if G ω then (b ω) ^ 2 else 0)) := by
  have hrew : ∑ ω : Ω, w ω * (if G ω then a ω * b ω else 0) =
      ∑ ω : Ω, w ω * ((if G ω then a ω else 0) * (if G ω then b ω else 0)) :=
    sum_congr rfl (fun ω _ => by split_ifs <;> ring)
  have hA : ∑ ω : Ω, w ω * (if G ω then a ω else 0) ^ 2 =
      ∑ ω : Ω, w ω * (if G ω then (a ω) ^ 2 else 0) :=
    sum_congr rfl (fun ω _ => by split_ifs <;> ring)
  have hB : ∑ ω : Ω, w ω * (if G ω then b ω else 0) ^ 2 =
      ∑ ω : Ω, w ω * (if G ω then (b ω) ^ 2 else 0) :=
    sum_congr rfl (fun ω _ => by split_ifs <;> ring)
  rw [hrew, ← hA, ← hB]
  exact weighted_cs univ w (fun ω => if G ω then a ω else 0) (fun ω => if G ω then b ω else 0)
    (fun ω _ => hw ω) (fun ω _ => by split_ifs; exact ha ω; exact le_rfl)
    (fun ω _ => by split_ifs; exact hb ω; exact le_rfl)

lemma divTorus_mul_sum_eq (d l : ℕ) (J : X d l × Fin d → ℝ) (Y : X d l → ℝ) :
    ∑ x : X d l, divTorus d (l + 3) J x * Y x =
      ∑ x : X d l, ∑ j : Fin d, J (x, j) * (Y x - Y (x + eVecT d (l + 3) j)) := by
  unfold divTorus
  simp_rw [sum_mul, sub_mul]
  rw [sum_comm]
  have hshift : ∀ j : Fin d,
      ∑ x : X d l, (J (x, j) * Y x - J (x - eVecT d (l + 3) j, j) * Y x) =
      ∑ x : X d l, J (x, j) * (Y x - Y (x + eVecT d (l + 3) j)) := fun j => by
    rw [sum_sub_distrib]
    have h2 : ∑ x : X d l, J (x - eVecT d (l + 3) j, j) * Y x =
        ∑ x : X d l, J (x, j) * Y (x + eVecT d (l + 3) j) := by
      let eqv : X d l ≃ X d l := Equiv.addRight (eVecT d (l + 3) j)
      rw [← Equiv.sum_comp eqv]
      refine sum_congr rfl (fun x _ => ?_)
      simp [eqv, add_sub_cancel_right]
    rw [h2, ← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => by ring)
  simp_rw [hshift]; rw [sum_comm]

lemma abs_sum_divTorus_mul_le (d l : ℕ) (B : Finset (X d l)) (J : X d l × Fin d → ℝ) (Y : X d l → ℝ)
    (hsupp : ∀ e : X d l × Fin d, J e ≠ 0 → e.1 ∉ B ∧ e.1 + eVecT d (l + 3) e.2 ∉ B) :
    |∑ x : X d l, divTorus d (l + 3) J x * Y x| ≤
      Real.sqrt (∑ e : X d l × Fin d, (J e) ^ 2) * Real.sqrt (fineHoleDirichlet d l B Y) := by
  rw [divTorus_mul_sum_eq]
  let g : X d l × Fin d → ℝ := fun e =>
    if e.1 ∉ B ∧ e.1 + eVecT d (l + 3) e.2 ∉ B then Y e.1 - Y (e.1 + eVecT d (l + 3) e.2) else 0
  have hprod : ∑ x : X d l, ∑ j : Fin d, J (x, j) * (Y x - Y (x + eVecT d (l + 3) j)) =
      ∑ e : X d l × Fin d, J e * g e := by
    rw [Fintype.sum_prod_type]
    refine sum_congr rfl (fun x _ => sum_congr rfl (fun j _ => ?_))
    dsimp only [g]
    by_cases hJ : J (x, j) = 0
    · simp [hJ]
    · have hok := hsupp (x, j) hJ; simp [hok]
  have hg_sq : ∑ e : X d l × Fin d, (g e) ^ 2 = fineHoleDirichlet d l B Y := by
    rw [Fintype.sum_prod_type]; unfold fineHoleDirichlet
    exact sum_congr rfl (fun x _ => sum_congr rfl (fun j _ => by dsimp only [g]; split_ifs <;> ring))
  rw [hprod]
  have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (X d l × Fin d)) J g
  rw [hg_sq] at hcs
  rw [← Real.sqrt_mul (sum_nonneg (fun _ _ => sq_nonneg _)), ← Real.sqrt_sq (abs_nonneg _), sq_abs]
  exact Real.sqrt_le_sqrt hcs

/-! ## Section 2: Pointwise Near/Far Bounds and `Z_edge` Second Moment (eq 12) -/

noncomputable def C_near (d : ℕ) : ℝ :=
  ((d : ℝ) * ((32 * d + 7 : ℕ) : ℝ) ^ d) * C_flow d * ((16 * d + 4 : ℕ) : ℝ) ^ (d - 1) +
    (LatticeNash.L_star d : ℝ) * ((1 + LatticeNash.M_star d : ℕ) : ℝ) ^ (d - 1)

lemma C_near_pos {d : ℕ} (_hd : 3 ≤ d) : 0 < C_near d := by
  unfold C_near; have := C_flow_pos d; positivity

theorem detourUnitFlow_near_bound {d l A : ℕ} (hd : 3 ≤ d) (hA : A0 d ≤ A)
    (x : X d l) (B : Finset (X d l)) (hreg : isRegularAt d l A x B)
    {y : ZPt d} (_hyA : y ∈ boxZ d 0 A)
    {e : ZPt d × Fin d} (he : linfDist 0 e.1 ≤ 4 * A) :
    |detourUnitFlow d (by omega) (liftBlocked d l x B) y e| ≤
      C_near d * (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ)) := by
  classical
  set BL := liftBlocked d l x B
  have hbase_pos : (0 : ℝ) < 1 + (linfDist e.1 y : ℝ) := by positivity
  have hd_nonpos : (1 : ℝ) - (d : ℝ) ≤ 0 := by have : (3 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd); linarith
  have hpush : |pushDetourFlow d (by omega) BL (orthantFlow d y) e| ≤
      (((d : ℝ) * ((32 * d + 7 : ℕ) : ℝ) ^ d) * C_flow d * ((16 * d + 4 : ℕ) : ℝ) ^ (d - 1)) *
        (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ)) := by
    let NearE : Finset (ZPt d × Fin d) := boxZ d e.1 (16 * d + 3) ×ˢ (univ : Finset (Fin d))
    have hsub : contribEdges d BL e ⊆ NearE := fun e' he' => by
      rw [contribEdges, mem_product] at he'
      refine mem_product.mpr ⟨(mem_boxZ_iff _ _ _).mpr ?_, mem_univ e'.2⟩
      rcases mem_union.mp he'.1 with h1 | h2
      · have := (mem_boxZ_iff e.1 e'.1 1).mp h1; omega
      · rcases mem_biUnion.mp h2 with ⟨H, hHf, hw_bi⟩
        rcases mem_filter.mp hHf with ⟨hH, q, hq, hqe⟩
        rcases (HoleDetour.mem_outerBdry_iff H q).mp hq with ⟨_, u, huH, huq⟩
        rcases mem_biUnion.mp hw_bi with ⟨w, hwH, hwe'⟩
        have hwe'1 : linfDist w e'.1 ≤ 1 := (mem_boxZ_iff w e'.1 1).mp hwe'
        have huq1 : linfDist u q ≤ 1 := HoleDetour.l1Adj_linfDist huq
        have hue1 : linfDist u e.1 ≤ 2 := (linfDist_triangle u q e.1).trans (by omega)
        have h0u : linfDist 0 u ≤ 10 * A := by
          have htri := linfDist_triangle 0 e.1 u; rw [linfDist_comm e.1 u] at htri
          unfold A0 at hA; omega
        have huw : linfDist u w ≤ 16 * d :=
          (regular_filled_diam_le hd hA x B hreg H hH).1 ⟨u, huH, h0u⟩ u huH w hwH
        have h1 := linfDist_triangle e.1 u w; have h2 := linfDist_triangle e.1 w e'.1
        rw [linfDist_comm e.1 u] at h1; omega
    have hterm : ∀ e' ∈ contribEdges d BL e,
        |orthantFlow d y e' * pathFlow d (detourPath d (by omega) BL e') e| ≤
          (C_flow d * ((16 * d + 4 : ℕ) : ℝ) ^ (d - 1)) * (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ)) := fun e' he' => by
      have hdist_ee' : linfDist e.1 e'.1 ≤ 16 * d + 3 := (mem_boxZ_iff _ _ _).mp (mem_product.mp (hsub he')).1
      have hdist_rel : 1 + linfDist e.1 y ≤ (16 * d + 4) * (1 + linfDist e'.1 y) := by
        have := linfDist_triangle e.1 e'.1 y; nlinarith
      have hrpow_le : (1 + (linfDist e'.1 y : ℝ)) ^ (1 - (d : ℝ)) ≤
          ((16 * d + 4 : ℕ) : ℝ) ^ (d - 1) * (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ)) := by
        have hleR : (1 + (linfDist e.1 y : ℝ)) / ((16 * d + 4 : ℕ) : ℝ) ≤ 1 + (linfDist e'.1 y : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          have : (1 + (linfDist e.1 y : ℝ)) ≤ ((16 * d + 4 : ℕ) : ℝ) * (1 + (linfDist e'.1 y : ℝ)) := by exact_mod_cast hdist_rel
          linarith
        have hp := Real.rpow_le_rpow_of_nonpos (z := 1 - (d : ℝ)) (by positivity) hleR hd_nonpos
        rw [Real.div_rpow (by positivity) (by positivity)] at hp
        have hinv : ((16 * d + 4 : ℕ) : ℝ) ^ (1 - (d : ℝ)) = (((16 * d + 4 : ℕ) : ℝ) ^ (d - 1))⁻¹ := by
          rw [show (1 : ℝ) - (d : ℝ) = -(((d - 1 : ℕ) : ℝ)) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring,
            Real.rpow_neg (by positivity), Real.rpow_natCast]
        rw [hinv, div_inv_eq_mul, mul_comm] at hp; exact hp
      rw [abs_mul]
      have hpf := abs_pathFlow_le_one_of_nodup _ (detourPath_spec d (by omega) BL e').1 e
      have hof : |orthantFlow d y e'| ≤ C_flow d * (1 + (linfDist e'.1 y : ℝ)) ^ (1 - (d : ℝ)) :=
        abs_orthantFlow_le (by omega : 1 ≤ d) y e'
      calc |orthantFlow d y e'| * |pathFlow d (detourPath d (by omega) BL e') e|
          ≤ |orthantFlow d y e'| * 1 := mul_le_mul_of_nonneg_left hpf (abs_nonneg _)
        _ ≤ C_flow d * (1 + (linfDist e'.1 y : ℝ)) ^ (1 - (d : ℝ)) := by linarith
        _ ≤ C_flow d * (((16 * d + 4 : ℕ) : ℝ) ^ (d - 1) * (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ))) :=
            mul_le_mul_of_nonneg_left hrpow_le (le_of_lt (C_flow_pos d))
        _ = _ := by ring
    have hcard_le : ((contribEdges d BL e).card : ℝ) ≤ (d : ℝ) * ((32 * d + 7 : ℕ) : ℝ) ^ d := by
      have hc : (contribEdges d BL e).card ≤ (32 * d + 7) ^ d * d := by
        calc (contribEdges d BL e).card ≤ NearE.card := card_le_card hsub
          _ = (32 * d + 7) ^ d * d := by
              dsimp only [NearE]; rw [card_product, card_boxZ, card_univ, Fintype.card_fin]
              rw [show 2 * (16 * d + 3) + 1 = 32 * d + 7 by omega]
      have hcR : ((contribEdges d BL e).card : ℝ) ≤ ((32 * d + 7 : ℕ) : ℝ) ^ d * (d : ℝ) := by exact_mod_cast hc
      linarith
    calc |pushDetourFlow d (by omega) BL (orthantFlow d y) e|
        ≤ ∑ e' ∈ contribEdges d BL e,
            |orthantFlow d y e' * pathFlow d (detourPath d (by omega) BL e') e| := abs_sum_le_sum_abs _ _
      _ ≤ ((contribEdges d BL e).card : ℝ) *
            ((C_flow d * ((16 * d + 4 : ℕ) : ℝ) ^ (d - 1)) * (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ))) := by
          simpa using sum_le_sum hterm
      _ ≤ ((d : ℝ) * ((32 * d + 7 : ℕ) : ℝ) ^ d) *
            ((C_flow d * ((16 * d + 4 : ℕ) : ℝ) ^ (d - 1)) * (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ))) :=
          mul_le_mul_of_nonneg_right hcard_le (mul_nonneg (by have := C_flow_pos d; positivity)
            (Real.rpow_nonneg (by positivity) _))
      _ = _ := by ring
  have hconn : |pathFlow d (connPath d (by omega) BL y) e| ≤
      ((LatticeNash.L_star d : ℝ) * ((1 + LatticeNash.M_star d : ℕ) : ℝ) ^ (d - 1)) *
        (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ)) := by
    by_cases h0 : pathFlow d (connPath d (by omega) BL y) e = 0
    · rw [h0, abs_zero]; exact mul_nonneg (by positivity) (Real.rpow_nonneg (by positivity) _)
    · have hmem := (pathFlow_support _ e h0).1
      unfold connPath at hmem ⊢; split_ifs at hmem ⊢ with hex
      · have hdist_ey : linfDist e.1 y ≤ LatticeNash.M_star d := by rw [linfDist_comm]; exact hex.choose_spec.2.2.1 e.1 hmem
        have hlen : (hex.choose.length : ℝ) ≤ (LatticeNash.L_star d : ℝ) := by exact_mod_cast hex.choose_spec.2.2.2
        have hrpow : (1 : ℝ) ≤ ((1 + LatticeNash.M_star d : ℕ) : ℝ) ^ (d - 1) * (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ)) := by
          have hpow := pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast (show 1 + linfDist e.1 y ≤ 1 + LatticeNash.M_star d by omega) :
              (1 + (linfDist e.1 y : ℝ)) ≤ ((1 + LatticeNash.M_star d : ℕ) : ℝ)) (d - 1)
          rw [show (1 : ℝ) - (d : ℝ) = -(((d - 1 : ℕ) : ℝ)) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring,
            Real.rpow_neg (by positivity), Real.rpow_natCast, ← div_eq_mul_inv, one_le_div (pow_pos hbase_pos _)]
          exact hpow
        calc |pathFlow d hex.choose e| ≤ (hex.choose.length : ℝ) := abs_pathFlow_le_length _ _
          _ ≤ (LatticeNash.L_star d : ℝ) * 1 := by linarith
          _ ≤ (LatticeNash.L_star d : ℝ) * (((1 + LatticeNash.M_star d : ℕ) : ℝ) ^ (d - 1) *
                (1 + (linfDist e.1 y : ℝ)) ^ (1 - (d : ℝ))) := mul_le_mul_of_nonneg_left hrpow (Nat.cast_nonneg _)
          _ = _ := by ring
      · simp at hmem
  unfold detourUnitFlow C_near
  linarith [abs_add_le (pushDetourFlow d (by omega) BL (orthantFlow d y) e)
    (pathFlow d (connPath d (by omega) BL y) e)]

noncomputable def C_far (d : ℕ) : ℝ := C_flow d * (3 : ℝ) ^ (d - 1)
lemma C_far_pos (d : ℕ) : 0 < C_far d := by unfold C_far; have := C_flow_pos d; positivity

theorem detourUnitFlow_far_bound {d l A : ℕ} (hd : 3 ≤ d) (hA : A0 d ≤ A)
    (x : X d l) (B : Finset (X d l)) (hreg : isRegularAt d l A x B)
    {y : ZPt d} (hyA : y ∈ boxZ d 0 A)
    {e : ZPt d × Fin d} (he : 3 * A < linfDist 0 e.1) :
    |detourUnitFlow d (by omega) (liftBlocked d l x B) y e| ≤
      C_far d * Z_edge d (liftBlocked d l x B) e * (1 + (linfDist 0 e.1 : ℝ)) ^ (1 - (d : ℝ)) := by
  classical
  set BL := liftBlocked d l x B; set h := linfDist 0 e.1
  have hy_dist : linfDist 0 y ≤ A := (mem_boxZ_iff 0 y A).mp hyA
  have hd_nonpos : (1 : ℝ) - (d : ℝ) ≤ 0 := by have : (3 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd); linarith
  have hconn0 : pathFlow d (connPath d (by omega) BL y) e = 0 := by
    by_contra hne; have hmem := (pathFlow_support _ e hne).1
    unfold connPath at hmem; split_ifs at hmem with hex
    · have hye : linfDist y e.1 ≤ LatticeNash.M_star d := hex.choose_spec.2.2.1 e.1 hmem
      have htri := linfDist_triangle 0 y e.1; unfold A0 at hA; unfold LatticeNash.M_star at hye; omega
    · simp at hmem
  unfold detourUnitFlow; rw [hconn0, add_zero]
  have hterm : ∀ e' ∈ contribEdges d BL e,
      |orthantFlow d y e' * pathFlow d (detourPath d (by omega) BL e') e| ≤
        C_far d * (1 + (h : ℝ)) ^ (1 - (d : ℝ)) := fun e' he' => by
    have h7 : 7 * h ≤ 10 * linfDist 0 e'.1 := by
      rw [contribEdges, mem_product] at he'
      rcases mem_union.mp he'.1 with h1 | h2
      · have hd1 := (mem_boxZ_iff e.1 e'.1 1).mp h1
        have htri := linfDist_triangle 0 e'.1 e.1; rw [linfDist_comm e'.1 e.1] at htri
        unfold A0 at hA; omega
      · rcases mem_biUnion.mp h2 with ⟨H, hHf, hw_bi⟩
        rcases mem_filter.mp hHf with ⟨hH, q, hq, hqe⟩
        rcases (HoleDetour.mem_outerBdry_iff H q).mp hq with ⟨_, u, huH, huq⟩
        rcases mem_biUnion.mp hw_bi with ⟨w, hwH, hwe'⟩
        have hwe'1 : linfDist w e'.1 ≤ 1 := (mem_boxZ_iff w e'.1 1).mp hwe'
        have huq1 : linfDist u q ≤ 1 := HoleDetour.l1Adj_linfDist huq
        have hue1 : linfDist u e.1 ≤ 2 := (linfDist_triangle u q e.1).trans (by omega)
        obtain ⟨c₀, _, hsmall, hlarge⟩ := (regular_filled_diam_le hd hA x B hreg H hH).2
        set b' := linfDist 0 c₀
        by_cases hb' : b' ≤ 11 * A
        · have huw : linfDist u w ≤ 16 * d := hsmall hb' u huH w hwH
          have h1 := linfDist_triangle e.1 u w; have h2 := linfDist_triangle e.1 w e'.1
          rw [linfDist_comm e.1 u] at h1
          have htri := linfDist_triangle 0 e'.1 e.1; rw [linfDist_comm e'.1 e.1] at htri
          unfold A0 at hA; omega
        · obtain ⟨hdiam, hlow⟩ := hlarge (by omega)
          have hb'1000 : 1000 < b' := by unfold A0 at hA; omega
          have he'_low : (9 / 10 : ℝ) * (b' : ℝ) ≤ (linfDist 0 e'.1 : ℝ) := hlow e'.1 ⟨w, hwH, by omega⟩
          have huw_le := hdiam u huH w hwH
          have hbound := rpow_inv_100d_plus_six_le hd hb'1000
          have hee' : (linfDist e.1 e'.1 : ℝ) ≤ (linfDist u w : ℝ) + 3 := by
            have h1 := linfDist_triangle e.1 u w; have h2 := linfDist_triangle e.1 w e'.1
            rw [linfDist_comm e.1 u] at h1
            exact_mod_cast (show linfDist e.1 e'.1 ≤ linfDist u w + 3 by omega)
          have htriR : (h : ℝ) ≤ (linfDist 0 e'.1 : ℝ) + (linfDist e.1 e'.1 : ℝ) := by
            have htri := linfDist_triangle 0 e'.1 e.1; rw [linfDist_comm e'.1 e.1] at htri; exact_mod_cast htri
          exact_mod_cast (show (7 : ℝ) * (h : ℝ) ≤ 10 * (linfDist 0 e'.1 : ℝ) by linarith)
    have he'_far : 1 + h ≤ 3 * (1 + linfDist e'.1 y) := by
      have htri := linfDist_triangle 0 y e'.1; rw [linfDist_comm y e'.1] at htri; omega
    have hrpow_le : (1 + (linfDist e'.1 y : ℝ)) ^ (1 - (d : ℝ)) ≤
        (3 : ℝ) ^ (d - 1) * (1 + (h : ℝ)) ^ (1 - (d : ℝ)) := by
      have hleR : (1 + (h : ℝ)) / 3 ≤ 1 + (linfDist e'.1 y : ℝ) := by
        rw [div_le_iff₀ (by norm_num)]
        have : (1 + (h : ℝ)) ≤ 3 * (1 + (linfDist e'.1 y : ℝ)) := by exact_mod_cast he'_far
        linarith
      have hp := Real.rpow_le_rpow_of_nonpos (z := 1 - (d : ℝ)) (by positivity) hleR hd_nonpos
      rw [Real.div_rpow (by positivity) (by norm_num)] at hp
      have hinv : (3 : ℝ) ^ (1 - (d : ℝ)) = ((3 : ℝ) ^ (d - 1))⁻¹ := by
        rw [show (1 : ℝ) - (d : ℝ) = -(((d - 1 : ℕ) : ℝ)) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring,
          Real.rpow_neg (by norm_num), Real.rpow_natCast]
      rw [hinv, div_inv_eq_mul, mul_comm] at hp; exact hp
    rw [abs_mul]
    have hpf := abs_pathFlow_le_one_of_nodup _ (detourPath_spec d (by omega) BL e').1 e
    have hof : |orthantFlow d y e'| ≤ C_flow d * (1 + (linfDist e'.1 y : ℝ)) ^ (1 - (d : ℝ)) :=
      abs_orthantFlow_le (by omega : 1 ≤ d) y e'
    unfold C_far
    calc |orthantFlow d y e'| * |pathFlow d (detourPath d (by omega) BL e') e|
        ≤ |orthantFlow d y e'| * 1 := mul_le_mul_of_nonneg_left hpf (abs_nonneg _)
      _ ≤ C_flow d * (1 + (linfDist e'.1 y : ℝ)) ^ (1 - (d : ℝ)) := by linarith
      _ ≤ C_flow d * ((3 : ℝ) ^ (d - 1) * (1 + (h : ℝ)) ^ (1 - (d : ℝ))) :=
          mul_le_mul_of_nonneg_left hrpow_le (le_of_lt (C_flow_pos d))
      _ = _ := by ring
  calc |pushDetourFlow d (by omega) BL (orthantFlow d y) e|
      ≤ ∑ e' ∈ contribEdges d BL e,
          |orthantFlow d y e' * pathFlow d (detourPath d (by omega) BL e') e| := abs_sum_le_sum_abs _ _
    _ ≤ ((contribEdges d BL e).card : ℝ) * (C_far d * (1 + (h : ℝ)) ^ (1 - (d : ℝ))) := by simpa using sum_le_sum hterm
    _ ≤ Z_edge d BL e * (C_far d * (1 + (h : ℝ)) ^ (1 - (d : ℝ))) :=
        mul_le_mul_of_nonneg_right (by unfold Z_edge; linarith)
          (mul_nonneg (le_of_lt (C_far_pos d)) (Real.rpow_nonneg (by positivity) _))
    _ = C_far d * Z_edge d BL e * (1 + (h : ℝ)) ^ (1 - (d : ℝ)) := by ring

noncomputable def maxFilledRadius (d : ℕ) (B_lift : Finset (ZPt d)) (u₀ : ZPt d) : ℕ := by
  classical
  exact ((HoleDetour.maxFilled B_lift).filter (fun H => u₀ ∈ H)).sup (fun H => H.sup (fun w => linfDist u₀ w))

private lemma linfDist_le_maxFilledRadius {d : ℕ} (B_lift : Finset (ZPt d)) {H : Finset (ZPt d)}
    (hH : H ∈ HoleDetour.maxFilled B_lift) {u₀ w : ZPt d} (hu₀ : u₀ ∈ H) (hw : w ∈ H) :
    linfDist u₀ w ≤ maxFilledRadius d B_lift u₀ := by
  classical
  unfold maxFilledRadius
  exact le_trans (le_sup (f := fun z => linfDist u₀ z) hw)
    (le_sup (f := fun K : Finset (ZPt d) => K.sup (fun z => linfDist u₀ z)) (mem_filter.mpr ⟨hH, hu₀⟩))

private lemma maxFilledRadius_le_of_subset_boxZ {d R : ℕ} {B_lift : Finset (ZPt d)}
    (hsub : B_lift ⊆ boxZ d 0 R) (u₀ : ZPt d) : maxFilledRadius d B_lift u₀ ≤ 2 * (R + 4) := by
  classical
  unfold maxFilledRadius; apply Finset.sup_le; intro H hHf
  have hH : H ∈ HoleDetour.maxFilled B_lift := (mem_filter.mp hHf).1
  have hu₀ : u₀ ∈ H := (mem_filter.mp hHf).2
  obtain ⟨z₀, hz₀, rfl⟩ := mem_image.mp (mem_filter.mp hH).1
  set C := HoleDetour.step8Comp B_lift z₀
  have hCne : C.Nonempty := ⟨z₀, HoleDetour.mem_step8Comp_self hz₀⟩
  have hCrad : ∀ c ∈ C, linfDist 0 c ≤ R := fun c hc => (mem_boxZ_iff 0 c R).mp (hsub (mem_filter.mp hc).1)
  apply Finset.sup_le; intro w hw
  have h1 := fillHoles_fourNhbd_dist_le C 0 hCne R hCrad hu₀
  have h2 := fillHoles_fourNhbd_dist_le C 0 hCne R hCrad hw
  have htri := linfDist_triangle u₀ 0 w; rw [linfDist_comm u₀ 0] at htri; omega

noncomputable def c_cov : ℝ := (c9 / 2) * (1 / 4 : ℝ) ^ γ9
noncomputable def C_cov (d : ℕ) : ℝ :=
  let m := Nat.ceil (((d : ℝ) + 1) / γ9)
  2 * C9 * (5 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) * ((m.factorial : ℝ) / (c9 / 2) ^ m)

lemma c_cov_pos : 0 < c_cov := by unfold c_cov; have := c9_pos; positivity
lemma C_cov_pos (d : ℕ) : 0 < C_cov d := by
  unfold C_cov; have := C9_pos; have := c9_pos
  have : (0 : ℝ) < ((Nat.ceil (((d : ℝ) + 1) / γ9)).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

open Classical in
private lemma maxFilledRadius_tail {Ω : Type*} [Fintype Ω] {d l : ℕ} (hd : 3 ≤ d)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x : X d l) (u₀ : ZPt d) (r : ℕ) (hr : 32 ≤ r) :
    ∑ ω ∈ univ.filter (fun ω => G ω ∧ r ≤ maxFilledRadius d (liftBlocked d l x (B ω)) u₀), w ω ≤
      C_cov d * Real.exp (-c_cov * (r : ℝ) ^ γ9) := by
  classical
  set Kmax : ℕ := Nat.log 2 (l + 12); set k0 : ℕ := Nat.log 2 r
  set m : ℕ := Nat.ceil (((d : ℝ) + 1) / γ9)
  set fac : ℝ := (m.factorial : ℝ) / (c9 / 2) ^ m
  have hk0_ge5 : 5 ≤ k0 := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
  have hcover : ∀ ω : Ω, G ω ∧ r ≤ maxFilledRadius d (liftBlocked d l x (B ω)) u₀ →
      ∃ k ∈ Icc k0 Kmax, ∃ c₁ ∈ boxZ d u₀ (2 ^ (k + 1)),
        G ω ∧ c₁ ∈ liftBlocked d l x (B ω) ∧
          ∃ c₂ ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) c₁, 2 ^ (k - 1) ≤ linfDist c₁ c₂ := by
    intro ω ⟨hG, hrad⟩; set BL := liftBlocked d l x (B ω)
    have hFne : ((HoleDetour.maxFilled BL).filter (fun H => u₀ ∈ H)).Nonempty := by
      by_contra hem
      have : maxFilledRadius d BL u₀ = 0 := by
        unfold maxFilledRadius; rw [Finset.not_nonempty_iff_eq_empty.mp hem]; simp
      omega
    obtain ⟨H0, hHf, hHmax⟩ := Finset.exists_max_image _ (fun H => H.sup (fun z => linfDist u₀ z)) hFne
    have hH : H0 ∈ HoleDetour.maxFilled BL := (mem_filter.mp hHf).1
    have hu₀H : u₀ ∈ H0 := (mem_filter.mp hHf).2
    have hsup_eq : maxFilledRadius d BL u₀ = H0.sup (fun z => linfDist u₀ z) :=
      le_antisymm (Finset.sup_le (fun K hK => hHmax K hK))
        (le_sup (f := fun K : Finset (ZPt d) => K.sup (fun z => linfDist u₀ z)) hHf)
    obtain ⟨w₀, hw₀H, hw₀max⟩ := Finset.exists_max_image H0 (fun z => linfDist u₀ z) ⟨u₀, hu₀H⟩
    have hr_le_w0 : r ≤ linfDist u₀ w₀ := by
      have h1 : H0.sup (fun z => linfDist u₀ z) ≤ linfDist u₀ w₀ := Finset.sup_le (fun z hz => hw₀max z hz)
      omega
    obtain ⟨z₀, hz₀BL, hH0eq⟩ := mem_image.mp (mem_filter.mp hH).1
    set C := HoleDetour.step8Comp BL z₀
    have hCne : C.Nonempty := ⟨z₀, HoleDetour.mem_step8Comp_self hz₀BL⟩
    set H := HoleDetour.fillHoles (HoleDetour.fourNhbd C)
    have hu₀H' : u₀ ∈ H := hH0eq ▸ hu₀H
    have hw₀H' : w₀ ∈ H := hH0eq ▸ hw₀H
    set RH : ℕ := H.sup (fun a => H.sup (fun b => linfDist a b))
    have hr_le_RH : r ≤ RH := by
      have h1 : linfDist u₀ w₀ ≤ H.sup (fun b => linfDist u₀ b) := le_sup (f := fun b => linfDist u₀ b) hw₀H'
      have h2 : H.sup (fun b => linfDist u₀ b) ≤ RH := le_sup (f := fun a => H.sup (fun b => linfDist a b)) hu₀H'
      omega
    have hRH_le : RH ≤ l + 12 := by
      have hCrad : ∀ c ∈ C, linfDist 0 c ≤ (l + 3) / 4 := fun c hc =>
        (mem_boxZ_iff 0 c _).mp (liftBlocked_subset_boxZ d l x (B ω) (mem_filter.mp hc).1)
      apply Finset.sup_le; intro a ha; apply Finset.sup_le; intro b hb
      have h1 := fillHoles_fourNhbd_dist_le C 0 hCne ((l + 3) / 4) hCrad ha
      have h2 := fillHoles_fourNhbd_dist_le C 0 hCne ((l + 3) / 4) hCrad hb
      have htri := linfDist_triangle a 0 b; rw [linfDist_comm a 0] at htri; omega
    obtain ⟨a₀, ha₀H, ha₀max⟩ := Finset.exists_max_image H (fun a => H.sup (fun b => linfDist a b)) ⟨u₀, hu₀H'⟩
    obtain ⟨b₀, hb₀H, hb₀max⟩ := Finset.exists_max_image H (fun b => linfDist a₀ b) ⟨u₀, hu₀H'⟩
    have hRH_eq : RH = linfDist a₀ b₀ :=
      le_antisymm (Finset.sup_le (fun a ha => (ha₀max a ha).trans (Finset.sup_le (fun b hb => hb₀max b hb))))
        ((le_sup (f := fun b => linfDist a₀ b) hb₀H).trans (le_sup (f := fun a => H.sup (fun b => linfDist a b)) ha₀H))
    obtain ⟨c₁, hc₁C, c₂, hc₂C, hc12⟩ := fillHoles_fourNhbd_diam_le C hCne ha₀H hb₀H
    have hc₁BL : c₁ ∈ BL := (mem_filter.mp hc₁C).1
    have hCeq : HoleDetour.step8Comp BL c₁ = C := by
      rcases HoleDetour.step8Comp_eq_or_disjoint BL c₁ z₀ with heq | hdisj
      · exact heq
      · exact absurd hc₁C (Finset.disjoint_left.mp hdisj (HoleDetour.mem_step8Comp_self hc₁BL))
    have hc₁H : c₁ ∈ H := HoleDetour.subset_fillHoles _ ((HoleDetour.mem_fourNhbd_iff C c₁).mpr
      ⟨c₁, hc₁C, by change linfDist c₁ c₁ ≤ 4; simp [linfDist_self]⟩)
    set k := Nat.log 2 RH
    have hk_le : 2 ^ k ≤ RH := Nat.pow_log_le_self 2 (by omega)
    have hk_lt : RH < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self (by norm_num) RH
    have hk_mem : k ∈ Icc k0 Kmax := mem_Icc.mpr ⟨Nat.log_mono_right hr_le_RH, Nat.log_mono_right hRH_le⟩
    have hk_ge5 : 5 ≤ k := le_trans hk0_ge5 (mem_Icc.mp hk_mem).1
    have hc₁_box : c₁ ∈ boxZ d u₀ (2 ^ (k + 1)) := by
      rw [mem_boxZ_iff]
      have h1 : linfDist u₀ c₁ ≤ RH :=
        (le_sup (f := fun b => linfDist u₀ b) hc₁H).trans (le_sup (f := fun a => H.sup (fun b => linfDist a b)) hu₀H')
      omega
    have hpow_ge : 2 ^ (k - 1) ≤ linfDist c₁ c₂ := by
      have h2k : 2 ^ k = 2 * 2 ^ (k - 1) := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
      have h2k_ge : 32 ≤ 2 ^ k := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hk_ge5)
      omega
    exact ⟨k, hk_mem, c₁, hc₁_box, hG, hc₁BL, c₂, by rw [hCeq]; exact hc₂C, hpow_ge⟩
  have hsum1 : ∑ ω ∈ univ.filter (fun ω => G ω ∧ r ≤ maxFilledRadius d (liftBlocked d l x (B ω)) u₀), w ω ≤
      ∑ k ∈ Icc k0 Kmax, ((2 * 2 ^ (k + 1) + 1 : ℕ) : ℝ) ^ d *
        (C9 * Real.exp (-c9 * ((2 ^ (k - 1) : ℕ) : ℝ) ^ γ9)) := by
    have hpt : ∀ ω ∈ univ.filter (fun ω => G ω ∧ r ≤ maxFilledRadius d (liftBlocked d l x (B ω)) u₀),
        w ω ≤ ∑ k ∈ Icc k0 Kmax, ∑ c₁ ∈ boxZ d u₀ (2 ^ (k + 1)),
          if G ω ∧ c₁ ∈ liftBlocked d l x (B ω) ∧
              ∃ c₂ ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) c₁, 2 ^ (k - 1) ≤ linfDist c₁ c₂
          then w ω else 0 := by
      intro ω hω
      obtain ⟨k, hk, c₁, hc₁, hcond⟩ := hcover ω (by simpa using hω)
      have h1 : w ω ≤ ∑ c₁' ∈ boxZ d u₀ (2 ^ (k + 1)),
          if G ω ∧ c₁' ∈ liftBlocked d l x (B ω) ∧
              ∃ c₂ ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) c₁', 2 ^ (k - 1) ≤ linfDist c₁' c₂
          then w ω else 0 := by
        have hs := single_le_sum
          (f := fun c₁' => if G ω ∧ c₁' ∈ liftBlocked d l x (B ω) ∧
              ∃ c₂ ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) c₁', 2 ^ (k - 1) ≤ linfDist c₁' c₂
            then w ω else 0)
          (fun _ _ => by split_ifs; exact hw_nn ω; exact le_rfl) hc₁
        simpa [hcond] using hs
      have h2 := single_le_sum
        (f := fun k' => ∑ c₁' ∈ boxZ d u₀ (2 ^ (k' + 1)),
          if G ω ∧ c₁' ∈ liftBlocked d l x (B ω) ∧
              ∃ c₂ ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) c₁', 2 ^ (k' - 1) ≤ linfDist c₁' c₂
          then w ω else 0)
        (fun _ _ => sum_nonneg (fun _ _ => by split_ifs; exact hw_nn ω; exact le_rfl)) hk
      exact h1.trans h2
    calc _ ≤ ∑ ω ∈ univ.filter (fun ω => G ω ∧ r ≤ maxFilledRadius d (liftBlocked d l x (B ω)) u₀),
            ∑ k ∈ Icc k0 Kmax, ∑ c₁ ∈ boxZ d u₀ (2 ^ (k + 1)),
              if G ω ∧ c₁ ∈ liftBlocked d l x (B ω) ∧
                  ∃ c₂ ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) c₁, 2 ^ (k - 1) ≤ linfDist c₁ c₂
              then w ω else 0 := sum_le_sum hpt
      _ ≤ ∑ ω : Ω, ∑ k ∈ Icc k0 Kmax, ∑ c₁ ∈ boxZ d u₀ (2 ^ (k + 1)),
            if G ω ∧ c₁ ∈ liftBlocked d l x (B ω) ∧
                ∃ c₂ ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) c₁, 2 ^ (k - 1) ≤ linfDist c₁ c₂
            then w ω else 0 :=
          sum_le_univ_sum_of_nonneg (fun ω => sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => by
            split_ifs; exact hw_nn ω; exact le_rfl)))
      _ = ∑ k ∈ Icc k0 Kmax, ∑ c₁ ∈ boxZ d u₀ (2 ^ (k + 1)),
            ∑ ω ∈ univ.filter (fun ω => G ω ∧ c₁ ∈ liftBlocked d l x (B ω) ∧
                ∃ c₂ ∈ HoleDetour.step8Comp (liftBlocked d l x (B ω)) c₁, 2 ^ (k - 1) ≤ linfDist c₁ c₂),
              w ω := by
          rw [sum_comm]; refine sum_congr rfl (fun k _ => ?_)
          rw [sum_comm]; exact sum_congr rfl (fun c₁ _ => (sum_filter _ _).symm)
      _ ≤ ∑ k ∈ Icc k0 Kmax, ∑ _c₁ ∈ boxZ d u₀ (2 ^ (k + 1)),
            (C9 * Real.exp (-c9 * ((2 ^ (k - 1) : ℕ) : ℝ) ^ γ9)) :=
          sum_le_sum (fun k _ => sum_le_sum (fun c₁ _ => by
            convert cluster_tail_torus_eq9 hd w hw_nn hw_sum G B hp0 hp hsparse x c₁ (2 ^ (k - 1))))
      _ = _ := sum_congr rfl (fun k _ => by rw [sum_const, card_boxZ, nsmul_eq_mul, Nat.cast_pow])
  have hfac_nn : 0 ≤ fac := by dsimp only [fac]; have := c9_pos; positivity
  have hterm_k : ∀ k ∈ Icc k0 Kmax,
      ((2 * 2 ^ (k + 1) + 1 : ℕ) : ℝ) ^ d * (C9 * Real.exp (-c9 * ((2 ^ (k - 1) : ℕ) : ℝ) ^ γ9)) ≤
      (C9 * (5 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) * fac * Real.exp (-c_cov * (r : ℝ) ^ γ9)) * ((1 / 2 : ℝ)) ^ k := fun k hk => by
    have hk_ge5 : 5 ≤ k := le_trans hk0_ge5 (mem_Icc.mp hk).1
    have hbox : ((2 * 2 ^ (k + 1) + 1 : ℕ) : ℝ) ^ d ≤ (5 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d := by
      have h1 : 2 * 2 ^ (k + 1) + 1 ≤ 5 * 2 ^ k := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ']; omega
      have h2 := Nat.pow_le_pow_left h1 d; rw [Nat.mul_pow] at h2; exact_mod_cast h2
    have hr_div4 : (r : ℝ) / 4 ≤ ((2 ^ (k - 1) : ℕ) : ℝ) := by
      have hr_lt : r < 2 ^ (k0 + 1) := Nat.lt_pow_succ_log_self (by norm_num) r
      have hk0k : k0 ≤ k := (mem_Icc.mp hk).1
      have hle : 2 ^ (k0 + 1) ≤ 4 * 2 ^ (k - 1) := by
        rw [show 4 * 2 ^ (k - 1) = 2 ^ (k + 1) by rw [show k + 1 = (k - 1) + 2 by omega, pow_add]; ring]
        exact Nat.pow_le_pow_right (by norm_num) (by omega)
      have hR : (r : ℝ) ≤ 4 * ((2 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast (show r ≤ 4 * 2 ^ (k - 1) by omega)
      linarith
    have hrpow_r : (1 / 4 : ℝ) ^ γ9 * (r : ℝ) ^ γ9 ≤ ((2 ^ (k - 1) : ℕ) : ℝ) ^ γ9 := by
      rw [← Real.mul_rpow (by norm_num) (Nat.cast_nonneg r)]
      exact Real.rpow_le_rpow (by positivity) (by linarith) (le_of_lt γ9_pos)
    have hexp_split : Real.exp (-c9 * ((2 ^ (k - 1) : ℕ) : ℝ) ^ γ9) ≤
        Real.exp (-c_cov * (r : ℝ) ^ γ9) * Real.exp (-(c9 / 2) * ((2 ^ (k - 1) : ℕ) : ℝ) ^ γ9) := by
      rw [← Real.exp_add]; apply Real.exp_le_exp.mpr
      unfold c_cov
      have h1 : (c9 / 2) * ((1 / 4 : ℝ) ^ γ9 * (r : ℝ) ^ γ9) ≤ (c9 / 2) * ((2 ^ (k - 1) : ℕ) : ℝ) ^ γ9 :=
        mul_le_mul_of_nonneg_left hrpow_r (by linarith [c9_pos])
      linarith
    have ht1 : (1 : ℝ) ≤ ((2 ^ (k - 1) : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ (k - 1))
    have hexp_tail : Real.exp (-(c9 / 2) * ((2 ^ (k - 1) : ℕ) : ℝ) ^ γ9) ≤
        fac * ((2 ^ (k - 1) : ℕ) : ℝ) ^ (-((d : ℝ) + 1)) :=
      exp_neg_le_div_rpow (by linarith [c9_pos] : 0 < c9 / 2) γ9_pos ht1 ((d : ℝ) + 1)
    have hpow_2km1 : ((2 ^ (k - 1) : ℕ) : ℝ) ^ (-((d : ℝ) + 1)) =
        (2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 1)) := by
      have h2eq : ((2 ^ (k - 1) : ℕ) : ℝ) = ((2 : ℝ) ^ k) / 2 := by
        push_cast
        have : (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 := by conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ]
        linarith
      rw [h2eq, Real.div_rpow (by positivity) (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
        show ((d : ℝ) + 1) = ((d + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast, div_inv_eq_mul, mul_comm]
    have hcancel : ((2 : ℝ) ^ k) ^ d * ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 1)) = ((1 / 2 : ℝ)) ^ k := by
      rw [← Real.rpow_natCast ((2 : ℝ) ^ k) d, ← Real.rpow_add (by positivity),
        show (d : ℝ) + -((d : ℝ) + 1) = -1 by ring, Real.rpow_neg_one, ← one_div, one_div_pow]
    have hpart2 : Real.exp (-c9 * ((2 ^ (k - 1) : ℕ) : ℝ) ^ γ9) ≤
        Real.exp (-c_cov * (r : ℝ) ^ γ9) * (fac * ((2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 1)))) :=
      hexp_split.trans (mul_le_mul_of_nonneg_left (hpow_2km1 ▸ hexp_tail) (Real.exp_nonneg _))
    calc ((2 * 2 ^ (k + 1) + 1 : ℕ) : ℝ) ^ d * (C9 * Real.exp (-c9 * ((2 ^ (k - 1) : ℕ) : ℝ) ^ γ9))
        ≤ ((5 : ℝ) ^ d * ((2 : ℝ) ^ k) ^ d) *
            (C9 * (Real.exp (-c_cov * (r : ℝ) ^ γ9) * (fac * ((2 : ℝ) ^ (d + 1) * ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 1)))))) :=
          mul_le_mul hbox (mul_le_mul_of_nonneg_left hpart2 (le_of_lt C9_pos))
            (mul_nonneg (le_of_lt C9_pos) (Real.exp_nonneg _)) (by positivity)
      _ = (C9 * (5 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) * fac * Real.exp (-c_cov * (r : ℝ) ^ γ9)) *
            (((2 : ℝ) ^ k) ^ d * ((2 : ℝ) ^ k) ^ (-((d : ℝ) + 1))) := by ring
      _ = _ := by rw [hcancel]
  have hsum_half : ∑ k ∈ Icc k0 Kmax, ((1 / 2 : ℝ)) ^ k ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (by have := (mem_Icc.mp hk).2; omega))
      (fun _ _ _ => by positivity)).trans (geom_sum_half_le (Kmax + 1))
  have hCcov_eq : C_cov d = 2 * C9 * (5 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) * fac := rfl
  rw [hCcov_eq]
  calc ∑ ω ∈ univ.filter (fun ω => G ω ∧ r ≤ maxFilledRadius d (liftBlocked d l x (B ω)) u₀), w ω
      ≤ ∑ k ∈ Icc k0 Kmax, (C9 * (5 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) * fac * Real.exp (-c_cov * (r : ℝ) ^ γ9)) *
          ((1 / 2 : ℝ)) ^ k := hsum1.trans (sum_le_sum hterm_k)
    _ = (C9 * (5 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) * fac * Real.exp (-c_cov * (r : ℝ) ^ γ9)) *
          ∑ k ∈ Icc k0 Kmax, ((1 / 2 : ℝ)) ^ k := (mul_sum _ _ _).symm
    _ ≤ (C9 * (5 : ℝ) ^ d * (2 : ℝ) ^ (d + 1) * fac * Real.exp (-c_cov * (r : ℝ) ^ γ9)) * 2 :=
        mul_le_mul_of_nonneg_left hsum_half (mul_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (le_of_lt C9_pos)
          (by positivity)) (by positivity)) hfac_nn) (Real.exp_nonneg _))
    _ = _ := by ring

noncomputable def C_mom (d : ℕ) : ℝ :=
  let m := Nat.ceil ((2 * (d : ℝ) + 1) / γ9)
  (67 : ℝ) ^ (2 * d) + 2 * C_cov d * (5 : ℝ) ^ (2 * d) * ((m.factorial : ℝ) / c_cov ^ m)

lemma C_mom_pos (d : ℕ) : 0 < C_mom d := by
  unfold C_mom; have := C_cov_pos d; have := c_cov_pos
  have : (0 : ℝ) < ((Nat.ceil ((2 * (d : ℝ) + 1) / γ9)).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  positivity

open Classical in
private lemma maxFilledRadius_moment {Ω : Type*} [Fintype Ω] {d l : ℕ} (hd : 3 ≤ d)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x : X d l) (u₀ : ZPt d) :
    ∑ ω : Ω, w ω * (if G ω then ((2 * maxFilledRadius d (liftBlocked d l x (B ω)) u₀ + 3 : ℕ) : ℝ) ^ (2 * d) else 0) ≤
      C_mom d := by
  classical
  set R : Ω → ℕ := fun ω => maxFilledRadius d (liftBlocked d l x (B ω)) u₀
  set Kmax : ℕ := max 5 (Nat.log 2 (l + 12))
  set m : ℕ := Nat.ceil ((2 * (d : ℝ) + 1) / γ9)
  set fac : ℝ := (m.factorial : ℝ) / c_cov ^ m
  have hfac_nn : 0 ≤ fac := by dsimp only [fac]; have := c_cov_pos; positivity
  let S0 : Finset Ω := univ.filter (fun ω => G ω ∧ R ω < 32)
  let Sk : ℕ → Finset Ω := fun k => univ.filter (fun ω => G ω ∧ 2 ^ k ≤ R ω ∧ R ω < 2 ^ (k + 1))
  have hcover : univ.filter G ⊆ S0 ∪ (Icc 5 Kmax).biUnion Sk := fun ω hω => by
    have hG : G ω := (mem_filter.mp hω).2
    rw [mem_union]
    by_cases hlt : R ω < 32
    · left; simpa [S0] using And.intro hG hlt
    · right
      set k := Nat.log 2 (R ω)
      have hk5 : 5 ≤ k := Nat.le_log_of_pow_le (by norm_num) (by norm_num; omega)
      have hRle : R ω ≤ l + 12 := by
        have h1 : R ω ≤ 2 * ((l + 3) / 4 + 4) := maxFilledRadius_le_of_subset_boxZ (liftBlocked_subset_boxZ d l x (B ω)) u₀
        omega
      have hkK : k ≤ Kmax := le_trans (Nat.log_mono_right hRle) (le_max_right 5 _)
      refine mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk5, hkK⟩, ?_⟩
      simpa [Sk] using ⟨hG, Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) (R ω)⟩
  have hrew : ∑ ω : Ω, w ω * (if G ω then ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d) else 0) =
      ∑ ω ∈ univ.filter G, w ω * ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d) := by
    rw [sum_filter]; exact sum_congr rfl (fun ω _ => by split_ifs <;> ring)
  rw [hrew]
  have hS0 : ∑ ω ∈ S0, w ω * ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d) ≤ (67 : ℝ) ^ (2 * d) := by
    calc ∑ ω ∈ S0, w ω * ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d)
        ≤ ∑ ω ∈ S0, w ω * (67 : ℝ) ^ (2 * d) := sum_le_sum (fun ω hω =>
          mul_le_mul_of_nonneg_left (by
            have hlt : R ω < 32 := (by simpa [S0] using hω : G ω ∧ R ω < 32).2
            exact_mod_cast Nat.pow_le_pow_left (show 2 * R ω + 3 ≤ 67 by omega) (2 * d)) (hw_nn ω))
      _ = (∑ ω ∈ S0, w ω) * (67 : ℝ) ^ (2 * d) := (sum_mul _ _ _).symm
      _ ≤ 1 * (67 : ℝ) ^ (2 * d) := mul_le_mul_of_nonneg_right
          ((sum_le_univ_sum_of_nonneg hw_nn).trans (le_of_eq hw_sum)) (by positivity)
      _ = (67 : ℝ) ^ (2 * d) := one_mul _
  have hSk : ∀ k ∈ Icc 5 Kmax,
      ∑ ω ∈ Sk k, w ω * ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d) ≤
        (C_cov d * (5 : ℝ) ^ (2 * d) * fac) * ((1 / 2 : ℝ)) ^ k := fun k hk => by
    have hk5 : 5 ≤ k := (mem_Icc.mp hk).1
    have h2k32 : 32 ≤ 2 ^ k := le_trans (by norm_num : 32 ≤ 2 ^ 5) (Nat.pow_le_pow_right (by norm_num) hk5)
    have hval : ∀ ω ∈ Sk k, ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d) ≤ (5 : ℝ) ^ (2 * d) * ((2 : ℝ) ^ k) ^ (2 * d) := fun ω hω => by
      have hlt : R ω < 2 ^ (k + 1) := (by simpa [Sk] using hω : G ω ∧ 2 ^ k ≤ R ω ∧ R ω < 2 ^ (k + 1)).2.2
      have h1 : 2 * R ω + 3 ≤ 5 * 2 ^ k := by have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; rw [pow_succ'] at hlt; omega
      have h2 := Nat.pow_le_pow_left h1 (2 * d); rw [Nat.mul_pow] at h2; exact_mod_cast h2
    have hsub_tail : Sk k ⊆ univ.filter (fun ω => G ω ∧ 2 ^ k ≤ R ω) := fun ω hω => by
      have hω' : G ω ∧ 2 ^ k ≤ R ω ∧ R ω < 2 ^ (k + 1) := by simpa [Sk] using hω
      simpa using And.intro hω'.1 hω'.2.1
    have hprob : ∑ ω ∈ Sk k, w ω ≤ C_cov d * Real.exp (-c_cov * ((2 ^ k : ℕ) : ℝ) ^ γ9) :=
      (sum_le_sum_of_subset_of_nonneg hsub_tail (fun ω _ _ => hw_nn ω)).trans (by
        convert maxFilledRadius_tail hd w hw_nn hw_sum G B hp0 hp hsparse x u₀ (2 ^ k) h2k32)
    have ht1 : (1 : ℝ) ≤ ((2 ^ k : ℕ) : ℝ) := by exact_mod_cast (Nat.one_le_two_pow : 1 ≤ 2 ^ k)
    have hexp : Real.exp (-c_cov * ((2 ^ k : ℕ) : ℝ) ^ γ9) ≤ fac * ((2 ^ k : ℕ) : ℝ) ^ (-(2 * (d : ℝ) + 1)) :=
      exp_neg_le_div_rpow c_cov_pos γ9_pos ht1 (2 * (d : ℝ) + 1)
    have hcancel : ((2 : ℝ) ^ k) ^ (2 * d) * ((2 ^ k : ℕ) : ℝ) ^ (-(2 * (d : ℝ) + 1)) = ((1 / 2 : ℝ)) ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast ((2 : ℝ) ^ k) (2 * d),
        ← Real.rpow_add (by positivity), Nat.cast_mul, Nat.cast_ofNat,
        show 2 * (d : ℝ) + -(2 * (d : ℝ) + 1) = -1 by ring, Real.rpow_neg_one, ← one_div, one_div_pow]
    calc ∑ ω ∈ Sk k, w ω * ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d)
        ≤ ∑ ω ∈ Sk k, w ω * ((5 : ℝ) ^ (2 * d) * ((2 : ℝ) ^ k) ^ (2 * d)) :=
          sum_le_sum (fun ω hω => mul_le_mul_of_nonneg_left (hval ω hω) (hw_nn ω))
      _ = (∑ ω ∈ Sk k, w ω) * ((5 : ℝ) ^ (2 * d) * ((2 : ℝ) ^ k) ^ (2 * d)) := (sum_mul _ _ _).symm
      _ ≤ (C_cov d * (fac * ((2 ^ k : ℕ) : ℝ) ^ (-(2 * (d : ℝ) + 1)))) *
            ((5 : ℝ) ^ (2 * d) * ((2 : ℝ) ^ k) ^ (2 * d)) :=
          mul_le_mul_of_nonneg_right
            (hprob.trans (mul_le_mul_of_nonneg_left hexp (le_of_lt (C_cov_pos d)))) (by positivity)
      _ = (C_cov d * (5 : ℝ) ^ (2 * d) * fac) *
            (((2 : ℝ) ^ k) ^ (2 * d) * ((2 ^ k : ℕ) : ℝ) ^ (-(2 * (d : ℝ) + 1))) := by ring
      _ = _ := by rw [hcancel]
  have hsum_half : ∑ k ∈ Icc 5 Kmax, ((1 / 2 : ℝ)) ^ k ≤ 2 :=
    (sum_le_sum_of_subset_of_nonneg (fun k hk => mem_range.mpr (by have := (mem_Icc.mp hk).2; omega))
      (fun _ _ _ => by positivity)).trans (geom_sum_half_le (Kmax + 1))
  have hnn : ∀ ω : Ω, 0 ≤ w ω * ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d) := fun ω => mul_nonneg (hw_nn ω) (by positivity)
  have hCmom : C_mom d = (67 : ℝ) ^ (2 * d) + 2 * C_cov d * (5 : ℝ) ^ (2 * d) * fac := rfl
  rw [hCmom]
  calc ∑ ω ∈ univ.filter G, w ω * ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d)
      ≤ (∑ ω ∈ S0, w ω * ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d)) +
          ∑ ω ∈ (Icc 5 Kmax).biUnion Sk, w ω * ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d) :=
        (sum_le_sum_of_subset_of_nonneg hcover (fun ω _ _ => hnn ω)).trans (sum_union_le_nonneg hnn)
    _ ≤ (67 : ℝ) ^ (2 * d) + ∑ k ∈ Icc 5 Kmax, ∑ ω ∈ Sk k, w ω * ((2 * R ω + 3 : ℕ) : ℝ) ^ (2 * d) := by
        exact add_le_add hS0 (sum_biUnion_le_nonneg hnn)
    _ ≤ (67 : ℝ) ^ (2 * d) + (C_cov d * (5 : ℝ) ^ (2 * d) * fac) * ∑ k ∈ Icc 5 Kmax, ((1 / 2 : ℝ)) ^ k := by
        rw [mul_sum]; exact add_le_add le_rfl (sum_le_sum hSk)
    _ ≤ (67 : ℝ) ^ (2 * d) + (C_cov d * (5 : ℝ) ^ (2 * d) * fac) * 2 := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hsum_half (mul_nonneg (mul_nonneg (le_of_lt (C_cov_pos d)) (by positivity)) hfac_nn))
    _ = _ := by ring

noncomputable def C_Z (d : ℕ) : ℝ :=
  2 * (1 + (d : ℝ) * (3 : ℝ) ^ d) ^ 2 + 2 * (d : ℝ) ^ 2 * (25 : ℝ) ^ d * C_mom d

lemma C_Z_pos (d : ℕ) : 0 < C_Z d := by unfold C_Z; have := C_mom_pos d; positivity

open Classical in
theorem Z_edge_second_moment_eq12 {Ω : Type*} [Fintype Ω] {d l : ℕ} (hd : 3 ≤ d)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x : X d l) (e : ZPt d × Fin d) :
    ∑ ω : Ω, w ω * (if G ω then (Z_edge d (liftBlocked d l x (B ω)) e) ^ 2 else 0) ≤ C_Z d := by
  classical
  set A1 : ℝ := 2 * (1 + (d : ℝ) * (3 : ℝ) ^ d) ^ 2
  set A2 : ℝ := 2 * (d : ℝ) ^ 2 * (5 : ℝ) ^ d
  have hpt : ∀ ω : Ω, (Z_edge d (liftBlocked d l x (B ω)) e) ^ 2 ≤
      A1 + A2 * ∑ u₀ ∈ boxZ d e.1 2, ((2 * maxFilledRadius d (liftBlocked d l x (B ω)) u₀ + 3 : ℕ) : ℝ) ^ (2 * d) := fun ω => by
    set BL := liftBlocked d l x (B ω)
    have hsub : contribEdges d BL e ⊆
        (boxZ d e.1 1 ∪ (boxZ d e.1 2).biUnion
          (fun u₀ => boxZ d u₀ (maxFilledRadius d BL u₀ + 1))) ×ˢ (univ : Finset (Fin d)) := fun e' he' => by
      rw [contribEdges, mem_product] at he'
      refine mem_product.mpr ⟨?_, mem_univ e'.2⟩; rw [mem_union]
      rcases mem_union.mp he'.1 with h1 | h2
      · exact Or.inl h1
      · right; rcases mem_biUnion.mp h2 with ⟨H, hHf, hw_bi⟩
        rcases mem_filter.mp hHf with ⟨hH, q, hq, hqe⟩
        rcases (HoleDetour.mem_outerBdry_iff H q).mp hq with ⟨_, u₀, hu₀H, hu₀q⟩
        rcases mem_biUnion.mp hw_bi with ⟨w', hw'H, hw'e'⟩
        have h1 : linfDist u₀ q ≤ 1 := HoleDetour.l1Adj_linfDist hu₀q
        have hu₀e : linfDist e.1 u₀ ≤ 2 := by
          have htri := linfDist_triangle e.1 q u₀; rw [linfDist_comm e.1 q, linfDist_comm q u₀] at htri; omega
        have hu₀w' : linfDist u₀ w' ≤ maxFilledRadius d BL u₀ := linfDist_le_maxFilledRadius BL hH hu₀H hw'H
        have hw'e'1 : linfDist w' e'.1 ≤ 1 := (mem_boxZ_iff w' e'.1 1).mp hw'e'
        exact mem_biUnion.mpr ⟨u₀, (mem_boxZ_iff _ _ _).mpr hu₀e,
          (mem_boxZ_iff _ _ _).mpr ((linfDist_triangle u₀ w' e'.1).trans (by omega))⟩
    have hcard_le : (contribEdges d BL e).card ≤
        d * 3 ^ d + d * ∑ u₀ ∈ boxZ d e.1 2, (2 * maxFilledRadius d BL u₀ + 3) ^ d := by
      have h1 : (contribEdges d BL e).card ≤
          (3 ^ d + ∑ u₀ ∈ boxZ d e.1 2, (2 * maxFilledRadius d BL u₀ + 3) ^ d) * d :=
        calc (contribEdges d BL e).card
            ≤ ((boxZ d e.1 1 ∪ (boxZ d e.1 2).biUnion
                (fun u₀ => boxZ d u₀ (maxFilledRadius d BL u₀ + 1))) ×ˢ (univ : Finset (Fin d))).card := card_le_card hsub
          _ = (boxZ d e.1 1 ∪ (boxZ d e.1 2).biUnion
                (fun u₀ => boxZ d u₀ (maxFilledRadius d BL u₀ + 1))).card * d := by rw [card_product, card_univ, Fintype.card_fin]
          _ ≤ ((boxZ d e.1 1).card + ((boxZ d e.1 2).biUnion
                (fun u₀ => boxZ d u₀ (maxFilledRadius d BL u₀ + 1))).card) * d := Nat.mul_le_mul_right d (card_union_le _ _)
          _ ≤ (3 ^ d + ∑ u₀ ∈ boxZ d e.1 2, (2 * maxFilledRadius d BL u₀ + 3) ^ d) * d := by
              apply Nat.mul_le_mul_right d; apply Nat.add_le_add (by rw [card_boxZ])
              exact card_biUnion_le.trans (sum_le_sum (fun u₀ _ => by
                rw [card_boxZ, show 2 * (maxFilledRadius d BL u₀ + 1) + 1 = 2 * maxFilledRadius d BL u₀ + 3 by omega]))
      linarith
    have hZ_le : Z_edge d BL e ≤ (1 + (d : ℝ) * (3 : ℝ) ^ d) +
        (d : ℝ) * ∑ u₀ ∈ boxZ d e.1 2, ((2 * maxFilledRadius d BL u₀ + 3 : ℕ) : ℝ) ^ d := by
      unfold Z_edge
      have hcR : ((contribEdges d BL e).card : ℝ) ≤
          (d : ℝ) * (3 : ℝ) ^ d + (d : ℝ) * ∑ u₀ ∈ boxZ d e.1 2, ((2 * maxFilledRadius d BL u₀ + 3 : ℕ) : ℝ) ^ d := by
        exact_mod_cast hcard_le
      linarith
    have hcs := sum_mul_sq_le_sq_mul_sq (boxZ d e.1 2) (fun _ => (1 : ℝ))
      (fun u₀ => ((2 * maxFilledRadius d BL u₀ + 3 : ℕ) : ℝ) ^ d)
    simp only [one_mul, one_pow, sum_const, card_boxZ, nsmul_eq_mul, mul_one, ← pow_mul] at hcs
    rw [show (2 * 2 + 1 : ℕ) = 5 by norm_num, Nat.cast_pow, Nat.cast_ofNat] at hcs
    have hsq_sum : (∑ u₀ ∈ boxZ d e.1 2, ((2 * maxFilledRadius d BL u₀ + 3 : ℕ) : ℝ) ^ d) ^ 2 ≤
        (5 : ℝ) ^ d * ∑ u₀ ∈ boxZ d e.1 2, ((2 * maxFilledRadius d BL u₀ + 3 : ℕ) : ℝ) ^ (2 * d) := by
      simpa [mul_comm d 2] using hcs
    have hZ_sq : (Z_edge d BL e) ^ 2 ≤
        ((1 + (d : ℝ) * (3 : ℝ) ^ d) +
          (d : ℝ) * ∑ u₀ ∈ boxZ d e.1 2, ((2 * maxFilledRadius d BL u₀ + 3 : ℕ) : ℝ) ^ d) ^ 2 :=
      pow_le_pow_left₀ (le_trans zero_le_one (Z_edge_ge_one d BL e)) hZ_le 2
    dsimp only [A1, A2]
    nlinarith [sq_nonneg ((1 + (d : ℝ) * (3 : ℝ) ^ d) -
      (d : ℝ) * ∑ u₀ ∈ boxZ d e.1 2, ((2 * maxFilledRadius d BL u₀ + 3 : ℕ) : ℝ) ^ d)]
  have hexpand : ∑ ω : Ω, w ω * (A1 + A2 * ∑ u₀ ∈ boxZ d e.1 2,
        if G ω then ((2 * maxFilledRadius d (liftBlocked d l x (B ω)) u₀ + 3 : ℕ) : ℝ) ^ (2 * d) else 0) =
      A1 * (∑ ω : Ω, w ω) + A2 * ∑ u₀ ∈ boxZ d e.1 2, ∑ ω : Ω, w ω *
        (if G ω then ((2 * maxFilledRadius d (liftBlocked d l x (B ω)) u₀ + 3 : ℕ) : ℝ) ^ (2 * d) else 0) := by
    simp_rw [mul_add, sum_add_distrib]
    congr 1
    · rw [← sum_mul, mul_comm]
    · calc ∑ ω : Ω, w ω * (A2 * ∑ u₀ ∈ boxZ d e.1 2,
              if G ω then ((2 * maxFilledRadius d (liftBlocked d l x (B ω)) u₀ + 3 : ℕ) : ℝ) ^ (2 * d) else 0)
          = ∑ ω : Ω, A2 * ∑ u₀ ∈ boxZ d e.1 2, w ω *
              (if G ω then ((2 * maxFilledRadius d (liftBlocked d l x (B ω)) u₀ + 3 : ℕ) : ℝ) ^ (2 * d) else 0) :=
            sum_congr rfl (fun ω _ => by rw [mul_left_comm, mul_sum])
        _ = A2 * ∑ ω : Ω, ∑ u₀ ∈ boxZ d e.1 2, w ω *
              (if G ω then ((2 * maxFilledRadius d (liftBlocked d l x (B ω)) u₀ + 3 : ℕ) : ℝ) ^ (2 * d) else 0) :=
            (mul_sum _ _ _).symm
        _ = _ := by rw [sum_comm]
  calc ∑ ω : Ω, w ω * (if G ω then (Z_edge d (liftBlocked d l x (B ω)) e) ^ 2 else 0)
      ≤ ∑ ω : Ω, w ω * (A1 + A2 * ∑ u₀ ∈ boxZ d e.1 2,
          if G ω then ((2 * maxFilledRadius d (liftBlocked d l x (B ω)) u₀ + 3 : ℕ) : ℝ) ^ (2 * d) else 0) :=
        sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (by
          by_cases hG : G ω
          · simp only [hG, ↓reduceIte]; exact hpt ω
          · simp only [hG, ↓reduceIte, sum_const_zero, mul_zero, add_zero]; dsimp only [A1]; positivity) (hw_nn ω))
    _ = A1 * 1 + A2 * ∑ u₀ ∈ boxZ d e.1 2, ∑ ω : Ω, w ω *
          (if G ω then ((2 * maxFilledRadius d (liftBlocked d l x (B ω)) u₀ + 3 : ℕ) : ℝ) ^ (2 * d) else 0) := by
        rw [hexpand, hw_sum]
    _ ≤ A1 * 1 + A2 * ∑ _u₀ ∈ boxZ d e.1 2, C_mom d := by
        exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
          (sum_le_sum (fun u₀ _ => maxFilledRadius_moment hd w hw_nn hw_sum G B hp0 hp hsparse x u₀))
          (by dsimp only [A2]; positivity))
    _ = C_Z d := by
        rw [sum_const, card_boxZ, nsmul_eq_mul, show 2 * 2 + 1 = 5 by norm_num, Nat.cast_pow, Nat.cast_ofNat]
        dsimp only [A1, A2]; unfold C_Z
        have h25 : (5 : ℝ) ^ d * (5 : ℝ) ^ d = (25 : ℝ) ^ d := by rw [← mul_pow]; norm_num
        calc 2 * (1 + (d : ℝ) * (3 : ℝ) ^ d) ^ 2 * 1 + 2 * (d : ℝ) ^ 2 * (5 : ℝ) ^ d * ((5 : ℝ) ^ d * C_mom d)
            = 2 * (1 + (d : ℝ) * (3 : ℝ) ^ d) ^ 2 + 2 * (d : ℝ) ^ 2 * ((5 : ℝ) ^ d * (5 : ℝ) ^ d) * C_mom d := by ring
          _ = _ := by rw [h25]

/-! ### Helper bounds for `torusDetourFlow` -/

lemma sum_lam_boxZ_le_one {d l A : ℕ} (hL : 40 * A ≤ l + 3) (x : X d l)
    (B : Finset (X d l)) (lam : X d l → ℝ) (hlam_nn : ∀ z, 0 ≤ lam z) (hlam_sum : ∑ z : X d l, lam z ≤ 1) :
    ∑ y ∈ boxZ d 0 A \ liftBlocked d l x B, lam (projPt d l x y) ≤ 1 := by
  have hinj : Set.InjOn (projPt d l x) (↑(boxZ d 0 A \ liftBlocked d l x B) : Set (ZPt d)) := fun a ha b hb hab => by
    have ha' : linfDist 0 a ≤ (l + 3) / 4 := ((mem_boxZ_iff 0 a A).mp (mem_sdiff.mp (Finset.mem_coe.mp ha)).1).trans (by omega)
    have hb' : linfDist 0 b ≤ (l + 3) / 4 := ((mem_boxZ_iff 0 b A).mp (mem_sdiff.mp (Finset.mem_coe.mp hb)).1).trans (by omega)
    rw [← liftPt_projPt_of_le d l x ha', ← liftPt_projPt_of_le d l x hb', hab]
  calc ∑ y ∈ boxZ d 0 A \ liftBlocked d l x B, lam (projPt d l x y)
      = ∑ z ∈ (boxZ d 0 A \ liftBlocked d l x B).image (projPt d l x), lam z := (sum_image hinj).symm
    _ ≤ ∑ z : X d l, lam z := sum_le_univ_sum_of_nonneg hlam_nn
    _ ≤ 1 := hlam_sum

lemma torusDetourFlow_far_pointwise {d l A : ℕ} (hd : 3 ≤ d) (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    (x : X d l) (B : Finset (X d l)) (lam : X d l → ℝ)
    (hlam_nn : ∀ z, 0 ≤ lam z) (hlam_sum : ∑ z : X d l, lam z ≤ 1)
    {u : X d l} (hu : 3 * A < torusDist d (l + 3) x u) (j : Fin d) :
    |torusDetourFlow d l A hd x B lam (u, j)| ≤
      C_far d * Z_edge d (liftBlocked d l x B) (liftPt d l x u, j) *
        (1 + (torusDist d (l + 3) x u : ℝ)) ^ (1 - (d : ℝ)) := by
  classical
  unfold torusDetourFlow; dsimp only
  split_ifs with hreg hz
  · rw [abs_mul, abs_of_nonneg (radCutoff_nonneg _ _ _)]
    have hrc : radCutoff d (l + 3) (liftPt d l x u) ≤ 1 := radCutoff_le_one _ _ _
    have hzu : linfDist 0 (liftPt d l x u) = torusDist d (l + 3) x u := linfDist_zero_liftPt d l x u
    have hfar : 3 * A < linfDist 0 (liftPt d l x u) := hzu ▸ hu
    have hsup : |liftSuperposedFlow d l A hd x B lam (liftPt d l x u, j)| ≤
        C_far d * Z_edge d (liftBlocked d l x B) (liftPt d l x u, j) *
          (1 + (torusDist d (l + 3) x u : ℝ)) ^ (1 - (d : ℝ)) := by
      unfold liftSuperposedFlow
      calc |∑ y ∈ boxZ d 0 A \ liftBlocked d l x B,
              lam (projPt d l x y) * detourUnitFlow d (by omega) (liftBlocked d l x B) y (liftPt d l x u, j)|
          ≤ ∑ y ∈ boxZ d 0 A \ liftBlocked d l x B,
              |lam (projPt d l x y) * detourUnitFlow d (by omega) (liftBlocked d l x B) y (liftPt d l x u, j)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ y ∈ boxZ d 0 A \ liftBlocked d l x B,
              lam (projPt d l x y) * (C_far d * Z_edge d (liftBlocked d l x B) (liftPt d l x u, j) *
                (1 + (torusDist d (l + 3) x u : ℝ)) ^ (1 - (d : ℝ))) :=
            sum_le_sum (fun y hy => by
              rw [abs_mul, abs_of_nonneg (hlam_nn _)]
              refine mul_le_mul_of_nonneg_left ?_ (hlam_nn _)
              rw [← hzu]
              exact detourUnitFlow_far_bound hd hA x B hreg (mem_sdiff.mp hy).1 hfar)
        _ = (∑ y ∈ boxZ d 0 A \ liftBlocked d l x B, lam (projPt d l x y)) *
              (C_far d * Z_edge d (liftBlocked d l x B) (liftPt d l x u, j) *
                (1 + (torusDist d (l + 3) x u : ℝ)) ^ (1 - (d : ℝ))) := (sum_mul _ _ _).symm
        _ ≤ 1 * (C_far d * Z_edge d (liftBlocked d l x B) (liftPt d l x u, j) *
              (1 + (torusDist d (l + 3) x u : ℝ)) ^ (1 - (d : ℝ))) :=
            mul_le_mul_of_nonneg_right (sum_lam_boxZ_le_one hL x B lam hlam_nn hlam_sum)
              (mul_nonneg (mul_nonneg (le_of_lt (C_far_pos d)) (le_trans zero_le_one (Z_edge_ge_one _ _ _)))
                (Real.rpow_nonneg (by positivity) _))
        _ = _ := one_mul _
    exact (mul_le_mul_of_nonneg_right hrc (abs_nonneg _)).trans (by simpa using hsup)
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (le_of_lt (C_far_pos d)) (le_trans zero_le_one (Z_edge_ge_one _ _ _)))
      (Real.rpow_nonneg (by positivity) _)
  · rw [abs_zero]
    exact mul_nonneg (mul_nonneg (le_of_lt (C_far_pos d)) (le_trans zero_le_one (Z_edge_ge_one _ _ _)))
      (Real.rpow_nonneg (by positivity) _)

open Classical in
lemma torusDetourFlow_far_sq_exp {Ω : Type*} [Fintype Ω] {d l A : ℕ} (hd : 3 ≤ d)
    (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x : X d l) (lam : Ω → X d l → ℝ)
    (hlam_nn : ∀ ω z, 0 ≤ lam ω z) (hlam_sum : ∀ ω, ∑ z : X d l, lam ω z ≤ 1)
    {u : X d l} (hu : 3 * A < torusDist d (l + 3) x u) (j : Fin d) :
    ∑ ω : Ω, w ω * (if G ω then (torusDetourFlow d l A hd x (B ω) (lam ω) (u, j)) ^ 2 else 0) ≤
      (C_far d) ^ 2 * C_Z d * (1 + (torusDist d (l + 3) x u : ℝ)) ^ (2 - 2 * (d : ℝ)) := by
  have hsq_exp : ((1 + (torusDist d (l + 3) x u : ℝ)) ^ (1 - (d : ℝ))) ^ 2 =
      (1 + (torusDist d (l + 3) x u : ℝ)) ^ (2 - 2 * (d : ℝ)) := by
    rw [← Real.rpow_two, ← Real.rpow_mul (by positivity)]; congr 1; ring
  have hpt : ∀ ω : Ω, (torusDetourFlow d l A hd x (B ω) (lam ω) (u, j)) ^ 2 ≤
      ((C_far d) ^ 2 * (1 + (torusDist d (l + 3) x u : ℝ)) ^ (2 - 2 * (d : ℝ))) *
        (Z_edge d (liftBlocked d l x (B ω)) (liftPt d l x u, j)) ^ 2 := fun ω => by
    have h1 := torusDetourFlow_far_pointwise hd hA hL x (B ω) (lam ω) (hlam_nn ω) (hlam_sum ω) hu j
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow, mul_pow, hsq_exp] at h2; linarith
  calc ∑ ω : Ω, w ω * (if G ω then (torusDetourFlow d l A hd x (B ω) (lam ω) (u, j)) ^ 2 else 0)
      ≤ ∑ ω : Ω, w ω * (if G ω then
          ((C_far d) ^ 2 * (1 + (torusDist d (l + 3) x u : ℝ)) ^ (2 - 2 * (d : ℝ))) *
            (Z_edge d (liftBlocked d l x (B ω)) (liftPt d l x u, j)) ^ 2 else 0) :=
        sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (by split_ifs; exact hpt ω; exact le_rfl) (hw_nn ω))
    _ = ((C_far d) ^ 2 * (1 + (torusDist d (l + 3) x u : ℝ)) ^ (2 - 2 * (d : ℝ))) *
          ∑ ω : Ω, w ω * (if G ω then (Z_edge d (liftBlocked d l x (B ω)) (liftPt d l x u, j)) ^ 2 else 0) := by
        rw [mul_sum]; exact sum_congr rfl (fun ω _ => by split_ifs <;> ring)
    _ ≤ ((C_far d) ^ 2 * (1 + (torusDist d (l + 3) x u : ℝ)) ^ (2 - 2 * (d : ℝ))) * C_Z d :=
        mul_le_mul_of_nonneg_left
          (Z_edge_second_moment_eq12 hd w hw_nn hw_sum G B hp0 hp hsparse x (liftPt d l x u, j))
          (mul_nonneg (sq_nonneg _) (Real.rpow_nonneg (by positivity) _))
    _ = _ := by ring

/-! ## Section 3: Divergence Cutoff Error (eq 13) -/

noncomputable def C13 (d : ℕ) : ℝ :=
  (d : ℝ) ^ 2 * (10 * (20 : ℝ) ^ (d - 1) * C_far d) ^ 2 * C_Z d

lemma C13_pos {d : ℕ} (hd : 3 ≤ d) : 0 < C13 d := by
  unfold C13; have := C_far_pos d; have := C_Z_pos d; positivity

open Classical in
theorem div_cutoff_error_eq13 {Ω : Type*} [Fintype Ω] {d l A : ℕ} (hd : 3 ≤ d)
    (hA : A0 d ≤ A) (hL : 40 * A ≤ l + 3)
    (w : Ω → ℝ) (hw_nn : ∀ ω, 0 ≤ w ω) (hw_sum : ∑ ω : Ω, w ω = 1)
    (G : Ω → Prop) (B : Ω → Finset (X d l)) {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ p_thresh d)
    (hsparse : ∀ S : Finset (X d l), IsSparseTorus d l (M0_sp d) α_sp S →
      ∑ ω ∈ univ.filter (fun ω => G ω ∧ S ⊆ B ω), w ω ≤ p ^ S.card)
    (x : X d l) (lam : Ω → X d l → ℝ)
    (hlam_nn : ∀ ω z, 0 ≤ lam ω z) (hlam_sum : ∀ ω, ∑ z : X d l, lam ω z ≤ 1)
    (hlam_supp : ∀ ω z, (A < torusDist d (l + 3) x z ∨ z ∈ B ω) → lam ω z = 0) :
    let J := fun ω => torusDetourFlow d l A hd x (B ω) (lam ω)
    ∑ ω : Ω, w ω * (if G ω then
        ∑ z : X d l, (divTorus d (l + 3) (J ω) z - if isRegularAt d l A x (B ω) then lam ω z else 0) ^ 2
      else 0) ≤ C13 d * ((l + 3 : ℝ) ^ (-(d : ℤ))) := by
  classical
  have : NeZero (l + 3) := neZero_add_three l
  dsimp only
  set J := fun ω => torusDetourFlow d l A hd x (B ω) (lam ω)
  have hA300 : 300 ≤ A := by unfold A0 at hA; omega
  have hLpos : (0 : ℝ) < ((l + 3 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hLcast : ((l + 3 : ℕ) : ℝ) = (l + 3 : ℝ) := by push_cast; rfl
  let Ann : Finset (X d l) := univ.filter (fun u => torusDist d (l + 3) x u ≤ (l + 3) / 5 + 1)
  have hpt_err : ∀ (ω : Ω) (u : X d l),
      (divTorus d (l + 3) (J ω) u - if isRegularAt d l A x (B ω) then lam ω u else 0) ^ 2 ≤
      if u ∈ Ann then
        (d : ℝ) * (10 * (20 : ℝ) ^ (d - 1) * C_far d) ^ 2 * (((l + 3 : ℕ) : ℝ) ^ (-2 * (d : ℤ))) *
          ∑ j : Fin d, (Z_edge d (liftBlocked d l x (B ω)) (liftPt d l x u - LatticeNash.eVec d j, j)) ^ 2
      else 0 := by
    intro ω u
    by_cases hreg : isRegularAt d l A x (B ω)
    · simp only [hreg, ↓reduceIte]
      set z := liftPt d l x u; set BL := liftBlocked d l x (B ω)
      have hzu : linfDist 0 z = torusDist d (l + 3) x u := linfDist_zero_liftPt d l x u
      by_cases huAnn : u ∈ Ann
      · simp only [huAnn, ↓reduceIte]
        have hz_le : linfDist 0 z ≤ (l + 3) / 5 + 1 := by
          have := (mem_filter.mp huAnn).2; omega
        set F := liftSuperposedFlow d l A hd x (B ω) (lam ω)
        have hJ_eq : ∀ (w : ZPt d) (j : Fin d), linfDist 0 w ≤ (l + 3) / 4 →
            J ω (projPt d l x w, j) = radCutoff d (l + 3) w * F (w, j) := fun w j hw => by
          simp only [J, torusDetourFlow, hreg, ↓reduceIte, liftPt_projPt_of_le d l x hw]
          by_cases hw5 : linfDist 0 w ≤ (l + 3) / 5
          · simp only [hw5, ↓reduceIte]; rfl
          · simp only [hw5, ↓reduceIte]
            have hge : ((l + 3 : ℕ) : ℝ) / 5 ≤ (linfDist 0 w : ℝ) := by
              have : l + 3 < 5 * linfDist 0 w := by omega
              have hR : ((l + 3 : ℕ) : ℝ) < 5 * (linfDist 0 w : ℝ) := by exact_mod_cast this
              linarith
            rw [radCutoff_eq_zero_of_ge (by omega) hge, zero_mul]
        have hz_lift : linfDist 0 z ≤ (l + 3) / 4 := by omega
        have hzm_lift : ∀ j : Fin d, linfDist 0 (z - LatticeNash.eVec d j) ≤ (l + 3) / 4 := fun j => by
          have htri := linfDist_triangle 0 z (z - LatticeNash.eVec d j)
          have h1 : linfDist z (z - LatticeNash.eVec d j) ≤ 1 :=
            LatticeNash.linfDist_le_one_of_l1Adj (LatticeNash.l1Adj_sub_eVec z j)
          omega
        have hdivJ : divTorus d (l + 3) (J ω) u =
            radCutoff d (l + 3) z * divZ d F z +
              ∑ j : Fin d, (radCutoff d (l + 3) z - radCutoff d (l + 3) (z - LatticeNash.eVec d j)) *
                F (z - LatticeNash.eVec d j, j) := by
          unfold divTorus divZ
          have h1 : ∀ j : Fin d, J ω (u, j) = radCutoff d (l + 3) z * F (z, j) := fun j => by
            have := hJ_eq z j hz_lift; rwa [projPt_liftPt] at this
          have h2 : ∀ j : Fin d, J ω (u - eVecT d (l + 3) j, j) =
              radCutoff d (l + 3) (z - LatticeNash.eVec d j) * F (z - LatticeNash.eVec d j, j) := fun j => by
            have := hJ_eq (z - LatticeNash.eVec d j) j (hzm_lift j)
            rwa [projPt_sub_eVec, projPt_liftPt] at this
          simp_rw [h1, h2, mul_sum, ← sum_add_distrib]
          exact sum_congr rfl (fun _ _ => by ring)
        have hdivF : divZ d F z = lam ω u := by
          unfold F liftSuperposedFlow
          rw [divZ_finset_sum]
          have hterm : ∀ y ∈ boxZ d 0 A \ BL,
              divZ d (fun e => lam ω (projPt d l x y) * detourUnitFlow d (by omega) BL y e) z =
                if z = y then lam ω (projPt d l x y) else 0 := fun y hy => by
            rw [divZ_smul]
            have hyA : y ∈ boxZ d 0 A := (mem_sdiff.mp hy).1
            have hyB : y ∉ BL := (mem_sdiff.mp hy).2
            have hy11 : y ∈ boxZ d 0 (11 * A) := (mem_boxZ_iff _ _ _).mpr (by have := (mem_boxZ_iff _ _ _).mp hyA; omega)
            rw [divZ_detourUnitFlow hd BL hyB (hreg.1 y hy11) (rerouteMap_dist_le_of_regular hd hA x (B ω) hreg hyA) z]
            split_ifs <;> ring
          rw [sum_congr rfl hterm]
          by_cases hzmem : z ∈ boxZ d 0 A \ BL
          · rw [sum_eq_single z (fun y _ hyz => by simp [Ne.symm hyz]) (fun h => absurd hzmem h)]
            simp only [↓reduceIte, z, projPt_liftPt]
          · rw [sum_eq_zero (fun y hy => by have : z ≠ y := fun h => hzmem (h ▸ hy); simp [this])]
            symm; apply hlam_supp ω u
            by_cases hzA : linfDist 0 z ≤ A
            · right
              have hzBL : z ∈ BL := by by_contra hnot; exact hzmem (mem_sdiff.mpr ⟨(mem_boxZ_iff _ _ _).mpr hzA, hnot⟩)
              have := ((mem_liftBlocked_iff d l x (B ω) z).mp hzBL).2
              rwa [projPt_liftPt] at this
            · left; omega
        have hrc_lam : radCutoff d (l + 3) z * lam ω u = lam ω u := by
          by_cases hlu : lam ω u = 0
          · rw [hlu, mul_zero]
          · have huA : torusDist d (l + 3) x u ≤ A := by
              by_contra hgt; exact hlu (hlam_supp ω u (Or.inl (by omega)))
            have hz10 : (linfDist 0 z : ℝ) ≤ ((l + 3 : ℕ) : ℝ) / 10 := by
              have : 10 * linfDist 0 z ≤ l + 3 := by omega
              have hR : 10 * (linfDist 0 z : ℝ) ≤ ((l + 3 : ℕ) : ℝ) := by exact_mod_cast this
              linarith
            rw [radCutoff_eq_one_of_le (by omega) hz10, one_mul]
        rw [hdivJ, hdivF, hrc_lam, add_sub_cancel_left]
        have hterm_j : ∀ j : Fin d,
            |(radCutoff d (l + 3) z - radCutoff d (l + 3) (z - LatticeNash.eVec d j)) *
              F (z - LatticeNash.eVec d j, j)| ≤
            (10 * (20 : ℝ) ^ (d - 1) * C_far d) * (((l + 3 : ℕ) : ℝ) ^ (-(d : ℤ))) *
              Z_edge d BL (z - LatticeNash.eVec d j, j) := fun j => by
          by_cases hinner : linfDist 0 z + 1 ≤ (l + 3) / 10
          · have hz1 : (linfDist 0 z : ℝ) ≤ ((l + 3 : ℕ) : ℝ) / 10 := by
              have : 10 * linfDist 0 z ≤ l + 3 := by omega
              linarith [show (10 : ℝ) * (linfDist 0 z : ℝ) ≤ ((l + 3 : ℕ) : ℝ) by exact_mod_cast this]
            have hz2 : (linfDist 0 (z - LatticeNash.eVec d j) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) / 10 := by
              have htri := linfDist_triangle 0 z (z - LatticeNash.eVec d j)
              have h1 : linfDist z (z - LatticeNash.eVec d j) ≤ 1 :=
                LatticeNash.linfDist_le_one_of_l1Adj (LatticeNash.l1Adj_sub_eVec z j)
              have : 10 * linfDist 0 (z - LatticeNash.eVec d j) ≤ l + 3 := by omega
              linarith [show (10 : ℝ) * (linfDist 0 (z - LatticeNash.eVec d j) : ℝ) ≤ ((l + 3 : ℕ) : ℝ) by exact_mod_cast this]
            rw [radCutoff_eq_one_of_le (by omega) hz1, radCutoff_eq_one_of_le (by omega) hz2, sub_self, zero_mul, abs_zero]
            exact mul_nonneg (mul_nonneg (by have := C_far_pos d; positivity) (by positivity))
              (le_trans zero_le_one (Z_edge_ge_one _ _ _))
          · have hdist_zm : 3 * A < linfDist 0 (z - LatticeNash.eVec d j) ∧
                l + 3 ≤ 20 * (1 + linfDist 0 (z - LatticeNash.eVec d j)) := by
              have htri := linfDist_triangle 0 (z - LatticeNash.eVec d j) z
              have h1 : linfDist (z - LatticeNash.eVec d j) z ≤ 1 := by
                rw [linfDist_comm]; exact LatticeNash.linfDist_le_one_of_l1Adj (LatticeNash.l1Adj_sub_eVec z j)
              omega
            have hlip : |radCutoff d (l + 3) z - radCutoff d (l + 3) (z - LatticeNash.eVec d j)| ≤ 10 / ((l + 3 : ℕ) : ℝ) := by
              have h1 := radCutoff_lipschitz (by omega : 0 < l + 3) z (z - LatticeNash.eVec d j)
              have h2 : (linfDist z (z - LatticeNash.eVec d j) : ℝ) ≤ 1 := by
                exact_mod_cast (LatticeNash.linfDist_le_one_of_l1Adj (LatticeNash.l1Adj_sub_eVec z j) :
                  linfDist z (z - LatticeNash.eVec d j) ≤ 1)
              calc _ ≤ (10 / ((l + 3 : ℕ) : ℝ)) * (linfDist z (z - LatticeNash.eVec d j) : ℝ) := h1
                _ ≤ (10 / ((l + 3 : ℕ) : ℝ)) * 1 := mul_le_mul_of_nonneg_left h2 (by positivity)
                _ = 10 / ((l + 3 : ℕ) : ℝ) := mul_one _
            have hF_le : |F (z - LatticeNash.eVec d j, j)| ≤
                C_far d * Z_edge d BL (z - LatticeNash.eVec d j, j) *
                  (1 + (linfDist 0 (z - LatticeNash.eVec d j) : ℝ)) ^ (1 - (d : ℝ)) := by
              unfold F liftSuperposedFlow
              calc _ ≤ ∑ y ∈ boxZ d 0 A \ BL, lam ω (projPt d l x y) *
                    (C_far d * Z_edge d BL (z - LatticeNash.eVec d j, j) *
                      (1 + (linfDist 0 (z - LatticeNash.eVec d j) : ℝ)) ^ (1 - (d : ℝ))) :=
                  (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun y hy => by
                    rw [abs_mul, abs_of_nonneg (hlam_nn ω _)]
                    exact mul_le_mul_of_nonneg_left
                      (detourUnitFlow_far_bound hd hA x (B ω) hreg (mem_sdiff.mp hy).1 hdist_zm.1) (hlam_nn ω _)))
                _ = (∑ y ∈ boxZ d 0 A \ BL, lam ω (projPt d l x y)) * _ := (sum_mul _ _ _).symm
                _ ≤ 1 * _ := mul_le_mul_of_nonneg_right
                    (sum_lam_boxZ_le_one hL x (B ω) (lam ω) (hlam_nn ω) (hlam_sum ω))
                    (mul_nonneg (mul_nonneg (le_of_lt (C_far_pos d)) (le_trans zero_le_one (Z_edge_ge_one _ _ _)))
                      (Real.rpow_nonneg (by positivity) _))
                _ = _ := one_mul _
            have hrpow : (1 + (linfDist 0 (z - LatticeNash.eVec d j) : ℝ)) ^ (1 - (d : ℝ)) ≤
                (20 : ℝ) ^ (d - 1) * ((l + 3 : ℕ) : ℝ) ^ (1 - (d : ℝ)) := by
              have hle : ((l + 3 : ℕ) : ℝ) / 20 ≤ 1 + (linfDist 0 (z - LatticeNash.eVec d j) : ℝ) := by
                rw [div_le_iff₀ (by norm_num)]
                have : ((l + 3 : ℕ) : ℝ) ≤ 20 * (1 + (linfDist 0 (z - LatticeNash.eVec d j) : ℝ)) := by exact_mod_cast hdist_zm.2
                linarith
              have hd_np : (1 : ℝ) - (d : ℝ) ≤ 0 := by have : (3 : ℝ) ≤ (d : ℝ) := (by exact_mod_cast hd); linarith
              have hp := Real.rpow_le_rpow_of_nonpos (z := 1 - (d : ℝ)) (by positivity) hle hd_np
              rw [Real.div_rpow (le_of_lt hLpos) (by norm_num)] at hp
              have hinv : (20 : ℝ) ^ (1 - (d : ℝ)) = ((20 : ℝ) ^ (d - 1))⁻¹ := by
                rw [show (1 : ℝ) - (d : ℝ) = -(((d - 1 : ℕ) : ℝ)) by rw [Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_one]; ring,
                  Real.rpow_neg (by norm_num), Real.rpow_natCast]
              rw [hinv, div_inv_eq_mul, mul_comm] at hp; exact hp
            have hLpow : (10 / ((l + 3 : ℕ) : ℝ)) * ((20 : ℝ) ^ (d - 1) * ((l + 3 : ℕ) : ℝ) ^ (1 - (d : ℝ))) =
                10 * (20 : ℝ) ^ (d - 1) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℤ)) := by
              rw [← Real.rpow_intCast ((l + 3 : ℕ) : ℝ) (-(d : ℤ)), Int.cast_neg, Int.cast_natCast,
                div_eq_mul_inv, ← Real.rpow_neg_one ((l + 3 : ℕ) : ℝ)]
              calc 10 * ((l + 3 : ℕ) : ℝ) ^ (-1 : ℝ) * ((20 : ℝ) ^ (d - 1) * ((l + 3 : ℕ) : ℝ) ^ (1 - (d : ℝ)))
                  = 10 * (20 : ℝ) ^ (d - 1) * (((l + 3 : ℕ) : ℝ) ^ (-1 : ℝ) * ((l + 3 : ℕ) : ℝ) ^ (1 - (d : ℝ))) := by ring
                _ = 10 * (20 : ℝ) ^ (d - 1) * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℝ)) := by
                    rw [← Real.rpow_add hLpos]; congr 2; ring
            rw [abs_mul]
            calc |radCutoff d (l + 3) z - radCutoff d (l + 3) (z - LatticeNash.eVec d j)| * |F (z - LatticeNash.eVec d j, j)|
                ≤ (10 / ((l + 3 : ℕ) : ℝ)) * (C_far d * Z_edge d BL (z - LatticeNash.eVec d j, j) *
                    ((20 : ℝ) ^ (d - 1) * ((l + 3 : ℕ) : ℝ) ^ (1 - (d : ℝ)))) :=
                  mul_le_mul hlip (hF_le.trans (mul_le_mul_of_nonneg_left hrpow
                    (mul_nonneg (le_of_lt (C_far_pos d)) (le_trans zero_le_one (Z_edge_ge_one _ _ _)))))
                    (abs_nonneg _) (by positivity)
              _ = ((10 / ((l + 3 : ℕ) : ℝ)) * ((20 : ℝ) ^ (d - 1) * ((l + 3 : ℕ) : ℝ) ^ (1 - (d : ℝ)))) *
                    C_far d * Z_edge d BL (z - LatticeNash.eVec d j, j) := by ring
              _ = _ := by rw [hLpow]; ring
        have hcs := sum_mul_sq_le_sq_mul_sq (univ : Finset (Fin d)) (fun _ => (1 : ℝ))
          (fun j => Z_edge d BL (z - LatticeNash.eVec d j, j))
        simp only [one_mul, one_pow, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one] at hcs
        have hsum_abs : |∑ j : Fin d, (radCutoff d (l + 3) z - radCutoff d (l + 3) (z - LatticeNash.eVec d j)) *
              F (z - LatticeNash.eVec d j, j)| ≤
            ((10 * (20 : ℝ) ^ (d - 1) * C_far d) * (((l + 3 : ℕ) : ℝ) ^ (-(d : ℤ)))) *
              ∑ j : Fin d, Z_edge d BL (z - LatticeNash.eVec d j, j) := by
          rw [mul_sum]
          exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun j _ => hterm_j j))
        have hLsq : (((l + 3 : ℕ) : ℝ) ^ (-(d : ℤ))) ^ 2 = ((l + 3 : ℕ) : ℝ) ^ (-2 * (d : ℤ)) := by
          rw [← zpow_natCast _ 2, ← zpow_mul]; congr 1; ring
        have hsq := pow_le_pow_left₀ (abs_nonneg _) hsum_abs 2
        rw [sq_abs, mul_pow, mul_pow, hLsq] at hsq
        calc _ ≤ ((10 * (20 : ℝ) ^ (d - 1) * C_far d) ^ 2 * ((l + 3 : ℕ) : ℝ) ^ (-2 * (d : ℤ))) *
              ((d : ℝ) * ∑ j : Fin d, (Z_edge d BL (z - LatticeNash.eVec d j, j)) ^ 2) :=
            hsq.trans (mul_le_mul_of_nonneg_left hcs (by positivity))
          _ = _ := by ring
      · simp only [huAnn, ↓reduceIte]
        have hu_gt : (l + 3) / 5 + 1 < torusDist d (l + 3) x u := by
          have : ¬ torusDist d (l + 3) x u ≤ (l + 3) / 5 + 1 := fun h => huAnn (mem_filter.mpr ⟨mem_univ u, h⟩)
          omega
        have hdiv0 : divTorus d (l + 3) (J ω) u = 0 := by
          unfold divTorus; apply sum_eq_zero; intro j _
          have h1 : J ω (u, j) = 0 := by
            simp only [J, torusDetourFlow, hreg, ↓reduceIte]
            rw [ite_eq_right_iff]; intro hle; exfalso; rw [linfDist_zero_liftPt] at hle; omega
          have h2 : J ω (u - eVecT d (l + 3) j, j) = 0 := by
            simp only [J, torusDetourFlow, hreg, ↓reduceIte]
            rw [ite_eq_right_iff]; intro hle; exfalso
            rw [linfDist_zero_liftPt] at hle
            have htri := torusDist_triangle d (l + 3) x (u - eVecT d (l + 3) j) u
            have hstep : torusDist d (l + 3) (u - eVecT d (l + 3) j) u ≤ 1 := by
              have := torusDist_projPt_le d l x (liftPt d l x u - LatticeNash.eVec d j) (liftPt d l x u)
              rw [projPt_sub_eVec, projPt_liftPt] at this
              have h1' : linfDist (liftPt d l x u - LatticeNash.eVec d j) (liftPt d l x u) ≤ 1 := by
                rw [linfDist_comm]; exact LatticeNash.linfDist_le_one_of_l1Adj (LatticeNash.l1Adj_sub_eVec _ j)
              exact this.trans h1'
            omega
          rw [h1, h2, sub_self]
        have hlam0 : lam ω u = 0 := hlam_supp ω u (Or.inl (by omega))
        rw [hdiv0, hlam0]; norm_num
    · simp only [hreg, ↓reduceIte, sub_zero]
      have hdiv0 : divTorus d (l + 3) (J ω) u = 0 := by
        unfold divTorus; apply sum_eq_zero; intro j _
        simp only [J, torusDetourFlow, hreg, ↓reduceIte, sub_self]
      rw [hdiv0, zero_pow (by norm_num : 2 ≠ 0)]; split_ifs <;> positivity
  have hAnn_card : (Ann.card : ℝ) ≤ ((l + 3 : ℕ) : ℝ) ^ d := by
    have h1 := card_torusBall_le d (l + 3) x ((l + 3) / 5 + 1)
    have h2 : Ann.card ≤ (univ.filter (fun u : X d l => torusDist d (l + 3) u x ≤ (l + 3) / 5 + 1)).card :=
      card_le_card (fun u hu => mem_filter.mpr ⟨mem_univ u, by rw [torusDist_comm]; exact (mem_filter.mp hu).2⟩)
    have h3 : 2 * ((l + 3) / 5 + 1) + 1 ≤ l + 3 := by omega
    exact_mod_cast (h2.trans h1).trans (Nat.pow_le_pow_left h3 d)
  set K : ℝ := (d : ℝ) * (10 * (20 : ℝ) ^ (d - 1) * C_far d) ^ 2 * (((l + 3 : ℕ) : ℝ) ^ (-2 * (d : ℤ)))
  have hK_nn : 0 ≤ K := by dsimp only [K]; positivity
  calc ∑ ω : Ω, w ω * (if G ω then
          ∑ u : X d l, (divTorus d (l + 3) (J ω) u - if isRegularAt d l A x (B ω) then lam ω u else 0) ^ 2 else 0)
      ≤ ∑ ω : Ω, w ω * (if G ω then
          ∑ u ∈ Ann, K * ∑ j : Fin d, (Z_edge d (liftBlocked d l x (B ω)) (liftPt d l x u - LatticeNash.eVec d j, j)) ^ 2
        else 0) :=
        sum_le_sum (fun ω _ => mul_le_mul_of_nonneg_left (by
          by_cases hG : G ω
          · simp only [hG, ↓reduceIte]
            calc ∑ u : X d l, (divTorus d (l + 3) (J ω) u - if isRegularAt d l A x (B ω) then lam ω u else 0) ^ 2
                ≤ ∑ u : X d l, if u ∈ Ann then
                    K * ∑ j : Fin d, (Z_edge d (liftBlocked d l x (B ω)) (liftPt d l x u - LatticeNash.eVec d j, j)) ^ 2
                  else 0 := sum_le_sum (fun u _ => hpt_err ω u)
              _ = ∑ u ∈ Ann, K * ∑ j : Fin d,
                    (Z_edge d (liftBlocked d l x (B ω)) (liftPt d l x u - LatticeNash.eVec d j, j)) ^ 2 := by
                  rw [← sum_filter]; refine sum_congr (by ext u; simp) (fun _ _ => rfl)
          · simp [hG]) (hw_nn ω))
    _ = K * ∑ u ∈ Ann, ∑ j : Fin d, ∑ ω : Ω, w ω * (if G ω then
          (Z_edge d (liftBlocked d l x (B ω)) (liftPt d l x u - LatticeNash.eVec d j, j)) ^ 2 else 0) := by
        have h1 : ∀ ω : Ω, w ω * (if G ω then
            ∑ u ∈ Ann, K * ∑ j : Fin d, (Z_edge d (liftBlocked d l x (B ω)) (liftPt d l x u - LatticeNash.eVec d j, j)) ^ 2 else 0) =
            K * ∑ u ∈ Ann, ∑ j : Fin d, w ω * (if G ω then
              (Z_edge d (liftBlocked d l x (B ω)) (liftPt d l x u - LatticeNash.eVec d j, j)) ^ 2 else 0) := fun ω => by
          by_cases hG : G ω
          · simp only [hG, ↓reduceIte]
            rw [← mul_sum, mul_left_comm, mul_sum]
            congr 1; exact sum_congr rfl (fun u _ => mul_sum _ _ _)
          · simp [hG]
        simp_rw [h1]; rw [← mul_sum]; congr 1
        rw [sum_comm]; exact sum_congr rfl (fun u _ => sum_comm)
    _ ≤ K * ∑ _u ∈ Ann, ∑ _j : Fin d, C_Z d :=
        mul_le_mul_of_nonneg_left
          (sum_le_sum (fun u _ => sum_le_sum (fun j _ =>
            Z_edge_second_moment_eq12 hd w hw_nn hw_sum G B hp0 hp hsparse x _))) hK_nn
    _ = K * ((Ann.card : ℝ) * ((d : ℝ) * C_Z d)) := by
        simp [sum_const, nsmul_eq_mul]
    _ ≤ K * (((l + 3 : ℕ) : ℝ) ^ d * ((d : ℝ) * C_Z d)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hAnn_card (by have := C_Z_pos d; positivity)) hK_nn
    _ = C13 d * ((l + 3 : ℝ) ^ (-(d : ℤ))) := by
        dsimp only [K]
        have hLp : ((l + 3 : ℕ) : ℝ) ^ (-2 * (d : ℤ)) * ((l + 3 : ℕ) : ℝ) ^ d = ((l + 3 : ℕ) : ℝ) ^ (-(d : ℤ)) := by
          rw [← zpow_natCast ((l + 3 : ℕ) : ℝ) d, ← zpow_add₀ (ne_of_gt hLpos)]; congr 1; ring
        calc (d : ℝ) * (10 * (20 : ℝ) ^ (d - 1) * C_far d) ^ 2 * ((l + 3 : ℕ) : ℝ) ^ (-2 * (d : ℤ)) *
              (((l + 3 : ℕ) : ℝ) ^ d * ((d : ℝ) * C_Z d))
            = (d : ℝ) ^ 2 * (10 * (20 : ℝ) ^ (d - 1) * C_far d) ^ 2 * C_Z d *
                (((l + 3 : ℕ) : ℝ) ^ (-2 * (d : ℤ)) * ((l + 3 : ℕ) : ℝ) ^ d) := by ring
          _ = C13 d * ((l + 3 : ℕ) : ℝ) ^ (-(d : ℤ)) := by unfold C13; rw [hLp]
          _ = _ := by rw [hLcast]

end Conjectures.EdgePublic.TothArcDiscrepancyRate.DetourFlowBounds
