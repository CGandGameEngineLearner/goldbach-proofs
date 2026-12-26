import Conjectures.Goldbach.Ogp06LocalLaw.Major.Block

/-!
SPDX-License-Identifier: Apache-2.0
Adapted from the Goldbach-Proofs contributors, revision
00747d4e7d08e05139c4c9d2d3a0bf8208786d99.
Sources include MoebiusShiftedPrimesSubexpShift and ChowlaLiouvilleUniformShifts.CuHLSCore.
Here the short column is an arbitrary bounded sequence.
-/

namespace OGP.Gain
open scoped Real Classical BigOperators FourierTransform
open Complex MeasureTheory Filter Topology
open GoldbachQuasiRh GoldbachTypeI GoldbachVaughan GoldbachMod8a

private lemma norm_nat_cpow_I {k : ℕ} (hk : 0 < k) (u : ℝ) :
    ‖(k : ℂ) ^ ((u : ℂ) * Complex.I)‖ = 1 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hk_pos]
  simp [Complex.mul_I_re]
set_option maxHeartbeats 800000 in
private lemma nat_mul_cpow (m n : ℕ) (c : ℂ) :
    ((m * n : ℕ) : ℂ) ^ c = (m : ℂ) ^ c * (n : ℂ) ^ c := by
  rw [Nat.cast_mul, ← Complex.ofReal_natCast m, ← Complex.ofReal_natCast n,
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n)]
set_option maxHeartbeats 800000 in
lemma bilinear_hybrid_l2_bound
    (h_hls : ∀ (Q : ℕ) [NeZero Q] (X : ℕ), 1 ≤ X → ∀ (T : ℝ), 1 ≤ T → ∀ (c : ℕ → ℂ),
      (∑ χ : DirichletCharacter ℂ Q,
        ∫ t in Set.Icc (-T) T,
          ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod Q) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) ≤
      Real.exp 1 * Real.sqrt Real.pi * (Q.totient : ℝ) * (T + 16 * (X : ℝ) / (Q : ℝ)) *
        ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2)
    {M N q h : ℕ} {Z : Column} [NeZero (q * h)]
    (hM : 1 ≤ M) (hN : 1 ≤ N)
    {T Bbeta : ℝ} (hT : 1 ≤ T) (hBbeta : 0 ≤ Bbeta)
    (v0 : ℝ) (β : ℕ → ℂ) (hβ : ∀ n ∈ Finset.Ioc N (2 * N), ‖β n‖ ≤ Bbeta) :
    let X := M * N
    (∑ χ : DirichletCharacter ℂ (q * h),
      ∫ t in Set.Icc (-T) T, ‖shortPoly M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ ^ 2) ≤
    4 * Real.exp 1 * Real.sqrt Real.pi * ((q * h).totient : ℝ) *
      (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) := by
  intro X
  have hX1 : 1 ≤ X := Nat.mul_pos hM hN
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let α : ℕ → ℂ := fun m =>
    (if m.Coprime h then (1 : ℂ) else 0) * Z.value m * (m : ℂ) ^ ((v0 : ℂ) * Complex.I)
  let c : ℕ → ℂ := fun k =>
    ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0
  have hα_le : ∀ m ∈ Finset.Ioc M (2 * M), ‖α m‖ ≤ 1 := by
    intro m hm
    have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
    dsimp only [α]
    rw [norm_mul, norm_nat_cpow_I hm_pos, mul_one]
    exact coeff_bd h Z m
  have hprod_eq : ∀ (χ : DirichletCharacter ℂ (q * h)) (t : ℝ),
      shortPoly M h Z v0 (q * h) χ t * q30 N β (q * h) χ t =
      (X : ℂ)⁻¹ * ∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I) := by
    intro χ t
    unfold shortPoly q30
    have hMN : (M : ℂ)⁻¹ * (N : ℂ)⁻¹ = (X : ℂ)⁻¹ := by
      dsimp only [X]; push_cast; rw [mul_inv]
    rw [show (M : ℂ)⁻¹ * (∑ m ∈ Finset.Ioc M (2 * M), _) * ((N : ℂ)⁻¹ * ∑ n ∈ Finset.Ioc N (2 * N), _) =
        ((M : ℂ)⁻¹ * (N : ℂ)⁻¹) * ((∑ m ∈ Finset.Ioc M (2 * M), _) * (∑ n ∈ Finset.Ioc N (2 * N), _)) by ring,
      hMN]
    congr 1
    rw [Finset.sum_mul_sum]
    have hlhs : (∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
        (χ (m : ZMod (q * h)) * (if m.Coprime h then (1 : ℂ) else 0) * Z.value m * (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I)) *
        (β n * χ (n : ZMod (q * h)) * (n : ℂ) ^ ((t : ℂ) * Complex.I))) =
        ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
          (α m * β n) * χ ((m * n : ℕ) : ZMod (q * h)) * ((m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
      refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      have hn_pos : 0 < n := by have := (Finset.mem_Ioc.mp hn).1; omega
      have hmpow : (m : ℂ) ^ (((t + v0 : ℝ) : ℂ) * Complex.I) =
          (m : ℂ) ^ ((v0 : ℂ) * Complex.I) * (m : ℂ) ^ ((t : ℂ) * Complex.I) := by
        rw [← Complex.cpow_add _ _ (by exact_mod_cast hm_pos.ne')]
        congr 1; push_cast; ring
      have hmnpow : ((m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) =
          (m : ℂ) ^ ((t : ℂ) * Complex.I) * (n : ℂ) ^ ((t : ℂ) * Complex.I) :=
        nat_mul_cpow m n _
      have hchi : χ ((m * n : ℕ) : ZMod (q * h)) = χ (m : ZMod (q * h)) * χ (n : ZMod (q * h)) := by
        rw [Nat.cast_mul, map_mul]
      rw [hmpow, hmnpow, hchi]; dsimp only [α]; ring
    rw [hlhs]
    symm
    calc ∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I)
        = ∑ k ∈ Finset.Ioc X (4 * X), ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
            if m * n = k then (α m * β n) * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I) else 0 := by
          refine Finset.sum_congr rfl fun k _ => ?_
          dsimp only [c]; simp_rw [Finset.sum_mul, ite_mul, zero_mul]
      _ = ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), ∑ k ∈ Finset.Ioc X (4 * X),
            if m * n = k then (α m * β n) * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I) else 0 := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
      _ = ∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N),
            (α m * β n) * χ ((m * n : ℕ) : ZMod (q * h)) * ((m * n : ℕ) : ℂ) ^ ((t : ℂ) * Complex.I) := by
          refine Finset.sum_congr rfl fun m hm => Finset.sum_congr rfl fun n hn => ?_
          have hm' := Finset.mem_Ioc.mp hm
          have hn' := Finset.mem_Ioc.mp hn
          have hmem : m * n ∈ Finset.Ioc X (4 * X) := by
            rw [Finset.mem_Ioc]; dsimp only [X]
            exact ⟨Nat.mul_lt_mul_of_lt_of_le hm'.1 hn'.1.le (by omega),
              by calc m * n ≤ (2 * M) * (2 * N) := Nat.mul_le_mul hm'.2 hn'.2
                _ = 4 * (M * N) := by ring⟩
          rw [Finset.sum_ite_eq _ (m * n), if_pos hmem]
  have hc_norm : ∀ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ≤ Bbeta * (k.divisors.card : ℝ) := by
    intro k hk
    have hk_pos : 0 < k := by have := (Finset.mem_Ioc.mp hk).1; omega
    dsimp only [c]
    have hinner : ∀ m ∈ Finset.Ioc M (2 * M),
        ‖∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0‖ ≤
          if m ∣ k then Bbeta else 0 := by
      intro m hm
      have hm_pos : 0 < m := by have := (Finset.mem_Ioc.mp hm).1; omega
      by_cases hdvd : m ∣ k
      · rw [if_pos hdvd]
        have huniq : (∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0) =
            if k / m ∈ Finset.Ioc N (2 * N) then α m * β (k / m) else 0 := by
          have hiff : ∀ n : ℕ, (m * n = k) ↔ (n = k / m) := fun n => by
            constructor
            · intro h; rw [← h, Nat.mul_div_cancel_left n hm_pos]
            · intro h; rw [h, Nat.mul_div_cancel' hdvd]
          simp_rw [hiff, Finset.sum_ite_eq']
        rw [huniq]
        split_ifs with hkm
        · rw [norm_mul]
          calc ‖α m‖ * ‖β (k / m)‖ ≤ 1 * Bbeta := mul_le_mul (hα_le m hm) (hβ _ hkm) (norm_nonneg _) zero_le_one
            _ = Bbeta := one_mul _
        · rw [norm_zero]; exact hBbeta
      · rw [if_neg hdvd]
        have hzero : (∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0) = 0 :=
          Finset.sum_eq_zero fun n _ => if_neg fun h => hdvd ⟨n, h.symm⟩
        rw [hzero, norm_zero]
    calc ‖∑ m ∈ Finset.Ioc M (2 * M), ∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0‖
        ≤ ∑ m ∈ Finset.Ioc M (2 * M), ‖∑ n ∈ Finset.Ioc N (2 * N), if m * n = k then α m * β n else 0‖ :=
          norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Ioc M (2 * M), (if m ∣ k then Bbeta else 0) := Finset.sum_le_sum hinner
      _ = ∑ m ∈ (Finset.Ioc M (2 * M)).filter (· ∣ k), Bbeta := by rw [Finset.sum_filter]
      _ ≤ ∑ _m ∈ k.divisors, Bbeta := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => hBbeta
          intro m hm
          rw [Finset.mem_filter] at hm
          exact Nat.mem_divisors.mpr ⟨hm.2, hk_pos.ne'⟩
      _ = Bbeta * (k.divisors.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hc_l2 : (∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2) ≤
      4 * (X : ℝ) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 := by
    calc (∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2)
        ≤ ∑ k ∈ Finset.Ioc X (4 * X), (Bbeta * (k.divisors.card : ℝ)) ^ 2 :=
          Finset.sum_le_sum fun k hk => pow_le_pow_left₀ (norm_nonneg _) (hc_norm k hk) 2
      _ = Bbeta ^ 2 * ∑ k ∈ Finset.Ioc X (4 * X), (k.divisors.card : ℝ) ^ 2 := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
      _ ≤ Bbeta ^ 2 * ∑ k ∈ Finset.Icc 1 (4 * X), (k.divisors.card : ℝ) ^ 2 := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => sq_nonneg _) (sq_nonneg _)
          intro k hk; rw [Finset.mem_Ioc] at hk; rw [Finset.mem_Icc]; omega
      _ ≤ Bbeta ^ 2 * (((4 * X : ℕ) : ℝ) * (1 + Real.log ((4 * X : ℕ) : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_left (qf4 (by omega : 1 ≤ 4 * X)) (sq_nonneg _)
      _ = 4 * (X : ℝ) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 := by push_cast; ring
  have hfactor : (∑ χ : DirichletCharacter ℂ (q * h),
        ∫ t in Set.Icc (-T) T, ‖shortPoly M h Z v0 (q * h) χ t * q30 N β (q * h) χ t‖ ^ 2) =
      ((X : ℝ) ^ 2)⁻¹ * ∑ χ : DirichletCharacter ℂ (q * h),
        ∫ t in Set.Icc (-T) T,
          ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun χ _ => ?_
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Icc fun t _ => ?_
    rw [hprod_eq χ t, norm_mul, norm_inv, Complex.norm_natCast, mul_pow, inv_pow]
  rw [hfactor]
  calc ((X : ℝ) ^ 2)⁻¹ * ∑ χ : DirichletCharacter ℂ (q * h),
          ∫ t in Set.Icc (-T) T,
            ‖∑ k ∈ Finset.Ioc X (4 * X), c k * χ (k : ZMod (q * h)) * (k : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2
      ≤ ((X : ℝ) ^ 2)⁻¹ * (Real.exp 1 * Real.sqrt Real.pi * ((q * h).totient : ℝ) *
          (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * ∑ k ∈ Finset.Ioc X (4 * X), ‖c k‖ ^ 2) :=
        mul_le_mul_of_nonneg_left (h_hls (q * h) X hX1 T hT c) (by positivity)
    _ ≤ ((X : ℝ) ^ 2)⁻¹ * (Real.exp 1 * Real.sqrt Real.pi * ((q * h).totient : ℝ) *
          (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) *
          (4 * (X : ℝ) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hc_l2 (by positivity)) (by positivity)
    _ = 4 * Real.exp 1 * Real.sqrt Real.pi * ((q * h).totient : ℝ) *
          (T + 16 * (X : ℝ) / ((q * h : ℕ) : ℝ)) * Bbeta ^ 2 * (1 + Real.log (4 * (X : ℝ))) ^ 3 / (X : ℝ) := by
        field_simp [hXpos.ne']

end OGP.Gain
/- The bilinear estimate is OGP.Gain.bilinear_hybrid_l2_bound from
MoebiusShiftedPrimesSubexpShift. Its continuity argument is adapted below to
the zero offset. The length condition makes the estimate uniform in the modulus. -/
open Finset MeasureTheory GoldbachQuasiRh
open scoped Classical

namespace OGP.Gain
open CU.MA

theorem hls_continuous (M h : ℕ) (Z : Column) (N : ℕ) (β : ℕ → ℂ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) :
    Continuous (fun t : ℝ => ‖shortPoly M h Z 0 Q χ t * q30 N β Q χ t‖ ^ 2) := by
  have hw : Continuous (fun t : ℝ => shortPoly M h Z 0 Q χ t) := by
    unfold shortPoly
    refine continuous_const.mul (continuous_finsetSum _ fun m hm => continuous_const.mul ?_)
    have hm0 : m ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp hm).1).ne'
    exact Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast hm0))
  have hb : Continuous (fun t : ℝ => q30 N β Q χ t) := by
    unfold q30
    refine continuous_const.mul (continuous_finsetSum _ fun n hn => continuous_const.mul ?_)
    have hn0 : n ≠ 0 := (Nat.zero_lt_of_lt (mem_Ioc.mp hn).1).ne'
    exact Continuous.const_cpow (by fun_prop) (.inl (by exact_mod_cast hn0))
  exact (hw.mul hb).norm.pow 2

theorem hls_integrable (M h : ℕ) (Z : Column) (N : ℕ) (β : ℕ → ℂ) (Q : ℕ) (χ : DirichletCharacter ℂ Q) (T : ℝ) :
    IntegrableOn (fun t : ℝ => ‖shortPoly M h Z 0 Q χ t * q30 N β Q χ t‖ ^ 2)
      (Set.Icc (-T) T) volume :=
  (hls_continuous M h Z N β Q χ).integrableOn_Icc

private theorem hls_loss {H X Q B T φ : ℝ} (hL : 10 ≤ Real.log H) (hX : 1 ≤ X)
    (hXH : X ≤ 2 * H) (hQ : 0 < Q) (hT : 1 ≤ T) (hsize : X ≤ 2 * T * Q)
    (hφ : 0 ≤ φ) :
    4 * Real.exp 1 * Real.sqrt Real.pi * φ * (T + 16 * X / Q) *
        (Real.log H ^ B) ^ 2 * (1 + Real.log (4 * X)) ^ 3 / X ≤
      φ * Real.log H ^ (2 * B + 9) * T / X := by
  have hX0 : 0 < X := by linarith
  have hH : 0 < H := by linarith
  have hL0 : 0 < Real.log H := by linarith
  have hT0 : 0 < T := by linarith
  have hbig : T + 16 * X / Q ≤ 33 * T := by
    rw [← le_sub_iff_add_le', div_le_iff₀ hQ]
    linarith
  have hlog0 : 0 ≤ Real.log (4 * X) := Real.log_nonneg (by linarith)
  have hlog : 1 + Real.log (4 * X) ≤ 3 * Real.log H := by
    have hh := Real.log_le_log (by positivity : 0 < 4 * X) (show 4 * X ≤ 8 * H by linarith)
    rw [Real.log_mul (by norm_num) hH.ne'] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)]
  have he : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
  have hp : Real.sqrt Real.pi ≤ 2 :=
    Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith [Real.pi_lt_four]⟩
  have hc : 4 * 3 * 2 * 33 * 3 ^ 3 ≤ Real.log H ^ 6 := by
    exact le_trans (by norm_num : (4:ℝ) * 3 * 2 * 33 * 3 ^ 3 ≤ 10 ^ 6)
      (pow_le_pow_left₀ (by norm_num) hL 6)
  have hpow : Real.log H ^ (2 * B + 9) = (Real.log H ^ B) ^ 2 * Real.log H ^ 9 := by
    rw [Real.rpow_add hL0, mul_comm (2:ℝ) B]
    norm_cast
    rw [← Real.rpow_mul_natCast hL0.le, ← Real.rpow_natCast]
    norm_num
  rw [hpow]
  calc
    _ ≤ 4 * 3 * 2 * φ * (33 * T) * (Real.log H ^ B) ^ 2 * (3 * Real.log H) ^ 3 / X := by
      gcongr
    _ = φ * (Real.log H ^ B) ^ 2 * Real.log H ^ 3 * T * (4 * 3 * 2 * 33 * 3 ^ 3) / X := by ring
    _ ≤ φ * (Real.log H ^ B) ^ 2 * Real.log H ^ 3 * T * Real.log H ^ 6 / X := by gcongr
    _ = _ := by ring

theorem hls {H h s M N : ℕ} {Z : Column} [NeZero (s*h)] {C_beta T : ℝ} {β : ℕ → ℂ}
    (hL : 10 ≤ Real.log (H:ℝ)) (hM : 1 ≤ M) (hN : 1 ≤ N) (hMN : M*N ≤ 2*H)
    (hβ : ∀ n ∈ Ioc N (2*N), ‖β n‖ ≤ Real.log (H:ℝ)^C_beta)
    (hT : 1 ≤ T) (hsize : (M:ℝ)*N ≤ 2*T*((s*h:ℕ):ℝ)) :
    (∑ χ : DirichletCharacter ℂ (s*h),
      ∫ t in Set.Icc (-T) T, ‖shortPoly M h Z 0 (s*h) χ t * q30 N β (s*h) χ t‖^2) ≤
    ((s*h).totient:ℝ) * Real.log (H:ℝ)^(2*C_beta+9)*T/((M:ℝ)*N) := by
  have hB : 0 ≤ Real.log (H:ℝ)^C_beta := Real.rpow_nonneg (by linarith) _
  have hb := OGP.Gain.bilinear_hybrid_l2_bound
    (fun Q _ X hX u hu c => GoldbachSubexp.hybrid_large_sieve_dirichlet Q X hX u
      (lt_of_lt_of_le zero_lt_one hu) c)
    (q := s) (h := h) (Z := Z) hM hN hT hB 0 β hβ
  have hQ : 0 < ((s*h:ℕ):ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (s*h))
  dsimp only at hb
  rw [Nat.cast_mul M N] at hb
  apply hb.trans
  exact hls_loss hL (by exact_mod_cast Nat.mul_pos hM hN)
    (by exact_mod_cast hMN) hQ hT hsize (Nat.cast_nonneg _)

end OGP.Gain
