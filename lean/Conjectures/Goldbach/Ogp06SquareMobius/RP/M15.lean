import Mathlib.LinearAlgebra.PID
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M04
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M05
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M09
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M10
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M13
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M14

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M15.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
open RamanujanPetersson
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.ClassSide
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
theorem ellN_eq_half_sum (N : ℕ) [NeZero N] (hN : 3 ≤ N) (p : ℕ) [Fact p.Prime] (n : ℕ)
    (t : ℤ) (ht : ¬ (p : ℤ) ∣ t) :
    (ellN N p n t : ℚ) = (1 / 2) *
      ∑ f ∈ (Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
          (fun f : ℕ => ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2),
        hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          ((fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
            (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
  rw [ellN_eq_HNs_of_not_dvd N p n t ht]
  by_cases hD : 0 < 4 * (p : ℤ) ^ n - t ^ 2
  · have e : ((p ^ n : ℕ) : ℤ) = (p : ℤ) ^ n := by push_cast; rfl
    have h1 := HNs_one_eq_sum N t (p ^ n) (by rw [e]; exact hD)
    rw [e] at h1
    rw [h1, sum_Icc_int_eq_nat (4 * (p : ℤ) ^ n - t ^ 2)
      (fun f => f ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2)
      (fun f => hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / f ^ 2) * (fixN N (ordMat t (p ^ n) f) : ℚ)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    simp only [mem_filter, mem_Icc] at hf
    rw [fixN_eq_half N hN]
    by_cases hm : ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) % 4 = 0 ∨
        ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) % 4 = 3
    · rw [fixPlus_neg_ordMat N t (p ^ n) ((f : ℕ) : ℤ) (by exact_mod_cast hf.1.1) (by rw [e]; exact hD)
        hf.2 hm]
      ring
    · rw [hurwitzPrim_eq_zero_of_mod _ (by omega)]; simp
  · rw [HNs_eq_zero_of_nonpos N 1 t (p ^ n) (by push_cast; omega)]
    have : (4 * (p : ℤ) ^ n - t ^ 2).toNat = 0 := by omega
    rw [this]
    simp
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.Assembly.Parts
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Finset
theorem exists_ord_part_le (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)‖ ≤
        C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_sum_ellCount_sub_le p
  refine ⟨2 * ((w : ℝ) + 1) * (N : ℝ) ^ 2 * C₁, fun n hn => ?_⟩
  set B : ℝ := ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) with hBdef
  have hB : 0 ≤ B := by positivity
  set Tp : Finset ℤ := (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t) with hTp
  set Fs : ℤ → Finset ℕ := fun t => (Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
    (fun f : ℕ => ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) with hFs
  set g : ℤ → ℤ := symTr ((w : ℤ) + 2) (p ^ n) with hg
  set V : ℕ := variableChangeCard (p ^ n) with hVdef
  have hV : (0 : ℝ) < V := by
    have h2 : 2 ≤ p ^ n := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
    rw [hVdef]; unfold variableChangeCard
    have : 0 < (p ^ n - 1) * (p ^ n) ^ 3 := Nat.mul_pos (by omega) (by positivity)
    exact_mod_cast this
  have hgneg : ∀ t, g (-t) = g t := by
    intro t
    simp only [hg, symTr]
    exact symTrace_neg_of_even _ (by simpa using hw) _ _
  have hX : ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
        g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ) =
      ∑ t ∈ Tp, ∑ f ∈ Fs t, g t * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℤ) *
        (ellCount (GaloisField p n) t f : ℤ) := sum_ord_eq_sum_ellCount p n hn N hpN g
  have hP : ∑ t ∈ Tp, (g t : ℚ) * ellN N p n t =
      ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
        (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) := by
    have h1 : ∀ t ∈ Tp, (g t : ℚ) * ellN N p n t = (1 / 2) *
        (∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
        ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
      intro t ht
      simp only [hTp, mem_filter] at ht
      have key : (g t : ℚ) * ellN N p n t = (1 / 2) * ∑ f ∈ Fs t,
          ((g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
            (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
          (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
            (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
        rw [ellN_eq_half_sum N hN p n t ht.2, mul_left_comm (g t : ℚ),
          Finset.mul_sum (a := (g t : ℚ))]
        congr 1
        refine Finset.sum_congr rfl fun f _ => ?_
        ring
      rw [key, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h2 : ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ) =
        ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) := by
      refine Finset.sum_nbij' (fun t => -t) (fun t => -t) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        simp only [hTp, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, fun h => ht.2 ?_⟩
        simpa using (dvd_neg.mp h)
      · intro t ht
        simp only [hTp, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, fun h => ht.2 ?_⟩
        simpa using (dvd_neg.mp h)
      · intro t _; simp
      · intro t _; simp
      · intro t _
        simp only [hFs, neg_sq, hgneg]
    rw [h2]; ring
  have hR : (∑ t ∈ Tp, (g t : ℚ) * ellN N p n t) - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℚ) / (V : ℚ) =
      -2 * ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) *
        ((ellCount (GaloisField p n) t f : ℚ) / (V : ℚ) -
          hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) / 2) := by
    rw [hP, hX]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun f _ => ?_
    ring
  have hcx : (∑ t ∈ Tp, (g t : ℂ) * (ellN N p n t : ℂ)) -
      2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) / (V : ℂ) =
      (((∑ t ∈ Tp, (g t : ℚ) * ellN N p n t) - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℚ) / (V : ℚ) : ℚ) : ℂ) := by
    push_cast; rfl
  show ‖(∑ t ∈ Tp, (g t : ℂ) * (ellN N p n t : ℂ)) - _‖ ≤ _
  rw [hcx, Complex.norm_ratCast, hR]
  push_cast
  set S : ℝ := ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℝ) * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℝ) *
        ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) with hS
  have hmem : ∀ t ∈ Tp, ∀ f ∈ Fs t, ¬ (p : ℤ) ∣ t ∧ 0 < 4 * (p : ℤ) ^ n - t ^ 2 ∧ 1 ≤ f ∧
      ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 := by
    intro t ht f hf
    simp only [hTp, hFs, mem_filter, mem_Icc] at ht hf
    exact ⟨ht.2, by omega, hf.1.1, hf.2⟩
  have hxnn : ∀ t ∈ Tp, ∀ f ∈ Fs t, 0 ≤ (ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
      (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2 := by
    intro t ht f hf
    obtain ⟨h1, h2, h3, h4⟩ := hmem t ht f hf
    exact ellCount_div_sub_nonneg p n hn t h1 f h3 h4 h2
  have hS : |S| ≤ B * (N : ℝ) ^ 2 * C₁ := by
    have h1 : |S| ≤ ∑ t ∈ Tp, ∑ f ∈ Fs t, B * (N : ℝ) ^ 2 *
        ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun t ht => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun f hf => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hmem t ht f hf
      have hx := hxnn t ht f hf
      have hg : |(g t : ℝ)| ≤ B := abs_symTr_le w p n t (by omega)
      have hfp : (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast fixPlus_le N _
      rw [abs_mul, abs_mul, abs_of_nonneg hx,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ))))]
      have := mul_le_mul hg hfp (Nat.cast_nonneg _) hB
      exact mul_le_mul_of_nonneg_right this hx
    refine h1.trans ?_
    simp only [← Finset.mul_sum]
    have h2 := hC₁ n hn
    have h3 : ∑ t ∈ Tp, ∑ f ∈ Fs t, ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) ≤ C₁ := h2
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  calc |-2 * S| = 2 * |S| := by rw [abs_mul]; norm_num
    _ ≤ 2 * (B * (N : ℝ) ^ 2 * C₁) := by linarith
    _ = _ := by rw [hBdef]; ring
theorem exists_ss_class_le (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)‖ ≤
        C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  obtain ⟨C₀, hC₀⟩ := exists_sum_abs_ellN_ss_le N p hpN
  refine ⟨((w : ℝ) + 1) * C₀, fun n hn => ?_⟩
  have hB : 0 ≤ ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by positivity
  calc _ ≤ ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          ‖(symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) * |(ellN N p n t : ℝ)| := by
        refine Finset.sum_le_sum fun t _ => ?_
        rw [norm_mul, Complex.norm_intCast, Complex.norm_ratCast]
        by_cases h : 4 * (p : ℤ) ^ n ≤ t ^ 2
        · rw [ellN_eq_zero_of_le N p n t h]; simp
        · exact mul_le_mul_of_nonneg_right (abs_symTr_le w p n t (by omega)) (abs_nonneg _)
    _ = ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) *
          ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t, |(ellN N p n t : ℝ)| :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) * C₀ :=
        mul_le_mul_of_nonneg_left (hC₀ n hn) hB
    _ = _ := by ring
theorem exists_ss_curve_le (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)‖ ≤
        C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_card_ss_le p
  refine ⟨2 * ((w : ℝ) + 1) * (N : ℝ) ^ 2 * C₁, fun n hn => ?_⟩
  set B : ℝ := ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) with hBdef
  have hB : 0 ≤ B := by positivity
  have hV : (0 : ℝ) < variableChangeCard (p ^ n) := by
    have h2 : 2 ≤ p ^ n := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
    unfold variableChangeCard
    have : 0 < (p ^ n - 1) * (p ^ n) ^ 3 := Nat.mul_pos (by omega) (by positivity)
    exact_mod_cast this
  set SS : Finset (Fin 5 → GaloisField p n) := (univ : Finset (Fin 5 → GaloisField p n)).filter
    (fun a => (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a)) with hSS
  have hterm : ∀ a ∈ SS, |((symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
      (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℝ)| ≤ B * (N : ℝ) ^ 2 := by
    intro a ha
    simp only [hSS, mem_filter, mem_univ, true_and] at ha
    haveI : (weierstrassOfCoeffs a).IsElliptic := ⟨isUnit_iff_ne_zero.mpr ha.1⟩
    have h1 := abs_symTr_le w p n _ (traceFrob_sq_le p n a ha.1 hn)
    have h2 : (levelPointCount (weierstrassOfCoeffs a) N : ℝ) ≤ (N : ℝ) ^ 2 := by
      exact_mod_cast levelPointCount_le p N hpN (weierstrassOfCoeffs a)
    push_cast
    rw [abs_mul]
    refine mul_le_mul h1 ?_ (abs_nonneg _) hB
    rw [abs_of_nonneg (Nat.cast_nonneg _)]
    exact h2
  have hsum : |((∑ a ∈ SS, symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
      (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℝ)| ≤ (#SS : ℝ) * (B * (N : ℝ) ^ 2) := by
    push_cast
    calc _ ≤ ∑ a ∈ SS, |((symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) : ℝ) *
        (levelPointCount (weierstrassOfCoeffs a) N : ℝ))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ SS, B * (N : ℝ) ^ 2 := by
        refine Finset.sum_le_sum fun a ha => ?_
        have := hterm a ha
        push_cast at this
        exact this
      _ = _ := by simp
  have hnorm : ‖2 * ((∑ a ∈ SS, symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
      (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) / (variableChangeCard (p ^ n) : ℂ)‖ =
      2 * |((∑ a ∈ SS, symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
      (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℝ)| / variableChangeCard (p ^ n) := by
    rw [norm_div, norm_mul, Complex.norm_intCast, Complex.norm_natCast]
    simp
  have hc := hC₁ n hn
  have hcard : (#SS : ℝ) / variableChangeCard (p ^ n) ≤ C₁ := by
    rw [div_le_iff₀ hV]; exact hc
  show ‖2 * ((∑ a ∈ SS, symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
      (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) / (variableChangeCard (p ^ n) : ℂ)‖ ≤ _
  rw [hnorm]
  have hN2 : 0 ≤ 2 * (B * (N : ℝ) ^ 2) := by positivity
  calc _ ≤ 2 * ((#SS : ℝ) * (B * (N : ℝ) ^ 2)) / variableChangeCard (p ^ n) := by
        gcongr
    _ = 2 * (B * (N : ℝ) ^ 2) * ((#SS : ℝ) / variableChangeCard (p ^ n)) := by ring
    _ ≤ 2 * (B * (N : ℝ) ^ 2) * C₁ := mul_le_mul_of_nonneg_left hcard hN2
    _ = _ := by rw [hBdef]; ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Deuring.EllN
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset CongruenceSubgroup
theorem sum_symTr_ellN (N : ℕ) [NeZero N] (hN : 5 ≤ N) (hN0 : 5 ∣ N ∨ 7 ∣ N) (w : ℕ)
    (hw : Even w) (p : ℕ) [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ (C : ℝ) (d : ℕ), ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Finset.Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((ellSumLevel (GaloisField p n) N (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))‖ ≤
        C * (n + 1) ^ d * ramanujanRadius p ((w : ℤ) + 2) ^ n := by
  classical
  have hN3 : 3 ≤ N := by omega
  obtain ⟨C₁, h1⟩ := exists_ord_part_le N hN3 w hw p hpN
  obtain ⟨C₂, h2⟩ := exists_ss_class_le N w p hpN
  obtain ⟨C₃, h3⟩ := exists_ss_curve_le N w p hpN
  refine ⟨|C₁| + |C₂| + |C₃|, 0, fun n hn => ?_⟩
  set g : ℤ → ℤ := symTr ((w : ℤ) + 2) (p ^ n) with hg
  have hsplit1 := Finset.sum_filter_add_sum_filter_not (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n))
    (fun t => (p : ℤ) ∣ t) (fun t => (g t : ℂ) * (ellN N p n t : ℂ))
  have hsplit2 := Finset.sum_filter_add_sum_filter_not
    ((univ : Finset (Fin 5 → GaloisField p n)).filter (fun a => (weierstrassOfCoeffs a).Δ ≠ 0))
    (fun a => (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a))
    (fun a => g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ))
  rw [Finset.filter_filter, Finset.filter_filter] at hsplit2
  have hell : ellSumLevel (GaloisField p n) N g = ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)).filter
      (fun a => (weierstrassOfCoeffs a).Δ ≠ 0),
      g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ) := rfl
  have hdec : (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n),
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((ellSumLevel (GaloisField p n) N (symTr ((w : ℤ) + 2) (p ^ n)) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))) =
      (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)) +
      (∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)) -
      2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ) := by
    rw [← hsplit1, hell, ← hsplit2]
    push_cast
    ring
  rw [hdec]
  have hq : (1 : ℝ) ≤ (p : ℝ) ^ n := one_le_pow₀ (by exact_mod_cast (Fact.out : p.Prime).one_le)
  have hK : ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) ≤ ramanujanRadius p ((w : ℤ) + 2) ^ n := by
    have e : ramanujanRadius p ((w : ℤ) + 2) ^ n = ((p : ℝ) ^ n) ^ (((w : ℝ) + 1) / 2) := by
      unfold ramanujanRadius
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]
      push_cast
      ring_nf
    rw [e]
    exact Real.rpow_le_rpow_of_exponent_le hq (by linarith)
  have hK0 : 0 ≤ ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by positivity
  calc _ ≤ ‖(∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ))‖ + ‖(∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with (p : ℤ) ∣ t,
          (symTr ((w : ℤ) + 2) (p ^ n) t : ℂ) * (ellN N p n t : ℂ))‖ +
      ‖2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTr ((w : ℤ) + 2) (p ^ n) (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ ≤ C₁ * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) + C₂ * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) +
        C₃ * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
        gcongr
        · exact h1 n hn
        · exact h2 n hn
        · exact h3 n hn
    _ ≤ (|C₁| + |C₂| + |C₃|) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
        have := le_abs_self C₁; have := le_abs_self C₂; have := le_abs_self C₃
        nlinarith
    _ ≤ (|C₁| + |C₂| + |C₃|) * ramanujanRadius p ((w : ℤ) + 2) ^ n :=
        mul_le_mul_of_nonneg_left hK (by positivity)
    _ = _ := by simp
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux1
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
abbrev FnB_bdtr (N : ℕ) := PVec N → ℂ
def sigB_bdtr (N : ℕ) (k : ZMod N) (y : PVec N) : PVec N := ![y 0, y 1 + k * y 0]
theorem sigB_sigB_bdtr (N : ℕ) (k j : ZMod N) (y : PVec N) :
    sigB_bdtr N k (sigB_bdtr N j y) = sigB_bdtr N (k + j) y := by
  ext i; fin_cases i <;> simp [sigB_bdtr] <;> ring
theorem sigB_zero_bdtr (N : ℕ) (y : PVec N) : sigB_bdtr N 0 y = y := by
  ext i; fin_cases i <;> simp [sigB_bdtr]
theorem sigB_neg_bdtr (N : ℕ) (k : ZMod N) (y : PVec N) :
    sigB_bdtr N k (-y) = -sigB_bdtr N k y := by
  ext i; fin_cases i <;> simp [sigB_bdtr] <;> ring
def sigB_hom_bdtr (N : ℕ) (k : ZMod N) : PVec N →+ PVec N where
  toFun := sigB_bdtr N k
  map_zero' := by ext i; fin_cases i <;> simp [sigB_bdtr]
  map_add' a b := by ext i; fin_cases i <;> simp [sigB_bdtr] <;> ring
theorem sigB_rowAct_bdtr (N : ℕ) (y : PVec N) : rowAct N y matT = sigB_bdtr N 1 y := by
  ext i; fin_cases i <;> simp [rowAct, matN, matT, sigB_bdtr, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] <;> ring
theorem addOrderOf_sigB_bdtr (N : ℕ) (k : ZMod N) (y : PVec N) :
    addOrderOf (sigB_bdtr N k y) = addOrderOf y := by
  have hinj : Function.Injective (sigB_hom_bdtr N k) := fun a b h => by
    have := congrArg (sigB_bdtr N (-k)) h
    simpa [sigB_hom_bdtr, sigB_sigB_bdtr, sigB_zero_bdtr] using this
  exact addOrderOf_injective (sigB_hom_bdtr N k) hinj y
def KB_bdtr (N : ℕ) [NeZero N] : Submodule ℂ (FnB_bdtr N) :=
  { carrier := {c | (∀ y, addOrderOf y ≠ N → c y = 0) ∧ (∀ y, c (sigB_bdtr N 1 y) = c y) ∧
      ∀ y, c (-y) = c y}, add_mem' {a b} ha hb := ⟨fun y h => by simp [ha.1 y h, hb.1 y h],
      fun y => by simp [ha.2.1 y, hb.2.1 y], fun y => by simp [ha.2.2 y, hb.2.2 y]⟩
    zero_mem' := ⟨fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
    smul_mem' r {a} ha := ⟨fun y h => by simp [ha.1 y h], fun y => by simp [ha.2.1 y],
      fun y => by simp [ha.2.2 y]⟩ }
open Classical in
def projB_bdtr (N : ℕ) [NeZero N] : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N where
  toFun c y := if addOrderOf y = N then
    (1 / (2 * (N : ℂ))) * ∑ k : ZMod N, (c (sigB_bdtr N k y) + c (-sigB_bdtr N k y)) else 0
  map_add' a b := by
    ext y; by_cases h : addOrderOf y = N
    · simp only [h, ite_true, Pi.add_apply, Finset.sum_add_distrib]; ring
    · simp [h]
  map_smul' r a := by
    ext y; by_cases h : addOrderOf y = N
    · simp only [h, ite_true, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, ← Finset.mul_sum,
        ← mul_add]; ring
    · simp [h]
theorem projB_mem_bdtr (N : ℕ) [NeZero N] (c : FnB_bdtr N) : projB_bdtr N c ∈ KB_bdtr N := by
  classical
  refine ⟨fun y h => by simp [projB_bdtr, h], fun y => ?_, fun y => ?_⟩
  · simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, addOrderOf_sigB_bdtr]
    refine if_congr Iff.rfl ?_ rfl
    congr 1
    refine Fintype.sum_equiv (Equiv.addRight (1 : ZMod N)) _ _ fun k => ?_
    simp [sigB_sigB_bdtr]
  · simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, addOrderOf_neg]
    refine if_congr Iff.rfl ?_ rfl
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp [sigB_neg_bdtr, add_comm]
theorem sigB_nat_bdtr (N : ℕ) (n : ℕ) (y : PVec N) :
    sigB_bdtr N (n : ZMod N) y = Nat.rec y (fun _ z => sigB_bdtr N 1 z) n := by
  induction n with
  | zero => simp [sigB_zero_bdtr]
  | succ n ih =>
    simp only [Nat.cast_succ]
    rw [← ih]
    have := sigB_sigB_bdtr N 1 (n : ZMod N) y
    rw [add_comm] at this
    rw [← this]
theorem KB_sig_bdtr (N : ℕ) [NeZero N] {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) (k : ZMod N)
    (y : PVec N) : c (sigB_bdtr N k y) = c y := by
  have : ∀ n : ℕ, c (sigB_bdtr N (n : ZMod N) y) = c y := by
    intro n
    induction n with
    | zero => simp [sigB_zero_bdtr]
    | succ n ih =>
      have := sigB_sigB_bdtr N 1 (n : ZMod N) y
      rw [add_comm] at this
      push_cast
      rw [← this, hc.2.1, ih]
  have h := this k.val
  simpa using h
theorem projB_of_mem_bdtr (N : ℕ) [NeZero N] {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    projB_bdtr N c = c := by
  classical
  ext y
  by_cases h : addOrderOf y = N
  · simp only [projB_bdtr, LinearMap.coe_mk, AddHom.coe_mk, h, ite_true]
    simp only [KB_sig_bdtr N hc, hc.2.2, Finset.sum_const, Finset.card_univ, ZMod.card,
      nsmul_eq_mul]
    have : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    field_simp
    ring
  · simp [projB_bdtr, h, hc.1 y h]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux2
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem polyActW_shift_bdtr (w : ℕ) (M : Mat2) (h0 : M 0 0 = 1) (h1 : M 1 0 = 0) (h2 : M 1 1 = 1)
    (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w M P = P.comp (X + C ((M 0 1 : ℤ) : ℂ)) := by
  have hdeg : P.natDegree < w + 1 := by
    by_cases hz : P = 0
    · simp [hz]
    · exact (natDegree_lt_iff_degree_lt hz).2 (mem_degreeLT.1 hP)
  rw [comp_eq_sum_left, sum_over_range' _ (by simp) (w + 1) hdeg]
  simp [polyActW, h0, h1, h2]
theorem const_of_comp_bdtr (N : ℕ) (hN : N ≠ 0) (P : ℂ[X]) (h : P.comp (X + C (N : ℂ)) = P) :
    P = C (P.coeff 0) := by
  have key : ∀ n : ℕ, P.eval ((n : ℂ) * N) = P.eval 0 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have := congrArg (eval ((n : ℂ) * N)) h
      rw [eval_comp] at this
      simp only [eval_add, eval_X, eval_C] at this
      rw [← ih, ← this]; push_cast; ring_nf
  have hinf : Set.Infinite {x | eval x P = eval x (C (P.eval 0))} := by
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => (n : ℂ) * N) ?_ ?_
    · intro a b hab
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      simpa [this] using hab
    · intro n; simpa using key n
  have := eq_of_infinite_eval_eq _ _ hinf
  rw [coeff_zero_eq_eval_zero]; exact this
def iotaB_bdtr (N : ℕ) [NeZero N] : FnB_bdtr N →ₗ[ℂ] FunN N where
  toFun c x := open Classical in if addOrderOf x = N then C (c x) else 0
  map_add' a b := by
    ext x : 1; classical by_cases h : addOrderOf x = N <;> simp [h]
  map_smul' r a := by
    ext x : 1; classical by_cases h : addOrderOf x = N <;> simp [h]
def rhoB_bdtr (N : ℕ) [NeZero N] : FunN N →ₗ[ℂ] FnB_bdtr N where
  toFun Q x := (Q x).coeff 0
  map_add' a b := by ext x; simp
  map_smul' r a := by ext x; simp
theorem iotaB_apply_bdtr (N : ℕ) [NeZero N] (c : FnB_bdtr N) (x : PVec N) :
    iotaB_bdtr N c x = open Classical in if addOrderOf x = N then C (c x) else 0 := rfl
theorem rhoB_apply_bdtr (N : ℕ) [NeZero N] (Q : FunN N) (x : PVec N) :
    rhoB_bdtr N Q x = (Q x).coeff 0 := rfl
theorem det_matT_bdtr (N : ℕ) : IsUnit (((matT.det : ℤ)) : ZMod N) := by
  simp [matT, Matrix.det_fin_two_of]
theorem actN_matT_sig_bdtr (N : ℕ) [NeZero N] (w : ℕ) (Q : FunN N) (x : PVec N) :
    actN N w matT Q (sigB_bdtr N 1 x) = polyActW w matT (Q x) := by
  classical
  rw [actN_apply]
  have : ({x' | rowAct N x' matT = sigB_bdtr N 1 x} : Finset (PVec N)) = {x} := by
    ext x'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rw [← sigB_rowAct_bdtr]
    exact ⟨fun h => rowAct_inj N matT (det_matT_bdtr N) h, fun h => by rw [h]⟩
  rw [this, Finset.sum_singleton]
theorem IndT_sig_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w) (x : PVec N) :
    Q (sigB_bdtr N 1 x) = (Q x).comp (X + C (1 : ℂ)) := by
  have h1 : actN N w matT Q = Q := by
    have := hQ.2
    simpa [sub_eq_zero] using this
  have := actN_matT_sig_bdtr N w Q x
  rw [h1] at this
  rw [this, polyActW_shift_bdtr w matT (by simp [matT]) (by simp [matT]) (by simp [matT]) _
    (hQ.1 x).1]
  simp [matT]
theorem IndT_const_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w)
    (x : PVec N) : Q x = C ((Q x).coeff 0) := by
  have hn : ∀ n : ℕ, Q (sigB_bdtr N (n : ZMod N) x) = (Q x).comp (X + C (n : ℂ)) := by
    intro n
    induction n with
    | zero => simp [sigB_zero_bdtr]
    | succ n ih =>
      have e := sigB_sigB_bdtr N 1 (n : ZMod N) x
      rw [add_comm] at e
      push_cast
      rw [← e, IndT_sig_bdtr N w hQ, ih, comp_assoc]
      simp only [add_comp, X_comp, C_comp]
      congr 1
      simp only [map_natCast, C_add, add_assoc, C_1]
      rw [add_comm (1 : ℂ[X]) _]
  have := hn N
  simp only [ZMod.natCast_self, sigB_zero_bdtr] at this
  exact const_of_comp_bdtr N (NeZero.ne N) _ this.symm
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux3
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem iotaB_mem_bdtr (N : ℕ) [NeZero N] (w : ℕ) {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    iotaB_bdtr N c ∈ IndT N w := by
  classical
  have hV : iotaB_bdtr N c ∈ VN N w := by
    intro v
    refine ⟨?_, fun h => by simp [iotaB_apply_bdtr, h], ?_⟩
    · rw [iotaB_apply_bdtr]
      split_ifs
      · exact mem_degreeLT.2 ((degree_C_le).trans_lt (by exact_mod_cast Nat.succ_pos w))
      · exact zero_mem _
    · simp [iotaB_apply_bdtr, hc.2.2 v]
  refine ⟨hV, ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, sub_eq_zero]
  ext1 y
  obtain ⟨x, rfl⟩ : ∃ x, y = sigB_bdtr N 1 x := ⟨sigB_bdtr N (-1) y, by
    rw [sigB_sigB_bdtr]; simp [sigB_zero_bdtr]⟩
  rw [actN_matT_sig_bdtr, polyActW_shift_bdtr w matT (by simp [matT]) (by simp [matT])
    (by simp [matT]) _ (hV x).1]
  simp only [LinearMap.id_apply, iotaB_apply_bdtr, addOrderOf_sigB_bdtr, hc.2.1]
  split_ifs <;> simp
theorem iotaB_inj_bdtr (N : ℕ) [NeZero N] {c c' : FnB_bdtr N} (hc : c ∈ KB_bdtr N)
    (hc' : c' ∈ KB_bdtr N) (h : iotaB_bdtr N c = iotaB_bdtr N c') : c = c' := by
  classical
  ext y
  by_cases hy : addOrderOf y = N
  · have := congrFun h y
    simpa [iotaB_apply_bdtr, hy] using this
  · rw [hc.1 y hy, hc'.1 y hy]
theorem rhoB_mem_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w) :
    rhoB_bdtr N Q ∈ KB_bdtr N := by
  refine ⟨fun y h => by simp [rhoB_apply_bdtr, (hQ.1 y).2.1 h], fun y => ?_, fun y => ?_⟩
  · obtain ⟨a, ha⟩ : ∃ a, Q y = C a := ⟨_, IndT_const_bdtr N w hQ y⟩
    simp [rhoB_apply_bdtr, IndT_sig_bdtr N w hQ y, ha]
  · simp [rhoB_apply_bdtr, (hQ.1 y).2.2]
theorem iotaB_rhoB_bdtr (N : ℕ) [NeZero N] (w : ℕ) {Q : FunN N} (hQ : Q ∈ IndT N w) :
    iotaB_bdtr N (rhoB_bdtr N Q) = Q := by
  classical
  ext1 y
  by_cases hy : addOrderOf y = N
  · simp only [iotaB_apply_bdtr, hy, ite_true, rhoB_apply_bdtr]
    exact (IndT_const_bdtr N w hQ y).symm
  · simp [iotaB_apply_bdtr, hy, (hQ.1 y).2.1 hy]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux4
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem trace_IndT_bdtr (N : ℕ) [NeZero N] (w : ℕ) (g : FunN N →ₗ[ℂ] FunN N)
    (hg : ∀ Q ∈ IndT N w, g Q ∈ IndT N w) (f : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N)
    (hρ : ∀ c ∈ KB_bdtr N, rhoB_bdtr N (g (iotaB_bdtr N c)) = f c) :
    LinearMap.trace ℂ (IndT N w) (restrictOp (IndT N w) g) =
      ∑ z : PVec N, f (projB_bdtr N (Pi.single z 1)) z := by
  classical
  have hK : ∀ c ∈ KB_bdtr N, f c ∈ KB_bdtr N ∧ g (iotaB_bdtr N c) = iotaB_bdtr N (f c) := by
    intro c hc
    have h1 := hg _ (iotaB_mem_bdtr N w hc)
    refine ⟨?_, ?_⟩
    · rw [← hρ c hc]; exact rhoB_mem_bdtr N w h1
    · rw [← hρ c hc, iotaB_rhoB_bdtr N w h1]
  let e : KB_bdtr N ≃ₗ[ℂ] IndT N w := LinearEquiv.ofBijective
    (LinearMap.codRestrict (IndT N w) ((iotaB_bdtr N).comp (KB_bdtr N).subtype)
      (fun c => iotaB_mem_bdtr N w c.2))
    ⟨fun a b h => Subtype.ext (iotaB_inj_bdtr N a.2 b.2 (congrArg Subtype.val h)),
     fun q => ⟨⟨rhoB_bdtr N q, rhoB_mem_bdtr N w q.2⟩, Subtype.ext (iotaB_rhoB_bdtr N w q.2)⟩⟩
  have he : ∀ c : KB_bdtr N, (e c : FunN N) = iotaB_bdtr N c := fun c => rfl
  let fK : KB_bdtr N →ₗ[ℂ] KB_bdtr N := f.restrict (fun c hc => (hK c hc).1)
  have hres : restrictOp (IndT N w) g = e.conj fK := by
    ext1 q
    obtain ⟨c, rfl⟩ := e.surjective q
    rw [LinearEquiv.conj_apply_apply]
    simp only [restrictOp, dite_eq_left hg]
    apply Subtype.ext
    simp only [LinearMap.restrict_coe_apply, he]
    rw [(hK c c.2).2, LinearEquiv.symm_apply_apply]
    rfl
  rw [hres, LinearMap.trace_conj']
  have hfp : ∀ x, (f ∘ₗ projB_bdtr N) x ∈ KB_bdtr N := fun x =>
    (hK _ (projB_mem_bdtr N x)).1
  have h2 := LinearMap.trace_restrict_eq_of_forall_mem (KB_bdtr N) (f ∘ₗ projB_bdtr N) hfp
  have h3 : (f ∘ₗ projB_bdtr N).restrict (fun x _ => hfp x) = fK := by
    ext1 c
    apply Subtype.ext
    simp [fK, projB_of_mem_bdtr N c.2]
  rw [h3] at h2
  rw [h2, LinearMap.trace_eq_matrix_trace ℂ (Pi.basisFun ℂ (PVec N)), Matrix.trace]
  simp [LinearMap.toMatrix_apply]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux5
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem IndT_pScal_bdtr (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (s : ℕ) (hs : s.Coprime N)
    {Q : FunN N} (hQ : Q ∈ IndT N w) : algActN N w (hk (pScal s)) Q ∈ IndT N w := by
  have hV : Q ∈ VN N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hQ1V : algActN N w (hk (pScal s)) Q ∈ VN N w := by
    rw [algActN_hk]; exact actN_mem_VN N w hw _ (pScal_det_unit N s hs) Q hV
  refine ⟨hQ1V, ?_⟩
  show actN N w matT (algActN N w (hk (pScal s)) Q) - algActN N w (hk (pScal s)) Q = 0
  have := algActN_comm_pScal N w s (hk matT) Q hV
  rw [algActN_hk N w matT, hT] at this
  rw [← this, sub_self]
theorem IndT_heckeInfty_bdtr (N : ℕ) [NeZero N] (w : ℕ) (hw : Even w) (m : ℕ) (hm1 : 1 ≤ m)
    (hm : m.Coprime N) {Q : FunN N} (hQ : Q ∈ IndT N w) :
    algActN N w (heckeInfty m) Q ∈ IndT N w := by
  have hV : Q ∈ VN N w := hQ.1
  have hT : actN N w matT Q = Q := sub_eq_zero.mp hQ.2
  have hkill : ∀ θ : HeckeAlg, algActN N w ((1 - hk matT) * θ) Q = 0 := by
    intro θ
    rw [algActN_mul N w _ _ Q hV, algActN_sub_apply, algActN_hk, algActN_one N w Q hV, hT,
      sub_self, map_zero]
  have hQ1V : algActN N w (heckeInfty m) Q ∈ VN N w :=
    algActN_heckeInfty_mem_VN N w hw m hm Q hV
  refine ⟨hQ1V, ?_⟩
  show actN N w matT (algActN N w (heckeInfty m) Q) - algActN N w (heckeInfty m) Q = 0
  obtain ⟨θ, hθ⟩ := heckeInfty_mul_one_sub_T m hm1
  have h1 := algActN_pmEq N w hw hθ Q hV
  rw [hkill θ, algActN_mul N w _ _ Q hV, algActN_sub_apply, algActN_hk,
    algActN_one N w _ hQ1V] at h1
  exact sub_eq_zero.mpr (sub_eq_zero.mp h1).symm
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux6
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def MabB_bdtr (s a b d : ℕ) : Mat2 := !![((s * a : ℕ) : ℤ), ((s * b : ℕ) : ℤ); 0, ((s * d : ℕ) : ℤ)]
theorem pScal_mul_heckeInfty_bdtr (s m : ℕ) :
    hk (pScal s) * heckeInfty m =
      ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a), hk (MabB_bdtr s a b (m / a)) := by
  unfold heckeInfty
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hk_mul_hk]
  congr 1
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pScal, MabB_bdtr, Matrix.mul_apply, Fin.sum_univ_two]
open Classical in
def pushB_bdtr (N : ℕ) [NeZero N] (M : Mat2) : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N where
  toFun c y := ∑ x with rowAct N x M = y, c x
  map_add' a b := by ext y; simp [Finset.sum_add_distrib]
  map_smul' r a := by ext y; simp [Finset.mul_sum]
def fB_bdtr (N : ℕ) [NeZero N] (w s m : ℕ) : FnB_bdtr N →ₗ[ℂ] FnB_bdtr N :=
  ∑ a ∈ m.divisors, ∑ b ∈ Finset.range (m / a),
    (((s * (m / a) : ℕ) : ℂ) ^ w) • pushB_bdtr N (MabB_bdtr s a b (m / a))
theorem polyActW_C_upper_bdtr (w : ℕ) (M : Mat2) (h : M 1 0 = 0) (a : ℂ) :
    polyActW w M (C a) = C (a * ((M 1 1 : ℤ) : ℂ) ^ w) := by
  simp only [polyActW, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single 0]
  · simp [h, mul_comm]
  · intro i _ hi; simp [coeff_C, hi]
  · intro h0; exact absurd (Finset.mem_range.2 (Nat.succ_pos w)) h0
theorem coeff_polyActW_iota_bdtr (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (h : M 1 0 = 0)
    {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) (x : PVec N) :
    (polyActW w M (iotaB_bdtr N c x)).coeff 0 = ((M 1 1 : ℤ) : ℂ) ^ w * c x := by
  classical
  by_cases hx : addOrderOf x = N
  · rw [iotaB_apply_bdtr, ite_eq_left hx, polyActW_C_upper_bdtr w M h, coeff_C_zero, mul_comm]
  · rw [iotaB_apply_bdtr, ite_eq_right hx, hc.1 x hx]; simp
theorem rhoB_actN_iota_bdtr (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) (h : M 1 0 = 0)
    {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    rhoB_bdtr N (actN N w M (iotaB_bdtr N c)) = (((M 1 1 : ℤ) : ℂ) ^ w) • pushB_bdtr N M c := by
  classical
  ext y
  rw [rhoB_apply_bdtr, actN_apply, finsetSum_coeff]
  simp only [coeff_polyActW_iota_bdtr N w M h hc, pushB_bdtr, LinearMap.coe_mk, AddHom.coe_mk,
    Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
theorem rhoB_g_iota_bdtr (N : ℕ) [NeZero N] (w s m : ℕ) {c : FnB_bdtr N} (hc : c ∈ KB_bdtr N) :
    rhoB_bdtr N (algActN N w (hk (pScal s) * heckeInfty m) (iotaB_bdtr N c)) = fB_bdtr N w s m c := by
  rw [pScal_mul_heckeInfty_bdtr, algActN_sum, LinearMap.sum_apply, map_sum, fB_bdtr,
    LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [algActN_sum, LinearMap.sum_apply, map_sum, LinearMap.sum_apply]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [algActN_hk, rhoB_actN_iota_bdtr N w _ (by simp [MabB_bdtr]) hc]
  have : (MabB_bdtr s a b (m / a)) 1 1 = ((s * (m / a) : ℕ) : ℤ) := rfl
  rw [this, Int.cast_natCast]; rfl
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux7
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def TnB_bdtr (j : ℕ) : Mat2 := !![1, -(j : ℤ); 0, 1]
theorem rowAct_TnB_bdtr (N : ℕ) (u : PVec N) (j : ℕ) :
    rowAct N u (TnB_bdtr j) = ![u 0, u 1 - j * u 0] := by
  ext i; fin_cases i <;> simp [rowAct, matN, TnB_bdtr, Matrix.vecMul, dotProduct,
    Fin.sum_univ_two] <;> ring
theorem eq_sig_iff_bdtr (N : ℕ) [NeZero N] (k : ZMod N) (u v : PVec N) :
    u = sigB_bdtr N k v ↔ rowAct N u (TnB_bdtr k.val) = v := by
  rw [rowAct_TnB_bdtr]
  constructor
  · rintro rfl
    ext i; fin_cases i <;> simp [sigB_bdtr, ZMod.natCast_zmod_val]
  · rintro rfl
    ext i; fin_cases i <;> simp [sigB_bdtr, ZMod.natCast_zmod_val]
theorem neg_ne_self_bdtr (N : ℕ) (hN : 3 ≤ N) {v : PVec N} (hv : addOrderOf v = N) : -v ≠ v := by
  intro h
  have h2 : (2 : ℕ) • v = 0 := by rw [two_nsmul]; exact neg_eq_iff_add_eq_zero.1 h
  have := addOrderOf_dvd_of_nsmul_eq_zero h2
  rw [hv] at this
  have := Nat.le_of_dvd (by norm_num) this
  omega
theorem even_card_neg_bdtr (N : ℕ) (S : Finset (PVec N)) (hS : ∀ v ∈ S, -v ∈ S ∧ -v ≠ v) :
    2 ∣ S.card := by
  classical
  have h : ((S.card : ℕ) : ZMod 2) = 0 := by
    have e : ((S.card : ℕ) : ZMod 2) = ∑ _v ∈ S, (1 : ZMod 2) := by simp
    rw [e]
    refine Finset.sum_involution (fun v _ => -v) ?_ ?_ ?_ ?_
    · intro v _; decide
    · intro v hv _; exact (hS v hv).2
    · intro v hv; exact (hS v hv).1
    · intro v _; simp
  exact (ZMod.natCast_eq_zero_iff _ _).1 h
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.BoundBdryTrAux8
section
noncomputable section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
open Classical in
theorem two_fixN_bdtr (N : ℕ) [NeZero N] (hN : 3 ≤ N) (M : Mat2) :
    2 * fixN N M = #{v : PVec N | addOrderOf v = N ∧ rowAct N v M = v} +
      #{v : PVec N | addOrderOf v = N ∧ rowAct N v M = -v} := by
  have hS : Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v)) =
      Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ rowAct N v M = v) ∪
      Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ rowAct N v M = -v) := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]; tauto
  have hdisj : Disjoint (Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ rowAct N v M = v))
      (Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ rowAct N v M = -v)) := by
    rw [Finset.disjoint_filter]
    rintro v _ ⟨h0, h1⟩ ⟨_, h2⟩
    exact neg_ne_self_bdtr N hN h0 (h2.symm.trans h1)
  have hev : 2 ∣ (Finset.univ.filter (fun v : PVec N => addOrderOf v = N ∧ (rowAct N v M = v ∨ rowAct N v M = -v))).card := by
    apply even_card_neg_bdtr
    intro v hv
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    obtain ⟨h0, h1 | h1⟩ := hv
    · refine ⟨⟨by rw [addOrderOf_neg]; exact h0, Or.inl ?_⟩, neg_ne_self_bdtr N hN h0⟩
      rw [rowAct_neg_vec, h1]
    · refine ⟨⟨by rw [addOrderOf_neg]; exact h0, Or.inr ?_⟩, neg_ne_self_bdtr N hN h0⟩
      rw [rowAct_neg_vec, h1]
  unfold fixN
  rw [Nat.mul_div_cancel' hev, hS, Finset.card_union_of_disjoint hdisj]
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityDeuring
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Finset
open RamanujanPeterssonGeneral
def centralSignRat (w : ℕ) : ℚ := (-1 : ℚ) ^ w
@[simp] theorem centralSignRat_sq (w : ℕ) :
    centralSignRat w * centralSignRat w = 1 := by
  simp [centralSignRat, ← pow_add, ← two_mul]
def fixNParityRat (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) : ℚ :=
  ((fixPlus N M : ℚ) + centralSignRat w * (fixPlus N (-M) : ℚ)) / 2
private theorem fixNPos_eq_fixPlus (N : ℕ) [NeZero N] (M : Mat2) :
    fixNPos N M = fixPlus N M := by
  unfold fixNPos fixNDir fixPlus
  congr 1
private theorem fixNNeg_eq_fixPlus_neg (N : ℕ) [NeZero N] (M : Mat2) :
    fixNNeg N M = fixPlus N (-M) := by
  unfold fixNNeg fixNDir fixPlus
  congr 1
  apply Finset.filter_congr
  intro v _
  simp only [rowAct_neg_mat, ↓reduceIte]
  constructor
  · rintro ⟨ho, h⟩
    refine ⟨ho, ?_⟩
    calc
      -rowAct N v M = -(-v) := congrArg Neg.neg h
      _ = v := neg_neg v
  · rintro ⟨ho, h⟩
    refine ⟨ho, ?_⟩
    have hn := congrArg Neg.neg h
    simpa using hn
theorem cast_fixNParityRat (N : ℕ) [NeZero N] (w : ℕ) (M : Mat2) :
    (fixNParityRat N w M : ℂ) = fixNParity N w M := by
  rw [fixNParityRat, fixNParity, fixNPos_eq_fixPlus,
    fixNNeg_eq_fixPlus_neg]
  simp only [centralSignRat, centralScalar]
  push_cast
  rfl
theorem abs_fixNParityRat_le_fixN
    (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (M : Mat2) :
    |fixNParityRat N w M| ≤ (fixN N M : ℝ) := by
  have htwo := two_fixN_bdtr N hN M
  have hcast :
      2 * (fixN N M : ℝ) =
        (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
    exact_mod_cast htwo
  have hc : ‖fixNParity N w M‖ ≤ (fixN N M : ℝ) := by
    rw [fixNParity, norm_div]
    have hnum :
        ‖(fixNPos N M : ℂ) +
            centralScalar w * (fixNNeg N M : ℂ)‖ ≤
          (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
      calc
        _ ≤ ‖(fixNPos N M : ℂ)‖ +
              ‖centralScalar w * (fixNNeg N M : ℂ)‖ :=
          norm_add_le _ _
        _ = (fixNPos N M : ℝ) + (fixNNeg N M : ℝ) := by
          rw [norm_mul]
          simp [centralScalar]
    have htwoNorm : ‖(2 : ℂ)‖ = 2 := by norm_num
    rw [htwoNorm]
    nlinarith
  rw [← cast_fixNParityRat] at hc
  simpa using hc
theorem fixNParityRat_eq_Z (N : ℕ) [NeZero N] (w : ℕ)
    (A B : Mat2) (P : Matrix (Fin 2) (Fin 2) (ZMod N))
    (hP : IsUnit P.det)
    (h : matN N A * P = P * matN N B) :
    fixNParityRat N w A = fixNParityRat N w B := by
  unfold fixNParityRat
  have hp := fixPlus_eq_Z N A B P hP h
  have hnmat :
      matN N (-A) * P = P * matN N (-B) := by
    have hn := congrArg Neg.neg h
    rw [matN_neg, matN_neg, Matrix.neg_mul, Matrix.mul_neg]
    exact hn
  have hn := fixPlus_eq_Z N (-A) (-B) P hP hnmat
  rw [hp, hn]
theorem fixNParityRat_formMat
    (N : ℕ) [NeZero N] (w : ℕ)
    (t a b c : ℤ) (q : ℕ)
    (hD : 4 * a * c - b ^ 2 = 4 * (q : ℤ) - t ^ 2)
    (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    fixNParityRat N w (formMat t a b c) =
      fixNParityRat N w (ordMat t q (formGcd a b c)) := by
  obtain ⟨P, hP, hconj⟩ :=
    formMat_conj N t a b c q hD hpos
  exact fixNParityRat_eq_Z N w _ _ P hP hconj
theorem fixNParityRat_ordMat_mul
    (N : ℕ) [NeZero N] (w : ℕ)
    (t : ℤ) (q : ℕ) (f u : ℤ)
    (hf : 0 < f) (hu : 0 < u)
    (hcop : IsCoprime u (N : ℤ))
    (hpos : 0 < 4 * (q : ℤ) - t ^ 2)
    (hdvd : (u * f) ^ 2 ∣ 4 * (q : ℤ) - t ^ 2)
    (hmod : ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 0 ∨
      ((4 * (q : ℤ) - t ^ 2) / (u * f) ^ 2) % 4 = 3) :
    fixNParityRat N w (ordMat t q (u * f)) =
      fixNParityRat N w (ordMat t q f) := by
  obtain ⟨P, hP, hconj⟩ :=
    ordMat_mul_conj N t q f u hf hu hcop hdvd hmod
  exact (fixNParityRat_eq_Z N w _ _ P hP hconj).symm
def HNsParityRat (N : ℕ) [NeZero N] (w s : ℕ)
    (t : ℤ) (q : ℕ) : ℚ :=
  ∑ x ∈ redForms (4 * q - t ^ 2),
    hurwitzWeight x.1 x.2.1 x.2.2 *
      fixNParityRat N w ((s : ℤ) • matOf t x)
theorem cast_HNsParityRat (N : ℕ) [NeZero N] (w s : ℕ)
    (t : ℤ) (q : ℕ) :
    (HNsParityRat N w s t q : ℂ) = HNsParity N w s t q := by
  unfold HNsParityRat HNsParity
  push_cast
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [cast_fixNParityRat]
theorem HNsParityRat_one_eq_sum
    (N : ℕ) [NeZero N] (w : ℕ) (t : ℤ) (q : ℕ)
    (hpos : 0 < 4 * (q : ℤ) - t ^ 2) :
    HNsParityRat N w 1 t q =
      ∑ f ∈ Icc (1 : ℤ) (4 * (q : ℤ) - t ^ 2) with
        f ^ 2 ∣ 4 * (q : ℤ) - t ^ 2,
        hurwitzPrim ((4 * (q : ℤ) - t ^ 2) / f ^ 2) *
          fixNParityRat N w (ordMat t q f) := by
  unfold HNsParityRat redForms
  refine sum_reduced_eq_sum_prim_hns _ hpos
    (fun a b c =>
      hurwitzWeight a b c *
        fixNParityRat N w (((1 : ℕ) : ℤ) • formMat t a b c))
    (fun f => fixNParityRat N w (ordMat t q f)) ?_
  intro a b c _ hD
  simp only [Nat.cast_one, one_smul]
  rw [fixNParityRat_formMat N w t a b c q hD hpos]
def ellNParityRat (N : ℕ) [NeZero N] (w p n : ℕ) (t : ℤ) : ℚ :=
  HNsParityRat N w 1 t (p ^ n) -
    if (p : ℤ) ∣ t ∧ 2 ≤ n then
      (p : ℚ) * HNsParityRat N w p (t / p) (p ^ (n - 2))
    else 0
def ellNParity (N : ℕ) [NeZero N] (w p n : ℕ) (t : ℤ) : ℂ :=
  HNsParity N w 1 t (p ^ n) -
    if (p : ℤ) ∣ t ∧ 2 ≤ n then
      (p : ℂ) * HNsParity N w p (t / p) (p ^ (n - 2))
    else 0
theorem cast_ellNParityRat
    (N : ℕ) [NeZero N] (w p n : ℕ) (t : ℤ) :
    (ellNParityRat N w p n t : ℂ) = ellNParity N w p n t := by
  unfold ellNParityRat ellNParity
  split_ifs <;> push_cast <;>
    simp only [cast_HNsParityRat]
theorem ellNParity_eq_zero_of_le
    (N : ℕ) [NeZero N] (w p n : ℕ) [Fact p.Prime] (t : ℤ)
    (h : 4 * (p : ℤ) ^ n ≤ t ^ 2) :
    ellNParity N w p n t = 0 := by
  unfold ellNParity
  rw [HNsParity_eq_zero N w 1 t (p ^ n) (by
    push_cast
    exact h)]
  split_ifs with hi
  · obtain ⟨hpt, hn⟩ := hi
    obtain ⟨s, rfl⟩ := hpt
    have hp0 : (0 : ℤ) < p := by
      exact_mod_cast (Fact.out : p.Prime).pos
    rw [Int.mul_ediv_cancel_left _ hp0.ne']
    rw [HNsParity_eq_zero]
    · simp
    · push_cast
      have epow : (p : ℤ) ^ n =
          (p : ℤ) ^ 2 * (p : ℤ) ^ (n - 2) := by
        rw [← pow_add]
        congr 1
        omega
      rw [epow] at h
      nlinarith [pow_pos hp0 2]
  · simp
theorem ellNParityRat_eq_zero_of_le
    (N : ℕ) [NeZero N] (w p n : ℕ) [Fact p.Prime] (t : ℤ)
    (h : 4 * (p : ℤ) ^ n ≤ t ^ 2) :
    ellNParityRat N w p n t = 0 := by
  apply Rat.cast_injective (α := ℂ)
  rw [cast_ellNParityRat, Rat.cast_zero,
    ellNParity_eq_zero_of_le N w p n t h]
theorem symTr_add_two_eq_symTrace (w q : ℕ) (t : ℤ) :
    symTr ((w : ℤ) + 2) q t = symTrace w t q := by
  unfold symTr
  have h : (((w : ℤ) + 2 - 2).toNat) = w := by omega
  rw [h]
theorem exists_ss_curve_le_parity
    (N : ℕ) [NeZero N] (w p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖2 * ((∑ a ∈
          (Finset.univ : Finset (Fin 5 → GaloisField p n)) with
          (weierstrassOfCoeffs a).Δ ≠ 0 ∧
            (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
          symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
            (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
          (variableChangeCard (p ^ n) : ℂ)‖ ≤
        C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  simpa only [symTr_add_two_eq_symTrace, Nat.cast_pow] using
    (exists_ss_curve_le N w p hpN)
theorem HNsParityRat_p_eq_sum (N : ℕ) [NeZero N] (w : ℕ) (p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N) (n : ℕ)
    (hn : 2 ≤ n) (t : ℤ) (hpt : (p : ℤ) ∣ t) (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) :
    HNsParityRat N w p (t / p) (p ^ (n - 2)) =
      ∑ f ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with ((p : ℤ) * f) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2,
        hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((p : ℤ) * f) ^ 2) * (fixNParityRat N w (ordMat t (p ^ n) f) : ℚ) := by
  obtain ⟨s, rfl⟩ := hpt
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hp1 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hts : (p : ℤ) * s / p = s := Int.mul_ediv_cancel_left _ hp0
  rw [hts]
  have hpow : (p : ℤ) ^ n = p ^ 2 * p ^ (n - 2) := by
    rw [← pow_add]; congr 1; omega
  set D' : ℤ := 4 * ((p ^ (n - 2) : ℕ) : ℤ) - s ^ 2 with hD'
  have hDD : 4 * (p : ℤ) ^ n - ((p : ℤ) * s) ^ 2 = p ^ 2 * D' := by
    rw [hD']; push_cast; rw [hpow]; ring
  have hD'pos : 0 < D' := by
    have : 0 < (p : ℤ) ^ 2 * D' := by rw [← hDD]; exact hpos
    exact pos_of_mul_pos_right this (by positivity) |> fun h => by simpa using h
  unfold HNsParityRat
  have key := sum_reduced_eq_sum_prim_hns D' hD'pos
    (fun a b c => hurwitzWeight a b c *
      (fixNParityRat N w (((p : ℕ) : ℤ) • formMat s a b c) : ℚ))
    (fun f => (fixNParityRat N w (ordMat ((p : ℤ) * s) (p ^ n) f) : ℚ)) ?_
  · unfold redForms
    rw [← hD']
    have hmatOf : ∀ x : ℤ × ℤ × ℤ,
        matOf s x = formMat s x.1 x.2.1 x.2.2 := fun _ => rfl
    simp_rw [hmatOf]
    rw [key]
    refine Finset.sum_congr ?_ ?_
    · ext f
      simp only [Finset.mem_filter, Finset.mem_Icc, hDD]
      constructor
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, ?_⟩
        · have hp2 : (1 : ℤ) ≤ (p : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp.one_lt.le)
          nlinarith [mul_le_mul_of_nonneg_right hp2 hD'pos.le]
        · rw [mul_pow]; exact mul_dvd_mul_left _ h3
      · rintro ⟨⟨h1, h2⟩, h3⟩
        refine ⟨⟨h1, ?_⟩, ?_⟩
        · have : f ^ 2 ≤ D' := by
            rw [mul_pow] at h3
            exact Int.le_of_dvd hD'pos (Int.dvd_of_mul_dvd_mul_left (by positivity) h3)
          nlinarith
        · rw [mul_pow] at h3; exact Int.dvd_of_mul_dvd_mul_left (by positivity) h3
    · intro f hf
      simp only [Finset.mem_filter, Finset.mem_Icc] at hf
      have hf' : f ^ 2 ∣ D' := by
        have := hf.2
        rw [hDD, mul_pow] at this
        exact Int.dvd_of_mul_dvd_mul_left (by positivity) this
      obtain ⟨k, hk⟩ := hf'
      rw [hDD, hk, mul_pow, show (p : ℤ) ^ 2 * (f ^ 2 * k) = ((p : ℤ) ^ 2 * f ^ 2) * k by ring,
        Int.mul_ediv_cancel_left _ (mul_pos (pow_pos hp1 2) (pow_pos (by have := hf.1.1; omega : (0 : ℤ) < f) 2)).ne',
        Int.mul_ediv_cancel_left _ (pow_pos (by have := hf.1.1; omega : (0 : ℤ) < f) 2).ne']
  · intro a b c hred hD
    have hbs : (s - b) % 2 = 0 := by
      have h4 : s ^ 2 - b ^ 2 = 4 * ((p ^ (n - 2) : ℕ) : ℤ) - 4 * a * c := by rw [hD'] at hD; linarith
      have : (s - b) * (s + b) % 2 = 0 := by
        have : (s - b) * (s + b) = 2 * (2 * ((p ^ (n - 2) : ℕ) : ℤ) - 2 * a * c) := by nlinarith
        omega
      rcases Int.emod_two_eq_zero_or_one (s - b) with h | h
      · exact h
      · exfalso
        have h2 : (s + b) % 2 = 1 := by omega
        have := Int.mul_emod (s - b) (s + b) 2
        rw [h, h2] at this; omega
    have hmat : ((p : ℕ) : ℤ) • formMat s a b c = formMat ((p : ℤ) * s) (p * a) (p * b) (p * c) := by
      obtain ⟨m, hm⟩ : ∃ m, s - b = 2 * m := ⟨(s - b) / 2, by omega⟩
      have e1 : (p : ℤ) * s - p * b = 2 * (p * m) := by rw [← mul_sub, hm]; ring
      have e2 : s + b = 2 * (s - m) := by omega
      have e3 : (p : ℤ) * s + p * b = 2 * (p * (s - m)) := by rw [← mul_add, e2]; ring
      unfold formMat
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [e1, e3, hm, e2, Int.mul_ediv_cancel_left _ (two_ne_zero)]
    have hD2 : 4 * (p * a) * (p * c) - (p * b) ^ 2 = 4 * (p : ℤ) ^ n - ((p : ℤ) * s) ^ 2 := by
      rw [hDD, ← hD]; ring
    have hD2' : 4 * (p * a) * (p * c) - (p * b) ^ 2 = 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := by
      rw [hD2]; push_cast; ring
    have hposn : 0 < 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := by push_cast; exact hpos
    rw [hmat, fixNParityRat_formMat N w _ _ _ _ _ hD2' hposn, formGcd_mul _ _ _ _ hp1]
    have hg := formGcd_pos a b c hred.1
    obtain ⟨⟨a', ha'⟩, ⟨b', hb'⟩, ⟨c', hc'⟩⟩ := formGcd_dvd a b c
    generalize formGcd a b c = g at *
    subst ha' hb' hc'
    have hq : (4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) = ((p : ℤ) * g) ^ 2 * (4 * a' * c' - b' ^ 2) := by
      rw [← hD2']; ring
    have hdvd : ((p : ℤ) * g) ^ 2 ∣ 4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2 := ⟨_, hq⟩
    have hdiv : (4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2 =
        4 * a' * c' - b' ^ 2 := by
      rw [hq, Int.mul_ediv_cancel_left _ (by positivity)]
    have hmod4 : ((4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2) % 4 = 0 ∨
        ((4 * ((p ^ n : ℕ) : ℤ) - ((p : ℤ) * s) ^ 2) / ((p : ℤ) * g) ^ 2) % 4 = 3 := by
      rw [hdiv, show 4 * a' * c' = 4 * (a' * c') by ring]
      have h1 : b' ^ 2 % 4 = 0 ∨ b' ^ 2 % 4 = 1 := by
        have : b' ^ 2 % 4 = (b' % 4) ^ 2 % 4 := by rw [pow_two, pow_two, Int.mul_emod]
        have h4 : b' % 4 = 0 ∨ b' % 4 = 1 ∨ b' % 4 = 2 ∨ b' % 4 = 3 := by omega
        rcases h4 with h | h | h | h <;> simp [h] at this <;> omega
      omega
    have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
      Nat.isCoprime_iff_coprime.2 ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
    rw [fixNParityRat_ordMat_mul N w ((p : ℤ) * s) (p ^ n) g p hg hp1 hcop hposn hdvd hmod4]
theorem ellNParityRat_eq_sum_ss
    (N : ℕ) [NeZero N] (w p : ℕ) (hp : p.Prime) (hpN : ¬ p ∣ N)
    (n : ℕ) (hn : 2 ≤ n) (t : ℤ) (hpt : (p : ℤ) ∣ t)
    (hpos : 0 < 4 * (p : ℤ) ^ n - t ^ 2) :
    ellNParityRat N w p n t =
      ∑ m ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with
          m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 ∧ ¬ (p : ℤ) ∣ m,
        fixNParityRat N w (ordMat t (p ^ n) m) *
          towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2) := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hpos' : 0 < 4 * ((p ^ n : ℕ) : ℤ) - t ^ 2 := by
    push_cast
    exact hpos
  have hcop : IsCoprime (p : ℤ) (N : ℤ) :=
    (Irreducible.coprime_iff_not_dvd hpZ.irreducible).2
      (by exact_mod_cast hpN)
  unfold ellNParityRat
  rw [ite_eq_left ⟨hpt, hn⟩, HNsParityRat_one_eq_sum N w t (p ^ n) hpos',
    HNsParityRat_p_eq_sum N w p hp hpN n hn t hpt hpos]
  push_cast
  have hsum := sum_sub_eq_sum_towerP p hp
    (4 * (p : ℤ) ^ n - t ^ 2) hpos
    (fun f => fixNParityRat N w (ordMat t (p ^ n) f)) (by
      intro f hf hdvd hmod
      exact fixNParityRat_ordMat_mul N w t (p ^ n) f p hf hp0 hcop hpos'
        (by push_cast; exact hdvd) (by push_cast; exact hmod))
  rw [← hsum]
theorem ellNParityRat_eq_half_sum
    (N : ℕ) [NeZero N] (w p n : ℕ) (t : ℤ)
    (ht : ¬ (p : ℤ) ∣ t) :
    ellNParityRat N w p n t = (1 / 2) *
      ∑ f ∈ (Finset.Icc 1
          (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
          (fun f : ℕ => ((f : ℕ) : ℤ) ^ 2 ∣
            4 * (p : ℤ) ^ n - t ^ 2),
        hurwitzPrim
            ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          ((fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
            centralSignRat w *
              (fixPlus N
                (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
  unfold ellNParityRat
  rw [ite_eq_right (fun h => ht h.1)]
  simp only [sub_zero]
  by_cases hD : 0 < 4 * (p : ℤ) ^ n - t ^ 2
  · have e : ((p ^ n : ℕ) : ℤ) = (p : ℤ) ^ n := by
      push_cast
      rfl
    rw [HNsParityRat_one_eq_sum N w t (p ^ n) (by
      rw [e]
      exact hD)]
    rw [e, sum_Icc_int_eq_nat (4 * (p : ℤ) ^ n - t ^ 2)
      (fun f => f ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2)
      (fun f => hurwitzPrim
          ((4 * (p : ℤ) ^ n - t ^ 2) / f ^ 2) *
        fixNParityRat N w (ordMat t (p ^ n) f)),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun f hf => ?_
    simp only [mem_filter, mem_Icc] at hf
    unfold fixNParityRat
    by_cases hm :
        ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) % 4 = 0 ∨
        ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) % 4 = 3
    · rw [fixPlus_neg_ordMat N t (p ^ n) ((f : ℕ) : ℤ)
          (by exact_mod_cast hf.1.1) (by rw [e]; exact hD) hf.2 hm]
      ring
    · rw [hurwitzPrim_eq_zero_of_mod _ (by omega)]
      simp
  · have hzero : HNsParityRat N w 1 t (p ^ n) = 0 := by
      apply Rat.cast_injective (α := ℂ)
      rw [cast_HNsParityRat, Rat.cast_zero,
        HNsParity_eq_zero N w 1 t (p ^ n) (by
          push_cast
          omega)]
    rw [hzero]
    have hz : (4 * (p : ℤ) ^ n - t ^ 2).toNat = 0 := by omega
    rw [hz]
    simp
theorem sum_exc_bound_abs_ss
    (p : ℕ) (hp : p.Prime) (n : ℕ) (t : ℤ)
    (hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨
      t ^ 2 = 2 * (p : ℤ) ^ n ∨ t ^ 2 = 3 * (p : ℤ) ^ n)
    (φ : ℤ → ℚ) (B C₀ : ℝ) (hφ : ∀ m, |(φ m : ℝ)| ≤ B)
    (hC : ∀ k : ℕ, ∀ c : ℤ, 1 ≤ c → c ≤ 4 →
      |(towerP p (c * (p : ℤ) ^ k) : ℝ)| ≤ C₀) :
    |((∑ m ∈ Icc (1 : ℤ) (4 * (p : ℤ) ^ n - t ^ 2) with
        m ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 ∧ ¬ (p : ℤ) ∣ m,
      φ m * towerP p ((4 * (p : ℤ) ^ n - t ^ 2) / m ^ 2) : ℚ) : ℝ)|
      ≤ 2 * B * C₀ := by
  obtain ⟨c, hc1, hc4, hcD⟩ := exc_arith_ss p n t hE
  have hB : 0 ≤ B := (abs_nonneg (φ 1 : ℝ)).trans (hφ 1)
  have hC0 : 0 ≤ C₀ :=
    (abs_nonneg _).trans (hC 0 1 le_rfl (by norm_num))
  rw [hcD, Rat.cast_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hsub :
      (Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter
          (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m) ⊆
        ({1, 2} : Finset ℤ) := by
    intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨h1, -⟩, h2, h3⟩ := hm
    have hm2 := (exc_member_ss p hp n c hc1 hc4 m (by omega) h3 h2).1
    simp only [Finset.mem_insert, Finset.mem_singleton]
    omega
  calc
    _ ≤ ∑ m ∈ (Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter
          (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m),
          B * C₀ := by
      refine Finset.sum_le_sum fun m hm => ?_
      simp only [Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨h1, -⟩, h2, h3⟩ := hm
      obtain ⟨-, c', hc'1, hc'4, he⟩ :=
        exc_member_ss p hp n c hc1 hc4 m (by omega) h3 h2
      rw [he, Rat.cast_mul, abs_mul]
      exact mul_le_mul (hφ m) (hC n c' hc'1 hc'4) (abs_nonneg _) hB
    _ = (((Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter
          (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧ ¬ (p : ℤ) ∣ m)).card : ℝ) *
          (B * C₀) := by
      rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ 2 * (B * C₀) := by
      have hcard :
          (((Icc (1 : ℤ) (c * (p : ℤ) ^ n)).filter
            (fun m => m ^ 2 ∣ c * (p : ℤ) ^ n ∧
              ¬ (p : ℤ) ∣ m)).card : ℝ) ≤ 2 := by
        have h1 := Finset.card_le_card hsub
        have h2 : ({1, 2} : Finset ℤ).card ≤ 2 := Finset.card_le_two
        exact_mod_cast h1.trans h2
      exact mul_le_mul_of_nonneg_right hcard (mul_nonneg hB hC0)
    _ = 2 * B * C₀ := by ring
theorem exists_sum_abs_ellNParity_ss_le
    (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
          (p : ℤ) ∣ t,
        |(ellNParityRat N w p n t : ℝ)| ≤ C := by
  have hp : p.Prime := Fact.out
  obtain ⟨C₀, hC⟩ := exists_abs_towerP_le p hp
  have hC0 : 0 ≤ C₀ :=
    (abs_nonneg _).trans (hC 0 1 le_rfl (by norm_num))
  have hB : 0 ≤ 2 * (N : ℝ) ^ 2 * C₀ := by positivity
  have key : ∀ n : ℕ, 2 ≤ n →
      ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
          (p : ℤ) ∣ t,
        |(ellNParityRat N w p n t : ℝ)| ≤
          9 * (2 * (N : ℝ) ^ 2 * C₀) := by
    intro n hn
    set T := (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter
      (fun t => (p : ℤ) ∣ t) with hT
    have hpt : ∀ t ∈ T, |(ellNParityRat N w p n t : ℝ)| ≤
        if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨
          t ^ 2 = 2 * (p : ℤ) ^ n ∨
          t ^ 2 = 3 * (p : ℤ) ^ n ∨
          t ^ 2 = 4 * (p : ℤ) ^ n)
        then 2 * (N : ℝ) ^ 2 * C₀ else 0 := by
      intro t ht
      have hpt : (p : ℤ) ∣ t := (Finset.mem_filter.1 ht).2
      by_cases hD : 4 * (p : ℤ) ^ n - t ^ 2 ≤ 0
      · rw [ellNParityRat_eq_zero_of_le N w p n t (by omega)]
        simp only [Rat.cast_zero, abs_zero]
        split_ifs <;> simp [hB]
      · push Not at hD
        by_cases hE : t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨
            t ^ 2 = 2 * (p : ℤ) ^ n ∨
            t ^ 2 = 3 * (p : ℤ) ^ n
        · rw [ite_eq_left (by tauto),
            ellNParityRat_eq_sum_ss N w p hp hpN n hn t hpt hD]
          have hbound := sum_exc_bound_abs_ss p hp n t hE
            (fun m => fixNParityRat N w (ordMat t (p ^ n) m))
            ((N : ℝ) ^ 2) C₀ (fun m => by
              rw [← Rat.cast_abs]
              exact (abs_fixNParityRat_le_fixN N hN w
                (ordMat t (p ^ n) m)).trans (by
                  exact_mod_cast fixN_le N (ordMat t (p ^ n) m))) hC
          simpa [mul_assoc] using hbound
        · have hE' : ¬ (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨
              t ^ 2 = 2 * (p : ℤ) ^ n ∨
              t ^ 2 = 3 * (p : ℤ) ^ n ∨
              t ^ 2 = 4 * (p : ℤ) ^ n) := by
            rintro (h | h | h | h | h)
            · exact hE (Or.inl h)
            · exact hE (Or.inr (Or.inl h))
            · exact hE (Or.inr (Or.inr (Or.inl h)))
            · exact hE (Or.inr (Or.inr (Or.inr h)))
            · omega
          rw [ite_eq_right hE',
            ellNParityRat_eq_sum_ss N w p hp hpN n hn t hpt hD,
            sum_nonexc_zero_ss p hp n (by omega) t hpt
              (fun h => hE (Or.inl h))
              (fun h => hE (Or.inr (Or.inl h)))
              (fun h => hE (Or.inr (Or.inr (Or.inl h))))
              (fun h => hE (Or.inr (Or.inr (Or.inr h)))) hD]
          simp
    calc
      ∑ t ∈ T, |(ellNParityRat N w p n t : ℝ)| ≤
          ∑ t ∈ T, (if (t = 0 ∨ t ^ 2 = (p : ℤ) ^ n ∨
            t ^ 2 = 2 * (p : ℤ) ^ n ∨
            t ^ 2 = 3 * (p : ℤ) ^ n ∨
            t ^ 2 = 4 * (p : ℤ) ^ n)
          then 2 * (N : ℝ) ^ 2 * C₀ else 0) :=
        Finset.sum_le_sum hpt
      _ = ((T.filter (fun t => (t = 0 ∨
            t ^ 2 = (p : ℤ) ^ n ∨
            t ^ 2 = 2 * (p : ℤ) ^ n ∨
            t ^ 2 = 3 * (p : ℤ) ^ n ∨
            t ^ 2 = 4 * (p : ℤ) ^ n))).card : ℝ) *
          (2 * (N : ℝ) ^ 2 * C₀) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ 9 * (2 * (N : ℝ) ^ 2 * C₀) := by
        apply mul_le_mul_of_nonneg_right _ hB
        exact_mod_cast card_exc_ss T ((p : ℤ) ^ n)
  refine ⟨(∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with
      (p : ℤ) ∣ t, |(ellNParityRat N w p 1 t : ℝ)|) +
      9 * (2 * (N : ℝ) ^ 2 * C₀), fun n hn => ?_⟩
  have h0 : 0 ≤ ∑ t ∈ Icc (-(2 * p ^ 1 : ℤ)) (2 * p ^ 1) with
      (p : ℤ) ∣ t, |(ellNParityRat N w p 1 t : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  by_cases h1 : n = 1
  · subst h1
    linarith [show (0 : ℝ) ≤ 9 * (2 * (N : ℝ) ^ 2 * C₀) by positivity]
  · linarith [key n (by omega)]
theorem exists_ss_class_le_parity
    (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
          (p : ℤ) ∣ t,
        (symTrace w t (p ^ n) : ℂ) * ellNParity N w p n t‖ ≤
          C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  obtain ⟨C₀, hC₀⟩ :=
    exists_sum_abs_ellNParity_ss_le N hN w p hpN
  refine ⟨((w : ℝ) + 1) * C₀, fun n hn => ?_⟩
  have hB : 0 ≤ ((w : ℝ) + 1) *
      ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by positivity
  calc
    _ ≤ ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
          (p : ℤ) ∣ t,
          ‖(symTrace w t (p ^ n) : ℂ) *
            ellNParity N w p n t‖ := norm_sum_le _ _
    _ ≤ ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
          (p : ℤ) ∣ t,
          ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) *
            |(ellNParityRat N w p n t : ℝ)| := by
      refine Finset.sum_le_sum fun t _ => ?_
      rw [← cast_ellNParityRat, norm_mul, Complex.norm_intCast,
        Complex.norm_ratCast]
      by_cases h : 4 * (p : ℤ) ^ n ≤ t ^ 2
      · rw [ellNParityRat_eq_zero_of_le N w p n t h]
        simp
      · have htrace := abs_symTr_le w p n t (by omega)
        rw [symTr_add_two_eq_symTrace] at htrace
        exact mul_le_mul_of_nonneg_right htrace (abs_nonneg _)
    _ = ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) *
          ∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with
            (p : ℤ) ∣ t,
            |(ellNParityRat N w p n t : ℝ)| :=
      (Finset.mul_sum _ _ _).symm
    _ ≤ ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) * C₀ :=
      mul_le_mul_of_nonneg_left (hC₀ n hn) hB
    _ = _ := by ring
theorem exists_ord_part_le_parity (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (p : ℕ)
    [Fact p.Prime] (hpN : ¬ p ∣ N) :
    ∃ C : ℝ, ∀ n : ℕ, 1 ≤ n →
      ‖∑ t ∈ Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n) with ¬ (p : ℤ) ∣ t,
          (symTrace w t (p ^ n) : ℂ) * (ellNParity N w p n t : ℂ)
        - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            symTrace w (traceFrob (weierstrassOfCoeffs a)) (p ^ n) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) /
            (variableChangeCard (p ^ n) : ℂ)‖ ≤
        C * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) := by
  classical
  obtain ⟨C₁, hC₁⟩ := exists_sum_ellCount_sub_le p
  refine ⟨2 * ((w : ℝ) + 1) * (N : ℝ) ^ 2 * C₁, fun n hn => ?_⟩
  set B : ℝ := ((w : ℝ) + 1) * ((p : ℝ) ^ n) ^ ((w : ℝ) / 2) with hBdef
  have hB : 0 ≤ B := by positivity
  set Tp : Finset ℤ := (Icc (-(2 * p ^ n : ℤ)) (2 * p ^ n)).filter (fun t => ¬ (p : ℤ) ∣ t) with hTp
  set Fs : ℤ → Finset ℕ := fun t => (Finset.Icc 1 (4 * (p : ℤ) ^ n - t ^ 2).toNat).filter
    (fun f : ℕ => ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2) with hFs
  set g : ℤ → ℤ := fun t => symTrace w t (p ^ n) with hg
  set V : ℕ := variableChangeCard (p ^ n) with hVdef
  have hV : (0 : ℝ) < V := by
    have h2 : 2 ≤ p ^ n := by
      calc 2 ≤ p := (Fact.out : p.Prime).two_le
        _ = p ^ 1 := (pow_one p).symm
        _ ≤ p ^ n := Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn
    rw [hVdef]; unfold variableChangeCard
    have : 0 < (p ^ n - 1) * (p ^ n) ^ 3 := Nat.mul_pos (by omega) (by positivity)
    exact_mod_cast this
  have hgneg : ∀ t, (g (-t) : ℚ) = centralSignRat w * (g t : ℚ) := by
    intro t
    apply Rat.cast_injective (α := ℂ)
    push_cast
    simpa [hg, centralSignRat, centralScalar] using
      symTrace_neg_parity w t (p ^ n)
  have hX : ∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
        (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
        g (traceFrob (weierstrassOfCoeffs a)) * (levelPointCount (weierstrassOfCoeffs a) N : ℤ) =
      ∑ t ∈ Tp, ∑ f ∈ Fs t, g t * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℤ) *
        (ellCount (GaloisField p n) t f : ℤ) := sum_ord_eq_sum_ellCount p n hn N hpN g
  have hP : ∑ t ∈ Tp, (g t : ℚ) * ellNParityRat N w p n t =
      ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
        (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) := by
    have h1 : ∀ t ∈ Tp, (g t : ℚ) * ellNParityRat N w p n t = (1 / 2) *
        (∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
        ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          centralSignRat w *
            (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
      intro t ht
      simp only [hTp, mem_filter] at ht
      have key : (g t : ℚ) * ellNParityRat N w p n t = (1 / 2) * ∑ f ∈ Fs t,
          ((g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
            (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) +
          (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
            centralSignRat w *
            (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ)) := by
        rw [ellNParityRat_eq_half_sum N w p n t ht.2, mul_left_comm (g t : ℚ),
          Finset.mul_sum (a := (g t : ℚ))]
        congr 1
        refine Finset.sum_congr rfl fun f _ => ?_
        ring
      rw [key, Finset.sum_add_distrib]
    rw [Finset.sum_congr rfl h1, ← Finset.mul_sum, Finset.sum_add_distrib]
    have h2 : ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          centralSignRat w *
            (fixPlus N (ordMat (-t) (p ^ n) ((f : ℕ) : ℤ)) : ℚ) =
        ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) *
          (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) := by
      refine Finset.sum_nbij' (fun t => -t) (fun t => -t) ?_ ?_ ?_ ?_ ?_
      · intro t ht
        simp only [hTp, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, fun h => ht.2 ?_⟩
        simpa using (dvd_neg.mp h)
      · intro t ht
        simp only [hTp, mem_filter, mem_Icc] at ht ⊢
        refine ⟨⟨by omega, by omega⟩, fun h => ht.2 ?_⟩
        simpa using (dvd_neg.mp h)
      · intro t _; simp
      · intro t _; simp
      · intro t _
        simp only [hFs, neg_sq]
        rw [hgneg t]
        simp [centralSignRat]
        <;> ring_nf
    rw [h2]; ring
  have hR : (∑ t ∈ Tp, (g t : ℚ) * ellNParityRat N w p n t) - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℚ) / (V : ℚ) =
      -2 * ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℚ) * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℚ) *
        ((ellCount (GaloisField p n) t f : ℚ) / (V : ℚ) -
          hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) / 2) := by
    rw [hP, hX]
    push_cast
    simp only [Finset.mul_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun f _ => ?_
    ring
  have hcx : (∑ t ∈ Tp, (g t : ℂ) * (ellNParity N w p n t : ℂ)) -
      2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℂ) / (V : ℂ) =
      (((∑ t ∈ Tp, (g t : ℚ) * ellNParityRat N w p n t) - 2 * ((∑ a ∈ (univ : Finset (Fin 5 → GaloisField p n)) with
            (weierstrassOfCoeffs a).Δ ≠ 0 ∧ ¬ (p : ℤ) ∣ traceFrob (weierstrassOfCoeffs a),
            g (traceFrob (weierstrassOfCoeffs a)) *
              (levelPointCount (weierstrassOfCoeffs a) N : ℤ) : ℤ) : ℚ) / (V : ℚ) : ℚ) : ℂ) := by
    push_cast
    simp only [cast_ellNParityRat]
  show ‖(∑ t ∈ Tp, (g t : ℂ) * (ellNParity N w p n t : ℂ)) - _‖ ≤ _
  rw [hcx, Complex.norm_ratCast, hR]
  push_cast
  set S : ℝ := ∑ t ∈ Tp, ∑ f ∈ Fs t, (g t : ℝ) * (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℝ) *
        ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) with hS
  have hmem : ∀ t ∈ Tp, ∀ f ∈ Fs t, ¬ (p : ℤ) ∣ t ∧ 0 < 4 * (p : ℤ) ^ n - t ^ 2 ∧ 1 ≤ f ∧
      ((f : ℕ) : ℤ) ^ 2 ∣ 4 * (p : ℤ) ^ n - t ^ 2 := by
    intro t ht f hf
    simp only [hTp, hFs, mem_filter, mem_Icc] at ht hf
    exact ⟨ht.2, by omega, hf.1.1, hf.2⟩
  have hxnn : ∀ t ∈ Tp, ∀ f ∈ Fs t, 0 ≤ (ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
      (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2 := by
    intro t ht f hf
    obtain ⟨h1, h2, h3, h4⟩ := hmem t ht f hf
    exact ellCount_div_sub_nonneg p n hn t h1 f h3 h4 h2
  have hS : |S| ≤ B * (N : ℝ) ^ 2 * C₁ := by
    have h1 : |S| ≤ ∑ t ∈ Tp, ∑ f ∈ Fs t, B * (N : ℝ) ^ 2 *
        ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun t ht => ?_
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine Finset.sum_le_sum fun f hf => ?_
      obtain ⟨h1, h2, h3, h4⟩ := hmem t ht f hf
      have hx := hxnn t ht f hf
      have hg0 := abs_symTr_le w p n t (by omega)
      rw [symTr_add_two_eq_symTrace] at hg0
      have hg : |(g t : ℝ)| ≤ B := by
        simpa only [hg, hBdef, Nat.cast_pow] using hg0
      have hfp : (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ)) : ℝ) ≤ (N : ℝ) ^ 2 := by
        exact_mod_cast fixPlus_le N _
      rw [abs_mul, abs_mul, abs_of_nonneg hx,
        abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (fixPlus N (ordMat t (p ^ n) ((f : ℕ) : ℤ))))]
      have := mul_le_mul hg hfp (Nat.cast_nonneg _) hB
      exact mul_le_mul_of_nonneg_right this hx
    refine h1.trans ?_
    simp only [← Finset.mul_sum]
    have h2 := hC₁ n hn
    have h3 : ∑ t ∈ Tp, ∑ f ∈ Fs t, ((ellCount (GaloisField p n) t f : ℝ) / (V : ℝ) -
          (hurwitzPrim ((4 * (p : ℤ) ^ n - t ^ 2) / ((f : ℕ) : ℤ) ^ 2) : ℝ) / 2) ≤ C₁ := h2
    exact mul_le_mul_of_nonneg_left h3 (by positivity)
  calc |-2 * S| = 2 * |S| := by rw [abs_mul]; norm_num
    _ ≤ 2 * (B * (N : ℝ) ^ 2 * C₁) := by linarith
    _ = _ := by rw [hBdef]; ring
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceVN
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset RamanujanPeterssonGeneral.TrVN
theorem trace_restrict_VN (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm : m.Coprime N) (ξ : HeckeAlg) (hS : SupportedDet m ξ) :
    LinearMap.trace ℂ (VN N w) (restrictOp (VN N w) (algActN N w ξ)) =
      ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) * (symTrace w M.trace M.det : ℂ) * (fixN N M : ℂ) := by
  have hunit : ∀ M ∈ ξ.coeff.support, IsUnit ((M.det : ℤ) : ZMod N) := by
    intro M hM
    rw [hS M hM, Int.cast_natCast]
    exact (ZMod.isUnit_iff_coprime m N).2 hm
  have hM : ∀ M ∈ ξ.coeff.support, ∀ x ∈ VN N w, actN N w M x ∈ VN N w :=
    fun M hM x hx => actN_mem_VN N w hw M (hunit M hM) x hx
  have hξ : ∀ x ∈ VN N w, algActN N w ξ x ∈ VN N w := by
    intro x hx
    simp only [algActN, LinearMap.sum_apply, LinearMap.smul_apply]
    exact Submodule.sum_mem _ fun M hMs => Submodule.smul_mem _ _ (hM M hMs x hx)
  have happ : ∀ (f : FunN N →ₗ[ℂ] FunN N) (h : ∀ x ∈ VN N w, f x ∈ VN N w) (x : VN N w),
      ((restrictOp (VN N w) f x : VN N w) : FunN N) = f x := by
    intro f h x
    simp [restrictOp, dite_eq_left h]
  have hres : restrictOp (VN N w) (algActN N w ξ) =
      ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) • restrictOp (VN N w) (actN N w M) := by
    refine LinearMap.ext fun x => Subtype.ext ?_
    rw [happ _ hξ]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, Submodule.coe_sum, Submodule.coe_smul,
      algActN]
    refine Finset.sum_congr rfl fun M hMs => ?_
    rw [happ _ (hM M hMs)]
  rw [hres, map_sum]
  refine Finset.sum_congr rfl fun M hMs => ?_
  rw [map_smul, restrictOp, dite_eq_left (hM M hMs), trace_restrict_actN N w hw M (hunit M hMs) _,
    sum_Kfull N hN M, smul_eq_mul]
  ring
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.ClassSum
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
theorem sum_coeff_fixN (N : ℕ) [NeZero N] (hN : 3 ≤ N) (w : ℕ) (hw : Even w) (m : ℕ)
    (hm1 : 1 ≤ m) (s : ℕ) (ξ : HeckeAlg) (hS : SupportedDet m ξ) (hC : PropC m ξ) :
    ∑ M ∈ ξ.coeff.support,
        (ξ.coeff M : ℂ) * (symTrace w M.trace m : ℂ) * (fixN N ((s : ℤ) • M) : ℂ) =
      -∑ t ∈ Finset.Icc (-(2 * m : ℤ)) (2 * m), (symTrace w t m : ℂ) * (HNs N s t m : ℂ) +
        hypN N w s m + scalN N w s m := by
  classical
  have hg : ∀ M M' : Mat2, PMConj M M' → gfun N w m s M' = gfun N w m s M :=
    fun M M' h => gfun_pmConj N w hw m s h
  have hC' : ∀ M₀ : Mat2, M₀.det = m →
      ∑ M ∈ ξ.coeff.support with PMConj M₀ M, (ξ.coeff M : ℂ) = (pzWeight M₀ : ℂ) := by
    intro M₀ h
    rw [← hC M₀ h]
    push_cast
    rfl
  set B : ℕ := ξ.coeff.support.sup (fun M => M.trace.natAbs) + 2 * m with hB
  have hmaps : ∀ M ∈ ξ.coeff.support, M.trace.natAbs ∈ Finset.range (B + 1) := by
    intro M hM
    have : M.trace.natAbs ≤ ξ.coeff.support.sup (fun M => M.trace.natAbs) :=
      Finset.le_sup (f := fun M => M.trace.natAbs) hM
    simp only [Finset.mem_range]; omega
  have step1 : ∑ M ∈ ξ.coeff.support, (ξ.coeff M : ℂ) * (symTrace w M.trace m : ℂ) *
      (fixN N ((s : ℤ) • M) : ℂ) = ∑ t ∈ Finset.range (B + 1),
        ∑ M ∈ ξ.coeff.support with M.trace.natAbs = t, (ξ.coeff M : ℂ) * gfun N w m s M := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun M _ => ?_
    unfold gfun; ring
  have step2 : ∀ t ∈ Finset.range (B + 1),
      ∑ M ∈ ξ.coeff.support with M.trace.natAbs = t, (ξ.coeff M : ℂ) * gfun N w m s M =
        (-((symTrace w t m : ℂ) * HNs N s t m +
          if t = 0 then 0 else (symTrace w (-(t : ℤ)) m : ℂ) * HNs N s (-(t : ℤ)) m)) +
        (∑ d ∈ hypSet m t, ∑ b ∈ Finset.range (m / d - d),
          gfun N w m s (hypRep ((m / d : ℕ) : ℤ) (d : ℤ) b)) +
        (if t = 2 * Nat.sqrt m ∧ IsSquare m then
          (1 / 6 : ℂ) * gfun N w m s (scalRep (Nat.sqrt m : ℤ)) else 0) := by
    intro t _
    rw [fiber_sum m hm1 ξ.coeff.support (fun M => (ξ.coeff M : ℂ)) (gfun N w m s) hS hg hC' t,
      ell_term N w hw m s t]
  rw [step1, Finset.sum_congr rfl step2, Finset.sum_add_distrib, Finset.sum_add_distrib,
    hyp_total_sum N w m s B (by omega), scal_total_sum N w m s B (by omega)]
  congr 2
  rw [Finset.sum_neg_distrib]
  congr 1
  have hsplit := Icc_sum_split (fun t : ℤ => (symTrace w t m : ℂ) * (HNs N s t m : ℂ)) (2 * m)
  push_cast at hsplit
  rw [hsplit]
  refine Finset.sum_subset (fun x hx => by simp only [Finset.mem_range] at hx ⊢; omega) ?_ |>.symm
  intro t _ ht
  simp only [Finset.mem_range, not_lt] at ht
  have hbig : 4 * (m : ℤ) ≤ (t : ℤ) ^ 2 := by
    have : (2 * m + 1 : ℤ) ≤ t := by exact_mod_cast ht
    nlinarith
  have h1 : (HNs N s (t : ℤ) m : ℂ) = 0 := HNs_eq_zero_cs N s _ m hbig
  have h2 : (HNs N s (-(t : ℤ)) m : ℂ) = 0 := HNs_eq_zero_cs N s _ m (by rw [neg_sq]; exact hbig)
  simp [h1, h2]
end RamanujanPeterssonGeneral
end
end
