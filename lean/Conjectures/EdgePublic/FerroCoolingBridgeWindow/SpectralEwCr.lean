import Mathlib
import Conjectures.EdgePublic.FerroCoolingBridgeWindow.SpectralRep

/-
(Ew4) L2 measure-change bound and (Cr4) Hilbert-Schmidt conjugation-average
bound for FerroCoolingBridgeWindow.
-/

noncomputable section

namespace FerroBridge

open Finset BigOperators Matrix
open scoped Classical ComplexOrder

namespace URep

variable {G : Type*} [Group G]

/-- `(Ew4)`: For any irrep `ρ` of `G` and any subgroup `J ≤ G`,
averaging `|matEntry ρ B (g * h * g⁻¹)|²` over uniform `g ∈ G, h ∈ J` is bounded by
`dim End_J(ρ) * ‖matEntry ρ B‖²_{L²(U)}`. -/
theorem ew4_bound [Fintype G] {ρ : URep G} (hirr : IsIrred ρ) (J : Subgroup G)
    (B : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) :
    (1 / ((Fintype.card G : ℝ) * (Fintype.card J : ℝ))) *
      ∑ g : G, ∑ h : J, ‖matEntry ρ B (g * h.1 * g⁻¹)‖ ^ 2 ≤
      (Module.finrank ℂ (EndRep (ρ.restrict J)) : ℝ) * hsNormSq B := by
  let D : IsoDecomp (ρ.restrict J) := Classical.choice (exists_isoDecomp (ρ.restrict J))
  have hdim_end : Module.finrank ℂ (EndRep (ρ.restrict J)) = ∑ k : Fin D.len, (D.mult k) ^ 2 :=
    D.finrank_end_eq
  have hinner_g : ∀ g : G,
      (1 / (Fintype.card J : ℝ)) * ∑ h : J, ‖matEntry ρ B (g * h.1 * g⁻¹)‖ ^ 2 ≤
        (ρ.dim : ℝ) * ∑ k : Fin D.len,
          ((D.mult k : ℝ) / ((D.irrep k).dim : ℝ)) *
            (D.proj k * ((ρ.mat g)ᴴ * (B * Bᴴ) * ρ.mat g)).trace.re := by
    intro g
    let Bg : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ := (ρ.mat g)ᴴ * B * ρ.mat g
    let Ck : ∀ k : Fin D.len, Matrix (Fin (D.irrep k).dim) (Fin (D.irrep k).dim) ℂ :=
      fun k => ∑ a : Fin (D.mult k), (D.embed k a)ᴴ * Bg * D.embed k a
    have hsplit : ∀ h : J,
        matEntry ρ B (g * h.1 * g⁻¹) =
          ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) *
            ∑ k : Fin D.len,
              ((1 / Real.sqrt ((D.irrep k).dim : ℝ) : ℝ) : ℂ) * matEntry (D.irrep k) (Ck k) h := by
      intro h
      rw [matEntry_conj]
      unfold matEntry
      congr 1
      have htr : (Bg * (ρ.mat h.1)ᴴ).trace =
          ∑ k : Fin D.len, (Ck k * ((D.irrep k).mat h)ᴴ).trace := by
        calc (Bg * (ρ.mat h.1)ᴴ).trace
            = (1 * Bg * (ρ.mat h.1)ᴴ).trace := by simp
          _ = ((∑ k : Fin D.len, ∑ a : Fin (D.mult k), D.embed k a * (D.embed k a)ᴴ) *
                Bg * (ρ.mat h.1)ᴴ).trace := by rw [D.complete]
          _ = ∑ k : Fin D.len, ∑ a : Fin (D.mult k),
                (D.embed k a * (D.embed k a)ᴴ * Bg * (ρ.mat h.1)ᴴ).trace := by
                simp only [Finset.sum_mul, Matrix.trace_sum]
          _ = ∑ k : Fin D.len, ∑ a : Fin (D.mult k),
                ((D.embed k a)ᴴ * Bg * (ρ.mat h.1)ᴴ * D.embed k a).trace := by
                refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
                rw [Matrix.mul_assoc (D.embed k a), Matrix.mul_assoc (D.embed k a),
                  Matrix.trace_mul_comm (D.embed k a)]
          _ = ∑ k : Fin D.len, (Ck k * ((D.irrep k).mat h)ᴴ).trace := by
                refine Finset.sum_congr rfl fun k _ => ?_
                simp only [Ck, Finset.sum_mul, Matrix.trace_sum]
                refine Finset.sum_congr rfl fun a _ => ?_
                have hint : (ρ.mat h.1)ᴴ * D.embed k a = D.embed k a * ((D.irrep k).mat h)ᴴ := by
                  have h1 := D.intertwine k a h⁻¹
                  simpa [URep.restrict, ρ.mat_inv, (D.irrep k).mat_inv] using h1
                rw [Matrix.mul_assoc ((D.embed k a)ᴴ * Bg), hint, ← Matrix.mul_assoc]
      rw [htr]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hsq : Real.sqrt ((D.irrep k).dim : ℝ) ≠ 0 :=
        (Real.sqrt_pos.mpr (by exact_mod_cast (D.irrep k).dim_pos)).ne'
      rw [← mul_assoc, ← Complex.ofReal_mul, one_div_mul_cancel hsq, Complex.ofReal_one, one_mul]
    have hL2 : (1 / (Fintype.card J : ℝ)) * ∑ h : J, ‖matEntry ρ B (g * h.1 * g⁻¹)‖ ^ 2 =
        (ρ.dim : ℝ) * ∑ k : Fin D.len, hsNormSq (Ck k) / ((D.irrep k).dim : ℝ) := by
      have hC : (((1 / (Fintype.card J : ℝ)) * ∑ h : J, ‖matEntry ρ B (g * h.1 * g⁻¹)‖ ^ 2 : ℝ) : ℂ) =
          (((ρ.dim : ℝ) * ∑ k : Fin D.len, hsNormSq (Ck k) / ((D.irrep k).dim : ℝ) : ℝ) : ℂ) := by
        have hl : (((1 / (Fintype.card J : ℝ)) * ∑ h : J, ‖matEntry ρ B (g * h.1 * g⁻¹)‖ ^ 2 : ℝ) : ℂ) =
            ((1 / (Fintype.card J : ℝ) : ℝ) : ℂ) *
              ∑ h : J, star (matEntry ρ B (g * h.1 * g⁻¹)) * matEntry ρ B (g * h.1 * g⁻¹) := by
          simp only [Complex.ofReal_mul, Complex.ofReal_sum]
          congr 1; refine Finset.sum_congr rfl fun h _ => ?_
          rw [mul_comm, complex_mul_star_eq_norm_sq]
        rw [hl]
        simp_rw [hsplit]
        have hsqrt : ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) = (ρ.dim : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _), Complex.ofReal_natCast]
        have hexp : ∀ h : J,
            star (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) *
              ∑ k : Fin D.len, ((1 / Real.sqrt ((D.irrep k).dim : ℝ) : ℝ) : ℂ) * matEntry (D.irrep k) (Ck k) h) *
            (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) *
              ∑ j : Fin D.len, ((1 / Real.sqrt ((D.irrep j).dim : ℝ) : ℝ) : ℂ) * matEntry (D.irrep j) (Ck j) h) =
            (ρ.dim : ℂ) * ∑ k : Fin D.len, ∑ j : Fin D.len,
              (((1 / Real.sqrt ((D.irrep k).dim : ℝ) : ℝ) : ℂ) *
               ((1 / Real.sqrt ((D.irrep j).dim : ℝ) : ℝ) : ℂ)) *
                (star (matEntry (D.irrep k) (Ck k) h) * matEntry (D.irrep j) (Ck j) h) := fun h => by
          have hsq_star : star (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ)) = ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_ofReal]
          rw [star_mul', hsq_star, star_sum]
          calc (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) *
                ∑ k : Fin D.len, star (((1 / Real.sqrt ((D.irrep k).dim : ℝ) : ℝ) : ℂ) * matEntry (D.irrep k) (Ck k) h)) *
                (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) *
                  ∑ j : Fin D.len, ((1 / Real.sqrt ((D.irrep j).dim : ℝ) : ℝ) : ℂ) * matEntry (D.irrep j) (Ck j) h)
              = (((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ) * ((Real.sqrt (ρ.dim : ℝ) : ℝ) : ℂ)) *
                ((∑ k : Fin D.len, ((1 / Real.sqrt ((D.irrep k).dim : ℝ) : ℝ) : ℂ) * star (matEntry (D.irrep k) (Ck k) h)) *
                 (∑ j : Fin D.len, ((1 / Real.sqrt ((D.irrep j).dim : ℝ) : ℝ) : ℂ) * matEntry (D.irrep j) (Ck j) h)) := by
                  have hs1 : ∀ k : Fin D.len,
                      star (((1 / Real.sqrt ((D.irrep k).dim : ℝ) : ℝ) : ℂ) * matEntry (D.irrep k) (Ck k) h) =
                      ((1 / Real.sqrt ((D.irrep k).dim : ℝ) : ℝ) : ℂ) * star (matEntry (D.irrep k) (Ck k) h) := fun k => by
                    rw [star_mul', Complex.star_def, Complex.conj_ofReal, mul_comm]
                  simp_rw [hs1]; ring
            _ = _ := by
                  rw [hsqrt, Finset.sum_mul]
                  congr 1; refine Finset.sum_congr rfl fun k _ => ?_
                  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
        simp_rw [hexp, ← Finset.mul_sum]
        rw [mul_left_comm, Finset.sum_comm]
        have hswap : (∑ k : Fin D.len, ∑ h : J, ∑ j : Fin D.len,
              (((1 / Real.sqrt ((D.irrep k).dim : ℝ) : ℝ) : ℂ) *
               ((1 / Real.sqrt ((D.irrep j).dim : ℝ) : ℝ) : ℂ)) *
                (star (matEntry (D.irrep k) (Ck k) h) * matEntry (D.irrep j) (Ck j) h)) =
            ∑ k : Fin D.len, ∑ j : Fin D.len,
              (((1 / Real.sqrt ((D.irrep k).dim : ℝ) : ℝ) : ℂ) *
               ((1 / Real.sqrt ((D.irrep j).dim : ℝ) : ℝ) : ℂ)) *
                ∑ h : J, star (matEntry (D.irrep k) (Ck k) h) * matEntry (D.irrep j) (Ck j) h :=
          Finset.sum_congr rfl fun k _ => by rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm
        rw [hswap, Finset.mul_sum]
        have hrhs : (((ρ.dim : ℝ) * ∑ k : Fin D.len, hsNormSq (Ck k) / ((D.irrep k).dim : ℝ) : ℝ) : ℂ) =
            (ρ.dim : ℂ) * ∑ k : Fin D.len, (hsNormSq (Ck k) : ℂ) / ((D.irrep k).dim : ℂ) := by
          simp [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_div]
        rw [hrhs]; congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.mul_sum, Finset.sum_eq_single k]
        · rw [mul_left_comm, schur_orth_same (D.irred k) (Ck k) (Ck k),
            hsNormSq_eq_trace_conjTranspose_mul, ← Complex.ofReal_mul]
          have hsq : (1 / Real.sqrt ((D.irrep k).dim : ℝ)) * (1 / Real.sqrt ((D.irrep k).dim : ℝ)) =
              1 / ((D.irrep k).dim : ℝ) := by
            rw [one_div_mul_one_div, Real.mul_self_sqrt (Nat.cast_nonneg _)]
          rw [hsq, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast, one_div_mul_eq_div]
        · intro j _ hjk
          rw [mul_left_comm, schur_orth_ne (D.irred k) (D.irred j) (D.distinct k j (Ne.symm hjk)) (Ck k) (Ck j),
            mul_zero]
        · intro h; exact absurd (Finset.mem_univ _) h
      exact Complex.ofReal_injective hC
    rw [hL2]
    refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (Nat.cast_nonneg _)
    have hcs_k : hsNormSq (Ck k) ≤
        (D.mult k : ℝ) * (D.proj k * ((ρ.mat g)ᴴ * (B * Bᴴ) * ρ.mat g)).trace.re := by
      have h1 : hsNormSq (Ck k) ≤ (D.mult k : ℝ) * ∑ a : Fin (D.mult k), hsNormSq ((D.embed k a)ᴴ * Bg * D.embed k a) := by
        unfold hsNormSq
        have hpt : ∀ i j : Fin (D.irrep k).dim,
            ‖(Ck k) i j‖ ^ 2 ≤ (D.mult k : ℝ) * ∑ a : Fin (D.mult k), ‖((D.embed k a)ᴴ * Bg * D.embed k a) i j‖ ^ 2 := by
          intro i j
          have htr : ‖(Ck k) i j‖ ≤ ∑ a : Fin (D.mult k), ‖((D.embed k a)ᴴ * Bg * D.embed k a) i j‖ := by
            have hval : (Ck k) i j = ∑ a : Fin (D.mult k), ((D.embed k a)ᴴ * Bg * D.embed k a) i j :=
              Matrix.sum_apply i j _ _
            rw [hval]
            exact norm_sum_le _ _
          have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin (D.mult k)))
            (fun _ => (1 : ℝ)) (fun a => ‖((D.embed k a)ᴴ * Bg * D.embed k a) i j‖)
          simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul, mul_one] at hcs
          exact (pow_le_pow_left₀ (norm_nonneg _) htr 2).trans hcs
        calc ∑ i, ∑ j, ‖(Ck k) i j‖ ^ 2
            ≤ ∑ i, ∑ j, (D.mult k : ℝ) * ∑ a : Fin (D.mult k), ‖((D.embed k a)ᴴ * Bg * D.embed k a) i j‖ ^ 2 :=
              Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => hpt i j
          _ = (D.mult k : ℝ) * ∑ a : Fin (D.mult k), ∑ i, ∑ j, ‖((D.embed k a)ᴴ * Bg * D.embed k a) i j‖ ^ 2 := by
              simp only [← Finset.mul_sum]
              congr 1
              have hswap : ∀ i, ∑ j, ∑ a : Fin (D.mult k), ‖((D.embed k a)ᴴ * Bg * D.embed k a) i j‖ ^ 2 =
                  ∑ a : Fin (D.mult k), ∑ j, ‖((D.embed k a)ᴴ * Bg * D.embed k a) i j‖ ^ 2 :=
                fun _ => Finset.sum_comm
              simp_rw [hswap]
              exact Finset.sum_comm
      have h2 : ∀ a : Fin (D.mult k),
          hsNormSq ((D.embed k a)ᴴ * Bg * D.embed k a) ≤
            (D.embed k a * (D.embed k a)ᴴ * (Bg * Bgᴴ)).trace.re := by
        intro a
        have hproj_a : hsNormSq ((D.embed k a)ᴴ * Bg * D.embed k a) ≤ hsNormSq ((D.embed k a)ᴴ * Bg) := by
          have hP_h : (D.embed k a * (D.embed k a)ᴴ)ᴴ = D.embed k a * (D.embed k a)ᴴ := by
            simp [Matrix.conjTranspose_mul]
          have hP_p : (D.embed k a * (D.embed k a)ᴴ) * (D.embed k a * (D.embed k a)ᴴ) =
              D.embed k a * (D.embed k a)ᴴ := by
            rw [Matrix.mul_assoc, ← Matrix.mul_assoc (D.embed k a)ᴴ, D.orth_same k a a]
            simp only [ite_true, Matrix.one_mul]
          have h1 := hsNormSq_proj_mul_proj_le (D.embed k a * (D.embed k a)ᴴ) hP_h hP_p (((D.embed k a)ᴴ * Bg)ᴴ)
          rw [hsNormSq_conjTranspose] at h1
          have h2 : hsNormSq (D.embed k a * (D.embed k a)ᴴ * ((D.embed k a)ᴴ * Bg)ᴴ) =
              hsNormSq ((D.embed k a)ᴴ * Bg * D.embed k a) := by
            rw [← hsNormSq_conjTranspose ((D.embed k a)ᴴ * Bg * D.embed k a)]
            have heq : D.embed k a * (D.embed k a)ᴴ * ((D.embed k a)ᴴ * Bg)ᴴ =
                D.embed k a * ((D.embed k a)ᴴ * Bg * D.embed k a)ᴴ := by
              simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
            rw [heq]
            exact hsNormSq_mul_unitary_left (D.embed k a) _ (by simpa using D.orth_same k a a)
          linarith
        have htr_a : (D.embed k a * (D.embed k a)ᴴ * (Bg * Bgᴴ)).trace = (hsNormSq ((D.embed k a)ᴴ * Bg) : ℂ) := by
          rw [← hsNormSq_eq_trace_mul_conjTranspose]
          calc (D.embed k a * (D.embed k a)ᴴ * (Bg * Bgᴴ)).trace
              = ((D.embed k a)ᴴ * (Bg * Bgᴴ * D.embed k a)).trace := by
                  rw [Matrix.mul_assoc (D.embed k a), Matrix.trace_mul_comm (D.embed k a)]
                  simp only [Matrix.mul_assoc]
            _ = (((D.embed k a)ᴴ * Bg) * ((D.embed k a)ᴴ * Bg)ᴴ).trace := by
                  simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [htr_a, Complex.ofReal_re]
        exact hproj_a
      have hBg : Bg * Bgᴴ = (ρ.mat g)ᴴ * (B * Bᴴ) * ρ.mat g := by
        simp only [Bg, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
        rw [← Matrix.mul_assoc (ρ.mat g) (ρ.mat g)ᴴ, ρ.mat_mul_conjTranspose, Matrix.one_mul]
      calc hsNormSq (Ck k)
          ≤ (D.mult k : ℝ) * ∑ a : Fin (D.mult k), (D.embed k a * (D.embed k a)ᴴ * (Bg * Bgᴴ)).trace.re :=
            h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun a _ => h2 a) (Nat.cast_nonneg _))
        _ = (D.mult k : ℝ) * (D.proj k * ((ρ.mat g)ᴴ * (B * Bᴴ) * ρ.mat g)).trace.re := by
            rw [← hBg, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]; rfl
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right hcs_k (Nat.cast_nonneg _)
  have havg_B : ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) •
      ∑ g : G, (ρ.mat g)ᴴ * (B * Bᴴ) * ρ.mat g =
      ((hsNormSq B : ℂ) / (ρ.dim : ℂ)) • 1 := by
    rw [schur_group_avg hirr (B * Bᴴ), hsNormSq_eq_trace_mul_conjTranspose]
  have havg_k : ∀ k : Fin D.len,
      (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, (D.proj k * ((ρ.mat g)ᴴ * (B * Bᴴ) * ρ.mat g)).trace.re =
      (hsNormSq B / (ρ.dim : ℝ)) * ((D.mult k : ℝ) * ((D.irrep k).dim : ℝ)) := by
    intro k
    have hL : (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, (D.proj k * ((ρ.mat g)ᴴ * (B * Bᴴ) * ρ.mat g)).trace.re =
        ((D.proj k * (((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) •
          ∑ g : G, (ρ.mat g)ᴴ * (B * Bᴴ) * ρ.mat g)).trace).re := by
      symm
      rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
    rw [hL, havg_B, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      D.proj_trace k]
    have hreal : ((hsNormSq B : ℂ) / (ρ.dim : ℂ)) * ((D.mult k : ℂ) * ((D.irrep k).dim : ℂ)) =
        (((hsNormSq B / (ρ.dim : ℝ)) * ((D.mult k : ℝ) * ((D.irrep k).dim : ℝ)) : ℝ) : ℂ) := by
      simp [Complex.ofReal_mul, Complex.ofReal_div]
    rw [hreal, Complex.ofReal_re]
  have hrew : (1 / ((Fintype.card G : ℝ) * (Fintype.card J : ℝ))) *
      ∑ g : G, ∑ h : J, ‖matEntry ρ B (g * h.1 * g⁻¹)‖ ^ 2 =
      (1 / (Fintype.card G : ℝ)) * ∑ g : G,
        ((1 / (Fintype.card J : ℝ)) * ∑ h : J, ‖matEntry ρ B (g * h.1 * g⁻¹)‖ ^ 2) := by
    rw [← Finset.mul_sum]; ring
  rw [hrew]
  calc (1 / (Fintype.card G : ℝ)) * ∑ g : G,
        ((1 / (Fintype.card J : ℝ)) * ∑ h : J, ‖matEntry ρ B (g * h.1 * g⁻¹)‖ ^ 2)
      ≤ (1 / (Fintype.card G : ℝ)) * ∑ g : G,
          (ρ.dim : ℝ) * ∑ k : Fin D.len,
            ((D.mult k : ℝ) / ((D.irrep k).dim : ℝ)) *
              (D.proj k * ((ρ.mat g)ᴴ * (B * Bᴴ) * ρ.mat g)).trace.re :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ => hinner_g g) (by positivity)
    _ = (ρ.dim : ℝ) * ∑ k : Fin D.len,
          ((D.mult k : ℝ) / ((D.irrep k).dim : ℝ)) *
            ((1 / (Fintype.card G : ℝ)) * ∑ g : G,
              (D.proj k * ((ρ.mat g)ᴴ * (B * Bᴴ) * ρ.mat g)).trace.re) := by
        rw [← Finset.mul_sum, Finset.sum_comm, mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.mul_sum]; ring
    _ = (ρ.dim : ℝ) * ∑ k : Fin D.len,
          ((D.mult k : ℝ) / ((D.irrep k).dim : ℝ)) *
            ((hsNormSq B / (ρ.dim : ℝ)) * ((D.mult k : ℝ) * ((D.irrep k).dim : ℝ))) := by
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [havg_k k]
    _ = (∑ k : Fin D.len, ((D.mult k : ℝ) ^ 2)) * hsNormSq B := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdρ : (ρ.dim : ℝ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
        have hdη : ((D.irrep k).dim : ℝ) ≠ 0 := by exact_mod_cast (D.irrep k).dim_pos.ne'
        field_simp [hdρ, hdη]
    _ = (Module.finrank ℂ (EndRep (ρ.restrict J)) : ℝ) * hsNormSq B := by
        rw [hdim_end]; push_cast; rfl

/-- Conjugation average of a matrix `X` over a subgroup `J ≤ G`. -/
def conjAvgMat [Fintype G] (ρ : URep G) (J : Subgroup G)
    (X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ :=
  ((1 / (Fintype.card J : ℝ) : ℝ) : ℂ) • ∑ h : J, (ρ.mat h.1)ᴴ * X * ρ.mat h.1

lemma conjAvgMat_comm [Fintype G] (ρ : URep G) (J : Subgroup G)
    (X : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (k : J) :
    conjAvgMat ρ J X * ρ.mat k.1 = ρ.mat k.1 * conjAvgMat ρ J X := by
  unfold conjAvgMat
  simp only [Matrix.smul_mul, Matrix.mul_smul, Finset.sum_mul, Finset.mul_sum]
  congr 1
  let e : J ≃ J := Equiv.mulRight k
  refine Fintype.sum_equiv e _ _ fun h => ?_
  have hval : (e h).1 = h.1 * k.1 := rfl
  rw [hval, ρ.map_mul, Matrix.conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (ρ.mat k.1) (ρ.mat k.1)ᴴ, ρ.mat_mul_conjTranspose, Matrix.one_mul]

/-- `(Cr4)`: Hilbert-Schmidt bound on `conjAvgMat ρ J (T * U)` for `T = S * S ≥ 0` and unitary `U`. -/
theorem cr4_bound [Fintype G] (ρ : URep G) (J : Subgroup G)
    (D : IsoDecomp (ρ.restrict J))
    (S U : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)
    (hSh : Sᴴ = S) (hU : Uᴴ * U = 1) :
    hsNormSq (conjAvgMat ρ J (S * S * U)) ≤
      (S * S).trace.re *
        ∑ k : Fin D.len, (D.proj k * (S * S)).trace.re / ((D.irrep k).dim : ℝ) := by
  let X := S * S * U
  let Y := conjAvgMat ρ J X
  have hY_comm : ∀ h : J, Y * ρ.mat h.1 = ρ.mat h.1 * Y := conjAvgMat_comm ρ J X
  have hblock_ne : ∀ (k₁ k₂ : Fin D.len), k₁ ≠ k₂ → ∀ a b,
      (D.embed k₁ a)ᴴ * Y * D.embed k₂ b = 0 := by
    intro k₁ k₂ hne a b
    refine schur_hom_zero (D.irred k₂) (D.irred k₁) (fun h => D.distinct k₁ k₂ hne h.symm) _ ?_
    intro h
    have hstar : (D.embed k₁ a)ᴴ * ρ.mat h.1 = (D.irrep k₁).mat h * (D.embed k₁ a)ᴴ := by
      have h1 := congrArg Matrix.conjTranspose (D.intertwine k₁ a h⁻¹)
      simpa [URep.restrict, ρ.mat_inv, (D.irrep k₁).mat_inv, Matrix.conjTranspose_mul] using h1
    rw [Matrix.mul_assoc, ← D.intertwine k₂ b h]
    change (D.embed k₁ a)ᴴ * Y * (ρ.mat h.1 * D.embed k₂ b) = _
    calc (D.embed k₁ a)ᴴ * Y * (ρ.mat h.1 * D.embed k₂ b)
        = (D.embed k₁ a)ᴴ * (Y * ρ.mat h.1) * D.embed k₂ b := by simp only [Matrix.mul_assoc]
      _ = (D.embed k₁ a)ᴴ * (ρ.mat h.1 * Y) * D.embed k₂ b := by rw [hY_comm h]
      _ = ((D.embed k₁ a)ᴴ * ρ.mat h.1) * Y * D.embed k₂ b := by simp only [Matrix.mul_assoc]
      _ = (D.irrep k₁).mat h * ((D.embed k₁ a)ᴴ * Y * D.embed k₂ b) := by
            rw [hstar]; simp only [Matrix.mul_assoc]
  have hblock_same : ∀ (k : Fin D.len) (a b : Fin (D.mult k)),
      ∃ c : ℂ, (D.embed k a)ᴴ * Y * D.embed k b = c • 1 := by
    intro k a b
    refine schur_end (D.irred k) _ ?_
    intro h
    have hstar : (D.embed k a)ᴴ * ρ.mat h.1 = (D.irrep k).mat h * (D.embed k a)ᴴ := by
      have h1 := congrArg Matrix.conjTranspose (D.intertwine k a h⁻¹)
      simpa [URep.restrict, ρ.mat_inv, (D.irrep k).mat_inv, Matrix.conjTranspose_mul] using h1
    rw [Matrix.mul_assoc, ← D.intertwine k b h]
    change (D.embed k a)ᴴ * Y * (ρ.mat h.1 * D.embed k b) = _
    calc (D.embed k a)ᴴ * Y * (ρ.mat h.1 * D.embed k b)
        = (D.embed k a)ᴴ * (Y * ρ.mat h.1) * D.embed k b := by simp only [Matrix.mul_assoc]
      _ = (D.embed k a)ᴴ * (ρ.mat h.1 * Y) * D.embed k b := by rw [hY_comm h]
      _ = ((D.embed k a)ᴴ * ρ.mat h.1) * Y * D.embed k b := by simp only [Matrix.mul_assoc]
      _ = (D.irrep k).mat h * ((D.embed k a)ᴴ * Y * D.embed k b) := by
            rw [hstar]; simp only [Matrix.mul_assoc]
  let c : ∀ k : Fin D.len, Fin (D.mult k) → Fin (D.mult k) → ℂ :=
    fun k a b => Classical.choose (hblock_same k a b)
  have hc_spec : ∀ k a b, (D.embed k a)ᴴ * Y * D.embed k b = c k a b • 1 :=
    fun k a b => Classical.choose_spec (hblock_same k a b)
  have hY_eq : Y = ∑ k : Fin D.len, ∑ a : Fin (D.mult k), ∑ b : Fin (D.mult k),
      c k a b • (D.embed k a * (D.embed k b)ᴴ) := by
    calc Y = 1 * Y * 1 := by simp
      _ = (∑ k₁ : Fin D.len, ∑ a : Fin (D.mult k₁), D.embed k₁ a * (D.embed k₁ a)ᴴ) * Y *
          (∑ k₂ : Fin D.len, ∑ b : Fin (D.mult k₂), D.embed k₂ b * (D.embed k₂ b)ᴴ) := by
            rw [D.complete]
      _ = ∑ k₁ : Fin D.len, ∑ k₂ : Fin D.len, ∑ a : Fin (D.mult k₁), ∑ b : Fin (D.mult k₂),
            D.embed k₁ a * ((D.embed k₁ a)ᴴ * Y * D.embed k₂ b) * (D.embed k₂ b)ᴴ := by
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k₂ _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => by simp only [Matrix.mul_assoc]
      _ = _ := by
            refine Finset.sum_congr rfl fun k₁ _ => ?_
            rw [Finset.sum_eq_single k₁]
            · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
              rw [hc_spec k₁ a b, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
            · intro k₂ _ hne
              refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
              rw [hblock_ne k₁ k₂ (Ne.symm hne) a b, Matrix.mul_zero, Matrix.zero_mul]
            · intro h; exact absurd (Finset.mem_univ _) h
  have hY_hs : hsNormSq Y = ∑ k : Fin D.len, ((D.irrep k).dim : ℝ) *
      ∑ a : Fin (D.mult k), ∑ b : Fin (D.mult k), ‖c k a b‖ ^ 2 := by
    have hC : (hsNormSq Y : ℂ) =
        ∑ k : Fin D.len, ((D.irrep k).dim : ℂ) *
          ∑ a : Fin (D.mult k), ∑ b : Fin (D.mult k), ((‖c k a b‖ ^ 2 : ℝ) : ℂ) := by
      rw [← hsNormSq_eq_trace_conjTranspose_mul]
      conv_lhs => rw [hY_eq]
      simp only [Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      rw [Finset.sum_mul, Matrix.trace_sum]
      refine Finset.sum_congr rfl fun k₁ _ => ?_
      rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [Finset.sum_mul, Matrix.trace_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single k₁]
      · rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single a₁]
        · rw [Finset.mul_sum, Matrix.trace_sum, Finset.sum_eq_single b₁]
          · rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
              smul_eq_mul, smul_eq_mul, Matrix.mul_assoc,
              ← Matrix.mul_assoc (D.embed k₁ a₁)ᴴ (D.embed k₁ a₁), D.orth_same k₁ a₁ a₁]
            simp only [ite_true, Matrix.one_mul]
            rw [Matrix.trace_mul_comm, D.orth_same k₁ b₁ b₁]
            simp only [ite_true, Matrix.trace_one, Fintype.card_fin]
            calc star (c k₁ a₁ b₁) * (c k₁ a₁ b₁ * ((D.irrep k₁).dim : ℂ))
                = ((D.irrep k₁).dim : ℂ) * (c k₁ a₁ b₁ * star (c k₁ a₁ b₁)) := by ring
              _ = ((D.irrep k₁).dim : ℂ) * ((‖c k₁ a₁ b₁‖ ^ 2 : ℝ) : ℂ) := by
                    rw [complex_mul_star_eq_norm_sq]
          · intro b₂ _ hne
            rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
              smul_eq_mul, smul_eq_mul, Matrix.mul_assoc,
              ← Matrix.mul_assoc (D.embed k₁ a₁)ᴴ, D.orth_same k₁ a₁ a₁]
            simp only [ite_true, Matrix.one_mul]
            rw [Matrix.trace_mul_comm, D.orth_same k₁ b₂ b₁]
            simp [hne]
          · intro h; exact absurd (Finset.mem_univ _) h
        · intro a₂ _ hne
          rw [Finset.mul_sum, Matrix.trace_sum]
          refine Finset.sum_eq_zero fun b₂ _ => ?_
          rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
            smul_eq_mul, smul_eq_mul, Matrix.mul_assoc,
            ← Matrix.mul_assoc (D.embed k₁ a₁)ᴴ (D.embed k₁ a₂), D.orth_same k₁ a₁ a₂]
          simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro k₂ _ hne
        rw [Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_eq_zero fun a₂ _ => ?_
        rw [Finset.mul_sum, Matrix.trace_sum]
        refine Finset.sum_eq_zero fun b₂ _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul,
          smul_eq_mul, smul_eq_mul, Matrix.mul_assoc,
          ← Matrix.mul_assoc (D.embed k₁ a₁)ᴴ (D.embed k₂ a₂), D.orth_ne k₁ k₂ (Ne.symm hne) a₁ a₂,
          Matrix.zero_mul, Matrix.mul_zero, Matrix.trace_zero, mul_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_univ _) h
    exact Complex.ofReal_injective (by simpa [Complex.ofReal_sum, Complex.ofReal_mul] using hC)
  have hc_tr : ∀ (k : Fin D.len) (a b : Fin (D.mult k)),
      ((D.irrep k).dim : ℂ) * c k a b = ((D.embed k a)ᴴ * X * D.embed k b).trace := by
    intro k a b
    have h1 := congrArg Matrix.trace (hc_spec k a b)
    simp only [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul, mul_comm] at h1
    rw [← h1]
    simp only [Y, conjAvgMat, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul,
      Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    have hterm : ∀ h : J, ((D.embed k a)ᴴ * ((ρ.mat h.1)ᴴ * X * ρ.mat h.1) * D.embed k b).trace =
        ((D.embed k a)ᴴ * X * D.embed k b).trace := by
      intro h
      have h1' : (D.embed k a)ᴴ * (ρ.mat h.1)ᴴ = ((D.irrep k).mat h)ᴴ * (D.embed k a)ᴴ := by
        have ht := congrArg Matrix.conjTranspose (D.intertwine k a h)
        simpa [URep.restrict, Matrix.conjTranspose_mul] using ht
      have h2' : ρ.mat h.1 * D.embed k b = D.embed k b * (D.irrep k).mat h :=
        D.intertwine k b h
      calc ((D.embed k a)ᴴ * ((ρ.mat h.1)ᴴ * X * ρ.mat h.1) * D.embed k b).trace
          = (((D.embed k a)ᴴ * (ρ.mat h.1)ᴴ) * X * (ρ.mat h.1 * D.embed k b)).trace := by
              simp only [Matrix.mul_assoc]
        _ = (((D.irrep k).mat h)ᴴ * (D.embed k a)ᴴ * X * D.embed k b * (D.irrep k).mat h).trace := by
              rw [h1', h2']; simp only [Matrix.mul_assoc]
        _ = ((D.irrep k).mat h * ((D.irrep k).mat h)ᴴ * ((D.embed k a)ᴴ * X * D.embed k b)).trace := by
              rw [Matrix.trace_mul_comm _ ((D.irrep k).mat h)]; simp only [Matrix.mul_assoc]
        _ = ((D.embed k a)ᴴ * X * D.embed k b).trace := by
              rw [(D.irrep k).mat_mul_conjTranspose, Matrix.one_mul]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hJ : (Fintype.card J : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    push_cast; field_simp [hJ]
  have hc_bd : ∀ (k : Fin D.len) (a b : Fin (D.mult k)),
      ((D.irrep k).dim : ℝ) ^ 2 * ‖c k a b‖ ^ 2 ≤
        (D.embed k a * (D.embed k a)ᴴ * (S * S)).trace.re *
        (D.embed k b * (D.embed k b)ᴴ * (Uᴴ * (S * S) * U)).trace.re := by
    intro k a b
    have hnorm := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hc_tr k a b)
    rw [norm_mul, mul_pow, Complex.norm_natCast] at hnorm
    rw [hnorm]
    have hfac : (D.embed k a)ᴴ * X * D.embed k b = (S * D.embed k a)ᴴ * (S * U * D.embed k b) := by
      simp only [X, Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc]
    rw [hfac]
    have hcs := norm_trace_conjTranspose_mul_sq_le (S * D.embed k a) (S * U * D.embed k b)
    have hA : hsNormSq (S * D.embed k a) = (D.embed k a * (D.embed k a)ᴴ * (S * S)).trace.re := by
      have hC : (hsNormSq (S * D.embed k a) : ℂ) = (D.embed k a * (D.embed k a)ᴴ * (S * S)).trace := by
        calc (hsNormSq (S * D.embed k a) : ℂ)
            = ((S * D.embed k a) * (S * D.embed k a)ᴴ).trace :=
                (hsNormSq_eq_trace_mul_conjTranspose _).symm
          _ = (S * (D.embed k a * (D.embed k a)ᴴ * S)).trace := by
                simp only [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc]
          _ = (D.embed k a * (D.embed k a)ᴴ * (S * S)).trace := by
                rw [Matrix.trace_mul_comm S]; simp only [Matrix.mul_assoc]
      rw [← hC, Complex.ofReal_re]
    have hB : hsNormSq (S * U * D.embed k b) =
        (D.embed k b * (D.embed k b)ᴴ * (Uᴴ * (S * S) * U)).trace.re := by
      have hC : (hsNormSq (S * U * D.embed k b) : ℂ) =
          (D.embed k b * (D.embed k b)ᴴ * (Uᴴ * (S * S) * U)).trace := by
        calc (hsNormSq (S * U * D.embed k b) : ℂ)
            = ((S * U * D.embed k b) * (S * U * D.embed k b)ᴴ).trace :=
                (hsNormSq_eq_trace_mul_conjTranspose _).symm
          _ = ((S * U) * (D.embed k b * (D.embed k b)ᴴ * Uᴴ * S)).trace := by
                simp only [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc]
          _ = (D.embed k b * (D.embed k b)ᴴ * (Uᴴ * (S * S) * U)).trace := by
                rw [Matrix.trace_mul_comm (S * U)]; simp only [Matrix.mul_assoc]
      rw [← hC, Complex.ofReal_re]
    rw [hA, hB] at hcs
    exact hcs
  have htr_U_le : ∀ k : Fin D.len,
      (D.proj k * (Uᴴ * (S * S) * U)).trace.re ≤ (S * S).trace.re := by
    intro k
    have h1 : (D.proj k * (Uᴴ * (S * S) * U)).trace = (hsNormSq (D.proj k * (S * U)ᴴ) : ℂ) := by
      calc (D.proj k * (Uᴴ * (S * S) * U)).trace
          = ((D.proj k * D.proj k) * (Uᴴ * S * (S * U))).trace := by
              rw [D.proj_mul_self k]; simp only [Matrix.mul_assoc]
        _ = ((S * U) * (D.proj k * (D.proj k * (Uᴴ * S)))).trace := by
              rw [← Matrix.mul_assoc (D.proj k * D.proj k), Matrix.trace_mul_comm _ (S * U)]
              simp only [Matrix.mul_assoc]
        _ = ((D.proj k * (S * U)ᴴ)ᴴ * (D.proj k * (S * U)ᴴ)).trace := by
              simp only [Matrix.conjTranspose_mul, D.proj_conjTranspose k,
                Matrix.conjTranspose_conjTranspose, hSh, Matrix.mul_assoc]
        _ = (hsNormSq (D.proj k * (S * U)ᴴ) : ℂ) := hsNormSq_eq_trace_conjTranspose_mul _
    have h2 : (S * S).trace = (hsNormSq (S * U)ᴴ : ℂ) := by
      rw [hsNormSq_conjTranspose]
      calc (S * S).trace
          = (S * (U * Uᴴ) * S).trace := by rw [mul_eq_one_comm.mp hU, Matrix.mul_one]
        _ = ((S * U) * (S * U)ᴴ).trace := by simp only [Matrix.conjTranspose_mul, hSh, Matrix.mul_assoc]
        _ = (hsNormSq (S * U) : ℂ) := hsNormSq_eq_trace_mul_conjTranspose _
    rw [h1, h2, Complex.ofReal_re, Complex.ofReal_re]
    exact hsNormSq_proj_mul_proj_le (D.proj k) (D.proj_conjTranspose k) (D.proj_mul_self k) (S * U)ᴴ
  have hproj_nn : ∀ k : Fin D.len, 0 ≤ (D.proj k * (S * S)).trace.re := by
    intro k
    have h1 : (D.proj k * (S * S)).trace = (hsNormSq (D.proj k * S) : ℂ) := by
      calc (D.proj k * (S * S)).trace
          = ((D.proj k * D.proj k * S) * S).trace := by
              rw [D.proj_mul_self k]; simp only [Matrix.mul_assoc]
        _ = (S * (D.proj k * (D.proj k * S))).trace := by
              rw [Matrix.trace_mul_comm _ S]; simp only [Matrix.mul_assoc]
        _ = ((D.proj k * S)ᴴ * (D.proj k * S)).trace := by
              simp only [Matrix.conjTranspose_mul, D.proj_conjTranspose k, hSh, Matrix.mul_assoc]
        _ = (hsNormSq (D.proj k * S) : ℂ) := hsNormSq_eq_trace_conjTranspose_mul _
    rw [h1, Complex.ofReal_re]; exact hsNormSq_nonneg _
  rw [hY_hs, Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hd_pos : (0 : ℝ) < ((D.irrep k).dim : ℝ) := by exact_mod_cast (D.irrep k).dim_pos
  have hsum_ab : ((D.irrep k).dim : ℝ) ^ 2 *
      ∑ a : Fin (D.mult k), ∑ b : Fin (D.mult k), ‖c k a b‖ ^ 2 ≤
      (D.proj k * (S * S)).trace.re * (D.proj k * (Uᴴ * (S * S) * U)).trace.re := by
    rw [Finset.mul_sum]
    calc ∑ a : Fin (D.mult k), ((D.irrep k).dim : ℝ) ^ 2 * ∑ b : Fin (D.mult k), ‖c k a b‖ ^ 2
        = ∑ a : Fin (D.mult k), ∑ b : Fin (D.mult k), ((D.irrep k).dim : ℝ) ^ 2 * ‖c k a b‖ ^ 2 :=
            Finset.sum_congr rfl fun _ _ => Finset.mul_sum _ _ _
      _ ≤ ∑ a : Fin (D.mult k), ∑ b : Fin (D.mult k),
            (D.embed k a * (D.embed k a)ᴴ * (S * S)).trace.re *
            (D.embed k b * (D.embed k b)ᴴ * (Uᴴ * (S * S) * U)).trace.re :=
            Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun b _ => hc_bd k a b
      _ = (∑ a : Fin (D.mult k), (D.embed k a * (D.embed k a)ᴴ * (S * S)).trace.re) *
          (∑ b : Fin (D.mult k), (D.embed k b * (D.embed k b)ᴴ * (Uᴴ * (S * S) * U)).trace.re) := by
            rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      _ = (D.proj k * (S * S)).trace.re * (D.proj k * (Uᴴ * (S * S) * U)).trace.re := by
            simp only [← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul]; rfl
  have hstep := hsum_ab.trans (mul_le_mul_of_nonneg_left (htr_U_le k) (hproj_nn k))
  rw [mul_div_assoc', le_div_iff₀ hd_pos]
  nlinarith

/-- Uniform conjugation-averaged `(Cr4)` bound over `g ∈ G` (for conjugate subgroups `g J g⁻¹`). -/
theorem cr4_avg_bound [Fintype G] {ρ : URep G} (hirr : IsIrred ρ) (J : Subgroup G)
    (S : Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ) (hSh : Sᴴ = S)
    (U_choice : G → Matrix (Fin ρ.dim) (Fin ρ.dim) ℂ)
    (hU : ∀ g : G, (U_choice g)ᴴ * U_choice g = 1) :
    (1 / (Fintype.card G : ℝ)) *
      ∑ g : G, (ρ.dim : ℝ) *
        hsNormSq (conjAvgMat ρ (J.map (MulAut.conj g).toMonoidHom) (S * S * U_choice g)) ≤
      (Module.finrank ℂ (EndRep (ρ.restrict J)) : ℝ) * ((S * S).trace.re) ^ 2 := by
  let D : IsoDecomp (ρ.restrict J) := Classical.choice (exists_isoDecomp (ρ.restrict J))
  have hdim_end : Module.finrank ℂ (EndRep (ρ.restrict J)) = ∑ k : Fin D.len, (D.mult k) ^ 2 :=
    D.finrank_end_eq
  have hconj_bd : ∀ g : G,
      hsNormSq (conjAvgMat ρ (J.map (MulAut.conj g).toMonoidHom) (S * S * U_choice g)) ≤
        (S * S).trace.re *
          ∑ k : Fin D.len,
            (D.proj k * ((ρ.mat g)ᴴ * (S * S) * ρ.mat g)).trace.re / ((D.irrep k).dim : ℝ) := by
    intro g
    let S' := (ρ.mat g)ᴴ * S * ρ.mat g
    let U' := (ρ.mat g)ᴴ * U_choice g * ρ.mat g
    have hS'h : S'ᴴ = S' := by
      simp only [S', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSh, Matrix.mul_assoc]
    have hS'S' : S' * S' = (ρ.mat g)ᴴ * (S * S) * ρ.mat g := by
      simp only [S', Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ρ.mat g) (ρ.mat g)ᴴ, ρ.mat_mul_conjTranspose, Matrix.one_mul]
    have hU' : U'ᴴ * U' = 1 := by
      simp only [U', Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (ρ.mat g) (ρ.mat g)ᴴ, ρ.mat_mul_conjTranspose, Matrix.one_mul,
        ← Matrix.mul_assoc (U_choice g)ᴴ (U_choice g), hU g, Matrix.one_mul, ρ.unitary g]
    have htrS' : (S' * S').trace = (S * S).trace := by
      rw [hS'S', Matrix.trace_mul_cycle, ρ.mat_mul_conjTranspose g, Matrix.one_mul]
    have havg_eq : (ρ.mat g)ᴴ *
        conjAvgMat ρ (J.map (MulAut.conj g).toMonoidHom) (S * S * U_choice g) * ρ.mat g =
        conjAvgMat ρ J (S' * S' * U') := by
      unfold conjAvgMat
      let eJ : J ≃ J.map (MulAut.conj g).toMonoidHom :=
        { toFun := fun h => ⟨g * h.1 * g⁻¹, ⟨h.1, h.2, rfl⟩⟩
          invFun := fun k => ⟨g⁻¹ * k.1 * g, by
            rcases k.2 with ⟨h, hh, heq⟩
            change g * h * g⁻¹ = k.1 at heq
            have : g⁻¹ * k.1 * g = h := by rw [← heq]; group
            rwa [this]⟩
          left_inv := fun h => Subtype.ext (by simp [mul_assoc])
          right_inv := fun k => Subtype.ext (by simp [mul_assoc]) }
      have hcard : Fintype.card (J.map (MulAut.conj g).toMonoidHom) = Fintype.card J :=
        (Fintype.card_congr eJ).symm
      rw [hcard, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
      congr 1
      rw [← Fintype.sum_equiv eJ (fun h : J =>
        (ρ.mat g)ᴴ * ((ρ.mat (g * h.1 * g⁻¹))ᴴ * (S * S * U_choice g) * ρ.mat (g * h.1 * g⁻¹)) * ρ.mat g)
        _ (fun _ => rfl)]
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [hS'S']
      have h1 : (ρ.mat g)ᴴ * (ρ.mat (g * h.1 * g⁻¹))ᴴ = (ρ.mat h.1)ᴴ * (ρ.mat g)ᴴ := by
        rw [ρ.map_mul, ρ.map_mul, ρ.mat_inv, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc (ρ.mat g)ᴴ (ρ.mat g),
          ρ.unitary g, Matrix.one_mul]
      have h2 : ρ.mat (g * h.1 * g⁻¹) * ρ.mat g = ρ.mat g * ρ.mat h.1 := by
        rw [ρ.map_mul, ρ.map_mul, ρ.mat_inv, Matrix.mul_assoc, Matrix.mul_assoc,
          ρ.unitary g, Matrix.mul_one]
      calc (ρ.mat g)ᴴ * ((ρ.mat (g * h.1 * g⁻¹))ᴴ * (S * S * U_choice g) * ρ.mat (g * h.1 * g⁻¹)) * ρ.mat g
          = ((ρ.mat g)ᴴ * (ρ.mat (g * h.1 * g⁻¹))ᴴ) * (S * S * U_choice g) * (ρ.mat (g * h.1 * g⁻¹) * ρ.mat g) := by
              simp only [Matrix.mul_assoc]
        _ = (ρ.mat h.1)ᴴ * ((ρ.mat g)ᴴ * (S * S * U_choice g) * ρ.mat g) * ρ.mat h.1 := by
              rw [h1, h2]; simp only [Matrix.mul_assoc]
        _ = (ρ.mat h.1)ᴴ * ((ρ.mat g)ᴴ * (S * S) * ρ.mat g * U') * ρ.mat h.1 := by
              dsimp only [U']
              simp only [Matrix.mul_assoc]
              rw [← Matrix.mul_assoc (ρ.mat g) (ρ.mat g)ᴴ, ρ.mat_mul_conjTranspose, Matrix.one_mul]
    have hhs_eq : hsNormSq (conjAvgMat ρ (J.map (MulAut.conj g).toMonoidHom) (S * S * U_choice g)) =
        hsNormSq (conjAvgMat ρ J (S' * S' * U')) := by
      rw [← havg_eq, hsNormSq_mul_unitary_right _ (ρ.mat g) (ρ.mat_mul_conjTranspose g),
        hsNormSq_mul_unitary_left (ρ.mat g)ᴴ _ (by simpa using ρ.mat_mul_conjTranspose g)]
    rw [hhs_eq]
    exact (cr4_bound ρ J D S' U' hS'h hU').trans_eq (by rw [htrS', hS'S'])
  have havg_S : ((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) •
      ∑ g : G, (ρ.mat g)ᴴ * (S * S) * ρ.mat g =
      (((S * S).trace) / (ρ.dim : ℂ)) • 1 :=
    schur_group_avg hirr (S * S)
  have hSS_im : (S * S).trace.im = 0 := by
    have h1 : (S * S).trace = (hsNormSq S : ℂ) := by
      nth_rw 1 [← hSh]; exact hsNormSq_eq_trace_conjTranspose_mul S
    rw [h1, Complex.ofReal_im]
  have havg_k : ∀ k : Fin D.len,
      (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, (D.proj k * ((ρ.mat g)ᴴ * (S * S) * ρ.mat g)).trace.re =
      ((S * S).trace.re / (ρ.dim : ℝ)) * ((D.mult k : ℝ) * ((D.irrep k).dim : ℝ)) := by
    intro k
    have hL : (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, (D.proj k * ((ρ.mat g)ᴴ * (S * S) * ρ.mat g)).trace.re =
        ((D.proj k * (((1 / (Fintype.card G : ℝ) : ℝ) : ℂ) •
          ∑ g : G, (ρ.mat g)ᴴ * (S * S) * ρ.mat g)).trace).re := by
      symm
      rw [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, smul_eq_mul,
        Matrix.trace_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        Complex.re_sum]
    rw [hL, havg_S, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul,
      D.proj_trace k]
    have hSS_eq : (S * S).trace = ((S * S).trace.re : ℂ) := Complex.ext rfl hSS_im
    rw [hSS_eq]
    have hreal : (((S * S).trace.re : ℂ) / (ρ.dim : ℂ)) * ((D.mult k : ℂ) * ((D.irrep k).dim : ℂ)) =
        ((((S * S).trace.re / (ρ.dim : ℝ)) * ((D.mult k : ℝ) * ((D.irrep k).dim : ℝ)) : ℝ) : ℂ) := by
      simp [Complex.ofReal_mul, Complex.ofReal_div]
    rw [hreal, Complex.ofReal_re, Complex.ofReal_re]
  calc (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, (ρ.dim : ℝ) *
          hsNormSq (conjAvgMat ρ (J.map (MulAut.conj g).toMonoidHom) (S * S * U_choice g))
      ≤ (1 / (Fintype.card G : ℝ)) *
        ∑ g : G, (ρ.dim : ℝ) * ((S * S).trace.re *
          ∑ k : Fin D.len,
            (D.proj k * ((ρ.mat g)ᴴ * (S * S) * ρ.mat g)).trace.re / ((D.irrep k).dim : ℝ)) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun g _ =>
          mul_le_mul_of_nonneg_left (hconj_bd g) (Nat.cast_nonneg _)) (by positivity)
    _ = (ρ.dim : ℝ) * (S * S).trace.re *
        ∑ k : Fin D.len,
          ((1 / (Fintype.card G : ℝ)) * ∑ g : G,
            (D.proj k * ((ρ.mat g)ᴴ * (S * S) * ρ.mat g)).trace.re) / ((D.irrep k).dim : ℝ) := by
        simp_rw [← mul_assoc ((ρ.dim : ℝ)), ← Finset.mul_sum, Finset.sum_comm (s := (Finset.univ : Finset G))]
        rw [mul_left_comm]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [← Finset.sum_div, mul_div_assoc']
    _ = (ρ.dim : ℝ) * (S * S).trace.re *
        ∑ k : Fin D.len,
          (((S * S).trace.re / (ρ.dim : ℝ)) * ((D.mult k : ℝ) * ((D.irrep k).dim : ℝ))) /
            ((D.irrep k).dim : ℝ) := by
        congr 1; refine Finset.sum_congr rfl fun k _ => by rw [havg_k k]
    _ = (∑ k : Fin D.len, (D.mult k : ℝ)) * ((S * S).trace.re) ^ 2 := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hdρ : (ρ.dim : ℝ) ≠ 0 := by exact_mod_cast ρ.dim_pos.ne'
        have hdη : ((D.irrep k).dim : ℝ) ≠ 0 := by exact_mod_cast (D.irrep k).dim_pos.ne'
        field_simp [hdρ, hdη]
    _ ≤ (∑ k : Fin D.len, (D.mult k : ℝ) ^ 2) * ((S * S).trace.re) ^ 2 := by
        refine mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun k _ => ?_) (sq_nonneg _)
        have h1 : (D.mult k : ℕ) ≤ (D.mult k) ^ 2 := by
          rw [sq]; exact Nat.le_mul_self _
        exact_mod_cast h1
    _ = (Module.finrank ℂ (EndRep (ρ.restrict J)) : ℝ) * ((S * S).trace.re) ^ 2 := by
        rw [hdim_end]; push_cast; rfl

end URep

end FerroBridge
