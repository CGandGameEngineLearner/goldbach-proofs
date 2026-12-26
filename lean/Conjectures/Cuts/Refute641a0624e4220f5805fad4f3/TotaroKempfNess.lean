import Mathlib
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroAux
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroSubspace
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroFilA
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroFil
import Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKN1

noncomputable section

namespace Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess

open scoped Matrix BigOperators
open Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroMatrix

section KempfNess
section MainKempfNess
variable {n m : Type 0} [Fintype n] [DecidableEq n] [Fintype m] [DecidableEq m]

/-- Semistable tensor product theorem (Totaro / Kempf-Ness):
if `(n → ℝ, F)` is semistable of slope `μ` and `(m → ℝ, G)` is semistable of slope `ν`,
then `(n × m → ℝ, F ⊗ G)` is semistable of slope `μ + ν`. -/
theorem semistable_tensor {r : ℕ} (F : Fin r → RFil n) (G : Fin r → RFil m)
    {μ ν : ℝ} (hF : FamSemistable F μ) (hG : FamSemistable G ν) :
    FamSemistable (fun i => (F i).tensor (G i)) (μ + ν) := by
  let N := Fintype.card n
  let M := Fintype.card m
  have htop : famDeg (fun i => (F i).tensor (G i)) ⊤ = (μ + ν) * (Fintype.card (n × m) : ℝ) := by
    unfold famDeg
    have hdeg_i : ∀ i : Fin r, ((F i).tensor (G i)).deg ⊤ = (F i).deg ⊤ * (M : ℝ) + (N : ℝ) * (G i).deg ⊤ := by
      intro i
      rw [RFil.deg_top, RFil.deg_top, RFil.deg_top]
      let eProd : Fin (Fintype.card (n × m)) ≃ Fin N × Fin M :=
        (finCongr (Fintype.card_prod n m)).trans finProdFinEquiv.symm
      let σ := Tuple.sort ((fun p : Fin N × Fin M => (F i).wt p.1 + (G i).wt p.2) ∘ eProd)
      let e : Fin (Fintype.card (n × m)) ≃ Fin N × Fin M := σ.trans eProd
      have hsum : (∑ k : Fin (Fintype.card (n × m)), ((F i).tensor (G i)).wt k) =
          ∑ p : Fin N × Fin M, ((F i).wt p.1 + (G i).wt p.2) :=
        Equiv.sum_comp e (fun p => (F i).wt p.1 + (G i).wt p.2)
      rw [hsum, Fintype.sum_prod_type]
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      rw [← Finset.mul_sum]; ring
    simp_rw [hdeg_i, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    change famDeg F ⊤ * (M : ℝ) + (N : ℝ) * famDeg G ⊤ = _
    rw [hF.1, hG.1, Fintype.card_prod, Nat.cast_mul]
    ring
  refine ⟨htop, fun U => ?_⟩
  by_cases hNM : 0 < Fintype.card (n × m)
  · have hN_pos : 0 < N := by
      rw [Fintype.card_prod] at hNM; exact Nat.pos_of_mul_pos_right hNM
    have hM_pos : 0 < M := by
      rw [Fintype.card_prod] at hNM; exact Nat.pos_of_mul_pos_left hNM
    -- Handle U = ⊥ or U = ⊤ trivially
    by_cases hU0 : Module.finrank ℝ U = 0
    · have hUbot : U = ⊥ := Submodule.finrank_eq_zero.mp hU0
      rw [hUbot]; simp [famDeg, RFil.deg_bot]
    by_cases hUtop : Module.finrank ℝ U = Fintype.card (n × m)
    · have hUeq : U = ⊤ := Submodule.eq_top_of_finrank_eq (by rw [Module.finrank_pi]; exact hUtop)
      rw [hUeq, htop, finrank_top, Module.finrank_pi]
    -- Proper nonzero subspace U: 0 < d < N * M
    let d := Module.finrank ℝ U
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hU0
    have hd_lt : d < Fintype.card (n × m) := by
      have hle := Submodule.finrank_le U
      rw [Module.finrank_pi] at hle
      exact lt_of_le_of_ne hle hUtop
    -- Show ∀ ε > 0, famDeg (F ⊗ G) U ≤ (μ + ν) * d + ε!
    suffices hε : ∀ ε > 0, famDeg (fun i => (F i).tensor (G i)) U ≤ (μ + ν) * (d : ℝ) + ε by
      by_contra hgt; push Not at hgt
      have := hε ((famDeg (fun i => (F i).tensor (G i)) U - (μ + ν) * (d : ℝ)) / 2) (by linarith)
      linarith
    intro ε hε
    let NM : ℝ := (Fintype.card (n × m) : ℝ)
    have hNM_pos : 0 < NM := Nat.cast_pos.mpr hNM
    let δ1 : ℝ := ε / (2 * Real.sqrt (M : ℝ) * Real.sqrt NM + 1)
    let δ2 : ℝ := ε / (2 * Real.sqrt (N : ℝ) * Real.sqrt NM + 1)
    obtain ⟨H1, hH1, hG1⟩ := exists_small_grad F hN_pos hF (δ := δ1) (by positivity)
    obtain ⟨H2, hH2, hG2⟩ := exists_small_grad G hM_pos hG (δ := δ2) (by positivity)
    let H := RFil.kronMat H1 H2
    have hH : H.PosDef := RFil.kronMat_posDef hH1 hH2
    -- Build traceless Hermitian Y := (d / NM) • 1 - orthProj hH U!
    let P := orthProj hH U
    let Y : Matrix (n × m) (n × m) ℝ := ((d : ℝ) / NM) • (1 : Matrix (n × m) (n × m) ℝ) - P
    have hY_herm : Y.IsHermitian := (isHermitian_smul_real_kn Matrix.isHermitian_one _).sub (orthProj_isHermitian hH U)
    have hY_tr : Y.trace = 0 := by
      dsimp [Y, P]
      rw [Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, orthProj_trace]
      field_simp [hNM_pos.ne']
      ring
    -- Bound frobNorm Y ≤ √(NM)
    have hY_frob : frobNorm Y ≤ Real.sqrt NM := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [frobNorm_sq, Real.sq_sqrt hNM_pos.le, frobSq_eq_trace_mul Y hY_herm]
      have hY2 : Y * Y = ((d : ℝ) / NM) ^ 2 • (1 : Matrix (n × m) (n × m) ℝ) +
          (1 - 2 * ((d : ℝ) / NM)) • P := by
        dsimp [Y, P]
        simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
            Matrix.one_mul, Matrix.mul_one, orthProj_mul_self hH U]
        ext i j; simp [sq]; ring
      rw [hY2, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, Matrix.trace_smul,
          orthProj_trace hH U, smul_eq_mul, smul_eq_mul]
      have hd_le_NM : (d : ℝ) ≤ NM := Nat.cast_le.mpr hd_lt.le
      have htr_eq : ((d : ℝ) / NM) ^ 2 * NM + (1 - 2 * ((d : ℝ) / NM)) * (d : ℝ) =
          (d : ℝ) * (1 - (d : ℝ) / NM) := by field_simp [hNM_pos.ne']; ring
      rw [htr_eq]
      have hfrac : 1 - (d : ℝ) / NM ≤ 1 := by
        have : 0 ≤ (d : ℝ) / NM := by positivity
        linarith
      nlinarith
    -- Compute gradient G_tot := famGrad (F ⊗ G) hH - (μ + ν) • 1 and bound frobNorm G_tot!
    let Gtot : Matrix (n × m) (n × m) ℝ :=
      famGrad (fun i => (F i).tensor (G i)) hH - (μ + ν) • (1 : Matrix (n × m) (n × m) ℝ)
    have hGtot_eq : Gtot = RFil.kronMat (famGrad F hH1 - μ • 1) 1 +
        RFil.kronMat 1 (famGrad G hH2 - ν • 1) := by
      dsimp [Gtot, famGrad]
      simp_rw [RFil.grad_tensor _ _ hH1 hH2]
      rw [Finset.sum_add_distrib]
      have h1 : (∑ i : Fin r, RFil.kronMat ((F i).grad hH1) (1 : Matrix m m ℝ)) =
          RFil.kronMat (∑ i : Fin r, (F i).grad hH1) 1 := by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        simp [RFil.kronMat, Matrix.sum_apply, Finset.sum_mul]
      have h2 : (∑ i : Fin r, RFil.kronMat (1 : Matrix n n ℝ) ((G i).grad hH2)) =
          RFil.kronMat 1 (∑ i : Fin r, (G i).grad hH2) := by
        ext ⟨i1, i2⟩ ⟨j1, j2⟩
        simp [RFil.kronMat, Matrix.sum_apply, Finset.mul_sum]
      rw [h1, h2]
      ext ⟨i1, i2⟩ ⟨j1, j2⟩
      simp [RFil.kronMat, Matrix.one_apply]
      by_cases h1e : i1 = j1 <;> by_cases h2e : i2 = j2 <;> simp [h1e, h2e] <;> ring
    have hGtot_herm : Gtot.IsHermitian := by
      rw [hGtot_eq]
      have h1h : (famGrad F hH1 - μ • (1 : Matrix n n ℝ)).IsHermitian := by
        have hs : ∀ (u : Finset (Fin r)), (∑ i ∈ u, (F i).grad hH1).IsHermitian := by
          intro u; classical
          induction u using Finset.induction_on with
          | empty => simp [Matrix.isHermitian_zero]
          | insert a u ha ih => rw [Finset.sum_insert ha]; exact ((F a).grad_isHermitian hH1).add ih
        exact (hs Finset.univ).sub (isHermitian_smul_real_kn Matrix.isHermitian_one μ)
      have h2h : (famGrad G hH2 - ν • (1 : Matrix m m ℝ)).IsHermitian := by
        have hs : ∀ (u : Finset (Fin r)), (∑ i ∈ u, (G i).grad hH2).IsHermitian := by
          intro u; classical
          induction u using Finset.induction_on with
          | empty => simp [Matrix.isHermitian_zero]
          | insert a u ha ih => rw [Finset.sum_insert ha]; exact ((G a).grad_isHermitian hH2).add ih
        exact (hs Finset.univ).sub (isHermitian_smul_real_kn Matrix.isHermitian_one ν)
      exact (RFil.kronMat_isHermitian h1h Matrix.isHermitian_one).add
        (RFil.kronMat_isHermitian Matrix.isHermitian_one h2h)
    have hfrob_k1 : ∀ A : Matrix n n ℝ, frobNorm (RFil.kronMat A (1 : Matrix m m ℝ)) = Real.sqrt (M : ℝ) * frobNorm A := by
      intro A
      unfold frobNorm frobSq
      rw [← Real.sqrt_mul (Nat.cast_nonneg M)]
      congr 1
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hinner : ∀ i1 j1 : n, ∑ i2 : m, ∑ j2 : m, (RFil.kronMat A (1 : Matrix m m ℝ) (i1, i2) (j1, j2)) ^ 2 =
          (M : ℝ) * (A i1 j1) ^ 2 := fun i1 j1 => by
        have : ∀ i2 : m, ∑ j2 : m, (A i1 j1 * (1 : Matrix m m ℝ) i2 j2) ^ 2 = (A i1 j1) ^ 2 := fun i2 => by
          rw [Finset.sum_eq_single i2]
          · simp
          · intro j2 _ hj2; simp [Matrix.one_apply_ne (Ne.symm hj2)]
          · intro h; exact (h (Finset.mem_univ i2)).elim
        simp only [RFil.kronMat, this, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
      have hswap : ∑ i1 : n, ∑ i2 : m, ∑ j1 : n, ∑ j2 : m,
          (RFil.kronMat A (1 : Matrix m m ℝ) (i1, i2) (j1, j2)) ^ 2 =
          ∑ i1 : n, ∑ j1 : n, ∑ i2 : m, ∑ j2 : m,
          (RFil.kronMat A (1 : Matrix m m ℝ) (i1, i2) (j1, j2)) ^ 2 := by
        refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
      rw [hswap]
      simp_rw [hinner, ← Finset.mul_sum]
    have hfrob_k2 : ∀ B : Matrix m m ℝ, frobNorm (RFil.kronMat (1 : Matrix n n ℝ) B) = Real.sqrt (N : ℝ) * frobNorm B := by
      intro B
      unfold frobNorm frobSq
      rw [← Real.sqrt_mul (Nat.cast_nonneg N)]
      congr 1
      rw [Fintype.sum_prod_type]
      simp_rw [Fintype.sum_prod_type]
      have hswap : ∑ i1 : n, ∑ i2 : m, ∑ j1 : n, ∑ j2 : m,
          (RFil.kronMat (1 : Matrix n n ℝ) B (i1, i2) (j1, j2)) ^ 2 =
          ∑ i1 : n, ∑ j1 : n, ∑ i2 : m, ∑ j2 : m,
          (RFil.kronMat (1 : Matrix n n ℝ) B (i1, i2) (j1, j2)) ^ 2 := by
        refine Finset.sum_congr rfl fun i1 _ => Finset.sum_comm
      rw [hswap]
      have hinner : ∀ i1 : n, ∑ j1 : n, ∑ i2 : m, ∑ j2 : m,
          (RFil.kronMat (1 : Matrix n n ℝ) B (i1, i2) (j1, j2)) ^ 2 =
          ∑ i2 : m, ∑ j2 : m, (B i2 j2) ^ 2 := fun i1 => by
        rw [Finset.sum_eq_single i1]
        · simp [RFil.kronMat]
        · intro j1 _ hj1; simp [RFil.kronMat, Matrix.one_apply_ne (Ne.symm hj1)]
        · intro h; exact (h (Finset.mem_univ i1)).elim
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; rfl
    have hGtot_frob : frobNorm Gtot * Real.sqrt NM ≤ ε := by
      have h1 : frobNorm Gtot ≤ Real.sqrt (M : ℝ) * δ1 + Real.sqrt (N : ℝ) * δ2 := by
        rw [hGtot_eq]
        calc frobNorm (RFil.kronMat (famGrad F hH1 - μ • 1) 1 + RFil.kronMat 1 (famGrad G hH2 - ν • 1))
            ≤ frobNorm (RFil.kronMat (famGrad F hH1 - μ • 1) 1) +
              frobNorm (RFil.kronMat 1 (famGrad G hH2 - ν • 1)) := frobNorm_add_le _ _
          _ = Real.sqrt (M : ℝ) * frobNorm (famGrad F hH1 - μ • 1) +
              Real.sqrt (N : ℝ) * frobNorm (famGrad G hH2 - ν • 1) := by rw [hfrob_k1, hfrob_k2]
          _ ≤ Real.sqrt (M : ℝ) * δ1 + Real.sqrt (N : ℝ) * δ2 := by
              exact add_le_add (mul_le_mul_of_nonneg_left hG1.le (Real.sqrt_nonneg _))
                (mul_le_mul_of_nonneg_left hG2.le (Real.sqrt_nonneg _))
      have hterm1 : Real.sqrt (M : ℝ) * δ1 * Real.sqrt NM ≤ ε / 2 := by
        dsimp [δ1]
        have hd1p : 0 < 2 * Real.sqrt (M : ℝ) * Real.sqrt NM + 1 := by positivity
        rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hd1p]
        nlinarith [Real.sqrt_nonneg (M : ℝ), Real.sqrt_nonneg NM]
      have hterm2 : Real.sqrt (N : ℝ) * δ2 * Real.sqrt NM ≤ ε / 2 := by
        dsimp [δ2]
        have hd2p : 0 < 2 * Real.sqrt (N : ℝ) * Real.sqrt NM + 1 := by positivity
        rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ hd2p]
        nlinarith [Real.sqrt_nonneg (N : ℝ), Real.sqrt_nonneg NM]
      calc frobNorm Gtot * Real.sqrt NM
          ≤ (Real.sqrt (M : ℝ) * δ1 + Real.sqrt (N : ℝ) * δ2) * Real.sqrt NM :=
            mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
        _ = Real.sqrt (M : ℝ) * δ1 * Real.sqrt NM + Real.sqrt (N : ℝ) * δ2 * Real.sqrt NM := by ring
        _ ≤ ε / 2 + ε / 2 := add_le_add hterm1 hterm2
        _ = ε := by ring
    -- Step 6: Convexity of g(t) := famPhi (F ⊗ G) (H^{1/2} symExp hY_herm t H^{1/2}):
    -- g'(0) ≤ lim_{t→∞} g(t) / t!
    let g : ℝ → ℝ := fun t => famPhi (fun i => (F i).tensor (G i))
      (posDefSqrt hH * symExp hY_herm t * posDefSqrt hH)
    have hg_conv : ConvexOn ℝ Set.univ g := by
      have hsum : ∀ (u : Finset (Fin r)),
          ConvexOn ℝ Set.univ (fun t => ∑ i ∈ u,
            ((F i).tensor (G i)).phi (posDefSqrt hH * symExp hY_herm t * posDefSqrt hH)) := by
        intro u; classical
        induction u using Finset.induction_on with
        | empty => simpa using convexOn_const (0 : ℝ) convex_univ
        | insert a u ha ih =>
          have hf : (fun t => ∑ i ∈ insert a u,
              ((F i).tensor (G i)).phi (posDefSqrt hH * symExp hY_herm t * posDefSqrt hH)) =
              (fun t => ((F a).tensor (G a)).phi (posDefSqrt hH * symExp hY_herm t * posDefSqrt hH)) +
              (fun t => ∑ i ∈ u, ((F i).tensor (G i)).phi (posDefSqrt hH * symExp hY_herm t * posDefSqrt hH)) := by
            funext t; exact Finset.sum_insert ha
          rw [hf]
          exact (((F a).tensor (G a)).convexOn_phi_symExp hH hY_herm).add ih
      exact hsum Finset.univ
    have hg_deriv : HasDerivAt g (Y * Gtot).trace 0 := by
      have hd := HasDerivAt.fun_sum (u := Finset.univ) fun i : Fin r => fun _ =>
        ((F i).tensor (G i)).hasDerivAt_phi_symExp hH hY_herm
      refine hd.congr_deriv ?_
      dsimp [Gtot, famGrad]
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
          smul_eq_mul, hY_tr, mul_zero, sub_zero, Matrix.mul_sum, Matrix.trace_sum]
    -- Slope inequality: ∀ t > 0, (Y * Gtot).trace ≤ (g t - g 0) / t
    have hderiv_le : ∀ t : ℝ, 0 < t → (Y * Gtot).trace ≤ (g t - g 0) / t := by
      intro t ht
      -- For 0 < s ≤ t, (g s - g 0) / s ≤ (g t - g 0) / t by convexity; let s → 0⁺!
      have hsec_le : ∀ s ∈ Set.Ioo (0 : ℝ) t, (g s - g 0) / s ≤ (g t - g 0) / t := by
        intro s ⟨hs0, hst⟩
        have hconv := hg_conv.2 (Set.mem_univ t) (Set.mem_univ (0 : ℝ))
          (div_nonneg hs0.le ht.le)
          (sub_nonneg.mpr ((div_le_one ht).mpr hst.le)) (by ring)
        simp only [smul_eq_mul, mul_zero, add_zero] at hconv
        rw [div_mul_cancel₀ s ht.ne'] at hconv
        rw [div_le_div_iff₀ hs0 ht]
        have hmul := mul_le_mul_of_nonneg_left hconv ht.le
        have h1 : t * (s / t * g t + (1 - s / t) * g 0) = s * g t + (t - s) * g 0 := by
          field_simp [ht.ne']
        linarith
      have hlim_s : Filter.Tendsto (fun s : ℝ => (g s - g 0) / s) (nhdsWithin 0 (Set.Ioi 0))
          (nhds (Y * Gtot).trace) := by
        have := hasDerivAt_iff_tendsto_slope.mp hg_deriv
        have hsub := this.mono_left (nhdsWithin_mono 0 (show Set.Ioi (0 : ℝ) ⊆ ({0} : Set ℝ)ᶜ from
          fun x (hx : 0 < x) => ne_of_gt hx))
        exact hsub.congr' (Filter.Eventually.of_forall fun s => by simp [slope_def_field])
      exact le_of_tendsto hlim_s (by
        filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (gt_mem_nhds ht)] with s hs1 hs2
        exact hsec_le s ⟨hs1, hs2⟩)
    -- Compute the recession limit of g(t) / t using exact eigenvalues of Y = (d/NM) I - P!
    let σ := eigSort hY_herm
    let ev := fun a : Fin (Fintype.card (n × m)) => hY_herm.eigenvalues (σ a)
    let E' : Fin (Fintype.card (n × m)) → Submodule ℝ ((n × m) → ℝ) :=
      fun a => (lowerEigenspace hY_herm (ev a)).map (posDefInvSqrt hH).mulVecLin
    -- Every eigenvalue of Y is either (d/NM) - 1 (with multiplicity d, eigenspace U') or (d/NM) (multiplicity NM - d)!
    have hev_vals : ∀ i : n × m, hY_herm.eigenvalues i = (d : ℝ) / NM - 1 ∨
        hY_herm.eigenvalues i = (d : ℝ) / NM := by
      intro i
      -- Notice (Y - (d/NM) I) * (Y - ((d/NM) - 1) I) = (-P) * (I - P) = P^2 - P = 0!
      let v : (n × m) → ℝ := fun r => hY_herm.eigenvectorUnitary.1 r i
      have hv_ne : v ≠ 0 := by
        intro h0
        have h1 := congrFun (congrFun (unitary_transpose_mul hY_herm.eigenvectorUnitary) i) i
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
        have hsum0 : ∑ r : n × m, hY_herm.eigenvectorUnitary.1 r i * hY_herm.eigenvectorUnitary.1 r i = 0 :=
          Finset.sum_eq_zero fun r _ => by
            have hr : hY_herm.eigenvectorUnitary.1 r i = 0 := congrFun h0 r
            rw [hr, mul_zero]
        linarith
      have hv_eig : Y.mulVec v = (hY_herm.eigenvalues i) • v := hermitian_mulVec_eigCol hY_herm i
      have hpoly : (Y - ((d : ℝ) / NM - 1) • (1 : Matrix (n × m) (n × m) ℝ)) *
          (Y - ((d : ℝ) / NM) • (1 : Matrix (n × m) (n × m) ℝ)) = 0 := by
        have h1 : Y - ((d : ℝ) / NM) • (1 : Matrix (n × m) (n × m) ℝ) = -P := by dsimp [Y]; abel
        have h2 : Y - ((d : ℝ) / NM - 1) • (1 : Matrix (n × m) (n × m) ℝ) = 1 - P := by
          dsimp [Y]; rw [sub_smul, one_smul]; abel
        rw [h1, h2, Matrix.mul_neg, Matrix.sub_mul, Matrix.one_mul, orthProj_mul_self hH U, sub_self, neg_zero]
      have hact : ((hY_herm.eigenvalues i - ((d : ℝ) / NM - 1)) * (hY_herm.eigenvalues i - (d : ℝ) / NM)) • v = 0 := by
        have h0 : ((Y - ((d : ℝ) / NM - 1) • (1 : Matrix _ _ ℝ)) *
            (Y - ((d : ℝ) / NM) • (1 : Matrix _ _ ℝ))).mulVec v = 0 := by
          rw [hpoly, Matrix.zero_mulVec]
        have h1 : (Y - ((d : ℝ) / NM) • (1 : Matrix _ _ ℝ)).mulVec v =
            (hY_herm.eigenvalues i - (d : ℝ) / NM) • v := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, ← sub_smul]
        have h2 : (Y - ((d : ℝ) / NM - 1) • (1 : Matrix _ _ ℝ)).mulVec v =
            (hY_herm.eigenvalues i - ((d : ℝ) / NM - 1)) • v := by
          rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, ← sub_smul]
        rw [← Matrix.mulVec_mulVec, h1, Matrix.mulVec_smul, h2, smul_smul, mul_comm] at h0
        exact h0
      rcases smul_eq_zero.mp hact with hmul0 | hv0
      · rcases mul_eq_zero.mp hmul0 with h1 | h2
        · exact Or.inl (sub_eq_zero.mp h1)
        · exact Or.inr (sub_eq_zero.mp h2)
      · exact (hv_ne hv0).elim
    -- Count how many eigenvalues equal (d/NM) - 1: since trace = 0, MUST be exactly d!
    let sLow := Finset.univ.filter (fun i : n × m => hY_herm.eigenvalues i = (d : ℝ) / NM - 1)
    have hsLow_card : sLow.card = d := by
      have htr_sum : ∑ i : n × m, hY_herm.eigenvalues i = 0 := by
        have h1 : Y.trace = ∑ i : n × m, hY_herm.eigenvalues i := by
          conv_lhs => rw [spectral_eq_conj_diag hY_herm]
          rw [Matrix.trace_mul_cycle, Matrix.conjTranspose_eq_transpose_of_trivial, unitary_transpose_mul,
              Matrix.one_mul, Matrix.trace_diagonal]
        linarith [hY_tr]
      have hsplit : ∑ i : n × m, hY_herm.eigenvalues i =
          (sLow.card : ℝ) * ((d : ℝ) / NM - 1) + (NM - (sLow.card : ℝ)) * ((d : ℝ) / NM) := by
        have hpart : ∑ i : n × m, hY_herm.eigenvalues i =
            (∑ i ∈ sLow, hY_herm.eigenvalues i) + (∑ i ∈ sLowᶜ, hY_herm.eigenvalues i) :=
          (Finset.sum_add_sum_compl sLow _).symm
        rw [hpart]
        have h1 : ∑ i ∈ sLow, hY_herm.eigenvalues i = (sLow.card : ℝ) * ((d : ℝ) / NM - 1) := by
          rw [Finset.sum_congr rfl fun i hi => (Finset.mem_filter.mp hi).2, Finset.sum_const, nsmul_eq_mul]
        have h2 : ∑ i ∈ sLowᶜ, hY_herm.eigenvalues i = (NM - (sLow.card : ℝ)) * ((d : ℝ) / NM) := by
          have hc : ∀ i ∈ sLowᶜ, hY_herm.eigenvalues i = (d : ℝ) / NM := fun i hi => by
            have hnot : hY_herm.eigenvalues i ≠ (d : ℝ) / NM - 1 := by
              intro h; exact Finset.mem_compl.mp hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
            exact (hev_vals i).resolve_left hnot
          rw [Finset.sum_congr rfl hc, Finset.sum_const, nsmul_eq_mul]
          congr 1
          have hcc : sLow.card + sLowᶜ.card = Fintype.card (n × m) := Finset.card_add_card_compl sLow
          have hccR : (sLow.card : ℝ) + (sLowᶜ.card : ℝ) = NM := by dsimp [NM]; exact_mod_cast hcc
          linarith
        rw [h1, h2]
      have hsc : (sLow.card : ℝ) = (d : ℝ) := by
        have : (sLow.card : ℝ) * ((d : ℝ) / NM - 1) + (NM - (sLow.card : ℝ)) * ((d : ℝ) / NM) =
            (d : ℝ) - (sLow.card : ℝ) := by field_simp [hNM_pos.ne']; ring
        linarith
      exact_mod_cast hsc
    -- Therefore ev a = (d/NM) - 1 for a.1 < d, and ev a = d/NM for a.1 ≥ d!
    have hev_eq : ∀ a : Fin (Fintype.card (n × m)),
        ev a = if a.1 < d then (d : ℝ) / NM - 1 else (d : ℝ) / NM := by
      have hcard_sort : (Finset.univ.filter (fun a : Fin (Fintype.card (n × m)) =>
          ev a = (d : ℝ) / NM - 1)).card = d := by
        refine (Finset.card_bij (fun a _ => σ a)
          (fun a ha => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩)
          (fun a1 _ a2 _ h => σ.injective h)
          (fun i hi => ⟨σ.symm i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [ev] using (Finset.mem_filter.mp hi).2⟩, by simp⟩)).trans hsLow_card
      have hmono := monotone_eigSort hY_herm
      -- Since ev is monotone with values in {d/NM - 1, d/NM} and exactly d entries equal d/NM - 1,
      -- those entries MUST be a.1 < d!
      have hlow_iff : ∀ a : Fin (Fintype.card (n × m)), ev a = (d : ℝ) / NM - 1 ↔ a.1 < d := by
        -- Prove {a | ev a = d/NM - 1} = {a | a.1 < d}
        have hset_eq : Finset.univ.filter (fun a : Fin (Fintype.card (n × m)) =>
            ev a = (d : ℝ) / NM - 1) =
            Finset.univ.filter (fun a : Fin (Fintype.card (n × m)) => a.1 < d) := by
          -- First show if a is in LHS then all b ≤ a are in LHS -> LHS = {a | a.1 < k} for some k, and card forces k = d!
          have hdown : ∀ a b : Fin (Fintype.card (n × m)), b ≤ a →
              ev a = (d : ℝ) / NM - 1 → ev b = (d : ℝ) / NM - 1 := by
            intro a b hba ha
            have hle : ev b ≤ (d : ℝ) / NM - 1 := (hmono hba).trans_eq ha
            rcases hev_vals (σ b) with hb | hb
            · exact hb
            · linarith
          by_contra hne_set
          -- If any a with a.1 ≥ d is in LHS, then all b with b.1 ≤ d (at least d+1 elements) are in LHS!
          by_cases hex : ∃ a : Fin (Fintype.card (n × m)), d ≤ a.1 ∧ ev a = (d : ℝ) / NM - 1
          · obtain ⟨a, ha_ge, ha_eq⟩ := hex
            have hsub : Finset.univ.filter (fun b : Fin (Fintype.card (n × m)) => b.1 ≤ d) ⊆
                Finset.univ.filter (fun b : Fin (Fintype.card (n × m)) => ev b = (d : ℝ) / NM - 1) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              exact hdown a b (Fin.le_def.mpr (hb.trans ha_ge)) ha_eq
            have hcard_le := Finset.card_le_card hsub
            rw [hcard_sort] at hcard_le
            have hcard_ge : d + 1 ≤ (Finset.univ.filter (fun b : Fin (Fintype.card (n × m)) => b.1 ≤ d)).card := by
              have hbij : (Finset.univ.filter (fun b : Fin (Fintype.card (n × m)) => b.1 ≤ d)).card = d + 1 := by
                refine Finset.card_bij
                  (fun (b : Fin (Fintype.card (n × m))) hb => (⟨b.1, Nat.lt_succ_of_le (Finset.mem_filter.mp hb).2⟩ : Fin (d + 1)))
                  (fun _ _ => Finset.mem_univ _)
                  (fun b1 _ b2 _ h => Fin.ext (congrArg (Fin.val (n := d + 1)) h))
                  (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp only; omega⟩, by ext; rfl⟩)
                  |>.trans (Fintype.card_fin (d + 1))
              omega
            omega
          · push Not at hex
            have hsub : Finset.univ.filter (fun b : Fin (Fintype.card (n × m)) => ev b = (d : ℝ) / NM - 1) ⊆
                Finset.univ.filter (fun b : Fin (Fintype.card (n × m)) => b.1 < d) := by
              intro b hb
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
              by_contra hge; push Not at hge; exact hex b hge hb
            have hcard_lt : (Finset.univ.filter (fun b : Fin (Fintype.card (n × m)) => b.1 < d)).card = d := by
              refine (Finset.card_bij
                (fun (b : Fin (Fintype.card (n × m))) hb => (⟨b.1, (Finset.mem_filter.mp hb).2⟩ : Fin d))
                (fun _ _ => Finset.mem_univ _)
                (fun b1 _ b2 _ h => Fin.ext (congrArg (Fin.val (n := d)) h))
                (fun k _ => ⟨⟨k.1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, k.2⟩, by ext; rfl⟩)).trans
                (Fintype.card_fin d)
            exact hne_set (Finset.eq_of_subset_of_card_le hsub (by omega))
        intro a
        have := Finset.ext_iff.mp hset_eq a
        simpa using this
      intro a
      by_cases ha : a.1 < d
      · rw [if_pos ha]; exact (hlow_iff a).mpr ha
      · rw [if_neg ha]
        exact (hev_vals (σ a)).resolve_left (mt (hlow_iff a).mp ha)
    -- And the lower eigenspace at a = ⟨d - 1, _⟩ is literally H^{1/2}(U), so E' ⟨d-1, _⟩ = U!
    have hE'_d : E' ⟨d - 1, by omega⟩ = U := by
      have hlow_eq : lowerEigenspace hY_herm (ev ⟨d - 1, by omega⟩) = U.map (posDefSqrt hH).mulVecLin := by
        have hev_dm1 : ev ⟨d - 1, by omega⟩ = (d : ℝ) / NM - 1 := by
          rw [hev_eq]; simp [hd_pos]
        rw [hev_dm1]
        have hle : lowerEigenspace hY_herm ((d : ℝ) / NM - 1) ≤ U.map (posDefSqrt hH).mulVecLin := by
          unfold lowerEigenspace
          rw [Submodule.span_le]
          rintro _ ⟨i, hi, rfl⟩
          -- Since hY_herm.eigenvalues i ≤ d/NM - 1, it equals d/NM - 1, so P v = v, so v ∈ range(orthMat U') = U'!
          have heq_ev : hY_herm.eigenvalues i = (d : ℝ) / NM - 1 := by
            rcases hev_vals i with h | h
            · exact h
            · linarith
          let v : (n × m) → ℝ := fun r => hY_herm.eigenvectorUnitary.1 r i
          have hv_eig : Y.mulVec v = ((d : ℝ) / NM - 1) • v := by
            rw [← heq_ev]; exact hermitian_mulVec_eigCol hY_herm i
          have hPv : P.mulVec v = v := by
            have hsub : ((d : ℝ) / NM) • v - P.mulVec v = ((d : ℝ) / NM - 1) • v := by
              simpa [Y, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec] using hv_eig
            rw [sub_smul, one_smul] at hsub
            have : P.mulVec v = v := by
              funext r; have := congrFun hsub r; simp at this; linarith
            exact this
          change v ∈ U.map (posDefSqrt hH).mulVecLin
          rw [← hPv, ← orthMat_range (U.map (posDefSqrt hH).mulVecLin)]
          exact ⟨(orthMat _ )ᵀ.mulVec v, by simp [P, orthProj, Matrix.mulVec_mulVec]⟩
        -- Finrank equality: both have finrank d!
        have hfin_L : Module.finrank ℝ (lowerEigenspace hY_herm ((d : ℝ) / NM - 1)) = d := by
          unfold lowerEigenspace
          have hset : {v : (n × m) → ℝ | ∃ i : n × m, hY_herm.eigenvalues i ≤ (d : ℝ) / NM - 1 ∧
              v = fun r => hY_herm.eigenvectorUnitary.1 r i} =
              Set.range (fun i : sLow => fun r => hY_herm.eigenvectorUnitary.1 r i.1) := by
            ext v; simp only [Set.mem_setOf_eq, Set.mem_range]
            constructor
            · rintro ⟨i, hi, hv⟩
              have heqi : hY_herm.eigenvalues i = (d : ℝ) / NM - 1 := by
                rcases hev_vals i with h | h
                · exact h
                · linarith
              exact ⟨⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, heqi⟩⟩, hv.symm⟩
            · rintro ⟨⟨i, hi⟩, hv⟩
              exact ⟨i, (Finset.mem_filter.mp hi).2.le, hv.symm⟩
          have hli : LinearIndependent ℝ (fun i : sLow => fun r => hY_herm.eigenvectorUnitary.1 r i.1) := by
            rw [Fintype.linearIndependent_iff]
            intro c hc
            intro ⟨i, hi⟩
            have hdot := congrArg (dotProduct (fun r => hY_herm.eigenvectorUnitary.1 r i)) hc
            rw [dotProduct_zero, dotProduct_sum] at hdot
            have hsum_eq : ∑ j : sLow, dotProduct (fun r => hY_herm.eigenvectorUnitary.1 r i)
                (c j • fun r => hY_herm.eigenvectorUnitary.1 r j.1) = c ⟨i, hi⟩ := by
              rw [Finset.sum_eq_single ⟨i, hi⟩]
              · rw [dotProduct_smul, smul_eq_mul]
                have := congrFun (congrFun (unitary_transpose_mul hY_herm.eigenvectorUnitary) i) i
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at this
                have hd1 : dotProduct (fun r => hY_herm.eigenvectorUnitary.1 r i)
                    (fun r => hY_herm.eigenvectorUnitary.1 r i) = 1 := this
                rw [hd1, mul_one]
              · intro j _ hj
                rw [dotProduct_smul, smul_eq_mul]
                have hne : i ≠ j.1 := fun h => hj (Subtype.ext h.symm)
                have := congrFun (congrFun (unitary_transpose_mul hY_herm.eigenvectorUnitary) i) j.1
                simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_ne hne] at this
                have hd0 : dotProduct (fun r => hY_herm.eigenvectorUnitary.1 r i)
                    (fun r => hY_herm.eigenvectorUnitary.1 r j.1) = 0 := this
                rw [hd0, mul_zero]
              · intro h; exact (h (Finset.mem_univ _)).elim
            linarith
          rw [hset, finrank_span_eq_card hli, Fintype.card_coe, hsLow_card]
        have hfin_R : Module.finrank ℝ (U.map (posDefSqrt hH).mulVecLin) = d := by
          have hinj : Function.Injective (posDefSqrt hH).mulVecLin := by
            intro x y hxy; have := congrArg (posDefInvSqrt hH).mulVec hxy
            simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using this
          exact (Submodule.equivMapOfInjective (posDefSqrt hH).mulVecLin hinj U).finrank_eq.symm
        exact Submodule.eq_of_le_of_finrank_eq hle (by rw [hfin_L, hfin_R])
      dsimp [E']
      rw [hlow_eq]
      ext v
      simp only [Submodule.mem_map, Matrix.mulVecLin_apply]
      constructor
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩
        simpa [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt] using hu
      · intro hv
        exact ⟨(posDefSqrt hH).mulVec v, ⟨v, hv, rfl⟩, by simp [Matrix.mulVec_mulVec, posDefInvSqrt_mul_sqrt]⟩
    -- Now compute lim_{t→∞} g(t) / t = (μ + ν) * d - famDeg (F ⊗ G) U!
    have hg_lim : Filter.Tendsto (fun t => g t / t) Filter.atTop
        (nhds ((μ + ν) * (d : ℝ) - famDeg (fun i => (F i).tensor (G i)) U)) := by
      have hfun : (fun t => g t / t) =
          fun t => ∑ i : Fin r, ((F i).tensor (G i)).phi (posDefSqrt hH * symExp hY_herm t * posDefSqrt hH) / t := by
        funext t; dsimp [g, famPhi]; rw [Finset.sum_div]
      rw [hfun]
      have hsum := tendsto_finset_sum_kn Finset.univ
        (fun i : Fin r => fun t => ((F i).tensor (G i)).phi (posDefSqrt hH * symExp hY_herm t * posDefSqrt hH) / t)
        (fun i : Fin r => if hne : 0 < Fintype.card (n × m) then
          ev ⟨Fintype.card (n × m) - 1, Nat.sub_lt hne zero_lt_one⟩ * ((F i).tensor (G i)).deg ⊤ -
            ∑ a : Fin (Fintype.card (n × m) - 1),
              (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) *
                ((F i).tensor (G i)).deg (E' ⟨a.1, by omega⟩)
          else 0)
        (fun i _ => ((F i).tensor (G i)).tendsto_phi_div hH hY_herm)
      convert hsum using 2
      simp only [dif_pos hNM, Finset.sum_sub_distrib, ← Finset.mul_sum]
      have htop_ev : ev ⟨Fintype.card (n × m) - 1, Nat.sub_lt hNM zero_lt_one⟩ = (d : ℝ) / NM := by
        rw [hev_eq]; exact if_neg (by dsimp only; omega)
      rw [htop_ev]
      change (μ + ν) * (d : ℝ) - famDeg (fun i => (F i).tensor (G i)) U =
        (d : ℝ) / NM * famDeg (fun i => (F i).tensor (G i)) ⊤ -
        ∑ i : Fin r, ∑ a : Fin (Fintype.card (n × m) - 1),
          (ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩) * ((F i).tensor (G i)).deg (E' ⟨a.1, by omega⟩)
      rw [htop, Finset.sum_comm]
      have hterm1 : (d : ℝ) / NM * ((μ + ν) * NM) = (μ + ν) * (d : ℝ) := by
        field_simp [hNM_pos.ne']
      rw [hterm1]
      congr 1
      rw [Finset.sum_eq_single (⟨d - 1, by omega⟩ : Fin (Fintype.card (n × m) - 1))]
      · have hdiff1 : ev ⟨(d - 1) + 1, by omega⟩ - ev ⟨d - 1, by omega⟩ = 1 := by
          rw [hev_eq, hev_eq, if_neg (by dsimp only; omega), if_pos (by dsimp only; omega)]; ring
        have hsum_eq : ∑ i : Fin r, (ev ⟨(d - 1) + 1, by omega⟩ - ev ⟨d - 1, by omega⟩) *
            ((F i).tensor (G i)).deg (E' ⟨d - 1, by omega⟩) =
            famDeg (fun i => (F i).tensor (G i)) U := by
          rw [hdiff1, hE'_d]
          simp [famDeg]
        exact hsum_eq.symm
      · intro a _ ha
        have hne_d : a.1 ≠ d - 1 := fun h => ha (Fin.ext h)
        have hdiff0 : ev ⟨a.1 + 1, by omega⟩ - ev ⟨a.1, by omega⟩ = 0 := by
          rw [hev_eq, hev_eq]
          by_cases hlt : a.1 < d - 1
          · rw [if_pos (by dsimp only; omega), if_pos (by dsimp only; omega), sub_self]
          · rw [if_neg (by dsimp only; omega), if_neg (by dsimp only; omega), sub_self]
        simp [hdiff0]
      · intro h; exact (h (Finset.mem_univ _)).elim
    -- Combine: (Y * Gtot).trace ≤ lim_{t→∞} (g t - g 0)/t = lim_{t→∞} g t / t = (μ+ν)*d - famDeg U!
    have hg_sub_lim : Filter.Tendsto (fun t => (g t - g 0) / t) Filter.atTop
        (nhds ((μ + ν) * (d : ℝ) - famDeg (fun i => (F i).tensor (G i)) U)) := by
      have h1 := hg_lim.sub (tendsto_const_nhds (x := g 0) |>.div_atTop Filter.tendsto_id)
      rw [sub_zero] at h1
      exact h1.congr (fun t => by dsimp only [id]; ring)
    have hle_lim : (Y * Gtot).trace ≤ (μ + ν) * (d : ℝ) - famDeg (fun i => (F i).tensor (G i)) U :=
      ge_of_tendsto hg_sub_lim (Filter.Eventually.mono (Filter.eventually_gt_atTop (0 : ℝ)) fun t ht =>
        hderiv_le t ht)
    have htr_bound : -ε ≤ (Y * Gtot).trace := by
      have hcs := trace_mul_le_frobNorm Y Gtot hY_herm hGtot_herm
      have hprod : frobNorm Y * frobNorm Gtot ≤ ε := by
        calc frobNorm Y * frobNorm Gtot
            ≤ Real.sqrt NM * frobNorm Gtot := mul_le_mul_of_nonneg_right hY_frob (frobNorm_nonneg _)
          _ = frobNorm Gtot * Real.sqrt NM := mul_comm _ _
          _ ≤ ε := hGtot_frob
      linarith [(abs_le.mp (hcs.trans hprod)).1]
    linarith
  · have h0 : Fintype.card (n × m) = 0 := Nat.eq_zero_of_not_pos hNM
    haveI : IsEmpty (n × m) := Fintype.card_eq_zero_iff.mp h0
    have hUbot : U = ⊥ := Subsingleton.elim U ⊥
    rw [hUbot]; simp [famDeg, RFil.deg_bot]

end MainKempfNess

end KempfNess

end Conjectures.Cuts.Refute641a0624e4220f5805fad4f3.TotaroKempfNess
