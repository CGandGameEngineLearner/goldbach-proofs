import Mathlib
import Conjectures.QuantumProblems.BmvWordLower.Defs
import Conjectures.QuantumProblems.BmvWordLower.PinchingCore
import Conjectures.QuantumProblems.BmvWordLower.PinchingContour
import Conjectures.QuantumProblems.BmvWordLower.PinchingLimits

/-!
Construction of the planar pinching measure `PinchingData` for Hermitian matrices
(Dinh--Le--Vuong, arXiv:2610.31851; Saturnboots 2026 Appendix A).
-/

open scoped ComplexOrder Matrix BigOperators Classical
open MeasureTheory Filter Topology Polynomial Complex

noncomputable section
namespace Conjectures.QuantumProblems.BmvWordLower
namespace PinchingInternal

/-! ### Section 4: Support, Marginal, Integrability, Shear Invariance, and Pinching Formula -/

/-- The pinching density vanishes outside `[a_min, a_max] × [b_min, b_max]`. -/
lemma diagDensity_support {d : ℕ} (a_vec : Fin d → ℝ)
    {B : Mat d} (hB : B.IsHermitian) {a_min a_max b_min b_max : ℝ}
    (ha_bd : ∀ i : Fin d, a_min ≤ a_vec i ∧ a_vec i ≤ a_max)
    (hb_bd : ∀ j : Fin d, b_min ≤ hB.eigenvalues j ∧ hB.eigenvalues j ≤ b_max)
    (a b : ℝ) (hnot : (a, b) ∉ Set.Icc a_min a_max ×ˢ Set.Icc b_min b_max) :
    diagDensity a_vec B a b = 0 := by
  unfold diagDensity
  by_cases ha_ne : ∀ i : Fin d, a ≠ a_vec i
  · rw [ite_eq_left ha_ne]
    set S : Mat d := B - (b : ℂ) • (1 : Mat d)
    set M : Mat d := resProd a_vec S (a : ℂ)
    have hreal : ∀ w ∈ M.charpoly.roots, w.im = 0 := by
      intro w hw
      have hev : M.charpoly.eval w = 0 := Polynomial.isRoot_of_mem_roots hw
      rw [Matrix.eval_charpoly] at hev
      obtain ⟨u, hu_ne, hu_eq⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hev
      have heig : M *ᵥ u = w • u := by
        have hsub : w • u - M *ᵥ u = 0 := by simpa [Matrix.sub_mulVec] using hu_eq
        exact (sub_eq_zero.mp hsub).symm
      let D : Mat d := Matrix.diagonal (fun i => (((a - a_vec i)⁻¹ : ℝ) : ℂ))
      have hM_eq : M = S * D := by
        ext i j; simp [M, resProd, D, Matrix.mul_diagonal]
      let v : Fin d → ℂ := D *ᵥ u
      have hv_ne : v ≠ 0 := by
        intro h0
        apply hu_ne
        ext i
        have hi := congrFun h0 i
        simp only [v, D, Matrix.mulVec_diagonal, Pi.zero_apply] at hi
        have hne_c : (((a - a_vec i)⁻¹ : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (inv_ne_zero (sub_ne_zero.mpr (ha_ne i)))
        exact (mul_eq_zero.mp hi).resolve_left hne_c
      have hSv : S *ᵥ v = w • u := by
        calc S *ᵥ v = (S * D) *ᵥ u := Matrix.mulVec_mulVec u S D
          _ = M *ᵥ u := by rw [← hM_eq]
          _ = w • u := heig
      -- Compute `star v ⬝ᵥ S *ᵥ v` in the eigenbasis of `B`.
      set U := hB.eigenvectorUnitary
      set y : Fin d → ℂ := star U.val *ᵥ v
      have hy_ne : y ≠ 0 := by
        intro h0
        apply hv_ne
        have hUU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
        calc v = (U.val * star U.val) *ᵥ v := by
                rw [hUU, Matrix.one_mulVec]
          _ = U.val *ᵥ y := (Matrix.mulVec_mulVec _ _ _).symm
          _ = 0 := by rw [h0, Matrix.mulVec_zero]
      have hS_spec : S = U.val * Matrix.diagonal (fun j => ((hB.eigenvalues j - b : ℝ) : ℂ)) * star U.val := by
        have hB_spec : B = U.val * Matrix.diagonal (fun j => (hB.eigenvalues j : ℂ)) * star U.val := by
          simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hB.spectral_theorem
        have h1 : (b : ℂ) • (1 : Mat d) = U.val * Matrix.diagonal (fun _ : Fin d => (b : ℂ)) * star U.val := by
          have hd : Matrix.diagonal (fun _ : Fin d => (b : ℂ)) = (b : ℂ) • (1 : Mat d) := by
            ext i j; simp [Matrix.diagonal_apply, Matrix.one_apply]
          have hUU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
          rw [hd, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hUU]
        change B - (b : ℂ) • (1 : Mat d) = _
        conv_lhs => rw [hB_spec, h1]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub]
        congr 2; ext i j; by_cases hij : i = j <;> simp [hij]
      set Q : ℝ := ∑ j : Fin d, (hB.eigenvalues j - b) * ‖y j‖ ^ 2
      set R : ℝ := ∑ i : Fin d, (a - a_vec i)⁻¹ * ‖u i‖ ^ 2
      have hLHS : star v ⬝ᵥ S *ᵥ v = (Q : ℂ) := by
        rw [hS_spec, dot_mul_diag_mul_star]
        simp only [Q, y, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
          Complex.ofReal_sum, Complex.ofReal_mul]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hc : starRingEnd ℂ ((star U.val *ᵥ v) j) * (((hB.eigenvalues j - b : ℝ) : ℂ) * (star U.val *ᵥ v) j) =
            ((hB.eigenvalues j - b : ℝ) : ℂ) * ((star U.val *ᵥ v) j * starRingEnd ℂ ((star U.val *ᵥ v) j)) := by ring
        rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hRHS : star v ⬝ᵥ S *ᵥ v = w * (R : ℂ) := by
        rw [hSv]
        simp only [R, v, D, dotProduct, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul,
          Pi.star_apply, RCLike.star_def, Complex.ofReal_sum, Complex.ofReal_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_mul, Complex.conj_ofReal]
        have hc : (((a - a_vec i)⁻¹ : ℝ) : ℂ) * starRingEnd ℂ (u i) * (w * u i) =
            w * ((((a - a_vec i)⁻¹ : ℝ) : ℂ) * (u i * starRingEnd ℂ (u i))) := by ring
        rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hQR : (Q : ℂ) = w * (R : ℂ) := hLHS.symm.trans hRHS
      have him_eq : w.im * R = 0 := by
        have h := congrArg Complex.im hQR
        simpa [Complex.mul_im] using h.symm
      have hR_ne_of_a : a < a_min ∨ a_max < a → R ≠ 0 := by
        rintro (hlt | hgt)
        · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u i₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hu_ne (funext hall)
          have hneg : R < 0 := by
            have h := Finset.sum_lt_sum
              (s := Finset.univ)
              (f := fun i : Fin d => (a - a_vec i)⁻¹ * ‖u i‖ ^ 2)
              (g := fun _ : Fin d => (0 : ℝ))
              (fun i _ => mul_nonpos_of_nonpos_of_nonneg
                (inv_nonpos.mpr (by linarith [(ha_bd i).1])) (sq_nonneg _))
              ⟨i₀, Finset.mem_univ i₀, mul_neg_of_neg_of_pos
                (inv_lt_zero.mpr (by linarith [(ha_bd i₀).1])) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))⟩
            simpa [R] using h
          exact ne_of_lt hneg
        · obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, u i₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hu_ne (funext hall)
          have hpos : 0 < R := by
            refine Finset.sum_pos' (fun i _ => ?_) ⟨i₀, Finset.mem_univ i₀, ?_⟩
            · exact mul_nonneg (inv_nonneg.mpr (by linarith [(ha_bd i).2])) (sq_nonneg _)
            · exact mul_pos (inv_pos.mpr (by linarith [(ha_bd i₀).2])) (sq_pos_of_pos (norm_pos_iff.mpr hi₀))
          exact ne_of_gt hpos
      have hQ_ne_of_b : b < b_min ∨ b_max < b → Q ≠ 0 := by
        rintro (hlt | hgt)
        · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, y j₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hy_ne (funext hall)
          have hpos : 0 < Q := by
            refine Finset.sum_pos' (fun j _ => ?_) ⟨j₀, Finset.mem_univ j₀, ?_⟩
            · exact mul_nonneg (by linarith [(hb_bd j).1]) (sq_nonneg _)
            · exact mul_pos (by linarith [(hb_bd j₀).1]) (sq_pos_of_pos (norm_pos_iff.mpr hj₀))
          exact ne_of_gt hpos
        · obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin d, y j₀ ≠ 0 := by
            by_contra hall; push Not at hall; exact hy_ne (funext hall)
          have hneg : Q < 0 := by
            have h := Finset.sum_lt_sum
              (s := Finset.univ)
              (f := fun j : Fin d => (hB.eigenvalues j - b) * ‖y j‖ ^ 2)
              (g := fun _ : Fin d => (0 : ℝ))
              (fun j _ => mul_nonpos_of_nonpos_of_nonneg (by linarith [(hb_bd j).2]) (sq_nonneg _))
              ⟨j₀, Finset.mem_univ j₀, mul_neg_of_neg_of_pos
                (by linarith [(hb_bd j₀).2]) (sq_pos_of_pos (norm_pos_iff.mpr hj₀))⟩
            simpa [Q] using h
          exact ne_of_lt hneg
      have hR_ne : R ≠ 0 := by
        simp only [Set.mem_prod, Set.mem_Icc, not_and_or, not_le] at hnot
        rcases hnot with (hlt | hgt) | (hlt | hgt)
        · exact hR_ne_of_a (Or.inl hlt)
        · exact hR_ne_of_a (Or.inr hgt)
        · intro hR0
          have hQ0 : Q = 0 := by
            rw [hR0, Complex.ofReal_zero, mul_zero] at hQR
            exact Complex.ofReal_eq_zero.mp hQR
          exact hQ_ne_of_b (Or.inl hlt) hQ0
        · intro hR0
          have hQ0 : Q = 0 := by
            rw [hR0, Complex.ofReal_zero, mul_zero] at hQR
            exact Complex.ofReal_eq_zero.mp hQR
          exact hQ_ne_of_b (Or.inr hgt) hQ0
      exact (mul_eq_zero.mp him_eq).resolve_right hR_ne
    have hsum0 : (M.charpoly.roots.map fun w => |w.im|).sum = 0 := by
      have hmap : M.charpoly.roots.map (fun w => |w.im|) = M.charpoly.roots.map (fun _ => (0 : ℝ)) :=
        Multiset.map_congr rfl fun w hw => by rw [hreal w hw, abs_zero]
      rw [hmap, Multiset.map_const', Multiset.sum_replicate, nsmul_zero]
    rw [hsum0, mul_zero]
  · rw [ite_eq_right ha_ne]

/-- Marginal identity (in `a` for each `b`) and 2D integrability of `diagDensity`. -/
lemma diagDensity_marginal_and_integrable {d : ℕ} (a_vec d_vec : Fin d → ℝ)
    {B : Mat d} (hB : B.IsHermitian)
    (hB_pinch : ∀ i j : Fin d, a_vec i = a_vec j → B i j = if i = j then (d_vec i : ℂ) else 0)
    {a_min a_max b_min b_max : ℝ}
    (ha_bd : ∀ i : Fin d, a_min ≤ a_vec i ∧ a_vec i ≤ a_max)
    (hb_bd : ∀ j : Fin d, b_min ≤ hB.eigenvalues j ∧ hB.eigenvalues j ≤ b_max) :
    (∀ b : ℝ,
      Integrable (fun a : ℝ => diagDensity a_vec B a b) volume ∧
      (∫ a : ℝ, diagDensity a_vec B a b) =
        (∑ j : Fin d, max (hB.eigenvalues j - b) 0) - (∑ i : Fin d, max (d_vec i - b) 0)) ∧
    Integrable (fun p : ℝ × ℝ => diagDensity a_vec B p.1 p.2) volume := by
  have hmarg : ∀ b : ℝ,
      Integrable (fun a : ℝ => diagDensity a_vec B a b) volume ∧
      (∫ a : ℝ, diagDensity a_vec B a b) =
        (∑ j : Fin d, max (hB.eigenvalues j - b) 0) - (∑ i : Fin d, max (d_vec i - b) 0) := by
    intro b
    set S : Mat d := B - (b : ℂ) • (1 : Mat d)
    have hS : S.IsHermitian := by
      change Sᴴ = S
      simp only [S, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
        hB.eq, RCLike.star_def, Complex.conj_ofReal]
    let P : Finset ℝ := Finset.univ.image a_vec
    let c : ℝ → ℝ := fun lam => ∑ i : Fin d, if a_vec i = lam then max (d_vec i - b) 0 else 0
    have hres := cauchy_upper_half_plane_marginal
      (lowerEigSum a_vec S)
      (fun a => diagDensity a_vec B a b)
      P c
      (∑ j : Fin d, max (hB.eigenvalues j - b) 0)
      a_min a_max
      (differentiableOn_lowerEigSum a_vec hS)
      (fun a => diagDensity_nonneg a_vec B a b)
      (fun a ha => diagDensity_support a_vec hB ha_bd hb_bd a b (fun h => ha h.1))
      ((measurable_diagDensity a_vec B).comp (measurable_id.prodMk measurable_const))
      (fun a ha => lowerEigSum_boundary_tendsto a_vec hB b a
        (fun i h => ha (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)))
      (fun x₁ x₂ hx havoid => lowerEigSum_loc_bounded a_vec S x₁ x₂ hx
        (fun x hxI i h => havoid x hxI (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, h.symm⟩)))
      (fun lam _ => lowerEigSum_pole_tendsto a_vec d_vec hB hB_pinch b lam)
      (lowerEigSum_inf_tendsto a_vec hB b)
    have hsum_c : ∑ lam ∈ P, c lam = ∑ i : Fin d, max (d_vec i - b) 0 := by
      simp only [c]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hmem_im : a_vec i ∈ P := Finset.mem_image_of_mem a_vec (Finset.mem_univ i)
      rw [Finset.sum_ite_eq]; simp only [hmem_im, ↓reduceIte]
    exact ⟨hres.1, by rw [hres.2, hsum_c]⟩
  refine ⟨hmarg, ?_⟩
  refine ⟨(measurable_diagDensity a_vec B).aestronglyMeasurable, ?_⟩
  rw [HasFiniteIntegral]
  have hnorm_eq : (∫⁻ p : ℝ × ℝ, ‖diagDensity a_vec B p.1 p.2‖ₑ) =
      ∫⁻ p : ℝ × ℝ, ENNReal.ofReal (diagDensity a_vec B p.1 p.2) := by
    congr 1; ext p; exact Real.eNorm_eq_ofReal (diagDensity_nonneg a_vec B p.1 p.2)
  rw [hnorm_eq]
  have hmeas_enn : AEMeasurable (fun p : ℝ × ℝ => ENNReal.ofReal (diagDensity a_vec B p.1 p.2))
      (volume.prod volume) :=
    (ENNReal.measurable_ofReal.comp (measurable_diagDensity a_vec B)).aemeasurable
  have hton := MeasureTheory.lintegral_prod_symm
    (fun p : ℝ × ℝ => ENNReal.ofReal (diagDensity a_vec B p.1 p.2)) hmeas_enn
  change (∫⁻ p : ℝ × ℝ, ENNReal.ofReal (diagDensity a_vec B p.1 p.2) ∂(volume.prod volume)) < ⊤
  rw [hton]
  let C_bd : ℝ := (d : ℝ) * max 0 (b_max - b_min)
  have hle_ind : ∀ b : ℝ,
      (∫⁻ a : ℝ, ENNReal.ofReal (diagDensity a_vec B a b)) ≤
        (Set.Icc b_min b_max).indicator (fun _ => ENNReal.ofReal C_bd) b := by
    intro b
    by_cases hb : b ∈ Set.Icc b_min b_max
    · rw [Set.indicator_of_mem hb]
      rw [← MeasureTheory.ofReal_integral_eq_lintegral_ofReal (hmarg b).1
        (Filter.Eventually.of_forall fun a => diagDensity_nonneg a_vec B a b)]
      rw [(hmarg b).2]
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : ∑ j : Fin d, max (hB.eigenvalues j - b) 0 ≤ C_bd := by
        calc ∑ j : Fin d, max (hB.eigenvalues j - b) 0
            ≤ ∑ _j : Fin d, max 0 (b_max - b_min) := Finset.sum_le_sum fun j _ =>
              max_le (le_trans (by linarith [(hb_bd j).2, hb.1]) (le_max_right _ _)) (le_max_left _ _)
          _ = C_bd := by simp [C_bd]
      have h2 : 0 ≤ ∑ i : Fin d, max (d_vec i - b) 0 :=
        Finset.sum_nonneg fun i _ => le_max_right _ _
      linarith
    · rw [Set.indicator_of_notMem hb]
      have h0 : ∀ a : ℝ, ENNReal.ofReal (diagDensity a_vec B a b) = 0 := fun a => by
        rw [diagDensity_support a_vec hB ha_bd hb_bd a b (fun h => hb h.2), ENNReal.ofReal_zero]
      simp [h0]
  calc (∫⁻ b : ℝ, ∫⁻ a : ℝ, ENNReal.ofReal (diagDensity a_vec B a b))
      ≤ ∫⁻ b : ℝ, (Set.Icc b_min b_max).indicator (fun _ => ENNReal.ofReal C_bd) b :=
        MeasureTheory.lintegral_mono hle_ind
    _ = ENNReal.ofReal C_bd * volume (Set.Icc b_min b_max) :=
        MeasureTheory.lintegral_indicator_const measurableSet_Icc _
    _ < ⊤ := by
        rw [Real.volume_Icc]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top

/-- Shear invariance of the planar pinching density. -/
lemma diagDensity_shear_inv {d : ℕ} (a_vec : Fin d → ℝ) (B : Mat d) (u a b : ℝ) :
    diagDensity a_vec (B + (u : ℂ) • Matrix.diagonal (fun i => (a_vec i : ℂ))) a (b + u * a) =
      diagDensity a_vec B a b := by
  unfold diagDensity
  by_cases ha : ∀ i : Fin d, a ≠ a_vec i
  · rw [ite_eq_left ha, ite_eq_left ha]
    have hmat : resProd a_vec
        ((B + (u : ℂ) • Matrix.diagonal (fun i => (a_vec i : ℂ))) - ((b + u * a : ℝ) : ℂ) • (1 : Mat d))
        (a : ℂ) =
        resProd a_vec (B - (b : ℂ) • (1 : Mat d)) (a : ℂ) - (u : ℂ) • (1 : Mat d) := by
      ext i j
      simp only [resProd, Matrix.mul_diagonal, Matrix.sub_apply, Matrix.add_apply,
        Matrix.smul_apply, Matrix.diagonal_apply, Matrix.one_apply, smul_eq_mul,
        Complex.ofReal_add, Complex.ofReal_mul]
      by_cases hij : i = j
      · subst hij
        simp only [↓reduceIte, mul_one]
        have hne : (a : ℂ) - (a_vec i : ℂ) ≠ 0 :=
          sub_ne_zero.mpr (Complex.ofReal_injective.ne (ha i))
        field_simp [hne]
        ring
      · simp only [hij, ↓reduceIte, mul_zero, add_zero, sub_zero]
    rw [hmat, charpoly_sub_smul_one_roots, Multiset.map_map]
    congr 2
    refine Multiset.map_congr rfl fun w _ => ?_
    simp
  · rw [ite_eq_right ha, ite_eq_right ha]

/-- Helper: trace of a Hermitian matrix equals the sum of its eigenvalues. -/
lemma hermitian_trace_re_eq_sum_eigenvalues {d : ℕ} {M : Mat d} (hM : M.IsHermitian) :
    M.trace.re = ∑ j : Fin d, hM.eigenvalues j := by
  set U := hM.eigenvectorUnitary
  have hspec : M = U.val * Matrix.diagonal (fun j => (hM.eigenvalues j : ℂ)) * star U.val := by
    simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def] using hM.spectral_theorem
  have htr : M.trace = (Matrix.diagonal (fun j => (hM.eigenvalues j : ℂ))).trace := by
    conv_lhs => rw [hspec]
    rw [Matrix.trace_mul_cycle, Unitary.coe_star_mul_self U, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Complex.re_sum]
  simp

/-- Pinching formula for `s = 0, t = 1` (single Hermitian matrix `B` pinched in `a_vec`-blocks). -/
lemma pinching_formula_t_one {d : ℕ} (a_vec d_vec : Fin d → ℝ) {B : Mat d} (hB : B.IsHermitian)
    (hB_pinch : ∀ i j : Fin d, a_vec i = a_vec j → B i j = if i = j then (d_vec i : ℂ) else 0)
    {a_min a_max b_min b_max : ℝ} (hb_le : b_min ≤ b_max)
    (ha_bd : ∀ i : Fin d, a_min ≤ a_vec i ∧ a_vec i ≤ a_max)
    (hd_bd : ∀ i : Fin d, b_min ≤ d_vec i ∧ d_vec i ≤ b_max)
    (hb_bd : ∀ j : Fin d, b_min ≤ hB.eigenvalues j ∧ hB.eigenvalues j ≤ b_max)
    {I : Set ℝ} (hI : IsOpen I) (hsub : Set.Icc b_min b_max ⊆ I)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h I) :
    (cfc h B).trace.re =
      (∑ i : Fin d, h (d_vec i)) +
      ∫ p : ℝ × ℝ, deriv (deriv h) p.2 * diagDensity a_vec B p.1 p.2 := by
  obtain ⟨hmarg, hk_int2d⟩ :=
    diagDensity_marginal_and_integrable a_vec d_vec hB hB_pinch ha_bd hb_bd
  have hd2_cont : ContinuousOn (deriv (deriv h)) I :=
    ((hh.deriv_of_isOpen hI (m := 1) (by norm_num)).deriv_of_isOpen hI (m := 0) (by norm_num)).continuousOn
  have hd2_icc : ContinuousOn (deriv (deriv h)) (Set.Icc b_min b_max) := hd2_cont.mono hsub
  have hint_pos : ∀ v : ℝ, IntervalIntegrable (fun b : ℝ => max (v - b) 0 * deriv (deriv h) b) volume b_min b_max :=
    fun v => (((continuous_const.sub continuous_id).max continuous_const).continuousOn.mul
      hd2_icc).intervalIntegrable_of_Icc hb_le
  have hint_sum : ∀ (s : Finset (Fin d)) (v : Fin d → ℝ),
      ∑ j ∈ s, ∫ b in b_min..b_max, max (v j - b) 0 * deriv (deriv h) b =
      ∫ b in b_min..b_max, ∑ j ∈ s, max (v j - b) 0 * deriv (deriv h) b := by
    intro s v
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, ih]
      have hcont_s : IntervalIntegrable
          (fun b : ℝ => ∑ j ∈ s, max (v j - b) 0 * deriv (deriv h) b) volume b_min b_max :=
        (contOn_sum s (fun j (b : ℝ) => max (v j - b) 0 * deriv (deriv h) b)
          fun j _ => ((continuous_const.sub continuous_id).max continuous_const).continuousOn.mul
            hd2_icc).intervalIntegrable_of_Icc hb_le
      rw [← intervalIntegral.integral_add (hint_pos (v a)) hcont_s]
      refine intervalIntegral.integral_congr fun b _ => (Finset.sum_insert ha).symm
  have hsum_eig : ∑ j : Fin d, h (hB.eigenvalues j) =
      (d : ℝ) * h b_min + ((∑ j : Fin d, hB.eigenvalues j) - (d : ℝ) * b_min) * deriv h b_min +
      ∫ b in b_min..b_max, (∑ j : Fin d, max (hB.eigenvalues j - b) 0) * deriv (deriv h) b := by
    have h1 : ∑ j : Fin d, h (hB.eigenvalues j) =
        ∑ j : Fin d, (h b_min + (hB.eigenvalues j - b_min) * deriv h b_min +
          ∫ b in b_min..b_max, max (hB.eigenvalues j - b) 0 * deriv (deriv h) b) :=
      Finset.sum_congr rfl fun j _ =>
        taylor_pos_part_integral hb_le hI hsub hh (hb_bd j)
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    congr 1
    rw [hint_sum Finset.univ hB.eigenvalues]
    refine intervalIntegral.integral_congr fun b _ => (Finset.sum_mul _ _ _).symm
  have hsum_d : ∑ i : Fin d, h (d_vec i) =
      (d : ℝ) * h b_min + ((∑ i : Fin d, d_vec i) - (d : ℝ) * b_min) * deriv h b_min +
      ∫ b in b_min..b_max, (∑ i : Fin d, max (d_vec i - b) 0) * deriv (deriv h) b := by
    have h1 : ∑ i : Fin d, h (d_vec i) =
        ∑ i : Fin d, (h b_min + (d_vec i - b_min) * deriv h b_min +
          ∫ b in b_min..b_max, max (d_vec i - b) 0 * deriv (deriv h) b) :=
      Finset.sum_congr rfl fun i _ =>
        taylor_pos_part_integral hb_le hI hsub hh (hd_bd i)
    rw [h1, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    congr 1
    rw [hint_sum Finset.univ d_vec]
    refine intervalIntegral.integral_congr fun b _ => (Finset.sum_mul _ _ _).symm
  have htrace_eq : ∑ j : Fin d, hB.eigenvalues j = ∑ i : Fin d, d_vec i := by
    rw [← hermitian_trace_re_eq_sum_eigenvalues hB]
    simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hB_pinch i i rfl]; simp
  have hint_sum_eig : IntervalIntegrable
      (fun b : ℝ => (∑ j : Fin d, max (hB.eigenvalues j - b) 0) * deriv (deriv h) b) volume b_min b_max :=
    ((contOn_sum Finset.univ (fun j (b : ℝ) => max (hB.eigenvalues j - b) 0)
      fun j _ => ((continuous_const.sub continuous_id).max continuous_const).continuousOn).mul
      hd2_icc).intervalIntegrable_of_Icc hb_le
  have hint_sum_d : IntervalIntegrable
      (fun b : ℝ => (∑ i : Fin d, max (d_vec i - b) 0) * deriv (deriv h) b) volume b_min b_max :=
    ((contOn_sum Finset.univ (fun i (b : ℝ) => max (d_vec i - b) 0)
      fun i _ => ((continuous_const.sub continuous_id).max continuous_const).continuousOn).mul
      hd2_icc).intervalIntegrable_of_Icc hb_le
  have hdiff_int : (cfc h B).trace.re - ∑ i : Fin d, h (d_vec i) =
      ∫ b in b_min..b_max, (∫ a : ℝ, deriv (deriv h) b * diagDensity a_vec B a b) := by
    rw [trace_cfc_re hB h, hsum_eig, hsum_d, htrace_eq]
    have hsub_ring :
        ((d : ℝ) * h b_min + ((∑ i : Fin d, d_vec i) - (d : ℝ) * b_min) * deriv h b_min +
          ∫ b in b_min..b_max, (∑ j : Fin d, max (hB.eigenvalues j - b) 0) * deriv (deriv h) b) -
        ((d : ℝ) * h b_min + ((∑ i : Fin d, d_vec i) - (d : ℝ) * b_min) * deriv h b_min +
          ∫ b in b_min..b_max, (∑ i : Fin d, max (d_vec i - b) 0) * deriv (deriv h) b) =
        (∫ b in b_min..b_max, (∑ j : Fin d, max (hB.eigenvalues j - b) 0) * deriv (deriv h) b) -
        (∫ b in b_min..b_max, (∑ i : Fin d, max (d_vec i - b) 0) * deriv (deriv h) b) := by ring
    rw [hsub_ring, ← intervalIntegral.integral_sub hint_sum_eig hint_sum_d]
    refine intervalIntegral.integral_congr fun b _ => ?_
    rw [← sub_mul, ← (hmarg b).2, mul_comm, ← MeasureTheory.integral_const_mul]
  -- Convert the interval integral over `b` to the full `ℝ` integral and apply Fubini.
  have h2d_int : Integrable (fun p : ℝ × ℝ => deriv (deriv h) p.2 * diagDensity a_vec B p.1 p.2)
      (volume.prod volume) := by
    obtain ⟨M_bd, hM_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hd2_icc
    have hM_nn : 0 ≤ max 0 M_bd := le_max_left 0 M_bd
    have hind_meas : Measurable (fun b : ℝ => (Set.Icc b_min b_max).indicator (deriv (deriv h)) b) :=
      measurable_indicator_of_continuousOn measurableSet_Icc hd2_icc
    have heq_fn : (fun p : ℝ × ℝ => deriv (deriv h) p.2 * diagDensity a_vec B p.1 p.2) =
        fun p => (Set.Icc b_min b_max).indicator (deriv (deriv h)) p.2 * diagDensity a_vec B p.1 p.2 := by
      ext p
      by_cases hb : p.2 ∈ Set.Icc b_min b_max
      · simp [Set.indicator_of_mem hb]
      · simp [Set.indicator_of_notMem hb, diagDensity_support a_vec hB ha_bd hb_bd p.1 p.2 (fun h => hb h.2)]
    rw [heq_fn]
    refine Integrable.mono' (hk_int2d.const_mul (max 0 M_bd))
      ((hind_meas.comp measurable_snd).mul (measurable_diagDensity a_vec B)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [norm_mul]
    have hk_nn := diagDensity_nonneg a_vec B p.1 p.2
    rw [Real.norm_of_nonneg hk_nn]
    refine mul_le_mul_of_nonneg_right ?_ hk_nn
    by_cases hb : p.2 ∈ Set.Icc b_min b_max
    · rw [Set.indicator_of_mem hb]; exact (hM_bd p.2 hb).trans (le_max_right 0 M_bd)
    · rw [Set.indicator_of_notMem hb, norm_zero]; exact hM_nn
  have hinterval_eq_full :
      (∫ b in b_min..b_max, ∫ a : ℝ, deriv (deriv h) b * diagDensity a_vec B a b) =
      ∫ b : ℝ, ∫ a : ℝ, deriv (deriv h) b * diagDensity a_vec B a b := by
    rw [intervalIntegral.integral_of_le hb_le,
      MeasureTheory.setIntegral_congr_set MeasureTheory.Ioc_ae_eq_Icc]
    refine MeasureTheory.setIntegral_eq_integral_of_forall_compl_eq_zero fun b hb => ?_
    have h0 : ∀ a : ℝ, deriv (deriv h) b * diagDensity a_vec B a b = 0 := fun a => by
      rw [diagDensity_support a_vec hB ha_bd hb_bd a b (fun h => hb h.2), mul_zero]
    simp [h0]
  have hfub : (∫ p : ℝ × ℝ, deriv (deriv h) p.2 * diagDensity a_vec B p.1 p.2) =
      ∫ b : ℝ, ∫ a : ℝ, deriv (deriv h) b * diagDensity a_vec B a b :=
    MeasureTheory.integral_prod_symm
      (fun p : ℝ × ℝ => deriv (deriv h) p.2 * diagDensity a_vec B p.1 p.2) h2d_int
  linarith [hdiff_int, hinterval_eq_full, hfub]

/-- General `(s, t)` pinching formula for diagonal `diag(a_vec)` and block-pinched Hermitian `B`. -/
lemma pinching_formula_general {d : ℕ} (hd : 0 < d) (a_vec d_vec : Fin d → ℝ)
    {B : Mat d} (hB : B.IsHermitian)
    (hB_pinch : ∀ i j : Fin d, a_vec i = a_vec j → B i j = if i = j then (d_vec i : ℂ) else 0)
    {a_min a_max b_min b_max : ℝ}
    (ha_bd : ∀ i : Fin d, a_min ≤ a_vec i ∧ a_vec i ≤ a_max)
    (hd_bd : ∀ i : Fin d, b_min ≤ d_vec i ∧ d_vec i ≤ b_max)
    (hb_bd : ∀ j : Fin d, b_min ≤ hB.eigenvalues j ∧ hB.eigenvalues j ≤ b_max)
    (s t : ℝ) {I : Set ℝ} (hI : IsOpen I)
    (hsub : ∀ a ∈ Set.Icc a_min a_max, ∀ b ∈ Set.Icc b_min b_max, s * a + t * b ∈ I)
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ 2 h I) :
    (cfc h (s • Matrix.diagonal (fun i => (a_vec i : ℂ)) + t • B)).trace.re =
      (∑ i : Fin d, h (s * a_vec i + t * d_vec i)) +
      t ^ 2 * ∫ p : ℝ × ℝ, deriv (deriv h) (s * p.1 + t * p.2) * diagDensity a_vec B p.1 p.2 := by
  set A_diag : Mat d := Matrix.diagonal (fun i => (a_vec i : ℂ))
  have ha_le : a_min ≤ a_max := (ha_bd ⟨0, hd⟩).1.trans (ha_bd ⟨0, hd⟩).2
  have hb_le : b_min ≤ b_max := (hb_bd ⟨0, hd⟩).1.trans (hb_bd ⟨0, hd⟩).2
  by_cases ht : t = 0
  · subst ht
    simp only [zero_smul, add_zero, zero_mul, sq, mul_zero]
    have hmat : s • A_diag = Matrix.diagonal (fun i => ((s * a_vec i : ℝ) : ℂ)) := by
      ext i j
      simp only [A_diag, Matrix.smul_apply, Matrix.diagonal_apply, Complex.real_smul, Complex.ofReal_mul]
      by_cases hij : i = j <;> simp [hij]
    rw [hmat]
    have hD_herm : (Matrix.diagonal (fun i => ((s * a_vec i : ℝ) : ℂ))).IsHermitian := by
      change (Matrix.diagonal (fun i => ((s * a_vec i : ℝ) : ℂ)))ᴴ = _
      ext i j; simp [Matrix.conjTranspose_apply, Matrix.diagonal_apply]; by_cases hij : j = i
      · subst hij; simp
      · have : i ≠ j := Ne.symm hij; simp [hij, this]
    rw [trace_cfc_re hD_herm h]
    exact sum_fn_eigenvalues_eq_of_charpoly_prod hD_herm (fun i => s * a_vec i)
      (Matrix.charpoly_diagonal _) h
  · set u : ℝ := s / t
    set B_u : Mat d := B + (u : ℂ) • A_diag
    have hBu : B_u.IsHermitian := by
      change B_uᴴ = B_u
      have hA_herm : A_diagᴴ = A_diag := by
        ext i j; simp [A_diag, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
        by_cases hij : j = i
        · subst hij; simp
        · have : i ≠ j := Ne.symm hij; simp [hij, this]
      simp only [B_u, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hB.eq, hA_herm,
        RCLike.star_def, Complex.conj_ofReal]
    have hBu_pinch : ∀ i j : Fin d, a_vec i = a_vec j →
        B_u i j = if i = j then ((d_vec i + u * a_vec i : ℝ) : ℂ) else 0 := by
      intro i j hij
      simp only [B_u, A_diag, Matrix.add_apply, Matrix.smul_apply, Matrix.diagonal_apply,
        smul_eq_mul, hB_pinch i j hij]
      by_cases h : i = j
      · subst h; simp
      · simp [h]
    set m_a : ℝ := min (u * a_min) (u * a_max)
    set M_a : ℝ := max (u * a_min) (u * a_max)
    set bu_min : ℝ := m_a + b_min
    set bu_max : ℝ := M_a + b_max
    have hm_le_M : m_a ≤ M_a := le_trans (min_le_left _ _) (le_max_left _ _)
    have hbu_le : bu_min ≤ bu_max := by dsimp only [bu_min, bu_max]; linarith
    have hu_a_bd : ∀ a ∈ Set.Icc a_min a_max, m_a ≤ u * a ∧ u * a ≤ M_a := by
      intro a ha
      rcases le_total 0 u with hu_nn | hu_np
      · exact ⟨(min_le_left _ _).trans (mul_le_mul_of_nonneg_left ha.1 hu_nn),
          (mul_le_mul_of_nonneg_left ha.2 hu_nn).trans (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (mul_le_mul_of_nonpos_left ha.2 hu_np),
          (mul_le_mul_of_nonpos_left ha.1 hu_np).trans (le_max_left _ _)⟩
    have hdu_bd : ∀ i : Fin d, bu_min ≤ d_vec i + u * a_vec i ∧ d_vec i + u * a_vec i ≤ bu_max := by
      intro i
      have h1 := hu_a_bd (a_vec i) (ha_bd i)
      have h2 := hd_bd i
      constructor <;> dsimp only [bu_min, bu_max] <;> linarith
    have hBu_eig_bd : ∀ j : Fin d, bu_min ≤ hBu.eigenvalues j ∧ hBu.eigenvalues j ≤ bu_max := by
      intro j
      set v : Fin d → ℂ := fun i => hBu.eigenvectorUnitary.val i j
      have hv_norm : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := unitary_col_norm_sq hBu.eigenvectorUnitary j
      have hv_rayleigh : (star v ⬝ᵥ B_u *ᵥ v).re = hBu.eigenvalues j := by
        have hBu_spec : B_u = hBu.eigenvectorUnitary.val *
            Matrix.diagonal (fun k => (hBu.eigenvalues k : ℂ)) * star hBu.eigenvectorUnitary.val := by
          simpa [Unitary.conjStarAlgAut_apply, Function.comp_def] using hBu.spectral_theorem
        have hsv : star hBu.eigenvectorUnitary.val *ᵥ v = Pi.single j 1 := by
          ext k
          have hmul : (star hBu.eigenvectorUnitary.val * hBu.eigenvectorUnitary.val) k j =
              (1 : Mat d) k j := by rw [Unitary.coe_star_mul_self]
          simpa [v, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.one_apply, Pi.single_apply,
            eq_comm] using hmul
        conv_lhs => rw [hBu_spec]
        rw [dot_mul_diag_mul_star, hsv]
        simp [dotProduct, Matrix.mulVec_diagonal, Pi.single_apply]
      have hsplit : (star v ⬝ᵥ B_u *ᵥ v).re =
          (star v ⬝ᵥ B *ᵥ v).re + u * (∑ i : Fin d, a_vec i * ‖v i‖ ^ 2) := by
        have h1 : B_u *ᵥ v = B *ᵥ v + (u : ℂ) • (A_diag *ᵥ v) := by
          simp [B_u, Matrix.add_mulVec, Matrix.smul_mulVec]
        rw [h1, dotProduct_add, dotProduct_smul, Complex.add_re, smul_eq_mul, Complex.mul_re,
          Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        congr 2
        simp only [A_diag, dotProduct, Matrix.mulVec_diagonal, Pi.star_apply, RCLike.star_def,
          Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hc : starRingEnd ℂ (v i) * ((a_vec i : ℂ) * v i) =
            (a_vec i : ℂ) * (v i * starRingEnd ℂ (v i)) := by ring
        rw [hc, Complex.mul_conj, Complex.normSq_eq_norm_sq, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hB_q : b_min ≤ (star v ⬝ᵥ B *ᵥ v).re ∧ (star v ⬝ᵥ B *ᵥ v).re ≤ b_max := by
        have h1 := hermitian_quad_form_bounds hd hB v hv_norm
        have hmin_le : b_min ≤ specMin hd hB := by
          simp only [specMin, sortedEigenvalues, Function.comp_apply]
          exact (hb_bd _).1
        have hmax_le : specMax hd hB ≤ b_max := by
          simp only [specMax, sortedEigenvalues, Function.comp_apply]
          exact (hb_bd _).2
        exact ⟨hmin_le.trans h1.1, h1.2.trans hmax_le⟩
      have hA_q : a_min ≤ ∑ i : Fin d, a_vec i * ‖v i‖ ^ 2 ∧
          ∑ i : Fin d, a_vec i * ‖v i‖ ^ 2 ≤ a_max := by
        constructor
        · calc a_min = a_min * ∑ i : Fin d, ‖v i‖ ^ 2 := by rw [hv_norm, mul_one]
            _ = ∑ i : Fin d, a_min * ‖v i‖ ^ 2 := Finset.mul_sum _ _ _
            _ ≤ ∑ i : Fin d, a_vec i * ‖v i‖ ^ 2 :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha_bd i).1 (sq_nonneg _)
        · calc ∑ i : Fin d, a_vec i * ‖v i‖ ^ 2
              ≤ ∑ i : Fin d, a_max * ‖v i‖ ^ 2 :=
                Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (ha_bd i).2 (sq_nonneg _)
            _ = a_max * ∑ i : Fin d, ‖v i‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ = a_max := by rw [hv_norm, mul_one]
      have huA := hu_a_bd (∑ i : Fin d, a_vec i * ‖v i‖ ^ 2) hA_q
      rw [← hv_rayleigh, hsplit]
      constructor <;> dsimp only [bu_min, bu_max] <;> linarith
    -- Show `t * v ∈ I` for every `v ∈ [bu_min, bu_max]`.
    let I_u : Set ℝ := (fun v : ℝ => t * v) ⁻¹' I
    have hIu_open : IsOpen I_u := hI.preimage (continuous_const.mul continuous_id)
    have hIu_sub : Set.Icc bu_min bu_max ⊆ I_u := by
      intro v hv
      change t * v ∈ I
      set x : ℝ := max m_a (min M_a (v - b_min))
      set b' : ℝ := v - x
      have hx_bd : m_a ≤ x ∧ x ≤ M_a := by
        refine ⟨le_max_left _ _, max_le hm_le_M (min_le_left _ _)⟩
      have hb'_bd : b' ∈ Set.Icc b_min b_max := by
        have hv1 : m_a + b_min ≤ v := hv.1
        have hv2 : v ≤ M_a + b_max := hv.2
        by_cases hcmp : v - b_min ≤ M_a
        · have hmin_eq : min M_a (v - b_min) = v - b_min := min_eq_right hcmp
          have hx_eq : x = v - b_min := by
            dsimp only [x]; rw [hmin_eq]; exact max_eq_right (by linarith)
          have hb'_eq : b' = b_min := by dsimp only [b']; linarith
          rw [hb'_eq]; exact ⟨le_rfl, hb_le⟩
        · have hmin_eq : min M_a (v - b_min) = M_a := min_eq_left (le_of_not_ge hcmp)
          have hx_eq : x = M_a := by dsimp only [x]; rw [hmin_eq]; exact max_eq_right hm_le_M
          constructor <;> dsimp only [b'] <;> linarith
      have hex_a : ∃ a' ∈ Set.Icc a_min a_max, u * a' = x := by
        by_cases hu0 : u = 0
        · have hm0 : m_a = 0 := by simp [m_a, hu0]
          have hM0 : M_a = 0 := by simp [M_a, hu0]
          refine ⟨a_min, ⟨le_rfl, ha_le⟩, ?_⟩
          rw [hu0, zero_mul]; linarith [hx_bd.1, hx_bd.2, hm0, hM0]
        · refine ⟨x / u, ?_, mul_div_cancel₀ x hu0⟩
          rcases lt_or_gt_of_ne hu0 with hu_neg | hu_pos
          · have hm_eq : m_a = u * a_max := min_eq_right (mul_le_mul_of_nonpos_left ha_le hu_neg.le)
            have hM_eq : M_a = u * a_min := max_eq_left (mul_le_mul_of_nonpos_left ha_le hu_neg.le)
            constructor
            · rw [le_div_iff_of_neg hu_neg]; linarith [hx_bd.2, hM_eq]
            · rw [div_le_iff_of_neg hu_neg]; linarith [hx_bd.1, hm_eq]
          · have hm_eq : m_a = u * a_min := min_eq_left (mul_le_mul_of_nonneg_left ha_le hu_pos.le)
            have hM_eq : M_a = u * a_max := max_eq_right (mul_le_mul_of_nonneg_left ha_le hu_pos.le)
            constructor
            · rw [le_div_iff₀ hu_pos]; linarith [hx_bd.1, hm_eq]
            · rw [div_le_iff₀ hu_pos]; linarith [hx_bd.2, hM_eq]
      rcases hex_a with ⟨a', ha', hua'⟩
      have htv : t * v = s * a' + t * b' := by
        have hts : t * u = s := mul_div_cancel₀ s ht
        calc t * v = t * (x + b') := by dsimp only [b']; ring
          _ = t * (u * a' + b') := by rw [hua']
          _ = (t * u) * a' + t * b' := by ring
          _ = s * a' + t * b' := by rw [hts]
      rw [htv]
      exact hsub a' ha' b' hb'_bd
    let g : ℝ → ℝ := fun v => h (t * v)
    have hg : ContDiffOn ℝ 2 g I_u :=
      hh.comp (contDiff_const.mul contDiff_id).contDiffOn (fun _ hv => hv)
    have hdg2 : ∀ v ∈ I_u, deriv (deriv g) v = t ^ 2 * deriv (deriv h) (t * v) := by
      have hc1 : ContDiffOn ℝ 1 h I := hh.of_le (by norm_num)
      have hd1 : ContDiffOn ℝ 1 (deriv h) I := hh.deriv_of_isOpen hI (by norm_num)
      have hderiv1 : ∀ x ∈ I, HasDerivAt h (deriv h x) x := fun x hx =>
        ((hc1.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)).hasDerivAt
      have hderiv2 : ∀ x ∈ I, HasDerivAt (deriv h) (deriv (deriv h) x) x := fun x hx =>
        ((hd1.differentiableOn (by norm_num) x hx).differentiableAt (hI.mem_nhds hx)).hasDerivAt
      have hdg1 : ∀ v ∈ I_u, deriv g v = t * deriv h (t * v) := by
        intro v hv
        have hd_mul : HasDerivAt (fun x : ℝ => t * x) t v := by
          simpa using (hasDerivAt_id v).const_mul t
        have hd_g : HasDerivAt g (deriv h (t * v) * t) v := (hderiv1 (t * v) hv).comp v hd_mul
        rw [hd_g.deriv, mul_comm]
      intro v hv
      have hd_mul : HasDerivAt (fun x : ℝ => t * x) t v := by
        simpa using (hasDerivAt_id v).const_mul t
      have hd_rhs : HasDerivAt (fun x : ℝ => t * deriv h (t * x))
          (t * (deriv (deriv h) (t * v) * t)) v :=
        ((hderiv2 (t * v) hv).comp v hd_mul).const_mul t
      have hev : deriv g =ᶠ[𝓝 v] fun x => t * deriv h (t * x) := by
        filter_upwards [hIu_open.mem_nhds hv] with x hx
        exact hdg1 x hx
      have hd_g2 : HasDerivAt (deriv g) (t * (deriv (deriv h) (t * v) * t)) v :=
        hd_rhs.congr_of_eventuallyEq hev
      rw [hd_g2.deriv]; ring
    -- Relate `cfc h (s • A_diag + t • B)` to `cfc g B_u`.
    have hmat_eq : s • A_diag + t • B = (t : ℂ) • B_u := by
      ext i j
      simp only [B_u, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      have htu : (t : ℂ) * (u : ℂ) = (s : ℂ) := by
        rw [← Complex.ofReal_mul, mul_div_cancel₀ s ht]
      calc (s : ℂ) * A_diag i j + (t : ℂ) * B i j
          = ((t : ℂ) * (u : ℂ)) * A_diag i j + (t : ℂ) * B i j := by rw [htu]
        _ = (t : ℂ) * (B i j + (u : ℂ) * A_diag i j) := by ring
    have hcfc_eq : (cfc h (s • A_diag + t • B)).trace.re = (cfc g B_u).trace.re := by
      rw [hmat_eq]
      have htBu : ((t : ℂ) • B_u).IsHermitian := by
        change ((t : ℂ) • B_u)ᴴ = _
        simp [Matrix.conjTranspose_smul, hBu.eq]
      rw [trace_cfc_re htBu h, trace_cfc_re hBu g]
      have hcp_tBu : ((t : ℂ) • B_u).charpoly =
          ∏ j : Fin d, (X - C ((t * hBu.eigenvalues j : ℝ) : ℂ)) := by
        set Uu := hBu.eigenvectorUnitary
        set Du : Mat d := Matrix.diagonal (fun j => ((t * hBu.eigenvalues j : ℝ) : ℂ))
        have hspec : (t : ℂ) • B_u = Uu.val * Du * star Uu.val := by
          have hB_s : B_u = Uu.val * Matrix.diagonal (fun j => (hBu.eigenvalues j : ℂ)) * star Uu.val := by
            simpa [Uu, Unitary.conjStarAlgAut_apply, Function.comp_def] using hBu.spectral_theorem
          rw [hB_s, ← Matrix.smul_mul, ← Matrix.mul_smul]
          congr 2; ext i j; by_cases hij : i = j <;> simp [Du, hij]
        calc ((t : ℂ) • B_u).charpoly
            = (Uu.val * (Du * star Uu.val)).charpoly := by rw [hspec, Matrix.mul_assoc]
          _ = (Du * star Uu.val * Uu.val).charpoly := Matrix.charpoly_mul_comm _ _
          _ = Du.charpoly := by rw [Matrix.mul_assoc, Unitary.coe_star_mul_self Uu, Matrix.mul_one]
          _ = ∏ j : Fin d, (X - C ((t * hBu.eigenvalues j : ℝ) : ℂ)) := Matrix.charpoly_diagonal _
      exact sum_fn_eigenvalues_eq_of_charpoly_prod htBu (fun j => t * hBu.eigenvalues j) hcp_tBu h
    rw [hcfc_eq, pinching_formula_t_one a_vec (fun i => d_vec i + u * a_vec i) hBu hBu_pinch hbu_le
      ha_bd hdu_bd hBu_eig_bd hIu_open hIu_sub hg]
    have hsum_eq : ∑ i : Fin d, g (d_vec i + u * a_vec i) = ∑ i : Fin d, h (s * a_vec i + t * d_vec i) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp only [g]
      congr 1
      have htu : t * u = s := mul_div_cancel₀ s ht
      calc t * (d_vec i + u * a_vec i) = (t * u) * a_vec i + t * d_vec i := by ring
        _ = s * a_vec i + t * d_vec i := by rw [htu]
    rw [hsum_eq]
    congr 1
    -- Change of variables `b' = b + u * a` in the 2D integral!
    obtain ⟨_, hku_int2d⟩ :=
      diagDensity_marginal_and_integrable a_vec (fun i => d_vec i + u * a_vec i) hBu hBu_pinch ha_bd hBu_eig_bd
    obtain ⟨_, hk_int2d⟩ :=
      diagDensity_marginal_and_integrable a_vec d_vec hB hB_pinch ha_bd hb_bd
    have hdg2_cont : ContinuousOn (deriv (deriv g)) (Set.Icc bu_min bu_max) :=
      (((hg.deriv_of_isOpen hIu_open (m := 1) (by norm_num)).deriv_of_isOpen hIu_open
        (m := 0) (by norm_num)).continuousOn).mono hIu_sub
    have h2d_gu : Integrable (fun p : ℝ × ℝ => deriv (deriv g) p.2 * diagDensity a_vec B_u p.1 p.2)
        (volume.prod volume) := by
      obtain ⟨M_bd, hM_bd⟩ := isCompact_Icc.exists_bound_of_continuousOn hdg2_cont
      have hM_nn : 0 ≤ max 0 M_bd := le_max_left 0 M_bd
      have hind_meas : Measurable (fun b : ℝ => (Set.Icc bu_min bu_max).indicator (deriv (deriv g)) b) :=
        measurable_indicator_of_continuousOn measurableSet_Icc hdg2_cont
      have heq_fn : (fun p : ℝ × ℝ => deriv (deriv g) p.2 * diagDensity a_vec B_u p.1 p.2) =
          fun p => (Set.Icc bu_min bu_max).indicator (deriv (deriv g)) p.2 * diagDensity a_vec B_u p.1 p.2 := by
        ext p
        by_cases hb : p.2 ∈ Set.Icc bu_min bu_max
        · simp [Set.indicator_of_mem hb]
        · simp [Set.indicator_of_notMem hb, diagDensity_support a_vec hBu ha_bd hBu_eig_bd p.1 p.2 (fun h => hb h.2)]
      rw [heq_fn]
      refine Integrable.mono' (hku_int2d.const_mul (max 0 M_bd))
        ((hind_meas.comp measurable_snd).mul (measurable_diagDensity a_vec B_u)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul]
      have hk_nn := diagDensity_nonneg a_vec B_u p.1 p.2
      rw [Real.norm_of_nonneg hk_nn]
      refine mul_le_mul_of_nonneg_right ?_ hk_nn
      by_cases hb : p.2 ∈ Set.Icc bu_min bu_max
      · rw [Set.indicator_of_mem hb]; exact (hM_bd p.2 hb).trans (le_max_right 0 M_bd)
      · rw [Set.indicator_of_notMem hb, norm_zero]; exact hM_nn
    have h2d_h : Integrable
        (fun p : ℝ × ℝ => deriv (deriv h) (s * p.1 + t * p.2) * diagDensity a_vec B p.1 p.2)
        (volume.prod volume) := by
      let K_rect : Set (ℝ × ℝ) := Set.Icc a_min a_max ×ˢ Set.Icc b_min b_max
      have hd2_h_cont : ContinuousOn (fun p : ℝ × ℝ => deriv (deriv h) (s * p.1 + t * p.2)) K_rect := by
        have hc : ContinuousOn (deriv (deriv h)) I :=
          ((hh.deriv_of_isOpen hI (m := 1) (by norm_num)).deriv_of_isOpen hI (m := 0) (by norm_num)).continuousOn
        exact hc.comp ((continuous_const.mul continuous_fst).add
          (continuous_const.mul continuous_snd)).continuousOn (fun p hp => hsub p.1 hp.1 p.2 hp.2)
      obtain ⟨M_bd, hM_bd⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hd2_h_cont
      have hM_nn : 0 ≤ max 0 M_bd := le_max_left 0 M_bd
      have hind_meas : Measurable (K_rect.indicator fun p : ℝ × ℝ => deriv (deriv h) (s * p.1 + t * p.2)) :=
        measurable_indicator_of_continuousOn (measurableSet_Icc.prod measurableSet_Icc) hd2_h_cont
      have heq_fn : (fun p : ℝ × ℝ => deriv (deriv h) (s * p.1 + t * p.2) * diagDensity a_vec B p.1 p.2) =
          fun p => K_rect.indicator (fun q : ℝ × ℝ => deriv (deriv h) (s * q.1 + t * q.2)) p *
            diagDensity a_vec B p.1 p.2 := by
        ext p
        by_cases hp : p ∈ K_rect
        · simp [Set.indicator_of_mem hp]
        · simp [Set.indicator_of_notMem hp, diagDensity_support a_vec hB ha_bd hb_bd p.1 p.2 hp]
      rw [heq_fn]
      refine Integrable.mono' (hk_int2d.const_mul (max 0 M_bd))
        (hind_meas.mul (measurable_diagDensity a_vec B)).aestronglyMeasurable
        (Filter.Eventually.of_forall fun p => ?_)
      rw [norm_mul]
      have hk_nn := diagDensity_nonneg a_vec B p.1 p.2
      rw [Real.norm_of_nonneg hk_nn]
      refine mul_le_mul_of_nonneg_right ?_ hk_nn
      by_cases hp : p ∈ K_rect
      · rw [Set.indicator_of_mem hp]; exact (hM_bd p hp).trans (le_max_right 0 M_bd)
      · rw [Set.indicator_of_notMem hp, norm_zero]; exact hM_nn
    have hptwise : ∀ a b : ℝ,
        deriv (deriv g) (b + u * a) * diagDensity a_vec B_u a (b + u * a) =
        t ^ 2 * (deriv (deriv h) (s * a + t * b) * diagDensity a_vec B a b) := by
      intro a b
      rw [diagDensity_shear_inv a_vec B u a b]
      by_cases hab : (a, b) ∈ Set.Icc a_min a_max ×ˢ Set.Icc b_min b_max
      · have hbu_mem : b + u * a ∈ Set.Icc bu_min bu_max := by
          have h1 := hu_a_bd a hab.1
          constructor <;> dsimp only [bu_min, bu_max] <;> linarith [hab.2.1, hab.2.2]
        rw [hdg2 (b + u * a) (hIu_sub hbu_mem)]
        have harg : t * (b + u * a) = s * a + t * b := by
          have htu : t * u = s := mul_div_cancel₀ s ht
          calc t * (b + u * a) = (t * u) * a + t * b := by ring
            _ = s * a + t * b := by rw [htu]
        rw [harg]; ring
      · rw [diagDensity_support a_vec hB ha_bd hb_bd a b hab, mul_zero, mul_zero, mul_zero]
    change (∫ p : ℝ × ℝ, deriv (deriv g) p.2 * diagDensity a_vec B_u p.1 p.2 ∂(volume.prod volume)) =
      t ^ 2 * ∫ p : ℝ × ℝ, deriv (deriv h) (s * p.1 + t * p.2) * diagDensity a_vec B p.1 p.2 ∂(volume.prod volume)
    rw [MeasureTheory.integral_prod _ h2d_gu, MeasureTheory.integral_prod _ h2d_h,
      ← MeasureTheory.integral_const_mul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun a => ?_)
    dsimp only
    rw [← MeasureTheory.integral_add_right_eq_self
      (fun b : ℝ => deriv (deriv g) b * diagDensity a_vec B_u a b) (u * a)]
    simp_rw [hptwise a]
    rw [MeasureTheory.integral_const_mul]

end PinchingInternal

/-- Main Theorem (Appendix A of Saturnboots 2026 / Dinh--Le--Vuong):
Every pair of Hermitian matrices `A, B` of size `d > 0` admits a `PinchingData`
supported on `[specMin A, specMax A] × [specMin B, specMax B]`. -/
theorem exists_pinching_data {d : ℕ} (hd : 0 < d) (A B : Mat d)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    Nonempty (PinchingData A B (specMin hd hA) (specMax hd hA) (specMin hd hB) (specMax hd hB)) := by
  obtain ⟨U, a_vec, d_vec, hA_diag, hB_pinch, ha_bounds, hd_bounds⟩ :=
    PinchingInternal.exists_pinching_basis hd hA hB
  set B' : Mat d := star U.val * B * U.val
  have hB' : B'.IsHermitian := by
    change B'ᴴ = B'
    dsimp only [B']
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB.eq]
    simp only [← Matrix.star_eq_conjTranspose, star_star, Matrix.mul_assoc]
  have hB'_cp : B'.charpoly = B.charpoly := by
    have hUU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
    calc B'.charpoly = (star U.val * (B * U.val)).charpoly := by simp only [B', Matrix.mul_assoc]
      _ = (B * U.val * star U.val).charpoly := Matrix.charpoly_mul_comm _ _
      _ = B.charpoly := by rw [Matrix.mul_assoc, hUU, Matrix.mul_one]
  have hb'_bd : ∀ j : Fin d, specMin hd hB ≤ hB'.eigenvalues j ∧ hB'.eigenvalues j ≤ specMax hd hB := by
    intro j
    have hmem : (hB'.eigenvalues j : ℂ) ∈ B.charpoly.roots := by
      rw [← hB'_cp, PinchingInternal.hermitian_charpoly_eq_prod hB',
        Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)]
      simp only [Polynomial.roots_X_sub_C, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ,
        Multiset.mem_singleton, true_and]
      exact ⟨j, rfl⟩
    rw [PinchingInternal.hermitian_charpoly_eq_prod hB,
      Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun _ _ => Polynomial.X_sub_C_ne_zero _)] at hmem
    simp only [Polynomial.roots_X_sub_C, Multiset.mem_bind, Finset.mem_val, Finset.mem_univ,
      Multiset.mem_singleton, true_and] at hmem
    rcases hmem with ⟨k, hk⟩
    have heq : hB'.eigenvalues j = hB.eigenvalues k := Complex.ofReal_injective hk
    rw [heq]
    exact ⟨specMin_le_eigenvalues hd hB k, eigenvalues_le_specMax hd hB k⟩
  obtain ⟨_, hk_int⟩ := PinchingInternal.diagDensity_marginal_and_integrable a_vec d_vec hB' hB_pinch
    ha_bounds hb'_bd
  refine ⟨{
    U := U
    a_vec := a_vec
    d_vec := d_vec
    hA_diag := hA_diag
    hd_diag := fun i => by simpa [B'] using hB_pinch i i rfl
    ha_bounds := ha_bounds
    hd_bounds := hd_bounds
    k := fun p => PinchingInternal.diagDensity a_vec B' p.1 p.2
    hk_nonneg := fun p => PinchingInternal.diagDensity_nonneg a_vec B' p.1 p.2
    hk_support := fun p hp => PinchingInternal.diagDensity_support a_vec hB' ha_bounds hb'_bd p.1 p.2 hp
    hk_integrable := hk_int
    hpinch := fun s t I h hI hsub hh => by
      set A_diag : Mat d := Matrix.diagonal (fun i => (a_vec i : ℂ))
      have hconj : s • A + t • B = U.val * (s • A_diag + t • B') * star U.val := by
        have hUU : U.val * star U.val = 1 := Unitary.coe_mul_star_self U
        have hB_eq : B = U.val * B' * star U.val := by
          calc B = 1 * B * 1 := by simp
            _ = (U.val * star U.val) * B * (U.val * star U.val) := by rw [hUU]
            _ = U.val * B' * star U.val := by simp only [B', Matrix.mul_assoc]
        rw [hA_diag, hB_eq, Matrix.mul_add, Matrix.add_mul]
        simp only [Matrix.smul_mul, Matrix.mul_smul, A_diag]
      have hM1 : (s • A + t • B).IsHermitian := by
        change (s • A + t • B)ᴴ = _
        have hs1 : s • A = (s : ℂ) • A := by ext i j; simp [Matrix.smul_apply, Complex.real_smul]
        have ht1 : t • B = (t : ℂ) • B := by ext i j; simp [Matrix.smul_apply, Complex.real_smul]
        rw [hs1, ht1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          hA.eq, hB.eq]
        simp
      have hM2 : (s • A_diag + t • B').IsHermitian := by
        change (s • A_diag + t • B')ᴴ = _
        have hs1 : s • A_diag = (s : ℂ) • A_diag := by ext i j; simp [Matrix.smul_apply, Complex.real_smul]
        have ht1 : t • B' = (t : ℂ) • B' := by ext i j; simp [Matrix.smul_apply, Complex.real_smul]
        have hAd : A_diagᴴ = A_diag := by
          ext i j; simp [A_diag, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
          by_cases hij : j = i
          · subst hij; simp
          · have : i ≠ j := Ne.symm hij; simp [hij, this]
        rw [hs1, ht1, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
          hAd, hB'.eq]
        simp
      have hcp_eq : (s • A + t • B).charpoly = (s • A_diag + t • B').charpoly := by
        calc (s • A + t • B).charpoly
            = (U.val * ((s • A_diag + t • B') * star U.val)).charpoly := by
                rw [hconj, Matrix.mul_assoc]
          _ = ((s • A_diag + t • B') * star U.val * U.val).charpoly := Matrix.charpoly_mul_comm _ _
          _ = (s • A_diag + t • B').charpoly := by
                rw [Matrix.mul_assoc, Unitary.coe_star_mul_self U, Matrix.mul_one]
      rw [PinchingInternal.trace_cfc_re_eq_of_charpoly_eq hM1 hM2 hcp_eq h]
      exact PinchingInternal.pinching_formula_general hd a_vec d_vec hB' hB_pinch
        ha_bounds hd_bounds hb'_bd s t hI hsub hh
  }⟩

end Conjectures.QuantumProblems.BmvWordLower
end
