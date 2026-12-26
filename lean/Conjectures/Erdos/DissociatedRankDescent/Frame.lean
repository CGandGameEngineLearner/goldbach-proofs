import Mathlib

namespace RankDescent

open Finset Module Submodule

private theorem greedy_card {ι E : Type} [AddCommGroup E] [Module ℝ E]
    {B : Finset ι} {v : ι → E} (hB : LinearIndepOn ℝ v B) :
    B.card = finrank ℝ (span ℝ (v '' (B : Set ι))) := by
  rw [Set.image_eq_range]
  exact (Fintype.card_coe B).symm.trans (finrank_span_eq_card (b := fun i : B => v i) hB).symm

/-- Below the cutoff `u`, the greedy basis collects at least its proportional
share of the total weighted savings `u - q i`. -/
private theorem greedy_cutoff {ι E : Type} [AddCommGroup E] [Module ℝ E]
    (S : Finset ι) (v : ι → E) (w q : ι → ℝ) (r C : ℝ)
    (hbal : ∀ A ⊆ S, r * (∑ i ∈ A, w i) ≤
      C * (finrank ℝ (span ℝ (v '' (A : Set ι))) : ℝ))
    (A : Finset ι) (hA : A ⊆ S) (u : ℝ) (hu : ∀ i ∈ A, q i ≤ u) :
    ∃ B ⊆ A, LinearIndepOn ℝ v B ∧
      span ℝ (v '' (B : Set ι)) = span ℝ (v '' (A : Set ι)) ∧
      C * (∑ i ∈ B, (q i - u)) ≤ r * ∑ i ∈ A, w i * (q i - u) := by
  classical
  induction A using Finset.strongInductionOn generalizing u with
  | _ A ih =>
    rcases A.eq_empty_or_nonempty with h | h
    · subst A
      exact ⟨∅, Subset.rfl, by simp, rfl, by simp⟩
    obtain ⟨a, ha, hmax⟩ := A.exists_max_image q h
    have he : A.erase a ⊆ A := erase_subset _ _
    obtain ⟨D, hD, hI, hP, hcost⟩ :=
      ih (A.erase a) (erase_ssubset ha) (he.trans hA) (q a) (fun i hi => hmax i (he hi))
    have hspan : span ℝ (v '' (A : Set ι)) = span ℝ (insert (v a) (v '' (D : Set ι))) := by
      calc
        _ = span ℝ (insert (v a) (v '' (↑(A.erase a) : Set ι))) := by
          rw [← Set.image_insert_eq, ← coe_insert, insert_erase ha]
        _ = _ := by rw [span_insert, span_insert, hP]
    -- The new candidate has zero cost at the current cutoff.
    have hstep : ∃ B ⊆ A, LinearIndepOn ℝ v B ∧
        span ℝ (v '' (B : Set ι)) = span ℝ (v '' (A : Set ι)) ∧
        C * (∑ i ∈ B, (q i - q a)) ≤ r * ∑ i ∈ A, w i * (q i - q a) := by
      have hsum : (∑ i ∈ A, w i * (q i - q a)) =
          ∑ i ∈ A.erase a, w i * (q i - q a) := by
        rw [← add_sum_erase A _ ha]
        simp
      rw [hsum, hspan]
      by_cases hd : v a ∈ span ℝ (v '' (D : Set ι))
      · exact ⟨D, hD.trans he, hI, (span_insert_eq_span hd).symm, hcost⟩
      · have hn : a ∉ D := fun h => (notMem_erase a A) (hD h)
        refine ⟨insert a D, insert_subset ha (hD.trans he), ?_, ?_, ?_⟩
        · rw [coe_insert]
          exact hI.insert hd
        · rw [coe_insert, Set.image_insert_eq]
        · simpa [Finset.sum_insert hn] using hcost
    obtain ⟨B, hB, hBI, hBP, hprice⟩ := hstep
    refine ⟨B, hB, hBI, hBP, ?_⟩
    -- Raising the cutoff preserves the bound by the rank inequality for A.
    have hmass := hbal A hA
    rw [← hBP, ← greedy_card hBI] at hmass
    have hraise := mul_le_mul_of_nonneg_right hmass (sub_nonneg.mpr (hu a ha))
    simp only [mul_sub, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.sum_mul]
      at hprice ⊢
    linarith only [hprice, hraise]

theorem greedy_basis {ι E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (S : Finset ι) (v : ι → E) (w : ι → ℕ) (q : ι → ℝ)
    (hspan : Submodule.span ℝ (v '' (S : Set ι)) = ⊤)
    (hbal : ∀ A ⊆ S, (∑ i ∈ A, w i) * Module.finrank ℝ E ≤
      (∑ i ∈ S, w i) * Module.finrank ℝ (Submodule.span ℝ (v '' (A : Set ι)))) :
    ∃ B ⊆ S, LinearIndependent ℝ (fun i : B => v i) ∧ B.card = Module.finrank ℝ E ∧
      ((∑ i ∈ S, w i : ℕ) : ℝ) * (∑ i ∈ B, q i) ≤
        (Module.finrank ℝ E : ℝ) * ∑ i ∈ S, (w i : ℝ) * q i := by
  have hm : ∀ A ⊆ S, (finrank ℝ E : ℝ) * (∑ i ∈ A, (w i : ℝ)) ≤
      ((∑ i ∈ S, w i : ℕ) : ℝ) * (finrank ℝ (span ℝ (v '' (A : Set ι))) : ℝ) := by
    intro A hA
    rw [mul_comm]
    exact_mod_cast hbal A hA
  have hu : ∀ i ∈ S, q i ≤ ∑ j ∈ S, |q j| := fun i hi =>
    (le_abs_self (q i)).trans (single_le_sum (f := fun j => |q j|) (fun j _ => abs_nonneg _) hi)
  obtain ⟨B, hB, hBI, hBP, hcost⟩ :=
    greedy_cutoff S v (fun i => (w i : ℝ)) q _ _ hm S Subset.rfl _ hu
  have hcard : B.card = finrank ℝ E := by
    rw [greedy_card hBI, hBP, hspan, finrank_top]
  refine ⟨B, hB, hBI, hcard, ?_⟩
  have hw : (∑ i ∈ S, (w i : ℝ)) = ((∑ i ∈ S, w i : ℕ) : ℝ) := by norm_cast
  simp only [mul_sub, sum_sub_distrib, sum_const, nsmul_eq_mul, ← Finset.sum_mul, hcard, hw]
    at hcost
  linarith only [hcost]

end RankDescent

open Finset

namespace RankDescent

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Continuity of the coordinate determinant gives a bound uniform in
the endomorphism, for a fixed basis. -/
private theorem basis_bound {κ : Type} [Fintype κ] (b : Module.Basis κ ℝ E) :
    ∃ C : ℝ, 0 < C ∧ ∀ F : E →ₗ[ℝ] E, C * |LinearMap.det F| ≤ ∏ i, ‖F (b i)‖ := by
  classical
  let D : ContinuousMultilinearMap ℝ (fun _ : κ => E) ℝ :=
    ⟨b.det.toMultilinearMap, b.continuous_toMatrix.matrix_det⟩
  obtain ⟨K, hk, h⟩ := D.bound
  refine ⟨K⁻¹, inv_pos.mpr hk, fun F => (inv_mul_le_iff₀ hk).mpr ?_⟩
  have hF := h (F ∘ b)
  change ‖b.det (F ∘ b)‖ ≤ K * ∏ i, ‖F (b i)‖ at hF
  rwa [b.det_comp, b.det_self, mul_one, Real.norm_eq_abs] at hF

/-- A common positive lower bound for the volume of every basis drawn
from a finite family, also valid after any linear change of variables. -/
theorem volume_floor {ι E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (S : Finset ι) (v : ι → E) :
    ∃ C : ℝ, 0 < C ∧ ∀ B ⊆ S, LinearIndependent ℝ (fun i : B => v i) →
      B.card = Module.finrank ℝ E →
      ∀ F : E →ₗ[ℝ] E, C * |LinearMap.det F| ≤ ∏ i ∈ B, ‖F (v i)‖ := by
  classical
  have hB (B : Finset ι) :
      ∃ C : ℝ, 0 < C ∧ (LinearIndependent ℝ (fun i : B => v i) →
        B.card = Module.finrank ℝ E →
        ∀ F : E →ₗ[ℝ] E, C * |LinearMap.det F| ≤ ∏ i ∈ B, ‖F (v i)‖) := by
    by_cases hb : LinearIndependent ℝ (fun i : B => v i) ∧ B.card = Module.finrank ℝ E
    · have hsp := Submodule.eq_top_of_finrank_eq
        ((finrank_span_eq_card hb.1).trans ((Fintype.card_coe B).trans hb.2))
      obtain ⟨C, hc, h⟩ := basis_bound (Module.Basis.mk hb.1 hsp.ge)
      refine ⟨C, hc, fun _ _ F => ?_⟩
      rw [← prod_attach B (fun i => ‖F (v i)‖)]
      simpa only [Module.Basis.mk_apply, Finset.attach_eq_univ] using h F
    · exact ⟨1, one_pos, fun h₁ h₂ => (hb ⟨h₁, h₂⟩).elim⟩
  choose C hC h using hB
  obtain ⟨A, _, hmin⟩ := S.powerset.exists_min_image C
    ⟨∅, mem_powerset.mpr (empty_subset S)⟩
  refine ⟨C A, hC A, fun B hsub hi hc F => ?_⟩
  exact (mul_le_mul_of_nonneg_right (hmin B (mem_powerset.mpr hsub)) (abs_nonneg _)).trans
    (h B hi hc F)

end RankDescent

/-!
# Squeezing one direction in a finite real inner product space

A determinant-normalized product of lengths decreases by a fixed factor
if the weighted mean of squares in a unit direction exceeds its
isotropic value by a fixed positive amount.
-/

namespace RankDescent

open Finset
open scoped RealInnerProductSpace

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- A determinant identity for a rank-one perturbation. -/
theorem det_perturb (φ : E →ₗ[ℝ] ℝ) (z : E) :
    LinearMap.det (LinearMap.id + φ.smulRight z) = 1 + φ z := by
  classical
  let b := Module.finBasis ℝ E
  rw [← LinearMap.det_toMatrix b, map_add, LinearMap.toMatrix_id]
  have h : LinearMap.toMatrix b b (φ.smulRight z) =
      Matrix.replicateCol Unit (fun i => b.repr z i) *
        Matrix.replicateRow Unit (fun i => φ (b i)) := by
    ext i j
    simp [LinearMap.toMatrix_apply, Matrix.mul_apply, mul_comm]
  rw [h, Matrix.det_one_add_replicateCol_mul_replicateRow]
  have e := congrArg φ (b.sum_repr z)
  rw [map_sum] at e
  simp only [map_smul, smul_eq_mul] at e
  simp only [dotProduct]
  congr 1
  rw [← e]
  exact sum_congr rfl fun _ _ => mul_comm _ _

/-- Shrink the projection on the unit vector by the fraction t. -/
noncomputable def squeeze (x : E) (t : ℝ) : E →ₗ[ℝ] E :=
  LinearMap.id + (innerSL ℝ x).toLinearMap.smulRight ((-t) • x)

theorem squeeze_det {x : E} (hx : ‖x‖ = 1) (t : ℝ) :
    LinearMap.det (squeeze x t) = 1 - t := by
  rw [squeeze, det_perturb]
  simp [real_inner_smul_right, hx, sub_eq_add_neg]

omit [FiniteDimensional ℝ E] in
theorem squeeze_norm {x : E} (hx : ‖x‖ = 1) (y : E) (t : ℝ) :
    ‖squeeze x t y‖ ^ 2 = ‖y‖ ^ 2 - (2*t - t^2) * ⟪x,y⟫ ^ 2 := by
  simp only [squeeze, LinearMap.add_apply, LinearMap.id_apply, LinearMap.smulRight_apply,
    ContinuousLinearMap.coe_coe, innerSL_apply_apply]
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right]
  simp only [real_inner_self_eq_norm_sq, hx, real_inner_comm y x]
  ring

noncomputable def radial (y : E) : E := ‖y‖⁻¹ • y

omit [FiniteDimensional ℝ E] in
theorem radial_norm {y : E} (hy : y ≠ 0) : ‖radial y‖ = 1 := by
  simp [radial, norm_smul, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy)]

theorem map_ne_zero {F : E →ₗ[ℝ] E} (hF : LinearMap.det F ≠ 0)
    {y : E} (hy : y ≠ 0) : F y ≠ 0 := by
  intro hz
  apply hy
  apply (LinearMap.equivOfDetNeZero F hF).injective
  exact hz.trans (map_zero F).symm

theorem log_squeeze {x y : E} (hx : ‖x‖ = 1) (hy : y ≠ 0)
    {t : ℝ} (ht : t < 1) :
    2 * (Real.log ‖squeeze x t y‖ - Real.log ‖y‖) ≤
      -(2*t - t^2) * ⟪x,radial y⟫^2 := by
  have hD : LinearMap.det (squeeze x t) ≠ 0 := by
    rw [squeeze_det hx]
    exact (sub_pos.mpr ht).ne'
  have hu : radial y ≠ 0 := norm_pos_iff.mp (by rw [radial_norm hy]; norm_num)
  have hn := norm_pos_iff.mpr (map_ne_zero hD hu)
  have h := Real.log_le_sub_one_of_pos (pow_pos hn 2)
  rw [Real.log_pow, squeeze_norm hx, radial_norm hy] at h
  have h' : ‖squeeze x t (radial y)‖ =
      ‖y‖⁻¹ * ‖squeeze x t y‖ := by simp [radial, norm_smul]
  rw [h', Real.log_mul (inv_ne_zero (norm_ne_zero_iff.mpr hy))
    (norm_ne_zero_iff.mpr (map_ne_zero hD hy)), Real.log_inv] at h
  push_cast at h
  linarith

private lemma neg_log_bound {t : ℝ} (h : 0 < t) (ht : t ≤ 1/2) :
    -2 * Real.log (1 - t) ≤ 2*t + 4*t^2 := by
  have hn : 0 < 1 - t := by linarith
  have p := Real.log_le_sub_one_of_pos (inv_pos.mpr hn)
  rw [Real.log_inv] at p
  have hq : (1-t)⁻¹ ≤ 1 + t + 2*t^2 := by
    rw [inv_le_iff_one_le_mul₀ hn]
    nlinarith [mul_nonneg (sq_nonneg t) (show 0 ≤ 1-2*t by linarith)]
  linarith

private lemma descent_params {M ε : ℝ} (hm : 0 ≤ M) (he : 0 < ε) :
    ∃ t : ℝ, 0 < t ∧ t < 1 ∧
      -(2*t-t^2) * (M+ε) - 2*M * Real.log (1-t) ≤ -(t*ε) := by
  let t := ε / (5*M + 2*ε)
  have hp : 0 < 5*M + 2*ε := by positivity
  have ht : 0 < t := by unfold t; positivity
  have hte : t * (5*M + 2*ε) = ε := div_mul_cancel₀ _ hp.ne'
  have ht' : t ≤ 1/2 := by
    unfold t
    rw [div_le_iff₀ hp]
    linarith
  refine ⟨t,ht,by linarith,?_⟩
  have hlog := mul_le_mul_of_nonneg_left (neg_log_bound ht ht') hm
  nlinarith [congrArg (fun z : ℝ => t * z) hte, mul_nonneg (sq_nonneg t) he.le]

variable {ι : Type}

/-- Logarithmic distortion of a finite weighted configuration. -/
noncomputable def cost (S : Finset ι) (v : ι → E) (w : ι → ℕ) (F : E →ₗ[ℝ] E) : ℝ :=
  2 * ((Module.finrank ℝ E : ℝ) * (∑ i ∈ S, (w i : ℝ) * Real.log ‖F (v i)‖)
    - (∑ i ∈ S, (w i : ℝ)) * Real.log (LinearMap.det F))

private lemma cost_bound (S : Finset ι) (v : ι → E) (w : ι → ℕ)
    (hv : ∀ i ∈ S, v i ≠ 0)
    {F : E →ₗ[ℝ] E} (hF : LinearMap.det F ≠ 0)
    {x : E} (hx : ‖x‖ = 1) {t : ℝ} (ht : t < 1) :
    cost S v w ((squeeze x t).comp F) - cost S v w F ≤
      -(2*t - t^2) * ((Module.finrank ℝ E : ℝ) *
        ∑ i ∈ S, (w i : ℝ) * ⟪x, radial (F (v i))⟫^2)
      - 2 * (∑ i ∈ S, (w i : ℝ)) * Real.log (1-t) := by
  have hsum :
      2 * ((∑ i ∈ S, (w i : ℝ) * Real.log ‖squeeze x t (F (v i))‖) -
        ∑ i ∈ S, (w i : ℝ) * Real.log ‖F (v i)‖) ≤
      -(2*t - t^2) * ∑ i ∈ S, (w i : ℝ) * ⟪x, radial (F (v i))⟫^2 := by
    rw [← sum_sub_distrib, mul_sum, mul_sum]
    refine sum_le_sum fun i hi => ?_
    have h := log_squeeze hx (map_ne_zero hF (hv i hi)) ht
    linarith [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (α := ℝ) (w i))]
  unfold cost
  rw [LinearMap.det_comp, squeeze_det hx, Real.log_mul (sub_pos.mpr ht).ne' hF]
  simp only [LinearMap.comp_apply]
  linarith [mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) (Module.finrank ℝ E))]

/-- A lower bound on distortion suffices for radial normalization.
The tolerance is absolute and independent of the test direction. -/
theorem squeeze_to_frame (S : Finset ι) (v : ι → E) (w : ι → ℕ)
    (hv : ∀ i ∈ S, v i ≠ 0)
    (hb : ∃ c : ℝ, ∀ F : E →ₗ[ℝ] E, LinearMap.det F ≠ 0 → c ≤ cost S v w F)
    {ε : ℝ} (he : 0 < ε) :
    ∃ F : E →ₗ[ℝ] E, LinearMap.det F ≠ 0 ∧
      ∀ x : E, ‖x‖ = 1 →
        (Module.finrank ℝ E : ℝ) * (∑ i ∈ S, (w i : ℝ) * ⟪x, radial (F (v i))⟫^2)
        ≤ (∑ i ∈ S, (w i : ℝ)) + ε := by
  let M := ∑ i ∈ S, (w i : ℝ)
  have hm : 0 ≤ M := by unfold M; positivity
  obtain ⟨t,ht,hu,hd⟩ := descent_params hm he
  let C := {c : ℝ | ∃ F : E →ₗ[ℝ] E, LinearMap.det F ≠ 0 ∧ cost S v w F = c}
  have hc : C.Nonempty := ⟨_, LinearMap.id, by simp, rfl⟩
  obtain ⟨c,hc'⟩ := hb
  have hC : BddBelow C := by
    refine ⟨c,?_⟩
    rintro _ ⟨F,hF,rfl⟩
    exact hc' F hF
  obtain ⟨_,⟨F,hF,rfl⟩,hf⟩ := exists_lt_of_csInf_lt hc
    (lt_add_of_pos_right (sInf C) (mul_pos ht he))
  refine ⟨F,hF,?_⟩
  intro x hx
  by_contra! hbad
  have hm' : -(2*t-t^2) ≤ 0 := by nlinarith
  have hbig := mul_le_mul_of_nonpos_left hbad.le hm'
  have hstep := cost_bound S v w hv hF hx hu
  have hD : LinearMap.det (squeeze x t) ≠ 0 := by
    rw [squeeze_det hx]
    exact (sub_pos.mpr hu).ne'
  have hlow : sInf C ≤ cost S v w ((squeeze x t).comp F) :=
    csInf_le hC ⟨_, by rw [LinearMap.det_comp]; exact mul_ne_zero hD hF, rfl⟩
  unfold M at hd
  linarith

theorem cost_floor (S : Finset ι) (v : ι → E) (w : ι → ℕ)
    (hv : ∀ i ∈ S, v i ≠ 0)
    (hspan : Submodule.span ℝ (v '' (S : Set ι)) = ⊤)
    (hbal : ∀ A ⊆ S, (∑ i ∈ A, w i) * Module.finrank ℝ E ≤
      (∑ i ∈ S, w i) * Module.finrank ℝ (Submodule.span ℝ (v '' (A : Set ι)))) :
    ∃ c : ℝ, ∀ F : E →ₗ[ℝ] E, LinearMap.det F ≠ 0 → c ≤ cost S v w F := by
  obtain ⟨C, hC, hvol⟩ := volume_floor S v
  refine ⟨2 * (∑ i ∈ S, (w i : ℝ)) * Real.log C, ?_⟩
  intro F hF
  obtain ⟨B,hB,hi,hb,hq⟩ := greedy_basis S v w (fun i => Real.log ‖F (v i)‖) hspan hbal
  have hv' : ∀ i ∈ B, ‖F (v i)‖ ≠ 0 :=
    fun i h => norm_ne_zero_iff.mpr (map_ne_zero hF (hv i (hB h)))
  have hlog := Real.log_le_log (mul_pos hC (abs_pos.mpr hF)) (hvol B hB hi hb F)
  rw [Real.log_mul hC.ne' (abs_pos.mpr hF).ne', Real.log_abs, Real.log_prod hv'] at hlog
  have hw : (0 : ℝ) ≤ ∑ i ∈ S, (w i : ℝ) := by positivity
  rw [Nat.cast_sum] at hq
  unfold cost
  linarith [mul_le_mul_of_nonneg_left hlog hw]

/-- A radial normalization with arbitrary absolute tolerance, including
configurations on the boundary of the density condition. -/
theorem radial_frame (S : Finset ι) (v : ι → E) (w : ι → ℕ)
    (hv : ∀ i ∈ S, v i ≠ 0)
    (hspan : Submodule.span ℝ (v '' (S : Set ι)) = ⊤)
    (hbal : ∀ A ⊆ S, (∑ i ∈ A, w i) * Module.finrank ℝ E ≤
      (∑ i ∈ S, w i) * Module.finrank ℝ (Submodule.span ℝ (v '' (A : Set ι))))
    {ε : ℝ} (he : 0 < ε) :
    ∃ F : E →ₗ[ℝ] E, LinearMap.det F ≠ 0 ∧
      ∀ x : E, ‖x‖ = 1 →
        (Module.finrank ℝ E : ℝ) * (∑ i ∈ S, (w i : ℝ) * ⟪x, radial (F (v i))⟫^2)
        ≤ (∑ i ∈ S, (w i : ℝ)) + ε :=
  squeeze_to_frame S v w hv (cost_floor S v w hv hspan hbal) he

end RankDescent
