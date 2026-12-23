import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti

section BaysSec_5




 



















































 

public section

open MeasureTheory Measure Set Metric ENNReal
open scoped Real


 
 noncomputable def gaussDensity {E : Type*} [NormedAddCommGroup E] (x : E) :
    ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-π * ‖x‖ ^ 2))

theorem gaussDensity_def {E : Type*} [NormedAddCommGroup E] (x : E) :
    gaussDensity x = ENNReal.ofReal (Real.exp (-π * ‖x‖ ^ 2)) := rfl

@[simp]
theorem gaussDensity_zero {E : Type*} [NormedAddCommGroup E] : gaussDensity (0 : E) = 1 := by
  rw [gaussDensity_def, norm_zero]
  norm_num


theorem measurable_gaussDensity {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] : Measurable (gaussDensity : E → ℝ≥0∞) := by
  unfold gaussDensity; fun_prop

theorem gaussDensity_le_one {E : Type*} [NormedAddCommGroup E] (x : E) : gaussDensity x ≤ 1 := by
  rw [gaussDensity, ← ENNReal.ofReal_one]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [Real.exp_le_one_iff]
  nlinarith [Real.pi_pos, sq_nonneg ‖x‖]

theorem gaussDensity_neg {E : Type*} [NormedAddCommGroup E] (x : E) :
    gaussDensity (-x) = gaussDensity x := by
  rw [gaussDensity, gaussDensity, norm_neg]



 
theorem lintegral_eq_lintegral_sphere {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] (f : E → ℝ≥0∞) :
    ∫⁻ x, f x ∂μ =
      ∫⁻ p : sphere (0 : E) 1 × Ioi (0 : ℝ), f ((p.2 : ℝ) • (p.1 : E))
        ∂(μ.toSphere.prod (Measure.volumeIoiPow (Module.finrank ℝ E - 1))) := by
  have h1 : ∫⁻ x, f x ∂μ = ∫⁻ x : ({(0 : E)}ᶜ : Set E), f x.1 ∂(μ.comap (↑)) := by
    rw [lintegral_subtype_comap (measurableSet_singleton _).compl, restrict_compl_singleton]
  rw [h1, ← (μ.measurePreserving_homeomorphUnitSphereProd).lintegral_comp_emb
      (Homeomorph.measurableEmbedding _) (fun p => f ((p.2 : ℝ) • (p.1 : E)))]
  refine lintegral_congr fun x => ?_
  have hx : (x : E) ≠ 0 := x.2
  have hn : (0 : ℝ) < ‖(x : E)‖ := by simpa using hx
  rw [homeomorphUnitSphereProd_apply_snd_coe, homeomorphUnitSphereProd_apply_fst_coe, smul_smul,
    mul_inv_cancel₀ hn.ne', one_smul]

 
theorem lintegral_eq_lintegral_sphere' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    (μ : Measure E) [μ.IsAddHaarMeasure] {f : E → ℝ≥0∞} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ =
      ∫⁻ u : sphere (0 : E) 1, ∫⁻ r : Ioi (0 : ℝ), f ((r : ℝ) • (u : E))
        ∂(Measure.volumeIoiPow (Module.finrank ℝ E - 1)) ∂μ.toSphere := by
  rw [lintegral_eq_lintegral_sphere μ f, lintegral_prod]
  exact (hf.comp (by fun_prop)).aemeasurable


 
theorem lintegral_gaussian_pi (ι : Type*) [Fintype ι] :
    ∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (-π * ∑ i, (y i) ^ 2)) = 1 := by
  have hprod : ∀ y : ι → ℝ, Real.exp (-π * ∑ i, (y i) ^ 2) = ∏ i, Real.exp (-π * (y i) ^ 2) := by
    intro y
    rw [← Real.exp_sum, Finset.mul_sum]
  have hint : Integrable (fun y : ι → ℝ => ∏ i, Real.exp (-π * (y i) ^ 2)) :=
    Integrable.fintype_prod (f := fun _ : ι => fun t : ℝ => Real.exp (-Real.pi * t ^ 2)) (fun _ => integrable_exp_neg_mul_sq Real.pi_pos)
  have hone : (∫ t : ℝ, Real.exp (-π * t ^ 2)) = 1 := by
    rw [integral_gaussian, div_self Real.pi_ne_zero, Real.sqrt_one]
  have hval : ∫ y : ι → ℝ, ∏ i, Real.exp (-π * (y i) ^ 2) = 1 := by
    rw [integral_fintype_prod_volume_eq_pow (fun t : ℝ => Real.exp (-π * t ^ 2)), hone, one_pow]
  calc ∫⁻ y : ι → ℝ, ENNReal.ofReal (Real.exp (-π * ∑ i, (y i) ^ 2))
      = ∫⁻ y : ι → ℝ, ENNReal.ofReal (∏ i, Real.exp (-π * (y i) ^ 2)) :=
        lintegral_congr fun y => by rw [hprod]
    _ = ENNReal.ofReal (∫ y : ι → ℝ, ∏ i, Real.exp (-π * (y i) ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hint
          (.of_forall fun _ => Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le)).symm
    _ = 1 := by rw [hval, ENNReal.ofReal_one]

theorem lintegral_gaussDensity_euclidean (ι : Type*) [Fintype ι] :
    ∫⁻ x : EuclideanSpace ℝ ι, gaussDensity x = 1 := by
  have hm : Measurable fun y : ι → ℝ => ENNReal.ofReal (Real.exp (-π * ∑ i, (y i) ^ 2)) := by
    fun_prop
  rw [← lintegral_gaussian_pi ι, ← (PiLp.volume_preserving_ofLp ι).lintegral_comp hm]
  refine lintegral_congr fun x => ?_
  rw [gaussDensity, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp


 
theorem lintegral_gaussDensity_eq_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    ∫⁻ x : E, gaussDensity x = 1 := by
  have hm : Measurable (gaussDensity : EuclideanSpace ℝ (Fin (Module.finrank ℝ E)) → ℝ≥0∞) := by
    unfold gaussDensity; fun_prop
  rw [← lintegral_gaussDensity_euclidean (Fin (Module.finrank ℝ E)),
    ← (stdOrthonormalBasis ℝ E).measurePreserving_repr.lintegral_comp hm]
  exact lintegral_congr fun x => by
    rw [gaussDensity, gaussDensity, (stdOrthonormalBasis ℝ E).repr.norm_map]


 
 noncomputable def unitVolumeRadius (E : Type*) [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] : ℝ :=
  (volume (ball (0 : E) 1)).toReal ^ (-(1 / (Module.finrank ℝ E : ℝ)))

section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [MeasurableSpace E]
  [BorelSpace E] [FiniteDimensional ℝ E]

theorem volume_ball_one_pos : 0 < (volume (ball (0 : E) 1)).toReal :=
  ENNReal.toReal_pos (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne

theorem unitVolumeRadius_pos : 0 < unitVolumeRadius E :=
  Real.rpow_pos_of_pos volume_ball_one_pos _

 
theorem volume_closedBall_unitVolumeRadius :
    volume (closedBall (0 : E) (unitVolumeRadius E)) = 1 := by
  rcases subsingleton_or_nontrivial E with hE | hE
  · have h1 : closedBall (0 : E) (unitVolumeRadius E) = univ := by
      ext x; simp [Subsingleton.elim x (0 : E), unitVolumeRadius_pos.le]
    have hg : ∀ x : E, gaussDensity x = 1 := fun x => by
      rw [Subsingleton.elim x (0 : E), gaussDensity_zero]
    calc volume (closedBall (0 : E) (unitVolumeRadius E)) = ∫⁻ _ : E, 1 := by
          rw [lintegral_one, h1]
      _ = ∫⁻ x : E, gaussDensity x := lintegral_congr fun x => (hg x).symm
      _ = 1 := lintegral_gaussDensity_eq_one
  have hv : 0 < (volume (ball (0 : E) 1)).toReal := volume_ball_one_pos
  have hn : (0 : ℝ) < (Module.finrank ℝ E : ℝ) := by
    exact_mod_cast Module.finrank_pos (R := ℝ) (M := E)
  rw [Measure.addHaar_closedBall volume 0 unitVolumeRadius_pos.le, unitVolumeRadius,
    ← Real.rpow_natCast ((volume (ball (0 : E) 1)).toReal ^ (-(1 / (Module.finrank ℝ E : ℝ))))
      (Module.finrank ℝ E),
    ← Real.rpow_mul hv.le,
    show -(1 / (Module.finrank ℝ E : ℝ)) * (Module.finrank ℝ E : ℝ) = -1 by field_simp,
    Real.rpow_neg_one, ENNReal.ofReal_inv_of_pos hv,
    ENNReal.ofReal_toReal measure_ball_lt_top.ne,
    ENNReal.inv_mul_cancel (measure_ball_pos volume 0 one_pos).ne' measure_ball_lt_top.ne]

end
end
end BaysSec_5

section BaysSec_6




 
















































 

public section

noncomputable section

namespace ZLattice

open Module MeasureTheory Matrix Real

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (L : Submodule ℤ E) [DiscreteTopology L] [IsZLattice ℝ L]
  {κ : Type*} [Fintype κ] [DecidableEq κ]



 
theorem covolume_eq_abs_det_orthonormalBasis (b : Basis κ ℤ L) (o : OrthonormalBasis κ ℝ E) :
    covolume L = |(o.toBasis.toMatrix ((↑) ∘ b)).det| := by
  have hfd : (volume : Measure E).real (ZSpan.fundamentalDomain o.toBasis) = 1 := by
    rw [measureReal_congr (ZSpan.fundamentalDomain_ae_parallelepiped o.toBasis volume)]
    simp [measureReal_def, o.volume_parallelepiped]
  rw [covolume_eq_det_mul_measureReal L volume b o.toBasis, hfd, mul_one, Basis.det_apply]

 
theorem covolume_sq_eq_det_gram (b : Basis κ ℤ L) :
    covolume L ^ 2 = (Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E)).det := by
  have hcard : Fintype.card κ = finrank ℝ E :=
    (finrank_eq_card_basis (b.ofZLatticeBasis ℝ L)).symm
  let o : OrthonormalBasis κ ℝ E :=
    (stdOrthonormalBasis ℝ E).reindex (Fintype.equivFinOfCardEq hcard).symm
  have hG : (Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E))
      = (o.toBasis.toMatrix ((↑) ∘ b))ᵀ * o.toBasis.toMatrix ((↑) ∘ b) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, Basis.toMatrix_apply, Function.comp_apply,
      OrthonormalBasis.coe_toBasis_repr_apply, OrthonormalBasis.repr_apply_apply, Matrix.of_apply]
    rw [← o.sum_inner_mul_inner (b i : E) (b j : E)]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [real_inner_comm]
  rw [hG, covolume_eq_abs_det_orthonormalBasis L b o, Matrix.det_mul, Matrix.det_transpose, ← sq,
    sq_abs]

 
theorem covolume_eq_sqrt_det_gram (b : Basis κ ℤ L) :
    covolume L = √((Matrix.of fun i j ↦ inner ℝ (b i : E) (b j : E)).det) := by
  rw [← covolume_sq_eq_det_gram L b, Real.sqrt_sq (covolume_pos L volume).le]

section Comp

omit [MeasurableSpace E] [BorelSpace E]

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in




 
theorem det_gram_of_inner (f : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] E) (b : Basis κ ℝ E)
    (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (A x) y) :
    (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j))).det
      = A.det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det := by
  classical
  set M := LinearMap.toMatrix b b A with hM
  have key : (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j)))
      = Mᵀ * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)) := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [Matrix.of_apply, Matrix.transpose_apply]
    rw [h (b i) (b j), ← b.sum_repr (A (b i)), sum_inner]
    exact Finset.sum_congr rfl fun l _ ↦ by
      rw [real_inner_smul_left, hM, LinearMap.toMatrix_apply]
  rw [key, Matrix.det_mul, Matrix.det_transpose, hM, LinearMap.det_toMatrix]

 
theorem det_gram_comp (f : E →ₗ[ℝ] F) (b : Basis κ ℝ E) :
    (Matrix.of fun i j ↦ inner ℝ (f (b i)) (f (b j))).det
      = (LinearMap.adjoint f ∘ₗ f).det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det :=
  det_gram_of_inner f _ b fun x y ↦ by simp [LinearMap.adjoint_inner_left]

variable [MeasurableSpace F] [BorelSpace F]

omit [FiniteDimensional ℝ E] in





 
theorem covolume_sq_eq_det_gram_comp {W : Submodule ℝ F} (L : Submodule ℤ ↥W)
    [DiscreteTopology L] [IsZLattice ℝ L] (c : Basis κ ℤ L) (f : E →ₗ[ℝ] F) (A : E →ₗ[ℝ] E)
    (b : Basis κ ℝ E) (h : ∀ x y, inner ℝ (f x) (f y) = inner ℝ (A x) y)
    (hc : ∀ i, ((c i : ↥W) : F) = f (b i)) :
    covolume L ^ 2 = A.det * (Matrix.of fun i j ↦ inner ℝ (b i) (b j)).det := by
  rw [covolume_sq_eq_det_gram L c, ← det_gram_of_inner f A b h]
  refine congrArg Matrix.det (Matrix.ext fun i j ↦ ?_)
  simp only [Matrix.of_apply]
  rw [← hc i, ← hc j]
  exact rfl

end Comp

end ZLattice

end

end
end BaysSec_6

section BaysSec_7




 






























 

public section

open Module Matrix

 
theorem Algebra.norm_prod {R : Type*} [CommRing R] {A B : Type*} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] [Module.Free R A] [Module.Finite R A] [Module.Free R B]
    [Module.Finite R B] (x : A × B) :
    Algebra.norm R x = Algebra.norm R x.1 * Algebra.norm R x.2 := by
  have h : (LinearMap.mul R (A × B)) x
      = LinearMap.prodMap (LinearMap.mul R A x.1) (LinearMap.mul R B x.2) :=
    LinearMap.ext fun _ ↦ rfl
  rw [Algebra.norm_apply, Algebra.norm_apply, Algebra.norm_apply, show
    (Algebra.lmul R (A × B)) x = (LinearMap.mul R (A × B)) x from rfl, h, LinearMap.det_prodMap]
  rfl

 
theorem Algebra.norm_pi {R : Type*} [CommRing R] {η : Type*} [Fintype η]
    {A : Type*} [CommRing A] [Algebra R A] [Module.Free R A] [Module.Finite R A]
    (x : η → A) : Algebra.norm R x = ∏ i, Algebra.norm R (x i) := by
  classical
  set b := Module.Free.chooseBasis R A with hb
  set B := Pi.basis (fun _ : η ↦ b) with hB
  set e : ((_ : η) × Module.Free.ChooseBasisIndex R A) ≃
      (Module.Free.ChooseBasisIndex R A × η) :=
    (Equiv.sigmaEquivProd η _).trans (Equiv.prodComm η _) with he
  have key : Algebra.leftMulMatrix B x
      = (Matrix.blockDiagonal (fun i ↦ Algebra.leftMulMatrix b (x i))).submatrix e e := by
    ext ⟨i, k⟩ ⟨j, l⟩
    rw [Algebra.leftMulMatrix_apply, Algebra.toMatrix_lmul' B x]
    simp only [Matrix.submatrix_apply, he, Equiv.trans_apply, Equiv.sigmaEquivProd_apply,
      Equiv.prodComm_apply, Prod.swap_prod_mk, Matrix.blockDiagonal_apply]
    rw [hB, Pi.basis_apply, Pi.basis_repr]
    by_cases h : i = j
    · subst h
      simp only [Pi.mul_apply, Pi.single_eq_same, Algebra.leftMulMatrix_apply,
        Algebra.toMatrix_lmul', ite_true]
    · simp [h]
  rw [Algebra.norm_eq_matrix_det B, key, Matrix.det_submatrix_equiv_self,
    Matrix.det_blockDiagonal]
  exact Finset.prod_congr rfl fun i _ ↦ (Algebra.norm_eq_matrix_det b (x i)).symm

end
end BaysSec_7

section BaysSec_8




 






























































 

public section

namespace Height


 
private lemma bp8_pair_eq_comp {α ι : Type*} (x : ι → α) (i j : ι) : ![x i, x j] = x ∘ ![i, j] := by
  funext k
  fin_cases k <;> rfl

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]






 
lemma mulHeight₁_div_le_mulHeight (x : ι → K) (i j : ι) :
    mulHeight₁ (x i / x j) ≤ mulHeight x := by
  rw [mulHeight₁_div_eq_mulHeight, bp8_pair_eq_comp]
  exact mulHeight_comp_le _ x

 
lemma logHeight₁_div_le_logHeight (x : ι → K) (i j : ι) :
    logHeight₁ (x i / x j) ≤ logHeight x := by
  rw [logHeight₁_div_eq_logHeight, bp8_pair_eq_comp]
  exact logHeight_comp_le _ x

end Height

namespace Projectivization

open Height

section Rep

variable {K : Type*} [Field K] {ι : Type*}







 
lemma exists_rep_apply_eq_one_of_ne_zero (x : Projectivization K (ι → K)) {i : ι}
    (hi : x.rep i ≠ 0) :
    ∃ (v : ι → K) (hv : v ≠ 0), v i = 1 ∧ (∀ j, v j = x.rep j / x.rep i) ∧ mk K v hv = x := by
  refine ⟨(x.rep i)⁻¹ • x.rep, smul_ne_zero (inv_ne_zero hi) x.rep_ne_zero,
    inv_mul_cancel₀ hi, fun j ↦ (div_eq_inv_mul _ _).symm, ?_⟩
  conv_rhs => rw [← x.mk_rep]
  exact (mk_eq_mk_iff' K _ _ _ x.rep_ne_zero).mpr ⟨_, rfl⟩



 
lemma exists_rep_apply_eq_one (x : Projectivization K (ι → K)) :
    ∃ (v : ι → K) (hv : v ≠ 0) (i : ι), v i = 1 ∧ (∀ j, v j = x.rep j / x.rep i) ∧
      mk K v hv = x :=
  let ⟨i, hi⟩ := Function.ne_iff.mp x.rep_ne_zero
  let ⟨v, hv, h1, hratio, hmk⟩ := exists_rep_apply_eq_one_of_ne_zero x hi
  ⟨v, hv, i, h1, hratio, hmk⟩

end Rep

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι : Type*} [Finite ι]
variable [Northcott (mulHeight₁ (K := K))]






 
theorem finite_setOfPred_mulHeight_le (B : ℝ) :
    {x : Projectivization K (ι → K) | mulHeight x ≤ B}.Finite := by
  have hpi : {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B}.Finite :=
    (Set.Finite.pi fun _ : ι ↦ Northcott.finite_le (h := mulHeight₁ (K := K)) B).subset
      fun v hv i _ ↦ hv i
  have hsub : (Subtype.val ⁻¹' {v : ι → K | ∀ i, mulHeight₁ (v i) ≤ B} :
      Set {w : ι → K // w ≠ 0}).Finite :=
    hpi.preimage Subtype.val_injective.injOn
  refine (hsub.image (mk' K)).subset ?_
  rintro x hx
  obtain ⟨v, hv, i₀, hi₀, -, rfl⟩ := exists_rep_apply_eq_one x
  refine ⟨⟨v, hv⟩, fun i ↦ ?_, rfl⟩
  have h := mulHeight₁_div_le_mulHeight v i i₀
  rw [hi₀, div_one] at h
  exact h.trans (by rwa [← mulHeight_mk hv])


 
instance instNorthcottMulHeight : Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOfPred_mulHeight_le



 
instance instNorthcottLogHeight : Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from
    funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ fun B ↦
    bddAbove_def.mpr ⟨Real.exp B, fun _ ↦ Real.le_exp_of_log_le⟩

 
theorem finite_setOfPred_logHeight_le (B : ℝ) :
    {x : Projectivization K (ι → K) | logHeight x ≤ B}.Finite :=
  Northcott.finite_le B






 

section Examples




 
example : {x : Fin 2 → ℚ | Height.mulHeight x ≤ 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ ((n : ℚ) + 1) • (1 : Fin 2 → ℚ)) (fun m n h ↦ ?_) fun n ↦ ?_
  · simpa using congrFun h 0
  · have hn : ((n : ℚ) + 1) ≠ 0 := by positivity
    simp [Height.mulHeight_smul_eq_mulHeight _ hn]



 
example : (Set.univ : Set (Projectivization ℚ (Fin 2 → ℚ))).Infinite := by
  have hne (n : ℕ) : ![(n : ℚ), 1] ≠ 0 := by simp
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ mk ℚ ![(n : ℚ), 1] (hne n)) (fun m n h ↦ ?_) fun _ ↦ Set.mem_univ _
  rw [mk_eq_mk_iff'] at h
  obtain ⟨a, ha⟩ := h
  have h1 : a = 1 := by simpa using congrFun ha 1
  subst h1
  have h0 : (n : ℚ) = m := by simpa using congrFun ha 0
  exact_mod_cast h0.symm



 
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι] :
    Northcott (mulHeight (K := K) (ι := ι)) ∧ Northcott (logHeight (K := K) (ι := ι)) :=
  ⟨inferInstance, inferInstance⟩

end Examples

end Projectivization

end
end BaysSec_8

section BaysSec_9




 











































































 

public section

open Module

section LinearIndependent

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]


 
theorem linearIndependent_fin1 {f : Fin 1 → V} : LinearIndependent K f ↔ f 0 ≠ 0 :=
  linearIndependent_unique_iff

end LinearIndependent

namespace exteriorPower


 
private lemma bp9_ofFinEmbEquiv_symm_fin {k : ℕ} (s : Set.powersetCard (Fin k) k) :
    ⇑(Set.powersetCard.ofFinEmbEquiv.symm s) = (id : Fin k → Fin k) := by
  have hs : (s : Finset (Fin k)) = Finset.univ := Finset.eq_univ_of_card _ (by simp)
  rw [Set.powersetCard.ofFinEmbEquiv_symm_apply]
  exact (Finset.orderEmbOfFin_unique _ (fun x ↦ hs ▸ Finset.mem_univ x) strictMono_id).symm

section Field

variable {K E : Type*} [Field K] [AddCommGroup E] [Module K E] {k : ℕ}

 
theorem ιMulti_ne_zero {v : Fin k → E} (hv : LinearIndependent K v) : ιMulti K k v ≠ 0 := by
  have h := (ιMulti_family_linearIndependent_field k hv).ne_zero
    (⟨Finset.univ, by simp⟩ : Set.powersetCard (Fin k) k)
  rwa [ιMulti_family, bp9_ofFinEmbEquiv_symm_fin, Function.comp_id] at h

 
theorem ιMulti_eq_zero_iff (v : Fin k → E) : ιMulti K k v = 0 ↔ ¬ LinearIndependent K v :=
  ⟨fun h hv ↦ ιMulti_ne_zero hv h, AlternatingMap.map_linearDependent _ v⟩


 
theorem ιMulti_snoc_eq_zero_iff {v : Fin k → E} (hv : LinearIndependent K v) (x : E) :
    ιMulti K (k + 1) (Fin.snoc v x) = 0 ↔ x ∈ Submodule.span K (Set.range v) := by
  rw [ιMulti_eq_zero_iff, linearIndependent_finSnoc]
  simp [hv]

end Field

section Snoc

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {k : ℕ}

 
theorem coe_ιMulti_snoc (v : Fin k → M) (x : M) :
    ((ιMulti R (k + 1) (Fin.snoc v x) : ⋀[R]^(k + 1) M) : ExteriorAlgebra R M)
      = (ιMulti R k v : ExteriorAlgebra R M) * ExteriorAlgebra.ι R x := by
  have hap : Fin.append v ![x] = Fin.snoc v x := by
    rw [Fin.append_right_eq_snoc]
    simp
  rw [ιMulti_apply_coe, ιMulti_apply_coe, ← hap, ← ExteriorAlgebra.ιMulti_mul_ιMulti]
  simp [ExteriorAlgebra.ιMulti_apply]


 
theorem ιMulti_snoc_smul {c : R} {v w : Fin k → M} (h : ιMulti R k v = c • ιMulti R k w) (x : M) :
    ιMulti R (k + 1) (Fin.snoc v x) = c • ιMulti R (k + 1) (Fin.snoc w x) := by
  apply Subtype.val_injective
  rw [coe_ιMulti_snoc, SetLike.val_smul, coe_ιMulti_snoc, h, SetLike.val_smul, smul_mul_assoc]

end Snoc

section Plucker

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι]



 
 noncomputable def plucker (k : ℕ) (v : Fin k → (ι → R)) : Set.powersetCard ι k → R :=
  ((Pi.basisFun R ι).exteriorPower k).equivFun (ιMulti R k v)



 
theorem plucker_apply (k : ℕ) (v : Fin k → (ι → R)) (s : Set.powersetCard ι k) :
    plucker k v s = (Matrix.of fun i j ↦ v i (Set.powersetCard.ofFinEmbEquiv.symm s j)).det := by
  rw [plucker, Basis.equivFun_apply, basis_repr_apply, ιMultiDual_apply_ιMulti]
  simp


 
theorem plucker_comp_ringHom {S : Type*} [CommRing S] (f : R →+* S) (k : ℕ)
    (v : Fin k → (ι → R)) :
    plucker k (fun l ↦ f ∘ v l) = f ∘ plucker k v := by
  funext s
  rw [Function.comp_apply, plucker_apply, plucker_apply, RingHom.map_det]
  rfl

 
@[simp] theorem plucker_zero (v : Fin 0 → (ι → R)) : plucker 0 v = 1 := by
  funext s
  rw [plucker_apply, Matrix.det_fin_zero, Pi.one_apply]


 
theorem plucker_one_ofSingleton (x : ι → R) (i : ι) :
    plucker 1 ![x] (Set.powersetCard.ofSingleton i) = x i := by
  rw [plucker_apply, Matrix.det_fin_one]
  simp [Set.powersetCard.ofSingleton, Set.powersetCard.ofFinEmbEquiv_symm_apply]


 
theorem plucker_one_comp (x : ι → R) : plucker 1 ![x] ∘ Set.powersetCard.ofSingleton = x :=
  funext (plucker_one_ofSingleton x)

 
theorem plucker_fin_eq_det {n : ℕ} (v : Fin n → (Fin n → R)) (s : Set.powersetCard (Fin n) n) :
    plucker n v s = (Matrix.of v).det := by
  rw [plucker_apply, bp9_ofFinEmbEquiv_symm_fin]
  rfl


 
theorem plucker_eq_smul_iff (k : ℕ) (c : R) (v w : Fin k → (ι → R)) :
    plucker k v = c • plucker k w ↔ ιMulti R k v = c • ιMulti R k w := by
  rw [plucker, plucker, ← map_smul]
  exact (LinearEquiv.injective _).eq_iff




 
theorem plucker_smul (k : ℕ) (c : Fin k → R) (v : Fin k → (ι → R))
    (s : Set.powersetCard ι k) :
    plucker k (fun i ↦ c i • v i) s = (∏ i, c i) * plucker k v s := by
  rw [plucker, plucker,
    show ((ιMulti R k) fun i ↦ c i • v i) = (∏ i, c i) • (ιMulti R k) v from
      MultilinearMap.map_smul_univ (ιMulti R k).toMultilinearMap c v]
  simp

variable {K : Type*} [Field K] {k : ℕ} {v : Fin k → (ι → K)}


 
theorem plucker_eq_zero_iff (k : ℕ) (v : Fin k → (ι → K)) :
    plucker k v = 0 ↔ ¬ LinearIndependent K v := by
  rw [← ιMulti_eq_zero_iff (K := K) v, plucker,
    map_eq_zero_iff _ (LinearEquiv.injective _)]

 
theorem plucker_ne_zero (hv : LinearIndependent K v) : plucker k v ≠ 0 :=
  fun h ↦ (plucker_eq_zero_iff k v).1 h hv

 
theorem plucker_one_ne_zero {x : ι → K} (hx : x ≠ 0) : plucker 1 ![x] ≠ 0 :=
  plucker_ne_zero (linearIndependent_fin1.2 (by simpa using hx))

end Plucker

end exteriorPower

namespace Submodule

open exteriorPower

section Basis

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] {κ : Type*}
  {V : Submodule R M}

 
theorem linearIndependent_coe_basis (b : Basis κ R V) : LinearIndependent R fun i ↦ ((b i : M)) :=
  b.linearIndependent.map' V.subtype V.ker_subtype

 
theorem span_range_coe_basis (b : Basis κ R V) :
    Submodule.span R (Set.range fun i ↦ ((b i : M))) = V := by
  rw [show (fun i ↦ ((b i : M))) = V.subtype ∘ ⇑b from rfl, Set.range_comp, ← Submodule.map_span,
    b.span_eq, Submodule.map_top, Submodule.range_subtype]

end Basis

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}
  {V : Submodule K (ι → K)}


 
private lemma bp9_exists_plucker_eq_smul (hV : finrank K V = k) (b b' : Basis (Fin k) K V) :
    ∃ c : K, plucker k (fun i ↦ ((b' i : ι → K))) = c • plucker k fun i ↦ ((b i : ι → K)) := by
  have h1 : finrank K (⋀[K]^k V) = 1 := by rw [exteriorPower.finrank_eq, hV, Nat.choose_self]
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_ne_zero' (ιMulti K k ⇑b)
    (ιMulti_ne_zero b.linearIndependent)).1 h1 (ιMulti K k ⇑b')
  refine ⟨c, (plucker_eq_smul_iff ..).2 ?_⟩
  have := congrArg (exteriorPower.map k V.subtype) hc
  rwa [map_smul, map_apply_ιMulti, map_apply_ιMulti, eq_comm] at this




 
 noncomputable def pluckerPoint (V : Submodule K (ι → K)) (hV : finrank K V = k) :
    Projectivization K (Set.powersetCard ι k → K) :=
  Projectivization.mk K (plucker k fun i ↦ (((finBasisOfFinrankEq K V hV) i : ι → K)))
    (plucker_ne_zero (linearIndependent_coe_basis _))

 
theorem pluckerPoint_eq_mk (hV : finrank K V = k) (b : Basis (Fin k) K V)
    (hb : plucker k (fun i ↦ ((b i : ι → K))) ≠ 0) :
    pluckerPoint V hV = Projectivization.mk K (plucker k fun i ↦ ((b i : ι → K))) hb := by
  obtain ⟨c, hc⟩ := bp9_exists_plucker_eq_smul hV b (finBasisOfFinrankEq K V hV)
  refine ((Projectivization.mk_eq_mk_iff' K _ _ _ hb).2 ⟨c, hc.symm⟩)


 
theorem pluckerPoint_span_range {v : Fin k → (ι → K)} (hv : LinearIndependent K v)
    (hV : finrank K (Submodule.span K (Set.range v)) = k) :
    pluckerPoint (Submodule.span K (Set.range v)) hV =
      Projectivization.mk K (plucker k v) (plucker_ne_zero hv) := by
  have hfun : (fun i ↦ ((Basis.span hv i : ι → K))) = v :=
    funext fun i ↦ congrArg Subtype.val (Basis.span_apply hv i)
  rw [pluckerPoint_eq_mk hV (Basis.span hv) (by rw [hfun]; exact plucker_ne_zero hv)]
  simp only [hfun]

 
theorem pluckerPoint_congr {V W : Submodule K (ι → K)} (h : V = W) (hV : finrank K V = k)
    (hW : finrank K W = k) : pluckerPoint V hV = pluckerPoint W hW := by
  subst h
  rfl



 
theorem pluckerPoint_span_singleton {x : ι → K} (hx : x ≠ 0)
    (hV : finrank K (Submodule.span K {x}) = 1) :
    pluckerPoint (Submodule.span K {x}) hV =
      Projectivization.mk K (plucker 1 ![x]) (plucker_one_ne_zero hx) := by
  have hr : Submodule.span K (Set.range ![x]) = Submodule.span K {x} := by simp
  have hV' : finrank K (Submodule.span K (Set.range ![x])) = 1 := by rw [hr]; exact hV
  rw [← pluckerPoint_congr hr hV' hV]
  exact pluckerPoint_span_range (linearIndependent_fin1.2 (by simpa using hx)) hV'



 
theorem pluckerPoint_injective (k : ℕ) :
    Function.Injective fun V : {V : Submodule K (ι → K) // finrank K V = k} ↦
      pluckerPoint V.1 V.2 := by
  rintro ⟨V, hV⟩ ⟨W, hW⟩ h
  set v : Fin k → (ι → K) := fun i ↦ (((finBasisOfFinrankEq K V hV) i : ι → K)) with hvdef
  set w : Fin k → (ι → K) := fun i ↦ (((finBasisOfFinrankEq K W hW) i : ι → K)) with hwdef
  have hv : LinearIndependent K v := linearIndependent_coe_basis _
  have hw : LinearIndependent K w := linearIndependent_coe_basis _
  simp only [pluckerPoint, Projectivization.mk_eq_mk_iff'] at h
  obtain ⟨c, hc⟩ := h
  have hcw : ιMulti K k v = c • ιMulti K k w := (plucker_eq_smul_iff ..).1 hc.symm
  have hc0 : c ≠ 0 := by
    rintro rfl
    exact ιMulti_ne_zero hv (by simpa using hcw)
  have hVs : V = Submodule.span K (Set.range v) := (span_range_coe_basis _).symm
  have hWs : W = Submodule.span K (Set.range w) := (span_range_coe_basis _).symm
  refine Subtype.ext ?_
  change V = W
  rw [hVs, hWs]
  refine Submodule.ext fun x ↦ ?_
  rw [← ιMulti_snoc_eq_zero_iff hv, ← ιMulti_snoc_eq_zero_iff hw, ιMulti_snoc_smul hcw x,
    smul_eq_zero, or_iff_right hc0]

end Submodule

section Examples

open Submodule exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]


 
example (hV : finrank K (⊥ : Submodule K (ι → K)) = 0) :
    pluckerPoint (⊥ : Submodule K (ι → K)) hV =
      Projectivization.mk K 1 fun h ↦ one_ne_zero (congrFun h ⟨∅, by simp⟩) := by
  simp [pluckerPoint]

 
example : plucker 1 ![(![1, 3] : Fin 2 → ℚ)] (Set.powersetCard.ofSingleton 0) = 1 ∧
    plucker 1 ![(![1, 3] : Fin 2 → ℚ)] (Set.powersetCard.ofSingleton 1) = 3 := by
  constructor <;> rw [plucker_one_ofSingleton] <;> norm_num

 
example : plucker 2 ![(![1, 2] : Fin 2 → ℚ), ![3, 4]] ⟨Finset.univ, by simp⟩ = -2 := by
  rw [plucker_fin_eq_det, Matrix.det_fin_two_of]
  norm_num

end Examples
end
end BaysSec_9

section BaysSec_10




 


















































































 

public section

open MeasureTheory Set Pointwise



 
theorem ENNReal.geom_mean_le_arith_mean2_weighted_real {w₁ w₂ : ℝ} (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂)
    (hw : w₁ + w₂ = 1) (p₁ p₂ : ENNReal) :
    p₁ ^ w₁ * p₂ ^ w₂ ≤ ENNReal.ofReal w₁ * p₁ + ENNReal.ofReal w₂ * p₂ := by
  rcases eq_or_lt_of_le hw₁ with hz | hpos₁
  · have h₂ : w₂ = 1 := by rw [← hw, ← hz, zero_add]
    rw [← hz, h₂]
    simp
  rcases eq_or_lt_of_le hw₂ with hz | hpos₂
  · have h₁ : w₁ = 1 := by rw [← hw, ← hz, add_zero]
    rw [← hz, h₁]
    simp
  have hc₁ : ENNReal.ofReal w₁ ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos₁]
  have hc₂ : ENNReal.ofReal w₂ ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr hpos₂]
  rcases eq_or_ne p₁ ⊤ with hp | hp
  · rw [hp]
    simp [ENNReal.mul_top hc₁]
  rcases eq_or_ne p₂ ⊤ with hp' | hp'
  · rw [hp']
    simp [ENNReal.mul_top hc₂]
  lift p₁ to NNReal using hp
  lift p₂ to NNReal using hp'
  have e₁ : (w₁.toNNReal : ℝ) = w₁ := Real.coe_toNNReal w₁ hw₁
  have e₂ : (w₂.toNNReal : ℝ) = w₂ := Real.coe_toNNReal w₂ hw₂
  have hsum : w₁.toNNReal + w₂.toNNReal = 1 := by
    apply NNReal.coe_injective
    push_cast [e₁, e₂]
    exact hw
  have hmain := NNReal.geom_mean_le_arith_mean2_weighted w₁.toNNReal w₂.toNNReal p₁ p₂ hsum
  rw [← ENNReal.coe_rpow_of_nonneg _ hw₁, ← ENNReal.coe_rpow_of_nonneg _ hw₂]
  calc ((p₁ ^ w₁ : NNReal) : ENNReal) * ((p₂ ^ w₂ : NNReal) : ENNReal)
      = ((p₁ ^ w₁ * p₂ ^ w₂ : NNReal) : ENNReal) := (ENNReal.coe_mul _ _).symm
    _ ≤ ((w₁.toNNReal * p₁ + w₂.toNNReal * p₂ : NNReal) : ENNReal) := by
        rw [ENNReal.coe_le_coe]
        calc p₁ ^ w₁ * p₂ ^ w₂
            = p₁ ^ (w₁.toNNReal : ℝ) * p₂ ^ (w₂.toNNReal : ℝ) := by rw [e₁, e₂]
          _ ≤ w₁.toNNReal * p₁ + w₂.toNNReal * p₂ := hmain
    _ = ENNReal.ofReal w₁ * p₁ + ENNReal.ofReal w₂ * p₂ := by
        rw [ENNReal.coe_add, ENNReal.coe_mul, ENNReal.coe_mul]
        rfl


 
theorem ENNReal.iSup_rpow {ι : Sort*} (u : ι → ENNReal) {p : ℝ} (hp : 0 < p) :
    (⨆ i, u i) ^ p = ⨆ i, u i ^ p := by
  have h := (ENNReal.orderIsoRpow p hp).map_iSup u
  simp only [ENNReal.orderIsoRpow_apply] at h
  exact h


 
private theorem bp10_Real_volume_add_volume_le_volume_add_of_isCompact {s t : Set ℝ} (hs : IsCompact s)
    (ht : IsCompact t) (hsne : s.Nonempty) (htne : t.Nonempty) :
    volume s + volume t ≤ volume (s + t) := by
  set a := sSup s with hadef
  set b := sInf t with hbdef
  have ha : a ∈ s := hs.sSup_mem hsne
  have hb : b ∈ t := ht.sInf_mem htne
  set A : Set ℝ := (· + b) '' s with hA
  set B : Set ℝ := (a + ·) '' t with hB
  have hBm : MeasurableSet B := (ht.image (by fun_prop)).measurableSet
  have hAsub : A ⊆ s + t := by rintro _ ⟨u, hu, rfl⟩; exact Set.add_mem_add hu hb
  have hBsub : B ⊆ s + t := by rintro _ ⟨v, hv, rfl⟩; exact Set.add_mem_add ha hv
  have hinter : A ∩ B ⊆ {a + b} := by
    rintro x ⟨⟨u, hu, rfl⟩, ⟨v, hv, hx⟩⟩
    have hx' : a + v = u + b := hx
    have h1 : u ≤ a := le_csSup hs.bddAbove hu
    have h2 : b ≤ v := csInf_le ht.bddBelow hv
    change u + b = a + b
    linarith
  have h0 : volume (A ∩ B) = 0 := measure_mono_null hinter (measure_singleton _)
  have hvol : volume (A ∪ B) + volume (A ∩ B) = volume A + volume B :=
    measure_union_add_inter A hBm
  have hAv : volume A = volume s := by simp [hA]
  have hBv : volume B = volume t := by simp [hB]
  calc volume s + volume t = volume A + volume B := by rw [hAv, hBv]
    _ = volume (A ∪ B) := by rw [← hvol, h0, add_zero]
    _ ≤ volume (s + t) := measure_mono (union_subset hAsub hBsub)



 
theorem Real.volume_add_volume_le_volume_add {s t : Set ℝ} (hs : MeasurableSet s)
    (ht : MeasurableSet t) (hsne : s.Nonempty) (htne : t.Nonempty) :
    volume s + volume t ≤ volume (s + t) := by
  obtain ⟨x₀, hx₀⟩ := hsne
  obtain ⟨y₀, hy₀⟩ := htne
  rcases eq_or_ne (volume (s + t)) ⊤ with hst | hst
  · simp [hst]
  have hsv : volume s ≠ ⊤ := by
    intro h
    refine hst (top_le_iff.mp ?_)
    have hle : volume ((· + y₀) '' s) ≤ volume (s + t) :=
      measure_mono (by rintro _ ⟨u, hu, rfl⟩; exact Set.add_mem_add hu hy₀)
    simpa [h] using hle
  have htv : volume t ≠ ⊤ := by
    intro h
    refine hst (top_le_iff.mp ?_)
    have hle : volume ((x₀ + ·) '' t) ≤ volume (s + t) :=
      measure_mono (by rintro _ ⟨v, hv, rfl⟩; exact Set.add_mem_add hx₀ hv)
    simpa [h] using hle
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hhalf : (ε : ENNReal) / 2 ≠ 0 := by simp [ENNReal.div_eq_zero_iff, hε.ne']
  obtain ⟨K, hKs, hKc, hK⟩ := hs.exists_isCompact_lt_add hsv hhalf
  obtain ⟨L, hLt, hLc, hL⟩ := ht.exists_isCompact_lt_add htv hhalf
  set K' : Set ℝ := insert x₀ K with hK'
  set L' : Set ℝ := insert y₀ L with hL'
  have hKK' : volume K ≤ volume K' := measure_mono (Set.subset_insert _ _)
  have hLL' : volume L ≤ volume L' := measure_mono (Set.subset_insert _ _)
  have hcomp := bp10_Real_volume_add_volume_le_volume_add_of_isCompact (hKc.insert x₀) (hLc.insert y₀)
    ⟨x₀, Set.mem_insert _ _⟩ ⟨y₀, Set.mem_insert _ _⟩
  have hsub : K' + L' ⊆ s + t :=
    Set.add_subset_add (Set.insert_subset hx₀ hKs) (Set.insert_subset hy₀ hLt)
  calc volume s + volume t ≤ (volume K + (ε : ENNReal) / 2) + (volume L + (ε : ENNReal) / 2) := add_le_add hK.le hL.le
    _ = (volume K + volume L) + ((ε : ENNReal) / 2 + (ε : ENNReal) / 2) := by ring
    _ ≤ (volume K' + volume L') + (ε : ENNReal) := by
        rw [ENNReal.add_halves]
        exact add_le_add (add_le_add hKK' hLL') le_rfl
    _ ≤ volume (K' + L') + (ε : ENNReal) := add_le_add hcomp le_rfl
    _ ≤ volume (s + t) + (ε : ENNReal) := add_le_add (measure_mono hsub) le_rfl


 
private theorem bp10_Real_volume_setOf_ofReal_lt (c : ENNReal) :
    volume {t : ℝ | 0 < t ∧ ENNReal.ofReal t < c} = c := by
  rcases eq_or_ne c ⊤ with hc | hc
  · subst hc
    have h : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < ⊤} = Ioi (0 : ℝ) := by
      ext t; simp [ENNReal.ofReal_lt_top]
    rw [h, Real.volume_Ioi]
  · have h : {t : ℝ | 0 < t ∧ ENNReal.ofReal t < c} = Ioo 0 c.toReal := by
      ext t
      constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1.le hc).mp h2⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, (ENNReal.ofReal_lt_iff_lt_toReal h1.le hc).mpr h2⟩
    rw [h, Real.volume_Ioo, sub_zero, ENNReal.ofReal_toReal hc]



 
theorem MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt {α : Type*} [MeasurableSpace α]
    (μ : Measure α) [SFinite μ] {f : α → ENNReal} (hf : Measurable f) :
    ∫⁻ x, f x ∂μ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
  have hS : MeasurableSet {p : α × ℝ | 0 < p.2 ∧ ENNReal.ofReal p.2 < f p.1} :=
    by measurability
  set F : α → ℝ → ENNReal := fun x t =>
    Set.indicator {p : α × ℝ | 0 < p.2 ∧ ENNReal.ofReal p.2 < f p.1} 1 (x, t) with hF
  have hFm : Measurable (Function.uncurry F) := measurable_one.indicator hS
  have h1 : ∀ x, ∫⁻ t, F x t = f x := by
    intro x
    have he : (fun t => F x t) = Set.indicator {t : ℝ | 0 < t ∧ ENNReal.ofReal t < f x} 1 := by
      ext t; simp [hF, Set.indicator_apply]
    have hm : MeasurableSet {t : ℝ | 0 < t ∧ ENNReal.ofReal t < f x} :=
      by measurability
    rw [he, lintegral_indicator_one hm, bp10_Real_volume_setOf_ofReal_lt]
  have h2 : ∀ t : ℝ, 0 < t → ∫⁻ x, F x t ∂μ = μ {x | ENNReal.ofReal t < f x} := by
    intro t ht
    have he : (fun x => F x t) = Set.indicator {x | ENNReal.ofReal t < f x} 1 := by
      ext x; simp [hF, Set.indicator_apply, ht]
    rw [he, lintegral_indicator_one (measurableSet_lt measurable_const hf)]
  have h3 : ∀ t : ℝ, t ≤ 0 → ∫⁻ x, F x t ∂μ = 0 := by
    intro t ht
    have he : (fun x => F x t) = fun _ => (0 : ENNReal) := by
      ext x; simp [hF, Set.indicator_apply, not_lt.mpr ht]
    rw [he, lintegral_zero]
  calc ∫⁻ x, f x ∂μ = ∫⁻ x, (∫⁻ t, F x t) ∂μ := by simp_rw [h1]
    _ = ∫⁻ t, (∫⁻ x, F x t ∂μ) := lintegral_lintegral_swap hFm.aemeasurable
    _ = ∫⁻ t in Ioi (0 : ℝ), μ {x | ENNReal.ofReal t < f x} := by
        rw [← lintegral_indicator measurableSet_Ioi]
        refine lintegral_congr fun t => ?_
        rcases lt_or_ge 0 t with ht | ht
        · rw [h2 t ht, Set.indicator_of_mem (mem_Ioi.mpr ht)]
        · rw [h3 t ht, Set.indicator_of_notMem (by simpa using ht)]




 
private theorem bp10_Real_prekopaLeindler_of_le_one {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hab : a + b = 1) {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g)
    (hh : Measurable h) (hf1 : ∀ x, f x ≤ 1) (hg1 : ∀ y, g y ≤ 1)
    (hfne : ∀ t : ℝ, 0 < t → t < 1 → {x | ENNReal.ofReal t < f x}.Nonempty)
    (hgne : ∀ t : ℝ, 0 < t → t < 1 → {y | ENNReal.ofReal t < g y}.Nonempty)
    (key : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    ENNReal.ofReal a * (∫⁻ x, f x) + ENNReal.ofReal b * (∫⁻ y, g y) ≤ ∫⁻ z, h z := by
  have hstep : ∀ t : ℝ, 0 < t →
      ENNReal.ofReal a * volume {x | ENNReal.ofReal t < f x}
        + ENNReal.ofReal b * volume {y | ENNReal.ofReal t < g y}
        ≤ volume {z | ENNReal.ofReal t < h z} := by
    intro t ht
    rcases lt_or_ge t 1 with ht1 | ht1
    · have hAm : MeasurableSet {x | ENNReal.ofReal t < f x} := measurableSet_lt measurable_const hf
      have hBm : MeasurableSet {y | ENNReal.ofReal t < g y} := measurableSet_lt measurable_const hg
      obtain ⟨x₀, hx₀⟩ := hfne t ht ht1
      obtain ⟨y₀, hy₀⟩ := hgne t ht ht1
      have hc0 : ENNReal.ofReal t ≠ 0 := by simp [ENNReal.ofReal_eq_zero, not_le.mpr ht]
      have hcT : ENNReal.ofReal t ≠ ⊤ := ENNReal.ofReal_ne_top
      have hcpos : 0 < ENNReal.ofReal t := pos_iff_ne_zero.mpr hc0
      have hsub : a • {x | ENNReal.ofReal t < f x} + b • {y | ENNReal.ofReal t < g y}
          ⊆ {z | ENNReal.ofReal t < h z} := by
        rintro z ⟨p, hp, q, hq, rfl⟩
        obtain ⟨u, hu, rfl⟩ := hp
        obtain ⟨v, hv, rfl⟩ := hq
        change ENNReal.ofReal t < h (a • u + b • v)
        refine lt_of_lt_of_le ?_ (key u v)
        have hsplit : ENNReal.ofReal t = ENNReal.ofReal t ^ a * ENNReal.ofReal t ^ b := by
          rw [← ENNReal.rpow_add _ _ hc0 hcT, hab, ENNReal.rpow_one]
        rw [hsplit]
        have h1 : ENNReal.ofReal t ^ a < f u ^ a := ENNReal.rpow_lt_rpow hu ha
        have h2 : ENNReal.ofReal t ^ b ≤ g v ^ b := ENNReal.rpow_le_rpow hv.le hb.le
        calc ENNReal.ofReal t ^ a * ENNReal.ofReal t ^ b
            = ENNReal.ofReal t ^ b * ENNReal.ofReal t ^ a := mul_comm _ _
          _ < ENNReal.ofReal t ^ b * f u ^ a :=
              ENNReal.mul_lt_mul_right (ENNReal.rpow_pos hcpos hcT).ne'
                (ENNReal.rpow_ne_top_of_nonneg hb.le hcT) h1
          _ = f u ^ a * ENNReal.ofReal t ^ b := mul_comm _ _
          _ ≤ f u ^ a * g v ^ b := by gcongr
      have hBM := Real.volume_add_volume_le_volume_add (hAm.const_smul₀ a) (hBm.const_smul₀ b)
        ⟨a • x₀, ⟨x₀, hx₀, rfl⟩⟩ ⟨b • y₀, ⟨y₀, hy₀, rfl⟩⟩
      have hvA : volume (a • {x | ENNReal.ofReal t < f x})
          = ENNReal.ofReal a * volume {x | ENNReal.ofReal t < f x} := by
        rw [Measure.addHaar_smul]; simp [abs_of_pos ha]
      have hvB : volume (b • {y | ENNReal.ofReal t < g y})
          = ENNReal.ofReal b * volume {y | ENNReal.ofReal t < g y} := by
        rw [Measure.addHaar_smul]; simp [abs_of_pos hb]
      calc ENNReal.ofReal a * volume {x | ENNReal.ofReal t < f x}
            + ENNReal.ofReal b * volume {y | ENNReal.ofReal t < g y}
          = volume (a • {x | ENNReal.ofReal t < f x})
            + volume (b • {y | ENNReal.ofReal t < g y}) := by rw [hvA, hvB]
        _ ≤ volume (a • {x | ENNReal.ofReal t < f x} + b • {y | ENNReal.ofReal t < g y}) := hBM
        _ ≤ volume {z | ENNReal.ofReal t < h z} := measure_mono hsub
    · have h1t : (1 : ENNReal) ≤ ENNReal.ofReal t := ENNReal.one_le_ofReal.mpr ht1
      have hAe : {x | ENNReal.ofReal t < f x} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun x hx =>
          absurd hx (not_lt.mpr (le_trans (hf1 x) h1t))
      have hBe : {y | ENNReal.ofReal t < g y} = ∅ :=
        Set.eq_empty_iff_forall_notMem.mpr fun y hy =>
          absurd hy (not_lt.mpr (le_trans (hg1 y) h1t))
      simp [hAe, hBe]
  rw [MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt volume hf,
    MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt volume hg,
    MeasureTheory.lintegral_eq_lintegral_measure_ofReal_lt volume hh,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine le_trans (le_lintegral_add _ _) (lintegral_mono_ae ?_)
  filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with t ht
  exact hstep t ht


 
private theorem bp10_Real_prekopaLeindler_of_le {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    {M N : ENNReal} (hM0 : M ≠ 0) (hMT : M ≠ ⊤) (hN0 : N ≠ 0) (hNT : N ≠ ⊤)
    (hfM : ∀ x, f x ≤ M) (hgN : ∀ y, g y ≤ N)
    (hfsup : ∀ t : ℝ, 0 < t → t < 1 → ∃ x, ENNReal.ofReal t * M < f x)
    (hgsup : ∀ t : ℝ, 0 < t → t < 1 → ∃ y, ENNReal.ofReal t * N < g y)
    (key : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  have hMi : M⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hMT
  have hMiT : M⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hM0
  have hNi : N⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hNT
  have hNiT : N⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hN0
  have hMa0 : M ^ a ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hM0) hMT).ne'
  have hMaT : M ^ a ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ha.le hMT
  have hNb0 : N ^ b ≠ 0 := (ENNReal.rpow_pos (pos_iff_ne_zero.mpr hN0) hNT).ne'
  have hNbT : N ^ b ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hb.le hNT
  set c : ENNReal := (M ^ a * N ^ b)⁻¹ with hc
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr (ENNReal.mul_ne_top hMaT hNbT)
  have hcT : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (by simp [hMa0, hNb0])
  have hcomp : ∀ u v : ENNReal, (M⁻¹ * u) ^ a * (N⁻¹ * v) ^ b = c * (u ^ a * v ^ b) := by
    intro u v
    rw [ENNReal.mul_rpow_of_nonneg _ _ ha.le, ENNReal.mul_rpow_of_nonneg _ _ hb.le,
      ENNReal.inv_rpow, ENNReal.inv_rpow, hc, ENNReal.mul_inv (Or.inl hMa0) (Or.inl hMaT)]
    ring
  have hunit := bp10_Real_prekopaLeindler_of_le_one ha hb hab (f := fun x => M⁻¹ * f x)
    (g := fun y => N⁻¹ * g y) (h := fun z => c * h z)
    (measurable_const.mul hf) (measurable_const.mul hg) (measurable_const.mul hh)
    (fun x => by
      calc M⁻¹ * f x ≤ M⁻¹ * M := by gcongr; exact hfM x
        _ = 1 := ENNReal.inv_mul_cancel hM0 hMT)
    (fun y => by
      calc N⁻¹ * g y ≤ N⁻¹ * N := by gcongr; exact hgN y
        _ = 1 := ENNReal.inv_mul_cancel hN0 hNT)
    (fun t ht ht1 => by
      obtain ⟨x, hx⟩ := hfsup t ht ht1
      refine ⟨x, ?_⟩
      have hlt : M⁻¹ * (ENNReal.ofReal t * M) < M⁻¹ * f x :=
        ENNReal.mul_lt_mul_right hMi hMiT hx
      calc ENNReal.ofReal t = M⁻¹ * (ENNReal.ofReal t * M) := by
            rw [mul_comm (ENNReal.ofReal t) M, ← mul_assoc, ENNReal.inv_mul_cancel hM0 hMT,
              one_mul]
        _ < M⁻¹ * f x := hlt)
    (fun t ht ht1 => by
      obtain ⟨y, hy⟩ := hgsup t ht ht1
      refine ⟨y, ?_⟩
      have hlt : N⁻¹ * (ENNReal.ofReal t * N) < N⁻¹ * g y :=
        ENNReal.mul_lt_mul_right hNi hNiT hy
      calc ENNReal.ofReal t = N⁻¹ * (ENNReal.ofReal t * N) := by
            rw [mul_comm (ENNReal.ofReal t) N, ← mul_assoc, ENNReal.inv_mul_cancel hN0 hNT,
              one_mul]
        _ < N⁻¹ * g y := hlt)
    (fun x y => by rw [hcomp]; gcongr; exact key x y)
  rw [lintegral_const_mul' _ _ hMiT, lintegral_const_mul' _ _ hNiT,
    lintegral_const_mul' _ _ hcT] at hunit
  have hAM := ENNReal.geom_mean_le_arith_mean2_weighted_real ha.le hb.le hab
    (M⁻¹ * ∫⁻ x, f x) (N⁻¹ * ∫⁻ y, g y)
  rw [hcomp] at hAM
  exact (ENNReal.mul_le_mul_iff_right hc0 hcT).mp (hAM.trans hunit)

 
theorem Real.prekopaLeindler {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1)
    {f g h : ℝ → ENNReal} (hf : Measurable f) (hg : Measurable g) (hh : Measurable h)
    (key : ∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) :
    (∫⁻ x, f x) ^ a * (∫⁻ y, g y) ^ b ≤ ∫⁻ z, h z := by
  rcases eq_or_ne (∫⁻ x, f x) 0 with hF0 | hF0
  · rw [hF0, ENNReal.zero_rpow_of_pos ha, zero_mul]; exact zero_le
  rcases eq_or_ne (∫⁻ y, g y) 0 with hG0 | hG0
  · rw [hG0, ENNReal.zero_rpow_of_pos hb, mul_zero]; exact zero_le
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, f x₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hF0 (by simp [hcon])
  obtain ⟨y₀, hy₀⟩ : ∃ y₀, g y₀ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hG0 (by simp [hcon])
  set F : ℕ → ℝ → ENNReal := fun n x => min (f x) ((n : ENNReal) + 1) with hFdef
  set G : ℕ → ℝ → ENNReal := fun n y => min (g y) ((n : ENNReal) + 1) with hGdef
  have htopsup : ⨆ n : ℕ, ((n : ENNReal) + 1) = ⊤ := by
    refine top_le_iff.mp ?_
    rw [← ENNReal.iSup_natCast]
    exact iSup_mono fun n => le_self_add
  have hFlim : ∀ x, ⨆ n, F n x = f x := by
    intro x
    refine le_antisymm (iSup_le fun n => min_le_left _ _) (le_of_forall_lt fun c hc => ?_)
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp (htopsup ▸ lt_of_lt_of_le hc le_top :
      c < ⨆ n : ℕ, ((n : ENNReal) + 1))
    exact lt_of_lt_of_le (lt_min hc hn) (le_iSup (fun n => F n x) n)
  have hGlim : ∀ y, ⨆ n, G n y = g y := by
    intro y
    refine le_antisymm (iSup_le fun n => min_le_left _ _) (le_of_forall_lt fun c hc => ?_)
    obtain ⟨n, hn⟩ := lt_iSup_iff.mp (htopsup ▸ lt_of_lt_of_le hc le_top :
      c < ⨆ n : ℕ, ((n : ENNReal) + 1))
    exact lt_of_lt_of_le (lt_min hc hn) (le_iSup (fun n => G n y) n)
  have hFmono : Monotone F := fun n m hnm x => by
    simp only [hFdef]
    exact min_le_min le_rfl (by gcongr)
  have hGmono : Monotone G := fun n m hnm y => by
    simp only [hGdef]
    exact min_le_min le_rfl (by gcongr)
  have hFmeas : ∀ n, Measurable (F n) := fun n => hf.min measurable_const
  have hGmeas : ∀ n, Measurable (G n) := fun n => hg.min measurable_const
  have hFint : (∫⁻ x, f x) = ⨆ n, ∫⁻ x, F n x := by
    rw [← lintegral_iSup hFmeas hFmono]
    exact lintegral_congr fun x => (hFlim x).symm
  have hGint : (∫⁻ y, g y) = ⨆ n, ∫⁻ y, G n y := by
    rw [← lintegral_iSup hGmeas hGmono]
    exact lintegral_congr fun y => (hGlim y).symm
  have hbdd : ∀ n : ℕ, (∫⁻ x, F n x) ^ a * (∫⁻ y, G n y) ^ b ≤ ∫⁻ z, h z := by
    intro n
    set M : ENNReal := ⨆ x, F n x with hM
    set N : ENNReal := ⨆ y, G n y with hN
    have hMT : M ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by simp) (iSup_le fun x => ?_ : M ≤ (n : ENNReal) + 1)
      exact min_le_right _ _
    have hNT : N ≠ ⊤ := by
      refine ne_top_of_le_ne_top (by simp) (iSup_le fun y => ?_ : N ≤ (n : ENNReal) + 1)
      exact min_le_right _ _
    have hM0 : M ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (le_iSup (fun x => F n x) x₀))
      simp only [hFdef, lt_min_iff, pos_iff_ne_zero]
      exact ⟨hx₀, by simp⟩
    have hN0 : N ≠ 0 := by
      refine ne_of_gt (lt_of_lt_of_le ?_ (le_iSup (fun y => G n y) y₀))
      simp only [hGdef, lt_min_iff, pos_iff_ne_zero]
      exact ⟨hy₀, by simp⟩
    refine bp10_Real_prekopaLeindler_of_le ha hb hab (hFmeas n) (hGmeas n) hh hM0 hMT hN0 hNT
      (fun x => le_iSup (fun x => F n x) x) (fun y => le_iSup (fun y => G n y) y)
      (fun t ht ht1 => ?_) (fun t ht ht1 => ?_) (fun x y => ?_)
    · have hlt : ENNReal.ofReal t * M < M := by
        calc ENNReal.ofReal t * M = M * ENNReal.ofReal t := mul_comm _ _
          _ < M * 1 := ENNReal.mul_lt_mul_right hM0 hMT (ENNReal.ofReal_lt_one.mpr ht1)
          _ = M := mul_one M
      exact lt_iSup_iff.mp hlt
    · have hlt : ENNReal.ofReal t * N < N := by
        calc ENNReal.ofReal t * N = N * ENNReal.ofReal t := mul_comm _ _
          _ < N * 1 := ENNReal.mul_lt_mul_right hN0 hNT (ENNReal.ofReal_lt_one.mpr ht1)
          _ = N := mul_one N
      exact lt_iSup_iff.mp hlt
    · refine le_trans ?_ (key x y)
      gcongr
      · exact min_le_left _ _
      · exact min_le_left _ _
  rw [hFint, hGint, ENNReal.iSup_rpow _ ha, ENNReal.iSup_rpow _ hb, ENNReal.iSup_mul]
  refine iSup_le fun n => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun m => ?_
  refine le_trans ?_ (hbdd (max n m))
  gcongr
  · exact hFmono (le_max_left n m) _
  · exact hGmono (le_max_right n m) _



 
 def HasPrekopaLeindler {E : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    (μ : Measure E) : Prop :=
  ∀ (a b : ℝ), 0 < a → 0 < b → a + b = 1 → ∀ (f g h : E → ENNReal),
    Measurable f → Measurable g → Measurable h →
      (∀ x y, f x ^ a * g y ^ b ≤ h (a • x + b • y)) →
      (∫⁻ x, f x ∂μ) ^ a * (∫⁻ y, g y ∂μ) ^ b ≤ ∫⁻ z, h z ∂μ

 
theorem hasPrekopaLeindler_real : HasPrekopaLeindler (volume : Measure ℝ) :=
  fun _ _ ha hb hab _ _ _ hf hg hh key => Real.prekopaLeindler ha hb hab hf hg hh key



 
theorem HasPrekopaLeindler.prod {E F : Type*} [MeasurableSpace E] [AddCommGroup E] [Module ℝ E]
    [MeasurableSpace F] [AddCommGroup F] [Module ℝ F] {μ : Measure E} {ν : Measure F}
    [SFinite ν] (hE : HasPrekopaLeindler μ) (hF : HasPrekopaLeindler ν) :
    HasPrekopaLeindler (μ.prod ν) := by
  intro a b ha hb hab f g h hf hg hh key
  have hkey1 : ∀ x₁ y₁ : E, (∫⁻ x₂, f (x₁, x₂) ∂ν) ^ a * (∫⁻ y₂, g (y₁, y₂) ∂ν) ^ b
      ≤ ∫⁻ z₂, h (a • x₁ + b • y₁, z₂) ∂ν := by
    intro x₁ y₁
    refine hF a b ha hb hab _ _ _ (hf.comp measurable_prodMk_left)
      (hg.comp measurable_prodMk_left) (hh.comp measurable_prodMk_left) fun x₂ y₂ => ?_
    exact key (x₁, x₂) (y₁, y₂)
  have hmf : Measurable fun x₁ => ∫⁻ x₂, f (x₁, x₂) ∂ν := hf.lintegral_prod_right'
  have hmg : Measurable fun y₁ => ∫⁻ y₂, g (y₁, y₂) ∂ν := hg.lintegral_prod_right'
  have hmh : Measurable fun z₁ => ∫⁻ z₂, h (z₁, z₂) ∂ν := hh.lintegral_prod_right'
  have hmain := hE a b ha hb hab _ _ _ hmf hmg hmh hkey1
  rwa [← lintegral_prod _ hf.aemeasurable, ← lintegral_prod _ hg.aemeasurable,
    ← lintegral_prod _ hh.aemeasurable] at hmain

 
theorem HasPrekopaLeindler.of_measurePreserving {E F : Type*} [MeasurableSpace E]
    [AddCommGroup E] [Module ℝ E] [MeasurableSpace F] [AddCommGroup F] [Module ℝ F]
    {μ : Measure E} {ν : Measure F} (e : E ≃ₗ[ℝ] F)
    (he : MeasurePreserving e μ ν) (hsymm : Measurable e.symm)
    (hF : HasPrekopaLeindler ν) : HasPrekopaLeindler μ := by
  intro a b ha hb hab f g h hf hg hh key
  have htrans : ∀ u : E → ENNReal, Measurable u →
      ∫⁻ x : F, (u ∘ e.symm) x ∂ν = ∫⁻ x : E, u x ∂μ := by
    intro u hu
    rw [← he.lintegral_comp (hu.comp hsymm)]
    exact lintegral_congr fun x => by simp
  have hkey : ∀ u v : F, (f ∘ e.symm) u ^ a * (g ∘ e.symm) v ^ b
      ≤ (h ∘ e.symm) (a • u + b • v) := by
    intro u v
    have hlin : e.symm (a • u + b • v) = a • e.symm u + b • e.symm v := by
      simp [map_add, map_smul]
    simpa [Function.comp_apply, hlin] using key (e.symm u) (e.symm v)
  have hmain := hF a b ha hb hab (f ∘ e.symm) (g ∘ e.symm) (h ∘ e.symm) (hf.comp hsymm)
    (hg.comp hsymm) (hh.comp hsymm) hkey
  rwa [htrans f hf, htrans g hg, htrans h hh] at hmain



 
theorem hasPrekopaLeindler_pi : ∀ n : ℕ, HasPrekopaLeindler (volume : Measure (Fin n → ℝ))
  | 0 => by
    intro a b ha hb hab f g h _ _ _ key
    have hvol : (volume : Measure (Fin 0 → ℝ)) Set.univ = 1 := by
      rw [volume_pi, Measure.pi_univ]; simp
    have hint : ∀ u : (Fin 0 → ℝ) → ENNReal, ∫⁻ x, u x = u 0 := by
      intro u
      have hc : (fun x : Fin 0 → ℝ => u x) = fun _ => u 0 :=
        funext fun x => congrArg u (baysFunext fun i => i.elim0)
      rw [hc, lintegral_const, hvol, mul_one]
    rw [hint f, hint g, hint h]
    simpa using key 0 0
  | (n + 1) => by
    have hprod : HasPrekopaLeindler (volume : Measure (ℝ × (Fin n → ℝ))) := by
      rw [Measure.volume_eq_prod]
      exact hasPrekopaLeindler_real.prod (hasPrekopaLeindler_pi n)
    refine HasPrekopaLeindler.of_measurePreserving
      (Fin.consLinearEquiv ℝ (fun _ : Fin (n + 1) => ℝ)).symm ?_ ?_ hprod
    · exact (volume_preserving_piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0 :
        MeasurePreserving (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => ℝ) 0) _ _)
    · simp only [LinearEquiv.symm_symm]
      refine Measurable.of_eval fun i => ?_
      induction i using Fin.cases with
      | zero => exact measurable_fst
      | succ j => exact (measurable_pi_apply j).comp measurable_snd


 
theorem hasPrekopaLeindler_euclideanSpace (n : ℕ) :
    HasPrekopaLeindler (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  HasPrekopaLeindler.of_measurePreserving (WithLp.linearEquiv 2 ℝ (Fin n → ℝ))
    (PiLp.volume_preserving_ofLp (Fin n)) (PiLp.volume_preserving_toLp (Fin n)).measurable
    (hasPrekopaLeindler_pi n)

end
end BaysSec_10
