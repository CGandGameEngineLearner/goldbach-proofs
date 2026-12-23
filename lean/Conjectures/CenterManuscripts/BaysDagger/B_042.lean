import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_041
import Conjectures.CenterManuscripts.BaysDagger.B_041
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_038
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_026
import Conjectures.CenterManuscripts.BaysDagger.B_040

section BaysSec_265




 




























































 

 public section

open Finset IsDedekindDomain Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]




 
def IsNondegenerate (V : Submodule ℚ K) : Prop :=
  ∀ α : K, α ≠ 0 → ∀ F : IntermediateField ℚ K, (∀ x ∈ F, α * x ∈ V) →
    ∀ φ ψ : K →+* ℂ, ∀ x ∈ F, ‖φ x‖ = ‖ψ x‖

section Homogeneous

variable {G : Type*} [Field G] [NumberField G] {ι : Type*} [Fintype ι]



 
set_option maxHeartbeats 800000 in
theorem exists_finite_forall_exists_div_mem (S : Finset (HeightOneSpectrum (𝓞 G))) (a : ι → G)
    {i₀ : ι} (hi₀ : a i₀ ≠ 0) :
    ∃ Φ : Set G, Φ.Finite ∧ ∀ y : ι → Gˣ,
      (∀ i, y i ∈ (S : Set (HeightOneSpectrum (𝓞 G))).unit G) → ∑ i, a i * y i = 0 →
      ∃ i ≠ i₀, a i ≠ 0 ∧ (y i : G) / y i₀ ∈ Φ := by
  classical
  let J := {i // i ≠ i₀ ∧ a i ≠ 0}
  let b : J → Gˣ := fun j ↦ Units.mk0 (-a j / a i₀) (div_ne_zero (neg_ne_zero.mpr j.2.2) hi₀)
  obtain ⟨Φ, hΦ, h⟩ := exists_finite_forall_exists_mul_mem S b
  refine ⟨(fun p : J × G ↦ p.2 / b p.1) '' (Set.univ ×ˢ Φ), (Set.finite_univ.prod hΦ).image _,
    fun y hy hsum ↦ ?_⟩
  have hJ : ∑ j : J, a j * y j = -(a i₀ * y i₀) := by
    have hs : ∑ i ∈ (univ.erase i₀).filter (a · ≠ 0), a i * y i = ∑ j : J, a j * y j :=
      Finset.sum_subtype _ (fun i ↦ by simp [and_comm]) _
    rw [← hs, Finset.sum_filter_of_ne fun i _ h ↦ left_ne_zero_of_mul h,
      Finset.sum_erase_eq_sub (mem_univ _), hsum, zero_sub]
  have h0 : a i₀ * y i₀ ≠ 0 := mul_ne_zero hi₀ (y i₀).ne_zero
  have h1 : ∑ j, (b j : G) * ↑(y j / y i₀) = 1 :=
    calc ∑ j, (b j : G) * ↑(y j / y i₀) = (∑ j : J, a j * y j) * (-1 / (a i₀ * y i₀)) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [b, Units.val_mk0, Units.val_div_eq_div_val]
          field_simp
      _ = 1 := by rw [hJ]; field_simp
  obtain ⟨j, hj⟩ := h (fun j ↦ y j / y i₀) (fun j ↦ div_mem (hy j) (hy i₀)) h1
  refine ⟨j, j.2.1, j.2.2, (j, _), ⟨trivial, hj⟩, ?_⟩
  simp only [Units.val_div_eq_div_val]
  rw [mul_div_cancel_left₀ _ (b j).ne_zero]

end Homogeneous

 
private theorem bp265_fg_map {A B : Type*} [Group A] [Group B] {Γ : Subgroup A} (hΓ : Γ.FG)
    (f : A →* B) : (Γ.map f).FG := by
  obtain ⟨s, rfl, hs⟩ := (Subgroup.fg_iff _).mp hΓ
  exact (Subgroup.fg_iff _).mpr ⟨f '' s, (MonoidHom.map_closure f s).symm, hs.image f⟩

 
set_option maxHeartbeats 800000 in
theorem exists_forall_isIntegral_mul {M : Submodule ℤ K} (hM : M.FG) :
    ∃ D : ℤ, D ≠ 0 ∧ ∀ μ ∈ M, IsIntegral ℤ ((D : K) * μ) := by
  classical
  obtain ⟨s, rfl⟩ := hM
  obtain ⟨D, hD, h⟩ := exists_integral_multiples ℤ ℚ s
  refine ⟨D, hD, fun μ hμ ↦ ?_⟩
  induction hμ using Submodule.span_induction with
  | mem x hx => simpa [zsmul_eq_mul] using h x hx
  | zero => simpa using isIntegral_zero
  | add x y _ _ hx hy => simpa [mul_add] using hx.add hy
  | smul n x _ hx =>
    rw [zsmul_eq_mul, mul_left_comm]
    simpa using (isIntegral_algebraMap (R := ℤ) (A := K) (x := n)).mul hx

 
set_option maxHeartbeats 800000 in
theorem mem_integer_of_isIntegral {S : Set (HeightOneSpectrum (𝓞 K))} {x : K}
    (hx : IsIntegral ℤ x) : x ∈ S.integer K :=
  mem_integer_of_subset (Set.empty_subset S) (Set.mem_integer_empty_iff.mpr ⟨⟨x, hx⟩, rfl⟩)


 
set_option maxHeartbeats 800000 in
theorem isIntegral_norm_div {x : K} (hx : IsIntegral ℤ x) :
    IsIntegral ℤ (algebraMap ℚ K (Algebra.norm ℚ x) / x) := by
  classical
  rcases eq_or_ne x 0 with rfl | hx0
  · simpa using isIntegral_zero
  let σ₀ : K →ₐ[ℚ] AlgebraicClosure ℚ := IsAlgClosed.lift
  refine (isIntegral_algHom_iff ((σ₀ : K →+* AlgebraicClosure ℚ).toIntAlgHom)
    σ₀.injective).mp ?_
  have h := Algebra.norm_eq_prod_embeddings ℚ (AlgebraicClosure ℚ) x
  rw [← Finset.mul_prod_erase _ _ (mem_univ σ₀)] at h
  change IsIntegral ℤ (σ₀ (algebraMap ℚ K (Algebra.norm ℚ x) / x))
  rw [map_div₀, AlgHom.commutes, h, mul_div_cancel_left₀ _ ((map_ne_zero σ₀).mpr hx0)]
  exact IsIntegral.prod _ fun σ _ ↦ hx.map ((σ : K →+* AlgebraicClosure ℚ).toIntAlgHom)



 
set_option maxHeartbeats 800000 in
theorem exists_finset_forall_mem_unit {D : ℤ} (hD : D ≠ 0) {T : Set K}
    (hT : ∀ μ ∈ T, IsIntegral ℤ ((D : K) * μ)) {c : ℚ} (hc : c ≠ 0)
    (hTc : ∀ μ ∈ T, Algebra.norm ℚ μ = c) :
    ∃ S : Finset (HeightOneSpectrum (𝓞 K)),
      ∀ μ ∈ T, ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K, (u : K) = μ := by
  classical
  have hD' : (D : K) ≠ 0 := Int.cast_ne_zero.mpr hD
  set w : K := (D : K) ^ finrank ℚ K * algebraMap ℚ K c with hw_def
  have hw : w ≠ 0 := mul_ne_zero (pow_ne_zero _ hD') ((map_ne_zero _).mpr hc)
  obtain ⟨S₁, hS₁⟩ := exists_finset_mem_unit (Units.mk0 w hw)
  obtain ⟨S₂, hS₂⟩ := exists_finset_mem_unit (Units.mk0 _ hD')
  refine ⟨S₁ ∪ S₂, fun μ hμ ↦ ?_⟩
  have hμ0 : μ ≠ 0 := by
    rintro rfl
    exact hc ((hTc 0 hμ).symm.trans (Algebra.norm_zero))
  have hnorm : algebraMap ℚ K (Algebra.norm ℚ ((D : K) * μ)) = w := by
    rw [← map_intCast (algebraMap ℚ K) D, map_mul, Algebra.norm_algebraMap, hTc μ hμ, map_mul,
      map_pow, map_intCast]
  obtain ⟨u, hu, hu'⟩ := exists_mem_unit_of_mul_eq
    (S := ((S₁ ∪ S₂ : Finset (HeightOneSpectrum (𝓞 K))) : Set (HeightOneSpectrum (𝓞 K))))
    (mem_integer_of_isIntegral (hT μ hμ)) (mem_integer_of_isIntegral (isIntegral_norm_div
      (hT μ hμ))) (w := Units.mk0 w hw)
    (mem_unit_of_subset (by rw [Finset.coe_union]; exact Set.subset_union_left) hS₁)
    (by rw [hnorm, Units.val_mk0, mul_div_cancel₀ _ (mul_ne_zero hD' hμ0)])
  refine ⟨u * (Units.mk0 _ hD')⁻¹, mul_mem hu (inv_mem (mem_unit_of_subset
    (by rw [Finset.coe_union]; exact Set.subset_union_right) hS₂)), ?_⟩
  rw [Units.val_mul, hu', Units.val_inv_eq_inv_val, Units.val_mk0, mul_comm, ← mul_assoc,
    inv_mul_cancel₀ hD', one_mul]




 
set_option maxHeartbeats 800000 in
theorem finite_setOf_norm_eq_of_forall_norm_eq {F : IntermediateField ℚ K}
    (hF : ∀ φ ψ : K →+* ℂ, ∀ x ∈ F, ‖φ x‖ = ‖ψ x‖) {w₀ : K} (hw₀ : w₀ ≠ 0) {D : ℤ}
    (hD : D ≠ 0) (c : ℚ) :
    {μ : K | IsIntegral ℤ ((D : K) * μ) ∧ μ / w₀ ∈ F ∧ Algebra.norm ℚ μ = c}.Finite := by
  classical
  set P : ℝ := ∏ σ : K →ₐ[ℚ] ℂ, ‖σ w₀‖
  have hP : 0 < P := Finset.prod_pos fun σ _ ↦ norm_pos_iff.mpr ((map_ne_zero σ).mpr hw₀)
  set B : ℝ := (∑ σ : K →ₐ[ℚ] ℂ, ‖σ w₀‖) * max 1 (|(c : ℝ)| / P)
  have hbound : ∀ μ : K, μ / w₀ ∈ F → Algebra.norm ℚ μ = c → ∀ φ : K →+* ℂ, ‖φ μ‖ ≤ B := by
    intro μ hμ hc φ
    set t := ‖φ (μ / w₀)‖
    have hμw : w₀ * (μ / w₀) = μ := by field_simp
    have ht : ∀ σ : K →ₐ[ℚ] ℂ, ‖σ μ‖ = ‖σ w₀‖ * t := fun σ ↦ by
      have := hF (σ : K →+* ℂ) φ _ hμ
      rw [AlgHom.coe_toRingHom] at this
      rw [← hμw, map_mul, norm_mul, this]
    have hnorm : |(c : ℝ)| = P * t ^ finrank ℚ K := by
      have h := congrArg norm (Algebra.norm_eq_prod_embeddings ℚ ℂ μ)
      rw [norm_prod, Finset.prod_congr rfl fun σ _ ↦ ht σ, Finset.prod_mul_distrib,
        Finset.prod_const, card_univ, AlgHom.card, hc] at h
      simpa using h
    have ht_le : t ≤ max 1 (|(c : ℝ)| / P) := by
      rcases le_or_gt t 1 with h | h
      · exact le_max_of_le_left h
      · refine le_max_of_le_right ?_
        rw [le_div_iff₀ hP, hnorm, mul_comm]
        exact mul_le_mul_of_nonneg_left (le_self_pow₀ h.le finrank_pos.ne') hP.le
    calc ‖φ μ‖ = ‖φ.toRatAlgHom w₀‖ * t := ht φ.toRatAlgHom
      _ ≤ B := mul_le_mul (single_le_sum (f := fun σ : K →ₐ[ℚ] ℂ ↦ ‖σ w₀‖)
          (fun σ _ ↦ norm_nonneg _) (mem_univ φ.toRatAlgHom)) ht_le
          (norm_nonneg _) (sum_nonneg fun σ _ ↦ norm_nonneg _)
  have hD' : (D : K) ≠ 0 := Int.cast_ne_zero.mpr hD
  refine (Set.Finite.preimage (mul_right_injective₀ hD').injOn
    (Embeddings.finite_of_norm_le K ℂ (|(D : ℝ)| * B))).subset ?_
  rintro μ ⟨hi, hμ, hc⟩
  refine ⟨hi, fun φ ↦ ?_⟩
  rw [map_mul, norm_mul, map_intCast, Complex.norm_intCast]
  exact mul_le_mul_of_nonneg_left (hbound μ hμ hc φ) (abs_nonneg _)

section Core

variable {G : Type*} [Field G] [Algebra ℚ G]


 
def IsProportional (V : Submodule ℚ K) (i j : K →ₐ[ℚ] G) : Prop :=
  ∃ γ : G, ∀ v ∈ V, i v = γ * j v

 
set_option maxHeartbeats 800000 in
theorem exists_finset_pairwise_not_isProportional (V : Submodule ℚ K) :
    ∃ R : Finset (K →ₐ[ℚ] G), (∀ i ∈ R, ∀ j ∈ R, i ≠ j → ¬ IsProportional V i j) ∧
      ∀ i, ∃ j ∈ R, IsProportional V i j ∨ IsProportional V j i := by
  classical
  obtain ⟨R, hR, hmax⟩ := (univ.powerset.filter fun R : Finset (K →ₐ[ℚ] G) ↦
    ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ¬ IsProportional V i j).exists_max_image card ⟨∅, by simp⟩
  simp only [mem_filter, mem_powerset, subset_univ, true_and] at hR hmax
  refine ⟨R, hR, fun i ↦ ?_⟩
  by_cases hi : i ∈ R
  · exact ⟨i, hi, Or.inl ⟨1, fun v _ ↦ (one_mul _).symm⟩⟩
  by_contra h
  push Not at h
  have := hmax (insert i R) fun a ha b hb hab ↦ by
    rw [mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact absurd rfl hab
    · exact (h b hb).1
    · exact (h a ha).2
    · exact hR a ha b hb hab
  rw [card_insert_of_notMem hi] at this
  omega

variable (hG : ∀ x : K, ((minpoly ℚ x).map (algebraMap ℚ G)).Splits)
include hG




 
set_option maxHeartbeats 800000 in
theorem exists_eq_mul_intermediateField {V : Submodule ℚ K} (hV : V ≠ ⊥)
    {R : Finset (K →ₐ[ℚ] G)} (hmax : ∀ i, ∃ j ∈ R, IsProportional V i j ∨ IsProportional V j i)
    (hR : R.card ≤ finrank ℚ V) :
    ∃ w₀ : K, w₀ ≠ 0 ∧ ∃ F : IntermediateField ℚ K, (∀ x ∈ F, w₀ * x ∈ V) ∧
      ∀ μ ∈ V, μ / w₀ ∈ F := by
  classical
  obtain ⟨w₀, hw₀V, hw₀⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hV
  set F := IntermediateField.adjoin ℚ ((· / w₀) '' (V : Set K))
  have hsub : ∀ μ ∈ V, μ / w₀ ∈ F := fun μ hμ ↦ IntermediateField.subset_adjoin _ _ ⟨μ, hμ, rfl⟩
  refine ⟨w₀, hw₀, F, ?_, hsub⟩
  have hres : ∀ i j : K →ₐ[ℚ] G, IsProportional V i j → i.comp F.val = j.comp F.val := by
    rintro i j ⟨γ, hγ⟩
    apply IntermediateField.adjoin_algHom_ext
    rintro _ ⟨v, hv, rfl⟩
    have hγ0 : γ ≠ 0 := by
      rintro rfl
      exact (map_ne_zero i).mpr hw₀ (by rw [hγ w₀ hw₀V, zero_mul])
    simp only [AlgHom.comp_apply, IntermediateField.val_mk, map_div₀, hγ v hv, hγ w₀ hw₀V]
    exact mul_div_mul_left _ _ hγ0
  have hcard : finrank ℚ F ≤ R.card := by
    rw [← AlgHom.card_of_splits ℚ F G fun x ↦ by rw [IntermediateField.minpoly_eq]; exact hG x]
    refine (Fintype.card_le_of_surjective (fun r : R ↦ (r : K →ₐ[ℚ] G).comp F.val)
      fun φ ↦ ?_).trans (Fintype.card_coe R).le
    obtain ⟨σ, hσ⟩ := IntermediateField.exists_algHom_of_splits
      (fun s : K ↦ ⟨Algebra.IsIntegral.isIntegral s, hG s⟩) φ
    obtain ⟨r, hr, h⟩ := hmax σ
    refine ⟨⟨r, hr⟩, ?_⟩
    rcases h with h | h
    · exact (hres σ r h).symm.trans hσ
    · exact (hres r σ h).trans hσ
  set f : K →ₗ[ℚ] K := LinearMap.mulLeft ℚ w₀⁻¹
  have hf : Function.Injective f := mul_right_injective₀ (inv_ne_zero hw₀)
  have hle : V.map f ≤ Subalgebra.toSubmodule F.toSubalgebra := by
    rintro _ ⟨v, hv, rfl⟩
    change w₀⁻¹ * v ∈ F
    rw [inv_mul_eq_div]
    exact hsub v hv
  have heq := Submodule.eq_of_le_of_finrank_le hle (by
    rw [Subalgebra.finrank_toSubmodule, IntermediateField.finrank_eq_finrank_subalgebra,
      ← (Submodule.equivMapOfInjective f hf V).finrank_eq]
    exact hcard.trans hR)
  intro x hx
  obtain ⟨v, hv, hvx⟩ := (heq.symm ▸ hx : x ∈ V.map f)
  rw [← hvx]
  change w₀ * (w₀⁻¹ * v) ∈ V
  rwa [mul_inv_cancel_left₀ hw₀]

omit hG in



 
set_option maxHeartbeats 800000 in
theorem exists_finite_forall_exists_mem_lt [NumberField G]
    (S : Finset (HeightOneSpectrum (𝓞 G))) {T : Set K}
    (hT : ∀ μ ∈ T, ∀ i : K →ₐ[ℚ] G,
      ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 G))).unit G, (u : G) = i μ)
    {V : Submodule ℚ K} {R : Finset (K →ₐ[ℚ] G)}
    (hR : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → ¬ IsProportional V i j)
    (hdep : ¬ LinearIndependent G fun r : R ↦ fun k ↦ (r : K →ₐ[ℚ] G) (finBasis ℚ V k)) :
    ∃ 𝒲 : Set (Submodule ℚ K), 𝒲.Finite ∧ (∀ W ∈ 𝒲, W < V) ∧
      ∀ μ ∈ T, μ ∈ V → ∃ W ∈ 𝒲, μ ∈ W := by
  classical
  set b := finBasis ℚ V
  obtain ⟨g, hg, r₀, hr₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
  have hk : ∀ k, ∑ r : R, g r * (r : K →ₐ[ℚ] G) (b k) = 0 := fun k ↦ by
    simpa using congrFun hg k
  have hrel : ∀ v ∈ V, ∑ r : R, g r * (r : K →ₐ[ℚ] G) v = 0 := by
    intro v hv
    have hv' : v = ∑ k, b.repr ⟨v, hv⟩ k • (b k : K) := by
      have := congrArg ((↑) : V → K) (b.sum_repr ⟨v, hv⟩)
      rw [Submodule.coe_sum] at this
      exact this.symm
    rw [hv']
    have hsmul : ∀ (i : K →ₐ[ℚ] G) (q : ℚ) (y : K), i (q • y) = algebraMap ℚ G q * i y :=
      fun i q y ↦ by rw [Algebra.smul_def, map_mul, AlgHom.commutes]
    simp_rw [map_sum]
    rw [Finset.sum_congr rfl fun r _ ↦ by rw [Finset.sum_congr rfl fun k _ ↦ hsmul _ _ _]]
    simp_rw [Finset.mul_sum, mul_left_comm (g _)]
    rw [Finset.sum_comm]
    simp_rw [← Finset.mul_sum, hk, mul_zero, Finset.sum_const_zero]
  obtain ⟨Φ, hΦ, hΦ'⟩ := exists_finite_forall_exists_div_mem S g hr₀
  let W : R → G → Submodule ℚ K := fun r γ ↦ V ⊓ LinearMap.eqLocus
    (r : K →ₐ[ℚ] G).toLinearMap ((LinearMap.mulLeft ℚ γ).comp (r₀ : K →ₐ[ℚ] G).toLinearMap)
  refine ⟨(fun p : R × G ↦ W p.1 p.2) '' {p | p.1 ≠ r₀ ∧ p.2 ∈ Φ},
    ((Set.finite_univ.prod hΦ).subset (show {p : R × G | p.1 ≠ r₀ ∧ p.2 ∈ Φ} ⊆ Set.univ ×ˢ Φ from fun p hp ↦ ⟨trivial, hp.2⟩)).image _, ?_, ?_⟩
  · rintro _ ⟨⟨r, γ⟩, ⟨hr, -⟩, rfl⟩
    refine lt_of_le_of_ne inf_le_left fun h ↦
      hR r r.2 r₀ r₀.2 (Subtype.coe_injective.ne hr) ⟨γ, fun v hv ↦ ?_⟩
    have h' : W r γ = V := h
    have : v ∈ W r γ := h'.symm ▸ hv
    exact this.2
  · intro μ hμ hμV
    choose y hy hyμ using hT μ hμ
    obtain ⟨r, hr, -, hmem⟩ := hΦ' (fun r ↦ y r) (fun r ↦ hy r) (by
      simpa [hyμ] using hrel μ hμV)
    refine ⟨W r (y r / y r₀), ⟨(r, _), ⟨hr, hmem⟩, rfl⟩, hμV, ?_⟩
    change (r : K →ₐ[ℚ] G) μ = (y r : G) / y r₀ * (r₀ : K →ₐ[ℚ] G) μ
    rw [← hyμ r, ← hyμ r₀, div_mul_cancel₀ _ (y r₀).ne_zero]




 
set_option maxHeartbeats 800000 in
theorem exists_finite_forall_mem_or_of_splits [NumberField G]
    (S : Finset (HeightOneSpectrum (𝓞 G))) {V₀ : Submodule ℚ K} {T : Set K} {D : ℤ}
    (hD : D ≠ 0) {c : ℚ}
    (hTc : ∀ μ ∈ T, IsIntegral ℤ ((D : K) * μ) ∧ Algebra.norm ℚ μ = c)
    (hT : ∀ μ ∈ T, ∀ i : K →ₐ[ℚ] G,
      ∃ u ∈ (S : Set (HeightOneSpectrum (𝓞 G))).unit G, (u : G) = i μ) (n : ℕ) :
    ∀ V ≤ V₀, finrank ℚ V ≤ n → ∃ Φ : Set K, Φ.Finite ∧
      ∃ P : Set (K × IntermediateField ℚ K), P.Finite ∧
      (∀ p ∈ P, p.1 ≠ 0 ∧ (∀ x ∈ p.2, p.1 * x ∈ V₀) ∧
        ∃ φ ψ : K →+* ℂ, ∃ x ∈ p.2, ‖φ x‖ ≠ ‖ψ x‖) ∧
      ∀ μ ∈ T, μ ∈ V → μ ∈ Φ ∨ ∃ p ∈ P, μ / p.1 ∈ p.2 := by
  classical
  induction n with
  | zero =>
    intro V _ hV
    rw [Nat.le_zero, Submodule.finrank_eq_zero] at hV
    refine ⟨{0}, Set.finite_singleton 0, ∅, Set.finite_empty, by simp, fun μ _ hμ ↦ Or.inl ?_⟩
    rw [hV, Submodule.mem_bot] at hμ
    exact hμ
  | succ n ih =>
    intro V hV₀ hn
    by_cases hbot : V = ⊥
    · refine ⟨{0}, Set.finite_singleton 0, ∅, Set.finite_empty, by simp, fun μ _ hμ ↦ Or.inl ?_⟩
      rw [hbot, Submodule.mem_bot] at hμ
      exact hμ
    obtain ⟨R, hR, hmax⟩ := exists_finset_pairwise_not_isProportional (G := G) V
    by_cases hli : LinearIndependent G fun r : R ↦ fun k ↦ (r : K →ₐ[ℚ] G) (finBasis ℚ V k)
    · have hcard : R.card ≤ finrank ℚ V := by
        simpa using hli.fintype_card_le_finrank
      obtain ⟨w₀, hw₀, F, hFV, hVF⟩ := exists_eq_mul_intermediateField hG hbot hmax hcard
      by_cases hF : ∀ φ ψ : K →+* ℂ, ∀ x ∈ F, ‖φ x‖ = ‖ψ x‖
      · exact ⟨_, finite_setOf_norm_eq_of_forall_norm_eq hF hw₀ hD c, ∅, Set.finite_empty,
          by simp, fun μ hμ hμV ↦ Or.inl ⟨(hTc μ hμ).1, hVF μ hμV, (hTc μ hμ).2⟩⟩
      · push Not at hF
        exact ⟨∅, Set.finite_empty, {(w₀, F)}, Set.finite_singleton _,
          fun p hp ↦ by
            rw [Set.mem_singleton_iff] at hp
            subst hp
            exact ⟨hw₀, fun x hx ↦ hV₀ (hFV x hx), hF⟩,
          fun μ _ hμV ↦ Or.inr ⟨_, rfl, hVF μ hμV⟩⟩
    · obtain ⟨𝒲, h𝒲, hlt, hcover⟩ := exists_finite_forall_exists_mem_lt S hT hR hli
      have h𝒲' : ∀ W ∈ 𝒲, W ≤ V₀ ∧ finrank ℚ W ≤ n := fun W hW ↦
        ⟨(hlt W hW).le.trans hV₀,
          Nat.lt_succ_iff.mp ((Submodule.finrank_lt_finrank_of_lt (hlt W hW)).trans_le hn)⟩
      choose Φ hΦ P hP hPp hPc using fun W (hW : W ∈ 𝒲) ↦ ih W (h𝒲' W hW).1 (h𝒲' W hW).2
      refine ⟨⋃ W ∈ 𝒲, Φ W ‹_›, h𝒲.biUnion' hΦ, ⋃ W ∈ 𝒲, P W ‹_›, h𝒲.biUnion' hP, ?_, ?_⟩
      · intro p hp
        simp only [Set.mem_iUnion] at hp
        obtain ⟨W, hW, hp⟩ := hp
        exact hPp W hW p hp
      · intro μ hμ hμV
        obtain ⟨W, hW, hμW⟩ := hcover μ hμ hμV
        rcases hPc W hW μ hμ hμW with h | ⟨p, hp, h⟩
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨W, hW, h⟩)
        · exact Or.inr ⟨p, Set.mem_iUnion₂.mpr ⟨W, hW, hp⟩, h⟩

end Core




 
set_option maxHeartbeats 800000 in
theorem exists_finite_forall_mem_or_div_mem (M : Submodule ℤ K) (hM : M.FG) (c : ℚ) :
    ∃ Φ : Set K, Φ.Finite ∧ ∃ P : Set (K × IntermediateField ℚ K), P.Finite ∧
      (∀ p ∈ P, p.1 ≠ 0 ∧ (∀ x ∈ p.2, p.1 * x ∈ Submodule.span ℚ (M : Set K)) ∧
        ∃ φ ψ : K →+* ℂ, ∃ x ∈ p.2, ‖φ x‖ ≠ ‖ψ x‖) ∧
      ∀ μ ∈ M, Algebra.norm ℚ μ = c → μ ∈ Φ ∨ ∃ p ∈ P, μ / p.1 ∈ p.2 := by
  classical
  rcases eq_or_ne c 0 with rfl | hc
  · exact ⟨{0}, Set.finite_singleton 0, ∅, Set.finite_empty, by simp,
      fun μ _ h ↦ Or.inl (Algebra.norm_eq_zero_iff.mp h)⟩
  obtain ⟨D, hD, hDM⟩ := exists_forall_isIntegral_mul hM
  set T := {μ | μ ∈ M ∧ Algebra.norm ℚ μ = c}
  obtain ⟨S, hS⟩ := exists_finset_forall_mem_unit hD (T := T) (fun μ hμ ↦ hDM μ hμ.1) hc
    fun μ hμ ↦ hμ.2
  let G := IntermediateField.normalClosure ℚ K (AlgebraicClosure ℚ)
  have : NumberField G := NumberField.of_module_finite ℚ G
  have : Nonempty (K →ₐ[ℚ] AlgebraicClosure ℚ) := ⟨IsAlgClosed.lift⟩
  have hG : ∀ x : K, ((minpoly ℚ x).map (algebraMap ℚ G)).Splits :=
    (isNormalClosure_normalClosure ℚ K (AlgebraicClosure ℚ)).splits
  have hSK : ((S : Set (HeightOneSpectrum (𝓞 K))).unit K).FG := (Group.fg_iff_subgroup_fg _).mp
    ((S : Set (HeightOneSpectrum (𝓞 K))).unit_fg S.finite_toSet)
  choose U hU using fun i : K →ₐ[ℚ] G ↦
    exists_finset_le_unit (bp265_fg_map hSK (Units.map (i : K →* G)))
  obtain ⟨Φ, hΦ, P, hP, hPp, hPc⟩ := exists_finite_forall_mem_or_of_splits hG
    (univ.biUnion U) hD (T := T) (fun μ hμ ↦ ⟨hDM μ hμ.1, hμ.2⟩) (fun μ hμ i ↦ by
      obtain ⟨u, hu, rfl⟩ := hS μ hμ
      exact ⟨Units.map (i : K →* G) u, mem_unit_of_subset
        (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem U (mem_univ i)))
        (hU i (Subgroup.mem_map_of_mem _ hu)), rfl⟩)
    _ (Submodule.span ℚ (M : Set K)) le_rfl le_rfl
  exact ⟨Φ, hΦ, P, hP, hPp, fun μ hμ hc ↦ hPc μ ⟨hμ, hc⟩ (Submodule.subset_span hμ)⟩



 
set_option maxHeartbeats 800000 in
theorem finite_setOf_norm_eq (M : Submodule ℤ K) (hM : M.FG)
    (hnd : IsNondegenerate (Submodule.span ℚ (M : Set K))) (c : ℚ) :
    {μ : K | μ ∈ M ∧ Algebra.norm ℚ μ = c}.Finite := by
  obtain ⟨Φ, hΦ, P, -, hP, hcover⟩ := exists_finite_forall_mem_or_div_mem M hM c
  refine hΦ.subset fun μ ⟨hμ, hc⟩ ↦ (hcover μ hμ hc).resolve_right ?_
  rintro ⟨p, hp, -⟩
  obtain ⟨h0, hsub, φ, ψ, x, hx, hne⟩ := hP p hp
  exact hne (hnd p.1 h0 p.2 hsub φ ψ x hx)


 
set_option maxHeartbeats 800000 in
theorem isNondegenerate_of_forall_eq_bot {V : Submodule ℚ K}
    (h : ∀ α : K, α ≠ 0 → ∀ F : IntermediateField ℚ K, (∀ x ∈ F, α * x ∈ V) → F = ⊥) :
    IsNondegenerate V := by
  intro α hα F hF φ ψ x hx
  rw [h α hα F hF, IntermediateField.mem_bot] at hx
  obtain ⟨q, rfl⟩ := hx
  simp


 
set_option maxHeartbeats 800000 in
theorem isNondegenerate_of_finrank_lt (hK : (finrank ℚ K).Prime) {V : Submodule ℚ K}
    (hV : finrank ℚ V < finrank ℚ K) : IsNondegenerate V := by
  refine isNondegenerate_of_forall_eq_bot fun α hα F hF ↦ ?_
  have hdvd : finrank ℚ F ∣ finrank ℚ K := ⟨_, (Module.finrank_mul_finrank ℚ F K).symm⟩
  rcases hK.eq_one_or_self_of_dvd _ hdvd with h | h
  · exact IntermediateField.finrank_eq_one_iff.mp h
  · exfalso
    let f : F →ₗ[ℚ] V := LinearMap.codRestrict V
      ((LinearMap.mulLeft ℚ α).comp F.val.toLinearMap) fun x ↦ hF x x.2
    have hf : Function.Injective f := fun x y hxy ↦ Subtype.ext
      (mul_right_injective₀ hα (congrArg Subtype.val hxy :))
    exact (LinearMap.finrank_le_finrank_of_injective hf).not_gt (h ▸ hV)

end NumberField

 

section Tests

open NumberField Polynomial

 
private theorem bp265_pow_ne_two {p : ℕ} (hp : 2 ≤ p) (b : ℚ) : b ^ p ≠ 2 := by
  intro hb
  have hint : IsIntegral ℤ b := ⟨X ^ p - C 2, monic_X_pow_sub_C _ (by omega), by simp [hb]⟩
  obtain ⟨n, rfl⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
  have hn : n ^ p = 2 := by
    rw [algebraMap_int_eq, eq_intCast] at hb
    exact_mod_cast hb
  have hm : n.natAbs ^ p = 2 := by rw [← Int.natAbs_pow, hn]; rfl
  rcases Nat.lt_or_ge n.natAbs 2 with h | h
  · have : n.natAbs ^ p ≤ 1 := pow_le_one₀ (Nat.zero_le _) (by omega)
    omega
  · have : 2 ^ 2 ≤ n.natAbs ^ p :=
      (Nat.pow_le_pow_right (by norm_num) hp).trans (Nat.pow_le_pow_left h p)
    omega

private instance : Fact (Irreducible (X ^ 5 - C 2 : ℚ[X])) :=
  ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_five (bp265_pow_ne_two (by norm_num))⟩

private instance : Fact (Irreducible (X ^ 2 - C 2 : ℚ[X])) :=
  ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two (bp265_pow_ne_two le_rfl)⟩

private theorem bp265_finrank_adjoinRoot {p : ℕ} (hp : 0 < p) :
    finrank ℚ (AdjoinRoot (X ^ p - C 2 : ℚ[X])) = p := by
  rw [(AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero hp 2)).finrank, AdjoinRoot.powerBasis_dim,
    natDegree_X_pow_sub_C]



 
example (c : ℚ) :
    {μ : AdjoinRoot (X ^ 5 - C 2 : ℚ[X]) | μ ∈ Submodule.span ℤ
      {1, AdjoinRoot.root _, AdjoinRoot.root _ ^ 2} ∧ Algebra.norm ℚ μ = c}.Finite := by
  classical
  set θ := AdjoinRoot.root (X ^ 5 - C 2 : ℚ[X])
  refine finite_setOf_norm_eq _ (Submodule.fg_span (Set.toFinite _))
    (isNondegenerate_of_finrank_lt ?_ ?_) c
  · rw [bp265_finrank_adjoinRoot (by norm_num)]
    exact Nat.prime_five
  · rw [Submodule.span_span_of_tower, bp265_finrank_adjoinRoot (by norm_num),
      show ({1, θ, θ ^ 2} : Set _) = Set.range ![1, θ, θ ^ 2] by
        ext x
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Matrix.range_cons,
          Matrix.range_empty, Set.union_empty, Set.mem_union]]
    exact (finrank_range_le_card _).trans_lt (by simp)

 
example : AdjoinRoot.root (X ^ 5 - C 2 : ℚ[X]) ∈ Submodule.span ℤ
      {1, AdjoinRoot.root _, AdjoinRoot.root _ ^ 2} ∧
    Algebra.norm ℚ (AdjoinRoot.root (X ^ 5 - C 2 : ℚ[X])) = 2 := by
  refine ⟨Submodule.subset_span (by simp), ?_⟩
  have hf := X_pow_sub_C_ne_zero (show 0 < 5 by norm_num) (2 : ℚ)
  have := Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly (AdjoinRoot.powerBasis hf)
  rw [AdjoinRoot.powerBasis_gen, AdjoinRoot.powerBasis_dim, AdjoinRoot.minpoly_root hf,
    natDegree_X_pow_sub_C, leadingCoeff_X_pow_sub_C (by norm_num)] at this
  exact this.trans (by norm_num)



 
example : ¬ {μ : AdjoinRoot (X ^ 2 - C 2 : ℚ[X]) | μ ∈ Submodule.span ℤ
    {1, AdjoinRoot.root _} ∧ Algebra.norm ℚ μ = 1}.Finite := by
  set θ := AdjoinRoot.root (X ^ 2 - C 2 : ℚ[X])
  have hθ : θ ^ 2 = 2 := by
    have := AdjoinRoot.eval₂_root (X ^ 2 - C 2 : ℚ[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    rw [sub_eq_zero] at this
    rw [this]
    simp
  have hθi : IsIntegral ℤ θ := ⟨X ^ 2 - C 2, monic_X_pow_sub_C _ two_ne_zero, by simp [hθ]⟩
  set u := 1 + θ
  have hint : ∀ x : AdjoinRoot (X ^ 2 - C 2 : ℚ[X]), IsIntegral ℤ x →
      ∃ n : ℤ, (n : ℚ) = Algebra.norm ℚ x := fun x hx ↦ by
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp (Algebra.isIntegral_norm ℚ hx)
    exact ⟨n, by simpa using hn⟩
  obtain ⟨n, hn⟩ := hint u (isIntegral_one.add hθi)
  obtain ⟨m, hm⟩ := hint (θ - 1) (hθi.sub isIntegral_one)
  have hnm : n * m = 1 := by
    have := congrArg (Algebra.norm ℚ) (show u * (θ - 1) = 1 by linear_combination hθ)
    rw [map_mul, map_one, ← hn, ← hm] at this
    exact_mod_cast this
  have hN : Algebra.norm ℚ u ^ 2 = 1 := by
    rw [← hn]
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hnm with h | h <;> simp [h]
  have hmem : ∀ k : ℕ, u ^ (2 * k) ∈ Submodule.span ℤ ({1, θ} : Set _) := by
    have : ∀ k : ℕ, ∃ a b : ℤ, u ^ (2 * k) = a + b * θ := by
      intro k
      induction k with
      | zero => exact ⟨1, 0, by simp⟩
      | succ k ih =>
        obtain ⟨a, b, h⟩ := ih
        refine ⟨3 * a + 4 * b, 2 * a + 3 * b, ?_⟩
        rw [mul_add, mul_one, pow_add, h]
        push_cast
        linear_combination (a + 2 * b + b * θ) * hθ
    intro k
    obtain ⟨a, b, h⟩ := this k
    rw [h]
    refine Submodule.add_mem _ ?_ ?_
    · simpa using Submodule.smul_mem _ a (Submodule.subset_span (Set.mem_insert 1 {θ}))
    · simpa using Submodule.smul_mem _ b
        (Submodule.subset_span (Set.mem_insert_of_mem 1 (Set.mem_singleton θ)))
  let φ : AdjoinRoot (X ^ 2 - C 2 : ℚ[X]) →+* ℝ := AdjoinRoot.lift (algebraMap ℚ ℝ) √2 (by
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    simp)
  have hφ : φ θ = √2 := AdjoinRoot.lift_root _
  have hinj : Function.Injective fun k : ℕ ↦ u ^ (2 * k) := by
    intro k l hkl
    have h := congrArg φ hkl
    simp only [map_pow, u, map_add, map_one, hφ] at h
    have h1 : (1 : ℝ) < 1 + √2 := by
      have := Real.sqrt_pos.mpr (two_pos (α := ℝ))
      linarith
    have := pow_right_injective₀ (by linarith) h1.ne' h
    omega
  refine Set.infinite_of_injective_forall_mem hinj fun k ↦ ⟨hmem k, ?_⟩
  rw [pow_mul, map_pow, map_pow, hN, one_pow]

private instance : Fact (Irreducible (X ^ 2 - C (-1) : ℚ[X])) :=
  ⟨X_pow_sub_C_irreducible_of_prime Nat.prime_two fun b h ↦ by nlinarith [sq_nonneg b]⟩


 
private theorem bp265_norm_eq_of_gaussian (φ ψ : AdjoinRoot (X ^ 2 - C (-1) : ℚ[X]) →+* ℂ)
    (x : AdjoinRoot (X ^ 2 - C (-1) : ℚ[X])) : ‖φ x‖ = ‖ψ x‖ := by
  set θ := AdjoinRoot.root (X ^ 2 - C (-1) : ℚ[X])
  have hθ : θ ^ 2 = -1 := by
    have := AdjoinRoot.eval₂_root (X ^ 2 - C (-1) : ℚ[X])
    simp only [eval₂_sub, eval₂_X_pow, eval₂_C] at this
    rw [sub_eq_zero] at this
    rw [this]
    simp
  have hsq : ∀ χ : AdjoinRoot (X ^ 2 - C (-1) : ℚ[X]) →+* ℂ, χ θ ^ 2 = Complex.I ^ 2 := fun χ ↦ by
    rw [← map_pow, hθ, map_neg, map_one, Complex.I_sq]
  have hext : ∀ χ χ' : AdjoinRoot (X ^ 2 - C (-1) : ℚ[X]) →+* ℂ, χ θ = χ' θ → χ x = χ' x :=
    fun χ χ' h ↦ DFunLike.congr_fun (AdjoinRoot.algHom_ext (g₁ := χ.toRatAlgHom)
      (g₂ := χ'.toRatAlgHom) h) x
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp ((hsq ψ).trans (hsq φ).symm) with h | h
  · rw [hext ψ φ h]
  · have hconj : ((starRingEnd ℂ).comp φ) θ = ψ θ := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hsq φ) with h' | h' <;>
        simp [h, h', Complex.conj_I]
    rw [← hext _ _ hconj, RingHom.comp_apply, Complex.norm_conj]



 
example (c : ℚ) :
    {μ : AdjoinRoot (X ^ 2 - C (-1) : ℚ[X]) | μ ∈ Submodule.span ℤ {1, AdjoinRoot.root _} ∧
      Algebra.norm ℚ μ = c}.Finite :=
  finite_setOf_norm_eq _ (Submodule.fg_span (Set.toFinite _))
    (fun _ _ _ _ φ ψ x _ ↦ bp265_norm_eq_of_gaussian φ ψ x) c

end Tests
end
end BaysSec_265

section BaysSec_266




 





















































 

 public section

open IsDedekindDomain Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]



 
noncomputable def placeProd (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Set (AbsoluteValue K ℝ))
    (g : AbsoluteValue K ℝ → ℝ) : ℝ :=
  (∏ v : InfinitePlace K, T.mulIndicator g v.1 ^ v.mult) *
    ∏ P ∈ S, T.mulIndicator g (FinitePlace.mk P).1

 
noncomputable def relevantPlaces (S : Finset (HeightOneSpectrum (𝓞 K))) : Set (AbsoluteValue K ℝ) :=
  Set.range (fun v : InfinitePlace K ↦ v.1) ∪ (fun P ↦ (FinitePlace.mk P).1) '' (S : Set _)

variable (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Set (AbsoluteValue K ℝ))

 
set_option maxHeartbeats 800000 in
theorem finite_relevantPlaces : (relevantPlaces S).Finite :=
  (Set.finite_range _).union (S.finite_toSet.image _)

 
set_option maxHeartbeats 800000 in
theorem placeProd_inter_relevantPlaces (g : AbsoluteValue K ℝ → ℝ) :
    placeProd S (T ∩ relevantPlaces S) g = placeProd S T g := by
  unfold placeProd
  congr 1
  · refine Finset.prod_congr rfl fun v _ ↦ ?_
    have hv : v.1 ∈ relevantPlaces S := by unfold relevantPlaces; exact Or.inl ⟨v, rfl⟩
    by_cases hT : v.1 ∈ T
    · rw [Set.mulIndicator_of_mem (Set.mem_inter hT hv), Set.mulIndicator_of_mem hT]
    · rw [Set.mulIndicator_of_notMem (fun h : v.1 ∈ T ∩ relevantPlaces S ↦ hT h.1), Set.mulIndicator_of_notMem hT]
  · refine Finset.prod_congr rfl fun P hP ↦ ?_
    have hv : (FinitePlace.mk P).1 ∈ relevantPlaces S := by
      unfold relevantPlaces; exact Or.inr ⟨P, hP, rfl⟩
    by_cases hT : (FinitePlace.mk P).1 ∈ T
    · rw [Set.mulIndicator_of_mem (Set.mem_inter hT hv), Set.mulIndicator_of_mem hT]
    · rw [Set.mulIndicator_of_notMem (fun h : (FinitePlace.mk P).1 ∈ T ∩ relevantPlaces S ↦ hT h.1), Set.mulIndicator_of_notMem hT]

 
set_option maxHeartbeats 800000 in
theorem placeProd_mul (f g : AbsoluteValue K ℝ → ℝ) :
    placeProd S T (fun v ↦ f v * g v) = placeProd S T f * placeProd S T g := by
  simp only [placeProd, Set.mulIndicator_mul, mul_pow, Finset.prod_mul_distrib]
  ring

 
set_option maxHeartbeats 800000 in
theorem placeProd_congr {f g : AbsoluteValue K ℝ → ℝ} (h : ∀ v ∈ T, f v = g v) :
    placeProd S T f = placeProd S T g := by
  unfold placeProd
  rw [Set.mulIndicator_congr h]

omit [NumberField K] in
private theorem bp266_mulIndicator_nonneg {f : AbsoluteValue K ℝ → ℝ} (hf : ∀ v ∈ T, 0 ≤ f v)
    (v : AbsoluteValue K ℝ) : 0 ≤ T.mulIndicator f v := by
  by_cases hv : v ∈ T
  · rw [Set.mulIndicator_of_mem hv]; exact hf v hv
  · rw [Set.mulIndicator_of_notMem hv]; exact zero_le_one

omit [NumberField K] in
private theorem bp266_mulIndicator_pos {f : AbsoluteValue K ℝ → ℝ} (hf : ∀ v ∈ T, 0 < f v)
    (v : AbsoluteValue K ℝ) : 0 < T.mulIndicator f v := by
  by_cases hv : v ∈ T
  · rw [Set.mulIndicator_of_mem hv]; exact hf v hv
  · rw [Set.mulIndicator_of_notMem hv]; exact zero_lt_one

 
set_option maxHeartbeats 800000 in
theorem placeProd_nonneg {f : AbsoluteValue K ℝ → ℝ} (hf : ∀ v ∈ T, 0 ≤ f v) :
    0 ≤ placeProd S T f :=
  mul_nonneg (Finset.prod_nonneg fun _ _ ↦ pow_nonneg (bp266_mulIndicator_nonneg T hf _) _)
    (Finset.prod_nonneg fun _ _ ↦ bp266_mulIndicator_nonneg T hf _)

 
set_option maxHeartbeats 800000 in
theorem placeProd_pos {f : AbsoluteValue K ℝ → ℝ} (hf : ∀ v ∈ T, 0 < f v) :
    0 < placeProd S T f :=
  mul_pos (Finset.prod_pos fun _ _ ↦ pow_pos (bp266_mulIndicator_pos T hf _) _)
    (Finset.prod_pos fun _ _ ↦ bp266_mulIndicator_pos T hf _)

 
set_option maxHeartbeats 800000 in
theorem placeProd_le_placeProd {f g : AbsoluteValue K ℝ → ℝ} (hf : ∀ v ∈ T, 0 ≤ f v)
    (hfg : ∀ v ∈ T, f v ≤ g v) : placeProd S T f ≤ placeProd S T g := by
  have h0 := bp266_mulIndicator_nonneg T hf
  have h1 : ∀ v, T.mulIndicator f v ≤ T.mulIndicator g v := fun v ↦ by
    by_cases hv : v ∈ T
    · rw [Set.mulIndicator_of_mem hv, Set.mulIndicator_of_mem hv]; exact hfg v hv
    · rw [Set.mulIndicator_of_notMem hv, Set.mulIndicator_of_notMem hv]
  exact mul_le_mul
    (Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (h0 _) _) fun _ _ ↦
      pow_le_pow_left₀ (h0 _) (h1 _) _)
    (Finset.prod_le_prod₀ (fun _ _ ↦ h0 _) fun _ _ ↦ h1 _) (Finset.prod_nonneg fun _ _ ↦ h0 _)
    (Finset.prod_nonneg fun _ _ ↦ pow_nonneg ((h0 _).trans (h1 _)) _)

 
set_option maxHeartbeats 800000 in
theorem placeProd_inter_mul_diff (Q : Set (AbsoluteValue K ℝ)) (g : AbsoluteValue K ℝ → ℝ) :
    placeProd S (T ∩ Q) g * placeProd S (T \ Q) g = placeProd S T g := by
  have h : ∀ v, (T ∩ Q).mulIndicator g v * (T \ Q).mulIndicator g v = T.mulIndicator g v :=
    fun v ↦ by
      by_cases hT : v ∈ T <;> by_cases hQ : v ∈ Q <;> simp [hT, hQ]
  simp only [placeProd, ← h, mul_pow, Finset.prod_mul_distrib]
  ring


 
set_option maxHeartbeats 800000 in
theorem one_le_placeProd_univ_of_mem_integer {a : K}
    (ha : a ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) (ha0 : a ≠ 0) :
    1 ≤ placeProd S Set.univ (fun v ↦ v a) := by
  have h := mulHeight_le_prod_of_forall_mem_integer S (x := fun _ : Unit ↦ a)
    (fun h ↦ ha0 (congrFun h ())) fun _ ↦ ha
  rw [mulHeight_eq_one_of_subsingleton] at h
  refine h.trans_eq ?_
  simp only [ciSup_const, placeProd, Set.mulIndicator_univ]
  rfl


 
set_option maxHeartbeats 800000 in
theorem one_le_placeProd_univ {a : K} (ha : IsIntegral ℤ a) (ha0 : a ≠ 0) :
    1 ≤ placeProd S Set.univ (fun v ↦ v a) :=
  one_le_placeProd_univ_of_mem_integer S (mem_integer_of_isIntegral ha) ha0


 
set_option maxHeartbeats 800000 in
theorem placeProd_univ_iSup_mul {ι : Type*} (β : K) (x : ι → K) :
    placeProd S Set.univ (fun v ↦ ⨆ i, v (β * x i)) =
      placeProd S Set.univ (fun v ↦ v β) * placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) := by
  rw [← placeProd_mul]
  refine placeProd_congr S _ fun v _ ↦ ?_
  simp only [map_mul]
  exact (Real.mul_iSup_of_nonneg (apply_nonneg _ _) _).symm

 
set_option maxHeartbeats 800000 in
theorem placeProd_univ_eq_one_of_mem_unit {u : Kˣ}
    (hu : u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    placeProd S Set.univ (fun v ↦ v (u : K)) = 1 := by
  refine Eq.trans ?_ (prod_apply_eq_one_of_mem_unit S hu)
  simp only [placeProd, Set.mulIndicator_univ]
  rfl

 
set_option maxHeartbeats 800000 in
theorem placeProd_univ_mul_unit (a : K) {u : Kˣ}
    (hu : u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    placeProd S Set.univ (fun v ↦ v (a * u)) = placeProd S Set.univ (fun v ↦ v a) := by
  simp only [map_mul]
  rw [placeProd_mul, placeProd_univ_eq_one_of_mem_unit S hu, mul_one]

 
set_option maxHeartbeats 800000 in
theorem mulHeight_le_placeProd_univ {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0)
    (hxS : ∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) :
    mulHeight x ≤ placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) := by
  refine (mulHeight_le_prod_of_forall_mem_integer S hx hxS).trans_eq ?_
  simp only [placeProd, Set.mulIndicator_univ]
  rfl

 
set_option maxHeartbeats 800000 in
theorem placeProd_prod {α : Type*} (s : Finset α) (f : α → AbsoluteValue K ℝ → ℝ) :
    placeProd S T (fun v ↦ ∏ a ∈ s, f a v) = ∏ a ∈ s, placeProd S T (f a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [placeProd]
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha]
    rw [placeProd_mul, ih]

open scoped Classical in
 
set_option maxHeartbeats 800000 in
theorem mulHeight_eq_placeProd_mul_finprod {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    mulHeight x = placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) *
      ∏ᶠ P : HeightOneSpectrum (𝓞 K), if P ∈ S then 1 else ⨆ i, FinitePlace.mk P (x i) := by
  set F : HeightOneSpectrum (𝓞 K) → ℝ := fun P ↦ ⨆ i, FinitePlace.mk P (x i) with hF
  have h1 : Function.HasFiniteMulSupport fun P ↦ if P ∈ S then F P else 1 :=
    S.finite_toSet.subset fun P hP ↦ by
      by_contra h
      exact hP (by simp [show P ∉ S by simpa using h])
  have h2 : Function.HasFiniteMulSupport fun P ↦ if P ∈ S then 1 else F P :=
    (hasFiniteMulSupport_iSup_mk hx).subset fun P hP ↦ by
      rw [Function.mem_mulSupport] at hP ⊢
      split_ifs at hP
      · exact absurd rfl hP
      · exact hP
  have hS : ∏ᶠ P, (if P ∈ S then F P else 1) = ∏ P ∈ S, F P := by
    rw [finprod_eq_finsetProd_of_mulSupport_subset _ (s := S) fun P hP ↦ ?_]
    · exact Finset.prod_congr rfl fun P hP ↦ by simp [hP]
    · by_contra h
      exact hP (by simp [show P ∉ S by simpa using h])
  have hsplit : ∏ᶠ P, F P = (∏ P ∈ S, F P) * ∏ᶠ P, (if P ∈ S then 1 else F P) := by
    rw [← hS, ← finprod_mul_distrib h1 h2]
    exact finprod_congr fun P ↦ by split_ifs <;> simp
  rw [NumberField.mulHeight_eq hx, finprod_iSup_eq, hsplit, ← mul_assoc]
  simp only [placeProd, Set.mulIndicator_univ]
  rfl

open scoped Classical in


 
set_option maxHeartbeats 800000 in
theorem mulHeight_mul_unit_mul_placeProd {ι : Type*} [Finite ι] {α : ι → K} (hα : α ≠ 0)
    (u : ι → Kˣ) (hu : ∀ i, u i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) :
    mulHeight (fun i ↦ α i * u i) * placeProd S Set.univ (fun v ↦ ⨆ i, v (α i)) =
      mulHeight α * placeProd S Set.univ (fun v ↦ ⨆ i, v (α i * u i)) := by
  have hαu : (fun i ↦ α i * (u i : K)) ≠ 0 := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hα
    exact Function.ne_iff.mpr ⟨i, mul_ne_zero hi (u i).ne_zero⟩
  have hoff : (∏ᶠ P : HeightOneSpectrum (𝓞 K),
      if P ∈ S then 1 else ⨆ i, FinitePlace.mk P (α i * u i)) =
      ∏ᶠ P : HeightOneSpectrum (𝓞 K), if P ∈ S then 1 else ⨆ i, FinitePlace.mk P (α i) :=
    finprod_congr fun P ↦ by
      split_ifs with hP
      · rfl
      · refine iSup_congr fun i ↦ ?_
        have h1 : FinitePlace.mk P (u i : K) = 1 :=
          (FinitePlace.mk_apply_eq_one_iff P _).2
            (Set.unit_valuation_eq_one (S : Set (HeightOneSpectrum (𝓞 K))) K ⟨u i, hu i⟩
              (by simpa using hP))
        rw [map_mul, h1, mul_one]
  rw [mulHeight_eq_placeProd_mul_finprod S hαu, mulHeight_eq_placeProd_mul_finprod S hα, hoff]
  ring

open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem placeProd_iSup_le_mulHeight_of_eq_one {ι : Type*} [Finite ι] {x : ι → K} {i₀ : ι}
    (h : x i₀ = 1) : placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) ≤ mulHeight x := by
  have hx : x ≠ 0 := fun h0 ↦ one_ne_zero (h.symm.trans (congrFun h0 i₀))
  rw [mulHeight_eq_placeProd_mul_finprod S hx]
  refine le_mul_of_one_le_right
    (placeProd_nonneg S _ fun v _ ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
    (finprod_induction (1 ≤ ·) le_rfl (fun a b ha hb ↦ one_le_mul_of_one_le_of_one_le ha hb)
      fun P ↦ ?_)
  split_ifs
  · exact le_rfl
  · exact Finite.le_ciSup_of_le i₀ (by rw [h, map_one])

 
set_option maxHeartbeats 800000 in
theorem house_le_iSup_house {ι : Type*} [Finite ι] (x : ι → K) (i : ι) :
    house (x i) ≤ ⨆ j, house (x j) :=
  le_ciSup (f := fun j ↦ house (x j)) (Finite.bddAbove_range _) i

 
set_option maxHeartbeats 800000 in
theorem one_le_iSup_house {ι : Type*} [Finite ι] {x : ι → K} {i : ι} (hi : IsIntegral ℤ (x i))
    (hi0 : x i ≠ 0) : 1 ≤ ⨆ j, house (x j) :=
  (one_le_house_of_isIntegral hi hi0).trans (house_le_iSup_house x i)


 
set_option maxHeartbeats 800000 in
theorem mulHeight_le_iSup_house_pow {ι : Type*} [Finite ι] {x : ι → K} (hx : x ≠ 0)
    (hint : ∀ i, IsIntegral ℤ (x i)) :
    mulHeight x ≤ (⨆ i, house (x i)) ^ finrank ℚ K := by
  have h := mulHeight_le_prod_of_forall_mem_integer (∅ : Finset (HeightOneSpectrum (𝓞 K))) hx
    fun i ↦ mem_integer_of_isIntegral (hint i)
  rw [Finset.prod_empty, mul_one] at h
  refine h.trans ?_
  rw [← InfinitePlace.sum_mult_eq, ← Finset.prod_pow_eq_pow_sum]
  have h0 : ∀ v : InfinitePlace K, 0 ≤ ⨆ i, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun i ↦ apply_nonneg _ _
  refine Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (h0 v) _) fun v _ ↦
    pow_le_pow_left₀ (h0 v) ?_ _
  exact ciSup_mono (Finite.bddAbove_range _) fun i ↦
    (v.norm_embedding_eq (x i)).symm.le.trans (norm_embedding_le_house _ _)


 
set_option maxHeartbeats 800000 in
theorem exists_pos_forall_le_of_finite {α β : Type*} {s : Set β} (hs : s.Finite)
    {f g : α → ℝ} (hf : ∀ x, 0 ≤ f x) {A : β → α → Prop}
    (hA : ∀ b ∈ s, ∃ C > 0, ∀ x, A b x → C * f x ≤ g x) :
    ∃ C > 0, ∀ x, (∃ b ∈ s, A b x) → C * f x ≤ g x := by
  classical
  obtain ⟨t, rfl⟩ := hs.exists_finset_coe
  induction t using Finset.induction_on with
  | empty => exact ⟨1, one_pos, fun x ⟨b, hb, _⟩ ↦ absurd hb (by simp)⟩
  | insert a t _ ih =>
    obtain ⟨C₁, hC₁, h₁⟩ := ih t.finite_toSet fun b hb ↦ hA b (by simp [Finset.mem_coe.mp hb])
    obtain ⟨C₂, hC₂, h₂⟩ := hA a (by simp)
    refine ⟨min C₁ C₂, lt_min hC₁ hC₂, fun x ⟨b, hb, hbx⟩ ↦ ?_⟩
    rcases Finset.mem_insert.mp (Finset.mem_coe.mp hb) with rfl | hb
    · exact (mul_le_mul_of_nonneg_right (min_le_right _ _) (hf x)).trans (h₂ x hbx)
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (hf x)).trans (h₁ x ⟨b, hb, hbx⟩)

end NumberField
end
end BaysSec_266

section BaysSec_267




 

















































 

 public section

open IsDedekindDomain Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]


 
noncomputable def sumForms (r : AbsoluteValue K ℝ → Option ι) :
    AbsoluteValue K ℝ → ι → Dual K (ι → K) :=
  fun v ↦ match r v with
  | none => fun i ↦ LinearMap.proj i
  | some a => Function.update (fun i ↦ LinearMap.proj i) a (∑ j, LinearMap.proj j)

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem linearIndependent_sumForms (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ) :
    LinearIndependent K (sumForms r v) := by
  unfold sumForms
  cases r v with
  | none =>
    rw [Fintype.linearIndependent_iff]
    intro g hg k
    have h := congrArg (fun φ : Dual K (ι → K) ↦ φ (Pi.single k 1)) hg
    simpa [LinearMap.sum_apply, Pi.single_apply] using h
  | some a =>
    set F := Function.update (fun i ↦ (LinearMap.proj i : Dual K (ι → K))) a
      (∑ j, LinearMap.proj j) with hF
    have hval : ∀ i k, F i (Pi.single k 1) = if i = a then 1 else if i = k then 1 else 0 := by
      intro i k
      by_cases hi : i = a
      · subst hi
        simp [hF, Pi.single_apply]
      · simp [hF, hi, Pi.single_apply]
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hev : ∀ k, ∑ i, g i * F i (Pi.single k 1) = 0 := by
      intro k
      have h := congrArg (fun φ : Dual K (ι → K) ↦ φ (Pi.single k 1)) hg
      simpa only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
        LinearMap.zero_apply] using h
    have h0 : g a = 0 := by
      have h := hev a
      rw [Finset.sum_eq_single a (fun i _ hi ↦ by simp [hval, hi]) (by simp)] at h
      simpa [hval] using h
    intro k
    by_cases hk : k = a
    · rwa [hk]
    · have h := hev k
      rw [Finset.sum_eq_add a k (Ne.symm hk) (fun i _ ⟨hia, hik⟩ ↦ by simp [hval, hia, hik])
        (by simp) (by simp)] at h
      simpa [hval, hk, h0] using h

omit [NumberField K] in


 
set_option maxHeartbeats 800000 in
theorem prod_sumForms_mul (r : AbsoluteValue K ℝ → Option ι) (x : ι → K)
    (v : AbsoluteValue K ℝ) (hr : ∀ i, r v = some i → v (x i) = ⨆ j, v (x j)) :
    (∏ i, v (sumForms r v i x)) *
        {w | (r w).isSome}.mulIndicator (fun w ↦ ⨆ j, w (x j)) v =
      {w | (r w).isSome}.mulIndicator (fun w ↦ w (∑ j, x j)) v * ∏ i, v (x i) := by
  cases h : r v with
  | none =>
    have hv : v ∉ {w | (r w).isSome} := by simp [h]
    rw [Set.mulIndicator_of_notMem hv, Set.mulIndicator_of_notMem hv]
    simp [sumForms, h]
  | some a =>
    have hv : v ∈ {w | (r w).isSome} := by simp [h]
    rw [Set.mulIndicator_of_mem hv, Set.mulIndicator_of_mem hv, ← hr a h]
    have hfun : (fun i ↦ v (sumForms r v i x)) =
        Function.update (fun i ↦ v (x i)) a (v (∑ j, x j)) := by
      funext i
      by_cases hi : i = a
      · subst hi
        simp [sumForms, h]
      · simp [sumForms, h, hi]
    rw [show (∏ i, v (sumForms r v i x)) = ∏ i, Function.update (fun i ↦ v (x i)) a
      (v (∑ j, x j)) i from congrArg (fun f ↦ ∏ i, f i) hfun,
      Finset.prod_update_of_mem (Finset.mem_univ a), ← Finset.mul_prod_erase _ _
        (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
    ring




 
set_option maxHeartbeats 800000 in
theorem affineProd_sumForms_mul (S : Finset (HeightOneSpectrum (𝓞 K)))
    (r : AbsoluteValue K ℝ → Option ι) (x : ι → K)
    (hr : ∀ v i, r v = some i → v (x i) = ⨆ j, v (x j)) :
    affineProd S (fun v ↦ v) (sumForms r) x *
        placeProd S {w | (r w).isSome} (fun w ↦ ⨆ j, w (x j)) =
      (∏ i, placeProd S Set.univ (fun w ↦ w (x i))) *
        placeProd S {w | (r w).isSome} (fun w ↦ w (∑ j, x j)) := by
  have key := fun v ↦ prod_sumForms_mul r x v (hr v)
  have hU : ∏ i, placeProd S Set.univ (fun w ↦ w (x i)) =
      (∏ v : InfinitePlace K, (∏ i, v.1 (x i)) ^ v.mult) *
        ∏ P ∈ S, ∏ i, (FinitePlace.mk P).1 (x i) := by
    simp only [placeProd, Set.mulIndicator_univ, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun v _ ↦ Finset.prod_pow _ _ _
    · exact Finset.prod_comm
  rw [hU]
  unfold affineProd placeProd
  change (∏ v : InfinitePlace K, (∏ i, v.1 (sumForms r v.1 i x)) ^ v.mult) *
      (∏ P ∈ S, ∏ i, (FinitePlace.mk P).1 (sumForms r (FinitePlace.mk P).1 i x)) *
    ((∏ v : InfinitePlace K, {w | (r w).isSome}.mulIndicator (fun w ↦ ⨆ j, w (x j)) v.1
        ^ v.mult) *
      ∏ P ∈ S, {w | (r w).isSome}.mulIndicator (fun w ↦ ⨆ j, w (x j)) (FinitePlace.mk P).1) = _
  calc _ = (∏ v : InfinitePlace K, ((∏ i, v.1 (sumForms r v.1 i x)) *
            {w | (r w).isSome}.mulIndicator (fun w ↦ ⨆ j, w (x j)) v.1) ^ v.mult) *
          ∏ P ∈ S, ((∏ i, (FinitePlace.mk P).1 (sumForms r (FinitePlace.mk P).1 i x)) *
            {w | (r w).isSome}.mulIndicator (fun w ↦ ⨆ j, w (x j)) (FinitePlace.mk P).1) := by
        simp only [mul_pow, Finset.prod_mul_distrib]
        ring
    _ = (∏ v : InfinitePlace K, ({w | (r w).isSome}.mulIndicator (fun w ↦ w (∑ j, x j)) v.1 *
            ∏ i, v.1 (x i)) ^ v.mult) *
          ∏ P ∈ S, ({w | (r w).isSome}.mulIndicator (fun w ↦ w (∑ j, x j)) (FinitePlace.mk P).1 *
            ∏ i, (FinitePlace.mk P).1 (x i)) := by
        congr 1
        · exact Finset.prod_congr rfl fun v _ ↦ by rw [key]
        · exact Finset.prod_congr rfl fun P _ ↦ key _
    _ = _ := by
        simp only [mul_pow, Finset.prod_mul_distrib]
        ring

omit [NumberField K] in



 
set_option maxHeartbeats 800000 in
theorem prod_sumForms_mul_eq_prod_option (r : AbsoluteValue K ℝ → Option ι)
    (v : AbsoluteValue K ℝ) {y : Option ι → K} (hy : ∑ o, y o = 0) :
    (∏ i, v (sumForms r v i fun i ↦ y (some i))) * v (y (r v)) = ∏ o, v (y o) := by
  rw [Fintype.prod_option]
  have hsum : v (∑ j, y (some j)) = v (y none) := by
    rw [Fintype.sum_option, add_comm, add_eq_zero_iff_eq_neg] at hy
    rw [hy, map_neg_eq_map]
  cases h : r v with
  | none => simp [sumForms, h, mul_comm]
  | some a =>
    have hfun : (fun i ↦ v (sumForms r v i fun i ↦ y (some i))) =
        Function.update (fun i ↦ v (y (some i))) a (v (y none)) := by
      funext i
      by_cases hi : i = a
      · subst hi
        simp [sumForms, h, hsum]
      · simp [sumForms, h, hi]
    rw [show (∏ i, v (sumForms r v i fun i ↦ y (some i))) = ∏ i, Function.update
      (fun i ↦ v (y (some i))) a (v (y none)) i from congrArg (fun f ↦ ∏ i, f i) hfun,
      Finset.prod_update_of_mem (Finset.mem_univ a), ← Finset.mul_prod_erase _ _
        (Finset.mem_univ a), Finset.sdiff_singleton_eq_erase]
    ring



 
set_option maxHeartbeats 800000 in
theorem affineProd_sumForms_mul_eq_prod_option (S : Finset (HeightOneSpectrum (𝓞 K)))
    (r : AbsoluteValue K ℝ → Option ι) {y : Option ι → K} (hy : ∑ o, y o = 0) :
    affineProd S (fun v ↦ v) (sumForms r) (fun i ↦ y (some i)) *
        placeProd S Set.univ (fun v ↦ v (y (r v))) =
      ∏ o, placeProd S Set.univ (fun v ↦ v (y o)) := by
  have key := fun v ↦ prod_sumForms_mul_eq_prod_option r v hy
  have hU : ∏ o, placeProd S Set.univ (fun w ↦ w (y o)) =
      (∏ v : InfinitePlace K, (∏ o, v.1 (y o)) ^ v.mult) *
        ∏ P ∈ S, ∏ o, (FinitePlace.mk P).1 (y o) := by
    simp only [placeProd, Set.mulIndicator_univ, Finset.prod_mul_distrib]
    congr 1
    · rw [Finset.prod_comm]
      exact Finset.prod_congr rfl fun v _ ↦ Finset.prod_pow _ _ _
    · exact Finset.prod_comm
  rw [hU]
  unfold affineProd placeProd
  simp only [Set.mulIndicator_univ, Algebra.algebraMap_self, RingHom.id_apply]
  calc _ = (∏ v : InfinitePlace K, ((∏ i, v.1 (sumForms r v.1 i fun i ↦ y (some i))) *
            v.1 (y (r v.1))) ^ v.mult) *
          ∏ P ∈ S, ((∏ i, (FinitePlace.mk P).1
            (sumForms r (FinitePlace.mk P).1 i fun i ↦ y (some i))) *
            (FinitePlace.mk P).1 (y (r (FinitePlace.mk P).1))) := by
        simp only [mul_pow, Finset.prod_mul_distrib]
        ring
    _ = _ := by simp only [key]

omit [NumberField K] in


 
set_option maxHeartbeats 800000 in
theorem apply_sumForms_le_iSup (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ)
    {y : Option ι → K} (hy : ∑ o, y o = 0) (hr : v (y (r v)) = ⨆ o, v (y o)) (i : ι) :
    v (sumForms r v i fun i ↦ y (some i)) ≤ ⨆ j, v (y (some j)) := by
  have hle : ∀ j, v (y (some j)) ≤ ⨆ j, v (y (some j)) := fun j ↦
    le_ciSup (f := fun j ↦ v (y (some j))) (Finite.bddAbove_range _) j
  have hsum : v (∑ j, y (some j)) = v (y none) := by
    rw [Fintype.sum_option, add_comm, add_eq_zero_iff_eq_neg] at hy
    rw [hy, map_neg_eq_map]
  cases h : r v with
  | none => simpa [sumForms, h] using hle i
  | some a =>
    rw [h] at hr
    by_cases hi : i = a
    · subst hi
      have hval : v (sumForms r v i fun i ↦ y (some i)) = v (y none) := by
        simp [sumForms, h, hsum]
      rw [hval]
      exact (le_ciSup (f := fun o ↦ v (y o)) (Finite.bddAbove_range _) none).trans
        (hr.symm.le.trans (hle i))
    · simpa [sumForms, h, hi] using hle i

omit [NumberField K] in

 
set_option maxHeartbeats 800000 in
theorem det_pi_sumForms (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ) :
    LinearMap.det (LinearMap.pi (sumForms r v)) = 1 := by
  unfold sumForms
  cases r v with
  | none =>
    have h : LinearMap.pi (fun i ↦ (LinearMap.proj i : Dual K (ι → K))) = LinearMap.id := by
      ext; simp
    rw [h, LinearMap.det_id]
  | some a =>
    rw [← LinearMap.det_toMatrix (Pi.basisFun K ι)]
    have hM : LinearMap.toMatrix (Pi.basisFun K ι) (Pi.basisFun K ι) (LinearMap.pi
        (Function.update (fun i ↦ (LinearMap.proj i : Dual K (ι → K))) a
          (∑ j, LinearMap.proj j))) =
        (1 : Matrix ι ι K).updateRow a (∑ k, (1 : K) • (1 : Matrix ι ι K) k) := by
      ext i j
      rw [LinearMap.toMatrix_apply, Pi.basisFun_apply, Pi.basisFun_repr]
      by_cases hi : i = a
      · subst hi
        simp only [Matrix.updateRow_self, one_smul]
        rw [show (∑ k, (1 : Matrix ι ι K) k) = fun j ↦ ∑ k, (1 : Matrix ι ι K) k j from
          funext fun j ↦ Finset.sum_apply j _ _]
        simp [Pi.single_apply, Matrix.one_apply]
      · simp [hi, Pi.single_apply, Matrix.one_apply]
    rw [hM, Matrix.det_updateRow_sum, Matrix.det_one, smul_eq_mul, mul_one]

omit [NumberField K] in

 
set_option maxHeartbeats 800000 in
theorem iSup_le_card_mul_iSup_sumForms (r : AbsoluteValue K ℝ → Option ι)
    (v : AbsoluteValue K ℝ) (y : ι → K) :
    ⨆ j, v (y j) ≤ Fintype.card ι * ⨆ i, v (sumForms r v i y) := by
  set M := ⨆ i, v (sumForms r v i y) with hM
  have hle : ∀ i, v (sumForms r v i y) ≤ M := fun i ↦
    le_ciSup (f := fun i ↦ v (sumForms r v i y)) (Finite.bddAbove_range _) i
  have hM0 : 0 ≤ M := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun j ↦ ?_) (by positivity)
  have hn : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 (Fintype.card_pos_iff.2 ⟨j⟩)
  have hoth : ∀ i, r v ≠ some i → v (y i) ≤ M := fun i hi ↦ by
    have := hle i
    cases h : r v with
    | none => simpa [sumForms, h] using this
    | some a =>
      have hia : i ≠ a := fun e ↦ hi (by rw [h, e])
      simpa [sumForms, h, hia] using this
  by_cases hj : r v = some j
  · have hsum : v (∑ i, y i) ≤ M := by simpa [sumForms, hj] using hle j
    have he : y j = (∑ i, y i) - ∑ i ∈ Finset.univ.erase j, y i := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      ring
    have hrest : ∑ i ∈ Finset.univ.erase j, v (y i) ≤ ∑ _i ∈ Finset.univ.erase j, M :=
      Finset.sum_le_sum fun i hi ↦ hoth i fun h ↦
        Finset.ne_of_mem_erase hi (Option.some_injective _ (hj.symm.trans h)).symm
    have hcard : ((Finset.univ.erase j).card : ℝ) + 1 = Fintype.card ι := by
      exact_mod_cast Finset.card_erase_add_one (Finset.mem_univ j)
    rw [Finset.sum_const, nsmul_eq_mul] at hrest
    calc v (y j) = v ((∑ i, y i) + -∑ i ∈ Finset.univ.erase j, y i) := by
          rw [← sub_eq_add_neg, ← he]
      _ ≤ v (∑ i, y i) + v (∑ i ∈ Finset.univ.erase j, y i) := by
          rw [← map_neg_eq_map v (∑ i ∈ Finset.univ.erase j, y i)]
          exact v.add_le _ _
      _ ≤ M + ∑ i ∈ Finset.univ.erase j, v (y i) := by gcongr; exact v.sum_le _ _
      _ ≤ Fintype.card ι * M := by rw [← hcard]; linarith
  · exact (hoth j hj).trans (le_mul_of_one_le_left hM0 hn)

omit [NumberField K] in

 
set_option maxHeartbeats 800000 in
theorem sumForms_ne_zero (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ)
    {y : Option ι → K} (hy : ∑ o, y o = 0) (hy0 : ∀ o, y o ≠ 0) (i : ι) :
    sumForms r v i (fun i ↦ y (some i)) ≠ 0 := by
  have hsum : ∑ j, y (some j) = -y none := by
    rw [Fintype.sum_option, add_comm, add_eq_zero_iff_eq_neg] at hy
    exact hy
  cases h : r v with
  | none => simpa [sumForms, h] using hy0 (some i)
  | some a =>
    by_cases hi : i = a
    · subst hi
      simpa [sumForms, h, hsum] using hy0 none
    · simpa [sumForms, h, hi] using hy0 (some i)

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem sumForms_mem_range (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ) (i : ι) :
    sumForms r v i ∈
      Set.range fun o : Option ι ↦ o.elim (∑ j, LinearMap.proj j) fun j ↦ LinearMap.proj j := by
  cases h : r v with
  | none => exact ⟨some i, by simp [sumForms, h]⟩
  | some a =>
    by_cases hi : i = a
    · subst hi
      exact ⟨none, by simp [sumForms, h]⟩
    · exact ⟨some i, by simp [sumForms, h, hi]⟩

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem sumForms_basisFun (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ) (i j : ι) :
    sumForms r v i (Pi.basisFun K ι j) = 0 ∨ sumForms r v i (Pi.basisFun K ι j) = 1 := by
  obtain ⟨o, ho⟩ := sumForms_mem_range r v i
  rw [← ho]
  cases o with
  | none => exact Or.inr (by simp)
  | some k =>
    by_cases hk : j = k
    · exact Or.inr (by simp [hk])
    · exact Or.inl (by simp [Ne.symm hk])

omit [NumberField K] in

 
set_option maxHeartbeats 800000 in
theorem apply_sumForms_eq (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ)
    {y : Option ι → K} (hy : ∑ o, y o = 0) (i : ι) :
    v (sumForms r v i fun i ↦ y (some i)) = v (y (if r v = some i then none else some i)) := by
  have hsum : v (∑ j, y (some j)) = v (y none) := by
    rw [Fintype.sum_option, add_comm, add_eq_zero_iff_eq_neg] at hy
    rw [hy, map_neg_eq_map]
  cases h : r v with
  | none => simp [sumForms, h]
  | some a =>
    by_cases hi : i = a
    · subst hi
      simp [sumForms, h, hsum]
    · simp [sumForms, h, hi, Ne.symm hi]

omit [NumberField K] in

 
set_option maxHeartbeats 800000 in
theorem det_sumForms_apply (r : AbsoluteValue K ℝ → Option ι) (v : AbsoluteValue K ℝ)
    (y : ι → ι → K) :
    (Matrix.of fun i j ↦ sumForms r v i (y j)).det = (Pi.basisFun K ι).det y := by
  have hM : (Matrix.of fun i j ↦ sumForms r v i (y j)) =
      LinearMap.toMatrix' (LinearMap.pi (sumForms r v)) * (Matrix.of y).transpose := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, LinearMap.toMatrix'_apply, LinearMap.pi_apply,
      Matrix.transpose_apply]
    conv_lhs => rw [LinearMap.pi_apply_eq_sum_univ (sumForms r v i)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    funext l
    rw [Pi.single_apply]
    exact if_congr eq_comm rfl rfl
  rw [hM, Matrix.det_mul, LinearMap.det_toMatrix', det_pi_sumForms, one_mul,
    Matrix.det_transpose, Pi.basisFun_det_apply]

omit [DecidableEq ι] in


 
set_option maxHeartbeats 800000 in
theorem mulHeight_elim_neg_sum_le [Nonempty ι] (z : ι → K) :
    mulHeight (fun o : Option ι ↦ o.elim (-∑ i, z i) z) ≤
      (Fintype.card ι : ℝ) ^ finrank ℚ K * mulHeight z := by
  have hn : (1 : ℝ) ≤ Fintype.card ι := Nat.one_le_cast.2 Fintype.card_pos
  rcases eq_or_ne z 0 with rfl | hz
  · have : (fun o : Option ι ↦ o.elim (-∑ i, (0 : ι → K) i) 0) = 0 := by
      funext o
      cases o <;> simp
    rw [this, mulHeight_zero, mulHeight_zero, mul_one]
    exact one_le_pow₀ hn
  have hz' : Finsupp.equivFunOnFinite.symm z ≠ 0 := fun h ↦
    hz (by rw [← Finsupp.coe_equivFunOnFinite_symm z, h, Finsupp.coe_zero])
  have hle : ∀ v : AbsoluteValue K ℝ, ∀ c : ℝ, (∀ i, v (z i) ≤ c * ⨆ j, v (z j)) →
      v (-∑ i, z i) ≤ c * ⨆ j, v (z j) →
      (⨆ o : Option ι, v (o.elim (-∑ i, z i) z)) ≤ c * ⨆ j, v (z j) := fun v c h1 h2 ↦ by
    have : Nonempty (Option ι) := ⟨none⟩
    exact ciSup_le fun o ↦ by cases o with
      | none => exact h2
      | some i => exact h1 i
  have hsup : ∀ v : AbsoluteValue K ℝ, ∀ i, v (z i) ≤ ⨆ j, v (z j) := fun v i ↦
    le_ciSup (f := fun j ↦ v (z j)) (Finite.bddAbove_range _) i
  have h := Finsupp.mulHeight_le_pow_of_forall_iSup_le (p := 1)
    (z := Finsupp.equivFunOnFinite.symm fun o : Option ι ↦ o.elim (-∑ i, z i) z) hz' hn
    (fun v _ ↦ by
      simp only [Finsupp.coe_equivFunOnFinite_symm, pow_one]
      refine hle v _ (fun i ↦ (hsup v i).trans (le_mul_of_one_le_left
        (Real.iSup_nonneg fun _ ↦ v.nonneg _) hn)) ?_
      rw [map_neg_eq_map]
      calc v (∑ i, z i) ≤ ∑ i, v (z i) := v.sum_le _ _
        _ ≤ ∑ _i : ι, ⨆ j, v (z j) := Finset.sum_le_sum fun i _ ↦ hsup v i
        _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ])
    (fun v hv ↦ by
      simp only [Finsupp.coe_equivFunOnFinite_symm, pow_one]
      rw [← one_mul (⨆ j, v (z j))]
      refine hle v 1 (fun i ↦ (one_mul (⨆ j, v (z j))).symm ▸ hsup v i) ?_
      rw [map_neg_eq_map, one_mul]
      obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
      refine ((AdmissibleAbsValues.isNonarchimedean v hv).apply_sum_le_sup
        Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun i _ ↦ hsup v i))
  rw [← Finsupp.mulHeight_coe_eq, ← Finsupp.mulHeight_coe_eq, pow_one,
    totalWeight_eq_finrank] at h
  simpa using h

end NumberField
end
end BaysSec_267

section BaysSec_268




 
































 

 public section

open IsDedekindDomain Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K)))

 
set_option maxHeartbeats 800000 in
theorem house_le_of_forall_infinitePlace_le {α : K} {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ w : InfinitePlace K, w α ≤ B) : house α ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).2 fun φ ↦ ?_
  rw [canonicalEmbedding.apply_at, ← InfinitePlace.apply]
  exact h _




 
set_option maxHeartbeats 800000 in
theorem exists_pos_forall_exists_unit_house_le (ι : Type*) [Finite ι] :
    ∃ C > 0, ∀ x : ι → K, x ≠ 0 → (∀ i, x i ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
      ∃ u : Kˣ, u ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
        (∀ i, IsIntegral ℤ ((u : K) * x i)) ∧
        ∀ i, house ((u : K) * x i) ≤
          C * placeProd S Set.univ (fun v ↦ ⨆ i, v (x i)) ^ (finrank ℚ K : ℝ)⁻¹ := by
  obtain ⟨R, hR0, hR⟩ := SUnit.exists_forall_abs_log_sub_le S
  set D : ℝ := ((finrank ℚ K : ℕ) : ℝ) with hD
  have hDpos : 0 < D := Nat.cast_pos.mpr finrank_pos
  set A : ℝ := S.card * R with hA
  refine ⟨Real.exp (A / D + R), Real.exp_pos _, fun x hx hxS ↦ ?_⟩
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ⨆ i, v (x i) with hMdef
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have hle : ∀ (v : AbsoluteValue K ℝ) i, v (x i) ≤ M v :=
    fun v i ↦ le_ciSup (f := fun i ↦ v (x i)) (Finite.bddAbove_range _) i
  have hMpos : ∀ v, 0 < M v := fun v ↦ (v.pos hi₀).trans_le (hle v i₀)
  set Linf : ℝ := ∑ w : InfinitePlace K, (w.mult : ℝ) * Real.log (M w.1) with hLinf
  set Lfin : ℝ := ∑ P ∈ S, Real.log (M (FinitePlace.mk P).1) with hLfin
  set L : ℝ := Real.log (placeProd S Set.univ M) with hLdef
  have hL : L = Linf + Lfin := by
    have hP : placeProd S Set.univ M =
        (∏ w : InfinitePlace K, M w.1 ^ w.mult) * ∏ P ∈ S, M (FinitePlace.mk P).1 := by
      simp only [placeProd, Set.mulIndicator_univ]
    rw [hLdef, hP, Real.log_mul (Finset.prod_ne_zero_iff.mpr fun w _ ↦ (pow_pos (hMpos _) _).ne')
      (Finset.prod_ne_zero_iff.mpr fun P _ ↦ (hMpos _).ne'),
      Real.log_prod (fun w _ ↦ (pow_pos (hMpos _) _).ne'),
      Real.log_prod (fun P _ ↦ (hMpos _).ne')]
    simp only [Real.log_pow, hLinf, hLfin]
  set ℓ : ℝ := (L + A) / D with hℓ
  
  obtain ⟨y, hyinf, hyfin⟩ := hR (fun w ↦ (w.mult : ℝ) * (ℓ - Real.log (M w.1)))
    (fun P ↦ -R - Real.log (M (FinitePlace.mk P.1).1)) (by
      have hmult : ∑ w : InfinitePlace K, (w.mult : ℝ) * (ℓ - Real.log (M w.1)) =
          D * ℓ - Linf := by
        simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hLinf, hD]
        rw [← Nat.cast_sum, InfinitePlace.sum_mult_eq]
      rw [hmult, Finset.sum_coe_sort S (fun P ↦ -R - Real.log (M (FinitePlace.mk P).1)),
        Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← hLfin, hℓ, hA]
      field_simp
      linarith)
  have hy0 : ((y : Kˣ) : K) ≠ 0 := Units.ne_zero _
  
  have hfin : ∀ P ∈ S, FinitePlace.mk P ((y : Kˣ) : K) * M (FinitePlace.mk P).1 ≤ 1 := by
    intro P hP
    have h := (abs_le.mp (hyfin ⟨P, hP⟩)).2
    have hpos : 0 < FinitePlace.mk P ((y : Kˣ) : K) := FinitePlace.pos_iff.mpr hy0
    rw [← Real.log_le_log_iff (mul_pos hpos (hMpos _)) one_pos, Real.log_mul hpos.ne'
      (hMpos _).ne', Real.log_one]
    linarith
  
  have hinf : ∀ w : InfinitePlace K,
      Real.log (w ((y : Kˣ) : K)) + Real.log (M w.1) ≤ ℓ + R := by
    intro w
    have hmult1 : (1 : ℝ) ≤ w.mult := InfinitePlace.one_le_mult
    have h := (abs_le.mp (hyinf w)).2
    have hbound : Real.log (w ((y : Kˣ) : K)) + Real.log (M w.1) - ℓ ≤ R := by
      by_contra hcon
      push Not at hcon
      have : R < w.mult * (Real.log (w ((y : Kˣ) : K)) + Real.log (M w.1) - ℓ) :=
        lt_of_lt_of_le hcon (le_mul_of_one_le_left (hR0.trans hcon.le) hmult1)
      linarith
    linarith
  refine ⟨(y : Kˣ), y.2, fun i ↦ ?_, fun i ↦ ?_⟩
  · 
    have hmem : ((y : Kˣ) : K) * x i ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).integer K := by
      rw [Set.mem_integer_iff_finitePlace]
      intro P _
      rw [map_mul]
      by_cases hP : P ∈ S
      · exact (mul_le_mul_of_nonneg_left (hle _ i) (apply_nonneg _ _)).trans (hfin P hP)
      · rw [(Set.mem_unit_iff_finitePlace _ _).mp y.2 P (by simpa using hP), one_mul]
        exact (Set.mem_integer_iff_finitePlace _ _).mp (hxS i) P (by simpa using hP)
    obtain ⟨a, ha⟩ := Set.mem_integer_empty_iff.mp hmem
    rw [← ha]
    exact a.isIntegral_coe
  · have hB : 0 ≤ Real.exp (A / D + R) * placeProd S Set.univ M ^ D⁻¹ :=
      mul_nonneg (Real.exp_pos _).le
        (Real.rpow_nonneg (placeProd_nonneg S _ fun v _ ↦ (hMpos v).le) _)
    refine house_le_of_forall_infinitePlace_le hB fun w ↦ ?_
    have hw0 : 0 < w ((y : Kˣ) : K) := InfinitePlace.pos_iff.mpr hy0
    have hPpos : 0 < placeProd S Set.univ M := placeProd_pos S _ fun v _ ↦ hMpos v
    calc w (((y : Kˣ) : K) * x i) ≤ w ((y : Kˣ) : K) * M w.1 := by
          rw [map_mul]; exact mul_le_mul_of_nonneg_left (hle _ i) hw0.le
      _ = Real.exp (Real.log (w ((y : Kˣ) : K)) + Real.log (M w.1)) := by
          rw [Real.exp_add, Real.exp_log hw0, Real.exp_log (hMpos _)]
      _ ≤ Real.exp (ℓ + R) := Real.exp_le_exp.mpr (hinf w)
      _ = Real.exp (A / D + R) * placeProd S Set.univ M ^ D⁻¹ := by
          rw [Real.rpow_def_of_pos hPpos, ← Real.exp_add, ← hLdef, hℓ]
          congr 1
          field_simp
          ring

end NumberField
end
end BaysSec_268

section BaysSec_269




 



































 

 public section

open IsDedekindDomain Height Module Polynomial

namespace Polynomial

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

 
set_option maxHeartbeats 800000 in
theorem exists_pos_forall_mulHeight₁_eval_le (f : K[X]) :
    ∃ C > 0, ∀ x : K, mulHeight₁ (f.eval x) ≤ C * mulHeight₁ x ^ f.natDegree := by
  obtain ⟨C, hC, h⟩ := mulHeight_eval_le' (isHomogeneous_toTupleMvPolynomial f)
  refine ⟨C, hC, fun x ↦ ?_⟩
  have hx := h ![x, 1]
  have hval : (fun j ↦ MvPolynomial.eval ![x, 1] (f.toTupleMvPolynomial j)) = ![f.eval x, 1] := by
    funext j
    fin_cases j
    · simp [toTupleMvPolynomial, eval_homogenize le_rfl]
    · simp [toTupleMvPolynomial]
  rwa [hval, ← mulHeight₁_eq_mulHeight, ← mulHeight₁_eq_mulHeight] at hx

end Polynomial

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

 
set_option maxHeartbeats 800000 in
theorem mulHeight₁_intCast (r : ℤ) : mulHeight₁ (r : K) = max |(r : ℝ)| 1 ^ finrank ℚ K := by
  rw [NumberField.mulHeight₁_eq]
  have hfin : ∏ᶠ v : FinitePlace K, max (v (r : K)) 1 = 1 := by
    refine finprod_eq_one_of_forall_eq_one fun v ↦ max_eq_right ?_
    have hv : IsNonarchimedean (v ·) := FinitePlace.add_le v
    exact hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v)
  have hinf : ∀ v : InfinitePlace K, v (r : K) = |(r : ℝ)| := fun v ↦ by
    rw [← v.norm_embedding_eq, map_intCast, Complex.norm_intCast]
  simp only [hfin, mul_one, hinf]
  rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]

variable (S : Finset (HeightOneSpectrum (𝓞 K))) (T : Set (AbsoluteValue K ℝ))


 
set_option maxHeartbeats 800000 in
theorem placeProd_le_mulHeight₁ (α : K) : placeProd S T (fun v ↦ v α) ≤ mulHeight₁ α := by
  classical
  set x : Fin 2 → K := ![α, 1] with hx
  have hx0 : x ≠ 0 := fun h ↦ one_ne_zero (congrFun h 1)
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ⨆ i, v (x i) with hM
  have hM1 : ∀ v : AbsoluteValue K ℝ, 1 ≤ M v := fun v ↦
    (le_of_eq (by simp [hx])).trans (le_ciSup (f := fun i ↦ v (x i)) (Finite.bddAbove_range _) 1)
  have hind : ∀ v, T.mulIndicator (fun v ↦ v α) v ≤ M v := fun v ↦ by
    by_cases hv : v ∈ T
    · rw [Set.mulIndicator_of_mem hv]
      exact le_ciSup (f := fun i ↦ v (x i)) (Finite.bddAbove_range _) 0
    · rw [Set.mulIndicator_of_notMem hv]; exact hM1 v
  have hind0 : ∀ v, 0 ≤ T.mulIndicator (fun v ↦ v α) v := fun v ↦ by
    by_cases hv : v ∈ T
    · rw [Set.mulIndicator_of_mem hv]; exact apply_nonneg _ _
    · rw [Set.mulIndicator_of_notMem hv]; exact zero_le_one
  rw [mulHeight₁_eq_mulHeight, NumberField.mulHeight_eq hx0, finprod_iSup_eq]
  unfold placeProd
  have hfin := hasFiniteMulSupport_iSup_mk hx0
  have hS : ∏ P ∈ S, M (FinitePlace.mk P).1 ≤
      ∏ᶠ P : HeightOneSpectrum (𝓞 K), ⨆ i, FinitePlace.mk P (x i) := by
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := S ∪ hfin.toFinset) (by
      intro P hP
      rw [Finset.coe_union]
      exact Or.inr (Finset.mem_coe.mpr ((Set.Finite.mem_toFinset hfin).mpr hP)))]
    exact Finset.prod_le_prod_of_subset_of_one_le₀ Finset.subset_union_left
      (fun P _ ↦ zero_le_one.trans (hM1 _)) fun P _ _ ↦ hM1 _
  refine mul_le_mul (Finset.prod_le_prod₀ (fun w _ ↦ pow_nonneg (hind0 _) _) fun w _ ↦
    pow_le_pow_left₀ (hind0 _) (hind _) _) ((Finset.prod_le_prod₀ (fun P _ ↦ hind0 _)
      fun P _ ↦ hind _).trans hS) (Finset.prod_nonneg fun P _ ↦ hind0 _)
    (Finset.prod_nonneg fun w _ ↦ pow_nonneg (zero_le_one.trans (hM1 _)) _)


 
set_option maxHeartbeats 800000 in
theorem inv_mulHeight₁_le_placeProd {α : K} (hα : α ≠ 0) :
    (mulHeight₁ α)⁻¹ ≤ placeProd S T (fun v ↦ v α) := by
  have hprod : placeProd S T (fun v ↦ v α) * placeProd S T (fun v ↦ v α⁻¹) = 1 := by
    rw [← placeProd_mul]
    have : (fun v : AbsoluteValue K ℝ ↦ v α * v α⁻¹) = fun _ ↦ 1 := by
      funext v; rw [← map_mul, mul_inv_cancel₀ hα, map_one]
    rw [this]
    simp [placeProd]
  have hpos : 0 < placeProd S T (fun v ↦ v α) :=
    placeProd_pos S T fun v _ ↦ v.pos hα
  have hle := placeProd_le_mulHeight₁ S T α⁻¹
  rw [mulHeight₁_inv] at hle
  rw [inv_le_iff_one_le_mul₀ (mulHeight₁_pos α), ← hprod]
  exact mul_le_mul_of_nonneg_left hle hpos.le




 
set_option maxHeartbeats 800000 in
theorem exists_pos_forall_placeProd_eval_intCast (f : K[X]) :
    ∃ C > 0, ∀ (T : Set (AbsoluteValue K ℝ)) (r : ℤ), f.eval (r : K) ≠ 0 →
      (C * max |(r : ℝ)| 1 ^ (finrank ℚ K * f.natDegree))⁻¹ ≤
          placeProd S T (fun v ↦ v (f.eval (r : K))) ∧
        placeProd S T (fun v ↦ v (f.eval (r : K))) ≤
          C * max |(r : ℝ)| 1 ^ (finrank ℚ K * f.natDegree) := by
  obtain ⟨C, hC, h⟩ := f.exists_pos_forall_mulHeight₁_eval_le (K := K)
  have hH : ∀ r : ℤ, mulHeight₁ (f.eval (r : K)) ≤
      C * max |(r : ℝ)| 1 ^ (finrank ℚ K * f.natDegree) := fun r ↦ by
    rw [pow_mul, ← mulHeight₁_intCast]; exact h _
  refine ⟨C, hC, fun T r hr ↦ ⟨?_, (placeProd_le_mulHeight₁ S T _).trans (hH r)⟩⟩
  exact (inv_anti₀ (mulHeight₁_pos _) (hH r)).trans (inv_mulHeight₁_le_placeProd S T hr)

end NumberField
end
end BaysSec_269

section BaysSec_270




 






















 

 public section

open IsDedekindDomain Height Module

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in








 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_prod_placeProd_le [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) (r : AbsoluteValue K ℝ → Option ι) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ Ws : Finset (Submodule K (ι → K)), (∀ W ∈ Ws, W ≠ ⊤) ∧
      ∀ x : ι → K, (∀ i, IsIntegral ℤ (x i)) → (∀ i, x i ≠ 0) →
        (∀ v i, r v = some i → v (x i) = ⨆ j, v (x j)) →
        (∏ i, placeProd S Set.univ (fun w ↦ w (x i))) *
            placeProd S {w | (r w).isSome} (fun w ↦ w (∑ j, x j)) ≤
          placeProd S {w | (r w).isSome} (fun w ↦ ⨆ j, w (x j)) * (⨆ i, house (x i)) ^ (-ε) →
        ∃ W ∈ Ws, x ∈ W := by
  classical
  set D : ℕ := finrank ℚ K with hD
  have hDpos : (0 : ℝ) < D := by exact_mod_cast Module.finrank_pos
  obtain ⟨Ws, hWs, hcov⟩ := exists_finset_submodule_of_integer_of_affineProd_le (F := K) S
    (fun v ↦ v) (fun _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩)
    (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩) (sumForms r)
    (fun v ↦ linearIndependent_sumForms r v.1) (fun _ _ ↦ linearIndependent_sumForms r _)
    (ε := ε / D) (by positivity)
  refine ⟨Ws, hWs, fun x hint hx0 hr hle ↦ ?_⟩
  obtain ⟨i₀⟩ := (inferInstance : Nonempty ι)
  have hx : x ≠ 0 := fun h ↦ hx0 i₀ (congrFun h i₀)
  refine hcov x hx (fun i ↦ mem_integer_of_isIntegral (hint i)) ?_
  have hM : 0 < placeProd S {w | (r w).isSome} (fun w ↦ ⨆ j, w (x j)) :=
    placeProd_pos S _ fun w _ ↦ (AbsoluteValue.pos w (hx0 i₀)).trans_le
      (le_ciSup (f := fun j ↦ w (x j)) (Finite.bddAbove_range _) i₀)
  have hh : 0 < ⨆ i, house (x i) := zero_lt_one.trans_le (one_le_iSup_house (hint i₀) (hx0 i₀))
  have h1 : affineProd S (fun v ↦ v) (sumForms r) x ≤ (⨆ i, house (x i)) ^ (-ε) := by
    refine le_of_mul_le_mul_right ?_ hM
    rw [affineProd_sumForms_mul S r x hr, mul_comm ((⨆ i, house (x i)) ^ (-ε))]
    exact hle
  refine h1.trans ?_
  calc (⨆ i, house (x i)) ^ (-ε) = ((⨆ i, house (x i)) ^ D) ^ (-(ε / D)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hh.le]
        congr 1
        field_simp
    _ ≤ mulHeight x ^ (-(ε / D)) :=
        Real.rpow_le_rpow_of_nonpos (mulHeight_pos x) (mulHeight_le_iSup_house_pow hx hint)
          (neg_nonpos.mpr (by positivity))

end NumberField
end
end BaysSec_270
