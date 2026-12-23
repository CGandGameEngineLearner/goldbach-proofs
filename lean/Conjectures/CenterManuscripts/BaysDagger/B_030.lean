import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_029
import Conjectures.CenterManuscripts.BaysDagger.B_028
import Conjectures.CenterManuscripts.BaysDagger.B_007
import Conjectures.CenterManuscripts.BaysDagger.B_029
import Conjectures.CenterManuscripts.BaysDagger.B_029
import Conjectures.CenterManuscripts.BaysDagger.B_024
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_026

section BaysSec_220




 


























































 

 public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace MeasureTheory

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι]
  {B : Set (ι → mixedSpace K)}

section Minkowski

 
private theorem bp220_prod_range_mul_le_prod_pow {f g : ℕ → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hg0 : ∀ j, 0 ≤ g j) (d : ℕ) :
    ∀ k, (∀ j r, j < k → r < d → f (d * j + r) ≤ g j) →
      ∏ i ∈ Finset.range (d * k), f i ≤ ∏ j ∈ Finset.range k, g j ^ d := by
  intro k
  induction k with
  | zero => intro _; simp
  | succ k ih =>
    intro h
    rw [Nat.mul_succ, Finset.prod_range_add, Finset.prod_range_succ]
    refine mul_le_mul (ih fun j r hj hr ↦ h j r (by omega) hr) ?_
      (Finset.prod_nonneg fun i _ ↦ hf0 _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (hg0 j) d)
    calc ∏ r ∈ Finset.range d, f (d * k + r) ≤ ∏ _r ∈ Finset.range d, g k :=
          Finset.prod_le_prod₀ (fun r _ ↦ hf0 _) fun r hr ↦
            h k r (by omega) (Finset.mem_range.1 hr)
      _ = g k ^ d := by rw [Finset.prod_const, Finset.card_range]

open scoped Classical in
 
private theorem bp220_zlattice_successiveMinimum_nonneg (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (i : ℕ) : 0 ≤ ZLattice.successiveMinimum Λ.mixedImage B i := by
  rcases lt_or_ge i (finrank ℝ (ι → mixedSpace K)) with h | h
  · exact (ZLattice.successiveMinimum_pos Λ.mixedImage hB₀ hB₁ hB₂ hB₃ h).le
  · exact (ZLattice.successiveMinimum_eq_zero_of_le Λ.mixedImage B h).ge

open scoped Classical in


 
theorem prod_successiveMinimum_pow_mul_measure_le (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K)) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K *
        (μ B).toReal ≤
      2 ^ (finrank ℚ K * Fintype.card ι) * ZLattice.covolume Λ.mixedImage μ := by
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  have hAH := ZLattice.prod_successiveMinimum_mul_measure_le Λ.mixedImage μ hB₀ hB₁ hB₂ hB₃
  rw [hdim] at hAH
  refine le_trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg) hAH
  rw [← Finset.prod_pow]
  refine le_trans ?_ (Finset.prod_pow_le_prod_range
    (f := ZLattice.successiveMinimum Λ.mixedImage B) (N := finrank ℚ K * Fintype.card ι)
    (bp220_zlattice_successiveMinimum_nonneg Λ hB₀ hB₁ hB₂ hB₃)
    (fun i j hij hj ↦ ZLattice.successiveMinimum_le_of_le hij (hdim ▸ hj) hB₀ hB₁ hB₂)
    (finrank ℚ K) (Fintype.card ι) le_rfl)
  exact Finset.prod_le_prod₀ (fun i _ ↦ pow_nonneg (successiveMinimum_nonneg _ _ _) _)
    fun i hi ↦ pow_le_pow_left₀ (successiveMinimum_nonneg _ _ _)
      (successiveMinimum_le_successiveMinimum_mixedImage Λ hB₀ hB₁ hB₂ hB₃
        (Finset.mem_range.1 hi)) _

open scoped Classical in



 
theorem covolume_le_prod_successiveMinimum_pow_mul_measure (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage]
    (μ : Measure (ι → mixedSpace K)) [μ.IsAddHaarMeasure] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace K, (∀ w, normAtPlace w a ≤ 1) →
      (fun j ↦ a * z j) ∈ B) :
    2 ^ (finrank ℚ K * Fintype.card ι) / (finrank ℚ K * Fintype.card ι).factorial *
        ZLattice.covolume Λ.mixedImage μ ≤
      integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) *
        (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K *
          (μ B).toReal := by
  have hdim : finrank ℝ (ι → mixedSpace K) = finrank ℚ K * Fintype.card ι :=
    mixedEmbedding.finrank_pi
  set c := integralBasisHouse K
  have hc0 : 0 ≤ c := zero_le_one.trans (one_le_integralBasisHouse K)
  have hAH := ZLattice.covolume_le_prod_successiveMinimum_mul_measure Λ.mixedImage μ hB₀ hB₁ hB₂
    hB₃
  rw [hdim] at hAH
  refine hAH.trans (mul_le_mul_of_nonneg_right ?_ ENNReal.toReal_nonneg)
  calc ∏ i ∈ Finset.range (finrank ℚ K * Fintype.card ι),
        ZLattice.successiveMinimum Λ.mixedImage B i
      ≤ ∏ j ∈ Finset.range (Fintype.card ι), (c * successiveMinimum Λ B j) ^ finrank ℚ K := by
        refine bp220_prod_range_mul_le_prod_pow (bp220_zlattice_successiveMinimum_nonneg Λ hB₀ hB₁ hB₂ hB₃)
          (fun j ↦ mul_nonneg hc0 (successiveMinimum_nonneg _ _ _)) _ _ fun j r hj hr ↦ ?_
        refine le_trans ?_ (successiveMinimum_mixedImage_le_mul Λ hB₀ hB₁ hB₂ hB₃ hBbal hj)
        refine ZLattice.successiveMinimum_le_of_le ?_ ?_ hB₀ hB₁ hB₂
        · rw [Nat.mul_succ]; omega
        · rw [hdim]
          exact lt_of_lt_of_le (Nat.sub_lt (Nat.mul_pos Module.finrank_pos j.succ_pos) one_pos)
            (Nat.mul_le_mul_left _ hj)
    _ = c ^ (finrank ℚ K * Fintype.card ι) *
          (∏ i ∈ Finset.range (Fintype.card ι), successiveMinimum Λ B i) ^ finrank ℚ K := by
        rw [Finset.prod_pow, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
          mul_pow, ← pow_mul, mul_comm (Fintype.card ι)]

end Minkowski

section Approximation

open scoped Classical in


 
theorem prod_successiveMinimum_approx_le {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    (∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K ≤
      2 ^ (finrank ℚ K * Fintype.card ι) *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
          approxConst Sfin L * Q ^ (-approxWeight Sfin c) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hup := prod_successiveMinimum_pow_mul_measure_le (approxModule Sfin L c Q) volume
    (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q)
  have hratio := le_volume_div_covolume hLInf hLFin c hQ
  set V := (volume (approxBody L c Q)).toReal
  set C := ZLattice.covolume (approxLattice Sfin L c Q)
  set P := ∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι
  have hC : 0 < C := ZLattice.covolume_pos _ _
  have hP : 0 < P := Finset.prod_pos fun v _ ↦ pow_pos (zero_lt_one.trans v.one_lt_absNorm) _
  have hA := approxConst_pos hLInf hLFin
  have hQw : 0 < Q ^ approxWeight Sfin c := Real.rpow_pos_of_pos hQ _
  have hV : 0 < V := by
    have : 0 < approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c := by positivity
    exact (div_pos_iff_of_pos_right hC).1 (this.trans_le hratio)
  rw [Real.rpow_neg hQ.le]
  have h1 : (∏ i ∈ Finset.range (Fintype.card ι),
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K ≤
        2 ^ (finrank ℚ K * Fintype.card ι) * C / V := (le_div_iff₀ hV).2 hup
  refine h1.trans ?_
  have h2 : C / V ≤ (approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c)⁻¹ := by
    rw [← inv_div]
    exact inv_anti₀ (by positivity) hratio
  calc 2 ^ (finrank ℚ K * Fintype.card ι) * C / V
      = 2 ^ (finrank ℚ K * Fintype.card ι) * (C / V) := by ring
    _ ≤ 2 ^ (finrank ℚ K * Fintype.card ι) *
        (approxConst Sfin L * P⁻¹ * Q ^ approxWeight Sfin c)⁻¹ :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by field_simp

open scoped Classical in



 
theorem le_prod_successiveMinimum_approx {Sfin : Finset (FinitePlace K)}
    {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
        integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L) *
        Q ^ (-approxWeight Sfin c) ≤
      (∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hlow := covolume_le_prod_successiveMinimum_pow_mul_measure (approxModule Sfin L c Q) volume
    (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) fun z hz a ha ↦ mul_mem_approxBody hz ha
  have hratio := volume_div_covolume_le hLInf hLFin c hQ
  set V := (volume (approxBody L c Q)).toReal
  set C := ZLattice.covolume (approxLattice Sfin L c Q)
  set D := finrank ℚ K * Fintype.card ι
  set h := integralBasisHouse K
  set M := (∏ i ∈ Finset.range (Fintype.card ι),
    successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i) ^ finrank ℚ K
  have hC : 0 < C := ZLattice.covolume_pos _ _
  have hA := approxConst_pos hLInf hLFin
  have hQw : 0 < Q ^ approxWeight Sfin c := Real.rpow_pos_of_pos hQ _
  have hh : 0 < h := zero_lt_one.trans_le (one_le_integralBasisHouse K)
  have hDf : (0 : ℝ) < D.factorial := by exact_mod_cast D.factorial_pos
  have hM : 0 ≤ M := pow_nonneg (Finset.prod_nonneg fun i _ ↦ successiveMinimum_nonneg _ _ _) _
  rw [Real.rpow_neg hQ.le]
  have hV' : V ≤ approxConst Sfin L * Q ^ approxWeight Sfin c * C := (div_le_iff₀ hC).1 hratio
  have key : 2 ^ D / D.factorial * C ≤
      h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c * C) :=
    hlow.trans (mul_le_mul_of_nonneg_left hV' (by positivity))
  rw [div_mul_eq_mul_div, div_le_iff₀ hDf] at key
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  have hkey : 2 ^ D * C ≤
      (h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c) * D.factorial) * C := by
    nlinarith
  have hkey' := le_of_mul_le_mul_right hkey hC
  calc 2 ^ D * (Q ^ approxWeight Sfin c)⁻¹
      ≤ (h ^ D * M * (approxConst Sfin L * Q ^ approxWeight Sfin c) * D.factorial) *
          (Q ^ approxWeight Sfin c)⁻¹ :=
        mul_le_mul_of_nonneg_right hkey' (by positivity)
    _ = M * (D.factorial * h ^ D * approxConst Sfin L) := by field_simp

end Approximation

 

section Tests

 
private theorem bp220_integralBasisHouse_rat : integralBasisHouse ℚ = 1 := by
  set b := reducedIntegralBasis ℚ
  have hcard : Fintype.card (Fin (finrank ℚ ℚ)) = 1 := by
    rw [Fintype.card_fin, Module.finrank_self]
  obtain ⟨r₀, hr₀⟩ := Fintype.card_eq_one_iff.1 hcard
  have key : ∀ r, house (b r : ℚ) = 1 := by
    intro r
    have hsum := b.sum_repr 1
    rw [Fintype.sum_eq_single r fun r' hr' ↦ absurd ((hr₀ r').trans (hr₀ r).symm) hr'] at hsum
    have hunit : IsUnit (Rat.ringOfIntegersEquiv (b r)) := by
      refine IsUnit.of_mul_eq_one (b.repr 1 r) ?_
      have := congrArg Rat.ringOfIntegersEquiv hsum
      rwa [zsmul_eq_mul, map_mul, map_intCast, map_one Rat.ringOfIntegersEquiv, Int.cast_id,
        mul_comm] at this
    rw [show ((b r : 𝓞 ℚ) : ℚ) = algebraMap (𝓞 ℚ) ℚ (b r) from rfl,
      ← Rat.ringOfIntegersEquiv_apply_coe, house_intCast]
    rcases Int.isUnit_iff.1 hunit with h | h <;> rw [h] <;> simp
  have : Nonempty (Fin (finrank ℚ ℚ)) := ⟨r₀⟩
  rw [integralBasisHouse, show (fun r ↦ house ((reducedIntegralBasis ℚ r : 𝓞 ℚ) : ℚ)) = fun _ ↦ 1
    from funext key, ciSup_const]

open scoped Classical in

 
example {ι : Type*} [Fintype ι] (Λ : Submodule (𝓞 ℚ) (ι → ℚ)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] {B : Set (ι → mixedSpace ℚ)} (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) {i : ℕ}
    (hi : i < Fintype.card ι) :
    successiveMinimum Λ B i = ZLattice.successiveMinimum Λ.mixedImage B i := by
  refine le_antisymm ?_ (successiveMinimum_mixedImage_le Λ hB₀ hB₁ hB₂ hB₃ hi)
  simpa [Module.finrank_self] using
    successiveMinimum_le_successiveMinimum_mixedImage Λ hB₀ hB₁ hB₂ hB₃ hi

open scoped Classical in


 
example (Λ : Submodule (𝓞 ℚ) (Fin 1 → ℚ)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (μ : Measure (Fin 1 → mixedSpace ℚ)) [μ.IsAddHaarMeasure]
    {B : Set (Fin 1 → mixedSpace ℚ)} (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hBbal : ∀ z ∈ B, ∀ a : mixedSpace ℚ, (∀ w, normAtPlace w a ≤ 1) →
      (fun j ↦ a * z j) ∈ B) :
    successiveMinimum Λ B 0 * (μ B).toReal = 2 * ZLattice.covolume Λ.mixedImage μ := by
  have hup := prod_successiveMinimum_pow_mul_measure_le Λ μ hB₀ hB₁ hB₂ hB₃
  have hlow := covolume_le_prod_successiveMinimum_pow_mul_measure Λ μ hB₀ hB₁ hB₂ hB₃ hBbal
  simp only [Module.finrank_self, Fintype.card_fin, Finset.range_one, Finset.prod_singleton,
    pow_one, one_mul, bp220_integralBasisHouse_rat, Nat.factorial_one, Nat.cast_one, div_one] at hup hlow
  linarith

open scoped Classical in

 
example [Nonempty ι] (Λ : Submodule (𝓞 K) (ι → K)) [DiscreteTopology Λ.mixedImage]
    [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B) (hB₁ : ∀ x ∈ B, -x ∈ B)
    (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B) :
    ¬ Monotone (successiveMinimum Λ B) := by
  intro hmono
  have h0 := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ Fintype.card_pos
  have hn := successiveMinimum_eq_zero_of_le Λ B (le_refl (Fintype.card ι))
  have := hmono (Nat.zero_le (Fintype.card ι))
  linarith

end Tests

end NumberField
end
end BaysSec_220

section BaysSec_221

namespace Q475

 
theorem baker_checked : ∀ (r : ℕ) (β : Fin r → ℂ), LinearIndependent ℚ β →
    (∀ j, IsAlgebraic ℚ (Complex.exp (β j))) →
      LinearIndependent (algebraicClosure ℚ ℂ) β := by
  intro r β hind hexp
  apply Fintype.linearIndependent_iff.mpr
  intro c hsum j
  have hz : (0 : ℂ) + ∑ i, (c i : ℂ) * β i = 0 := by
    rw [zero_add]
    exact hsum
  have hc := (Matveev.Baker.baker (fun i => Complex.exp (β i)) β hexp
    (fun _ => rfl) hind 0 (fun i => (c i : ℂ)) isAlgebraic_zero
    (fun i => mem_algebraicClosure_iff.mp (c i).property) hz).2
  exact Subtype.ext (congrFun hc j)

end Q475
end BaysSec_221

section BaysSec_222




 






































































 

public section

open Finset Matrix Module NumberField Real

namespace Matrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m : ℕ}



 
theorem finrank_ker_mulVecLin {μ : Type*} (A : Matrix μ ι K) :
    finrank K (LinearMap.ker A.mulVecLin) = Fintype.card ι - A.rank := by
  have h := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, ← Matrix.rank] at h
  omega

end Matrix

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}



 
theorem arakelovMulHeight_span_range_row_rpow_le [Nonempty ι] (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹
      ≤ (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
  have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
  have hH : (0 : ℝ) < A.mulHeight := Matrix.mulHeight_pos A
  set X : ℝ := (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * A.mulHeight with hXdef
  have hX0 : 0 < X := by rw [hXdef]; positivity
  have hXrpow : X ^ (finrank ℚ K : ℝ)⁻¹
      = Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹ := by
    rw [hXdef, Real.mul_rpow (by positivity) hH.le, ← Real.rpow_mul hcard.le,
      totalWeight_eq_finrank, Real.sqrt_eq_rpow]
    congr 2
    have : ((finrank ℚ K : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 Module.finrank_pos.ne'
    field_simp
  have hpow : (X ^ A.rank) ^ (finrank ℚ K : ℝ)⁻¹ = (X ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
    rw [← Real.rpow_natCast X A.rank, ← Real.rpow_natCast (X ^ (finrank ℚ K : ℝ)⁻¹) A.rank,
      ← Real.rpow_mul hX0.le, ← Real.rpow_mul hX0.le, mul_comm]
  calc (Submodule.span K (Set.range A.row)).arakelovMulHeight ^ (finrank ℚ K : ℝ)⁻¹
      ≤ (X ^ A.rank) ^ (finrank ℚ K : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Submodule.arakelovMulHeight_pos _).le
          (Matrix.arakelovMulHeight_span_range_row_le_pow A) (by positivity)
    _ = _ := by rw [hpow, hXrpow]

open scoped Classical in





 
theorem exists_basis_ker_prod_absMulHeight_le_entries [Nonempty ι] (A : Matrix (Fin m) ι K)
    {k : ℕ} (hk : finrank K (LinearMap.ker A.mulVecLin) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight fun j ↦ (b l : ι → K) j) ≤
        |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank := by
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le A hk
  refine ⟨b, hint, hle.trans ?_⟩
  exact mul_le_mul_of_nonneg_left (arakelovMulHeight_span_range_row_rpow_le A)
    (Real.rpow_nonneg (abs_nonneg _) _)

open scoped Classical in







 
theorem exists_ne_zero_mem_ker_absMulHeight_le (A : Matrix (Fin m) ι K)
    (hm : A.rank < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^
              ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (Nat.zero_le A.rank |>.trans_lt hm)
  set k : ℕ := Fintype.card ι - A.rank with hkdef
  have hk : finrank K (LinearMap.ker A.mulVecLin) = k := Matrix.finrank_ker_mulVecLin A
  have hk0 : 0 < k := by omega
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le_entries A hk
  have : Nonempty (Fin k) := Fin.pos_iff_nonempty.1 hk0
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min fun l : Fin k ↦ absMulHeight fun j ↦ (b l : ι → K) j
  set C : ℝ := Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹ with hCdef
  have hC0 : 0 < C := by
    rw [hCdef]
    have hcard : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos
    have hH : (0 : ℝ) < A.mulHeight := Matrix.mulHeight_pos A
    positivity
  set H : ℝ := absMulHeight fun j ↦ (b l₀ : ι → K) j with hHdef
  have hH1 : 1 ≤ H := one_le_absMulHeight _
  have hpow : H ^ k ≤ |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K)) * C ^ A.rank
      := by
    refine le_trans ?_ hle
    calc H ^ k = ∏ _l : Fin k, H := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ l, absMulHeight fun j ↦ (b l : ι → K) j :=
          Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l _ ↦ hl₀ l
  have hfinal : H ≤ |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
      * C ^ ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
    have hstep := Real.rpow_le_rpow (by positivity) hpow
      (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by linarith) hk0.ne'] at hstep
    refine hstep.trans (le_of_eq ?_)
    have hD : (|(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))) ^ ((k : ℝ)⁻¹)
        = |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹ := by
      rw [← Real.rpow_mul (abs_nonneg _)]
      congr 1
      field_simp
    have hCk : (C ^ A.rank) ^ ((k : ℝ)⁻¹)
        = C ^ ((A.rank : ℝ) / (Fintype.card ι - A.rank)) := by
      rw [← Real.rpow_natCast C A.rank, ← Real.rpow_mul hC0.le]
      congr 1
      rw [hkdef, Nat.cast_sub hm.le]
      field_simp
    rw [Real.mul_rpow (by positivity) (by positivity), hD, hCk]
  refine ⟨fun j ↦ (b l₀ : ι → K) j, ?_, ?_, hint l₀, hfinal⟩
  · intro h0
    refine b.ne_zero l₀ ?_
    ext j
    exact congrFun h0 j
  · have hmem := (b l₀).2
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply] at hmem
    exact hmem

open scoped Classical in


 
theorem exists_ne_zero_mem_ker_absMulHeight_le_of_linearIndependent_row (A : Matrix (Fin m) ι K)
    (hA : LinearIndependent K A.row) (hm : m < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^
              ((m : ℝ) / (Fintype.card ι - m)) := by
  have hr : A.rank = m := (Matrix.linearIndependent_row_iff_rank_eq A).1 hA
  have h := exists_ne_zero_mem_ker_absMulHeight_le A (by rw [hr]; exact hm)
  rwa [hr] at h

end NumberField






 

section Examples

open Matrix Module NumberField Real





 
example {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ} (A : Matrix (Fin m) ι ℚ)
    (hA : LinearIndependent ℚ A.row) (hm : m < Fintype.card ι) :
    ∃ x : ι → ℚ, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
      NumberField.absMulHeight x ≤
        (Real.sqrt (Fintype.card ι) * A.mulHeight) ^ ((m : ℝ) / (Fintype.card ι - m)) := by
  obtain ⟨x, hx0, hker, hint, hle⟩ :=
    NumberField.exists_ne_zero_mem_ker_absMulHeight_le_of_linearIndependent_row A hA hm
  refine ⟨x, hx0, hker, hint, hle.trans (le_of_eq ?_)⟩
  rw [NumberField.discr_rat, CommSemiring.finrank_self]
  norm_num


 
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι]
    {m : ℕ} (A : Matrix (Fin m) ι K) {k : ℕ} (hk : finrank K (LinearMap.ker A.mulVecLin) = k)
    (hm : A.rank < Fintype.card ι) :
    (∃ b : Basis (Fin k) K ↥(LinearMap.ker A.mulVecLin),
        (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
        (∏ l, NumberField.absMulHeight fun j ↦ (b l : ι → K) j) ≤
          |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
            * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^ A.rank) ∧
      ∃ x : ι → K, x ≠ 0 ∧ A.mulVec x = 0 ∧ (∀ j, IsIntegral ℤ (x j)) ∧
        NumberField.absMulHeight x ≤
          |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
            * (Real.sqrt (Fintype.card ι) * A.mulHeight ^ (finrank ℚ K : ℝ)⁻¹) ^
                ((A.rank : ℝ) / (Fintype.card ι - A.rank)) :=
  ⟨NumberField.exists_basis_ker_prod_absMulHeight_le_entries A hk,
    NumberField.exists_ne_zero_mem_ker_absMulHeight_le A hm⟩

end Examples

end
end BaysSec_222

section BaysSec_223




 






































































 

 public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace Filter

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}


 
def approxSpan (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ) : Submodule K (ι → K) :=
  Submodule.span K (approxDomain Sfin L c Q)

variable [Fintype ι]

section Minima

variable {B : Set (ι → mixedSpace K)} {i : ℕ}

open scoped Classical in


 
theorem successiveMinimum_le_one_iff (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) (hi : i < Fintype.card ι) :
    successiveMinimum Λ B i ≤ 1 ↔
      i < finrank K (Submodule.span K {x | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}) := by
  set S := {x : ι → K | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  constructor
  · intro h
    obtain ⟨x, hxind, hx⟩ :=
      exists_linearIndependent_mem_smul_successiveMinimum Λ hB₀ hB₁ hB₂ hB₃ hB₄
    have hle : i + 1 ≤ Fintype.card ι := hi
    have hyS : ∀ k : Fin (i + 1), x (Fin.castLE hle k) ∈ S := by
      intro k
      refine ⟨(hx _).1, ?_⟩
      have hk : ((Fin.castLE hle k : Fin (Fintype.card ι)) : ℕ) ≤ i := by
        simp only [Fin.val_castLE]; omega
      have hmk := successiveMinimum_le_of_le Λ hB₀ hB₁ hB₂ hB₃ hk hi
      have hpos := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ (Fin.castLE hle k).isLt
      obtain ⟨b, hb, hbz⟩ := Set.mem_smul_set.1 (hx (Fin.castLE hle k)).2
      rw [← hbz]
      exact hbal.smul_mem (by rw [Real.norm_of_nonneg hpos.le]; exact hmk.trans h) hb
    have h1 := Submodule.finrank_mono
      (Submodule.span_mono (Set.range_subset_iff.2 hyS) :
        Submodule.span K (Set.range (x ∘ Fin.castLE hle)) ≤
          Submodule.span K S)
    rw [finrank_span_eq_card (hxind.comp _ (Fin.castLE_injective hle)), Fintype.card_fin] at h1
    omega
  · intro h
    obtain ⟨f, hfS, -, hfind⟩ := Submodule.exists_fun_fin_finrank_span_eq K S
    have hle : i + 1 ≤ finrank K (Submodule.span K S) := h
    refine successiveMinimum_le one_pos (x := fun k ↦ f (Fin.castLE hle k)) (fun k ↦ ?_)
      (hfind.comp _ (Fin.castLE_injective hle))
    exact ⟨(hfS _).1, by rw [one_smul]; exact (hfS _).2⟩

open scoped Classical in

 
theorem finrank_span_setOf_mem (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) :
    finrank K (Submodule.span K {x | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B}) =
      {i ∈ Finset.range (Fintype.card ι) | successiveMinimum Λ B i ≤ 1}.card := by
  set r := finrank K (Submodule.span K {x | x ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x j)) ∈ B})
  have hr : r ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card K).le
  have : {i ∈ Finset.range (Fintype.card ι) | successiveMinimum Λ B i ≤ 1} = Finset.range r := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, h⟩
      exact (successiveMinimum_le_one_iff Λ hB₀ hB₁ hB₂ hB₃ hB₄ hi).1 h
    · intro hi
      exact ⟨hi.trans_le hr,
        (successiveMinimum_le_one_iff Λ hB₀ hB₁ hB₂ hB₃ hB₄ (hi.trans_le hr)).2 hi⟩
  rw [this, Finset.card_range]

open scoped Classical in

 
theorem span_setOf_mem_eq_span_image (Λ : Submodule (𝓞 K) (ι → K))
    [DiscreteTopology Λ.mixedImage] [IsZLattice ℝ Λ.mixedImage] (hB₀ : Convex ℝ B)
    (hB₁ : ∀ x ∈ B, -x ∈ B) (hB₂ : (interior B).Nonempty) (hB₃ : Bornology.IsBounded B)
    (hB₄ : IsClosed B) {x : Fin (Fintype.card ι) → ι → K} (hxind : LinearIndependent K x)
    (hx : ∀ k, x k ∈ Λ ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈ successiveMinimum Λ B k • B) :
    Submodule.span K {y | y ∈ Λ ∧ (fun j ↦ mixedEmbedding K (y j)) ∈ B} =
      Submodule.span K (x '' {k | successiveMinimum Λ B k ≤ 1}) := by
  set S := {y : ι → K | y ∈ Λ ∧ (fun j ↦ mixedEmbedding K (y j)) ∈ B}
  have hbal : Balanced ℝ B := (balanced_iff_neg_mem hB₀).2 fun x hx ↦ hB₁ x hx
  have hsub : x '' {k | successiveMinimum Λ B k ≤ 1} ⊆ S := by
    rintro _ ⟨k, hk, rfl⟩
    refine ⟨(hx k).1, ?_⟩
    have hpos := successiveMinimum_pos Λ hB₀ hB₁ hB₂ hB₃ k.isLt
    obtain ⟨b, hb, hbz⟩ := Set.mem_smul_set.1 (hx k).2
    rw [← hbz]
    exact hbal.smul_mem (by rw [Real.norm_of_nonneg hpos.le]; exact hk) hb
  refine le_antisymm ?_ (Submodule.span_mono hsub)
  set r := finrank K (Submodule.span K S)
  have hr : r ≤ Fintype.card ι :=
    (Submodule.finrank_le _).trans (finrank_fintype_fun_eq_card K).le
  set y : Fin r → ι → K := x ∘ Fin.castLE hr
  have hy : ∀ k, y k ∈ x '' {k | successiveMinimum Λ B k ≤ 1} := fun k ↦
    ⟨Fin.castLE hr k, (successiveMinimum_le_one_iff Λ hB₀ hB₁ hB₂ hB₃ hB₄
      (Fin.castLE hr k).isLt).2 (by rw [Fin.val_castLE]; exact k.isLt), rfl⟩
  have hyS : Submodule.span K (Set.range y) ≤ Submodule.span K S :=
    Submodule.span_mono ((Set.range_subset_iff.2 hy).trans hsub)
  have heq : Submodule.span K (Set.range y) = Submodule.span K S :=
    Submodule.eq_of_le_of_finrank_eq hyS (by
      rw [finrank_span_eq_card (hxind.comp _ (Fin.castLE_injective hr)), Fintype.card_fin])
  rw [← heq]
  exact Submodule.span_mono (Set.range_subset_iff.2 hy)

end Minima

section Approximation

variable {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}

open scoped Classical in

 
theorem successiveMinimum_approx_le_one_iff
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) {i : ℕ} (hi : i < Fintype.card ι) :
    successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i ≤ 1 ↔
      i < finrank K (approxSpan Sfin L c Q) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  rw [approxSpan, approxDomain_eq Sfin L c hQ.le]
  exact successiveMinimum_le_one_iff _ (convex_approxBody L c Q)
    (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q) hi

open scoped Classical in

 
theorem finrank_approxSpan (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    finrank K (approxSpan Sfin L c Q) = {i ∈ Finset.range (Fintype.card ι) |
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i ≤ 1}.card := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  rw [approxSpan, approxDomain_eq Sfin L c hQ.le]
  exact finrank_span_setOf_mem _ (convex_approxBody L c Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q)

open scoped Classical in

 
theorem approxSpan_eq_span_image (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) {x : Fin (Fintype.card ι) → ι → K} (hxind : LinearIndependent K x)
    (hx : ∀ k, x k ∈ approxModule Sfin L c Q ∧ (fun j ↦ mixedEmbedding K (x k j)) ∈
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k • approxBody L c Q) :
    approxSpan Sfin L c Q = Submodule.span K
      (x '' {k | successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k ≤ 1}) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  rw [approxSpan, approxDomain_eq Sfin L c hQ.le]
  exact span_setOf_mem_eq_span_image _ (convex_approxBody L c Q)
    (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
    (isBounded_approxBody hLInf c Q) (isClosed_approxBody L c Q) hxind hx

open scoped Classical in


 
theorem le_successiveMinimum_approx_pow [Nonempty ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) :
    2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
        integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L) *
        Q ^ (-approxWeight Sfin c) ≤
      successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (Fintype.card ι - 1) ^
        (finrank ℚ K * Fintype.card ι) := by
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  refine (le_prod_successiveMinimum_approx hLInf hLFin c hQ).trans ?_
  rw [mul_comm, pow_mul]
  refine pow_le_pow_left₀ (Finset.prod_nonneg fun i _ ↦ successiveMinimum_nonneg _ _ _) ?_ _
  have hn : Fintype.card ι - 1 < Fintype.card ι := Nat.sub_lt Fintype.card_pos one_pos
  calc ∏ i ∈ Finset.range (Fintype.card ι),
        successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) i
      ≤ ∏ _i ∈ Finset.range (Fintype.card ι),
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (Fintype.card ι - 1) :=
        Finset.prod_le_prod₀ (fun i _ ↦ successiveMinimum_nonneg _ _ _) fun i hi ↦
          successiveMinimum_le_of_le _ (convex_approxBody L c Q)
            (fun x hx ↦ neg_mem_approxBody hx)
            ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ)⟩
            (isBounded_approxBody hLInf c Q) (by rw [Finset.mem_range] at hi; omega) hn
    _ = _ := by rw [Finset.prod_const, Finset.card_range]

variable (Sfin L) in
open scoped Classical in

 
noncomputable def rankThreshold (η : ℝ) : ℝ :=
  2 * max 1 (((finrank ℚ K * Fintype.card ι).factorial *
    integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L /
      2 ^ (finrank ℚ K * Fintype.card ι)) ^ η⁻¹)

open scoped Classical in


 
theorem finrank_approxSpan_lt_of_rankThreshold_le
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ} {η : ℝ}
    (hη : 0 < η) (hc : approxWeight Sfin c ≤ -η) {Q : ℝ} (hQ : rankThreshold Sfin L η ≤ Q) :
    finrank K (approxSpan Sfin L c Q) < Fintype.card ι := by
  have : Nonempty ι := by
    by_contra h
    rw [not_nonempty_iff] at h
    simp [approxWeight] at hc
    linarith
  set D := finrank ℚ K * Fintype.card ι
  set X : ℝ := D.factorial * integralBasisHouse K ^ D * approxConst Sfin L / 2 ^ D with hX
  have hX0 : 0 < X := by
    have := approxConst_pos hLInf hLFin
    have := zero_lt_one.trans_le (one_le_integralBasisHouse K)
    positivity
  have hmax : X ^ η⁻¹ < Q := by
    have h1 : X ^ η⁻¹ ≤ max 1 (X ^ η⁻¹) := le_max_right _ _
    have h2 : 0 < max 1 (X ^ η⁻¹) := lt_max_of_lt_left one_pos
    rw [rankThreshold] at hQ
    linarith
  have hQ1 : 1 < Q := by
    rw [rankThreshold] at hQ
    linarith [le_max_left 1 (X ^ η⁻¹)]
  have hQ0 : 0 < Q := one_pos.trans hQ1
  have hkey : 1 < 2 ^ D / (D.factorial * integralBasisHouse K ^ D * approxConst Sfin L) *
      Q ^ (-approxWeight Sfin c) := by
    have h1 : X < Q ^ η := by
      have := Real.rpow_lt_rpow (Real.rpow_nonneg hX0.le _) hmax hη
      rwa [← Real.rpow_mul hX0.le, inv_mul_cancel₀ hη.ne', Real.rpow_one] at this
    have h2 : Q ^ η ≤ Q ^ (-approxWeight Sfin c) :=
      Real.rpow_le_rpow_of_exponent_le hQ1.le (by linarith)
    have hA : 2 ^ D / (D.factorial * integralBasisHouse K ^ D * approxConst Sfin L) = X⁻¹ := by
      rw [hX, inv_div]
    rw [hA, ← div_eq_inv_mul, one_lt_div hX0]
    linarith
  have hn : Fintype.card ι - 1 < Fintype.card ι := Nat.sub_lt Fintype.card_pos one_pos
  by_contra hcon
  push Not at hcon
  have hle := (successiveMinimum_approx_le_one_iff hLInf hLFin c hQ0 hn).2 (by omega)
  have hpow := pow_le_one₀ (n := D) (successiveMinimum_nonneg _ _ _) hle
  linarith [le_successiveMinimum_approx_pow hLInf hLFin c hQ0]

open scoped Classical in


 
theorem eventually_finrank_approxSpan_lt
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) :
    ∀ᶠ Q in atTop, finrank K (approxSpan Sfin L c Q) < Fintype.card ι := by
  filter_upwards [eventually_ge_atTop (rankThreshold Sfin L (-approxWeight Sfin c))] with Q hQ
  exact finrank_approxSpan_lt_of_rankThreshold_le hLInf hLFin (neg_pos.2 hc) (neg_neg _).ge hQ

open scoped Classical in

 
theorem eventually_approxSpan_ne_top
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) : ∀ᶠ Q in atTop, approxSpan Sfin L c Q ≠ ⊤ := by
  filter_upwards [eventually_finrank_approxSpan_lt hLInf hLFin hc] with Q hQ htop
  rw [htop, finrank_top, finrank_fintype_fun_eq_card] at hQ
  exact lt_irrefl _ hQ

 
private theorem bp223_rpow_le_max_rpow_abs {Q₁ Q₂ Q : ℝ} (hQ₁ : 0 < Q₁) (h₁ : Q₁ ≤ Q) (h₂ : Q ≤ Q₂)
    (e : ℝ) : Q ^ e ≤ max Q₂ Q₁⁻¹ ^ |e| := by
  have hQ : 0 < Q := hQ₁.trans_le h₁
  rcases le_or_gt 0 e with he | he
  · rw [abs_of_nonneg he]
    exact (Real.rpow_le_rpow hQ.le h₂ he).trans
      (Real.rpow_le_rpow (hQ.le.trans h₂) (le_max_left _ _) he)
  · rw [abs_of_neg he]
    have : Q⁻¹ ^ (-e) = Q ^ e := by rw [Real.inv_rpow hQ.le, Real.rpow_neg hQ.le, inv_inv]
    rw [← this]
    exact (Real.rpow_le_rpow (inv_nonneg.2 hQ.le) ((inv_le_inv₀ hQ hQ₁).2 h₁)
      (neg_nonneg.2 he.le)).trans
      (Real.rpow_le_rpow (inv_nonneg.2 hQ₁.le) (le_max_right _ _) (neg_nonneg.2 he.le))

omit [Fintype ι] in
 
private theorem bp223_approxDomain_subset_of_le {c c' : AbsoluteValue K ℝ → ι → ℝ} {Q Q' : ℝ}
    (h : ∀ v i, Q ^ c v i ≤ Q' ^ c' v i) :
    approxDomain Sfin L c Q ⊆ approxDomain Sfin L c' Q' := fun _ hx ↦
  ⟨fun v i ↦ (hx.1 v i).trans (h _ _), fun v hv i ↦ (hx.2.1 v hv i).trans (h _ _), hx.2.2⟩

omit [Fintype ι] in
open scoped Classical in

 
theorem finite_approxDomain [Finite ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ) {Q : ℝ}
    (hQ : 0 < Q) : (approxDomain Sfin L c Q).Finite := by
  have : Fintype ι := Fintype.ofFinite ι
  have hD : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hD
  rw [approxDomain_eq Sfin L c hQ.le]
  exact finite_setOf_mem_of_isBounded _ (isBounded_approxBody hLInf c Q)

omit [Fintype ι] in

 
theorem finite_biUnion_approxDomain [Finite ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q₁ Q₂ : ℝ} (hQ₁ : 0 < Q₁) :
    (⋃ Q ∈ Set.Icc Q₁ Q₂, approxDomain Sfin L c Q).Finite :=
  (finite_approxDomain hLInf hLFin (fun v i ↦ |c v i|)
    (lt_max_of_lt_right (inv_pos.2 hQ₁) : 0 < max Q₂ Q₁⁻¹)).subset
    (Set.iUnion₂_subset fun _ hQ ↦
      bp223_approxDomain_subset_of_le fun v i ↦ bp223_rpow_le_max_rpow_abs hQ₁ hQ.1 hQ.2 (c v i))

omit [Fintype ι] in


 
theorem finite_image_approxSpan [Finite ι]
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) (c : AbsoluteValue K ℝ → ι → ℝ)
    {Q₁ Q₂ : ℝ} (hQ₁ : 0 < Q₁) : (approxSpan Sfin L c '' Set.Icc Q₁ Q₂).Finite := by
  refine (((finite_biUnion_approxDomain hLInf hLFin c (Q₂ := Q₂) hQ₁).finite_subsets).image
    (Submodule.span K)).subset ?_
  rintro _ ⟨Q, hQ, rfl⟩
  exact ⟨approxDomain Sfin L c Q,
    Set.subset_biUnion_of_mem (u := fun Q ↦ approxDomain Sfin L c Q) hQ, rfl⟩

end Approximation

 

section Tests

omit [NumberField K] [Fintype ι] in
 
private theorem bp223_apply_dualBasis_basisFun_le_one [Finite ι] [DecidableEq ι] (v : AbsoluteValue K ℝ)
    (i j : ι) : v ((Pi.basisFun K ι).dualBasis i (Pi.basisFun K ι j)) ≤ 1 := by
  rw [Basis.dualBasis_apply_self]
  split_ifs <;> simp

omit [Fintype ι] in

 
private theorem bp223_approxSpan_dualBasis_eq_top [Finite ι] [DecidableEq ι]
    {Sfin : Finset (FinitePlace K)} {c : AbsoluteValue K ℝ → ι → ℝ} {Q : ℝ}
    (h : ∀ v i, 1 ≤ Q ^ c v i) :
    approxSpan Sfin (fun _ ↦ ⇑(Pi.basisFun K ι).dualBasis) c Q = ⊤ := by
  have hmem : ∀ j, Pi.basisFun K ι j ∈
      approxDomain Sfin (fun _ ↦ ⇑(Pi.basisFun K ι).dualBasis) c Q := by
    intro j
    refine ⟨fun v i ↦ (bp223_apply_dualBasis_basisFun_le_one v.1 i j).trans (h _ _),
      fun v _ i ↦ (bp223_apply_dualBasis_basisFun_le_one v.1 i j).trans (h _ _), fun v _ i ↦ ?_⟩
    rw [Pi.basisFun_apply, Pi.single_apply]
    split_ifs <;> simp
  rw [eq_top_iff, ← (Pi.basisFun K ι).span_eq, approxSpan]
  exact Submodule.span_mono (Set.range_subset_iff.2 hmem)





 
example {Q : ℝ} (hQ : 0 < Q) :
    approxWeight (∅ : Finset (FinitePlace ℚ))
        (fun _ _ ↦ -1 : AbsoluteValue ℚ ℝ → Fin 1 → ℝ) = -1 ∧
      (finrank ℚ (approxSpan ∅ (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis) (fun _ _ ↦ -1) Q) = 1
        ↔ Q ≤ 1) := by
  refine ⟨?_, ⟨fun h ↦ ?_, fun h ↦ ?_⟩⟩
  · have := InfinitePlace.sum_mult_eq (K := ℚ)
    rw [Module.finrank_self] at this
    simp only [approxWeight, Finset.sum_const, Finset.card_univ, Fintype.card_fin, one_smul,
      Finset.card_empty, zero_smul, add_zero, mul_neg, mul_one, Finset.sum_neg_distrib, neg_inj]
    exact_mod_cast this
  · by_contra hcon
    push Not at hcon
    have hbot : approxSpan ∅ (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis)
        (fun _ _ ↦ (-1 : ℝ)) Q = ⊥ := by
      refine Submodule.span_eq_bot.2 fun x hx ↦ ?_
      obtain ⟨z, hz⟩ := FinitePlace.exists_eq_of_forall_apply_le_one fun v ↦
        hx.2.2 v (Finset.notMem_empty v) 0
      have hinf := hx.1 Rat.infinitePlace 0
      simp only [Rat.infinitePlace_apply, Basis.dualBasis_apply, Pi.basisFun_repr] at hinf
      have hlt : Q ^ (-1 : ℝ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hcon (by norm_num)
      have hn : ((Rat.ringOfIntegersEquiv z : ℤ) : ℚ) = x 0 := by
        rw [Rat.ringOfIntegersEquiv_apply_coe, ← hz]
      rw [← hn] at hinf
      have h1 : |((Rat.ringOfIntegersEquiv z : ℤ) : ℝ)| < 1 := by
        have := hinf.trans_lt hlt
        exact_mod_cast this
      have h0 : (Rat.ringOfIntegersEquiv z : ℤ) = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h1)
      funext i
      rw [Subsingleton.elim i 0, ← hn, h0]
      simp
    rw [hbot, finrank_bot] at h
    exact zero_ne_one h
  · rw [bp223_approxSpan_dualBasis_eq_top fun _ _ ↦
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hQ h (by norm_num), finrank_top,
      finrank_fintype_fun_eq_card, Fintype.card_fin]

open scoped Classical in


 
example (Sfin : Finset (FinitePlace K)) :
    approxWeight Sfin (0 : AbsoluteValue K ℝ → ι → ℝ) = 0 ∧
      ¬ ∀ᶠ Q in atTop, finrank K (approxSpan Sfin (fun _ ↦ ⇑(Pi.basisFun K ι).dualBasis) 0 Q) <
        Fintype.card ι := by
  refine ⟨by simp [approxWeight], fun hev ↦ ?_⟩
  obtain ⟨Q, hQ⟩ := hev.exists
  rw [bp223_approxSpan_dualBasis_eq_top fun _ _ ↦ by simp, finrank_top,
    finrank_fintype_fun_eq_card] at hQ
  exact lt_irrefl _ hQ

open scoped Classical in


 
example {Q : ℝ} (hQ : 0 < Q) :
    finrank ℚ (approxSpan ∅ (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis) 0 Q) = 1 ∧
      successiveMinimum (approxModule ∅ (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis) 0 Q)
        (approxBody (fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis) 0 Q) 0 = 1 := by
  set L : AbsoluteValue ℚ ℝ → Fin 1 → Dual ℚ (Fin 1 → ℚ) :=
    fun _ ↦ ⇑(Pi.basisFun ℚ (Fin 1)).dualBasis
  have hLInf : ∀ w : InfinitePlace ℚ, LinearIndependent ℚ (L w.1) :=
    fun _ ↦ (Pi.basisFun ℚ (Fin 1)).dualBasis.linearIndependent
  have hLFin : ∀ v ∈ (∅ : Finset (FinitePlace ℚ)), LinearIndependent ℚ (L v.1) := by simp
  have hrank : finrank ℚ (approxSpan ∅ L 0 Q) = 1 := by
    rw [bp223_approxSpan_dualBasis_eq_top fun _ _ ↦ by simp, finrank_top, finrank_fintype_fun_eq_card,
      Fintype.card_fin]
  refine ⟨hrank, le_antisymm ((successiveMinimum_approx_le_one_iff hLInf hLFin 0 hQ
    (by simp)).2 (by rw [hrank]; exact one_pos)) ?_⟩
  have hD : DiscreteTopology (approxLattice ∅ L 0 Q) :=
    discreteTopology_approxLattice hLFin 0 hQ.ne'
  have : DiscreteTopology (approxModule ∅ L 0 Q).mixedImage := hD
  have hZ : IsZLattice ℝ (approxLattice ∅ L 0 Q) := isZLattice_approxLattice hLFin 0 hQ.ne'
  have : IsZLattice ℝ (approxModule ∅ L 0 Q).mixedImage := hZ
  refine le_successiveMinimum _ (convex_approxBody L 0 Q) (fun x hx ↦ neg_mem_approxBody hx)
    ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L 0 hQ)⟩
    (isBounded_approxBody hLInf 0 Q) (by simp) fun t ht x hx hind ↦ ?_
  obtain ⟨z, hz⟩ := FinitePlace.exists_eq_of_forall_apply_le_one fun v ↦
    (hx 0).1.2 v (Finset.notMem_empty v) 0
  have hn : ((Rat.ringOfIntegersEquiv z : ℤ) : ℚ) = x 0 0 := by
    rw [Rat.ringOfIntegersEquiv_apply_coe, ← hz]
  have hne : (Rat.ringOfIntegersEquiv z : ℤ) ≠ 0 := by
    intro h0
    refine hind.ne_zero 0 (baysFunext fun i ↦ ?_)
    rw [Subsingleton.elim i 0, ← hn, h0]
    simp
  have hinf := (mem_smul_approxBody_iff ht).1 (hx 0).2 Rat.infinitePlace 0
  simp only [L, Fin.sum_univ_one, Basis.dualBasis_apply_self, ↓reduceIte, map_one, one_mul,
    normAtPlace_apply, Rat.infinitePlace_apply, Pi.zero_apply, Real.rpow_zero, mul_one] at hinf
  rw [← hn] at hinf
  have h1 : (1 : ℝ) ≤ |((Rat.ringOfIntegersEquiv z : ℤ) : ℝ)| := by
    exact_mod_cast Int.one_le_abs hne
  have : |((Rat.ringOfIntegersEquiv z : ℤ) : ℝ)| ≤ t := by exact_mod_cast hinf
  linarith

end Tests

end NumberField
end
end BaysSec_223

section BaysSec_224

namespace Q475

 
theorem dagger (HL : LaurentLog) (HC : LaurentConstant)
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (hir : Irred V)
    (hfree : MultFree V) (hd : DimLE V n) (Λ : AddSubgroup (Fin n → ℂ))
    (hfg : Λ.FG) (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) :
    ¬ DenseGraph V Λ :=
  bays_dagger baker_checked HL HC hn V hir hfree hd Λ hfg halg

end Q475
end BaysSec_224

section BaysSec_225




 






































































 

public section

open Finset Matrix Module NumberField Real



 

namespace Real

private lemma bp225_prod_range_pow_le {k : ℕ} (G : ℕ → ℝ) (h1 : ∀ i, 1 ≤ G i)
    (hm : ∀ a b, a ≤ b → b < k → G a ≤ G b) {k' : ℕ} (hk' : k' ≤ k) :
    (∏ i ∈ Finset.range k', G i) ^ k ≤ (∏ i ∈ Finset.range k, G i) ^ k' := by
  rcases eq_or_lt_of_le hk' with rfl | hlt
  · exact le_rfl
  set P₁ := ∏ i ∈ Finset.range k', G i with hP1def
  set P₂ := ∏ i ∈ Finset.Ico k' k, G i with hP2def
  have hP : P₁ * P₂ = ∏ i ∈ Finset.range k, G i := Finset.prod_range_mul_prod_Ico G hk'
  have hP1 : 1 ≤ P₁ := Finset.one_le_prod₀ fun i _ ↦ h1 i
  have hP2 : 1 ≤ P₂ := Finset.one_le_prod₀ fun i _ ↦ h1 i
  set c := G k' with hcdef
  have hc1 : 1 ≤ c := h1 k'
  have hub : P₁ ≤ c ^ k' := by
    calc P₁ ≤ ∏ _i ∈ Finset.range k', c :=
          Finset.prod_le_prod₀ (fun i _ ↦ by linarith [h1 i])
            (fun i hi ↦ hm i k' (le_of_lt (Finset.mem_range.1 hi)) hlt)
      _ = c ^ k' := by rw [Finset.prod_const, Finset.card_range]
  have hlb : c ^ (k - k') ≤ P₂ := by
    calc c ^ (k - k') = ∏ _i ∈ Finset.Ico k' k, c := by
          rw [Finset.prod_const, Nat.card_Ico]
      _ ≤ P₂ := Finset.prod_le_prod₀ (fun i _ ↦ by linarith)
            (fun i hi ↦ hm k' i (Finset.mem_Ico.1 hi).1 (Finset.mem_Ico.1 hi).2)
  have key : P₁ ^ (k - k') ≤ P₂ ^ k' := by
    calc P₁ ^ (k - k') ≤ (c ^ k') ^ (k - k') := pow_le_pow_left₀ (by linarith) hub _
      _ = (c ^ (k - k')) ^ k' := by rw [← pow_mul, ← pow_mul, Nat.mul_comm]
      _ ≤ P₂ ^ k' := pow_le_pow_left₀ (by positivity) hlb _
  calc P₁ ^ k = P₁ ^ k' * P₁ ^ (k - k') := by rw [← pow_add]; congr 1; omega
    _ ≤ P₁ ^ k' * P₂ ^ k' := by
        have hnn : (0 : ℝ) ≤ P₁ ^ k' := by positivity
        nlinarith
    _ = (P₁ * P₂) ^ k' := (mul_pow _ _ _).symm
    _ = _ := by rw [hP]





 
theorem exists_injective_prod_pow_le {k : ℕ} (g : Fin k → ℝ) (hg : ∀ l, 1 ≤ g l) {k' : ℕ}
    (hk' : k' ≤ k) :
    ∃ f : Fin k' → Fin k, Function.Injective f ∧
      (∏ l, g (f l)) ^ k ≤ (∏ l, g l) ^ k' := by
  classical
  set s := Tuple.sort g with hsdef
  set G : ℕ → ℝ := fun n ↦ if h : n < k then g (s ⟨n, h⟩) else 1 with hGdef
  have hG1 : ∀ i, 1 ≤ G i := by
    intro i
    rw [hGdef]
    dsimp only
    split
    · exact hg _
    · exact le_rfl
  have hGm : ∀ a b, a ≤ b → b < k → G a ≤ G b := by
    intro a b hab hb
    have ha : a < k := lt_of_le_of_lt hab hb
    simp only [hGdef, ha, hb, ↓reduceDIte]
    exact Tuple.monotone_sort g (show (⟨a, ha⟩ : Fin k) ≤ ⟨b, hb⟩ from hab)
  have e1 : ∏ l : Fin k', g (s (Fin.castLE hk' l)) = ∏ i ∈ Finset.range k', G i := by
    rw [← Fin.prod_univ_eq_prod_range G k']
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    have hl : (l : ℕ) < k := lt_of_lt_of_le l.2 hk'
    simp only [hGdef, hl, ↓reduceDIte]
    rfl
  have e2 : ∏ l : Fin k, g l = ∏ i ∈ Finset.range k, G i := by
    rw [← Fin.prod_univ_eq_prod_range G k, ← Equiv.prod_comp s g]
    refine Finset.prod_congr rfl fun l _ ↦ ?_
    simp only [hGdef, l.2, ↓reduceDIte]
  refine ⟨fun l ↦ s (Fin.castLE hk' l), fun a b hab ↦ ?_, ?_⟩
  · exact Fin.castLE_injective hk' (s.injective hab)
  · rw [e1, e2]
    exact bp225_prod_range_pow_le G hG1 hGm hk'

end Real



 

namespace NumberField

variable {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

open scoped Classical in






 
theorem exists_basis_ker_prod_absMulHeight_le_relative (A : Matrix (Fin m) ι F) {k : ℕ}
    (hk : finrank K (LinearMap.ker (Matrix.mulVecRestrict (K := K) A)) = k) :
    ∃ b : Basis (Fin k) K ↥(LinearMap.ker (Matrix.mulVecRestrict (K := K) A)),
      (∀ l j, IsIntegral ℤ ((b l : ι → K) j)) ∧
      (∏ l, absMulHeight fun j ↦ (b l : ι → K) j) ≤
        |(NumberField.discr K : ℝ)| ^ ((k : ℝ) / (2 * finrank ℚ K))
          * ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F := by
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  set e := Module.finBasis K F with hedef
  have hker := Matrix.ker_mulVecLin_restrictScalars e A
  rw [← hker] at hk ⊢
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le (Matrix.restrictScalars e A) hk
  exact ⟨b, hint, hle.trans (mul_le_mul_of_nonneg_left
    (Matrix.arakelovMulHeight_span_restrictScalars_rpow_le' e A)
    (Real.rpow_nonneg (abs_nonneg _) _))⟩

open scoped Classical in


 
private theorem bp225_exists_linearIndependent_mem_ker_prod_absMulHeight_le_aux
    (A : Matrix (Fin m) ι F) {k' : ℕ} (hk'0 : 0 < k')
    (hk'k : k' ≤ finrank K (LinearMap.ker (Matrix.mulVecRestrict (K := K) A))) :
    ∃ x : Fin k' → (ι → K),
      LinearIndependent K x ∧
      (∀ l, A.mulVec (fun j ↦ algebraMap K F (x l j)) = 0) ∧
      (∀ l j, IsIntegral ℤ (x l j)) ∧
      (∏ l, absMulHeight (x l)) ≤
        |(NumberField.discr K : ℝ)| ^ ((k' : ℝ) / (2 * finrank ℚ K))
          * ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F := by
  classical
  set V := LinearMap.ker (Matrix.mulVecRestrict (K := K) A) with hVdef
  set k : ℕ := finrank K V with hkdef
  have hk0 : 0 < k := lt_of_lt_of_le hk'0 hk'k
  obtain ⟨b, hint, hle⟩ := exists_basis_ker_prod_absMulHeight_le_relative A hkdef.symm
  set g : Fin k → ℝ := fun l ↦ absMulHeight fun j ↦ (b l : ι → K) j with hgdef
  have hg : ∀ l, 1 ≤ g l := fun l ↦ one_le_absMulHeight _
  obtain ⟨f, hfinj, hfle⟩ := Real.exists_injective_prod_pow_le g hg hk'k
  set P : ℝ := ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F with hPdef
  set Dk : ℝ := |(NumberField.discr K : ℝ)| with hDkdef
  have hDk0 : (0 : ℝ) ≤ Dk := abs_nonneg _
  have hP1 : 1 ≤ P :=
    Finset.one_le_prod₀ fun i _ ↦ one_le_pow₀
      (Real.one_le_rpow (one_le_arakelovMulHeight _) (by positivity))
  set Q : ℝ := Dk ^ ((k : ℝ) / (2 * finrank ℚ K)) * P with hQdef
  have hQ0 : (0 : ℝ) ≤ Q := by positivity
  set T : ℝ := ∏ l, g (f l) with hTdef
  have hT0 : (0 : ℝ) ≤ T := Finset.prod_nonneg fun l _ ↦ le_trans zero_le_one (hg _)
  have hstep : T ^ k ≤ Q ^ k' :=
    hfle.trans (pow_le_pow_left₀ (Finset.prod_nonneg fun l _ ↦ le_trans zero_le_one (hg l)) hle k')
  have hkne : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk0.ne'
  have hTle : T ≤ Q ^ ((k' : ℝ) / k) := by
    have h := Real.rpow_le_rpow (by positivity) hstep (by positivity : (0 : ℝ) ≤ (k : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast hT0 hk0.ne'] at h
    refine h.trans (le_of_eq ?_)
    rw [← Real.rpow_natCast Q k', ← Real.rpow_mul hQ0, div_eq_mul_inv]
  have hDpow : (Dk ^ ((k : ℝ) / (2 * finrank ℚ K))) ^ ((k' : ℝ) / k)
      = Dk ^ ((k' : ℝ) / (2 * finrank ℚ K)) := by
    rw [← Real.rpow_mul hDk0]
    congr 1
    field_simp
  have hPpow : P ^ ((k' : ℝ) / k) ≤ P := by
    calc P ^ ((k' : ℝ) / k) ≤ P ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hP1
            (by rw [div_le_one (by positivity)]; exact_mod_cast hk'k)
      _ = P := Real.rpow_one P
  have hfinal : Q ^ ((k' : ℝ) / k) ≤ Dk ^ ((k' : ℝ) / (2 * finrank ℚ K)) * P := by
    rw [hQdef, Real.mul_rpow (Real.rpow_nonneg hDk0 _) (by linarith), hDpow]
    exact mul_le_mul_of_nonneg_left hPpow (Real.rpow_nonneg hDk0 _)
  refine ⟨fun l ↦ fun j ↦ (b (f l) : ι → K) j, ?_, ?_, fun l j ↦ hint (f l) j, ?_⟩
  · exact (b.linearIndependent.comp f hfinj).map' V.subtype V.ker_subtype
  · intro l
    have hmem := (b (f l)).2
    rw [LinearMap.mem_ker, Matrix.mulVecRestrict_apply] at hmem
    exact hmem
  · exact hTle.trans hfinal

omit [LinearOrder ι] in

 
private theorem bp225_le_finrank_ker_mulVecRestrict_row (A : Matrix (Fin m) ι F) :
    Fintype.card ι - finrank K F * m
      ≤ finrank K (LinearMap.ker (Matrix.mulVecRestrict (K := K) A)) := by
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hrank : A.rank ≤ m := by simpa using A.rank_le_card_height
  have := Matrix.le_finrank_ker_mulVecRestrict (K := K) A
  have hmul : finrank K F * A.rank ≤ finrank K F * m := Nat.mul_le_mul_left _ hrank
  omega

open scoped Classical in




 
theorem exists_linearIndependent_mem_ker_prod_absMulHeight_le (A : Matrix (Fin m) ι F)
    (hmn : finrank K F * m < Fintype.card ι) :
    ∃ x : Fin (Fintype.card ι - finrank K F * m) → (ι → K),
      LinearIndependent K x ∧
      (∀ l, A.mulVec (fun j ↦ algebraMap K F (x l j)) = 0) ∧
      (∀ l j, IsIntegral ℤ (x l j)) ∧
      (∏ l, absMulHeight (x l)) ≤
        |(NumberField.discr K : ℝ)| ^
            ((Fintype.card ι - finrank K F * m : ℝ) / (2 * finrank ℚ K))
          * ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F := by
  have hcast : ((Fintype.card ι - finrank K F * m : ℝ))
      = ((Fintype.card ι - finrank K F * m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn.le]
    push_cast
    ring
  rw [hcast]
  exact bp225_exists_linearIndependent_mem_ker_prod_absMulHeight_le_aux A (by omega)
    (bp225_le_finrank_ker_mulVecRestrict_row A)

open scoped Classical in



 
theorem exists_linearIndependent_mem_ker_prod_absMulHeight_le_rank (A : Matrix (Fin m) ι F)
    (hmn : finrank K F * A.rank < Fintype.card ι) :
    ∃ x : Fin (Fintype.card ι - finrank K F * A.rank) → (ι → K),
      LinearIndependent K x ∧
      (∀ l, A.mulVec (fun j ↦ algebraMap K F (x l j)) = 0) ∧
      (∀ l j, IsIntegral ℤ (x l j)) ∧
      (∏ l, absMulHeight (x l)) ≤
        |(NumberField.discr K : ℝ)| ^
            ((Fintype.card ι - finrank K F * A.rank : ℝ) / (2 * finrank ℚ K))
          * ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F := by
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hcast : ((Fintype.card ι - finrank K F * A.rank : ℝ))
      = ((Fintype.card ι - finrank K F * A.rank : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn.le]
    push_cast
    ring
  rw [hcast]
  exact bp225_exists_linearIndependent_mem_ker_prod_absMulHeight_le_aux A (by omega)
    (Matrix.le_finrank_ker_mulVecRestrict A)

open scoped Classical in
 
private theorem bp225_exists_ne_zero_mem_ker_absMulHeight_le_relative_aux (A : Matrix (Fin m) ι F)
    {k' : ℕ} (hk'0 : 0 < k')
    (hk'k : k' ≤ finrank K (LinearMap.ker (Matrix.mulVecRestrict (K := K) A))) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec (fun j ↦ algebraMap K F (x j)) = 0 ∧
      (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F)
              ^ ((k' : ℝ))⁻¹ := by
  classical
  obtain ⟨x, hind, hmem, hint, hle⟩ :=
    bp225_exists_linearIndependent_mem_ker_prod_absMulHeight_le_aux A hk'0 hk'k
  have : Nonempty (Fin k') := Fin.pos_iff_nonempty.1 hk'0
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min fun l : Fin k' ↦ absMulHeight (x l)
  set P : ℝ := ∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F with hPdef
  set Dk : ℝ := |(NumberField.discr K : ℝ)| with hDkdef
  have hDk0 : (0 : ℝ) ≤ Dk := abs_nonneg _
  have hP1 : 1 ≤ P :=
    Finset.one_le_prod₀ fun i _ ↦ one_le_pow₀
      (Real.one_le_rpow (one_le_arakelovMulHeight _) (by positivity))
  set H : ℝ := absMulHeight (x l₀) with hHdef
  have hH1 : 1 ≤ H := one_le_absMulHeight _
  have hpow : H ^ k' ≤ Dk ^ ((k' : ℝ) / (2 * finrank ℚ K)) * P := by
    refine le_trans ?_ hle
    calc H ^ k' = ∏ _l : Fin k', H := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      _ ≤ ∏ l, absMulHeight (x l) :=
          Finset.prod_le_prod₀ (fun l _ ↦ by positivity) fun l _ ↦ hl₀ l
  have hfinal : H ≤ Dk ^ (2 * finrank ℚ K : ℝ)⁻¹ * P ^ ((k' : ℝ))⁻¹ := by
    have hstep := Real.rpow_le_rpow (by positivity) hpow
      (by positivity : (0 : ℝ) ≤ (k' : ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (by linarith) hk'0.ne'] at hstep
    refine hstep.trans (le_of_eq ?_)
    rw [Real.mul_rpow (Real.rpow_nonneg hDk0 _) (by linarith), ← Real.rpow_mul hDk0]
    congr 2
    have hkne : (k' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk'0.ne'
    field_simp
  exact ⟨x l₀, hind.ne_zero l₀, hmem l₀, fun j ↦ hint l₀ j, hfinal⟩

open scoped Classical in




 
theorem exists_ne_zero_mem_ker_absMulHeight_le_relative (A : Matrix (Fin m) ι F)
    (hmn : finrank K F * m < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec (fun j ↦ algebraMap K F (x j)) = 0 ∧
      (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F)
              ^ ((Fintype.card ι - finrank K F * m : ℝ))⁻¹ := by
  have hcast : ((Fintype.card ι - finrank K F * m : ℝ))
      = ((Fintype.card ι - finrank K F * m : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn.le]
    push_cast
    ring
  rw [hcast]
  exact bp225_exists_ne_zero_mem_ker_absMulHeight_le_relative_aux A (by omega)
    (bp225_le_finrank_ker_mulVecRestrict_row A)

open scoped Classical in
 
theorem exists_ne_zero_mem_ker_absMulHeight_le_relative_rank (A : Matrix (Fin m) ι F)
    (hmn : finrank K F * A.rank < Fintype.card ι) :
    ∃ x : ι → K, x ≠ 0 ∧ A.mulVec (fun j ↦ algebraMap K F (x j)) = 0 ∧
      (∀ j, IsIntegral ℤ (x j)) ∧
      absMulHeight x ≤
        |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
          * (∏ i, (arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F)
              ^ ((Fintype.card ι - finrank K F * A.rank : ℝ))⁻¹ := by
  have : IsScalarTower ℚ K F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  have : Module.Finite K F := Module.Finite.of_restrictScalars_finite ℚ K F
  have hcast : ((Fintype.card ι - finrank K F * A.rank : ℝ))
      = ((Fintype.card ι - finrank K F * A.rank : ℕ) : ℝ) := by
    rw [Nat.cast_sub hmn.le]
    push_cast
    ring
  rw [hcast]
  exact bp225_exists_ne_zero_mem_ker_absMulHeight_le_relative_aux A (by omega)
    (Matrix.le_finrank_ker_mulVecRestrict A)

end NumberField






 

section Examples

open Matrix Module NumberField




 
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
    (A : Matrix (Fin m) ι K) (hmn : m < Fintype.card ι) :
    ∃ x : Fin (Fintype.card ι - m) → (ι → K),
      LinearIndependent K x ∧ (∀ l, A.mulVec (x l) = 0) ∧
      (∀ l j, IsIntegral ℤ (x l j)) ∧
      (∏ l, NumberField.absMulHeight (x l)) ≤
        |(NumberField.discr K : ℝ)| ^ ((Fintype.card ι - m : ℝ) / (2 * finrank ℚ K))
          * ∏ i, NumberField.arakelovMulHeight (A i) ^ (finrank ℚ K : ℝ)⁻¹ := by
  have hr : finrank K K = 1 := Module.finrank_self K
  have h := NumberField.exists_linearIndependent_mem_ker_prod_absMulHeight_le
    (K := K) (F := K) A (by rw [hr]; simpa using hmn)
  rw [hr, one_mul] at h
  simpa using h


 
example {K F : Type*} [Field K] [Field F] [NumberField K] [NumberField F] [Algebra K F]
    {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ} (A : Matrix (Fin m) ι F)
    (hmn : finrank K F * m < Fintype.card ι) :
    (∃ x : Fin (Fintype.card ι - finrank K F * m) → (ι → K),
        LinearIndependent K x ∧ (∀ l, A.mulVec (fun j ↦ algebraMap K F (x l j)) = 0) ∧
        (∀ l j, IsIntegral ℤ (x l j)) ∧
        (∏ l, NumberField.absMulHeight (x l)) ≤
          |(NumberField.discr K : ℝ)| ^
              ((Fintype.card ι - finrank K F * m : ℝ) / (2 * finrank ℚ K))
            * ∏ i, (NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F) ∧
      ∃ x : ι → K, x ≠ 0 ∧ A.mulVec (fun j ↦ algebraMap K F (x j)) = 0 ∧
        (∀ j, IsIntegral ℤ (x j)) ∧
        NumberField.absMulHeight x ≤
          |(NumberField.discr K : ℝ)| ^ (2 * finrank ℚ K : ℝ)⁻¹
            * (∏ i, (NumberField.arakelovMulHeight (A i) ^ (finrank ℚ F : ℝ)⁻¹) ^ finrank K F)
                ^ ((Fintype.card ι - finrank K F * m : ℝ))⁻¹ :=
  ⟨NumberField.exists_linearIndependent_mem_ker_prod_absMulHeight_le A hmn,
    NumberField.exists_ne_zero_mem_ker_absMulHeight_le_relative A hmn⟩

end Examples

end
end BaysSec_225
