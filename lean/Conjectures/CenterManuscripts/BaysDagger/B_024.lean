import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_022
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_007
import Conjectures.CenterManuscripts.BaysDagger.B_017
import Conjectures.CenterManuscripts.BaysDagger.B_022
import Conjectures.CenterManuscripts.BaysDagger.B_002
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_020
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_023

section BaysSec_199




 

































































 

public section

open Finset Matrix Module NumberField Real

namespace Function


 
theorem hasFiniteMulSupport_prod {α β M : Type*} [CommMonoid M] (s : Finset β) (f : β → α → M)
    (h : ∀ b ∈ s, (f b).HasFiniteMulSupport) :
    (fun a ↦ ∏ b ∈ s, f b a).HasFiniteMulSupport := by
  classical
  induction s using Finset.induction with
  | empty => simp [Function.HasFiniteMulSupport]
  | insert b s hb ih =>
      have h1 := (h b (Finset.mem_insert_self b s)).mul
        (ih fun c hc ↦ h c (Finset.mem_insert_of_mem hc))
      simp only [Finset.prod_insert hb]
      exact h1

end Function

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {k : ℕ}




 
theorem iSup_plucker_le_prod {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (X : Fin k → (ι → K)) :
    (⨆ s : Set.powersetCard ι k, v (plucker k X s)) ≤ ∏ i, ⨆ j, v (X i j) := by
  have hnn : ∀ i, (0 : ℝ) ≤ ⨆ j, v (X i j) := fun i ↦ Real.iSup_nonneg fun j ↦ v.nonneg _
  refine Real.iSup_le (fun s ↦ ?_) (Finset.prod_nonneg fun i _ ↦ hnn i)
  rw [plucker_apply, Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ fun σ _ ↦ ?_)
  rw [map_mul]
  have h1 : v ((Equiv.Perm.sign σ : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> rw [h] <;> simp
  rw [h1, one_mul, map_prod]
  calc ∏ i, v (Matrix.of (fun i j ↦ X i (Set.powersetCard.ofFinEmbEquiv.symm s j)) (σ i) i)
      ≤ ∏ i, ⨆ j, v (X (σ i) j) :=
        Finset.prod_le_prod₀ (fun i _ ↦ v.nonneg _) fun i _ ↦ Finite.le_ciSup_of_le _ le_rfl
    _ = ∏ i, ⨆ j, v (X i j) := Equiv.prod_comp σ fun i ↦ ⨆ j, v (X i j)

end exteriorPower

namespace Matrix

open exteriorPower

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}

omit [NumberField K] in



 
theorem sum_sq_plucker_row_le_prod (v : InfinitePlace K) (A : Matrix (Fin m) ι K) :
    ∑ s : Set.powersetCard ι m, v (plucker m A.row s) ^ 2 ≤ ∏ i, ∑ j, v (A i j) ^ 2 := by
  have h := Matrix.sum_sq_norm_plucker_row_le_prod (A.map v.embedding)
  simpa only [Matrix.plucker_row_map, Matrix.map_apply, InfinitePlace.norm_embedding_eq] using h

omit [NumberField K] in
 
theorem row_ne_zero_of_plucker_row_ne_zero {A : Matrix (Fin m) ι K}
    (h0 : plucker m A.row ≠ 0) (i : Fin m) : A i ≠ 0 := by
  intro hi
  apply h0
  funext s
  rw [Pi.zero_apply, Matrix.plucker_row_eq_det_submatrix]
  refine Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ ?_
  rw [Matrix.submatrix_apply]
  exact congrFun hi _




 
theorem arakelovMulHeight_plucker_row_le_prod (A : Matrix (Fin m) ι K) :
    NumberField.arakelovMulHeight (plucker m A.row)
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  classical
  rcases eq_or_ne (plucker m A.row) 0 with h0 | h0
  · rw [h0, NumberField.arakelovMulHeight_zero]
    exact Finset.one_le_prod₀ fun _ _ ↦ NumberField.one_le_arakelovMulHeight _
  have hrow : ∀ i, A i ≠ 0 := row_ne_zero_of_plucker_row_ne_zero h0
  have hfinp : (fun v : FinitePlace K ↦
      ⨆ s : Set.powersetCard ι m, v (plucker m A.row s)).HasFiniteMulSupport :=
    Height.baysHasFiniteMulSupport_iSup h0
  have hfini : ∀ i, (fun v : FinitePlace K ↦ ⨆ j, v (A i j)).HasFiniteMulSupport :=
    fun i ↦ Height.baysHasFiniteMulSupport_iSup (hrow i)
  have hexp : (∏ i, NumberField.arakelovMulHeight (A i))
      = (∏ i, ∏ v : InfinitePlace K, (∑ j, v (A i j) ^ 2) ^ (v.mult / 2 : ℝ))
        * ∏ i, ∏ᶠ v : FinitePlace K, ⨆ j, v (A i j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ ↦ NumberField.arakelovMulHeight_eq (hrow i)
  rw [NumberField.arakelovMulHeight_eq h0, hexp]
  refine mul_le_mul ?_ ?_ ?_ ?_
  · rw [Finset.prod_comm]
    refine Finset.prod_le_prod₀ (fun v _ ↦ by positivity) fun v _ ↦ ?_
    rw [Real.finsetProd_rpow _ _ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ by positivity) _]
    exact Real.rpow_le_rpow (Finset.sum_nonneg fun s _ ↦ by positivity)
      (sum_sq_plucker_row_le_prod v A) (by positivity)
  · rw [← finprod_prod_comm Finset.univ (fun (v : FinitePlace K) i ↦ ⨆ j, v (A i j))
      fun i _ ↦ hfini i]
    refine finprod_le_finprod₀ hfinp (fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _)
      (Function.hasFiniteMulSupport_prod _ _ fun i _ ↦ hfini i) fun v ↦ ?_
    exact iSup_plucker_le_prod (NumberField.FinitePlace.add_le v) A.row
  · exact finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ apply_nonneg _ _
  · positivity



 
theorem arakelovMulHeight_span_range_row_le_prod {A : Matrix (Fin m) ι K}
    (hA : LinearIndependent K A.row) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  rw [Matrix.arakelovMulHeight_span_range_row hA]
  refine le_trans (le_of_eq ?_) (arakelovMulHeight_plucker_row_le_prod A)
  exact congrArg _ (baysFunext fun s ↦ (Matrix.plucker_row_eq_det_submatrix A s).symm)



 
theorem arakelovMulHeight_span_range_row_le_prod' (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
  classical
  obtain ⟨R, f, hR, hind, hspan⟩ := Matrix.exists_submatrix_row_linearIndependent A
  have hinj : Function.Injective f := fun a b hab ↦
    hind.injective (baysFunext fun j ↦ by simp [Matrix.submatrix_apply, hab])
  rw [← hspan]
  refine (arakelovMulHeight_span_range_row_le_prod hind).trans ?_
  calc ∏ i : Fin R, NumberField.arakelovMulHeight ((A.submatrix f id) i)
      = ∏ i : Fin R, NumberField.arakelovMulHeight (A (f i)) := rfl
    _ = ∏ i ∈ Finset.univ.image f, NumberField.arakelovMulHeight (A i) :=
        (Finset.prod_image (f := fun i ↦ NumberField.arakelovMulHeight (A i))
          hinj.injOn).symm
    _ ≤ ∏ i, NumberField.arakelovMulHeight (A i) := by
        rw [← Finset.prod_sdiff (Finset.subset_univ (Finset.univ.image f))]
        exact le_mul_of_one_le_left
          (Finset.prod_nonneg fun i _ ↦ (NumberField.arakelovMulHeight_pos _).le)
          (Finset.one_le_prod₀ fun i _ ↦ NumberField.one_le_arakelovMulHeight _)

omit [Fintype ι] [LinearOrder ι] in

 
theorem mulHeight_row_le [Finite ι] (A : Matrix (Fin m) ι K) (i : Fin m) :
    Height.mulHeight (A i) ≤ Matrix.mulHeight A := by
  rw [Matrix.mulHeight]
  exact Height.mulHeight_comp_le (fun j ↦ (i, j)) fun q : Fin m × ι ↦ A q.1 q.2

omit [LinearOrder ι] in


 
theorem arakelovMulHeight_row_le [Nonempty ι] (A : Matrix (Fin m) ι K) (i : Fin m) :
    NumberField.arakelovMulHeight (A i)
      ≤ (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * Matrix.mulHeight A :=
  (NumberField.arakelovMulHeight_le_mulHeight (A i)).trans
    (mul_le_mul_of_nonneg_left (mulHeight_row_le A i) (by positivity))






 
theorem arakelovMulHeight_span_range_row_le_pow [Nonempty ι] (A : Matrix (Fin m) ι K) :
    (Submodule.span K (Set.range A.row)).arakelovMulHeight
      ≤ ((Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2) * Matrix.mulHeight A) ^ A.rank
    := by
  obtain ⟨R, f, hR, hind, hspan⟩ := Matrix.exists_submatrix_row_linearIndependent A
  rw [← hspan, hR]
  refine (arakelovMulHeight_span_range_row_le_prod hind).trans ?_
  calc ∏ i : Fin R, NumberField.arakelovMulHeight ((A.submatrix f id) i)
      ≤ ∏ _i : Fin R, (Fintype.card ι : ℝ) ^ ((Height.totalWeight K : ℝ) / 2)
          * Matrix.mulHeight A :=
        Finset.prod_le_prod₀ (fun i _ ↦ (NumberField.arakelovMulHeight_pos _).le)
          fun i _ ↦ arakelovMulHeight_row_le A (f i)
    _ = _ := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Matrix

namespace Submodule

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]




 
theorem arakelovMulHeight_span_range_le_prod {μ : Type*} [Fintype μ] (v : μ → (ι → K)) :
    (Submodule.span K (Set.range v)).arakelovMulHeight
      ≤ ∏ i, NumberField.arakelovMulHeight (v i) := by
  let e : Fin (Fintype.card μ) ≃ μ := (Fintype.equivFin μ).symm
  have hrange :
      Set.range (Matrix.of fun l ↦ v (e l) : Matrix (Fin (Fintype.card μ)) ι K).row
        = Set.range v := by
    rw [show (Matrix.of fun l ↦ v (e l) : Matrix (Fin (Fintype.card μ)) ι K).row = v ∘ e from rfl,
      Set.range_comp, e.range_eq_univ, Set.image_univ]
  rw [← hrange]
  exact (Matrix.arakelovMulHeight_span_range_row_le_prod' _).trans
    (le_of_eq (Equiv.prod_comp e fun i ↦ NumberField.arakelovMulHeight (v i)))

end Submodule

end
end BaysSec_199

section BaysSec_200




 
























































































 

public section

noncomputable section

open Module NumberField NumberField.mixedEmbedding

variable {K : Type*} [Field K] [NumberField K] {ι : Type*}

 
 def NumberField.integralTuples (K : Type*) [Field K] (ι : Type*) :
    Submodule (𝓞 K) (ι → K) :=
  Submodule.pi Set.univ fun _ ↦ (1 : Submodule (𝓞 K) K)

omit [NumberField K] in
theorem NumberField.mem_integralTuples {x : ι → K} :
    x ∈ integralTuples K ι ↔ ∀ l, ∃ z : 𝓞 K, (z : K) = x l := by
  simp [integralTuples, Submodule.mem_pi, Submodule.one_eq_range]

 
 def Submodule.integerPoints (V : Submodule K (ι → K)) : Submodule (𝓞 K) (ι → K) :=
  V.restrictScalars (𝓞 K) ⊓ integralTuples K ι

omit [NumberField K] in
theorem Submodule.mem_integerPoints {V : Submodule K (ι → K)} {x : ι → K} :
    x ∈ V.integerPoints ↔ x ∈ V ∧ ∀ l, ∃ z : 𝓞 K, (z : K) = x l := by
  rw [Submodule.integerPoints, Submodule.mem_inf, NumberField.mem_integralTuples]
  exact Iff.rfl



 

section Data

open scoped nonZeroDivisors

variable [Finite ι]

variable (K ι) in
 
 def NumberField.piIntCast : (ι → 𝓞 K) →ₗ[𝓞 K] (ι → K) :=
  LinearMap.pi fun l ↦ (Algebra.linearMap (𝓞 K) K).comp (LinearMap.proj l)

omit [Finite ι] [NumberField K] in
theorem NumberField.range_piIntCast :
    LinearMap.range (piIntCast K ι) = integralTuples K ι := by
  ext x
  rw [LinearMap.mem_range, NumberField.mem_integralTuples]
  constructor
  · rintro ⟨z, rfl⟩ l
    exact ⟨z l, rfl⟩
  · intro h
    choose z hz using h
    exact ⟨z, funext fun l ↦ hz l⟩

omit [NumberField K] in
theorem NumberField.fg_integralTuples : (integralTuples K ι).FG := by
  rw [← NumberField.range_piIntCast, LinearMap.range_eq_map]
  exact Submodule.FG.map _ (Module.Finite.fg_top)

theorem Submodule.fg_integerPoints (V : Submodule K (ι → K)) : V.integerPoints.FG := by
  have hle : V.integerPoints ≤ integralTuples K ι := inf_le_right
  have hN : IsNoetherian (𝓞 K) ↥(integralTuples K ι) :=
    isNoetherian_of_fg_of_noetherian _ NumberField.fg_integralTuples
  have h1 : (V.integerPoints.comap (integralTuples K ι).subtype).FG := IsNoetherian.noetherian _
  have h2 : V.integerPoints
      = Submodule.map (integralTuples K ι).subtype
          (V.integerPoints.comap (integralTuples K ι).subtype) :=
    (Submodule.map_comap_eq_self (by simpa using hle)).symm
  rw [h2]
  exact h1.map _

theorem Submodule.span_integerPoints (V : Submodule K (ι → K)) :
    Submodule.span K (V.integerPoints : Set (ι → K)) = V := by
  refine le_antisymm (Submodule.span_le.2 fun x hx ↦ hx.1) fun v hv ↦ ?_
  have : Fintype ι := Fintype.ofFinite ι
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples (𝓞 K)⁰ (Finset.univ : Finset ι) v
  have hdv : ((d : 𝓞 K) : K) • v ∈ V.integerPoints := by
    refine ⟨V.smul_mem _ hv, NumberField.mem_integralTuples.2 fun l ↦ ?_⟩
    obtain ⟨z, hz⟩ := hd l (Finset.mem_univ l)
    exact ⟨z, by simpa [Algebra.smul_def] using hz⟩
  have hdK : ((d : 𝓞 K) : K) ≠ 0 := by
    simp [IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (K := K) d.2]
  have : v = (((d : 𝓞 K) : K))⁻¹ • (((d : 𝓞 K) : K) • v) := by
    rw [inv_smul_smul₀ hdK]
  rw [this]
  exact Submodule.smul_mem _ _ (Submodule.subset_span hdv)

 
theorem Submodule.exists_pseudoBasis_integerPoints (V : Submodule K (ι → K)) :
    ∃ (y : Fin (finrank K V) → (ι → K)) (𝔞 : Fin (finrank K V) → FractionalIdeal (𝓞 K)⁰ K),
      LinearIndependent K y ∧ (∀ i, 𝔞 i ≠ 0) ∧ (∀ i, y i ∈ V.integerPoints) ∧
      (∀ x, x ∈ V.integerPoints ↔
        ∃ c : Fin (finrank K V) → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i) :=
  Submodule.exists_pseudoBasis_mem _ V.integerPoints V.fg_integerPoints
    (by rw [V.span_integerPoints])

end Data

section Defs

variable [Finite ι]

open scoped Classical in
 
 def mixedPiEmb (K : Type*) [Field K] [NumberField K] (ι : Type*) :
    (ι → K) →ₗ[ℤ] mixedPi K ι :=
  (LinearMap.restrictScalars ℤ (toMixedPi K ι).toLinearMap) ∘ₗ
    AddMonoidHom.toIntLinearMap (AddMonoidHom.pi fun l ↦
      (mixedEmbedding K).toAddMonoidHom.comp (Pi.evalAddMonoidHom (fun _ : ι ↦ K) l))

omit [Finite ι] in
open scoped Classical in
@[simp] theorem mixedPiEmb_apply (x : ι → K) :
    mixedPiEmb K ι x = toMixedPi K ι (fun l ↦ mixedEmbedding K (x l)) := rfl

open scoped Classical in
 
 def Submodule.mixedSpan (V : Submodule K (ι → K)) : Submodule ℝ (mixedPi K ι) :=
  Submodule.span ℝ (mixedPiEmb K ι '' (V : Set (ι → K)))

open scoped Classical in

 
instance instBorelSpaceMixedSpan (V : Submodule K (ι → K)) :
    BorelSpace ↥V.mixedSpan :=
  Subtype.borelSpace _

open scoped Classical in
 
instance instFiniteDimensionalMixedSpan (V : Submodule K (ι → K)) :
    FiniteDimensional ℝ ↥V.mixedSpan :=
  inferInstance

open scoped Classical in

 
 def Submodule.mixedLattice (V : Submodule K (ι → K)) : Submodule ℤ ↥V.mixedSpan :=
  Submodule.comap ((V.mixedSpan.subtype).restrictScalars ℤ)
    (Submodule.map (mixedPiEmb K ι) (V.integerPoints.restrictScalars ℤ))

end Defs

variable [Fintype ι]

open scoped Classical in

 
noncomputable instance instMeasureSpaceMixedSpan (V : Submodule K (ι → K)) :
    MeasureTheory.MeasureSpace ↥V.mixedSpan :=
  measureSpaceOfInnerProductSpace

open scoped Classical in
 
instance instIsAddHaarMeasureMixedSpan (V : Submodule K (ι → K)) :
    (MeasureTheory.volume : MeasureTheory.Measure ↥V.mixedSpan).IsAddHaarMeasure :=
  inferInstance



 

section IdealBasis

open scoped nonZeroDivisors

open Real NumberField.InfinitePlace

open scoped Classical in



 
theorem NumberField.exists_idealBasis (I : (FractionalIdeal (𝓞 K)⁰ K)ˣ) :
    ∃ (a : Fin (finrank ℚ K) → K) (b : Basis (Fin (finrank ℚ K)) ℝ (euclidean.mixedSpace K)),
      (∀ j, euclidean.toMixed K (b j) = mixedEmbedding K (a j)) ∧
      (∀ x : K, x ∈ Submodule.span ℤ (Set.range a) ↔ x ∈ (I : FractionalIdeal (𝓞 K)⁰ K)) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b))
        = (FractionalIdeal.absNorm (I : FractionalIdeal (𝓞 K)⁰ K) : ℝ)
          * (2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K| := by
  classical
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ I) = finrank ℚ K := by
    rw [← Module.finrank_eq_card_chooseBasisIndex, fractionalIdeal_rank, RingOfIntegers.rank]
  set e := Fintype.equivFinOfCardEq hcard with he
  set b : Basis (Fin (finrank ℚ K)) ℝ (euclidean.mixedSpace K) :=
    ((fractionalIdealLatticeBasis K I).map (euclidean.toMixed K).symm.toLinearEquiv).reindex e
    with hb
  set φ : mixedSpace K →ₗ[ℤ] euclidean.mixedSpace K :=
    (euclidean.toMixed K).symm.toLinearMap.restrictScalars ℤ with hφ
  have hbj : ∀ j, b j = φ (fractionalIdealLatticeBasis K I (e.symm j)) := fun j ↦ by
    rw [hb]; simp [hφ]
  refine ⟨basisOfFractionalIdeal K I ∘ e.symm, b, fun j ↦ ?_, fun x ↦ ?_, ?_⟩
  · rw [hbj j]
    simp [hφ]
  · rw [show Set.range (basisOfFractionalIdeal K I ∘ e.symm)
        = Set.range (basisOfFractionalIdeal K I) by
      rw [Set.range_comp, e.symm.range_eq_univ, Set.image_univ]]
    exact mem_span_basisOfFractionalIdeal K
  · have hrange : Set.range b
        = (euclidean.toMixed K).symm '' Set.range (fractionalIdealLatticeBasis K I) := by
      rw [show (b : Fin (finrank ℚ K) → euclidean.mixedSpace K)
          = (fun x ↦ (euclidean.toMixed K).symm x) ∘ ((fractionalIdealLatticeBasis K I) ∘ e.symm)
          from funext hbj, Set.range_comp, Set.range_comp, e.symm.range_eq_univ, Set.image_univ]
    have hspan : Submodule.span ℤ (Set.range b)
        = ZLattice.comap ℝ (idealLattice K I) (euclidean.toMixed K).toLinearMap := by
      have hmap : Submodule.span ℤ (Set.range b)
          = Submodule.map φ
            (Submodule.span ℤ (Set.range (fractionalIdealLatticeBasis K I))) := by
        rw [← Submodule.span_image]
        exact congrArg (Submodule.span ℤ) hrange
      rw [hmap, span_idealLatticeBasis]
      ext x
      simp only [Submodule.mem_map, hφ, LinearMap.coe_restrictScalars,
        ZLattice.comap, Submodule.mem_comap]
      constructor
      · rintro ⟨y, hy, rfl⟩
        simpa using hy
      · intro h
        exact ⟨euclidean.toMixed K x, h, by simp⟩
    rw [hspan, ZLattice.covolume_comap _ _ _ (euclidean.volumePreserving_toMixed K),
      covolume_idealLattice]

end IdealBasis



 

section Product

open Matrix

open scoped Classical in


 
theorem NumberField.det_gram_pi {k d : ℕ} (c : Fin k → Basis (Fin d) ℝ (euclidean.mixedSpace K))
    (bE : Fin d × Fin k → mixedPi K (Fin k))
    (hbE : ∀ (j : Fin d) (i : Fin k),
      bE (j, i) = toMixedPi K (Fin k) (Pi.single i ((euclidean.toMixed K) (c i j)))) :
    (Matrix.of fun p q : Fin d × Fin k ↦ inner ℝ (bE p) (bE q)).det
      = ∏ i, (Matrix.of fun j j' : Fin d ↦ inner ℝ (c i j) (c i j')).det := by
  classical
  have key : (Matrix.of fun p q : Fin d × Fin k ↦ inner ℝ (bE p) (bE q))
      = Matrix.blockDiagonal
        (fun i ↦ Matrix.of fun j j' : Fin d ↦ (inner ℝ (c i j) (c i j') : ℝ)) := by
    ext ⟨j, i⟩ ⟨j', i'⟩
    simp only [Matrix.of_apply]
    rw [hbE j i, hbE j' i', inner_toMixedPi]
    by_cases h : i = i'
    · subst h
      rw [Matrix.blockDiagonal_apply_eq, Finset.sum_eq_single i]
      · rw [Pi.single_eq_same, Pi.single_eq_same, ← inner_euclidean]
        rfl
      · intro l _ hl
        rw [Pi.single_eq_of_ne hl]
        simp
      · simp
    · rw [Matrix.blockDiagonal_apply_ne _ _ _ h]
      refine Finset.sum_eq_zero fun l _ ↦ ?_
      rcases eq_or_ne l i with rfl | hl
      · rw [Pi.single_eq_of_ne h]
        simp
      · rw [Pi.single_eq_of_ne hl]
        simp
  rw [key, Matrix.det_blockDiagonal]

end Product



 

section Primitive

open exteriorPower

open scoped nonZeroDivisors

omit [Fintype ι] in
 
private theorem bp200_prod_le_of_forall {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] :
    ∀ (n : ℕ) (I : Fin n → Submodule R A) (J : Submodule R A),
    (∀ a : Fin n → A, (∀ i, a i ∈ I i) → (∏ i, a i) ∈ J) → (∏ i, I i) ≤ J := by
  intro n
  induction n with
  | zero =>
    intro I J h
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    have h1 := h (fun i ↦ i.elim0) (fun i ↦ i.elim0)
    simp only [Finset.univ_eq_empty, Finset.prod_empty] at h1
    rw [Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
    exact h1
  | succ n ih =>
    intro I J h
    rw [Fin.prod_univ_succ]
    refine Submodule.mul_le.2 fun x hx y hy ↦ ?_
    have hy' := ih (fun i ↦ I i.succ) (Submodule.comap (LinearMap.mulLeft R x) J) ?_ hy
    · simpa using hy'
    · intro a ha
      have h2 := h (Fin.cons x a) (Fin.cases hx ha)
      rw [Fin.prod_cons] at h2
      simpa using h2

variable [LinearOrder ι]

omit [NumberField K] in
 
theorem NumberField.exists_plucker_int {k : ℕ} {y : Fin k → (ι → K)}
    (hy : ∀ i, y i ∈ integralTuples K ι) (s : Set.powersetCard ι k) :
    ∃ z : 𝓞 K, (z : K) = plucker k y s := by
  choose w hw using fun i ↦ NumberField.mem_integralTuples.1 (hy i)
  refine ⟨plucker k w s, ?_⟩
  have hy' : y = fun i ↦ (algebraMap (𝓞 K) K) ∘ (w i) := by
    funext i l
    exact (hw i l).symm
  rw [hy', plucker_map (algebraMap (𝓞 K) K) k w s]

omit [Fintype ι] [LinearOrder ι] [NumberField K] in
private theorem bp200_coe_prod_fractionalIdeal : ∀ (n : ℕ) (I : Fin n → FractionalIdeal (𝓞 K)⁰ K),
    ((∏ i, I i : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K)
      = ∏ i, ((I i : Submodule (𝓞 K) K)) := by
  intro n
  induction n with
  | zero => intro I; simp
  | succ n ih =>
    intro I
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ, FractionalIdeal.coeToSubmodule_mul, ih]

variable (V : Submodule K (ι → K)) {k : ℕ} {y : Fin k → (ι → K)}
  {𝔞 : Fin k → FractionalIdeal (𝓞 K)⁰ K} {p : Set.powersetCard ι k → 𝓞 K}

omit [Fintype ι] [LinearOrder ι] in
 
private theorem bp200_smul_mem_integerPoints
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    {i : Fin k} {a : K} (ha : a ∈ 𝔞 i) : a • y i ∈ V.integerPoints := by
  classical
  refine (hchar _).2 ⟨Pi.single i a, fun j ↦ ?_, ?_⟩
  · rcases eq_or_ne j i with rfl | hj
    · simpa using ha
    · simp [hj, (𝔞 j).zero_mem]
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [hj]
    · simp

 
theorem Submodule.prod_mul_plucker_le_one
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    (hp : ∀ s, (p s : K) = plucker k y s) :
    (∏ i, 𝔞 i) * (Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K) ≤ 1 := by
  classical
  set P : Submodule (𝓞 K) K :=
    ((Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K) : Submodule (𝓞 K) K) with hP
  set Q : Submodule (𝓞 K) K :=
    { carrier := {x | ∀ z ∈ P, x * z ∈ (1 : Submodule (𝓞 K) K)}
      , add_mem' := fun hx hy z hz ↦ by
          rw [add_mul]; exact Submodule.add_mem _ (hx z hz) (hy z hz)
      , zero_mem' := fun z _ ↦ by rw [zero_mul]; exact Submodule.zero_mem _
      , smul_mem' := fun r x hx z hz ↦ by
          rw [smul_mul_assoc]; exact Submodule.smul_mem _ _ (hx z hz) } with hQ
  have hgen : ∀ (a : Fin k → K), (∀ i, a i ∈ 𝔞 i) → ∀ s,
      (∏ i, a i) * ((p s : K)) ∈ (1 : Submodule (𝓞 K) K) := by
    intro a ha s
    have hint : ∀ i, a i • y i ∈ integralTuples K ι := fun i ↦
      (bp200_smul_mem_integerPoints V hchar (ha i)).2
    obtain ⟨z, hz⟩ := NumberField.exists_plucker_int hint s
    refine Submodule.mem_one.2 ⟨z, ?_⟩
    rw [show (algebraMap (𝓞 K) K) z = (z : K) from rfl, hz, hp s, exteriorPower.plucker_smul]
  have hQle : (∏ i, ((𝔞 i : Submodule (𝓞 K) K))) ≤ Q := by
    refine bp200_prod_le_of_forall k _ _ fun a ha ↦ ?_
    intro z hz
    obtain ⟨z', hz', rfl⟩ := (FractionalIdeal.mem_coeIdeal _).1 hz
    clear hz
    induction hz' using Submodule.span_induction with
    | mem x hx => obtain ⟨s, rfl⟩ := hx; exact hgen a ha s
    | zero => simp
    | add u v _ _ hu hv => rw [map_add, mul_add]; exact Submodule.add_mem _ hu hv
    | smul r u _ hu =>
      rw [smul_eq_mul, map_mul, ← mul_assoc, mul_comm ((∏ i, a i)) _, mul_assoc]
      exact Submodule.smul_mem _ r hu
  rw [← FractionalIdeal.coeToSubmodule_le_coeToSubmodule, FractionalIdeal.coeToSubmodule_mul,
    bp200_coe_prod_fractionalIdeal,
    FractionalIdeal.coeToSubmodule_one]
  exact Submodule.mul_le.2 fun x hx z hz ↦ hQle hx z hz

omit [Fintype ι] [LinearOrder ι] [NumberField K] in
private theorem bp200_prod_mem_prod_fractionalIdeal : ∀ (n : ℕ) (I : Fin n → FractionalIdeal (𝓞 K)⁰ K)
    (a : Fin n → K), (∀ i, a i ∈ I i) → (∏ i, a i) ∈ (∏ i, I i) := by
  intro n
  induction n with
  | zero =>
    intro I a _
    simp only [Finset.univ_eq_empty, Finset.prod_empty]
    exact (FractionalIdeal.mem_one_iff _).2 ⟨1, by simp⟩
  | succ n ih =>
    intro I a ha
    rw [Fin.prod_univ_succ, Fin.prod_univ_succ]
    exact FractionalIdeal.mul_mem_mul (ha 0) (ih _ _ fun i ↦ ha i.succ)



 
theorem Submodule.prod_mul_plucker_eq_one
    (hy : LinearIndependent K y) (h𝔞 : ∀ i, 𝔞 i ≠ 0)
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    (hp : ∀ s, (p s : K) = plucker k y s) :
    (∏ i, 𝔞 i) * (Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K) = 1 := by
  classical
  have hle := Submodule.prod_mul_plucker_le_one V hchar hp
  obtain ⟨𝔠₀, h𝔠₀⟩ := FractionalIdeal.le_one_iff_exists_coeIdeal.1 hle
  suffices h : 𝔠₀ = ⊤ by rw [← h𝔠₀, h]; simp
  by_contra hne
  obtain ⟨𝔮, h𝔮max, h𝔮le⟩ := Ideal.exists_le_maximal 𝔠₀ hne
  have h𝔮inst : 𝔮.IsMaximal := h𝔮max
  have hsm : ∀ (J : FractionalIdeal (𝓞 K)⁰ K) (r : 𝓞 K) (x : K), x ∈ J → (r : K) * x ∈ J :=
    fun J r x hx ↦ by
      have h := Submodule.smul_mem ((J : Submodule (𝓞 K) K)) r hx
      rwa [Algebra.smul_def] at h
  have h𝔮bot : 𝔮 ≠ ⊥ :=
    Ring.ne_bot_of_isMaximal_of_not_isField h𝔮max (NumberField.RingOfIntegers.not_isField K)
  have h𝔮ne : (𝔮 : FractionalIdeal (𝓞 K)⁰ K) ≠ 0 := by
    simp [h𝔮bot]
  
  have hstep : ∀ i, ∃ a ∈ 𝔞 i, a ∉ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := by
    intro i
    by_contra hcon
    push Not at hcon
    have hle2 : 𝔞 i ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := hcon
    have hone : (1 : FractionalIdeal (𝓞 K)⁰ K) ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) := by
      calc (1 : FractionalIdeal (𝓞 K)⁰ K) = 𝔞 i * (𝔞 i)⁻¹ := (mul_inv_cancel₀ (h𝔞 i)).symm
        _ ≤ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i) * (𝔞 i)⁻¹ := by
            gcongr
        _ = (𝔮 : FractionalIdeal (𝓞 K)⁰ K) := by
            rw [mul_assoc, mul_inv_cancel₀ (h𝔞 i), mul_one]
    rw [show (1 : FractionalIdeal (𝓞 K)⁰ K) = ((⊤ : Ideal (𝓞 K)) : FractionalIdeal (𝓞 K)⁰ K)
      by simp, FractionalIdeal.coeIdeal_le_coeIdeal] at hone
    exact h𝔮max.ne_top (top_le_iff.1 hone)
  choose a ha hanot using hstep
  have hint : ∀ i, a i • y i ∈ integralTuples K ι := fun i ↦
    (bp200_smul_mem_integerPoints V hchar (ha i)).2
  choose w hw using fun i ↦ NumberField.mem_integralTuples.1 (hint i)
  have hwy : (fun i ↦ (algebraMap (𝓞 K) K) ∘ (w i)) = fun i ↦ a i • y i := by
    funext i l; exact hw i l
  have hplk : ∀ s, ((plucker k w s : 𝓞 K) : K) = (∏ i, a i) * ((p s : K)) := by
    intro s
    have h1 := plucker_map (algebraMap (𝓞 K) K) k w s
    rw [hwy, exteriorPower.plucker_smul, ← hp s] at h1
    exact h1.symm
  have hq𝔮 : ∀ s, plucker k w s ∈ 𝔮 := by
    intro s
    have h1 : ((plucker k w s : 𝓞 K) : K) ∈
        ((∏ i, 𝔞 i) * (Ideal.span (Set.range p) : FractionalIdeal (𝓞 K)⁰ K)) := by
      rw [hplk s]
      exact FractionalIdeal.mul_mem_mul (bp200_prod_mem_prod_fractionalIdeal k 𝔞 a ha)
        ((FractionalIdeal.mem_coeIdeal _).2 ⟨p s, Ideal.subset_span ⟨s, rfl⟩, rfl⟩)
    rw [← h𝔠₀] at h1
    obtain ⟨q', hq', hq'eq⟩ := (FractionalIdeal.mem_coeIdeal _).1 h1
    have : q' = plucker k w s := by
      exact_mod_cast hq'eq
    exact h𝔮le (this ▸ hq')
  
  have hzero : plucker k (fun i ↦ (Ideal.Quotient.mk 𝔮) ∘ (w i)) = 0 := by
    funext s
    rw [plucker_map (Ideal.Quotient.mk 𝔮) k w s]
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hq𝔮 s)
  let _ : Field (𝓞 K ⧸ 𝔮) := Ideal.Quotient.field 𝔮
  obtain ⟨cq, hcqsum, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.1
    ((exteriorPower.plucker_eq_zero_iff (K := 𝓞 K ⧸ 𝔮) k _).1 hzero)
  choose c hc using fun i ↦ Ideal.Quotient.mk_surjective (cq i)
  set u : ι → K := fun l ↦ ∑ i, ((c i : K) * a i) * (y i l) with hu
  have huV : u ∈ V.integerPoints := by
    refine (hchar u).2 ⟨fun i ↦ (c i : K) * a i, fun i ↦ ?_, ?_⟩
    · exact hsm (𝔞 i) (c i) _ (ha i)
    · funext l
      simp [hu, Finset.sum_apply]
  have huq : ∀ l, u l ∈ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K)) := by
    intro l
    have h1 : (∑ i, c i * w i l : 𝓞 K) ∈ 𝔮 := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sum]
      have h2 := congrFun hcqsum l
      simp only [Finset.sum_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul,
        Pi.zero_apply] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, hc i]
    refine (FractionalIdeal.mem_coeIdeal _).2 ⟨∑ i, c i * w i l, h1, ?_⟩
    rw [hu, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [map_mul, show (algebraMap (𝓞 K) K) (w i l) = ((w i l : 𝓞 K) : K) from rfl, hw i l]
      simp [mul_assoc]
  have hmul : ∀ t ∈ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K))⁻¹, ∀ i, t * ((c i : K) * a i) ∈ 𝔞 i := by
    intro t ht
    have htu : t • u ∈ V.integerPoints := by
      refine ⟨V.smul_mem t huV.1, NumberField.mem_integralTuples.2 fun l ↦ ?_⟩
      have h3 : t * u l ∈ (1 : FractionalIdeal (𝓞 K)⁰ K) := by
        rw [← inv_mul_cancel₀ h𝔮ne]
        exact FractionalIdeal.mul_mem_mul ht (huq l)
      obtain ⟨z, hz⟩ := (FractionalIdeal.mem_one_iff _).1 h3
      exact ⟨z, by simpa using hz⟩
    obtain ⟨d, hd, hdeq⟩ := (hchar _).1 htu
    have heq : ∀ i, d i - t * ((c i : K) * a i) = 0 := by
      refine Fintype.linearIndependent_iff.1 hy _ ?_
      have h4 : ∑ i, (t * ((c i : K) * a i)) • y i = t • u := by
        rw [hu]
        funext l
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      simp only [sub_smul, Finset.sum_sub_distrib, h4, ← hdeq, sub_self]
    intro i
    rw [← sub_eq_zero.1 (heq i)]
    exact hd i
  have hcq : ∀ i, c i ∈ 𝔮 := by
    intro i
    by_contra hci
    have hsub : ((𝔮 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ *
        FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i) ≤ 𝔞 i := by
      refine FractionalIdeal.mul_le.2 fun t ht z hz ↦ ?_
      obtain ⟨r, rfl⟩ := (FractionalIdeal.mem_spanSingleton _).1 hz
      rw [Algebra.smul_def, ← mul_assoc, mul_comm t _, mul_assoc]
      exact hsm (𝔞 i) r _ (hmul t ht i)
    have hmem : ((c i : K) * a i) ∈ ((𝔮 : FractionalIdeal (𝓞 K)⁰ K)) * 𝔞 i := by
      have h5 : FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i)
          ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := by
        calc FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i)
            = (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * (((𝔮 : FractionalIdeal (𝓞 K)⁰ K))⁻¹ *
                FractionalIdeal.spanSingleton (𝓞 K)⁰ ((c i : K) * a i)) := by
              rw [← mul_assoc, mul_inv_cancel₀ h𝔮ne, one_mul]
          _ ≤ (𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i := by gcongr
      exact h5 (FractionalIdeal.mem_spanSingleton_self _ _)
    obtain ⟨r, m, hm, hrm⟩ := Ideal.IsMaximal.exists_inv h𝔮max hci
    refine hanot i ?_
    have hai : a i = (r : K) * ((c i : K) * a i) + (m : K) * a i := by
      have : ((r * c i + m : 𝓞 K) : K) = 1 := by rw [hrm]; simp
      push_cast at this
      calc a i = (((r : K) * (c i : K) + (m : K))) * a i := by rw [this]; ring
        _ = (r : K) * ((c i : K) * a i) + (m : K) * a i := by ring
    rw [hai]
    refine Submodule.add_mem _ ?_ ?_
    · exact hsm ((𝔮 : FractionalIdeal (𝓞 K)⁰ K) * 𝔞 i) r _ hmem
    · exact FractionalIdeal.mul_mem_mul ((FractionalIdeal.mem_coeIdeal _).2 ⟨m, hm, rfl⟩) (ha i)
  exact hi₀ (by rw [← hc i₀, Ideal.Quotient.eq_zero_iff_mem]; exact hcq i₀)

end Primitive



 

section Assembly

open exteriorPower Matrix

variable [LinearOrder ι]

omit [LinearOrder ι] [Fintype ι] in
open scoped Classical in

 
theorem NumberField.mixedPiMap_emb {k : ℕ} (y : Fin k → (ι → K)) (c : Fin k → K) :
    mixedPiMap ((Matrix.of y).map (mixedEmbedding K))
        (toMixedPi K (Fin k) (fun i ↦ mixedEmbedding K (c i)))
      = mixedPiEmb K ι (∑ i, c i • y i) := by
  rw [mixedPiMap]
  simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
    LinearMap.coe_restrictScalars, LinearEquiv.symm_apply_apply, Matrix.toLin'_apply,
    mixedPiEmb_apply]
  congr 1
  funext l
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.map_apply, Matrix.of_apply,
    Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum, map_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by ring

open scoped Classical in
 
theorem NumberField.det_mixedPiEnd_pos {k : ℕ} {y : Fin k → (ι → K)} (hy : LinearIndependent K y) :
    0 < LinearMap.det (mixedPiEnd ((Matrix.of y).map (mixedEmbedding K))) := by
  rw [det_mixedPiEnd, norm_det_gram]
  obtain ⟨s₀, hs₀⟩ : ∃ s, plucker k ((Matrix.of y).row) s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact exteriorPower.plucker_ne_zero hy (baysFunext hcon)
  refine Finset.prod_pos fun w _ ↦ pow_pos ?_ _
  refine Finset.sum_pos' (fun s _ ↦ by positivity) ⟨s₀, Finset.mem_univ s₀, ?_⟩
  exact pow_pos (w.1.pos hs₀) 2

omit [LinearOrder ι] in
open scoped Classical in
 
theorem NumberField.mixedPiMap_injective {k : ℕ} (Y : Matrix (Fin k) ι (mixedSpace K))
    (hdet : LinearMap.det (mixedPiEnd Y) ≠ 0) : Function.Injective (mixedPiMap Y) := by
  have hA : Function.Injective (mixedPiEnd Y) := by
    have h1 : IsUnit (mixedPiEnd Y) :=
      (LinearMap.isUnit_iff_isUnit_det _).2 (isUnit_iff_ne_zero.2 hdet)
    exact LinearMap.ker_eq_bot.1 ((LinearMap.isUnit_iff_ker_eq_bot _).1 h1)
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro x hx
  refine hA ?_
  rw [map_zero]
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_zero_left, ← inner_mixedPiMap Y x v, hx, inner_zero_left]

open Real NumberField.InfinitePlace in
open scoped Classical nonZeroDivisors in
 
private theorem bp200_covolume_of_data {k : ℕ} {V : Submodule K (ι → K)}
    (y : Fin k → (ι → K)) (𝔞 : Fin k → FractionalIdeal (𝓞 K)⁰ K)
    (hy : LinearIndependent K y) (h𝔞 : ∀ i, 𝔞 i ≠ 0)
    (hchar : ∀ x, x ∈ V.integerPoints ↔
      ∃ c : Fin k → K, (∀ i, c i ∈ 𝔞 i) ∧ x = ∑ i, c i • y i)
    (hyM : ∀ i, y i ∈ V.integerPoints)
    (hspanY : Submodule.span K (Set.range y) = V) :
    ∃ b : Basis (Fin (finrank ℚ K) × Fin k) ℝ ↥V.mixedSpan,
      V.mixedLattice = Submodule.span ℤ (Set.range b) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b))
        = ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k
          * V.arakelovMulHeight := by
  classical
  
  have hint : ∀ i, y i ∈ integralTuples K ι := fun i ↦ (hyM i).2
  choose p hp using fun s ↦ NumberField.exists_plucker_int hint s
  
  choose a bi hab hspan_a hcov0 using fun i ↦
    NumberField.exists_idealBasis (Units.mk0 (𝔞 i) (h𝔞 i))
  have hcov : ∀ i, ZLattice.covolume (Submodule.span ℤ (Set.range (bi i)))
      = (FractionalIdeal.absNorm (𝔞 i) : ℝ)
        * (2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K| := fun i ↦ by
    simpa using hcov0 i
  have ha𝔞 : ∀ i j, a i j ∈ 𝔞 i := fun i j ↦
    (hspan_a i (a i j)).1 (Submodule.subset_span ⟨j, rfl⟩)
  
  set bE : Basis (Fin (finrank ℚ K) × Fin k) ℝ (mixedPi K (Fin k)) :=
    (((Pi.basis (fun i ↦ bi i)).reindex
      ((Equiv.sigmaEquivProd (Fin k) (Fin (finrank ℚ K))).trans (Equiv.prodComm _ _))).map
      (WithLp.linearEquiv 2 ℝ (∀ _ : Fin k, euclidean.mixedSpace K)).symm) with hbEdef
  have hbE : ∀ (j : Fin (finrank ℚ K)) (i : Fin k),
      bE (j, i) = toMixedPi K (Fin k) (Pi.single i ((euclidean.toMixed K) (bi i j))) := by
    intro j i
    rw [hbEdef]
    simp only [Basis.map_apply, Basis.coe_reindex, Function.comp_apply, Equiv.symm_trans_apply,
      Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk,
      Equiv.sigmaEquivProd_symm_apply, Pi.basis_apply, toMixedPi_apply]
    refine congrArg _ (baysFunext fun i' ↦ ?_)
    rcases eq_or_ne i' i with rfl | hne
    · simp
    · simp [Pi.single_eq_of_ne hne]
  
  have haM : ∀ (i : Fin k) (j : Fin (finrank ℚ K)), (a i j) • y i ∈ V.integerPoints :=
    fun i j ↦ bp200_smul_mem_integerPoints V hchar (ha𝔞 i j)
  have hZ : V.integerPoints.restrictScalars ℤ
      = Submodule.span ℤ (Set.range (fun q : Fin (finrank ℚ K) × Fin k ↦ (a q.2 q.1) • y q.2)) := by
    refine le_antisymm (fun z hz ↦ ?_) (Submodule.span_le.2 ?_)
    · obtain ⟨c, hc, rfl⟩ := (hchar z).1 hz
      have hcj : ∀ i, ∃ n : Fin (finrank ℚ K) → ℤ, ∑ j, n j • a i j = c i := fun i ↦
        (Submodule.mem_span_range_iff_exists_fun ℤ).1 ((hspan_a i (c i)).2 (hc i))
      choose n hn using hcj
      refine (Submodule.mem_span_range_iff_exists_fun ℤ).2 ⟨fun q ↦ n q.2 q.1, ?_⟩
      rw [Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← hn i, Finset.sum_smul]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [smul_assoc]
    · rintro _ ⟨q, rfl⟩
      exact haM q.2 q.1
  
  set Ym : Matrix (Fin k) ι (mixedSpace K) := (Matrix.of y).map (mixedEmbedding K) with hYm
  have hfbE : ∀ (j : Fin (finrank ℚ K)) (i : Fin k),
      mixedPiMap Ym (bE (j, i)) = mixedPiEmb K ι ((a i j) • y i) := by
    intro j i
    have h1 : (fun i' ↦ mixedEmbedding K ((Pi.single i (a i j) : Fin k → K) i'))
        = Pi.single i (mixedEmbedding K (a i j)) := by
      funext i'
      rcases eq_or_ne i' i with rfl | hne
      · simp
      · simp [Pi.single_eq_of_ne hne]
    have h2 : ∑ i', ((Pi.single i (a i j) : Fin k → K) i') • y i' = (a i j) • y i := by
      rw [Finset.sum_eq_single i]
      · simp
      · intro i' _ hne; simp [Pi.single_eq_of_ne hne]
      · simp
    rw [hbE j i, hab i j, hYm, ← h1, NumberField.mixedPiMap_emb y (Pi.single i (a i j)), h2]
  have hinj : Function.Injective (mixedPiMap Ym) :=
    NumberField.mixedPiMap_injective Ym (ne_of_gt (hYm ▸ NumberField.det_mixedPiEnd_pos hy))
  have hrange : LinearMap.range (mixedPiMap Ym) = V.mixedSpan := by
    refine le_antisymm ?_ ?_
    · rw [LinearMap.range_eq_map, ← bE.span_eq, Submodule.map_span, Submodule.span_le]
      rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
      obtain ⟨j, i⟩ := q
      rw [hfbE j i]
      exact Submodule.subset_span ⟨(a i j) • y i, V.smul_mem _ (hyM i).1, rfl⟩
    · rw [Submodule.mixedSpan, Submodule.span_le]
      rintro _ ⟨v, hv, rfl⟩
      obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 (by rw [hspanY]; exact hv)
      exact ⟨toMixedPi K (Fin k) (fun i ↦ mixedEmbedding K (c i)),
        NumberField.mixedPiMap_emb y c⟩
  set e : mixedPi K (Fin k) ≃ₗ[ℝ] ↥V.mixedSpan :=
    (LinearEquiv.ofInjective (mixedPiMap Ym) hinj).trans (LinearEquiv.ofEq _ _ hrange) with he
  have hbWcoe : ∀ q, (((bE.map e) q : ↥V.mixedSpan) : mixedPi K ι) = mixedPiMap Ym (bE q) := by
    intro q
    rw [Basis.map_apply, he]
    rfl
  have hLmap : Submodule.map ((V.mixedSpan.subtype).restrictScalars ℤ) V.mixedLattice
      = Submodule.span ℤ (Set.range (fun q ↦ (((bE.map e) q : ↥V.mixedSpan) : mixedPi K ι))) := by
    rw [Submodule.mixedLattice, Submodule.map_comap_eq_self, hZ, Submodule.map_span,
      ← Set.range_comp]
    · refine congrArg _ (congrArg Set.range (baysFunext fun q ↦ ?_))
      obtain ⟨j, i⟩ := q
      rw [Function.comp_apply, hbWcoe (j, i), hfbE j i]
    · rintro _ ⟨z, hz, rfl⟩
      exact ⟨⟨_, Submodule.subset_span ⟨z, hz.1, rfl⟩⟩, rfl⟩
  have hL : V.mixedLattice = Submodule.span ℤ (Set.range (bE.map e)) := by
    refine Submodule.map_injective_of_injective
      (f := (V.mixedSpan.subtype).restrictScalars ℤ) (Submodule.injective_subtype _) ?_
    rw [hLmap, Submodule.map_span, ← Set.range_comp]
    rfl
  refine ⟨bE.map e, hL, ?_⟩
  
  have hsq : ZLattice.covolume (Submodule.span ℤ (Set.range (bE.map e))) ^ 2
      = LinearMap.det (mixedPiEnd Ym)
        * (Matrix.of fun q q' ↦ inner ℝ (bE q) (bE q')).det :=
    ZLattice.covolume_sq_eq_det_gram_comp _ ((bE.map e).restrictScalars ℤ) (mixedPiMap Ym)
      (mixedPiEnd Ym) bE (inner_mixedPiMap Ym) (fun q ↦ by
        rw [Basis.restrictScalars_apply]; exact hbWcoe q)
  
  have hgram : (Matrix.of fun q q' ↦ inner ℝ (bE q) (bE q')).det
      = ∏ i, ((FractionalIdeal.absNorm (𝔞 i) : ℝ)
          * ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|)) ^ 2 := by
    rw [NumberField.det_gram_pi bi (fun q ↦ bE q) (fun j i ↦ hbE j i)]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [← mul_assoc, ← hcov i, ZLattice.covolume_sq_eq_det_gram _ ((bi i).restrictScalars ℤ)]
    exact congrArg Matrix.det (Matrix.ext fun j j' ↦ by simp [Basis.restrictScalars_apply])
  
  have hdet : LinearMap.det (mixedPiEnd Ym)
      = ∏ w : NumberField.InfinitePlace K,
        (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ w.mult := by
    rw [hYm, det_mixedPiEnd, norm_det_gram (Matrix.of y)]
    rfl
  
  have hplk0 : plucker k y ≠ 0 := exteriorPower.plucker_ne_zero hy
  have hpne : ∃ s, p s ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hplk0 (baysFunext fun s ↦ ?_)
    rw [← hp s, hcon s]
    simp
  have hnorm : (∏ i, (FractionalIdeal.absNorm (𝔞 i) : ℝ))
      = ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ))⁻¹ := by
    have h := congrArg FractionalIdeal.absNorm
      (Submodule.prod_mul_plucker_eq_one V hy h𝔞 hchar hp)
    rw [map_mul, map_prod, FractionalIdeal.coeIdeal_absNorm, map_one] at h
    have h2 : (∏ i, (FractionalIdeal.absNorm (𝔞 i) : ℝ))
        * ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ)) = 1 := by
      exact_mod_cast congrArg (fun q : ℚ ↦ (q : ℝ)) h
    have hne : ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ)) ≠ 0 := by
      intro hzero
      rw [hzero, mul_zero] at h2
      exact zero_ne_one h2
    field_simp at h2 ⊢
    linarith [h2]
  have hH : V.arakelovMulHeight
      = (∏ w : NumberField.InfinitePlace K,
          (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ (w.mult / 2 : ℝ))
        * ((Ideal.absNorm (Ideal.span (Set.range p)) : ℝ))⁻¹ := by
    rw [← hspanY, Submodule.arakelovMulHeight_span_range hy,
      NumberField.arakelovMulHeight_eq hplk0]
    congr 1
    rw [← NumberField.FinitePlace.finprod_iSup_eq_inv_absNorm hpne]
    exact finprod_congr fun v ↦ by simp only [hp]
  
  have hA2 : (∏ w : NumberField.InfinitePlace K,
        (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ (w.mult / 2 : ℝ)) ^ 2
      = ∏ w : NumberField.InfinitePlace K,
        (∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2) ^ w.mult := by
    rw [← Finset.prod_pow]
    refine Finset.prod_congr rfl fun w _ ↦ ?_
    have hx : (0 : ℝ) ≤ ∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2 :=
      Finset.sum_nonneg fun s _ ↦ sq_nonneg _
    rw [← Real.rpow_natCast ((∑ s : Set.powersetCard ι k, w (plucker k y s) ^ 2)
        ^ ((w.mult : ℝ) / 2)) 2, ← Real.rpow_mul hx, ← Real.rpow_natCast _ w.mult]
    congr 1
    push_cast
    ring
  
  have hp2 : ∏ i : Fin k, ((FractionalIdeal.absNorm (𝔞 i) : ℝ)
        * ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|)) ^ 2
      = ((∏ i : Fin k, (FractionalIdeal.absNorm (𝔞 i) : ℝ))
          * ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k) ^ 2 := by
    rw [Finset.prod_pow]
    congr 1
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  
  have hsq2 : ZLattice.covolume (Submodule.span ℤ (Set.range (bE.map e))) ^ 2
      = (((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k
          * V.arakelovMulHeight) ^ 2 := by
    rw [hsq, hdet, hgram, hp2, hH, hnorm, ← hA2]
    ring
  have hnn : (0 : ℝ) ≤ ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * √|NumberField.discr K|) ^ k
      * V.arakelovMulHeight := by
    exact mul_nonneg
      (pow_nonneg (mul_nonneg (pow_nonneg (by norm_num) _) (Real.sqrt_nonneg _)) _)
      V.arakelovMulHeight_pos.le
  have hcovnn : 0 ≤ ZLattice.covolume (Submodule.span ℤ (Set.range (bE.map e))) :=
    (ZLattice.covolume_pos _ MeasureTheory.volume).le
  rw [← Real.sqrt_sq hcovnn, hsq2, Real.sqrt_sq hnn]

open scoped Classical in
private theorem bp200_exists_lattice_basis (V : Submodule K (ι → K)) :
    ∃ b : Basis (Fin (finrank ℚ K) × Fin (finrank K V)) ℝ ↥V.mixedSpan,
      V.mixedLattice = Submodule.span ℤ (Set.range b) ∧
      ZLattice.covolume (Submodule.span ℤ (Set.range b))
        = ((2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K
            * √|NumberField.discr K|) ^ finrank K V * V.arakelovMulHeight := by
  obtain ⟨y, 𝔞, hy, h𝔞, hyM, hchar⟩ := V.exists_pseudoBasis_integerPoints
  have hle : Submodule.span K (Set.range y) ≤ V :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact (hyM i).1)
  have hrk : finrank K ↥(Submodule.span K (Set.range y)) = finrank K V := by
    rw [finrank_span_eq_card hy, Fintype.card_fin]
  exact bp200_covolume_of_data y 𝔞 hy h𝔞 hchar hyM (Submodule.eq_of_le_of_finrank_eq hle hrk)

section Finiteness

omit [Fintype ι]

variable [Finite ι]

open scoped Classical in
theorem Submodule.mixedLattice_eq_span (V : Submodule K (ι → K)) :
    ∃ b : Basis (Fin (finrank ℚ K) × Fin (finrank K V)) ℝ ↥V.mixedSpan,
      V.mixedLattice = Submodule.span ℤ (Set.range b) := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨b, hL, -⟩ := bp200_exists_lattice_basis V
  exact ⟨b, hL⟩

open scoped Classical in
instance instDiscreteTopologyMixedLattice (V : Submodule K (ι → K)) :
    DiscreteTopology V.mixedLattice := by
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨b, hL⟩ := V.mixedLattice_eq_span
  rw [hL]
  infer_instance

open scoped Classical in
instance instIsZLatticeMixedLattice (V : Submodule K (ι → K)) :
    IsZLattice ℝ V.mixedLattice := by
  constructor
  let _ : Fintype ι := Fintype.ofFinite ι
  obtain ⟨b, hL⟩ := V.mixedLattice_eq_span
  rw [hL]
  exact ZSpan.span_top b

open scoped Classical in
 
theorem Submodule.finrank_mixedSpan (V : Submodule K (ι → K)) :
    finrank ℝ ↥V.mixedSpan = finrank ℚ K * finrank K V := by
  obtain ⟨b, -⟩ := V.mixedLattice_eq_span
  simpa using finrank_eq_card_basis b

end Finiteness

open scoped Classical in










 
theorem Submodule.covolume_mixedLattice (V : Submodule K (ι → K)) :
    ZLattice.covolume V.mixedLattice
      = ((2 : ℝ)⁻¹ ^ NumberField.InfinitePlace.nrComplexPlaces K
          * √|NumberField.discr K|) ^ finrank K V * V.arakelovMulHeight := by
  obtain ⟨b, hL, hcov⟩ := bp200_exists_lattice_basis V
  rw [hL, hcov]

end Assembly







 

namespace NumberField.mixedEmbedding

open Module NumberField NumberField.InfinitePlace

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Finite ι]

open scoped Classical in


 
theorem finprod_finitePlace_le_one {x : ι → K} (hx : x ≠ 0)
    (hint : ∀ l, ∃ z : 𝓞 K, (z : K) = x l) :
    (∏ᶠ v : FinitePlace K, ⨆ i, v (x i)) ≤ 1 := by
  choose z hz using hint
  have hzne : ∃ i, z i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hx (baysFunext fun i ↦ by rw [← hz i, hcon i]; simp)
  have heq : (∏ᶠ v : FinitePlace K, ⨆ i, v (x i))
      = ∏ᶠ v : FinitePlace K, ⨆ i, v ((z i : K)) :=
    finprod_congr fun v ↦ iSup_congr fun i ↦ by rw [hz i]
  rw [heq, NumberField.FinitePlace.finprod_iSup_eq_inv_absNorm hzne]
  have hI : Ideal.span (Set.range z) ≠ (⊥ : Ideal (𝓞 K)) := by
    obtain ⟨i, hi⟩ := hzne
    exact fun h ↦ hi ((Ideal.span_eq_bot.1 h) (z i) ⟨i, rfl⟩)
  have h1 : (1 : ℝ) ≤ (Ideal.absNorm (Ideal.span (Set.range z)) : ℝ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (fun h ↦ hI (Ideal.absNorm_eq_zero_iff.1 h))
  rw [inv_le_one_iff₀]
  exact Or.inr h1

omit [Finite ι] in
open scoped Classical in

 
theorem mem_mixedLattice_iff (V : Submodule K (ι → K)) {y : ↥V.mixedSpan} :
    y ∈ V.mixedLattice ↔ ∃ z ∈ V.integerPoints, mixedPiEmb K ι z = (y : mixedPi K ι) := by
  rw [Submodule.mixedLattice, Submodule.mem_comap, Submodule.mem_map]
  simp

end NumberField.mixedEmbedding


end

end
end BaysSec_200

section BaysSec_201




 
































































 

 public section

noncomputable section

open Finset Module exteriorPower Matrix

namespace Submodule

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

 
theorem exists_linearIndependent_fin {s : Set V} {n : ℕ} (hs : finrank K (span K s) = n) :
    ∃ y : Fin n → V, (∀ j, y j ∈ s) ∧ LinearIndependent K y ∧
      span K (Set.range y) = span K s := by
  classical
  obtain ⟨b, hbsub, hbspan, hbli⟩ := exists_linearIndependent K s
  have hrange : Set.range ((↑) : b → V) = b := Subtype.range_coe
  have hfin : Fintype b := by
    have : FiniteDimensional K (span K (Set.range ((↑) : b → V))) := inferInstance
    exact (hbli.setFinite).fintype
  have hcard : Fintype.card b = n := by
    have hbas : Basis b K (span K (Set.range ((↑) : b → V))) := Basis.span hbli
    have hfr := finrank_eq_card_basis hbas
    rw [hrange] at hfr
    rw [← hs, ← hbspan, hfr]
  obtain ⟨e⟩ := Fintype.truncEquivFinOfCardEq hcard
  have hr : Set.range (fun j ↦ ((e.symm j : b) : V)) = b := by
    rw [show (fun j ↦ ((e.symm j : b) : V)) = Subtype.val ∘ e.symm from rfl,
      Set.range_comp, e.symm.range_eq_univ, Set.image_univ, hrange]
  exact ⟨fun j ↦ ((e.symm j : b) : V), fun j ↦ hbsub (e.symm j).2,
    hbli.comp _ e.symm.injective, by rw [hr]; exact hbspan⟩

end Submodule

namespace Set.powersetCard

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}

 
def omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) : Set.powersetCard ι n :=
  (Set.powersetCard.compl hlk).symm (Set.powersetCard.ofSingleton k)

theorem compl_omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) :
    Set.powersetCard.compl hlk (omitOne hlk k) = Set.powersetCard.ofSingleton k :=
  Equiv.apply_symm_apply _ _

@[simp]
theorem coe_omitOne (hlk : 1 + n = Fintype.card ι) (k : ι) :
    ((omitOne hlk k : Set.powersetCard ι n) : Finset ι) = ({k}ᶜ : Finset ι) := rfl

end Set.powersetCard

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}



 
theorem plucker_pi_apply (l : ι → Dual K (ι → K)) (y : Fin n → ι → K)
    (s : Set.powersetCard ι n) :
    plucker n (fun j i ↦ l i (y j)) s = wedgeForms l n s (plucker n y) := by
  rw [plucker_apply, wedgeForms_plucker, ← Matrix.det_transpose]
  rfl


 
def wedgeFormCoeff (l : ι → Dual K (ι → K)) (n : ℕ) (s : Set.powersetCard ι n) :
    Set.powersetCard ι n → K :=
  plucker n fun a j ↦ l (Set.powersetCard.ofFinEmbEquiv.symm s a) (Pi.basisFun K ι j)

 
theorem wedgeForms_eq_sum (l : ι → Dual K (ι → K)) (n : ℕ) (s : Set.powersetCard ι n)
    (z : Set.powersetCard ι n → K) :
    wedgeForms l n s z = ∑ t, wedgeFormCoeff l n s t * z t :=
  wedgeForm_apply n _ z

 
theorem wedgeCoeff_ne_zero {l : ι → Dual K (ι → K)} (hl : LinearIndependent K l)
    (s : Set.powersetCard ι n) : wedgeFormCoeff l n s ≠ 0 := by
  intro h
  refine (linearIndependent_wedgeForms hl n).ne_zero s (LinearMap.ext fun z ↦ ?_)
  rw [wedgeForms_eq_sum]
  simp [show ∀ t, wedgeFormCoeff l n s t = 0 from fun t ↦ congrFun h t]


 
theorem apply_plucker_pi_le (v : AbsoluteValue K ℝ) (l : ι → Dual K (ι → K))
    (y : Fin n → ι → K) {b : ι → ℝ} (hb : ∀ i j, v (l i (y j)) ≤ b i)
    (s : Set.powersetCard ι n) :
    v (plucker n (fun j i ↦ l i (y j)) s)
      ≤ n.factorial * ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le v _ fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod₀ (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _


 
theorem apply_plucker_le (v : AbsoluteValue K ℝ) (y : Fin n → ι → K) {b : ι → ℝ}
    (hb : ∀ i j, v (y j i) ≤ b i) (s : Set.powersetCard ι n) :
    v (plucker n y s) ≤ n.factorial * ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le v _ fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod₀ (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _

 
theorem apply_plucker_pi_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (l : ι → Dual K (ι → K)) (y : Fin n → ι → K) {b : ι → ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hb : ∀ i j, v (l i (y j)) ≤ b i) (s : Set.powersetCard ι n) :
    v (plucker n (fun j i ↦ l i (y j)) s) ≤ ∏ i ∈ (s : Finset ι), b i := by
  rw [plucker_apply]
  refine AbsoluteValue.apply_det_le_of_isNonarchimedean hv _
    (Finset.prod_nonneg fun i _ ↦ hb0 i) fun σ ↦ ?_
  rw [← Set.powersetCard.prod_comp_ofFinEmbEquiv_symm s b]
  exact Finset.prod_le_prod₀ (fun a _ ↦ v.nonneg _) fun a _ ↦ hb _ _

end exteriorPower

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι] {n : ℕ}

theorem exists_normal {V : Submodule K (ι → K)} {y : Fin n → ι → K}
    (hy : LinearIndependent K y) (hVy : span K (Set.range y) = V)
    (hlk : 1 + n = Fintype.card ι) :
    ∃ ζ : ι → K, ζ ≠ 0 ∧ (∀ x, x ∈ V ↔ ζ ⬝ᵥ x = 0) ∧
      ∀ k : ι, (plucker n y (Set.powersetCard.omitOne hlk k) = 0 ↔ ζ k = 0) := by
  have hV : finrank K V = n := by
    rw [← hVy]
    exact (finrank_span_eq_card hy).trans (Fintype.card_fin n)
  obtain ⟨v, w, c, hc, hv, hw, hspanv, hspanw, hpl⟩ :=
    exists_plucker_eq_plucker_compl V hV hlk
  refine ⟨w 0, hw.ne_zero 0, ?_, ?_⟩
  · 
    have hmem : ∀ x ∈ V, w 0 ⬝ᵥ x = 0 := by
      intro x hx
      have hz : w 0 ∈ V.dualAnnihilator.comap (Module.piEquiv ι K K).toLinearMap := by
        rw [← hspanw]; exact subset_span ⟨0, rfl⟩
      rw [mem_comap_piEquiv_dualAnnihilator] at hz
      rw [dotProduct_comm]
      exact hz x hx
    have hf0 : Module.piEquiv ι K K (w 0) ≠ 0 := by
      simpa using (Module.piEquiv ι K K).map_eq_zero_iff.not.mpr (hw.ne_zero 0)
    have hle : V ≤ LinearMap.ker (Module.piEquiv ι K K (w 0)) := by
      intro x hx
      simp only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
      have := hmem x hx
      rw [dotProduct_comm] at this
      simpa [dotProduct] using this
    have hlt : finrank K (LinearMap.ker (Module.piEquiv ι K K (w 0))) < Fintype.card ι := by
      have := Submodule.finrank_lt (K := K) (V := ι → K)
        (s := LinearMap.ker (Module.piEquiv ι K K (w 0))) (by rwa [Ne, LinearMap.ker_eq_top])
      rwa [finrank_fintype_fun_eq_card] at this
    have heq : V = LinearMap.ker (Module.piEquiv ι K K (w 0)) :=
      Submodule.eq_of_le_of_finrank_le hle (by rw [hV]; omega)
    intro x
    rw [heq]
    simp only [LinearMap.mem_ker, Module.piEquiv_apply_apply, smul_eq_mul]
    rw [dotProduct_comm]
    simp [dotProduct]
  · intro k
    have h1 : finrank K (span K (Set.range y)) = n := by rw [hVy]; exact hV
    have h2 : finrank K (span K (Set.range v)) = n := by rw [hspanv]; exact hV
    have hpt : Projectivization.mk K (plucker n y) (plucker_ne_zero hy)
        = Projectivization.mk K (plucker n v) (plucker_ne_zero hv) := by
      rw [← pluckerPoint_span_range hy h1, ← pluckerPoint_span_range hv h2]
      exact pluckerPoint_congr (hVy.trans hspanv.symm) h1 h2
    obtain ⟨lam, hlam⟩ := (Projectivization.mk_eq_mk_iff' K _ _ _ _).1 hpt
    have hlam0 : lam ≠ 0 := by
      rintro rfl
      exact plucker_ne_zero hy (by simpa using hlam.symm)
    have hw' : w = ![w 0] := by
      funext i
      fin_cases i
      rfl
    have hpw : plucker 1 w (Set.powersetCard.ofSingleton k) = w 0 k := by
      rw [hw']
      exact plucker_one_ofSingleton (w 0) k
    have hvk := hpl (Set.powersetCard.omitOne hlk k)
    rw [Set.powersetCard.compl_omitOne, hpw] at hvk
    have hyk : plucker n y (Set.powersetCard.omitOne hlk k)
        = lam * plucker n v (Set.powersetCard.omitOne hlk k) := by
      rw [← hlam]
      rfl
    rw [hyk]
    rcases hvk with h | h <;> rw [h] <;>
      simp [hlam0, hc]

end Submodule
end
end
end BaysSec_201

section BaysSec_202




 







































 

 public section

open Finset Module

namespace Submodule

variable {K : Type*} [Field K] {ι : Type*} {N : ℕ}

 
theorem image_setOf_lt_eq_range {α : Type*} (x : Fin N → α) {k : ℕ} (hk : k ≤ N) :
    x '' {j : Fin N | (j : ℕ) < k} = Set.range fun i : Fin k ↦ x (Fin.castLE hk i) := by
  ext u
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj⟩, by simp⟩
  · rintro ⟨i, rfl⟩
    exact ⟨Fin.castLE hk i, by simp, rfl⟩

 
theorem finrank_span_image_setOf_lt_le (x : Fin N → ι → K) {k : ℕ} (hk : k ≤ N) :
    finrank K (span K (x '' {j : Fin N | (j : ℕ) < k})) ≤ k := by
  rw [image_setOf_lt_eq_range x hk]
  simpa [Set.finrank] using finrank_range_le_card (R := K) fun i : Fin k ↦ x (Fin.castLE hk i)

 
theorem span_image_setOf_lt_ne_top [Fintype ι] (x : Fin (Fintype.card ι) → ι → K) {k : ℕ}
    (hk : k < Fintype.card ι) : span K (x '' {j | (j : ℕ) < k}) ≠ ⊤ := by
  intro htop
  have h := finrank_span_image_setOf_lt_le x hk.le
  rw [htop, finrank_top, finrank_fintype_fun_eq_card] at h
  omega

 
theorem span_image_add_sum_smul_eq (x : Fin N → ι → K) (ξ : Fin N → Fin N → K) (k : ℕ) :
    span K ((fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l) '' {j | (j : ℕ) < k})
      = span K (x '' {j | (j : ℕ) < k}) := by
  set y := fun j ↦ x j + ∑ l ∈ Finset.Iio j, ξ j l • x l with hy
  refine le_antisymm (span_le.2 ?_) (span_le.2 ?_)
  · rintro _ ⟨j, hj, rfl⟩
    refine add_mem (subset_span ⟨j, hj, rfl⟩) (sum_mem fun l hl ↦ ?_)
    rw [Finset.mem_Iio] at hl
    have hlk : (l : ℕ) < k := lt_trans (Fin.lt_def.1 hl) hj
    exact smul_mem _ _ (subset_span ⟨l, hlk, rfl⟩)
  · have key : ∀ m : ℕ, ∀ j : Fin N, (j : ℕ) < m → (j : ℕ) < k →
        x j ∈ span K (y '' {j | (j : ℕ) < k}) := by
      intro m
      induction m with
      | zero => intro j hj; omega
      | succ m ih =>
        intro j hjm hjk
        have hxj : x j = y j - ∑ l ∈ Finset.Iio j, ξ j l • x l := by simp [hy]
        rw [hxj]
        refine sub_mem (subset_span ⟨j, hjk, rfl⟩) (sum_mem fun l hl ↦ ?_)
        rw [Finset.mem_Iio] at hl
        have hlj : (l : ℕ) < (j : ℕ) := Fin.lt_def.1 hl
        exact smul_mem _ _ (ih l (by omega) (by omega))
    rintro _ ⟨j, hj, rfl⟩
    exact key (j + 1) j (by omega) hj

end Submodule

namespace exteriorPower

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]



 
noncomputable def recoverSpan (p : ℕ) (U : Submodule K (Set.powersetCard ι p → K)) :
    Submodule K (ι → K) :=
  Submodule.span K {u : ι → K | ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u → plucker p ω ∈ U}


 
theorem recoverSpan_wedgeSpan {x : Fin (Fintype.card ι) → ι → K} (hx : LinearIndependent K x)
    {k p : ℕ} (h : k + p = Fintype.card ι) :
    recoverSpan p (wedgeSpan k p x) = Submodule.span K (x '' {j | (j : ℕ) < k}) := by
  have hset : {u : ι → K | ∀ (ω : Fin p → ι → K) (b : Fin p), ω b = u →
        plucker p ω ∈ wedgeSpan k p x}
      = (Submodule.span K (x '' {j | (j : ℕ) < k}) : Set (ι → K)) :=
    Set.ext fun u ↦ (mem_span_iff_forall_plucker_mem_wedgeSpan hx h u).symm
  rw [recoverSpan, hset, Submodule.span_eq]

end exteriorPower
end
end BaysSec_202
