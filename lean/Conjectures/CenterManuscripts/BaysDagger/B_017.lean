import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_013
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_003
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_011

section BaysSec_155




 
























































 

public section

open Module

namespace Submodule


 
private lemma bp155_bddAbove_log_preimage (c : ℝ) : BddAbove (Real.log ⁻¹' {x : ℝ | x ≤ c}) :=
  bddAbove_def.mpr ⟨Real.exp c, fun _ ↦ Real.le_exp_of_log_le⟩

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [LinearOrder ι]



 

section Relative

variable [Height.AdmissibleAbsValues K] [Northcott (Height.mulHeight₁ (K := K))]






 
theorem finite_setOf_finrank_eq_and_mulHeight_le (k : ℕ) (B : ℝ) :
    {V : Submodule K (ι → K) | finrank K V = k ∧ V.mulHeight ≤ B}.Finite := by
  have hfin : ((fun V : {V : Submodule K (ι → K) // finrank K V = k} ↦ V.1.pluckerPoint V.2) ⁻¹'
      {x : Projectivization K (Set.powersetCard ι k → K) |
        Projectivization.mulHeight x ≤ B}).Finite :=
    (Projectivization.finite_setOfPred_mulHeight_le B).preimage (pluckerPoint_injective k).injOn
  refine (hfin.image Subtype.val).subset ?_
  rintro V ⟨hV, hB⟩
  refine ⟨⟨V, hV⟩, ?_, rfl⟩
  have : Projectivization.mulHeight (V.pluckerPoint hV) ≤ B := by
    rwa [← mulHeight_eq_mulHeight_pluckerPoint hV]
  exact this



 
theorem finite_setOf_mulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.mulHeight ≤ B}.Finite := by
  refine ((Set.finite_Iic (Fintype.card ι)).biUnion
    fun k _ ↦ finite_setOf_finrank_eq_and_mulHeight_le k B).subset fun V hV ↦ ?_
  have hle : finrank K V ≤ Fintype.card ι := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le V
  exact Set.mem_biUnion (Set.mem_Iic.2 hle) ⟨rfl, hV⟩

 
instance instNorthcottMulHeight : Northcott (mulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_mulHeight_le

 
instance instNorthcottLogHeight : Northcott (logHeight (K := K) (ι := ι)) := by
  rw [show logHeight (K := K) (ι := ι) = Real.log ∘ mulHeight from
    funext logHeight_eq_log_mulHeight]
  exact Northcott.comp_of_bddAbove _ _ bp155_bddAbove_log_preimage

 
theorem finite_setOf_logHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.logHeight ≤ B}.Finite :=
  Northcott.finite_le B

end Relative







 

section Arakelov

variable [NumberField K]

 
theorem finite_setOf_arakelovMulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.arakelovMulHeight ≤ B}.Finite :=
  (finite_setOf_mulHeight_le B).subset fun V hV ↦ (mulHeight_le_arakelovMulHeight V).trans hV

 
instance instNorthcottArakelovMulHeight : Northcott (arakelovMulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_arakelovMulHeight_le

 
instance instNorthcottArakelovLogHeight : Northcott (arakelovLogHeight (K := K) (ι := ι)) := by
  rw [show arakelovLogHeight (K := K) (ι := ι) = Real.log ∘ arakelovMulHeight from
    funext arakelovLogHeight_eq_log_arakelovMulHeight]
  exact Northcott.comp_of_bddAbove _ _ bp155_bddAbove_log_preimage

 
theorem finite_setOf_arakelovLogHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.arakelovLogHeight ≤ B}.Finite :=
  Northcott.finite_le B

end Arakelov






 

section Absolute

variable [NumberField K]

 
theorem finite_setOf_absMulHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.absMulHeight ≤ B}.Finite := by
  refine (finite_setOf_mulHeight_le (B ^ (finrank ℚ K : ℝ))).subset fun V hV ↦ ?_
  simp only [Set.mem_ofPred_eq, absMulHeight_eq] at hV ⊢
  have hd : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have hH : (0 : ℝ) < V.mulHeight := mulHeight_pos V
  have key := Real.rpow_le_rpow (Real.rpow_nonneg hH.le _) hV hd.le
  rwa [← Real.rpow_mul hH.le, inv_mul_cancel₀ hd.ne', Real.rpow_one] at key

 
instance instNorthcottAbsMulHeight : Northcott (absMulHeight (K := K) (ι := ι)) where
  finite_le := finite_setOf_absMulHeight_le

 
instance instNorthcottAbsLogHeight : Northcott (absLogHeight (K := K) (ι := ι)) := by
  rw [show absLogHeight (K := K) (ι := ι) = Real.log ∘ absMulHeight from
    funext absLogHeight_eq_log_absMulHeight]
  exact Northcott.comp_of_bddAbove _ _ bp155_bddAbove_log_preimage

 
theorem finite_setOf_absLogHeight_le (B : ℝ) :
    {V : Submodule K (ι → K) | V.absLogHeight ≤ B}.Finite :=
  Northcott.finite_le B

end Absolute

end Submodule







 

section Examples

open Submodule

 
private lemma bp155_span_pair_injective {m n : ℕ}
    (h : span ℚ {![(1 : ℚ), (m : ℚ)]} = span ℚ {![(1 : ℚ), (n : ℚ)]}) : m = n := by
  have hm : ![(1 : ℚ), (m : ℚ)] ∈ span ℚ {![(1 : ℚ), (n : ℚ)]} := by
    rw [← h]
    exact mem_span_singleton_self _
  rw [mem_span_singleton] at hm
  obtain ⟨c, hc⟩ := hm
  have h0 : c = 1 := by simpa using congrFun hc 0
  have h1 : (n : ℚ) = m := by simpa [h0] using congrFun hc 1
  exact_mod_cast h1.symm


 
example : {V : Submodule ℚ (Fin 2 → ℚ) | finrank ℚ V = 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ span ℚ {![(1 : ℚ), (n : ℚ)]}) (fun m n h ↦ bp155_span_pair_injective h) fun n ↦ ?_
  exact finrank_span_singleton fun h ↦ by simpa using congrFun h 0


 
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (s : Set (Submodule K (ι → K))) (hs : s.Nonempty) :
    ∃ V ∈ s, ∀ W ∈ s, V.mulHeight ≤ W.mulHeight :=
  Northcott.exists_min_image _ s hs


 
example {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]
    (k : ℕ) (B : ℝ) :
    {V : Submodule K (ι → K) | finrank K V = k ∧ V.mulHeight ≤ B}.Finite ∧
      {V : Submodule K (ι → K) | V.mulHeight ≤ B}.Finite ∧
        {V : Submodule K (ι → K) | V.arakelovMulHeight ≤ B}.Finite ∧
          {V : Submodule K (ι → K) | V.absMulHeight ≤ B}.Finite :=
  ⟨finite_setOf_finrank_eq_and_mulHeight_le k B, finite_setOf_mulHeight_le B,
    finite_setOf_arakelovMulHeight_le B, finite_setOf_absMulHeight_le B⟩

end Examples

end
end BaysSec_155

section BaysSec_156




 


































































 

public section

namespace Matrix

open Module Submodule exteriorPower



 

section Minors

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}




 
theorem plucker_row_eq_det_submatrix (A : Matrix (Fin m) ι R) (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [plucker_apply, Set.powersetCard.ofFinEmbEquiv_symm_apply]
  rfl


 
theorem plucker_row_eq_det_submatrix_orderIso (A : Matrix (Fin m) ι R)
    (s : Set.powersetCard ι m) :
    plucker m A.row s =
      (A.submatrix id fun j ↦
        (((s : Finset ι).orderIsoOfFin (Set.powersetCard.card_eq s) j : ι))).det := by
  rw [plucker_row_eq_det_submatrix]
  simp only [Finset.coe_orderIsoOfFin_apply]

end Minors



 

section RowOps

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}

 
theorem row_mul_eq_comp (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    (U * A).row = ⇑A.vecMulLinear ∘ U.row :=
  rfl

 
theorem row_one_eq_basisFun :
    (1 : Matrix (Fin m) (Fin m) R).row = ⇑(Pi.basisFun R (Fin m)) := by
  funext i j
  simp [Matrix.one_apply, Pi.single_apply, eq_comm]



 
theorem ιMulti_row_eq_det_smul (U : Matrix (Fin m) (Fin m) R) :
    ιMulti R m U.row = U.det • ιMulti R m (1 : Matrix (Fin m) (Fin m) R).row := by
  refine (plucker_eq_smul_iff ..).1 ?_
  funext s
  rw [plucker_fin_eq_det, Pi.smul_apply, plucker_fin_eq_det, smul_eq_mul,
    show of U.row = U from rfl, show of (1 : Matrix (Fin m) (Fin m) R).row = 1 from rfl,
    det_one, mul_one]

 
theorem ιMulti_row_mul (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    ιMulti R m (U * A).row = U.det • ιMulti R m A.row := by
  rw [row_mul_eq_comp U, ← map_apply_ιMulti, ιMulti_row_eq_det_smul U, map_smul,
    map_apply_ιMulti, ← row_mul_eq_comp 1, Matrix.one_mul]

end RowOps

section Plucker

variable {R : Type*} [CommRing R] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}


 
theorem plucker_row_mul (U : Matrix (Fin m) (Fin m) R) (A : Matrix (Fin m) ι R) :
    plucker m (U * A).row = U.det • plucker m A.row :=
  (plucker_eq_smul_iff ..).2 (ιMulti_row_mul U A)

end Plucker



 

section Span

variable {R : Type*} [CommRing R] {ι : Type*} {m : ℕ}
variable {n : Type*} [Fintype n] [DecidableEq n]

omit [DecidableEq n] in
 
theorem span_range_row_mul_le (U : Matrix n n R) (A : Matrix n ι R) :
    span R (Set.range (U * A).row) ≤ span R (Set.range A.row) := by
  rw [← range_vecMulLinear A, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact ⟨U.row i, rfl⟩




 
theorem span_range_row_mul {U : Matrix n n R} (hU : IsUnit U.det)
    (A : Matrix n ι R) :
    span R (Set.range (U * A).row) = span R (Set.range A.row) := by
  refine le_antisymm (span_range_row_mul_le U A) ?_
  calc span R (Set.range A.row)
      = span R (Set.range (U⁻¹ * (U * A)).row) := by
        rw [← Matrix.mul_assoc, nonsing_inv_mul U hU, Matrix.one_mul]
    _ ≤ span R (Set.range (U * A).row) := span_range_row_mul_le _ _

@[simp]
theorem span_range_row_one : span R (Set.range (1 : Matrix (Fin m) (Fin m) R).row) = ⊤ := by
  rw [row_one_eq_basisFun]
  exact (Pi.basisFun R (Fin m)).span_eq

 
theorem span_range_row_eq_top_of_isUnit {U : Matrix (Fin m) (Fin m) R} (hU : IsUnit U.det) :
    span R (Set.range U.row) = ⊤ := by
  have h := span_range_row_mul hU (1 : Matrix (Fin m) (Fin m) R)
  rwa [Matrix.mul_one, span_range_row_one] at h

end Span



 

section Rank

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] {m : ℕ}

 
theorem linearIndependent_row_iff_rank_eq (A : Matrix (Fin m) ι K) :
    LinearIndependent K A.row ↔ A.rank = m := by
  rw [rank_eq_finrank_span_row, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin,
    Set.finrank]
  exact eq_comm




 
theorem exists_submatrix_row_linearIndependent (A : Matrix (Fin m) ι K) :
    ∃ (R : ℕ) (f : Fin R → Fin m), A.rank = R ∧
      LinearIndependent K (A.submatrix f id).row ∧
      span K (Set.range (A.submatrix f id).row) = span K (Set.range A.row) := by
  classical
  obtain ⟨b, -, -, hsp, hind⟩ :=
    exists_linearIndepOn_extension (K := K) (v := A.row) (linearIndepOn_empty K A.row)
      (Set.empty_subset (Set.univ : Set (Fin m)))
  set s : Finset (Fin m) := b.toFinset with hs
  set R : ℕ := s.card with hR
  set E : Fin R ≃ ↥b :=
    (s.orderIsoOfFin hR.symm).toEquiv.trans (Equiv.subtypeEquivRight fun x ↦ Set.mem_toFinset)
    with hE
  have hindB : LinearIndependent K (A.submatrix (fun i ↦ (E i : Fin m)) id).row :=
    hind.comp E E.injective
  have hrange : Set.range (fun i : Fin R ↦ ((E i : Fin m))) = b := by
    rw [show (fun i : Fin R ↦ ((E i : Fin m))) = Subtype.val ∘ E from rfl,
      Set.range_comp, E.range_eq_univ, Set.image_univ, Subtype.range_coe]
  have himg : Set.range (A.submatrix (fun i ↦ (E i : Fin m)) id).row = A.row '' b := by
    rw [show (A.submatrix (fun i ↦ (E i : Fin m)) id).row
        = A.row ∘ (fun i : Fin R ↦ ((E i : Fin m))) from rfl, Set.range_comp, hrange]
  have hspanB : span K (Set.range (A.submatrix (fun i ↦ (E i : Fin m)) id).row)
      = span K (Set.range A.row) := by
    rw [himg]
    refine le_antisymm (span_mono ?_) (span_le.2 ?_)
    · rintro _ ⟨x, -, rfl⟩
      exact ⟨x, rfl⟩
    · rw [← Set.image_univ]
      exact hsp
  refine ⟨R, fun i ↦ (E i : Fin m), ?_, hindB, hspanB⟩
  rw [rank_eq_finrank_span_row, ← hspanB, finrank_span_eq_card hindB, Fintype.card_fin]



 
theorem linearIndependent_row_iff_plucker_row_ne_zero [LinearOrder ι] (A : Matrix (Fin m) ι K) :
    LinearIndependent K A.row ↔ plucker m A.row ≠ 0 := by
  rw [ne_eq, plucker_eq_zero_iff, not_not]

end Rank



 

section Height

variable {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {m : ℕ} {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}



 
theorem mulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).mulHeight =
      Height.mulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.mulHeight_span_range hA]
  exact congrArg _ (baysFunext (plucker_row_eq_det_submatrix A))

 
theorem logHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).logHeight =
      Height.logHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.logHeight_span_range hA]
  exact congrArg _ (baysFunext (plucker_row_eq_det_submatrix A))


 
theorem mulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).mulHeight = (span K (Set.range A.row)).mulHeight :=
  congrArg _ (span_range_row_mul hU A)

 
theorem logHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).logHeight = (span K (Set.range A.row)).logHeight :=
  congrArg _ (span_range_row_mul hU A)


 
theorem mulHeight_plucker_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    Height.mulHeight (plucker m (U * A).row) = Height.mulHeight (plucker m A.row) := by
  rw [plucker_row_mul, Height.mulHeight_smul_eq_mulHeight _ hU.ne_zero]

 
theorem logHeight_plucker_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    Height.logHeight (plucker m (U * A).row) = Height.logHeight (plucker m A.row) :=
  congrArg Real.log (mulHeight_plucker_row_mul hU A)

end Height

section ArakelovHeight

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι] {m : ℕ}
  {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}



 
theorem arakelovMulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).arakelovMulHeight =
      NumberField.arakelovMulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.arakelovMulHeight_span_range hA]
  exact congrArg _ (baysFunext (plucker_row_eq_det_submatrix A))

 
theorem arakelovLogHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).arakelovLogHeight =
      NumberField.arakelovLogHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.arakelovLogHeight_span_range hA]
  exact congrArg _ (baysFunext (plucker_row_eq_det_submatrix A))

theorem arakelovMulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).arakelovMulHeight =
      (span K (Set.range A.row)).arakelovMulHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem arakelovLogHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).arakelovLogHeight =
      (span K (Set.range A.row)).arakelovLogHeight :=
  congrArg _ (span_range_row_mul hU A)

end ArakelovHeight

section AbsoluteHeight

variable {K : Type*} [Field K] [CharZero K] [Algebra.IsAlgebraic ℚ K] {ι : Type*} [Fintype ι]
  [LinearOrder ι] {m : ℕ} {A : Matrix (Fin m) ι K} {U : Matrix (Fin m) (Fin m) K}


 
theorem absMulHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).absMulHeight =
      NumberField.absMulHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.absMulHeight_span_range hA]
  exact congrArg _ (baysFunext (plucker_row_eq_det_submatrix A))

 
theorem absLogHeight_span_range_row (hA : LinearIndependent K A.row) :
    (span K (Set.range A.row)).absLogHeight =
      NumberField.absLogHeight fun s : Set.powersetCard ι m ↦
        (A.submatrix id ((s : Finset ι).orderEmbOfFin (Set.powersetCard.card_eq s))).det := by
  rw [Submodule.absLogHeight_span_range hA]
  exact congrArg _ (baysFunext (plucker_row_eq_det_submatrix A))

theorem absMulHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).absMulHeight = (span K (Set.range A.row)).absMulHeight :=
  congrArg _ (span_range_row_mul hU A)

theorem absLogHeight_span_range_row_mul (hU : IsUnit U.det) (A : Matrix (Fin m) ι K) :
    (span K (Set.range (U * A).row)).absLogHeight = (span K (Set.range A.row)).absLogHeight :=
  congrArg _ (span_range_row_mul hU A)

end AbsoluteHeight

end Matrix



 

section Examples

open Matrix Submodule exteriorPower




 
example :
    plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{0, 1}, Set.powersetCard.mem_iff.2 (by decide)⟩ = 1 ∧
      plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{0, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩ = 3 ∧
      plucker 2 (Matrix.of ![![1, 0, 2], ![0, 1, 3]] : Matrix (Fin 2) (Fin 3) ℚ).row
        ⟨{1, 2}, Set.powersetCard.mem_iff.2 (by decide)⟩ = -2 := by
  have h01 : ⇑(({0, 1} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![0, 1] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  have h02 : ⇑(({0, 2} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![0, 2] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  have h12 : ⇑(({1, 2} : Finset (Fin 3)).orderEmbOfFin (by decide)) = ![1, 2] :=
    (Finset.orderEmbOfFin_unique _ (by decide) (by decide)).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [Matrix.plucker_row_eq_det_submatrix, h01, Matrix.det_fin_two]
    norm_num
  · rw [Matrix.plucker_row_eq_det_submatrix, h02, Matrix.det_fin_two]
    norm_num
  · rw [Matrix.plucker_row_eq_det_submatrix, h12, Matrix.det_fin_two]
    norm_num





 
example : ∃ U A : Matrix (Fin 2) (Fin 2) ℚ, IsUnit U.det ∧
    (span ℚ (Set.range (U * A).row)).mulHeight = (span ℚ (Set.range A.row)).mulHeight ∧
    Matrix.mulHeight (U * A) ≠ Matrix.mulHeight A := by
  obtain ⟨U, hUdef⟩ : ∃ U : Matrix (Fin 2) (Fin 2) ℚ, ∀ i j, U i j = ![![1, 0], ![3, 1]] i j :=
    ⟨Matrix.of ![![1, 0], ![3, 1]], fun _ _ ↦ rfl⟩
  have hU : IsUnit U.det := by
    rw [Matrix.det_fin_two]
    simp only [hUdef]
    norm_num
  have h1 : Matrix.mulHeight (1 : Matrix (Fin 2) (Fin 2) ℚ) = 1 := by
    have hx : Matrix.mulHeight (1 : Matrix (Fin 2) (Fin 2) ℚ)
        = Height.mulHeight (((↑) : ℤ → ℚ) ∘
          fun q : Fin 2 × Fin 2 ↦ (1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) := by
      refine congrArg Height.mulHeight (baysFunext fun q ↦ ?_)
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> simp
    have hs : (⨆ q : Fin 2 × Fin 2, |(1 : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2|) = 1 := by
      refine le_antisymm (ciSup_le fun q ↦ ?_)
        (le_ciSup_of_le (Finite.bddAbove_range _) (0, 0) (by simp))
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> simp
    rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
    norm_num
  have h3 : Matrix.mulHeight U = 3 := by
    have hx : Matrix.mulHeight U = Height.mulHeight (((↑) : ℤ → ℚ) ∘
        fun q : Fin 2 × Fin 2 ↦ (![![1, 0], ![3, 1]] : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2) := by
      refine congrArg Height.mulHeight (baysFunext fun q ↦ ?_)
      obtain ⟨i, j⟩ := q
      rw [hUdef]
      fin_cases i <;> fin_cases j <;> simp
    have hs : (⨆ q : Fin 2 × Fin 2, |(![![1, 0], ![3, 1]] : Matrix (Fin 2) (Fin 2) ℤ) q.1 q.2|)
        = 3 := by
      refine le_antisymm (ciSup_le fun q ↦ ?_)
        (le_ciSup_of_le (Finite.bddAbove_range _) (1, 0) (by norm_num))
      obtain ⟨i, j⟩ := q
      fin_cases i <;> fin_cases j <;> norm_num
    rw [hx, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hs]
    norm_num
  refine ⟨U, 1, hU, Matrix.mulHeight_span_range_row_mul hU 1, ?_⟩
  rw [Matrix.mul_one, h1, h3]
  norm_num



 
example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Fintype ι]
    [LinearOrder ι] {m : ℕ} (A : Matrix (Fin m) ι K) (hA : LinearIndependent K A.row)
    {U : Matrix (Fin m) (Fin m) K} (hU : IsUnit U.det) :
    (span K (Set.range A.row)).mulHeight = Height.mulHeight (plucker m A.row) ∧
      (span K (Set.range (U * A).row)).mulHeight = (span K (Set.range A.row)).mulHeight ∧
      LinearMap.range A.vecMulLinear = span K (Set.range A.row) :=
  ⟨Submodule.mulHeight_span_range hA, Matrix.mulHeight_span_range_row_mul hU A,
    range_vecMulLinear A⟩

end Examples

end
end BaysSec_156

section BaysSec_157




 









































































 

public section

namespace Nat







 

private lemma bp157_centralBinom_sq_mul_le (n : ℕ) : n.centralBinom ^ 2 * (3 * n + 1) ≤ 16 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hkey : (n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2
        = 4 * (2 * n + 1) ^ 2 * n.centralBinom ^ 2 := by
      have h := Nat.succ_mul_centralBinom_succ n
      calc (n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2
          = ((n + 1) * Nat.centralBinom (n + 1)) ^ 2 := by ring
        _ = (2 * (2 * n + 1) * n.centralBinom) ^ 2 := by rw [h]
        _ = 4 * (2 * n + 1) ^ 2 * n.centralBinom ^ 2 := by ring
    have h4 : 4 * (2 * n + 1) ^ 2 * (3 * n + 4) ≤ 16 * ((n + 1) ^ 2 * (3 * n + 1)) := by nlinarith
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < (n + 1) ^ 2 * (3 * n + 1) by positivity)
    calc (n + 1) ^ 2 * (3 * n + 1) * (Nat.centralBinom (n + 1) ^ 2 * (3 * (n + 1) + 1))
        = ((n + 1) ^ 2 * Nat.centralBinom (n + 1) ^ 2) * ((3 * n + 1) * (3 * n + 4)) := by ring
      _ = 4 * (2 * n + 1) ^ 2 * (3 * n + 4) * (n.centralBinom ^ 2 * (3 * n + 1)) := by
          rw [hkey]; ring
      _ ≤ 4 * (2 * n + 1) ^ 2 * (3 * n + 4) * 16 ^ n := Nat.mul_le_mul_left _ ih
      _ ≤ 16 * ((n + 1) ^ 2 * (3 * n + 1)) * 16 ^ n := Nat.mul_le_mul_right _ h4
      _ = (n + 1) ^ 2 * (3 * n + 1) * 16 ^ (n + 1) := by ring

private lemma bp157_two_mul_choose_eq_centralBinom (m : ℕ) :
    2 * (2 * m + 1).choose m = Nat.centralBinom (m + 1) := by
  have hsymm : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
    rw [← Nat.choose_symm (by omega)]
    congr 1
    omega
  rw [Nat.centralBinom, show 2 * (m + 1) = 2 * m + 2 by ring,
    Nat.choose_succ_succ (2 * m + 1) m, hsymm]
  ring



 
theorem choose_middle_sq_mul_le (n : ℕ) : n.choose (n / 2) ^ 2 * (n + 1) ≤ 4 ^ n := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by ring, ← Nat.centralBinom]
    calc Nat.centralBinom m ^ 2 * (2 * m + 1)
        ≤ Nat.centralBinom m ^ 2 * (3 * m + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ m := bp157_centralBinom_sq_mul_le m
      _ = 4 ^ (2 * m) := by rw [pow_mul]; norm_num
  · subst hm
    rw [show (2 * m + 1) / 2 = m by omega]
    refine Nat.le_of_mul_le_mul_left ?_ (show 0 < 4 by norm_num)
    calc 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1))
        = Nat.centralBinom (m + 1) ^ 2 * (2 * m + 2) := by
          rw [← bp157_two_mul_choose_eq_centralBinom m]; ring
      _ ≤ Nat.centralBinom (m + 1) ^ 2 * (3 * (m + 1) + 1) := Nat.mul_le_mul_left _ (by omega)
      _ ≤ 16 ^ (m + 1) := bp157_centralBinom_sq_mul_le (m + 1)
      _ = 4 * 4 ^ (2 * m + 1) := by
          have h16 : (16 : ℕ) ^ (m + 1) = 4 ^ (2 * (m + 1)) := by rw [pow_mul]; norm_num
          rw [h16, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, pow_succ]
          ring



 
theorem choose_middle_mul_sqrt_le_two_pow (n : ℕ) :
    (n.choose (n / 2) : ℝ) * Real.sqrt (n + 1) ≤ 2 ^ n := by
  have hnn : (0 : ℝ) ≤ (n.choose (n / 2) : ℝ) * Real.sqrt (n + 1) := by positivity
  have hsq : ((n.choose (n / 2) : ℝ) * Real.sqrt (n + 1)) ^ 2 ≤ ((2 : ℝ) ^ n) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), ← pow_mul, mul_comm n 2, pow_mul,
      show ((2 : ℝ) ^ 2) = 4 by norm_num]
    exact_mod_cast choose_middle_sq_mul_le n
  have h := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq hnn, Real.sqrt_sq (by positivity)] at h

end Nat

namespace Finsupp

open Finset

variable {K : Type*} [Field K]







 

private lemma bp157_sum_antidiagonal_le {α : Type*} [AddCommMonoid α] [IsCancelAdd α]
    [HasAntidiagonal α] (v : AbsoluteValue K ℝ) (x y : α →₀ K) (m : α) :
    v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ x.support.card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
  classical
  calc v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ ∑ a ∈ antidiagonal m, v (x a.1 * y a.2) := v.sum_le _ _
    _ = ∑ a ∈ (antidiagonal m).filter (fun a ↦ a.1 ∈ x.support), v (x a.1 * y a.2) :=
        (Finset.sum_filter_of_ne fun a _ ha ↦ by
          refine Finsupp.mem_support_iff.mpr fun hc ↦ ha ?_
          rw [hc, zero_mul, map_zero]).symm
    _ ≤ ∑ _a ∈ (antidiagonal m).filter (fun a ↦ a.1 ∈ x.support),
          (⨆ i : α, v (x i)) * ⨆ i : α, v (y i) := by
        refine Finset.sum_le_sum fun a _ ↦ ?_
        rw [map_mul]
        exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) a.1)
          (le_ciSup (bddAbove_range_apply y v) a.2) (v.nonneg _)
          (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    _ ≤ x.support.card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
        gcongr
        · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
            (Real.iSup_nonneg fun _ ↦ v.nonneg _)
        · exact_mod_cast Finset.card_le_card_of_injOn Prod.fst
            (fun a ha ↦ (Finset.mem_filter.mp ha).2)
            (fun a ha b hb hab ↦ Prod.ext hab (by
              have ha' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp ha).1
              have hb' := Finset.HasAntidiagonal.mem_antidiagonal.mp (Finset.mem_filter.mp hb).1
              rw [← hab] at hb'
              exact add_left_cancel (ha'.trans hb'.symm)))

private lemma bp157_sum_antidiagonal_card_le {α : Type*} [AddCommMonoid α] [HasAntidiagonal α]
    (v : AbsoluteValue K ℝ) (x y : α →₀ K) (m : α) :
    v (∑ a ∈ antidiagonal m, x a.1 * y a.2)
      ≤ (antidiagonal m).card * ((⨆ i : α, v (x i)) * ⨆ i : α, v (y i)) := by
  refine (v.sum_le _ _).trans ?_
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun a _ ↦ ?_
  rw [map_mul]
  exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) a.1)
    (le_ciSup (bddAbove_range_apply y v) a.2) (v.nonneg _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)

end Finsupp

namespace Polynomial

open Height AdmissibleAbsValues Finset

section LocalFactor

variable {K : Type*} [Field K]








 


 
theorem iSup_coeff_mul_le_card_support (v : AbsoluteValue K ℝ) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n))
      ≤ (min #p.support #q.support : ℕ)
        * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) := by
  have hnn : (0 : ℝ) ≤ (⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun n ↦ ?_) (by positivity)
  rw [Nat.cast_min, min_mul_of_nonneg _ _ hnn]
  refine le_min ?_ ?_
  · rw [coeff_mul]
    exact Finsupp.bp157_sum_antidiagonal_le v p.coeff q.coeff n
  · rw [mul_comm p q, coeff_mul, mul_comm (⨆ n : ℕ, v (p.coeff n))]
    exact Finsupp.bp157_sum_antidiagonal_le v q.coeff p.coeff n


 
theorem iSup_coeff_mul_le_min_natDegree (v : AbsoluteValue K ℝ) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n))
      ≤ (min p.natDegree q.natDegree + 1 : ℕ)
        * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) := by
  refine (iSup_coeff_mul_le_card_support v p q).trans ?_
  gcongr
  · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  · have hp := p.card_supp_le_succ_natDegree
    have hq := q.card_supp_le_succ_natDegree
    have h : min #p.support #q.support ≤ min p.natDegree q.natDegree + 1 := by omega
    exact_mod_cast h



 
theorem iSup_coeff_mul_le_two_pow (v : AbsoluteValue K ℝ) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n))
      ≤ 2 ^ (p.natDegree + q.natDegree)
        * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) := by
  refine (iSup_coeff_mul_le_min_natDegree v p q).trans ?_
  gcongr
  · exact mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  · have h : min p.natDegree q.natDegree + 1 ≤ 2 ^ (p.natDegree + q.natDegree) :=
      Nat.succ_le_of_lt (lt_of_le_of_lt ((Nat.min_le_left _ _).trans (Nat.le_add_right _ _))
        Nat.lt_two_pow_self)
    exact_mod_cast h

end LocalFactor

section Complex








 


 
theorem supNorm_mul_supNorm_le (p q : ℂ[X]) :
    p.supNorm * q.supNorm
      ≤ (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2)
          * Real.sqrt ((p * q).natDegree + 1)) * (p * q).supNorm := by
  calc p.supNorm * q.supNorm
      ≤ (p.natDegree.choose (p.natDegree / 2) * p.mahlerMeasure)
          * (q.natDegree.choose (q.natDegree / 2) * q.mahlerMeasure) :=
        mul_le_mul p.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure
          q.supNorm_le_choose_natDegree_div_two_mul_mahlerMeasure q.supNorm_nonneg
          (mul_nonneg (by positivity) p.mahlerMeasure_nonneg)
    _ = (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2))
          * (p * q).mahlerMeasure := by rw [mahlerMeasure_mul]; ring
    _ ≤ (p.natDegree.choose (p.natDegree / 2) * q.natDegree.choose (q.natDegree / 2))
          * (Real.sqrt ((p * q).natDegree + 1) * (p * q).supNorm) := by
        gcongr
        exact mahlerMeasure_le_sqrt_natDegree_add_one_mul_supNorm _
    _ = _ := by ring



 
theorem supNorm_mul_supNorm_le_two_pow (p q : ℂ[X]) :
    p.supNorm * q.supNorm ≤ 2 ^ (p.natDegree + q.natDegree) * (p * q).supNorm := by
  refine (supNorm_mul_supNorm_le p q).trans (mul_le_mul_of_nonneg_right ?_ (supNorm_nonneg _))
  have hs : Real.sqrt ((p * q).natDegree + 1)
      ≤ Real.sqrt (p.natDegree + 1) * Real.sqrt (q.natDegree + 1) := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_sqrt ?_
    have hd : ((p * q).natDegree : ℝ) ≤ p.natDegree + q.natDegree := by
      exact_mod_cast natDegree_mul_le (p := p) (q := q)
    nlinarith [Nat.cast_nonneg (α := ℝ) p.natDegree, Nat.cast_nonneg (α := ℝ) q.natDegree]
  calc (p.natDegree.choose (p.natDegree / 2) : ℝ) * q.natDegree.choose (q.natDegree / 2)
        * Real.sqrt ((p * q).natDegree + 1)
      ≤ (p.natDegree.choose (p.natDegree / 2) : ℝ) * q.natDegree.choose (q.natDegree / 2)
        * (Real.sqrt (p.natDegree + 1) * Real.sqrt (q.natDegree + 1)) := by gcongr
    _ = ((p.natDegree.choose (p.natDegree / 2) : ℝ) * Real.sqrt (p.natDegree + 1))
        * ((q.natDegree.choose (q.natDegree / 2) : ℝ) * Real.sqrt (q.natDegree + 1)) := by ring
    _ ≤ 2 ^ p.natDegree * 2 ^ q.natDegree :=
        mul_le_mul (Nat.choose_middle_mul_sqrt_le_two_pow _)
          (Nat.choose_middle_mul_sqrt_le_two_pow _) (by positivity) (by positivity)
    _ = 2 ^ (p.natDegree + q.natDegree) := (pow_add 2 _ _).symm

end Complex

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K]







 


 
theorem mulHeight_mul_le_min_natDegree (p q : K[X]) :
    (p * q).mulHeight
      ≤ ((min p.natDegree q.natDegree + 1 : ℕ) : ℝ) ^ totalWeight K
        * (p.mulHeight * q.mulHeight) :=
  mulHeight_mul_le_of_forall_iSup_le (by exact_mod_cast Nat.le_add_left 1 _)
    fun v _ ↦ iSup_coeff_mul_le_min_natDegree v p q

 
theorem logHeight_mul_le_min_natDegree (p q : K[X]) :
    (p * q).logHeight
      ≤ totalWeight K * Real.log ((min p.natDegree q.natDegree + 1 : ℕ) : ℝ)
        + (p.logHeight + q.logHeight) :=
  logHeight_mul_le_of_forall_iSup_le (by exact_mod_cast Nat.le_add_left 1 _)
    fun v _ ↦ iSup_coeff_mul_le_min_natDegree v p q




 
theorem mulHeight_mul_le (p q : K[X]) :
    (p * q).mulHeight
      ≤ 2 ^ ((p.natDegree + q.natDegree) * totalWeight K) * (p.mulHeight * q.mulHeight) := by
  rw [pow_mul]
  exact mulHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q

 
theorem logHeight_mul_le (p q : K[X]) :
    (p * q).logHeight
      ≤ (p.natDegree + q.natDegree) * totalWeight K * Real.log 2
        + (p.logHeight + q.logHeight) := by
  refine (logHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q).trans_eq ?_
  rw [Real.log_pow]
  push_cast
  ring

end Heights

section NumberField

variable {K : Type*} [Field K] [NumberField K]








 

omit [NumberField K] in


 
theorem iSup_coeff_place_eq_supNorm (φ : K →+* ℂ) (p : K[X]) :
    (⨆ n : ℕ, NumberField.place φ (p.coeff n)) = (p.map φ).supNorm := by
  rw [supNorm_eq_iSup]
  exact iSup_congr fun n ↦ by rw [NumberField.place_apply, coeff_map]








 
theorem mulHeight_mul_mulHeight_le {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.mulHeight * q.mulHeight
      ≤ 2 ^ ((p.natDegree + q.natDegree) * totalWeight K) * (p * q).mulHeight := by
  rw [pow_mul]
  refine mulHeight_mul_mulHeight_le_of_forall_le_iSup hp hq fun v hv ↦ ?_
  obtain ⟨φ, rfl⟩ := NumberField.mem_multisetInfinitePlace.mp hv
  have hdp : (p.map φ).natDegree = p.natDegree := natDegree_map_eq_of_injective φ.injective p
  have hdq : (q.map φ).natDegree = q.natDegree := natDegree_map_eq_of_injective φ.injective q
  rw [iSup_coeff_place_eq_supNorm, iSup_coeff_place_eq_supNorm, iSup_coeff_place_eq_supNorm,
    Polynomial.map_mul]
  have h := supNorm_mul_supNorm_le_two_pow (p.map φ) (q.map φ)
  rwa [hdp, hdq] at h

 
theorem logHeight_add_logHeight_le {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    p.logHeight + q.logHeight
      ≤ (p.natDegree + q.natDegree) * totalWeight K * Real.log 2 + (p * q).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q)]
  have hlog : (p.natDegree + q.natDegree : ℝ) * totalWeight K * Real.log 2
      = Real.log (2 ^ ((p.natDegree + q.natDegree) * totalWeight K)) := by
    rw [Real.log_pow]
    push_cast
    ring
  rw [hlog, ← Real.log_mul (by positivity) (mulHeight_ne_zero (p * q))]
  exact Real.log_le_log (mul_pos (mulHeight_pos p) (mulHeight_pos q))
    (mulHeight_mul_mulHeight_le hp hq)

end NumberField

end Polynomial

namespace MvPolynomial

open Height AdmissibleAbsValues Finset

section LocalFactor

variable {K : Type*} [Field K] {σ : Type*}








 

 
theorem iSup_coeff_mul_le_card_support (v : AbsoluteValue K ℝ) (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ (min #p.support #q.support : ℕ)
        * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)) := by
  classical
  have hnn : (0 : ℝ) ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rw [Nat.cast_min, min_mul_of_nonneg _ _ hnn]
  refine le_min ?_ ?_
  · rw [coeff_mul]
    exact Finsupp.bp157_sum_antidiagonal_le v p.coeff q.coeff m
  · rw [mul_comm p q, coeff_mul, mul_comm (⨆ m : σ →₀ ℕ, v (p.coeff m))]
    exact Finsupp.bp157_sum_antidiagonal_le v q.coeff p.coeff m


 
theorem iSup_coeff_mul_le_two_pow (v : AbsoluteValue K ℝ) (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ 2 ^ (p.totalDegree + q.totalDegree)
        * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)) := by
  classical
  have hnn : (0 : ℝ) ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rcases eq_or_ne ((p * q).coeff m) 0 with h | h
  · rw [h, map_zero]
    positivity
  have hdeg : (∑ i ∈ m.support, m i) ≤ p.totalDegree + q.totalDegree :=
    (MvPolynomial.le_totalDegree (Finsupp.mem_support_iff.mpr h)).trans
      (MvPolynomial.totalDegree_mul p q)
  rw [coeff_mul]
  refine (Finsupp.bp157_sum_antidiagonal_card_le v p.coeff q.coeff m).trans ?_
  gcongr
  · have hcard : #(antidiagonal m) ≤ 2 ^ (p.totalDegree + q.totalDegree) := by
      refine le_trans (Finset.card_le_card_of_injOn (t := Finset.Iic m) Prod.fst
        (fun a ha ↦ Finset.mem_Iic.mpr ?_) (fun a ha b hb hab ↦ Prod.ext hab ?_)) ?_
      · rw [← Finset.HasAntidiagonal.mem_antidiagonal.mp ha]
        exact le_self_add
      · have ha' := Finset.HasAntidiagonal.mem_antidiagonal.mp ha
        have hb' := Finset.HasAntidiagonal.mem_antidiagonal.mp hb
        rw [← hab] at hb'
        exact add_left_cancel (ha'.trans hb'.symm)
      · rw [Finsupp.card_Iic]
        calc ∏ i ∈ m.support, #(Finset.Iic (m i))
            = ∏ i ∈ m.support, (m i + 1) := by simp
          _ ≤ ∏ i ∈ m.support, 2 ^ (m i) := by
              gcongr with i hi
              exact Nat.lt_two_pow_self
          _ = 2 ^ (∑ i ∈ m.support, m i) := Finset.prod_pow_eq_pow_sum _ _ _
          _ ≤ 2 ^ (p.totalDegree + q.totalDegree) := Nat.pow_le_pow_right (by norm_num) hdeg
    exact_mod_cast hcard

end LocalFactor

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}



 
theorem mulHeight_mul_le (p q : MvPolynomial σ K) :
    (p * q).mulHeight
      ≤ 2 ^ ((p.totalDegree + q.totalDegree) * totalWeight K) * (p.mulHeight * q.mulHeight) := by
  rw [pow_mul]
  exact mulHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q

 
theorem logHeight_mul_le (p q : MvPolynomial σ K) :
    (p * q).logHeight
      ≤ (p.totalDegree + q.totalDegree) * totalWeight K * Real.log 2
        + (p.logHeight + q.logHeight) := by
  refine (logHeight_mul_le_of_forall_iSup_le (one_le_pow₀ one_le_two)
    fun v _ ↦ iSup_coeff_mul_le_two_pow v p q).trans_eq ?_
  rw [Real.log_pow]
  push_cast
  ring

end Heights

end MvPolynomial






 

section Examples

open Height Polynomial




 
example : ((X : ℚ[X]) + 1).mulHeight = 1
    ∧ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).mulHeight = 2
    ∧ ((min ((X : ℚ[X]) + 1).natDegree ((X : ℚ[X]) + 1).natDegree + 1 : ℕ) : ℝ)
        ^ totalWeight ℚ = 2 := by
  have hexp : ((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1) = X ^ 2 + C 2 * X + C 1 := by
    rw [map_ofNat, map_one]; ring
  have hdeg : (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).natDegree = 2 := by
    rw [← C_1, natDegree_mul (X_add_C_ne_zero 1) (X_add_C_ne_zero 1), natDegree_X_add_C]
  have hcoeff : (fun i : Fin 3 ↦ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).coeff i.val)
      = (Int.cast : ℤ → ℚ) ∘ (![1, 2, 1] : Fin 3 → ℤ) := by
    funext i
    fin_cases i <;> simp [hexp, coeff_one]
  have hcov : ∀ m ∈ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).coeff.support,
      m ∈ Set.range (Fin.val : Fin 3 → ℕ) := by
    intro m hm
    have hm2 : m ∈ (((X : ℚ[X]) + 1) * ((X : ℚ[X]) + 1)).support := hm
    have h1 := le_natDegree_of_mem_supp m hm2
    rw [hdeg] at h1
    exact ⟨⟨m, by omega⟩, rfl⟩
  have hsup : (⨆ i : Fin 3, |(![1, 2, 1] : Fin 3 → ℤ) i|) = 2 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le 1 (by decide))
    fin_cases i <;> decide
  refine ⟨by rw [show ((X : ℚ[X]) + 1) = X - C (-1) by simp, mulHeight_X_sub_C,
    Height.mulHeight₁_neg, Height.mulHeight₁_one], ?_, ?_⟩
  · rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ Fin.val_injective hcov,
      hcoeff, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup]
    norm_num
  · have hd1 : ((X : ℚ[X]) + 1).natDegree = 1 := by rw [← C_1, natDegree_X_add_C]
    rw [hd1, NumberField.totalWeight_eq_finrank, Module.finrank_self]
    norm_num



 
example {p q : ℚ[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).mulHeight ≤ 2 ^ (p.natDegree + q.natDegree) * (p.mulHeight * q.mulHeight)
      ∧ p.mulHeight * q.mulHeight
          ≤ 2 ^ (p.natDegree + q.natDegree) * (p * q).mulHeight := by
  have hw : totalWeight ℚ = 1 := by
    rw [NumberField.totalWeight_eq_finrank, Module.finrank_self]
  exact ⟨by simpa [hw] using Polynomial.mulHeight_mul_le p q,
    by simpa [hw] using Polynomial.mulHeight_mul_mulHeight_le hp hq⟩

end Examples
end
end BaysSec_157

section BaysSec_158




 














































 

 public section

noncomputable section

open scoped ENNReal

namespace MvPolynomial

 

section Conditions

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R]


 
theorem eval_hasseDeriv_eq_sum {d : σ → ℕ} {Q : MvPolynomial σ R} (hQ : ∀ j, Q.degreeOf j ≤ d j)
    (α : σ → R) (μ : σ →₀ ℕ) :
    eval α (hasseDeriv μ Q)
      = ∑ I : (∀ j, Fin (d j + 1)), hasseDerivRow d α μ I * Q.coeff (boxMonomial d I) := by
  classical
  set w : (σ →₀ ℕ) → R := fun ν ↦
    ((μ.prod fun j k ↦ (ν j).choose k : ℕ) : R) * (∏ j, α j ^ (ν j - μ j)) * Q.coeff ν with hw
  have hL : eval α (hasseDeriv μ Q) = ∑ ν ∈ Q.support, w ν := by
    rw [hasseDeriv_apply, map_sum]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [eval_monomial, hw]
    have hprod : ((ν - μ).prod fun j e ↦ α j ^ e) = ∏ j, α j ^ (ν j - μ j) := by
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
      exact Finset.prod_congr rfl fun j _ ↦ by rw [Finsupp.tsub_apply]
    rw [hprod]
    ring
  have hR : ∑ I : (∀ j, Fin (d j + 1)), w (boxMonomial d I) = ∑ ν ∈ Q.support, w ν := by
    rw [← Finset.sum_image (g := boxMonomial d) (f := w) fun a _ b _ h ↦ boxMonomial_injective h]
    refine (Finset.sum_subset (fun ν hν ↦ ?_) fun ν _ hν ↦ ?_).symm
    · obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hQ hν
      exact Finset.mem_image.mpr ⟨I, Finset.mem_univ I, rfl⟩
    · simp [hw, notMem_support_iff.mp hν]
  rw [hL, ← hR]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [hw, hasseDerivRow]
  simp only [boxMonomial_apply]

omit [Fintype σ] [DecidableEq σ] in
 
theorem degreeOf_map_le {S : Type*} [CommRing S] (f : R →+* S) (P : MvPolynomial σ R) (j : σ) :
    (P.map f).degreeOf j ≤ P.degreeOf j := by
  rw [degreeOf_le_iff]
  exact fun ν hν ↦ degreeOf_le_iff.mp le_rfl ν (support_map_subset f P hν)

end Conditions

 

section Index

variable {σ : Type*} {R : Type*} [CommRing R]


 
theorem le_index_of_forall_eval_eq_zero (d : σ → ℝ) (α : σ → R) (P : MvPolynomial σ R) {t : ℝ}
    (h : ∀ μ : σ →₀ ℕ, (μ.sum fun j k ↦ (k : ℝ) / d j) < t → eval α (hasseDeriv μ P) = 0) :
    ENNReal.ofReal t ≤ index d α P :=
  le_index d fun μ hμ ↦ ENNReal.ofReal_le_ofReal (not_lt.mp fun hlt ↦ hμ (h μ hlt))

end Index

 

section Counting

open MeasureTheory

variable {m : ℕ}

 
theorem sum_weight_boxMonomial (d : Fin m → ℕ) (I : ∀ j, Fin (d j + 1)) :
    ((boxMonomial d I).sum fun j k ↦ (k : ℝ) / (d j : ℝ))
      = ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) := by
  rw [Finsupp.sum_of_support_subset _ (Finset.subset_univ _) _ (by simp)]
  exact Finset.sum_congr rfl fun j _ ↦ by rw [boxMonomial_apply]

 
theorem card_boxOrder_le_card_latticePoints (d : Fin m → ℕ) (t : ℝ) :
    Fintype.card {I : ∀ j, Fin (d j + 1) // ∑ j, ((I j : ℕ) : ℝ) / (d j : ℝ) < t}
      ≤ (latticePoints d t).card := by
  classical
  rw [← Finset.card_univ]
  refine Finset.card_le_card_of_injOn (fun I ↦ fun j ↦ ((I : ∀ j, Fin (d j + 1)) j : ℕ))
    (fun I _ ↦ mem_latticePoints.mpr ⟨fun j ↦ Nat.lt_succ_iff.mp (I.1 j).isLt, I.2.le⟩)
    fun I _ J _ h ↦ Subtype.ext (baysFunext fun j ↦ Fin.ext (congrFun h j))

end Counting

 

section Acceptance


 
example {σ : Type*} [Fintype σ] [DecidableEq σ] {R : Type*} [CommRing R] {d : σ → ℕ}
    {Q : MvPolynomial σ R} (hQ : ∀ j, Q.degreeOf j ≤ d j) (α : σ → R) :
    eval α Q
      = ∑ I : (∀ j, Fin (d j + 1)), (∏ j, α j ^ (I j : ℕ)) * Q.coeff (boxMonomial d I) := by
  have h := eval_hasseDeriv_eq_sum hQ α 0
  rw [hasseDeriv_zero_apply] at h
  rw [h]
  exact Finset.sum_congr rfl fun I _ ↦ by simp [hasseDerivRow]

 
example {σ : Type*} {R : Type*} [CommRing R] {d : σ → ℕ} {Q : MvPolynomial σ R}
    (hQ : ∀ j, Q.degreeOf j ≤ d j) {μ : σ →₀ ℕ} {j : σ} (hj : d j < μ j) (α : σ → R) :
    eval α (hasseDeriv μ Q) = 0 := by
  rw [hasseDeriv_eq_zero_of_lt (lt_of_le_of_lt (hQ j) hj), map_zero]

end Acceptance

end MvPolynomial

end
end
end BaysSec_158

section BaysSec_159




 











































 

 public section

open Finsupp Function

open scoped ENNReal

namespace MvPolynomial

 

section Rename

variable {σ τ R : Type*} [CommSemiring R] {e : σ → τ}

omit [CommSemiring R] in
 
theorem exists_ne_zero_notMem_range {n : τ →₀ ℕ}
    (hn : ¬ ((n.support : Set τ) ⊆ Set.range e)) : ∃ j, n j ≠ 0 ∧ j ∉ Set.range e := by
  by_contra h
  refine hn fun j hj ↦ ?_
  by_contra hjr
  exact h ⟨j, Finsupp.mem_support_iff.mp (Finset.mem_coe.mp hj), hjr⟩

 
theorem coeff_rename_eq_zero_of_not_subset {P : MvPolynomial σ R} {n : τ →₀ ℕ}
    (hn : ¬ ((n.support : Set τ) ⊆ Set.range e)) : (rename e P).coeff n = 0 := by
  classical
  refine coeff_rename_eq_zero _ _ _ fun u hu ↦ absurd (fun t ht ↦ ?_) hn
  rw [← hu] at ht
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (mapDomain_support (Finset.mem_coe.mp ht))
  exact ⟨a, rfl⟩

 
theorem hasseDeriv_rename (he : Injective e) (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv (μ.mapDomain e) (rename e P) = rename e (hasseDeriv μ P) := by
  classical
  refine MvPolynomial.ext _ _ fun n ↦ ?_
  by_cases hn : (n.support : Set τ) ⊆ Set.range e
  · obtain ⟨n', rfl⟩ : ∃ n' : σ →₀ ℕ, n'.mapDomain e = n :=
      ⟨comapDomain e n (he.injOn), mapDomain_comapDomain e he n hn⟩
    rw [hasseDeriv_coeff, coeff_rename_mapDomain _ he, hasseDeriv_coeff,
      ← mapDomain_add, coeff_rename_mapDomain _ he]
    congr 1
    rw [Finsupp.prod_mapDomain_index_inj he]
    exact congrArg _ (Finsupp.prod_congr fun j _ ↦
      congrArg (fun t ↦ (t + μ j).choose (μ j)) (Finsupp.mapDomain_apply_of_injective he n' j))
  · obtain ⟨j, hj, hjr⟩ := exists_ne_zero_notMem_range hn
    have hns : ¬ (((n + μ.mapDomain e).support : Set τ) ⊆ Set.range e) := fun hs ↦
      hjr (hs (by simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]; omega))
    rw [hasseDeriv_coeff, coeff_rename_eq_zero_of_not_subset hns, mul_zero,
      coeff_rename_eq_zero_of_not_subset hn]

 
theorem degreeOf_rename_eq_zero {j : τ} (hj : j ∉ Set.range e) (P : MvPolynomial σ R) :
    (rename e P).degreeOf j = 0 := by
  rw [← Nat.le_zero, degreeOf_le_iff]
  intro ν hν
  by_contra hc
  refine absurd ?_ hj
  have hsub : (ν.support : Set τ) ⊆ Set.range e := by
    by_contra hs
    exact absurd (coeff_rename_eq_zero_of_not_subset hs) (mem_support_iff.mp hν)
  exact hsub (Finset.mem_coe.mpr (Finsupp.mem_support_iff.mpr (by omega)))

 
theorem hasseDeriv_rename_eq_zero {ρ : τ →₀ ℕ} {j : τ} (hj : ρ j ≠ 0) (hrange : j ∉ Set.range e)
    (P : MvPolynomial σ R) : hasseDeriv ρ (rename e P) = 0 := by
  refine MvPolynomial.ext _ _ fun n ↦ ?_
  have hns : ¬ (((n + ρ).support : Set τ) ⊆ Set.range e) := fun hs ↦
    hrange (hs (by simp only [Finset.mem_coe, Finsupp.mem_support_iff, Finsupp.add_apply]; omega))
  rw [hasseDeriv_coeff, coeff_rename_eq_zero_of_not_subset hns, mul_zero]
  simp

end Rename

 

section IndexRename

variable {σ τ R : Type*} [CommRing R] {e : σ → τ}

omit [CommRing R] in
 
theorem sum_mapDomain_div (he : Injective e) (d : τ → ℝ) (μ : σ →₀ ℕ) :
    ((μ.mapDomain e).sum fun j k ↦ (k : ℝ) / d j) = μ.sum fun j k ↦ (k : ℝ) / d (e j) :=
  sum_mapDomain_index_inj he

 
theorem index_rename (he : Injective e) (d : τ → ℝ) (ξ : τ → R) (Q : MvPolynomial σ R) :
    index d ξ (rename e Q) = index (fun j ↦ d (e j)) (fun j ↦ ξ (e j)) Q := by
  classical
  refine le_antisymm (le_iInf fun μ ↦ le_iInf fun hμ ↦ ?_) (le_index d fun ρ hρ ↦ ?_)
  · refine le_of_le_of_eq (index_le d (μ := μ.mapDomain e) ?_) (by rw [sum_mapDomain_div he])
    rwa [hasseDeriv_rename he, eval_rename]
  · by_cases hs : (ρ.support : Set τ) ⊆ Set.range e
    · obtain ⟨μ, rfl⟩ : ∃ μ : σ →₀ ℕ, μ.mapDomain e = ρ :=
        ⟨comapDomain e ρ (he.injOn), mapDomain_comapDomain e he ρ hs⟩
      rw [sum_mapDomain_div he]
      refine index_le (fun j ↦ d (e j)) ?_
      rwa [hasseDeriv_rename he, eval_rename] at hρ
    · obtain ⟨j, hj, hjr⟩ := exists_ne_zero_notMem_range hs
      exact absurd (by rw [hasseDeriv_rename_eq_zero hj hjr, map_zero]) hρ

end IndexRename

 

section Shapes

variable {σ R : Type*} [CommRing R] (d : σ → ℝ)

 
theorem index_neg (α : σ → R) (P : MvPolynomial σ R) : index d α (-P) = index d α P := by
  have h : ∀ Q : MvPolynomial σ R, index d α (-Q) ≤ index d α Q := fun Q ↦
    le_index d fun μ hμ ↦ index_le d (μ := μ)
      (by rw [map_neg, map_neg]; exact neg_ne_zero.mpr hμ)
  refine le_antisymm (h P) ?_
  have hb := h (-P)
  rwa [neg_neg] at hb

 
theorem le_index_sum (hd : ∀ j, 0 ≤ d j) (α : σ → R) {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) {c : ℝ≥0∞} (h : ∀ a ∈ s, c ≤ index d α (f a)) :
    c ≤ index d α (∑ a ∈ s, f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [index_zero, le_top]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      refine le_trans (le_min (h a (Finset.mem_insert_self a s))
        (ih fun b hb ↦ h b (Finset.mem_insert_of_mem hb)))
        (le_index_add d hd α _ _)

 
theorem index_prod [NoZeroDivisors R] [Nontrivial R] (hd : ∀ j, 0 ≤ d j) (α : σ → R)
    {ι : Type*} (s : Finset ι)
    (f : ι → MvPolynomial σ R) :
    index d α (∏ a ∈ s, f a) = ∑ a ∈ s, index d α (f a) := by
  classical
  induction s using Finset.induction with
  | empty => simp [index_eq_weightedOrder d hd, map_one, weightedOrder_one]
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, index_mul d hd, ih]

end Shapes

 

section Card

variable {σ R : Type*} [Fintype σ] [CommRing R] {d : σ → ℝ}



 
theorem index_le_card (hd : ∀ j, 0 < d j) {P : MvPolynomial σ R} (hP : P ≠ 0)
    (hdeg : ∀ j, (P.degreeOf j : ℝ) ≤ d j) (α : σ → R) :
    index d α P ≤ (Fintype.card σ : ℝ≥0∞) := by
  classical
  have ht : taylorAt α P ≠ 0 := fun h ↦ hP (taylorAt_eq_zero_iff.mp h)
  obtain ⟨μ, hμ⟩ : ∃ μ, (taylorAt α P).coeff μ ≠ 0 := by
    by_contra hc
    push Not at hc
    exact ht (MvPolynomial.ext _ _ fun ν ↦ by simp [hc ν])
  have hne : eval α (hasseDeriv μ P) ≠ 0 := by rwa [← coeff_taylorAt]
  have hbound : ∀ j, (μ j : ℝ) ≤ d j := fun j ↦ by
    by_contra hlt
    exact hne (by rw [hasseDeriv_eq_zero_of_lt (j := j)
      (by exact_mod_cast lt_of_le_of_lt (hdeg j) (not_le.mp hlt)), map_zero])
  refine le_trans (index_le d hne) ?_
  rw [← ENNReal.ofReal_natCast]
  refine ENNReal.ofReal_le_ofReal ?_
  calc (μ.sum fun j k ↦ (k : ℝ) / d j) = ∑ j ∈ μ.support, (μ j : ℝ) / d j := rfl
    _ ≤ ∑ _j ∈ μ.support, (1 : ℝ) :=
        Finset.sum_le_sum fun j _ ↦ (div_le_one (hd j)).mpr (hbound j)
    _ ≤ (Fintype.card σ : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast Finset.card_le_univ μ.support

end Card

end MvPolynomial
end
end BaysSec_159
