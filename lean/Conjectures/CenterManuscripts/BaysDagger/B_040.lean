import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_038
import Conjectures.CenterManuscripts.BaysDagger.B_039
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_039
import Conjectures.CenterManuscripts.BaysDagger.B_039
import Conjectures.CenterManuscripts.BaysDagger.B_034
import Conjectures.CenterManuscripts.BaysDagger.B_001
import Conjectures.CenterManuscripts.BaysDagger.B_039
import Conjectures.CenterManuscripts.BaysDagger.B_039
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_038
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_023

section BaysSec_257




 








































































 

 public section

open Finset Height IsDedekindDomain Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]




 
set_option maxHeartbeats 800000 in
theorem exists_finset_superset_forall_exists_isPrimitive_smul {ι : Type*} [Finite ι]
    (S : Finset (HeightOneSpectrum (𝓞 K))) :
    ∃ S' : Finset (HeightOneSpectrum (𝓞 K)), S ⊆ S' ∧
      ∀ x : ι → K, x ≠ 0 → ∃ c : K, c ≠ 0 ∧
        (S' : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive (c • x) := by
  classical
  obtain ⟨T, hST, hTfin, hTprin⟩ :=
    exists_finite_superset_isPrincipalIdealRing (S : Set (HeightOneSpectrum (𝓞 K)))
      S.finite_toSet
  have hcoe : (hTfin.toFinset : Set (HeightOneSpectrum (𝓞 K))) = T := hTfin.coe_toFinset
  refine ⟨hTfin.toFinset, fun v hv ↦ by simpa [hTfin.mem_toFinset] using hST hv, fun x hx ↦ ?_⟩
  have : IsPrincipalIdealRing ↥(T.integer K) := hTprin
  obtain ⟨c, hc0, hprim⟩ := exists_isPrimitive_mul T hx
  refine ⟨c, hc0, ?_⟩
  rw [hcoe, show (c • x) = fun i ↦ c * x i from funext fun i ↦ by simp]
  exact hprim

variable {ι : Type*} [Fintype ι]

omit [NumberField F] in

 
set_option maxHeartbeats 800000 in
theorem approxProd_congr (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    {w w' : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    {L L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)}
    (hwI : ∀ v ∈ Sinf, w' v.1 = w v.1) (hwF : ∀ v ∈ Sfin, w' v.1 = w v.1)
    (hLI : ∀ v ∈ Sinf, L' v.1 = L v.1) (hLF : ∀ v ∈ Sfin, L' v.1 = L v.1) (x : ι → K) :
    approxProd Sinf Sfin w' L' x = approxProd Sinf Sfin w L x := by
  unfold approxProd
  congr 1
  · exact Finset.prod_congr rfl fun v hv ↦ by rw [hwI v hv, hLI v hv]
  · exact Finset.prod_congr rfl fun v hv ↦ by rw [hwF v hv, hLF v hv]

open scoped Classical in




 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_integer_of_affineProd_le [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ S, LinearIndependent F (L (FinitePlace.mk v).1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 → (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
        affineProd S w L x ≤ mulHeight x ^ (-ε) → ∃ W ∈ T, x ∈ W := by
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_approxProd_le_extension
    (Finset.univ : Finset (InfinitePlace K)) (S.image FinitePlace.mk) w
    (fun v _ ↦ hwInf v)
    (fun v hv ↦ by obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hv; exact hwFin P hP)
    L (fun v _ ↦ hLInf v)
    (fun v hv ↦ by obtain ⟨P, hP, rfl⟩ := Finset.mem_image.1 hv; exact hLFin P hP) hε
  exact ⟨T, hT, fun x hx hxS hb ↦ hcov x hx (approxProd_le_of_affineProd_le S w L hx hxS hb)⟩


 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_setOf_integer_of_affineProd_le_subset [Nontrivial ι]
    (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ S, LinearIndependent F (L (FinitePlace.mk v).1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) ∧
          affineProd S w L x ≤ mulHeight x ^ (-ε)} ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  obtain ⟨T, hT, hcov⟩ := exists_finset_submodule_of_integer_of_affineProd_le S w hwInf hwFin
    L hLInf hLFin hε
  refine ⟨T, hT, fun x hxmem ↦ ?_⟩
  obtain ⟨W, hWT, hxW⟩ := hcov x hxmem.1 hxmem.2.1 hxmem.2.2
  exact Set.mem_biUnion hWT hxW

open scoped Classical in






 
set_option maxHeartbeats 800000 in
theorem exists_finset_forall_exists_smul_affineProd_le
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1)) (ε : ℝ) :
    ∃ (S : Finset (HeightOneSpectrum (𝓞 K))) (w' : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
        (L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)),
      (∀ v : InfinitePlace K, (w' v.1).LiesOver v.1) ∧
      (∀ v ∈ S, (w' (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1) ∧
      (∀ v : InfinitePlace K, LinearIndependent F (L' v.1)) ∧
      (∀ v ∈ S, LinearIndependent F (L' (FinitePlace.mk v).1)) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ c : K, c ≠ 0 ∧ (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive (c • x) ∧
          affineProd S w' L' (c • x) ≤ mulHeight (c • x) ^ (-ε) := by
  obtain ⟨S, hS₀S, hprim⟩ := exists_finset_superset_forall_exists_isPrimitive_smul
    (ι := ι) (Sfin.image FinitePlace.maximalIdeal)
  have hsub : Sfin ⊆ S.image FinitePlace.mk := fun v hv ↦
    Finset.mem_image.2 ⟨FinitePlace.maximalIdeal v,
      hS₀S (Finset.mem_image_of_mem _ hv), FinitePlace.mk_maximalIdeal v⟩
  have hext : ∀ u : AbsoluteValue K ℝ, ∃ V : AbsoluteValue F ℝ,
      (IsInfinitePlace u ∨ IsFinitePlace u) → V.LiesOver u := by
    intro u
    by_cases h : IsInfinitePlace u ∨ IsFinitePlace u
    · obtain ⟨V, hV⟩ := (finite_nonempty_setOf_liesOver (F := F) u h).2
      exact ⟨V, fun _ ↦ hV⟩
    · exact ⟨(Classical.arbitrary (InfinitePlace F)).1, fun h' ↦ absurd h' h⟩
  choose V hV using hext
  set P : Set (AbsoluteValue K ℝ) := (fun v : InfinitePlace K ↦ v.1) '' (Sinf : Set _) ∪
    (fun v : FinitePlace K ↦ v.1) '' (Sfin : Set _) with hP
  have hPI : ∀ v : InfinitePlace K, v.1 ∈ P ↔ v ∈ Sinf := by
    intro v
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨v, h, rfl⟩⟩
    rcases h with ⟨v', hv', h⟩ | ⟨u, -, h⟩
    · rwa [← Subtype.ext h]
    · exact absurd h.symm (InfinitePlace.val_ne_finitePlace_val v u)
  have hPF : ∀ v : FinitePlace K, v.1 ∈ P ↔ v ∈ Sfin := by
    intro v
    refine ⟨fun h ↦ ?_, fun h ↦ Or.inr ⟨v, h, rfl⟩⟩
    rcases h with ⟨u, -, h⟩ | ⟨v', hv', h⟩
    · exact absurd h (InfinitePlace.val_ne_finitePlace_val u v)
    · rwa [← Subtype.ext h]
  set w' : AbsoluteValue K ℝ → AbsoluteValue F ℝ := fun u ↦ if u ∈ P then w u else V u with hw'
  set L' : AbsoluteValue K ℝ → ι → Dual F (ι → F) :=
    fun u ↦ if u ∈ P then L u else fun i ↦ LinearMap.proj i with hL'
  have hw'I : ∀ v : InfinitePlace K, w' v.1 = if v ∈ Sinf then w v.1 else V v.1 :=
    fun v ↦ by simp only [hw', hPI]
  have hw'F : ∀ v : FinitePlace K, w' v.1 = if v ∈ Sfin then w v.1 else V v.1 :=
    fun v ↦ by simp only [hw', hPF]
  have hL'I : ∀ v : InfinitePlace K, L' v.1 = if v ∈ Sinf then L v.1 else
      fun i ↦ LinearMap.proj i := fun v ↦ by simp only [hL', hPI]
  have hL'F : ∀ v : FinitePlace K, L' v.1 = if v ∈ Sfin then L v.1 else
      fun i ↦ LinearMap.proj i := fun v ↦ by simp only [hL', hPF]
  have hloInf : ∀ v : InfinitePlace K, (w' v.1).LiesOver v.1 := by
    intro v
    rw [hw'I]
    split_ifs with hv
    · exact hwI v hv
    · exact hV v.1 (Or.inl v.isInfinitePlace)
  have hloFin : ∀ v : FinitePlace K, (w' v.1).LiesOver v.1 := by
    intro v
    rw [hw'F]
    split_ifs with hv
    · exact hwF v hv
    · exact hV v.1 (Or.inr v.isFinitePlace)
  refine ⟨S, w', L', hloInf, fun v _ ↦ hloFin (FinitePlace.mk v), fun v ↦ ?_,
    fun v _ ↦ ?_, fun x hx hb ↦ ?_⟩
  · rw [hL'I]
    split_ifs with hv
    · exact hLI v hv
    · exact linearIndependent_proj
  · rw [hL'F]
    split_ifs with hv
    · exact hLF _ hv
    · exact linearIndependent_proj
  · obtain ⟨c, hc0, hprimx⟩ := hprim x hx
    refine ⟨c, hc0, hprimx, ?_⟩
    rw [affineProd_le_iff_of_isPrimitive S w' L' hprimx]
    calc approxProd Finset.univ (S.image FinitePlace.mk) w' L' (c • x)
        ≤ approxProd Sinf Sfin w' L' (c • x) := by
          refine approxProd_le_approxProd_of_subset (Finset.subset_univ _) hsub w'
            (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (c • x) (fun v _ hv ↦ ?_) (fun v _ hv ↦ ?_)
          · have := hloInf v
            simp only [hL'I, hv, ↓reduceIte]
            exact prod_proj_div_iSup_le_one (w' v.1) v.1 (c • x)
          · have := hloFin v
            simp only [hL'F, hv, ↓reduceIte]
            exact prod_proj_div_iSup_le_one (w' v.1) v.1 (c • x)
      _ = approxProd Sinf Sfin w L (c • x) :=
          approxProd_congr Sinf Sfin (fun v hv ↦ by rw [hw'I]; simp [hv])
            (fun v hv ↦ by rw [hw'F]; simp [hv]) (fun v hv ↦ by rw [hL'I]; simp [hv])
            (fun v hv ↦ by rw [hL'F]; simp [hv]) (c • x)
      _ = approxProd Sinf Sfin w L x := approxProd_smul Sinf Sfin w hwI hwF L x hc0
      _ ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) := hb
      _ = mulHeight (c • x) ^ (-(Fintype.card ι : ℝ) - ε) := by
          rw [Height.mulHeight_smul_eq_mulHeight x hc0]

end NumberField

section Examples

 

open Height IsDedekindDomain Module NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]
variable {ι : Type*} [Fintype ι]



 
example [Nontrivial ι] (S : Finset (HeightOneSpectrum (𝓞 K)))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v : InfinitePlace K, (w v.1).LiesOver v.1)
    (hwFin : ∀ v ∈ S, (w (FinitePlace.mk v).1).LiesOver (FinitePlace.mk v).1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLInf : ∀ v : InfinitePlace K, LinearIndependent F (L v.1))
    (hLFin : ∀ v ∈ S, LinearIndependent F (L (FinitePlace.mk v).1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 → (∀ j, x j ∈ (S : Set (HeightOneSpectrum (𝓞 K))).integer K) →
        (∏ v : InfinitePlace K,
            (∏ i, w v.1 (L v.1 i fun j ↦ algebraMap K F (x j))) ^ v.mult) *
          ∏ v ∈ S, ∏ i, w (FinitePlace.mk v).1
            (L (FinitePlace.mk v).1 i fun j ↦ algebraMap K F (x j)) ≤ mulHeight x ^ (-ε) →
        ∃ W ∈ T, x ∈ W :=
  exists_finset_submodule_of_integer_of_affineProd_le S w hwInf hwFin L hLInf hLFin hε



 
example [Nontrivial ι] (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  obtain ⟨S, w', L', hloI, hloF, hliI, hliF, hkey⟩ :=
    exists_finset_forall_exists_smul_affineProd_le Sinf Sfin w hwI hwF L hLI hLF ε
  obtain ⟨T, hT, hcov⟩ :=
    exists_finset_submodule_of_integer_of_affineProd_le S w' hloI hloF L' hliI hliF hε
  refine ⟨T, hT, fun x hx hb ↦ ?_⟩
  obtain ⟨c, hc0, hprimx, haff⟩ := hkey x hx hb
  obtain ⟨W, hWT, hmem⟩ := hcov (c • x) (smul_ne_zero hc0 hx)
    ((Set.isPrimitive_iff _ _).mp hprimx).1 haff
  refine ⟨W, hWT, ?_⟩
  rw [← inv_smul_smul₀ hc0 x]
  exact W.smul_mem c⁻¹ hmem

end Examples
end
end BaysSec_257

section BaysSec_258




 







































































 

 public section

open Finset Height Module Module.Dual

namespace NumberField

section Bridge

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ι : Type*}


 
set_option maxHeartbeats 800000 in
theorem iSup_apply_algebraMap_eq {u : AbsoluteValue K ℝ} {W : AbsoluteValue F ℝ}
    (hW : W.LiesOver u) (x : ι → K) :
    (⨆ j, W (algebraMap K F (x j))) = ⨆ j, u (x j) := by
  have := hW
  have h : ∀ j, W (algebraMap K F (x j)) = u (x j) := fun j ↦
    AbsoluteValue.apply_algebraMap_of_liesOver (v := u) W (x j)
  simp only [h]

end Bridge

variable {K F : Type*} [Field K] [NumberField K] [Field F] [Algebra K F] {ι κ : Type*}


 
noncomputable def generalProd (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (B : AbsoluteValue K ℝ → Finset κ)
    (L : AbsoluteValue K ℝ → κ → Dual F (ι → F)) (x : ι → K) : ℝ :=
  (∏ v ∈ Sinf, (∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j))
      ^ v.mult) *
    ∏ v ∈ Sfin, ∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)

 
set_option maxHeartbeats 800000 in
theorem generalProd_nonneg (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (B : AbsoluteValue K ℝ → Finset κ)
    (L : AbsoluteValue K ℝ → κ → Dual F (ι → F)) (x : ι → K) :
    0 ≤ generalProd Sinf Sfin w B L x := by
  have hfac : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ) (s : Finset κ),
      (0 : ℝ) ≤ ∏ k ∈ s, W (L v k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := fun v W s ↦
    Finset.prod_nonneg fun k _ ↦ div_nonneg (W.nonneg _) (Real.iSup_nonneg fun j ↦ v.nonneg _)
  exact mul_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hfac v.1 (w v.1) _) _)
    (Finset.prod_nonneg fun v _ ↦ hfac v.1 (w v.1) _)

variable [NumberField F] [Fintype ι]

omit [NumberField F] in

 
set_option maxHeartbeats 800000 in
theorem approxProd_le_mul_generalProd (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (B : AbsoluteValue K ℝ → Finset κ) (L : AbsoluteValue K ℝ → κ → Dual F (ι → F))
    (L' : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (c : AbsoluteValue K ℝ → ℝ)
    (hc : ∀ u, 1 ≤ c u) (x : ι → K)
    (hI : ∀ v ∈ Sinf, (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j))
      ≤ c v.1 * ∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j))
    (hF : ∀ v ∈ Sfin, (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j))
      ≤ c v.1 * ∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) :
    approxProd Sinf Sfin w L' x
      ≤ ((∏ v ∈ Sinf, c v.1 ^ v.mult) * ∏ v ∈ Sfin, c v.1) * generalProd Sinf Sfin w B L x := by
  have hanng : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ) (s : Finset κ),
      (0 : ℝ) ≤ ∏ k ∈ s, W (L v k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := fun v W s ↦
    Finset.prod_nonneg fun k _ ↦ div_nonneg (W.nonneg _) (Real.iSup_nonneg fun j ↦ v.nonneg _)
  have hanna : ∀ (v : AbsoluteValue K ℝ) (W : AbsoluteValue F ℝ),
      (0 : ℝ) ≤ ∏ i, W (L' v i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := fun v W ↦
    Finset.prod_nonneg fun i _ ↦ div_nonneg (W.nonneg _) (Real.iSup_nonneg fun j ↦ v.nonneg _)
  have h1 : (∏ v ∈ Sinf, (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) /
        ⨆ j, v (x j)) ^ v.mult)
      ≤ (∏ v ∈ Sinf, c v.1 ^ v.mult) * ∏ v ∈ Sinf,
        (∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (hanna _ _) _) fun v hv ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hanna _ _) (hI v hv) _
  have h2 : (∏ v ∈ Sfin, ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j))
      ≤ (∏ v ∈ Sfin, c v.1) * ∏ v ∈ Sfin,
        ∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod₀ (fun v _ ↦ hanna _ _) fun v hv ↦ hF v hv
  have hnn1 : (0 : ℝ) ≤ (∏ v ∈ Sinf, c v.1 ^ v.mult) * ∏ v ∈ Sinf,
      (∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult :=
    mul_nonneg (Finset.prod_nonneg fun v _ ↦ pow_nonneg (by linarith [hc v.1]) _)
      (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hanng _ _ _) _)
  rw [approxProd, generalProd]
  calc (∏ v ∈ Sinf, (∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) /
          ⨆ j, v (x j)) ^ v.mult) *
        ∏ v ∈ Sfin, ∏ i, w v.1 (L' v.1 i fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)
      ≤ ((∏ v ∈ Sinf, c v.1 ^ v.mult) * ∏ v ∈ Sinf,
            (∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) ^ v.mult) *
          ((∏ v ∈ Sfin, c v.1) * ∏ v ∈ Sfin,
            ∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)) :=
        mul_le_mul h1 h2 (Finset.prod_nonneg fun v _ ↦ hanna _ _) hnn1
    _ = _ := by ring


open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_generalProd_le [Nontrivial ι] [Finite κ]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (B : AbsoluteValue K ℝ → Finset κ) (L : AbsoluteValue K ℝ → κ → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, IsGeneralPosition F (B v.1) (L v.1))
    (hLF : ∀ v ∈ Sfin, IsGeneralPosition F (B v.1) (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        generalProd Sinf Sfin w B L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W := by
  have _i : Fintype κ := Fintype.ofFinite κ
  classical
  have hne : Nonempty ι := ⟨Classical.arbitrary ι⟩
  
  have hloc : ∀ u : AbsoluteValue K ℝ, ∃ c : ℝ, 1 ≤ c ∧ (IsGeneralPosition F (B u) (L u) →
      ∀ y : ι → F, y ≠ 0 → ∃ f : ι → κ ⊕ ι,
        LinearIndependent F (fun i ↦ extendProj (L u) (f i)) ∧
        (∏ i, w u (extendProj (L u) (f i) y) / ⨆ j, w u (y j))
          ≤ c * ∏ k ∈ B u, w u (L u k y) / ⨆ j, w u (y j)) := by
    intro u
    by_cases h : IsGeneralPosition F (B u) (L u)
    · obtain ⟨c, hc1, hc⟩ := exists_one_le_forall_exists_index_prod_le (w u) (B u) (L u) h
      exact ⟨c, hc1, fun _ ↦ hc⟩
    · exact ⟨1, le_refl 1, fun h' ↦ absurd h' h⟩
  choose cloc hcloc1 hcloc using hloc
  set Cglob : ℝ := (∏ v ∈ Sinf, cloc v.1 ^ v.mult) * ∏ v ∈ Sfin, cloc v.1 with hCglobdef
  have hCglob1 : 1 ≤ Cglob := by
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · exact Finset.one_le_prod₀ fun v _ ↦ one_le_pow₀ (hcloc1 v.1)
    · exact Finset.one_le_prod₀ fun v _ ↦ hcloc1 v.1
  
  set P : Finset (AbsoluteValue K ℝ) := Sinf.image (·.1) ∪ Sfin.image (·.1) with hPdef
  set Lg : (P → ι → κ ⊕ ι) → AbsoluteValue K ℝ → ι → Dual F (ι → F) :=
    fun g u ↦ if h : u ∈ P then
      (if LinearIndependent F (fun i ↦ extendProj (L u) (g ⟨u, h⟩ i))
        then fun i ↦ extendProj (L u) (g ⟨u, h⟩ i) else fun i ↦ LinearMap.proj i)
      else fun i ↦ LinearMap.proj i with hLgdef
  have hLgind : ∀ (g : P → ι → κ ⊕ ι) (u : AbsoluteValue K ℝ), LinearIndependent F (Lg g u) := by
    intro g u
    by_cases h : u ∈ P
    · simp only [hLgdef, dite_eq_left h]
      split_ifs with hh
      · exact hh
      · exact linearIndependent_proj
    · simp only [hLgdef, dite_eq_right h]
      exact linearIndependent_proj
  have hfam : ∀ g : P → ι → κ ⊕ ι, ∃ T : Finset (Submodule K (ι → K)),
      (∀ W ∈ T, W ≠ ⊤) ∧ ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w (Lg g) x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε / 2) →
        ∃ W ∈ T, x ∈ W := fun g ↦
    exists_finset_submodule_of_approxProd_le_extension Sinf Sfin w hwI hwF (Lg g)
      (fun v _ ↦ hLgind g v.1) (fun v _ ↦ hLgind g v.1) (by linarith)
  choose Tg hTg1 hTg2 using hfam
  
  set Q₀ : ℝ := max 1 (Cglob ^ ((2 : ℝ) / ε)) with hQ₀def
  have hNor : {Q : Projectivization K (ι → K) | Projectivization.mulHeight Q ≤ Q₀}.Finite :=
    Projectivization.finite_setOfPred_mulHeight_le Q₀
  set Tsmall : Finset (Submodule K (ι → K)) :=
    (hNor.image Projectivization.submodule).toFinset with hTsmalldef
  refine ⟨Tsmall ∪ (Finset.univ : Finset (P → ι → κ ⊕ ι)).biUnion Tg, ?_, ?_⟩
  · intro W hW
    rcases Finset.mem_union.1 hW with hW | hW
    · rw [hTsmalldef, Set.Finite.mem_toFinset] at hW
      obtain ⟨Q, -, rfl⟩ := hW
      intro h
      have h1 : finrank K Q.submodule = 1 := by
        rw [Projectivization.submodule_eq]
        exact finrank_span_singleton Q.rep_ne_zero
      rw [h] at h1
      have htop : finrank K (⊤ : Submodule K (ι → K)) = Fintype.card ι := by simp [finrank_top]
      have h2 : 2 ≤ Fintype.card ι := Fintype.one_lt_card
      omega
    · obtain ⟨g, -, hg⟩ := Finset.mem_biUnion.1 hW
      exact hTg1 g W hg
  · intro x hx hbound
    rcases le_or_gt (mulHeight x) Q₀ with hsmall | hlarge
    · refine ⟨(Projectivization.mk K x hx).submodule, Finset.mem_union_left _ ?_, ?_⟩
      · rw [hTsmalldef, Set.Finite.mem_toFinset]
        exact ⟨Projectivization.mk K x hx, by
          simpa [Projectivization.mulHeight_mk] using hsmall, rfl⟩
      · rw [Projectivization.submodule_mk]
        exact Submodule.mem_span_singleton_self x
    · have hy : (fun j ↦ algebraMap K F (x j)) ≠ 0 := by
        intro h
        refine hx (baysFunext fun j ↦ ?_)
        exact (map_eq_zero_iff _ (FaithfulSMul.algebraMap_injective K F)).1 (congrFun h j)
      have hchoice : ∀ p : P, ∃ f : ι → κ ⊕ ι,
          LinearIndependent F (fun i ↦ extendProj (L p.1) (f i)) ∧
          (∏ i, w p.1 (extendProj (L p.1) (f i) fun j ↦ algebraMap K F (x j)) /
              ⨆ j, w p.1 (algebraMap K F (x j)))
            ≤ cloc p.1 * ∏ k ∈ B p.1, w p.1 (L p.1 k fun j ↦ algebraMap K F (x j)) /
              ⨆ j, w p.1 (algebraMap K F (x j)) := by
        intro p
        have hgp : IsGeneralPosition F (B p.1) (L p.1) := by
          rcases Finset.mem_union.1 p.2 with h | h
          · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.1 h
            exact hveq ▸ hLI v hv
          · obtain ⟨v, hv, hveq⟩ := Finset.mem_image.1 h
            exact hveq ▸ hLF v hv
        exact hcloc p.1 hgp _ hy
      choose g hg1 hg2 using hchoice
      have hlocal : ∀ (u : AbsoluteValue K ℝ) (hu : u ∈ P), (w u).LiesOver u →
          (∏ i, w u (Lg g u i fun j ↦ algebraMap K F (x j)) / ⨆ j, u (x j))
            ≤ cloc u * ∏ k ∈ B u, w u (L u k fun j ↦ algebraMap K F (x j)) / ⨆ j, u (x j) := by
        intro u hu hlo
        have hLgu : Lg g u = fun i ↦ extendProj (L u) (g ⟨u, hu⟩ i) := by
          simp only [hLgdef, dite_eq_left hu, ite_eq_left (hg1 ⟨u, hu⟩)]
        rw [hLgu, ← iSup_apply_algebraMap_eq hlo x]
        exact hg2 ⟨u, hu⟩
      have hcmp : approxProd Sinf Sfin w (Lg g) x ≤ Cglob * generalProd Sinf Sfin w B L x :=
        approxProd_le_mul_generalProd Sinf Sfin w B L (Lg g) cloc hcloc1 x
          (fun v hv ↦ hlocal v.1 (Finset.mem_union_left _
            (Finset.mem_image.2 ⟨v, hv, rfl⟩)) (hwI v hv))
          (fun v hv ↦ hlocal v.1 (Finset.mem_union_right _
            (Finset.mem_image.2 ⟨v, hv, rfl⟩)) (hwF v hv))
      have hHpos : (0 : ℝ) < mulHeight x := lt_of_lt_of_le zero_lt_one (one_le_mulHeight x)
      have hCle : Cglob ≤ mulHeight x ^ (ε / 2) := by
        have h1 : Cglob ^ ((2 : ℝ) / ε) ≤ mulHeight x := le_trans (le_max_right _ _) hlarge.le
        have h2 : (Cglob ^ ((2 : ℝ) / ε)) ^ (ε / 2) ≤ mulHeight x ^ (ε / 2) :=
          Real.rpow_le_rpow (Real.rpow_nonneg (by linarith) _) h1 (by linarith)
        have h3 : (Cglob ^ ((2 : ℝ) / ε)) ^ (ε / 2) = Cglob := by
          rw [← Real.rpow_mul (by linarith), show (2 : ℝ) / ε * (ε / 2) = 1 by field_simp,
            Real.rpow_one]
        rwa [h3] at h2
      have hfinal : approxProd Sinf Sfin w (Lg g) x
          ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε / 2) := by
        calc approxProd Sinf Sfin w (Lg g) x ≤ Cglob * generalProd Sinf Sfin w B L x := hcmp
          _ ≤ mulHeight x ^ (ε / 2) * mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) :=
              mul_le_mul hCle hbound (generalProd_nonneg _ _ _ _ _ _)
                (Real.rpow_nonneg hHpos.le _)
          _ = mulHeight x ^ (-(Fintype.card ι : ℝ) - ε / 2) := by
              rw [← Real.rpow_add hHpos]
              ring_nf
      obtain ⟨W, hWT, hWx⟩ := hTg2 g x hx hfinal
      exact ⟨W, Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨g, Finset.mem_univ g, hWT⟩), hWx⟩

omit [NumberField F] in

 
set_option maxHeartbeats 800000 in
theorem generalProd_univ_eq_approxProd (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F)) (x : ι → K) :
    generalProd Sinf Sfin w (fun _ ↦ (Finset.univ : Finset ι)) L x = approxProd Sinf Sfin w L x :=
  rfl

open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_setOf_generalProd_le_subset [Nontrivial ι] [Finite κ]
    (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (B : AbsoluteValue K ℝ → Finset κ) (L : AbsoluteValue K ℝ → κ → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, IsGeneralPosition F (B v.1) (L v.1))
    (hLF : ∀ v ∈ Sfin, IsGeneralPosition F (B v.1) (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      {x : ι → K | x ≠ 0 ∧ generalProd Sinf Sfin w B L x ≤
          mulHeight x ^ (-(Fintype.card ι : ℝ) - ε)} ⊆ ⋃ W ∈ T, (W : Set (ι → K)) := by
  obtain ⟨T, hT, hx⟩ := exists_finset_submodule_of_generalProd_le Sinf Sfin w hwI hwF B L
    hLI hLF hε
  refine ⟨T, hT, fun x hxmem ↦ ?_⟩
  obtain ⟨W, hWT, hxW⟩ := hx x hxmem.1 hxmem.2
  exact Set.mem_biUnion hWT hxW

section Examples

 

open scoped Classical in

 
example [Nontrivial ι] [Finite κ] (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (B : AbsoluteValue K ℝ → Finset κ) (L : AbsoluteValue K ℝ → κ → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, IsGeneralPosition F (B v.1) (L v.1))
    (hLF : ∀ v ∈ Sfin, IsGeneralPosition F (B v.1) (L v.1))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        (∏ v ∈ Sinf, (∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) /
              ⨆ j, v (x j)) ^ v.mult) *
          ∏ v ∈ Sfin, ∏ k ∈ B v.1, w v.1 (L v.1 k fun j ↦ algebraMap K F (x j)) / ⨆ j, v (x j)
          ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W :=
  exists_finset_submodule_of_generalProd_le Sinf Sfin w hwI hwF B L hLI hLF hε



 
example [Nontrivial ι] (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwI : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwF : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (L : AbsoluteValue K ℝ → ι → Dual F (ι → F))
    (hLI : ∀ v ∈ Sinf, LinearIndependent F (L v.1))
    (hLF : ∀ v ∈ Sfin, LinearIndependent F (L v.1)) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule K (ι → K)), (∀ W ∈ T, W ≠ ⊤) ∧
      ∀ x : ι → K, x ≠ 0 →
        approxProd Sinf Sfin w L x ≤ mulHeight x ^ (-(Fintype.card ι : ℝ) - ε) →
        ∃ W ∈ T, x ∈ W :=
  exists_finset_submodule_of_generalProd_le Sinf Sfin w hwI hwF (fun _ ↦ Finset.univ) L
    (fun v hv ↦ .of_linearIndependent _ (hLI v hv))
    (fun v hv ↦ .of_linearIndependent _ (hLF v hv)) hε

end Examples

end NumberField
end
end BaysSec_258

section BaysSec_259




 
































































 

public section

open Module Finset Height NumberField

namespace Rat

variable {F : Type*} [Field F] [NumberField F] {ι : Type*} [Fintype ι]




 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_prod_le [Nontrivial ι]
    (W : AbsoluteValue F ℝ) (hW : W.LiesOver Rat.infinitePlace.1)
    (L : ι → Dual F (ι → F)) (hL : LinearIndependent F L) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : ι → ℤ, (fun i ↦ (x i : ℚ)) ≠ 0 →
        (∏ i, W (L i fun k ↦ algebraMap ℚ F ((x k : ℚ))))
            ≤ (⨆ i, |((x i : ℤ) : ℝ)|) ^ (-ε) →
        ∃ V ∈ T, (fun i ↦ (x i : ℚ)) ∈ V := by
  classical
  obtain ⟨T, hTproper, hTmem⟩ := NumberField.exists_finset_submodule_of_approxProd_le_extension
    (K := ℚ) (F := F) {Rat.infinitePlace} ∅ (fun _ ↦ W)
    (fun v hv ↦ by rw [Finset.mem_singleton.mp hv]; exact hW)
    (fun v hv ↦ absurd hv (Finset.notMem_empty v))
    (fun _ ↦ L) (fun _ _ ↦ hL) (fun _ _ ↦ hL) hε
  refine ⟨T, hTproper, fun x hx hle ↦ hTmem _ hx ?_⟩
  set M : ℝ := ⨆ i, Rat.infinitePlace ((x i : ℚ)) with hM
  have hMeq : M = ⨆ i, |((x i : ℤ) : ℝ)| := by
    simp only [hM, Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_intCast]
  have hMpos : 0 < M := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
    exact lt_of_lt_of_le (AbsoluteValue.pos _ hi₀) (Finite.le_ciSup_of_le i₀ le_rfl)
  have hH : mulHeight (fun i ↦ ((x i : ℤ) : ℚ)) ≤ M :=
    mulHeight_intCast_le_iSup Rat.infinitePlace hx
  have hHpos : 0 < mulHeight (fun i ↦ ((x i : ℤ) : ℚ)) := mulHeight_pos _
  have hcard : (2 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.one_lt_card_iff_nontrivial.mpr inferInstance
  have hexp : (-(Fintype.card ι : ℝ) - ε) ≤ 0 := by linarith
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hHpos hH hexp)
  rw [approxProd, Finset.prod_singleton, Finset.prod_empty, mul_one,
    NumberField.InfinitePlace.IsReal.mult_eq_one Rat.isReal_infinitePlace, pow_one,
    Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, ← hM,
    show (M ^ Fintype.card ι) = M ^ (Fintype.card ι : ℝ) from (Real.rpow_natCast M _).symm,
    div_le_iff₀ (Real.rpow_pos_of_pos hMpos _), ← Real.rpow_add hMpos,
    show (-(Fintype.card ι : ℝ) - ε) + (Fintype.card ι : ℝ) = -ε by ring, hMeq]
  exact hle

end Rat

namespace Module.Dual

variable {F : Type*} [Field F] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in

 
set_option maxHeartbeats 800000 in
theorem linearIndependent_sumForm {a : ι → (ι → F)}
    (ha : LinearIndependent F a) : LinearIndependent F fun i ↦ sumForm (a i) := by
  classical
  rw [Fintype.linearIndependent_iff] at ha ⊢
  intro g hg
  refine ha g (baysFunext fun k ↦ ?_)
  have h : (∑ i, g i • sumForm (a i)) (Pi.single k 1) = 0 := by rw [hg]; simp
  rw [LinearMap.sum_apply] at h
  simp only [LinearMap.smul_apply, sumForm_apply, smul_eq_mul, Pi.single_apply, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at h
  simpa [Finset.sum_apply] using h

end Module.Dual

namespace Complex

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in


 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_prod_norm_le [Nontrivial ι]
    {c : ι → ι → ℂ} (hc : ∀ i k, IsAlgebraic ℚ (c i k)) (hind : LinearIndependent ℂ c)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : ι → ℤ, (fun i ↦ (x i : ℚ)) ≠ 0 →
        (∏ i, ‖∑ k, c i k * ((x k : ℤ) : ℂ)‖) ≤ (⨆ i, |((x i : ℤ) : ℝ)|) ^ (-ε) →
        ∃ V ∈ T, (fun i ↦ (x i : ℚ)) ∈ V := by
  classical
  have hfin : Finite (Set.range (fun p : ι × ι ↦ c p.1 p.2)) := (Set.finite_range _).to_subtype
  set F := IntermediateField.adjoin ℚ (Set.range (fun p : ι × ι ↦ c p.1 p.2)) with hFdef
  have hFD : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin
      (fun z hz ↦ by obtain ⟨p, rfl⟩ := hz; exact (hc p.1 p.2).isIntegral)
  have : NumberField F := {}
  have hmem : ∀ i k, c i k ∈ F := fun i k ↦
    IntermediateField.subset_adjoin ℚ _ (Set.mem_range_self ((i, k) : ι × ι))
  set a : ι → ι → F := fun i k ↦ ⟨c i k, hmem i k⟩ with ha
  set W : AbsoluteValue F ℝ :=
    (NormedField.toAbsoluteValue ℂ).comp (algebraMap F ℂ).injective with hWdef
  have hWapply : ∀ z : F, W z = ‖(algebraMap F ℂ) z‖ := fun z ↦ rfl
  have hW : W.LiesOver Rat.infinitePlace.1 := by
    refine ⟨AbsoluteValue.ext fun q ↦ ?_⟩
    rw [AbsoluteValue.under_def, AbsoluteValue.comp_apply, hWapply,
      ← IsScalarTower.algebraMap_apply ℚ F ℂ, ← NumberField.InfinitePlace.coe_apply,
      Rat.infinitePlace_apply]
    simp
  have haind : LinearIndependent F a := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hgC : ∀ i, (algebraMap F ℂ) (g i) = 0 := by
      rw [Fintype.linearIndependent_iff] at hind
      refine hind (fun i ↦ algebraMap F ℂ (g i)) (baysFunext fun k ↦ ?_)
      have h := congrFun hg k
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h
      have h2 := congrArg (algebraMap F ℂ) h
      simpa [map_sum, ha] using h2
    intro i
    exact (map_eq_zero_iff _ (algebraMap F ℂ).injective).1 (hgC i)
  obtain ⟨T, hT, hmemT⟩ := Rat.exists_finset_submodule_of_prod_le W hW
    (fun i ↦ Module.Dual.sumForm (a i)) (Module.Dual.linearIndependent_sumForm haind) hε
  refine ⟨T, hT, fun x hx hle ↦ hmemT x hx (le_trans (le_of_eq ?_) hle)⟩
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [Module.Dual.sumForm_apply, hWapply, map_sum]
  refine congrArg _ (Finset.sum_congr rfl fun k _ ↦ ?_)
  rw [map_mul, ← IsScalarTower.algebraMap_apply ℚ F ℂ]
  simp [ha]



 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_norm_sum_mul_prod_le [Nontrivial ι]
    {a : ι → ℂ} (ha : ∀ i, IsAlgebraic ℚ (a i)) {j : ι} (hj : a j ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : ι → ℤ, (fun i ↦ (x i : ℚ)) ≠ 0 →
        ‖∑ k, a k * ((x k : ℤ) : ℂ)‖ * ∏ i ∈ Finset.univ.erase j, |((x i : ℤ) : ℝ)|
            ≤ (⨆ i, |((x i : ℤ) : ℝ)|) ^ (-ε) →
        ∃ V ∈ T, (fun i ↦ (x i : ℚ)) ∈ V := by
  classical
  set c : ι → ι → ℂ := fun i ↦ if i = j then a else Pi.single i (1 : ℂ) with hc
  have hcj : c j = a := by simp [hc]
  have hci : ∀ i, i ≠ j → c i = Pi.single i (1 : ℂ) := fun i hi ↦ by simp [hc, hi]
  have halg : ∀ i k, IsAlgebraic ℚ (c i k) := by
    intro i k
    by_cases hij : i = j
    · rw [hij, hcj]
      exact ha k
    · rw [hci i hij]
      by_cases hki : k = i
      · simpa [Pi.single_apply, hki] using isAlgebraic_one (R := ℚ) (A := ℂ)
      · simpa [Pi.single_apply, hki] using isAlgebraic_zero (R := ℚ) (A := ℂ)
  have hrows : LinearIndependent ℂ c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hco : ∀ k, ∑ i, g i * c i k = 0 := by
      intro k
      have h := congrFun hg k
      rw [Finset.sum_apply] at h
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    have hgj : g j = 0 := by
      have h := hco j
      rw [Finset.sum_eq_single j] at h
      · rw [hcj] at h
        exact (mul_eq_zero.mp h).resolve_right hj
      · intro i _ hij
        rw [hci i hij, Pi.single_eq_of_ne (Ne.symm hij), mul_zero]
      · intro hj'; exact absurd (Finset.mem_univ j) hj'
    intro i
    by_cases hij : i = j
    · rw [hij]; exact hgj
    · have h := hco i
      rw [Finset.sum_eq_single i] at h
      · rw [hci i hij, Pi.single_eq_same, mul_one] at h
        exact h
      · intro t _ hti
        by_cases htj : t = j
        · rw [htj, hgj, zero_mul]
        · rw [hci t htj, Pi.single_eq_of_ne (Ne.symm hti), mul_zero]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
  obtain ⟨T, hT, hmemT⟩ := exists_finset_submodule_of_prod_norm_le halg hrows hε
  refine ⟨T, hT, fun x hx hle ↦ hmemT x hx (le_trans (le_of_eq ?_) hle)⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun i hi ↦ ?_)
  · rw [hcj]
  · rw [hci i (Finset.mem_erase.mp hi).1]
    simp [Pi.single_apply, Finset.sum_ite_eq']



 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_abs_mul_prod_norm_le [Nontrivial ι]
    {α : ι → ℂ} (hα : ∀ i, IsAlgebraic ℚ (α i)) (j : ι) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : ι → ℤ, (fun i ↦ (x i : ℚ)) ≠ 0 →
        |((x j : ℤ) : ℝ)| * ∏ i ∈ Finset.univ.erase j,
              ‖α i * ((x j : ℤ) : ℂ) - ((x i : ℤ) : ℂ)‖
            ≤ (⨆ i, |((x i : ℤ) : ℝ)|) ^ (-ε) →
        ∃ V ∈ T, (fun i ↦ (x i : ℚ)) ∈ V := by
  classical
  set c : ι → ι → ℂ := fun i ↦ if i = j then Pi.single j (1 : ℂ)
    else α i • Pi.single j (1 : ℂ) - Pi.single i (1 : ℂ) with hc
  have hcj : c j = Pi.single j (1 : ℂ) := by simp [hc]
  have hci : ∀ i, i ≠ j → c i = α i • Pi.single j (1 : ℂ) - Pi.single i (1 : ℂ) :=
    fun i hi ↦ by simp [hc, hi]
  have halg : ∀ i k, IsAlgebraic ℚ (c i k) := by
    intro i k
    by_cases hij : i = j
    · rw [hij, hcj]
      by_cases hkj : k = j
      · simpa [hkj] using isAlgebraic_one (R := ℚ) (A := ℂ)
      · simpa [Pi.single_apply, hkj] using isAlgebraic_zero (R := ℚ) (A := ℂ)
    · rw [hci i hij]
      by_cases hkj : k = j
      · simpa [Pi.single_apply, hkj, Ne.symm hij] using hα i
      · by_cases hki : k = i
        · simpa [Pi.single_apply, hkj, hki, hij] using (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
        · simpa [Pi.single_apply, hkj, hki] using isAlgebraic_zero (R := ℚ) (A := ℂ)
  have hrows : LinearIndependent ℂ c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hco : ∀ k, ∑ i, g i * c i k = 0 := by
      intro k
      have h := congrFun hg k
      rw [Finset.sum_apply] at h
      simpa only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using h
    have hne : ∀ k, k ≠ j → g k = 0 := by
      intro k hkj
      have h := hco k
      rw [Finset.sum_eq_single k] at h
      · rw [hci k hkj] at h
        simp only [Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, Pi.single_eq_of_ne hkj,
          smul_eq_mul, mul_zero, zero_sub, mul_neg, neg_eq_zero] at h
        simpa using h
      · intro t _ htk
        by_cases htj : t = j
        · rw [htj, hcj, Pi.single_eq_of_ne hkj, mul_zero]
        · rw [hci t htj, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_of_ne hkj,
            Pi.single_eq_of_ne (Ne.symm htk), smul_zero, sub_zero, mul_zero]
      · intro hk'; exact absurd (Finset.mem_univ k) hk'
    intro i
    by_cases hij : i = j
    · subst hij
      have h := hco i
      rw [Finset.sum_eq_single i] at h
      · rw [hcj, Pi.single_eq_same, mul_one] at h
        exact h
      · intro t _ hti
        rw [hne t hti, zero_mul]
      · intro hi'; exact absurd (Finset.mem_univ i) hi'
    · exact hne i hij
  obtain ⟨T, hT, hmemT⟩ := exists_finset_submodule_of_prod_norm_le halg hrows hε
  refine ⟨T, hT, fun x hx hle ↦ hmemT x hx (le_trans (le_of_eq ?_) hle)⟩
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j)]
  refine congrArg₂ _ ?_ (Finset.prod_congr rfl fun i hi ↦ ?_)
  · rw [hcj]
    simp [Pi.single_apply, Finset.sum_ite_eq']
  · rw [hci i (Finset.mem_erase.mp hi).1]
    simp [Pi.single_apply, Finset.sum_ite_eq', sub_mul, Finset.sum_sub_distrib]

end Complex
end
end BaysSec_259

section BaysSec_260




 













































 

 public section

open Finset Height IsDedekindDomain Module Module.Dual

namespace NumberField

variable {K : Type*} [Field K]

 
noncomputable def unitEquationForms : Fin 3 → Dual K (Fin 2 → K) :=
  let X : Fin 2 → Dual K (Fin 2 → K) := fun i ↦ LinearMap.proj i
  ![X 0, X 1, X 0 + X 1]

 
@[simp] theorem unitEquationForms_zero (x : Fin 2 → K) : unitEquationForms 0 x = x 0 := rfl

 
@[simp] theorem unitEquationForms_one (x : Fin 2 → K) : unitEquationForms 1 x = x 1 := rfl

 
@[simp] theorem unitEquationForms_two (x : Fin 2 → K) : unitEquationForms 2 x = x 0 + x 1 := rfl

 
set_option maxHeartbeats 800000 in
theorem isGeneralPosition_unitEquationForms :
    IsGeneralPosition K (univ : Finset (Fin 3)) (unitEquationForms (K := K)) := by
  intro s _ hs
  rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hs
  obtain ⟨k, hk⟩ : ∃ k, k ∉ s := by
    by_contra! h
    have := Finset.card_le_card (fun k _ ↦ h k : (univ : Finset (Fin 3)) ⊆ s)
    simp at this
    omega
  have hev : ∀ (i j : Fin 3) (c d : K),
      c • unitEquationForms i + d • unitEquationForms j = (0 : Dual K (Fin 2 → K)) →
      c * unitEquationForms i ![1, 0] + d * unitEquationForms j ![1, 0] = 0 ∧
        c * unitEquationForms i ![0, 1] + d * unitEquationForms j ![0, 1] = 0 :=
    fun i j c d h ↦ ⟨by simpa using LinearMap.congr_fun h ![1, 0],
      by simpa using LinearMap.congr_fun h ![0, 1]⟩
  have h01 : LinearIndepOn K (unitEquationForms (K := K)) {0, 1} :=
    (LinearIndepOn.pair_iff _ (by decide)).mpr fun c d hcd ↦ by
      obtain ⟨h0, h1⟩ := hev 0 1 c d hcd
      simp only [unitEquationForms_zero, unitEquationForms_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
      exact ⟨h0, h1⟩
  have h02 : LinearIndepOn K (unitEquationForms (K := K)) {0, 2} :=
    (LinearIndepOn.pair_iff _ (by decide)).mpr fun c d hcd ↦ by
      obtain ⟨h0, h1⟩ := hev 0 2 c d hcd
      simp only [unitEquationForms_zero, unitEquationForms_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
      exact ⟨by linear_combination h0 - h1, h1⟩
  have h12 : LinearIndepOn K (unitEquationForms (K := K)) {1, 2} :=
    (LinearIndepOn.pair_iff _ (by decide)).mpr fun c d hcd ↦ by
      obtain ⟨h0, h1⟩ := hev 1 2 c d hcd
      simp only [unitEquationForms_one, unitEquationForms_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, mul_one, mul_zero, add_zero, zero_add] at h0 h1
      exact ⟨by linear_combination h1 - h0, h0⟩
  change LinearIndepOn K (unitEquationForms (K := K)) (s : Set (Fin 3))
  fin_cases k
  · exact h12.mono fun i hi ↦ by
      fin_cases i <;> simp_all
  · exact h02.mono fun i hi ↦ by
      fin_cases i <;> simp_all
  · exact h01.mono fun i hi ↦ by
      fin_cases i <;> simp_all

variable [NumberField K]


 
set_option maxHeartbeats 800000 in
theorem exists_finset_mem_unit (x : Kˣ) :
    ∃ T : Finset (HeightOneSpectrum (𝓞 K)), x ∈ (T : Set (HeightOneSpectrum (𝓞 K))).unit K := by
  have hfin : (FinitePlace.mk ⁻¹' Function.mulSupport fun w : FinitePlace K ↦ w (x : K)).Finite :=
    (FinitePlace.hasFiniteMulSupport (Units.ne_zero x)).preimage
      FinitePlace.mk_injective.injOn
  refine ⟨hfin.toFinset, (Set.mem_unit_iff_finitePlace _ x).mpr fun v hv ↦ ?_⟩
  by_contra h
  exact hv (by simpa using h)

 
set_option maxHeartbeats 800000 in
theorem mem_unit_of_subset {S S' : Set (HeightOneSpectrum (𝓞 K))} (h : S ⊆ S') {x : Kˣ}
    (hx : x ∈ S.unit K) : x ∈ S'.unit K :=
  (Set.mem_unit_iff_finitePlace _ x).mpr fun v hv ↦
    (Set.mem_unit_iff_finitePlace _ x).mp hx v fun hvS ↦ hv (h hvS)

open scoped Classical in


 
set_option maxHeartbeats 800000 in
theorem generalProd_unitEquationForms_eq (S : Finset (HeightOneSpectrum (𝓞 K))) {x y : Kˣ}
    (hx : x ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K)
    (hy : y ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K) (hxy : (x : K) + y = 1) :
    generalProd univ (S.image FinitePlace.mk) (fun v ↦ v) (fun _ ↦ univ)
        (fun _ ↦ unitEquationForms) ![(x : K), y] =
      (mulHeight ![(x : K), y] ^ 3)⁻¹ := by
  set z : Fin 2 → K := ![(x : K), y] with hz
  have hloc : ∀ (v : AbsoluteValue K ℝ) (d : ℝ),
      (∏ k ∈ (univ : Finset (Fin 3)), v (unitEquationForms k fun j ↦ algebraMap K K (z j)) / d)
        = v (x : K) * v (y : K) * (d ^ 3)⁻¹ := by
    intro v d
    simp only [Algebra.algebraMap_self, RingHom.id_apply, Fin.prod_univ_three,
      unitEquationForms_zero, unitEquationForms_one, unitEquationForms_two, hz,
      Matrix.cons_val_zero, Matrix.cons_val_one, hxy, map_one]
    ring
  have himg : ∀ f : FinitePlace K → ℝ,
      ∏ v ∈ S.image FinitePlace.mk, f v = ∏ v ∈ S, f (FinitePlace.mk v) :=
    fun f ↦ Finset.prod_image fun a _ b _ h ↦ FinitePlace.mk_injective h
  have hprim : (S : Set (HeightOneSpectrum (𝓞 K))).IsPrimitive z := by
    refine (Set.isPrimitive_iff _ z).mpr ⟨fun i ↦ ?_, fun _ ↦ 1, fun _ ↦ one_mem _, ?_⟩
    · fin_cases i
      · exact Set.mem_integer_of_mem_unit hx
      · exact Set.mem_integer_of_mem_unit hy
    · simp [hz, Fin.sum_univ_two, hxy]
  have hH := mulHeight_eq_prod_of_isPrimitive S hprim
  have hux := prod_apply_eq_one_of_mem_unit S hx
  have huy := prod_apply_eq_one_of_mem_unit S hy
  rw [generalProd, himg]
  simp only [hloc]
  have hux' : (∏ v : InfinitePlace K, (v.1 (x : K)) ^ v.mult) *
      ∏ v ∈ S, (FinitePlace.mk v).1 (x : K) = 1 := hux
  have huy' : (∏ v : InfinitePlace K, (v.1 (y : K)) ^ v.mult) *
      ∏ v ∈ S, (FinitePlace.mk v).1 (y : K) = 1 := huy
  have e1 : ∏ v : InfinitePlace K, ((⨆ j, v (z j)) ^ 3)⁻¹ ^ v.mult =
      ((∏ v : InfinitePlace K, (⨆ j, v (z j)) ^ v.mult) ^ 3)⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
    exact Finset.prod_congr rfl fun _ _ ↦ by rw [inv_pow, pow_right_comm]
  have e2 : ∏ v ∈ S, ((⨆ j, FinitePlace.mk v (z j)) ^ 3)⁻¹ =
      ((∏ v ∈ S, ⨆ j, FinitePlace.mk v (z j)) ^ 3)⁻¹ := by
    rw [← Finset.prod_pow, ← Finset.prod_inv_distrib]
  simp only [mul_pow, Finset.prod_mul_distrib]
  rw [e1, e2, hH]
  set P := ∏ v : InfinitePlace K, (⨆ j, v (z j)) ^ v.mult
  set Q := ∏ v ∈ S, ⨆ j, FinitePlace.mk v (z j)
  linear_combination ((∏ v : InfinitePlace K, (v.1 (y : K)) ^ v.mult) *
    (∏ v ∈ S, (FinitePlace.mk v).1 (y : K)) * ((P * Q) ^ 3)⁻¹) * hux' + ((P * Q) ^ 3)⁻¹ * huy'

omit [NumberField K] in

 
set_option maxHeartbeats 800000 in
theorem eq_of_mem_of_add_eq_one {W : Submodule K (Fin 2 → K)} (hW : W ≠ ⊤) {p q : Fin 2 → K}
    (hp : p ∈ W) (hq : q ∈ W) (hp1 : p 0 + p 1 = 1) (hq1 : q 0 + q 1 = 1) : p = q := by
  by_contra hne
  have hli : LinearIndependent K ![p, q] := by
    refine LinearIndependent.pair_iff.mpr fun c d hcd ↦ ?_
    have h0 := congrFun hcd 0
    have h1 := congrFun hcd 1
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0 h1
    have hcd' : c + d = 0 := by linear_combination h0 + h1 - c * hp1 - d * hq1
    have hc : c = 0 := by
      by_contra hc
      apply hne
      funext i
      have hi := congrFun hcd i
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hi
      have : c * (p i - q i) = 0 := by linear_combination hi - q i * hcd'
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left hc)
    exact ⟨hc, by linear_combination hcd' - hc⟩
  have htop := hli.span_eq_top_of_card_eq_finrank (by simp)
  refine hW (eq_top_iff.mpr (htop ▸ Submodule.span_le.mpr ?_))
  rintro _ ⟨i, rfl⟩
  fin_cases i
  · exact hp
  · exact hq

 
set_option maxHeartbeats 800000 in
theorem finite_setOf_add_eq_one (S : Finset (HeightOneSpectrum (𝓞 K))) :
    {p : Kˣ × Kˣ | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      p.2 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (p.1 : K) + p.2 = 1}.Finite := by
  classical
  obtain ⟨T, hT, hmem⟩ := exists_finset_submodule_of_generalProd_le (F := K) (ι := Fin 2)
    univ (S.image FinitePlace.mk) (fun v ↦ v)
    (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩) (fun _ _ ↦ ⟨AbsoluteValue.ext fun _ ↦ rfl⟩)
    (fun _ ↦ univ) (fun _ ↦ unitEquationForms)
    (fun _ _ ↦ isGeneralPosition_unitEquationForms)
    (fun _ _ ↦ isGeneralPosition_unitEquationForms) one_pos
  set f : Kˣ × Kˣ → Fin 2 → K := fun p ↦ ![(p.1 : K), p.2] with hf
  have hfinj : Function.Injective f := fun p q h ↦ by
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    simp only [hf, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
    exact Prod.ext (Units.ext h0) (Units.ext h1)
  have hsub : f '' {p : Kˣ × Kˣ | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      p.2 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧ (p.1 : K) + p.2 = 1} ⊆
      ⋃ W ∈ T, {z | z ∈ W ∧ z 0 + z 1 = 1} := by
    rintro _ ⟨p, ⟨hp1, hp2, hp⟩, rfl⟩
    have hz0 : f p ≠ 0 := fun h ↦ Units.ne_zero p.1 (by simpa [hf] using congrFun h 0)
    have hH0 : (0 : ℝ) < mulHeight (f p) := lt_of_lt_of_le zero_lt_one (one_le_mulHeight _)
    obtain ⟨W, hWT, hW⟩ := hmem (f p) hz0 (by
      rw [generalProd_unitEquationForms_eq S hp1 hp2 hp, Fintype.card_fin,
        show -((2 : ℕ) : ℝ) - 1 = -((3 : ℕ) : ℝ) by norm_num, Real.rpow_neg hH0.le,
        Real.rpow_natCast])
    exact Set.mem_biUnion hWT ⟨hW, by simpa [hf] using hp⟩
  refine Set.Finite.of_finite_image ?_ hfinj.injOn
  refine (T.finite_toSet.biUnion fun W hW ↦ ?_).subset hsub
  exact Set.Subsingleton.finite fun p hp q hq ↦
    eq_of_mem_of_add_eq_one (hT W hW) hp.1 hq.1 hp.2 hq.2


 
set_option maxHeartbeats 800000 in
theorem finite_setOf_unit_add_unit_eq_one (S : Finset (HeightOneSpectrum (𝓞 K))) (a b : Kˣ) :
    {p : Kˣ × Kˣ | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      p.2 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      (a : K) * p.1 + (b : K) * p.2 = 1}.Finite := by
  classical
  obtain ⟨Ta, ha⟩ := exists_finset_mem_unit a
  obtain ⟨Tb, hb⟩ := exists_finset_mem_unit b
  set S' := S ∪ Ta ∪ Tb with hS'
  have hsub : ∀ {T : Finset (HeightOneSpectrum (𝓞 K))}, T ⊆ S' →
      (T : Set (HeightOneSpectrum (𝓞 K))) ⊆ (S' : Set (HeightOneSpectrum (𝓞 K))) :=
    fun h ↦ Finset.coe_subset.mpr h
  have ha' := mem_unit_of_subset (hsub (by rw [hS']; intro v hv; simp [hv])) ha
  have hb' := mem_unit_of_subset (hsub (by rw [hS']; intro v hv; simp [hv])) hb
  refine ((finite_setOf_add_eq_one S').preimage
    (f := fun p : Kˣ × Kˣ ↦ (a * p.1, b * p.2)) fun p _ q _ h ↦ ?_).subset ?_
  · simp only [Prod.mk.injEq, mul_right_inj] at h
    exact Prod.ext h.1 h.2
  · rintro p ⟨hp1, hp2, hp⟩
    have hS : (S : Set (HeightOneSpectrum (𝓞 K))) ⊆ S' :=
      hsub (by rw [hS']; intro v hv; simp [hv])
    exact ⟨Subgroup.mul_mem _ ha' (mem_unit_of_subset hS hp1),
      Subgroup.mul_mem _ hb' (mem_unit_of_subset hS hp2), by simpa using hp⟩

end NumberField

 

open NumberField


 
example : {p : ℚˣ × ℚˣ | (p.1 : ℚ) + p.2 = 1}.Infinite := by
  have h1 : ∀ n : ℕ, ((n : ℚ) + 2) ≠ 0 := fun n ↦ by positivity
  have h2 : ∀ n : ℕ, (-((n : ℚ) + 1)) ≠ 0 := fun n ↦ neg_ne_zero.mpr (by positivity)
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ (Units.mk0 _ (h1 n), Units.mk0 _ (h2 n))) (fun m n h ↦ ?_) fun n ↦ ?_
  · have := congrArg (fun p : ℚˣ × ℚˣ ↦ (p.1 : ℚ)) h
    simp only [Units.val_mk0, add_left_inj, Nat.cast_inj] at this
    exact this
  · change ((n : ℚ) + 2) + -((n : ℚ) + 1) = 1
    ring

open scoped Classical in
 
private noncomputable def bp260_S23 : Finset (HeightOneSpectrum (𝓞 ℚ)) :=
  {(Rat.finitePlace ⟨2, Nat.prime_two⟩).maximalIdeal,
    (Rat.finitePlace ⟨3, Nat.prime_three⟩).maximalIdeal}

 
private theorem bp260_mk0_mem_S23_unit {n : ℕ} (hn : n ∣ 72) (σ : ℚ)
    (hσ : σ = 1 ∨ σ = -1) (hσn : σ * n ≠ 0) :
    Units.mk0 (σ * n) hσn ∈ (bp260_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ := by
  refine (Set.mk0_mem_unit_iff_finitePlace _ hσn).mpr fun v hv ↦ ?_
  obtain ⟨p, hp, hvp⟩ := Rat.exists_prime_padic_eq (FinitePlace.mk v)
  have hmem : ∀ q : Nat.Primes, (q : ℕ) = p →
      v = (Rat.finitePlace q).maximalIdeal := fun q hq ↦ by
    subst hq
    rw [← FinitePlace.maximalIdeal_mk v]
    congr 1
    exact Subtype.ext (by rw [hvp, Rat.finitePlace_val])
  have hp2 : p ≠ 2 := fun h ↦ hv (by rw [hmem ⟨2, Nat.prime_two⟩ h.symm]; simp [bp260_S23])
  have hp3 : p ≠ 3 := fun h ↦ hv (by rw [hmem ⟨3, Nat.prime_three⟩ h.symm]; simp [bp260_S23])
  have hndvd : ¬ p ∣ n := fun hpn ↦ by
    have h72 : p ∣ 2 ^ 3 * 3 ^ 2 := hpn.trans hn
    rcases (Nat.Prime.dvd_mul hp.out).mp h72 with h | h
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_two).mp
        (hp.out.dvd_of_dvd_pow h))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp.out Nat.prime_three).mp
        (hp.out.dvd_of_dvd_pow h))
  have hnorm : padicNorm p (σ * n) = 1 := by
    rcases hσ with rfl | rfl
    · rw [one_mul]; exact (padicNorm.nat_eq_one_iff n).mpr hndvd
    · rw [neg_one_mul, padicNorm.neg]; exact (padicNorm.nat_eq_one_iff n).mpr hndvd
  change (FinitePlace.mk v).1 (σ * n) = 1
  rw [hvp]
  change ((padicNorm p (σ * n) : ℚ) : ℝ) = 1
  exact_mod_cast hnorm


 
example : ∀ n ∈ ({1, 2, 3, 8} : Finset ℕ),
    ∃ p ∈ {p : ℚˣ × ℚˣ | p.1 ∈ (bp260_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ∧
      p.2 ∈ (bp260_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ∧ (p.1 : ℚ) + p.2 = 1},
      (p.1 : ℚ) = n + 1 := by
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  have hn72 : n ∣ 72 ∧ n + 1 ∣ 72 := by rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  have h1 : (1 : ℚ) * ((n + 1 : ℕ) : ℚ) ≠ 0 := by positivity
  have h2 : (-1 : ℚ) * (n : ℚ) ≠ 0 := by rcases hn with rfl | rfl | rfl | rfl <;> norm_num
  refine ⟨(Units.mk0 _ h1, Units.mk0 _ h2), ⟨bp260_mk0_mem_S23_unit hn72.2 1
    (Or.inl rfl) h1, bp260_mk0_mem_S23_unit hn72.1 (-1) (Or.inr rfl) h2, ?_⟩, ?_⟩
  · simp only [Units.val_mk0]; push_cast; ring
  · simp only [Units.val_mk0]; push_cast; ring

 
example : {p : ℚˣ × ℚˣ | p.1 ∈ (bp260_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ∧
    p.2 ∈ (bp260_S23 : Set (HeightOneSpectrum (𝓞 ℚ))).unit ℚ ∧ (p.1 : ℚ) + p.2 = 1}.Finite :=
  NumberField.finite_setOf_add_eq_one bp260_S23

 
example {K : Type*} [Field K] [NumberField K] (S : Finset (HeightOneSpectrum (𝓞 K))) :
    {p : Kˣ × Kˣ | p.1 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      p.2 ∈ (S : Set (HeightOneSpectrum (𝓞 K))).unit K ∧
      ((1 : Kˣ) : K) * p.1 + ((1 : Kˣ) : K) * p.2 = 1}.Finite :=
  NumberField.finite_setOf_unit_add_unit_eq_one S 1 1

end
end BaysSec_260

section BaysSec_261




 














































 

public section

open Module Finset Height NumberField

namespace Rat

variable {ι : Type*}


 
set_option maxHeartbeats 800000 in
theorem mulHeight_intCast_le_iSup_mul_prod [Finite ι] (S : Finset Nat.Primes) {x : ι → ℤ}
    (hx : (fun i ↦ (x i : ℚ)) ≠ 0) :
    mulHeight (fun i ↦ (x i : ℚ))
      ≤ (⨆ i, Rat.infinitePlace ((x i : ℚ))) * ∏ l ∈ S, ⨆ i, Rat.finitePlace l ((x i : ℚ)) := by
  classical
  have harch : (∏ u : InfinitePlace ℚ, (⨆ i, u ((x i : ℚ))) ^ u.mult)
      = ⨆ i, Rat.infinitePlace ((x i : ℚ)) := by
    rw [Fintype.prod_unique]
    have hd : (default : InfinitePlace ℚ) = Rat.infinitePlace := Subsingleton.elim _ _
    rw [hd, NumberField.InfinitePlace.IsReal.mult_eq_one Rat.isReal_infinitePlace, pow_one]
  set M : FinitePlace ℚ → ℝ := fun v ↦ ⨆ i, v ((x i : ℚ)) with hM
  set G : FinitePlace ℚ → ℝ := fun v ↦ if v ∈ S.image Rat.finitePlace then M v else 1 with hG
  have hM0 : ∀ v, 0 ≤ M v := fun v ↦ Real.iSup_nonneg fun i ↦ AbsoluteValue.nonneg _ _
  have hGsupp : Function.mulSupport G ⊆ ((S.image Rat.finitePlace : Finset _) : Set _) := by
    intro v hv
    by_contra hvS
    exact hv (by simp only [hG]; rw [ite_eq_right (by simpa using hvS)])
  have hMG : M ≤ G := fun v ↦ by
    simp only [hG]
    split_ifs
    · exact le_rfl
    · exact Real.iSup_le (fun i ↦ v.apply_intCast_le_one (x i)) zero_le_one
  have hfin : ∏ᶠ v, M v ≤ ∏ l ∈ S, ⨆ i, Rat.finitePlace l ((x i : ℚ)) := by
    calc ∏ᶠ v, M v ≤ ∏ᶠ v, G v :=
          finprod_le_finprod₀ (NumberField.FinitePlace.hasFiniteMulSupport_iSup hx) hM0
            ((Finset.finite_toSet _).subset hGsupp) hMG
      _ = ∏ v ∈ S.image Rat.finitePlace, G v :=
          finprod_eq_finsetProd_of_mulSupport_subset G hGsupp
      _ = ∏ v ∈ S.image Rat.finitePlace, M v :=
          Finset.prod_congr rfl fun v hv ↦ by simp only [hG]; rw [ite_eq_left hv]
      _ = ∏ l ∈ S, ⨆ i, Rat.finitePlace l ((x i : ℚ)) :=
          Finset.prod_image fun l _ l' _ h ↦ Rat.finitePlace_injective h
  rw [NumberField.mulHeight_eq hx, harch]
  exact mul_le_mul_of_nonneg_left hfin (Real.iSup_nonneg fun i ↦ AbsoluteValue.nonneg _ _)

 
set_option maxHeartbeats 800000 in
theorem linearIndependent_proj [Finite ι] {F : Type*} [Field F] :
    LinearIndependent F fun i : ι ↦ (LinearMap.proj i : Dual F (ι → F)) := by
  classical
  have := Fintype.ofFinite ι
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  have h : (∑ i, g i • (LinearMap.proj i : Dual F (ι → F))) (Pi.single k 1) = 0 := by
    rw [hg]; simp
  simpa [LinearMap.sum_apply, Pi.single_apply] using h

variable {F : Type*} [Field F] [NumberField F]






 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_prod_mul_prod_padicNorm_le [Fintype ι] [Nontrivial ι]
    (W : AbsoluteValue F ℝ) (hW : W.LiesOver Rat.infinitePlace.1)
    (L : ι → Dual F (ι → F)) (hL : LinearIndependent F L) (S : Finset Nat.Primes)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : ι → ℤ, (fun i ↦ (x i : ℚ)) ≠ 0 →
        (∏ i, W (L i fun k ↦ algebraMap ℚ F ((x k : ℚ))))
            * ∏ l ∈ S, ∏ i, ((padicNorm (l : ℕ) ((x i : ℤ) : ℚ) : ℚ) : ℝ)
          ≤ (⨆ i, |((x i : ℤ) : ℝ)|) ^ (-ε) →
        ∃ V ∈ T, (fun i ↦ (x i : ℚ)) ∈ V := by
  classical
  have hex : ∀ l : Nat.Primes, ∃ w : AbsoluteValue F ℝ, w.LiesOver (Rat.finitePlace l).1 :=
    fun l ↦ NumberField.exists_liesOver_finitePlace (Rat.finitePlace l)
  choose wf hwf using hex
  set w : AbsoluteValue ℚ ℝ → AbsoluteValue F ℝ := fun u ↦
    if h : ∃ l : Nat.Primes, (Rat.finitePlace l).1 = u then wf h.choose else W with hwdef
  set Lf : AbsoluteValue ℚ ℝ → ι → Dual F (ι → F) := fun u ↦
    if u = Rat.infinitePlace.1 then L else fun i ↦ LinearMap.proj i with hLfdef
  have hnofin : ¬ ∃ l : Nat.Primes, (Rat.finitePlace l).1 = Rat.infinitePlace.1 := by
    rintro ⟨l, hl⟩
    rw [Rat.finitePlace_val] at hl
    exact Rat.infinitePlace_val_ne_padic l hl.symm
  have hwinf : w Rat.infinitePlace.1 = W := by simp only [hwdef]; rw [dite_eq_right hnofin]
  have hwfin : ∀ l, w (Rat.finitePlace l).1 = wf l := fun l ↦ by
    have h : ∃ l' : Nat.Primes, (Rat.finitePlace l').1 = (Rat.finitePlace l).1 := ⟨l, rfl⟩
    simp only [hwdef]
    rw [dite_eq_left h]
    exact congrArg wf (Rat.finitePlace_injective (Subtype.ext h.choose_spec))
  have hLinf : Lf Rat.infinitePlace.1 = L := by simp [hLfdef]
  have hLfin : ∀ l, Lf (Rat.finitePlace l).1 = fun i ↦ LinearMap.proj i := fun l ↦ by
    simp only [hLfdef]
    refine ite_eq_right fun h ↦ ?_
    rw [Rat.finitePlace_val] at h
    exact Rat.infinitePlace_val_ne_padic l h.symm
  obtain ⟨T, hTproper, hTmem⟩ := NumberField.exists_finset_submodule_of_approxProd_le_extension
    (K := ℚ) (F := F) {Rat.infinitePlace} (S.image Rat.finitePlace) w
    (fun v hv ↦ by rw [Finset.mem_singleton.mp hv, hwinf]; exact hW)
    (fun v hv ↦ by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hv
      rw [hwfin]; exact hwf l)
    Lf (fun v hv ↦ by rw [Finset.mem_singleton.mp hv, hLinf]; exact hL)
    (fun v hv ↦ by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.mp hv
      rw [hLfin]; exact linearIndependent_proj)
    hε
  refine ⟨T, hTproper, fun x hx hle ↦ hTmem _ hx ?_⟩
  set n := Fintype.card ι with hn
  set Minf : ℝ := ⨆ i, Rat.infinitePlace ((x i : ℚ)) with hMinf
  set Mf : Nat.Primes → ℝ := fun l ↦ ⨆ i, Rat.finitePlace l ((x i : ℚ)) with hMf
  set A : ℝ := ∏ i, W (L i fun k ↦ algebraMap ℚ F ((x k : ℚ))) with hA
  set B : Nat.Primes → ℝ := fun l ↦ ∏ i, ((padicNorm (l : ℕ) ((x i : ℤ) : ℚ) : ℚ) : ℝ) with hB
  set H : ℝ := mulHeight (fun i ↦ ((x i : ℤ) : ℚ)) with hHdef
  have hMeq : Minf = ⨆ i, |((x i : ℤ) : ℝ)| := by
    simp only [hMinf, Rat.infinitePlace_apply, Rat.cast_abs, Rat.cast_intCast]
  have hHpos : 0 < H := mulHeight_pos _
  have hH : H ≤ Minf * ∏ l ∈ S, Mf l := mulHeight_intCast_le_iSup_mul_prod S hx
  have hH' : H ≤ Minf := mulHeight_intCast_le_iSup Rat.infinitePlace hx
  have hfinval : ∀ l : Nat.Primes, (∏ i, w (Rat.finitePlace l).1
        (Lf (Rat.finitePlace l).1 i fun k ↦ algebraMap ℚ F ((x k : ℚ)))
          / ⨆ j, Rat.finitePlace l ((x j : ℚ))) = B l / Mf l ^ n := fun l ↦ by
    have : (wf l).LiesOver (Rat.finitePlace l).1 := hwf l
    rw [hwfin, hLfin, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]
    congr 1
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [LinearMap.proj_apply,
      AbsoluteValue.apply_algebraMap_of_liesOver (v := (Rat.finitePlace l).1) (wf l),
      ← NumberField.FinitePlace.coe_apply, Rat.finitePlace_apply]
  have happrox : approxProd {Rat.infinitePlace} (S.image Rat.finitePlace) w Lf
      (fun i ↦ ((x i : ℤ) : ℚ)) = (A * ∏ l ∈ S, B l) / (Minf * ∏ l ∈ S, Mf l) ^ n := by
    rw [approxProd, Finset.prod_singleton, hwinf, hLinf,
      NumberField.InfinitePlace.IsReal.mult_eq_one Rat.isReal_infinitePlace, pow_one,
      Finset.prod_image fun l _ l' _ h ↦ Rat.finitePlace_injective h]
    simp only [hfinval]
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Finset.prod_div_distrib,
      Finset.prod_pow, mul_pow, div_mul_div_comm]
  have hAB : A * ∏ l ∈ S, B l ≤ H ^ (-ε) := by
    refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos hHpos hH' (by linarith))
    rw [hMeq]
    exact hle
  rw [happrox, show (-(n : ℝ) - ε) = -ε - n by ring, Real.rpow_sub hHpos, Real.rpow_natCast]
  exact div_le_div₀ (Real.rpow_nonneg hHpos.le _) hAB (pow_pos hHpos n)
    (pow_le_pow_left₀ hHpos.le hH n)

end Rat

namespace Real

open IntermediateField in



 
set_option maxHeartbeats 800000 in
theorem exists_finset_submodule_of_repetition {ξ : ℝ} (hξ : IsAlgebraic ℚ ξ)
    (S : Finset Nat.Primes) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (Fin 3 → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : Fin 3 → ℤ, (fun i ↦ (x i : ℚ)) ≠ 0 →
        |((x 0 : ℤ) : ℝ)| * |((x 1 : ℤ) : ℝ)| * |ξ * (x 0 : ℝ) - ξ * (x 1 : ℝ) - (x 2 : ℝ)|
            * ∏ l ∈ S, ∏ i, ((padicNorm (l : ℕ) ((x i : ℤ) : ℚ) : ℚ) : ℝ)
          ≤ (⨆ i, |((x i : ℤ) : ℝ)|) ^ (-ε) →
        ∃ V ∈ T, (fun i ↦ (x i : ℚ)) ∈ V := by
  classical
  have hint : IsIntegral ℚ ξ := hξ.isIntegral
  have hfd : FiniteDimensional ℚ ℚ⟮ξ⟯ := adjoin.finiteDimensional hint
  have hnf : NumberField ℚ⟮ξ⟯ := {}
  set W : AbsoluteValue ℚ⟮ξ⟯ ℝ := AbsoluteValue.abs.comp (algebraMap ℚ⟮ξ⟯ ℝ).injective
    with hWdef
  have hWapply : ∀ z : ℚ⟮ξ⟯, W z = |(algebraMap ℚ⟮ξ⟯ ℝ) z| := fun z ↦ rfl
  have hW : W.LiesOver Rat.infinitePlace.1 := by
    refine ⟨AbsoluteValue.ext fun q ↦ ?_⟩
    rw [AbsoluteValue.under_def]
    simp only [AbsoluteValue.comp_apply]
    rw [hWapply, ← IsScalarTower.algebraMap_apply ℚ ℚ⟮ξ⟯ ℝ,
      ← NumberField.InfinitePlace.coe_apply, Rat.infinitePlace_apply]
    simp
  set a : ℚ⟮ξ⟯ := ⟨ξ, mem_adjoin_simple_self ℚ ξ⟩ with hadef
  have ha : (algebraMap ℚ⟮ξ⟯ ℝ) a = ξ := rfl
  have hacoe : ((a : ℚ⟮ξ⟯) : ℝ) = ξ := rfl
  set c : Fin 3 → Fin 3 → ℚ⟮ξ⟯ := ![![1, 0, 0], ![0, 1, 0], ![a, -a, -1]] with hcdef
  have hc : LinearIndependent ℚ⟮ξ⟯ c := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have h2 : g 2 = 0 := by simpa [hcdef, Fin.sum_univ_three] using congrFun hg 2
    intro i
    fin_cases i
    · simpa [hcdef, Fin.sum_univ_three, h2] using congrFun hg 0
    · simpa [hcdef, Fin.sum_univ_three, h2] using congrFun hg 1
    · exact h2
  obtain ⟨T, hT, hmem⟩ := Rat.exists_finset_submodule_of_prod_mul_prod_padicNorm_le W hW
    (fun i ↦ Module.Dual.sumForm (c i)) (Module.Dual.linearIndependent_sumForm hc) S hε
  refine ⟨T, hT, fun x hx hle ↦ hmem x hx (le_trans (le_of_eq ?_) hle)⟩
  have hcast : ∀ q : ℚ, (algebraMap ℚ⟮ξ⟯ ℝ) (algebraMap ℚ ℚ⟮ξ⟯ q) = q := fun q ↦ by
    rw [← IsScalarTower.algebraMap_apply ℚ ℚ⟮ξ⟯ ℝ]; simp
  congr 1
  rw [Fin.prod_univ_three]
  simp only [Module.Dual.sumForm_apply, Fin.sum_univ_three, hcdef, hWapply, map_add, map_mul,
    hcast]
  simp [ha, hacoe, sub_eq_add_neg]

end Real

 


 
example {F : Type*} [Field F] [NumberField F] {ι : Type*} [Fintype ι] [Nontrivial ι]
    (W : AbsoluteValue F ℝ) (hW : W.LiesOver Rat.infinitePlace.1)
    (L : ι → Dual F (ι → F)) (hL : LinearIndependent F L) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (Submodule ℚ (ι → ℚ)), (∀ V ∈ T, V ≠ ⊤) ∧
      ∀ x : ι → ℤ, (fun i ↦ (x i : ℚ)) ≠ 0 →
        (∏ i, W (L i fun k ↦ algebraMap ℚ F ((x k : ℚ))))
            ≤ (⨆ i, |((x i : ℤ) : ℝ)|) ^ (-ε) →
        ∃ V ∈ T, (fun i ↦ (x i : ℚ)) ∈ V := by
  obtain ⟨T, hT, h⟩ := Rat.exists_finset_submodule_of_prod_mul_prod_padicNorm_le W hW L hL ∅ hε
  exact ⟨T, hT, fun x hx hle ↦ h x hx (by rwa [Finset.prod_empty, mul_one])⟩

end
end BaysSec_261
