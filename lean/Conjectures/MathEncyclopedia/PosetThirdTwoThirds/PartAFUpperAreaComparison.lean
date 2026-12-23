import Conjectures.MathEncyclopedia.PosetThirdTwoThirds.PartAFRadialApproximation
import Mathlib.Data.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/- AFUpperAreaComparison -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/UpperAreaComparison.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality
open MeasureTheory Set
open scoped NNReal Pointwise

variable {m : ℕ}
variable (μ : (Fin (m+1) → Body (m+2)) → Measure (Sphere (m+2)))
variable (area : ∀ D, IsMixedAreaMeasure D (μ D))

include area

private theorem area_permute (D : Fin (m+1) → Body (m+2)) (σ : Equiv.Perm (Fin (m+1))) :
    μ (D ∘ σ) = μ D := by
  apply (area (D ∘ σ)).unique
  refine ⟨(area D).1,fun K => ?_⟩
  rw [(area D).2]
  unfold mixedVolume
  rw [List.ofFn_cons, List.ofFn_cons, volumeDifferences_perm ((σ.ofFn_comp_perm D).cons K)]

private theorem area_update_head (D : Fin (m+1) → Body (m+2)) (i : Fin (m+1)) (P : Body (m+2)) :
    μ (Function.update D i P) = μ (Fin.cons P (Fin.tail (D ∘ Equiv.swap 0 i))) := by
  classical
  let σ := Equiv.swap 0 i
  have hs : σ 0 = i := Equiv.swap_apply_left 0 i
  rw [← area_permute μ area (Function.update D i P) σ]
  congr 1
  funext j
  refine Fin.cases ?_ (fun k => ?_) j
  · simp [Function.comp_apply,hs]
  · change Function.update D i P (σ k.succ) = D (σ k.succ)
    exact Function.update_of_ne (fun he => Fin.succ_ne_zero k (σ.injective (he.trans hs.symm))) _ _

private theorem area_first_smul_add (C : Fin m → Body (m+2)) (P R : Body (m+2)) (t : ℝ≥0) :
    μ (Fin.cons (t • P+R) C) = t • μ (Fin.cons P C) + μ (Fin.cons R C) := by
  let M := fun K : Body (m+2) => μ (Fin.cons K C)
  have repr (K) : IsMixedAreaMeasure (Fin.cons K C) (M K) := area _
  letI : ∀ K, IsFiniteMeasure (M K) := fun K => (repr K).1
  change M (t • P+R) = t • M P + M R
  apply measure_ext_support
  intro K
  have hI (L Q : Body (m+2)) : Integrable (sphereSupport L) (M Q) :=
    (sphereSupport L).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [area_reciprocity M repr K (t • P+R), integral_add_measure ((hI K P).smul_measure_nnreal) (hI K R),
    integral_smul_nnreal_measure,area_reciprocity M repr K P,area_reciprocity M repr K R]
  have he (u : Sphere (m+2)) : sphereSupport (t • P+R) u = (t:ℝ) * sphereSupport P u + sphereSupport R u := by
    change h ((t:ℝ) • P+R) u.val = _
    rw [h_add,h_smul t.coe_nonneg]
    rfl
  simp_rw [he]
  rw [integral_add ((hI P K).const_mul _) (hI R K),integral_const_mul]
  rfl

theorem mixedArea_update_summand (D : Fin (m+1) → Body (m+2)) (i : Fin (m+1))
    (t : ℝ≥0) (R : Body (m+2)) :
    μ (Function.update D i (t • D i+R)) = t • μ D + μ (Function.update D i R) := by
  have first := area_update_head μ area D i (D i)
  rw [Function.update_eq_self] at first
  rw [area_update_head μ area D i (t • D i+R),area_first_smul_add μ area,
    ← first,← area_update_head μ area D i R]

theorem mixedArea_summand_domination (D E : Fin (m+1) → Body (m+2)) (t : Fin (m+1) → ℝ≥0)
    (summand : ∀ i, ∃ R : Body (m+2), E i = t i • D i + R) :
    (∏ i, t i) • μ D ≤ μ E := by
  classical
  have step (s : Finset (Fin (m+1))) :
      (∏ i ∈ s, t i) • μ D ≤ μ (s.piecewise E D) := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      obtain ⟨R,hR⟩ := summand i
      let F := s.piecewise E D
      have he : F i = D i := Finset.piecewise_eq_of_notMem _ _ _ hi
      have eq := mixedArea_update_summand μ area F i (t i) R
      rw [he,← hR] at eq
      rw [Finset.prod_insert hi, mul_smul,Finset.piecewise_insert, eq]
      refine le_trans ?_ (Measure.le_add_right le_rfl)
      intro S
      simp only [Measure.smul_apply,ENNReal.smul_def,smul_eq_mul]
      exact mul_le_mul_right (ih S) _
  simpa only [Finset.piecewise_univ] using step Finset.univ

def groupSum {n k : ℕ} (D : Fin k → Body n) (I : Finset (Fin k)) : Body n := ∑ i ∈ I, D i

theorem mixedArea_thickened_domination (D : Fin (m+1) → Body (m+2)) (I : Finset (Fin (m+1)))
    (t : ℝ≥0) :
    t ^ Iᶜ.card • μ D ≤
      μ (fun _ => groupSum D I + t • (groupSum D Iᶜ + ballBody (m+2))) := by
  classical
  let T := fun i : Fin (m+1) => if i ∈ I then (1 : ℝ≥0) else t
  have hf : Finset.univ.filter (fun i => i ∉ I) = Iᶜ := by ext i; simp
  have ht : (∏ i, T i) = t ^ Iᶜ.card := by simp [T,Finset.prod_ite,hf]
  rw [← ht]
  apply mixedArea_summand_domination μ area
  intro i
  by_cases hi : i ∈ I
  · refine ⟨groupSum D (I.erase i) + t • (groupSum D Iᶜ + ballBody _),?_⟩
    have he : D i + groupSum D (I.erase i) = groupSum D I := Finset.add_sum_erase _ _ hi
    simp only [T,if_pos hi,one_smul, ← add_assoc, he]
  · have hc := Finset.mem_compl.mpr hi
    have he : D i + groupSum D (Iᶜ.erase i) = groupSum D Iᶜ := Finset.add_sum_erase _ _ hc
    refine ⟨groupSum D I + t • (groupSum D (Iᶜ.erase i) + ballBody _),?_⟩
    simp only [T,if_neg hi,← he,smul_add]
    abel

end AFEquality
end
end

/- AFStrictMixedMonotonicity -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/StrictMixedMonotonicity.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality
open MeasureTheory Set
open scoped NNReal Pointwise

theorem bodyVolume_lt_of_proper_inclusion {n : ℕ} {Q P : Body n}
    (inc : (Q : Set (Space n)) ⊆ (P : Set _)) (full : (interior (P : Set (Space n))).Nonempty)
    (proper : ¬ (P : Set (Space n)) ⊆ (Q : Set _)) : bodyVolume Q < bodyVolume P := by
  have hn : ¬ interior (P : Set (Space n)) ⊆ (Q : Set _) := by
    intro h
    have hc := closure_minimal h Q.isCompact.isClosed
    rw [P.convex.closure_interior_eq_closure_of_nonempty_interior full,P.isCompact.isClosed.closure_eq] at hc
    exact proper hc
  have nonempty : (interior (P : Set (Space n)) \ (Q : Set (Space n))).Nonempty := by
    obtain ⟨x,hx,hq⟩ := Set.not_subset.mp hn
    exact ⟨x,hx,hq⟩
  have hpos := (isOpen_interior.sdiff Q.isCompact.isClosed).measure_pos volume nonempty
  have hs : interior (P : Set (Space n)) \ (Q : Set (Space n)) ⊆
      (P : Set (Space n)) \ (Q : Set (Space n)) :=
    fun _ hx => ⟨interior_subset hx.1,hx.2⟩
  have hmeasure := hpos.trans_le (measure_mono hs)
  have hr := ENNReal.toReal_pos hmeasure.ne' (measure_ne_top_of_subset (fun _ hx => hx.1) P.isCompact.measure_ne_top)
  change 0 < volume.real ((P : Set (Space n)) \ (Q : Set (Space n))) at hr
  rw [measureReal_sdiff inc Q.isCompact.measurableSet P.isCompact.measure_ne_top] at hr
  exact sub_pos.mp hr

variable {m : ℕ}
variable (μ : (Fin (m+1) → Body (m+2)) → Measure (Sphere (m+2)))
variable (area : ∀ D, IsMixedAreaMeasure D (μ D))
include area

theorem mixedVolume_lt_of_summands {P Q : Body (m+2)}
    (inc : (Q : Set (Space (m+2))) ⊆ (P : Set _)) (volumeGap : bodyVolume Q < bodyVolume P)
    (E : Fin (m+1) → Body (m+2))
    (summand : ∀ i B, (B = P ∨ B = Q) → ∃ (c : ℝ≥0) (R : Body (m+2)), 0 < c ∧ E i = c • B + R) :
    mixedVolume (Fin.cons Q E) < mixedVolume (Fin.cons P E) := by
  classical
  letI : ∀ D, IsFiniteMeasure (μ D) := fun D => (area D).1
  have hi (B : Body (m+2)) (D) : Integrable (sphereSupport B) (μ D) :=
    (sphereSupport B).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  by_contra! rev
  have zero (D : Fin (m+1) → Body (m+2)) (hD : ∀ i, D i = P ∨ D i = Q) :
      mixedVolume (Fin.cons P D) = mixedVolume (Fin.cons Q D) := by
    choose c R pos eq using fun i => summand i (D i) (hD i)
    have hdom := mixedArea_summand_domination μ area D E c fun i => ⟨R i,eq i⟩
    let f := fun u : Sphere (m+2) => sphereSupport P u - sphereSupport Q u
    have hpos (u : Sphere (m+2)) : 0 ≤ f u := sub_nonneg.mpr
      ((support_le Q (innerSL ℝ u.val)).mpr fun _ hx => le_support P _ (inc hx))
    have H := integral_mono_measure hdom (Filter.Eventually.of_forall hpos) ((hi P E).sub (hi Q E))
    change (∫ u, sphereSupport P u - sphereSupport Q u ∂((∏ i, c i) • μ D)) ≤
      ∫ u, sphereSupport P u - sphereSupport Q u ∂(μ E) at H
    rw [integral_smul_nnreal_measure, integral_sub (hi P D) (hi Q D),integral_sub (hi P E) (hi Q E),
      (area D).2, (area D).2, (area E).2, (area E).2] at H
    have cp : 0 < ((∏ i, c i : ℝ≥0) : ℝ) := by exact_mod_cast Finset.prod_pos fun i _ => pos i
    have dp : 0 < ((m+2 : ℕ) : ℝ) := by positivity
    have en : ((m+2 : ℕ) : ℝ)*mixedVolume (Fin.cons P E) -
        ((m+2 : ℕ) : ℝ)*mixedVolume (Fin.cons Q E) ≤ 0 := sub_nonpos.mpr (mul_le_mul_of_nonneg_left rev dp.le)
    have hle := H.trans en
    change ((∏ i, c i : ℝ≥0):ℝ) * _ ≤ 0 at hle
    rw [← mul_sub] at hle
    have H' := nonpos_of_mul_nonpos_right hle cp
    exact le_antisymm (sub_nonpos.mp (nonpos_of_mul_nonpos_right H' dp))
      (mixedVolume_mono_of_area (area D) inc)
  have same (s : Finset (Fin (m+2))) :
      mixedVolume (s.piecewise (fun _ => P) (fun _ => Q)) = bodyVolume Q := by
    induction s using Finset.induction_on with
    | empty => simp [mixedVolume_self]
    | insert i s hmem ih =>
      let D := s.piecewise (fun _ : Fin (m+2) => P) (fun _ => Q)
      have he : D i = Q := Finset.piecewise_eq_of_notMem _ _ _ hmem
      have hf := mixedVolume_update_first D i (D i)
      rw [Function.update_eq_self,he] at hf
      rw [Finset.piecewise_insert, mixedVolume_update_first]
      exact (zero _ (fun k => by
        by_cases hk : (Equiv.swap 0 i) k.succ ∈ s <;>
          simp [Fin.tail,Finset.piecewise,hk])).trans (hf.symm.trans ih)
  have eq := same Finset.univ
  rw [Finset.piecewise_univ,mixedVolume_self] at eq
  exact volumeGap.ne eq.symm

end AFEquality
end
end

/- AFPositiveFacetMatrix -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/PositiveFacetMatrix.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped Pointwise RealInnerProductSpace NNReal
variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem summand_of_positive_pencil {n : ℕ} (K E B : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) (hk : IsPolytope K)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫))
    (href : faceRefines K B) (pencil : ∃ (t : ℝ) (J : Body n), 0 < t ∧ E = J + t • K) :
    ∃ (c : ℝ≥0) (T : Body n), 0 < c ∧ E = c • B + T := by
  obtain ⟨a,L,ha,_,_,eq⟩ := exists_minkowski_complement_on_simple_fan K B u b hb he hk simple href
  obtain ⟨t,J,ht,rfl⟩ := pencil
  let c := t/a
  have hc : 0 < c := div_pos ht ha
  refine ⟨⟨c,hc.le⟩,J+c • L,by exact_mod_cast hc,?_⟩
  change J+t • K = c • B + (J+c • L)
  have hc' : c * a = t := div_mul_cancel₀ _ ha.ne'
  rw [← hc',← smul_smul,← eq,smul_add]
  abel

private theorem project_positive_summand {n : ℕ} (E B : Body (n+1)) (u : Sphere (n+1))
    (summand : ∃ (c : ℝ≥0) (T : Body (n+1)), 0 < c ∧ E = c • B + T) :
    ∃ (c : ℝ≥0) (T : Body n), 0 < c ∧ projectedFace E u = c • projectedFace B u + T := by
  obtain ⟨c,T,hc,rfl⟩ := summand
  refine ⟨c,projectedFace T u,hc,?_⟩
  change projectedFace ((c:ℝ) • B + T) u = (c:ℝ) • projectedFace B u + _
  rw [projectedFace_add,projectedFace_smul B u (show 0 < (c:ℝ) from hc)]

theorem supportMatrix_positive_on_contacts (K H : Body (m+3)) (D : Fin m → Body (m+3))
    (u : ι → Sphere (m+3)) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion (fun i => (u i).val) b)
    (simple : ∀ x ∈ (K : Set (Space (m+3))).extremePoints ℝ,
      Function.Bijective (fun y : Space (m+3) => fun i : activeSet (fun i => (u i).val) b x => ⟪(u i).val,y⟫))
    (tight : ∀ i, h K (u i).val = b i)
    (X : ι → Body (m+3)) (a : ι → ℝ) (ha : ∀ j, 0 < a j) (refX : ∀ i, faceRefines K (X i))
    (coord : ∀ j i, h (X j) (u i).val = (if i=j then 1 else 0) + a j * h K (u i).val)
    (summand : ∀ i B, faceRefines K B → ∃ (c : ℝ≥0) (T : Body (m+3)), 0 < c ∧ (Fin.cons H D : Fin (m+1) → Body (m+3)) i = c • B + T)
    (i j : ι) (ne : i ≠ j) : 0 ≤ supportMatrix K H D u X a i j ∧
    ((exposedFace K (u i).val ∩ exposedFace K (u j).val).Nonempty → 0 < supportMatrix K H D u X a i j) := by
  let z := u i
  let Q := projectedFace (a j • K) z
  let P := projectedFace (X j) z
  let E : Fin (m+1) → Body (m+2) := Fin.cons (projectedFace H z) (fun k => projectedFace (D k) z)
  have facet_eq : Q = a j • projectedFace K z := projectedFace_smul K z (ha j)
  obtain ⟨inc,gap⟩ := basis_facet_variation K (X j) u b he (fun x hx => (simple x hx).1)
    (refX j) (ha j) j (coord j) i ne
  rw [← facet_eq] at inc gap
  have key : supportMatrix K H D u X a i j =
      (mixedVolume (Fin.cons P E) - mixedVolume (Fin.cons Q E)) / (m+3 : ℝ) := by
    change facetRow H D z (X j) - a j * facetRow H D z K = _
    rw [← facetRow_smul H D z _ (ha j).le,facetRow,facetRow,← sub_div]
    rfl
  rw [key]
  have den : 0 < (m+3:ℝ) := by positivity
  constructor
  · exact div_nonneg (sub_nonneg.mpr (mixedVolume_mono_of_area (mixedAreaMeasure_represents E) inc)) den.le
  · intro meet
    have notsubset : ¬ (P : Set (Space (m+2))) ⊆ (Q : Set _) := by
      intro sub
      have bound := (support_le P (innerSL ℝ (tangentCoordinates z (u j).val))).mpr fun _ hx => le_support Q _ (sub hx)
      change h P _ ≤ h Q _ at bound
      linarith only [bound,gap meet]
    have interiorQ : (interior (Q : Set (Space (m+2)))).Nonempty := by
      rw [facet_eq,ConvexBody.coe_smul,interior_smul₀ (ha j).ne']
      exact (projectedFace_interior_of_simple K u b he (fun x hx => (simple x hx).2) i (tight i)).smul_set
    have inc' : (Q : Set (Space (m+2))) ⊆ (P : Set _) := inc
    have vol := bodyVolume_lt_of_proper_inclusion inc' (interiorQ.mono (interior_mono inc')) notsubset
    apply div_pos (sub_pos.mpr _) den
    apply mixedVolume_lt_of_summands (fun F => (mixedAreaMeasure F).toMeasure) mixedAreaMeasure_represents inc' vol E
    intro k Y choice
    have ident : E k = projectedFace ((Fin.cons H D : Fin (m+1) → Body (m+3)) k) z := by
      refine Fin.cases ?_ (fun l => ?_) k <;> rfl
    rw [ident]
    rcases choice with rfl|rfl
    · exact project_positive_summand _ (X j) z (summand k (X j) (refX j))
    · exact project_positive_summand _ (a j • K) z (summand k _ ((faceRefines.refl K).smul (ha j).le))

theorem facetRow_self_positive (K H : Body (m+3)) (D : Fin m → Body (m+3)) (u : Sphere (m+3))
    (full : (interior (projectedFace H u : Set (Space (m+2)))).Nonempty)
    (refH : faceRefines K H)
    (summand : ∀ i B, faceRefines K B → ∃ (c : ℝ≥0) (T : Body (m+3)), 0 < c ∧ (Fin.cons H D : Fin (m+1) → Body (m+3)) i = c • B + T) :
    0 < afVolume (projectedFace H u) (projectedFace H u) (fun j => projectedFace (D j) u) := by
  let P := projectedFace H u
  let E : Fin (m+1) → Body (m+2) := Fin.cons P (fun j => projectedFace (D j) u)
  obtain ⟨x,hx⟩ := exposedFace_nonempty H u.val
  let Q := pointBody (tangentCoordinates u x)
  have inc : (Q : Set (Space (m+2))) ⊆ (P : Set _) := by
    apply Set.singleton_subset_iff.mpr
    change tangentCoordinates u x ∈ (projectedFace H u : Set _)
    rw [coe_projectedFace_eq_image_tangentCoordinates]
    exact ⟨x,hx,rfl⟩
  have vP : 0 < bodyVolume P := ENNReal.toReal_pos
    (MeasureTheory.Measure.measure_pos_of_nonempty_interior MeasureTheory.volume full).ne' P.isCompact.measure_ne_top
  have vQ : bodyVolume Q = 0 := by
    change MeasureTheory.volume.real ({tangentCoordinates u x} : Set (Space (m+2))) = 0
    simp [MeasureTheory.measureReal_def]
  have bound := mixedVolume_lt_of_summands (fun F => (mixedAreaMeasure F).toMeasure) mixedAreaMeasure_represents inc
    (lt_of_eq_of_lt vQ vP) E (by
      intro k Y choice
      have eq : E k = projectedFace ((Fin.cons H D : Fin (m+1) → Body (m+3)) k) u := by
        refine Fin.cases ?_ (fun _ => ?_) k <;> rfl
      rw [eq]
      rcases choice with rfl|rfl
      · exact project_positive_summand _ H u (summand k H refH)
      · simpa only [projectedFace_pointBody] using
          project_positive_summand _ (pointBody x) u (summand k _ (faceRefines_pointBody K x)))
  rw [mixedVolume_point (Ks := Fin.cons Q E) 0 (tangentCoordinates u x) (Fin.cons_zero ..)] at bound
  exact bound

end AFEquality.FacetMatrix
end
end

/- AFTightPresentation -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/TightPresentation.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem supportRegion_tight (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (hb : ∀ i, 0 < b i) (he : (K : Set _) = supportRegion u b) :
    (K : Set (Space n)) = supportRegion (fun i : {i // h K (u i) = b i} => u i) (fun i => b i) := by
  classical
  ext z
  constructor
  · exact fun hz i => (he ▸ hz : z ∈ supportRegion u b) i
  · intro hz
    by_contra hn
    have bad : ∃ i, b i < ⟪u i,z⟫ := by
      by_contra! hall
      exact hn (he.symm ▸ hall)
    obtain ⟨k,hk⟩ := bad
    let r := fun i => ⟪u i,z⟫ / b i
    obtain ⟨i,_,greatest⟩ := Finset.exists_max_image Finset.univ r ⟨k,Finset.mem_univ _⟩
    have hmax : 1 < r i := ((one_lt_div (hb k)).mpr hk).trans_le (greatest k (Finset.mem_univ _))
    have hr : 0 < r i := zero_lt_one.trans hmax
    let y := (r i)⁻¹ • z
    have ye (j : ι) : ⟪u j,y⟫ = ⟪u j,z⟫ / r i := by simp [y,div_eq_inv_mul,real_inner_smul_right]
    have hy : y ∈ supportRegion u b := by
      intro j
      rw [ye,div_le_iff₀ hr]
      have := (div_le_iff₀ (hb j)).mp (greatest j (Finset.mem_univ _))
      linarith only [this, mul_comm (b j) (r i)]
    have equality : ⟪u i,y⟫ = b i := by rw [ye,div_eq_iff hr.ne']; dsimp [r]; field_simp [(hb i).ne']
    have hyK : y ∈ (K : Set _) := by rw [he]; exact hy
    have ht : h K (u i) = b i := le_antisymm
      ((support_le K _).mpr fun x hx => (he ▸ hx : x ∈ supportRegion u b) i)
      (equality ▸ le_support K (innerSL ℝ (u i)) hyK)
    have bound := hz ⟨i,ht⟩
    exact hmax.not_ge ((div_le_one (hb i)).mpr bound)

theorem tight_presentation_simple (K : Body n) (u : ι → Space n) (b : ι → ℝ)
    (he : (K : Set _) = supportRegion u b)
    (simple : ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet u b x => ⟪u i,y⟫)) :
    Function.Injective (fun i : {i // h K (u i) = b i} => u i) ∧
    ∀ x ∈ (K : Set (Space n)).extremePoints ℝ,
      Function.Bijective (fun y : Space n => fun i : activeSet
        (fun j : {i // h K (u i) = b i} => u j) (fun j => b j) x => ⟪u i.val.val,y⟫) := by
  classical
  let T := {i // h K (u i) = b i}
  constructor
  · intro j k eq
    change u j.val = u k.val at eq
    by_contra neq
    have ne : k.val ≠ j.val := fun e => neq (Subtype.ext e.symm)
    obtain ⟨x,hx,rest⟩ := exists_relative_interior_point K u b he (fun x h => (simple x h).2) j.val j.property
    have ht := rest k.val ne
    have hbj : b j.val = b k.val := j.property.symm.trans ((congrArg (h K) eq).trans k.property)
    rw [← eq, hx,hbj] at ht
    exact (lt_irrefl _ ht)
  · intro x hx
    let I := activeSet u b x
    let J := activeSet (fun j : T => u j) (fun j => b j) x
    have tight (i : I) : h K (u i) = b i := by
      have hi : ⟪u i,x⟫ = b i := (Finset.mem_filter.mp i.property).2
      exact le_antisymm ((support_le K _).mpr fun z hz => (he ▸ hz : z ∈ supportRegion u b) i)
        (hi ▸ le_support K (innerSL ℝ (u i)) hx.1)
    let e : I ≃ J :=
      { toFun i := ⟨⟨i,tight i⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp i.property).2⟩⟩
        invFun j := ⟨j.val.val,Finset.mem_filter.mpr ⟨Finset.mem_univ _,(Finset.mem_filter.mp j.property).2⟩⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    constructor
    · intro y z hy
      apply (simple x hx).1
      exact funext fun i => congrFun hy (e i)
    · intro v
      obtain ⟨y,hy⟩ := (simple x hx).2 (fun i => v (e i))
      refine ⟨y,funext fun j => ?_⟩
      have H := congrFun hy (e.symm j)
      change ⟪u j.val.val,y⟫ = v (e (e.symm j)) at H
      simpa only [Equiv.apply_symm_apply] using H

end AFEquality.FacetMatrix
end
end

/- AFSimpleFacetChart -/
section
/-
SPDX-License-Identifier: Apache-2.0
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted from Julius Chandler, XTT. Import paths and proof expressions adjusted for 4.36.
https://github.com/xttglobal/alexandrov-fenchel-equality/blob/35a6b97569f3ea5f1fc1ce87af6aec5d96c257f5/AFEquality/SimpleFacetChart.lean
Project reference lsernau/abc-lean, commit 6b1a33c1a32933e35fb9584b09ac00f74f4eea16.
Full notices and Apache License, Version 2.0 in the entry file.
-/

noncomputable section
namespace AFEquality.FacetMatrix
open Set
open scoped RealInnerProductSpace Pointwise

structure SimpleFacetChart (n : ℕ) (ι : Type*) [Fintype ι] [DecidableEq ι] where
  body : Body n
  poly : IsPolytope body
  centered : (0 : Space n) ∈ interior (body : Set _)
  normal : ι → Sphere n
  injective : Function.Injective normal
  present : (body : Set _) = supportRegion (fun i => (normal i).val) (fun i => h body (normal i).val)
  simple : ∀ x ∈ (body : Set (Space n)).extremePoints ℝ,
    Function.Bijective (fun y : Space n => fun i : activeSet (fun j => (normal j).val)
      (fun j => h body (normal j).val) x => ⟪(normal i).val,y⟫)

variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem SimpleFacetChart.height_pos (A : SimpleFacetChart n ι) (i : ι) : 0 < h A.body (A.normal i).val := by
  apply support_pos_of_zero_mem_interior A.centered
  intro hv
  simpa [hv] using mem_sphere_zero_iff_norm.mp (A.normal i).property

theorem exists_simple_facet_chart (K : Body (n+1)) (poly : IsPolytope K)
    (centered : (0 : Space (n+1)) ∈ interior (K : Set _)) :
    ∃ (ι : Type) (ft : Fintype ι) (de : DecidableEq ι) (_ : Nonempty ι)
      (A : @SimpleFacetChart (n+1) ι ft de), faceRefines A.body K := by
  classical
  obtain ⟨u,b,R,he,hp,h0,hs,ref⟩ := exists_simple_refinement K poly centered
  let T := {i // h R (u i).val = b i}
  let un := fun i : T => u i
  have hb (i) : 0 < b i := lt_of_lt_of_le (support_pos_of_zero_mem_interior h0
    (fun hr => by simpa [hr] using mem_sphere_zero_iff_norm.mp (u i).property))
    ((support_le R _).mpr fun x hx => (he ▸ hx : x ∈ supportRegion (fun i => (u i).val) b) i)
  have tight := supportRegion_tight R _ b hb he
  obtain ⟨inj,simple⟩ := tight_presentation_simple R (fun i => (u i).val) b he hs
  have bh : (fun i : T => b i.val) = fun i => h R (un i).val := funext fun i => i.property.symm
  rw [bh] at tight simple
  have nonempty : Nonempty T := by
    by_contra hn
    letI : IsEmpty T := not_nonempty_iff.mp hn
    obtain ⟨x,hx⟩ := R.isCompact.extremePoints_nonempty R.nonempty
    obtain ⟨z,w,ne⟩ := exists_pair_ne (Space (n+1))
    apply ne
    apply (simple x hx).1
    exact funext fun j => isEmptyElim j.val
  exact ⟨T,inferInstance,inferInstance,nonempty,
    ⟨R,hp,h0,un,fun _ _ eq => inj (congrArg Subtype.val eq),tight,simple⟩,ref⟩

theorem SimpleFacetChart.signed_pencil (A : SimpleFacetChart n ι) (H : Body n)
    (B : Body n) (polyB : IsPolytope B) (refB : faceRefines A.body B)
    {t : ℝ} (ht : 0 < t) (hH : H = B+t • A.body) (v : ι → ℝ) :
    ∃ (P : Body n) (c : ℝ), IsPolytope P ∧ faceRefines A.body P ∧ 0 < c ∧
      ∀ i, h P (A.normal i).val - c*h H (A.normal i).val = v i := by
  obtain ⟨Q,a,ha,hQ,ref,_,coord⟩ :=
    signed_support_realization A.body (fun j => (A.normal j).val) (fun j => h A.body (A.normal j).val)
      A.height_pos A.present A.poly A.simple v
  let c := a/t
  have hc : 0 < c := div_pos ha ht
  have ct : c*t = a := div_mul_cancel₀ a ht.ne'
  refine ⟨Q+c • B,c,hQ.add (polyB.smul c),ref.add (refB.smul hc.le),hc,?_⟩
  intro i
  rw [hH,h_add,h_add,h_smul hc.le,h_smul ht.le,coord i rfl]
  nlinarith only [congrArg (fun r => r*h A.body (A.normal i).val) ct]

end AFEquality.FacetMatrix
end
end
