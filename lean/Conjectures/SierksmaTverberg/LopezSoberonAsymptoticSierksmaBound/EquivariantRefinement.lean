import Mathlib

/-
Adapted from Pablo Soberón's formalization of A. Lopez and P. Soberón,
Asymptotically sharp bounds for the number of Tverberg partitions, arXiv:2612.22686.
SPDX-License-Identifier: Apache-2.0
License: https://www.apache.org/licenses/LICENSE-2.0
Source and license at the exact revision:
https://github.com/psoberon-math/asymptotic-sierksma-lean/tree/1709524d166daa31cb7108233faaafb819f62c0e
Each named section corresponds to the source file of that name in AsymptoticSierksma.
Changed module boundaries, library interfaces, selected proofs and instances for
the 4.36 environment. The quantitative prime input is furnished separately by
the public SubfishMediumPnt theorem. Only the affine lower bounds are targeted.
-/

/-! ### BarycentricMesh -/
section PortBarycentricMesh
/-!
# Barycentric contraction

The exact nested-face estimate is proved by cancelling the smaller-face
sum. It applies to arbitrary indexed points in a real normed space and
then bounds the diameter of every chain simplex by `N/(N+1)` times the
original diameter. No affine independence is needed.
-/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {ι E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The ordinary average of a finite indexed family of points. -/
def faceAverage (s : Finset ι) (v : ι → E) : E :=
  (s.card : ℝ)⁻¹ • ∑ i ∈ s, v i

lemma card_smul_faceAverage (s : Finset ι) (hs : s.Nonempty) (v : ι → E) :
    (s.card : ℝ) • faceAverage s v = ∑ i ∈ s, v i := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  simp [faceAverage, smul_smul, hn]

lemma faceAverage_sub (s : Finset ι) (hs : s.Nonempty) (v : ι → E) (x : E) :
    faceAverage s v-x = (s.card : ℝ)⁻¹ • ∑ i ∈ s, (v i-x) := by
  have hn : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  rw [Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_sub, smul_smul, inv_mul_cancel₀ hn, one_smul]
  rfl

/-- Averaging points within distance `D` of `x` remains within that distance. -/
theorem faceAverage_dist_le (s : Finset ι) (hs : s.Nonempty) (v : ι → E)
    (x : E) (D : ℝ) (hD : ∀ i ∈ s, dist (v i) x ≤ D) :
    dist (faceAverage s v) x ≤ D := by
  have hn : 0 < (s.card : ℝ) := by exact_mod_cast hs.card_pos
  rw [dist_eq_norm,faceAverage_sub s hs, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (inv_nonneg.mpr hn.le)]
  calc
    _ ≤ (s.card : ℝ)⁻¹ * ∑ i ∈ s, ‖v i-x‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hn.le)
    _ ≤ (s.card : ℝ)⁻¹ * ∑ _i ∈ s, D := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hn.le)
      exact Finset.sum_le_sum (fun i hi => by simpa only [dist_eq_norm] using hD i hi)
    _ = D := by simp [hn.ne']


lemma faceAverage_eq_centroid (s : Finset ι) (hs : s.Nonempty) (v : ι → E) :
    faceAverage s v=s.centroid ℝ v := by
  rw [Finset.centroid, Finset.affineCombination_eq_linear_combination _ _ _
    (s.sum_centroidWeights_eq_one_of_nonempty ℝ hs)]
  simp [faceAverage,Finset.centroidWeights,Finset.smul_sum]

lemma sum_sub_faceAverage (s : Finset ι) (hs : s.Nonempty) (v : ι → E) :
    (∑ i ∈ s, (v i-faceAverage s v))=0 := by
  rw [Finset.sum_sub_distrib,Finset.sum_const,←Nat.cast_smul_eq_nsmul ℝ,
    card_smul_faceAverage s hs,sub_self]

/-- Cancellation of the entire smaller face isolates the strict complement. -/
lemma faceAverage_sub_faceAverage [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) :
    faceAverage B v-faceAverage A v =
      (B.card : ℝ)⁻¹ • ∑ i ∈ B\A, (v i-faceAverage A v) := by
  rw [faceAverage_sub B (hA.mono hAB)]
  congr 1
  rw [←Finset.sum_sdiff hAB, sum_sub_faceAverage A hA,add_zero]


/-- Exact contraction for centroids of nested nonempty faces. -/
theorem faceAverage_nested_dist_le [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) (D : ℝ)
    (hdiam : ∀ i ∈ B, ∀ j ∈ B, dist (v i) (v j)≤D) :
    dist (faceAverage A v) (faceAverage B v) ≤
      (1-(A.card:ℝ)/(B.card:ℝ))*D := by
  have hB : B.Nonempty := hA.mono hAB
  have hb : 0<(B.card:ℝ) := by exact_mod_cast hB.card_pos
  rw [dist_comm, dist_eq_norm, faceAverage_sub_faceAverage A B hA hAB,
    norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hb.le)]
  calc
    _ ≤ (B.card:ℝ)⁻¹ * ∑ i ∈ B\A, ‖v i-faceAverage A v‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.mpr hb.le)
    _ ≤ (B.card:ℝ)⁻¹ * ∑ _i ∈ B\A, D := by
      apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr hb.le)
      apply Finset.sum_le_sum
      intro i hi
      have hbmem := (Finset.mem_sdiff.mp hi).1
      have hd := faceAverage_dist_le A hA v (v i) D
        (fun j hj => hdiam j (hAB hj) i hbmem)
      simpa only [dist_comm,dist_eq_norm] using hd
    _ = (1-(A.card:ℝ)/(B.card:ℝ))*D := by
      rw [Finset.sum_const, nsmul_eq_mul, Finset.card_sdiff_of_subset hAB,
        Nat.cast_sub (Finset.card_le_card hAB)]
      field_simp

/-- The dimension-only contraction factor is `N/(N+1)`. -/
theorem faceAverage_nested_dist_le_dimension [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) (N : ℕ)
    (hcard : B.card≤N+1) (D : ℝ) (hD : 0≤D)
    (hdiam : ∀ i ∈ B, ∀ j ∈ B, dist (v i) (v j)≤D) :
    dist (faceAverage A v) (faceAverage B v) ≤ (N:ℝ)/(N+1)*D := by
  apply (faceAverage_nested_dist_le A B hA hAB v D hdiam).trans
  apply mul_le_mul_of_nonneg_right _ hD
  have ha : 1≤(A.card:ℝ) := by exact_mod_cast hA.card_pos
  have hb : 0<(B.card:ℝ) := by exact_mod_cast (hA.mono hAB).card_pos
  have hc : (B.card:ℝ)≤(N:ℝ)+1 := by exact_mod_cast hcard
  have hn : 0<(N:ℝ)+1 := by positivity
  have hd : 1/((N:ℝ)+1) ≤ (A.card:ℝ)/(B.card:ℝ) := by
    apply (div_le_div_iff₀ hn hb).mpr
    nlinarith
  have he : 1-1/((N:ℝ)+1)=(N:ℝ)/(N+1) := by field_simp; ring
  linarith

/-- Diameter specialization for a finite set of original points. -/
theorem faceAverage_nested_diam [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) :
    dist (faceAverage A v) (faceAverage B v) ≤
      (1-(A.card:ℝ)/(B.card:ℝ))*Metric.diam (v '' (B : Set ι)) := by
  apply faceAverage_nested_dist_le A B hA hAB v
  intro i hi j hj
  exact Metric.dist_le_diam_of_mem ((B.finite_toSet.image v).isBounded)
    ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩

/-- The usual barycentric mesh constant, for indexed original points. -/
theorem faceAverage_nested_diam_dimension [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) (N : ℕ) (hcard : B.card≤N+1) :
    dist (faceAverage A v) (faceAverage B v) ≤
      (N:ℝ)/(N+1)*Metric.diam (v '' (B : Set ι)) := by
  apply faceAverage_nested_dist_le_dimension A B hA hAB v N hcard _ Metric.diam_nonneg
  intro i hi j hj
  exact Metric.dist_le_diam_of_mem ((B.finite_toSet.image v).isBounded)
    ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩


/-- Every chain of nonempty faces yields a barycentric simplex whose
vertex diameter contracts by the usual dimension factor. -/
theorem faceAverage_chain_diam_le [DecidableEq ι]
    (C : Finset (Finset ι)) (B : Finset ι) (v : ι → E) (N : ℕ)
    (hne : ∀ s ∈ C, s.Nonempty) (hsub : ∀ s ∈ C, s⊆B)
    (hchain : ∀ s ∈ C, ∀ t ∈ C, s⊆t ∨ t⊆s) (hcard : B.card≤N+1) :
    Metric.diam ((fun s => faceAverage s v) '' (C : Set (Finset ι))) ≤
      (N:ℝ)/(N+1)*Metric.diam (v '' (B : Set ι)) := by
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨s,hs,rfl⟩ _ ⟨t,ht,rfl⟩
  have hdiam : ∀ i ∈ B, ∀ j ∈ B,
      dist (v i) (v j)≤Metric.diam (v '' (B:Set ι)) := by
    intro i hi j hj
    exact Metric.dist_le_diam_of_mem ((B.finite_toSet.image v).isBounded)
      ⟨i,hi,rfl⟩ ⟨j,hj,rfl⟩
  rcases hchain s hs t ht with hst | hts
  · exact faceAverage_nested_dist_le_dimension s t (hne s hs) hst v N
      ((Finset.card_le_card (hsub t ht)).trans hcard) _ Metric.diam_nonneg
      (fun i hi j hj => hdiam i (hsub t ht hi) j (hsub t ht hj))
  · rw [dist_comm]
    exact faceAverage_nested_dist_le_dimension t s (hne t ht) hts v N
      ((Finset.card_le_card (hsub s hs)).trans hcard) _ Metric.diam_nonneg
      (fun i hi j hj => hdiam i (hsub s hs hi) j (hsub s hs hj))

/-- Mathlib centroid form of the exact nested-face contraction. -/
theorem centroid_nested_dist_le [DecidableEq ι] (A B : Finset ι)
    (hA : A.Nonempty) (hAB : A⊆B) (v : ι → E) :
    dist (A.centroid ℝ v) (B.centroid ℝ v) ≤
      (1-(A.card:ℝ)/(B.card:ℝ))*Metric.diam (v '' (B : Set ι)) := by
  rw [←faceAverage_eq_centroid A hA,←faceAverage_eq_centroid B (hA.mono hAB)]
  exact faceAverage_nested_diam A B hA hAB v

end AsymptoticSierksma
end
end PortBarycentricMesh

/-! ### GeometricTestMap -/
section PortGeometricTestMap
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

section Geometry
variable (I C : Type*) [Fintype I] [Fintype C]

/-- The ordinary real simplex on the original vertex labels. -/
abbrev RealSimplex := stdSimplex ℝ I

/-- Barycentric realization of the ordered deleted join. A position can carry
positive weight in at most one color. Zero weights retain every incident face. -/
abbrev DeletedJoin := {z : RealSimplex (I × C) //
  ∀ i c d, c ≠ d → z.val (i,c) * z.val (i,d) = 0}

/-- Join coordinates before identifying the irrelevant points in zero-weight
color factors. -/
abbrev JoinParameters := RealSimplex C × (C → RealSimplex I)

def JoinAdmissible (v : JoinParameters I C) : Prop :=
  ∀ i c d, c ≠ d →
    (v.1.val c * (v.2 c).val i) * (v.1.val d * (v.2 d).val i) = 0

abbrev DeletedJoinParameters := {v : JoinParameters I C // JoinAdmissible I C v}

/-- Forget zero-weight choices, obtaining actual barycentric coordinates. -/
def parametersToDeletedJoin (v : DeletedJoinParameters I C) : DeletedJoin I C :=
  ⟨⟨fun ic => v.val.1.val ic.2 * (v.val.2 ic.2).val ic.1, by
    constructor
    · intro ic
      exact mul_nonneg (v.val.1.property.1 ic.2) ((v.val.2 ic.2).property.1 ic.1)
    · rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp_rw [← Finset.mul_sum, fun c => (v.val.2 c).property.2, mul_one]
      exact v.val.1.property.2⟩, v.property⟩

/-- Total barycentric weight carried by a color. -/
def colorMass (z : DeletedJoin I C) (c : C) : ℝ := ∑ i : I, z.val.val (i,c)

theorem colorMass_nonneg (z : DeletedJoin I C) (c : C) : 0 ≤ colorMass I C z c :=
  Finset.sum_nonneg (fun i _ => z.val.property.1 (i,c))

theorem sum_colorMass (z : DeletedJoin I C) : (∑ c : C, colorMass I C z c) = 1 := by
  simp only [colorMass]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type]
  exact z.val.property.2

theorem colorMass_parameters (v : DeletedJoinParameters I C) (c : C) :
    colorMass I C (parametersToDeletedJoin I C v) c = v.val.1.val c := by
  simp only [colorMass, parametersToDeletedJoin]
  rw [← Finset.mul_sum, (v.val.2 c).property.2, mul_one]

theorem coordinate_zero_of_colorMass_zero (z : DeletedJoin I C) (c : C)
    (h : colorMass I C z c = 0) (i : I) : z.val.val (i,c) = 0 := by
  exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => z.val.property.1 (j,c))).mp h i (by simp)

variable [Nonempty I]

/-- The simplex point of a positive-weight color. -/
def normalizedColorPoint (z : DeletedJoin I C) (c : C) (hc : colorMass I C z c ≠ 0) :
    RealSimplex I :=
  ⟨fun i => z.val.val (i,c) / colorMass I C z c, by
    constructor
    · intro i
      exact div_nonneg (z.val.property.1 (i,c)) (colorMass_nonneg I C z c)
    · rw [← Finset.sum_div]
      exact div_self hc⟩

/-- Choices at zero-weight colors are harmless and can use any original vertex. -/
def colorPoint (z : DeletedJoin I C) (c : C) : RealSimplex I := by
  classical
  exact if hc : colorMass I C z c = 0 then
    ⟨Pi.single (Classical.choice ‹Nonempty I›) 1, single_mem_stdSimplex ℝ _⟩
  else normalizedColorPoint I C z c hc

theorem colorMass_mul_colorPoint (z : DeletedJoin I C) (c : C) (i : I) :
    colorMass I C z c * (colorPoint I C z c).val i = z.val.val (i,c) := by
  by_cases hc : colorMass I C z c = 0
  · rw [hc, zero_mul, coordinate_zero_of_colorMass_zero I C z c hc i]
  · simp only [colorPoint, dif_neg hc, normalizedColorPoint]
    exact mul_div_cancel₀ _ hc

/-- Canonical parameters recover every point of the barycentric deleted join. -/
def deletedJoinToParameters (z : DeletedJoin I C) : DeletedJoinParameters I C :=
  ⟨(⟨colorMass I C z, colorMass_nonneg I C z, sum_colorMass I C z⟩,
    colorPoint I C z), by
    intro i c d hcd
    change (colorMass I C z c * (colorPoint I C z c).val i) *
      (colorMass I C z d * (colorPoint I C z d).val i) = 0
    rw [colorMass_mul_colorPoint, colorMass_mul_colorPoint]
    exact z.property i c d hcd⟩

@[simp]
theorem parametersToDeletedJoin_rightInverse (z : DeletedJoin I C) :
    parametersToDeletedJoin I C (deletedJoinToParameters I C z) = z := by
  apply Subtype.ext
  apply Subtype.ext
  funext ic
  exact colorMass_mul_colorPoint I C z ic.2 ic.1

theorem parametersToDeletedJoin_surjective : Function.Surjective (parametersToDeletedJoin I C) :=
  fun z => ⟨deletedJoinToParameters I C z, parametersToDeletedJoin_rightInverse I C z⟩

/-- A full coloring succeeds precisely when its prescribed original-label
faces have a common image point. Boundary points and unused vertices are allowed. -/
def SuccessfulColoring {D : Type*} (f : RealSimplex I → D) (w : I → C) : Prop :=
  ∃ x : C → RealSimplex I,
    (∀ c i, w i ≠ c → (x c).val i = 0) ∧ ∀ c d, f (x c) = f (x d)

/-- The closed facet attached to a full coloring, including all its faces. -/
def InColoringFacet (w : I → C) (z : DeletedJoin I C) : Prop :=
  ∀ i c, w i ≠ c → z.val.val (i,c) = 0

/-- Success forces all blocks to be nonempty, without a genericity condition. -/
theorem SuccessfulColoring.surjective {D : Type*} {f : RealSimplex I → D}
    {w : I → C} (h : SuccessfulColoring I C f w) : Function.Surjective w := by
  classical
  obtain ⟨x, hx, _⟩ := h
  intro c
  by_contra hc
  have hz : ∀ i, (x c).val i = 0 := fun i => hx c i (by
    intro he; exact hc ⟨i,he⟩)
  have hs := (x c).property.2
  simp only [hz, Finset.sum_const_zero] at hs
  exact zero_ne_one hs

/-- Relabeling colors preserves the actual geometric success condition. -/
theorem SuccessfulColoring.relabel {D : Type*} {f : RealSimplex I → D}
    {w : I → C} (h : SuccessfulColoring I C f w) (e : Equiv.Perm C) :
    SuccessfulColoring I C f (fun i => e (w i)) := by
  obtain ⟨x,hx,hf⟩ := h
  refine ⟨fun c => x (e.symm c), ?_, fun c d => hf _ _⟩
  intro c i hi
  exact hx _ i (fun he => hi ((congrArg e he).trans (e.apply_symm_apply c)))

end Geometry
section Topology
variable (I C : Type*) [Fintype I] [Fintype C]

theorem continuous_simplex_coordinate (i : I) :
    Continuous (fun x : RealSimplex I => x.val i) :=
  (continuous_apply i).comp continuous_subtype_val

theorem isClosed_joinAdmissible : IsClosed {v : JoinParameters I C | JoinAdmissible I C v} := by
  simp only [JoinAdmissible, Set.setOf_forall]
  refine isClosed_iInter fun i => isClosed_iInter fun c =>
    isClosed_iInter fun d => isClosed_iInter fun _h => ?_
  exact isClosed_eq (show Continuous (fun v : JoinParameters I C =>
    (v.1.val c * (v.2 c).val i) * (v.1.val d * (v.2 d).val i)) by
      exact ((continuous_simplex_coordinate C c).comp continuous_fst |>.mul
        ((continuous_simplex_coordinate I i).comp ((continuous_apply c).comp continuous_snd))).mul
        ((continuous_simplex_coordinate C d).comp continuous_fst |>.mul
          ((continuous_simplex_coordinate I i).comp ((continuous_apply d).comp continuous_snd))))
    continuous_const

instance : CompactSpace (DeletedJoinParameters I C) :=
  isCompact_iff_compactSpace.mp (isClosed_joinAdmissible I C).isCompact

theorem continuous_parametersToDeletedJoin : Continuous (parametersToDeletedJoin I C) := by
  apply Continuous.subtype_mk
  apply Continuous.subtype_mk
  apply continuous_pi
  intro ic
  change Continuous (fun v : DeletedJoinParameters I C =>
    v.val.1.val ic.2 * (v.val.2 ic.2).val ic.1)
  exact ((continuous_simplex_coordinate C ic.2).comp
    (continuous_fst.comp continuous_subtype_val)).mul
    ((continuous_simplex_coordinate I ic.1).comp
      ((continuous_apply ic.2).comp (continuous_snd.comp continuous_subtype_val)))

variable [Nonempty I]

theorem quotientMap_parametersToDeletedJoin :
    Topology.IsQuotientMap (parametersToDeletedJoin I C) :=
  .of_surjective_continuous (parametersToDeletedJoin_surjective I C)
    (continuous_parametersToDeletedJoin I C)

end Topology

end AsymptoticSierksma
end
end PortGeometricTestMap

/-! ### ContinuousTestMap -/
section PortContinuousTestMap
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

section TestMap
variable (I C D : Type*) [Fintype I] [Fintype C] [Nonempty I]

/-- Adjoin the weight-detecting last coordinate to the geometric map. -/
def augmentedValue (f : RealSimplex I → D → ℝ) (x : RealSimplex I) : Option D → ℝ
  | none => 1
  | some j => f x j

/-- Weighted geometric values on the compact join parameter space. -/
def parameterTestValues (f : RealSimplex I → D → ℝ) (v : DeletedJoinParameters I C) :
    C → Option D → ℝ :=
  fun c j => v.val.1.val c * augmentedValue I D f (v.val.2 c) j

/-- Weighted values depend only on the actual deleted-join point, even at
zero-weight colors. -/
theorem parameterTestValues_eq_of_coordinates_eq (f : RealSimplex I → D → ℝ)
    (v w : DeletedJoinParameters I C)
    (h : parametersToDeletedJoin I C v = parametersToDeletedJoin I C w) :
    parameterTestValues I C D f v = parameterTestValues I C D f w := by
  have hw (c : C) : v.val.1.val c = w.val.1.val c := by
    have hh := congrArg (fun z => colorMass I C z c) h
    simpa only [colorMass_parameters] using hh
  funext c j
  by_cases hc : v.val.1.val c = 0
  · simp only [parameterTestValues, hc, ← hw c, zero_mul]
  · have hx : v.val.2 c = w.val.2 c := by
      apply Subtype.ext
      funext i
      apply mul_left_cancel₀ hc
      have hh := congrArg (fun z : DeletedJoin I C => z.val.val (i,c)) h
      simpa only [parametersToDeletedJoin, ← hw c] using hh
    simp only [parameterTestValues, hw c, hx]

/-- Weighted values on the actual barycentric deleted join. -/
def deletedJoinTestValues (f : RealSimplex I → D → ℝ) (z : DeletedJoin I C) :
    C → Option D → ℝ :=
  parameterTestValues I C D f (deletedJoinToParameters I C z)

@[simp]
theorem deletedJoinTestValues_parameters (f : RealSimplex I → D → ℝ)
    (v : DeletedJoinParameters I C) :
    deletedJoinTestValues I C D f (parametersToDeletedJoin I C v) =
      parameterTestValues I C D f v :=
  parameterTestValues_eq_of_coordinates_eq I C D f _ _
    (parametersToDeletedJoin_rightInverse I C _)

theorem continuous_parameterTestValues (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    Continuous (parameterTestValues I C D f) := by
  apply continuous_pi
  intro c
  apply continuous_pi
  intro j
  cases j with
  | none =>
      change Continuous (fun v : DeletedJoinParameters I C => v.val.1.val c * 1)
      exact ((continuous_simplex_coordinate C c).comp
        (continuous_fst.comp continuous_subtype_val)).mul continuous_const
  | some j =>
      change Continuous (fun v : DeletedJoinParameters I C => v.val.1.val c * f (v.val.2 c) j)
      exact ((continuous_simplex_coordinate C c).comp
        (continuous_fst.comp continuous_subtype_val)).mul
        ((continuous_apply j).comp (hf.comp
          ((continuous_apply c).comp (continuous_snd.comp continuous_subtype_val))))

/-- Continuity includes vanishing color weights, by compact quotient descent. -/
theorem continuous_deletedJoinTestValues (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    Continuous (deletedJoinTestValues I C D f) := by
  apply (quotientMap_parametersToDeletedJoin I C).continuous_iff.mpr
  have he : deletedJoinTestValues I C D f ∘ parametersToDeletedJoin I C =
      parameterTestValues I C D f := funext (deletedJoinTestValues_parameters I C D f)
  rw [he]
  exact continuous_parameterTestValues I C D f hf

/-- Projection onto the reduced coordinate representation, block by block. -/
def centerValues (g : C → D → ℝ) : C → D → ℝ :=
  fun c j => g c j - (∑ d : C, g d j) / (Fintype.card C : ℝ)

variable [Nonempty C]

theorem centerValues_eq_zero_iff (g : C → D → ℝ) :
    centerValues C D g = 0 ↔ ∀ c d, g c = g d := by
  constructor
  · intro h c d
    funext j
    have hc := congrFun (congrFun h c) j
    have hd := congrFun (congrFun h d) j
    change g c j - (∑ d : C, g d j) / (Fintype.card C : ℝ) = 0 at hc
    change g d j - (∑ d : C, g d j) / (Fintype.card C : ℝ) = 0 at hd
    linarith
  · intro h
    funext c j
    have hn : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    simp only [centerValues, fun d => congrFun (h d c) j, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, mul_div_cancel_left₀ _ hn, Pi.zero_apply, sub_self]

/-- The actual continuous test map into the reduced regular representation
repeated once for each geometric coordinate and once for the weights. -/
def geometricTestMap (f : RealSimplex I → D → ℝ) (z : DeletedJoin I C) :
    C → Option D → ℝ :=
  centerValues C (Option D) (deletedJoinTestValues I C D f z)

theorem continuous_geometricTestMap (f : RealSimplex I → D → ℝ) (hf : Continuous f) :
    Continuous (geometricTestMap I C D f) := by
  have hv := continuous_deletedJoinTestValues I C D f hf
  unfold geometricTestMap centerValues
  fun_prop

end TestMap
end AsymptoticSierksma
end
end PortContinuousTestMap

/-! ### TestMapZeros -/
section PortTestMapZeros
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable (I C D : Type*) [Fintype I] [Fintype C] [Nonempty I] [Nonempty C]

/-- The weights coordinate forces every color weight to be exactly the reciprocal
of the number of colors; the remaining coordinates force common f-images. -/
theorem geometricTestMap_zero_iff (f : RealSimplex I → D → ℝ) (z : DeletedJoin I C) :
    geometricTestMap I C D f z = 0 ↔
      (∀ c, colorMass I C z c = 1 / (Fintype.card C : ℝ)) ∧
      ∀ c d, f (colorPoint I C z c) = f (colorPoint I C z d) := by
  rw [geometricTestMap, centerValues_eq_zero_iff]
  have hn : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  constructor
  · intro h
    have hw (c d : C) : colorMass I C z c = colorMass I C z d := by
      have hh := congrFun (h c d) none
      simpa only [deletedJoinTestValues, parameterTestValues, deletedJoinToParameters,
        augmentedValue, mul_one] using hh
    have hweight (c : C) : colorMass I C z c = 1 / (Fintype.card C : ℝ) := by
      have hs := sum_colorMass I C z
      simp_rw [fun d => hw d c] at hs
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hs
      apply (eq_div_iff hn).mpr
      nlinarith [hs]
    refine ⟨hweight, ?_⟩
    intro c d
    funext j
    have hh := congrFun (h c d) (some j)
    change colorMass I C z c * f (colorPoint I C z c) j =
      colorMass I C z d * f (colorPoint I C z d) j at hh
    rw [hweight c, hweight d] at hh
    exact mul_left_cancel₀ (one_div_ne_zero hn) hh
  · rintro ⟨hw,hf⟩ c d
    funext j
    cases j with
    | none => change colorMass I C z c * 1 = colorMass I C z d * 1; rw [hw c, hw d]
    | some j =>
        change colorMass I C z c * f (colorPoint I C z c) j =
          colorMass I C z d * f (colorPoint I C z d) j
        rw [hw c, hw d, hf c d]

/-- Every zero in a closed coloring facet gives points in exactly its
prescribed original-label faces. Unused vertices do not require perturbation. -/
theorem successfulColoring_of_facet_zero (f : RealSimplex I → D → ℝ) (w : I → C)
    (z : DeletedJoin I C) (hz : InColoringFacet I C w z)
    (hzero : geometricTestMap I C D f z = 0) : SuccessfulColoring I C f w := by
  obtain ⟨hw,hf⟩ := (geometricTestMap_zero_iff I C D f z).mp hzero
  refine ⟨colorPoint I C z, ?_, hf⟩
  intro c i hi
  have he := colorMass_mul_colorPoint I C z c i
  rw [hz i c hi] at he
  have hn : colorMass I C z c ≠ 0 := by
    rw [hw c]
    exact one_div_ne_zero (by exact_mod_cast Fintype.card_ne_zero (α := C))
  exact (mul_eq_zero.mp he).resolve_left hn

/-- Equal positive weights for all colors. -/
def uniformColorWeights : RealSimplex C :=
  ⟨fun _ => 1 / (Fintype.card C : ℝ), by
    constructor
    · intro c; positivity
    · have hn : (Fintype.card C : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp [nsmul_eq_mul, hn]⟩

/-- Actual successful face witnesses supply a zero in the associated closed facet. -/
theorem exists_facet_zero_of_successfulColoring (f : RealSimplex I → D → ℝ) (w : I → C)
    (h : SuccessfulColoring I C f w) :
    ∃ z : DeletedJoin I C, InColoringFacet I C w z ∧ geometricTestMap I C D f z = 0 := by
  classical
  obtain ⟨x,hx,hf⟩ := h
  let v : DeletedJoinParameters I C := ⟨(uniformColorWeights C, x), by
    intro i c d hcd
    by_cases hc : w i = c
    · have hd : w i ≠ d := by rw [hc]; exact hcd
      simp only [hx d i hd, mul_zero]
    · simp only [hx c i hc, mul_zero, zero_mul]⟩
  refine ⟨parametersToDeletedJoin I C v, ?_, ?_⟩
  · intro i c hc
    change (1 / (Fintype.card C : ℝ)) * (x c).val i = 0
    rw [hx c i hc, mul_zero]
  · rw [geometricTestMap, deletedJoinTestValues_parameters, centerValues_eq_zero_iff]
    intro c d
    funext j
    cases j with
    | none => rfl
    | some j =>
        change (1 / (Fintype.card C : ℝ)) * f (x c) j =
          (1 / (Fintype.card C : ℝ)) * f (x d) j
        rw [hf c d]

/-- Exact geometric support criterion, valid for every map and in particular
for arbitrary continuous, nongeneric maps on the original simplex. -/
theorem facet_contains_zero_iff_successfulColoring (f : RealSimplex I → D → ℝ) (w : I → C) :
    (∃ z : DeletedJoin I C, InColoringFacet I C w z ∧ geometricTestMap I C D f z = 0) ↔
      SuccessfulColoring I C f w := by
  constructor
  · rintro ⟨z,hz,hzero⟩
    exact successfulColoring_of_facet_zero I C D f w z hz hzero
  · exact exists_facet_zero_of_successfulColoring I C D f w

end AsymptoticSierksma
end
end PortTestMapZeros

/-! ### ZeroFreeComplex -/
section PortZeroFreeComplex
noncomputable section
namespace AsymptoticSierksma
variable (I C : Type*) [Fintype I] [Fintype C]

/-- Finite nonempty faces of the ordered deleted join: at most one color at
each original position. -/
def IsDeletedJoinFace (s : Finset (I × C)) : Prop :=
  s.Nonempty ∧ ∀ i c d, (i,c) ∈ s → (i,d) ∈ s → c = d

def deletedJoinComplex : AbstractSimplicialComplex (I × C) where
  faces := {s | IsDeletedJoinFace I C s}
  isRelLowerSet_faces := by
    intro s hs
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    exact ⟨ht, fun i c d hc hd => hs.2 i c d (hts hc) (hts hd)⟩
  singleton_mem := by
    intro v
    classical
    refine ⟨Finset.singleton_nonempty _, ?_⟩
    intro i c d hc hd
    have h := (Finset.mem_singleton.mp hc).trans (Finset.mem_singleton.mp hd).symm
    exact congrArg Prod.snd h

/-- The closed geometric face, including its whole boundary. -/
def OnDeletedJoinFace (s : Finset (I × C)) (z : DeletedJoin I C) : Prop :=
  ∀ ic, ic ∉ s → z.val.val ic = 0

theorem onDeletedJoinFace_mono {s t : Finset (I × C)} (hst : s ⊆ t)
    {z : DeletedJoin I C} (hz : OnDeletedJoinFace I C s z) :
    OnDeletedJoinFace I C t z :=
  fun ic hic => hz ic (fun his => hic (hst his))

theorem isClosed_onDeletedJoinFace (s : Finset (I × C)) :
    IsClosed {z : DeletedJoin I C | OnDeletedJoinFace I C s z} := by
  simp only [OnDeletedJoinFace, Set.ofPred_forall]
  refine isClosed_iInter fun ic => isClosed_iInter fun _ => ?_
  exact isClosed_eq ((continuous_simplex_coordinate (I × C) ic).comp continuous_subtype_val)
    continuous_const

variable {D : Type*} [Nonempty I] [Nonempty C]

/-- A face is zero-free only when its entire closed realization avoids zeros. -/
def IsZeroFreeFace (f : RealSimplex I → D → ℝ) (s : Finset (I × C)) : Prop :=
  ∀ z : DeletedJoin I C, OnDeletedJoinFace I C s z → geometricTestMap I C D f z ≠ 0

/-- The actual closed zero-free faces form a subcomplex, without a
transversality or genericity assumption. -/
def zeroFreeComplex (f : RealSimplex I → D → ℝ) : PreAbstractSimplicialComplex (I × C) where
  faces := {s | IsDeletedJoinFace I C s ∧ IsZeroFreeFace I C f s}
  isRelLowerSet_faces := by
    rintro s ⟨hs,hzero⟩
    refine ⟨hs.1, ?_⟩
    intro t hts ht
    refine ⟨⟨ht, fun i c d hc hd => hs.2 i c d (hts hc) (hts hd)⟩, ?_⟩
    intro z hz
    exact hzero z (onDeletedJoinFace_mono I C hts hz)

theorem zeroFreeComplex_le (f : RealSimplex I → D → ℝ) :
    zeroFreeComplex I C f ≤ (deletedJoinComplex I C).toPreAbstractSimplicialComplex :=
  fun _ hs => hs.1

/-- The realization of the zero-free subcomplex. -/
def InZeroFreeRealization (f : RealSimplex I → D → ℝ) (z : DeletedJoin I C) : Prop :=
  ∃ s : Finset (I × C), s ∈ zeroFreeComplex I C f ∧ OnDeletedJoinFace I C s z

theorem testMap_ne_zero_on_zeroFreeRealization (f : RealSimplex I → D → ℝ)
    {z : DeletedJoin I C} (hz : InZeroFreeRealization I C f z) :
    geometricTestMap I C D f z ≠ 0 := by
  obtain ⟨s,hs,hzs⟩ := hz
  exact hs.2 z hzs

instance : CompactSpace (DeletedJoin I C) :=
  (parametersToDeletedJoin_surjective I C).compactSpace (continuous_parametersToDeletedJoin I C)

theorem isClosed_zeroFreeRealization (f : RealSimplex I → D → ℝ) :
    IsClosed {z : DeletedJoin I C | InZeroFreeRealization I C f z} := by
  classical
  have he : {z : DeletedJoin I C | InZeroFreeRealization I C f z} =
      ⋃ s : {s : Finset (I × C) // s ∈ zeroFreeComplex I C f},
        {z | OnDeletedJoinFace I C s.val z} := by
    ext z
    simp only [Set.mem_setOf_eq, InZeroFreeRealization, Set.mem_iUnion]
    exact ⟨fun ⟨s,hs,hz⟩ => ⟨⟨s,hs⟩,hz⟩, fun ⟨s,hz⟩ => ⟨s.val,s.property,hz⟩⟩
  rw [he]
  exact isClosed_iUnion_of_finite (fun s => isClosed_onDeletedJoinFace I C s.val)

/-- Compactness needed for finite equivariant simplicial approximation. -/
instance (f : RealSimplex I → D → ℝ) :
    CompactSpace {z : DeletedJoin I C // InZeroFreeRealization I C f z} :=
  isCompact_iff_compactSpace.mp (isClosed_zeroFreeRealization I C f).isCompact

end AsymptoticSierksma
end
end PortZeroFreeComplex

/-! ### BarycentricRefinement -/
section PortBarycentricRefinement
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {A : Type*} [Fintype A]

/-- Vertices of barycentric subdivision are the actual nonempty source faces. -/
abbrev BarycentricVertex (K : PreAbstractSimplicialComplex A) := {s : Finset A // s ∈ K}

/-- The explicit finite chains-of-faces barycentric subdivision. -/
def barycentricSubdivision (K : PreAbstractSimplicialComplex A) :
    AbstractSimplicialComplex (BarycentricVertex K) where
  faces := {t | t.Nonempty ∧ (t : Set (BarycentricVertex K)).Pairwise (fun s u => s.val ⊆ u.val ∨ u.val ⊆ s.val)}
  isRelLowerSet_faces := by
    intro t ht
    refine ⟨ht.1, ?_⟩
    intro u hut hu
    exact ⟨hu, ht.2.mono hut⟩
  singleton_mem := by
    intro v
    classical
    exact ⟨Finset.singleton_nonempty _, by simp⟩

/-- Every subdivision simplex has a maximum original face. -/
theorem barycentric_chain_has_max (K : PreAbstractSimplicialComplex A)
    (t : Finset (BarycentricVertex K)) (ht : t ∈ barycentricSubdivision K) :
    ∃ s ∈ t, ∀ u ∈ t, u.val ⊆ s.val := by
  classical
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image t (fun v => v.val.card) ht.1
  refine ⟨s,hs,?_⟩
  intro u hu
  by_cases he : u = s
  · subst u; exact Finset.Subset.refl _
  · rcases ht.2 hu hs he with hus | hsu
    · exact hus
    · exact (Finset.eq_of_subset_of_card_le hsu (hmax u hu)).ge

/-- Cardinality strictly orders the vertices of an inclusion chain. -/
theorem barycentric_chain_card_injective (K : PreAbstractSimplicialComplex A)
    (t : Finset (BarycentricVertex K)) (ht : t ∈ barycentricSubdivision K) :
    Set.InjOn (fun v : BarycentricVertex K => v.val.card) (t : Set (BarycentricVertex K)) := by
  intro s hs u hu he
  by_cases hsu : s = u
  · exact hsu
  · rcases ht.2 hs hu hsu with h | h
    · apply Subtype.ext
      exact Finset.eq_of_subset_of_card_le h he.ge
    · apply Subtype.ext
      exact (Finset.eq_of_subset_of_card_le h he.le).symm

/-- Barycentric subdivision does not increase simplex dimension. -/
theorem barycentric_chain_card_le (K : PreAbstractSimplicialComplex A)
    (t : Finset (BarycentricVertex K)) (ht : t ∈ barycentricSubdivision K)
    (s : BarycentricVertex K) (hmax : ∀ u ∈ t, u.val ⊆ s.val) :
    t.card ≤ s.val.card := by
  classical
  have hi := barycentric_chain_card_injective K t ht
  have hsub : t.image (fun v => v.val.card) ⊆ Finset.Icc 1 s.val.card := by
    intro n hn
    obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_Icc.mpr ⟨(K.isRelLowerSet_faces u.property).1.card_pos,
      Finset.card_le_card (hmax u hu)⟩
  have hcard := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hi] at hcard
  simpa using hcard

/-- The barycenter of an original face, in actual original barycentric coordinates. -/
def barycentricVertex (K : PreAbstractSimplicialComplex A) (s : BarycentricVertex K) :
    RealSimplex A := by
  classical
  refine ⟨fun a => if a ∈ s.val then 1 / (s.val.card : ℝ) else 0, ?_, ?_⟩
  · intro a
    change 0 ≤ if a ∈ s.val then 1 / (s.val.card : ℝ) else 0
    split_ifs <;> positivity
  · have hn : (s.val.card : ℝ) ≠ 0 := by
      exact_mod_cast (K.isRelLowerSet_faces s.property).1.card_ne_zero
    simp [Finset.sum_ite_mem, nsmul_eq_mul, hn]

@[simp]
theorem barycentricVertex_outside (K : PreAbstractSimplicialComplex A)
    (s : BarycentricVertex K) (a : A) (ha : a ∉ s.val) :
    (barycentricVertex K s).val a = 0 := by
  classical
  simp [barycentricVertex, ha]

/-- Coordinates of a barycenter are positive exactly at the vertices of its face. -/
theorem barycentricVertex_pos_iff (K : PreAbstractSimplicialComplex A)
    (s : BarycentricVertex K) (a : A) :
    0 < (barycentricVertex K s).val a ↔ a ∈ s.val := by
  classical
  have hn : (0 : ℝ) < s.val.card := by
    exact_mod_cast (K.isRelLowerSet_faces s.property).1.card_pos
  change (0 < if a ∈ s.val then 1 / (s.val.card : ℝ) else 0) ↔ a ∈ s.val
  by_cases ha : a ∈ s.val <;> simp [ha, hn]

end AsymptoticSierksma
end
end PortBarycentricRefinement

/-! ### BarycentricIteration -/
section PortBarycentricIteration
/-!
# Actual iterated barycentric mesh refinement

The vertices at each stage are the nonempty faces of the previous stage;
faces are inclusion chains, and the new point map takes their barycenters.
Every original dimension bound is preserved, while the mesh contracts by
`N/(N+1)` on each iteration and becomes smaller than every positive radius.
-/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
universe u v
variable {A : Type u} [Fintype A] {E : Type v}
  [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The actual point map on subdivision vertices. -/
def subdivisionPoint (K : PreAbstractSimplicialComplex A) (v : A → E)
    (s : BarycentricVertex K) : E := faceAverage s.val v

omit [Fintype A] in
/-- Every actual subdivision face satisfies the mesh contraction estimate. -/
theorem barycentric_subdivision_mesh (K : PreAbstractSimplicialComplex A) (v : A → E)
    (N : ℕ) (D : ℝ) (hD : 0≤D)
    (hcard : ∀ s ∈ K, s.card≤N+1)
    (hmesh : ∀ s ∈ K, Metric.diam (v '' (s : Set A))≤D)
    (t : Finset (BarycentricVertex K)) (ht : t ∈ barycentricSubdivision K) :
    Metric.diam (subdivisionPoint K v '' (t : Set (BarycentricVertex K))) ≤
      (N:ℝ)/(N+1)*D := by
  classical
  apply Metric.diam_le_of_forall_dist_le (by positivity)
  rintro _ ⟨s,hs,rfl⟩ _ ⟨u,hu,rfl⟩
  by_cases he : s=u
  · subst u
    simp only [dist_self]
    positivity
  · rcases ht.2 hs hu he with hsu | hus
    · exact (faceAverage_nested_diam_dimension s.val u.val
        ((K.isRelLowerSet_faces s.property).1) hsu v N (hcard u.val u.property)).trans
        (mul_le_mul_of_nonneg_left (hmesh u.val u.property) (by positivity))
    · rw [dist_comm]
      exact (faceAverage_nested_diam_dimension u.val s.val
        ((K.isRelLowerSet_faces u.property).1) hus v N (hcard s.val s.property)).trans
        (mul_le_mul_of_nonneg_left (hmesh s.val s.property) (by positivity))

/-- The same dimension bound survives actual subdivision. -/
theorem barycentric_subdivision_card (K : PreAbstractSimplicialComplex A) (N : ℕ)
    (hcard : ∀ s ∈ K, s.card≤N+1)
    (t : Finset (BarycentricVertex K)) (ht : t ∈ barycentricSubdivision K) : t.card≤N+1 := by
  obtain ⟨s,hs,hmax⟩ := barycentric_chain_has_max K t ht
  exact (barycentric_chain_card_le K t ht s hmax).trans (hcard s.val s.property)

/-- A finite abstract complex together with its actual vertex positions. -/
structure FiniteGeometricComplex (E : Type v) where
  Vertex : Type u
  finiteVertex : Fintype Vertex
  complex : PreAbstractSimplicialComplex Vertex
  point : Vertex → E

instance (K : FiniteGeometricComplex E) : Fintype K.Vertex :=
  K.finiteVertex

namespace FiniteGeometricComplex

/-- One genuine chains-of-faces subdivision with centroid positions. -/
def subdivide (K : FiniteGeometricComplex E) : FiniteGeometricComplex E where
  Vertex := BarycentricVertex K.complex
  finiteVertex := Fintype.ofFinite _
  complex := (barycentricSubdivision K.complex).toPreAbstractSimplicialComplex
  point := subdivisionPoint K.complex K.point

/-- Repeated actual barycentric subdivision, including the initial complex. -/
def iterate (K : FiniteGeometricComplex E) : ℕ → FiniteGeometricComplex E
  | 0 => K
  | n+1 => (iterate K n).subdivide

/-- The full geometric-power mesh estimate for actual iterated subdivision. -/
theorem iterate_card_mesh (K : FiniteGeometricComplex E)
    (N : ℕ) (D : ℝ) (hD : 0≤D)
    (hcard : ∀ s ∈ K.complex, s.card≤N+1)
    (hmesh : ∀ s ∈ K.complex, Metric.diam (K.point '' (s : Set K.Vertex))≤D) :
    ∀ r, (∀ s ∈ (K.iterate r).complex, s.card≤N+1) ∧
      (∀ s ∈ (K.iterate r).complex,
        Metric.diam ((K.iterate r).point '' (s : Set (K.iterate r).Vertex))≤
          ((N:ℝ)/(N+1))^r*D) := by
  intro r
  induction r with
  | zero =>
    dsimp only [iterate]
    constructor
    · exact hcard
    · intro s hs
      convert hmesh s hs using 1
      · rfl
      · simp
  | succ r ih =>
    dsimp only [iterate,subdivide]
    constructor
    · intro s hs
      exact barycentric_subdivision_card (K.iterate r).complex N ih.1 s hs
    · intro s hs
      have h := barycentric_subdivision_mesh (K.iterate r).complex (K.iterate r).point N
        (((N:ℝ)/(N+1))^r*D) (by positivity) ih.1 ih.2 s hs
      convert h using 1
      · rfl
      · rw [pow_succ]; ring

/-- Arbitrarily fine meshes occur after finitely many actual subdivisions. -/
theorem exists_iterate_mesh_lt (K : FiniteGeometricComplex E)
    (N : ℕ) (D : ℝ) (hD : 0≤D)
    (hcard : ∀ s ∈ K.complex, s.card≤N+1)
    (hmesh : ∀ s ∈ K.complex, Metric.diam (K.point '' (s : Set K.Vertex))≤D)
    (ε : ℝ) (hε : 0<ε) :
    ∃ r, ∀ s ∈ (K.iterate r).complex,
      Metric.diam ((K.iterate r).point '' (s : Set (K.iterate r).Vertex))<ε := by
  have hq0 : 0≤(N:ℝ)/(N+1) := by positivity
  have hq1 : (N:ℝ)/(N+1)<1 := by
    apply (div_lt_one (by positivity)).mpr
    linarith
  have hlim : Filter.Tendsto (fun r : ℕ => ((N:ℝ)/(N+1))^r*D)
      Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const D
  have hev : ∀ᶠ r : ℕ in Filter.atTop, ((N:ℝ)/(N+1))^r*D<ε :=
    (tendsto_order.mp hlim).2 ε hε
  obtain ⟨r,hr⟩ := hev.exists
  exact ⟨r,fun s hs => ((K.iterate_card_mesh N D hD hcard hmesh r).2 s hs).trans_lt hr⟩

end FiniteGeometricComplex
end AsymptoticSierksma
end
end PortBarycentricIteration

/-! ### EquivariantChoice -/
section PortEquivariantChoice
noncomputable section
namespace AsymptoticSierksma

/-- A free source action gives unique transport from any orbit representative. -/
theorem smul_transport_unique {G V : Type*} [Group G] [MulAction G V]
    (hfree : ∀ (g : G) (v : V), g • v=v → g=1)
    (v : V) {g h : G} (heq : g • v=h • v) : g=h := by
  have hz : h⁻¹*g=1 := hfree _ v (by simp [mul_smul,heq])
  exact (inv_mul_eq_one.mp hz).symm

/-- Equivariant choice from nonempty allowed sets over a free source action.
Only the source action must be free; the target action is unrestricted. -/
theorem exists_equivariant_choice {G V W : Type*} [Group G]
    [MulAction G V] [MulAction G W]
    (hfree : ∀ (g : G) (v : V), g • v=v → g=1)
    (A : V → Set W) (hne : ∀ v, (A v).Nonempty)
    (htransport : ∀ (g : G) (v : V) (w : W), w ∈ A v → g • w ∈ A (g • v)) :
    ∃ f : V → W, (∀ v, f v ∈ A v) ∧ ∀ (g : G) (v : V), f (g • v)=g • f v := by
  classical
  let q : V → MulAction.orbitRel.Quotient G V := fun v => ⟦v⟧
  have hq (g : G) (v : V) : q (g • v)=q v := by
    exact Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g,rfl⟩)
  have hrep (v : V) : ∃ g : G, g • (q v).out=v := by
    exact MulAction.orbitRel_apply.mp (Quotient.exact (Quotient.out_eq (q v)).symm)
  let move (v : V) : G := Classical.choose (hrep v)
  have hmove (v : V) : move v • (q v).out=v := Classical.choose_spec (hrep v)
  let select (o : MulAction.orbitRel.Quotient G V) : W := Classical.choose (hne o.out)
  have hselect (o : MulAction.orbitRel.Quotient G V) : select o ∈ A o.out :=
    Classical.choose_spec (hne o.out)
  let f (v : V) : W := move v • select (q v)
  refine ⟨f, ?_, ?_⟩
  · intro v
    have h := htransport (move v) (q v).out (select (q v)) (hselect (q v))
    rwa [hmove] at h
  · intro g v
    have hm : move (g • v)=g*move v := by
      apply smul_transport_unique hfree (q v).out
      rw [← hq g v, hmove, mul_smul, hq, hmove]
    simp only [f, hm, hq, mul_smul]

end AsymptoticSierksma
end
end PortEquivariantChoice

/-! ### EquivariantRefinement -/
section PortEquivariantRefinement
/-!
# Equivariant actual barycentric refinement

Group actions lift to the genuine chains-of-faces subdivisions, and the
centroid point maps remain equivariant. The underlying geometric sequence
is exactly the sequence whose mesh bounds were proved in BarycentricIteration.
Freeness on nonempty faces persists and supplies equivariant carrier selectors.
-/


noncomputable section
open scoped BigOperators Pointwise
namespace AsymptoticSierksma
universe u v w
variable {G : Type u} [Group G] {A : Type v} [DecidableEq A] [MulAction G A]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DistribMulAction G E] [SMulCommClass G ℝ E]

/-- Averaging commutes with a linear group action and permutation of vertices. -/
theorem faceAverage_smul (s : Finset A) (v : A → E)
    (hv : ∀ (g : G) (x : A), v (g • x)=g • v x) (g : G) :
    faceAverage (g • s) v=g • faceAverage s v := by
  unfold faceAverage
  rw [Finset.card_smul_finset,Finset.smul_finset_def,Finset.sum_image]
  · simp_rw [hv]
    rw [←Finset.smul_sum]
    exact (smul_comm g ((s.card:ℝ)⁻¹) _).symm
  · intro x hx y hy hxy
    exact MulAction.injective g hxy

/-- The face action on vertices of barycentric subdivision. -/
abbrev barycentricVertexMulAction (K : PreAbstractSimplicialComplex A)
    (hK : ∀ g : G, ∀ s ∈ K, g • s∈K) : MulAction G (BarycentricVertex K) where
  smul g s := ⟨g • s.val,hK g s.val s.property⟩
  one_smul s := Subtype.ext (one_smul G s.val)
  mul_smul g h s := Subtype.ext (mul_smul g h s.val)

/-- Inclusion chains are preserved by the induced action on face vertices. -/
theorem barycentricSubdivision_smul (K : PreAbstractSimplicialComplex A)
    (hK : ∀ g : G, ∀ s ∈ K, g • s∈K) :
    letI := barycentricVertexMulAction K hK
    ∀ g : G, ∀ t ∈ barycentricSubdivision K, g • t∈barycentricSubdivision K := by
  letI := barycentricVertexMulAction K hK
  intro g t ht
  refine ⟨Finset.smul_finset_nonempty.mpr ht.1,?_⟩
  intro s hs r hr hsr
  obtain ⟨s0,hs0,hes⟩ := Finset.mem_smul_finset.mp hs
  obtain ⟨r0,hr0,her⟩ := Finset.mem_smul_finset.mp hr
  subst s
  subst r
  have hne : s0≠r0 := fun h => hsr (congrArg (g • ·) h)
  change (g • s0.val⊆g • r0.val) ∨ (g • r0.val⊆g • s0.val)
  rcases ht.2 hs0 hr0 hne with h | h
  · exact Or.inl (Finset.smul_finset_subset_smul_finset_iff.mpr h)
  · exact Or.inr (Finset.smul_finset_subset_smul_finset_iff.mpr h)

/-- The actual centroid point map of subdivision is equivariant. -/
theorem subdivisionPoint_smul (K : PreAbstractSimplicialComplex A)
    (hK : ∀ g : G, ∀ s ∈ K, g • s∈K) (v : A → E)
    (hv : ∀ (g : G) (x : A), v (g • x)=g • v x) :
    letI := barycentricVertexMulAction K hK
    ∀ (g : G) (s : BarycentricVertex K), subdivisionPoint K v (g • s)=g • subdivisionPoint K v s := by
  letI := barycentricVertexMulAction K hK
  intro g s
  exact faceAverage_smul s.val v hv g

/-- Freeness on original nonempty faces implies freeness on subdivision faces. -/
theorem barycentricSubdivision_face_free [Fintype A] (K : PreAbstractSimplicialComplex A)
    (hK : ∀ g : G, ∀ s ∈ K, g • s∈K)
    (hfree : ∀ (g : G) (s : Finset A), s∈K → g • s=s → g=1) :
    letI := barycentricVertexMulAction K hK
    ∀ (g : G) (t : Finset (BarycentricVertex K)), t∈barycentricSubdivision K →
      g • t=t → g=1 := by
  letI := barycentricVertexMulAction K hK
  intro g t ht hfix
  obtain ⟨s,hs,hmax⟩ := barycentric_chain_has_max K t ht
  have hgs : g • s∈t := by
    rw [←hfix]
    exact Finset.smul_mem_smul_finset hs
  have hsub := hmax (g • s) hgs
  apply hfree g s.val s.property
  change g • s.val⊆s.val at hsub
  exact Finset.eq_of_subset_of_card_le hsub (by rw [Finset.card_smul_finset])

/-- Choose an actual vertex in each face, equivariantly, from a free face action.
No ordering or distinguished-position hypothesis is used. -/
theorem exists_equivariant_face_selector (K : PreAbstractSimplicialComplex A)
    (hK : ∀ g : G, ∀ s ∈ K, g • s∈K)
    (hfree : ∀ (g : G) (s : Finset A), s∈K → g • s=s → g=1) :
    letI := barycentricVertexMulAction K hK
    ∃ L : BarycentricVertex K → A,
      (∀ s, L s∈s.val) ∧ ∀ (g : G) (s : BarycentricVertex K), L (g • s)=g • L s := by
  letI := barycentricVertexMulAction K hK
  apply exists_equivariant_choice (G:=G)
    (fun g s hs => hfree g s.val s.property (congrArg Subtype.val hs))
    (fun s : BarycentricVertex K => (s.val : Set A))
  · intro s
    exact (K.isRelLowerSet_faces s.property).1
  · intro g s a ha
    exact Finset.smul_mem_smul_finset ha

/-- A finite geometric complex with an actual compatible group action. -/
structure EquivariantGeometricComplex (G : Type u) [Group G]
    (E : Type w) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [DistribMulAction G E] [SMulCommClass G ℝ E] where
  geometry : FiniteGeometricComplex.{v,w} E
  [decidableVertex : DecidableEq geometry.Vertex]
  [vertexAction : MulAction G geometry.Vertex]
  face_stable : ∀ g : G, ∀ s ∈ geometry.complex, g • s∈geometry.complex
  point_smul : ∀ (g : G) (x : geometry.Vertex), geometry.point (g • x)=g • geometry.point x

instance (K : EquivariantGeometricComplex G E) : DecidableEq K.geometry.Vertex :=
  K.decidableVertex
instance (K : EquivariantGeometricComplex G E) : MulAction G K.geometry.Vertex :=
  K.vertexAction

namespace EquivariantGeometricComplex

/-- The lifted group action on a genuine subdivision. -/
def subdivide (K : EquivariantGeometricComplex G E) : EquivariantGeometricComplex G E where
  geometry := K.geometry.subdivide
  decidableVertex := (inferInstance : DecidableEq (BarycentricVertex K.geometry.complex))
  vertexAction := barycentricVertexMulAction K.geometry.complex K.face_stable
  face_stable := by
    intro g s hs
    convert barycentricSubdivision_smul K.geometry.complex K.face_stable g s hs using 1 <;> rfl
  point_smul := by
    intro g s
    exact subdivisionPoint_smul K.geometry.complex K.face_stable K.geometry.point K.point_smul g s

/-- Repeated equivariant barycentric subdivision. -/
def iterate (K : EquivariantGeometricComplex G E) : ℕ → EquivariantGeometricComplex G E
  | 0 => K
  | r+1 => (iterate K r).subdivide

/-- Forgetting the actions gives exactly the previously certified geometric iteration. -/
theorem iterate_geometry (K : EquivariantGeometricComplex G E) (r : ℕ) :
    (K.iterate r).geometry=K.geometry.iterate r := by
  induction r with
  | zero => rfl
  | succ r ih =>
    change (K.iterate r).geometry.subdivide=(K.geometry.iterate r).subdivide
    rw [ih]

/-- Every actual iterated point map remains equivariant. -/
theorem iterate_point_smul (K : EquivariantGeometricComplex G E) (r : ℕ)
    (g : G) (x : (K.iterate r).geometry.Vertex) :
    (K.iterate r).geometry.point (g • x)=g • (K.iterate r).geometry.point x :=
  (K.iterate r).point_smul g x

/-- Freeness on actual geometric points implies freeness of vertex labels. -/
theorem vertex_action_free_of_point_free (K : EquivariantGeometricComplex G E)
    (hfree : ∀ (g : G) (x : K.geometry.Vertex),
      g • K.geometry.point x=K.geometry.point x → g=1) :
    ∀ (g : G) (x : K.geometry.Vertex), g • x=x → g=1 := by
  intro g x hx
  apply hfree g x
  rw [←K.point_smul,hx]

/-- Face freeness persists through every actual equivariant refinement. -/
theorem iterate_face_free (K : EquivariantGeometricComplex G E)
    (hfree : ∀ (g : G) (s : Finset K.geometry.Vertex),
      s∈K.geometry.complex → g • s=s → g=1) :
    ∀ r, ∀ (g : G) (s : Finset (K.iterate r).geometry.Vertex),
      s∈(K.iterate r).geometry.complex → g • s=s → g=1 := by
  intro r
  induction r with
  | zero => exact hfree
  | succ r ih =>
    intro g s hs he
    exact barycentricSubdivision_face_free (K.iterate r).geometry.complex
      (K.iterate r).face_stable ih g s hs he

/-- Every stage has an equivariant carrier vertex selector for its next subdivision. -/
theorem iterate_face_selector (K : EquivariantGeometricComplex G E)
    (hfree : ∀ (g : G) (s : Finset K.geometry.Vertex),
      s∈K.geometry.complex → g • s=s → g=1) (r : ℕ) :
    letI := barycentricVertexMulAction (K.iterate r).geometry.complex (K.iterate r).face_stable
    ∃ L : BarycentricVertex (K.iterate r).geometry.complex → (K.iterate r).geometry.Vertex,
      (∀ s, L s∈s.val) ∧ ∀ (g : G) (s : BarycentricVertex (K.iterate r).geometry.complex),
        L (g • s)=g • L s :=
  exists_equivariant_face_selector (K.iterate r).geometry.complex
    (K.iterate r).face_stable (K.iterate_face_free hfree r)

end EquivariantGeometricComplex
end AsymptoticSierksma
end
end PortEquivariantRefinement
