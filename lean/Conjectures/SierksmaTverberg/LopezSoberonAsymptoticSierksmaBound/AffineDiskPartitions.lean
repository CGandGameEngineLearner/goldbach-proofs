import Mathlib
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskAction
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineDiskGridSuspension
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.AffineMixedNaturality
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.EquivariantRefinement
import Conjectures.SierksmaTverberg.LopezSoberonAsymptoticSierksmaBound.ShiftedCarryCup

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

/-! ### AffineDiskTargetAction -/
section PortAffineDiskTargetAction
noncomputable section
namespace AsymptoticSierksma
variable (C F J : Type*) [Fintype C] [AddCommGroup C] [Fintype F] [Fintype J]

/-- The orthogonal translation action on the actual Euclidean output arrays. -/
abbrev affineDiskTargetAction :
    DistribMulAction (Multiplicative C) (EuclideanSpace ℝ ((C ⊕ F) × J)) where
  smul g := affineEuclideanRelabel (affineDiskColorShift C F g.toAdd)
  one_smul v := by
    ext ⟨c,j⟩
    change v ((affineDiskColorShift C F 0).symm c,j) = v (c,j)
    cases c with
    | inl c => change v (.inl (c + -0),j)=v (.inl c,j); simp
    | inr f => rfl
  mul_smul g h v := by
    ext ⟨c,j⟩
    cases c with
    | inl c =>
      change v (.inl (c + -(g.toAdd + h.toAdd)),j) = v (.inl ((c + -g.toAdd) + -h.toAdd),j)
      rw [show c + -(g.toAdd+h.toAdd) = (c + -g.toAdd) + -h.toAdd by abel]
    | inr f => rfl
  smul_zero _ := map_zero _
  smul_add _ _ _ := map_add _ _ _

theorem affineDiskTargetComm :
    letI := affineDiskTargetAction C F J
    SMulCommClass (Multiplicative C) ℝ (EuclideanSpace ℝ ((C ⊕ F) × J)) := by
  letI := affineDiskTargetAction C F J
  exact ⟨fun g t x => (affineEuclideanRelabel (affineDiskColorShift C F g.toAdd)).map_smul t x⟩

variable (p : ℕ) [NeZero p]

def affineDiskOneAxis : AffinePartialColors p 1 F ≃ ZMod p ⊕ F :=
  Equiv.sumCongr (Equiv.funUnique (Fin 1) _) (Equiv.refl F)

/-- Identify the genuine nonzero reduced fixed/moving output with the
one-axis Fourier chart target, coordinate for coordinate. -/
def affineDiskNonzeroTarget (v : EuclideanSpace ℝ ((ZMod p ⊕ F) × J))
    (hs : v∈affineEuclideanReducedSpace (ZMod p ⊕ F) J) (hv : v≠0) :
    AffinePartialTarget p 1 F J :=
  ⟨fun c j => v (affineDiskOneAxis F p c,j),by
    constructor
    · intro j
      exact (Equiv.sum_comp (affineDiskOneAxis F p) (fun c => v (c,j))).trans (hs j)
    · intro h
      apply hv
      ext ⟨c,j⟩
      have he := congrFun (congrFun h ((affineDiskOneAxis F p).symm c)) j
      change v (c,j) = 0
      simpa only [Equiv.apply_symm_apply,Pi.zero_apply] using he⟩

theorem affineDiskNonzeroTarget_translate (v : EuclideanSpace ℝ ((ZMod p ⊕ F) × J))
    (hs : v∈affineEuclideanReducedSpace (ZMod p ⊕ F) J) (hv : v≠0) (g : ZMod p)
    (hs' : affineEuclideanRelabel (affineDiskColorShift (ZMod p) F g) v∈
      affineEuclideanReducedSpace (ZMod p ⊕ F) J)
    (hv' : affineEuclideanRelabel (affineDiskColorShift (ZMod p) F g) v ≠ 0) :
    affineDiskNonzeroTarget F J p _ hs' hv' =
      affinePartialTranslate p 1 F J (fun _ => g) (affineDiskNonzeroTarget F J p v hs hv) := by
  apply Subtype.ext
  funext c j
  cases c with
  | inr f => rfl
  | inl s =>
    change v (.inl (s default + -g),j) = v (.inl (s default - g),j)
    rw [sub_eq_add_neg]

theorem affineDiskNonzeroTarget_continuous {X : Type*} [TopologicalSpace X]
    (v : X → EuclideanSpace ℝ ((ZMod p ⊕ F) × J)) (h : Continuous v)
    (hs : ∀ x, v x∈affineEuclideanReducedSpace (ZMod p ⊕ F) J) (hv : ∀x,v x≠0) :
    Continuous (fun x => affineDiskNonzeroTarget F J p (v x) (hs x) (hv x)) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro c
  apply continuous_pi
  intro j
  exact (PiLp.continuous_apply 2 _ _).comp h
end AsymptoticSierksma
end
end PortAffineDiskTargetAction

/-! ### AffineDiskRefinedSelectors -/
section PortAffineDiskRefinedSelectors
noncomputable section
open scoped Pointwise
namespace AsymptoticSierksma
variable (a : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F] [Fintype J]
local instance : DistribMulAction (Multiplicative (ZMod (2*a+1)))
    (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)) := affineDiskTargetAction (ZMod (2*a+1)) F J
local instance : SMulCommClass (Multiplicative (ZMod (2*a+1))) ℝ
    (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)) := affineDiskTargetComm (ZMod (2*a+1)) F J

variable (K : EquivariantGeometricComplex (Multiplicative (ZMod (2*a+1)))
  (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)))
  (hred : ∀x∈finiteGeometricCarrier K.geometry,
    x∈affineEuclideanReducedSpace (ZMod (2*a+1)⊕F) J)
  (hzero : ∀x∈finiteGeometricCarrier K.geometry,x≠0)

/-- The actual target map on the entire original zero-free geometric carrier. -/
def affineDiskCarrierTarget : finiteGeometricCarrier K.geometry→ AffinePartialTarget (2*a+1) 1 F J :=
  fun x=>affineDiskNonzeroTarget F J (2*a+1) x.val (hred x.val x.property) (hzero x.val x.property)

theorem affineDiskCarrierTarget_continuous : Continuous (affineDiskCarrierTarget a F J K hred hzero) :=
  affineDiskNonzeroTarget_continuous F J (2*a+1) Subtype.val continuous_subtype_val
    (fun x=>hred x.val x.property) (fun x=>hzero x.val x.property)

/-- Literal centroid coordinates of a positive refinement stage, with no
choice of a representative target point and no value at an unused vertex. -/
def affineDiskCentroidTarget (r : ℕ) :
    (K.iterate (r+1)).geometry.Vertex→ AffinePartialTarget (2*a+1) 1 F J :=
  fun v=>affineDiskNonzeroTarget F J (2*a+1) ((K.iterate (r+1)).geometry.point v)
    (hred _ (equivariant_iterate_vertex_mem_carrier K r v))
    (hzero _ (equivariant_iterate_vertex_mem_carrier K r v))

@[simp] theorem affineDiskCentroidTarget_entry (r : ℕ)
    (v : (K.iterate (r+1)).geometry.Vertex) (c : AffinePartialColors (2*a+1) 1 F) (j : J) :
    (affineDiskCentroidTarget a F J K hred hzero r v).val c j=
      (K.iterate (r+1)).geometry.point v (affineDiskOneAxis F (2*a+1) c,j) := rfl

theorem affineDiskCentroidTarget_equivariant (r : ℕ)
    (g : Multiplicative (ZMod (2*a+1))) (v : (K.iterate (r+1)).geometry.Vertex) :
    affineDiskCentroidTarget a F J K hred hzero r (g • v)=
      affinePartialTranslate (2*a+1) 1 F J (fun _=>g.toAdd)
        (affineDiskCentroidTarget a F J K hred hzero r v) := by
  apply Subtype.ext
  funext c j
  rw [affineDiskCentroidTarget_entry,(K.iterate (r+1)).point_smul]
  cases c with
  | inr f => rfl
  | inl c =>
    change (K.iterate (r+1)).geometry.point v (.inl (c default + -g.toAdd),j)=
      (K.iterate (r+1)).geometry.point v (.inl (c default-g.toAdd),j)
    rw [sub_eq_add_neg]

/-- Images of the original carrier stars are exactly the ordinary discrete
stars of the actual centroid target map. -/
theorem affineDiskCentroidTarget_star (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex) :
    affineDiskCarrierTarget a F J K hred hzero ''
        (Subtype.val ⁻¹' discreteVertexStar (K.iterate (r+1)).geometry.complex
          (K.iterate (r+1)).geometry.point v)=
      discreteVertexStar (K.iterate (r+1)).geometry.complex
        (affineDiskCentroidTarget a F J K hred hzero r) v := by
  ext z
  constructor
  · rintro ⟨x,⟨s,hs,hv,w,hw,hx⟩,rfl⟩
    refine ⟨s,hs,hv,w,hw,?_⟩
    apply Subtype.ext
    funext c j
    change x.val (affineDiskOneAxis F (2*a+1) c,j)=_
    rw [hx]
    rfl
  · rintro ⟨s,hs,hv,w,hw,rfl⟩
    refine ⟨⟨(K.iterate (r+1)).geometry.point w,
      equivariant_iterate_vertex_mem_carrier K r w⟩,⟨s,hs,hv,w,hw,rfl⟩,rfl⟩

def affineDiskMovingStageComplex (r : ℕ) (j : J×CharacterIndex (2*a+1) 1 a) :=
  coverSubcomplex (K.iterate (r+1)).geometry.complex
    (discreteVertexStar (K.iterate (r+1)).geometry.complex
      (affineDiskCentroidTarget a F J K hred hzero r)) (affineMovingPolygonOpen a 1 F J) j

/-- Actual centroid refinement, actual single-factor target values, and genuine
free source faces supply all the chart data required by the mixed relative
primitive. The only geometric hypotheses are reduction and nonvanishing on
the original closed carrier. -/
theorem exists_affine_refined_chart_selectors
    (hfree : ∀(g:Multiplicative (ZMod (2*a+1))) s,s∈K.geometry.complex→ g • s=s→ g=1)
    (q : ℕ) (index : Fin (q+1)≃J×F) :
    ∃r,∃sel : (J×CharacterIndex (2*a+1) 1 a)→(K.iterate (r+1)).geometry.Vertex→ ZMod (2*a+1),
      (∀j (g:Multiplicative (ZMod (2*a+1))) s,
        s∈affineDiskMovingStageComplex a F J K hred hzero r j→
        g • s∈affineDiskMovingStageComplex a F J K hred hzero r j) ∧
      (∀j (g:Multiplicative (ZMod (2*a+1))) s,
        s∈affineDiskMovingStageComplex a F J K hred hzero r j→ g • s=s→ g=1) ∧
      (∀j (g:Multiplicative (ZMod (2*a+1))) v,sel j (g • v)=sel j v+
        affineMovingCharacter a 1 J j (fun _=>g.toAdd)) ∧
      (∀j s,s∈affineDiskMovingStageComplex a F J K hred hzero r j→
        s.image (sel j)∈polygonComplex (2*a+1)) ∧
      ∀s∈(K.iterate (r+1)).geometry.complex,
        (∃j,s∈affineDiskMovingStageComplex a F J K hred hzero r j) ∨
        s∈affineFixedChartComplex a 1 F J q index
          (fun i v=>affineFixedTargetLabel a 1 F J (index i)
            (affineDiskCentroidTarget a F J K hred hzero r v)) := by
  classical
  obtain ⟨r,hpos,hr⟩ := affineDisk_refined_chart_cover_pos a 1 F J K.geometry
    (affineDiskCarrierTarget a F J K hred hzero)
    (affineDiskCarrierTarget_continuous a F J K hred hzero)
  cases r with
  | zero => omega
  | succ r =>
    unfold finiteCarrierStarImage at hr
    rw [←K.iterate_geometry (r+1)] at hr
    simp_rw [affineDiskCentroidTarget_star] at hr
    let σ : ZMod (2*a+1)→+(Fin 1→ ZMod (2*a+1)) :=
      { toFun := fun t _=>t
        map_zero' := rfl
        map_add' := fun _ _=>rfl }
    obtain ⟨sel,hstable,hequiv,hsimp⟩ := exists_affine_stage_chart_selectors a 1 F J
      (K.iterate (r+1)).geometry.complex (K.iterate (r+1)).face_stable
      (equivariant_iterate_vertex_free K hfree r) σ
      (affineDiskCentroidTarget a F J K hred hzero r)
      (affineDiskCentroidTarget_equivariant a F J K hred hzero r)
    refine ⟨r,sel,hstable,?_,hequiv,hsimp,?_⟩
    · intro j g s hs hgs
      exact K.iterate_face_free hfree (r+1) g s hs.1 hgs
    · intro s hs
      rcases hr s hs with hmove | ⟨j,b,hfixed⟩
      · exact Or.inl hmove
      · exact Or.inr (affine_stage_fixed_cover a 1 F J (K.iterate (r+1)).geometry.complex
          (affineDiskCentroidTarget a F J K hred hzero r) q index s hs j b hfixed)

end AsymptoticSierksma
end
end PortAffineDiskRefinedSelectors

/-! ### AffineDiskRefinedFaces -/
section PortAffineDiskRefinedFaces
noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- An actual centroid remains in each affine coordinate hyperplane
containing all the vertices of its nonempty carrier. -/
theorem faceAverage_linear_coordinate {V : Type*} (s : Finset V) (hs : s.Nonempty)
    (x : V→ E) (ℓ : E→ₗ[ℝ]ℝ) (value : ℝ) (hx : ∀v∈s,ℓ (x v)=value) :
    ℓ (faceAverage s x)=value := by
  rw [faceAverage,map_smul,map_sum]
  simp only [smul_eq_mul]
  rw [Finset.sum_congr rfl hx,Finset.sum_const,nsmul_eq_mul]
  have hn : (s.card:ℝ)≠0 := by exact_mod_cast hs.card_ne_zero
  field_simp

/-- The literal original coordinate value is retained through arbitrarily
many genuine centroid subdivisions of a specified side. -/
theorem iteratedSideCarrier_linear_coordinate {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ : E→ₗ[ℝ]ℝ) (value : ℝ) (hB : ∀v∈B,ℓ (K.geometry.point v)=value)
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    ℓ ((K.iterate r).geometry.point v)=value := by
  induction r with
  | zero => exact hB v hv
  | succ r ih =>
    apply faceAverage_linear_coordinate v.val
      (((K.iterate r).geometry.complex.isRelLowerSet_faces v.property).1)
    intro w hw
    exact ih w (hv w hw)

/-- Radial normalization of an outer face gives a strictly positive inward
scale with the precise sign required by the fixed-target chart. -/
theorem linear_coordinate_inward_normalize (ℓ : E→ₗ[ℝ]ℝ) (s : Bool) (y : E)
    (hy : ℓ y=if s then 1 else -1) :
    ∃κ:ℝ,0<κ ∧ ℓ (-NormedSpace.normalize y)=if s then -κ else κ := by
  have hy0 : y≠0 := by
    intro h
    rw [h,map_zero] at hy
    cases s <;> norm_num at hy
  refine ⟨‖y‖⁻¹,inv_pos.mpr (norm_pos_iff.mpr hy0),?_⟩
  rw [map_neg,NormedSpace.normalize,map_smul,hy]
  cases s <;> simp

/-- Every refined vertex on the specified original side has the same
literal inward sign. Thus target signs agree with the reference side label
after any required geometric refinement. -/
theorem iteratedSideCarrier_inward_coordinate {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ : E→ₗ[ℝ]ℝ) (s : Bool)
    (hB : ∀v∈B,ℓ (K.geometry.point v)=if s then 1 else -1)
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    ∃κ:ℝ,0<κ ∧ ℓ (-NormedSpace.normalize ((K.iterate r).geometry.point v))=
      if s then -κ else κ :=
  linear_coordinate_inward_normalize ℓ s _
    (iteratedSideCarrier_linear_coordinate K B ℓ _ hB r v hv)

/-- A strict sign is preserved by a nonempty genuine centroid, even when
the magnitudes of the coordinates vary arbitrarily among its vertices. -/
theorem faceAverage_linear_pos {V : Type*} (s : Finset V) (hs : s.Nonempty)
    (x : V→ E) (ℓ : E→ₗ[ℝ]ℝ) (hx : ∀v∈s,0<ℓ (x v)) :
    0<ℓ (faceAverage s x) := by
  rw [faceAverage,map_smul,map_sum]
  simp only [smul_eq_mul]
  apply mul_pos
  · apply inv_pos.mpr
    exact_mod_cast hs.card_pos
  · exact Finset.sum_pos hx hs

/-- Strict coordinate positivity persists through every actual refinement;
no uniform lower bound or normalization of the refined point is required. -/
theorem iteratedSideCarrier_linear_pos {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ : E→ₗ[ℝ]ℝ) (hB : ∀v∈B,0<ℓ (K.geometry.point v))
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    0<ℓ ((K.iterate r).geometry.point v) := by
  induction r with
  | zero => exact hB v hv
  | succ r ih =>
    apply faceAverage_linear_pos v.val
      (((K.iterate r).geometry.complex.isRelLowerSet_faces v.property).1)
    intro w hw
    exact ih w (hv w hw)

theorem iteratedSideCarrier_linear_neg {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ : E→ₗ[ℝ]ℝ) (hB : ∀v∈B,ℓ (K.geometry.point v)<0)
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    ℓ ((K.iterate r).geometry.point v)<0 := by
  have h := iteratedSideCarrier_linear_pos K B (-ℓ)
    (fun w hw=>by simpa using neg_pos.mpr (hB w hw)) r v hv
  simpa using h

/-- Exact fixed-chart side signs survive all refinements of the target
section values themselves, without a second radial normalization. -/
theorem iteratedSideCarrier_linear_sign {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ : E→ₗ[ℝ]ℝ) (s : Bool)
    (hB : ∀v∈B,if s then ℓ (K.geometry.point v)<0 else 0<ℓ (K.geometry.point v))
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    if s then ℓ ((K.iterate r).geometry.point v)<0 else 0<ℓ ((K.iterate r).geometry.point v) := by
  cases s
  · exact iteratedSideCarrier_linear_pos K B ℓ hB r v hv
  · exact iteratedSideCarrier_linear_neg K B ℓ hB r v hv

/-- Equality of any two moving entries survives all centroid refinements,
so a side lying in the fixed subspace remains there at every stage. -/
theorem iteratedSideCarrier_linear_eq {G : Type*} [Group G]
    [DistribMulAction G E] [SMulCommClass G ℝ E]
    (K : EquivariantGeometricComplex G E) (B : Set K.geometry.Vertex)
    (ℓ₁ ℓ₂ : E→ₗ[ℝ]ℝ) (hB : ∀v∈B,ℓ₁ (K.geometry.point v)=ℓ₂ (K.geometry.point v))
    (r : ℕ) (v : (K.iterate r).geometry.Vertex) (hv : v∈iteratedSideCarrier K B r) :
    ℓ₁ ((K.iterate r).geometry.point v)=ℓ₂ ((K.iterate r).geometry.point v) := by
  have h := iteratedSideCarrier_linear_coordinate K B (ℓ₁-ℓ₂) 0
    (fun w hw=>by simp [hB w hw]) r v hv
  simpa only [LinearMap.sub_apply,sub_eq_zero] using h

end AsymptoticSierksma
end
end PortAffineDiskRefinedFaces

/-! ### AffineDiskRefinedTargetSides -/
section PortAffineDiskRefinedTargetSides
noncomputable section
namespace AsymptoticSierksma

/-- Literal evaluation of one Euclidean target coordinate, as a linear map. -/
def affineEuclideanCoordinate {I : Type*} [Fintype I] (i : I) :
    EuclideanSpace ℝ I→ₗ[ℝ]ℝ where
  toFun v:=v i
  map_add' _ _:=by simp
  map_smul' _ _:=by simp

variable (a : ℕ) [Fact (2*a+1).Prime] (F J : Type*) [Fintype F] [Fintype J]
local instance : DistribMulAction (Multiplicative (ZMod (2*a+1)))
    (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)) := affineDiskTargetAction (ZMod (2*a+1)) F J
local instance : SMulCommClass (Multiplicative (ZMod (2*a+1))) ℝ
    (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)) := affineDiskTargetComm (ZMod (2*a+1)) F J
variable (K : EquivariantGeometricComplex (Multiplicative (ZMod (2*a+1)))
  (EuclideanSpace ℝ ((ZMod (2*a+1)⊕F)×J)))
  (hred : ∀x∈finiteGeometricCarrier K.geometry,
    x∈affineEuclideanReducedSpace (ZMod (2*a+1)⊕F) J)
  (hzero : ∀x∈finiteGeometricCarrier K.geometry,x≠0)

/-- Strict original fixed-entry side signs imply membership of the exact
fixed target chart at every later centroid vertex on that same side. -/
theorem affineDiskCentroidTarget_fixed_side (B : Set K.geometry.Vertex) (j : J×F) (s : Bool)
    (hB : ∀v∈B,if s then K.geometry.point v (Sum.inr j.2,j.1)<0
      else 0< K.geometry.point v (Sum.inr j.2,j.1))
    (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex)
    (hv : v∈iteratedSideCarrier K B (r+1)) :
    affineDiskCentroidTarget a F J K hred hzero r v∈affineFixedSignOpen a 1 F J j s := by
  have h := iteratedSideCarrier_linear_sign K B (affineEuclideanCoordinate (Sum.inr j.2,j.1))
    s hB (r+1) v hv
  cases s <;> exact h

/-- The same side condition in the positive-scale form consumed by the
mixed relative primitive. The scale is the actual coordinate magnitude. -/
theorem affineDiskCentroidTarget_inward_side (B : Set K.geometry.Vertex) (j : J×F) (s : Bool)
    (hB : ∀v∈B,if s then K.geometry.point v (Sum.inr j.2,j.1)<0
      else 0< K.geometry.point v (Sum.inr j.2,j.1))
    (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex)
    (hv : v∈iteratedSideCarrier K B (r+1)) :
    ∃κ:ℝ,0<κ ∧ (affineDiskCentroidTarget a F J K hred hzero r v).val (Sum.inr j.2) j.1=
      if s then -κ else κ := by
  have h := affineDiskCentroidTarget_fixed_side a F J K hred hzero B j s hB r v hv
  cases s
  · exact ⟨_,h,rfl⟩
  · exact ⟨-_,neg_pos.mpr h,by simp⟩

/-- Equality of all moving-color entries at the original side vertices
persists in the actual refined target, so no moving character becomes active. -/
theorem affineDiskCentroidTarget_moving_equal (B : Set K.geometry.Vertex)
    (hB : ∀v∈B,∀c d:ZMod (2*a+1),∀j:J,
      K.geometry.point v (Sum.inl c,j)=K.geometry.point v (Sum.inl d,j))
    (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex)
    (hv : v∈iteratedSideCarrier K B (r+1))
    (c d : Fin 1→ ZMod (2*a+1)) (j : J) :
    (affineDiskCentroidTarget a F J K hred hzero r v).val (Sum.inl c) j=
      (affineDiskCentroidTarget a F J K hred hzero r v).val (Sum.inl d) j :=
  iteratedSideCarrier_linear_eq K B
    (affineEuclideanCoordinate (Sum.inl (c default),j))
    (affineEuclideanCoordinate (Sum.inl (d default),j))
    (fun w hw=>hB w hw _ _ _) (r+1) v hv

theorem affineDiskCentroidTarget_moving_projection_zero (B : Set K.geometry.Vertex)
    (hB : ∀v∈B,∀c d:ZMod (2*a+1),∀j:J,
      K.geometry.point v (Sum.inl c,j)=K.geometry.point v (Sum.inl d,j))
    (r : ℕ) (v : (K.iterate (r+1)).geometry.Vertex)
    (hv : v∈iteratedSideCarrier K B (r+1)) (j : J×CharacterIndex (2*a+1) 1 a) :
    affineMovingProjection a 1 F J j (affineDiskCentroidTarget a F J K hred hzero r v)=0 :=
  affineMovingProjection_zero_of_fixed a 1 F J j _
    (fun c d=>affineDiskCentroidTarget_moving_equal a F J K hred hzero B hB r v hv c d j.1)

end AsymptoticSierksma
end
end PortAffineDiskRefinedTargetSides

/-! ### AffineDiskShiftCount -/
section PortAffineDiskShiftCount
/-! Exact finite counting of independent position shifts. Constraints are
imposed only at positions belonging to the chosen moving color orbits; no
triangulation of the fixed-direction disk enters this count. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
open scoped Classical

/-- The actual set of independent shifts with prescribed values on a set of positions. -/
def prescribedShifts {I C : Type*} [Fintype I] [Fintype C]
    (s : Finset I) (v : I → C) : Finset (I → C) := by
  classical
  exact Finset.univ.filter (fun t => ∀i∈s,t i=v i)

/-- Prescribed shifts are freely chosen at precisely the remaining positions. -/
def prescribedShiftsEquiv {I C : Type*} [Fintype I] [Fintype C]
    (s : Finset I) (v : I → C) :
    {t : I → C // ∀i∈s,t i=v i} ≃ ({i : I // i∉s} → C) := by
  classical
  refine {
    toFun := fun t i => t.val i.val
    invFun := fun q => ⟨fun i => if h : i∈s then v i else q ⟨i,h⟩, ?_⟩
    left_inv := ?_
    right_inv := ?_ }
  · intro i hi
    simp only [dite_eq_left hi]
  · intro t
    apply Subtype.ext
    funext i
    by_cases hi:i∈s
    · simp only [dite_eq_left hi,t.property i hi]
    · simp only [dite_eq_right hi]
  · intro q
    funext i
    simp only [dite_eq_right i.property]

theorem card_prescribedShifts {I C : Type*} [Fintype I] [Fintype C]
    (s : Finset I) (v : I → C) :
    (prescribedShifts s v).card=Fintype.card C^(Fintype.card I-s.card) := by
  classical
  rw [← Fintype.card_coe]
  calc
    _ = Fintype.card {t:I→ C // ∀i∈s,t i=v i} := by
      apply Fintype.card_congr
      exact Equiv.subtypeEquivRight (fun t=>by simp [prescribedShifts])
    _ = Fintype.card ({i:I // i∉s}→ C) := Fintype.card_congr (prescribedShiftsEquiv s v)
    _ = _ := by simp [Fintype.card_subtype_compl]

/-- Every additional prescribed output position removes one independent
p-valued shift, including when a disk vertex or an input color is repeated. -/
theorem card_prescribedShifts_le (p n m : ℕ) [NeZero p]
    (s : Finset (Fin (n+1))) (v : Fin (n+1)→ ZMod p) (hs:m+1≤ s.card) :
    (prescribedShifts s v).card≤ p^(n-m) := by
  rw [card_prescribedShifts]
  simp only [Fintype.card_fin,ZMod.card]
  exact Nat.pow_le_pow_right (NeZero.pos p) (by omega)

/-- An injective assignment of the p moving colors to r partition blocks
has exactly p! choose(r,p) possibilities. -/
theorem card_movingColorAssignments (p r : ℕ) :
    Fintype.card (Fin p ↪ Fin r)=p.factorial*r.choose p := by
  rw [Fintype.card_embedding_eq]
  simp only [Fintype.card_fin,Nat.descFactorial_eq_factorial_mul_choose]

/-- Uniform block-size bounds force every chosen p-block family to occupy
at least (p−1)(d+1)+1 actual labeled positions. -/
theorem card_selectedPositions_ge (r p d : ℕ) (hp : 1≤ p) (hpr : p≤ r)
    (part : Fin ((r-1)*(d+1)+1)→ Fin r) (selected : Finset (Fin r))
    (hselected : selected.card=p)
    (hpart : ∀c,(Finset.univ.filter (fun i=>part i=c)).card≤ d+1) :
    (p-1)*(d+1)+1≤(Finset.univ.filter (fun i=>part i∈selected)).card := by
  classical
  let bad := Finset.univ.filter (fun i=>part i∉selected)
  have hbad : bad=(Finset.univ\selected).biUnion
      (fun c=>Finset.univ.filter (fun i=>part i=c)) := by
    ext i
    simp only [bad,Finset.mem_filter,Finset.mem_univ,true_and,Finset.mem_biUnion,
      Finset.mem_sdiff]
    aesop
  have hb : bad.card≤(r-p)*(d+1) := by
    rw [hbad]
    have h := Finset.card_biUnion_le_card_mul (Finset.univ\selected)
      (fun c=>Finset.univ.filter (fun i=>part i=c)) (d+1) (fun c _=>hpart c)
    simpa only [Finset.card_sdiff_of_subset (Finset.subset_univ selected),
      Finset.card_univ,Fintype.card_fin,hselected] using h
  have hsum := Finset.card_filter_add_card_filter_not (s:=Finset.univ)
    (fun i=>part i∈selected)
  change _+bad.card=_ at hsum
  simp only [Finset.card_univ,Fintype.card_fin] at hsum
  have harith : (r-1)*(d+1)=(p-1)*(d+1)+(r-p)*(d+1) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  omega

/-- For an actual injection of moving colors, its image contains exactly p blocks. -/
theorem card_movingPositions_ge (r p d : ℕ) (hp : 1≤ p) (hpr : p≤ r)
    (part : Fin ((r-1)*(d+1)+1)→ Fin r) (assignment : Fin p ↪ Fin r)
    (hpart : ∀c,(Finset.univ.filter (fun i=>part i=c)).card≤ d+1) :
    (p-1)*(d+1)+1≤
      (Finset.univ.filter (fun i=>part i∈Finset.univ.map assignment)).card := by
  apply card_selectedPositions_ge r p d hp hpr part _ _ hpart
  simp

/-- A finite union bound over words and combinatorial witnesses. All disk
simplices may use the same witness: only its fixed output constraints are counted. -/
theorem affineDiskShift_incidence_bound (p n m : ℕ) [NeZero p]
    {W J : Type*} [Fintype W] [Fintype J]
    (good : (Fin (n+1)→ ZMod p)→ W→ Prop)
    (s : W→ J→ Finset (Fin (n+1))) (v : W→ J→ Fin (n+1)→ ZMod p)
    (hs : ∀w j,m+1≤(s w j).card)
    (hcover : ∀t w,good t w→∃j,t∈prescribedShifts (s w j) (v w j)) :
    (∑t,(Finset.univ.filter (fun w=>good t w)).card)≤
      Fintype.card W*Fintype.card J*p^(n-m) := by
  classical
  have hswap : (∑t,(Finset.univ.filter (fun w=>good t w)).card)=
      ∑w,(Finset.univ.filter (fun t=>good t w)).card := by
    simp only [Finset.card_eq_sum_ones,Finset.sum_filter]
    exact Finset.sum_comm
  rw [hswap]
  calc
    _ ≤ ∑w,Fintype.card J*p^(n-m) := by
      apply Finset.sum_le_sum
      intro w _
      calc
        _ ≤ (Finset.univ.biUnion (fun j=>prescribedShifts (s w j) (v w j))).card := by
          apply Finset.card_le_card
          intro t ht
          obtain ⟨j,hj⟩ := hcover t w (Finset.mem_filter.mp ht).2
          exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,hj⟩
        _ ≤ _ := by
          simpa only [Finset.card_univ] using Finset.card_biUnion_le_card_mul
            Finset.univ (fun j=>prescribedShifts (s w j) (v w j)) (p^(n-m))
            (fun j _=>card_prescribedShifts_le p n m (s w j) (v w j) (hs w j))
    _ = _ := by simp;ring

/-- The exact finite cancellation behind the affine disk estimate. The lower
support bound must be supplied by the relative cyclic cochain construction. -/
theorem affineDiskShift_count_of_support (p n m B : ℕ) [NeZero p] (hmn:m≤ n)
    {W J : Type*} [Fintype W] [Fintype J]
    (hW:Fintype.card W=p^m) (hJ:Fintype.card J=p*B)
    (good : (Fin (n+1)→ ZMod p)→ W→ Prop)
    (s : W→ J→ Finset (Fin (n+1))) (v : W→ J→ Fin (n+1)→ ZMod p)
    (hs : ∀w j,m+1≤(s w j).card)
    (hcover : ∀t w,good t w→∃j,t∈prescribedShifts (s w j) (v w j))
    (hsupport : ∀t,p^m≤4^m*(Finset.univ.filter (fun w=>good t w)).card) :
    p^m≤4^m*B := by
  classical
  have hlower := Finset.sum_le_sum (s:=Finset.univ) (fun t _=>hsupport t)
  have hupper := affineDiskShift_incidence_bound p n m good s v hs hcover
  simp only [hW,hJ] at hupper
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,
    ZMod.card,smul_eq_mul,← Finset.mul_sum] at hlower
  have hpow : p^m*p^(n-m)=p^n := by
    rw [← pow_add,Nat.add_sub_of_le hmn]
  have hbound : p^(n+1)*p^m≤ p^(n+1)*(4^m*B) := calc
    _ ≤ 4^m*(∑t,(Finset.univ.filter (fun w=>good t w)).card) := hlower
    _ ≤ 4^m*(p^m*(p*B)*p^(n-m)) := Nat.mul_le_mul_left _ hupper
    _ = (p^m*p^(n-m))*p*(4^m*B) := by ring
    _ = _ := by rw [hpow,pow_succ]
  exact Nat.le_of_mul_le_mul_left hbound (Nat.pow_pos (NeZero.pos p))

end AsymptoticSierksma
end
end PortAffineDiskShiftCount

/-! ### AffineDiskWitness -/
section PortAffineDiskWitness
/-! Actual staircase orders and moving-color constraints for the affine disk.
They depend on the step order and chosen partition, never on a disk simplex. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
open scoped Classical

/-- Select the m input-direction steps among the n staircase steps. -/
abbrev AffineDiskStepOrder (n m : ℕ) := {s : Finset (Fin n) // s.card=m}

@[simp] theorem card_affineDiskStepOrder (n m : ℕ) :
    Fintype.card (AffineDiskStepOrder n m)=n.choose m := by
  simp [AffineDiskStepOrder]

/-- The input position at an output vertex is the number of earlier input steps. -/
def affineDiskInputPosition {n m : ℕ} (o : AffineDiskStepOrder n m)
    (j : Fin (n+1)) : Fin (m+1) :=
  ⟨(o.val.filter (fun i=>i.val< j.val)).card,
    Nat.lt_succ_of_le ((Finset.card_filter_le _ _).trans_eq o.property)⟩

@[simp] theorem affineDiskInputPosition_zero {n m : ℕ} (o : AffineDiskStepOrder n m) :
    affineDiskInputPosition o 0=0 := by
  apply Fin.ext
  simp [affineDiskInputPosition]

/-- Positions in the chosen moving blocks, retaining their original labels. -/
def affineDiskMovingPositions {n r p : ℕ} [NeZero p]
    (part : Fin (n+1)→ Fin r) (assignment : ZMod p ↪ Fin r) : Finset (Fin (n+1)) :=
  Finset.univ.filter (fun j=>part j∈Finset.univ.map assignment)

/-- The required independent shift at every position assigned to a moving block. -/
def affineDiskForcedShift {n m r p : ℕ} [NeZero p]
    (u : Fin (m+1)→ ZMod p) (o : AffineDiskStepOrder n m)
    (part : Fin (n+1)→ Fin r) (assignment : ZMod p ↪ Fin r) (j : Fin (n+1)) : ZMod p :=
  if h : ∃c,assignment c=part j then Classical.choose h-u (affineDiskInputPosition o j) else 0

/-- Exact compatibility of shifted input colors with the assigned partition blocks. -/
def AffineDiskShiftCompatible {n m r p : ℕ} [NeZero p]
    (u : Fin (m+1)→ ZMod p) (o : AffineDiskStepOrder n m)
    (part : Fin (n+1)→ Fin r) (assignment : ZMod p ↪ Fin r)
    (t : Fin (n+1)→ ZMod p) : Prop :=
  ∀j c,part j=assignment c→ t j=c-u (affineDiskInputPosition o j)

theorem affineDiskShiftCompatible_iff {n m r p : ℕ} [NeZero p]
    (u : Fin (m+1)→ ZMod p) (o : AffineDiskStepOrder n m)
    (part : Fin (n+1)→ Fin r) (assignment : ZMod p ↪ Fin r)
    (t : Fin (n+1)→ ZMod p) :
    AffineDiskShiftCompatible u o part assignment t ↔
      t∈prescribedShifts (affineDiskMovingPositions part assignment)
        (affineDiskForcedShift u o part assignment) := by
  classical
  simp only [prescribedShifts,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · intro h j hj
    obtain ⟨c,_,hc⟩ := Finset.mem_map.mp (Finset.mem_filter.mp hj).2
    have hex : ∃c,assignment c=part j := ⟨c,hc⟩
    rw [affineDiskForcedShift,dite_eq_left hex]
    exact h j (Classical.choose hex) (Classical.choose_spec hex).symm
  · intro h j c hc
    have hj : j∈affineDiskMovingPositions part assignment := by
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _,Finset.mem_map.mpr ⟨c,Finset.mem_univ _,hc.symm⟩⟩
    have hex : ∃c,assignment c=part j := ⟨c,hc.symm⟩
    have hchoose : Classical.choose hex=c := assignment.injective
      ((Classical.choose_spec hex).trans hc)
    simpa only [affineDiskForcedShift,dite_eq_left hex,hchoose] using h j hj

/-- Every selected p-block assignment forces at least m+1 independent positions. -/
theorem card_affineDiskMovingPositions_ge (r p d : ℕ) [NeZero p] (hpr:p≤ r)
    (part : Fin ((r-1)*(d+1)+1)→ Fin r) (assignment : ZMod p ↪ Fin r)
    (hpart : ∀c,(Finset.univ.filter (fun i=>part i=c)).card≤ d+1) :
    (p-1)*(d+1)+1≤(affineDiskMovingPositions part assignment).card := by
  apply card_selectedPositions_ge r p d (NeZero.pos p) hpr part _ _ hpart
  simp [ZMod.card]

/-- The finite shift bound for the exact colors of an arbitrary staircase.
No general-position or distinct-point assumption enters this combinatorial result. -/
theorem card_affineDiskCompatibleShifts_le (r p d : ℕ) [NeZero p] (hpr:p≤ r)
    (u : Fin ((p-1)*(d+1)+1)→ ZMod p)
    (o : AffineDiskStepOrder ((r-1)*(d+1)) ((p-1)*(d+1)))
    (part : Fin ((r-1)*(d+1)+1)→ Fin r) (assignment : ZMod p ↪ Fin r)
    (hpart : ∀c,(Finset.univ.filter (fun i=>part i=c)).card≤ d+1) :
    (Finset.univ.filter (AffineDiskShiftCompatible u o part assignment)).card≤
      p^((r-1)*(d+1)-(p-1)*(d+1)) := by
  have he : Finset.univ.filter (AffineDiskShiftCompatible u o part assignment)=
      prescribedShifts (affineDiskMovingPositions part assignment)
        (affineDiskForcedShift u o part assignment) := by
    ext t
    simp only [Finset.mem_filter,Finset.mem_univ,true_and,affineDiskShiftCompatible_iff]
  rw [he]
  exact card_prescribedShifts_le p _ _ _ _
    (card_affineDiskMovingPositions_ge r p d hpr part assignment hpart)

/-- Exact witness counting for the affine disk. The hypotheses are the two
outputs of its relative cyclic cochain: uniform support and a compatible
bounded-block partition for every supported word. No disk triangulation size
appears in the result. -/
theorem affineDisk_count_of_cyclic_support (r p d : ℕ) [NeZero p] (hpr:p≤ r)
    {T : Type*} [Fintype T]
    (part : T→ Fin ((r-1)*(d+1)+1)→ Fin r)
    (hpart : ∀b c,(Finset.univ.filter (fun i=>part b i=c)).card≤ d+1)
    (good : (Fin ((r-1)*(d+1)+1)→ ZMod p)→(Fin ((p-1)*(d+1))→ ZMod p)→ Prop)
    (hsupport : ∀t,p^((p-1)*(d+1))≤4^((p-1)*(d+1))*
      (Finset.univ.filter (fun w=>good t w)).card)
    (hcover : ∀t w,good t w→∃(o:AffineDiskStepOrder ((r-1)*(d+1)) ((p-1)*(d+1)))
        (b:T) (assignment:ZMod p ↪ Fin r),
      AffineDiskShiftCompatible (Fin.cons 0 w) o (part b) assignment t) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*Fintype.card T := by
  classical
  let J := AffineDiskStepOrder ((r-1)*(d+1)) ((p-1)*(d+1)) × T × (ZMod p ↪ Fin r)
  let s := fun (_:Fin ((p-1)*(d+1))→ ZMod p) (j:J)=>
    affineDiskMovingPositions (part j.2.1) j.2.2
  let v := fun (w:Fin ((p-1)*(d+1))→ ZMod p) (j:J)=>
    affineDiskForcedShift (Fin.cons 0 w) j.1 (part j.2.1) j.2.2
  have hfac : p.factorial=p*(p-1).factorial := by
    have hp : p=p-1+1 := by have := NeZero.pos p;omega
    conv_lhs => rw [hp,Nat.factorial_succ]
    rw [← hp]
  have hJ : Fintype.card J=p*((p-1).factorial*r.choose p*
      ((r-1)*(d+1)).choose ((p-1)*(d+1))*Fintype.card T) := by
    simp only [J,Fintype.card_prod,card_affineDiskStepOrder,Fintype.card_embedding_eq,
      Fintype.card_fin,ZMod.card,Nat.descFactorial_eq_factorial_mul_choose,hfac]
    ring
  have h := affineDiskShift_count_of_support p ((r-1)*(d+1)) ((p-1)*(d+1))
    ((p-1).factorial*r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*Fintype.card T)
    (Nat.mul_le_mul_right _ (Nat.sub_le_sub_right hpr 1))
    (by simp) hJ good s v
    (fun w j=>card_affineDiskMovingPositions_ge r p d hpr (part j.2.1) j.2.2 (hpart j.2.1))
    (by
      intro t w hw
      obtain ⟨o,b,assignment,hc⟩ := hcover t w hw
      exact ⟨(o,b,assignment),(affineDiskShiftCompatible_iff _ _ _ _ _).mp hc⟩)
    hsupport
  simpa only [Nat.mul_assoc] using h

end AsymptoticSierksma
end
end PortAffineDiskWitness

/-! ### ShiftCount -/
section PortShiftCount
/-! Exact finite double counting for independent translations of colors. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

variable {X I : Type*} [AddCommGroup X] [Fintype X] [DecidableEq X] [Fintype I]

/-- The number of expanded word terms meeting the actual support after a shift. -/
def shiftedHitCount (word : I → X) (support : Finset X) (t : X) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => word i + t ∈ support).card

/-- A fixed word meets a support set exactly once for each member of that set
as the independent translation ranges over all color assignments. -/
theorem shift_hit_fiber_card (w : X) (support : Finset X) :
    (Finset.univ.filter fun t => w+t ∈ support).card = support.card := by
  classical
  apply Finset.card_bij (fun t _ => w+t)
  · intro t ht
    exact (Finset.mem_filter.mp ht).2
  · intro t ht s hs hts
    exact add_left_cancel hts
  · intro x hx
    refine ⟨x-w, ?_, ?_⟩
    · simpa [sub_eq_add_neg, add_comm, add_left_comm, add_assoc] using hx
    · abel

/-- The finite double count is exact; no independence or probability premise
is assumed. Repeated words in the family are counted with their multiplicity. -/
theorem shiftedHitCount_sum (word : I → X) (support : Finset X) :
    (∑ t : X, shiftedHitCount word support t) = Fintype.card I * support.card := by
  classical
  unfold shiftedHitCount
  simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
  rw [Finset.sum_comm]
  have hf (i : I) : (∑ t : X, if word i+t ∈ support then 1 else 0) = support.card := by
    rw [← Finset.sum_filter, ← Finset.card_eq_sum_ones]
    exact shift_hit_fiber_card (word i) support
  simp_rw [hf]
  simp

/-- A support requirement holding for every independent translation implies
this denominator-free counting inequality. -/
theorem shiftedHitCount_lower_bound (word : I → X) (support : Finset X) (L : ℕ)
    (hL : ∀ t, L ≤ shiftedHitCount word support t) :
    Fintype.card X * L ≤ Fintype.card I * support.card := by
  calc
    Fintype.card X * L = ∑ _t : X, L := by simp
    _ ≤ ∑ t : X, shiftedHitCount word support t := Finset.sum_le_sum (fun t _ => hL t)
    _ = _ := shiftedHitCount_sum word support

/-- The same exact finite counting argument accepts a rational rank bound. -/
theorem shiftedHitCount_lower_bound_rat (word : I → X) (support : Finset X) (L : ℚ)
    (hL : ∀ t, L ≤ (shiftedHitCount word support t : ℚ)) :
    (Fintype.card X : ℚ) * L ≤ (Fintype.card I : ℚ) * support.card := by
  calc
    (Fintype.card X : ℚ) * L = ∑ _t : X, L := by simp
    _ ≤ ∑ t : X, (shiftedHitCount word support t : ℚ) := Finset.sum_le_sum (fun t _ => hL t)
    _ = _ := by exact_mod_cast shiftedHitCount_sum word support

/-- Independent color translations at `N` nonroot positions give exactly
`|G|^N` shifts. The root is absent from this shift space and stays fixed. -/
theorem independent_shift_count (G : Type*) [AddCommGroup G] [Fintype G] [DecidableEq G]
    (N : ℕ) (word : I → (Fin N → G)) (support : Finset (Fin N → G)) (L : ℚ)
    (hL : ∀ t, L ≤ (shiftedHitCount word support t : ℚ)) :
    (Fintype.card G : ℚ)^N * L ≤ (Fintype.card I : ℚ) * support.card := by
  simpa using shiftedHitCount_lower_bound_rat word support L hL

/-- A coefficient expansion supported on successful shifted words has no
more supported terms than the corresponding hit count. -/
theorem coefficientSupport_card_le_shiftedHitCount
    {F : Type*} [Field F] (word : I → X) (support : Finset X)
    (t : X) (c : I → F)
    (hsupport : ∀ i, c i ≠ 0 → word i+t ∈ support) :
    (coefficientSupport c).card ≤ shiftedHitCount word support t := by
  classical
  apply Finset.card_le_card
  intro i hi
  simp only [coefficientSupport, Finset.mem_filter, Finset.mem_univ, true_and] at hi
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsupport i hi⟩

/-- The finite counting step for a family of evaluated cochain expansions.
The support premise refers to actual shifted words, and the scalar-identity
premise can be supplied by a genuine coboundary calculation. -/
theorem evaluated_shift_count_bound {F V : Type*} [Field F]
    [AddCommGroup V] [Module F V] (n : ℕ)
    (E : V →ₗ[F] Matrix (Fin n) (Fin n) F) (terms : I → V)
    (hterms : ∀ i, (E (terms i)).rank ≤ 1)
    (word : I → X) (support : Finset X) (c : X → I → F) (η : X → F)
    (hη : ∀ t, η t ≠ 0)
    (hvalue : ∀ t, E (∑ i, c t i • terms i) = η t • 1)
    (hsupport : ∀ t i, c t i ≠ 0 → word i+t ∈ support) :
    Fintype.card X * n ≤ Fintype.card I * support.card := by
  apply shiftedHitCount_lower_bound word support n
  intro t
  exact (support_card_ge_of_scalar_identity n E terms (c t) hterms (η t) (hη t)
    (hvalue t)).trans
    (coefficientSupport_card_le_shiftedHitCount word support t (c t) (hsupport t))

end AsymptoticSierksma
end
end PortShiftCount

/-! ### CountingBridge -/
section PortCountingBridge
/-! From supported evaluations and independent shifts to actual unordered partitions. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma

/-- Successful full colorings with their fixed root omitted. -/
def successfulNonrootWords {C : Type*} [Fintype C] [Zero C] (N : ℕ)
    (Success : (Fin (N+1) → C) → Prop) : Finset (Fin N → C) := by
  classical
  exact Finset.univ.filter fun w => Success (Fin.cons 0 w)

/-- Removing or adjoining the fixed root preserves the exact support count. -/
theorem successfulNonrootWords_card {C : Type*} [Fintype C] [Zero C] (N : ℕ)
    (Success : (Fin (N+1) → C) → Prop) :
    (successfulNonrootWords N Success).card =
      (rootedSuccessfulColorings (0 : Fin (N+1)) (0 : C) Success).card := by
  classical
  apply Finset.card_bij (fun (w : Fin N → C) _ =>
    Fin.cons (α := fun _ : Fin (N+1) => C) (0 : C) w)
  · intro w hw
    simp only [rootedSuccessfulColorings, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨rfl, (Finset.mem_filter.mp hw).2⟩
  · intro w hw v hv he
    funext i
    exact congrFun he i.succ
  · intro c hc
    have hc' : c 0 = 0 ∧ Success c := by
      simpa only [rootedSuccessfulColorings, Finset.mem_filter, Finset.mem_univ, true_and] using hc
    refine ⟨Fin.tail c, ?_, ?_⟩
    · simp only [successfulNonrootWords, Finset.mem_filter, Finset.mem_univ, true_and]
      simpa only [← hc'.1, Fin.cons_self_tail] using hc'.2
    · rw [← hc'.1, Fin.cons_self_tail]

/-- The geometric support cardinal is the exact factorial multiple of the
number of actual unordered successful partitions of all original labels. -/
theorem successfulNonrootWords_geometric_card {C D : Type*} [Fintype C] [Zero C]
    (N : ℕ) (f : RealSimplex (Fin (N+1)) → D) :
    (successfulNonrootWords N (SuccessfulColoring (Fin (N+1)) C f)).card =
      Nat.factorial (Fintype.card C-1) *
        (successfulColoringPartitions (0 : Fin (N+1)) (0 : C)
          (SuccessfulColoring (Fin (N+1)) C f)).card := by
  rw [successfulNonrootWords_card]
  exact geometric_rootedColorings_card (Fin (N+1)) C f 0 0

/-- Exact shift counting followed by the factorial count of actual unordered
geometric partitions. The sole support condition is checked on each shifted word. -/
theorem evaluated_shift_partition_count
    {F C D V I : Type*} [Field F] [AddCommGroup C] [Fintype C] [DecidableEq C]
    [AddCommGroup V] [Module F V] [Fintype I]
    (N n : ℕ) (f : RealSimplex (Fin (N+1)) → D)
    (E : V →ₗ[F] Matrix (Fin n) (Fin n) F) (terms : I → V)
    (hterms : ∀ i, (E (terms i)).rank ≤ 1)
    (word : I → (Fin N → C)) (c : (Fin N → C) → I → F) (η : (Fin N → C) → F)
    (hη : ∀ t, η t ≠ 0)
    (hvalue : ∀ t, E (∑ i, c t i • terms i) = η t • 1)
    (hsupport : ∀ t i, c t i ≠ 0 →
      SuccessfulColoring (Fin (N+1)) C f (Fin.cons 0 (word i+t))) :
    (Fintype.card C)^N * n ≤ Fintype.card I * Nat.factorial (Fintype.card C-1) *
      (successfulColoringPartitions (0 : Fin (N+1)) (0 : C)
        (SuccessfulColoring (Fin (N+1)) C f)).card := by
  classical
  have h := evaluated_shift_count_bound n E terms hterms word
    (successfulNonrootWords N (SuccessfulColoring (Fin (N+1)) C f)) c η hη hvalue
    (by intro t i hi; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupport t i hi⟩)
  rw [successfulNonrootWords_geometric_card] at h
  simpa only [Fintype.card_fun, Fintype.card_fin, mul_assoc] using h

/-- The complete single-cyclic-factor counting argument, conditional only
on the displayed supported-cochain bridge for the actual map f. Every cochain
relation uses the genuine alternating face differential, and the conclusion
counts actual unordered partitions of the original labeled simplex. -/
theorem prime_partition_count_of_supported_cochains (p k : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hk : 0 < k) {D : Type*}
    (f : RealSimplex (Fin (2*k+1)) → D)
    (u : (Fin (2*k) → ZMod p) → OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η : (Fin (2*k) → ZMod p) → ZMod p) (hη : ∀ t, η t ≠ 0)
    (hcohomology : ∀ t, ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u t = η t • carryCupCochain p k +
        topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v)
    (hsupport : ∀ t w, u t (OrderedJoinFace.top (Fin.cons (0 : ZMod p) w)) ≠ 0 →
      SuccessfulColoring (Fin (2*k+1)) (ZMod p) f (Fin.cons 0 (w+t))) :
    ((p : ℚ)/4)^(2*k) ≤ (Nat.factorial (p-1) : ℚ) *
      (successfulColoringPartitions (0 : Fin (2*k+1)) (0 : ZMod p)
        (SuccessfulColoring (Fin (2*k+1)) (ZMod p) f)).card := by
  classical
  let support := successfulNonrootWords (2*k)
    (SuccessfulColoring (Fin (2*k+1)) (ZMod p) f)
  have hL (t : Fin (2*k) → ZMod p) :
      ((p : ℚ)/4)^(2*k) ≤ (shiftedHitCount (fun w => w) support t : ℚ) := by
    have h := rooted_carry_support_lower_bound_rational p k hp hk (u t) (η t) (hη t)
      (hcohomology t)
    have hs := coefficientSupport_card_le_shiftedHitCount (fun w => w) support t
      (fun w => u t (OrderedJoinFace.top (Fin.cons (0 : ZMod p) w)))
      (by intro w hw; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsupport t w hw⟩)
    exact h.trans (by exact_mod_cast hs)
  have h := independent_shift_count (ZMod p) (2*k) (fun w => w) support
    (((p : ℚ)/4)^(2*k)) hL
  dsimp only [support] at h
  rw [successfulNonrootWords_geometric_card] at h
  simp only [ZMod.card, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, Nat.cast_mul] at h
  have hpos : (0 : ℚ) < (p : ℚ)^(2*k) := pow_pos (by exact_mod_cast (show 0< p by omega)) _
  apply (mul_le_mul_iff_right₀ hpos).mp
  simpa only [mul_assoc] using h

end AsymptoticSierksma
end
end PortCountingBridge

/-! ### PrimeCount -/
section PortPrimeCount
noncomputable section
namespace AsymptoticSierksma

/-- Integer form of the prime count, with the supported-cochain premises explicit. -/
theorem prime_partition_count_denominator_cleared (p k : ℕ) [Fact p.Prime]
    (hp : 2 < p) (hk : 0 < k) {D : Type*}
    (f : RealSimplex (Fin (2*k+1)) → D)
    (u : (Fin (2*k) → ZMod p) → OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k))
    (η : (Fin (2*k) → ZMod p) → ZMod p) (hη : ∀ t, η t ≠ 0)
    (hcohomology : ∀ t, ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) (2*k) (2*k-1),
      u t = η t • carryCupCochain p k +
        topCoboundary (ZMod p) (ZMod p) (2*k) (Nat.mul_pos (Nat.succ_pos 1) hk) v)
    (hsupport : ∀ t w, u t (OrderedJoinFace.top (Fin.cons (0 : ZMod p) w)) ≠ 0 →
      SuccessfulColoring (Fin (2*k+1)) (ZMod p) f (Fin.cons 0 (w+t))) :
    p^(2*k) ≤ 4^(2*k) * (Nat.factorial (p-1) *
      (successfulColoringPartitions (0 : Fin (2*k+1)) (0 : ZMod p)
        (SuccessfulColoring (Fin (2*k+1)) (ZMod p) f)).card) := by
  apply (nat_rank_bound_iff_rational p (2*k) _).mpr
  simpa only [Nat.cast_mul] using
    prime_partition_count_of_supported_cochains p k hp hk f u η hη hcohomology hsupport

/-- The actual top dimension of the prime deleted join is even. -/
theorem prime_top_dimension_even (p d : ℕ) [Fact p.Prime] (hp : 2 < p) :
    2 * (((p-1)*(d+1))/2) = (p-1)*(d+1) := by
  have he := (Fact.out : Nat.Prime p).even_sub_one (by omega : p ≠ 2)
  obtain ⟨a, ha⟩ := he
  rw [ha, show (a+a)*(d+1) = 2*(a*(d+1)) by ring]
  omega

end AsymptoticSierksma
end
end PortPrimeCount

/-! ### UnfinishedTargets -/
section PortUnfinishedTargets
/-! Target ledger. These are propositions, never axioms. The prime targets
are now proved in PrimeSupportedExact and PrimeSierksmaExact. The full
prime-power target is now proved in PrimePowerSierksma. -/


noncomputable section
namespace AsymptoticSierksma

/-- Carry reference transported to an equal, displayed top dimension. -/
def carryTopReference (p n : ℕ) [Fact p.Prime] (heven : 2*(n/2)=n) :
    OrderedJoinCochain (ZMod p) (ZMod p) n n :=
  cast (congrArg (fun b => OrderedJoinCochain (ZMod p) (ZMod p) b b) heven)
    (carryCupCochain p (n/2))

/-- Exact prime supported-cochain statement, now proved by
`primeSupportedCarryTarget_proved`. A global primitive must
match the reference on every zero-free closed facet. Subtracting its actual
coboundary then gives the supported representative; no Euler representative
is assumed here. This declaration is a target proposition, not a proof. -/
def PrimeSupportedCarryTarget : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (hp : 2 < p),
    let n := (p-1)*(d+1)
    ∀ f : RealSimplex (Fin (n+1)) → Fin d → ℝ, Continuous f →
    ∃ v : OrderedJoinCochain (ZMod p) (ZMod p) n (n-1),
      ∀ w : Fin (n+1) → ZMod p,
        (¬ SuccessfulColoring (Fin (n+1)) (ZMod p) f w) →
        carryTopReference p n (prime_top_dimension_even p d hp) (OrderedJoinFace.top w) =
          topCoboundary (ZMod p) (ZMod p) n
            (Nat.mul_pos (by omega) (Nat.succ_pos d)) v (OrderedJoinFace.top w)

/-- Actual unordered Tverberg partitions of all original labels. -/
def tverbergPartitionCount (n r : ℕ) [NeZero r] {D : Type*}
    (f : RealSimplex (Fin (n+1)) → D) : ℕ :=
  (successfulColoringPartitions (0 : Fin (n+1)) (0 : Fin r)
    (SuccessfulColoring (Fin (n+1)) (Fin r) f)).card

/-- The exact prime theorem target, now proved by `primeSierksmaTarget_proved`. -/
def PrimeSierksmaTarget : Prop :=
  ∀ (p d : ℕ) [Fact p.Prime] (hp : 2 < p),
    let n := (p-1)*(d+1)
    ∀ f : RealSimplex (Fin (n+1)) → Fin d → ℝ, Continuous f →
      p^n ≤ 4^n * Nat.factorial (p-1) * tverbergPartitionCount n p f

/-- The requested prime-power theorem with the exact staircase multinomial.
The p=2 case is included. Now proved by primePowerSierksmaTarget_proved;
this proposition is not a custom assumption. -/
def PrimePowerSierksmaTarget : Prop :=
  ∀ (p k d : ℕ) (hp : p.Prime) (_hk : 0 < k),
    letI : NeZero (p^k) := ⟨pow_ne_zero k hp.ne_zero⟩
    let r := p^k
    let n := (r-1)*(d+1)
    let degrees : Fin k → ℕ := fun i => (d+1)*(p-1)*p^i.val
    let S := Nat.multinomial Finset.univ degrees
    ∀ f : RealSimplex (Fin (n+1)) → Fin d → ℝ, Continuous f →
      r^n ≤ 4^n * Nat.factorial (r-1) * S * tverbergPartitionCount n r f

end AsymptoticSierksma
end
end PortUnfinishedTargets

/-! ### AffineDiskPartitions -/
section PortAffineDiskPartitions
/-! The disk-independent witness count for actual unordered partitions.
The remaining geometric inputs are displayed explicitly as support and
compatible bounded-block witnesses. -/


noncomputable section
open scoped BigOperators
namespace AsymptoticSierksma
open scoped Classical

/-- Forgetting the color names of any successful coloring gives an actual
partition in the rooted enumeration; its root is normalized by a color swap. -/
theorem coloringPartition_mem_of_relabel_invariant {I C : Type*}
    [Fintype I] [Fintype C] (i₀:I) (c₀:C) (Success:(I→ C)→ Prop)
    (hrel:∀w,Success w→∀e:Equiv.Perm C,Success (fun i=>e (w i)))
    (w:I→ C) (hw:Success w) :
    coloringPartition w∈successfulColoringPartitions i₀ c₀ Success := by
  classical
  let e := Equiv.swap (w i₀) c₀
  apply Finset.mem_image.mpr
  refine ⟨fun i=>e (w i),Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,hrel w hw e⟩,?_⟩
  · simp [e]
  · apply Setoid.ext
    intro i j
    exact e.injective.eq_iff

/-- A fixed representative of each actually enumerated partition. -/
def partitionRepresentative {I C : Type*} [Fintype I] [Fintype C]
    (i₀:I) (c₀:C) (Success:(I→ C)→ Prop)
    (P:successfulColoringPartitions i₀ c₀ Success) : I→ C :=
  Classical.choose (Finset.mem_image.mp P.property)

theorem partitionRepresentative_spec {I C : Type*} [Fintype I] [Fintype C]
    (i₀:I) (c₀:C) (Success:(I→ C)→ Prop)
    (P:successfulColoringPartitions i₀ c₀ Success) :
    Success (partitionRepresentative i₀ c₀ Success P) ∧
      coloringPartition (partitionRepresentative i₀ c₀ Success P)=P.val := by
  have h := Classical.choose_spec (Finset.mem_image.mp P.property)
  exact ⟨(Finset.mem_filter.mp h.1).2.2,h.2⟩

/-- Exact affine-disk count for actual successful partitions, conditional
only on the displayed two geometric outputs. Repeated point images are
allowed: blocks and shift constraints use the original labels. -/
theorem affineDisk_partition_count_of_support (r p d : ℕ) [NeZero p] [NeZero r]
    (hpr:p≤ r) {D:Type*}
    (f:RealSimplex (Fin ((r-1)*(d+1)+1))→ D)
    (good:(Fin ((r-1)*(d+1)+1)→ ZMod p)→(Fin ((p-1)*(d+1))→ ZMod p)→ Prop)
    (hsupport:∀t,p^((p-1)*(d+1))≤4^((p-1)*(d+1))*
      (Finset.univ.filter (fun w=>good t w)).card)
    (hcover:∀t w,good t w→∃(o:AffineDiskStepOrder ((r-1)*(d+1)) ((p-1)*(d+1)))
        (part:Fin ((r-1)*(d+1)+1)→ Fin r) (assignment:ZMod p ↪ Fin r),
      SuccessfulColoring (Fin ((r-1)*(d+1)+1)) (Fin r) f part ∧
        ColoringBlocksBounded (d+1) part ∧
        AffineDiskShiftCompatible (Fin.cons 0 w) o part assignment t) :
    p^((p-1)*(d+1))≤4^((p-1)*(d+1))*(p-1).factorial*
      r.choose p*((r-1)*(d+1)).choose ((p-1)*(d+1))*
        tverbergPartitionCount ((r-1)*(d+1)) r f := by
  classical
  let Success := fun part:Fin ((r-1)*(d+1)+1)→ Fin r=>
    SuccessfulColoring (Fin ((r-1)*(d+1)+1)) (Fin r) f part ∧
      ColoringBlocksBounded (d+1) part
  let partitions := successfulColoringPartitions (0:Fin ((r-1)*(d+1)+1)) (0:Fin r) Success
  let rep := partitionRepresentative (0:Fin ((r-1)*(d+1)+1)) (0:Fin r) Success
  have hrep (P:partitions) := partitionRepresentative_spec
    (0:Fin ((r-1)*(d+1)+1)) (0:Fin r) Success P
  have hrel (w) (hw:Success w) (e:Equiv.Perm (Fin r)) : Success (fun i=>e (w i)) :=
    ⟨SuccessfulColoring.relabel _ _ hw.1 e,hw.2.relabel e⟩
  have hcount := affineDisk_count_of_cyclic_support r p d hpr (T:=partitions) rep
    (fun P c=>by
      have hb := (hrep P).1.2 c
      convert hb using 1
      congr 1
      ext i
      simp [rep]) good hsupport (by
      intro t w hw
      obtain ⟨o,part,assignment,hpart,hbounded,hc⟩ := hcover t w hw
      let P:partitions := ⟨coloringPartition part,
        coloringPartition_mem_of_relabel_invariant _ _ Success hrel part ⟨hpart,hbounded⟩⟩
      have heq : coloringPartition part=coloringPartition (rep P) := (hrep P).2.symm
      obtain ⟨e,he⟩ := exists_relabel_of_partition_eq part (rep P)
        (SuccessfulColoring.surjective _ _ hpart)
        (SuccessfulColoring.surjective _ _ (hrep P).1.1) heq
      refine ⟨o,P,assignment.trans e.toEmbedding,?_⟩
      intro j c hj
      apply hc j c
      apply e.injective
      exact (he j).trans hj)
  have hcard : Fintype.card partitions≤ tverbergPartitionCount ((r-1)*(d+1)) r f := by
    rw [Fintype.card_coe]
    apply Finset.card_le_card
    intro P hP
    simp only [partitions,successfulColoringPartitions,Finset.mem_image,
      rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and] at hP
    simp only [tverbergPartitionCount,successfulColoringPartitions,Finset.mem_image,
      rootedSuccessfulColorings,Finset.mem_filter,Finset.mem_univ,true_and]
    obtain ⟨w,⟨hw0,hs⟩,heq⟩ := hP
    exact ⟨w,⟨hw0,hs.1⟩,heq⟩
  exact hcount.trans (Nat.mul_le_mul_left _ hcard)

end AsymptoticSierksma
end
end PortAffineDiskPartitions
