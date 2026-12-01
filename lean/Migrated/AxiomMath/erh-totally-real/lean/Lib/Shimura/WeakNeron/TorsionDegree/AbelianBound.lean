import Lib.Shimura.WeakNeron.TorsionDegree.PolarizedDegree
import Lib.Shimura.WeakNeron.TorsionDegree.FunctionField
import Lib.Shimura.WeakNeron.ProperTorsion.AffineCoordinates
import Lib.Shimura.WeakNeron.ProperTorsion.GenericDegree
import Lib.Shimura.WeakNeron.ProperTorsion.AbelianSchemeCriterion
import Lib.Shimura.WeakNeron.ProperTorsion.AdditiveCriterion
import Lib.Shimura.WeakNeron.TorsionPolarization.SymmetricSection

/-! # Bounding prime-to-characteristic torsion by polarized degree growth

For a group of dimension `g`, prime-to-characteristic multiplication is finite
étale and its iterates have generic degrees bounding the successive powers of
the torsion count. The parallelogram law on a single line bundle with an affine
section locus bounds those degrees by a constant times `m^(2gj)`. Taking roots
removes the constant.
-/

noncomputable section
open CategoryTheory MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
namespace New.WeakNeron.TorsionDegree
open ProperTorsion ProperTorsion.GenericDegree TorsionPolarization

private theorem coordinateSpace_mono {k E : Type} [Field k] [Field E] [Algebra k E]
    {m : ℕ} (r : Fin m → E) {a b : ℕ} (h : a ≤ b) : coordinateSpace k r a ≤ coordinateSpace k r b := by
  rintro x ⟨P,hP,rfl⟩
  exact ⟨P,(MvPolynomial.mem_restrictTotalDegree _ _ _).2
    (((MvPolynomial.mem_restrictTotalDegree _ _ _).1 hP).trans h),rfl⟩

/-- For this bound it suffices to prove the parallelogram law on the one bundle
whose section cuts out the affine chart. -/
theorem torsion_card_le_of_parallelogram {k : Type} [Field k] [IsAlgClosed k]
    (B : Over (Spec (.of k))) [AddObj B] [IsProper B.hom] [GeometricallyConnected B.hom]
    {g : ℕ} (hg : SmoothOfRelativeDimension g B.hom) {Idx : Type}
    (L : LineBundle B.left Idx) {s : Idx → PointFn B.left} (hs : L.IsSection s)
    (hpar : L.picClass.ParallelogramLaw) {U : B.left.Opens} (hU : IsAffineOpen U)
    (hnU : (U : Set B.left).Nonempty) (hz : NonvanishingOn L s U)
    (F : Finset Idx) (haff : ∀ i ∈ F, IsAffineOpen (L.opens i))
    (hcov : ∀ x : B.left, ∃ i ∈ F, x ∈ L.opens i)
    {m : ℕ} (hm : (m : k) ≠ 0) (t : Finset (𝟙_ _ ⟶ B)) (ht : ∀ x ∈ t, m • x = 0) :
    t.card ≤ m^(2*g) := by
  classical
  have := hg.smooth
  have : ConnectedSpace B.left := GeometricallyConnected.connectedSpace_of_subsingleton B.hom
  have : IsIntegral B.left := isIntegral_of_smooth_field_of_connectedSpace (k := k) B.hom
  let := (baseMap B).toAlgebra
  let p := B.left.fromSpecStalk (genericPoint B.left)
  have hu : genericPoint B.left ∈ U := RationalUnits.genericPoint_mem hnU.choose_spec
  have : Nonempty U := ⟨⟨_,hu⟩⟩
  let := (Spec.preimage (hU.fromSpec ≫ B.hom)).hom.toAlgebra
  obtain ⟨M,a,_,hfrac,hdim⟩ := affine_coordinates B hg hU hu
  let r i : B.left.functionField := B.left.germToFunctionField U (a i)
  have hcov' : TopologicalSpace.IsOpenCover (fun i : F ↦ L.opens i.1) := by
    rw [TopologicalSpace.IsOpenCover,eq_top_iff]
    intro x _
    obtain ⟨i,hi,hx⟩ := hcov x
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨i,hi⟩,hx⟩
  have hgen (V : B.left.Opens) (hV : (V : Set B.left).Nonempty) : LandsIn p V :=
    PointFn.landsIn_fromSpecStalk (RationalUnits.genericPoint_mem hV.choose_spec)
  obtain ⟨A,C,hAC⟩ := exists_polarized_coordinate_bound B.hom p (generic_over B) hgen L hs hz
    (hgen _ hnU) (fun i : F ↦ i.1) (fun i ↦ haff _ i.2) hcov' a r
    (fun i ↦ (PointFn.ofSection_fromSpecStalk hu _).symm)
  let := multiplicativeGroup B
  have : IsCommMonObj B := ⟨IsCommAddMonObj.add_comm B⟩
  have ht' (x) (hx : x ∈ t) : x ^ m = 1 := (point_pow_eq_nsmul x m).trans (ht x hx)
  let K := A+C+1
  apply le_of_pow_le_poly_mul_pow t.card (m^(2*g)) (K^g) 0 0
  intro j
  let n := m^j
  have hn : (n : k) ≠ 0 := by simpa only [n,Nat.cast_pow] using pow_ne_zero j hm
  let f := 𝟙 B ^ n
  have := (finite_etale_surjective_pow hg hn).2.2
  let hf := generic_eq_of_surjective f.left
  let e := endMap f hf
  have he : p ≫ f.left = specMap e.toRingHom ≫ p := (specMap_fieldMap f.left (specializes_of_eq hf)).symm
  have hq : (L.pow (n^2)).picClass = (L.pull f.left).picClass := by
    change (L.pow (n^2)).picClass = (L.pull (𝟙 B ^ n).left).picClass
    rw [LineBundle.picClass_pow, point_pow_eq_nsmul]
    exact (Variety.pull_nsmul_eq_sq_smul hpar n).symm
  obtain ⟨H,hH,hD,hnum⟩ := hAC f.left e he (n^2) hq
  obtain ⟨hfin,hlo⟩ := finite_and_card_pow_le_finrank hg hm t ht' j
  have nn : 0 < n := Nat.pos_of_ne_zero (fun h ↦ hn (by rw [h,Nat.cast_zero]))
  have nq : 1 ≤ n^2 := pow_pos nn _
  have bound : A + C*n^2 ≤ K*n^2 := by dsimp [K]; nlinarith [Nat.mul_le_mul_left A nq]
  have bound1 : 1 ≤ K*n^2 := Nat.mul_pos (Nat.succ_pos _) nq
  have hdeg := functionField_degree_le r e hdim bound1 hH (coordinateSpace_mono r bound hD)
    (fun i ↦ coordinateSpace_mono r bound (hnum i))
  refine hlo.trans (hdeg.trans (le_of_eq ?_))
  have hexp : (n^2)^g = (m^(2*g))^j := by
    simp only [n,← pow_mul]
    congr 1
    ring
  simp [mul_pow,hexp]

/-- The torsion inequality over an algebraically closed field follows from the theorem
of the cube on this base. The actual bundle and affine frame cover are constructed here. -/
theorem torsion_card_le_of_cube {k : Type} [Field k] [IsAlgClosed k]
    (hCube : TheoremOfTheCube (Spec (.of k))) (B : Over (Spec (.of k))) [IsAbelianScheme B]
    [GeometricallyConnected B.hom] {g : ℕ} (hg : SmoothOfRelativeDimension g B.hom)
    {m : ℕ} (hm : (m : k) ≠ 0) (t : Finset (𝟙_ _ ⟶ B)) (ht : ∀ x ∈ t, m • x = 0) :
    t.card ≤ m^(2*g) := by
  let : B.left.Over (Spec (.of k)) := ⟨B.hom⟩
  obtain ⟨L,s,U,hsym,hU,hne,hz,F,hF,hcov⟩ := exists_symmetric_affine_section B
  exact torsion_card_le_of_parallelogram B hg L s.2.1 (hCube.parallelogramLaw hsym) hU hne hz F hF hcov hm t ht

/-- Feed the abelian-scheme estimate through the stabilized characteristic-prime
image into the proper-group criterion used by the weak Néron model. -/
theorem abelianTorsionDegree_of_field_cube
    (hCube : ∀ (k : Type) [Field k] [IsAlgClosed k], TheoremOfTheCube (Spec (.of k))) :
    AbelianTorsionDegree := by
  apply abelianTorsionDegree_of_abelianScheme
  intro k _ _ B _ _ g hg m hm t ht
  exact torsion_card_le_of_cube (hCube k) B hg hm t ht

end New.WeakNeron.TorsionDegree
