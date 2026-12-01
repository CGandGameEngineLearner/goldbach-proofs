import New.Derivatives.Vacuum.MarkedSignedCommutator
import New.Derivatives.Vacuum.MarkedIdelicDivision

/-! # The finite Weil pairing on signed marked CM fibres

The physical signed charts identify the algebraic commutator with the native
adelic pairing. This determines the norm of the geometric torsion multiplier
before identifying its finite ray classes. -/

noncomputable section
open CategoryTheory AlgebraicGeometry New New.Variety NumberField
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {η : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}

private theorem pull_pow {X Y : Scheme} {I : Type} (L : LineBundle X I) (f : Y ⟶ X) (n : ℕ) :
    (L.pow n).pull f = (L.pull f).pow n := by
  apply LineBundle.ext
  · funext i
    apply SetLike.coe_injective
    simp [LineBundle.pow, TopologicalSpace.Opens.coe_iInf, Set.preimage_iInter]
  · funext i j R t
    simp [LineBundle.pow, PointFn.pull, Finset.prod_apply]

theorem parallelogramLaw_baseChange {S U : Scheme} {A : Over S} {Y : Over U}
    [AddObj A] [AddObj Y] [ModuleObj ℤ A] [ModuleObj ℤ Y]
    {b : U ⟶ S} {f : (Over.map b).obj Y ⟶ A} (H : IsGroupBaseChange (R := ℤ) b f)
    {I : Type} {L : LineBundle A.left I} (law : L.picClass.ParallelogramLaw) :
    Pic.ParallelogramLaw (A := Y) (L.pull f.left).picClass := by
  intro T x y
  simp only [H.atPoint_picClass_pull, map_add, map_sub, map_zero]
  exact law _ _

/-- Pull the algebraic theta-group commutator to a conjugate fibre. Only the
source needs a signed analytic chart to evaluate its scalar. -/
theorem conjugateFibreCommutator_of_division (σ : ℂ ≃+* ℂ) (C : GeometricFibreChart η M E)
    (law : M.line.picClass.ParallelogramLaw) {n : ℕ} (γ δ : Unit → E)
    {x y : ComplexPoint ((Over.pullback (complexBase (σ.toRingHom.comp η))).obj M.group)}
    (hx : specMap σ.toRingHom ≫ (markedExpMap C.uniformization (realImage γ)).left =
      (complexPointEquiv (M := M) (Variety.isGroupBaseChange_counit (O := ℤ)
        (complexBase (σ.toRingHom.comp η))) x).left)
    (hy : specMap σ.toRingHom ≫ (markedExpMap C.uniformization (realImage δ)).left =
      (complexPointEquiv (M := M) (Variety.isGroupBaseChange_counit (O := ℤ)
        (complexBase (σ.toRingHom.comp η))) y).left)
    (hp : (n : E) • γ ∈ idealLattice E Unit) (hq : (n : E) • δ ∈ idealLattice E Unit) :
    HasFibreCommutator ((M.line.pull ((Over.mapPullbackAdj
      (complexBase (σ.toRingHom.comp η))).counit.app M.group).left).pow n) x y
      (σ (ratPhase ((n : E) • γ) δ)) := by
  let base := Variety.isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase η)
  let π := ((Over.mapPullbackAdj (complexBase η)).counit.app M.group).left
  let π' := ((Over.mapPullbackAdj (complexBase (σ.toRingHom.comp η))).counit.app M.group).left
  have par := parallelogramLaw_baseChange base law
  obtain ⟨f,H,fac,sections⟩ := exists_conjugateFibreProjection (η := η) (M := M) σ
  have killed (r : Unit → E) (hr : (n : E) • r ∈ idealLattice E Unit) :
      n • C.uniformization.expMap (realImage r) = 0 := by
    apply (complexPointEquiv (Variety.isGroupBaseChange_counit (A := M.group) (O := ℤ) (complexBase η))).injective
    rw [map_nsmul, map_zero]
    change n • markedExpMap C.uniformization (realImage r) = 0
    rw [← markedTorsionPoint_apply C.uniformization C.lattice_eq, ← map_nsmul,
      (CMReciprocity.nsmul_torsionClass_finiteImage_eq_zero_iff n r).2 hr,map_zero]
  obtain ⟨c,hc⟩ := exists_fibreCommutator_of_torsion par (killed γ hp) (killed δ hq)
  have hc' := hc.pull σ.toRingHom H
  have line : (((M.line.pull π).pow n).pull f.left) = (M.line.pull π').pow n := by
    rw [pull_pow, ← LineBundle.pull_comp, fac]
  rwa [line, (sections _ _).2 hx, (sections _ _).2 hy, C.ratPhase_of_fibreCommutator hc] at hc'

/-- The Galois comparison of the actual signed analytic pairings on rational
lifts of corresponding division points. -/
theorem map_ratPhase_on_signedFibres (σ : ℂ ≃+* ℂ) {pe : PlaceEmbedding E}
    [WeilData (WithPlaceEmbedding E pe)] (C : GeometricFibreChart η M E)
    (D : GeometricFibreChart (σ.toRingHom.comp η) M (WithPlaceEmbedding E pe))
    (law : M.line.picClass.ParallelogramLaw)
    {n : ℕ} (γ δ : Unit → E) (γ' δ' : Unit → WithPlaceEmbedding E pe)
    (hx : specMap σ.toRingHom ≫ (markedExpMap C.uniformization (realImage γ)).left =
      (markedExpMap D.uniformization (realImage γ')).left)
    (hy : specMap σ.toRingHom ≫ (markedExpMap C.uniformization (realImage δ)).left =
      (markedExpMap D.uniformization (realImage δ')).left)
    (hp : (n : E) • γ ∈ idealLattice E Unit) (hq : (n : E) • δ ∈ idealLattice E Unit) :
    σ (ratPhase ((n : E) • γ) δ) = ratPhase (E := WithPlaceEmbedding E pe) ((n : WithPlaceEmbedding E pe) • γ') δ' := by
  exact D.ratPhase_of_fibreCommutator (conjugateFibreCommutator_of_division σ C law γ δ hx hy hp hq)

private theorem exists_signedDivisionLifts (σ : ℂ ≃+* ℂ) {pe : PlaceEmbedding E}
    [WeilData (WithPlaceEmbedding E pe)] [ModuleObj (𝓞 E) M.group] (C : GeometricFibreChart η M E)
    (D : GeometricFibreChart (σ.toRingHom.comp η) M (WithPlaceEmbedding E pe))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked) {m : ℕ} (hm : m ≠ 0) (x : Ô E) :
    let a := (existsUnique_conjugateTorsionUnit σ C D hC hD).choose
    let b := (isUnit_natCast_finAdele (E := E) hm).unit
    ∃ (γ : Unit → E) (γ' : Unit → WithPlaceEmbedding E pe),
      torsionClass (finiteImage γ) = torsionClass (fun _ : Unit ↦ b.inv * x.val) ∧
      torsionClass (finiteImage (E := WithPlaceEmbedding E pe) γ') =
        torsionClass (fun _ : Unit ↦ b.inv * (a.val.val * x.val)) ∧
      (m : E) • γ ∈ idealLattice E Unit ∧
      specMap σ.toRingHom ≫ (markedExpMap C.uniformization (realImage γ)).left =
        (markedExpMap D.uniformization (realImage γ')).left := by
  intro a b
  let y : Unit → 𝔸f E := fun _ ↦ b.inv * x.val
  obtain ⟨γ,hγ⟩ := exists_markedLabel (E := E) (torsionClass y)
  obtain ⟨γ',hγ'⟩ := exists_markedLabel (E := WithPlaceEmbedding E pe)
    (torsionClass (fun _ : Unit ↦ b.inv * (a.val.val * x.val)))
  refine ⟨γ,γ',hγ,hγ', ?_,?_⟩
  · apply (CMReciprocity.nsmul_torsionClass_finiteImage_eq_zero_iff m γ).1
    rw [hγ,← map_nsmul,torsionClass_eq_zero]
    intro i
    change m • (b.inv * x.val) ∈ Ô E
    rw [nsmul_eq_mul,show (m : 𝔸f E) = b.val from rfl, ← mul_assoc, b.val_inv, one_mul]
    exact x.prop
  · have he : (a.val.val • y) = (fun _ : Unit ↦ b.inv * (a.val.val * x.val)) :=
      funext fun _ ↦ mul_left_comm _ _ _
    rw [← markedTorsionPoint_apply C.uniformization C.lattice_eq,
      ← markedTorsionPoint_apply D.uniformization D.lattice_eq,hγ,hγ',← he]
    exact (existsUnique_conjugateTorsionUnit σ C D hC hD).choose_spec.1 y

/-- The unique torsion unit of the two signed marked fibres conjugates the
finite Weil pairing at every level on every pair of integral numerators. -/
theorem map_markedDivisionPair_on_signedFibres (σ : ℂ ≃+* ℂ) {pe : PlaceEmbedding E}
    [WeilData (WithPlaceEmbedding E pe)] [ModuleObj (𝓞 E) M.group] (C : GeometricFibreChart η M E)
    (D : GeometricFibreChart (σ.toRingHom.comp η) M (WithPlaceEmbedding E pe))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked)
    (law : M.line.picClass.ParallelogramLaw)
    (n : ℕ) (hn : n ≠ 0) (x y : Ô E) :
    let a := (existsUnique_conjugateTorsionUnit σ C D hC hD).choose
    σ (markedDivisionPair E n hn x y) =
      markedDivisionPair (WithPlaceEmbedding E pe) n hn (a.val*x) (a.val*y) := by
  intro a
  obtain ⟨γ,γ',hg,hg',hp,hx⟩ := exists_signedDivisionLifts σ C D hC hD hn x
  obtain ⟨δ,δ',he,he',hq,hy⟩ := exists_signedDivisionLifts σ C D hC hD hn y
  have H := map_ratPhase_on_signedFibres σ C D law δ γ δ' γ' hy hx hq hp
  rw [ratPhase_eq_markedDivisionPair hn x y γ δ hg he,
    ratPhase_eq_markedDivisionPair (E := WithPlaceEmbedding E pe) hn (a.val*x) (a.val*y) γ' δ' hg' he'] at H
  exact H

/-- For every complex automorphism the norm of the geometric multiplier is the
cyclotomic idele times the ratio of the two actual polarizers. -/
theorem signedFrame_mul_star (σ : ℂ ≃+* ℂ) {pe : PlaceEmbedding E}
    [W : WeilData (WithPlaceEmbedding E pe)] [ModuleObj (𝓞 E) M.group] (C : GeometricFibreChart η M E)
    (D : GeometricFibreChart (σ.toRingHom.comp η) M (WithPlaceEmbedding E pe))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked) (law : M.line.picClass.ParallelogramLaw) :
    let b := markedPairFrame pe (existsUnique_conjugateTorsionUnit σ C D hC hD).choose
    let j := Units.mk0 (WeilData.j (E := E)) WeilData.j_ne_zero
    let j' : Eˣ := Units.mk0 W.j W.j_ne_zero
    b * star b = CMType.tateCyclotomicIdele E σ * principalIdele (j / j') := by
  apply markedPairFrame_mul_star
  intro n hn r
  simpa only [mul_one] using map_markedDivisionPair_on_signedFibres σ C D hC hD law n hn 1
    (algebraMap (𝓞 E) (Ô E) r)

/-- The single global reflex correction for the actual diagram, using the
signed bases to compute the finite Weil pairings on the same integral line. -/
theorem existsUnique_signedReflexScalar [Algebra E Ω]
    (σ : ℂ ≃+* ℂ) (hσ : ∀ x : CMType.reflexField E, σ (x.val : ℂ) = (x.val : ℂ))
    (j : E →ₐ[ℚ] galoisClosureC E) (s : (𝔸f (CMType.reflexField E))ˣ)
    (hs : letI := CMType.tateReflexAlgebra E
      artinMap Gal(Ω/(CMType.reflexField E)) s = CMType.tateRestrictReflex E σ hσ)
    {pe : PlaceEmbedding E} [W : WeilData (WithPlaceEmbedding E pe)] [ModuleObj (𝓞 E) M.group]
    (C : GeometricFibreChart η M E) (D : GeometricFibreChart (σ.toRingHom.comp η) M (WithPlaceEmbedding E pe))
    (hC : C.IsCMMarked) (hD : D.IsCMMarked)
    (law : M.line.picClass.ParallelogramLaw)
    (ray : letI := CMType.tateReflexAlgebra E
      ∀ (N : ℕ) [NeZero N], QuotientGroup.mk
        (markedPairFrame pe (existsUnique_conjugateTorsionUnit σ C D hC hD).choose)⁻¹ =
        CMType.reflexArithmeticClass E j N (CMType.tateRestrictReflex E σ hσ)) :
    let f := s.map (CMType.reflexFiniteNorm E j)
    ∃! q : Eˣ, ∀ y : Unit → 𝔸f E,
      specMap σ.toRingHom ≫ (markedTorsionPoint C.uniformization C.lattice_eq
        (torsionClass ((WeilData.α (E := E)).inv • y))).left =
      (markedTorsionPoint D.uniformization D.lattice_eq
        (torsionClass ((show 𝔸f E from W.α.inv) • ((principalIdele q * f).val • y)))).left := by
  apply existsUnique_reflexScalar_on_markedTorsion σ hσ j s hs C D hC hD ray
  intro a n hn r
  simpa only [mul_one] using map_markedDivisionPair_on_signedFibres σ C D hC hD law n hn 1
    (algebraMap (𝓞 E) (Ô E) r)

end ERH.VacuumDescent.CubicalFibreModel
