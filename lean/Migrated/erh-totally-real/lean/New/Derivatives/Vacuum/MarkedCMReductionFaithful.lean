import New.Derivatives.Divisibility.DivisionSpecialization
import Lib.Shimura.AbelianScheme.NumberRingDimension
import Lib.Shimura.AbelianScheme.TangentCoordinates
import Lib.Shimura.AbelianScheme.Pairings

/-! # Faithfulness of good reduction on the actual prime-to-p division points

Reduction of proper points is equivariant for arithmetic Frobenius. At a
unit level it also detects equality in each fibre. Thus a comparison with
relative Frobenius on the special fibre determines the desired equation
on generic division points, even when the base embedding changes.
-/

noncomputable section
open New NumberField AlgebraicGeometry CategoryTheory MonoidalCategory CartesianMonoidalCategory
open New.Variety IsLocalRing

namespace ERH.CMReciprocity

variable {T : Type} [Field T] {K : Type} [Field K] [NumberField K] (G : Over (Spec (CommRingCat.of (𝓞 K)))) [New.IsAbelianScheme G]

/-- Over a local parameter ring, points with equal invertible multiples
are determined by their common specialization to any nonzero ring. -/
theorem local_points_eq_of_nsmul_eq {R D : Type} [CommRing R] [IsLocalRing R]
    [CommRing D] [Nontrivial D] {base : Spec (CommRingCat.of R) ⟶ Spec (CommRingCat.of (𝓞 K))}
    (red : Spec (CommRingCat.of D) ⟶ Spec (CommRingCat.of R)) {N : ℕ} (hN : IsUnit (N : R))
    (a b : Over.mk base ⟶ G) (hm : N • a = N • b) (hred : red ≫ a.left = red ≫ b.left) :
    a = b := by
  obtain ⟨g, hd⟩ := IsAbelianScheme.exists_relativeDimension_numberRing G
  let B := (Over.pullback base).obj G
  have hpb := isGroupBaseChange_counit (A := G) (O := ℤ) base
  let z : (Over.map base).obj (𝟙_ (Over (Spec (CommRingCat.of R)))) ⟶ Over.mk base :=
    Over.homMk (𝟙 _) (by simp)
  let diff := hpb.pointEquiv.symm (z ≫ (a - b))
  have hdiff : N • diff = 0 := by
    rw [← map_nsmul, ← comp_nsmul, nsmul_sub, hm,
      sub_self, comp_zero, map_zero]
  have hred' : toUnit (Over.mk red) ≫ diff = 0 := by
    apply hpb.pointEquiv.injective
    rw [map_zero]
    have eqn : hpb.pointEquiv (toUnit (Over.mk red) ≫ diff) =
        (Over.map base).map (toUnit (Over.mk red)) ≫ hpb.pointEquiv diff := by
      simp [IsGroupBaseChange.pointEquiv_apply]
    rw [eqn, LinearEquiv.apply_symm_apply, AddGrpObj.comp_sub, AddGrpObj.comp_sub, sub_eq_zero]
    apply Over.OverMorphism.ext
    simpa [z] using hred
  have hd' : SmoothOfRelativeDimension g B.hom :=
    inferInstanceAs (SmoothOfRelativeDimension g (Limits.pullback.snd G.hom base))
  have zero := eq_zero_of_nsmul_eq_zero_of_comp_eq_zero hd' hN hdiff hred'
  have eqn : z ≫ a = z ≫ b := sub_eq_zero.mp (by
    rw [← AddGrpObj.comp_sub]
    exact hpb.pointEquiv.symm.map_eq_zero_iff.mp zero)
  exact Over.OverMorphism.ext (by simpa [z] using congrArg CommaMorphism.left eqn)

/-- Two division points on the same generic fibre coincide as soon as their
reductions at the chosen closure place coincide and the level is a local unit. -/
theorem division_eq_of_closurePlaceReduction_eq (A : ValuationSubring T) {N : ℕ} (hN : IsUnit (N : A))
    {p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (𝓞 K))} (x y : Over.mk p ⟶ G) (hx : N • x = 0) (hy : N • y = 0)
    (hred : closurePlaceReduction G.hom A x.left = closurePlaceReduction G.hom A y.left) : x = y := by
  let i := specMap A.subtype
  have : IsDominant i :=
    ⟨(PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical _).mpr
      (by rw [(RingHom.injective_iff_ker_eq_bot _).mp Subtype.val_injective]; exact bot_le)⟩
  let u := (existsUnique_integral_at_closurePlace G.hom A x.left).choose
  let v := (existsUnique_integral_at_closurePlace G.hom A y.left).choose
  have hu : i ≫ u = x.left := (existsUnique_integral_at_closurePlace G.hom A x.left).choose_spec.1
  have hv : i ≫ v = y.left := (existsUnique_integral_at_closurePlace G.hom A y.left).choose_spec.1
  let base := u ≫ G.hom
  have hb : v ≫ G.hom = base := ext_of_isDominant i (by
    change i ≫ v ≫ G.hom = i ≫ u ≫ G.hom
    rw [← Category.assoc, ← Category.assoc, hv, hu, Over.w, Over.w])
  let a : Over.mk base ⟶ G := Over.homMk u rfl
  let b : Over.mk base ⟶ G := Over.homMk v hb
  let gen : Over.mk p ⟶ Over.mk base := Over.homMk i (by change i ≫ u ≫ G.hom = p; rw [← Category.assoc, hu, Over.w]; rfl)
  have ha : gen ≫ a = x := Over.OverMorphism.ext hu
  have hb' : gen ≫ b = y := Over.OverMorphism.ext hv
  have : IsReduced (Over.mk base).left := inferInstanceAs (IsReduced (Spec (CommRingCat.of A)))
  have inj : Function.Injective (fun t : Over.mk base ⟶ G ↦ gen ≫ t) := by
    intro t z h
    exact Over.OverMorphism.ext (ext_of_isDominant_of_isSeparated G.hom (t.w.trans z.w.symm) i
      (congrArg CommaMorphism.left h))
  have ht (z : Over.mk base ⟶ G) (hz : N • (gen ≫ z) = 0) : N • z = 0 := by
    apply inj
    change gen ≫ (N • z) = gen ≫ 0
    rw [AddMonObj.comp_nsmul, hz, AddMonObj.comp_zero]
  have he := local_points_eq_of_nsmul_eq G (specMap (residue A)) hN a b
    ((ht a (ha ▸ hx)).trans (ht b (hb' ▸ hy)).symm) hred
  have e : u = v := congrArg CommaMorphism.left he
  exact Over.OverMorphism.ext (hu.symm.trans ((congrArg (i ≫ ·) e).trans hv))

/-- For unit-level division, testing the q-power equation after reduction is
equivalent to testing the action of the actual arithmetic Frobenius. -/
theorem frobenius_division_iff_reduction (A : ValuationSubring T) {N q : ℕ} (hN : IsUnit (N : A))
    {F : Type} [Field F] [Algebra F T] {h : Gal(T/F)} (hf : IsFrob A q h) :
    ∃ r : ResidueField A →+* ResidueField A, (∀ z, r z = z ^ q) ∧
      ∀ (p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (𝓞 K))) (x : Over.mk p ⟶ G) (y : Over.mk (specMap h.toRingHom ≫ p) ⟶ G),
        N • x = 0 → N • y = 0 →
        (closurePlaceReduction G.hom A y.left = specMap r ≫ closurePlaceReduction G.hom A x.left ↔
          y.left = specMap h.toRingHom ≫ x.left) := by
  obtain ⟨r, hr, H⟩ := exists_residue_power_of_isFrob hf
  refine ⟨r, hr, fun p x y hx hy ↦ ?_⟩
  let j : Over.mk (specMap h.toRingHom ≫ p) ⟶ Over.mk p := Over.homMk (specMap h.toRingHom) rfl
  have hj : N • (j ≫ x) = 0 := by rw [← AddMonObj.comp_nsmul, hx, AddMonObj.comp_zero]
  rw [← H G.hom x.left]
  exact ⟨fun he ↦ congrArg CommaMorphism.left (division_eq_of_closurePlaceReduction_eq G A hN y (j ≫ x) hy hj he),
    congrArg (closurePlaceReduction G.hom A)⟩

/-- Inertia acts trivially on division of unit order over its fixed base.
This is the good-reduction implication of the Néron–Ogg–Shafarevich criterion. -/
theorem inertia_fixes_division {F : Type} [Field F] [Algebra F T]
    (A : ValuationSubring T) {N : ℕ} (hN : IsUnit (N : A))
    {h : Gal(T/F)} (hh : h ∈ inertiaGroup (Gal(T/F)) A)
    {p : Spec (CommRingCat.of T) ⟶ Spec (CommRingCat.of (𝓞 K))}
    (base : specMap h.toRingHom ≫ p = p) (x : Over.mk p ⟶ G) (hx : N • x = 0) :
    specMap h.toRingHom ≫ x.left = x.left := by
  obtain ⟨r, hr, H⟩ := frobenius_division_iff_reduction G A hN (mem_inertiaGroup_iff.mp hh)
  let y : Over.mk (specMap h.toRingHom ≫ p) ⟶ G := Over.homMk x.left (x.w.trans base.symm)
  let j : Over.mk (specMap h.toRingHom ≫ p) ⟶ Over.mk p := Over.homMk (𝟙 _) (by change 𝟙 _ ≫ p = specMap h.toRingHom ≫ p; rw [Category.id_comp, base])
  have hy : j ≫ x = y := Over.OverMorphism.ext (Category.id_comp _)
  have hNy : N • y = 0 := by rw [← hy, ← AddMonObj.comp_nsmul, hx, AddMonObj.comp_zero]
  have rid : r = RingHom.id _ := RingHom.ext fun z ↦ (hr z).trans (pow_one z)
  exact ((H p x y hx hNy).mp (by rw [rid]; change _ = Spec.map (𝟙 _) ≫ _; rw [Spec.map_id, Category.id_comp]; rfl)).symm

end ERH.CMReciprocity
