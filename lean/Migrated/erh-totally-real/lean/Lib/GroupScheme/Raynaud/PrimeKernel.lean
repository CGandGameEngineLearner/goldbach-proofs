import Lib.GroupScheme.Raynaud.IntegralComponents
import Mathlib.Algebra.Module.TransferInstance
import Mathlib.Algebra.Module.Torsion.Basic
import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas

/-! # The residue action on an ideal kernel

The order acts on the ambient commutative group. Each point killed by the
ideal inherits an action of the residue ring. Its representing closed subgroup
therefore carries Raynaud's vector-scheme structure over the original base.
-/

noncomputable section

namespace New.Raynaud

open CategoryTheory AlgebraicGeometry New New.Variety Opposite Module CategoryTheory.Over AddMonObj
open IsDedekindDomain

variable {O R : Type} [CommRing O] [CommRing R] {A : Over (Spec (CommRingCat.of R))}
  [AddObj A] [ModuleObj O A] (I : Ideal O)

private abbrev torsionPoints (T : Over (Spec (CommRingCat.of R))) :=
  Submodule.torsionBySet O (T ⟶ A) I

private def torsionPresheaf : (Over (Spec (CommRingCat.of R)))ᵒᵖ ⥤ AddGrpCat where
  obj T := AddGrpCat.of (torsionPoints (A := A) I T.unop)
  map {T U} f := AddGrpCat.ofHom
    { toFun := fun x ↦ ⟨f.unop ≫ x.val, (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ by
        rw [← ModuleObj.comp_smul, (Submodule.mem_torsionBySet_iff _ _).mp x.property a, comp_zero]⟩
      map_zero' := Subtype.ext (comp_zero ..)
      map_add' := fun x y ↦ Subtype.ext (comp_add ..) }
  map_id T := by ext x; exact Category.id_comp _
  map_comp f g := by ext x; exact Category.assoc ..

variable {C : CommAlgCat R} {j : specOver R C ⟶ A}

/-- The points of the indicated immersion are precisely those annihilated by I. -/
def RepresentsIdealKernel (j : specOver R C ⟶ A) : Prop :=
  ∀ {T : Over (Spec (CommRingCat.of R))} (y : T ⟶ A),
    (∃ x, x ≫ j = y) ↔ y ∈ Submodule.torsionBySet O (T ⟶ A) I

/-- The existing scalar kernel represents the torsion of its principal ideal. -/
theorem represents_span (π : O) (h : IsFiniteKernelRing (π • 𝟙 A) C j) :
    RepresentsIdealKernel (Ideal.span {π}) j := by
  intro T y
  rw [← Ideal.submodule_span_eq, Submodule.torsionBySet_span_singleton_eq]
  change (∃ x, x ≫ j = y) ↔ π • y = 0
  constructor
  · rintro ⟨x, rfl⟩
    simpa using congrArg (x ≫ ·) h.comp_eq_zero
  · intro hy
    exact h.exists_comp_eq y (by simpa using hy)

/-- A Bézout projector on a finite flat scalar kernel cuts out the I-torsion
as a finite flat closed subgroup, including when I is nonprincipal. -/
theorem exists_idealKernel_of_projector {α e : O} (hα : α ∈ I) (h₁ : 1 - e ∈ I)
    (h₀ : ∀ a ∈ I, α ∣ e * a) (h : IsFiniteKernelRing (α • 𝟙 A) C j)
    [Flat (α • 𝟙 A).left] :
    ∃ (B : CommAlgCat R) (k : specOver R B ⟶ A),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion k.left ∧ RepresentsIdealKernel I k := by
  have := h.finite
  have := h.flat
  have := h.isClosedImmersion
  have := mono_of_mono_left j
  have hj : α • j = 0 := by simpa using h.comp_eq_zero
  have image : e • j ∈ Submodule.torsionBySet O _ I := by
    apply (Submodule.mem_torsionBySet_iff _ _).mpr
    intro a
    obtain ⟨b, hb⟩ := h₀ a a.property
    rw [smul_smul, mul_comm, hb, mul_comm α b, mul_smul, hj, smul_zero]
  have fixed {T : Over (Spec (CommRingCat.of R))} {y : T ⟶ A}
      (hy : y ∈ Submodule.torsionBySet O _ I) : e • y = y := by
    have hz := (Submodule.mem_torsionBySet_iff _ _).mp hy ⟨1 - e, h₁⟩
    simpa [sub_smul, sub_eq_zero, eq_comm] using hz
  obtain ⟨t, ht⟩ := h.exists_comp_eq (e • j) (by
    simpa using (Submodule.mem_torsionBySet_iff _ _).mp image ⟨α, hα⟩)
  obtain ⟨g, rfl⟩ := specOver.map_bijective.surjective t
  have he : g.comp g = g := by
    apply specOver.map_bijective.injective
    apply (cancel_mono j).mp
    rw [← specOver.map_comp, Category.assoc, ht, ModuleObj.comp_smul, ht, fixed image]
  let B := CommAlgCat.of R g.range
  let inc := specOver.map g.rangeRestrict
  let ret := specOver.map g.range.val
  have sectionEq : g.rangeRestrict.comp g.range.val = AlgHom.id R g.range := by
    ext ⟨z, a, ha⟩
    change g z = z
    rw [← ha]
    exact AlgHom.congr_fun he a
  have hir : inc ≫ ret = 𝟙 _ := by
    change specOver.map g.rangeRestrict ≫ specOver.map g.range.val = _
    rw [specOver.map_comp, sectionEq, specOver.map_id]
  have hri : ret ≫ inc = specOver.map g := by
    change specOver.map g.range.val ≫ specOver.map g.rangeRestrict = _
    rw [specOver.map_comp]
    rfl
  have hi : IsClosedImmersion inc.left :=
    IsClosedImmersion.spec_of_surjective (f := CommRingCat.ofHom g.rangeRestrict.toRingHom)
      g.rangeRestrict_surjective
  refine ⟨B, inc ≫ j, Module.Finite.of_surjective g.rangeRestrict.toLinearMap
    g.rangeRestrict_surjective, Module.Flat.of_retract g.range.val.toLinearMap
    g.rangeRestrict.toLinearMap (congrArg AlgHom.toLinearMap sectionEq), ?_, ?_⟩
  · change IsClosedImmersion (inc.left ≫ j.left)
    infer_instance
  · intro T y
    constructor
    · rintro ⟨x, rfl⟩
      have hk : inc ≫ j = inc ≫ (e • j) := by
        rw [← ht, ← hri, ← Category.assoc, ← Category.assoc, hir, Category.id_comp]
      apply (Submodule.mem_torsionBySet_iff _ _).mpr
      intro a
      rw [hk, ← ModuleObj.comp_smul, ← ModuleObj.comp_smul,
        (Submodule.mem_torsionBySet_iff _ _).mp image a, comp_zero, comp_zero]
    · intro hy
      obtain ⟨z, hz⟩ := h.exists_comp_eq y (by
        simpa using (Submodule.mem_torsionBySet_iff _ _).mp hy ⟨α, hα⟩)
      refine ⟨z ≫ ret, ?_⟩
      rw [Category.assoc, ← Category.assoc ret, hri, ht, ModuleObj.comp_smul, hz, fixed hy]

/-- An element of valuation one at a Dedekind prime and a projector onto its
prime factor. There is no ideal-class restriction on the prime. -/
theorem exists_prime_projector [IsDedekindDomain O] (P : HeightOneSpectrum O) :
    ∃ α ∈ P.asIdeal, α ≠ 0 ∧ ∃ e : O, 1 - e ∈ P.asIdeal ∧ ∀ a ∈ P.asIdeal, α ∣ e * a := by
  obtain ⟨α, hα, h₂⟩ := Ideal.exists_mem_pow_notMem_pow_succ P.asIdeal P.ne_bot P.isPrime.ne_top 1
  rw [pow_one] at hα
  have ha : α ≠ 0 := fun hz ↦ h₂ (hz ▸ Ideal.zero_mem _)
  obtain ⟨J, hJ⟩ := (Ideal.dvd_iff_le.mpr (P.asIdeal.span_singleton_le_iff_mem.mpr hα) :
    P.asIdeal ∣ Ideal.span {α})
  have hn : ¬ J ≤ P.asIdeal := fun h ↦ h₂ <| by
    have m : P.asIdeal * J ≤ P.asIdeal * P.asIdeal := Ideal.mul_mono_right h
    rw [← hJ, ← pow_two] at m
    exact m (Ideal.mem_span_singleton_self α)
  have sup : P.asIdeal ⊔ J = ⊤ := P.isMaximal.1.2 _ (left_lt_sup.mpr hn)
  obtain ⟨f, hf, e, he, hsum⟩ := Submodule.mem_sup.mp (show (1 : O) ∈ P.asIdeal ⊔ J by rw [sup]; trivial)
  refine ⟨α, hα, ha, e, ?_, fun a h ↦ Ideal.mem_span_singleton.mp ?_⟩
  · simpa [← hsum] using hf
  · rw [hJ, mul_comm e]
    exact Ideal.mul_mem_mul h he

/-- From the scalar isogenies of a CM group, construct the actual finite flat
closed kernel of a prime ideal over the base. -/
theorem exists_primeKernel [IsDedekindDomain O] [IsSeparated A.hom] (P : HeightOneSpectrum O)
    (isog : ∀ a : O, a ≠ 0 → IsIsogeny (a • 𝟙 A)) :
    ∃ (B : CommAlgCat R) (k : specOver R B ⟶ A),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion k.left ∧ RepresentsIdealKernel P.asIdeal k := by
  obtain ⟨a, ha, hn, e, he, hmul⟩ := exists_prime_projector P
  have := isog a hn
  obtain ⟨C, j, h⟩ := New.Variety.exists_finite_kernel_ring (f := a • 𝟙 A) inferInstance
  exact exists_idealKernel_of_projector P.asIdeal ha he hmul h

variable [Mono j] (h : RepresentsIdealKernel I j)

private def torsionRep : ((torsionPresheaf (A := A) I) ⋙ forget _).RepresentableBy (specOver R C) where
  homEquiv {T} := Equiv.ofBijective
    (fun t ↦ (⟨t ≫ j, (h _).mp ⟨t, rfl⟩⟩ : torsionPoints (A := A) I T))
    ⟨fun _ _ e ↦ (cancel_mono j).mp (congrArg Subtype.val e), fun x ↦ by
      obtain ⟨t, ht⟩ := (h x.val).mpr x.property
      exact ⟨t, Subtype.ext ht⟩⟩
  homEquiv_comp f g := Subtype.ext (Category.assoc ..)

/-- Geometric readings of the kernel algebra are the actual ideal-torsion
points, by its defining immersion. -/
def idealKernelPointEquiv (K : Type) [CommRing K] [Algebra R K] :
    (C →ₐ[R] K) ≃ Submodule.torsionBySet O (specOver R K ⟶ A) I :=
  (Equiv.ofBijective _ specOver.map_bijective).trans (torsionRep I h).homEquiv

@[instance_reducible] private def kernelGroup : AddGrpObj (specOver R C) :=
  AddGrpObj.ofRepresentableBy _ (torsionPresheaf I) (torsionRep I h)

private def kernelPointAddEquiv (T : Over (Spec (CommRingCat.of R))) :
    letI := kernelGroup I h
    (T ⟶ specOver R C) ≃+ torsionPoints (A := A) I T := by
  letI := kernelGroup I h
  exact
    { (torsionRep I h).homEquiv with
      map_add' := ((yonedaAddGrpObjIsoOfRepresentableBy _ (torsionPresheaf I)
        (torsionRep I h)).hom.app (op T)).hom.map_add }

/-- The ideal kernel inherits the ambient commutative group law. -/
@[instance_reducible] def idealKernelAddObj : AddObj (specOver R C) := by
  letI := kernelGroup I h
  have comm : IsCommAddMonObj (specOver R C) := (isCommAddMonObj_iff_isAddCommutative _).mpr fun T ↦
    ⟨⟨fun x y ↦ (kernelPointAddEquiv I h T).injective (by simp [add_comm])⟩⟩
  exact { add_comm := comm.add_comm }

/-- On the kernel, the residue class of each scalar acts by the restriction
of its action on the ambient group, functorially on every test scheme. -/
theorem idealKernel_residueAction :
    letI := idealKernelAddObj I h
    ∃ _ : ModuleObj (O ⧸ I) (specOver R C),
      IsAdditive j ∧ ∀ (T : Over (Spec (CommRingCat.of R))) (a : O) (x : T ⟶ specOver R C),
        ((Ideal.Quotient.mk I a) • x) ≫ j = a • (x ≫ j) := by
  let := idealKernelAddObj I h
  let e := kernelPointAddEquiv I h
  let quotientModule (T : Over (Spec (CommRingCat.of R))) :
      Module (O ⧸ I) (torsionPoints (A := A) I T) :=
    (Submodule.torsionBySet_isTorsionBySet (R := O) (M := (T ⟶ A)) (s := (I : Set O))).module
  let pointModule (T : Over (Spec (CommRingCat.of R))) :
      Module (O ⧸ I) (T ⟶ specOver R C) := (e T).module _
  have read (T : Over (Spec (CommRingCat.of R))) (a : O) (x : T ⟶ specOver R C) :
      ((Ideal.Quotient.mk I a) • x) ≫ j = a • (x ≫ j) :=
    congrArg Subtype.val (((e T).linearEquiv (O ⧸ I)).map_smul (Ideal.Quotient.mk I a) x)
  refine ⟨{ comp_smul := fun {U T} f a x ↦ ?_ }, ?_, read⟩
  · obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective a
    apply (cancel_mono j).mp
    rw [Category.assoc, read, read, ModuleObj.comp_smul, Category.assoc]
  · exact isAdditive_of_universal (congrArg Subtype.val ((e _).map_add _ _))

end New.Raynaud
