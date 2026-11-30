import Lib.GroupScheme.Raynaud.PrimeKernel
import Mathlib.AlgebraicGeometry.Pullbacks
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-! # Finite flat kernels at arbitrary ideal levels and their base changes -/

noncomputable section
open CategoryTheory AlgebraicGeometry CommRingCat NumberField New.Variety
open scoped nonZeroDivisors TensorProduct

namespace New.Raynaud

variable {O R : Type} [CommRing O] [CommRing R] {A : Over (Spec (.of R))} [AddObj A] [ModuleObj O A]

/-- A Bézout projector isolating a nonzero ideal, with its full multiplicities,
inside a principal multiple. -/
theorem exists_ideal_projector [IsDedekindDomain O] (I : Ideal O) (hI : I ≠ ⊥) :
    ∃ α ∈ I, α ≠ 0 ∧ ∃ e : O, 1 - e ∈ I ∧ ∀ a ∈ I, α ∣ e * a := by
  let J : (Ideal O)⁰ := ⟨I, mem_nonZeroDivisors_of_ne_zero hI⟩
  obtain ⟨D, hD, cop⟩ := ClassGroup.exists_mk0_eq_and_isCoprime (ClassGroup.mk0 J)⁻¹ hI
  obtain ⟨α, nz, hα⟩ := ClassGroup.mk0_eq_mk0_inv_iff.mp hD
  change (D : Ideal O) * I = Ideal.span {α} at hα
  have mem : α ∈ (D : Ideal O) * I := hα ▸ Ideal.mem_span_singleton_self α
  have one : (1 : O) ∈ (D : Ideal O) ⊔ I := by rw [Ideal.isCoprime_iff_sup_eq.mp cop]; trivial
  obtain ⟨e, he, b, hb, sum⟩ := Submodule.mem_sup.mp one
  refine ⟨α, Ideal.mul_le_right mem, nz, e, ?_, fun a ha ↦ Ideal.mem_span_singleton.mp ?_⟩
  · simpa [← sum] using hb
  · exact hα ▸ Ideal.mul_mem_mul he ha

/-- The scalar isogenies yield one finite flat closed subgroup representing
the annihilator of the entire ideal on every test scheme. -/
theorem exists_idealKernel [IsDedekindDomain O] [IsSeparated A.hom] (I : Ideal O) (hI : I ≠ ⊥)
    (isog : ∀ a : O, a ≠ 0 → IsIsogeny (a • 𝟙 A)) :
    ∃ (B : CommAlgCat R) (j : specOver R B ⟶ A),
      Module.Finite R B ∧ Module.Flat R B ∧ IsClosedImmersion j.left ∧ RepresentsIdealKernel I j := by
  obtain ⟨α, hα, nz, e, he, mul⟩ := exists_ideal_projector I hI
  have := isog α nz
  obtain ⟨C, j, ker⟩ := exists_finite_kernel_ring (f := α • 𝟙 A) inferInstance
  exact exists_idealKernel_of_projector I hα he mul ker

/-- The ideal kernel at a principal level supplies the same integral algebra and
inclusion in the finite scalar-kernel interface. -/
theorem RepresentsIdealKernel.finiteKernelRing_of_span {a : O} {B : CommAlgCat R}
    [Module.Finite R B] [Module.Flat R B] {j : specOver R B ⟶ A} [IsClosedImmersion j.left]
    (h : RepresentsIdealKernel (Ideal.span {a}) j) : IsFiniteKernelRing (a • 𝟙 A) B j := by
  have iff {T : Over (Spec (.of R))} (x : T ⟶ A) : (∃ u, u ≫ j = x) ↔ x ≫ (a • 𝟙 A) = 0 := by
    rw [h, ← Ideal.submodule_span_eq, Submodule.torsionBySet_span_singleton_eq, ModuleObj.comp_smul, Category.comp_id]
    rfl
  exact { finite := inferInstance, flat := inferInstanceAs (Module.Flat R B), isClosedImmersion := inferInstance,
          comp_eq_zero := (iff j).mp ⟨𝟙 _, Category.id_comp j⟩, exists_comp_eq := fun {_} x hx ↦ (iff x).mpr hx }

/-- The tensor product of the given kernel algebra represents the same ideal
on the base-changed group, with the prescribed map to the original kernel. -/
theorem RepresentsIdealKernel.baseChange {I : Ideal O} {B : CommAlgCat R} {j : specOver R B ⟶ A}
    (rep : RepresentsIdealKernel I j) {S : Type} [CommRing S] [Algebra R S]
    {D : Over (Spec (.of S))} [AddObj D] [ModuleObj O D]
    {p : (Over.map (specMap (algebraMap R S))).obj D ⟶ A} (hp : IsGroupBaseChange (R := O) _ p) :
    ∃ i : specOver S (S ⊗[R] B) ⟶ D, RepresentsIdealKernel (C := .of S (S ⊗[R] B)) I i ∧
      IsPullback i.left (specMap (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).toRingHom) p.left j.left := by
  let b := specMap (algebraMap R S)
  let T := specOver S (S ⊗[R] B)
  let t := specMap (Algebra.TensorProduct.includeRight : B →ₐ[R] S ⊗[R] B).toRingHom
  have box : IsPullback T.hom t b (specOver R B).hom :=
    isPullback_SpecMap_of_isPushout _ _ _ _ (isPushout_tensorProduct R S B)
  let v : (Over.map b).obj T ⟶ specOver R B := Over.homMk t box.w.symm
  let i := hp.pointEquiv.symm (v ≫ j)
  have hi : hp.pointEquiv i = v ≫ j := hp.pointEquiv.apply_symm_apply _
  have square : i.left ≫ p.left = t ≫ j.left := congrArg CommaMorphism.left hi
  have outer : IsPullback (i.left ≫ D.hom) t b (j.left ≫ A.hom) := by
    rw [Over.w, Over.w]
    exact box
  have cart := outer.of_right square hp.isPullback.flip
  refine ⟨i, ?_, cart⟩
  intro X y
  have tors : hp.pointEquiv y ∈ Submodule.torsionBySet O _ I ↔ y ∈ Submodule.torsionBySet O _ I := by
    simp only [Submodule.mem_torsionBySet_iff]
    constructor
    · intro h a
      apply hp.pointEquiv.injective
      rw [map_smul, map_zero, h a]
    · intro h a
      rw [← map_smul, h a, map_zero]
  rw [← tors, ← rep]
  constructor
  · rintro ⟨z, rfl⟩
    exact ⟨(Over.map b).map z ≫ v, Over.OverMorphism.ext (by
      change (z.left ≫ t) ≫ j.left = (z.left ≫ i.left) ≫ p.left
      rw [Category.assoc, Category.assoc, square])⟩
  · rintro ⟨z, hz⟩
    have comm : y.left ≫ p.left = z.left ≫ j.left := (congrArg CommaMorphism.left hz).symm
    let l := cart.lift y.left z.left comm
    have h : l ≫ i.left = y.left := cart.lift_fst ..
    exact ⟨Over.homMk l (by rw [← i.w, ← Category.assoc, h, y.w]), Over.OverMorphism.ext h⟩

/-- Over an integral base every fibre of the finite flat ideal kernel has
the rank computed by the geometric points of any characteristic-zero fibre.
This counts scheme-theoretic length in positive characteristic. -/
theorem RepresentsIdealKernel.rankAtStalk_eq_card [IsDomain R] {I : Ideal O}
    {B : CommAlgCat R} [Module.Finite R B] [Module.Flat R B] {j : specOver R B ⟶ A} [Mono j]
    (rep : RepresentsIdealKernel I j) (F : Type) [Field F] [IsAlgClosed F] [CharZero F] [Algebra R F]
    (v : PrimeSpectrum R) :
    Module.rankAtStalk (R := R) B v = Nat.card (Submodule.torsionBySet O (specOver R F ⟶ A) I) := by
  classical
  let D := F ⊗[R] B
  have degree : Module.finrank F D = Nat.card (B →ₐ[R] F) := by
    let ev := LinearMap.pi (fun t : D →ₐ[F] F ↦ t.toLinearMap)
    have inj : Function.Injective ev := LinearMap.ker_eq_bot.mp (LinearMap.ker_eq_bot'.mpr fun x hx ↦ by
      by_contra hn
      have coset {T : Over (Spec (.of R))} (u v w : T ⟶ specOver R B) :
          ∃ t, t ≫ j = u ≫ j - v ≫ j + w ≫ j := by
        apply (rep _).mpr
        exact (Submodule.torsionBySet O _ I).add_mem ((Submodule.torsionBySet O _ I).sub_mem
          ((rep _).mp ⟨u, rfl⟩) ((rep _).mp ⟨v, rfl⟩)) ((rep _).mp ⟨w, rfl⟩)
      obtain ⟨t, ht⟩ := New.Variety.cartier_geometric_fibre F (inferInstance : Mono j) coset hn
      exact ht (congrFun hx t))
    let := Fintype.ofFinite (D →ₐ[F] F)
    rw [Nat.card_congr (AlgHom.liftEquiv R F B F), Nat.card_eq_fintype_card]
    exact le_antisymm (by simpa using LinearMap.finrank_le_finrank_of_injective inj)
      (by simpa only [Nat.card_eq_fintype_card] using card_algHom_le_finrank F D F)
  let w := (⊥ : PrimeSpectrum F).comap (algebraMap R F)
  calc
    Module.rankAtStalk (R := R) B v = Module.rankAtStalk (R := R) B w :=
      (Module.rankAtStalk_eq_of_le_of_finite_of_flat B (bot_le : ⊥ ≤ v)).symm.trans
        (Module.rankAtStalk_eq_of_le_of_finite_of_flat B (bot_le : ⊥ ≤ w))
    _ = Module.rankAtStalk (R := F) D ⊥ := (Module.rankAtStalk_baseChange (M := B) ⊥).symm
    _ = Module.finrank F D := by rw [Module.rankAtStalk_eq_finrank_of_free]; rfl
    _ = _ := degree.trans (Nat.card_congr (idealKernelPointEquiv I rep F))

/-- The special-fibre kernel algebra at any field-valued point has
dimension equal to the given constant stalk rank. -/
theorem RepresentsIdealKernel.fibre_of_constantRank {I : Ideal O} {B : CommAlgCat R}
    [Module.Finite R B] [Module.Flat R B] {j : specOver R B ⟶ A} (rep : RepresentsIdealKernel I j)
    (closed : IsClosedImmersion j.left) {d : ℕ} (rank : ∀ v : PrimeSpectrum R, Module.rankAtStalk (R := R) B v = d)
    {k : Type} [Field k] {b : Spec (.of k) ⟶ Spec (.of R)}
    {H : Over (Spec (.of k))} [AddObj H] [ModuleObj O H] {π : (Over.map b).obj H ⟶ A}
    (hp : IsGroupBaseChange (R := O) b π) :
    ∃ (C : CommAlgCat k) (i : specOver k C ⟶ H), IsClosedImmersion i.left ∧ RepresentsIdealKernel I i ∧
      Module.Finite k C ∧ Module.finrank k C = d := by
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  let := φ.hom.toAlgebra
  let C := k ⊗[R] B
  obtain ⟨i, hi, pb⟩ := rep.baseChange hp
  have eqn := (Module.rankAtStalk_baseChange (R := R) (M := B) (⊥ : PrimeSpectrum k)).trans (rank _)
  rw [Module.rankAtStalk_eq_finrank_of_free] at eqn
  exact ⟨.of k C, i, MorphismProperty.of_isPullback pb.flip closed, hi, inferInstanceAs (Module.Finite k C), eqn⟩

open CartesianMonoidalCategory in
open scoped MonoidalCategory in
/-- An injective list of rational ideal-torsion points of length at least
the kernel rank exhausts the ideal kernel over every extension field. -/
theorem RepresentsIdealKernel.exhausts_geometricPoints
    {k : Type} [Field k] {A : Over (Spec (.of k))} [AddObj A] [ModuleObj O A]
    {I : Ideal O} {B : CommAlgCat k} [Module.Finite k B] {j : specOver k B ⟶ A} [Mono j]
    (rep : RepresentsIdealKernel I j) {D : Type} [Finite D] (z : D → (𝟙_ (Over (Spec (.of k))) ⟶ A))
    (inj : Function.Injective z) (mem : ∀ d, z d ∈ Submodule.torsionBySet O _ I)
    (size : Module.finrank k B ≤ Nat.card D) (L : Type) [Field L] (b : Spec (.of L) ⟶ Spec (.of k))
    (x : Over.mk b ⟶ A) (hx : x ∈ Submodule.torsionBySet O _ I) : ∃ d, x = toUnit _ ≫ z d := by
  classical
  obtain ⟨φ, rfl⟩ := Spec.map_surjective b
  let := φ.hom.toAlgebra
  let T := specOver k L
  let V := Submodule.torsionBySet O (T ⟶ A) I
  let M := L ⊗[k] B
  let e : V ≃ (M →ₐ[L] L) := (idealKernelPointEquiv I rep L).symm.trans (AlgHom.liftEquiv k L B L)
  have : Finite V := Finite.of_equiv _ e.symm
  let := Fintype.ofFinite V
  let := Fintype.ofFinite D
  have bound : Nat.card V ≤ Module.finrank k B := calc
    Nat.card V = Nat.card (M →ₐ[L] L) := Nat.card_congr e
    _ ≤ Module.finrank L M := card_algHom_le_finrank L M L
    _ = Module.finrank k B := Module.finrank_baseChange ..
  have : Flat (Spec.map φ) := Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr (inferInstanceAs (Module.Flat k L)))
  have : Surjective (Spec.map φ) := ⟨fun _ ↦ ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ _⟩⟩
  have : Epi (toUnit T).left := Flat.epi_of_flat_of_surjective (Spec.map φ)
  have : Epi (toUnit T) := Over.epi_of_epi_left _
  let f (d : D) : V := ⟨toUnit T ≫ z d, (Submodule.mem_torsionBySet_iff _ _).mpr fun a ↦ by
    rw [← ModuleObj.comp_smul, (Submodule.mem_torsionBySet_iff _ _).mp (mem d) a, AddMonObj.comp_zero]⟩
  have hf : Function.Injective f := fun _ _ eq ↦ inj ((cancel_epi (toUnit T)).mp (congrArg Subtype.val eq))
  have eqCard : Fintype.card D = Fintype.card V := le_antisymm (Fintype.card_le_of_injective _ hf)
    (by simpa only [Nat.card_eq_fintype_card] using bound.trans size)
  obtain ⟨d, hd⟩ := ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, eqCard⟩).2 ⟨x,hx⟩
  exact ⟨d, (congrArg Subtype.val hd).symm⟩

/-- Evaluation at sections with distinct reductions identifies a finite free kernel
algebra with the product of as many copies of its local base as its rank. -/
theorem exists_algEquiv_pi_of_residue_separates {R B ι : Type} [CommRing R] [IsLocalRing R]
    [CommRing B] [Algebra R B] [Module.Finite R B] [Module.Free R B] [Fintype ι]
    (ev : ι → B →ₐ[R] R) (sep : Function.Injective fun i ↦ (IsLocalRing.residue R).comp (ev i).toRingHom)
    (rank : Module.finrank R B = Fintype.card ι) :
    ∃ e : B ≃ₐ[R] (ι → R), ∀ i b, e b i = ev i b := by
  classical
  have separate (i j : ι) (hne : i ≠ j) : ∃ b : B, ev i b = 1 ∧ ev j b = 0 := by
    have hd : ∃ b : B, IsLocalRing.residue R (ev i b) ≠ IsLocalRing.residue R (ev j b) := by
      by_contra! eq
      exact hne (sep (RingHom.ext eq))
    obtain ⟨b, hd⟩ := hd
    have h := (IsLocalRing.residue_ne_zero_iff_isUnit (ev i b - ev j b)).mp (by rwa [map_sub, sub_ne_zero])
    obtain ⟨v, hv⟩ := h
    refine ⟨algebraMap R B (↑(v⁻¹) : R) * (b - algebraMap R B (ev j b)), ?_, ?_⟩
    · simp only [map_mul, map_sub, AlgHom.commutes, Algebra.algebraMap_self_apply]
      rw [← hv, Units.inv_mul]
    · simp
  have delta (i : ι) : ∃ b : B, ev i b = 1 ∧ ∀ j, j ≠ i → ev j b = 0 := by
    choose a ha hb using separate i
    let t (j : ι) := if h : i = j then (1 : B) else a j h
    refine ⟨∏ j, t j, ?_, ?_⟩
    · rw [map_prod]
      apply Finset.prod_eq_one
      intro j _
      by_cases h : i = j
      · simp [t, h]
      · simp [t, h, ha]
    · intro j hj
      rw [map_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ j) (by simpa [t, Ne.symm hj] using hb j (Ne.symm hj))
  choose d hd he using delta
  let f : B →ₐ[R] (ι → R) := AlgHom.pi ev
  have surj : Function.Surjective f := by
    intro v
    refine ⟨∑ i, algebraMap R B (v i) * d i, funext fun j ↦ ?_⟩
    change ev j (∑ i, algebraMap R B (v i) * d i) = v j
    simp only [map_sum, map_mul, AlgHom.commutes]
    rw [Finset.sum_eq_single j]
    · simp [hd]
    · intro i _ hij
      simp [he i j hij.symm]
    · simp
  have bij := OrzechProperty.bijective_of_surjective_of_finrank_le f.toLinearMap surj (by simp [rank])
  exact ⟨AlgEquiv.ofBijective f bij, fun _ _ ↦ rfl⟩

open scoped MonoidalCategory in
/-- For a represented finite ideal kernel, a separating family of integral torsion
sections of full rank supplies *the* product coordinates evaluating at these sections. -/
theorem RepresentsIdealKernel.splitBySections [IsLocalRing R] {I : Ideal O}
    {B : CommAlgCat R} [Module.Finite R B] [Module.Free R B]
    {j : specOver R B ⟶ A} (h : RepresentsIdealKernel I j)
    {ι : Type} [Fintype ι] (u : ι → Submodule.torsionBySet O (𝟙_ (Over (Spec (.of R))) ⟶ A) I)
    (sep : Function.Injective fun x ↦ specMap (IsLocalRing.residue R) ≫ (u x).val.left)
    (rank : Module.finrank R B = Fintype.card ι) :
    ∃ e : B ≃ₐ[R] (ι → R), ∀ x,
      specMap ((Pi.evalAlgHom R (fun _ : ι ↦ R) x).comp e.toAlgHom).toRingHom ≫ j.left = (u x).val.left := by
  let base : specOver R R ≅ 𝟙_ (Over (Spec (.of R))) := Over.isoMk (Iso.refl _) (by simp [specOver])
  have mem (x : ι) : base.hom ≫ (u x).val ∈ Submodule.torsionBySet O _ I := by
    apply (Submodule.mem_torsionBySet_iff _ _).mpr
    intro a
    rw [← ModuleObj.comp_smul, (Submodule.mem_torsionBySet_iff _ _).mp (u x).property a, AddMonObj.comp_zero]
  choose t ht using fun x ↦ (h _).mpr (mem x)
  choose ev he using fun x ↦ specOver.map_bijective.surjective (t x)
  have read (x : ι) : specMap (ev x).toRingHom ≫ j.left = (u x).val.left := by
    have hx := congrArg CommaMorphism.left ((congrArg (· ≫ j) (he x)).trans (ht x))
    change specMap (ev x).toRingHom ≫ j.left = 𝟙 _ ≫ (u x).val.left at hx
    simpa only [Category.id_comp] using hx
  have distinct : Function.Injective fun x ↦ (IsLocalRing.residue R).comp (ev x).toRingHom := by
    intro x y eq
    apply sep
    change specMap (IsLocalRing.residue R) ≫ (u x).val.left = specMap (IsLocalRing.residue R) ≫ (u y).val.left
    rw [← read x, ← read y, ← Category.assoc, ← Category.assoc]
    apply congrArg (· ≫ j.left)
    rw [← Spec.map_comp, ← Spec.map_comp]
    exact congrArg (fun g : B →+* IsLocalRing.ResidueField R ↦ specMap g) eq
  obtain ⟨e, ee⟩ := exists_algEquiv_pi_of_residue_separates ev distinct rank
  refine ⟨e,fun x ↦ ?_⟩
  have atX : (Pi.evalAlgHom R (fun _ : ι ↦ R) x).comp e.toAlgHom = ev x := AlgHom.ext fun b ↦ ee x b
  rw [atX, read]

end New.Raynaud
