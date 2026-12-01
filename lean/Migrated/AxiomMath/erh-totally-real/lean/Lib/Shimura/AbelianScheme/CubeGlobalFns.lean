import Lib.Shimura.AbelianScheme.CubeSmallExt

/-!
# Global functions on abelian schemes (`GlobalFns`)

Proves `New.CubePerf.globalFns : GlobalFns`, namely that for any abelian scheme `A` over an
arbitrary base scheme `S : Scheme.{0}`, the pullback map on global sections
`A.hom.appTop.hom : Γ(S, ⊤) →+* Γ(A.left, ⊤)` is bijective.

## Proof structure

1. **Flat fibre-injectivity** (`injective_baseChange`): for a Noetherian ring `R₀`, a morphism
   `φ : C₀ →ₗ[R₀] C₁` between flat `R₀`-modules, and an `R₀`-algebra `R`, if `φ ⊗ k` is
   injective for every field `k` over `R`, then `φ ⊗ R` is injective.
2. **Noetherian model of smooth algebras** (`exists_noetherian_model_of_smooth`): given smooth
   `R`-algebras `B`, `C` with maps `f, g : B →ₐ[R] C` and `r : B →ₐ[R] R`, there is a Noetherian
   subalgebra `R₀ → R` and flat models `B₀, C₀` over `R₀` recovering `(B, C, f, g, r)` by base
   change.
3. **Zariski/fpqc descent on global sections** (`isIso_app`): combining (1)–(2) with
   `IsAbelianScheme.bijective_appTop_over_field` (via `GeometricallyIntegral`), `p.app U` is an
   isomorphism for every smooth, proper, geometrically integral morphism `p : X ⟶ S` and every
   open `U : S.Opens`.

## Next consumer

Supplies the `hG : GlobalFns` argument to `CubeFromPerf.theoremOfTheCube_of_perfAll`.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct Opposite

namespace New.CubePerf

namespace GlobalFnsProof

/-! ## Flat fibre-injectivity -/

section FlatFibreInjective

private lemma one_tmul_ne_zero_of_domain {A P k : Type} [CommRing A] [IsDomain A] [AddCommGroup P]
    [Module A P] [Field k] [Algebra A k] (hinj : Function.Injective (algebraMap A k)) (y : P)
    (hy : ∀ a : A, a • y = 0 → a = 0) : (1 : k) ⊗ₜ[A] y ≠ 0 := by
  intro h1
  let : Algebra (FractionRing A) k := (IsFractionRing.lift hinj).toAlgebra
  have : IsScalarTower A (FractionRing A) k :=
    IsScalarTower.of_algebraMap_eq fun a ↦ (IsFractionRing.lift_algebraMap hinj a).symm
  have : Module.Flat A (FractionRing A) := IsLocalization.flat _ (nonZeroDivisors A)
  have : Module.Free (FractionRing A) k := Module.Free.of_divisionRing _ _
  have : Module.Flat (FractionRing A) k := Module.Flat.of_free
  have : Module.Flat A k := Module.Flat.trans _ (FractionRing A) _
  have hi : Function.Injective (LinearMap.toSpanSingleton A P y) := by
    set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
    rw [injective_iff_map_eq_zero]
    exact hy
  have h2 : (1 : k) ⊗ₜ[A] (1 : A) = 0 := by
    apply Module.Flat.lTensor_preserves_injective_linearMap (M := k) _ hi
    rw [LinearMap.lTensor_tmul, LinearMap.toSpanSingleton_apply, one_smul, map_zero, h1]
  have h3 := congrArg (TensorProduct.rid A k) h2
  rw [TensorProduct.rid_tmul, one_smul, map_zero] at h3
  exact one_ne_zero h3

private lemma one_tmul_ne_zero {R₀ P k : Type} [CommRing R₀] [AddCommGroup P] [Module R₀ P]
    [Field k] [Algebra R₀ k] (p : Ideal R₀) (hk : ∀ a, algebraMap R₀ k a = 0 ↔ a ∈ p)
    (hP : Module.IsTorsionBySet R₀ P p) (y : P) (hy : ∀ a : R₀, a • y = 0 → a ∈ p) :
    (1 : k) ⊗ₜ[R₀] y ≠ 0 := by
  intro h
  have hker : p = RingHom.ker (algebraMap R₀ k) := by
    ext a; simp [RingHom.mem_ker, hk]
  have : p.IsPrime := hker ▸ RingHom.ker_isPrime _
  let : Module (R₀ ⧸ p) P := hP.module
  have : IsScalarTower R₀ (R₀ ⧸ p) P := hP.isScalarTower
  let : Algebra (R₀ ⧸ p) k :=
    (Ideal.Quotient.lift p (algebraMap R₀ k) fun a ha ↦ (hk a).2 ha).toAlgebra
  have : IsScalarTower R₀ (R₀ ⧸ p) k := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have hinj : Function.Injective (algebraMap (R₀ ⧸ p) k) := by
    set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
    rw [injective_iff_map_eq_zero]
    intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 ((hk a).1 ha)
  refine one_tmul_ne_zero_of_domain (A := R₀ ⧸ p) hinj y ?_ ?_
  · intro a ha
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (hy a ha)
  · have := congrArg (TensorProduct.mapOfCompatibleSMul (R₀ ⧸ p) R₀ R₀ k P) h
    rwa [TensorProduct.mapOfCompatibleSMul_tmul, map_zero] at this

private lemma one_tmul_eq_zero {R₀ M C₀ C₁ k : Type} [CommRing R₀] [AddCommGroup M] [Module R₀ M]
    [AddCommGroup C₀] [Module R₀ C₀] [AddCommGroup C₁] [Module R₀ C₁]
    [Field k] [Algebra R₀ k] (φ : C₀ →ₗ[R₀] C₁) (hφ : Function.Injective (φ.baseChange k))
    (y : M ⊗[R₀] C₀) (hy : φ.lTensor M y = 0) : (1 : k) ⊗ₜ[R₀] y = 0 := by
  obtain ⟨g, hg⟩ := (φ.baseChange k).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 hφ)
  have key : ∀ z : M ⊗[R₀] C₀,
      TensorProduct.leftComm R₀ M k C₀ ((g.restrictScalars R₀).lTensor M
        ((TensorProduct.mk R₀ k C₁ 1).lTensor M (φ.lTensor M z))) = (1 : k) ⊗ₜ[R₀] z := by
    intro z
    induction z using TensorProduct.inductionOn with
    | tmul m c =>
      have := LinearMap.congr_fun hg ((1 : k) ⊗ₜ[R₀] c)
      simp only [LinearMap.comp_apply, LinearMap.baseChange_tmul, LinearMap.id_apply] at this
      simp [this]
    | add a b ha hb => simp only [map_add (f := _), ha, hb, tmul_add]
  rw [← key, hy]
  simp

private lemma exists_of_torsion {R₀ N C : Type} [CommRing R₀] [AddCommGroup N] [Module R₀ N]
    [AddCommGroup C] [Module R₀ C] [Module.Flat R₀ C] (p : Ideal R₀) (hp : p.FG)
    (x : N ⊗[R₀] C) (hx : ∀ a ∈ p, a • x = 0) :
    ∃ y, (Submodule.torsionBySet R₀ N p).subtype.rTensor C y = x := by
  classical
  obtain ⟨s, rfl⟩ := hp
  let g : N →ₗ[R₀] (s → N) := LinearMap.pi fun a ↦ (a : R₀) • LinearMap.id
  have hex : Function.Exact (Submodule.torsionBySet R₀ N (Ideal.span (s : Set R₀))).subtype g := by
    rw [LinearMap.exact_iff, Submodule.range_subtype, ← Submodule.torsionBySet_eq_torsionBySet_span]
    ext n
    simp [g, funext_iff, LinearMap.mem_ker]
  have h := Module.Flat.rTensor_exact C hex x
  refine h.1 ?_
  apply (TensorProduct.piLeft R₀ C (fun _ : s ↦ N)).injective
  have key : ∀ z : N ⊗[R₀] C, ∀ a : s,
      TensorProduct.piLeft R₀ C (fun _ : s ↦ N) (g.rTensor C z) a = (a : R₀) • z := by
    intro z a
    induction z using TensorProduct.inductionOn with
    | tmul n c => simp [g, smul_tmul']
    | add u v hu hv => simp only [map_add (f := _), Pi.add_apply, hu, hv, smul_add]
  funext a
  rw [key, hx _ (Ideal.subset_span a.2)]
  simp

private lemma injective_baseChange (R₀ R C₀ C₁ : Type) [CommRing R₀] [IsNoetherianRing R₀]
    [CommRing R] [Algebra R₀ R] [AddCommGroup C₀] [Module R₀ C₀] [AddCommGroup C₁] [Module R₀ C₁]
    [Module.Flat R₀ C₀] [Module.Flat R₀ C₁] (φ : C₀ →ₗ[R₀] C₁)
    (H : ∀ (k : Type) [Field k] [Algebra R k] [Algebra R₀ k] [IsScalarTower R₀ R k],
      Function.Injective (φ.baseChange k)) :
    Function.Injective (φ.baseChange R) := by
  change Function.Injective (φ.lTensor R)
  rw [← LinearMap.ker_eq_bot]
  by_contra hne
  have : Nontrivial (LinearMap.ker (φ.lTensor R)) := Submodule.nontrivial_iff_ne_bot.2 hne
  obtain ⟨p, hp⟩ := associatedPrimes.nonempty R₀ (LinearMap.ker (φ.lTensor R))
  rw [AssociatedPrimes.mem_iff, isAssociatedPrime_iff] at hp
  obtain ⟨hp, ⟨x, hx0⟩, hx⟩ := hp
  have hann : ∀ a : R₀, a • x = 0 ↔ a ∈ p := by
    intro a
    rw [hx]
    simp [Submodule.mem_colon_singleton]
  let M := Submodule.torsionBySet R₀ R p
  obtain ⟨y, rfl⟩ : ∃ y, M.subtype.rTensor C₀ y = x :=
    exists_of_torsion p (IsNoetherian.noetherian p) x fun a ha ↦ (hann a).2 ha
  have hy0 : φ.lTensor M y = 0 := by
    apply Module.Flat.rTensor_preserves_injective_linearMap (M := C₁) M.subtype M.injective_subtype
    rw [map_zero, ← LinearMap.comp_apply, LinearMap.rTensor_comp_lTensor,
      ← LinearMap.lTensor_comp_rTensor]
    exact hx0
  have hkill : ∀ a : R₀, (∀ m : M, a • m = 0) → ∀ z : M ⊗[R₀] C₀, a • z = 0 := by
    intro a ha z
    induction z using TensorProduct.inductionOn with
    | tmul m c => rw [smul_tmul', ha, zero_tmul]
    | add u v hu hv => rw [smul_add, hu, hv, add_zero]
  have hy : ∀ a : R₀, a • y = 0 → a ∈ p := by
    intro a ha
    rw [← hann, ← map_smul, ha, map_zero]
  have hcm : (p.map (algebraMap R₀ R)).comap (algebraMap R₀ R) = p := by
    refine le_antisymm ?_ Ideal.le_comap_map
    intro a ha
    refine hy a (hkill a (fun m ↦ ?_) y)
    have hle : p.map (algebraMap R₀ R) ≤ LinearMap.ker (LinearMap.toSpanSingleton R R m) := by
      rw [Ideal.map_le_iff_le_comap]
      intro b hb
      have := (Submodule.mem_torsionBySet_iff _ _).1 m.2 ⟨b, hb⟩
      simpa [Algebra.smul_def] using this
    have := hle ha
    apply Subtype.ext
    simpa [Algebra.smul_def] using this
  obtain ⟨q, hq, hqp⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime p).1 hcm
  refine one_tmul_ne_zero (k := q.ResidueField) p ?_ ?_ y hy
    (one_tmul_eq_zero φ (H q.ResidueField) y hy0)
  · intro a
    rw [IsScalarTower.algebraMap_apply R₀ R q.ResidueField, Ideal.algebraMap_residueField_eq_zero,
      ← hqp]
    rfl
  · intro z a
    refine hkill a (fun m ↦ Subtype.ext ?_) z
    exact (Submodule.mem_torsionBySet_iff _ _).1 m.2 a

private lemma flat_prod {R A B : Type} [CommRing R] [AddCommGroup A] [Module R A]
    [AddCommGroup B] [Module R B] [Module.Flat R A] [Module.Flat R B] :
    Module.Flat R (A × B) := by
  rw [Module.Flat.iff_rTensor_injective']
  intro I
  have h1 := Module.Flat.rTensor_preserves_injective_linearMap (M := A) I.subtype I.subtype_injective
  have h2 := Module.Flat.rTensor_preserves_injective_linearMap (M := B) I.subtype I.subtype_injective
  have e : ∀ x, TensorProduct.prodRight R R R A B (I.subtype.rTensor (A × B) x) =
      Prod.map (I.subtype.rTensor A) (I.subtype.rTensor B)
        (TensorProduct.prodRight R R I A B x) := by
    intro x
    induction x using TensorProduct.inductionOn with
    | tmul m y => simp
    | add x y hx hy =>
      simp only [map_add (f := _), hx, hy]
      ext <;> simp
  intro x y hxy
  have h3 := congrArg (TensorProduct.prodRight R R R A B) hxy
  rw [e, e] at h3
  exact (TensorProduct.prodRight R R I A B).injective
    (Prod.ext (h1 (congrArg Prod.fst h3)) (h2 (congrArg Prod.snd h3)))

end FlatFibreInjective

/-! ## Noetherian models of smooth algebras -/

section SmoothDescent

private lemma exists_common_model (R B C : Type) [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Algebra.Smooth R B] [Algebra.Smooth R C] :
    ∃ (A B₁ C₁ : Type) (_ : CommRing A) (_ : Algebra A R) (_ : CommRing B₁) (_ : CommRing C₁)
      (_ : Algebra A B₁) (_ : Algebra A C₁), IsNoetherianRing A ∧ Algebra.Smooth A B₁ ∧
      Algebra.Smooth A C₁ ∧ Nonempty (R ⊗[A] B₁ ≃ₐ[R] B) ∧ Nonempty (R ⊗[A] C₁ ≃ₐ[R] C) := by
  obtain ⟨A₁, B₁, _, _, hA₁, _, ⟨eB⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ R B
  obtain ⟨A₂, C₁, _, _, hA₂, _, ⟨eC⟩⟩ := Algebra.Smooth.exists_subalgebra_fg ℤ R C
  let A : Subalgebra ℤ R := A₁ ⊔ A₂
  let : Algebra A₁ A := (Subalgebra.inclusion (le_sup_left : A₁ ≤ A)).toRingHom.toAlgebra
  let : Algebra A₂ A := (Subalgebra.inclusion (le_sup_right : A₂ ≤ A)).toRingHom.toAlgebra
  have : IsScalarTower A₁ A R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower A₂ A R := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.FiniteType ℤ A := (Subalgebra.fg_iff_finiteType A).mp (hA₁.sup hA₂)
  exact ⟨A, A ⊗[A₁] B₁, A ⊗[A₂] C₁, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, Algebra.FiniteType.isNoetherianRing ℤ A, inferInstance,
    inferInstance, ⟨(Algebra.TensorProduct.cancelBaseChange A₁ A R R B₁).trans eB.symm⟩,
    ⟨(Algebra.TensorProduct.cancelBaseChange A₂ A R R C₁).trans eC.symm⟩⟩

variable {A R B₁ C₁ : Type} [CommRing A] [CommRing R] [CommRing B₁] [CommRing C₁] [Algebra A R]
  [Algebra A B₁] [Algebra A C₁]

private abbrev incl (C₁ : Type) [CommRing C₁] [Algebra A C₁] (S : Subalgebra A R) :
    S ⊗[A] C₁ →ₐ[A] R ⊗[A] C₁ :=
  Algebra.TensorProduct.map S.val (AlgHom.id A C₁)

private lemma range_incl_mono {S T : Subalgebra A R} (h : S ≤ T) :
    (incl C₁ S).range ≤ (incl C₁ T).range := by
  have e : incl C₁ S = (incl C₁ T).comp
      (Algebra.TensorProduct.map (Subalgebra.inclusion h) (AlgHom.id A C₁)) :=
    Algebra.TensorProduct.ext' fun _ _ ↦ rfl
  rw [e]
  exact AlgHom.range_comp_le_range _ _

private lemma exists_fg_mem_range_incl (x : R ⊗[A] C₁) :
    ∃ S : Subalgebra A R, S.FG ∧ x ∈ (incl C₁ S).range := by
  induction x using TensorProduct.inductionOn with
  | tmul r c =>
    exact ⟨Algebra.adjoin A {r}, ⟨{r}, by simp⟩,
      (AlgHom.mem_range _).mpr ⟨⟨r, Algebra.subset_adjoin rfl⟩ ⊗ₜ c, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨S, hS, hxS⟩ := hx
    obtain ⟨T, hT, hyT⟩ := hy
    exact ⟨S ⊔ T, hS.sup hT,
      add_mem (range_incl_mono le_sup_left hxS) (range_incl_mono le_sup_right hyT)⟩

private lemma exists_fg_subset_range_incl (t : Finset (R ⊗[A] C₁)) :
    ∃ S : Subalgebra A R, S.FG ∧ (t : Set (R ⊗[A] C₁)) ⊆ (incl C₁ S).range := by
  classical
  refine Finset.induction_on t ⟨⊥, Subalgebra.fg_bot, by simp⟩ ?_
  intro a t _ ih
  obtain ⟨S, hS, hSt⟩ := ih
  obtain ⟨T, hT, haT⟩ := exists_fg_mem_range_incl (C₁ := C₁) a
  refine ⟨S ⊔ T, hS.sup hT, ?_⟩
  rw [Finset.coe_insert, Set.insert_subset_iff]
  exact ⟨range_incl_mono le_sup_right haT,
    hSt.trans (SetLike.coe_subset_coe.mpr (range_incl_mono le_sup_left))⟩

private lemma exists_fg_range_le [Algebra.FiniteType A B₁] (φ : B₁ →ₐ[A] R ⊗[A] C₁) :
    ∃ S : Subalgebra A R, S.FG ∧ φ.range ≤ (incl C₁ S).range := by
  classical
  obtain ⟨s, hs⟩ := (Algebra.FiniteType.out : (⊤ : Subalgebra A B₁).FG)
  obtain ⟨S, hS, hsub⟩ := exists_fg_subset_range_incl (C₁ := C₁) (s.image φ)
  refine ⟨S, hS, ?_⟩
  rw [← Algebra.map_top, ← hs, AlgHom.map_adjoin, Algebra.adjoin_le_iff]
  rwa [Finset.coe_image] at hsub

private lemma incl_injective [Module.Flat A C₁] (S : Subalgebra A R) :
    Function.Injective (incl C₁ S) :=
  Module.Flat.rTensor_preserves_injective_linearMap (M := C₁) S.val.toLinearMap
    Subtype.val_injective

private lemma exists_lift {D E : Type} [CommRing D] [CommRing E] [Algebra A D] [Algebra A E]
    (φ : B₁ →ₐ[A] E) (i : D →ₐ[A] E) (hi : Function.Injective i) (h : φ.range ≤ i.range) :
    ∃ ψ : B₁ →ₐ[A] D, ∀ b, i (ψ b) = φ b := by
  let e := AlgEquiv.ofInjective i hi
  let φ' := φ.codRestrict i.range fun b ↦ h (AlgHom.mem_range_self φ b)
  refine ⟨e.symm.toAlgHom.comp φ', fun b ↦ ?_⟩
  have h1 : ((e (e.symm (φ' b)) : i.range) : E) = (φ' b : E) := by rw [e.apply_symm_apply]
  exact h1

private lemma cancel_one_tmul (S : Subalgebra A R) (x : S ⊗[A] C₁) :
    Algebra.TensorProduct.cancelBaseChange A S R R C₁ (1 ⊗ₜ x) = incl C₁ S x := by
  induction x using TensorProduct.inductionOn with
  | tmul s c => simp [Algebra.TensorProduct.cancelBaseChange_tmul, incl, Algebra.smul_def]
  | add x y hx hy => rw [TensorProduct.tmul_add, map_add (f := _), hx, hy, map_add (f := _)]

private lemma incl_tmul (S : Subalgebra A R) (s : S) (c : C₁) :
    incl C₁ S (s ⊗ₜ c) = (s : R) • ((1 : R) ⊗ₜ[A] c) := by simp [incl, TensorProduct.smul_tmul']

private lemma incl_smul (S : Subalgebra A R) (s : S) (x : S ⊗[A] C₁) :
    incl C₁ S (s • x) = (s : R) • incl C₁ S x := by
  induction x using TensorProduct.inductionOn with
  | tmul s' c => simp [incl, TensorProduct.smul_tmul']
  | add x y hx hy => rw [smul_add, map_add (f := _), hx, hy, map_add (f := _), smul_add]

private def extend (S : Subalgebra A R) {D : Type} [CommRing D] [Algebra A D] [Algebra S D]
    [IsScalarTower A S D] (ψ : B₁ →ₐ[A] D) : S ⊗[A] B₁ →ₐ[S] D :=
  Algebra.TensorProduct.lift (Algebra.ofId S D) ψ fun _ _ ↦ Commute.all _ _

private lemma extend_tmul (S : Subalgebra A R) {D : Type} [CommRing D] [Algebra A D] [Algebra S D]
    [IsScalarTower A S D] (ψ : B₁ →ₐ[A] D) (s : S) (b : B₁) :
    extend S ψ (s ⊗ₜ b) = s • ψ b := by simp [extend, Algebra.smul_def]

private lemma incl_extend (S : Subalgebra A R) (F : R ⊗[A] B₁ →ₐ[R] R ⊗[A] C₁)
    (ψ : B₁ →ₐ[A] S ⊗[A] C₁) (h : ∀ b, incl C₁ S (ψ b) = F (1 ⊗ₜ b)) (x : S ⊗[A] B₁) :
    incl C₁ S (extend S ψ x) = F (incl B₁ S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b => rw [extend_tmul, incl_smul, h, incl_tmul, map_smul]
  | add x y hx hy =>
    rw [map_add (f := _), map_add (f := _), hx, hy, map_add (f := _), map_add (f := _)]

private lemma val_extend (S : Subalgebra A R) (F : R ⊗[A] B₁ →ₐ[R] R)
    (ψ : B₁ →ₐ[A] S) (h : ∀ b, S.val (ψ b) = F (1 ⊗ₜ b)) (x : S ⊗[A] B₁) :
    S.val (extend S ψ x) = F (incl B₁ S x) := by
  induction x using TensorProduct.inductionOn with
  | tmul s b =>
    rw [extend_tmul, smul_eq_mul, map_mul, h, incl_tmul, map_smul, smul_eq_mul]
    rfl
  | add x y hx hy =>
    rw [map_add (f := _), map_add (f := _), hx, hy, map_add (f := _), map_add (f := _)]

private lemma exists_noetherian_model_of_smooth (R B C : Type) [CommRing R] [CommRing B]
    [CommRing C] [Algebra R B] [Algebra R C] [Algebra.Smooth R B] [Algebra.Smooth R C]
    (f g : B →ₐ[R] C) (r : B →ₐ[R] R) :
    ∃ (R₀ B₀ C₀ : Type) (_ : CommRing R₀) (_ : IsNoetherianRing R₀) (_ : Algebra R₀ R)
      (_ : CommRing B₀) (_ : CommRing C₀) (_ : Algebra R₀ B₀) (_ : Algebra R₀ C₀)
      (f₀ g₀ : B₀ →ₐ[R₀] C₀) (r₀ : B₀ →ₐ[R₀] R₀) (β' : R ⊗[R₀] B₀ ≃ₐ[R] B)
      (δ' : R ⊗[R₀] C₀ ≃ₐ[R] C),
      Module.Flat R₀ B₀ ∧ Module.Flat R₀ C₀ ∧
      ∀ b : B₀, f (β' (1 ⊗ₜ b)) = δ' (1 ⊗ₜ f₀ b) ∧ g (β' (1 ⊗ₜ b)) = δ' (1 ⊗ₜ g₀ b) ∧
        r (β' (1 ⊗ₜ b)) = algebraMap R₀ R (r₀ b) := by
  obtain ⟨A, B₁, C₁, _, _, _, _, _, _, hA, hB, hC, ⟨eB⟩, ⟨eC⟩⟩ := exists_common_model R B C
  let F : R ⊗[A] B₁ →ₐ[R] R ⊗[A] C₁ := (eC.symm.toAlgHom.comp f).comp eB.toAlgHom
  let G : R ⊗[A] B₁ →ₐ[R] R ⊗[A] C₁ := (eC.symm.toAlgHom.comp g).comp eB.toAlgHom
  let ρ : R ⊗[A] B₁ →ₐ[R] R := r.comp eB.toAlgHom
  let j : B₁ →ₐ[A] R ⊗[A] B₁ := Algebra.TensorProduct.includeRight
  let φF : B₁ →ₐ[A] R ⊗[A] C₁ := (F.restrictScalars A).comp j
  let φG : B₁ →ₐ[A] R ⊗[A] C₁ := (G.restrictScalars A).comp j
  let φr : B₁ →ₐ[A] R := (ρ.restrictScalars A).comp j
  obtain ⟨S₁, hS₁, h₁⟩ := exists_fg_range_le (C₁ := C₁) φF
  obtain ⟨S₂, hS₂, h₂⟩ := exists_fg_range_le (C₁ := C₁) φG
  have h₃ : φr.range.FG := by
    rw [← Algebra.map_top]
    exact Subalgebra.FG.map φr Algebra.FiniteType.out
  let S : Subalgebra A R := S₁ ⊔ S₂ ⊔ φr.range
  have : Algebra.FiniteType A S := (Subalgebra.fg_iff_finiteType S).mp ((hS₁.sup hS₂).sup h₃)
  have : IsNoetherianRing S := Algebra.FiniteType.isNoetherianRing A S
  have hF : φF.range ≤ (incl C₁ S).range :=
    h₁.trans (range_incl_mono (le_sup_left.trans le_sup_left))
  have hG : φG.range ≤ (incl C₁ S).range :=
    h₂.trans (range_incl_mono (le_sup_right.trans le_sup_left))
  have hr : φr.range ≤ S.val.range := by
    rw [Subalgebra.range_val]
    exact le_sup_right
  obtain ⟨ψF, hψF⟩ := exists_lift φF (incl C₁ S) (incl_injective S) hF
  obtain ⟨ψG, hψG⟩ := exists_lift φG (incl C₁ S) (incl_injective S) hG
  obtain ⟨ψr, hψr⟩ := exists_lift φr S.val Subtype.val_injective hr
  refine ⟨S, S ⊗[A] B₁, S ⊗[A] C₁, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, extend S ψF, extend S ψG, extend S ψr,
    (Algebra.TensorProduct.cancelBaseChange A S R R B₁).trans eB,
    (Algebra.TensorProduct.cancelBaseChange A S R R C₁).trans eC, inferInstance, inferInstance,
    fun b ↦ ⟨?_, ?_, ?_⟩⟩
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, cancel_one_tmul, cancel_one_tmul,
      incl_extend S F ψF hψF]
    simp [F]
  · rw [AlgEquiv.trans_apply, AlgEquiv.trans_apply, cancel_one_tmul, cancel_one_tmul,
      incl_extend S G ψG hψG]
    simp [G]
  · rw [AlgEquiv.trans_apply, cancel_one_tmul]
    change _ = S.val (extend S ψr b)
    rw [val_extend S ρ ψr hψr]
    simp [ρ]

end SmoothDescent

/-! ## Global sections of smooth, proper, geometrically integral morphisms -/

section ProperFunctions

private lemma isIso_of_isPushout_of_faithfullyFlat {R A K P : CommRingCat.{0}} {φ : R ⟶ A}
    {ψ : R ⟶ K} {inl : A ⟶ P} {inr : K ⟶ P} (H : IsPushout φ ψ inl inr)
    (hψ : ψ.hom.FaithfullyFlat) [IsIso inr] : IsIso φ := by
  have hb : Function.Bijective inr.hom := ConcreteCategory.bijective_of_isIso inr
  algebraize [φ.hom, ψ.hom, inl.hom, inr.hom, (φ ≫ inl).hom]
  have : IsScalarTower R A P := .of_algebraMap_eq' rfl
  have : IsScalarTower R K P := .of_algebraMap_eq' congr($(H.w).hom)
  have : Algebra.IsPushout R A K P := CommRingCat.isPushout_iff_isPushout.mp H
  have := RingHom.FaithfullyFlat.codescendsAlong_bijective (R := R) (S := A) (R' := K) (S' := P)
    hψ hb
  exact (ConcreteCategory.isIso_iff_bijective φ).mpr this

private lemma le_preimage_top {X S : Scheme.{0}} (p : X ⟶ S) (U : X.Opens) : U ≤ p ⁻¹ᵁ ⊤ := le_top

private lemma appLE_top_top {X S : Scheme.{0}} (p : X ⟶ S) (h : (⊤ : X.Opens) ≤ p ⁻¹ᵁ ⊤) :
    p.appLE ⊤ ⊤ h = p.appTop :=
  (Scheme.Hom.app_eq_appLE p (U := ⊤)).symm

private lemma isIso_appTop_of_isPullback_of_surjective {X Y S T : Scheme.{0}}
    {f : T ⟶ S} {g : Y ⟶ X} {p : X ⟶ S} {q : Y ⟶ T} (H : IsPullback g q p f) [IsAffine S]
    [IsAffine T] [Flat f] [Surjective f] [QuasiCompact p] [IsIso q.appTop] : IsIso p.appTop := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have hUY : (⊤ : Y.Opens) = g ⁻¹ᵁ ⊤ ⊓ q ⁻¹ᵁ ⊤ := by simp
  let σ := pushoutSection H (le_preimage_top f ⊤) (le_preimage_top p ⊤) hUY
  have : Mono σ := mono_pushoutSection_of_isCompact_of_flat_right H _ _ hUY
    (isAffineOpen_top S) (isAffineOpen_top T) (by simpa using isCompact_univ)
  have hq : IsIso (q.appLE ⊤ ⊤ (le_preimage_top q ⊤)) := by rw [appLE_top_top]; infer_instance
  have h1 : pushout.inr _ _ ≫ σ = q.appLE ⊤ ⊤ (le_preimage_top q ⊤) := pushout.inr_desc _ _ _
  have : IsSplitEpi σ :=
    ⟨⟨inv (q.appLE ⊤ ⊤ (le_preimage_top q ⊤)) ≫ pushout.inr _ _,
      by rw [Category.assoc, h1, IsIso.inv_hom_id]⟩⟩
  have : IsIso σ := isIso_of_mono_of_isSplitEpi σ
  have h2 : IsPushout p.appTop f.appTop g.appTop q.appTop := by
    simpa only [appLE_top_top] using (isIso_pushoutSection_iff ..).mp this
  exact isIso_of_isPushout_of_faithfullyFlat h2
    ((Flat.flat_and_surjective_iff_faithfullyFlat_of_isAffine f).mp ⟨‹_›, ‹_›⟩)

private lemma isIso_appTop_of_isAlgClosed {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsIntegral X] [UniversallyClosed p] : IsIso p.appTop := by
  let F := (Scheme.ΓSpecIso (.of k)).inv ≫ p.appTop
  have hF : F.hom.IsIntegral := by
    apply RingHom.isIntegral_respectsIso.2 (e := (Scheme.ΓSpecIso _).symm.commRingCatIsoToRingEquiv)
    exact isIntegral_appTop_of_universallyClosed p
  have : IsIso F := by
    algebraize [F.hom]
    exact (ConcreteCategory.isIso_iff_bijective F).mpr
      (IsAlgClosed.algebraMap_bijective_of_isIntegral (k := k) (K := Γ(X, ⊤)))
  exact IsIso.of_isIso_comp_left (Scheme.ΓSpecIso (.of k)).inv p.appTop

/-- A geometrically integral, universally closed scheme over a field has only scalar global
functions. -/
lemma isIso_appTop_of_field {k : Type} [Field k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [GeometricallyIntegral p] [UniversallyClosed p] : IsIso p.appTop := by
  let f : Spec (.of (AlgebraicClosure k)) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))
  have : IsIntegral (pullback p f) :=
    GeometricallyIntegral.geometrically_isIntegral _ _ _ (.of_hasPullback p f)
  have := isIso_appTop_of_isAlgClosed (pullback.snd p f)
  have : Surjective f := ⟨fun _ ↦ ⟨default, Subsingleton.elim _ _⟩⟩
  exact isIso_appTop_of_isPullback_of_surjective (.of_hasPullback p f)

private lemma isIso_app_of_forall_affineOpens {X S : Scheme.{0}} (p : X ⟶ S)
    (h : ∀ U : S.affineOpens, IsIso (p ∣_ U.1).appTop) (U : S.Opens) : IsIso (p.app U) := by
  have h1 : ∀ V : S.affineOpens, IsIso (p.app V.1) := by
    intro V
    have := h V
    rw [morphismRestrict_appTop] at this
    have := (@isIso_comp_right_iff _ _ _ _ _ (p.app (V.1.ι ''ᵁ ⊤)) _
      (by rw [eqToHom_op]; exact Functor.map_isIso _ _)).mp this
    rwa [V.1.ι_image_top] at this
  let φ : S.sheaf ⟶ (TopCat.Sheaf.pushforward _ p.base).obj X.sheaf := ⟨p.c⟩
  have : IsIso φ :=
    TopCat.Sheaf.isIso_iff_isIso_basis (by simpa using S.isBasis_affineOpens) h1
  have : IsIso p.c := (TopCat.Sheaf.forget _ _).map_isIso φ
  exact inferInstanceAs (IsIso (p.c.app (op U)))

private lemma injective_appTop_of_epi {X Y : Scheme.{0}} (p : Y ⟶ X) [Epi p] :
    Function.Injective p.appTop := by
  have : Epi (Scheme.Γ.rightOp.map p) :=
    have := ΓSpec.adjunction.isLeftAdjoint
    inferInstance
  have : Mono p.appTop := inferInstanceAs (Mono (Scheme.Γ.rightOp.map p).unop)
  exact ConcreteCategory.injective_of_mono_of_preservesPullback p.appTop

private lemma exists_appTop_eq_of_effectiveEpi {X Y Z : Scheme.{0}} (p : Y ⟶ X) [EffectiveEpi p]
    {f g : Z ⟶ Y} (h : IsPullback f g p p) (s : Γ(Y, ⊤)) (hs : f.appTop s = g.appTop s) :
    ∃ a : Γ(X, ⊤), p.appTop a = s := by
  let E := RingHom.eqLocus f.appTop.hom g.appTop.hom
  let ι : CommRingCat.of E ⟶ Γ(Y, ⊤) := CommRingCat.ofHom E.subtype
  have hι : ι ≫ f.appTop = ι ≫ g.appTop := by
    ext x
    exact x.2
  have : HasPullback p p := inferInstance
  obtain ⟨u, hu⟩ := IsRegularEpi.exists_of_isKernelPair p h (Y.toSpecΓ ≫ Spec.map ι) (by
    rw [Scheme.toSpecΓ_naturality_assoc, Scheme.toSpecΓ_naturality_assoc, ← Spec.map_comp,
      ← Spec.map_comp, hι])
  refine ⟨u.appTop ((Scheme.ΓSpecIso (.of E)).inv ⟨s, hs⟩), ?_⟩
  have h1 : (Scheme.ΓSpecIso (.of E)).inv ≫ u.appTop ≫ p.appTop = ι := by
    rw [← Scheme.Hom.comp_appTop, hu, Scheme.Hom.comp_appTop,
      ← Scheme.ΓSpecIso_inv_naturality_assoc]
    simp
  exact congr($h1 ⟨s, hs⟩)

end ProperFunctions

section Core

private lemma baseChange_model {R₀ R k B₀ B C₀ C : Type} [CommRing R₀] [CommRing R] [CommRing k]
    [Algebra R₀ R] [Algebra R k] [Algebra R₀ k] [IsScalarTower R₀ R k]
    [AddCommGroup B₀] [Module R₀ B₀] [AddCommGroup C₀] [Module R₀ C₀]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (β : R ⊗[R₀] B₀ ≃ₗ[R] B) (δ : R ⊗[R₀] C₀ ≃ₗ[R] C) (u₀ : B₀ →ₗ[R₀] C₀) (u : B →ₗ[R] C)
    (h : ∀ b, u (β (1 ⊗ₜ b)) = δ (1 ⊗ₜ u₀ b)) (y : k ⊗[R₀] B₀) :
    u.baseChange k (β.toLinearMap.baseChange k
      ((AlgebraTensorModule.cancelBaseChange R₀ R k k B₀).symm y)) =
    δ.toLinearMap.baseChange k
      ((AlgebraTensorModule.cancelBaseChange R₀ R k k C₀).symm (u₀.baseChange k y)) := by
  induction y using TensorProduct.inductionOn with
  | tmul c b => simp [h]
  | add a b ha hb => simp only [map_add (f := _), ha, hb]

private lemma model_apply {R₀ R B₀ B C₀ C : Type} [CommRing R₀] [CommRing R]
    [Algebra R₀ R] [AddCommGroup B₀] [Module R₀ B₀] [AddCommGroup C₀] [Module R₀ C₀]
    [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (β : R ⊗[R₀] B₀ ≃ₗ[R] B) (δ : R ⊗[R₀] C₀ ≃ₗ[R] C) (u₀ : B₀ →ₗ[R₀] C₀) (u : B →ₗ[R] C)
    (h : ∀ b, u (β (1 ⊗ₜ b)) = δ (1 ⊗ₜ u₀ b)) (y : R ⊗[R₀] B₀) :
    u (β y) = δ (u₀.baseChange R y) := by
  induction y using TensorProduct.inductionOn with
  | tmul c b =>
    have h1 : ∀ {M : Type} [AddCommGroup M] [Module R₀ M] (m : M),
        (c ⊗ₜ[R₀] m : R ⊗[R₀] M) = c • (1 ⊗ₜ m) := by
      intro M _ _ m
      rw [TensorProduct.smul_tmul', smul_eq_mul, _root_.mul_one]
    rw [LinearMap.baseChange_tmul, h1 b, h1 (u₀ b), map_smul, map_smul, map_smul, h]
  | add a b ha hb => simp only [map_add (f := _), ha, hb]

private lemma eq_zero_of_fibres {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Algebra.Smooth R B] [Algebra.Smooth R C]
    (f g : B →ₐ[R] C) (r : B →ₐ[R] R)
    (hk : ∀ (k : Type) [Field k] [Algebra R k] (x : k ⊗[R] B),
      f.toLinearMap.baseChange k x = g.toLinearMap.baseChange k x →
      r.toLinearMap.baseChange k x = 0 → x = 0)
    (b : B) (hb : f b = g b) (hr : r b = 0) : b = 0 := by
  obtain ⟨R₀, B₀, C₀, _, _, _, _, _, _, _, f₀, g₀, r₀, β, δ, _, _, h⟩ :=
    exists_noetherian_model_of_smooth R B C f g r
  let ρ : R ⊗[R₀] R₀ ≃ₗ[R] R := AlgebraTensorModule.rid R₀ R R
  have hf : ∀ b, f.toLinearMap (β.toLinearEquiv (1 ⊗ₜ b)) =
      δ.toLinearEquiv (1 ⊗ₜ f₀.toLinearMap b) := fun b ↦ (h b).1
  have hg : ∀ b, g.toLinearMap (β.toLinearEquiv (1 ⊗ₜ b)) =
      δ.toLinearEquiv (1 ⊗ₜ g₀.toLinearMap b) := fun b ↦ (h b).2.1
  have hr' : ∀ b, r.toLinearMap (β.toLinearEquiv (1 ⊗ₜ b)) =
      ρ (1 ⊗ₜ r₀.toLinearMap b) := fun b ↦ (h b).2.2.trans (by
        simp [ρ, Algebra.algebraMap_eq_smul_one])
  let φ : B₀ →ₗ[R₀] C₀ × R₀ := (f₀.toLinearMap - g₀.toLinearMap).prod r₀.toLinearMap
  have : Module.Flat R₀ (C₀ × R₀) := flat_prod
  have hφ : Function.Injective (φ.baseChange R) := by
    refine injective_baseChange R₀ R B₀ (C₀ × R₀) φ fun k _ _ _ _ ↦ ?_
    set_option backward.isDefEq.respectTransparency.instanceSearchTypes false in
    rw [injective_iff_map_eq_zero]
    intro y hy
    have h1 : (f₀.toLinearMap - g₀.toLinearMap).baseChange k y = 0 := by
      have : f₀.toLinearMap - g₀.toLinearMap = (LinearMap.fst R₀ C₀ R₀) ∘ₗ φ := rfl
      rw [this, LinearMap.baseChange_comp, LinearMap.comp_apply, hy, map_zero]
    have h2 : r₀.toLinearMap.baseChange k y = 0 := by
      have : r₀.toLinearMap = (LinearMap.snd R₀ C₀ R₀) ∘ₗ φ := rfl
      rw [this, LinearMap.baseChange_comp, LinearMap.comp_apply, hy, map_zero]
    rw [LinearMap.baseChange_sub, LinearMap.sub_apply, sub_eq_zero] at h1
    have h3 := hk k (β.toLinearEquiv.toLinearMap.baseChange k
      ((AlgebraTensorModule.cancelBaseChange R₀ R k k B₀).symm y))
      (by rw [baseChange_model _ _ _ _ hf, baseChange_model _ _ _ _ hg, h1])
      (by rw [baseChange_model _ _ _ _ hr', h2, map_zero, map_zero])
    have h4 : (β.toLinearEquiv.baseChange R k _ _)
      ((AlgebraTensorModule.cancelBaseChange R₀ R k k B₀).symm y) = 0 := h3
    simpa using h4
  obtain ⟨y, rfl⟩ := β.surjective b
  have h1 : f₀.toLinearMap.baseChange R y = g₀.toLinearMap.baseChange R y := by
    apply δ.toLinearEquiv.injective
    rw [← model_apply _ _ _ _ hf, ← model_apply _ _ _ _ hg]
    exact hb
  have h2 : r₀.toLinearMap.baseChange R y = 0 := by
    apply ρ.injective
    rw [← model_apply _ _ _ _ hr', map_zero]
    exact hr
  have h3 : φ = LinearMap.inl R₀ C₀ R₀ ∘ₗ (f₀.toLinearMap - g₀.toLinearMap) +
      LinearMap.inr R₀ C₀ R₀ ∘ₗ r₀.toLinearMap := by
    ext x <;> simp [φ]
  have : y = 0 := by
    apply hφ
    rw [map_zero, h3, LinearMap.baseChange_add, LinearMap.add_apply, LinearMap.baseChange_comp,
      LinearMap.baseChange_comp, LinearMap.comp_apply, LinearMap.comp_apply, h2,
      LinearMap.baseChange_sub, LinearMap.sub_apply, h1, sub_self, map_zero, map_zero, add_zero]
  rw [this, map_zero]

private lemma exists_eq_of_eq {B C : CommRingCat.{0}} {X : Scheme.{0}} (i : Spec B ⟶ X)
    [EffectiveEpi i] {f g : B ⟶ C} (H : IsPullback (Spec.map f) (Spec.map g) i i) (x : B)
    (hx : f x = g x) : ∃ a : Γ(X, ⊤), (i.appTop ≫ (Scheme.ΓSpecIso B).hom) a = x := by
  obtain ⟨a, ha⟩ := exists_appTop_eq_of_effectiveEpi i H ((Scheme.ΓSpecIso B).inv x) (by
    rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, ← Scheme.ΓSpecIso_inv_naturality,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply, CommRingCat.comp_apply, hx])
  exact ⟨a, by rw [CommRingCat.comp_apply, ha, Iso.inv_hom_id_apply]⟩

private lemma appTop_comp_eq {R B : CommRingCat.{0}} {X : Scheme.{0}} {p : X ⟶ Spec R}
    {i : Spec B ⟶ X} {φ : R ⟶ B} (hφ : i ≫ p = Spec.map φ) :
    p.appTop ≫ i.appTop ≫ (Scheme.ΓSpecIso B).hom = (Scheme.ΓSpecIso R).hom ≫ φ := by
  rw [← Category.assoc, ← Scheme.Hom.comp_appTop, hφ, Scheme.ΓSpecIso_naturality]

private lemma eq_zero_of_surjective {R B C : CommRingCat.{0}} {X : Scheme.{0}} {p : X ⟶ Spec R}
    (hp : Function.Surjective p.appTop) (i : Spec B ⟶ X) [EffectiveEpi i] {f g : B ⟶ C}
    (H : IsPullback (Spec.map f) (Spec.map g) i i) {φ : R ⟶ B} (hφ : i ≫ p = Spec.map φ)
    {R' : CommRingCat.{0}} (r : B ⟶ R') (hr : Function.Injective (φ ≫ r)) (x : B)
    (hx : f x = g x) (hrx : r x = 0) : x = 0 := by
  obtain ⟨a, rfl⟩ := exists_eq_of_eq i H x hx
  obtain ⟨c, rfl⟩ := hp a
  rw [← CommRingCat.comp_apply p.appTop, appTop_comp_eq hφ, CommRingCat.comp_apply] at hrx ⊢
  have : (Scheme.ΓSpecIso R).hom c = 0 := hr (hrx.trans (map_zero _).symm)
  rw [this, map_zero]

private abbrev prR (R k B : Type) [CommRing R] [CommRing k] [CommRing B] [Algebra R k]
    [Algebra R B] : Spec (.of (k ⊗[R] B)) ⟶ Spec (.of B) :=
  Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight (R := R) (A := k) (B := B)).toRingHom)

private abbrev prL (R k B : Type) [CommRing R] [CommRing k] [CommRing B] [Algebra R k]
    [Algebra R B] : Spec (.of (k ⊗[R] B)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (k ⊗[R] B)))

private lemma isPullback_pr (R k B : Type) [CommRing R] [CommRing k] [CommRing B] [Algebra R k]
    [Algebra R B] : IsPullback (prR R k B) (prL R k B)
      (Spec.map (CommRingCat.ofHom (algebraMap R B)))
      (Spec.map (CommRingCat.ofHom (algebraMap R k))) :=
  (isPullback_SpecMap_of_isPushout _ _ _ _ (CommRingCat.isPushout_tensorProduct R k B)).flip

private abbrev bc {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra R B] [Algebra R C]
    (k : Type) [CommRing k] [Algebra R k] (f : B →ₐ[R] C) :
    CommRingCat.of (k ⊗[R] B) ⟶ CommRingCat.of (k ⊗[R] C) :=
  CommRingCat.ofHom (Algebra.TensorProduct.map (AlgHom.id k k) f).toRingHom

private lemma bc_apply {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra R B]
    [Algebra R C] (k : Type) [CommRing k] [Algebra R k] (f : B →ₐ[R] C) (x : k ⊗[R] B) :
    bc k f x = f.toLinearMap.baseChange k x := by
  induction x using TensorProduct.inductionOn with
  | tmul c b => simp
  | add a b ha hb => simp only [map_add (f := _), ha, hb]

private lemma bc_prR {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra R B]
    [Algebra R C] (k : Type) [CommRing k] [Algebra R k] (f : B →ₐ[R] C) :
    Spec.map (bc k f) ≫ prR R k B = prR R k C ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

private lemma bc_prL {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra R B]
    [Algebra R C] (k : Type) [CommRing k] [Algebra R k] (f : B →ₐ[R] C) :
    Spec.map (bc k f) ≫ prL R k B = prL R k C := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp

private lemma specMap_algHom {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra R B]
    [Algebra R C] (f : B →ₐ[R] C) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom (algebraMap R B)) =
      Spec.map (CommRingCat.ofHom (algebraMap R C)) := by
  rw [← Spec.map_comp]
  congr 1
  ext x
  simp

private lemma eq_zero_fibre {R B C : Type} [CommRing R] [CommRing B] [CommRing C] [Algebra R B]
    [Algebra R C] {X : Scheme.{0}} (p : X ⟶ Spec (.of R)) [UniversallyClosed p]
    [GeometricallyIntegral p] (i : Spec (.of B) ⟶ X) [Flat i] [Surjective i] [QuasiCompact i]
    (f g : B →ₐ[R] C)
    (H : IsPullback (Spec.map (CommRingCat.ofHom f.toRingHom))
      (Spec.map (CommRingCat.ofHom g.toRingHom)) i i)
    (hφ : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B))) (r : B →ₐ[R] R)
    (k : Type) [Field k] [Algebra R k] (x : k ⊗[R] B)
    (hx : f.toLinearMap.baseChange k x = g.toLinearMap.baseChange k x)
    (hr : r.toLinearMap.baseChange k x = 0) : x = 0 := by
  let t : Spec (.of k) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom (algebraMap R k))
  have hX := IsPullback.of_hasPullback p t
  have hB := isPullback_pr R k B
  have hC := isPullback_pr R k C
  let j : Spec (.of (k ⊗[R] B)) ⟶ pullback p t :=
    pullback.lift (prR R k B ≫ i) (prL R k B) (by rw [Category.assoc, hφ]; exact hB.w)
  have hj1 : j ≫ pullback.fst p t = prR R k B ≫ i := pullback.lift_fst _ _ _
  have hj2 : j ≫ pullback.snd p t = prL R k B := pullback.lift_snd _ _ _
  have hj : IsPullback (prR R k B) j i (pullback.fst p t) :=
    IsPullback.of_bot (by rw [hj2, hφ]; exact hB) hj1.symm hX
  have hg : IsPullback (prR R k C) (Spec.map (bc k g)) (Spec.map (CommRingCat.ofHom g.toRingHom))
      (prR R k B) :=
    IsPullback.of_bot (by rw [bc_prL, specMap_algHom]; exact hC) (bc_prR k g).symm hB
  have hK : IsPullback (Spec.map (bc k f)) (Spec.map (bc k g)) j j := by
    refine IsPullback.of_right ?_ ?_ hj
    · rw [bc_prR, hj1]
      exact hg.paste_horiz H
    · apply pullback.hom_ext
      · simp only [Category.assoc, hj1]
        rw [← Category.assoc, ← Category.assoc, bc_prR, bc_prR, Category.assoc, Category.assoc, H.w]
      · simp only [Category.assoc, hj2, bc_prL]
  have : Flat j := MorphismProperty.of_isPullback hj ‹_›
  have : Surjective j := MorphismProperty.of_isPullback hj ‹_›
  have : QuasiCompact j := MorphismProperty.of_isPullback hj ‹_›
  have := isIso_appTop_of_field (pullback.snd p t)
  refine eq_zero_of_surjective (p := pullback.snd p t) (ConcreteCategory.bijective_of_isIso _).2
    j hK hj2 (bc k r) ?_ x ?_ ?_
  · have : Nontrivial (k ⊗[R] R) := (TensorProduct.rid R k).toEquiv.nontrivial
    exact RingHom.injective _
  · rw [bc_apply, bc_apply, hx]
  · rw [bc_apply, hr]

private lemma isIso_appTop_of_cover {R B C : Type} [CommRing R] [CommRing B] [CommRing C]
    [Algebra R B] [Algebra R C] [Algebra.Smooth R B] [Algebra.Smooth R C] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of R)) [UniversallyClosed p] [GeometricallyIntegral p]
    (i : Spec (.of B) ⟶ X) [Flat i] [Surjective i] [QuasiCompact i] (f g : B →ₐ[R] C)
    (H : IsPullback (Spec.map (CommRingCat.ofHom f.toRingHom))
      (Spec.map (CommRingCat.ofHom g.toRingHom)) i i)
    (hφ : i ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B))) (r : B →ₐ[R] R) :
    IsIso p.appTop := by
  let u := i.appTop ≫ (Scheme.ΓSpecIso (.of B)).hom
  have h1 : ∀ c, u (p.appTop c) = algebraMap R B ((Scheme.ΓSpecIso (.of R)).hom c) :=
    fun c ↦ congr($(appTop_comp_eq hφ) c)
  have hu : Function.Injective u := by
    have h := injective_appTop_of_epi i
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of B)).hom).1.comp h
  refine (ConcreteCategory.isIso_iff_bijective _).mpr ⟨fun a b hab ↦ ?_, fun a ↦ ?_⟩
  · have h2 := (h1 a).symm.trans ((congrArg u hab).trans (h1 b))
    have h3 := congrArg r h2
    rw [r.commutes, r.commutes] at h3
    exact (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of R)).hom).1 h3
  · have hfg : u ≫ CommRingCat.ofHom f.toRingHom = u ≫ CommRingCat.ofHom g.toRingHom := by
      simp only [u, Category.assoc]
      rw [← Scheme.ΓSpecIso_naturality, ← Scheme.ΓSpecIso_naturality, ← Category.assoc,
        ← Category.assoc, ← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, H.w]
    have hfg' : f (u a) = g (u a) := congr($hfg a)
    have h2 := eq_zero_of_fibres f g r (eq_zero_fibre p i f g H hφ r)
      (u a - algebraMap R B (r (u a)))
      (by rw [map_sub, map_sub, hfg', f.commutes, g.commutes])
      (by rw [map_sub, r.commutes]; exact sub_self _)
    refine ⟨(Scheme.ΓSpecIso (.of R)).inv (r (u a)), hu ?_⟩
    rw [h1, Iso.inv_hom_id_apply]
    exact (sub_eq_zero.mp h2).symm

private lemma isIso_appTop_of_section {X S T : Scheme.{0}} (p : X ⟶ S) [IsAffine S] [Smooth p]
    [IsProper p] [GeometricallyIntegral p] (i : T ⟶ X) [IsAffine T] [Smooth i] [Surjective i]
    (s : S ⟶ T) (hs : s ≫ i ≫ p = 𝟙 S) : IsIso p.appTop := by
  have : IsAffineHom i := IsAffineHom.of_comp i p
  let Z := pullback i i
  have : IsAffine Z := isAffine_of_isAffineHom (pullback.fst i i)
  have h1 : (i ≫ p).appTop.hom.Smooth := by
    rw [← appLE_top_top _ le_top]
    exact (i ≫ p).smooth_appLE (isAffineOpen_top _) (isAffineOpen_top _) _
  have h2 : (pullback.fst i i ≫ i ≫ p).appTop.hom.Smooth := by
    rw [← appLE_top_top _ le_top]
    exact (pullback.fst i i ≫ i ≫ p).smooth_appLE (isAffineOpen_top _) (isAffineOpen_top _) _
  algebraize [(i ≫ p).appTop.hom, (pullback.fst i i ≫ i ≫ p).appTop.hom]
  let f : Γ(T, ⊤) →ₐ[Γ(S, ⊤)] Γ(Z, ⊤) :=
    { (pullback.fst i i).appTop.hom with
      commutes' := fun c ↦ congr($(Scheme.Hom.comp_appTop (pullback.fst i i) (i ≫ p)) c).symm }
  let g : Γ(T, ⊤) →ₐ[Γ(S, ⊤)] Γ(Z, ⊤) :=
    { (pullback.snd i i).appTop.hom with
      commutes' := fun c ↦ by
        have h := Scheme.Hom.comp_appTop (pullback.snd i i) (i ≫ p)
        rw [← pullback.condition_assoc] at h
        exact congr($h c).symm }
  let r : Γ(T, ⊤) →ₐ[Γ(S, ⊤)] Γ(S, ⊤) :=
    { s.appTop.hom with
      commutes' := fun c ↦ by
        have h := Scheme.Hom.comp_appTop s (i ≫ p)
        rw [hs, Scheme.Hom.id_appTop] at h
        exact congr($h c).symm }
  have : GeometricallyIntegral (p ≫ S.isoSpec.hom) :=
    MorphismProperty.of_isPullback (P := @GeometricallyIntegral)
      (IsPullback.of_horiz_isIso (fst := 𝟙 X) (f := p) (g := S.isoSpec.inv) ⟨by simp⟩) ‹_›
  have H : IsPullback (Spec.map (pullback.fst i i).appTop) (Spec.map (pullback.snd i i).appTop)
      (T.isoSpec.inv ≫ i) (T.isoSpec.inv ≫ i) :=
    (IsPullback.of_hasPullback i i).of_iso Z.isoSpec T.isoSpec T.isoSpec (.refl _)
      (Scheme.isoSpec_hom_naturality _).symm (Scheme.isoSpec_hom_naturality _).symm
      (by simp) (by simp)
  have hφ : (T.isoSpec.inv ≫ i) ≫ p ≫ S.isoSpec.hom = Spec.map (i ≫ p).appTop := by
    rw [Category.assoc, Iso.inv_comp_eq, Scheme.isoSpec_hom_naturality, Category.assoc]
  have := isIso_appTop_of_cover (R := Γ(S, ⊤)) (p ≫ S.isoSpec.hom) (T.isoSpec.inv ≫ i)
    f g H hφ r
  rw [Scheme.Hom.comp_appTop] at this
  have : IsIso S.isoSpec.hom.appTop := inferInstanceAs (IsIso (S.isoSpec.hom.app ⊤))
  exact IsIso.of_isIso_comp_left S.isoSpec.hom.appTop p.appTop

private lemma isIso_appTop_of_isAffine {X S : Scheme.{0}} (p : X ⟶ S) [IsAffine S] [Smooth p]
    [IsProper p] [GeometricallyIntegral p] : IsIso p.appTop := by
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace p
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Smooth)
  have : MorphismProperty.ContainsIdentities @Smooth.{0} := ⟨fun _ ↦ inferInstance⟩
  obtain ⟨T, i, _, hi, _⟩ := X.exists_hom_isAffine_of_isZariskiLocalAtSource @Smooth
  let j : pullback (i ≫ p) (i ≫ p) ⟶ pullback p (i ≫ p) :=
    pullback.lift (pullback.fst _ _ ≫ i) (pullback.snd _ _)
      (by rw [Category.assoc]; exact pullback.condition)
  have hj2 : j ≫ pullback.snd _ _ = pullback.snd _ _ := pullback.lift_snd _ _ _
  have hj : IsPullback (pullback.fst _ _) j i (pullback.fst p (i ≫ p)) :=
    IsPullback.of_bot (by rw [hj2]; exact .of_hasPullback _ _) (pullback.lift_fst _ _ _).symm
      (.of_hasPullback _ _)
  have : Smooth j := MorphismProperty.of_isPullback hj ‹_›
  have : Surjective j := MorphismProperty.of_isPullback hj ‹_›
  have := isIso_appTop_of_section (pullback.snd p (i ≫ p)) j (pullback.diagonal (i ≫ p))
    (by rw [hj2, pullback.diagonal_snd])
  exact isIso_appTop_of_isPullback_of_surjective (.of_hasPullback p (i ≫ p))

private lemma isIso_app {X S : Scheme.{0}} (p : X ⟶ S) [Smooth p] [IsProper p]
    [GeometricallyIntegral p] (U : S.Opens) : IsIso (p.app U) :=
  isIso_app_of_forall_affineOpens p (fun V ↦
    have : IsAffine V.1 := V.2
    isIso_appTop_of_isAffine (p ∣_ V.1)) U

end Core

end GlobalFnsProof

/-- **Global functions on an abelian scheme equal global functions on the base:** for any base
scheme `S` and any abelian scheme `A` over `S`, `A.hom.appTop.hom : Γ(S, ⊤) →+* Γ(A.left, ⊤)`
is bijective. -/
theorem globalFns : GlobalFns := fun S A _ ↦ by
  have : GeometricallyIntegral A.hom := IsAbelianScheme.geometricallyIntegral A
  have : IsIso A.hom.appTop := GlobalFnsProof.isIso_app A.hom ⊤
  exact ConcreteCategory.bijective_of_isIso A.hom.appTop

end New.CubePerf
