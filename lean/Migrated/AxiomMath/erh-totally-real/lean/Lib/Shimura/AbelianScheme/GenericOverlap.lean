import Lib.Shimura.AbelianScheme.GlobalGoodReduction
import Lib.Shimura.AbelianScheme.LinearModelCoefficients
import Lib.Shimura.AbelianScheme.CMPrincipalLocalization

/-! # Gluing good models identified on the generic fibre

A comparison on the common generic fibre extends over a nonempty overlap.
The gluing theorem may therefore take the marked generic identifications
on each group, with no integral overlap isomorphisms as hypotheses. -/

noncomputable section

open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory
open NumberField IsDedekindDomain
open scoped nonZeroDivisors
namespace New.ModelDescent

/-- Two linear pullbacks of one group are isomorphic by a map over that group. -/
theorem exists_linearIso_over_model {S T : Scheme.{0}} {b : S ⟶ T} {O : Type} [Ring O]
    {X Y : Over S} [AddObj X] [ModuleObj O X] [AddObj Y] [ModuleObj O Y]
    {A : Over T} [AddObj A] [ModuleObj O A]
    {p : (Over.map b).obj X ⟶ A} {q : (Over.map b).obj Y ⟶ A}
    (hp : IsGroupBaseChange (R := O) _ p) (hq : IsGroupBaseChange (R := O) _ q) :
    ∃ e : X ≅ Y, IsLinear (R := O) e.hom ∧ (Over.map b).map e.hom ≫ q = p := by
  let f : X ⟶ Y := hq.pointEquiv.symm p
  let g : Y ⟶ X := hp.pointEquiv.symm q
  have hf : (Over.map b).map f ≫ q = p := hq.pointEquiv.apply_symm_apply p
  have hg : (Over.map b).map g ≫ p = q := hp.pointEquiv.apply_symm_apply q
  have eqn {Z : Over S} (x : Z ⟶ X) : hq.pointEquiv (x ≫ f) = hp.pointEquiv x := by
    simp only [IsGroupBaseChange.pointEquiv_apply, Functor.map_comp, Category.assoc, hf]
  let e : X ≅ Y := {
    hom := f
    inv := g
    hom_inv_id := by
      apply hp.pointEquiv.injective
      simp only [IsGroupBaseChange.pointEquiv_apply, Functor.map_comp, Category.assoc,
        hg, hf]
      rw [(Over.map b).map_id, Category.id_comp]
    inv_hom_id := by
      apply hq.pointEquiv.injective
      simp only [IsGroupBaseChange.pointEquiv_apply, Functor.map_comp, Category.assoc,
        hf, hg]
      rw [(Over.map b).map_id, Category.id_comp] }
  refine ⟨e, { toIsAddMonHom := ?_, smul_id_comp := ?_ }, hf⟩
  · apply isAdditive_of_universal
    apply hq.pointEquiv.injective
    change hq.pointEquiv ((_ + _) ≫ f) = hq.pointEquiv ((_ ≫ f) + (_ ≫ f))
    rw [eqn, hp.pointEquiv.map_add, hq.pointEquiv.map_add, eqn, eqn]
  · intro c
    apply hq.pointEquiv.injective
    change hq.pointEquiv ((c • 𝟙 X) ≫ f) = hq.pointEquiv (c • f)
    rw [eqn, hp.pointEquiv.map_smul, hq.pointEquiv.map_smul]
    exact congrArg (c • ·) (by simpa [IsGroupBaseChange.pointEquiv_apply] using hf.symm)

/-- Linear isomorphism on a principal localization of the common base ring,
with the prescribed comparison on its fraction field. -/
theorem exists_principal_linear_overlap {R K O : Type}
    [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K] [Ring O]
    (A B : Over (Spec (.of R))) [IsAbelianScheme A] [IsAbelianScheme B]
    [ModuleObj O A] [ModuleObj O B] {X : Over (Spec (.of K))} [AddObj X] [ModuleObj O X]
    {p : (Over.map (specMap (algebraMap R K))).obj X ⟶ A}
    {q : (Over.map (specMap (algebraMap R K))).obj X ⟶ B}
    (hp : IsGroupBaseChange (R := O) _ p) (hq : IsGroupBaseChange (R := O) _ q) :
    ∃ (r : R) (_ : r ≠ 0) (U : Subalgebra R K) (_ : IsLocalization.Away r U),
      let b := specMap (algebraMap R U)
      ∃ e : (Over.pullback b).obj A ≅ (Over.pullback b).obj B, IsLinear (R := O) e.hom ∧
        ∃ u : (Over.map (specMap U.val.toRingHom)).obj X ⟶ (Over.pullback b).obj A,
          IsGroupBaseChange (R := O) _ u ∧ u.left ≫ pullback.fst A.hom b = p.left ∧
          u.left ≫ e.hom.left ≫ pullback.fst B.hom b = q.left := by
  classical
  obtain ⟨s, hs⟩ := exists_linear_comparison_coefficients (algebraMap R K) (algebraMap R K) A B hp hq
  let D := Algebra.adjoin ℤ (s : Set K)
  have : Algebra.FiniteType ℤ D := (Subalgebra.fg_iff_finiteType _).mp (Subalgebra.fg_adjoin_finset _)
  obtain ⟨r,U,loc,_,f,eq⟩ := ERH.CMReduction.exists_principal_localization_for_map R K R⁰ le_rfl K
    (AlgHom.id R K) D D.val.toRingHom
  refine ⟨r, nonZeroDivisors.ne_zero r.2, U, loc, ?_⟩
  apply hs U U.val.toRingHom (algebraMap R U) (algebraMap R U) Subtype.val_injective
    U.val.comp_algebraMap U.val.comp_algebraMap
  intro x hx
  let y : D := ⟨x, Algebra.subset_adjoin hx⟩
  exact ⟨f y, RingHom.congr_fun eq y⟩

private theorem restrict_nested_comparison {S T U V W : Scheme.{0}} {O : Type} [Ring O]
    (a : T ⟶ U) (b : T ⟶ V) (d : S ⟶ T) (ι : W ⟶ S)
    (l : W ⟶ U) (r : W ⟶ V) (hl : (ι ≫ d) ≫ a = l) (hr : (ι ≫ d) ≫ b = r)
    (A : Over U) [AddObj A] [ModuleObj O A] (B : Over V) [AddObj B] [ModuleObj O B]
    (e : (Over.pullback d).obj ((Over.pullback a).obj A) ≅
      (Over.pullback d).obj ((Over.pullback b).obj B)) [IsLinear (R := O) e.hom] :
    ∃ i : (Over.pullback l).obj A ≅ (Over.pullback r).obj B, IsLinear (R := O) i.hom := by
  obtain ⟨_, ha, _⟩ := factor_linear_base_change (ι ≫ d) a hl
    (Variety.isGroupBaseChange_counit (O := O) (A := A) l)
  obtain ⟨_, hh, _⟩ := factor_linear_base_change ι d rfl ha
  obtain ⟨_, hJ, _⟩ := compose_linear_base_changes rfl (transport_linear_base_change hh e)
    (Variety.isGroupBaseChange_counit (O := O) (A := (Over.pullback b).obj B) d)
  obtain ⟨_, hB, _⟩ := compose_linear_base_changes hr hJ
    (Variety.isGroupBaseChange_counit (O := O) (A := B) b)
  obtain ⟨i, hi, _⟩ := exists_linearIso_over_model hB (Variety.isGroupBaseChange_counit (O := O) (A := B) r)
  exact ⟨i, hi⟩

/-- Two abelian schemes on arbitrary opens of the arithmetic base, with a
specified common linear generic fibre, are linearly isomorphic on a
nonempty open contained in their intersection. -/
theorem exists_linear_overlap_of_generic_fibre {R K O : Type} [CommRing R] [IsDomain R]
    [Field K] [Algebra R K] [IsFractionRing R K] [Ring O]
    {U V : (Spec (.of R)).Opens} (A : Over (U : Scheme.{0})) (B : Over (V : Scheme.{0}))
    [IsAbelianScheme A] [ModuleObj O A] [IsAbelianScheme B] [ModuleObj O B]
    {X : Over (Spec (.of K))} [AddObj X] [ModuleObj O X]
    {a : Spec (.of K) ⟶ (U : Scheme.{0})} {b : Spec (.of K) ⟶ (V : Scheme.{0})}
    (ha : a ≫ U.ι = specMap (algebraMap R K)) (hb : b ≫ V.ι = specMap (algebraMap R K))
    {p : (Over.map a).obj X ⟶ A} {q : (Over.map b).obj X ⟶ B}
    (hp : IsGroupBaseChange (R := O) a p) (hq : IsGroupBaseChange (R := O) b q) :
    ∃ (W : (Spec (.of R)).Opens) (_ : (W : Set (Spec (.of R))).Nonempty) (hU : W ≤ U) (hV : W ≤ V)
      (e : overRestrict A hU ≅ overRestrict B hV), IsLinear (R := O) e.hom := by
  classical
  let S : Scheme := Spec (.of R)
  let z := IsLocalRing.closedPoint K
  let x := specMap (algebraMap R K) z
  have hx : x ∈ U ⊓ V := by
    constructor
    · change (specMap (algebraMap R K)) z ∈ U
      rw [← ha]
      exact (a z).2
    · change (specMap (algebraMap R K)) z ∈ V
      rw [← hb]
      exact (b z).2
  obtain ⟨_, ⟨t, rfl⟩, ht, htUV⟩ :=
    (PrimeSpectrum.isTopologicalBasis_basic_opens (R := R)).exists_subset_of_mem_open hx (U ⊓ V).isOpen
  have ht₀ : t ≠ 0 := fun h ↦ ht (h ▸ x.asIdeal.zero_mem)
  let T := Localization.subalgebra K (Submonoid.powers t)
    (Submonoid.powers_le.mpr (mem_nonZeroDivisors_of_ne_zero ht₀))
  let π := specMap (algebraMap R T)
  let γ := specMap T.val.toRingHom
  have : IsOpenImmersion π := IsOpenImmersion.of_isLocalization t
  have rangeπ : π.opensRange = PrimeSpectrum.basicOpen t := by
    apply SetLike.ext'
    exact PrimeSpectrum.localization_away_comap_range T t
  have hπ : π.opensRange ≤ U ⊓ V := by rw [rangeπ]; exact htUV
  let a₀ := π.isoOpensRange.hom ≫ S.homOfLE (hπ.trans inf_le_left)
  let b₀ := π.isoOpensRange.hom ≫ S.homOfLE (hπ.trans inf_le_right)
  have aπ : a₀ ≫ U.ι = π := (Category.assoc _ _ _).trans
    ((congrArg (π.isoOpensRange.hom ≫ ·) (S.homOfLE_ι (hπ.trans inf_le_left))).trans π.isoOpensRange_hom_ι)
  have bπ : b₀ ≫ V.ι = π := (Category.assoc _ _ _).trans
    ((congrArg (π.isoOpensRange.hom ≫ ·) (S.homOfLE_ι (hπ.trans inf_le_right))).trans π.isoOpensRange_hom_ι)
  have gen : γ ≫ π = specMap (algebraMap R K) := spMap_comp_eq T.val.comp_algebraMap
  have ga : γ ≫ a₀ = a := (cancel_mono U.ι).mp (by rw [Category.assoc, aπ, gen, ha])
  have gb : γ ≫ b₀ = b := (cancel_mono V.ι).mp (by rw [Category.assoc, bπ, gen, hb])
  obtain ⟨_, h₁, _⟩ := factor_linear_base_change γ a₀ ga hp
  obtain ⟨_, h₂, _⟩ := factor_linear_base_change γ b₀ gb hq
  obtain ⟨r, _, D, loc, e, lin, _⟩ := exists_principal_linear_overlap
    ((Over.pullback a₀).obj A) ((Over.pullback b₀).obj B) h₁ h₂
  let δ := specMap (algebraMap T D)
  have : IsOpenImmersion δ := IsOpenImmersion.of_isLocalization r
  let f := δ ≫ π
  let W := f.opensRange
  have leπ : W ≤ π.opensRange := by
    rintro _ ⟨t, rfl⟩
    exact ⟨δ t, rfl⟩
  have hU := (leπ.trans hπ).trans inf_le_left
  have hV := (leπ.trans hπ).trans inf_le_right
  let ι := f.isoOpensRange.inv
  have fac : ι ≫ f = W.ι := f.isoOpensRange_inv_comp
  have left : (ι ≫ δ) ≫ a₀ = S.homOfLE hU := (cancel_mono U.ι).mp (by
    rw [Category.assoc, aπ, Category.assoc, Scheme.homOfLE_ι]; exact fac)
  have right : (ι ≫ δ) ≫ b₀ = S.homOfLE hV := (cancel_mono V.ι).mp (by
    rw [Category.assoc, bπ, Category.assoc, Scheme.homOfLE_ι]; exact fac)
  let zD : PrimeSpectrum D := ⟨⊥, Ideal.isPrime_bot⟩
  exact ⟨W, ⟨f zD, zD, rfl⟩, hU, hV,
    restrict_nested_comparison a₀ b₀ δ ι _ _ left right A B e⟩

/-- Construct the global integral group from the models on the good opens
and their specified common generic group. The overlaps and their comparisons
are supplied to the gluing theorem on those very models. -/
theorem exists_global_abelianScheme_of_common_generic_fibre
    {R K O : Type} [CommRing R] [IsDedekindDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    [Ring O] (U₀ : (Spec (.of R)).Opens) (h₀ : (U₀ : Set (Spec (.of R))).Nonempty)
    (A₀ : Over (U₀ : Scheme.{0})) [IsAbelianScheme A₀] [ModuleObj O A₀]
    (U : ∀ _w : {x : Spec (.of R) // x ∉ U₀}, (Spec (.of R)).Opens)
    (hw : ∀ w, w.1 ∈ U w) (A : ∀ w, Over (U w : Scheme.{0}))
    [∀ w, IsAbelianScheme (A w)] [∀ w, ModuleObj O (A w)]
    (X : Over (Spec (.of K))) [AddObj X] [ModuleObj O X]
    {p : (Over.map (genericInclOfNonempty (K := K) U₀ h₀)).obj X ⟶ A₀}
    (hp : IsGroupBaseChange (R := O) _ p)
    (q : ∀ w, (Over.map (genericInclOfNonempty (K := K) (U w) ⟨w.1, hw w⟩)).obj X ⟶ A w)
    (hq : ∀ w, IsGroupBaseChange (R := O) _ (q w)) :
    ∃ (G : Over (Spec (.of R))) (_ : IsAbelianScheme G) (_ : ModuleObj O G)
      (e : (Over.pullback (specMap (algebraMap R K))).obj G ≅ X), IsLinear (R := O) e.hom := by
  classical
  choose W nonempty belowLocal belowCentral iso linear using fun w ↦
    exists_linear_overlap_of_generic_fibre (A w) A₀ (genericInclOfNonempty_comp _ _)
      (genericInclOfNonempty_comp _ _) (hq w) hp
  obtain ⟨G, ab, act, e, he⟩ := exists_global_abelianScheme_of_local_models_genericFibre (K := K) (O := O)
    U₀ h₀ A₀ U hw A W nonempty belowLocal belowCentral iso linear
  obtain ⟨j, hj, _⟩ := exists_linearIso_over_model
    (Variety.isGroupBaseChange_counit (O := O) (A := A₀) _) hp
  have add : IsAddMonHom (e.hom ≫ j.hom) := inferInstance
  refine ⟨G, ab, act, e ≪≫ j, { toIsAddMonHom := add, smul_id_comp := fun c ↦ ?_ }⟩
  change (c • 𝟙 _) ≫ e.hom ≫ j.hom = c • e.hom ≫ j.hom
  rw [← Category.assoc, he.smul_id_comp, IsLinear.smul_comp]

end New.ModelDescent
