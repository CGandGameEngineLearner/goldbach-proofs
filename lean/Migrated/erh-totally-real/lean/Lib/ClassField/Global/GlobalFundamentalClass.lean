import Lib.ClassField.Global.FullIdeleCohomology

/-!
# Global fundamental class and local-to-global compatibility

For any finite Galois extension `L / K` of number fields, this file proves global class formation
for Mathlib's genuine idele class group `NumberField.IdeleClassGroup (𝓞 L) L` in native
continuous cohomology `New.H2`:

* `New.isTrivialH1_globalUnitsModule K L`: finite Galois Hilbert 90 (`H¹(Gal(L / K), Lˣ) = 0`).
* `New.fullIdeleIncl K L` and `New.ideleClassIncl K L`: canonical inclusions identifying
  `J_K ≃ J_L^G` and `C_K ≃ C_L^G`.
* `New.isTrivialH1_ideleClassModule K L`: vanishing of `H¹(Gal(L / K), C_L)` for every finite
  Galois extension `L / K`.
* `New.unitsToIdelesH2_injective K L`: global-to-idelic Albert–Brauer–Hasse–Noether injectivity
  `H²(Gal(L / K), Lˣ) ↪ H²(Gal(L / K), J_L)`.
* `New.card_H2_ideleClassModule_eq_of_isCyclic` and `New.finite_and_card_H2_ideleClassModule_le`:
  `#H²(Gal(L / K), C_L) = [L : K]` for cyclic extensions and `#H²(Gal(L / K), C_L) ≤ [L : K]` for
  all finite Galois extensions.
-/

noncomputable section

namespace New

open NumberField NumberField.InfinitePlace IsDedekindDomain Function Subgroup Cohomology
  DiscreteModule QZChar
open scoped NumberField.AdeleRing Pointwise

section GlobalH1AndABHN

set_option maxHeartbeats 250000

variable (K : Type) {L : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L] [IsGalois K L]

/-- **Finite Galois Hilbert 90:** `H¹(Gal(L / K), Lˣ) = 0`. -/
theorem isTrivialH1_globalUnitsModule :
    IsTrivialH1 (globalUnitsModule K L).ρ := by
  algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
  obtain ⟨res, hres⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(L/K),
      ∀ (g : Gal(Ω/K)) (x : L), algebraMap L Ω (φ g • x) = g • algebraMap L Ω x :=
    exists_galois_restrict _ _ (algebraMap L Ω) (by simp [← IsScalarTower.algebraMap_apply])
  have hres_surj : Surjective res := fun σ ↦ by
    let g : Gal(Ω/K) := σ.liftNormal Ω
    refine ⟨g, AlgEquiv.ext fun x ↦ (algebraMap L Ω).injective ?_⟩
    exact (hres g x).trans (AlgEquiv.liftNormal_commutes σ Ω x)
  have hker_eq : fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) =
      (res.toMonoidHom.ker : Subgroup Gal(Ω/K)) := by
    ext g
    simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, mem_fixingSubgroup_iff,
      Set.forall_mem_range, AlgEquiv.ext_iff, AlgEquiv.one_apply]
    refine forall_congr' fun x ↦ ?_
    rw [← hres g x, (algebraMap L Ω).injective.eq_iff]
    rfl
  have hker_closed : IsClosed ((res.toMonoidHom.ker : Subgroup Gal(Ω/K)) : Set Gal(Ω/K)) :=
    (isClosed_discrete ({(1 : Gal(L/K))} : Set Gal(L/K))).preimage res.continuous_toFun
  have hproL : IsProGalois (res.toMonoidHom.ker : Subgroup Gal(Ω/K)) L Ω :=
    IsProGalois.of_fixingSubgroup_eq (K := K) hker_eq
  intro f
  let embAdd : (globalUnitsModule K L).V →ₗ[ℤ] DiscreteUnits Ω :=
    (Units.map (algebraMap L Ω).toMonoidHom).toAdditive.toIntLinearMap
  let F : Z1 (unitsRep (Γ := Gal(Ω/K)) (Ω := Ω)) :=
    ⟨fun g ↦ embAdd (f.1 (res g)),
      (continuous_of_discreteTopology (α := Gal(L/K)) (f := fun σ ↦ embAdd (f.1 σ))).comp
        res.continuous_toFun,
      fun g₁ g₂ ↦ by
        dsimp only
        rw [map_mul, f.2.2, map_add]
        congr 1
        apply (Additive.toMul (α := Ωˣ)).injective
        apply Units.ext
        exact hres g₁ (Additive.toMul (α := Lˣ) (f.1 (res g₂))).val⟩
  obtain ⟨m, hm⟩ := hilbert90_unitsRep (Γ := Gal(Ω/K)) (K := K) (Ω := Ω) F
  have hm_fix : ∀ g : res.toMonoidHom.ker, g • (Additive.toMul m).val = (Additive.toMul m).val := by
    intro g
    have hf1 : f.1 1 = 0 := by have h1 := f.2.2 1 1; simp at h1; exact h1
    have hFg : F.1 g.1 = 0 := by
      change embAdd (f.1 (res g.1)) = 0
      rw [show res g.1 = 1 from g.2, hf1, map_zero]
    have heq : unitsRep g.1 m = m := sub_eq_zero.1 ((hm g.1).symm.trans hFg)
    exact congrArg (fun z : DiscreteUnits Ω ↦ (Additive.toMul z).val) heq
  obtain ⟨x, hx⟩ : (Additive.toMul m).val ∈ Set.range (algebraMap L Ω) :=
    hproL.isInvariant.isInvariant (Additive.toMul m).val hm_fix
  have hx0 : x ≠ 0 := fun h0 ↦ (Additive.toMul m).ne_zero (hx.symm.trans (h0 ▸ map_zero _))
  refine ⟨Additive.ofMul (Units.mk0 x hx0), fun σ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := hres_surj σ
  apply (Additive.toMul (α := Lˣ)).injective
  apply Units.ext
  apply (algebraMap L Ω).injective
  have h1 := congrArg (fun z : DiscreteUnits Ω ↦ (Additive.toMul z).val) (hm g)
  have h1' : algebraMap L Ω (Additive.toMul (α := Lˣ) (f.1 (res g))).val =
      (g • (Additive.toMul m).val) / (Additive.toMul m).val := by
    have hL : (Additive.toMul (F.1 g)).val =
        algebraMap L Ω (Additive.toMul (α := Lˣ) (f.1 (res g))).val := rfl
    have hR : (Additive.toMul (unitsRep g m - m)).val =
        (g • (Additive.toMul m).val) / (Additive.toMul m).val := by
      simp [div_eq_mul_inv]
    exact hL.symm.trans (h1.trans hR)
  rw [← hx, ← hres g x, ← map_div₀] at h1'
  refine h1'.trans ?_
  congr 1
  change res g • x / x = (res g x * x⁻¹)
  rw [div_eq_mul_inv]
  rfl

/-! ### Diagonal inclusions `J_K ↪ J_L` and `C_K ↪ C_L` and Galois invariants -/

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- Canonical continuous ring inclusion `(w.comap (algebraMap K L)).Completion →+* w.Completion`
extending `algebraMap K L` at an infinite place `w` of `L`. -/
def infCompletionIncl (w : InfinitePlace L) :
    (w.comap (algebraMap K L)).Completion →+* w.Completion :=
  have hiso : Isometry (WithAbs.map (w.comap (algebraMap K L)).1 w.1 (algebraMap K L)) :=
    AddMonoidHomClass.isometry_of_norm _ fun x ↦ by
      rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]
      rfl
  (AbsoluteValue.Completion.ofCompletion.comp <|
    UniformSpace.Completion.mapRingHom
      (WithAbs.map (w.comap (algebraMap K L)).1 w.1 (algebraMap K L)) hiso.continuous).comp
    AbsoluteValue.Completion.toCompletion

omit [NumberField K] [NumberField L] [IsGalois K L] in
@[fun_prop]
lemma continuous_infCompletionIncl (w : InfinitePlace L) :
    Continuous (infCompletionIncl K w) :=
  (AbsoluteValue.Completion.continuous_ofCompletion w.1).comp <|
    UniformSpace.Completion.continuous_map.comp
      (AbsoluteValue.Completion.continuous_toCompletion (w.comap (algebraMap K L)).1)

omit [NumberField K] [NumberField L] [IsGalois K L] in
lemma infCompletionIncl_coe (w : InfinitePlace L) (x : WithAbs (w.comap (algebraMap K L)).1) :
    infCompletionIncl K w (x : (w.comap (algebraMap K L)).Completion) =
      ((WithAbs.map (w.comap (algebraMap K L)).1 w.1 (algebraMap K L) x : WithAbs w.1) :
        w.Completion) := by
  apply AbsoluteValue.Completion.toCompletion_injective w.1
  simpa only [infCompletionIncl, RingHom.comp_apply,
    AbsoluteValue.Completion.toCompletion_ofCompletion, AbsoluteValue.Completion.toCompletion_coe]
    using UniformSpace.Completion.mapRingHom_coe
      (f := WithAbs.map (w.comap (algebraMap K L)).1 w.1 (algebraMap K L))
      (AddMonoidHomClass.isometry_of_norm _ fun _ ↦ by
        rw [WithAbs.norm_eq_apply_ofAbs, WithAbs.norm_eq_apply_ofAbs]; rfl).continuous x

/-- Canonical embedding `InfiniteAdeleRing K →+* InfiniteAdeleRing L`. -/
def infAdeleIncl (L : Type) [Field L] [NumberField L] [Algebra K L] :
    InfiniteAdeleRing K →+* InfiniteAdeleRing L where
  toFun a w := infCompletionIncl K w (a (w.comap (algebraMap K L)))
  map_one' := funext fun _ ↦ map_one _
  map_mul' _ _ := funext fun _ ↦ map_mul _ _ _
  map_zero' := funext fun _ ↦ map_zero _
  map_add' _ _ := funext fun _ ↦ map_add _ _ _

omit [NumberField K] [IsGalois K L] in
lemma infAdeleIncl_algebraMap (x : K) :
    infAdeleIncl K L (algebraMap K (InfiniteAdeleRing K) x) =
      algebraMap L (InfiniteAdeleRing L) (algebraMap K L x) := by
  funext w
  exact infCompletionIncl_coe K w (WithAbs.toAbs (w.comap (algebraMap K L)).1 x)

/-- Canonical embedding `IdeleGroup (𝓞 K) K →* IdeleGroup (𝓞 L) L`. -/
def fullIdeleIncl (L : Type) [Field L] [NumberField L] [Algebra K L] :
    IdeleGroup (𝓞 K) K →* IdeleGroup (𝓞 L) L :=
  Units.map (RingHom.prodMap (infAdeleIncl K L) (finAdeleIncl K L)).toMonoidHom

omit [IsGalois K L] in
lemma fullIdeleIncl_unitEmbedding (x : Kˣ) :
    fullIdeleIncl K L (IdeleGroup.unitEmbedding (𝓞 K) K x) =
      IdeleGroup.unitEmbedding (𝓞 L) L (Units.map (algebraMap K L).toMonoidHom x) := by
  apply Units.ext
  apply Prod.ext
  · exact infAdeleIncl_algebraMap K x.val
  · exact adeleMap_algebraMap (algebraMap K L) x.val

lemma fullIdeleIncl_injective : Injective (fullIdeleIncl K L) := by
  intro a b hab
  apply Units.ext
  apply Prod.ext
  · funext v
    obtain ⟨w, hw⟩ := exists_infPlace_above K (L := L) v
    have h1 := congrFun (congrArg (fun z : IdeleGroup (𝓞 L) L ↦ z.val.1) hab) w
    change infCompletionIncl K w (a.val.1 (w.comap (algebraMap K L))) =
      infCompletionIncl K w (b.val.1 (w.comap (algebraMap K L))) at h1
    have h2 := (infCompletionIncl K w).injective h1
    cases hw; exact h2
  · apply Subtype.ext; funext v
    obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    have h1 := congrArg (fun z : IdeleGroup (𝓞 L) L ↦ z.val.2 w) hab
    change finAdeleIncl K L a.val.2 w = finAdeleIncl K L b.val.2 w at h1
    rw [adeleMap_apply (algebraMap K L) hw, adeleMap_apply (algebraMap K L) hw] at h1
    exact (locMap (algebraMap K L) hw).injective h1

omit [IsGalois K L] in
lemma fullIdeleAut_fullIdeleIncl (σ : Gal(L/K)) (a : IdeleGroup (𝓞 K) K) :
    fullIdeleAut K σ (fullIdeleIncl K L a) = fullIdeleIncl K L a := by
  apply Units.ext
  apply Prod.ext
  · funext w
    have hbelow : (w.comap σ.toRingHom).comap (algebraMap K L) = w.comap (algebraMap K L) := by
      rw [← InfinitePlace.comap_comp]
      congr 1; ext r; exact σ.commutes r
    change infTransferHom K σ w
        (infCompletionIncl K (w.comap σ.toRingHom)
          (a.val.1 ((w.comap σ.toRingHom).comap (algebraMap K L)))) =
      infCompletionIncl K w (a.val.1 (w.comap (algebraMap K L)))
    have haux : ∀ (v' : InfinitePlace K) (hv' : v' = w.comap (algebraMap K L))
        (f : v'.Completion →+* (w.comap σ.toRingHom).Completion) (hf : Continuous f)
        (hcoe : ∀ y : WithAbs v'.1, f y =
          ((WithAbs.map v'.1 (w.comap σ.toRingHom).1 (algebraMap K L) y : _) :
            (w.comap σ.toRingHom).Completion))
        (z : (w.comap (algebraMap K L)).Completion),
        infTransferHom K σ w (f (hv'.symm ▸ z)) = infCompletionIncl K w z := by
      rintro _ rfl f hf hcoe z
      have hfun : (infTransferHom K σ w).comp f = infCompletionIncl K w := by
        apply DFunLike.ext'
        refine AbsoluteValue.Completion.ext
          ((continuous_infTransferHom K σ w).comp hf)
          (continuous_infCompletionIncl K w) fun y ↦ ?_
        rw [RingHom.comp_apply, hcoe y, infTransferHom_coe, infCompletionIncl_coe]
        congr 1
        apply (WithAbs.equiv w.1).injective
        change σ (algebraMap K L y.ofAbs) = algebraMap K L y.ofAbs
        exact σ.commutes y.ofAbs
      exact RingHom.congr_fun hfun z
    have harg : a.val.1 ((w.comap σ.toRingHom).comap (algebraMap K L)) =
        hbelow.symm ▸ a.val.1 (w.comap (algebraMap K L)) := by
      have h1 : ∀ (u : InfinitePlace K) (h : u = w.comap (algebraMap K L)),
          a.val.1 u = h.symm ▸ a.val.1 (w.comap (algebraMap K L)) := by rintro _ rfl; rfl
      exact h1 _ hbelow
    rw [harg]
    exact haux _ hbelow (infCompletionIncl K (w.comap σ.toRingHom))
      (continuous_infCompletionIncl K (w.comap σ.toRingHom))
      (infCompletionIncl_coe K (w.comap σ.toRingHom)) _
  · apply Subtype.ext; funext w
    change adeleMap σ.toRingHom (finAdeleIncl K L a.val.2) w = finAdeleIncl K L a.val.2 w
    rw [adeleMap_apply σ.toRingHom rfl, adeleMap_apply (algebraMap K L) rfl,
      adeleMap_apply (algebraMap K L) rfl]
    have hbelow : FinPlace.comap (algebraMap K L) (FinPlace.comap σ.toRingHom w) =
        FinPlace.comap (algebraMap K L) w := by
      ext1
      change (w.asIdeal.comap (RingOfIntegers.mapRingHom σ.toRingHom)).comap
          (RingOfIntegers.mapRingHom (algebraMap K L)) =
        w.asIdeal.comap (RingOfIntegers.mapRingHom (algebraMap K L))
      rw [Ideal.comap_comap]
      congr 1; ext r; exact σ.commutes r
    have haux : ∀ (v' : FinPlace K) (hv' : v' = FinPlace.below K w)
        (hl : FinPlace.comap (algebraMap K L) (FinPlace.comap σ.toRingHom w) = v'),
        locMap σ.toRingHom rfl (locMap (algebraMap K L) hl (a.val.2 v')) =
          locMap (algebraMap K L) rfl (a.val.2 (FinPlace.below K w)) := by
      rintro _ rfl hl
      have hfun : (locMap σ.toRingHom rfl).comp (locMap (algebraMap K L) hl) =
          locMap (algebraMap K L) rfl :=
        RingHom.ext <| ((FinPlace.below K w).denseRange_algebraMap K).eq (fun r ↦ by
          change locMap σ.toRingHom rfl (locMap (algebraMap K L) hl (algebraMap K _ r)) =
            locMap (algebraMap K L) rfl (algebraMap K _ r)
          rw [locMap_algebraMap, locMap_algebraMap, locMap_algebraMap]
          congr 1; exact σ.commutes r)
          ((continuous_locMap _ _).comp (continuous_locMap _ _)) (continuous_locMap _ _)
      exact RingHom.congr_fun hfun (a.val.2 (FinPlace.below K w))
    exact haux _ hbelow rfl

/-- Canonical homomorphism `IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 L) L`. -/
def ideleClassIncl (L : Type) [Field L] [NumberField L] [Algebra K L] :
    IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 L) L :=
  QuotientGroup.map (IdeleGroup.principalSubgroup (𝓞 K) K) (IdeleGroup.principalSubgroup (𝓞 L) L)
    (fullIdeleIncl K L) fun _ ⟨x, hx⟩ ↦
      ⟨Units.map (algebraMap K L).toMonoidHom x, by rw [← hx, fullIdeleIncl_unitEmbedding]⟩

omit [IsGalois K L] in
lemma ideleClassAut_ideleClassIncl (σ : Gal(L/K)) (z : IdeleClassGroup (𝓞 K) K) :
    ideleClassAut K σ (ideleClassIncl K L z) = ideleClassIncl K L z := by
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ z
  change QuotientGroup.mk (fullIdeleAut K σ (fullIdeleIncl K L a)) =
    QuotientGroup.mk (fullIdeleIncl K L a)
  rw [fullIdeleAut_fullIdeleIncl]

/-- `ideleClassIncl K L : IdeleClassGroup (𝓞 K) K →* IdeleClassGroup (𝓞 L) L` is injective. -/
theorem ideleClassIncl_injective : Injective (ideleClassIncl K L) := by
  rw [injective_iff_map_eq_one]
  intro z hz
  obtain ⟨a, rfl⟩ := QuotientGroup.mk'_surjective _ z
  change QuotientGroup.mk (s := IdeleGroup.principalSubgroup (𝓞 L) L) (fullIdeleIncl K L a) = 1 at hz
  obtain ⟨y, hy⟩ := (QuotientGroup.eq_one_iff _).1 hz
  have hy_fix : ∀ σ : Gal(L/K), σ y.val = y.val := fun σ ↦ by
    have h1 : IdeleGroup.unitEmbedding (𝓞 L) L (Units.map σ.toRingHom.toMonoidHom y) =
        IdeleGroup.unitEmbedding (𝓞 L) L y := by
      rw [← fullIdeleAut_unitEmbedding K σ y, hy, fullIdeleAut_fullIdeleIncl]
    have h2 := congrArg (fun u : IdeleGroup (𝓞 L) L ↦ u.val.2) h1
    exact (algebraMap L (𝔸f L)).injective h2
  obtain ⟨x, hx⟩ : y.val ∈ Set.range (algebraMap K L) := by
    have hmem : y.val ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) := fun σ ↦ hy_fix σ.1
    rw [IsGalois.fixedField_top] at hmem
    exact hmem
  have hx0 : x ≠ 0 := fun h0 ↦ y.ne_zero (hx.symm.trans (h0 ▸ map_zero _))
  have ha : IdeleGroup.unitEmbedding (𝓞 K) K (Units.mk0 x hx0) = a := by
    apply fullIdeleIncl_injective K (L := L)
    rw [fullIdeleIncl_unitEmbedding, ← hy]
    congr 1; apply Units.ext; exact hx
  exact (QuotientGroup.eq_one_iff _).2 ⟨Units.mk0 x hx0, ha⟩

omit [NumberField K] in
/-- Every real number (viewed in `ℂ`) lies in the range of `extensionEmbedding v`. -/
private lemma ofReal_mem_range_extensionEmbedding (v : InfinitePlace K) (r : ℝ) :
    (r : ℂ) ∈ Set.range (InfinitePlace.Completion.extensionEmbedding v) := by
  have hclosed : IsClosed (Set.range (InfinitePlace.Completion.extensionEmbedding v)) :=
    (InfinitePlace.Completion.isometry_extensionEmbedding v).isUniformInducing.isComplete_range.isClosed
  have hr_clos : (r : ℂ) ∈ closure (Set.range fun q : ℚ ↦ ((q : ℝ) : ℂ)) :=
    map_mem_closure Complex.continuous_ofReal (Rat.denseRange_cast r)
      (Set.mapsTo_range_iff.2 fun q ↦ ⟨q, rfl⟩)
  refine closure_minimal ?_ hclosed hr_clos
  rintro _ ⟨q, rfl⟩
  exact ⟨(q : v.Completion), by simp⟩

omit [NumberField K] [NumberField L] [IsGalois K L] in
/-- For any infinite place `w` of `L` over `v = w.comap (algebraMap K L)`, the composite
`extensionEmbedding w ∘ infCompletionIncl K w` is either `extensionEmbedding v` or its conjugate. -/
lemma extensionEmbedding_comp_infCompletionIncl (w : InfinitePlace L) :
    (InfinitePlace.Completion.extensionEmbedding w).comp (infCompletionIncl K w) =
      InfinitePlace.Completion.extensionEmbedding (w.comap (algebraMap K L)) ∨
    (InfinitePlace.Completion.extensionEmbedding w).comp (infCompletionIncl K w) =
      (starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding (w.comap (algebraMap K L))) := by
  let v := w.comap (algebraMap K L)
  have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) = InfinitePlace.mk v.embedding := by
    rw [InfinitePlace.mk_embedding]
    conv_rhs => change w.comap (algebraMap K L); rw [← InfinitePlace.mk_embedding w]
    exact (InfinitePlace.comap_mk _ _).symm
  rcases InfinitePlace.mk_eq_iff.1 hmk with heq | hconj
  · left
    apply DFunLike.ext'
    exact AbsoluteValue.Completion.ext
      ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
        (continuous_infCompletionIncl K w))
      (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous fun y ↦ by
        rw [RingHom.comp_apply, infCompletionIncl_coe,
          InfinitePlace.Completion.extensionEmbedding_coe,
          InfinitePlace.Completion.extensionEmbedding_coe]
        exact RingHom.congr_fun heq y.ofAbs
  · right
    apply DFunLike.ext'
    exact AbsoluteValue.Completion.ext
      ((InfinitePlace.Completion.isometry_extensionEmbedding w).continuous.comp
        (continuous_infCompletionIncl K w))
      (Complex.continuous_conj.comp (InfinitePlace.Completion.isometry_extensionEmbedding v).continuous)
      fun y ↦ by
        rw [RingHom.comp_apply, RingHom.comp_apply, infCompletionIncl_coe,
          InfinitePlace.Completion.extensionEmbedding_coe,
          InfinitePlace.Completion.extensionEmbedding_coe]
        have h1 := RingHom.congr_fun hconj y.ofAbs
        change star (w.embedding (algebraMap K L y.ofAbs)) = v.embedding y.ofAbs at h1
        change w.embedding (algebraMap K L y.ofAbs) = star (v.embedding y.ofAbs)
        rw [← h1, star_star]

/-- Every element of `w.Completion` fixed by `infDecompGal K w` lies in the image of
`infCompletionIncl K w`. -/
lemma exists_infCompletionIncl_eq_of_fixed (w : InfinitePlace L) {z : w.Completion}
    (hz : ∀ σ : infDecompGal K w, infCompletionHom K σ z = z) :
    ∃ x : (w.comap (algebraMap K L)).Completion, infCompletionIncl K w x = z := by
  let v := w.comap (algebraMap K L)
  by_cases hvc : v.IsComplex
  · rcases extensionEmbedding_comp_infCompletionIncl K w with hEq | hConj
    · obtain ⟨x, hx⟩ := InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex hvc
        (InfinitePlace.Completion.extensionEmbedding w z)
      refine ⟨x, (InfinitePlace.Completion.isometry_extensionEmbedding w).injective ?_⟩
      exact (RingHom.congr_fun hEq x).trans hx
    · obtain ⟨x, hx⟩ := InfinitePlace.Completion.surjective_extensionEmbedding_of_isComplex hvc
        (star (InfinitePlace.Completion.extensionEmbedding w z))
      refine ⟨x, (InfinitePlace.Completion.isometry_extensionEmbedding w).injective ?_⟩
      exact (RingHom.congr_fun hConj x).trans (by rw [RingHom.comp_apply, hx]; exact star_star _)
  · have hv_real : v.IsReal := InfinitePlace.not_isComplex_iff_isReal.1 hvc
    have him : (InfinitePlace.Completion.extensionEmbedding w z).im = 0 := by
      by_cases hwc : w.IsComplex
      · obtain ⟨c, hc_ne, _⟩ :=
          exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hwc hv_real
        have h1 := extensionEmbedding_infCompletionHom_of_ne_one K hc_ne z
        rw [hz c] at h1
        exact Complex.conj_eq_iff_im.1 h1.symm
      · have hw_real : w.IsReal := InfinitePlace.not_isComplex_iff_isReal.1 hwc
        have hconj : (starRingEnd ℂ).comp (InfinitePlace.Completion.extensionEmbedding w) =
            InfinitePlace.Completion.extensionEmbedding w := by
          apply DFunLike.ext'
          exact AbsoluteValue.Completion.ext
            (Complex.continuous_conj.comp (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous)
            (InfinitePlace.Completion.isometry_extensionEmbedding w).continuous fun y ↦ by
              rw [RingHom.comp_apply, InfinitePlace.Completion.extensionEmbedding_coe]
              exact RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw_real))
                y.ofAbs
        exact Complex.conj_eq_iff_im.1 (RingHom.congr_fun hconj z)
    obtain ⟨x, hx⟩ := ofReal_mem_range_extensionEmbedding K v
      (InfinitePlace.Completion.extensionEmbedding w z).re
    refine ⟨x, (InfinitePlace.Completion.isometry_extensionEmbedding w).injective ?_⟩
    have hz_re : ((InfinitePlace.Completion.extensionEmbedding w z).re : ℂ) =
        InfinitePlace.Completion.extensionEmbedding w z := Complex.ext (by simp) (by simp [him])
    rcases extensionEmbedding_comp_infCompletionIncl K w with hEq | hConj
    · exact (RingHom.congr_fun hEq x).trans (hx.trans hz_re)
    · exact (RingHom.congr_fun hConj x).trans (by
        rw [RingHom.comp_apply, hx, Complex.conj_ofReal, hz_re])

/-- Every `Gal(L / K)`-invariant full idele of `L` lies in the image of `fullIdeleIncl K L`. -/
theorem fullIdeleIncl_surjective_H0 (a : (fullIdeleModule K L).H0) :
    ∃ a₀ : IdeleGroup (𝓞 K) K, fullIdeleIncl K L a₀ = Additive.toMul a.1 := by
  have hex_inf (v : InfinitePlace K) :
      ∃ u : v.Completionˣ, ∀ (w : InfinitePlace L) (hw : w.comap (algebraMap K L) = v),
        infCompletionIncl K w (hw.symm ▸ u.val) =
          (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.1 w := by
    obtain ⟨w₀, hw₀⟩ := exists_infPlace_above K (L := L) v
    have hfix_w₀ : ∀ σ : infDecompGal K w₀,
        infCompletionHom K σ ((Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.1 w₀) =
          (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.1 w₀ := fun σ ↦ by
      have h1 := congrArg (fun z : (fullIdeleModule K L).V ↦
        (Additive.toMul (α := w₀.Completionˣ) (fullIdeleProjInf K w₀ z)).val) (a.2 σ.1)
      rw [fullIdeleProjInf_equivariant] at h1
      exact h1
    obtain ⟨x₀, hx₀⟩ := exists_infCompletionIncl_eq_of_fixed K w₀ hfix_w₀
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have ha_ne : (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.1 w₀ ≠ 0 := by
        have := congrFun (congrArg Prod.fst (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val_inv) w₀
        exact left_ne_zero_of_mul_eq_one this
      exact ha_ne (hx₀.symm.trans (h0 ▸ map_zero _))
    refine ⟨hw₀ ▸ Units.mk0 x₀ hx₀_ne, fun w hw ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := exists_infPlace_comap_eq K (hw.trans hw₀.symm)
    have ha_τ := congrFun (congrArg (fun z : (fullIdeleModule K L).V ↦
      (Additive.toMul (α := IdeleGroup (𝓞 L) L) z).val.1) (a.2 τ)) w
    change infTransferHom K τ w ((Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.1 (w.comap τ.toRingHom)) =
      (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.1 w at ha_τ
    rw [← ha_τ]
    have hval_u0 : (hw₀ ▸ Units.mk0 x₀ hx₀_ne : v.Completionˣ).val = (hw₀ ▸ x₀ : v.Completion) := by
      cases hw₀; rfl
    rw [hval_u0]
    have harg : (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.1 (w.comap τ.toRingHom) =
        hτ.symm ▸ (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.1 w₀ := by
      have h1 : ∀ (u : InfinitePlace L) (h : u = w₀),
          (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.1 u =
            h.symm ▸ (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.1 w₀ := by rintro _ rfl; rfl
      exact h1 _ hτ
    rw [harg, ← hx₀]
    have hstep : ∀ (u : InfinitePlace L) (hu : u = w.comap τ.toRingHom)
        (hu_v : u.comap (algebraMap K L) = v) (y : (u.comap (algebraMap K L)).Completion),
        infCompletionIncl K w (hw.symm ▸ (hu_v ▸ y)) =
          infTransferHom K τ w (hu ▸ infCompletionIncl K u y) := by
      rintro _ rfl hu_v y
      have heq_v : (w.comap τ.toRingHom).comap (algebraMap K L) = w.comap (algebraMap K L) :=
        hu_v.trans hw.symm
      have hcast : (hw.symm ▸ (hu_v ▸ y) : (w.comap (algebraMap K L)).Completion) =
          heq_v ▸ y := by
        cases hw; rfl
      rw [hcast]
      have haux2 : ∀ (v₁ : InfinitePlace K) (hv₁ : v₁ = w.comap (algebraMap K L))
          (g₁ : v₁.Completion →+* (w.comap τ.toRingHom).Completion) (hg₁ : Continuous g₁)
          (hc₁ : ∀ t : WithAbs v₁.1, g₁ t =
            ((WithAbs.map v₁.1 (w.comap τ.toRingHom).1 (algebraMap K L) t : _) :
              (w.comap τ.toRingHom).Completion))
          (z : v₁.Completion),
          infCompletionIncl K w (hv₁ ▸ z) = infTransferHom K τ w (g₁ z) := by
        rintro _ rfl g₁ hg₁ hc₁ z
        have hEq : infCompletionIncl K w = (infTransferHom K τ w).comp g₁ := by
          apply DFunLike.ext'
          refine AbsoluteValue.Completion.ext (continuous_infCompletionIncl K w)
            ((continuous_infTransferHom K τ w).comp hg₁) fun t ↦ ?_
          rw [infCompletionIncl_coe, RingHom.comp_apply, hc₁ t, infTransferHom_coe]
          congr 1; apply (WithAbs.equiv w.1).injective
          exact (τ.commutes t.ofAbs).symm
        exact RingHom.congr_fun hEq z
      exact haux2 ((w.comap τ.toRingHom).comap (algebraMap K L)) heq_v
        (infCompletionIncl K (w.comap τ.toRingHom)) (continuous_infCompletionIncl K _)
        (infCompletionIncl_coe K _) y
    exact hstep w₀ hτ.symm hw₀ x₀
  choose aInf haInf using hex_inf
  have hex_fin (v : FinPlace K) :
      ∃ u : (LocField v)ˣ, ∀ (w : FinPlace L) (hw : w.below K = v),
        locMap (algebraMap K L) hw u.val =
          (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.2 w := by
    obtain ⟨w₀, hw₀⟩ := FinPlace.comap_surjective (algebraMap K L) v
    have hfix_w₀ : ∀ σ : finDecompGal K w₀,
        finCompletionHom K σ ((Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.2 w₀) =
          (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.2 w₀ := fun σ ↦ by
      have h1 := congrArg (fun z : (fullIdeleModule K L).V ↦
        (Additive.toMul (α := (LocField w₀)ˣ) (fullIdeleProjFin K w₀ z)).val) (a.2 σ.1)
      rw [fullIdeleProjFin_equivariant] at h1
      exact h1
    obtain ⟨x₀, hx₀⟩ := exists_locMap_eq_of_forall_finCompletionHom_eq K w₀ hfix_w₀
    have hx₀_ne : x₀ ≠ 0 := fun h0 ↦ by
      have ha_ne : (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.2 w₀ ≠ 0 := by
        have := congrArg (fun f : 𝔸f L ↦ f w₀)
          (congrArg Prod.snd (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val_inv)
        exact left_ne_zero_of_mul_eq_one this
      exact ha_ne (hx₀.symm.trans (h0 ▸ map_zero _))
    refine ⟨hw₀ ▸ Units.mk0 x₀ hx₀_ne, fun w hw ↦ ?_⟩
    obtain ⟨τ, hτ⟩ := exists_finPlace_comap_eq K (hw.trans hw₀.symm)
    have ha_τ := congrArg (fun z : (fullIdeleModule K L).V ↦
      (Additive.toMul (α := IdeleGroup (𝓞 L) L) z).val.2 w) (a.2 τ)
    change adeleMap τ.toRingHom (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.2 w =
      (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1).val.2 w at ha_τ
    rw [← ha_τ, adeleMap_apply τ.toRingHom hτ, ← hx₀]
    have hval_u : (hw₀ ▸ Units.mk0 x₀ hx₀_ne : (LocField v)ˣ).val = (hw₀ ▸ x₀ : LocField v) := by
      subst hw₀; rfl
    rw [hval_u]
    have haux : ∀ (v' : FinPlace K) (hv' : v' = w₀.below K) (hw' : w.below K = v')
        (z₀ : LocField (w₀.below K)),
        locMap (algebraMap K L) hw' (hv'.symm ▸ z₀) =
          locMap τ.toRingHom hτ (locMap (algebraMap K L) rfl z₀) := by
      rintro _ rfl hw' z₀
      have hEq : locMap (algebraMap K L) hw' =
          (locMap τ.toRingHom hτ).comp (locMap (algebraMap K L) rfl) :=
        RingHom.ext <| ((w₀.below K).denseRange_algebraMap K).eq (fun r ↦ by
          change locMap (algebraMap K L) hw' (algebraMap K _ r) =
            locMap τ.toRingHom hτ (locMap (algebraMap K L) rfl (algebraMap K _ r))
          rw [locMap_algebraMap, locMap_algebraMap, locMap_algebraMap]
          congr 1; exact (τ.commutes r).symm)
          (continuous_locMap _ _) ((continuous_locMap _ _).comp (continuous_locMap _ _))
      exact RingHom.congr_fun hEq z₀
    exact haux v hw₀.symm hw x₀
  choose aFin haFin using hex_fin
  have haFin_unit : ∀ᶠ v : FinPlace K in Filter.cofinite, Valued.v (aFin v).val = 1 := by
    have hfinL := finite_setOf_valued_val_ne_one
      (Units.map (MonoidHom.snd (InfiniteAdeleRing L) (𝔸f L))
        (Additive.toMul (α := IdeleGroup (𝓞 L) L) a.1))
    rw [Filter.eventually_cofinite]
    refine (hfinL.image (FinPlace.below K)).subset fun v hv ↦ ?_
    obtain ⟨w, hw⟩ := FinPlace.comap_surjective (algebraMap K L) v
    refine ⟨w, ?_, hw⟩
    intro h1
    apply hv
    have hloc := haFin v w hw
    obtain ⟨e, he, hpow⟩ := exists_v_locMap_eq_pow (algebraMap K L) hw
    have hpow1 : Valued.v (aFin v).val ^ e = 1 := by
      rw [← hpow, hloc]
      exact h1
    have hlog := congrArg WithZero.log hpow1
    have hne0 : Valued.v (aFin v).val ≠ 0 := (Valuation.ne_zero_iff Valued.v).2 (aFin v).ne_zero
    rw [← WithZero.exp_log hne0, ← WithZero.exp_nsmul, WithZero.log_exp, WithZero.log_one] at hlog
    have hlog0 : (Valued.v (aFin v).val).log = 0 := by
      have : (e : ℤ) * (Valued.v (aFin v).val).log = 0 := by simpa [nsmul_eq_mul] using hlog
      exact (mul_eq_zero.1 this).resolve_left (Int.natCast_ne_zero.2 he)
    rw [← WithZero.exp_log hne0, hlog0, WithZero.exp_zero]
  let aInfU : (InfiniteAdeleRing K)ˣ := MulEquiv.piUnits.symm aInf
  let fVal : 𝔸f K := ⟨fun v ↦ (aFin v).val, haFin_unit.mono fun _ hv ↦ hv.le⟩
  let fInv : 𝔸f K := ⟨fun v ↦ (aFin v)⁻¹.val, haFin_unit.mono fun v hv ↦ by
    change Valued.v (aFin v)⁻¹.val ≤ 1
    rw [Units.val_inv_eq_inv_val, map_inv₀, hv, inv_one]⟩
  let aFinU : (𝔸f K)ˣ :=
    { val := fVal
      inv := fInv
      val_inv := Subtype.ext <| funext fun v ↦ (aFin v).val_inv
      inv_val := Subtype.ext <| funext fun v ↦ (aFin v).inv_val }
  let a₀ : IdeleGroup (𝓞 K) K := MulEquiv.prodUnits.symm (aInfU, aFinU)
  refine ⟨a₀, Units.ext <| Prod.ext ?_ ?_⟩
  · funext w
    exact haInf (w.comap (algebraMap K L)) w rfl
  · apply Subtype.ext; funext w
    change finAdeleIncl K L fVal w = _
    rw [adeleMap_apply (algebraMap K L) rfl]
    exact haFin (FinPlace.below K w) w rfl

/-- Every `Gal(L / K)`-invariant idele class of `L` lies in the image of `ideleClassIncl K L`. -/
theorem ideleClassIncl_surjective_H0 (c : (ideleClassModule K L).H0) :
    ∃ c₀ : IdeleClassGroup (𝓞 K) K, ideleClassIncl K L c₀ = Additive.toMul c.1 := by
  obtain ⟨a, ha⟩ := fullIdeleToClass_surjective K c.1
  have hex_f (σ : Gal(L/K)) : ∃ u : (globalUnitsModule K L).V,
      globalUnitsToIdele K L u = (fullIdeleModule K L).ρ σ a - a := by
    refine (exact_globalUnitsToIdele_fullIdeleToClass K _).1 ?_
    rw [map_sub, fullIdeleToClass_equivariant, ha, c.2 σ, sub_self]
  choose f hf using hex_f
  let fZ1 : Z1 (globalUnitsModule K L).ρ :=
    ⟨f, continuous_of_discreteTopology, fun σ τ ↦ globalUnitsToIdele_injective K (by
      rw [map_add, globalUnitsToIdele_equivariant, hf, hf, hf, map_sub, ← mul_apply_eq_comp, ← map_mul]
      abel)⟩
  obtain ⟨u₀, hu₀⟩ := isTrivialH1_globalUnitsModule K fZ1
  let a' : (fullIdeleModule K L).V := a - globalUnitsToIdele K L u₀
  have ha'_inv : ∀ σ : Gal(L/K), (fullIdeleModule K L).ρ σ a' = a' := fun σ ↦ by
    dsimp only [a']
    rw [map_sub, ← globalUnitsToIdele_equivariant]
    have h1 : (fullIdeleModule K L).ρ σ a - a =
        globalUnitsToIdele K L ((globalUnitsModule K L).ρ σ u₀) - globalUnitsToIdele K L u₀ := by
      rw [← map_sub, ← hu₀ σ, hf σ]
    exact sub_eq_zero.1 (by rw [sub_sub_sub_comm]; exact sub_eq_zero.2 h1)
  obtain ⟨a₀, ha₀⟩ := fullIdeleIncl_surjective_H0 K ⟨a', ha'_inv⟩
  refine ⟨QuotientGroup.mk a₀, ?_⟩
  change QuotientGroup.mk (fullIdeleIncl K L a₀) = Additive.toMul c.1
  rw [ha₀]
  have hc' : fullIdeleToClass K L a' = c.1 := by
    dsimp only [a']
    rw [map_sub, ha, (exact_globalUnitsToIdele_fullIdeleToClass K _).2 ⟨u₀, rfl⟩, sub_zero]
  exact congrArg (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)) hc'

/-- The equivariant morphism `globalUnitsModule K L → fullIdeleModule K L`. -/
def globalUnitsToIdeleHom (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    (globalUnitsModule K L).Hom (fullIdeleModule K L) :=
  ⟨globalUnitsToIdele K L, fun σ ↦ LinearMap.ext (globalUnitsToIdele_equivariant K σ)⟩

/-- The equivariant morphism `fullIdeleModule K L → ideleClassModule K L`. -/
def fullIdeleToClassHom (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    (fullIdeleModule K L).Hom (ideleClassModule K L) :=
  ⟨fullIdeleToClass K L, fun σ ↦ LinearMap.ext (fullIdeleToClass_equivariant K σ)⟩

/-- The short exact sequence `0 → Lˣ → J_L → C_L → 0` of discrete `Gal(L / K)`-modules. -/
theorem isShortExact_globalUnits_fullIdele_ideleClass :
    (globalUnitsModule K L).IsShortExact (globalUnitsToIdeleHom K L) (fullIdeleToClassHom K L) :=
  ⟨globalUnitsToIdele_injective K, exact_globalUnitsToIdele_fullIdeleToClass K,
    fullIdeleToClass_surjective K⟩

/-- The map `H²(Gal(L / K), Lˣ) →+ H²(Gal(L / K), J_L)` induced by `globalUnitsToIdele`. -/
def unitsToIdelesH2 (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    (globalUnitsModule K L).H2 →+ (fullIdeleModule K L).H2 :=
  (globalUnitsToIdeleHom K L).mapH2

/-- The map `H²(Gal(L / K), J_L) →+ H²(Gal(L / K), C_L)` induced by `fullIdeleToClass`. -/
def idelesToClassesH2 (L : Type) [Field L] [NumberField L] [Algebra K L] [IsGalois K L] :
    (fullIdeleModule K L).H2 →+ (ideleClassModule K L).H2 :=
  (fullIdeleToClassHom K L).mapH2

/-- Exactness `H²(G, Lˣ) → H²(G, J_L) → H²(G, C_L)` for every finite Galois `L / K`. -/
theorem exact_unitsToIdelesH2_idelesToClassesH2 :
    Exact (unitsToIdelesH2 K L) (idelesToClassesH2 K L) :=
  DiscreteModule.exact_mapH2_of_isShortExact (isShortExact_globalUnits_fullIdele_ideleClass K)

/-- For a cyclic extension `L / K`, `unitsToIdelesH2 : H²(Gal(L / K), Lˣ) →+ H²(Gal(L / K), J_L)`
is injective (Hasse's norm theorem!). -/
theorem unitsToIdelesH2_injective_of_isCyclic [hcyc : IsCyclic Gal(L/K)] :
    Injective (unitsToIdelesH2 K L) := by
  let : Fintype Gal(L/K) := Fintype.ofFinite _
  obtain ⟨σ₀, hσ₀⟩ := hcyc.exists_generator
  let χ : QZChar Gal(L/K) := DiscreteModule.generatorChar hσ₀
  rw [injective_iff_map_eq_zero]
  intro α hα
  obtain ⟨u, rfl⟩ := DiscreteModule.cyclicClass_surjective_of_isCyclic (globalUnitsModule K L).ρ hσ₀ α
  -- `u ∈ (Lˣ)^G` comes from some `x ∈ Kˣ`.
  obtain ⟨x, hx⟩ : (Additive.toMul (α := Lˣ) u.1).val ∈ Set.range (algebraMap K L) := by
    have hmem : (Additive.toMul (α := Lˣ) u.1).val ∈ IntermediateField.fixedField (⊤ : Subgroup Gal(L/K)) :=
      fun σ ↦ congrArg (fun z : (globalUnitsModule K L).V ↦ (Additive.toMul (α := Lˣ) z).val) (u.2 σ.1)
    rw [IsGalois.fixedField_top] at hmem
    exact hmem
  have hx0 : x ≠ 0 := fun h0 ↦ (Additive.toMul (α := Lˣ) u.1).ne_zero (hx.symm.trans (h0 ▸ map_zero _))
  let xU : Kˣ := Units.mk0 x hx0
  have hu_eq : u.1 = Additive.ofMul (Units.map (algebraMap K L).toMonoidHom xU) := by
    apply (Additive.toMul (α := Lˣ)).injective; apply Units.ext; exact hx.symm
  -- Apply `New.hasse_norm` to `xU`!
  have hloc (v : FinPlace K) :
      algebraMap K (LocField v) xU ∈ closure
        (Set.range fun y : L ↦ algebraMap K (LocField v) (Algebra.norm K y)) := by
    -- Embed `K ⊆ L ⊆ Ω` and show `abelianLift (comap res χ) (artinAt v xU) = 1`.
    algebraize [Ω.fieldEmb L, (Ω.fieldEmb L).comp (algebraMap K L)]
    obtain ⟨res, hres⟩ : ∃ φ : Gal(Ω/K) →ₜ* Gal(L/K),
        ∀ (g : Gal(Ω/K)) (y : L), algebraMap L Ω (φ g • y) = g • algebraMap L Ω y :=
      exists_galois_restrict _ _ (algebraMap L Ω) (by simp [← IsScalarTower.algebraMap_apply])
    have hker_eq : fixingSubgroup Gal(Ω/K) (Set.range (algebraMap L Ω)) =
        (res.toMonoidHom.ker : Subgroup Gal(Ω/K)) := by
      ext g
      simp only [MonoidHom.mem_ker, ContinuousMonoidHom.coe_toMonoidHom, mem_fixingSubgroup_iff,
        Set.forall_mem_range, AlgEquiv.ext_iff, AlgEquiv.one_apply]
      refine forall_congr' fun y ↦ ?_
      rw [← hres g y, (algebraMap L Ω).injective.eq_iff]; rfl
    have hker_closed : IsClosed ((res.toMonoidHom.ker : Subgroup Gal(Ω/K)) : Set Gal(Ω/K)) :=
      (isClosed_discrete ({(1 : Gal(L/K))} : Set Gal(L/K))).preimage res.continuous_toFun
    -- `χ' := QZChar.comap res χ` has `ker χ' = ker res` since `χ` is faithful on `Gal(L/K)`!
    have hχ_ker : QZChar.ker (QZChar.comap res χ) = res.toMonoidHom.ker := by
      ext g
      change χ.1 (res g) = 0 ↔ res g = 1
      constructor
      · intro h0
        obtain ⟨k, hk⟩ := hσ₀ (res g)
        have hord : orderOf σ₀ = Fintype.card Gal(L/K) := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_zpowers,
            show Subgroup.zpowers σ₀ = ⊤ from eq_top_iff.2 fun y _ ↦ hσ₀ y]
          exact Nat.card_congr (Subgroup.topEquiv (G := Gal(L/K))).toEquiv
        let m : ℕ := (k % (Fintype.card Gal(L/K) : ℤ)).toNat
        have hm_eq : σ₀ ^ m = res g := by
          have hnn : 0 ≤ k % (Fintype.card Gal(L/K) : ℤ) :=
            Int.emod_nonneg k (Int.natCast_ne_zero.2 Fintype.card_ne_zero)
          have h1 : σ₀ ^ (m : ℤ) = σ₀ ^ k := by
            rw [Int.toNat_of_nonneg hnn, ← hord, zpow_mod_orderOf]
          exact (zpow_natCast σ₀ m).symm.trans (h1.trans hk)
        rw [← hm_eq] at h0 ⊢
        have hpow := DiscreteModule.generatorChar_pow hσ₀ m
        change (DiscreteModule.generatorChar hσ₀).1 (σ₀ ^ m) = 0 at h0
        rw [hpow] at h0
        have hmod : (m : ZMod (Fintype.card Gal(L/K))) = 0 :=
          QZ.ofZMod_injective (h0.trans (map_zero _).symm)
        have hdvd : Fintype.card Gal(L/K) ∣ m := (ZMod.natCast_eq_zero_iff m _).1 hmod
        have hm_lt : m < Fintype.card Gal(L/K) := by
          have hpos : 0 < Fintype.card Gal(L/K) := Fintype.card_pos
          have := Int.emod_lt_of_pos k (Int.natCast_pos.2 hpos)
          omega
        have hm0 : m = 0 := Nat.eq_zero_of_dvd_of_lt hdvd hm_lt
        rw [hm0, pow_zero]
      · intro h1; rw [h1]; exact map_one (QZChar.toHom χ)
    have : IsProGalois (QZChar.ker (QZChar.comap res χ)) L Ω := by
      rw [hχ_ker]
      exact IsProGalois.of_fixingSubgroup_eq (K := K) hker_eq
    -- Pick a place `w` of `L` under `placeOver v`, and evaluate `localFinInv K w` on `fullIdeleH2ProjFin K w (unitsToIdelesH2 ...) = 0`.
    obtain ⟨w, hw, hw_below⟩ := (v.isPlaceOver_placeOver (K := K)).exists_above (L := L)
    let A : ValuationSubring Ω := placeOver v
    have hmem_resD (g : decompGroup Gal(Ω/K) A) : res g.1 ∈ finDecompGal K w := by
      change FinPlace.comap (res g.1).toRingHom w = w
      have hw_g : IsPlaceOver A (FinPlace.comap (res g.1).toRingHom w) := fun y ↦ by
        have h1 := hw (RingOfIntegers.mapRingHom (res g.1).toRingHom y)
        change A.valuation (algebraMap L Ω ((res g.1) (y : L))) < 1 ↔ _ at h1
        rw [show algebraMap L Ω ((res g.1) (y : L)) = g.1 • algebraMap L Ω (y : L) from hres g.1 y] at h1
        have hsmul := smul_apply_smul_lt_one_iff (A := A) g.1 (x := algebraMap L Ω (y : L))
        have hgA : g.1 • A = A := g.2
        rw [hgA] at hsmul
        exact hsmul.symm.trans h1
      exact (hw.unique hw_g).symm
    let resD : decompGroup Gal(Ω/K) A →ₜ* finDecompGal K w :=
      { toFun := fun g ↦ ⟨res g.1, hmem_resD g⟩
        map_one' := Subtype.ext (map_one res)
        map_mul' := fun g₁ g₂ ↦ Subtype.ext (map_mul res g₁.1 g₂.1)
        continuous_toFun := (res.continuous_toFun.comp continuous_subtype_val).subtype_mk hmem_resD }
    have hproj0 : fullIdeleH2ProjFin K w (unitsToIdelesH2 K L
        (cyclicClass (globalUnitsModule K L).ρ χ u)) = 0 := by
      have hα' : unitsToIdelesH2 K L (cyclicClass (globalUnitsModule K L).ρ χ u) = 0 := hα
      rw [hα', map_zero]
    have hinv0 := congrArg (localFinInv K w) hproj0
    rw [map_zero] at hinv0
    let xV : (LocField (w.below K))ˣ := hw_below.symm ▸ (ideleAt v (principalIdele xU))
    have hproj_eq : fullIdeleH2ProjFin K w (unitsToIdelesH2 K L
        (cyclicClass (globalUnitsModule K L).ρ χ u)) =
        cyclicClass (finCompletionUnitsModule K w).ρ (QZChar.comap (finDecompGalIncl K w) χ)
          ⟨Additive.ofMul (Units.map (locMap (algebraMap K L) rfl).toMonoidHom xV), fun σ ↦ by
            apply (Additive.toMul (α := (LocField w)ˣ)).injective
            apply Units.ext
            exact finCompletionHom_locMap K σ xV.val⟩ := by
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      change fullIdeleProjFin K w (globalUnitsToIdele K L (QZ.carry (χ.1 g₁.1) (χ.1 g₂.1) • u.1)) = _
      rw [map_zsmul, map_zsmul]
      congr 1
      apply (Additive.toMul (α := (LocField w)ˣ)).injective
      apply Units.ext
      rw [hu_eq]
      change algebraMap L (LocField w) (algebraMap K L xU.val) =
        locMap (algebraMap K L) rfl xV.val
      have hloc_xV : locMap (algebraMap K L) rfl xV.val =
          locMap (algebraMap K L) hw_below (algebraMap K (LocField v) xU.val) := by
        subst hw_below; rfl
      rw [hloc_xV, locMap_algebraMap]
    rw [hproj_eq, localFinInv_cyclicClass w hw resD (fun g y ↦ hres g.1 y)] at hinv0
    rw [neg_eq_zero] at hinv0
    have hart1 : abelianLift (QZChar.comap res χ) (artinAt Gal(Ω/K) (w.below K) xV) = 1 := by
      have h1 : abelianLift (QZChar.comap resD (QZChar.comap (finDecompGalIncl K w) χ))
          (localArtin Gal(Ω/K) A (w.below K) xV) = 1 :=
        Multiplicative.toAdd.injective hinv0
      have hchar_eq : QZChar.comap resD (QZChar.comap (finDecompGalIncl K w) χ) =
          QZChar.comap (subgroupIncl (decompGroup Gal(Ω/K) A)) (QZChar.comap res χ) := rfl
      rw [hchar_eq] at h1
      rw [(hw.isPlaceOver_below (K := K)).abelianLift_artinAt (Γ := Gal(Ω/K)) (QZChar.comap res χ) xV]
      exact h1
    obtain ⟨y, hy⟩ := exists_localNorm_of_abelianLift_artinAt (Γ := Gal(Ω/K)) (K := K) (L := L)
      (χ := QZChar.comap res χ) (w := w) (x := xV) hart1
    have hmem : adeleNorm K L (locIdele w y).val (w.below K) ∈
        closure (Set.range fun z : L ↦ algebraMap K (LocField (w.below K)) (Algebra.norm K z)) :=
      adeleNorm_mem_closure (K := K) (L := L)
    have hval : adeleNorm K L (locIdele w y).val (w.below K) = xV.val := by
      have h1 := congrArg (fun a : (𝔸f K)ˣ ↦ (ideleAt (w.below K) a).val) (adeleNorm_locIdele (K := K) w y)
      rw [ideleAt_locIdele, hy] at h1
      exact h1
    rw [hval] at hmem
    have hxV_val : xV.val = algebraMap K (LocField (w.below K)) xU.val := by subst hw_below; rfl
    rw [hxV_val] at hmem
    subst hw_below
    exact hmem
  have hreal (φ : K →+* ℝ) (hno : ∀ ψ : L →+* ℝ, ψ.comp (algebraMap K L) ≠ φ) : 0 < φ xU.val := by
    let v : InfinitePlace K := InfinitePlace.mk (Complex.ofRealHom.comp φ)
    have hv_real : v.IsReal := by
      rw [InfinitePlace.isReal_mk_iff, ComplexEmbedding.isReal_iff]
      ext r; simp
    obtain ⟨w, hw⟩ := exists_infPlace_above K (L := L) v
    have hw_complex : w.IsComplex := by
      rw [← InfinitePlace.not_isReal_iff_isComplex]
      intro hw_real
      let ψ : L →+* ℝ := (InfinitePlace.isReal_iff.1 hw_real).embedding
      have hmk : InfinitePlace.mk (Complex.ofRealHom.comp (ψ.comp (algebraMap K L))) =
          InfinitePlace.mk (Complex.ofRealHom.comp φ) := by
        have hψ : Complex.ofRealHom.comp ψ = w.embedding := by
          ext y
          exact Complex.ext rfl (Complex.conj_eq_iff_im.1
            (RingHom.congr_fun (ComplexEmbedding.isReal_iff.1 (InfinitePlace.isReal_iff.1 hw_real)) y)).symm
        rw [← RingHom.comp_assoc, hψ]
        conv_lhs => rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
        exact hw
      have hEq : ψ.comp (algebraMap K L) = φ := by
        rcases InfinitePlace.mk_eq_iff.1 hmk with h1 | h1
        · ext r; exact Complex.ofReal_injective (RingHom.congr_fun h1 r)
        · ext r
          have hr := RingHom.congr_fun h1 r
          change star ((ψ (algebraMap K L r) : ℂ)) = (φ r : ℂ) at hr
          rw [Complex.star_def, Complex.conj_ofReal] at hr
          exact Complex.ofReal_injective hr
      exact hno ψ hEq
    have hproj0 : fullIdeleH2ProjInf K w (unitsToIdelesH2 K L
        (cyclicClass (globalUnitsModule K L).ρ χ u)) = 0 := by
      have hα' : unitsToIdelesH2 K L (cyclicClass (globalUnitsModule K L).ρ χ u) = 0 := hα
      rw [hα', map_zero]
    have hinv0 := congrArg (localInfInv K w) hproj0
    rw [map_zero] at hinv0
    let uW : (infCompletionUnitsModule K w).H0 :=
      ⟨Additive.ofMul (Units.map ((algebraMap L w.Completion).comp (algebraMap K L)).toMonoidHom xU),
        fun σ ↦ by
          apply (Additive.toMul (α := w.Completionˣ)).injective
          apply Units.ext
          change infCompletionHom K σ ((WithAbs.toAbs w.1 (algebraMap K L xU.val) : WithAbs w.1) : w.Completion) =
            ((WithAbs.toAbs w.1 (algebraMap K L xU.val) : WithAbs w.1) : w.Completion)
          exact (infCompletionHom_coe K σ (WithAbs.toAbs w.1 (algebraMap K L xU.val))).trans
            (congrArg _ ((WithAbs.equiv w.1).injective (σ.1.commutes xU.val)))⟩
    have hproj_eq : fullIdeleH2ProjInf K w (unitsToIdelesH2 K L
        (cyclicClass (globalUnitsModule K L).ρ χ u)) =
        cyclicClass (infCompletionUnitsModule K w).ρ (QZChar.comap (infDecompGalIncl K w) χ) uW := by
      apply congrArg Submodule.Quotient.mk
      apply Subtype.ext
      funext ⟨g₁, g₂⟩
      let fAdd : (globalUnitsModule K L).V →ₗ[ℤ] (infCompletionUnitsModule K w).V :=
        (fullIdeleProjInf K w).comp (globalUnitsToIdele K L)
      change fAdd (QZ.carry (χ.1 g₁.1) (χ.1 g₂.1) • u.1) = _
      rw [map_zsmul]
      congr 1
      apply (Additive.toMul (α := w.Completionˣ)).injective
      apply Units.ext
      rw [hu_eq]
      rfl
    rw [hproj_eq, localInfInv_cyclicClass K w] at hinv0
    have hwv : w.IsComplex ∧ (w.comap (algebraMap K L)).IsReal := ⟨hw_complex, hw.symm ▸ hv_real⟩
    rw [dite_eq_left hwv] at hinv0
    set c := Classical.choose (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hwv.1 hwv.2)
    have hc_ne : c ≠ 1 :=
      (Classical.choose_spec (exists_ne_one_infDecompGal_of_isComplex_of_below_isReal K hwv.1 hwv.2)).1
    have hχc_ne : (QZChar.comap (infDecompGalIncl K w) χ).1 c ≠ 0 := by
      intro h0
      have h1 : c.1 = 1 := by
        obtain ⟨k, hk⟩ := hσ₀ c.1
        have hord : orderOf σ₀ = Fintype.card Gal(L/K) := by
          rw [← Nat.card_eq_fintype_card, ← Nat.card_zpowers,
            show Subgroup.zpowers σ₀ = ⊤ from eq_top_iff.2 fun y _ ↦ hσ₀ y]
          exact Nat.card_congr (Subgroup.topEquiv (G := Gal(L/K))).toEquiv
        let m : ℕ := (k % (Fintype.card Gal(L/K) : ℤ)).toNat
        have hm_eq : σ₀ ^ m = c.1 := by
          have hnn : 0 ≤ k % (Fintype.card Gal(L/K) : ℤ) :=
            Int.emod_nonneg k (Int.natCast_ne_zero.2 Fintype.card_ne_zero)
          have h' : σ₀ ^ (m : ℤ) = σ₀ ^ k := by
            rw [Int.toNat_of_nonneg hnn, ← hord, zpow_mod_orderOf]
          exact (zpow_natCast σ₀ m).symm.trans (h'.trans hk)
        change χ.1 c.1 = 0 at h0
        rw [← hm_eq] at h0 ⊢
        have hpow := DiscreteModule.generatorChar_pow hσ₀ m
        change (DiscreteModule.generatorChar hσ₀).1 (σ₀ ^ m) = 0 at h0
        rw [hpow] at h0
        have hmod : (m : ZMod (Fintype.card Gal(L/K))) = 0 :=
          QZ.ofZMod_injective (h0.trans (map_zero _).symm)
        have hdvd : Fintype.card Gal(L/K) ∣ m := (ZMod.natCast_eq_zero_iff m _).1 hmod
        have hm_lt : m < Fintype.card Gal(L/K) := by
          have hpos : 0 < Fintype.card Gal(L/K) := Fintype.card_pos
          have := Int.emod_lt_of_pos k (Int.natCast_pos.2 hpos)
          omega
        rw [Nat.eq_zero_of_dvd_of_lt hdvd hm_lt, pow_zero]
      exact hc_ne (Subtype.ext h1)
    rw [ite_eq_right hχc_ne] at hinv0
    have hpos_re : 0 < (InfinitePlace.Completion.extensionEmbedding w
        (Additive.toMul (α := w.Completionˣ) uW.1).val).re := by
      by_contra hnp
      rw [ite_eq_right hnp] at hinv0
      exact one_ne_zero (QZ.ofZMod_injective (n := 2) (hinv0.trans (map_zero _).symm))
    -- Identify `(extensionEmbedding w (algebraMap K L xU)).re = φ xU`!
    have hre_eq : (InfinitePlace.Completion.extensionEmbedding w
        (Additive.toMul (α := w.Completionˣ) uW.1).val).re = φ xU.val := by
      have h1 : InfinitePlace.Completion.extensionEmbedding w
          (algebraMap L w.Completion (algebraMap K L xU.val)) = w.embedding (algebraMap K L xU.val) :=
        InfinitePlace.Completion.extensionEmbedding_coe w (WithAbs.toAbs w.1 (algebraMap K L xU.val))
      have hmk : InfinitePlace.mk (w.embedding.comp (algebraMap K L)) =
          InfinitePlace.mk (Complex.ofRealHom.comp φ) := by
        conv_lhs => rw [← InfinitePlace.comap_mk, InfinitePlace.mk_embedding]
        exact hw
      change (InfinitePlace.Completion.extensionEmbedding w
        (algebraMap L w.Completion (algebraMap K L xU.val))).re = φ xU.val
      rw [h1]
      rcases InfinitePlace.mk_eq_iff.1 hmk with heq | hconj
      · have hr := RingHom.congr_fun heq xU.val
        change w.embedding (algebraMap K L xU.val) = (φ xU.val : ℂ) at hr
        rw [hr, Complex.ofReal_re]
      · have hr := RingHom.congr_fun hconj xU.val
        change star (w.embedding (algebraMap K L xU.val)) = (φ xU.val : ℂ) at hr
        have hr' := congrArg Complex.re hr
        simpa [Complex.star_def, Complex.conj_re] using hr'
    rwa [← hre_eq]
  obtain ⟨z, hz⟩ := hasse_norm (K := K) (L := L) xU hloc hreal
  refine (DiscreteModule.cyclicClass_eq_zero_iff_mem_norm_of_isCyclic (globalUnitsModule K L).ρ hσ₀ u).2 ?_
  refine ⟨Additive.ofMul z, Subtype.ext ?_⟩
  rw [hu_eq]
  apply (Additive.toMul (α := Lˣ)).injective
  apply Units.ext
  have hnorm_val : (Additive.toMul (α := Lˣ) (DiscreteModule.normHomRep (globalUnitsModule K L).ρ (Additive.ofMul z)).1).val =
      ∏ σ : Gal(L/K), σ z.val := by
    change (Units.coeHom L) (Additive.toMul (α := Lˣ)
      (∑ σ : Gal(L/K), Additive.ofMul (Units.map σ.toRingHom.toMonoidHom z))) = _
    rw [toMul_sum, map_prod]
    rfl
  rw [hnorm_val]
  have hprod : (∏ σ : Gal(L/K), σ z.val) = algebraMap K L (Algebra.norm K z.val) := by
    convert (Algebra.norm_eq_prod_automorphisms K z.val).symm
  exact hprod.trans (congrArg (algebraMap K L) (congrArg Units.val hz))

/-- For a cyclic extension `L / K`, `H¹(Gal(L / K), C_L) = 0`. -/
theorem isTrivialH1_ideleClassModule_of_isCyclic [IsCyclic Gal(L/K)] :
    IsTrivialH1 (ideleClassModule K L).ρ := by
  intro f
  -- Lift `f : Gal(L/K) → C_L` pointwise to `a : Gal(L/K) → J_L`.
  choose a ha using fun σ : Gal(L/K) ↦ fullIdeleToClass_surjective K (f.1 σ)
  -- The coboundary `d a` takes values in `ker fullIdeleToClass = range globalUnitsToIdele`,
  -- giving a 2-cocycle `z ∈ Z²(Gal(L/K), Lˣ)` whose image in `H²(G, J_L)` is `0`.
  have hex_z (σ τ : Gal(L/K)) : ∃ u : (globalUnitsModule K L).V,
      globalUnitsToIdele K L u =
        (fullIdeleModule K L).ρ σ (a τ) - a (σ * τ) + a σ := by
    refine (exact_globalUnitsToIdele_fullIdeleToClass K _).1 ?_
    rw [map_add, map_sub, fullIdeleToClass_equivariant, ha, ha, ha, f.2.2]
    abel
  choose zFun hzFun using hex_z
  let z : Z2 (globalUnitsModule K L).ρ :=
    ⟨fun p ↦ zFun p.1 p.2, continuous_of_discreteTopology, fun g₁ g₂ g₃ ↦
      globalUnitsToIdele_injective K (by
        rw [map_add, map_sub, globalUnitsToIdele_equivariant, hzFun, hzFun, hzFun, hzFun,
          map_add, map_sub, ← mul_apply_eq_comp, ← map_mul, mul_assoc]
        abel)⟩
  have hz_zero : unitsToIdelesH2 K L (Submodule.Quotient.mk z) = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 ⟨a, continuous_of_discreteTopology, fun g₁ g₂ ↦ by
      change globalUnitsToIdele K L (z.1 (g₁, g₂)) = _
      exact hzFun g₁ g₂⟩
  have hz0 : (Submodule.Quotient.mk z : (globalUnitsModule K L).H2) = 0 :=
    unitsToIdelesH2_injective_of_isCyclic K (hz_zero.trans (map_zero _).symm)
  obtain ⟨c, -, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hz0
  -- Then `a' := a - globalUnitsToIdele ∘ c` is a 1-cocycle of `Gal(L/K)` in `J_L`, hence `d m`!
  let a' : Z1 (fullIdeleModule K L).ρ :=
    ⟨fun σ ↦ a σ - globalUnitsToIdele K L (c σ), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
      have h1 : globalUnitsToIdele K L (z.1 (g₁, g₂)) =
          (fullIdeleModule K L).ρ g₁ (a g₂) - a (g₁ * g₂) + a g₁ := hzFun g₁ g₂
      have h2 : globalUnitsToIdele K L (z.1 (g₁, g₂)) =
          (fullIdeleModule K L).ρ g₁ (globalUnitsToIdele K L (c g₂)) -
            globalUnitsToIdele K L (c (g₁ * g₂)) + globalUnitsToIdele K L (c g₁) := by
        have hcz : z.1 (g₁, g₂) = (globalUnitsModule K L).ρ g₁ (c g₂) - c (g₁ * g₂) + c g₁ :=
          hc g₁ g₂
        rw [hcz, map_add, map_sub, globalUnitsToIdele_equivariant]
      have h3 := h1.symm.trans h2
      dsimp only
      rw [map_sub]
      have hsub : a (g₁ * g₂) - globalUnitsToIdele K L (c (g₁ * g₂)) =
          (a g₁ - globalUnitsToIdele K L (c g₁)) +
            ((fullIdeleModule K L).ρ g₁ (a g₂) -
              (fullIdeleModule K L).ρ g₁ (globalUnitsToIdele K L (c g₂))) := by
        have h4 : (fullIdeleModule K L).ρ g₁ (a g₂) - a (g₁ * g₂) + a g₁ -
            ((fullIdeleModule K L).ρ g₁ (globalUnitsToIdele K L (c g₂)) -
              globalUnitsToIdele K L (c (g₁ * g₂)) + globalUnitsToIdele K L (c g₁)) = 0 :=
          sub_eq_zero.2 h3
        have h5 : (a (g₁ * g₂) - globalUnitsToIdele K L (c (g₁ * g₂))) -
            ((a g₁ - globalUnitsToIdele K L (c g₁)) +
              ((fullIdeleModule K L).ρ g₁ (a g₂) -
                (fullIdeleModule K L).ρ g₁ (globalUnitsToIdele K L (c g₂)))) =
            -((fullIdeleModule K L).ρ g₁ (a g₂) - a (g₁ * g₂) + a g₁ -
              ((fullIdeleModule K L).ρ g₁ (globalUnitsToIdele K L (c g₂)) -
                globalUnitsToIdele K L (c (g₁ * g₂)) + globalUnitsToIdele K L (c g₁))) := by abel
        exact sub_eq_zero.1 (h5.trans (by rw [h4, neg_zero]))
      exact hsub⟩
  obtain ⟨m, hm⟩ := isTrivialH1_fullIdeleModule K a'
  refine ⟨fullIdeleToClass K L m, fun σ ↦ ?_⟩
  have h1 := congrArg (fullIdeleToClass K L) (hm σ)
  change fullIdeleToClass K L (a σ - globalUnitsToIdele K L (c σ)) =
    fullIdeleToClass K L ((fullIdeleModule K L).ρ σ m - m) at h1
  rw [map_sub, map_sub, ha, (exact_globalUnitsToIdele_fullIdeleToClass K _).2 ⟨c σ, rfl⟩,
    sub_zero, fullIdeleToClass_equivariant] at h1
  exact h1

/-- Transfer/corestriction kill on `H¹`: if a 1-cocycle `f : Z¹(G, V)` becomes a coboundary on a
subgroup `H ≤ G`, then `[G : H] • f` is a coboundary on `G`. -/
private lemma index_smul_H1_coboundary {G V : Type} [Group G] [Fintype G]
    [TopologicalSpace G] [DiscreteTopology G] [AddCommGroup V] [TopologicalSpace V]
    [DiscreteTopology V] (ρ : Representation ℤ G V) (H : Subgroup G)
    (f : Z1 ρ) (m₀ : V) (hm₀ : ∀ h : H, f.1 h.1 = ρ h.1 m₀ - m₀) :
    ∃ m : V, ∀ g : G, H.index • f.1 g = ρ g m - m := by
  classical
  let s : G ⧸ H → G := Quotient.out
  have hs_mk (q : G ⧸ H) : (s q : G ⧸ H) = q := Quotient.out_eq q
  have hmem_coc (g : G) (q : G ⧸ H) : (s (g • q))⁻¹ * g * s q ∈ H := by
    have h1 : ((g * s q : G) : G ⧸ H) = g • q := by
      change g • (s q : G ⧸ H) = g • q
      rw [hs_mk]
    have h2 : (s (g • q) : G ⧸ H) = ((g * s q : G) : G ⧸ H) := (hs_mk _).trans h1.symm
    simpa [mul_assoc] using QuotientGroup.eq.1 h2
  let coc (g : G) (q : G ⧸ H) : H := ⟨(s (g • q))⁻¹ * g * s q, hmem_coc g q⟩
  have hcoc_eq (g : G) (q : G ⧸ H) : s (g • q) * (coc g q).1 = g * s q := by
    simp [coc, mul_assoc]
  let m : V := ∑ q : G ⧸ H, (ρ (s q) m₀ - f.1 (s q))
  refine ⟨m, fun g ↦ ?_⟩
  have hcard : Fintype.card (G ⧸ H) = H.index := by
    rw [← Nat.card_eq_fintype_card]; rfl
  rw [← hcard, ← Finset.card_univ, ← Finset.sum_const]
  dsimp only [m]
  rw [map_sum, ← Finset.sum_sub_distrib]
  -- Reindex the first sum `∑ q, ρ (s q) m₀ - f (s q)` along `q ↦ g • q`!
  have hreindex : ∑ q : G ⧸ H, (ρ (s q) m₀ - f.1 (s q)) =
      ∑ q : G ⧸ H, (ρ (s (g • q)) m₀ - f.1 (s (g • q))) :=
    (Equiv.sum_comp (MulAction.toPerm g) (fun q : G ⧸ H ↦ ρ (s q) m₀ - f.1 (s q))).symm
  conv_rhs => rw [Finset.sum_sub_distrib, hreindex, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  have h1 := f.2.2 g (s q)
  have h2 := f.2.2 (s (g • q)) (coc g q).1
  rw [← hcoc_eq g q] at h1
  have h3 := h1.symm.trans h2
  rw [hm₀ (coc g q), map_sub] at h3
  have hρ : ρ g (ρ (s q) m₀) = ρ (s (g • q)) (ρ (coc g q).1 m₀) := by
    rw [← mul_apply_eq_comp, ← map_mul, ← mul_apply_eq_comp, ← map_mul, hcoc_eq g q]
  rw [map_sub, hρ]
  have h4 : f.1 g = f.1 (s (g • q)) + (ρ (s (g • q)) (ρ (coc g q).1 m₀) - ρ (s (g • q)) m₀) -
      ρ g (f.1 (s q)) := by
    rw [← sub_eq_iff_eq_add.2 h3]
    abel
  rw [h4]
  abel

/-- Equivariance of `ideleClassIncl E L` along a pair of compatible automorphisms `τ : Gal(E/M)` and
`σ : Gal(L/M)`. -/
lemma ideleClassIncl_ideleClassAut (M E L : Type) [Field M] [NumberField M]
    [Field E] [NumberField E] [Field L] [NumberField L]
    [Algebra M E] [Algebra M L] [Algebra E L] [IsScalarTower M E L]
    (τ : Gal(E/M)) (σ : Gal(L/M)) (hcomm_alg : ∀ x : E, algebraMap E L (τ x) = σ (algebraMap E L x))
    (c : IdeleClassGroup (𝓞 E) E) :
    ideleClassIncl E L (ideleClassAut M τ c) = ideleClassAut M σ (ideleClassIncl E L c) := by
  obtain ⟨b, rfl⟩ := QuotientGroup.mk'_surjective _ c
  apply congrArg QuotientGroup.mk
  apply Units.ext
  apply Prod.ext
  · funext w
    have hbelow : (w.comap σ.toRingHom).comap (algebraMap E L) =
        (w.comap (algebraMap E L)).comap τ.toRingHom := by
      rw [← InfinitePlace.comap_comp, ← InfinitePlace.comap_comp]
      congr 1; ext x; exact (hcomm_alg x).symm
    change infCompletionIncl E w (infTransferHom M τ (w.comap (algebraMap E L))
        (b.val.1 ((w.comap (algebraMap E L)).comap τ.toRingHom))) =
      infTransferHom M σ w (infCompletionIncl E (w.comap σ.toRingHom)
        (b.val.1 ((w.comap σ.toRingHom).comap (algebraMap E L))))
    have haux : ∀ (u : InfinitePlace E) (hu : u = (w.comap (algebraMap E L)).comap τ.toRingHom)
        (g : u.Completion →+* (w.comap σ.toRingHom).Completion) (hg : Continuous g)
        (hgc : ∀ y : WithAbs u.1, g y =
          ((WithAbs.map u.1 (w.comap σ.toRingHom).1 (algebraMap E L) y : _) :
            (w.comap σ.toRingHom).Completion))
        (z : u.Completion),
        infCompletionIncl E w (infTransferHom M τ (w.comap (algebraMap E L)) (hu ▸ z)) =
        infTransferHom M σ w (g z) := by
      rintro _ rfl g hg hgc z
      have hEq : (infCompletionIncl E w).comp (infTransferHom M τ (w.comap (algebraMap E L))) =
          (infTransferHom M σ w).comp g := by
        apply DFunLike.ext'
        refine AbsoluteValue.Completion.ext
          ((continuous_infCompletionIncl E w).comp (continuous_infTransferHom M τ _))
          ((continuous_infTransferHom M σ w).comp hg) fun y ↦ ?_
        rw [RingHom.comp_apply, RingHom.comp_apply, infTransferHom_coe,
          infCompletionIncl_coe, hgc, infTransferHom_coe]
        congr 1; apply (WithAbs.equiv w.1).injective
        exact hcomm_alg y.ofAbs
      exact RingHom.congr_fun hEq z
    have harg : b.val.1 ((w.comap (algebraMap E L)).comap τ.toRingHom) =
        hbelow ▸ b.val.1 ((w.comap σ.toRingHom).comap (algebraMap E L)) := by
      have h' : ∀ (u : InfinitePlace E) (h : u = (w.comap (algebraMap E L)).comap τ.toRingHom),
          b.val.1 ((w.comap (algebraMap E L)).comap τ.toRingHom) = h ▸ b.val.1 u := by
        rintro _ rfl; rfl
      exact h' _ hbelow
    rw [harg]
    exact haux _ hbelow (infCompletionIncl E (w.comap σ.toRingHom))
      (continuous_infCompletionIncl E _) (infCompletionIncl_coe E _) _
  · apply Subtype.ext; funext (w : FinPlace L)
    change finAdeleIncl E L (adeleMap τ.toRingHom b.val.2) w =
      adeleMap σ.toRingHom (finAdeleIncl E L b.val.2) w
    rw [adeleMap_apply (algebraMap E L) rfl, adeleMap_apply τ.toRingHom rfl,
      adeleMap_apply σ.toRingHom rfl, adeleMap_apply (algebraMap E L) rfl]
    have hbelow : FinPlace.comap (algebraMap E L) (FinPlace.comap σ.toRingHom w) =
        FinPlace.comap τ.toRingHom (FinPlace.comap (algebraMap E L) w) := by
      ext1
      change (w.asIdeal.comap (RingOfIntegers.mapRingHom σ.toRingHom)).comap _ =
        (w.asIdeal.comap _).comap (RingOfIntegers.mapRingHom τ.toRingHom)
      rw [Ideal.comap_comap, Ideal.comap_comap]
      congr 1; ext x; exact (hcomm_alg x).symm
    have haux : ∀ (u' : FinPlace E) (hu' : u' = FinPlace.comap τ.toRingHom (w.below E))
        (hl : FinPlace.comap (algebraMap E L) (FinPlace.comap σ.toRingHom w) = u'),
        locMap (algebraMap E L) rfl (locMap τ.toRingHom rfl
          (b.val.2 (FinPlace.comap τ.toRingHom (w.below E)))) =
          locMap σ.toRingHom rfl (locMap (algebraMap E L) hl (b.val.2 u')) := by
      rintro _ rfl hl
      have hEq : (locMap (algebraMap E L) rfl).comp (locMap τ.toRingHom rfl) =
          (locMap σ.toRingHom rfl).comp (locMap (algebraMap E L) hl) :=
        RingHom.ext <| ((FinPlace.comap τ.toRingHom (w.below E)).denseRange_algebraMap E).eq
          (fun r ↦ by
            change locMap (algebraMap E L) rfl (locMap τ.toRingHom rfl (algebraMap E _ r)) =
              locMap σ.toRingHom rfl (locMap (algebraMap E L) hl (algebraMap E _ r))
            rw [locMap_algebraMap, locMap_algebraMap, locMap_algebraMap, locMap_algebraMap]
            congr 1; exact hcomm_alg r)
          ((continuous_locMap _ _).comp (continuous_locMap _ _))
          ((continuous_locMap _ _).comp (continuous_locMap _ _))
      exact RingHom.congr_fun hEq _
    exact haux _ hbelow rfl

/-- **Global `H¹(Gal(L / K), C_L) = 0` for every finite Galois extension `L / K` of number fields.** -/
theorem isTrivialH1_ideleClassModule :
    IsTrivialH1 (ideleClassModule K L).ρ := by
  classical
  -- First prove `H¹(Gal(L / M), C_L) = 0` whenever `Gal(L / M)` is a `p`-group, by strong induction
  -- on `Nat.card Gal(L / M)`.
  have h_pGroup : ∀ (n : ℕ) (p : ℕ) (_ : p.Prime)
      (M : IntermediateField K L),
      IsPGroup p Gal(L/M) → Nat.card Gal(L/M) = n →
      IsTrivialH1 (ideleClassModule M L).ρ := by
    intro n
    induction n using Nat.strong_induction_on with | ind n ih =>
    intro p hp M hP hcard f
    by_cases h1 : Nat.card Gal(L/M) = 1
    · have : Subsingleton Gal(L/M) := (Nat.card_eq_one_iff_unique.1 h1).1
      refine ⟨0, fun g ↦ ?_⟩
      rw [Subsingleton.elim g 1]
      have hf1 := f.2.2 1 1; simp at hf1 ⊢; exact hf1
    · -- `Gal(L/M)` is a nontrivial `p`-group, so it has a normal subgroup `N` of index `p`!
      have : Fact p.Prime := ⟨hp⟩
      let : Fintype Gal(L/M) := Fintype.ofFinite _
      have hgt : 1 < Nat.card Gal(L/M) := lt_of_le_of_ne Nat.card_pos (Ne.symm h1)
      have hpow : ∃ k : ℕ, 0 < k ∧ Nat.card Gal(L/M) = p ^ k := by
        obtain ⟨k, hk⟩ := hP.exists_card_eq
        refine ⟨k, ?_, hk⟩
        by_contra hk0
        have : k = 0 := by omega
        rw [this, pow_zero] at hk
        exact h1 hk
      obtain ⟨k, hk_pos, hk_eq⟩ := hpow
      have hdvd : p ^ (k - 1) ∣ Nat.card Gal(L/M) := by
        rw [hk_eq]
        exact pow_dvd_pow p (Nat.sub_le k 1)
      obtain ⟨N, hN_card⟩ := Sylow.exists_subgroup_card_pow_prime p (G := Gal(L/M)) hdvd
      have hN_idx : N.index = p := by
        have hmul := Subgroup.card_mul_index N
        rw [hN_card, hk_eq] at hmul
        have hmul' : p ^ (k - 1) * p = p ^ k := by
          rw [← pow_succ, Nat.sub_add_cancel hk_pos]
        exact mul_left_cancel₀ (pow_ne_zero (k - 1) hp.ne_zero) (hmul.trans hmul'.symm)
      have hN_normal : N.Normal := Subgroup.normal_of_index_eq_minFac_card <| by
        rw [hN_idx, hk_eq]
        have hmp : (p ^ k).minFac.Prime :=
          Nat.minFac_prime (Nat.ne_of_gt (one_lt_pow₀ hp.one_lt (Nat.ne_of_gt hk_pos)))
        have hdvd_p : (p ^ k).minFac ∣ p := hmp.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
        exact ((hp.eq_one_or_self_of_dvd _ hdvd_p).resolve_left hmp.ne_one).symm
      -- Fixed field `E := fixedField N` has `Gal(L/E) ≃ N` (smaller `p`-group) and `Gal(E/M) ≃ Gal(L/M)/N` (cyclic of order `p`)!
      let E : IntermediateField M L := IntermediateField.fixedField N
      let E' : IntermediateField K L := E.restrictScalars K
      have hE_fix : E.fixingSubgroup = N := IntermediateField.fixingSubgroup_fixedField N
      let eN : Gal(L/E) ≃* N := E.fixingSubgroupEquiv.symm.trans (MulEquiv.subgroupCongr hE_fix)
      have hGalE_lt : Nat.card Gal(L/E) < n := by
        have heq : Nat.card Gal(L/E) = Nat.card N := Nat.card_congr eN.toEquiv
        rw [heq, hN_card, ← hcard, hk_eq]
        exact Nat.pow_lt_pow_right hp.one_lt (Nat.sub_lt hk_pos Nat.zero_lt_one)
      have hP_E : IsPGroup p Gal(L/E) :=
        (hP.to_subgroup N).of_injective eN.toMonoidHom eN.injective
      -- Restrict `f` to `Gal(L/E)`: coboundary by IH!
      let inclE : Gal(L/E) →ₜ* Gal(L/M) := galTowerIncl M E L
      let fE : Z1 (ideleClassModule E L).ρ :=
        ⟨fun g ↦ f.1 (inclE g), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
          change f.1 (inclE (g₁ * g₂)) = _
          rw [map_mul, f.2.2]; rfl⟩
      have hE_triv : IsTrivialH1 (ideleClassModule E L).ρ := by
        let eEE' : Gal(L/E') ≃* Gal(L/E) :=
          { toFun := fun g ↦ { g.toRingEquiv with commutes' := fun x ↦ g.commutes ⟨x.1, x.2⟩ }
            invFun := fun g ↦ { g.toRingEquiv with commutes' := fun x ↦ g.commutes ⟨x.1, x.2⟩ }
            left_inv := fun _ ↦ rfl
            right_inv := fun _ ↦ rfl
            map_mul' := fun _ _ ↦ rfl }
        have hcardE' : Nat.card Gal(L/E') = Nat.card Gal(L/E) := Nat.card_congr eEE'.toEquiv
        have hP_E' : IsPGroup p Gal(L/E') := hP_E.of_injective eEE'.toMonoidHom eEE'.injective
        intro f0
        let f0' : Z1 (ideleClassModule E' L).ρ :=
          ⟨fun g ↦ f0.1 (eEE' g), continuous_of_discreteTopology, fun g₁ g₂ ↦ f0.2.2 _ _⟩
        obtain ⟨m0, hm0⟩ := ih (Nat.card Gal(L/E)) hGalE_lt p hp E' hP_E' hcardE' f0'
        exact ⟨m0, fun g ↦ hm0 (eEE'.symm g)⟩
      obtain ⟨mE_raw, hmE⟩ := hE_triv fE
      let mE : (ideleClassModule M L).V := mE_raw
      -- Subtract `d mE` from `f`: `f' σ := f σ - (ρ σ mE - mE)` vanishes on `N` and lands in `(C_L)^N = C_E`!
      let f' : Z1 (ideleClassModule M L).ρ :=
        ⟨fun σ ↦ f.1 σ - ((ideleClassModule M L).ρ σ mE - mE), continuous_of_discreteTopology,
          fun σ τ ↦ by
            dsimp only
            rw [f.2.2, map_sub, map_sub, ← mul_apply_eq_comp, ← map_mul]
            abel⟩
      have hf'_N : ∀ g ∈ N, f'.1 g = 0 := fun g hg ↦ by
        let gE : Gal(L/E) := eN.symm ⟨g, hg⟩
        have hg_eq : inclE gE = g := by
          change (eN gE).1 = g
          rw [eN.apply_symm_apply]
        have h1 := hmE gE
        change f.1 (inclE gE) = (ideleClassModule M L).ρ (inclE gE) mE - mE at h1
        rw [hg_eq] at h1
        change f.1 g - ((ideleClassModule M L).ρ g mE - mE) = 0
        rw [h1, sub_self]
      have hf'_inv (σ : Gal(L/M)) (g : Gal(L/E)) :
          (ideleClassModule E L).ρ g (f'.1 σ) = f'.1 σ := by
        have hgN : inclE g ∈ N := (eN g).2
        have hconj : σ⁻¹ * inclE g * σ ∈ N := by
          have := hN_normal.conj_mem (inclE g) hgN σ⁻¹
          simpa [mul_assoc] using this
        have h1 := f'.2.2 (inclE g) σ
        have h2 := f'.2.2 σ (σ⁻¹ * inclE g * σ)
        have hmul : inclE g * σ = σ * (σ⁻¹ * inclE g * σ) := by group
        rw [hmul] at h1
        have h3 := h1.symm.trans h2
        have hN1 : f'.1 (inclE g) = 0 := hf'_N (inclE g) hgN
        have hN2 : f'.1 (σ⁻¹ * inclE g * σ) = 0 := hf'_N _ hconj
        rw [hN1, hN2, zero_add, map_zero, add_zero] at h3
        exact h3
      -- `E / M` is Galois and cyclic of prime degree `p`!
      have hNormalE : Normal M E := by
        rw [IntermediateField.normal_iff_forall_map_le']
        intro σ y hy
        obtain ⟨x, hx, rfl⟩ := hy
        intro ⟨g, hg⟩
        have hconj : σ⁻¹ * g * σ ∈ N := by
          simpa [mul_assoc] using hN_normal.conj_mem g hg σ⁻¹
        have hfix : (σ⁻¹ * g * σ) x = x := hx ⟨σ⁻¹ * g * σ, hconj⟩
        have hfix' : g (σ x) = σ x := by
          have := congrArg σ hfix
          simpa [AlgEquiv.mul_apply] using this
        exact hfix'
      have hGalEM : IsGalois M E := ⟨⟩
      let resEM : Gal(L/M) →* Gal(E/M) := AlgEquiv.restrictNormalHom E
      have hresEM_surj : Surjective resEM := AlgEquiv.restrictNormalHom_surjective L
      have hresEM_ker : resEM.ker = N := by
        ext g
        change g.restrictNormal E = 1 ↔ g ∈ N
        rw [AlgEquiv.ext_iff]
        constructor
        · intro h1
          have hfix : g ∈ IntermediateField.fixingSubgroup E := by
            intro x
            have hx := congrArg Subtype.val (h1 x)
            exact (AlgEquiv.restrictNormal_commutes g E x).symm.trans hx
          rwa [IntermediateField.fixingSubgroup_fixedField] at hfix
        · intro hg x
          apply Subtype.ext
          exact (AlgEquiv.restrictNormal_commutes g E x).trans (x.2 ⟨g, hg⟩)
      have hcard_EM : Nat.card Gal(E/M) = p := by
        rw [← Nat.card_congr (QuotientGroup.quotientKerEquivOfSurjective resEM hresEM_surj).toEquiv,
          hresEM_ker]
        exact hN_idx
      have hCycEM : IsCyclic Gal(E/M) := isCyclic_of_prime_card hcard_EM
      -- Lift `f'` down to a 1-cocycle of `Gal(E/M)` in `C_E` via `ideleClassIncl_surjective_H0`!
      have hex_fE (τ : Gal(E/M)) : ∃ c₀ : (ideleClassModule M E).V,
          ideleClassIncl E L (Additive.toMul c₀) = Additive.toMul (f'.1 (Classical.choose (hresEM_surj τ))) := by
        obtain ⟨c₀, hc₀⟩ := ideleClassIncl_surjective_H0 E (L := L)
          ⟨f'.1 (Classical.choose (hresEM_surj τ)), hf'_inv _⟩
        exact ⟨Additive.ofMul c₀, hc₀⟩
      choose fEM hfEM using hex_fE
      have hf'_eq_of_res (σ₁ σ₂ : Gal(L/M)) (heq : resEM σ₁ = resEM σ₂) : f'.1 σ₁ = f'.1 σ₂ := by
        have hmem : σ₁⁻¹ * σ₂ ∈ N := by
          rw [← hresEM_ker, MonoidHom.mem_ker, map_mul, map_inv, heq, inv_mul_cancel]
        have h1 := f'.2.2 σ₁ (σ₁⁻¹ * σ₂)
        rw [mul_inv_cancel_left, hf'_N _ hmem, map_zero, add_zero] at h1
        exact h1.symm
      let fEM_Z1 : Z1 (ideleClassModule M E).ρ :=
        ⟨fEM, continuous_of_discreteTopology, fun τ₁ τ₂ ↦ by
          apply (Additive.toMul (α := IdeleClassGroup (𝓞 E) E)).injective
          apply ideleClassIncl_injective E (L := L)
          rw [hfEM (τ₁ * τ₂)]
          let σ₁ := Classical.choose (hresEM_surj τ₁)
          let σ₂ := Classical.choose (hresEM_surj τ₂)
          have hσ₁ : resEM σ₁ = τ₁ := Classical.choose_spec (hresEM_surj τ₁)
          have hσ₂ : resEM σ₂ = τ₂ := Classical.choose_spec (hresEM_surj τ₂)
          have h1 : f'.1 (Classical.choose (hresEM_surj (τ₁ * τ₂))) = f'.1 (σ₁ * σ₂) :=
            hf'_eq_of_res _ _ ((Classical.choose_spec (hresEM_surj (τ₁ * τ₂))).trans
              (by rw [map_mul, hσ₁, hσ₂]))
          rw [h1, f'.2.2 σ₁ σ₂]
          have hmul : ideleClassIncl E L (Additive.toMul (fEM τ₁ + (ideleClassModule M E).ρ τ₁ (fEM τ₂))) =
              ideleClassIncl E L (Additive.toMul (fEM τ₁)) *
                ideleClassIncl E L (ideleClassAut M τ₁ (Additive.toMul (fEM τ₂))) := map_mul ..
          rw [hmul, hfEM τ₁]
          rw [ideleClassIncl_ideleClassAut M E L τ₁ σ₁ (fun x ↦ by
            rw [← hσ₁]; exact AlgEquiv.restrictNormal_commutes σ₁ E x), hfEM τ₂]
          rfl⟩
      obtain ⟨mEM, hmEM⟩ := isTrivialH1_ideleClassModule_of_isCyclic M (L := E) fEM_Z1
      let mLift : (ideleClassModule M L).V :=
        Additive.ofMul (ideleClassIncl E L (Additive.toMul mEM))
      refine ⟨mLift + mE, fun σ ↦ ?_⟩
      have hσ_eq : f'.1 σ = (ideleClassModule M L).ρ σ mLift - mLift := by
        have h1 : f'.1 σ = f'.1 (Classical.choose (hresEM_surj (resEM σ))) :=
          hf'_eq_of_res _ _ (Classical.choose_spec (hresEM_surj (resEM σ))).symm
        have h2 := hfEM (resEM σ)
        apply (Additive.toMul (α := IdeleClassGroup (𝓞 L) L)).injective
        have h3 : Additive.toMul (α := IdeleClassGroup (𝓞 L) L) (f'.1 σ) =
            ideleClassIncl E L (Additive.toMul (fEM (resEM σ))) :=
          (congrArg Additive.toMul h1).trans h2.symm
        rw [h3]
        have h4 : fEM (resEM σ) = (ideleClassModule M E).ρ (resEM σ) mEM - mEM := hmEM (resEM σ)
        rw [h4]
        have hsubE : Additive.toMul (α := IdeleClassGroup (𝓞 E) E)
            (((ideleClassModule M E).ρ (resEM σ)) mEM - mEM) =
            ideleClassAut M (resEM σ) (Additive.toMul (α := IdeleClassGroup (𝓞 E) E) mEM) /
              Additive.toMul (α := IdeleClassGroup (𝓞 E) E) mEM :=
          toMul_sub _ _
        have hsubL : Additive.toMul (α := IdeleClassGroup (𝓞 L) L)
            (((ideleClassModule M L).ρ σ) mLift - mLift) =
            ideleClassAut M σ (ideleClassIncl E L (Additive.toMul (α := IdeleClassGroup (𝓞 E) E) mEM)) /
              ideleClassIncl E L (Additive.toMul (α := IdeleClassGroup (𝓞 E) E) mEM) :=
          toMul_sub _ _
        rw [hsubE, hsubL, map_div]
        congr 1
        exact ideleClassIncl_ideleClassAut M E L (resEM σ) σ
          (fun x ↦ AlgEquiv.restrictNormal_commutes σ E x) _
      have h2 : f.1 σ - ((ideleClassModule M L).ρ σ mE - mE) =
          (ideleClassModule M L).ρ σ mLift - mLift := hσ_eq
      rw [map_add]
      have h3 := eq_add_of_sub_eq h2
      rw [h3]; abel
  -- Now deduce `H¹(Gal(L / K), C_L) = 0` for arbitrary finite Galois `L / K` via Sylow subgroups!
  let : Fintype Gal(L/K) := Fintype.ofFinite _
  intro f
  have hex_p (p : ℕ) (hp : p.Prime) :
      ∃ (d : ℕ) (m : (ideleClassModule K L).V), ¬ (p ∣ d) ∧
        ∀ g : Gal(L/K), d • f.1 g = (ideleClassModule K L).ρ g m - m := by
    have : Fact p.Prime := ⟨hp⟩
    let P : Sylow p Gal(L/K) := Classical.choice inferInstance
    let M : IntermediateField K L := IntermediateField.fixedField P.toSubgroup
    have hM_fix : M.fixingSubgroup = P.toSubgroup :=
      IntermediateField.fixingSubgroup_fixedField P.toSubgroup
    let eP : Gal(L/M) ≃* P.toSubgroup :=
      (IntermediateField.fixingSubgroupEquiv M).symm.trans (MulEquiv.subgroupCongr hM_fix)
    have hP_gal : IsPGroup p Gal(L/M) :=
      P.isPGroup.of_injective eP.toMonoidHom eP.injective
    let inclM : Gal(L/M) →ₜ* Gal(L/K) := galTowerIncl K M L
    let fM : Z1 (ideleClassModule M L).ρ :=
      ⟨fun g ↦ f.1 (inclM g), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
        change f.1 (inclM (g₁ * g₂)) = _; rw [map_mul, f.2.2]; rfl⟩
    obtain ⟨m₀_raw, hm₀⟩ := h_pGroup (Nat.card Gal(L/M)) p hp M hP_gal rfl fM
    let m₀ : (ideleClassModule K L).V := m₀_raw
    obtain ⟨m, hm⟩ := index_smul_H1_coboundary (ideleClassModule K L).ρ P.toSubgroup f m₀ fun h ↦ by
      let gM : Gal(L/M) := eP.symm h
      have hgM : inclM gM = h.1 := by
        change (eP gM).1 = h.1
        rw [eP.apply_symm_apply]
      have h0 := hm₀ gM
      change f.1 (inclM gM) = (ideleClassModule K L).ρ (inclM gM) m₀ - m₀ at h0
      rwa [hgM] at h0
    exact ⟨P.toSubgroup.index, m, P.not_dvd_index, hm⟩
  -- Since `|G| • f` is a coboundary (`H = ⊥`!) and for every prime `p ∣ |G|` some `d_p` with `p ∤ d_p`
  -- makes `d_p • f` a coboundary, a `ℤ`-linear combination of `|G|` and the `d_p`'s equals `1`!
  let I : AddSubgroup ℤ :=
    { carrier := {k : ℤ | ∃ m : (ideleClassModule K L).V,
        ∀ g : Gal(L/K), k • f.1 g = (ideleClassModule K L).ρ g m - m}
      add_mem' := fun {a b} ⟨m₁, h₁⟩ ⟨m₂, h₂⟩ ↦ ⟨m₁ + m₂, fun g ↦ by
        rw [add_smul, h₁ g, h₂ g, map_add]; abel⟩
      zero_mem' := ⟨0, fun g ↦ by simp⟩
      neg_mem' := fun {a} ⟨m, hm⟩ ↦ ⟨-m, fun g ↦ by
        rw [neg_smul, hm g, map_neg]; abel⟩ }
  have hcard_mem : (Fintype.card Gal(L/K) : ℤ) ∈ I := by
    obtain ⟨m, hm⟩ := index_smul_H1_coboundary (ideleClassModule K L).ρ ⊥ f 0 fun h ↦ by
      have h1 : h.1 = 1 := h.2
      rw [h1]; have hf1 := f.2.2 1 1; simp at hf1 ⊢; exact hf1
    refine ⟨m, fun g ↦ ?_⟩
    have hbot : (⊥ : Subgroup Gal(L/K)).index = Fintype.card Gal(L/K) := by
      rw [Subgroup.index_bot, Nat.card_eq_fintype_card]
    rw [← hbot, natCast_zsmul]
    exact hm g
  have h1_mem : (1 : ℤ) ∈ I := by
    -- Let `S` be the prime factors of `Fintype.card Gal(L/K)`; `gcd` of `|G|` and `{d_p | p ∈ S}` is `1`!
    let S : Finset ℕ := (Fintype.card Gal(L/K)).primeFactors
    choose d m hd_ndvd hd_cob using fun p : S ↦ hex_p p.1 (Nat.prime_of_mem_primeFactors p.2)
    have hmem_I : ∀ p : S, (d p : ℤ) ∈ I := fun p ↦ ⟨m p, fun g ↦ by rw [natCast_zsmul]; exact hd_cob p g⟩
    -- Build the ideal generated by `|G|` and `d p` in `ℤ` (= `ℤ`, since no prime divides all generators).
    let J : Ideal ℤ := Ideal.span (insert (Fintype.card Gal(L/K) : ℤ) (Set.range fun p : S ↦ (d p : ℤ)))
    have hJ_le : (J : Set ℤ) ⊆ I := by
      intro k hk
      change k ∈ Ideal.span _ at hk
      refine Submodule.span_induction (fun x hx ↦ ?_) I.zero_mem
        (fun _ _ _ _ ha hb ↦ I.add_mem ha hb)
        (fun r x _ hx ↦ ?_) hk
      · rcases hx with rfl | ⟨p, rfl⟩
        · exact hcard_mem
        · exact hmem_I p
      · obtain ⟨mx, hmx⟩ := hx
        exact ⟨r • mx, fun g ↦ by rw [smul_eq_mul, mul_smul, hmx g, map_zsmul, smul_sub]⟩
    have hJ_top : J = ⊤ := by
      rw [Ideal.eq_top_iff_one]
      have hgen : ∃ g : ℤ, J = Ideal.span {g} := ⟨Submodule.IsPrincipal.generator J,
        (Submodule.IsPrincipal.span_singleton_generator J).symm⟩
      obtain ⟨g, hg⟩ := hgen
      have hg_dvd_card : g ∣ (Fintype.card Gal(L/K) : ℤ) := by
        have hmem : (Fintype.card Gal(L/K) : ℤ) ∈ Ideal.span {g} :=
          hg ▸ Ideal.subset_span (Set.mem_insert _ _)
        exact Ideal.mem_span_singleton.1 hmem
      have hg_nat_dvd : g.natAbs ∣ Fintype.card Gal(L/K) := Int.natCast_dvd_natCast.1 (by
        simpa [Int.natAbs_dvd] using hg_dvd_card)
      have hg_one : g.natAbs = 1 := by
        by_contra hne
        obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hne
        have hpS : p ∈ S := Nat.mem_primeFactors.2 ⟨hp, hpg.trans hg_nat_dvd, Fintype.card_ne_zero⟩
        have hg_dvd_d : g ∣ (d ⟨p, hpS⟩ : ℤ) := by
          have hmem : (d ⟨p, hpS⟩ : ℤ) ∈ Ideal.span {g} :=
            hg ▸ Ideal.subset_span (Set.mem_insert_of_mem _ ⟨⟨p, hpS⟩, rfl⟩)
          exact Ideal.mem_span_singleton.1 hmem
        have hp_dvd_d : p ∣ d ⟨p, hpS⟩ :=
          hpg.trans (Int.natCast_dvd_natCast.1 (by simpa [Int.natAbs_dvd] using hg_dvd_d))
        exact hd_ndvd ⟨p, hpS⟩ hp_dvd_d
      rw [hg, Ideal.mem_span_singleton]
      rcases Int.natAbs_eq_iff.1 hg_one with rfl | rfl
      · exact one_dvd 1
      · exact ⟨-1, by norm_num⟩
    exact hJ_le (hJ_top ▸ Submodule.mem_top)
  obtain ⟨m, hm⟩ := h1_mem
  exact ⟨m, fun g ↦ by simpa using hm g⟩

/-- **Global-to-idelic Albert–Brauer–Hasse–Noether injectivity:** for every finite Galois
extension `L / K` of number fields, `unitsToIdelesH2 : H²(Gal(L / K), Lˣ) →+ H²(Gal(L / K), J_L)`
is injective. -/
theorem unitsToIdelesH2_injective :
    Injective (unitsToIdelesH2 K L) := by
  rw [injective_iff_map_eq_zero]
  intro α hα
  induction α using Submodule.Quotient.induction_on with | H z =>
  obtain ⟨c, -, hc⟩ := (Submodule.Quotient.mk_eq_zero _).1 hα
  -- `fullIdeleToClass ∘ c` is a 1-cocycle of `Gal(L / K)` in `C_L`!
  let fC : Z1 (ideleClassModule K L).ρ :=
    ⟨fun σ ↦ fullIdeleToClass K L (c σ), continuous_of_discreteTopology, fun g₁ g₂ ↦ by
      have hcz : globalUnitsToIdele K L (z.1 (g₁, g₂)) =
          (fullIdeleModule K L).ρ g₁ (c g₂) - c (g₁ * g₂) + c g₁ := hc g₁ g₂
      have h1 := congrArg (fullIdeleToClass K L) hcz
      rw [(exact_globalUnitsToIdele_fullIdeleToClass K _).2 ⟨z.1 (g₁, g₂), rfl⟩,
        map_add, map_sub, fullIdeleToClass_equivariant] at h1
      have h2 : fullIdeleToClass K L (c (g₁ * g₂)) =
          fullIdeleToClass K L (c g₁) + (ideleClassModule K L).ρ g₁ (fullIdeleToClass K L (c g₂)) := by
        rw [← sub_eq_zero]
        have h3 := h1.symm
        exact neg_eq_zero.1 (by convert h3 using 1; abel)
      exact h2⟩
  obtain ⟨mC, hmC⟩ := isTrivialH1_ideleClassModule K fC
  obtain ⟨mJ, hmJ⟩ := fullIdeleToClass_surjective K mC
  -- `c' σ := c σ - (ρ σ mJ - mJ)` lies in `ker fullIdeleToClass = range globalUnitsToIdele`!
  have hex_u (σ : Gal(L/K)) : ∃ u : (globalUnitsModule K L).V,
      globalUnitsToIdele K L u = c σ - ((fullIdeleModule K L).ρ σ mJ - mJ) := by
    refine (exact_globalUnitsToIdele_fullIdeleToClass K _).1 ?_
    rw [map_sub, map_sub, fullIdeleToClass_equivariant, hmJ]
    change fC.1 σ - ((ideleClassModule K L).ρ σ mC - mC) = 0
    rw [hmC σ, sub_self]
  choose u hu using hex_u
  exact (Submodule.Quotient.mk_eq_zero _).2 ⟨u, continuous_of_discreteTopology, fun g₁ g₂ ↦
    globalUnitsToIdele_injective K (by
      change globalUnitsToIdele K L (z.1 (g₁, g₂)) = _
      rw [map_add, map_sub, globalUnitsToIdele_equivariant, hu, hu, hu, map_sub, map_sub,
        ← mul_apply_eq_comp, ← map_mul]
      have h1 : globalUnitsToIdele K L (z.1 (g₁, g₂)) =
          (fullIdeleModule K L).ρ g₁ (c g₂) - c (g₁ * g₂) + c g₁ := hc g₁ g₂
      rw [h1]
      abel)⟩

end GlobalH1AndABHN

end New
