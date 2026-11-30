import Lib.CM.Colmez.TangentRestriction
import Lib.CM.Colmez.GluePoints

/-!
# Integral tangent vectors from tangent vectors over a standard cover

Let `A` be a commutative group scheme over `Spec 𝓞 K`, and `g_j` elements of `𝓞 K` generating
the unit ideal, with localisations `S_j = 𝓞 K[1/g_j]` inside `K`. Suppose that for each `j` the
zero section over `S_j` lies in an étale chart of `A`. If `y_j` are tangent vectors of `A` over
the `S_j` which all restrict to one tangent vector `τ` over `K`, there is an integral tangent
vector (over `𝓞 K`) whose restriction to `K` is `τ` (`exists_isIntegralTangent_of_local`).

The points `y_j` are glued by `New.exists_unique_point_of_span_eq_top` (erh-26,
`GluePoints.lean`: points of a scheme with values in a ring glue along a standard cover): `S_j[ε]` is the localisation of `𝓞 K[ε]` away
from `g_j` (`isLocalizationAway_dual`), and on a common target of `S_i[ε]` and `S_j[ε]` the two
points factor through `𝓞 K[1/(g_i g_j)][ε]`, where they are equal because their restrictions to
`K[ε]` are (`eq_of_dualRestrict_eq`). No separatedness of `A` is used.
-/

noncomputable section

namespace New.Arakelov

open CategoryTheory AlgebraicGeometry TrivSqZeroExt CommRingCat NumberField

/-- Two points of a scheme with values in `R` that agree on a standard cover of `Spec R` are
equal (the uniqueness in `New.exists_unique_point_of_span_eq_top`). -/
theorem point_ext_of_span_eq_top {R : Type} [CommRing R] {X : Scheme} {J : Type}
    (f : J → R) (hf : Ideal.span (Set.range f) = ⊤)
    (S : J → Type) [∀ j, CommRing (S j)] [∀ j, Algebra R (S j)]
    [∀ j, IsLocalization.Away (f j) (S j)] {Y Y' : Spec (of R) ⟶ X}
    (h : ∀ j, Spec.map (ofHom (algebraMap R (S j))) ≫ Y =
      Spec.map (ofHom (algebraMap R (S j))) ≫ Y') : Y = Y' := by
  refine (exists_unique_point_of_span_eq_top f S X hf
    (fun j ↦ Spec.map (ofHom (algebraMap R (S j))) ≫ Y) fun i j D a b hab ↦ ?_).unique
    (fun _ ↦ rfl) (fun j ↦ (h j).symm)
  rw [← Spec.map_comp_assoc, ← Spec.map_comp_assoc, hab]

/-- A ring homomorphism out of a localisation is injective if its restriction to the base ring
is. -/
lemma injective_of_comp_algebraMap {R S P : Type*} [CommRing R] [CommRing S] [CommRing P]
    [Algebra R S] (M : Submonoid R) [IsLocalization M S] (ρ : S →+* P)
    (h : Function.Injective (ρ.comp (algebraMap R S))) : Function.Injective ρ := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨a, s⟩, has⟩ := IsLocalization.surj M x
  have h1 : (ρ.comp (algebraMap R S)) a = (ρ.comp (algebraMap R S)) 0 := by
    rw [RingHom.comp_apply, ← has, map_mul, hx, zero_mul, map_zero]
  rw [h h1, map_zero] at has
  exact (IsUnit.mul_left_eq_zero (IsLocalization.map_units S s)).1 has

variable {K : Type} [Field K] [NumberField K] {A : Over (Spec (of (𝓞 K)))} [AddObj A]
  {ι : Type} {V : A.left.Opens} {z : ι → Γ(A.left, V)}

omit [NumberField K] [AddObj A] in
lemma dualRestrict_eq_of_eq {C C' : Type} [CommRing C] [CommRing C']
    {t : Spec (of (TrivSqZeroExt C C)) ⟶ Spec (of (𝓞 K))}
    {t' : Spec (of (TrivSqZeroExt C' C')) ⟶ Spec (of (𝓞 K))} {χ χ' : C →+* C'} (h : χ = χ')
    (h1 : Spec.map (ofHom (dualMap χ)) ≫ t = t') (h2 : Spec.map (ofHom (dualMap χ')) ≫ t = t')
    (y : Over.mk t ⟶ A) : dualRestrict χ h1 y = dualRestrict χ' h2 y := by
  subst h
  rfl

/-- **Agreement on a common target.** Tangent vectors `y₁`, `y₂` of `A` over two localisations
`S₁`, `S₂` of `𝓞 K` with the same restriction to `K`, the zero section over `S₁` lying in an
étale chart: for ring homomorphisms `a : S₁[ε] → D`, `b : S₂[ε] → D` that agree on `𝓞 K[ε]`,
the `D`-points `y₁ ∘ a` and `y₂ ∘ b` are equal. -/
lemma left_eq_of_common_target {g₁ g₂ : 𝓞 K} {S₁ S₂ : Type} [CommRing S₁] [CommRing S₂]
    [Algebra (𝓞 K) S₁] [Algebra (𝓞 K) S₂] [IsLocalization.Away g₁ S₁] [IsLocalization.Away g₂ S₂]
    (ρ₁ : S₁ →+* K) (ρ₂ : S₂ →+* K)
    (hρ₁ : ρ₁.comp (algebraMap (𝓞 K) S₁) = algebraMap (𝓞 K) K)
    (hρ₂ : ρ₂.comp (algebraMap (𝓞 K) S₂) = algebraMap (𝓞 K) K)
    (hz : IsEtaleChart A.hom V z)
    {t₁ : Spec (of (TrivSqZeroExt S₁ S₁)) ⟶ Spec (of (𝓞 K))}
    {t₂ : Spec (of (TrivSqZeroExt S₂ S₂)) ⟶ Spec (of (𝓞 K))}
    (ht₁ : Spec.map (ofHom (dualMap (algebraMap (𝓞 K) S₁))) ≫ intDualBase K = t₁)
    (ht₂ : Spec.map (ofHom (dualMap (algebraMap (𝓞 K) S₂))) ≫ intDualBase K = t₂)
    (h0 : LandsIn (0 : Over.mk t₁ ⟶ A).left V)
    {τ : Over.mk (genDualBase K) ⟶ A} {y₁ : Over.mk t₁ ⟶ A} {y₂ : Over.mk t₂ ⟶ A}
    (hy₁ : IsInfinitesimal (dualFst S₁) y₁) (hy₂ : IsInfinitesimal (dualFst S₂) y₂)
    (hτ₁ : ∀ h, dualRestrict ρ₁ h y₁ = τ) (hτ₂ : ∀ h, dualRestrict ρ₂ h y₂ = τ)
    {D : CommRingCat} (a : of (TrivSqZeroExt S₁ S₁) ⟶ D) (b : of (TrivSqZeroExt S₂ S₂) ⟶ D)
    (hab : ofHom (dualMap (algebraMap (𝓞 K) S₁)) ≫ a =
      ofHom (dualMap (algebraMap (𝓞 K) S₂)) ≫ b) :
    Spec.map a ≫ y₁.left = Spec.map b ≫ y₂.left := by
  -- the localisation away from `g₁ g₂` and its maps
  let T := Localization.Away (g₁ * g₂)
  have hu : IsUnit (algebraMap (𝓞 K) T (g₁ * g₂)) := IsLocalization.Away.algebraMap_isUnit _
  have hu₁ : IsUnit (algebraMap (𝓞 K) T g₁) := by
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_left hu
  have hu₂ : IsUnit (algebraMap (𝓞 K) T g₂) := by
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  let α : S₁ →+* T := IsLocalization.Away.lift g₁ hu₁
  let β : S₂ →+* T := IsLocalization.Away.lift g₂ hu₂
  have hα : α.comp (algebraMap (𝓞 K) S₁) = algebraMap (𝓞 K) T :=
    IsLocalization.Away.lift_comp g₁ hu₁
  have hβ : β.comp (algebraMap (𝓞 K) S₂) = algebraMap (𝓞 K) T :=
    IsLocalization.Away.lift_comp g₂ hu₂
  have hK₁ : IsUnit (algebraMap (𝓞 K) K g₁) := by
    rw [← hρ₁]
    exact (IsLocalization.Away.algebraMap_isUnit g₁).map ρ₁
  have hK₂ : IsUnit (algebraMap (𝓞 K) K g₂) := by
    rw [← hρ₂]
    exact (IsLocalization.Away.algebraMap_isUnit g₂).map ρ₂
  have hK : IsUnit (algebraMap (𝓞 K) K (g₁ * g₂)) := by
    rw [map_mul]
    exact hK₁.mul hK₂
  let ρ : T →+* K := IsLocalization.Away.lift (g₁ * g₂) hK
  have hρ : ρ.comp (algebraMap (𝓞 K) T) = algebraMap (𝓞 K) K :=
    IsLocalization.Away.lift_comp (g₁ * g₂) hK
  have hρα : ρ.comp α = ρ₁ :=
    IsLocalization.ringHom_ext (Submonoid.powers g₁) (by rw [RingHom.comp_assoc, hα, hρ, hρ₁])
  have hρβ : ρ.comp β = ρ₂ :=
    IsLocalization.ringHom_ext (Submonoid.powers g₂) (by rw [RingHom.comp_assoc, hβ, hρ, hρ₂])
  have hρ_inj : Function.Injective ρ :=
    injective_of_comp_algebraMap (Submonoid.powers (g₁ * g₂)) ρ
      (by rw [hρ]; exact FaithfulSMul.algebraMap_injective (𝓞 K) K)
  -- the bases
  let tT : Spec (of (TrivSqZeroExt T T)) ⟶ Spec (of (𝓞 K)) :=
    Spec.map (ofHom (dualMap (algebraMap (𝓞 K) T))) ≫ intDualBase K
  have hα_t : Spec.map (ofHom (dualMap α)) ≫ t₁ = tT := by
    rw [← ht₁, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← dualMap_comp, hα]
  have hβ_t : Spec.map (ofHom (dualMap β)) ≫ t₂ = tT := by
    rw [← ht₂, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← dualMap_comp, hβ]
  have hρ_t : Spec.map (ofHom (dualMap ρ)) ≫ tT = genDualBase K := by
    simp only [tT]
    rw [← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← dualMap_comp, hρ]
    rfl
  -- the two restrictions to `T[ε]` agree, because their restrictions to `K[ε]` do
  have h_eq : dualRestrict α hα_t y₁ = dualRestrict β hβ_t y₂ := by
    refine eq_of_dualRestrict_eq hz (zero_landsIn_of_dualMap α hα_t h0) hρ_inj hρ_t
      (isInfinitesimal_dualRestrict α hα_t hy₁) (isInfinitesimal_dualRestrict β hβ_t hy₂) ?_
    have hc₁ : Spec.map (ofHom (dualMap (ρ.comp α))) ≫ t₁ = genDualBase K := by
      rw [dualMap_comp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hα_t, hρ_t]
    have hc₂ : Spec.map (ofHom (dualMap (ρ.comp β))) ≫ t₂ = genDualBase K := by
      rw [dualMap_comp, CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, hβ_t, hρ_t]
    rw [dualRestrict_dualRestrict α ρ hα_t hρ_t hc₁, dualRestrict_dualRestrict β ρ hβ_t hρ_t hc₂,
      dualRestrict_eq_of_eq hρα hc₁ (by rw [← hρα]; exact hc₁),
      dualRestrict_eq_of_eq hρβ hc₂ (by rw [← hρβ]; exact hc₂), hτ₁, hτ₂]
  -- the common target receives `T[ε]`
  let _ := dualAlgebra (𝓞 K) T
  have : IsLocalization.Away (inl (g₁ * g₂) : TrivSqZeroExt (𝓞 K) (𝓞 K)) (TrivSqZeroExt T T) :=
    isLocalizationAway_dual (g₁ * g₂)
  let c : TrivSqZeroExt (𝓞 K) (𝓞 K) →+* D := a.hom.comp (dualMap (algebraMap (𝓞 K) S₁))
  have hc : c = b.hom.comp (dualMap (algebraMap (𝓞 K) S₂)) :=
    congrArg CommRingCat.Hom.hom hab
  have hcu : IsUnit (c (inl (g₁ * g₂))) := by
    have h1 : IsUnit (c (inl g₁)) := by
      have : c (inl g₁) = a.hom (inl (algebraMap (𝓞 K) S₁ g₁)) := by
        simp [c, dualMap]
      rw [this]
      exact (isUnit_inl_iff.2 (IsLocalization.Away.algebraMap_isUnit g₁)).map a.hom
    have h2 : IsUnit (c (inl g₂)) := by
      have : c (inl g₂) = b.hom (inl (algebraMap (𝓞 K) S₂ g₂)) := by
        rw [hc]
        simp [dualMap]
      rw [this]
      exact (isUnit_inl_iff.2 (IsLocalization.Away.algebraMap_isUnit g₂)).map b.hom
    rw [inl_mul, map_mul]
    exact h1.mul h2
  let lam : TrivSqZeroExt T T →+* D := IsLocalization.Away.lift (inl (g₁ * g₂)) hcu
  have hlam : lam.comp (dualMap (algebraMap (𝓞 K) T)) = c :=
    IsLocalization.Away.lift_comp (inl (g₁ * g₂)) hcu
  have hlam_a : lam.comp (dualMap α) = a.hom := by
    let _ := dualAlgebra (𝓞 K) S₁
    have : IsLocalization.Away (inl g₁ : TrivSqZeroExt (𝓞 K) (𝓞 K)) (TrivSqZeroExt S₁ S₁) :=
      isLocalizationAway_dual g₁
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (inl g₁ : TrivSqZeroExt (𝓞 K) (𝓞 K))) ?_
    change (lam.comp (dualMap α)).comp (dualMap (algebraMap (𝓞 K) S₁)) =
      a.hom.comp (dualMap (algebraMap (𝓞 K) S₁))
    rw [RingHom.comp_assoc, ← dualMap_comp, hα, hlam]
  have hlam_b : lam.comp (dualMap β) = b.hom := by
    let _ := dualAlgebra (𝓞 K) S₂
    have : IsLocalization.Away (inl g₂ : TrivSqZeroExt (𝓞 K) (𝓞 K)) (TrivSqZeroExt S₂ S₂) :=
      isLocalizationAway_dual g₂
    refine IsLocalization.ringHom_ext
      (Submonoid.powers (inl g₂ : TrivSqZeroExt (𝓞 K) (𝓞 K))) ?_
    change (lam.comp (dualMap β)).comp (dualMap (algebraMap (𝓞 K) S₂)) =
      b.hom.comp (dualMap (algebraMap (𝓞 K) S₂))
    rw [RingHom.comp_assoc, ← dualMap_comp, hβ, hlam, hc]
  have ha : a = ofHom (dualMap α) ≫ ofHom lam := by
    rw [← CommRingCat.ofHom_comp, hlam_a]
    rfl
  have hb : b = ofHom (dualMap β) ≫ ofHom lam := by
    rw [← CommRingCat.ofHom_comp, hlam_b]
    rfl
  calc Spec.map a ≫ y₁.left = Spec.map (ofHom lam) ≫ (dualRestrict α hα_t y₁).left := by
        rw [dualRestrict_left, ha, Spec.map_comp, Category.assoc]
    _ = Spec.map (ofHom lam) ≫ (dualRestrict β hβ_t y₂).left := by rw [h_eq]
    _ = Spec.map b ≫ y₂.left := by
        rw [dualRestrict_left, hb, Spec.map_comp, Category.assoc]

/-- **Integral tangent vectors from tangent vectors over a standard cover.** -/
theorem exists_isIntegralTangent_of_local {J : Type} (g : J → 𝓞 K)
    (hg : Ideal.span (Set.range g) = ⊤)
    (S : J → Type) [∀ j, CommRing (S j)] [∀ j, Algebra (𝓞 K) (S j)]
    [∀ j, IsLocalization.Away (g j) (S j)]
    (ρ : ∀ j, S j →+* K) (hρ : ∀ j, (ρ j).comp (algebraMap (𝓞 K) (S j)) = algebraMap (𝓞 K) K)
    {κ : J → Type} (W : J → A.left.Opens) (w : ∀ j, κ j → Γ(A.left, W j))
    (hw : ∀ j, IsEtaleChart A.hom (W j) (w j))
    (t : ∀ j, Spec (of (TrivSqZeroExt (S j) (S j))) ⟶ Spec (of (𝓞 K)))
    (ht : ∀ j, Spec.map (ofHom (dualMap (algebraMap (𝓞 K) (S j)))) ≫ intDualBase K = t j)
    (h0 : ∀ j, LandsIn (0 : Over.mk (t j) ⟶ A).left (W j))
    (τ : Over.mk (genDualBase K) ⟶ A)
    (y : ∀ j, Over.mk (t j) ⟶ A) (hy : ∀ j, IsInfinitesimal (dualFst (S j)) (y j))
    (hyτ : ∀ j h, dualRestrict (ρ j) h (y j) = τ) :
    ∃ Y : Over.mk (intDualBase K) ⟶ A, IsIntegralTangent A Y ∧ genericTangent A Y = τ := by
  have hJ : Nonempty J := by
    by_contra hJ
    rw [not_nonempty_iff] at hJ
    rw [Set.range_eq_empty, Ideal.span_empty] at hg
    exact bot_ne_top hg
  let _ : ∀ j, Algebra (TrivSqZeroExt (𝓞 K) (𝓞 K)) (TrivSqZeroExt (S j) (S j)) :=
    fun j ↦ dualAlgebra (𝓞 K) (S j)
  have : ∀ j, IsLocalization.Away (inl (g j) : TrivSqZeroExt (𝓞 K) (𝓞 K))
      (TrivSqZeroExt (S j) (S j)) := fun j ↦ isLocalizationAway_dual (g j)
  have h_span : Ideal.span (Set.range fun j ↦ (inl (g j) : TrivSqZeroExt (𝓞 K) (𝓞 K))) = ⊤ := by
    have h := congrArg (Ideal.map (inlHom (𝓞 K) (𝓞 K))) hg
    rw [Ideal.map_span, Ideal.map_top, ← Set.range_comp] at h
    exact h
  -- glue
  obtain ⟨Y₀, hY₀, -⟩ := exists_unique_point_of_span_eq_top
    (fun j ↦ (inl (g j) : TrivSqZeroExt (𝓞 K) (𝓞 K)))
    (fun j ↦ TrivSqZeroExt (S j) (S j)) A.left h_span (fun j ↦ (y j).left) fun i j D a b hab ↦
      left_eq_of_common_target (g₁ := g i) (g₂ := g j) (ρ i) (ρ j) (hρ i) (hρ j) (hw i) (ht i) (ht j) (h0 i) (hy i) (hy j)
        (hyτ i) (hyτ j) a b hab
  have hY₀' (j : J) : Spec.map (ofHom (dualMap (algebraMap (𝓞 K) (S j)))) ≫ Y₀ = (y j).left :=
    hY₀ j
  -- the glued point lies over the base
  have h_base : Y₀ ≫ A.hom = intDualBase K := by
    refine point_ext_of_span_eq_top (fun j ↦ (inl (g j) : TrivSqZeroExt (𝓞 K) (𝓞 K))) h_span
      (fun j ↦ TrivSqZeroExt (S j) (S j)) fun j ↦ ?_
    change Spec.map (ofHom (dualMap (algebraMap (𝓞 K) (S j)))) ≫ Y₀ ≫ A.hom =
      Spec.map (ofHom (dualMap (algebraMap (𝓞 K) (S j)))) ≫ intDualBase K
    rw [← Category.assoc, hY₀' j, ht j]
    exact Over.w (y j)
  let Y : Over.mk (intDualBase K) ⟶ A := Over.homMk Y₀ h_base
  have hY (j : J) : dualRestrict (algebraMap (𝓞 K) (S j)) (ht j) Y = y j := by
    ext1
    exact hY₀' j
  refine ⟨Y, ?_, ?_⟩
  · -- it vanishes modulo `ε`: check on the cover of `Spec 𝓞 K`
    apply Over.OverMorphism.ext
    change Spec.map (dualFst (𝓞 K)) ≫ Y₀ =
      (0 : Over.mk (Spec.map (dualFst (𝓞 K)) ≫ intDualBase K) ⟶ A).left
    refine point_ext_of_span_eq_top g hg S fun j ↦ ?_
    have h_ring : (ofHom (algebraMap (𝓞 K) (S j)) : of (𝓞 K) ⟶ of (S j)) =
        ofHom (algebraMap (𝓞 K) (S j)) := rfl
    have h_sq : Spec.map (ofHom (algebraMap (𝓞 K) (S j))) ≫ Spec.map (dualFst (𝓞 K)) =
        Spec.map (dualFst (S j)) ≫ Spec.map (ofHom (dualMap (algebraMap (𝓞 K) (S j)))) := by
      rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
        fstHom_comp_dualMap]
    have h_t : Spec.map (ofHom (algebraMap (𝓞 K) (S j))) ≫ Spec.map (dualFst (𝓞 K)) ≫
        intDualBase K = Spec.map (dualFst (S j)) ≫ t j := by
      rw [← Category.assoc, h_sq, Category.assoc, ht j]
    rw [← Category.assoc, h_sq, Category.assoc, hY₀' j, (hy j).map_comp_left,
      comp_zero_left (A := A) _ h_t]
  · -- its restriction to `K[ε]` is `τ`
    obtain ⟨j⟩ := hJ
    have hρt : Spec.map (ofHom (dualMap (ρ j))) ≫ t j = genDualBase K := by
      rw [← ht j, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp, ← dualMap_comp, hρ j]
      rfl
    have hc : Spec.map (ofHom (dualMap ((ρ j).comp (algebraMap (𝓞 K) (S j))))) ≫ intDualBase K =
        genDualBase K := by
      rw [hρ j]
      rfl
    have h_gen : genericTangent A Y = dualRestrict (algebraMap (𝓞 K) K) rfl Y := rfl
    rw [h_gen, ← hyτ j hρt, ← hY j, dualRestrict_dualRestrict _ _ (ht j) hρt hc]
    exact (dualRestrict_eq_of_eq (hρ j) hc rfl Y).symm

end New.Arakelov
