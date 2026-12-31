import Conjectures.Liuxiv.SpecialLinearWhittakerDescent
import Conjectures.Liuxiv.UnitriangularWhittakerCharacter

/-!
# Adelic Whittaker data for the standard upper unitriangular group

Liu, 2612.0205v1, pp. 62–63, proof of Theorem 4.11.
Use a single additive character on the restricted product. An idele
gives a global SL element whose inverse conjugation realizes each
normalized local principal character.
-/

noncomputable section
namespace Liuxiv.AdelicWhittakerDatum

open Matrix RestrictedProduct Filter UnitriangularWhittakerCharacter
open SpecialLinearRestrictedProduct SpecialLinearWhittakerDescent WhittakerPeriodRestriction
open scoped RestrictedProduct

variable {ι : Type*} {F : ι → Type*} [∀ i, Field (F i)]
    (O : ∀ i, Subring (F i)) (n : ℕ)

abbrev AdditiveRing (O : ∀ i, Subring (F i)) := Πʳ i, [F i, O i]

abbrev Ideles (O : ∀ i, Subring (F i)) := Πʳ i, [(F i)ˣ, (O i).toSubmonoid.units]

def integralUpper (O : ∀ i, Subring (F i)) (n : ℕ) (i : ι) :
    Subgroup (upper n (F i)) :=
  (integralGL O (Fin n) i).subgroupOf (upper n (F i))

abbrev Unipotent (O : ∀ i, Subring (F i)) (n : ℕ) := Πʳ i, [upper n (F i), integralUpper O n i]

def embed : Unipotent O n →* General O (Fin n) where
  toFun x := ⟨fun i => (x i).val, x.property⟩
  map_one' := rfl
  map_mul' _ _ := rfl

theorem embed_apply (x : Unipotent O n) (i : ι) : embed O n x i = (x i).val := rfl

theorem embed_injective : Function.Injective (embed O n) := by
  intro x y h
  exact RestrictedProduct.ext _ _ fun i => Subtype.ext (congrArg (fun z => z i) h)

theorem embed_det (x : Unipotent O n) (i : ι) : GeneralLinearGroup.det (embed O n x i) = 1 := by
  apply Units.ext
  exact det_one (x i)

theorem embed_range (g : General O (Fin n)) :
    g ∈ (embed O n).range ↔ ∀ i, g i ∈ upper n (F i) := by
  constructor
  · rintro ⟨x,rfl⟩ i
    exact (x i).property
  · intro h
    exact ⟨⟨fun i => ⟨g i,h i⟩,g.property⟩,rfl⟩

def coords : Unipotent O n →* Multiplicative (AdditiveRing O) :=
  MonoidHom.mk' (fun x => Multiplicative.ofAdd ⟨fun i => simple (x i), by
    filter_upwards [x.property] with i hi
    exact integral_simple (O i) (x i) hi⟩) (by
    intro x y
    apply Multiplicative.toAdd.injective
    exact RestrictedProduct.ext _ _ fun i => simple_mul (x i) (y i))

theorem coords_apply (x : Unipotent O n) (i : ι) :
    (coords O n x).toAdd i = simple (x i) := rfl

theorem unit_lift (i : ι) (x : (F i)ˣ) (h : x ∈ (O i).toSubmonoid.units) :
    ∃ y : (O i)ˣ, Units.map (O i).subtype.toMonoidHom y = x := by
  let y : (O i)ˣ :=
    ⟨⟨x.val,h.1⟩,⟨x.inv,h.2⟩,Subtype.ext x.val_inv,Subtype.ext x.inv_val⟩
  exact ⟨y,Units.ext rfl⟩

def diagonalSL : Ideles O →* Special O (Fin n) where
  toFun b := ⟨fun i => torus n (b i), by
    filter_upwards [b.property] with i hi
    rw [pull_integral]
    obtain ⟨c,hc⟩ := unit_lift O i (b i) hi
    rw [← hc]
    exact integral_torus _ _ _⟩
  map_one' := RestrictedProduct.ext _ _ fun _ => torus_one n
  map_mul' b c := RestrictedProduct.ext _ _ fun i => torus_mul n (b i) (c i)

theorem diagonalSL_apply (b : Ideles O) (i : ι) :
    diagonalSL O n b i = torus n (b i) := rfl

theorem diagonal_image (b : Ideles O) (i : ι) :
    incl (integralGL O (Fin n)) (diagonalSL O n b) i = diagGL n (b i) := rfl

variable (Ψ : Multiplicative (AdditiveRing O) →* ℂˣ)

def character (O : ∀ i, Subring (F i)) (n : ℕ)
    (Ψ : Multiplicative (AdditiveRing O) →* ℂˣ) : Unipotent O n →* ℂ :=
  (Units.coeHom ℂ).comp (Ψ.comp (coords O n))

theorem character_apply (x : Unipotent O n) :
    character O n Ψ x = (Ψ (coords O n x) : ℂ) := rfl

theorem character_trivial (Γ : Subgroup (Unipotent O n))
    (H : Subgroup (Multiplicative (AdditiveRing O))) (hΓ : Γ.map (coords O n) ≤ H)
    (hΨ : H ≤ Ψ.ker) (x : Unipotent O n) (hx : x ∈ Γ) :
    character O n Ψ x = 1 := by
  have h : Ψ (coords O n x) = 1 := hΨ (hΓ ⟨x,hx,rfl⟩)
  rw [character_apply, h, Units.val_one]

section Place

def localChar (O : ∀ i, Subring (F i)) (Ψ : Multiplicative (AdditiveRing O) →* ℂˣ)
    [DecidableEq ι] (i : ι) : Multiplicative (F i) →* ℂˣ :=
  Ψ.comp (singleAddMonoidHom O i).toMultiplicative

def normalized (O : ∀ i, Subring (F i)) (Ψ : Multiplicative (AdditiveRing O) →* ℂˣ)
    [DecidableEq ι] (i : ι) (b : Ideles O) : Multiplicative (F i) →* ℂˣ :=
  (localChar O Ψ i).comp
    (AddMonoidHom.toMultiplicative (AddMonoidHom.mulLeft (↑((b i ^ 2)⁻¹) : F i)))

variable [DecidableEq ι] (i : ι)

theorem localChar_apply (t : F i) :
    localChar O Ψ i (Multiplicative.ofAdd t) =
      Ψ (Multiplicative.ofAdd (RestrictedProduct.single O i t)) := rfl

theorem embed_at (x : upper n (F i)) :
    embed O n (mulSingleMonoidHom (integralUpper O n) i x) =
      mulSingleMonoidHom (integralGL O (Fin n)) i x.val := by
  apply RestrictedProduct.ext
  intro j
  by_cases h : j = i
  · subst j
    simp [embed_apply]
  · simp [embed_apply, mulSingle_eq_of_ne _ _ h]

theorem coords_at (x : upper n (F i)) :
    coords O n (mulSingleMonoidHom (integralUpper O n) i x) =
      Multiplicative.ofAdd (RestrictedProduct.single O i (simple x)) := by
  apply Multiplicative.toAdd.injective
  apply RestrictedProduct.ext
  intro j
  rw [coords_apply]
  by_cases h : j = i
  · subst j
    simp
  · have ho : simple (1 : upper n (F j)) = 0 :=
      congrArg Multiplicative.toAdd (map_one simpleHom)
    simp [mulSingle_eq_of_ne _ _ h, single_eq_of_ne _ _ h, ho]

theorem character_at (x : upper n (F i)) :
    character O n Ψ (mulSingleMonoidHom (integralUpper O n) i x) =
      (principal n (localChar O Ψ i) x : ℂ) := by
  rw [character_apply, coords_at]
  rfl

variable (b : Ideles O)

theorem normalized_apply (t : F i) :
    normalized O Ψ i b (Multiplicative.ofAdd t) =
      localChar O Ψ i (Multiplicative.ofAdd ((↑((b i ^ 2)⁻¹) : F i) * t)) := rfl

theorem relation (t : F i) :
    localChar O Ψ i (Multiplicative.ofAdd t) =
      normalized O Ψ i b (Multiplicative.ofAdd ((↑(b i ^ 2) : F i) * t)) := by
  rw [normalized_apply, ← mul_assoc, Units.inv_mul, one_mul]

theorem conjugate_single (x : upper n (F i)) :
    (incl (integralGL O (Fin n)) (diagonalSL O n b))⁻¹ *
      mulSingleMonoidHom (integralGL O (Fin n)) i x.val *
      incl (integralGL O (Fin n)) (diagonalSL O n b) =
    embed O n (mulSingleMonoidHom (integralUpper O n) i (rescale (b i) x)) := by
  rw [embed_at]
  apply RestrictedProduct.ext
  intro j
  by_cases h : j = i
  · subst j
    simp [diagonal_image, rescale_val]
  · simp [mulSingle_eq_of_ne _ _ h]

theorem principal_at (x : upper n (F i)) :
    character O n Ψ (mulSingleMonoidHom (integralUpper O n) i (rescale (b i) x)) =
      (principal n (normalized O Ψ i b) x : ℂ) := by
  rw [character_at, principal_rescale (b i) _ _ (relation O Ψ i b)]

theorem matched :
    matchesAt (integralGL O (Fin n)) (embed O n) (character O n Ψ)
      (incl (integralGL O (Fin n)) (diagonalSL O n b)) (fun j => upper n (F j))
      (fun j => principal n (normalized O Ψ j b)) i :=
  fun x => ⟨_,conjugate_single O n i b x, principal_at O n Ψ i b x⟩

theorem conductor (c : F i)
    (hc : ∀ z : F i, (∀ t ∈ O i, localChar O Ψ i (Multiplicative.ofAdd (z*t)) = 1) ↔
      (↑(b i ^ 2) : F i) * z ∈ O i) :
    (∀ t ∈ O i, normalized O Ψ i b (Multiplicative.ofAdd (c*t)) = 1) ↔ c ∈ O i := by
  simp only [normalized_apply, ← mul_assoc]
  rw [hc, ← mul_assoc, Units.mul_inv, one_mul]

theorem normalized_unique (φ : Multiplicative (F i) →* ℂˣ)
    (h : ∀ t : F i, localChar O Ψ i (Multiplicative.ofAdd t) =
      φ (Multiplicative.ofAdd ((↑(b i ^ 2) : F i) * t))) :
    normalized O Ψ i b = φ := by
  apply MonoidHom.ext
  intro z
  change normalized O Ψ i b (Multiplicative.ofAdd z.toAdd) = φ z
  rw [normalized_apply, h, ← mul_assoc, Units.mul_inv, one_mul]
  rfl

theorem normalized_ne (h : localChar O Ψ i ≠ 1) : normalized O Ψ i b ≠ 1 := by
  intro eq
  apply h
  apply MonoidHom.ext
  intro a
  change localChar O Ψ i (Multiplicative.ofAdd a.toAdd) = 1
  rw [relation O Ψ i b,eq]
  rfl

theorem primitive_ne (hn : 2 ≤ n) (h : localChar O Ψ i ≠ 1) :
    principal n (normalized O Ψ i b) ≠ 1 :=
  principal_ne_one hn (normalized_ne O Ψ i b h)

end Place

variable [∀ i, TopologicalSpace (F i)] [∀ i, IsTopologicalRing (F i)]

omit [∀ i, IsTopologicalRing (F i)] in
theorem continuous_embed : Continuous (embed O n) :=
  mapAlong_continuous (fun i => upper n (F i)) (fun i => GL (Fin n) (F i))
    (A₁ := fun i => integralUpper O n i) (A₂ := fun i => integralGL O (Fin n) i)
    id (tendsto_id (x := cofinite)) (fun _ => Subtype.val)
    (Eventually.of_forall fun _ _ hx => hx) (fun _ => continuous_subtype_val)

theorem continuous_coords : Continuous (coords O n) :=
  mapAlong_continuous (fun i => upper n (F i)) F
    (A₁ := fun i => integralUpper O n i) (A₂ := fun i => O i)
    id (tendsto_id (x := cofinite)) (fun _ => simple)
    (Eventually.of_forall fun _ x hx => integral_simple _ x hx) (fun _ => simple_continuous)

theorem character_locally (hc : IsLocallyConstant Ψ) :
    IsLocallyConstant (character O n Ψ) :=
  (hc.comp_continuous (continuous_coords O n)).comp Units.val

section Single

variable [DecidableEq ι] (i : ι) (b : Ideles O)

omit [∀ i, IsTopologicalRing (F i)] in
theorem continuous_at_place :
    Continuous (RestrictedProduct.single O i : F i → AdditiveRing O) := by
  let T := {j : ι | j ≠ i}
  have hT : cofinite ≤ 𝓟 T := le_principal_iff.mpr (eventually_cofinite_ne i)
  let g : F i → Πʳ j, [F j, O j]_[𝓟 T] := fun x =>
    ⟨fun j => RestrictedProduct.single O i x j, eventually_principal.mpr fun j hj => by
      change RestrictedProduct.single O i x j ∈ O j
      rw [single_eq_of_ne O x hj]
      exact (O j).zero_mem⟩
  have hg : Continuous g := by
    apply RestrictedProduct.continuous_rng_of_principal.mpr
    exact continuous_single i
  exact (RestrictedProduct.continuous_inclusion hT).comp hg

omit [∀ i, IsTopologicalRing (F i)] in
theorem localChar_locally (hc : IsLocallyConstant Ψ) : IsLocallyConstant (localChar O Ψ i) :=
  hc.comp_continuous (continuous_ofAdd.comp ((continuous_at_place O i).comp continuous_toAdd))

theorem normalized_locally (hc : IsLocallyConstant Ψ) :
    IsLocallyConstant (normalized O Ψ i b) :=
  (localChar_locally O Ψ i hc).comp_continuous
    (continuous_ofAdd.comp ((continuous_const (y := (↑((b i ^ 2)⁻¹) : F i))).mul continuous_toAdd))

theorem principal_lc (hc : IsLocallyConstant Ψ) :
    IsLocallyConstant (principal n (normalized O Ψ i b)) :=
  principal_locally _ (normalized_locally O Ψ i b hc)

end Single

open RestrictedProductFixedVectors MeasureTheory

variable {V : Type*} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (General O (Fin n)) V) (e : V →ₗ[ℂ] ℂ)
    (Γ : Subgroup (Unipotent O n))

theorem period_data (hs : smooth π) (hc : IsLocallyConstant Ψ)
    (H : Subgroup (Multiplicative (AdditiveRing O))) (hΓ : Γ.map (coords O n) ≤ H)
    (hΨ : H ≤ Ψ.ker) (he : ∀ γ ∈ Γ, ∀ x, e (π (embed O n γ) x) = e x) :
    Data π e Γ (embed O n) (character O n Ψ) :=
  ⟨hs,continuous_embed O n,character_locally O n Ψ hc,
    character_trivial O n Ψ Γ H hΓ hΨ,he⟩

omit [∀ i, IsTopologicalRing (F i)] in
theorem open_integral (h : ∀ i, IsOpen (integralGL O (Fin n) i : Set (GL (Fin n) (F i))))
    (i : ι) : IsOpen (integralUpper O n i : Set (upper n (F i))) :=
  (h i).preimage continuous_subtype_val

variable [DecidableEq ι]
    [Fact (∀ i, IsOpen (integralGL O (Fin n) i : Set (GL (Fin n) (F i))))]
    [Fact (∀ i, IsOpen (integralUpper O n i : Set (upper n (F i))))]
    [CompactSpace (Unipotent O n ⧸ Γ)] [MeasurableSpace (Unipotent O n ⧸ Γ)]
    [BorelSpace (Unipotent O n ⧸ Γ)]
    (h : Data π e Γ (embed O n) (character O n Ψ)) (μ : Measure (Unipotent O n ⧸ Γ))
    [IsProbabilityMeasure μ] [SMulInvariantMeasure (Unipotent O n) (Unipotent O n ⧸ Γ) μ]

theorem local_functional (b : Ideles O) (i : ι) :
    WhittakerSphericalTransfer.functional
      (π.comp (mulSingleMonoidHom (integralGL O (Fin n)) i)) (upper n (F i))
      (principal n (normalized O Ψ i b))
      (line π e Γ (embed O n) (character O n Ψ) h μ
        (incl (integralGL O (Fin n)) (diagonalSL O n b))⁻¹) :=
  local_character Γ μ _ π e _ _ h _ _ _ i (matched O n Ψ i b)

end Liuxiv.AdelicWhittakerDatum
