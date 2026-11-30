import New.LiteratureInputs.BrumerStarkDual

/-! # The full Pontryagin dual surjects onto the actual bounded primary dual

The source retains every character. The modulus includes its prime-to-primary
factor. The projection and all compatibility statements are constructed here;
there is no assumed equivariant map or Fitting membership.
-/

namespace ERH.LiteratureInputs

open New New.OddPart NumberField

variable {A C D : Type*} [AddCommGroup A] [AddCommGroup C] [AddCommGroup D]

/-- Postcomposition preserves anti-invariant characters. -/
def antiInvariantPostcomp (c : A →+ A) (f : C →+ D) :
    antiInvariantDual C c →+ antiInvariantDual D c where
  toFun x := ⟨f.comp x.val, by
    ext a
    change f (x.val (c a)) = -f (x.val a)
    have hx := DFunLike.congr_fun x.property a
    change x.val (c a) = -x.val a at hx
    rw [hx, map_neg]⟩
  map_zero' := by ext a; exact map_zero f
  map_add' x y := by ext a; exact map_add f (x.val a) (y.val a)

/-- The actual full dual to primary coefficient projection. -/
noncomputable def qzDualToPrimary {k t : ℕ} [NeZero (k * t)] (ht : k.Coprime t)
    (c : A →+ A) (hexp : ∀ a : A, (k * t) • a = 0) :
    antiInvariantDual QZ c →+ antiInvariantDual (ZMod k) c :=
  (antiInvariantPostcomp c (SelmerLayer.projectPrimary ht)).comp
    (finiteDualEquivQZ (k * t) c hexp).symm.toAddMonoidHom

/-- Projection onto bounded primary characters loses no target character. -/
theorem qzDualToPrimary_surjective {k t : ℕ} [NeZero (k * t)] (ht : k.Coprime t)
    (c : A →+ A) (hexp : ∀ a : A, (k * t) • a = 0) :
    Function.Surjective (qzDualToPrimary ht c hexp) := by
  intro x
  let xfull := antiInvariantPostcomp c (SelmerLayer.includePrimary ht) x
  refine ⟨finiteDualEquivQZ (k * t) c hexp xfull, ?_⟩
  change antiInvariantPostcomp c (SelmerLayer.projectPrimary ht)
    ((finiteDualEquivQZ (k * t) c hexp).symm
      (finiteDualEquivQZ (k * t) c hexp xfull)) = x
  rw [AddEquiv.symm_apply_apply]
  ext a
  exact SelmerLayer.project_include ht (x.val a)

/-- Exact compatibility with precomposition, hence with inverse Galois action. -/
theorem qzDualToPrimary_precomp {k t : ℕ} [NeZero (k * t)] (ht : k.Coprime t)
    (c : A →+ A) (hexp : ∀ a : A, (k * t) • a = 0) (g : A →+ A)
    (f f' : antiInvariantDual QZ c) (h : f'.val = f.val.comp g) :
    (qzDualToPrimary ht c hexp f').val =
      (qzDualToPrimary ht c hexp f).val.comp g := by
  have hf : ((finiteDualEquivQZ (k * t) c hexp).symm f').val =
      ((finiteDualEquivQZ (k * t) c hexp).symm f).val.comp g := by
    ext a
    apply QZ.ofZMod_injective
    change (finiteDualEquivQZ (k * t) c hexp
        ((finiteDualEquivQZ (k * t) c hexp).symm f')).val a =
      (finiteDualEquivQZ (k * t) c hexp
        ((finiteDualEquivQZ (k * t) c hexp).symm f)).val (g a)
    rw [AddEquiv.apply_symm_apply, AddEquiv.apply_symm_apply]
    exact DFunLike.congr_fun h a
  ext a
  change SelmerLayer.projectPrimary ht
      (((finiteDualEquivQZ (k * t) c hexp).symm f').val a) =
    SelmerLayer.projectPrimary ht
      (((finiteDualEquivQZ (k * t) c hexp).symm f).val (g a))
  exact congrArg (SelmerLayer.projectPrimary ht) (DFunLike.congr_fun hf a)


section Layer

variable {ℓ b B : ℕ} [ThePrime ℓ] {E : Type} [Field E] [NumberField E]
  [IsCMField E] [Algebra E Ω] (𝔮 : FinPlace (maximalRealSubfield E))

local notation "R" => Additive (IdeleRayClassGroup (layerField ℓ E b) ∅
  (layerPlacesAbove ℓ E b 𝔮))
local notation "cR" => AddEquiv.toAddMonoidHom (MulEquiv.toAdditive
  (starRayClassAut b (empty_stable_twist b 1 true)
    (layerPlacesAbove_stable_twist b 1 true 𝔮)))
local notation "M" => rayClassDualMinus ℓ E ℤ_[ℓ] b B ∅ (layerPlacesAbove ℓ E b 𝔮)
  (empty_stable_twist b 1 true) (layerPlacesAbove_stable_twist b 1 true 𝔮)

/-- The anti-invariant Pontryagin dual of the actual layer ray class group. -/
noncomputable abbrev layerRayPontryaginMinus := antiInvariantDual QZ cR

/-- Construct the map from the full source dual to the exact bounded target. -/
noncomputable def layerQZToBounded {t : ℕ} [NeZero (ℓ ^ B * t)]
    (ht : (ℓ ^ B).Coprime t) (hexp : ∀ a : R, (ℓ ^ B * t) • a = 0) :
    layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮 →+ M where
  toFun f := ⟨(SelmerLayer.boundedCoeff ℓ B).symm.toAddMonoidHom.comp
      (qzDualToPrimary ht cR hexp f).val, fun a ↦ by
    have h := DFunLike.congr_fun (qzDualToPrimary ht cR hexp f).property a
    change (qzDualToPrimary ht cR hexp f).val (cR a) =
      -(qzDualToPrimary ht cR hexp f).val a at h
    change (SelmerLayer.boundedCoeff ℓ B).symm
      ((qzDualToPrimary ht cR hexp f).val (cR a)) = _
    rw [h, map_neg]
    rfl⟩
  map_zero' := by
    apply Subtype.ext
    change (SelmerLayer.boundedCoeff ℓ B).symm.toAddMonoidHom.comp
      (qzDualToPrimary ht cR hexp 0).val = 0
    rw [map_zero]
    exact AddMonoidHom.comp_zero _
  map_add' f g := by
    apply Subtype.ext
    change (SelmerLayer.boundedCoeff ℓ B).symm.toAddMonoidHom.comp
      (qzDualToPrimary ht cR hexp (f + g)).val =
      (SelmerLayer.boundedCoeff ℓ B).symm.toAddMonoidHom.comp
        (qzDualToPrimary ht cR hexp f).val +
      (SelmerLayer.boundedCoeff ℓ B).symm.toAddMonoidHom.comp
        (qzDualToPrimary ht cR hexp g).val
    rw [map_add]
    exact AddMonoidHom.comp_add _ _ _

/-- The constructed map is surjective on the actual module in the endpoint. -/
theorem layerQZToBounded_surjective {t : ℕ} [NeZero (ℓ ^ B * t)]
    (ht : (ℓ ^ B).Coprime t) (hexp : ∀ a : R, (ℓ ^ B * t) • a = 0) :
    Function.Surjective (layerQZToBounded 𝔮 ht hexp) := by
  intro x
  let xp : antiInvariantDual (ZMod (ℓ ^ B)) cR :=
    ⟨(SelmerLayer.boundedCoeff ℓ B).toAddMonoidHom.comp x.val, by
      apply AddMonoidHom.ext
      intro a
      change (SelmerLayer.boundedCoeff ℓ B) (x.val (cR a)) =
        -(SelmerLayer.boundedCoeff ℓ B) (x.val a)
      have hx : x.val (cR a) = -x.val a := x.property a
      rw [hx, map_neg]⟩
  obtain ⟨f, hf⟩ := qzDualToPrimary_surjective ht cR hexp xp
  refine ⟨f, ?_⟩
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro a
  change (SelmerLayer.boundedCoeff ℓ B).symm
    ((qzDualToPrimary ht cR hexp f).val a) = x.val a
  rw [hf]
  exact (SelmerLayer.boundedCoeff ℓ B).symm_apply_apply _

/-- The original inverse Galois action is preserved, with no assumed map. -/
theorem layerQZToBounded_conj {t : ℕ} [NeZero (ℓ ^ B * t)]
    (ht : (ℓ ^ B).Coprime t) (hexp : ∀ a : R, (ℓ ^ B * t) • a = 0)
    (hq : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) (g : Gal(Ω / E))
    (f f' : layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮)
    (hf : f'.val = f.val.comp ((galRayClassAut b g⁻¹ (empty_stable_twist b g⁻¹ false)
      (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮)).toAdditive.toAddMonoidHom)) :
    layerQZToBounded 𝔮 ht hexp f' =
      rayClassDualMinusGal hq g (layerQZToBounded 𝔮 ht hexp f) := by
  apply Subtype.ext
  apply AddMonoidHom.ext
  intro a
  exact congrArg (SelmerLayer.boundedCoeff ℓ B).symm
    (DFunLike.congr_fun (qzDualToPrimary_precomp ht cR hexp _ f f' hf) a)

/-- The exponent is supplied for cofinally many depths on the same class group. -/
theorem exists_layerRayClass_primaryExponent (B₀ : ℕ) :
    ∃ B ≥ B₀, ∃ t : ℕ, 0 < t ∧ (ℓ ^ B).Coprime t ∧
      ∀ a : R, (ℓ ^ B * t) • a = 0 := by
  obtain ⟨B, hB, t, ht, hcop, hn⟩ :=
    SelmerLayer.fullModulus (finite_layerPlacesAbove (ℓ := ℓ) (E := E) b 𝔮)
      (Fact.out : Nat.Prime ℓ) B₀
  refine ⟨B, hB, t, ht, hcop, ?_⟩
  intro a
  obtain ⟨d, rfl⟩ := SelmerLayer.divisorToRay_surjective a
  rw [← map_nsmul]
  exact SelmerLayer.divisorToRay_zero (hn d)

end Layer

end ERH.LiteratureInputs

