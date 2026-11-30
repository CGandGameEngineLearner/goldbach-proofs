import New.LiteratureInputs.BrumerStarkPrimaryDual

/-! # Actual contragredient action and Fitting transfer on the full ray dual -/

namespace ERH.LiteratureInputs

open New New.OddPart New.BrumerStark NumberField Polynomial

private theorem divOffAct_commute {H G : Type*} [Field H] [NumberField H]
    [Group G] [MulSemiringAction G H]
    (T : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 H))) [StablePrimes G T]
    (g c : G) (hgc : g * c = c * g) (d : divisorsOff H T) :
    divOffAct T g (divOffAct T c d) = divOffAct T c (divOffAct T g d) := by
  apply Subtype.ext
  apply Finsupp.ext
  intro w
  let v := primeAct c⁻¹ (primeAct g⁻¹ w)
  have hw : w = primeAct g (primeAct c v) := by
    dsimp [v]
    rw [primeAct_apply_inv, primeAct_apply_inv]
  have hc : primeAct g (primeAct c v) = primeAct c (primeAct g v) := by
    exact (primeAct_mul g c v).symm.trans
      ((congrArg (fun z ↦ primeAct z v) hgc).trans (primeAct_mul c g v))
  change divAct g (divAct c d.val) w = divAct c (divAct g d.val) w
  calc
    divAct g (divAct c d.val) w = d.val v := by
      rw [hw, divAct_apply, divAct_apply]
    _ = divAct c (divAct g d.val) w := by
      rw [hw, hc, divAct_apply, divAct_apply]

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

/-- The actual Galois and conjugation actions commute on the original class group. -/
theorem layerRayClass_gal_star_commute (g : Gal(Ω / E)) (a : R) :
    (galRayClassAut b g (empty_stable_twist b g false)
      (layerPlacesAbove_stable_twist b g false 𝔮)).toAdditive (cR a) =
    cR ((galRayClassAut b g (empty_stable_twist b g false)
      (layerPlacesAbove_stable_twist b g false 𝔮)).toAdditive a) := by
  obtain ⟨d, rfl⟩ := SelmerLayer.divisorToRay_surjective a
  change (twistRayClassAut b g false _ _).toAdditive
    ((twistRayClassAut b 1 true _ _).toAdditive (SelmerLayer.divisorToRay d)) =
    (twistRayClassAut b 1 true _ _).toAdditive
      ((twistRayClassAut b g false _ _).toAdditive (SelmerLayer.divisorToRay d))
  rw [← divisorToRay_twist, ← divisorToRay_twist,
    ← divisorToRay_twist, ← divisorToRay_twist]
  exact congrArg SelmerLayer.divisorToRay
    (divOffAct_commute _ _ _ (layerTwistAut_mul_conj b 𝔮 g) d)

/-- Actual inverse-precomposition on the full anti-invariant Pontryagin dual. -/
noncomputable def layerRayPontryaginConj (g : Gal(Ω / E)) :
    layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮 →+
      layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮 where
  toFun f := ⟨f.val.comp ((galRayClassAut b g⁻¹ (empty_stable_twist b g⁻¹ false)
      (layerPlacesAbove_stable_twist b g⁻¹ false 𝔮)).toAdditive.toAddMonoidHom), by
    apply AddMonoidHom.ext
    intro a
    change f.val ((galRayClassAut b g⁻¹ _ _).toAdditive (cR a)) =
      -f.val ((galRayClassAut b g⁻¹ _ _).toAdditive a)
    rw [layerRayClass_gal_star_commute]
    exact DFunLike.congr_fun f.property _⟩
  map_zero' := Subtype.ext (AddMonoidHom.zero_comp _)
  map_add' f h := Subtype.ext (AddMonoidHom.add_comp _ _ _)

/-- The source action intertwines with the exact endpoint action. -/
theorem layerQZToBounded_conj_actual {t : ℕ} [NeZero (ℓ ^ B * t)]
    (ht : (ℓ ^ B).Coprime t) (hexp : ∀ a : R, (ℓ ^ B * t) • a = 0)
    (hq : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) (g : Gal(Ω / E))
    (f : layerRayPontryaginMinus (ℓ := ℓ) (b := b) 𝔮) :
    layerQZToBounded 𝔮 ht hexp (layerRayPontryaginConj 𝔮 g f) =
      rayClassDualMinusGal hq g (layerQZToBounded 𝔮 ht hexp f) :=
  layerQZToBounded_conj 𝔮 ht hexp hq g f _ rfl

/-- Fitting membership passes from the full source dual to the bounded target
by a constructed surjection. No submodule-to-Fitting inference is used. -/
theorem fitt_fullRayDual_le_bounded {t : ℕ} [NeZero (ℓ ^ B * t)]
    (ht : (ℓ ^ B).Coprime t) (hexp : ∀ a : R, (ℓ ^ B * t) • a = 0)
    (hq : (ℓ : 𝓞 (maximalRealSubfield E)) ∉ 𝔮.asIdeal) (g : Gal(Ω / E))
    [Module.Finite ℤ_[ℓ][X]
      (Module.AEval' (tensorEnd ℤ_[ℓ] (layerRayPontryaginConj (ℓ := ℓ) (b := b) 𝔮 g)))]
    [Module.Finite ℤ_[ℓ][X] (Module.AEval'
      (rayClassDualMinusGal (O := ℤ_[ℓ]) (b := b) (B := B) hq g))] :
    New.Selmer.fitt ℤ_[ℓ][X]
        (Module.AEval' (tensorEnd ℤ_[ℓ] (layerRayPontryaginConj (ℓ := ℓ) (b := b) 𝔮 g))) ≤
      New.Selmer.fitt ℤ_[ℓ][X] (Module.AEval'
        (rayClassDualMinusGal (O := ℤ_[ℓ]) (b := b) (B := B) hq g)) := by
  apply fitt_tensor_le_of_span _ _ (layerQZToBounded 𝔮 ht hexp)
    (layerQZToBounded_conj_actual 𝔮 ht hexp hq g)
  rw [Set.range_eq_univ.mpr (layerQZToBounded_surjective 𝔮 ht hexp)]
  exact Submodule.span_univ

end Layer

end ERH.LiteratureInputs
