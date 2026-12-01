import New.Derivatives.Vacuum.AbelianPower
import New.Derivatives.Vacuum.MarkedDeterminantOnCMVariety

/-!
# The two models of a power of an abelian scheme, and node (S) for `powObj`

Two iterated products are in use: `New.Arakelov.iterProd X n` (carbon-4; `X^(n+1)` with the new
factor on the right, `iterProd X (n+1) = iterProd X n ⊗ X`), on which the Faltings height of a
power is computed, and `New.powObj X n` (erh-12, T7; the new factor on the left,
`powObj X (n+1) = X ⊗ powObj X n`), on which matrices act (`New.matEnd`) and in which the Serre
tensor construction and the stable product isomorphism are written.

* `New.exists_iterProd_iso_powObj`: an additive isomorphism `iterProd X n ≅ powObj X n`, for an
  abelian scheme `X` over any base.
* `ERH.BottomCMModelFamily.faltingsHeight_eq_finrank_mul_of_complex_powObj_iso`: node (S) with
  the isomorphism of complex varieties stated on `powObj`:
  `powObj X_s (m - 1) ≅ powObj X_0 ([P.E s : P.F] * m - 1)`, additive, gives
  `faltingsHeight A_s = [P.E s : P.F] · M.height Φ_vac`.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry CommRingCat
  NumberField

namespace New

open Arakelov

/-- **The two iterated products of an abelian scheme are additively isomorphic.** -/
theorem exists_iterProd_iso_powObj {S : Scheme.{0}} (X : Over S) [IsAbelianScheme X] (n : ℕ) :
    ∃ e : iterProd X n ≅ powObj X n, IsAdditive e.hom := by
  induction n with
  | zero => exact ⟨Iso.refl X, inferInstanceAs (IsAdditive (𝟙 X))⟩
  | succ n ih =>
    obtain ⟨e, he⟩ := ih
    refine ⟨(β_ (iterProd X n) X) ≪≫ whiskerLeftIso X e, ?_⟩
    exact inferInstanceAs (IsAdditive ((β_ (iterProd X n) X).hom ≫ X ◁ e.hom))

end New

namespace ERH.BottomCMModelFamily

open New New.Arakelov

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} (M : BottomCMModelFamily P)

/-- **Node (S) from an additive isomorphism of powers (`powObj`) of complex abelian
varieties.** Let `X_s`, `X_0` be abelian schemes over `ℂ` of which `A_s` and `M.A Φ_vac` are
integral models. An additive isomorphism `powObj X_s (m - 1) ≅ powObj X_0 ([P.E s : P.F] m - 1)`
gives `faltingsHeight A_s = [P.E s : P.F] · M.height Φ_vac`. -/
theorem faltingsHeight_eq_finrank_mul_of_complex_powObj_iso
    (s : ℕ) {L_s : Type} [Field L_s] [NumberField L_s] (σ_s : L_s →+* ℂ)
    (σ_bot : M.K P.vacuumBottomCMType →+* ℂ)
    {A_s : Over (Spec (of (𝓞 L_s)))} [IsAbelianScheme A_s] (hAs : HasHeight A_s)
    {X_s X_0 : Over (Spec (of ℂ))} [IsAbelianScheme X_s] [IsAbelianScheme X_0]
    {p_s : (Over.map (complexBase σ_s)).obj X_s ⟶ A_s}
    (hp_s : IsGroupBaseChange (R := ℤ) (complexBase σ_s) p_s)
    {p_0 : (Over.map (complexBase σ_bot)).obj X_0 ⟶ M.A P.vacuumBottomCMType}
    (hp_0 : IsGroupBaseChange (R := ℤ) (complexBase σ_bot) p_0)
    {m : ℕ} (hm : 0 < m)
    (e : powObj X_s (m - 1) ≅ powObj X_0 (Module.finrank P.F (P.E s) * m - 1))
    [IsAdditive e.hom] :
    faltingsHeight A_s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType := by
  obtain ⟨e₁, he₁⟩ := exists_iterProd_iso_powObj X_s (m - 1)
  obtain ⟨e₂, he₂⟩ := exists_iterProd_iso_powObj X_0 (Module.finrank P.F (P.E s) * m - 1)
  have : IsAdditive e₂.inv := inferInstance
  have : IsAdditive (e₁ ≪≫ e ≪≫ e₂.symm).hom :=
    inferInstanceAs (IsAdditive (e₁.hom ≫ e.hom ≫ e₂.inv))
  exact M.faltingsHeight_eq_finrank_mul_of_complex_stableProductIso s σ_s σ_bot hAs hp_s hp_0 hm
    (e₁ ≪≫ e ≪≫ e₂.symm)

/-- **The Serre-tensor relation on any integral model of the physical CM variety, from an
isomorphism of powers (`powObj`).** Let `A_s` be an integral abelian-scheme model of
`P.cmVariety s` and `X_0` a complex abelian scheme of which `M.A Φ_vac` is a model. An additive
isomorphism `powObj (P.cmVariety s) (m - 1) ≅ powObj X_0 ([P.E s : P.F] m - 1)` gives
`faltingsHeight A_s = [P.E s : P.F] · M.height Φ_vac`. -/
theorem faltingsHeight_stage_eq_finrank_mul_of_complex_powObj_iso
    (s : ℕ) {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ)
    (σ_bot : M.K P.vacuumBottomCMType →+* ℂ)
    {A_s : Over (Spec (of (𝓞 K)))} [IsAbelianScheme A_s] {d : ℕ}
    (hsm : SmoothOfRelativeDimension d A_s.hom)
    (e_s : P.cmVariety s ≅ (Over.pullback (complexBase σ)).obj A_s) [IsAdditive e_s.hom]
    {X_0 : Over (Spec (of ℂ))} [IsAbelianScheme X_0]
    {p_0 : (Over.map (complexBase σ_bot)).obj X_0 ⟶ M.A P.vacuumBottomCMType}
    (hp_0 : IsGroupBaseChange (R := ℤ) (complexBase σ_bot) p_0)
    {m : ℕ} (hm : 0 < m)
    (ε : powObj (P.cmVariety s) (m - 1) ≅ powObj X_0 (Module.finrank P.F (P.E s) * m - 1))
    [IsAdditive ε.hom] :
    faltingsHeight A_s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType :=
  M.faltingsHeight_eq_finrank_mul_of_complex_powObj_iso s σ σ_bot
    (ERH.hasHeight_of_iso_cmVariety P s σ e_s hsm)
    ((IsGroupBaseChange.toInt
      (Variety.isGroupBaseChange_counit (O := ℤ) (A := A_s) (complexBase σ))).precomp_iso e_s)
    hp_0 hm ε

end ERH.BottomCMModelFamily
