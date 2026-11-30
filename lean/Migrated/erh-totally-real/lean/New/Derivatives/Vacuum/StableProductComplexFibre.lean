import New.Derivatives.Vacuum.ComplexFibreHeight
import Lib.Shimura.AbelianScheme.CubeSmallExt

/-!
# Node (S) from an isomorphism of complex abelian varieties

`ERH.BottomCMModelFamily.faltingsHeight_eq_finrank_mul_of_stableProduct_complexFibre`: let `A_s`
be an integral model (an abelian scheme over the integers of a number field, with a Faltings
height) of the stage-`s` variety, and `M.A Φ_vac` the bottom model. If for some `m > 0` the
iterated products `(A_s)^m` and `(M.A Φ_vac)^{[P.E s : P.F] m}` have the same complex fibre — one
group scheme `Y` over `ℂ` of which both are models, at embeddings `σ_s`, `σ_bot` of their fields
of definition — then

> `faltingsHeight A_s = [P.E s : P.F] · M.height Φ_vac`.

This is the hypothesis `h_serre` of `ERH.MarkedCotangent.detHeight_of_faltingsHeight_marked`
reduced to a statement about complex abelian varieties: an isomorphism
`(𝒜_s)_ℂ^m ≅ (A_0)_ℂ^{dm}`, which for CM tori is an isomorphism of the lattices
(`ERH.VacuumDescent.halfIdeal_stableProduct`). No integral isomorphism, no common number field
and no descent are asked of the caller: `New.Arakelov.faltingsHeight_eq_of_complexFibre` does
the descent.
-/

noncomputable section

open CategoryTheory MonoidalCategory AlgebraicGeometry CommRingCat NumberField

namespace New.Arakelov

/-- The iterated product of an abelian scheme is an abelian scheme, for the group structure
`iterProd_addObj`. -/
theorem exists_isAbelianScheme_iterProd {S : Scheme.{0}} (A : Over S) [IsAbelianScheme A]
    (n : ℕ) : ∃ inst : IsAbelianScheme (iterProd A n), inst.toAddObj = iterProd_addObj A n := by
  induction n with
  | zero => exact ⟨inferInstanceAs (IsAbelianScheme A), rfl⟩
  | succ n ih =>
    obtain ⟨@⟨addN, smN, prN, nsN⟩, h⟩ := ih
    change addN = iterProd_addObj A n at h
    subst h
    exact ⟨@CubePerf.isAbelianScheme_tensor S (iterProd A n) A
      (@IsAbelianScheme.mk S (iterProd A n) (iterProd_addObj A n) smN prN nsN) _, rfl⟩

end New.Arakelov

namespace ERH.BottomCMModelFamily

open New New.Arakelov

variable {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]
  {P : New.Parameters k} (M : BottomCMModelFamily P)

/-- **Node (S) from the complex fibres.** If the iterated products `(A_s)^m` and
`(M.A Φ_vac)^{[P.E s : P.F] m}` are models of one complex group scheme `Y` (at embeddings `σ_s`,
`σ_bot` of their fields of definition), then
`faltingsHeight A_s = [P.E s : P.F] · M.height Φ_vac`. -/
theorem faltingsHeight_eq_finrank_mul_of_stableProduct_complexFibre
    (s : ℕ) {L_s : Type} [Field L_s] [NumberField L_s] (σ_s : L_s →+* ℂ)
    (σ_bot : M.K P.vacuumBottomCMType →+* ℂ)
    {A_s : Over (Spec (of (𝓞 L_s)))} [IsAbelianScheme A_s] (hAs : HasHeight A_s)
    {m : ℕ} (hm : 0 < m) {Y : Over (Spec (of ℂ))} [AddObj Y]
    {p : (Over.map (complexBase σ_s)).obj Y ⟶ iterProd A_s (m - 1)}
    {q : (Over.map (complexBase σ_bot)).obj Y ⟶
      iterProd (M.A P.vacuumBottomCMType) (Module.finrank P.F (P.E s) * m - 1)}
    (hp : IsGroupBaseChange (R := ℤ) (complexBase σ_s) p)
    (hq : IsGroupBaseChange (R := ℤ) (complexBase σ_bot) q) :
    faltingsHeight A_s = (Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType := by
  have hAbot := M.hasHeight_model P.vacuumBottomCMType
  have hd_pos : 0 < Module.finrank P.F (P.E s) := Module.finrank_pos
  have hdm_pos : 0 < Module.finrank P.F (P.E s) * m := Nat.mul_pos hd_pos hm
  -- the iterated products are abelian schemes, for the group structures of `iterProd`
  obtain ⟨@⟨addS, smS, prS, nsS⟩, hS⟩ := exists_isAbelianScheme_iterProd A_s (m - 1)
  change addS = iterProd_addObj A_s (m - 1) at hS
  subst hS
  obtain ⟨@⟨addB, smB, prB, nsB⟩, hB⟩ := exists_isAbelianScheme_iterProd
    (M.A P.vacuumBottomCMType) (Module.finrank P.F (P.E s) * m - 1)
  change addB = iterProd_addObj (M.A P.vacuumBottomCMType) _ at hB
  subst hB
  have h_pow_eq : faltingsHeight (iterProd A_s (m - 1)) =
      faltingsHeight (iterProd (M.A P.vacuumBottomCMType)
        (Module.finrank P.F (P.E s) * m - 1)) :=
    @faltingsHeight_eq_of_complexFibre _ _ _ _ _ _ σ_s σ_bot _
      (@IsAbelianScheme.mk _ _ (iterProd_addObj A_s (m - 1)) smS prS nsS) _
      (@IsAbelianScheme.mk _ _ (iterProd_addObj (M.A P.vacuumBottomCMType) _) smB prB nsB)
      (hAs.iterProd (m - 1)) (hAbot.iterProd _) Y _ p q hp hq
  rw [faltingsHeight_iterProd' hAs (m - 1),
    faltingsHeight_iterProd' hAbot (Module.finrank P.F (P.E s) * m - 1),
    Nat.sub_add_cancel hm, Nat.sub_add_cancel hdm_pos] at h_pow_eq
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hm.ne'
  apply mul_left_cancel₀ hm_ne
  rw [h_pow_eq, Nat.cast_mul]
  change ((Module.finrank P.F (P.E s) : ℝ) * (m : ℝ)) * M.height P.vacuumBottomCMType =
    (m : ℝ) * ((Module.finrank P.F (P.E s) : ℝ) * M.height P.vacuumBottomCMType)
  ring

/-- **Galois invariance of the bottom heights from complex fibres.** If for every `γ` and every
bottom CM type `Φ` the models `M.A Φ` and `M.A (γ Φ)` are models of one complex group scheme
(at some embeddings of their fields of definition — for instance `M.A (γ Φ)` at its embedding
and `M.A Φ` at the embedding twisted by `γ`), then `M.height (γ Φ) = M.height Φ`: the hypothesis
`gal_invariant` of `ERH.YuanZhangAveraged`. No common number field and no descent are asked of
the caller. -/
theorem gal_invariant_of_complexFibre_galConj
    (h_conj : ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      ∃ (σ₁ : M.K Φ →+* ℂ) (σ₂ : M.K (P.galActCMType γ Φ) →+* ℂ)
        (Y : Over (Spec (of ℂ))) (_ : AddObj Y)
        (p₁ : (Over.map (complexBase σ₁)).obj Y ⟶ M.A Φ)
        (p₂ : (Over.map (complexBase σ₂)).obj Y ⟶ M.A (P.galActCMType γ Φ)),
        IsGroupBaseChange (R := ℤ) (complexBase σ₁) p₁ ∧
        IsGroupBaseChange (R := ℤ) (complexBase σ₂) p₂) :
    ∀ (γ : Gal(New.galoisClosureC P.F / ℚ)) (Φ : P.BottomCMType),
      M.height (P.galActCMType γ Φ) = M.height Φ := by
  intro γ Φ
  obtain ⟨σ₁, σ₂, Y, _, p₁, p₂, h₁, h₂⟩ := h_conj γ Φ
  exact (faltingsHeight_eq_of_complexFibre σ₁ σ₂ (M.hasHeight_model Φ)
    (M.hasHeight_model (P.galActCMType γ Φ)) h₁ h₂).symm

end ERH.BottomCMModelFamily
