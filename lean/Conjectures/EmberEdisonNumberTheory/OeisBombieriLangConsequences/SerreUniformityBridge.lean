import Conjectures.EmberEdisonNumberTheory.OeisBombieriLangConsequences.SerreBridge

/-! Consequences of Alpöge's rational and bounded-degree image bounds. -/

set_option autoImplicit false

namespace SerreFromAlpoge

open WeierstrassCurve

/-- Alpöge's rational image bound and the CM classification give the full torsion action above `C`. -/
theorem serre_uniformity_of_ratAbove {C : ℕ}
    (h : SerreUniformityQuestion.SerreUniformityRatAbove C) (hCM : CMClassification) :
    ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ SerreUniformity.cmJInvariants →
      ∀ p : ℕ, p.Prime → C < p → SerreUniformity.HasFullTorsionAction E p := by
  classical
  intro E _ hj p hp hCp
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨e, ⟨he_inj, he_surj⟩, hgal⟩ := h E p E.isUnit_Δ.ne_zero (hCM E hj) hp hCp
  set T := AddSubgroup.torsionBy (E.baseChange (AlgebraicClosure ℚ)).toAffine.Point (p : ℤ) with hT
  intro f
  -- the image of `e` lies in the `p`-torsion
  have hmem : ∀ v, e v ∈ T := by
    intro v
    rw [AddSubgroup.torsionBy.nsmul_iff, ← map_nsmul]
    have : p • v = 0 := by
      ext i
      simp [nsmul_eq_mul]
    rw [this, map_zero]
  let e₀ : (Fin 2 → ZMod p) →+ T := e.codRestrict T hmem
  have he₀ : Function.Bijective e₀ := by
    refine ⟨fun v w hvw => he_inj (congrArg Subtype.val hvw), fun P => ?_⟩
    obtain ⟨v, hv⟩ := he_surj P.val (AddSubgroup.torsionBy.nsmul_iff.mp P.property)
    exact ⟨v, Subtype.ext hv⟩
  let e' : (Fin 2 → ZMod p) ≃+ T := AddEquiv.ofBijective e₀ he₀
  -- the automorphism `g' = e'⁻¹ ∘ f ∘ e'` of `(ZMod p)²`, as a matrix
  let g' : (Fin 2 → ZMod p) ≃+ (Fin 2 → ZMod p) := (e'.trans f).trans e'.symm
  let L : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) := g'.toAddMonoidHom.toZModLinearMap p
  let Linv : (Fin 2 → ZMod p) →ₗ[ZMod p] (Fin 2 → ZMod p) := g'.symm.toAddMonoidHom.toZModLinearMap p
  have hLLinv : L.comp Linv = LinearMap.id := by
    ext v i
    simp [L, Linv]
  have hLinvL : Linv.comp L = LinearMap.id := by
    ext v i
    simp [L, Linv]
  let g : GL (Fin 2) (ZMod p) :=
    ⟨LinearMap.toMatrix' L, LinearMap.toMatrix' Linv,
      by rw [← LinearMap.toMatrix'_comp, hLLinv, LinearMap.toMatrix'_id],
      by rw [← LinearMap.toMatrix'_comp, hLinvL, LinearMap.toMatrix'_id]⟩
  obtain ⟨σ, hσ⟩ := hgal g
  refine ⟨σ, fun P => ?_⟩
  obtain ⟨v, rfl⟩ := he₀.2 P
  have h1 := hσ v
  have hg : (g : Matrix (Fin 2) (Fin 2) (ZMod p)).mulVec v = g' v := by
    show (LinearMap.toMatrix' L).mulVec v = g' v
    rw [LinearMap.toMatrix'_mulVec]
    rfl
  rw [hg] at h1
  have h2 : e (g' v) = (f (e₀ v)).val := by
    have : e' (g' v) = f (e' v) := by simp [g']
    exact congrArg Subtype.val this
  calc Affine.Point.map (W' := E) σ.toAlgHom (e₀ v).val
      = Affine.Point.map (W' := E) (σ : AlgebraicClosure ℚ →ₐ[ℚ] AlgebraicClosure ℚ) (e v) := rfl
    _ = e (g' v) := h1
    _ = (f (e₀ v)).val := h2

/-- Alpöge's large-image statement gives an `SL₂` bound uniform over fields of degree at most `d`. -/
theorem contains_special_linear_of_largeImageAbove {c d : ℕ}
    (h : SerreUniformityQuestion.LargeImageAbove c)
    (F : Type) [Field F] [NumberField F] (hF : Module.finrank ℚ F ≤ d)
    (E : WeierstrassCurve F) [E.IsElliptic]
    (hCM : SerreUniformityQuestion.GaloisImages.WithoutComplexMultiplication E) {p : ℕ}
    (hp : p.Prime) (hBound : c * d ^ 4 < p) :
    SerreUniformityQuestion.GaloisImages.ContainsSpecialLinear E p := by
  have hLe : c * Module.finrank ℚ F ^ 4 ≤ c * d ^ 4 := by gcongr
  exact (h F E hCM p hp (hLe.trans_lt hBound)).1

end SerreFromAlpoge

#print axioms SerreFromAlpoge.serre_uniformity_of_ratAbove
#print axioms SerreFromAlpoge.contains_special_linear_of_largeImageAbove
