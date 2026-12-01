import Lib.Shimura.Uniformisation.HolomorphicFamilies

/-!
# Derivative of the algebraic coordinates of a complex uniformisation

The first-order jets of the exponential give the actual change of tangent
coordinates. Its equivariance identifies the CM action on the uniformising
space with the action on the algebraic tangent lattice.
-/

noncomputable section
namespace New

open CategoryTheory AlgebraicGeometry CartesianMonoidalCategory CommRingCat TrivSqZeroExt
  Variety Spec PointFn Over ContinuousLinearMap Matrix

variable {S : Scheme} {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A]
    {V : Type} [FinComplexSpace V] (u : Uniformisation (O := ℂ) A V)

/-- The derivative at zero of the algebraic Lie coordinates pulled back through
the complex uniformisation is a linear equivalence. It intertwines the lifted
endomorphisms with their actual tangent matrices. -/
lemma Uniformisation.exists_lieChartDerivative {O : Type} {d : ℕ} [Ring O] [ModuleObj O A]
    {F : O → V →L[ℂ] V} (hF : ∀ (a : O) (w : V), u.expMap (F a w) = a • u.expMap w) {𝒜 : Over S}
    [AddObj 𝒜] [ModuleObj O 𝒜] {s : Spec (CommRingCat.of ℂ) ⟶ S} {U : 𝒜.left.Opens}
    {z : Fin d → Γ(𝒜.left, U)} {m : O → Matrix (Fin d) (Fin d) ℂ}
    {p : (Over.map s).obj A ⟶ 𝒜} (h_lieChart : IsLieChart (ι := Fin d) 𝒜 s U z m)
    (h_bc : IsGroupBaseChange (R := O) s p) (hd : Module.finrank ℂ V = d) :
    ∃ D : V ≃ₗ[ℂ] Fin d → ℂ,
      (∀ (v : V) (i : Fin d), D v i =
        fderiv ℂ (fun w ↦ PointFn.ofSection (z i) _ (atGeneric u.expMap w ≫ p.left)) 0 v) ∧
      ∀ (a : O) (v : V), D (F a v) = m a *ᵥ D v := by
  -- `τ v` is the tangent vector at `0` in the direction `v`, a point over the dual numbers.
  obtain ⟨h_hol₀, -⟩ := u.immersive 0
  obtain ⟨h_etale, h_chart⟩ := h_lieChart
  have h_jets : ∀ v : V, ∃ τ : Spec (CommRingCat.of (TrivSqZeroExt ℂ ℂ)) ⟶ A.left,
      IsJet (M := ℂ) (atGeneric u.expMap) 0 (.applyₗ v) τ :=
    fun v ↦ h_hol₀.exists_isJet (M := ℂ) (.applyₗ v)
  choose τ₀ jet using h_jets
  have τ₀_over (v : V) : τ₀ v ≫ A.hom = (specOver ℂ (TrivSqZeroExt ℂ ℂ)).hom := by
    simpa using (jet v).comp_base_eq fun w ↦ (u.expMap w).w
  let τ (v : V) : specOver ℂ (TrivSqZeroExt ℂ ℂ) ⟶ A := homMk (τ₀ v) (τ₀_over v)
  have zero_p : (AddMonObj.zero (X := A)).left ≫ p.left = s ≫ (AddMonObj.zero (X := 𝒜)).left := by
    have h_comp_zero := h_bc.pullSection_comp 0
    rw [map_zero] at h_comp_zero
    simpa [Hom.zero_def] using h_comp_zero
  have zero_mem : LandsIn (s ≫ (AddMonObj.zero (X := 𝒜)).left) U := by
    simpa [Hom.zero_def] using (h_chart (map_id _ =≫ s)).left
  have h_infinitesimal (v : V) :
      IsInfinitesimal (ofHom (fstHom ℂ ℂ ℂ).toRingHom) (h_bc.pointEquiv (τ v)) := by
    refine OverMorphism.ext (((jet v).fst_comp =≫ _).trans ?_)
    simp [zero_p, Hom.zero_def, ← map_comp_assoc, ← ofHom_comp]
  let D₀ : V →ₗ[ℂ] Fin d → ℂ := LinearMap.pi fun j ↦
    (fderiv ℂ (fun w ↦ PointFn.ofSection (z j) _ (atGeneric u.expMap w ≫ p.left)) 0).toLinearMap
  -- The coordinates of `τ v` differ from those of `0` by `ε • D₀ v`, by the definition of a jet.
  have dv_eq (v : V) : tangentCoords z (h_bc.pointEquiv (τ v)) = inr ∘ D₀ v := by
    simp [isRegularOn_ofSection _ _, tangentCoords, τ, zero_p, D₀, (jet v).comp_hom _ U,
      IsGroupBaseChange.pointEquiv, zero_mem, funext_iff, Hom.zero_def, algebraMap_eq_inl]
  -- If `D₀ v = 0`, the image of `τ v` in `𝒜` is `0` as `z` is a chart; and `u` is an immersion.
  have D₀_inj : Function.Injective D₀ := by
    obtain ⟨-, h_imm_p⟩ := u.isHolomorphicImmersionAt_of_isPullback h_bc.isPullback 0
    refine (injective_iff_map_eq_zero _).mpr fun v hv ↦ h_imm_p v ?_
    have h_coords_zero : tangentCoords z (h_bc.pointEquiv (τ v)) = 0 := by simp [dv_eq, hv]
    have τ_zero : h_bc.pointEquiv (τ v) = 0 :=
      h_etale.eq_zero_of_tangentCoords_eq_zero (h_chart rfl).left (h_infinitesimal v) h_coords_zero
    have const : τ₀ v ≫ p.left =
        specMap (algebraMap ℂ (TrivSqZeroExt ℂ ℂ)) ≫ atGeneric u.expMap 0 ≫ p.left := by
      refine (congrArg CommaMorphism.left τ_zero).trans ?_
      simp [zero_p, Hom.zero_def]
    have h_jet_p : IsJet (M := ℂ) (atGeneric u.expMap · ≫ p.left) 0 (.applyₗ v) (τ₀ v ≫ p.left) :=
      (jet v).comp_hom p.left
    rwa [const] at h_jet_p
  let D : V ≃ₗ[ℂ] Fin d → ℂ := D₀.linearEquivOfInjective D₀_inj (by simpa using hd)
  -- Both sides are the jet at `0` of `w ↦ u.expMap (F a w) = a • u.expMap w` in the direction `v`.
  have τ_F (a : O) (v : V) : τ (F a v) = a • τ v := by
    have h_jet_F :
        IsJet (M := ℂ) (atGeneric u.expMap) (F a 0) (.applyₗ (F a v)) (τ₀ (F a v)) := by
      simpa using jet (F a v)
    have chain : IsJet (fun w ↦ atGeneric u.expMap (F a w)) 0 (.applyₗ v) (τ₀ (F a v)) :=
      (isJet_comp_iff (F a).hasFDerivAt (u.immersive (F a 0)).1).mpr h_jet_F
    refine OverMorphism.ext (chain.unique ?_)
    simpa [hF, ← comp_left] using (jet v).comp_hom (τ := (τ v).left) (a • 𝟙 A).left
  -- Take the `ε`-part of the equation `tangentCoords z (a • y) = m a *ᵥ tangentCoords z y` of the
  -- chart, for the image `y` of `τ v` in `𝒜`.
  have D_F (a : O) (v : V) : D (F a v) = m a *ᵥ D v := by
    obtain ⟨h_act, -⟩ := (h_chart rfl).right (h_infinitesimal v)
    have hD_apply (w : V) : D w = D₀ w := rfl
    simpa [dv_eq, mulVec_eq_sum, snd_sum, ← map_smul, ← τ_F, funext_iff, hD_apply,
      algebraMap_eq_inl] using congrArg (fun c ↦ snd ∘ c) (h_act a)
  exact ⟨D, fun _ _ ↦ rfl, D_F⟩

end New
