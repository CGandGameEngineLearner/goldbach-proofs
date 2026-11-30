import Lib.Shimura.AbelianScheme.CMSeparableIsogeny
import Lib.Shimura.AbelianScheme.GlobalCMScalarIsogeny

/-! # Étale ideal isogenies detected by one integral CM tangent multiplier -/

noncomputable section
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CommRingCat New.Variety

namespace New.CMGoodReduction

/-- An order scalar with invertible tangent matrix is formally unramified over the base ring. -/
theorem formallyUnramified_of_unit_lieAction {R O : Type} [CommRing R] [CommRing O]
    {A : Over (Spec (.of R))} [AddObj A] [ModuleObj O A] {I : Type} [Fintype I] [DecidableEq I]
    {V : A.left.Opens} {z : I → Γ(A.left,V)} {m : O → Matrix I I R}
    (chart : IsLieChart A (𝟙 _) V z m) (a : O) (unit : IsUnit (m a)) :
    FormallyUnramified (a • 𝟙 A).left := by
  have : IsAdditive (a • 𝟙 A) := isAdditive_of_universal (by simp [ModuleObj.comp_smul, smul_add])
  apply formallyUnramified_of_infinitesimal_kernel
  intro B C ψ _ t x tiny kill
  obtain ⟨φ, hφ⟩ := Spec.map_surjective t
  have base : Spec.map φ ≫ 𝟙 _ = t := (Category.comp_id _).trans hφ
  have tangent := chart.tangentCoords_smul base tiny a
  rw [ModuleObj.comp_smul, Category.comp_id] at kill
  rw [kill, tangentCoords_zero] at tangent
  exact chart.isEtaleChart.eq_zero_of_tangentCoords_eq_zero (chart.zero_landsIn base) tiny
    (Matrix.mulVec_injective_of_isUnit (unit.map φ.hom.mapMatrix) (tangent.symm.trans (Matrix.mulVec_zero _).symm))

/-- An order-linear isogeny whose kernel is killed by a formally unramified
scalar is étale wherever the isogeny is locally of finite presentation. -/
theorem etale_idealIsogeny_of_unramifiedScalar {S : Scheme} {O : Type} [CommRing O]
    {A Q : Over S} [AddObj A] [AddObj Q] [ModuleObj O A] [ModuleObj O Q]
    {J : Ideal O} (q : A ⟶ Q) [IsIsogeny q] [IsLinear (R := O) q] [LocallyOfFinitePresentation q.left]
    (ker : ∀ {T : Over S} (x : T ⟶ A), x ≫ q = 0 → x ∈ Submodule.torsionBySet O (T ⟶ A) J)
    {a : O} (ha : a ∈ J) (unram : FormallyUnramified (a • 𝟙 A).left) : Etale q.left := by
  let f := a • 𝟙 A
  have : IsLinear (R := O) f := by
    have : IsAdditive f := isAdditive_of_universal (by simp [f, ModuleObj.comp_smul, smul_add])
    exact ⟨fun c ↦ by simp [f, ModuleObj.comp_smul, smul_comm c a]⟩
  obtain ⟨r, ⟨_, qr⟩, _⟩ := existsUnique_linear_factor_of_isogeny q f (fun x hx ↦ by
    simpa [f, ModuleObj.comp_smul] using (Submodule.mem_torsionBySet_iff _ _).mp (ker x hx) ⟨a, ha⟩)
  have : FormallyUnramified (q.left ≫ r.left) := by
    rw [← Over.comp_left, qr]
    infer_instance
  have := FormallyUnramified.of_comp q.left r.left
  exact Etale.of_formallyUnramified_of_flat _

/-- Formal unramifiedness of a scalar is preserved by a Cartesian marked group map. -/
theorem formallyUnramified_smul_baseChange {S T : Scheme} {O : Type} [CommRing O]
    {A : Over S} [AddObj A] [ModuleObj O A] {B : Over T} [AddObj B] [ModuleObj O B]
    {b : T ⟶ S} {π : (Over.map b).obj B ⟶ A} (hπ : IsGroupBaseChange (R := O) b π)
    {a : O} (unram : FormallyUnramified (a • 𝟙 A).left) : FormallyUnramified (a • 𝟙 B).left := by
  let f := a • 𝟙 B
  let g := a • 𝟙 A
  have sq : IsPullback π.left f.left g.left π.left := IsPullback.of_bot (by rw [f.w, g.w]; exact hπ.isPullback)
    (hπ.smul_id_comp a).symm hπ.isPullback
  exact MorphismProperty.of_isPullback sq unram

end New.CMGoodReduction
