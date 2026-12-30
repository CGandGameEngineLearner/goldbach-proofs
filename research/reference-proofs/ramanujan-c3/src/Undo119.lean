import Translate119
namespace ResearchSupport.Defs.Ramanujan.C3.Reduction
open Field GroupModel InnerForms
noncomputable section
variable {F : Type} [Field F] {n : ℕ}
variable {G : QuasiSplitModel F n} {a : InnerCocycle G.group} (P : InnerPresentation a)
  (k : Type) [Field k] [Finite k] [Algebra (RatFunc k) F] [FunctionField k F]
  (K : BundleLevel G.group.adelic)

def RadicalWitness (g : G.group.adelic) : Prop :=
  ∃ R : GroupModel F n, R.geom < P.model.geom ∧
    (∃ B, IsBorelOf B P.model.geom ∧ B ≤ R.geom) ∧
    (∃ U : GroupModel F n, U.geom ≤ P.model.geom ∧ IsUnipotentRadicalOf U.geom R.geom) ∧
    ∀ (U : GroupModel F n) (h : U.geom ≤ P.model.geom),
      IsUnipotentRadicalOf U.geom R.geom →
      ∀ u : U.adelic, ∃ x ∈ P.rational k, ∃ t ∈ K.group,
        P.transfer (adelicMap h u) = x * g * t * g⁻¹

theorem undo_maps {A B C : Type} [Group A] [Group B] [Group C] [TopologicalSpace B] [TopologicalSpace C]
    (p : A →* B) (f : B ≃ₜ* C) {y x : B} {z r : A} {g : C}
    {Γ L : Subgroup C}
    (hy : f y ∈ Γ) (hr : f (p r) ∈ Γ) (hz : p z = y * x * y⁻¹)
    (he : (f y*g)⁻¹ * f (p (z⁻¹*r)) * (f y*g) ∈ L) :
    ∃ b ∈ Γ, ∃ t ∈ L, f x = b * g * t * g⁻¹ := by
  rw [map_mul p,map_inv p,hz,map_mul f,map_inv f,map_mul f,map_mul f,map_inv f] at he
  exact undo hy hr he

theorem move_element (y : P.model.points F) (g : G.group.adelic)
    {U V : GroupModel F n} (j : U.geom ≤ P.model.geom)
    (h : ∀ x : U.adelic, ∃ r : U.points F,
      (P.transfer (P.model.diagonal k y) * g)⁻¹ * P.transfer (adelicMap j (x * U.diagonal k r)) *
        (P.transfer (P.model.diagonal k y) * g) ∈ K.group)
    (i : V.geom ≤ (moved y.val U).geom) (l : V.geom ≤ P.model.geom) (u : V.adelic) :
    ∃ x ∈ P.rational k, ∃ t ∈ K.group, P.transfer (adelicMap l u) = x * g * t * g⁻¹ := by
  obtain ⟨z,hz⟩ := translate k y j i l u
  obtain ⟨r,he⟩ := h z⁻¹
  have hy : P.transfer (P.model.diagonal k y) ∈ P.rational k :=
    ⟨_,⟨y,rfl⟩,rfl⟩
  exact undo_maps (adelicMap j) P.transfer (x := adelicMap l u) (g := g) (L := K.group) hy (rational_image k P j r) hz he

#print axioms move_element
