import Lib.Shimura.WeakNeron.ProperTorsion.ReducedSubgroup

/-! Field extension preserves integrality for locally finite type schemes over an algebraically
closed field. This applies to a projective modification even when the modification is singular. -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
namespace New.WeakNeron.TorsionPolarization

universe u

/-- A closed point over an algebraically closed field remains one point after every extension.
Openness of the field extension and density of closed points give geometric irreducibility. -/
theorem geometricallyIrreducible_of_isAlgClosed {k : Type u} [Field k] [IsAlgClosed k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [LocallyOfFiniteType f] [IrreducibleSpace X] :
    GeometricallyIrreducible f := by
  refine ⟨fun K _ y Z p q h => ?_⟩
  have := LocallyOfFiniteType.jacobsonSpace f
  have hy : Surjective y := ⟨fun a => ⟨Classical.arbitrary _, Subsingleton.elim _ _⟩⟩
  have hs : Surjective p := MorphismProperty.of_isPullback h.flip hy
  have ho : UniversallyOpen p := MorphismProperty.of_isPullback h.flip
    (inferInstance : UniversallyOpen y)
  have fib : ∀ x : X, IsClosed {x} → ∀ a b : Z, p a = x → p b = x → a = b := by
    intro x hx a b ha hb
    let s := pointOfClosedPoint f x hx
    have hs : s ≫ f = 𝟙 _ := pointOfClosedPoint_comp f x hx
    let t : Spec (.of K) ⟶ Z := h.lift (y ≫ s) (𝟙 _) (by simp [hs])
    have ht : IsPullback t y p s := by
      refine IsPullback.of_right (h₁₂ := q) (v₁₃ := y) (h₂₂ := f) ?_ (by simp [t]) h.flip
      rw [hs, show t ≫ q = 𝟙 _ by simp [t]]
      exact IsPullback.of_id_fst
    obtain ⟨a', rfl, -⟩ := Scheme.exists_preimage_of_isPullback ht a (IsLocalRing.closedPoint k)
      (ha.trans (pointOfClosedPoint_apply f x hx _).symm)
    obtain ⟨b', rfl, -⟩ := Scheme.exists_preimage_of_isPullback ht b (IsLocalRing.closedPoint k)
      (hb.trans (pointOfClosedPoint_apply f x hx _).symm)
    rw [Subsingleton.elim a' b']
  have hne : Nonempty Z := (p.surjective (Classical.arbitrary X)).nonempty
  have : PreirreducibleSpace Z := ⟨fun U V hU hV hU' hV' => by
    rw [Set.univ_inter] at hU' hV' ⊢
    have o₁ : IsOpen (p '' U) := p.isOpenMap _ hU
    have o₂ : IsOpen (p '' V) := p.isOpenMap _ hV
    obtain ⟨x, ⟨⟨a, ha, hax⟩, ⟨b, hb, hbx⟩⟩, hxc⟩ := nonempty_inter_closedPoints
      (nonempty_preirreducible_inter o₁ o₂ (hU'.image _) (hV'.image _))
      (o₁.inter o₂).isLocallyClosed
    exact ⟨a, ha, fib x hxc a b hax hbx ▸ hb⟩⟩
  exact ⟨hne⟩

/-- An integral scheme locally of finite type over an algebraically closed field remains
integral after every field extension. -/
theorem geometricallyIntegral_of_algClosed {k : Type} [Field k] [IsAlgClosed k] {X : Scheme.{0}}
    (p : X ⟶ Spec (.of k)) [IsIntegral X] [LocallyOfFiniteType p] : GeometricallyIntegral p := by
  have : GeometricallyReduced p := ProperTorsion.geometricallyReduced_of_perfectField p
  have : GeometricallyIrreducible p := geometricallyIrreducible_of_isAlgClosed p
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible p

end New.WeakNeron.TorsionPolarization
