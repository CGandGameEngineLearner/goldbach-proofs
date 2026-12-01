import New.Derivatives.Vacuum.CubicalFibreUniformisation

/-!
# Uniformisations and isomorphisms of commutative group schemes over `ℂ`

A uniformisation (`New.Uniformisation`) of a commutative group scheme over `ℂ` passes to any group
scheme isomorphic to it, with the same uniformising space and the same period lattice. This is the
step from an abelian variety constructed with its uniformisation (a fibre of a family of
theta-embedded abelian schemes with its torus model) to the complex fibre of a model of it.

## Main statements

* `New.Uniformisation.ofIso`: the uniformisation of `A'` given by a uniformisation of `A` and an
  isomorphism `A ≅ A'` that is additive on complex points.
* `ERH.VacuumDescent.CubicalFibreModel.HasCMUniformisation.of_iso`: if a commutative group scheme
  `A` over `ℂ` has a uniformisation by `ℂ^(Φ × Unit)` with period lattice the lattice of the Weil
  dictionary, and `A` is isomorphic, additively on complex points, to the complex fibre of the
  group of a cubical fibre model, then the model has the complex uniformisation with half-ideal
  periods.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MonoidalCategory NumberField New New.Space

namespace New

variable {A A' : Over (Spec (CommRingCat.of ℂ))} [AddObj A] [AddObj A'] {V : Type}
  [FinComplexSpace V]

/-- Transport of a uniformisation along an isomorphism of commutative group schemes over `ℂ` that
is additive on complex points: the uniformising map is followed by the isomorphism, and the
period lattice is unchanged. -/
def Uniformisation.ofIso (u : Uniformisation A V) (j : A ≅ A')
    (hj : ∀ x y : ComplexPoint A, (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom) :
    Uniformisation A' V :=
  have h_zero : (0 : ComplexPoint A) ≫ j.hom = 0 := by
    have h := hj 0 0
    rw [add_zero] at h
    exact (add_eq_left.1 h.symm)
  have h_inv : ∀ x y : ComplexPoint A', (x + y) ≫ j.inv = x ≫ j.inv + y ≫ j.inv := fun x y ↦ by
    rw [← cancel_mono j.hom, hj]
    simp
  have h_left : ∀ z : V, (u.expMap z ≫ j.hom).left = (u.expMap z).left ≫ j.hom.left := fun _ ↦ rfl
  { expMap :=
      { toFun := fun z ↦ u.expMap z ≫ j.hom
        map_zero' := by rw [map_zero, h_zero]
        map_add' := fun z w ↦ by rw [map_add, hj] }
    lattice := u.lattice
    surjective := fun t ↦ by
      obtain ⟨z, hz⟩ := u.surjective (t ≫ j.inv)
      exact ⟨z, by simp [hz]⟩
    eq_zero_iff := fun z ↦ by
      rw [u.eq_zero_iff]
      change u.expMap z = 0 ↔ u.expMap z ≫ j.hom = 0
      constructor
      · intro h
        rw [h, h_zero]
      · intro h
        rw [← cancel_mono j.hom, h, h_zero]
    immersive := fun z ↦ by
      have h_fam : (atGeneric fun w : V ↦ u.expMap w ≫ j.hom) =
          fun w ↦ atGeneric u.expMap w ≫ j.hom.left := by
        funext w
        simp [atGeneric_eq]
      change IsHolomorphicImmersionAt (atGeneric fun w : V ↦ u.expMap w ≫ j.hom) z
      rw [h_fam]
      refine ⟨New.HasGermAt.comp_hom (u.holomorphicAt z) j.hom.left, fun v hv ↦ ?_⟩
      have h_back := hv.comp_hom j.inv.left
      have h_id : j.hom.left ≫ j.inv.left = 𝟙 _ := by
        rw [← Over.comp_left, j.hom_inv_id, Over.id_left]
      simp only [Category.assoc, h_id, Category.comp_id] at h_back
      exact (u.immersive z).2 v h_back
    universal := fun {W} _ γ hγ ↦ by
      let γ' : W →+ ComplexPoint A :=
        { toFun := fun w ↦ γ w ≫ j.inv
          map_zero' := by
            rw [map_zero, ← cancel_mono j.hom, h_zero]
            simp
          map_add' := fun w w' ↦ by rw [map_add, h_inv] }
      have hγ' : HolomorphicAt (atGeneric γ') 0 := by
        have h_fam : (atGeneric γ') = fun w ↦ atGeneric γ w ≫ j.inv.left := by
          funext w
          simp [atGeneric_eq, γ']
        rw [h_fam]
        exact New.HasGermAt.comp_hom hγ j.inv.left
      obtain ⟨F, hF⟩ := u.universal γ' hγ'
      exact ⟨F, fun w ↦ by
        change u.expMap (F w) ≫ j.hom = γ w
        rw [hF]
        simp [γ']⟩ }

@[simp]
lemma Uniformisation.lattice_ofIso (u : Uniformisation A V) (j : A ≅ A')
    (hj : ∀ x y : ComplexPoint A, (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom) :
    (u.ofIso j hj).lattice = u.lattice := rfl

end New

namespace ERH.VacuumDescent.CubicalFibreModel

variable {K : Type} [Field K] {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
  {k : Type} [Field k] [NumberField k] [NumberField.IsTotallyReal k]

/-- **The complex uniformisation with half-ideal periods, from an isomorphic group scheme.** If a
commutative group scheme `A` over `ℂ` has a uniformisation by `ℂ^(Φ × Unit)` whose period lattice
is the lattice of the Weil dictionary, and `A` is isomorphic, additively on complex points, to the
complex fibre of the group of the model, then the model has the complex uniformisation with
half-ideal periods. -/
theorem HasCMUniformisation.of_iso {P : Parameters k} {n : ℕ}
    {A : Over (Spec (CommRingCat.of ℂ))} [AddObj A]
    (u : Uniformisation A (InfinitePlace (P.E n) × Unit → ℂ))
    (hu : u.lattice = realLattice (P.E n) Unit)
    (j : A ≅ (Over.pullback (complexBase σ)).obj M.group)
    (hj : ∀ x y : ComplexPoint A, (x + y) ≫ j.hom = x ≫ j.hom + y ≫ j.hom) :
    HasCMUniformisation σ M P n :=
  ⟨u.ofIso j hj, hu⟩

end ERH.VacuumDescent.CubicalFibreModel
