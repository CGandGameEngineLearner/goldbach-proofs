import Lib.General.Algebra.NoetherDeuringFiniteGroup
import New.Congruences.FirstOrder.RitterWeissUpperBasis

/-!
# From a real equivariant isomorphism to the rational one over the group ring

`nonempty_rat_monoidAlgebra_equiv_of_real_equiv`: let `M`, `N` be modules over `ℤ[D]`, finitely
generated over `ℤ`, `D` a finite abelian group. An `ℝ`-linear isomorphism `ℝ ⊗ M ≃ ℝ ⊗ N` that
commutes with the group elements gives a `ℚ[D]`-linear isomorphism
`ℚ[D] ⊗[ℤ[D]] M ≃ ℚ[D] ⊗[ℤ[D]] N`.

This is the passage from the isomorphism given by logarithms (Dirichlet's unit theorem in
Herbrand's equivariant form) to the hypothesis `eℚ` of `nonempty_upperBasis_localGlobalSquare`
(`RitterWeissUpperBasis.lean`). It uses the Noether–Deuring theorem
(`Lib/General/Algebra/NoetherDeuringFiniteGroup.lean`) and the identification
`monoidAlgebraBaseChangeEquiv : ℚ[D] ⊗[ℤ[D]] M ≃ₗ[ℚ] ℚ ⊗[ℤ] M`.
-/

noncomputable section

namespace New.OddPart.RitterWeiss.Tate

open scoped MonoidAlgebra TensorProduct

/-- The action of the group elements on a `ℤ[D]`-module, as a representation over `ℤ`. -/
def intRepOfModule (D M : Type*) [Group D] [AddCommGroup M] [Module ℤ[D] M] :
    Representation ℤ D M where
  toFun g := singleIntLinearMap g
  map_one' := by
    ext m
    change MonoidAlgebra.single (1 : D) (1 : ℤ) • m = m
    have h1 : MonoidAlgebra.single (1 : D) (1 : ℤ) = 1 := rfl
    rw [h1, one_smul]
  map_mul' g h := by
    ext m
    change MonoidAlgebra.single (g * h) (1 : ℤ) • m =
      MonoidAlgebra.single g (1 : ℤ) • MonoidAlgebra.single h (1 : ℤ) • m
    exact (New.Selmer.single_one_smul_single_one g h m).symm

/-- **From `ℝ` to `ℚ[D]`.** An equivariant `ℝ`-linear isomorphism `ℝ ⊗ M ≃ ℝ ⊗ N` between the
real spans of two `ℤ[D]`-lattices gives a `ℚ[D]`-linear isomorphism of their rational spans. -/
theorem nonempty_rat_monoidAlgebra_equiv_of_real_equiv {D : Type*} [CommGroup D] [Fintype D]
    {M N : Type*} [AddCommGroup M] [Module ℤ[D] M] [AddCommGroup N] [Module ℤ[D] N]
    [Module.Finite ℤ M] [Module.Finite ℤ N] (E : ℝ ⊗[ℤ] M ≃ₗ[ℝ] ℝ ⊗[ℤ] N)
    (hE : ∀ g : D, E.toLinearMap ∘ₗ (singleIntLinearMap (M := M) g).baseChange ℝ =
      (singleIntLinearMap (M := N) g).baseChange ℝ ∘ₗ E.toLinearMap) :
    letI : Algebra ℤ[D] ℚ[D] := intMonoidAlgebraAlgebra ℚ D
    Nonempty ((ℚ[D] ⊗[ℤ[D]] M) ≃ₗ[ℚ[D]] (ℚ[D] ⊗[ℤ[D]] N)) := by
  let _ : Algebra ℤ[D] ℚ[D] := intMonoidAlgebraAlgebra ℚ D
  let _ : IsScalarTower ℤ ℤ[D] ℚ[D] := intMonoidAlgebraAlgebra_isScalarTower ℚ D
  have hD : ((Fintype.card D : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  obtain ⟨e, he⟩ := New.exists_equivariant_linearEquiv_baseChange_of_baseChange (k := ℚ) ℝ hD
    (intRepOfModule D M) (intRepOfModule D N) E hE
  let cM := monoidAlgebraBaseChangeEquiv ℚ D M
  let cN := monoidAlgebraBaseChangeEquiv ℚ D N
  let e' : (ℚ[D] ⊗[ℤ[D]] M) ≃ₗ[ℚ] (ℚ[D] ⊗[ℤ[D]] N) := cM ≪≫ₗ e ≪≫ₗ cN.symm
  refine ⟨New.linearEquivMonoidAlgebraOfEquivariant e' fun g x ↦ ?_⟩
  change cN.symm (e (cM (MonoidAlgebra.single g (1 : ℚ) • x))) =
    MonoidAlgebra.single g (1 : ℚ) • cN.symm (e (cM x))
  have h1 : e (LinearMap.lTensor ℚ (singleIntLinearMap g) (cM x)) =
      LinearMap.lTensor ℚ (singleIntLinearMap g) (e (cM x)) :=
    LinearMap.congr_fun (he g) (cM x)
  rw [monoidAlgebraBaseChangeEquiv_single_smul, h1]
  apply cN.injective
  rw [LinearEquiv.apply_symm_apply, monoidAlgebraBaseChangeEquiv_single_smul,
    LinearEquiv.apply_symm_apply]

section UpperBasis

variable {D : Type} [Group D] [Fintype D] [TopologicalSpace D] {J : Type} (S : J → Subgroup D)
  [∀ j, Fintype (S j)] {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
  [∀ j, DiscreteTopology (LP j)] {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j))

private abbrev localTermH (j : J) := (Rep.ind (S j).subtype (Rep.of (action (p j)))).ρ.asModule

private local instance instHerbrandLocalTermAdd : ∀ j, AddCommGroup (localTermH S p j) :=
  fun _ ↦ inferInstance
private local instance instHerbrandLocalTermMod : ∀ j, Module ℤ[D] (localTermH S p j) :=
  fun _ ↦ inferInstance

private abbrev localTargetH (j : J) :=
  (Rep.ind (S j).subtype (Rep.of (Representation.leftRegular ℤ (S j)))).ρ.asModule

private local instance instHerbrandLocalTargetAdd : ∀ j, AddCommGroup (localTargetH S j) :=
  fun _ ↦ inferInstance
private local instance instHerbrandLocalTargetMod : ∀ j, Module ℤ[D] (localTargetH S j) :=
  fun _ ↦ inferInstance

/-- **The upper basis from a real equivariant isomorphism.** `nonempty_upperBasis_localGlobalSquare`
with its rational hypothesis `eℚ` replaced by an `ℝ`-linear isomorphism
`ℝ ⊗ ker (kernelDifferential Q) ≃ ℝ ⊗ ∇` commuting with the group elements — the form in which
the equivariant unit theorem produces it (logarithms). -/
theorem nonempty_upperBasis_localGlobalSquare_of_real_equiv {O A : Type}
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    {ℓ : ℕ} [Fact ℓ.Prime] [CharP (IsLocalRing.ResidueField O) ℓ]
    {D : Type} [CommGroup D] [Fintype D] [DecidableEq D] [TopologicalSpace D]
    [CommRing A] [Algebra ℤ[D] A] [Algebra O[D] A]
    (hcomp : ∀ r : ℤ[D],
      algebraMap O[D] A (MonoidAlgebra.mapAlgHom D (Algebra.ofId ℤ O) r) = algebraMap ℤ[D] A r)
    {C : Type} [AddCommGroup C] [TopologicalSpace C] [DiscreteTopology C]
    {σ : Representation ℤ D C} (F : New.Z2 σ)
    {J : Type} [Fintype J] [DecidableEq J] (S : J → Subgroup D)
    [∀ j, Fintype (S j)] [∀ j, DecidableEq (S j)]
    {LP : J → Type} [∀ j, AddCommGroup (LP j)] [∀ j, TopologicalSpace (LP j)]
    [∀ j, DiscreteTopology (LP j)]
    {τ : ∀ j, Representation ℤ (S j) (LP j)} (p : ∀ j, New.Z2 (τ j))
    (v : ∀ j, (τ j).IntertwiningMap (σ.comp (S j).subtype))
    (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (v j))
    {U : Type} [AddCommGroup U] [Module ℤ[D] U] (u : U →ₗ[ℤ[D]] σ.asModule)
    (j₀ : J)
    (hv : Function.Surjective (localGlobalSquare F S p v h u).v)
    [Module.Free ℤ (LinearMap.ker (kernelDifferential (localGlobalSquare F S p v h u)))]
    [Module.Finite ℤ (LinearMap.ker (kernelDifferential (localGlobalSquare F S p v h u)))]
    [Module.Finite ℤ (AssembledModule F S p v h u)]
    (P : Sylow ℓ D) [Fintype P.toSubgroup]
    (h1U : @New.Selmer.H1Vanishes ℤ P.toSubgroup _ _ U _ (restrictSubgroupModule P.toSubgroup U))
    (h2U : @New.Selmer.H2Vanishes ℤ P.toSubgroup _ _ U _ (restrictSubgroupModule P.toSubgroup U))
    (h1Loc : ∀ (j : J) (r : D) (z : conjImageInS (S j) P.toSubgroup r → LP j),
      (∀ g h : conjImageInS (S j) P.toSubgroup r, z (g * h) = z g + τ j (g : S j) (z h)) →
      ∃ m : LP j, ∀ g : conjImageInS (S j) P.toSubgroup r, z g = τ j (g : S j) m - m)
    (hordLoc : ∀ (j : J) (r : D) (k : ℤ) (c : conjImageInS (S j) P.toSubgroup r → LP j),
      (∀ g h : conjImageInS (S j) P.toSubgroup r,
        k • (p j).val ((g : S j), (h : S j)) = τ j (g : S j) (c h) - c (g * h) + c g) →
      (Nat.card (conjImageInS (S j) P.toSubgroup r) : ℤ) ∣ k)
    (hgenLoc : ∀ (j : J) (r : D)
      (u₀ : conjImageInS (S j) P.toSubgroup r × conjImageInS (S j) P.toSubgroup r → LP j),
      (∀ g h k : conjImageInS (S j) P.toSubgroup r,
        τ j (g : S j) (u₀ (h, k)) - u₀ (g * h, k) + u₀ (g, h * k) - u₀ (g, h) = 0) →
      ∃ (k : ℤ) (c : conjImageInS (S j) P.toSubgroup r → LP j),
        ∀ g h : conjImageInS (S j) P.toSubgroup r,
          u₀ (g, h) = k • (p j).val ((g : S j), (h : S j)) +
            (τ j (g : S j) (c h) - c (g * h) + c g))
    (h1Glob : ∀ z : P.toSubgroup → C,
      (∀ g h : P.toSubgroup, z (g * h) = z g + σ (g : D) (z h)) →
      ∃ m : C, ∀ g : P.toSubgroup, z g = σ (g : D) m - m)
    (hordGlob : ∀ (k : ℤ) (c : P.toSubgroup → C),
      (∀ g h : P.toSubgroup, k • F.val ((g : D), (h : D)) = σ (g : D) (c h) - c (g * h) + c g) →
      (Nat.card P.toSubgroup : ℤ) ∣ k)
    (htnGlob : ∀ m : C, (∀ g : P.toSubgroup, σ (g : D) m = m) →
      ∃ (a : P.toSubgroup → ℤ) (m₁ : C),
        m = (∑ g : P.toSubgroup, σ (g : D) m₁) +
          ∑ h : P.toSubgroup, a h • ∑ g : P.toSubgroup, F.val ((g : D), (h : D)))
    (E : ℝ ⊗[ℤ] LinearMap.ker (kernelDifferential (localGlobalSquare F S p v h u)) ≃ₗ[ℝ]
      ℝ ⊗[ℤ] AssembledModule F S p v h u)
    (hE : ∀ g : D, E.toLinearMap ∘ₗ (singleIntLinearMap g).baseChange ℝ =
      (singleIntLinearMap g).baseChange ℝ ∘ₗ E.toLinearMap) :
    Nonempty (Module.Basis {j : J // j ≠ j₀} A
      (A ⊗[ℤ[D]] LinearMap.ker (localGlobalSquare F S p v h u).v)) := by
  obtain ⟨eℚ⟩ := nonempty_rat_monoidAlgebra_equiv_of_real_equiv E hE
  exact nonempty_upperBasis_localGlobalSquare hcomp F S p v h u j₀ hv P h1U h2U h1Loc hordLoc
    hgenLoc h1Glob hordGlob htnGlob eℚ

end UpperBasis

end New.OddPart.RitterWeiss.Tate
