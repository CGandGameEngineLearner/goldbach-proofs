import New.Derivatives.Vacuum.ReducedThetaCoordinates

/-! # Isotropic splittings on the signed prime-to-characteristic division fibre -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits NumberField New Module
open AlgebraicGeometry.Spec
open scoped MonoidalCategory

namespace ERH.VacuumDescent.CubicalFibreModel

/-- A commuting projective action splits by normalizing all operators on one common
eigenline. The result consists of scalar multiples of the given operators. -/
private theorem split_commuting_projective_action {k V A : Type*} [Field k] [IsAlgClosed k]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V] [Nontrivial V] [Group A]
    (T : A → V ≃ₗ[k] V) (comm : ∀ a b v, T a (T b v) = T b (T a v))
    (projective : ∀ a b, ∃ c : k, ∀ v, T a (T b v) = c • T (a * b) v) :
    ∃ (X : A →* (V ≃ₗ[k] V)) (u : A → kˣ), ∀ a v, X a v = (u a : k) • T a v := by
  have : Nontrivial (⊤ : Submodule k V) := (Submodule.topEquiv (R := k) (M := V)).symm.injective.nontrivial
  obtain ⟨e, -, w, -, hw, he⟩ := New.exists_eigenvector_of_commute (fun a ↦ (T a).toLinearMap)
    (S := (⊤ : Submodule k V)) (fun _ _ _ ↦ trivial) (fun a b v _ ↦ comm a b v) (U := ⊥) bot_ne_top
  change ∀ a, T a w = e a • w at he
  have hne (a) : e a ≠ 0 := by
    intro ha
    exact hw ((T a).map_eq_zero_iff.mp (by simpa [ha] using he a))
  let u (a) := (Units.mk0 (e a) (hne a))⁻¹
  let X (a) := LinearEquiv.smulOfUnit (M := V) (u a) * T a
  have val (a v) : X a v = (e a)⁻¹ • T a v := rfl
  have mul (a b) : X (a * b) = X a * X b := by
    obtain ⟨c, hc⟩ := projective a b
    have h := hc w
    rw [he, map_smul, he, he, smul_smul, smul_smul] at h
    have hcoeff := smul_left_injective k (show w ≠ 0 from hw) h
    ext v
    change X (a * b) v = X a (X b v)
    rw [val, val, val, map_smul, hc, smul_smul, smul_smul]
    congr 1
    field_simp [hne]
    linear_combination hcoeff
  exact ⟨{ toFun := X
           map_one' := mul_left_cancel (a := X 1) (by simpa only [one_mul, mul_one] using (mul 1 1).symm)
           map_mul' := mul }, u, fun _ _ ↦ rfl⟩

private theorem translationLift_smul {k : Type} [Field k] {A : Over (Spec (CommRingCat.of k))}
    [AddObj A] {ι : Type} {L : New.LineBundle A.left ι}
    {z : 𝟙_ _ ⟶ A} {T : End k (L.H0 k)} (hT : Variety.IsTranslationLift L z T) (r : kˣ) :
    Variety.IsTranslationLift L z ((r : k) • T) := by
  obtain ⟨u, hu, he⟩ := hT
  let c (B : CommRingCat) (t : Spec B ⟶ A.left) := (preimage (t ≫ A.hom)).hom (r : k)
  refine ⟨fun i B t ↦ c B t * u i B t, ⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro i B D φ t ht
    dsimp only
    rw [map_mul, hu.1.1 i φ t ht]
    congr 1
    simp [c, Category.assoc]
  · intro i j B t hi hj
    dsimp only
    rw [hu.1.2 i j B t hi hj]
    ring
  · intro i B t hi
    exact (r.isUnit.map _).mul (hu.2 i B t hi)
  · intro s i j B t hi hj
    change (((r : k) • T s).val i B t) = _
    rw [Variety.H0_smul, he s i j B t hi hj]
    exact (mul_assoc ..).symm

private theorem exists_split_isotropic_lifts {k I : Type} [Field k] [IsAlgClosed k] [AddCommGroup I]
    {A : Over (Spec (CommRingCat.of k))} [IsAbelianScheme A]
    {ι : Type} (L : New.LineBundle A.left ι) [FiniteDimensional k (L.H0 k)] [Nontrivial (L.H0 k)]
    (z : I →+ (𝟙_ _ ⟶ A))
    (lift : ∀ i, ∃ T : End k (L.H0 k), Variety.IsTranslationLift L (z i) T)
    (comm : ∀ i j T U, Variety.IsTranslationLift L (z i) T → Variety.IsTranslationLift L (z j) U →
      ∀ v, T (U v) = U (T v)) :
    ∃ X : Multiplicative I →* ((L.H0 k) ≃ₗ[k] (L.H0 k)),
      ∀ i, Variety.IsTranslationLift L (z i) (X (.ofAdd i)).toLinearMap := by
  choose T hT using lift
  let F (a : Multiplicative I) := LinearEquiv.ofInjectiveEndo (T a.toAdd) (hT a.toAdd).injective
  have hconst := Variety.hasConstFunctions_of_isPullback (A := A) (IsPullback.id_horiz A.hom)
  obtain ⟨X, u, hu⟩ := split_commuting_projective_action F
    (fun a b ↦ comm _ _ _ _ (hT a.toAdd) (hT b.toAdd)) (by
      intro a b
      have hL := (hT a.toAdd).mul (hT b.toAdd)
      rw [← map_add] at hL
      exact hL.exists_eq_smul hconst (hT _))
  refine ⟨X, fun i ↦ ?_⟩
  have eq : (X (.ofAdd i)).toLinearMap = (u (.ofAdd i) : k) • T i := LinearMap.ext (hu _)
  rw [eq]
  exact translationLift_smul (hT i) _

variable {K E : Type} [Field K] [Field E] [CMType E] [WeilData E]
    {σ : K →+* ℂ} {M : CubicalFibreModel (Spec (CommRingCat.of (𝓞 K)))}
    {S : M.chart → PointFn M.X} {p N : ℕ} [Fact p.Prime] [PadicPlace p]

local notation "κ[" q "]" => IsLocalRing.ResidueField (embValRing (p := q))
local notation "κ" => IsLocalRing.ResidueField (embValRing (p := p))

/-- A symplectic marking of the prime-to-characteristic division group and the
Riemann–Roch dimension bound for the polarized fibre. Each marked point is realized
by an original rational division label. The pairing is tested on arbitrary lifts;
existence, normalization and multiplication of operators are deduced below.
For the separable theta pairing and dimension see Mumford, *On the equations defining
abelian varieties I*, §1, Theorem 1 and its corollary, pp. 293–295, and Theorem 2,
p. 297. The marking by the given signed labels is required on this model. -/
structure SignedCharts.DivisionThetaPairing (C : SignedCharts σ M E)
    (hS : M.line.IsSection S) (p N : ℕ) [Fact p.Prime] [PadicPlace p] where
  level : ((InfinitePlace E × Unit → ZMod N) × (InfinitePlace E × Unit → ZMod N)) →+
    (𝟙_ _ ⟶ specialFibre σ M p)
  represented a : ∃ x : Unit → E, ∃ hx : (N : E) • x ∈ idealLattice E Unit,
    ((C.torsionCharts hS).divisionPoint p x hx).reduction = level a
  root : κ[p]
  primitive : IsPrimitiveRoot root N
  comm a b (T U : End κ[p] ((fibrePower σ M p N).H0 κ[p])) :
    Variety.IsTranslationLift (fibrePower σ M p N) (level a) T →
    Variety.IsTranslationLift (fibrePower σ M p N) (level b) U →
    ∀ v, T (U v) = root ^ (dotProduct a.1 b.2 - dotProduct b.1 a.2).val • U (T v)
  finiteDimensional : FiniteDimensional κ[p] ((fibrePower σ M p N).H0 κ[p])
  dimension : finrank κ[p] ((fibrePower σ M p N).H0 κ[p]) ≤ N ^ Fintype.card (InfinitePlace E × Unit)

/-- Construct the two commuting group actions of the split theta group from the
alternating Weil pairing on its labelled division points. -/
theorem SignedCharts.DivisionThetaPairing.exists_splitThetaGroup {C : SignedCharts σ M E}
    {hS : M.line.IsSection S} (G : C.DivisionThetaPairing hS p N)
    (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass) (hN : 2 ≤ N)
    (hv : reducedPowerSection (σ := σ) (p := p) (N := 1) hS ≠ 0) :
    Nonempty (C.SplitDivisionThetaGroup hS p N) := by
  classical
  have : IsAlgClosed κ := ((New.Variety.IsAbsIntegrallyClosed.of_isIntegrallyClosedIn ℂ).of_surjective
    (IsLocalRing.residue_surjective (R := embValRing (p := p)))).isAlgClosed
  have := G.finiteDimensional
  obtain ⟨_, _, hi, hval⟩ := (fibre_tests_of_nonzero_reduction hS hc hN hv).1
  have : Nontrivial ((fibrePower σ M p N).H0 κ) := ⟨⟨_, _, reducedPowerSection_ne_zero (N := N) hS hi hval⟩⟩
  choose label period red using G.represented
  let A := InfinitePlace E × Unit → ZMod N
  let x : A →+ (𝟙_ _ ⟶ specialFibre σ M p) := G.level.comp (AddMonoidHom.inl A A)
  let y : A →+ (𝟙_ _ ⟶ specialFibre σ M p) := G.level.comp (AddMonoidHom.inr A A)
  have lift a : ∃ T, Variety.IsTranslationLift (fibrePower σ M p N) (G.level a) T := by
    rw [← red]
    exact ((C.torsionCharts hS).divisionPoint p _ _).exists_translationLift hc
  obtain ⟨X, hX⟩ := exists_split_isotropic_lifts (fibrePower σ M p N) x
    (fun a ↦ lift (a, 0)) (fun a b T U hT hU v ↦ by simpa using G.comm (a, 0) (b, 0) T U hT hU v)
  obtain ⟨Y, hY⟩ := exists_split_isotropic_lifts (fibrePower σ M p N) y
    (fun b ↦ lift (0, b)) (fun a b T U hT hU v ↦ by simpa using G.comm (0, a) (0, b) T U hT hU v)
  exact ⟨{ leftLabel := fun a ↦ label (a, 0)
           rightLabel := fun b ↦ label (0, b)
           leftPeriod := fun a ↦ period (a, 0)
           rightPeriod := fun b ↦ period (0, b)
           leftAction := X
           rightAction := Y
           leftLift := fun a ↦ (red (a, 0)).symm ▸ hX a
           rightLift := fun b ↦ (red (0, b)).symm ▸ hY b
           root := G.root
           primitive := G.primitive
           comm := fun a b v ↦ by simpa using G.comm (a.toAdd, 0) (0, b.toAdd) _ _ (hX _) (hY _) v
           finiteDimensional := G.finiteDimensional
           dimension := G.dimension }⟩

/-- The reduced structure on the native signed division fibre, using only its geometric
symplectic level, its commutator and its section-space dimension bound. -/
theorem TorsionCharts.reducedThetaStructure_of_divisionThetaPairing (C : SignedCharts σ M E)
    (hS : M.line.IsSection S) (hc : Pic.ParallelogramLaw (A := M.group) M.line.picClass) (hN : 2 ≤ N)
    (hv : reducedPowerSection (σ := σ) (p := p) (N := 1) hS ≠ 0)
    (G : C.DivisionThetaPairing hS p N) : Nonempty ((C.torsionCharts hS).ReducedThetaStructure p N) :=
  reducedThetaStructure_of_splitThetaGroup C hS hc hN hv (G.exists_splitThetaGroup hc hN hv).some

end ERH.VacuumDescent.CubicalFibreModel
