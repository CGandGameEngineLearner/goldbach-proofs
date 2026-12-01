import New.Congruences.FirstOrder.RitterWeissLocalGlobal
import Mathlib.LinearAlgebra.TensorProduct.Tower

/-! # Character readings on the degree-zero lattice of places

A character trivial on a decomposition group reads the corresponding cosets
in the permutation lattice. If it is nontrivial on the full group, a difference
of two places has nonzero reading even after imposing total degree zero.
-/

noncomputable section

namespace ERH.DKRibet

open LinearMap New.OddPart.RitterWeiss New.OddPart.RitterWeiss.Tate Representation
open scoped TensorProduct MonoidAlgebra

variable {G K : Type} [CommGroup G] [Field K] (χ : G →* Kˣ)

/-- The scalar action at the chosen character. -/
abbrev placeCharacterMap : ℤ[G] →+* K :=
  (MonoidAlgebra.lift ℤ K G ((Units.coeHom K).comp χ)).toRingHom

variable (H : Subgroup G) (trivialOn : H ≤ χ.ker)

private abbrev perm := Representation.ofMulAction ℤ G (G ⧸ H)

private abbrev weight (x : G ⧸ H) : K := QuotientGroup.lift H χ trivialOn x

private def placeSum : (perm H).asModule →ₗ[ℤ] K :=
  Finsupp.linearCombination ℤ (weight χ H trivialOn) ∘ₗ (MonoidAlgebra.coeffLinearEquiv ℤ).toLinearMap ∘ₗ
    (perm H).asModuleEquiv.toLinearMap

private theorem sum_single (x : G ⧸ H) (n : ℤ) :
    placeSum χ H trivialOn ((perm H).asModuleEquiv.symm (MonoidAlgebra.single x n)) =
      n • weight χ H trivialOn x := by
  exact Finsupp.linearCombination_single ℤ (v := weight χ H trivialOn) n x

/-- The weighted sum in the place permutation lattice is linear for the
full integral group-ring action through the character. -/
def orbitPlaceReading : letI := (placeCharacterMap χ).toAlgebra
    (perm H).asModule →ₗ[ℤ[G]] K := by
  letI := (placeCharacterMap χ).toAlgebra
  refine { (placeSum χ H trivialOn).toAddHom with map_smul' := ?_ }
  intro r y
  change placeSum χ H trivialOn (r • y) = placeCharacterMap χ r * placeSum χ H trivialOn y
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add a b ha hb => simp [add_smul, add_mul, ha, hb]
  | single g n =>
    obtain ⟨v, rfl⟩ := (perm H).asModuleEquiv.symm.surjective y
    induction v using MonoidAlgebra.induction_linear with
    | zero => simp
    | add a b ha hb => simp only [map_add, smul_add, map_add, mul_add, ha, hb]
    | single x m =>
      have hx : weight χ H trivialOn (g • x) = (χ g : K) * weight χ H trivialOn x := by
        induction x using QuotientGroup.induction_on with
        | H t => exact congrArg Units.val (χ.map_mul g t)
      change placeSum χ H trivialOn ((perm H).asModuleEquiv.symm
        ((perm H).asAlgebraHom (MonoidAlgebra.single g n) (MonoidAlgebra.single x m))) = _
      rw [Representation.asAlgebraHom_single, LinearMap.smul_apply, Representation.ofMulAction_single]
      change placeSum χ H trivialOn (n • (perm H).asModuleEquiv.symm (MonoidAlgebra.single (g • x) m)) = _
      rw [map_zsmul, sum_single, sum_single, hx]
      simp [placeCharacterMap, MonoidAlgebra.lift_single, zsmul_eq_mul, mul_assoc, mul_left_comm]

/-- A difference of two places gives an explicit nonzero class after
specializing the degree-zero lattice at this character. -/
theorem degreeZero_visible {J : Type} [Fintype J] (S : J → Subgroup G) (j : J)
    (hS : S j ≤ χ.ker) (t : G) (ht : χ t ≠ 1) :
    letI := (placeCharacterMap χ).toAlgebra
    Nontrivial (K ⊗[ℤ[G]] ker (totalPlaceDegree S)) := by
  classical
  let := (placeCharacterMap χ).toAlgebra
  let δ (x : G ⧸ S j) : (perm (S j)).asModule :=
    (perm (S j)).asModuleEquiv.symm (MonoidAlgebra.single x 1)
  let v : ∀ i, (perm (S i)).asModule := Pi.single j (δ (QuotientGroup.mk t) - δ 1)
  have hv : v ∈ ker (totalPlaceDegree S) := by
    rw [mem_ker, totalPlaceDegree, sumLocal_apply]
    rw [Finset.sum_eq_single j]
    · simp only [v, Pi.single_eq_same, map_sub, sub_eq_zero]
      exact (placeDegree_single (D := G) (G ⧸ S j) (QuotientGroup.mk t) 1).trans
        (placeDegree_single (D := G) (G ⧸ S j) 1 1).symm
    · intro i _ hi
      simp [v, Pi.single_eq_of_ne hi]
    · simp
  let read := orbitPlaceReading χ (S j) hS ∘ₗ LinearMap.proj j ∘ₗ (ker (totalPlaceDegree S)).subtype
  let x : ker (totalPlaceDegree S) := ⟨v, hv⟩
  have hx : read x ≠ 0 := by
    change placeSum χ (S j) hS (v j) ≠ 0
    rw [show v j = δ (QuotientGroup.mk t) - δ 1 from Pi.single_eq_same .., map_sub]
    simp only [δ, sum_single, one_smul, sub_ne_zero]
    exact fun h ↦ ht (Units.ext (by simpa [weight] using h))
  refine ⟨⟨1 ⊗ₜ[ℤ[G]] x, 0, fun he ↦ hx ?_⟩⟩
  simpa using congrArg (read.liftBaseChange K) he

/-- A group-ring specialization restricts to a unit-valued character on group elements. -/
abbrev groupReading {T : Type*} [CommRing T] (φ : ℤ[G] →+* T) : G →* Tˣ :=
  (φ.toMonoidHom.comp (MonoidAlgebra.of ℤ G)).toHomUnits

theorem placeCharacterMap_groupReading (φ : ℤ[G] →+* K) :
    placeCharacterMap (groupReading φ) = φ := by
  apply RingHom.ext
  intro r
  induction r using MonoidAlgebra.induction_linear with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | single g n =>
    have h : MonoidAlgebra.single g n = (n : ℤ[G]) * MonoidAlgebra.of ℤ G g := by
      simp [MonoidAlgebra.of_apply, MonoidAlgebra.single_mul_single, MonoidAlgebra.intCast_def]
    rw [h]
    simp [placeCharacterMap, groupReading]

/-- The same place test survives any integral surjection onto the degree-zero
place lattice. This applies to enlarged Tate squares using the comparison on
their cone, without comparing the kernels of the two differentials. -/
theorem cone_visible_of_place {J N : Type} [Fintype J] [AddCommGroup N] [Module ℤ[G] N]
    (φ : ℤ[G] →+* K) (S : J → Subgroup G) (q : N →ₗ[ℤ[G]] ker (totalPlaceDegree S))
    (surj : Function.Surjective q) (j : J) (fixed : S j ≤ (groupReading φ).ker)
    (t : G) (moved : groupReading φ t ≠ 1) :
    letI := φ.toAlgebra
    Nontrivial (K ⊗[ℤ[G]] N) := by
  have h := degreeZero_visible (groupReading φ) S j fixed t moved
  rw [placeCharacterMap_groupReading] at h
  let := φ.toAlgebra
  exact (LinearMap.lTensor_surjective K surj).nontrivial

section ArithmeticSquare

variable [Fintype G] [TopologicalSpace G] {C : Type} [AddCommGroup C] [TopologicalSpace C]
  [DiscreteTopology C] {ρ : Representation ℤ G C} (F : New.Z2 ρ)
  {J : Type} [Fintype J] (S : J → Subgroup G) [∀ j, Fintype (S j)]
  {P : J → Type} [∀ j, AddCommGroup (P j)] [∀ j, TopologicalSpace (P j)] [∀ j, DiscreteTopology (P j)]
  {τ : ∀ j, Representation ℤ (S j) (P j)} (p : ∀ j, New.Z2 (τ j))
  (v : ∀ j, (τ j).IntertwiningMap (ρ.comp (S j).subtype))
  (h : ∀ j, CompatibleClasses (p j) F (subgroupIncl (S j)) (v j))
  {U : Type} [AddCommGroup U] [Module ℤ[G] U] (u : U →ₗ[ℤ[G]] ρ.asModule)

/-- On the local-to-global square, total degree gives the required
specialized quotient of the arithmetic cone. -/
theorem localGlobal_place_visible (j : J) (hS : S j ≤ χ.ker) (t : G) (ht : χ t ≠ 1) :
    letI := (placeCharacterMap χ).toAlgebra
    Nontrivial (K ⊗[ℤ[G]] AssembledModule F S p v h u) := by
  let := (placeCharacterMap χ).toAlgebra
  let := degreeZero_visible χ S j hS t ht
  exact (LinearMap.lTensor_surjective K (degreeZeroProjection_surjective F S p v h u)).nontrivial

end ArithmeticSquare
end ERH.DKRibet
