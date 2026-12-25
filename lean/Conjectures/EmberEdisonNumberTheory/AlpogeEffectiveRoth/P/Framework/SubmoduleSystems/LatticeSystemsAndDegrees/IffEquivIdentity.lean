module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.ArakelovDegree

@[expose] public section

open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
namespace ArithmeticGaussianGeometry
namespace FinSubfieldOverData
variable {A : ArithmeticGaussianGeometry} {ι κ μ : Type} [Fintype ι] [Fintype κ] [Fintype μ]

omit [Fintype ι] in
theorem sIdentity_6 {S S' : A.M.Sub ι} (h : ∀ x, x ∈ S.1 ↔ x ∈ S'.1) : S = S' :=
  Subtype.ext (Submodule.ext h)

omit [Fintype κ] in
theorem arithmeticActionEqSum (t : Matrix κ ι ℚ) (x : ι → A.M.W) (k : κ) : arithmeticAction A.M.W t x k = ∑ i, t k i • x i := rfl

theorem specIffTop (t : Matrix κ ι ℚ) (S : A.M.Sub ι) (x : κ → A.M.W) :
    x ∈ (SubmoduleSystem.Sub.map t S).1 ↔ ∃ y ∈ S.1, arithmeticAction A.M.W t y = x := Submodule.mem_map

theorem submoduleSystemIffArithmeticAction (t : Matrix κ ι ℚ) (S : A.M.Sub κ) (x : ι → A.M.W) :
    x ∈ (SubmoduleSystem.Sub.comap t S).1 ↔ arithmeticAction A.M.W t x ∈ S.1 := Submodule.mem_comap

theorem inlIff (S : A.M.Sub ι) (S' : A.M.Sub κ) (x : ι ⊕ κ → A.M.W) :
    x ∈ (directSumSubspace S S').1 ↔ (fun i => x (.inl i)) ∈ S.1 ∧ (fun k => x (.inr k)) ∈ S'.1 := Iff.rfl

theorem submoduleSystemIff {J : Type} [Fintype J] (S : J → A.M.Sub ι) (x : ι × J → A.M.W) :
    x ∈ (SubmoduleSystem.Sub.pi S : A.M.Sub (ι × J)).1 ↔ ∀ j, (fun i => x (i, j)) ∈ (S j).1 :=
  Submodule.mem_iInf _

theorem subIff_3 (x : ι → A.M.W) : x ∈ (⊥ : A.M.Sub ι).1 ↔ x = 0 := Submodule.mem_bot ℚ

theorem iffIff (S S' : A.M.Sub ι) (x : ι → A.M.W) : x ∈ (S ⊓ S').1 ↔ x ∈ S.1 ∧ x ∈ S'.1 := Iff.rfl

omit [Fintype κ] in
theorem arithmeticActionIdentity_15 (e : ι ≃ κ) (x : ι → A.M.W) : arithmeticAction A.M.W (reindexMatrix ℚ e) x = fun k => x (e.symm k) := by
  ext k
  rw [arithmeticActionEqSum, Finset.sum_eq_single (e.symm k)]
  · simp [reindexMatrix]
  · intro i _ hi
    have : e i ≠ k := fun h => hi (by simp [← h])
    simp [reindexMatrix, this]
  · simp

theorem arithmeticActionEqInl (x : ι ⊕ κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (projLeftMatrix ι κ)) x = fun i => x (.inl i) := by
  classical
  ext i
  simp [arithmeticActionEqSum, projLeftMatrix, apply_ite (Int.cast (R := ℚ))]

omit [Fintype ι] in
theorem arithmeticActionCastRingHom (x : κ → A.M.W) : arithmeticAction A.M.W (intMatrixCast ℚ (inclRightMatrix ι κ)) x = Sum.elim (fun _ => 0) x := by
  classical
  ext (i | k) <;> simp [arithmeticActionEqSum, inclRightMatrix, apply_ite (Int.cast (R := ℚ))]

theorem iffSub (e : ι ≃ κ) (S : A.M.Sub ι) (x : κ → A.M.W) : x ∈ (reindexSubspace e S).1 ↔ (fun i => x (e i)) ∈ S.1 := by
  rw [specIffTop]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa [arithmeticActionIdentity_15] using hy
  · intro h
    exact ⟨_, h, by simp [arithmeticActionIdentity_15]⟩

theorem castRingHomIffElim (S : A.M.Sub (ι ⊕ κ)) (x : ι → A.M.W) : x ∈ (firstProjection S).1 ↔ ∃ z, Sum.elim x z ∈ S.1 := by
  rw [specIffTop]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨fun k => y (.inr k), ?_⟩
    convert hy using 1
    ext (i | k) <;> simp [arithmeticActionEqInl]
  · rintro ⟨z, hz⟩
    exact ⟨_, hz, by simp [arithmeticActionEqInl]⟩

theorem flatIffElim (S : A.M.Sub (ι ⊕ κ)) (x : κ → A.M.W) : x ∈ (flat S).1 ↔ Sum.elim (fun _ => 0) x ∈ S.1 := by
  rw [submoduleSystemIffArithmeticAction, arithmeticActionCastRingHom]

open Classical in
theorem arithmeticActionIdentity_120 (j : ι) (x : ι → A.M.W) :
    arithmeticAction A.M.W (fun (_ : Unit) i => if i = j then (1 : ℚ) else 0) x = fun _ => x j := by
  ext u
  change ∑ i, (if i = j then (1 : ℚ) else 0) • x i = x j
  simp

theorem equivIdentity_4 (U : ι → A.M.Sub Unit) : BinaryForms.piSubspace U = reindexSubspace (Equiv.uniqueProd ι Unit) (SubmoduleSystem.Sub.pi U) := by
  refine le_antisymm (fun x hx => ?_) (le_iInf fun j x hx => ?_)
  · rw [iffSub, submoduleSystemIff]
    intro j
    have := (submoduleSystemIffArithmeticAction _ _ _).1 ((iInf_le _ j : BinaryForms.piSubspace U ≤ _) hx)
    rwa [arithmeticActionIdentity_120] at this
  · rw [iffSub, submoduleSystemIff] at hx
    refine (submoduleSystemIffArithmeticAction _ _ _).2 ?_
    rw [arithmeticActionIdentity_120]
    exact hx j

theorem iffEquivIdentity (U : ι → A.M.Sub Unit) (x : ι → A.M.W) : x ∈ (BinaryForms.piSubspace U).1 ↔ ∀ j, (fun _ => x j) ∈ (U j).1 := by
  rw [equivIdentity_4, iffSub, submoduleSystemIff]
  rfl

end FinSubfieldOverData
end ArithmeticGaussianGeometry
end ArithmeticProofFramework
