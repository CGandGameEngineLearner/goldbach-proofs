module
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.Low
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.Gen

@[expose] public section
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules
open ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {N N₀ : subringInProof_5 p m}

private theorem relationReflTransGen_3 (hN : N.FG) (le : N₀ ≤ N) : Relation.ReflTransGen (· ⋖ ·) N₀ N := by
  have fin : (N : Set (VectorModPow p m)).Finite := iffIffFgFiniteOfFinite.1 hN
  refine ValuationSubringMatrixCondition.relationReflTransGen_2 (.of_finite_image (f := SetLike.coe) ?_ SetLike.coe_injective.injOn) le
  refine fin.finite_subsets.subset ?_
  rintro _ ⟨M, hM, rfl⟩
  exact hM.2

omit [Fact p.Prime] in
private theorem lowEqAdd (d : ℕ) : low p m d = wittVector_3 (1 : stableGLModPow p m) fun _ : Fin d => m + 1 := by
  have gen : ∀ l : Fin d, ValuationSubringMatrixCondition.gen (1 : stableGLModPow p m) (fun _ => m + 1) l = basisVec l := fun l => by
    rw [ValuationSubringMatrixCondition.gen, Nat.sub_self, pow_zero, one_smul]
    rfl
  refine le_antisymm ?_ (ValuationSubringMatrixCondition.mulLeTrace.2 fun l => gen l ▸ Finsupp.single_mem_supported _ 1 l.2)
  rw [low, Finsupp.supported_eq_span_single, Submodule.span_le]
  rintro _ ⟨l, hl, rfl⟩
  exact Set.mem_of_eq_of_mem (gen ⟨l, hl⟩).symm (ValuationSubringMatrixCondition.evalNeZero_2 1 _ ⟨l, hl⟩)

theorem tendstoBound_2 {d : ℕ} (h : N ≤ low p m d) : ∃ (g : stableGLModPow p m) (j : Fin d → ℕ),
    stableGL.ActsBelow g d ∧ stableGL.ActsBelow g⁻¹ d ∧ (∀ l, j l ≤ m + 1) ∧ N = wittVector_3 g j := by
  have chain := relationReflTransGen_3 (lowInProof d) h
  clear h
  induction chain using Relation.ReflTransGen.head_induction_on with
  | refl => exact ⟨1, _, SupportSingleSubsetIsDenseTheory.submoduleEqElim d, SupportSingleSubsetIsDenseTheory.subalgebraInProof_39 (SupportSingleSubsetIsDenseTheory.submoduleEqElim d), fun _ => le_rfl, lowEqAdd d⟩
  | head evalEqFderiv _ ih =>
    obtain ⟨g, j, hg, -, hj, rfl⟩ := ih
    obtain ⟨g', l, hg', -, -, eq⟩ := ValuationSubringMatrixCondition.subgroupEqWittVector hj evalEqFderiv
    refine ⟨g * g', _, SupportSingleSubsetIsDenseTheory.subalgebraInProof_30 hg hg', SupportSingleSubsetIsDenseTheory.subalgebraInProof_39 (SupportSingleSubsetIsDenseTheory.subalgebraInProof_30 hg hg'), fun k => ?_, eq⟩
    exact (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k)

theorem ModulesCondition.fEqCoeff (h : ModulesCondition N) : ∃ g, ArithmeticCondition g N := by
  rcases h with fg | cof
  · obtain ⟨d, hd⟩ := lowIff.1 fg
    obtain ⟨g, j, -, -, hj, eq⟩ := tendstoBound_2 hd
    exact ⟨g, d, j, hj, .inl eq⟩
  · obtain ⟨d, hd⟩ := Filter.eventually_atTop.1 cof
    obtain ⟨g, j, hg, -, hj, eq⟩ := tendstoBound_2 (N := N ⊓ low p m d) inf_le_right
    have statement_eq_proof_type : signIdentity g d = signIdentity 1 d := congrArg (Submodule.span _) (Set.image_congr fun l hl => hg.1 l hl)
    exact ⟨g, d, j, hj, .inr (by rw [statement_eq_proof_type, ← eq]; exact cEqLow hd)⟩

theorem chainClear (hN : N.FG) (le : N₀ ≤ N) {P : subringInProof_5 p m → Prop} (h₀ : P N₀)
    (step : ∀ (g : stableGLModPow p m) (d : ℕ) (j : Fin d → ℕ) (l : Fin d), (∀ l, j l ≤ m + 1) → j l ≤ m → N₀ ≤ wittVector_3 g j →
      P (wittVector_3 g j) → P (wittVector_3 g (Function.update j l (j l + 1)))) : P N := by
  have chain := relationReflTransGen_3 hN le
  clear le
  induction chain with
  | refl => exact h₀
  | tail chain evalEqFderiv ih =>
    have below := ih (leLowIff hN evalEqFderiv.le)
    have le := Relation.reflTransGen_le_of_le (r := (· ≤ ·)) (fun _ _ => CovBy.le) _ _ chain
    obtain ⟨d, hd⟩ := lowIff.1 hN
    obtain ⟨g, j, -, -, hj, rfl⟩ := tendstoBound_2 hd
    obtain ⟨g', l, -, pos, statement_eq_proof_type, rfl⟩ := ValuationSubringMatrixCondition.subgroupEqWittVector hj evalEqFderiv
    have hl := hj l
    have up := step _ d _ l
      (fun k => (update_le_self_iff.2 (Nat.sub_le _ _) k).trans (hj k))
      (by rw [Function.update_self]; omega) le below
    rwa [Function.update_idem, Function.update_self, Nat.sub_add_cancel pos, Function.update_eq_self, ← statement_eq_proof_type] at up

end ArithmeticProofFramework.PrimePowerModules
