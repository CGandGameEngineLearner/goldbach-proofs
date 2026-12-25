module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.RelIdentity
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups

@[expose] public section

open Filter Topology
open scoped ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.RelAddEdistTheory
universe u
open SubmoduleSystem SubmoduleSystem.Sub

section CompleteMeasuredSubmoduleSystem
variable {R : Type} [CommRing R] {M : FiniteMassSubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ]

theorem relEqCard_4 : M.rel (⊤ : M.toSubmoduleSystem.Sub ι) ⊥ = Fintype.card ι * M.rel (⊤ : M.toSubmoduleSystem.Sub Unit) ⊥ := by
  rw [← relEqCard_3, subEqTop_3, subEqBot_8]

theorem relDistinct_23 : M.rel (⊤ : M.toSubmoduleSystem.Sub ι) ⊥ ≠ ∞ := by
  rw [relEqCard_4]
  exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) M.fin

theorem relDistinct (A B : M.toSubmoduleSystem.Sub ι) : M.rel A B ≠ ∞ :=
  ne_top_of_le_ne_top relDistinct_23 (relBound_11 _ le_top bot_le)

theorem relDistinct_22 (A B : ℕ → M.toSubmoduleSystem.Sub ι) : (⨆ n, M.rel (A n) (B n)) ≠ ∞ :=
  ne_top_of_le_ne_top relDistinct_23 (iSup_le fun _ => relBound_11 _ le_top bot_le)

abbrev lengthInProof (A : M.toSubmoduleSystem.Sub ι) : ℝ := (M.rel A ⊥).toReal

theorem relIdentity_41 (A B : M.toSubmoduleSystem.Sub ι) : lengthInProof A = (M.rel A B).toReal + lengthInProof (A ⊓ B) := by
  rw [lengthInProof, M.rel_add bot_le (inf_le_left : A ⊓ B ≤ A), M.rel_inf,
    ENNReal.toReal_add (relDistinct _ _) (relDistinct _ _)]

theorem relIdentity_69 {A B : M.toSubmoduleSystem.Sub ι} (h : B ≤ A) : lengthInProof A = (M.rel A B).toReal + lengthInProof B := by
  rw [relIdentity_41 A B, inf_eq_right.2 h]

theorem addIdentity_263 (A B : M.toSubmoduleSystem.Sub ι) : lengthInProof (A ⊔ B) + lengthInProof (A ⊓ B) = lengthInProof A + lengthInProof B := by
  rw [relIdentity_69 (le_sup_right : B ≤ A ⊔ B), relIdentity, relIdentity_41 A B, add_right_comm]

theorem strictMonoSub_2 : StrictMono (lengthInProof : M.toSubmoduleSystem.Sub ι → ℝ) := fun A B h => by
  rw [relIdentity_69 h.le, lt_add_iff_pos_left]
  exact ENNReal.toReal_pos (fun h₀ => h.not_ge (M.strict h₀)) (relDistinct _ _)

theorem tendstoBound_10 (A : ℕ → M.toSubmoduleSystem.Sub ι) (h : Monotone A) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => lengthInProof (A n)) atTop (𝓝 (lengthInProof B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.up A h (relDistinct_22 _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).const_sub (lengthInProof B)
  rw [ENNReal.toReal_zero, sub_zero] at this
  exact this.congr fun n => sub_eq_of_eq_add' (relIdentity_69 (M.strict (hB n)))

theorem tendstoBound_11 (A : ℕ → M.toSubmoduleSystem.Sub ι) (h : Antitone A) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => lengthInProof (A n)) atTop (𝓝 (lengthInProof B)) := by
  obtain ⟨B, hB, lim⟩ := M.complete.down A h (relDistinct_22 _ _)
  refine ⟨B, fun n => M.strict (hB n), ?_⟩
  have := ((ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp lim).add_const (lengthInProof B)
  rw [ENNReal.toReal_zero, zero_add] at this
  exact this.congr fun n => (relIdentity_69 (M.strict (hB n))).symm

@[reducible] def subInProof_125 : RealValuedLattice (M.toSubmoduleSystem.Sub ι) where
  val := lengthInProof
  val_sup_add_val_inf := addIdentity_263
  strict := strictMonoSub_2
  up A h _ := tendstoBound_10 A h
  down A h _ := tendstoBound_11 A h

theorem existsIsLUB (s : Set (M.toSubmoduleSystem.Sub ι)) : ∃ B, IsLUB s B :=
  letI := subInProof_125 (M := M) (ι := ι)
  RealValuedLattice.existsIsLUB_2 s

theorem existsIsGLB (s : Set (M.toSubmoduleSystem.Sub ι)) : ∃ B, IsGLB s B :=
  letI := subInProof_125 (M := M) (ι := ι)
  RealValuedLattice.existsIsGLB_2 s

theorem addIdentity_220 {A K : M.toSubmoduleSystem.Sub ι} {A' : M.toSubmoduleSystem.Sub κ} (h : M.rel A' ⊥ = M.rel A K) :
    lengthInProof A = lengthInProof A' + lengthInProof (A ⊓ K) := by rw [relIdentity_41 A K, ← h]
end CompleteMeasuredSubmoduleSystem

theorem submoduleSystemIdentity_2 {R : Type} [CommRing R] {M : SubmoduleSystem.{u} R} {ι κ : Type} [Fintype ι] [Fintype κ] (t : Matrix κ ι R)
    (U : ι → M.Sub Unit) : ⨆ i, (Sub.columnImage (fun k => t k i) (U i)).1 =
      ((Sub.pi U).map (Matrix.of fun k (p : Unit × ι) => t k p.2)).1 := by
  classical
  refine le_antisymm (iSup_le fun i y hy => ?_) ?_
  · obtain ⟨w, hw, rfl⟩ := scalarColumnImageIff.1 hy
    refine ⟨fun p => if p.2 = i then w else 0, submoduleSystemIff.2 fun j => ?_, funext fun k => ?_⟩
    · by_cases h : j = i
      · simpa [h] using hw
      · simp only [h, ite_false]
        exact (U j).1.zero_mem
    · simp [arithmeticActionEqSum, Fintype.sum_prod_type]
  · rintro _ ⟨x, hx, rfl⟩
    have sum : arithmeticAction M.W (Matrix.of fun k (p : Unit × ι) => t k p.2) x = ∑ i, fun k => t k i • x ((), i) :=
      funext fun k => by simp [arithmeticActionEqSum, Fintype.sum_prod_type]
    rw [sum]
    exact Submodule.sum_mem _ fun i _ => Submodule.mem_iSup_of_mem i (scalarColumnImageIff.2 ⟨_, submoduleSystemIff.1 hx i, rfl⟩)

section strictInProof_6
variable {L L' : Type*} [CompleteRankLattice L] [CompleteRankLattice L'] (f : BoundedLatticeHom L L') (hvImpl : ∀ a, val (f a) = val a)
include hvImpl

theorem iSupLeOrderHomClassEq {J : Sort*} (a : J → L) : f (⨆ j, a j) = ⨆ j, f (a j) := by
  refine (RealValuedLattice.aEqB_3 (iSup_le fun j => OrderHomClass.mono f (le_iSup a j)) ?_).symm
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteRankLattice.supStrictBound (fun j : PLift J => a j.down) hε
  rw [iSup_plift_down, ← hvImpl (s.sup _), map_finset_sup] at hs
  rw [hvImpl]
  exact hs.le.trans (add_le_add (RealValuedLattice.strictMonotoneLe (Finset.sup_le fun j _ => le_iSup (fun j => f (a j)) j.down)) le_rfl)

theorem leIInfOrderHomClassEq {J : Sort*} (a : J → L) : f (⨅ j, a j) = ⨅ j, f (a j) := by
  refine RealValuedLattice.aEqB_3 (le_iInf fun j => OrderHomClass.mono f (iInf_le a j)) ?_
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨s, hs⟩ := CompleteRankLattice.infLtAdd (fun j : PLift J => a j.down) hε
  rw [iInf_plift_down, ← hvImpl (s.inf _), map_finset_inf] at hs
  rw [hvImpl]
  exact (RealValuedLattice.strictMonotoneLe (Finset.le_inf fun j _ => iInf_le (fun j => f (a j)) j.down)).trans hs.le
end strictInProof_6

end ArithmeticProofFramework.RelAddEdistTheory
