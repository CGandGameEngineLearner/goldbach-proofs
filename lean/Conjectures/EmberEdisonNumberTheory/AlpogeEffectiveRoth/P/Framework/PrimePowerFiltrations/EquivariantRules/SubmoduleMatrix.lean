module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.EquivariantRules.IsCenteredEquivariant

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
open RadialMetricAction

variable {Γ Δ : Type}

theorem mulEqFderiv [Fintype Γ] {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal E) (h' : IsUniformLocal E') : ∃ g : mixedRenamingGroup, moveVar g E = E' :=
  conj' h.1 h'.1 fun c => (h.2 c).trans (h'.2 c).symm

theorem locIdentity_18 [Fintype Γ] {E E' : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (h : IsUniformLocal E) (h' : IsUniformLocal E') (i : Indep E Z)
    (i' : Indep E' Z) : ∃ g : mixedRenamingGroup, moveVar g E = E' ∧ moveVar g Z = Z := by
  have law : SameLaw (pairVariables E Z) (pairVariables E' Z) := fun c => by
    simp only [Prod.ext_iff]
    rw [i.2.2, i'.2.2, h.2, h'.2]
  obtain ⟨g, hg⟩ := conj' (h.1.evalEqZero i.2.1) (h'.1.evalEqZero i.2.1) law
  exact ⟨g, congrArg (Prod.fst ∘ ·) hg, congrArg (Prod.snd ∘ ·) hg⟩

theorem locEqZ {g : mixedRenamingGroup} {Z : MixedSampleSpace → Γ} {E : MixedSampleSpace → Δ} (h : IsDeterminedBy E Z) (hg : moveVar g Z = Z) : moveVar g E = E :=
  funext fun ω => h _ _ (congrFun hg ω)

theorem dependsOnSubmoduleSize (I : Finset MixedAlphabetIndex) : DependsOn (submoduleSize I) (I : Set MixedAlphabetIndex) :=
  fun _ _ h => funext fun n => h n n.2

theorem existsSubmoduleDisjoint (Γ : Type) [Fintype Γ] [Nonempty Γ] (I : Finset MixedAlphabetIndex) :
    ∃ (E : MixedSampleSpace → Γ) (J : Finset MixedAlphabetIndex), Disjoint I J ∧ IsUniformLocal E ∧ DependsOn E (J : Set MixedAlphabetIndex) := by
  obtain ⟨E, J, hd, hE, hB⟩ := finsuppIdentity Γ I
  refine ⟨E, J, hd, hE, fun ω ω' h => ?_⟩
  have ker : Setoid.ker E = Setoid.ker (submoduleSize J) := hB.trans (setoidEqElimInr 1 (submoduleSize J)).symm
  have : Setoid.ker E ω ω' := ker ▸ dependsOnSubmoduleSize J h
  exact this

theorem addGt_11 [Fintype Γ] {E : MixedSampleSpace → Γ} {Z : MixedSampleSpace → Δ} (hE : IsUniformLocal E) (hi : Indep E Z) :
    ∃ (arithmeticRoth : ℕ → MixedSampleSpace → Γ) (g : ℕ → mixedRenamingGroup), arithmeticRoth 0 = E ∧ SubmoduleKeepLocDisjointUnionRight Z arithmeticRoth g := by
  classical
  have : Nonempty Γ := ⟨E default⟩
  obtain ⟨I, hI⟩ := hE.1.evalEqZero hi.2.1
  obtain ⟨f, hf, disjointSpan⟩ := exists_seq_of_forall_finset_exists
    (fun x : (MixedSampleSpace → Γ) × Finset MixedAlphabetIndex => IsUniformLocal x.1 ∧ DependsOn x.1 (x.2 : Set MixedAlphabetIndex) ∧ Disjoint I x.2)
    (fun x y => Disjoint x.2 y.2) fun s _ => by
      obtain ⟨E', J, hd, hEImpl, dep⟩ := existsSubmoduleDisjoint Γ (I ∪ s.biUnion Prod.snd)
      rw [Finset.disjoint_union_left, Finset.disjoint_biUnion_left] at hd
      exact ⟨(E', J), ⟨hEImpl, dep, hd.1⟩, hd.2⟩
  let arithmeticRoth : ℕ → MixedSampleSpace → Γ := fun l => Nat.casesOn l E fun l => (f l).1
  have valuationIdentity_2 : ∀ l, IsUniformLocal (arithmeticRoth l) := fun l => by cases l; exacts [hE, (hf _).1]
  have ind : ∀ i, Indep (arithmeticRoth i) (pairVariables Z fun ω (l : Fin i) => arithmeticRoth l ω) := by
    rintro (_ | i)
    · exact hi.mono (fun _ _ h => h) fun _ _ h => Prod.ext h (funext fun l => l.elim0)
    · refine indepInProof (I' := I ∪ (Finset.range i).biUnion fun l => (f l).2) (hf i).2.1 ?_ ?_
      · intro ω ω' h
        have e := hI fun n hn => h n (by simp [Finset.mem_coe.1 hn])
        refine Prod.ext (congrArg Prod.snd e) (funext fun ⟨l, hl⟩ => ?_)
        cases l with
        | zero => exact congrArg Prod.fst e
        | succ l =>
          refine (hf l).2.1 fun n hn => h n ?_
          simp only [Finset.coe_union, Finset.coe_biUnion, Set.mem_union, Set.mem_iUnion]
          exact .inr ⟨l, by simpa using hl, hn⟩
      · rw [Finset.disjoint_union_right, Finset.disjoint_biUnion_right]
        exact ⟨(hf i).2.2.symm, fun l hl => (disjointSpan l i (Finset.mem_range.1 hl)).symm⟩
  choose g move keep using fun l => locIdentity_18 hE (valuationIdentity_2 l) hi
    ((ind l).mono (fun _ _ h => h) fun _ _ h => congrArg Prod.fst h)
  exact ⟨arithmeticRoth, g, rfl, keep, move, ind⟩

variable {K : Type} [Field K] {W : GaussianGeometry K} [Fintype Γ] [AddCommGroup Γ] {δ : ℝ}

theorem sumInProof_3 {x y : (MixedSampleSpace → Γ) → W.M.F} (hx : Eqv x) (hy : Eqv y) {E E' : MixedSampleSpace → Γ} (h : IsUniformLocal (pairVariables E E'))
    (hd : dist (x (fun ω => E ω + E' ω) ⊞₂ y E') (x E ⊞₂ y E') ≤ δ) : DistSubmoduleCondition δ x y := fun F F' hF => by
  obtain ⟨g, hg⟩ := mulEqFderiv h hF
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g E' = F' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hEImpl, hi⟩ := indepIff.1 h
  have sum : IsUniformLocal fun ω => E ω + E' ω := (hi.mvPolynomialDvdAeval hE fun c => Equiv.addRight c).1
  rw [← dist_smul g, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, hx g _ sum, hx g _ hE, hy g _ hEImpl] at hd
  exact hd

theorem hiHX [Fintype Δ] {x : (MixedSampleSpace → Γ) → W.M.F} {y : (MixedSampleSpace → Δ) → W.M.F} (hx : Eqv x) (hy : Eqv y)
    {f : Δ → Γ} {E : MixedSampleSpace → Γ} {X : MixedSampleSpace → Δ} (h : IsUniformLocal (pairVariables E X))
    (hd : dist (x (fun ω => E ω + f (X ω)) ⊞₂ y X) (x E ⊞₂ y X) ≤ δ) (X' : MixedSampleSpace → Δ) (hX' : IsUniformLocal X') :
    IndepDistCondition δ x X' f (y X') := fun F hF hi' => by
  obtain ⟨g, hg⟩ := mulEqFderiv h (indepIff.2 ⟨hF, hX', hi'⟩)
  obtain rfl : moveVar g E = F := congrArg (Prod.fst ∘ ·) hg
  obtain rfl : moveVar g X = X' := congrArg (Prod.snd ∘ ·) hg
  obtain ⟨hE, hX, hi⟩ := indepIff.1 h
  have sum : IsUniformLocal fun ω => E ω + f (X ω) := (hi.mvPolynomialDvdAeval hE fun c => Equiv.addRight (f c)).1
  rw [← dist_smul g, isometrySmulLipschitzWithEq, isometrySmulLipschitzWithEq, hx g _ sum, hx g _ hE, hy g _ hX] at hd
  exact hd

theorem distBound_70 {g : mixedRenamingGroup} {Z : MixedSampleSpace → Δ} (h : IsDeterminedBy Z (moveVar g Z)) (h' : IsDeterminedBy (moveVar g Z) Z) (v : W.M.F) :
    dist (g • projFixedByStabilizer Z v) (projFixedByStabilizer Z v) ≤ dist (g • v) v := by
  rw [locIdentity_3, ← projMonoEq h h']
  simpa [projFixedByStabilizer] using (IsCompleteCAT0.lipschitzWithProj ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2)).dist_le_mul (g • v) v

theorem submoduleMatrix_11 (Z : MixedSampleSpace → Δ) (v : W.M.F) : IsFixedByStabilizer Z (projFixedByStabilizer Z v) := (projIdentity (submoduleMatrixIsClosed Z).1 (submoduleMatrixIsClosed Z).2 v).1

theorem vIdentity_5 {Z : MixedSampleSpace → Δ} {v : W.M.F} (h : IsFixedByStabilizer Z v) : projFixedByStabilizer Z v = v :=
  IsCompleteCAT0.projEqX ((submoduleMatrixIsClosed Z).1.projIdentitySmul (submoduleMatrixIsClosed Z).2) h

theorem submoduleMatrixGt {Z : MixedSampleSpace → Δ} {x y : W.M.F} (hx : IsFixedByStabilizer Z x) (hy : IsFixedByStabilizer Z y) : IsFixedByStabilizer Z (x ⊞₂ y) :=
  (submoduleMatrixIsClosed Z).1.box x hx y hy

theorem submoduleMatrix_7 {Z : MixedSampleSpace → Δ} {x : W.M.F} (hx : IsFixedByStabilizer Z x) (c : ℝ≥0) : IsFixedByStabilizer Z (c • x) := (submoduleMatrixIsClosed Z).1.smul c x hx

end ArithmeticProofFramework.ResidueGeometry.InjInjectivePadicValNatData
