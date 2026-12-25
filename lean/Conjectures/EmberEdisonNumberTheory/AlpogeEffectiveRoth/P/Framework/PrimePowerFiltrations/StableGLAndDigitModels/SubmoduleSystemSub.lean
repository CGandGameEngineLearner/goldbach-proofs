module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.PrimeDigitModel
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.GenEqUniv
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PrimePowerFiltrations.StableGLAndDigitModels.BoxInner

@[expose] public section

open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
open RadialMetricAction

section Graph
variable {K : Type} [Field K] {M N : FiniteMassSubmoduleSystem.{0} K}
def submoduleSystemSub_17 {ρ κ : Type} [Fintype ρ] (v : Matrix ρ κ K) (y : κ → M.F) (a : κ → ℝ) : ℝ :=
  FiniteMassSubmoduleSystem.rank (M := M) (⨆ i, SubmoduleSystem.Sub.columnImage (fun r => v r i) ((y i).step (a i)))

theorem existsSub_2 (R : Set (M.F × N.F)) (h0 : (0, 0) ∈ R)
    (h : ∀ {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → M.F × N.F) (a : κ → ℝ), (∀ i, z i ∈ R) →
      submoduleSystemSub_17 v (fun i => (z i).1) a = submoduleSystemSub_17 v (fun i => (z i).2) a) :
    ∃ (M₀ : FiniteMassSubmoduleSystem.{0} K) (φ : M₀.toSubmoduleSystem.Hom M.toSubmoduleSystem) (ψ : M₀.toSubmoduleSystem.Hom N.toSubmoduleSystem)
      (hφ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := M) (φ.app Unit S) = FiniteMassSubmoduleSystem.rank S)
      (hψ : ∀ S : M₀.Sub Unit, FiniteMassSubmoduleSystem.rank (M := N) (ψ.app Unit S) = FiniteMassSubmoduleSystem.rank S),
      ∀ z ∈ R, ∃ x, FiniteMassSubmoduleSystem.mapFiltration φ hφ x = z.1 ∧ FiniteMassSubmoduleSystem.mapFiltration ψ hψ x = z.2 := by
  let tag : Option (R × ℝ) → R × ℝ := fun j => j.getD (⟨_, h0⟩, 0)
  let 𝒰 : Set (M.Sub Unit) := Set.range fun j : R × ℝ => j.1.1.1.step j.2
  have mem : ∀ j : R × ℝ, j.1.1.1.step j.2 ∈ Set.range ((M.genInProof_3 𝒰).app Unit) := fun j =>
    (M.rangeIff_4 𝒰).2 (M.aMembership_11 𝒰 (.gen ⟨j, rfl⟩))
  have inj := FiniteMassSubmoduleSystem.appInjective (ι := Unit) _ (M.genApp 𝒰)
  choose U hU using id mem
  obtain ⟨ψ, hSubmoduleIdentity_17, hψ⟩ := FiniteMassSubmoduleSystem.toRingHomEqAlgebraMap (M.gen 𝒰) N (U ∘ tag) (fun j => (tag j).1.1.2.step (tag j).2)
    (inj ((hU _).trans (L2Filtration.constEqTop_2 le_rfl))) (L2Filtration.constEqTop_2 le_rfl)
    (fun ι _ => FiniteMassSubmoduleSystem.genEqUniv (by rintro _ ⟨j, rfl⟩; exact ⟨_, ⟨some j, rfl⟩, hU j⟩)) fun a t => by
      rw [← M.genApp 𝒰, FiniteMassSubmoduleSystem.appIdentity_14]
      simp only [SubmoduleSystem.Hom.appIdentity_6, Function.comp_apply, hU]
      exact h t (fun i => (tag (a i)).1.1) (fun i => (tag (a i)).2) fun i => (tag (a i)).1.2
  refine ⟨_, M.genInProof_3 𝒰, ψ, M.genApp 𝒰, hψ Unit, fun z hz => ?_⟩
  obtain ⟨x, hx⟩ := FiniteMassSubmoduleSystem.coneEqY _ (M.genApp 𝒰) (y := z.1) fun a => mem (⟨z, hz⟩, a)
  refine ⟨x, hx, L2Filtration.ext (funext fun a => ?_)⟩
  have : x.step a = U (⟨z, hz⟩, a) := inj ((congrArg (·.step a) hx).trans (hU (⟨z, hz⟩, a)).symm)
  rw [FiniteMassSubmoduleSystem.coneEqApp, this]
  exact hSubmoduleIdentity_17 (some (⟨z, hz⟩, a))
end Graph

theorem rangeGt_3 {p : ℕ} [Fact p.Prime] {M₀ M N : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} (φ : M₀.toSubmoduleSystem.Hom M.toSubmoduleSystem)
    (ψ : M₀.toSubmoduleSystem.Hom N.toSubmoduleSystem) (hφ) (hψ) : SmulBoxClosedConeData (Set.range fun x => (FiniteMassSubmoduleSystem.mapFiltration φ hφ x, FiniteMassSubmoduleSystem.mapFiltration ψ hψ x)) where
  zero := ⟨0, Prod.ext (coneEqZero φ hφ) (coneEqZero ψ hψ)⟩
  smul c _ _ := by
    rintro ⟨x, ⟨⟩⟩
    exact ⟨c • x, Prod.ext (coneIdentity_2 φ hφ c x) (coneIdentity_2 ψ hψ c x)⟩
  box _ _ _ _ := by
    rintro ⟨x, ⟨⟩⟩ ⟨y, ⟨⟩⟩
    exact ⟨x ⊞₂ y, Prod.ext (coneIdentity φ hφ x y) (coneIdentity ψ hψ x y)⟩
  closed := (Isometry.of_dist_eq fun x y => by
    rw [Prod.dist_eq, (isometryCone_2 φ hφ).dist_eq, (isometryCone_2 ψ hψ).dist_eq, max_self]).isClosedEmbedding.2
  fib C z z' s h := by
    choose! x hx using h
    have node : ∀ v ∈ C.map (onePointEmbedding p), Function.invFun (onePointEmbedding (K := PrimeFieldClosure p) p) v ∈ C := fun v hvImpl => by
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.1 hvImpl
      rwa [Function.leftInverse_invFun (onePointEmbedding p).injective]
    refine ⟨fibZMod p C x s, Prod.ext ?_ ?_⟩
    · exact (appRangeCondition p _ _ _ φ hφ).symm.trans (rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => congrArg Prod.fst (hx _ (node v hvImpl)))
    · exact (appRangeCondition p _ _ _ ψ hψ).symm.trans (rangeConditionOnePointEq p _ _ _ _ fun v hvImpl => congrArg Prod.snd (hx _ (node v hvImpl)))

section Power
variable {K : Type} [Field K] {W : GaussianGeometry K}
theorem spanIdentity_86 {J : Type} (s : Finset J) (x : J → PartitionPath MixedAlphabetIndex) (A : J → Finset MixedAlphabetIndex) (h : ∀ j, (x j).IsFiltrationOn (A j))
    (hd : Pairwise fun i j => Disjoint (A i) (A j)) : W.F (PartitionPath.mprInProof s x) = boxSum s fun j => W.F (x j) := by
  classical
  have list : ∀ l : List J, l.Nodup →
      W.F (PartitionPath.mprInProof l.toFinset x) = (l.map fun j => W.F (x j)).foldr (· ⊞₂ ·) 0 := fun l hl => by
    induction l with
    | nil => rw [List.toFinset_nil, PartitionPath.emptyEqAevalIff, W.valueEqZero_25]; rfl
    | cons j l ih =>
      obtain ⟨hj, hl⟩ := List.nodup_cons.1 hl
      rw [List.toFinset_cons, PartitionPath.insertIdentity, List.map_cons, List.foldr_cons, ← ih hl]
      refine W.add _ _ _ _ (h j) (PartitionPath.biUnionInProof _ x A (fun i _ => h i) fun _ _ _ _ ne => hd ne) ?_
      exact (Finset.disjoint_biUnion_right ..).2 fun i hi => hd fun e => hj (e ▸ List.mem_toFinset.1 hi)
  simpa only [Finset.toList_toFinset, boxSum] using list _ s.nodup_toList

theorem finsuppIdentity_7 {J : Type} [Fintype J] [DecidableEq J] (j : J) {x : J → PartitionPath MixedAlphabetIndex}
    (h : ∀ i ≠ j, x i = PartitionPath.zero) : PartitionPath.mprInProof Finset.univ x = x j := by
  have zero : ∀ s : Finset J, j ∉ s → PartitionPath.mprInProof s x = PartitionPath.zero := fun s hs => by
    induction s using Finset.induction_on with
    | empty => exact PartitionPath.emptyEqAevalIff x
    | insert i s _ ih =>
      rw [PartitionPath.insertIdentity, ih fun h' => hs (Finset.mem_insert_of_mem h'), PartitionPath.aevalIffEqX]
      exact h i fun e => hs (e ▸ Finset.mem_insert_self i s)
  rw [← Finset.insert_erase (Finset.mem_univ j), PartitionPath.insertIdentity, zero _ (Finset.notMem_erase _ _), PartitionPath.aevalIffEqX]

theorem updateEqNNReal {m : ℕ} (c : BlockCopies m) (j : Fin m) {x : PartitionPath MixedAlphabetIndex} (hx : x.IsFiltrationOn (c.I j)) :
    W.F (c.pow (Function.update (fun _ => .zero) j x)) =
      (NNReal.sqrt (c.q j))⁻¹ • boxSum Finset.univ fun k => c.g j k • W.F x := by
  have pos : ∀ i, 0 < 1 / √(c.q i) := fun i => by have := c.pos i; positivity
  have on : ∀ k, (x.move (c.g j k).1).IsFiltrationOn (c.I' j k) := fun k => hx.move (c.move_coordinatePartition j k) (c.move_outsidePartition j k)
  have disjointSpan : Pairwise fun k k' => Disjoint (c.I' j k) (c.I' j k') := fun k k' ne =>
    c.pairwise_disjoint_copies (i := ⟨j, k⟩) (j := ⟨j, k'⟩) (by simpa using ne)
  have scale : 1 / √(c.q j) = ((NNReal.sqrt (c.q j))⁻¹ : ℝ≥0) := by simp
  rw [BlockCopies.pow, PartitionPath.ofFnEqUniv, finsuppIdentity_7 j fun i hi => ?_, Function.update_self, PartitionPath.ofFnEqUniv, scale,
    W.scale _ _ (by simpa using (c.pos j).ne') ⟨_, PartitionPath.biUnionInProof _ _ _ (fun k _ => on k) fun _ _ _ _ ne => disjointSpan ne⟩,
    spanIdentity_86 _ _ _ on disjointSpan]
  · exact congrArg _ (spanIdentity fun k _ => (moveIdentity_2 _ ⟨_, hx⟩).symm)
  · simp only [Function.update_of_ne hi, PartitionPath.aevalIffIdentity_2]
    rw [PartitionPath.ofFnEqUniv, finsuppIdentity_7 ⟨0, c.pos i⟩ fun _ _ => rfl, PartitionPath.aevalIffIdentity_6 (pos i)]

theorem equivFinCardGt {σ : Type} [Fintype σ] {I : σ → Finset MixedAlphabetIndex} (disjointSpan : Pairwise fun α β => Disjoint (I α) (I β))
    {q : σ → ℕ} (pos : ∀ α, 0 < q α) {g : ∀ α, Fin (q α) → mixedRenamingGroup} {I' : ∀ α, Fin (q α) → Finset MixedAlphabetIndex}
    (atTopAlgebraMap : ∀ α k, (coordinatePartition (I α)).move (g α k).1 = coordinatePartition (I' α k) ∧ (outsidePartition (I α)).move (g α k).1 = outsidePartition (I' α k))
    (hPairwiseGtDisjoint : Pairwise fun a b : Σ α, Fin (q α) => Disjoint (I' a.1 a.2) (I' b.1 b.2))
    {ρ κ : Type} [Fintype ρ] [Fintype κ] (v : Matrix ρ κ K) (z : κ → W.M.F × W.M.F) (a : κ → ℝ)
    (hz : ∀ i, z i = (0, 0) ∨ ∃ α x, PartitionPath.IsFiltrationOn x (I α) ∧
      z i = (W.F x, (NNReal.sqrt (q α))⁻¹ • boxSum Finset.univ fun k => g α k • W.F x)) :
    submoduleSystemSub_17 v (fun i => (z i).1) a = submoduleSystemSub_17 v (fun i => (z i).2) a := by
  let e := (Fintype.equivFin σ).symm
  let c : BlockCopies (Fintype.card σ) := ⟨fun j => I (e j), fun _ _ ne => disjointSpan (e.injective.ne ne), fun j => q (e j),
    fun j => pos _, fun j => g (e j), fun j => I' (e j), fun j k => (atTopAlgebraMap _ k).1, fun j k => (atTopAlgebraMap _ k).2,
    fun _ _ ne => hPairwiseGtDisjoint (((Equiv.sigmaCongrLeft (β := fun α => Fin (q α)) e).injective.ne ne))⟩
  have filterLocal : ∀ i, ∃ x : Fin (Fintype.card σ) → PartitionPath MixedAlphabetIndex, (∀ j, (x j).IsFiltrationOn (c.I j)) ∧
      (z i).1 = W.F (PartitionPath.listSum (List.ofFn x)) ∧ (z i).2 = W.F (c.pow x) := fun i => by
    rcases hz i with h | ⟨α, x, hx, h⟩ <;> rw [h]
    · exact ⟨fun _ => .zero, fun _ => PartitionPath.aevalIff_6, by rw [c.aevalIffIdentity_4.2, W.valueEqZero_25], by rw [c.aevalIffIdentity_4.1, W.valueEqZero_25]⟩
    obtain ⟨j, rfl⟩ := e.surjective α
    refine ⟨Function.update (fun _ => .zero) j x, fun j' => ?_, ?_, (updateEqNNReal c j hx).symm⟩
    · rcases eq_or_ne j' j with rfl | ne
      · rwa [Function.update_self]
      · rw [Function.update_of_ne ne]; exact PartitionPath.aevalIff_6
    · rw [PartitionPath.ofFnEqUniv, finsuppIdentity_7 j fun _ ne => Function.update_of_ne ne _ _, Function.update_self]
  choose x on h₁ h₂ using filterLocal
  simp only [submoduleSystemSub_17, h₁, h₂]
  exact (W.power c v x a on).symm
end Power

end ArithmeticProofFramework.ResidueGeometry.DisjointLeftFactTheory
