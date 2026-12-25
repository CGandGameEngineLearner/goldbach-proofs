module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.RenamingGroup
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
open ElimCondition
set_option linter.unusedSectionVars false
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N} {Y Y' Z : SamplePartition N}

def normLeBoundedContinuousFunction (I : Finset N) (a b : SampleSpace N) : SampleSpace N := fun n => if n ∈ I then b n else a n

theorem valuationBound_49 (a b : SampleSpace N) : coordinatePartition I (normLeBoundedContinuousFunction I a b) b := valuationBoundIff.2 fun _ hn => ite_eq_left hn
theorem iteEqRight (a b : SampleSpace N) : outsidePartition I a (normLeBoundedContinuousFunction I a b) := iffElimCondition.2 fun _ hn => (ite_eq_right hn).symm

theorem bIdentity_23 {a b : SampleSpace N} (h : outsidePartition I a b) : normLeBoundedContinuousFunction I a b = b := by
  funext n
  by_cases hn : n ∈ I
  exacts [ite_eq_left hn, (ite_eq_right hn).trans (iffElimCondition.1 h n hn)]

theorem iteTrueIteFalseEq (c : SampleSpace N) {a b : SampleSpace N} (h : coordinatePartition I a b) : normLeBoundedContinuousFunction I c a = normLeBoundedContinuousFunction I c b := by
  funext n
  by_cases hn : n ∈ I
  · simp only [normLeBoundedContinuousFunction, hn, ite_true, valuationBoundIff.1 h n hn]
  · simp only [normLeBoundedContinuousFunction, hn, ite_false]

theorem interIdentity_7 (c a : SampleSpace N) : normLeBoundedContinuousFunction I' c (normLeBoundedContinuousFunction I c a) = normLeBoundedContinuousFunction (I ∩ I') c a := by
  funext n
  by_cases hn : n ∈ I <;> by_cases hn' : n ∈ I' <;> simp [normLeBoundedContinuousFunction, hn, hn']

theorem valuationBoundBound_2 (hd : Disjoint I I') : outsidePartition I ≤ coordinatePartition I' :=
  fun _ _ e => valuationBoundIff.2 fun n hn => iffElimCondition.1 e n (Finset.disjoint_right.1 hd hn)

theorem valuationBoundEqBot : coordinatePartition I ⊓ outsidePartition I = ⊥ := by
  refine le_bot_iff.1 fun a b e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [valuationBoundIff.1 e.1 n hn, iffElimCondition.1 e.2 n hn]

theorem botIdentity_16 (h : Y ≤ coordinatePartition I) : Y ⊓ outsidePartition I = ⊥ :=
  le_bot_iff.1 ((inf_le_inf_right _ h).trans valuationBoundEqBot.le)

theorem subringInProof_65 (h : Y.IsSupportedOn I) (le : I ⊆ I') : Y.IsSupportedOn I' := (valuationBoundBound le).trans h

theorem subringInProof_130 (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I') : (Y ⊓ Y').IsSupportedOn (I ∪ I') :=
  le_inf (subringInProof_65 h Finset.subset_union_left) (subringInProof_65 h' Finset.subset_union_right)

theorem subringInProof_146 (h : Y.IsSupportedOn I) (h' : Y.IsSupportedOn I') : Y.IsSupportedOn (I ∩ I') := fun a b e =>
  Y.trans (h' (valuationBoundIff.2 fun n hn => by
    by_cases hI : n ∈ I
    · rw [normLeBoundedContinuousFunction, ite_eq_left hI, valuationBoundIff.1 e n (Finset.mem_inter.2 ⟨hI, hn⟩)]
    · rw [normLeBoundedContinuousFunction, ite_eq_right hI])) (h (valuationBound_49 a b))

theorem valuationBoundEqY (h : Y.IsSupportedOn I) : Y ⊓ outsidePartition I ⊔ coordinatePartition I = Y := by
  refine le_antisymm (sup_le inf_le_left h) fun a b e => ?_
  have h₁ : (Y ⊓ outsidePartition I) a (normLeBoundedContinuousFunction I a b) := ⟨Y.trans e (Y.symm (h (valuationBound_49 a b))), iteEqRight a b⟩
  exact (Y ⊓ outsidePartition I ⊔ coordinatePartition I).trans (le_sup_left (a := Y ⊓ outsidePartition I) h₁) (le_sup_right (b := coordinatePartition I) (valuationBound_49 a b))

theorem unionIdentity_8 (h : Y.IsSupportedOn I) (h' : Y'.IsSupportedOn I') (hd : Disjoint I I') :
    Y ⊓ outsidePartition I ⊔ Y' ⊓ outsidePartition I' = Y ⊓ Y' ⊓ outsidePartition (I ∪ I') := by
  refine le_antisymm (sup_le (le_inf (le_inf inf_le_left ?_) ?_) (le_inf (le_inf ?_ inf_le_left) ?_))
    fun a b e => ?_
  · exact inf_le_right.trans ((valuationBoundBound_2 hd).trans h')
  · exact inf_le_right.trans (hnLeInProof Finset.subset_union_left)
  · exact inf_le_right.trans ((valuationBoundBound_2 hd.symm).trans h)
  · exact inf_le_right.trans (hnLeInProof Finset.subset_union_right)
  have h₁ : (Y ⊓ outsidePartition I) a (normLeBoundedContinuousFunction I a b) := ⟨Y.trans e.1.1 (Y.symm (h (valuationBound_49 a b))), iteEqRight a b⟩
  have h₂ : (Y' ⊓ outsidePartition I') (normLeBoundedContinuousFunction I a b) b := by
    refine ⟨Y'.trans (Y'.symm (h' (valuationBoundBound_2 hd (iteEqRight a b)))) e.1.2, iffElimCondition.2 fun n hn => ?_⟩
    by_cases hI : n ∈ I
    · exact ite_eq_left hI
    · exact (ite_eq_right hI).trans (iffElimCondition.1 e.2 n (by simp [hI, hn]))
  exact Setoid.trans' _ (le_sup_left (b := Y' ⊓ outsidePartition I') h₁) (le_sup_right (a := Y ⊓ outsidePartition I) h₂)

def ElimActCondition (I : Finset N) (Z : SamplePartition N) : Prop := ∀ c a b, Z a b → Z (normLeBoundedContinuousFunction I c a) (normLeBoundedContinuousFunction I c b)

theorem valuationBound_45 (h : Y.IsSupportedOn I) : ElimActCondition I (Y ⊓ outsidePartition I) := fun c a b e =>
  ⟨Y.trans (h (valuationBound_49 c a)) (Y.trans e.1 (Y.symm (h (valuationBound_49 c b)))),
    (outsidePartition I).trans ((outsidePartition I).symm (iteEqRight c a)) (iteEqRight c b)⟩

theorem ElimActCondition.aevalIdentity_24 (h : ElimActCondition I Z) (h' : ElimActCondition I' Z) : ElimActCondition (I ∩ I') Z := fun c a b e => by
  simpa only [interIdentity_7] using h' c _ _ (h c a b e)

theorem ElimActCondition.zEqValuationBound (h : ElimActCondition I Z) (le : Z ≤ outsidePartition I) : Z = (Z ⊔ coordinatePartition I) ⊓ outsidePartition I := by
  refine le_antisymm (le_inf le_sup_left le) fun a b e => ?_
  have hle : Z ⊔ coordinatePartition I ≤ Setoid.comap (normLeBoundedContinuousFunction I a) Z :=
    sup_le (h a) fun u v huv => by
      change Z (normLeBoundedContinuousFunction I a u) (normLeBoundedContinuousFunction I a v)
      rw [iteTrueIteFalseEq a huv]
  have := hle e.1
  change Z (normLeBoundedContinuousFunction I a a) (normLeBoundedContinuousFunction I a b) at this
  rwa [bIdentity_23 ((outsidePartition I).refl' a), bIdentity_23 e.2] at this

theorem zLeInter (h : Z ≤ outsidePartition I) (h' : Z ≤ outsidePartition I') : Z ≤ outsidePartition (I ∩ I') := fun a b e =>
  iffElimCondition.2 fun n hn => by
    by_cases hI : n ∈ I
    exacts [iffElimCondition.1 (h' e) n fun hI' => hn (Finset.mem_inter.2 ⟨hI, hI'⟩), iffElimCondition.1 (h e) n hI]

theorem elimInrEqBot (g : Equiv.Perm (SampleSpace N)) : (⊥ : SamplePartition N).move g = ⊥ := (elimInr_8 g).map_bot
theorem elimInrEqTop (g : Equiv.Perm (SampleSpace N)) : (⊤ : SamplePartition N).move g = ⊤ := (elimInr_8 g).map_top

theorem moveIdentity_14 {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (hd : Disjoint I I') :
    (outsidePartition I').move g = outsidePartition I' := by
  have split : outsidePartition I' = coordinatePartition I ⊓ outsidePartition (I ∪ I') := by
    refine le_antisymm (le_inf (valuationBoundBound_2 hd.symm) (hnLeInProof Finset.subset_union_right)) fun a b e => ?_
    refine iffElimCondition.2 fun n hn => ?_
    by_cases hI : n ∈ I
    exacts [valuationBoundIff.1 e.1 n hI, iffElimCondition.1 e.2 n (by simp [hI, hn])]
  rw [split, SamplePartition.moveIdentity_7, hg.valuationBoundIdentity.1, (hg.mono Finset.subset_union_left).valuationBoundIdentity.2]

theorem renamingI {g r : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (h₁ : (coordinatePartition I).move r = coordinatePartition I')
    (h₂ : (outsidePartition I).move r = outsidePartition I') : Renaming (r * g * r⁻¹) I' := by
  rw [Renaming, ← h₁, ← h₂]
  refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
  · simpa [elimInrIff, Equiv.Perm.inv_def] using hg.1 (r.symm ω)
  · simpa [elimInrIff, Equiv.Perm.inv_def] using hg.2 _ _ (elimInrIff.1 e)

end ArithmeticProofFramework.DisjointUnusedSectionVarsTheory
