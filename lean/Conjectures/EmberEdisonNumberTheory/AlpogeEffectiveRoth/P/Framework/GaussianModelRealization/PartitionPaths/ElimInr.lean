module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.BinaryGaussianModel

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework
namespace ElimCondition
variable {N : Type} [CoordinateAlphabet N] [DecidableEq N] {I I' : Finset N}

omit [DecidableEq N] in
theorem valuationBoundIff {ω ω' : SampleSpace N} : coordinatePartition I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem iffElimCondition {ω ω' : SampleSpace N} : outsidePartition I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n n.2⟩

omit [DecidableEq N] in
theorem valuationBoundBound (h : I ⊆ I') : coordinatePartition I' ≤ coordinatePartition I :=
  fun _ _ e => valuationBoundIff.2 fun n hn => valuationBoundIff.1 e n (h hn)

omit [DecidableEq N] in
theorem hnLeInProof (h : I ⊆ I') : outsidePartition I ≤ outsidePartition I' :=
  fun _ _ e => iffElimCondition.2 fun n hn => iffElimCondition.1 e n fun hn' => hn (h hn')

theorem memSdiffLe : outsidePartition I ≤ coordinatePartition (I' \ I) :=
  fun _ _ e => valuationBoundIff.2 fun n hn => iffElimCondition.1 e n (Finset.mem_sdiff.1 hn).2

theorem hnMemSdiffLe : coordinatePartition (I' \ I) ⊓ outsidePartition I' ≤ outsidePartition I := by
  intro ω ω' e
  refine iffElimCondition.2 fun n hn => ?_
  by_cases hn' : n ∈ I'
  · exact valuationBoundIff.1 e.1 n (Finset.mem_sdiff.2 ⟨hn', hn⟩)
  · exact iffElimCondition.1 e.2 n hn'

theorem monoFinite {x : PartitionPath N} (hx : x.IsFiltrationOn I) (h : I ⊆ I') : x.IsFiltrationOn I' where
  mono := hx.mono
  finite := hx.finite
  left := hx.left
  low := hx.low
  high := hx.high
  pos t ht := (valuationBoundBound h).trans (hx.pos t ht)
  neg t ht := by
    have hoff : x t ≤ outsidePartition I := (hx.neg t ht).le.trans inf_le_right
    refine le_antisymm (le_inf le_sup_left (hoff.trans (hnLeInProof h))) ?_
    have h₁ : x.restrict I' t ≤ x.restrict I t := sup_le_sup_left (valuationBoundBound h) _
    have h₂ : x.restrict I' t ≤ coordinatePartition (I' \ I) :=
      sup_le (hoff.trans memSdiffLe) (valuationBoundBound Finset.sdiff_subset)
    refine le_trans ?_ (hx.neg t ht).ge
    exact le_inf (inf_le_left.trans h₁) ((inf_le_inf_right _ h₂).trans hnMemSdiffLe)

omit [DecidableEq N] in
theorem renamingInProof {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (h : I ⊆ I') : Renaming g I' := by
  refine ⟨fun ω => hnLeInProof h (hg.1 ω), fun ω ω' e => valuationBoundIff.2 fun n hn => ?_⟩
  by_cases hn' : n ∈ I
  · exact valuationBoundIff.1 (hg.2 ω ω' (valuationBoundBound h e)) n hn'
  · rw [iffElimCondition.1 (hg.1 ω) n hn', iffElimCondition.1 (hg.1 ω') n hn', valuationBoundIff.1 e n hn]

omit [DecidableEq N] in
theorem elimInrIff {g : Equiv.Perm (SampleSpace N)} {Y : SamplePartition N} {a b : SampleSpace N} :
    SamplePartition.move g Y a b ↔ Y (g.symm a) (g.symm b) := Iff.rfl

omit [DecidableEq N] in
theorem elimInrEqY (g : Equiv.Perm (SampleSpace N)) (Y : SamplePartition N) : SamplePartition.move g.symm (SamplePartition.move g Y) = Y := by
  ext a b
  rw [elimInrIff, elimInrIff, Equiv.symm_symm, g.symm_apply_apply, g.symm_apply_apply]

omit [DecidableEq N] in
theorem monotoneElimInr (g : Equiv.Perm (SampleSpace N)) : Monotone (SamplePartition.move g) := fun _ _ h _ _ e => h e

def elimInr_8 (g : Equiv.Perm (SampleSpace N)) : SamplePartition N ≃o SamplePartition N :=
  Equiv.toOrderIso ⟨SamplePartition.move g, SamplePartition.move g.symm, elimInrEqY g, elimInrEqY g.symm⟩
    (monotoneElimInr g) (monotoneElimInr g.symm)

omit [DecidableEq N] in
theorem elimInrIdentity_3 {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I) (hg' : Renaming g.symm I) :
    elimInr_8 g (coordinatePartition I) = coordinatePartition I := by
  ext a b
  exact ⟨fun e => by simpa using hg.2 _ _ e, fun e => hg'.2 a b e⟩

omit [DecidableEq N] in
theorem elimInrIdentity_4 {g : Equiv.Perm (SampleSpace N)} (hg' : Renaming g.symm I) : elimInr_8 g (outsidePartition I) = outsidePartition I := by
  ext a b
  exact ⟨fun e => (outsidePartition I).trans ((outsidePartition I).symm (hg'.1 a)) ((outsidePartition I).trans e (hg'.1 b)),
    fun e => (outsidePartition I).trans (hg'.1 a) ((outsidePartition I).trans e ((outsidePartition I).symm (hg'.1 b)))⟩

omit [DecidableEq N] in
theorem moveInProof_3 {x : PartitionPath N} (hx : x.IsFiltrationOn I) {g : Equiv.Perm (SampleSpace N)} (hg : Renaming g I)
    (hg' : Renaming g.symm I) : (x.move g).IsFiltrationOn I where
  mono := (elimInr_8 g).monotone.comp hx.mono
  finite := by
    have := hx.finite.image (elimInr_8 g)
    rwa [← Set.range_comp] at this
  left t := by
    obtain ⟨ε, hε, h⟩ := hx.left t
    exact ⟨ε, hε, fun s hs => congrArg (SamplePartition.move g) (h s hs)⟩
  low := hx.low.imp fun _ h => (congrArg (elimInr_8 g) h).trans (elimInr_8 g).map_bot
  high := hx.high.imp fun _ h => (congrArg (elimInr_8 g) h).trans (elimInr_8 g).map_top
  pos t ht := (elimInrIdentity_3 hg hg').ge.trans ((elimInr_8 g).monotone (hx.pos t ht))
  neg t ht := by
    have := congrArg (elimInr_8 g) (hx.neg t ht)
    rwa [PartitionPath.restrict, map_inf, map_sup, elimInrIdentity_3 hg hg', elimInrIdentity_4 hg'] at this

theorem moveInProof_5 {x : PartitionPath N} (hx : x.IsFinitelySupportedFiltration) {g : Equiv.Perm (SampleSpace N)} (hg : IsRenaming g)
    (hg' : IsRenaming g.symm) : (x.move g).IsFinitelySupportedFiltration := by
  obtain ⟨I, hx⟩ := hx
  obtain ⟨J, hg⟩ := hg
  obtain ⟨J', hg'⟩ := hg'
  refine ⟨I ∪ J ∪ J', moveInProof_3 (monoFinite hx ?_) (renamingInProof hg ?_) (renamingInProof hg' ?_)⟩ <;>
    intro n hn <;> simp [hn]

omit [DecidableEq N] in
theorem emptyEqTop : coordinatePartition (∅ : Finset N) = ⊤ := top_le_iff.1 fun _ _ _ => valuationBoundIff.2 (by simp)

omit [DecidableEq N] in
theorem emptyEqBot_2 : outsidePartition (∅ : Finset N) = ⊥ := le_bot_iff.1 fun _ _ e => funext fun n => iffElimCondition.1 e n (by simp)

omit [DecidableEq N] in
theorem aevalIffEqBot (t : ℝ) : (PartitionPath.zero : PartitionPath N) t = if t ≤ 0 then ⊥ else ⊤ := by
  simp [PartitionPath.zero, PartitionPath.F]

omit [DecidableEq N] in
theorem aevalIff_6 : (PartitionPath.zero : PartitionPath N).IsFiltrationOn ∅ where
  mono s t h := by
    rw [aevalIffEqBot, aevalIffEqBot]
    split_ifs with hs ht ht
    exacts [le_rfl, bot_le, absurd (h.trans ht) hs, le_rfl]
  finite := (Set.toFinite {⊥, ⊤}).subset (by rintro _ ⟨t, rfl⟩; rw [aevalIffEqBot]; split_ifs <;> simp)
  left t := by
    rcases le_or_gt t 0 with ht | ht
    · exact ⟨1, one_pos, fun s hs => by rw [aevalIffEqBot, aevalIffEqBot, ite_eq_left ht, ite_eq_left (hs.2.trans ht)]⟩
    · exact ⟨t, ht, fun s hs => by
        rw [aevalIffEqBot, aevalIffEqBot, ite_eq_right ht.not_ge, ite_eq_right (by simpa using hs.1)]⟩
  low := ⟨0, by simp [aevalIffEqBot]⟩
  high := ⟨1, by simp [aevalIffEqBot]⟩
  pos t ht := by rw [SamplePartition.IsSupportedOn, aevalIffEqBot, ite_eq_right ht.not_ge]; exact le_top
  neg t ht := by rw [emptyEqBot_2, aevalIffEqBot, ite_eq_left ht, inf_bot_eq]

end ElimCondition
end ArithmeticProofFramework
