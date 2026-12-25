module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.AevalIff
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.ElimInr

@[expose] public section

noncomputable section
namespace ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex}

theorem renamingInProof_2 {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) : Renaming g.symm I := by
  have h1 : ∀ ω, outsidePartition I (g.symm ω) ω := fun ω => (outsidePartition I).symm (by simpa using hg.1 (g.symm ω))
  refine ⟨h1, fun ω ω' e => ?_⟩
  let η : SampleSpace BinaryIndex := fun n => if n ∈ I then g.symm ω' n else g.symm ω n
  have hη : coordinatePartition I η (g.symm ω') := ElimCondition.valuationBoundIff.2 fun n hn => ite_eq_left hn
  have hg' : g η = ω := funext fun n => by
    by_cases hn : n ∈ I
    · rw [ElimCondition.valuationBoundIff.1 (hg.2 _ _ hη) n hn, g.apply_symm_apply]
      exact (ElimCondition.valuationBoundIff.1 e n hn).symm
    · rw [ElimCondition.iffElimCondition.1 (hg.1 η) n hn, ← ElimCondition.iffElimCondition.1 (h1 ω) n hn]
      exact ite_eq_right hn
  rwa [← hg', g.symm_apply_apply]

theorem valuationBoundEqBot (I : Finset BinaryIndex) : coordinatePartition I ⊓ outsidePartition I = ⊥ := by
  refine le_bot_iff.1 fun ω ω' e => funext fun n => ?_
  by_cases hn : n ∈ I
  exacts [ElimCondition.valuationBoundIff.1 e.1 n hn, ElimCondition.iffElimCondition.1 e.2 n hn]

theorem monoFinite_4 (mono : Monotone x) (finite : (Set.range x).Finite)
    (left : ∀ t, 0 < t → ∃ ε > 0, ∀ s ∈ Set.Ioc (t - ε) t, x s = x t) (high : ∃ t, x t = ⊤)
    (pos : ∀ t, 0 < t → SamplePartition.IsSupportedOn (x t) I) (neg : ∀ t ≤ 0, x t = ⊥) : TagCondition I x := by
  have on : x.IsFiltrationOn I :=
    { mono, finite, high, pos
      left := fun t => by
        rcases le_or_gt t 0 with ht | ht
        · exact ⟨1, one_pos, fun s hs => by rw [neg s (hs.2.trans ht), neg t ht]⟩
        · exact left t ht
      low := ⟨0, neg 0 le_rfl⟩
      neg := fun t ht => by rw [PartitionPath.restrict, neg t ht, bot_sup_eq, valuationBoundEqBot] }
  exact ⟨⟨⟨I, on⟩, neg⟩, on⟩

theorem elimConditionMonoFinite_2 (h : TagCondition I x) (hI : I ⊆ I') : TagCondition I' x := ⟨h.1, ElimCondition.monoFinite h.2 hI⟩

theorem aevalIff_10 (I : Finset BinaryIndex) : TagCondition I PartitionPath.zero :=
  elimConditionMonoFinite_2 ⟨⟨⟨∅, ElimCondition.aevalIff_6⟩, fun t ht => by rw [ElimCondition.aevalIffEqBot, ite_eq_left ht]⟩, ElimCondition.aevalIff_6⟩
    (Finset.empty_subset I)

theorem evalIff_39 (h : TagCondition I x) {y : ℝ} (hy : 0 < y) : TagCondition I (x.dilate y) := by
  refine monoFinite_4 (fun s t hst => h.2.mono (div_le_div_of_nonneg_right hst hy.le))
    (h.2.finite.subset (by rintro _ ⟨t, rfl⟩; exact ⟨_, rfl⟩)) (fun t _ => ?_) ?_
    (fun t ht => h.2.pos _ (div_pos ht hy)) fun t ht => h.1.2 _ (div_nonpos_of_nonpos_of_nonneg ht hy.le)
  · obtain ⟨ε, hε, eq⟩ := h.2.left (t / y)
    refine ⟨ε * y, mul_pos hε hy, fun s hs => eq _ ⟨?_, div_le_div_of_nonneg_right hs.2 hy.le⟩⟩
    rw [lt_div_iff₀ hy, sub_mul, div_mul_cancel₀ t hy.ne']
    exact hs.1
  · obtain ⟨t, ht⟩ := h.2.high
    exact ⟨t * y, by rw [PartitionPath.dilate, mul_div_cancel_right₀ t hy.ne', ht]⟩

theorem aevalIffIdentity_3 (x : PartitionPath BinaryIndex) : aevalIffEvalIff x 0 = PartitionPath.zero := ite_eq_left le_rfl

theorem unfoldExacts_2 (h : TagCondition I x) (y : ℝ) : TagCondition I (aevalIffEvalIff x y) := by
  unfold aevalIffEvalIff
  split_ifs with hy
  exacts [aevalIff_10 I, evalIff_39 h (not_le.1 hy)]

theorem unfoldExacts (h : x.IsNonnegativeFiltration) (y : ℝ) : (aevalIffEvalIff x y).IsNonnegativeFiltration :=
  let ⟨_, on⟩ := h.1
  (unfoldExacts_2 ⟨h, on⟩ y).1

private theorem negPos (h : TagCondition I x) (h' : TagCondition I x') : TagCondition I (x.add x') := by
  have neg : ∀ t ≤ 0, x.add x' t = ⊥ := fun t ht => by simp [PartitionPath.add, ht, h.1.2 t ht, h'.1.2 t ht]
  have pos : ∀ t, 0 < t → x.add x' t = x t ⊓ x' t := fun t ht => ite_eq_right ht.not_ge
  refine monoFinite_4 (fun s t hst => ?_) (((h.2.finite.image2 (· ⊓ ·) h'.2.finite).insert ⊥).subset ?_) (fun t ht => ?_)
    ?_ (fun t ht => (le_inf (h.2.pos t ht) (h'.2.pos t ht)).trans (pos t ht).ge) neg
  · rcases le_or_gt s 0 with hs | hs
    · rw [neg s hs]
      exact bot_le
    · rw [pos s hs, pos t (hs.trans_le hst)]
      exact inf_le_inf (h.2.mono hst) (h'.2.mono hst)
  · rintro _ ⟨t, rfl⟩
    rcases le_or_gt t 0 with ht | ht
    · exact .inl (neg t ht)
    · exact .inr ⟨_, ⟨t, rfl⟩, _, ⟨t, rfl⟩, (pos t ht).symm⟩
  · obtain ⟨a, ha, eq⟩ := h.2.left t
    obtain ⟨b, hb, eq'⟩ := h'.2.left t
    refine ⟨min t (min a b), by positivity, fun s hs => ?_⟩
    have isOpenMemTarget := hs.1
    simp only [sub_lt_comm, lt_min_iff] at isOpenMemTarget
    rw [pos s (by linarith [isOpenMemTarget.1]), pos t ht, eq s ⟨by linarith [isOpenMemTarget.2.1], hs.2⟩,
      eq' s ⟨by linarith [isOpenMemTarget.2.2], hs.2⟩]
  · obtain ⟨a, ha⟩ := h.2.high
    obtain ⟨b, hb⟩ := h'.2.high
    refine ⟨max 1 (max a b), ?_⟩
    rw [pos _ (one_pos.trans_le (le_max_left ..)), inf_eq_top_iff]
    exact ⟨top_le_iff.1 (ha ▸ h.2.mono ((le_max_left a b).trans (le_max_right ..))),
      top_le_iff.1 (hb ▸ h'.2.mono ((le_max_right a b).trans (le_max_right ..)))⟩

theorem negPosSubsetUnionLeft (h : TagCondition I x) (h' : TagCondition I' x') : TagCondition (I ∪ I') (x.add x') :=
  negPos (elimConditionMonoFinite_2 h Finset.subset_union_left) (elimConditionMonoFinite_2 h' Finset.subset_union_right)

theorem moveInProof_2 (h : TagCondition I x) {g : Equiv.Perm (SampleSpace BinaryIndex)} (hg : Renaming g I) : TagCondition I (x.move g) := by
  have on := ElimCondition.moveInProof_3 h.2 hg (renamingInProof_2 hg)
  refine ⟨⟨⟨I, on⟩, fun t ht => ?_⟩, on⟩
  rw [PartitionPath.move, h.1.2 t ht]
  exact (ElimCondition.elimInr_8 g).map_bot

theorem aevalIffIdentity_7 (x : PartitionPath BinaryIndex) : x.add PartitionPath.zero = x ∧ PartitionPath.zero.add x = x := by
  constructor <;> funext t <;> rw [PartitionPath.add, ElimCondition.aevalIffEqBot] <;> split_ifs <;> simp

theorem aevalIffIdentity_2 (g : Equiv.Perm (SampleSpace BinaryIndex)) : (PartitionPath.zero : PartitionPath BinaryIndex).move g = PartitionPath.zero := by
  funext t
  rw [PartitionPath.move, ElimCondition.aevalIffEqBot]
  split_ifs
  exacts [(ElimCondition.elimInr_8 g).map_bot, (ElimCondition.elimInr_8 g).map_top]

theorem moveIdentity_19 (x : PartitionPath BinaryIndex) (g : Equiv.Perm (SampleSpace BinaryIndex)) (y : ℝ) : aevalIffEvalIff (x.move g) y = (aevalIffEvalIff x y).move g := by
  unfold aevalIffEvalIff
  split_ifs
  exacts [(aevalIffIdentity_2 g).symm, rfl]

theorem unfoldEvalIffEq (x x' : PartitionPath BinaryIndex) (y : ℝ) : aevalIffEvalIff (x.add x') y = (aevalIffEvalIff x y).add (aevalIffEvalIff x' y) := by
  unfold aevalIffEvalIff
  split_ifs with hy
  · exact (aevalIffIdentity_7 _).1.symm
  · funext t
    simp only [PartitionPath.add, PartitionPath.dilate, div_le_iff₀ (not_le.1 hy), zero_mul]

theorem leTotalImp (h : x.IsFiltrationOn I) : PartitionPath.OnCommonChain I x x :=
  ⟨h, h, fun s t => (le_total s t).imp (fun l => sup_le_sup_right (h.mono l) _) fun l => sup_le_sup_right (h.mono l) _⟩

theorem valueNonneg_43 (I : Finset BinaryIndex) (Y : SamplePartition BinaryIndex) : 0 ≤ partitionEntropy I Y :=
  Finset.expect_nonneg fun _ _ => neg_nonneg.2 (Real.log_nonpos (by positivity) (mod_cast Finset.dens_le_one))

theorem valueNonneg_53 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) : 0 ≤ PartitionPath.entropyProfilePairing I x x :=
  intervalIntegral.integral_nonneg (valueNonneg_43 I _) fun _ _ => mul_self_nonneg _

end ArithmeticProofFramework.FlatRealization.TagDensLeOneTheory
