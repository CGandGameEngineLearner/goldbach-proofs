module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.RealValuedLattice
import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.CardDistBoundCondition

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework
universe u

namespace RealValuedLattice
variable {L : Type*} [Lattice L] [RealValuedLattice L]
theorem isModularLatticeInProof : IsModularLattice L := ⟨fun {x} y {z} h => by
  have l : x ⊔ y ⊓ z ≤ (x ⊔ y) ⊓ z := sup_le (le_inf le_sup_left h) (inf_le_inf_right z le_sup_right)
  have e₁ := val_sup_add_val_inf (x ⊔ y) z
  have e₂ := val_sup_add_val_inf y z
  have e₃ := val_sup_add_val_inf x (y ⊓ z)
  have e₄ := val_sup_add_val_inf x y
  rw [sup_right_comm, sup_eq_right.2 h, sup_comm] at e₁
  rw [inf_left_comm, inf_eq_left.2 h, inf_comm y x] at e₃
  exact (l.eq_or_lt.resolve_right fun c => (strict c).not_ge (by linarith)).ge⟩
instance (priority := 100) priorityIsModularLattice : IsModularLattice L := isModularLatticeInProof
theorem strictMonotoneLe {a b : L} (h : a ≤ b) : val a ≤ val b := strict.monotone h
theorem aEqB_3 {a b : L} (h : a ≤ b) (h' : val b ≤ val a) : a = b :=
  h.eq_or_lt.resolve_right fun l => (strict l).not_ge h'
theorem relNonneg (a b : L) : 0 ≤ rel a b := sub_nonneg.2 (strictMonotoneLe inf_le_left)
theorem relEqSub_2 (a b : L) : rel a b = val (a ⊔ b) - val b := by rw [rel]; linarith [val_sup_add_val_inf a b]
theorem relEqZero {a b : L} (h : a ≤ b) : rel a b = 0 := by rw [rel, inf_eq_left.2 h, sub_self]
theorem aLeB {a b : L} (h : rel a b ≤ 0) : a ≤ b :=
  inf_eq_left.1 (aEqB_3 inf_le_left (sub_nonpos.1 h))
theorem relBound_3 {a a' : L} (h : a ≤ a') (b : L) : rel a b ≤ rel a' b := by
  rw [relEqSub_2, relEqSub_2]; exact sub_le_sub_right (strictMonotoneLe (sup_le_sup_right h b)) _
theorem relBound (a : L) {b b' : L} (h : b ≤ b') : rel a b' ≤ rel a b :=
  sub_le_sub_left (strictMonotoneLe (inf_le_inf_left a h)) _
theorem relBound_7 (a b c : L) : rel (a ⊓ c) (b ⊓ c) ≤ rel a b := by
  have := relBound_3 (inf_le_left : a ⊓ c ≤ a) b
  rwa [rel, show a ⊓ c ⊓ b = a ⊓ c ⊓ (b ⊓ c) by ac_rfl] at this
theorem relLeENNReal (a b c : L) : rel (a ⊔ c) (b ⊔ c) ≤ rel a b := by
  have := relBound a (le_sup_left : b ≤ b ⊔ c)
  rwa [relEqSub_2, show a ⊔ (b ⊔ c) = a ⊔ c ⊔ (b ⊔ c) by ac_rfl, ← relEqSub_2] at this
theorem relBound_2 (a b c : L) : rel a c ≤ rel a b + rel b c := by
  have h₁ := relBound_7 b c a
  have h₂ := strictMonotoneLe (show b ⊓ a ⊓ (c ⊓ a) ≤ a ⊓ c from le_inf (inf_le_left.trans inf_le_right)
    (inf_le_right.trans inf_le_left))
  simp only [rel, inf_comm b a] at *
  linarith
theorem relBound_13 (a a' b : L) : rel (a ⊔ a') b ≤ rel a b + rel a' b := by
  have h := relBound_2 (a ⊔ a') (b ⊔ a') b
  have h₁ := relLeENNReal a b a'
  have h₂ := relLeENNReal a' b b
  rw [sup_idem, sup_comm a' b] at h₂
  linarith
theorem relBound_14 (a b b' : L) : rel a (b ⊓ b') ≤ rel a b + rel a b' := by
  have h := relBound_2 a (a ⊓ b') (b ⊓ b')
  have h₁ := relBound_7 a b b'
  have h₂ := relBound_7 a b' a
  rw [inf_idem, inf_comm b' a] at h₂
  linarith
theorem relIdentity_2 (a b : L) : rankDistance a b = rel a b + rel b a := by
  rw [relEqSub_2 a b, rel, rankDistance, inf_comm b a]; ring
theorem valueNonneg_8 (a b : L) : 0 ≤ rankDistance a b := sub_nonneg.2 (strictMonotoneLe inf_le_sup)
theorem subIdentity_3 {a b : L} (h : a ≤ b) : rankDistance a b = val b - val a := by rw [rankDistance, sup_eq_right.2 h, inf_eq_left.2 h]
theorem subEqRel (a b : L) : val a - val b = rel a b - rel b a := by rw [rel, rel, inf_comm]; ring
theorem subBound (a b : L) : |val a - val b| ≤ rankDistance a b := by
  rw [relIdentity_2, subEqRel, abs_le]; constructor <;> linarith [relNonneg a b, relNonneg b a]
theorem relIdentityAddLeAddLe_2 (a b c : L) : rankDistance (a ⊔ c) (b ⊔ c) ≤ rankDistance a b := by
  rw [relIdentity_2, relIdentity_2]; exact add_le_add (relLeENNReal ..) (relLeENNReal ..)
theorem relIdentityAddLeAddLe (a b c : L) : rankDistance (a ⊓ c) (b ⊓ c) ≤ rankDistance a b := by
  rw [relIdentity_2, relIdentity_2]; exact add_le_add (relBound_7 ..) (relBound_7 ..)
theorem relBound_5 {L' : Type*} [Lattice L'] [RealValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (hvImpl : ∀ a, val (f a) = val a) (a b : L) : rel (f a) (f b) ≤ rel a b := by
  rw [rel, rel, hvImpl, ← hvImpl (a ⊓ b)]; exact sub_le_sub_left (strictMonotoneLe (hf.map_inf_le a b)) _
theorem subBound_4 {L' : Type*} [Lattice L'] [RealValuedLattice L'] {f : L → L'} (hf : Monotone f)
    (hvImpl : ∀ a, val (f a) = val a) (a b : L) : rankDistance (f a) (f b) ≤ rankDistance a b := by
  rw [relIdentity_2, relIdentity_2]; exact add_le_add (relBound_5 hf hvImpl a b) (relBound_5 hf hvImpl b a)
theorem valueEqZero_30 (a : L) : rankDistance a a = 0 := by simp [rankDistance]
theorem supCommInfCommEq (a b : L) : rankDistance a b = rankDistance b a := by rw [rankDistance, rankDistance, sup_comm, inf_comm]
theorem relBound_4 (a b c : L) : rankDistance a c ≤ rankDistance a b + rankDistance b c := by
  simp only [relIdentity_2]; linarith [relBound_2 a b c, relBound_2 c b a]
theorem aEqB_5 {a b : L} (h : rankDistance a b = 0) : a = b := by
  rw [relIdentity_2] at h
  exact le_antisymm (aLeB (by linarith [relNonneg b a])) (aLeB (by linarith [relNonneg a b]))
@[reducible] def metricSpaceInProof : MetricSpace L where
  dist := rankDistance
  dist_self := valueEqZero_30
  dist_comm := supCommInfCommEq
  dist_triangle := relBound_4
  eq_of_dist_eq_zero := aEqB_5
private theorem relEqSub_4 {a b : L} (h : b ≤ a) : rel a b = val a - val b := by rw [rel, inf_eq_right.2 h]
private theorem relBound_10 (a b : L) : rel a b ≤ rankDistance a b := by linarith [relIdentity_2 a b, relNonneg b a]
private theorem existsIsLUB_5 {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty)
    (hb : BddAbove (val '' s)) : ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := by
  have hM := isLUB_csSup (ne.image val) hb
  set M := sSup (val '' s)
  obtain ⟨u, -, -, hu, hus⟩ := hM.exists_seq_monotone_tendsto (ne.image val)
  choose a hasImpl hau using hus
  obtain rfl : u = fun n => val (a n) := funext fun n => (hau n).symm
  have hc : ∀ n, ∃ e ∈ s, partialSups a n ≤ e := fun n => by
    induction n with
    | zero => exact ⟨a 0, hasImpl 0, (partialSups_zero a).le⟩
    | succ n ih =>
      obtain ⟨e, he, hle⟩ := ih
      obtain ⟨e', heImpl, h₁, h₂⟩ := hs e he _ (hasImpl (n + 1))
      exact ⟨e', heImpl, (partialSups_add_one a n).le.trans (sup_le (hle.trans h₁) h₂)⟩
  have hcM : ∀ n, val (partialSups a n) ≤ M := fun n => by
    obtain ⟨e, he, hle⟩ := hc n
    exact (strictMonotoneLe hle).trans (hM.1 ⟨e, he, rfl⟩)
  obtain ⟨b, hcb, hlim⟩ := up (partialSups a) (partialSups a).monotone ⟨M, Set.forall_mem_range.2 hcM⟩
  have hab : ∀ n, a n ≤ b := fun n => (le_partialSups a n).trans (hcb n)
  have hbMImpl : val b = M := le_antisymm (le_of_tendsto' hlim hcM) (le_of_tendsto' hu fun n => strictMonotoneLe (hab n))
  have h0 : Tendsto (fun n => M - val (a n)) atTop (𝓝 0) := by simpa using hu.const_sub M
  refine ⟨b, ⟨fun x hx => aLeB (ge_of_tendsto' h0 fun n => ?_),
    fun y hy => aLeB (ge_of_tendsto' h0 fun n => ?_)⟩, hbMImpl ▸ hM⟩
  · obtain ⟨e, he, h₁, h₂⟩ := hs x hx _ (hasImpl n)
    calc rel x b ≤ rel e (a n) := (relBound x (hab n)).trans (relBound_3 h₁ _)
      _ ≤ M - val (a n) := (relEqSub_4 h₂).le.trans (sub_le_sub_right (hM.1 ⟨e, he, rfl⟩) _)
  · exact (relBound b (hy (hasImpl n))).trans (by rw [relEqSub_4 (hab n), hbMImpl])
private theorem isLUBLeAdd (u : ℕ → L) {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ k, rel (u (k + 1)) (u k) ≤ ε * (1 / 2) ^ k) :
    ∃ b, IsLUB (Set.range u) b ∧ val b ≤ val (u 0) + 2 * ε := by
  have hc : ∀ k, val (partialSups u k) ≤ val (u 0) + 2 * ε - 2 * ε * (1 / 2) ^ k := fun k => by
    induction k with
    | zero => simp
    | succ k ih =>
      have h₁ := (relBound (u (k + 1)) (le_partialSups u k)).trans (h k)
      rw [relEqSub_2, sup_comm, ← partialSups_add_one] at h₁
      rw [pow_succ]
      linarith
  have hubImpl : val (u 0) + 2 * ε ∈ upperBounds (val '' Set.range (partialSups u)) := by
    rintro _ ⟨_, ⟨k, rfl⟩, rfl⟩
    exact (hc k).trans (sub_le_self _ (by positivity))
  obtain ⟨b, hb, hvImpl⟩ := existsIsLUB_5 (partialSups u).monotone.directed_le.directedOn_range
    (Set.range_nonempty _) ⟨_, hubImpl⟩
  refine ⟨b, ?_, hvImpl.2 hubImpl⟩
  rwa [IsLUB, upperBounds_range_partialSups] at hb
private theorem tendstoGtAtTop_106 (u : ℕ → L) (h : ∀ N n m, N ≤ n → N ≤ m → rankDistance (u n) (u m) < (1 / 2) ^ N) :
    ∃ x, Tendsto (fun n => rankDistance (u n) x) atTop (𝓝 0) := by
  have hb : ∀ n, ∃ b, IsLUB (Set.range fun k => u (n + k)) b ∧ val b ≤ val (u n) + 2 * (1 / 2) ^ n := fun n =>
    isLUBLeAdd _ (by positivity) fun k =>
      (relBound_10 ..).trans ((h (n + k) _ _ (by omega) le_rfl).le.trans_eq (pow_add ..))
  choose b hb hvImpl using hb
  have hubImpl : ∀ n, u n ≤ b n := fun n => (hb n).1 ⟨0, rfl⟩
  have anti : Antitone b := antitone_nat_of_succ_le fun n => (hb (n + 1)).2 <| by
    rintro _ ⟨k, rfl⟩
    exact (hb n).1 ⟨k + 1, congrArg u (by omega)⟩
  have bdd : BddBelow (Set.range fun n => val (b n)) := ⟨val (u 0) - 1, Set.forall_mem_range.2 fun n => by
    have h₁ := (abs_le.1 ((subBound (u 0) (u n)).trans (h 0 0 n le_rfl n.zero_le).le)).2
    linarith [strictMonotoneLe (hubImpl n)]⟩
  obtain ⟨x, hx, hlim⟩ := down b anti bdd
  have h0 : Tendsto (fun n : ℕ => 2 * (1 / 2 : ℝ) ^ n + (val (b n) - val x)) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 2).add (hlim.sub_const (val x))
  refine ⟨x, squeeze_zero (fun n => valueNonneg_8 ..) (fun n => ?_) h0⟩
  have h₁ := relBound_4 (u n) (b n) x
  rw [subIdentity_3 (hubImpl n), supCommInfCommEq (b n), subIdentity_3 (hx n)] at h₁
  linarith [hvImpl n]
theorem isAdicCompleteIdeal_3 : @CompleteSpace L (metricSpaceInProof (L := L)).toUniformSpace := by
  let := metricSpaceInProof (L := L)
  refine Metric.complete_of_convergent_controlled_sequences (fun n => (1 / 2) ^ n) (fun n => by positivity)
    fun u hu => ?_
  obtain ⟨x, hx⟩ := tendstoGtAtTop_106 u hu
  exact ⟨x, tendsto_iff_dist_tendsto_zero.2 hx⟩
theorem existsIsLUB {s : Set L} (hs : DirectedOn (· ≤ ·) s) (ne : s.Nonempty) (hb : BddAbove (val '' s)) :
    ∃ b, IsLUB s b ∧ IsLUB (val '' s) (val b) := existsIsLUB_5 hs ne hb
@[reducible] private def evalIdentity_3 : RealValuedLattice Lᵒᵈ where
  val a := -val (OrderDual.ofDual a)
  val_sup_add_val_inf a b := by
    rw [ofDual_sup, ofDual_inf]
    linarith [val_sup_add_val_inf (OrderDual.ofDual a) (OrderDual.ofDual b)]
  strict _ _ h := neg_lt_neg (strict (L := L) h)
  up a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := down (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => neg_le.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
  down a h hb := by
    obtain ⟨C, hC⟩ := hb
    obtain ⟨b, hab, hlim⟩ := up (L := L) a h
      ⟨-C, Set.forall_mem_range.2 fun n => le_neg.1 (hC (Set.mem_range_self n))⟩
    exact ⟨b, hab, hlim.neg⟩
theorem existsIsGLB {s : Set L} (hs : DirectedOn (· ≥ ·) s) (ne : s.Nonempty) (hb : BddBelow (val '' s)) :
    ∃ b, IsGLB s b ∧ IsGLB (val '' s) (val b) := by
  obtain ⟨C, hC⟩ := hb
  obtain ⟨b, hb, hvImpl⟩ := @existsIsLUB Lᵒᵈ _ evalIdentity_3 s hs ne
    ⟨-C, Set.forall_mem_image.2 fun a ha => neg_le_neg (hC ⟨a, ha, rfl⟩)⟩
  refine ⟨b, hb, Set.forall_mem_image.2 fun a ha => strictMonotoneLe (L := L) (hb.1 ha), fun c hc => ?_⟩
  exact neg_le_neg_iff.1 (hvImpl.2 (Set.forall_mem_image.2 fun a ha => neg_le_neg (hc ⟨a, ha, rfl⟩)))
theorem existsLimSig (a : ℕ → L) (h : ∀ ε > 0, ∃ k, ∀ m ≥ k, ∀ n ≥ k, rankDistance (a m) (a n) < ε) :
    ∃ b, Tendsto (fun n => rankDistance (a n) b) atTop (𝓝 0) := by
  let := metricSpaceInProof (L := L)
  have := isAdicCompleteIdeal_3 (L := L)
  obtain ⟨b, hb⟩ := cauchySeq_tendsto_of_complete (u := a) (Metric.cauchySeq_iff.2 h)
  exact ⟨b, tendsto_iff_dist_tendsto_zero.1 hb⟩
theorem xLeY_2 {α : Type*} {l : Filter α} [l.NeBot] {a b : α → L} {x y : L}
    (ha : Tendsto (fun i => rankDistance (a i) x) l (𝓝 0)) (hb : Tendsto (fun i => rankDistance (b i) y) l (𝓝 0))
    (h : ∀ᶠ i in l, a i ≤ b i) : x ≤ y := by
  refine aLeB (ge_of_tendsto (by simpa using ha.add hb) (h.mono fun i hi => ?_))
  have h₁ := relBound_2 x (a i) y
  have h₂ := (relBound_3 hi y).trans (relBound_10 ..)
  linarith [relBound_10 x (a i), supCommInfCommEq x (a i)]
theorem existsIsLUB_2 [BoundedOrder L] (s : Set L) : ∃ b, IsLUB s b := by
  have mono : Monotone fun t : Finset s => t.sup Subtype.val := fun _ _ h => Finset.sup_mono h
  obtain ⟨b, hb, -⟩ := existsIsLUB mono.directed_le.directedOn_range (Set.range_nonempty _)
    ⟨val (⊤ : L), Set.forall_mem_image.2 fun _ _ => strictMonotoneLe le_top⟩
  refine ⟨b, fun a ha => hb.1 ⟨{⟨a, ha⟩}, Finset.sup_singleton⟩, fun c hc => hb.2 ?_⟩
  exact Set.forall_mem_range.2 fun t => Finset.sup_le fun a _ => hc a.2
theorem existsIsGLB_2 [BoundedOrder L] (s : Set L) : ∃ b, IsGLB s b :=
  @existsIsLUB_2 Lᵒᵈ _ evalIdentity_3 _ s
def isAlgClosedIsLocalRing (s : Set L) : Set L := {a | ∀ ε > 0, ∃ b ∈ s, rankDistance a b < ε}
theorem sInclusion_2 (s : Set L) : s ⊆ isAlgClosedIsLocalRing s := fun a ha ε hε => ⟨a, ha, by rwa [valueEqZero_30]⟩
theorem sInclusionAntisymmEq (s : Set L) : isAlgClosedIsLocalRing (isAlgClosedIsLocalRing s) = isAlgClosedIsLocalRing s := by
  refine (sInclusion_2 _).antisymm' fun a ha ε hε => ?_
  obtain ⟨b, hb, hab⟩ := ha _ (half_pos hε)
  obtain ⟨c, hc, hbc⟩ := hb _ (half_pos hε)
  exact ⟨c, hc, by linarith [relBound_4 a b c]⟩
theorem supClosedInProof {s : Set L} (h : SupClosed s) : SupClosed (isAlgClosedIsLocalRing s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := relIdentityAddLeAddLe_2 b b' a'
  rw [sup_comm b, sup_comm b'] at h₃
  linarith [relBound_4 (a ⊔ b) (a' ⊔ b) (a' ⊔ b'), relIdentityAddLeAddLe_2 a a' b]
theorem infClosedInProof {s : Set L} (h : InfClosed s) : InfClosed (isAlgClosedIsLocalRing s) := by
  intro a ha b hb ε hε
  obtain ⟨a', ha', h₁⟩ := ha _ (half_pos hε)
  obtain ⟨b', hb', h₂⟩ := hb _ (half_pos hε)
  refine ⟨_, h ha' hb', ?_⟩
  have h₃ := relIdentityAddLeAddLe b b' a'
  rw [inf_comm b, inf_comm b'] at h₃
  linarith [relBound_4 (a ⊓ b) (a' ⊓ b) (a' ⊓ b'), relIdentityAddLeAddLe a a' b]
end RealValuedLattice

namespace CompleteRankLattice
@[reducible] def sSupSInf (L : Type*) [i : Lattice L] [j : BoundedOrder L] [v : RealValuedLattice L] (h : val (⊥ : L) = 0) :
    CompleteRankLattice L where
  __ := i
  __ := j
  sSup s := (RealValuedLattice.existsIsLUB_2 s).choose
  sInf s := (RealValuedLattice.existsIsGLB_2 s).choose
  isLUB_sSup s := (RealValuedLattice.existsIsLUB_2 s).choose_spec
  isGLB_sInf s := (RealValuedLattice.existsIsGLB_2 s).choose_spec
  toRealValuedLattice := v
  val_bot := h
variable {L : Type*} [CompleteRankLattice L]
theorem padicValRatNonneg (a : L) : 0 ≤ val a := val_bot (L := L) ▸ RealValuedLattice.strictMonotoneLe bot_le
theorem leTopOrdNonnegLe (a : L) : val a ≤ totalRank L := RealValuedLattice.strictMonotoneLe le_top
theorem ordNonneg : 0 ≤ totalRank L := padicValRatNonneg ⊤
theorem aEqBot {a : L} (h : val a ≤ 0) : a = ⊥ := (RealValuedLattice.aEqB_3 bot_le (by rwa [val_bot])).symm
theorem aEqTop {a : L} (h : totalRank L ≤ val a) : a = ⊤ := RealValuedLattice.aEqB_3 le_top h
section Directed
variable {ι : Type*} [Nonempty ι] {a : ι → L}
theorem isLUBGt (h : Directed (· ≤ ·) a) : IsLUB (Set.range fun i => val (a i)) (val (⨆ i, a i)) := by
  obtain ⟨b, hb, hvImpl⟩ := RealValuedLattice.existsIsLUB h.directedOn_range (Set.range_nonempty a)
    ⟨totalRank L, Set.forall_mem_image.2 fun x _ => leTopOrdNonnegLe x⟩
  rwa [hb.unique isLUB_iSup, ← Set.range_comp] at hvImpl
theorem isGLBGt (h : Directed (· ≥ ·) a) : IsGLB (Set.range fun i => val (a i)) (val (⨅ i, a i)) := by
  obtain ⟨b, hb, hvImpl⟩ := RealValuedLattice.existsIsGLB h.directedOn_range (Set.range_nonempty a)
    ⟨0, Set.forall_mem_image.2 fun x _ => padicValRatNonneg x⟩
  rwa [hb.unique isGLB_iInf, ← Set.range_comp] at hvImpl
omit [Nonempty ι] in
private theorem rNonpos_2 {g : ι → ℝ} (hg : IsGLB (Set.range g) 0) {r C : ℝ} (h : ∀ i, r ≤ C * g i) :
    r ≤ 0 := by
  have hC : 0 < |C| + 1 := by positivity
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨_, ⟨i, rfl⟩, h₀, hi⟩ := hg.exists_between (div_pos hε hC)
  have h₁ := (lt_div_iff₀ hC).1 hi
  nlinarith [h i, mul_le_mul_of_nonneg_right (le_abs_self C) h₀]
private theorem isLUBGtIsGLBEq {L' : Type*} [CompleteRankLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hvImpl : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := by
  have hl := isLUBGt h
  have hg : IsGLB (Set.range fun i => val (⨆ i, a i) - val (a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_comm.1 (hc ⟨i, rfl⟩))]⟩
  refine (RealValuedLattice.aEqB_3 hf.le_map_iSup (sub_nonpos.1 (rNonpos_2 hg (C := C) fun i => ?_))).symm
  exact (sub_le_sub_left (RealValuedLattice.strictMonotoneLe (le_iSup (fun i => f (a i)) i)) _).trans (hvImpl _ _ (le_iSup a i))
private theorem isGLBGtIsGLBEq {L' : Type*} [CompleteRankLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hvImpl : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := by
  have hl := isGLBGt h
  have hg : IsGLB (Set.range fun i => val (a i) - val (⨅ i, a i)) 0 :=
    ⟨Set.forall_mem_range.2 fun i => sub_nonneg.2 (hl.1 ⟨i, rfl⟩), fun c hc => by
      linarith [hl.2 (Set.forall_mem_range.2 fun i => le_sub_iff_add_le'.1 (hc ⟨i, rfl⟩))]⟩
  refine RealValuedLattice.aEqB_3 hf.map_iInf_le (sub_nonpos.1 (rNonpos_2 hg (C := C) fun i => ?_))
  exact (sub_le_sub_right (RealValuedLattice.strictMonotoneLe (iInf_le (fun i => f (a i)) i)) _).trans (hvImpl _ _ (iInf_le a i))
theorem infLeInfLeftRelBoundEq (h : Directed (· ≤ ·) a) (b : L) : b ⊓ ⨆ i, a i = ⨆ i, b ⊓ a i := by
  refine isLUBGtIsGLBEq (f := fun x => b ⊓ x) (fun _ _ hxy => inf_le_inf_left b hxy) (C := 1) (fun x y hxy => ?_) h
  have h₁ := RealValuedLattice.relBound_7 x y b
  rw [RealValuedLattice.relEqSub_4 (inf_le_inf_right b hxy), RealValuedLattice.relEqSub_4 hxy, inf_comm x, inf_comm y] at h₁
  rwa [one_mul]
theorem supLeSupLeftSupLeSupRightEq (h : Directed (· ≥ ·) a) (b : L) : b ⊔ ⨅ i, a i = ⨅ i, b ⊔ a i := by
  refine isGLBGtIsGLBEq (f := fun x => b ⊔ x) (fun _ _ hxy => sup_le_sup_left hxy b) (C := 1) (fun x y hxy => ?_) h
  have h₁ := RealValuedLattice.relLeENNReal x y b
  rw [RealValuedLattice.relEqSub_4 (sup_le_sup_right hxy b), RealValuedLattice.relEqSub_4 hxy, sup_comm x, sup_comm y] at h₁
  rwa [one_mul]
theorem monotoneDirectedEq {L' : Type*} [CompleteRankLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hvImpl : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≤ ·) a) :
    f (⨆ i, a i) = ⨆ i, f (a i) := isLUBGtIsGLBEq hf hvImpl h
theorem directedSemilatticeSupEq {L' : Type*} [CompleteRankLattice L'] {f : L → L'} (hf : Monotone f) {C : ℝ}
    (hvImpl : ∀ x y, y ≤ x → val (f x) - val (f y) ≤ C * (val x - val y)) (h : Directed (· ≥ ·) a) :
    f (⨅ i, a i) = ⨅ i, f (a i) := isGLBGtIsGLBEq hf hvImpl h
end Directed
theorem tendstoGtAtTop_7 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Monotone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨆ i, a i))) :=
  tendsto_atTop_isLUB (fun _ _ hij => RealValuedLattice.strictMonotoneLe (h hij)) (isLUBGt h.directed_le)
theorem tendstoGtAtTop_6 {ι : Type*} [SemilatticeSup ι] [Nonempty ι] {a : ι → L} (h : Antitone a) :
    Tendsto (fun i => val (a i)) atTop (𝓝 (val (⨅ i, a i))) :=
  tendsto_atTop_isGLB (fun _ _ hij => RealValuedLattice.strictMonotoneLe (h hij)) (isGLBGt h.directed_ge)
theorem supStrictBound {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (⨆ i, a i) < val (s.sup a) + ε := by
  have mono : Monotone fun s : Finset ι => s.sup a := fun _ _ h => Finset.sup_mono h
  have hle : ⨆ i, a i ≤ ⨆ s : Finset ι, s.sup a := iSup_le fun i => le_iSup_of_le {i} Finset.sup_singleton.ge
  obtain ⟨_, ⟨s, rfl⟩, hs, -⟩ := (isLUBGt mono.directed_le).exists_between (sub_lt_self _ hε)
  exact ⟨s, by linarith [RealValuedLattice.strictMonotoneLe hle]⟩
theorem infLtAdd {ι : Type*} (a : ι → L) {ε : ℝ} (hε : 0 < ε) :
    ∃ s : Finset ι, val (s.inf a) < val (⨅ i, a i) + ε := by
  have anti : Antitone fun s : Finset ι => s.inf a := fun _ _ h => Finset.inf_mono h
  have hle : ⨅ s : Finset ι, s.inf a ≤ ⨅ i, a i := le_iInf fun i => iInf_le_of_le {i} Finset.inf_singleton.le
  obtain ⟨_, ⟨s, rfl⟩, -, hs⟩ := (isGLBGt anti.directed_ge).exists_between (lt_add_of_pos_right _ hε)
  exact ⟨s, by linarith [RealValuedLattice.strictMonotoneLe hle]⟩
theorem tendstoBound_23 {b a : L} (c : ℕ → Set.Icc b a) (h : Monotone c) :
    ∃ d : Set.Icc b a, (∀ n, c n ≤ d) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨆ n, (c n).1, le_iSup_of_le 0 (c 0).2.1, iSup_le fun n => (c n).2.2⟩, le_iSup fun n => (c n).1,
    (tendstoGtAtTop_7 (a := fun n => (c n).1) h).sub_const _⟩
theorem tendstoBound_19 {b a : L} (c : ℕ → Set.Icc b a) (h : Antitone c) :
    ∃ d : Set.Icc b a, (∀ n, d ≤ c n) ∧ Tendsto (fun n => val (c n).1 - val b) atTop (𝓝 (val d.1 - val b)) :=
  ⟨⟨⨅ n, (c n).1, le_iInf fun n => (c n).2.1, iInf_le_of_le 0 (c 0).2.2⟩, iInf_le fun n => (c n).1,
    (tendstoGtAtTop_6 (a := fun n => (c n).1) h).sub_const _⟩
@[reducible] def icc_12 (b a : L) : RealValuedLattice (Set.Icc b a) where
  val c := val c.1 - val b
  val_sup_add_val_inf c d := by
    have := RealValuedLattice.val_sup_add_val_inf c.1 d.1
    change val (c.1 ⊔ d.1) - _ + (val (c.1 ⊓ d.1) - _) = _
    linarith
  strict _ _ h := sub_lt_sub_right (RealValuedLattice.strict (L := L) h) _
  up c h _ := tendstoBound_23 c h
  down c h _ := tendstoBound_19 c h
instance instIcc (b a : L) [Fact (b ≤ a)] : CompleteRankLattice (Set.Icc b a) :=
  @sSupSInf (Set.Icc b a) _ _ (icc_12 b a) (sub_self (val b))
theorem subIdentity_19 {b a : L} [Fact (b ≤ a)] (c : Set.Icc b a) : val c = val c.1 - val b := rfl
end CompleteRankLattice

theorem supIdentity_5 {L α β : Type*} [Lattice L] [OrderBot L] [IsModularLattice L] [LinearOrder α] [LinearOrder β]
    {x : α → L} {y : β → L} (hx : Antitone x) (hy : Antitone y) (s t : Finset (α × β)) :
    (s.sup fun p => x p.1 ⊓ y p.2) ⊓ (t.sup fun p => x p.1 ⊓ y p.2) =
      (s ×ˢ t).sup fun q => x (max q.1.1 q.2.1) ⊓ y (max q.1.2 q.2.2) := LatticeInfCommTheory.supIdentity_12 hx hy s t

end ArithmeticProofFramework
