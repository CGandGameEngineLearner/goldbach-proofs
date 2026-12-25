module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.DirectedPartialSups
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.MeasuredSystems.Ultralimit

@[expose] public section

open Filter Topology
noncomputable section
namespace ArithmeticProofFramework.LatticeInfCommTheory
open RealValuedLattice
universe u

variable {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteRankLattice (L i)]

def CondSuccCondition (a b : ∀ i, L i) : Prop := Tendsto (fun i => rankDistance (a i) (b i)) 𝒰 (𝓝 0)

variable {𝒰 L}

theorem CondSuccCondition.lamInProof_2 {a b : ∀ i, L i} {f : I → ℝ} (hf : Tendsto f 𝒰 (𝓝 0)) (h : ∀ i, rankDistance (a i) (b i) ≤ f i) :
    CondSuccCondition 𝒰 L a b := squeeze_zero (fun _ => valueNonneg_8 ..) h hf

theorem CondSuccCondition.tendstoConstNhdsCongr {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : CondSuccCondition 𝒰 L a b :=
  tendsto_const_nhds.congr' (h.mono fun i hi => by simp only [hi, valueEqZero_30])

theorem CondSuccCondition.symm {a b : ∀ i, L i} (h : CondSuccCondition 𝒰 L a b) : CondSuccCondition 𝒰 L b a := .lamInProof_2 h fun _ => (supCommInfCommEq ..).le

theorem CondSuccCondition.trans {a b c : ∀ i, L i} (h : CondSuccCondition 𝒰 L a b) (h' : CondSuccCondition 𝒰 L b c) : CondSuccCondition 𝒰 L a c :=
  .lamInProof_2 (by simpa using Tendsto.add h h') fun i => relBound_4 _ (b i) _

theorem CondSuccCondition.submoduleEqTop {a a' b b' : ∀ i, L i} (h : CondSuccCondition 𝒰 L a a') (h' : CondSuccCondition 𝒰 L b b') : CondSuccCondition 𝒰 L (a ⊔ b) (a' ⊔ b') := by
  have h₁ : CondSuccCondition 𝒰 L (a ⊔ b) (a' ⊔ b) := .lamInProof_2 h fun _ => relIdentityAddLeAddLe_2 ..
  have h₂ : CondSuccCondition 𝒰 L (b ⊔ a') (b' ⊔ a') := .lamInProof_2 h' fun _ => relIdentityAddLeAddLe_2 ..
  rw [sup_comm b, sup_comm b'] at h₂
  exact h₁.trans h₂

theorem CondSuccCondition.degreeOfLeN {a a' b b' : ∀ i, L i} (h : CondSuccCondition 𝒰 L a a') (h' : CondSuccCondition 𝒰 L b b') : CondSuccCondition 𝒰 L (a ⊓ b) (a' ⊓ b') := by
  have h₁ : CondSuccCondition 𝒰 L (a ⊓ b) (a' ⊓ b) := .lamInProof_2 h fun _ => relIdentityAddLeAddLe ..
  have h₂ : CondSuccCondition 𝒰 L (b ⊓ a') (b' ⊓ a') := .lamInProof_2 h' fun _ => relIdentityAddLeAddLe ..
  rw [inf_comm b, inf_comm b'] at h₂
  exact h₁.trans h₂

variable (𝒰 L)

def setoidInProof_17 : Setoid (∀ i, L i) := ⟨CondSuccCondition 𝒰 L, fun _ => .tendstoConstNhdsCongr (.of_forall fun _ => rfl), .symm, .trans⟩

def QuotientSetoidCarrier : Type u := Quotient (setoidInProof_17 𝒰 L)

variable {L}

def QuotientSetoidCarrier.mk (a : ∀ i, L i) : QuotientSetoidCarrier 𝒰 L := Quotient.mk (setoidInProof_17 𝒰 L) a

variable {𝒰}

theorem QuotientSetoidCarrier.surjectiveInProof_10 : Function.Surjective (QuotientSetoidCarrier.mk 𝒰 (L := L)) := Quotient.mk_surjective

theorem QuotientSetoidCarrier.finsuppEqS {a b : ∀ i, L i} : QuotientSetoidCarrier.mk 𝒰 a = QuotientSetoidCarrier.mk 𝒰 b ↔ CondSuccCondition 𝒰 L a b := Quotient.eq

instance : Max (QuotientSetoidCarrier 𝒰 L) := ⟨Quotient.map₂ (· ⊔ ·) fun _ _ h _ _ h' => CondSuccCondition.submoduleEqTop h h'⟩
instance : Min (QuotientSetoidCarrier 𝒰 L) := ⟨Quotient.map₂ (· ⊓ ·) fun _ _ h _ _ h' => CondSuccCondition.degreeOfLeN h h'⟩

theorem QuotientSetoidCarrier.strictEq (a b : ∀ i, L i) : QuotientSetoidCarrier.mk 𝒰 (a ⊔ b) = QuotientSetoidCarrier.mk 𝒰 a ⊔ QuotientSetoidCarrier.mk 𝒰 b := rfl
theorem QuotientSetoidCarrier.strictEq_2 (a b : ∀ i, L i) : QuotientSetoidCarrier.mk 𝒰 (a ⊓ b) = QuotientSetoidCarrier.mk 𝒰 a ⊓ QuotientSetoidCarrier.mk 𝒰 b := rfl

instance : Lattice (QuotientSetoidCarrier 𝒰 L) :=
  Lattice.mk'
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₂.2 fun a b => congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_comm a b))
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₃.2 fun a b c => congrArg (QuotientSetoidCarrier.mk 𝒰) (sup_assoc a b c))
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₂.2 fun a b => congrArg (QuotientSetoidCarrier.mk 𝒰) (inf_comm a b))
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₃.2 fun a b c => congrArg (QuotientSetoidCarrier.mk 𝒰) (inf_assoc a b c))
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₂.2 fun _ _ => congrArg (QuotientSetoidCarrier.mk 𝒰) sup_inf_self)
    (QuotientSetoidCarrier.surjectiveInProof_10.forall₂.2 fun _ _ => congrArg (QuotientSetoidCarrier.mk 𝒰) inf_sup_self)

variable (𝒰 L) in
def QuotientSetoidCarrier.idealInclusion : LatticeHom (∀ i, L i) (QuotientSetoidCarrier 𝒰 L) := ⟨⟨QuotientSetoidCarrier.mk 𝒰, QuotientSetoidCarrier.strictEq⟩, QuotientSetoidCarrier.strictEq_2⟩

theorem QuotientSetoidCarrier.monotoneInProof_43 : Monotone (QuotientSetoidCarrier.mk 𝒰 (L := L)) := OrderHomClass.mono (QuotientSetoidCarrier.idealInclusion 𝒰 L)

theorem QuotientSetoidCarrier.supEqRightMonoLe {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i ≤ b i) :
    QuotientSetoidCarrier.mk 𝒰 a ≤ QuotientSetoidCarrier.mk 𝒰 b :=
  sup_eq_right.1 (QuotientSetoidCarrier.finsuppEqS.2 (.tendstoConstNhdsCongr (h.mono fun _ hi => sup_eq_right.2 hi)))

instance : BoundedOrder (QuotientSetoidCarrier 𝒰 L) where
  top := QuotientSetoidCarrier.mk 𝒰 ⊤
  le_top := QuotientSetoidCarrier.surjectiveInProof_10.forall.2 fun _ => QuotientSetoidCarrier.monotoneInProof_43 le_top
  bot := QuotientSetoidCarrier.mk 𝒰 ⊥
  bot_le := QuotientSetoidCarrier.surjectiveInProof_10.forall.2 fun _ => QuotientSetoidCarrier.monotoneInProof_43 bot_le

theorem filterLeAdd_3 {a : ℕ → ∀ i, L i} (ha : Monotone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, w n ≤ M) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), a n i ≤ b i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), val (b i) ≤ M + 1 / (k + 1) := by
  obtain ⟨m, hm, hp⟩ := existsFilter_3 𝒰 (fun n i => val (a n i) < M + 1 / (n + 1)) fun n =>
    (hw n).eventually (gt_mem_nhds ((hM n).trans_lt (lt_add_of_pos_right _ Nat.one_div_pos_of_nat)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨆ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact le_iSup (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have mono : Monotone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CompleteRankLattice.isLUBGt mono.directed_le).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (strictMonotoneLe (ha h i)).trans (hp i k hi).le
    · exact (hp i n n.2).le.trans (add_le_add_right (Nat.one_div_le_one_div h) M)

theorem filterBound {a : ℕ → ∀ i, L i} (ha : Antitone a) {w : ℕ → ℝ}
    (hw : ∀ n, Tendsto (fun i => val (a n i)) 𝒰 (𝓝 (w n))) {M : ℝ} (hM : ∀ n, M ≤ w n) :
    ∃ b : ∀ i, L i, (∀ n, ∀ᶠ i in (𝒰 : Filter I), b i ≤ a n i) ∧
      ∀ k : ℕ, ∀ᶠ i in (𝒰 : Filter I), M - 1 / (k + 1) ≤ val (b i) := by
  obtain ⟨m, hm, hp⟩ := existsFilter_3 𝒰 (fun n i => M - 1 / (n + 1) < val (a n i)) fun n =>
    (hw n).eventually (lt_mem_nhds ((sub_lt_self _ Nat.one_div_pos_of_nat).trans_le (hM n)))
  have hm' : ∀ n : ℕ, ∀ᶠ i in (𝒰 : Filter I), n < m i := fun n =>
    (hm (n + 1)).mono fun i hi => (Nat.cast_lt.2 n.lt_succ_self).trans_le hi
  refine ⟨fun i => ⨅ n : {n : ℕ // n < m i}, a n i, fun n => (hm' n).mono fun i hi => ?_,
    fun k => (hm' k).mono fun i hi => ?_⟩
  · exact iInf_le (fun n : {n : ℕ // n < m i} => a n i) ⟨n, hi⟩
  · have : Nonempty {n : ℕ // n < m i} := ⟨⟨k, hi⟩⟩
    have anti : Antitone fun n : {n : ℕ // n < m i} => a n i := fun _ _ h => ha h i
    refine (CompleteRankLattice.isGLBGt anti.directed_ge).2 (Set.forall_mem_range.2 fun n => ?_)
    rcases le_total n.1 k with h | h
    · exact (hp i k hi).le.trans (strictMonotoneLe (ha h i))
    · exact (sub_le_sub_left (Nat.one_div_le_one_div h) M).trans (hp i n n.2).le

theorem QuotientSetoidCarrier.monotoneIdentity_4 {A : ℕ → QuotientSetoidCarrier 𝒰 L} (hA : Monotone A) :
    ∃ a : ℕ → ∀ i, L i, Monotone a ∧ ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientSetoidCarrier.surjectiveInProof_10 (A n)
  refine ⟨partialSups r, (partialSups r).monotone, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [partialSups_add_one, QuotientSetoidCarrier.strictEq, ih, hr]
    exact sup_eq_right.2 (hA n.le_succ)

theorem QuotientSetoidCarrier.antitoneIdentity {A : ℕ → QuotientSetoidCarrier 𝒰 L} (hA : Antitone A) :
    ∃ a : ℕ → ∀ i, L i, Antitone a ∧ ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) = A n := by
  choose r hr using fun n => QuotientSetoidCarrier.surjectiveInProof_10 (A n)
  refine ⟨fun n => n.rec (r 0) fun k c => c ⊓ r (k + 1), antitone_nat_of_succ_le fun _ => inf_le_left, fun n => ?_⟩
  induction n with
  | zero => exact hr 0
  | succ n ih =>
    rw [QuotientSetoidCarrier.strictEq_2, ih, hr]
    exact inf_eq_right.2 (hA n.le_succ)

variable {C : ℝ} (hC : ∀ᶠ i in (𝒰 : Filter I), totalRank (L i) ≤ C)
include hC

theorem tendstoGt_25 (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (ultralimit 𝒰 fun i => val (a i))) :=
  tendstoTendstoGt 𝒰 (hC.mono fun _ hi => (abs_of_nonneg (CompleteRankLattice.padicValRatNonneg _)).trans_le ((CompleteRankLattice.leTopOrdNonnegLe _).trans hi))

theorem CondSuccCondition.subEqZeroAbsNonposIffGt {a b : ∀ i, L i} (h : CondSuccCondition 𝒰 L a b) :
    (ultralimit 𝒰 fun i => val (a i)) = ultralimit 𝒰 fun i => val (b i) :=
  sub_eq_zero.1 <| abs_nonpos_iff.1 <| le_of_tendsto_of_tendsto'
    ((tendstoGt_25 hC a).sub (tendstoGt_25 hC b)).abs h fun _ => subBound ..

def QuotientSetoidCarrier.val : QuotientSetoidCarrier 𝒰 L → ℝ := Quotient.lift (fun a => ultralimit 𝒰 fun i => ArithmeticProofFramework.val (a i)) fun _ _ h => CondSuccCondition.subEqZeroAbsNonposIffGt hC h

theorem QuotientSetoidCarrier.tendstoGtAtTop_8 (a : ∀ i, L i) : Tendsto (fun i => ArithmeticProofFramework.val (a i)) 𝒰 (𝓝 (QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 a))) :=
  tendstoGt_25 hC a

theorem QuotientSetoidCarrier.cNePow (A B : QuotientSetoidCarrier 𝒰 L) : QuotientSetoidCarrier.val hC (A ⊔ B) + QuotientSetoidCarrier.val hC (A ⊓ B) = QuotientSetoidCarrier.val hC A + QuotientSetoidCarrier.val hC B := by
  obtain ⟨a, rfl⟩ := QuotientSetoidCarrier.surjectiveInProof_10 A
  obtain ⟨b, rfl⟩ := QuotientSetoidCarrier.surjectiveInProof_10 B
  exact tendsto_nhds_unique ((QuotientSetoidCarrier.tendstoGtAtTop_8 hC (a ⊔ b)).add (QuotientSetoidCarrier.tendstoGtAtTop_8 hC (a ⊓ b)))
    (((QuotientSetoidCarrier.tendstoGtAtTop_8 hC a).add (QuotientSetoidCarrier.tendstoGtAtTop_8 hC b)).congr fun i => (RealValuedLattice.val_sup_add_val_inf (a i) (b i)).symm)

theorem QuotientSetoidCarrier.strict : StrictMono (QuotientSetoidCarrier.val hC) := by
  intro A B hAB
  obtain ⟨a, rfl⟩ := QuotientSetoidCarrier.surjectiveInProof_10 A
  obtain ⟨b, rfl⟩ := QuotientSetoidCarrier.surjectiveInProof_10 B
  have hb : QuotientSetoidCarrier.mk 𝒰 (a ⊔ b) = QuotientSetoidCarrier.mk 𝒰 b := sup_eq_right.2 hAB.le
  rw [← hb] at hAB ⊢
  have hd : Tendsto (fun i => rankDistance (a i) ((a ⊔ b) i)) 𝒰 (𝓝 (QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a ⊔ b)) - QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 a))) :=
    ((QuotientSetoidCarrier.tendstoGtAtTop_8 hC (a ⊔ b)).sub (QuotientSetoidCarrier.tendstoGtAtTop_8 hC a)).congr fun i => (subIdentity_3 le_sup_left).symm
  refine sub_pos.1 ((ge_of_tendsto' hd fun _ => valueNonneg_8 ..).lt_of_ne fun h => hAB.ne (QuotientSetoidCarrier.finsuppEqS.2 ?_))
  rwa [← h] at hd

theorem QuotientSetoidCarrier.up (A : ℕ → QuotientSetoidCarrier 𝒰 L) (hA : Monotone A) (hb : BddAbove (Set.range fun n => QuotientSetoidCarrier.val hC (A n))) :
    ∃ B, (∀ n, A n ≤ B) ∧ Tendsto (fun n => QuotientSetoidCarrier.val hC (A n)) atTop (𝓝 (QuotientSetoidCarrier.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := QuotientSetoidCarrier.monotoneIdentity_4 hA
  obtain rfl : A = fun n => QuotientSetoidCarrier.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hvImpl⟩ := filterLeAdd_3 ha (fun n => QuotientSetoidCarrier.tendstoGtAtTop_8 hC (a n)) (le_ciSup hb)
  have hle : ∀ n, QuotientSetoidCarrier.mk 𝒰 (a n) ≤ QuotientSetoidCarrier.mk 𝒰 b := fun n => QuotientSetoidCarrier.supEqRightMonoLe (hab n)
  refine ⟨QuotientSetoidCarrier.mk 𝒰 b, hle, ?_⟩
  suffices h : QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 b) = ⨆ n, QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciSup ((QuotientSetoidCarrier.strict hC).monotone.comp hA) hb
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) (ciSup_le fun n => (QuotientSetoidCarrier.strict hC).monotone (hle n))
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (le_of_tendsto (QuotientSetoidCarrier.tendstoGtAtTop_8 hC b) (hvImpl k)).trans (add_le_add_right hk.le _)

theorem QuotientSetoidCarrier.transitionMapImpl (A : ℕ → QuotientSetoidCarrier 𝒰 L) (hA : Antitone A) (hb : BddBelow (Set.range fun n => QuotientSetoidCarrier.val hC (A n))) :
    ∃ B, (∀ n, B ≤ A n) ∧ Tendsto (fun n => QuotientSetoidCarrier.val hC (A n)) atTop (𝓝 (QuotientSetoidCarrier.val hC B)) := by
  obtain ⟨a, ha, hr⟩ := QuotientSetoidCarrier.antitoneIdentity hA
  obtain rfl : A = fun n => QuotientSetoidCarrier.mk 𝒰 (a n) := funext fun n => (hr n).symm
  obtain ⟨b, hab, hvImpl⟩ := filterBound ha (fun n => QuotientSetoidCarrier.tendstoGtAtTop_8 hC (a n)) (ciInf_le hb)
  have hle : ∀ n, QuotientSetoidCarrier.mk 𝒰 b ≤ QuotientSetoidCarrier.mk 𝒰 (a n) := fun n => QuotientSetoidCarrier.supEqRightMonoLe (hab n)
  refine ⟨QuotientSetoidCarrier.mk 𝒰 b, hle, ?_⟩
  suffices h : QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 b) = ⨅ n, QuotientSetoidCarrier.val hC (QuotientSetoidCarrier.mk 𝒰 (a n)) from
    h ▸ tendsto_atTop_ciInf ((QuotientSetoidCarrier.strict hC).monotone.comp_antitone hA) hb
  refine le_antisymm (le_ciInf fun n => (QuotientSetoidCarrier.strict hC).monotone (hle n)) (le_of_forall_sub_le fun ε hε => ?_)
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  exact (sub_le_sub_left hk.le _).trans (ge_of_tendsto (QuotientSetoidCarrier.tendstoGtAtTop_8 hC b) (hvImpl k))

@[reducible] def QuotientSetoidCarrier.subInProof_125 : RealValuedLattice (QuotientSetoidCarrier 𝒰 L) where
  val := QuotientSetoidCarrier.val hC
  val_sup_add_val_inf := QuotientSetoidCarrier.cNePow hC
  strict := QuotientSetoidCarrier.strict hC
  up := QuotientSetoidCarrier.up hC
  down := QuotientSetoidCarrier.transitionMapImpl hC

theorem QuotientSetoidCarrier.valInProof_2 : QuotientSetoidCarrier.val hC ⊥ = 0 :=
  subEqZeroAbsNonposIffGt (tendsto_const_nhds.congr fun _ => CompleteRankLattice.val_bot.symm)

@[reducible] def QuotientSetoidCarrier.strictInProof : CompleteRankLattice (QuotientSetoidCarrier 𝒰 L) := @CompleteRankLattice.sSupSInf _ _ _ (QuotientSetoidCarrier.subInProof_125 hC) (QuotientSetoidCarrier.valInProof_2 hC)

end ArithmeticProofFramework.LatticeInfCommTheory
