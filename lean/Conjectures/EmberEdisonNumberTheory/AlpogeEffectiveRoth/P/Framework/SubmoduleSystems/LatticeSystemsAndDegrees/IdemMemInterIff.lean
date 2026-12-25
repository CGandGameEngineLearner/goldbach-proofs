module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.SL2Representations.StepHz
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.EmbeddingsAndLimits.DerivationIntermediateFieldCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.SubmoduleSystems.LatticeSystemsAndDegrees.SIdentity

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I : Type} [Fintype I]

def analyticAtIdentity (S : M.Sub Unit) : Submodule K M.W := S.1.comap (LinearMap.pi fun _ => LinearMap.id)
theorem iffIffSub_4 {S : M.Sub Unit} {w : M.W} : w ∈ analyticAtIdentity S ↔ (fun _ : Unit => w) ∈ S.1 := Iff.rfl
theorem uLeV {S T : M.Sub Unit} (h : ∀ w ∈ analyticAtIdentity S, w ∈ analyticAtIdentity T) : S ≤ T := fun x hx => h (x ()) hx
theorem hALe {S T : M.Sub Unit} (h : S ≤ T) {w : M.W} (hw : w ∈ analyticAtIdentity S) : w ∈ analyticAtIdentity T := h hw
theorem wMemSub (w : M.W) : w ∈ analyticAtIdentity (⊤ : M.Sub Unit) := trivial
theorem subIff_11 {w : M.W} : w ∈ analyticAtIdentity (⊥ : M.Sub Unit) ↔ w = 0 :=
  ⟨fun h => congrFun (SubmoduleSystem.Sub.subIff_3.1 h) (), fun h => SubmoduleSystem.Sub.subIff_3.2 (funext fun _ => h)⟩
theorem iffIffAddIff {S T : M.Sub Unit} {w : M.W} : w ∈ analyticAtIdentity (S ⊓ T) ↔ w ∈ analyticAtIdentity S ∧ w ∈ analyticAtIdentity T := Iff.rfl
theorem addIff_6 {S T : M.Sub Unit} {w : M.W} : w ∈ analyticAtIdentity (S ⊔ T) ↔ ∃ u ∈ analyticAtIdentity S, ∃ v ∈ analyticAtIdentity T, u + v = w := by
  refine ⟨fun h => ?_, fun ⟨u, hu, v, hvImpl, e⟩ => SubmoduleSystem.Sub.addIff_3.2 ⟨_, hu, _, hvImpl, funext fun _ => e⟩⟩
  obtain ⟨u, hu, v, hvImpl, e⟩ := SubmoduleSystem.Sub.addIff_3.1 h
  exact ⟨u (), hu, v (), hvImpl, congrFun e ()⟩
theorem supLeT {J : Type} {s : Finset J} {A : J → M.Sub Unit} {T : Submodule K M.W}
    (h : ∀ j ∈ s, analyticAtIdentity (A j) ≤ T) : analyticAtIdentity (s.sup A) ≤ T := by
  refine Finset.sup_induction (p := fun S => analyticAtIdentity S ≤ T) (fun w hw => ?_) (fun S hS S' hS' w hw => ?_) h
  · rw [subIff_11.1 hw]; exact T.zero_mem
  · obtain ⟨u, hu, v, hvImpl, rfl⟩ := addIff_6.1 hw
    exact T.add_mem (hS hu) (hS' hvImpl)
theorem uIdentity (S : M.Sub Unit) : piSubspace (fun _ : Unit => S) = S :=
  SubmoduleSystem.Sub.ext fun x => (iffEquivIdentity _ x).trans ⟨fun h => h (), fun h _ => h⟩
theorem submoduleSystemIff_5 {u : M.toSubmoduleSystem.subalgebraEnd} (hu : u * u = u) {w : M.W} :
    w ∈ analyticAtIdentity (SubmoduleSystem.Sub.subInProof_3 u ⊤) ↔ u.1 w = w := by
  have idem : ∀ w, u.1 (u.1 w) = u.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hu) w
  refine ⟨?_, fun h => ⟨fun _ => w, trivial, funext fun _ => h⟩⟩
  rintro ⟨x, -, e⟩
  rw [← show u.1 (x ()) = w from congrFun e (), idem]

macro "tiles" : tactic => `(tactic| (intros; simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_compl_iff,
  Set.mem_univ, Pi.neg_apply, true_and] at *; omega))

structure SubalgebraEndIdemSupportIdentityData_3 (M : FiniteMassSubmoduleSystem.{0} K) (I : Type) [Fintype I] where
  pr : I → M.toSubmoduleSystem.subalgebraEnd
  idem : ∀ k, pr k * pr k = pr k
  supportIdentity : ∀ k l, k ≠ l → pr k * pr l = 0
  sum : ∑ k, pr k = 1

namespace SubalgebraEndIdemSupportIdentityData_3
variable (F : SubalgebraEndIdemSupportIdentityData_3 M I) {A B : Set I} {w : M.W}
open Classical in
def P (A : Set I) : M.toSubmoduleSystem.subalgebraEnd := ∑ k, if k ∈ A then F.pr k else 0
def p (A : Set I) : M.W →ₗ[K] M.W := (F.P A).1
def E (A : Set I) : M.Sub Unit := SubmoduleSystem.Sub.subInProof_3 (F.P A) ⊤

theorem mulEqInter_2 (A B : Set I) : F.P A * F.P B = F.P (A ∩ B) := by
  classical
  simp only [P, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Finset.sum_eq_single k (fun l _ hl => by split_ifs <;> simp [F.supportIdentity k l hl.symm]) (by simp)]
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB, F.idem]
theorem univEqOne_5 : F.P Set.univ = 1 := by simp [P, F.sum]
theorem emptyEqZero_5 : F.P ∅ = 0 := by simp [P]
theorem addIdentity_488 (A B : Set I) : F.P (A ∩ B) + F.P (A ∩ Bᶜ) = F.P A := by
  simp only [P, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> by_cases hB : k ∈ B <;> simp [hA, hB]
theorem sumEqInter {J : Type} (h : I → J) (s : Finset J) (A : Set I) :
    ∑ m ∈ s, F.P (A ∩ {k | h k = m}) = F.P (A ∩ {k | h k ∈ s}) := by
  classical
  simp only [P]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  by_cases hA : k ∈ A <;> simp [hA]

theorem interIdentity (A B : Set I) (w : M.W) : F.p A (F.p B w) = F.p (A ∩ B) w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.mulEqInter_2 A B)) w
theorem univEqW (w : M.W) : F.p Set.univ w = w := by rw [p, univEqOne_5]; rfl
theorem emptyEqZero_3 (w : M.W) : F.p ∅ w = 0 := by rw [p, emptyEqZero_5]; rfl
theorem addIdentity_164 (A B : Set I) (w : M.W) : F.p (A ∩ B) w + F.p (A ∩ Bᶜ) w = F.p A w :=
  LinearMap.congr_fun (congrArg Subtype.val (F.addIdentity_488 A B)) w
theorem univIdentity_11 {J : Type} [DecidableEq J] (h : I → J) (A : Set I) (w : M.W) :
    ∑ m ∈ Finset.univ.image h, F.p (A ∩ {k | h k = m}) w = F.p A w := by
  have := LinearMap.congr_fun (congrArg Subtype.val (F.sumEqInter h (Finset.univ.image h) A)) w
  simpa [p] using this
theorem stepIff : w ∈ analyticAtIdentity (F.E A) ↔ F.p A w = w := submoduleSystemIff_5 (by rw [mulEqInter_2, Set.inter_self])
theorem zModMembership (A : Set I) (w : M.W) : F.p A w ∈ analyticAtIdentity (F.E A) := by rw [stepIff, interIdentity, Set.inter_self]
variable {F}
theorem stepIffInterIdentityEq (hw : w ∈ analyticAtIdentity (F.E A)) {B B' : Set I} (h : ∀ k ∈ A, k ∈ B ↔ k ∈ B') : F.p B w = F.p B' w := by
  rw [← F.stepIff.1 hw, interIdentity, interIdentity]
  congr 2
  ext k
  exact and_congr_left (h k)
theorem valueEqZero_53 (hw : w ∈ analyticAtIdentity (F.E A)) (h : ∀ k ∈ A, k ∉ B) : F.p B w = 0 :=
  (stepIffInterIdentityEq hw fun k hk => iff_of_false (h k hk) (Set.notMem_empty k)).trans (F.emptyEqZero_3 w)
theorem wIdentity_16 (hw : w ∈ analyticAtIdentity (F.E A)) (h : ∀ k ∈ A, k ∈ B) : F.p B w = w :=
  (stepIffInterIdentityEq hw fun k hk => iff_of_true (h k hk) hk).trans (F.stepIff.1 hw)
theorem stepIffWIdentityLe (h : A ⊆ B) : F.E A ≤ F.E B := uLeV fun _ hw => F.stepIff.2 (wIdentity_16 hw h)
theorem stepIffInterIdentityMem (hw : w ∈ analyticAtIdentity (F.E A)) {B C : Set I} (h : ∀ k ∈ A, k ∈ B → k ∈ C) : F.p B w ∈ analyticAtIdentity (F.E C) := by
  rw [← F.stepIff.1 hw, interIdentity]
  have hsub : B ∩ A ⊆ C := fun k hk => h k hk.2 hk.1
  exact hALe (stepIffWIdentityLe hsub) (F.zModMembership _ w)
theorem wMembership_4 (hw : w ∈ analyticAtIdentity (F.E A)) (h0 : F.p B w = 0) {C : Set I} (h : ∀ k ∈ A, k ∉ B → k ∈ C) :
    w ∈ analyticAtIdentity (F.E C) := by
  have e := F.addIdentity_164 Set.univ B w
  rw [Set.univ_inter, Set.univ_inter, h0, zero_add, univEqW] at e
  exact e ▸ stepIffInterIdentityMem hw h
variable (F)
theorem univEqTop_2 : F.E Set.univ = ⊤ := top_unique (uLeV fun w _ => F.stepIff.2 (F.univEqW w))
theorem emptyEqBot_3 : F.E ∅ = ⊥ := bot_unique (uLeV fun w hw => subIff_11.2 ((F.stepIff.1 hw).symm.trans (F.emptyEqZero_3 w)))
theorem interIdentity_2 (A B : Set I) : F.E (A ∩ B) = F.E A ⊓ F.E B :=
  le_antisymm (le_inf (stepIffWIdentityLe Set.inter_subset_left) (stepIffWIdentityLe Set.inter_subset_right))
    (uLeV fun w hw => by rw [stepIff, ← interIdentity, F.stepIff.1 hw.2, F.stepIff.1 hw.1])
theorem unionIdentity_12 (A B : Set I) : F.E (A ∪ B) = F.E A ⊔ F.E B := by
  refine le_antisymm (uLeV fun w hw => ?_)
    (sup_le (stepIffWIdentityLe Set.subset_union_left) (stepIffWIdentityLe Set.subset_union_right))
  refine addIff_6.2 ⟨_, stepIffInterIdentityMem hw (B := Set.univ ∩ A) fun k _ h => h.2,
    _, stepIffInterIdentityMem hw (B := Set.univ ∩ Aᶜ) fun k hk h => hk.resolve_left h.2, ?_⟩
  rw [addIdentity_164, univEqW]
theorem topIdentity_20 (h : ∀ k, k ∈ A) : F.E A = ⊤ := by rw [Set.eq_univ_of_forall h, univEqTop_2]
theorem botIdentity_26 (h : ∀ k, k ∉ A) : F.E A = ⊥ := by rw [Set.eq_empty_of_forall_notMem h, emptyEqBot_3]
theorem isComplInProof (A : Set I) : IsCompl (F.E A) (F.E Aᶜ) :=
  ⟨disjoint_iff.2 (by rw [← interIdentity_2, Set.inter_compl_self, emptyEqBot_3]),
    codisjoint_iff.2 (by rw [← unionIdentity_12, Set.union_compl_self, univEqTop_2])⟩
theorem interIdentityUnionIdentity (A B : Set I) : LowOrbitRangeActionData (F.E A) (F.E Aᶜ) (F.E B) := by
  rw [LowOrbitRangeActionData, ← interIdentity_2, ← interIdentity_2, ← unionIdentity_12, Set.inter_union_compl]
theorem unionLeAdd (A B : Set I) : val (F.E (A ∪ B)) ≤ val (F.E A) + val (F.E B) := by
  rw [unionIdentity_12]
  linarith [RealValuedLattice.val_sup_add_val_inf (F.E A) (F.E B), CompleteRankLattice.padicValRatNonneg (F.E A ⊓ F.E B)]
theorem interEqSub (h : B ⊆ A) : val (F.E (A ∩ Bᶜ)) = val (F.E A) - val (F.E B) := by
  have hbot : F.E ((A ∩ Bᶜ) ∩ B) = ⊥ :=
    F.botIdentity_26 (A := (A ∩ Bᶜ) ∩ B) fun _ hk => hk.1.2 hk.2
  have hUnion : (A ∩ Bᶜ) ∪ B = A := by
    rw [Set.union_comm]
    exact Set.union_sdiff_cancel h
  have e := RealValuedLattice.val_sup_add_val_inf (F.E (A ∩ Bᶜ)) (F.E B)
  rw [← unionIdentity_12, ← interIdentity_2, hbot, CompleteRankLattice.val_bot, hUnion] at e
  linarith
theorem ackBound_10 {S : M.Sub Unit} (h : ∀ k ∈ A, F.E {k} ≤ S) : F.E A ≤ S := by
  classical
  refine uLeV fun w hw => ?_
  rw [← F.stepIff.1 hw, ← F.univIdentity_11 id]
  refine Submodule.sum_mem _ fun k _ => ?_
  by_cases hk : k ∈ A
  · have hsub : A ∩ {l | id l = k} ⊆ ({k} : Set I) := fun _ hl => hl.2
    exact hALe ((stepIffWIdentityLe hsub).trans (h k hk)) (F.zModMembership _ w)
  · rw [Set.eq_empty_of_forall_notMem (s := A ∩ {l | id l = k}) fun l hl => hk ((show l = k from hl.2) ▸ hl.1), emptyEqZero_3]
    exact Submodule.zero_mem _

def InlCondition (c : BinaryForms.TopIntSmulSubData M) (f : I → ℤ) : Prop :=
  ∀ a : ℝ, c.z.step a = F.E {k | a ≤ f k} ∧ c.z'.step a = F.E {k | a ≤ -f k}

theorem readGt_4 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : IsL2Filtration fun a : ℝ => F.E {k | a ≤ f k} := by
  refine IsL2Filtration.lowInt (fun a b h => stepIffWIdentityLe fun k hk => h.trans hk) (fun a => ?_) ⟨-R, F.topIdentity_20 fun k => ?_⟩
    ⟨R + 1, F.botIdentity_26 fun k hk => ?_⟩
  · refine ⟨a - (⌈a⌉ - 1), by linarith [Int.ceil_lt_add_one a], fun s hs => congrArg F.E (Set.ext fun k => ?_)⟩
    have : ⌈s⌉ = ⌈a⌉ := Int.ceil_eq_iff.2 ⟨by linarith [hs.1], hs.2.trans (Int.le_ceil a)⟩
    simp only [Set.mem_ofPred_eq, ← Int.ceil_le, this]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem readGt_5 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : IsIntegerStepWithin (F.readGt_4 hf).toL2Filtration R := by
  refine ⟨fun a => congrArg F.E (Set.ext fun k => ?_), F.topIdentity_20 fun k => ?_, F.botIdentity_26 fun k hk => ?_⟩
  · simp only [Set.mem_ofPred_eq, Int.cast_le, Int.ceil_le]
  · exact_mod_cast (abs_le.1 (hf k)).1
  · have : (R : ℤ) + 1 ≤ f k := by exact_mod_cast hk
    linarith [(abs_le.1 (hf k)).2]
theorem idealBound_2 {f : I → ℤ} {R : ℕ} (hf : ∀ k, |f k| ≤ R) : ∃ c : BinaryForms.TopIntSmulSubData M, c.R = R ∧ F.InlCondition c f := by
  have hf' : ∀ k, |(-f) k| ≤ R := fun k => by simpa using hf k
  refine ⟨⟨_, (F.readGt_4 hf').toL2Filtration, R, ?_, F.readGt_5 hf⟩, rfl, fun a => ⟨rfl, by simp⟩⟩
  refine L2Filtration.ext (funext fun a => ?_)
  rw [((F.readGt_5 hf).box (F.readGt_5 hf')).1, (F.readGt_5 hf).stepEqIcc (F.readGt_5 hf'),
    L2Filtration.stepEqBot]
  simp only [IsL2Filtration.stepEqApp, ← interIdentity_2]
  split_ifs with ha
  · refine top_unique (F.univEqTop_2 ▸ F.ackBound_10 fun k _ => le_iSup_of_le (f k) (stepIffWIdentityLe ?_))
    rintro l rfl
    have : ⌈a⌉ ≤ 0 := Int.ceil_le.2 (by simpa using ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply]
    omega
  · refine bot_unique (iSup_le fun n => (F.botIdentity_26 fun k hk => ?_).le)
    have : 0 < ⌈a⌉ := Int.ceil_pos.2 (not_le.1 ha)
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Int.cast_le, Pi.neg_apply] at hk
    omega
theorem ptsLeEval (f : I → ℤ) : ∃ R : ℕ, ∀ k, |f k| ≤ R := by
  obtain ⟨b, hb⟩ := (Set.finite_range fun k => (f k).natAbs).bddAbove
  exact ⟨b, fun k => by rw [← Int.natCast_natAbs]; exact_mod_cast hb ⟨k, rfl⟩⟩
theorem existsSupportMonomialInlCondition (f : I → ℤ) : ∃ c : BinaryForms.TopIntSmulSubData M, F.InlCondition c f :=
  (ptsLeEval f).elim fun _ h => (F.idealBound_2 h).imp fun _ => And.right
end SubalgebraEndIdemSupportIdentityData_3
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
