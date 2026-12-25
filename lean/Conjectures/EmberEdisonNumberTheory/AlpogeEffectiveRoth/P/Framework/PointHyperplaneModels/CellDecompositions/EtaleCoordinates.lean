module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.TilesHz
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.PointHyperplaneModels.CellDecompositions.IcoGe

@[expose] public section

open Filter Topology
open scoped NNReal BigOperators
noncomputable section
namespace ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
open RadialMetricAction BinaryForms
variable {K : Type} [Field K] {M : FiniteMassSubmoduleSystem.{0} K} {I J : Type} [Fintype I] [Fintype J]

theorem iffSubSubalgebraEnd {S : M.Sub Unit} {u : Module.End K M.W} : S.DerivationIntermediateFieldCondition u ↔ ∀ w ∈ analyticAtIdentity S, u w ∈ analyticAtIdentity S :=
  ⟨fun h _ hw => h _ hw, fun h x hx => h (x ()) hx⟩
theorem iffSubEnd {ι : Type} [Fintype ι] {S : M.Sub ι} {u : M.toSubmoduleSystem.subalgebraEnd} : S.DerivationIntermediateFieldCondition u.1 ↔ S.subInProof_3 u ≤ S :=
  ⟨fun h _ ⟨x, hx, e⟩ => e ▸ h x hx, fun h x hx => h ⟨x, hx, rfl⟩⟩
theorem iffSubIffInfEqBot {P N : M.Sub Unit} {q : Module.End K M.W} (hP : ∀ w, w ∈ analyticAtIdentity P ↔ q w = w)
    (hq : ∀ w, q w ∈ analyticAtIdentity P) (h : IsCompl P N) (hN : N.DerivationIntermediateFieldCondition q) (w : M.W) : w ∈ analyticAtIdentity N ↔ q w = 0 := by
  have zero : ∀ w ∈ analyticAtIdentity N, q w = 0 := fun w hw => subIff_11.1 (h.inf_eq_bot ▸ ⟨hq w, iffSubSubalgebraEnd.1 hN w hw⟩)
  refine ⟨zero w, fun h0 => ?_⟩
  obtain ⟨u, hu, v, hvImpl, rfl⟩ := addIff_6.1 (h.sup_eq_top ▸ wMemSub w)
  rw [map_add, zero v hvImpl, (hP u).1 hu, add_zero] at h0
  rwa [h0, zero_add]
theorem commuteInProof_32 {P N : M.Sub Unit} {q u : M.toSubmoduleSystem.subalgebraEnd} (hq : q * q = q)
    (hP : ∀ w, w ∈ analyticAtIdentity P ↔ q.1 w = w) (hN : ∀ w, w ∈ analyticAtIdentity N ↔ q.1 w = 0) (h : P.DerivationIntermediateFieldCondition u.1) (h' : N.DerivationIntermediateFieldCondition u.1) :
    Commute u q := by
  have idem : ∀ w, q.1 (q.1 w) = q.1 w := fun w => LinearMap.congr_fun (congrArg Subtype.val hq) w
  refine Subtype.ext (LinearMap.ext fun w => ?_)
  have h₁ := (hP _).1 (iffSubSubalgebraEnd.1 h _ ((hP _).2 (idem w)))
  have h₂ := (hN _).1 (iffSubSubalgebraEnd.1 h' (w - q.1 w) ((hN _).2 (by rw [map_sub, idem, sub_self])))
  rw [map_sub, map_sub, h₁, sub_eq_zero] at h₂
  exact h₂.symm
theorem isComplStep (c : BinaryForms.TopIntSmulSubData M) (n : ℤ) : IsCompl (c.z.step (n + 1 : ℤ)) (c.z'.step (-n : ℤ)) := by
  have box := c.int.stepEqIcc c.isIntegralIff
  rw [c.topInProof] at box
  constructor
  · have := box 1
    rw [L2Filtration.stepEqBot, ite_eq_right (by norm_num)] at this
    refine disjoint_iff.2 (bot_unique (this ▸ le_iSup_of_le (n + 1) (le_of_eq ?_)))
    congr 3; ring
  · have := box 0
    rw [L2Filtration.stepEqBot, ite_eq_left (by norm_num)] at this
    refine codisjoint_iff.2 (top_unique (this ▸ iSup_le fun a => ?_))
    rcases le_or_gt (n + 1) a with h | h
    · exact inf_le_left.trans ((c.z.anti (Int.cast_le.2 h)).trans le_sup_left)
    · exact inf_le_right.trans ((c.z'.anti (Int.cast_le.2 (by omega))).trans le_sup_right)

namespace SubalgebraEndIdemSupportIdentityData_3
theorem inlCondition_5 (F : SubalgebraEndIdemSupportIdentityData_3 M I) {c : BinaryForms.TopIntSmulSubData M} {f : I → ℤ} (hz : ∀ n : ℤ, c.z.step n = F.E {k | n ≤ f k})
    (hz' : ∀ a A, (c.z'.step a).DerivationIntermediateFieldCondition (F.p A)) : F.InlCondition c f := fun a => by
  constructor
  · rw [c.int.1, hz]; simp only [Int.ceil_le]
  · rw [c.isIntegralIff.1]
    have h := isComplStep c (-⌈a⌉)
    rw [hz, neg_neg] at h
    have e := iffSubIffInfEqBot (fun _ => F.stepIff) (F.zModMembership _) h (hz' _ _)
    have le : ∀ k, a ≤ -f k ↔ ⌈a⌉ ≤ -f k := fun k => by rw [Int.ceil_le, Int.cast_neg]
    simp only [le]
    exact le_antisymm (uLeV fun w hw => wMembership_4 (F.stepIff.2 (F.univEqW w)) ((e w).1 hw) (by tiles))
      (uLeV fun w hw => (e w).2 (valueEqZero_53 hw (by tiles)))
theorem sIdentity_37 (F : SubalgebraEndIdemSupportIdentityData_3 M I) {S : M.Sub Unit} {m : I → ℤ} (hS : F.finrankIdentityLowRange m S) {A : ℤ → Set I}
    (h : ∀ k, S ⊓ F.E {l | m l = m k} = F.E (A (m k)) ⊓ F.E {l | m l = m k}) : S = F.E {k | k ∈ A (m k)} := by
  refine le_antisymm (uLeV fun w hw => ?_) (F.ackBound_10 fun k hk => le_trans ?_ ((h k).ge.trans inf_le_left))
  · rw [← F.univEqW w, ← F.univIdentity_11 m]
    refine Submodule.sum_mem _ fun n hn => ?_
    obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hn
    rw [Set.univ_inter]
    have : F.p {l | m l = m k} w ∈ analyticAtIdentity (S ⊓ F.E {l | m l = m k}) := ⟨hS _ w hw, F.zModMembership _ w⟩
    rw [h, ← interIdentity_2] at this
    exact hALe (stepIffWIdentityLe fun l hl => by rw [Set.mem_ofPred_eq, show m l = m k from hl.2]; exact hl.1) this
  · exact le_inf (stepIffWIdentityLe (Set.singleton_subset_iff.2 hk)) (stepIffWIdentityLe (Set.singleton_subset_iff.2 rfl))
theorem addSubmonoidClassCoeFinsetSum (F : SubalgebraEndIdemSupportIdentityData_3 M I) {S : M.Sub Unit} (h : ∀ k, S.DerivationIntermediateFieldCondition (F.pr k).1) (A : Set I) : S.DerivationIntermediateFieldCondition (F.p A) := by
  refine iffSubSubalgebraEnd.2 fun w hw => ?_
  simp only [p, P, AddSubmonoidClass.coe_finsetSum, LinearMap.sum_apply]
  refine Submodule.sum_mem _ fun k _ => ?_
  split_ifs
  exacts [iffSubSubalgebraEnd.1 (h k) w hw, Submodule.zero_mem _]
theorem sumEqSingleIteEqLeftEq (F : SubalgebraEndIdemSupportIdentityData_3 M I) (k : I) : F.P {k} = F.pr k := by
  rw [P, Finset.sum_eq_single k (fun l _ hl => by simp [hl]) (by simp), ite_eq_left (Set.mem_singleton k)]

def inlMemInr (F : SubalgebraEndIdemSupportIdentityData_3 M I) (G : SubalgebraEndIdemSupportIdentityData_3 M J) (h : ∀ k l, Commute (F.pr k) (G.pr l)) : SubalgebraEndIdemSupportIdentityData_3 M (I × J) where
  pr q := F.pr q.1 * G.pr q.2
  idem q := by rw [(h q.1 q.2).symm.mul_mul_mul_comm, F.idem, G.idem]
  supportIdentity q q' hq := by
    rw [(h q'.1 q.2).symm.mul_mul_mul_comm]
    by_cases e : q.1 = q'.1
    · rw [G.supportIdentity _ _ fun e' => hq (Prod.ext e e'), mul_zero]
    · rw [F.supportIdentity _ _ e, zero_mul]
  sum := by rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, F.sum, G.sum, one_mul]
theorem sumProdTypeMemOfPredEqMem (F : SubalgebraEndIdemSupportIdentityData_3 M I) (G : SubalgebraEndIdemSupportIdentityData_3 M J) (h) (A : Set I) : (F.inlMemInr G h).P {q | q.1 ∈ A} = F.P A := by
  simp only [P, inlMemInr, Fintype.sum_prod_type, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.mul_sum, G.sum]
theorem sumProdTypeRightMemOfPredEqMem (F : SubalgebraEndIdemSupportIdentityData_3 M I) (G : SubalgebraEndIdemSupportIdentityData_3 M J) (h) (B : Set J) : (F.inlMemInr G h).P {q | q.2 ∈ B} = G.P B := by
  simp only [P, inlMemInr, Fintype.sum_prod_type_right, Set.mem_ofPred_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> simp [← Finset.sum_mul, F.sum]

def idemMulSub (Q : ℕ → M.toSubmoduleSystem.subalgebraEnd) (n : ℕ) (h₀ : Q 0 = 1) (hn : Q n = 0) (mul : ∀ i j, Q i * Q j = Q (max i j)) :
    SubalgebraEndIdemSupportIdentityData_3 M (Fin n) where
  pr i := Q i - Q (i + 1)
  idem i := by simp [mul_sub, sub_mul, mul]
  supportIdentity i j h := by
    simp only [mul_sub, sub_mul, mul]
    rcases (Fin.val_ne_of_ne h).lt_or_gt with h | h
    · rw [max_eq_right h.le, max_eq_right h, max_eq_right (by omega), max_eq_right (by omega)]; simp
    · rw [max_eq_left h.le, max_eq_left (by omega), max_eq_left h, max_eq_left (by omega)]; simp
  sum := by rw [Fin.sum_univ_eq_sum_range (fun i => Q i - Q (i + 1)), Finset.sum_range_sub', h₀, hn, sub_zero]
theorem memOfPredEqLeDefLe (Q : ℕ → M.toSubmoduleSystem.subalgebraEnd) (n : ℕ) (h₀ hn mul) (k : Fin n) :
    (idemMulSub Q n h₀ hn mul).P {i | k ≤ i} = Q k := by
  simp only [P, idemMulSub, Set.mem_ofPred_eq, Fin.le_def]
  have := Fin.sum_univ_eq_sum_range (fun i => if (k : ℕ) ≤ i then Q i - Q (i + 1) else 0) n
  rw [← Finset.sum_filter (s := Finset.range n),
    show (Finset.range n).filter ((k : ℕ) ≤ ·) = Finset.Ico (k : ℕ) n by ext; simp [and_comm],
    Finset.sum_Ico_eq_sub _ k.2.le, Finset.sum_range_sub', Finset.sum_range_sub', hn] at this
  convert this using 1
  abel
end SubalgebraEndIdemSupportIdentityData_3

theorem pderivEqAeval (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : L2Filtration.IsOpposite α α') (t : ℝ) :
    ∃ (q : M.toSubmoduleSystem.subalgebraEnd) (y : M.F), q * q = q ∧ (∀ w, w ∈ analyticAtIdentity (α.step t) ↔ q.1 w = w) ∧
      (∀ w, w ∈ analyticAtIdentity (y.step 0) ↔ q.1 w = 0) ∧ L2Filtration.PairingsCancelOnSteps α α' y ∧
      (∀ u u', L2Filtration.IsOpposite u u' → L2Filtration.PairingsCancelOnSteps u u' α → L2Filtration.PairingsCancelOnSteps u u' α' → L2Filtration.PairingsCancelOnSteps u u' y) ∧
      ∀ x, L2Filtration.PairingsCancelOnSteps α α' x → ∀ b, (x.step b).DerivationIntermediateFieldCondition q.1 := by
  let c := supportMonomial_3 p h 0 (1 - t) 1
  obtain ⟨π, idem, -, -, im, -, -, keep⟩ := c.iccIff
  have st : ∀ x, L2Filtration.PairingsCancelOnSteps α α' x → ∀ b, (x.step b).DerivationIntermediateFieldCondition (π 1).1 := fun x hx b =>
    iffSubEnd.2 ((keep _).1 (supportMonomial_5 h 0 (1 - t) 1 hx b) 1)
  have hR : c.R = 1 := (cellIff h (powNeZero_3 p 0) (1 - t) (1 * p ^ 0)).choose_spec.1.trans (by simp)
  have z₁ : c.z.step (0 + 1 : ℤ) = α.step t := by
    rw [supportMonomialEqZIdentity, roundedTruncation, L2Filtration.inlBoundEqStep, L2Filtration.stepIdentity, ite_eq_right (by norm_num), ite_eq_left (by norm_num)]
    simp
  have low := c.isIntegralIff.2.1
  have hP : ∀ w, w ∈ analyticAtIdentity (α.step t) ↔ (π 1).1 w = w := fun w => by
    rw [← submoduleSystemIff_5 (idem 1), im, ← z₁, show c.z'.step (-(1 : ℤ)) = ⊤ by simpa [hR] using low]
    simp
  have compl := isComplStep c 0
  rw [z₁, neg_zero, Int.cast_zero] at compl
  exact ⟨π 1, c.z', idem 1, hP, iffSubIffInfEqBot hP (fun w => (hP _).2 (LinearMap.congr_fun
    (congrArg Subtype.val (idem 1)) w)) compl (st _ (supportMonomial_6 h 0 (1 - t) 1).2 0), (supportMonomial_6 h 0 (1 - t) 1).2,
    fun u u' hu h₁ h₂ => (supportMonomial_15 h 0 (1 - t) 1 hu h₁ h₂).2, st⟩

structure EtaleCoordinates (e : BinaryForms.TopIntSmulSubData M) (α α' : M.F) (ϱ : ℕ) (Γ : Set ℝ) (I : Type) [Fintype I] extends SubalgebraEndIdemSupportIdentityData_3 M I where
  m : I → ℤ
  a : I → ℝ
  natAbsLeSubgroup : ∀ k, |m k| ≤ e.R
  invMulCancelMulInvCancMem : ∀ k, a k ∈ Set.Icc (-ϱ : ℝ) ϱ
  iteratedPreimageEqStep : ∀ k, toSubalgebraEndIdemSupportIdentityData_3.E {l | m l = m k} = iteratedPreimage e (m k)
  comapBound : ∀ n S, L2Filtration.PairingsCancelAt e.z e.z' S → S.subInProof_3 (toSubalgebraEndIdemSupportIdentityData_3.P {l | m l = n}) ≤ S
  le : ∀ s, toSubalgebraEndIdemSupportIdentityData_3.E {k | s ≤ a k} ≤ (α.truncate ϱ).step s
  good : ∀ t ∈ Γ, toSubalgebraEndIdemSupportIdentityData_3.E {k | t ≤ a k} = (α.truncate ϱ).step t
  intermediateFieldAlgebraicNumbers : ∀ x : M.F, L2Filtration.PairingsCancelOnSteps e.z e.z' x → L2Filtration.PairingsCancelOnSteps α α' x → ∀ t A, (x.step t).DerivationIntermediateFieldCondition (toSubalgebraEndIdemSupportIdentityData_3.p A)

theorem existsIccIteratedPreimage (e : BinaryForms.TopIntSmulSubData M) : ∃ F : SubalgebraEndIdemSupportIdentityData_3 M (Finset.Icc (-e.R : ℤ) e.R),
    (∀ k, F.E {k} = iteratedPreimage e k) ∧ ∀ k S, L2Filtration.PairingsCancelAt e.z e.z' S → S.DerivationIntermediateFieldCondition (F.pr k).1 := by
  obtain ⟨π, idem, supportIdentity, sum, im, -, -, keep⟩ := e.iccIff
  refine ⟨⟨fun k => π k, fun k => idem k, fun k l h => supportIdentity k l fun e => h (Subtype.ext e), ?_⟩, fun k => ?_,
    fun k S hS => iffSubEnd.2 ((keep S).1 hS k)⟩
  · rw [Finset.sum_coe_sort _ π, sum]
  · rw [SubalgebraEndIdemSupportIdentityData_3.E, SubalgebraEndIdemSupportIdentityData_3.sumEqSingleIteEqLeftEq]; exact im k

theorem existsSubalgebraEndSubmoduleSystem (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : L2Filtration.IsOpposite α α') (ϱ : ℕ) :
    ∃ q : ℝ → M.toSubmoduleSystem.subalgebraEnd, (∀ t, SubmoduleSystem.Sub.subInProof_3 (q t) ⊤ = (α.truncate ϱ).step t) ∧ (∀ t ≤ (-ϱ : ℝ), q t = 1) ∧
      (∀ s t, q s * q t = q (max s t)) ∧ (∀ x, L2Filtration.PairingsCancelOnSteps α α' x → ∀ t b, (x.step b).DerivationIntermediateFieldCondition (q t).1) ∧
      ∀ (e : BinaryForms.TopIntSmulSubData M) (u : M.toSubmoduleSystem.subalgebraEnd), L2Filtration.PairingsCancelOnSteps e.z e.z' α → L2Filtration.PairingsCancelOnSteps e.z e.z' α' →
        (∀ S, L2Filtration.PairingsCancelAt e.z e.z' S → S.DerivationIntermediateFieldCondition u.1) → ∀ t, Commute u (q t) := by
  choose q y idem im ker hy hy' st using pderivEqAeval p h
  have self : L2Filtration.PairingsCancelOnSteps α α' α := (h.sEqStep α).2 (matrixIdentitySmul h)
  have comm : ∀ s t, Commute (q s) (q t) := fun s t =>
    commuteInProof_32 (idem t) (im t) (ker t) (st s α self t) (st s _ (hy t) 0)
  have mul : ∀ s t, s ≤ t → q s * q t = q t := fun s t hst => Subtype.ext (LinearMap.ext fun w =>
    (im s _).1 (hALe (α.anti hst) ((im t _).2 (LinearMap.congr_fun (congrArg Subtype.val (idem t)) w))))
  let q' : ℝ → M.toSubmoduleSystem.subalgebraEnd := fun t => if t ≤ -ϱ then 1 else if t ≤ ϱ then q t else 0
  have cases : ∀ t, q' t = 1 ∨ q' t = q t ∨ q' t = 0 := by
    intro t
    simp only [q']
    split_ifs
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  have mul' : ∀ s t, s ≤ t → q' s * q' t = q' t ∧ q' t * q' s = q' t := fun s t hst => by
    simp only [q']
    split_ifs <;> first | (exfalso; linarith) | simp [mul s t hst, (comm t s).eq]
  refine ⟨q', fun t => ?_, fun t ht => ite_eq_left ht, fun s t => ?_, fun x hx t b => ?_, fun e u h₁ h₂ hu t => ?_⟩
  · have mulEqSub_2 := (mul' t t le_rfl).1
    refine SubmoduleSystem.Sub.ext fun x => (submoduleSystemIff_5 mulEqSub_2 (w := x ())).trans ?_
    simp only [q', L2Filtration.stepIdentity, NNReal.coe_natCast]
    split_ifs
    · exact iff_of_true rfl trivial
    · exact (im t _).symm
    · exact eq_comm.trans subIff_11.symm
  · rcases le_total s t with hst | hst
    · rw [max_eq_right hst, (mul' s t hst).1]
    · rw [max_eq_left hst, (mul' t s hst).2]
  · rcases cases t with e | e | e <;> rw [e]
    exacts [fun _ hw => hw, st t x hx b, fun _ _ => Submodule.zero_mem _]
  · rcases cases t with e' | e' | e' <;> rw [e']
    exacts [Commute.one_right u, commuteInProof_32 (idem t) (im t) (ker t) (hu _ (h₁ t))
      (hu _ (hy' t _ _ e.topInProof h₁ h₂ 0)), Commute.zero_right u]

theorem iccEqSub {q : ℝ → M.toSubmoduleSystem.subalgebraEnd} {ϱ : ℝ} (hLamBound_3 : 0 ≤ ϱ) (one : ∀ t ≤ -ϱ, q t = 1)
    (mul : ∀ s t, q s * q t = q (max s t)) {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ) ϱ).Finite) :
    ∃ (n : ℕ) (G : SubalgebraEndIdemSupportIdentityData_3 M (Fin n)) (t : Fin n → ℝ), (∀ i, t i ∈ Set.Icc (-ϱ) ϱ) ∧
      (∀ s ∈ Γ ∩ Set.Icc (-ϱ) ϱ, ∃ i, t i = s) ∧ (∀ i, G.P {j | t i ≤ t j} = q (t i)) ∧
      ∀ i, ∃ s s', G.pr i = q s - q s' ∨ G.pr i = q s := by
  classical
  obtain ⟨T, hT⟩ : ∃ T : Finset ℝ, T = insert (-ϱ) hΓ.toFinset := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t : Fin T.card ↪o ℝ, Set.range t = T := ⟨_, T.range_orderEmbOfFin rfl⟩
  have mem : ∀ i, t i ∈ Set.Icc (-ϱ) ϱ := fun i => by
    have : t i ∈ insert (-ϱ) hΓ.toFinset := hT ▸ Finset.mem_coe.1 (ht ▸ Set.mem_range_self i)
    rcases Finset.mem_insert.1 this with e | e
    · rw [e]; exact Set.left_mem_Icc.2 (neg_le_self hLamBound_3)
    · exact (hΓ.mem_toFinset.1 e).2
  have surj : ∀ s ∈ insert (-ϱ) hΓ.toFinset, ∃ i, t i = s := fun s hs =>
    show s ∈ Set.range t from ht ▸ Finset.mem_coe.2 (hT ▸ hs)
  obtain ⟨i₀, hi₀⟩ := surj _ (Finset.mem_insert_self _ _)
  let Q : ℕ → M.toSubmoduleSystem.subalgebraEnd := fun i => if h : i < T.card then q (t ⟨i, h⟩) else 0
  have hDownIdentity : ∀ i : Fin T.card, Q i = q (t i) := fun i => dite_eq_left i.2
  have hDiteEqRightIdentity : ∀ i, ¬i < T.card → Q i = 0 := fun i hi => dite_eq_right hi
  have LatticeSubmoduleCondition : Q 0 = 1 := (hDownIdentity ⟨0, i₀.pos⟩).trans (one _ (hi₀ ▸ t.monotone (Nat.zero_le _)))
  have hMulEqMax_2 : ∀ i j, Q i * Q j = Q (max i j) := fun i j => by
    by_cases hi : i < T.card
    · by_cases hj : j < T.card
      · rw [hDownIdentity ⟨i, hi⟩, hDownIdentity ⟨j, hj⟩, mul, ← t.monotone.map_max]; exact (hDownIdentity _).symm
      · rw [hDiteEqRightIdentity j hj, hDiteEqRightIdentity (max i j) (by omega), mul_zero]
    · rw [hDiteEqRightIdentity i hi, hDiteEqRightIdentity (max i j) (by omega), zero_mul]
  refine ⟨_, SubalgebraEndIdemSupportIdentityData_3.idemMulSub Q T.card LatticeSubmoduleCondition (hDiteEqRightIdentity _ (lt_irrefl _)) hMulEqMax_2, t, mem,
    fun s hs => surj s (Finset.mem_insert_of_mem (hΓ.mem_toFinset.2 hs)), fun i => ?_, fun i => ?_⟩
  · simp only [t.le_iff_le]
    rw [SubalgebraEndIdemSupportIdentityData_3.memOfPredEqLeDefLe, hDownIdentity]
  · by_cases hi : (i : ℕ) + 1 < T.card
    · exact ⟨_, _, .inl (congrArg₂ (· - ·) (hDownIdentity i) (hDownIdentity ⟨_, hi⟩))⟩
    · exact ⟨_, 0, .inr ((congrArg₂ (· - ·) (hDownIdentity i) (hDiteEqRightIdentity _ hi)).trans (sub_zero _))⟩

theorem exists_etaleChart (p : ℕ) [Fact p.Prime] {α α' : M.F} (h : L2Filtration.IsOpposite α α') (ϱ : ℕ) (e : BinaryForms.TopIntSmulSubData M)
    (h₁ : L2Filtration.PairingsCancelOnSteps e.z e.z' α) (h₂ : L2Filtration.PairingsCancelOnSteps e.z e.z' α') {Γ : Set ℝ} (hΓ : (Γ ∩ Set.Icc (-ϱ : ℝ) ϱ).Finite) :
    ∃ (I : Type) (_ : Fintype I), Nonempty (EtaleCoordinates e α α' ϱ Γ I) := by
  obtain ⟨F, hF, hF'⟩ := existsIccIteratedPreimage e
  obtain ⟨q, im, one, mul, st, comm⟩ := existsSubalgebraEndSubmoduleSystem p h ϱ
  obtain ⟨n, G, t, mem, surj, hG, hG'⟩ := iccEqSub ϱ.cast_nonneg one mul hΓ
  have hCommuteIdentity_7 : ∀ k i, Commute (F.pr k) (G.pr i) := fun k i => by
    have c := comm e _ h₁ h₂ (hF' k)
    obtain ⟨s, s', e' | e'⟩ := hG' i <;> rw [e']
    exacts [(c s).sub_right (c s'), c s]
  have left := F.sumProdTypeMemOfPredEqMem G hCommuteIdentity_7
  have right := F.sumProdTypeRightMemOfPredEqMem G hCommuteIdentity_7
  have pr : ∀ k, (F.inlMemInr G hCommuteIdentity_7).pr k = F.pr k.1 * G.pr k.2 := fun _ => rfl
  generalize F.inlMemInr G hCommuteIdentity_7 = H at left right pr
  have cut : ∀ i, H.E {k | t i ≤ t k.2} = (α.truncate ϱ).step (t i) := fun i => by
    rw [← im, ← hG, ← right]; rfl
  refine ⟨_, _, ⟨⟨H, fun k => k.1, fun k => t k.2, fun k => abs_le.2 (Finset.mem_Icc.1 k.1.2), fun k => mem _,
    fun k => ?_, fun n S hS => ?_, fun s => ?_, fun s hs => ?_, fun x hx hx' b => H.addSubmonoidClassCoeFinsetSum fun k => ?_⟩⟩⟩
  · rw [← hF, SubalgebraEndIdemSupportIdentityData_3.E, SubalgebraEndIdemSupportIdentityData_3.E, ← left]
    simp only [Set.mem_singleton_iff, Subtype.ext_iff]
  · have := F.addSubmonoidClassCoeFinsetSum (fun k => hF' k S hS) {l | (l : ℤ) = n}
    rw [SubalgebraEndIdemSupportIdentityData_3.p, ← left] at this
    exact iffSubEnd.1 this
  · refine H.ackBound_10 fun k hk => le_trans (SubalgebraEndIdemSupportIdentityData_3.stepIffWIdentityLe ?_) ((cut k.2).le.trans ((α.truncate ϱ).anti hk))
    rintro l rfl
    exact le_refl (t l.2)
  · by_cases hs' : s ∈ Set.Icc (-ϱ : ℝ) ϱ
    · obtain ⟨i, rfl⟩ := surj s ⟨hs, hs'⟩
      exact cut i
    · rw [L2Filtration.stepIdentity, NNReal.coe_natCast]
      rcases not_and_or.1 hs' with h' | h'
      · rw [ite_eq_left (not_le.1 h').le]
        exact H.topIdentity_20 fun k => (not_le.1 h').le.trans (mem _).1
      · rw [ite_eq_right fun h'' => h' (h''.trans (neg_le_self ϱ.cast_nonneg)), ite_eq_right h']
        exact H.botIdentity_26 fun k hk => h' (le_trans hk (mem _).2)
  · have sq : ∀ s, ∀ w ∈ analyticAtIdentity (x.step b), (q s).1 w ∈ analyticAtIdentity (x.step b) := fun s => iffSubSubalgebraEnd.1 (st x hx' s b)
    refine iffSubSubalgebraEnd.2 fun w hw => pr k ▸ iffSubSubalgebraEnd.1 (hF' k.1 _ (hx b)) _ ?_
    obtain ⟨s, s', e' | e'⟩ := hG' k.2 <;> rw [e']
    exacts [Submodule.sub_mem _ (sq s w hw) (sq s' w hw), sq s w hw]
end ArithmeticProofFramework.ResidueGeometry.OpensIsAffineOpenCondition
