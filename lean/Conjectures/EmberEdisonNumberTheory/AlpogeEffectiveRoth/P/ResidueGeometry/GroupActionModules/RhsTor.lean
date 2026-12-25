module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.ResidueGeometry.GroupActionModules.SubringConditionFinsupp

@[expose] public section

open Filter
noncomputable section
namespace ArithmeticProofFramework.PrimePowerModules.UnitsValIffRightTheory
open RadialMetricAction ArithmeticProofFramework.ResidueGeometry
variable {p m : ℕ} [Fact p.Prime] {Ω : FiniteMassSubmoduleSystem.{0} (PrimeFieldClosure p)} {κ : ℝ} (X : SubfieldActSubgroupZModModulesData m Ω κ) {ι : Type}

omit [Fact p.Prime] in
theorem valueEqZero_110 {k : ℕ →₀ ℤ} {c : ℤ} {v : VectorModPow p m} : v ∈ subringInProof_44 p m k c ↔ ∀ l, k l ≠ c → v l = 0 :=
  Finsupp.mem_supported' _ _

omit [Fact p.Prime] in
theorem finsuppAddApplyMem_2 {k : ℕ →₀ ℤ} {a : ℕ} {u : VectorModPow p m} (hu : ∀ l, k l ≠ k a → u l = 0) {c : ℤ} {v : VectorModPow p m}
    (hvImpl : v ∈ subringInProof_44 p m k c) : submoduleSubfieldZMod a u v ∈ subringInProof_44 p m k c := by
  rw [valueEqZero_110] at hvImpl ⊢
  intro l hl
  rw [eraseIdentity_3, Finsupp.add_apply, Finsupp.smul_apply, hvImpl l hl, zero_add]
  by_cases ha : k a = c
  · rw [Finsupp.erase_apply, hu l (ha ▸ hl), ite_self, _root_.smul_zero]
  · rw [hvImpl a ha, _root_.zero_smul]

omit [Fact p.Prime] in
theorem submoduleInProof_133 {k : ℕ →₀ ℤ} {a : ℕ} {u : VectorModPow p m} (hu : ∀ l, k l ≠ k a → u l = 0) : SubringSubmoduleSubfieldCondition (submoduleInProof_42 a u) k k := by
  intro c
  refine le_antisymm (Submodule.map_le_iff_le_comap.2 fun v hvImpl => finsuppAddApplyMem_2 hu hvImpl) fun v hvImpl => ?_
  refine ⟨submoduleSubfieldZMod a (-u) v, finsuppAddApplyMem_2 (fun l hl => by rw [Finsupp.neg_apply, hu l hl, neg_zero]) hvImpl, ?_⟩
  have := vIdentity_21 a (-u) v
  rwa [neg_neg] at this

omit [Fact p.Prime] in
theorem aevalIdentity_59 (v : VectorModPow p m) : ModulesCondition (aevalIdentity_2 v) := Or.inl (Submodule.fg_span_singleton v)

omit [Fact p.Prime] in
theorem aevalIdentityIdentity_3 (g : stableGLModPow p m) (v : VectorModPow p m) : valuationStrictBound g (aevalIdentity_2 v) = aevalIdentity_2 (g.1 v) := by
  rw [valuationStrictBound, Submodule.map_span, Set.image_singleton]; rfl

omit [Fact p.Prime] in
theorem finsuppSingle_20 {a : ℕ} {v : VectorModPow p m} (hvImpl : v a = 0) : ConstantHAbcStatementCondition (Finsupp.single a 1) (aevalIdentity_2 v) := by
  have h : aevalIdentity_2 v ≤ subringInProof_44 p m (Finsupp.single a 1) 0 := by
    rw [Submodule.span_singleton_le_iff_mem, valueEqZero_110]
    intro l hl
    rwa [show l = a from by_contra fun e => hl (Finsupp.single_eq_of_ne e)]
  exact le_antisymm (le_iSup_of_le 0 (le_inf le_rfl h)) (iSup_le fun _ => inf_le_left)

theorem rhsInProof_3 {L : Type*} [CompleteRankLattice L] {q : ℕ} {x y : ℕ → ι → L2Filtration L} (P : ι → Prop)
    (h : AtTopCondition q (fun D (i : {i // P i}) => x D i) fun D i => y D i)
    (h' : AtTopCondition q (fun D (i : {i // ¬ P i}) => x D i) fun D i => y D i) : AtTopCondition q x y := by
  refine AtTopCondition.finiteRangeBddAbove P fun j => ?_
  by_cases hj : j
  · exact h.comp fun _ (i : {i // P i = j}) => ⟨i.1, i.2.mpr hj⟩
  · exact h'.comp fun _ (i : {i // P i = j}) => ⟨i.1, fun hi => hj (i.2.mp hi)⟩

theorem mulGt_68 {L : Type*} [CompleteRankLattice L] {q : ℕ} {x x' : ℕ → ι → L2Filtration L} {T S U : ℕ → ι → subgroupInProof_17 L} {E : subgroupInProof_17 L}
    (A : AtTopCondition q (fun D i => U D i • x D i) fun D i => (T D i * S D i) • x D i)
    (B : AtTopCondition q (fun D i => U D i • x' D i) fun D i => (T D i * S D i) • x' D i)
    (hS : ∀ D i, S D i • x D i = x D i) (hE : ∀ D i, E • x D i = x' D i) (hU : ∀ D i, Commute E (U D i)) :
    AtTopCondition q (fun D i => ((T D i)⁻¹ * E * T D i) • x D i) fun D i => S D i • x' D i := by
  refine (AtTopCondition.of_eqImpl fun D i => ?_).trans ((A.symm.smul fun D i => (T D i)⁻¹ * E).trans
    ((AtTopCondition.of_eqImpl fun D i => ?_).trans ((B.smul fun D i => (T D i)⁻¹).trans (AtTopCondition.of_eqImpl fun D i => ?_))))
  · rw [mul_smul (T D i), hS, mul_smul _ (T D i)]
  · rw [mul_smul, ← mul_smul E, (hU D i).eq, mul_smul, hE]
  · rw [mul_smul, inv_smul_smul]

theorem aevalIdentityGt_6 {a : ℕ} {v : ι → VectorModPow p m} (fin : (Set.range v).Finite) (h : ∀ i, v i a = 1) :
    AtTopOfForallCondition (X.nlImpl a) p fun _ i => X.ζ (aevalIdentity_2 (v i)) := by
  have := fin.to_subtype
  refine AtTopOfForallCondition.finiteRangeBddAbove (fun i => (⟨v i, i, rfl⟩ : Set.range v)) ?_
  rintro ⟨_, i₀, rfl⟩
  have e : (fun (_ : ℕ) (i : {i // (⟨v i, i, rfl⟩ : Set.range v) = ⟨v i₀, i₀, rfl⟩}) => X.ζ (aevalIdentity_2 (v i))) =
      fun _ _ => X.ζ (aevalIdentity_2 (v i₀)) := by
    funext _ i
    rw [show v i = v i₀ from congrArg Subtype.val i.2]
  rw [e]
  exact (X.subringConditionFinsupp (h i₀)).evalEqZero_3 _

theorem torIdentity {N : MatrixZModCondition Ω} {y : Ω.F} (h : N.DifferentiableOnIccCondition y) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) : subgroupSub (N.tor p D t) • y = y :=
  subgroupSubEqX fun a => MatrixZModCondition.stabInProof (h a) _

theorem commutePowBound {g : stableGLModPow p m} {k : ℕ →₀ ℤ} (h : SubringSubmoduleSubfieldCondition g k k) (D : ℕ) (t : (PrimeFieldClosure p)ˣ) :
    Commute (X.a g) (subgroupSub ((X.powBoundInProof_16 k).tor p D t)) := by
  rw [commute_iff_eq, X.torEqSubfield, X.subfieldEqPowBound h]

theorem polynomialIdentity_2 {a : ℕ} (ha : a ≠ 0) (t : ι → (PrimeFieldClosure p)ˣ) {s : ℕ → ι → (mvPolynomialMatrix Ω)ˣ} {v : ι → VectorModPow p m}
    (fin : (Set.range v).Finite) (v0 : ∀ i, v i 0 = 0) (va : ∀ i, v i a = 0)
    (s0 : ∀ D i, (X.nlImpl 0).CommuteIsHomogeneousCondition (s D i).1) (mulBoundInProof : ∀ D i, (X.nlImpl a).CommuteIsHomogeneousCondition (s D i).1)
    (toNNRealInProof : ∀ D i, Commute (X.a (submoduleInProof_42 0 (basisVec a))) (subgroupSub (s D i))) :
    AtTopCondition p (fun D i => (subgroupSub ((X.nlImpl 0).tor p D (t i))⁻¹ * X.a (submoduleInProof_42 0 (basisVec a)) * subgroupSub ((X.nlImpl 0).tor p D (t i))) •
            subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + v i)))
      fun D i => subgroupSub ((X.nlImpl a).tor p D (t i) * s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + (basisVec a + v i))) := by
  have subfieldInProof_4 : AtTopOfForallCondition (X.nlImpl 0) p fun D i => subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + v i)) :=
    (aevalIdentityGt_6 X (v := fun i => basisVec 0 + v i)
      ((fin.image (basisVec 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)) fun i => by simp [v0]).mvPolynomialIdentity s0
  have adjugateMatrix : ∀ D i, (X.nlImpl a).DifferentiableOnIccCondition (subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + v i))) := fun D i =>
    (mulBoundInProof D i).comapBound (X.powBoundInProof_24 (aevalIdentity_59 _) (finsuppSingle_20 (by simp [va, ha])))
  have powLeAck : (Set.range fun i => basisVec 0 + (basisVec a + v i)).Finite :=
    (fin.image fun w => basisVec 0 + (basisVec a + w)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩)
  have EvalEvalCondition := (aevalIdentityGt_6 X (a := 0) powLeAck fun i => by simp [v0, ha]).mvPolynomialIdentity s0
  have ValuationMvPolynomialCondition := (aevalIdentityGt_6 X (a := a) powLeAck fun i => by simp [va, ha]).mvPolynomialIdentity mulBoundInProof
  have hE : ∀ D i, X.a (submoduleInProof_42 0 (basisVec a)) • subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + v i)) =
      subgroupSub (s D i) • X.ζ (aevalIdentity_2 (basisVec 0 + (basisVec a + v i))) := fun D i => by
    rw [← mul_smul, (toNNRealInProof D i).eq, mul_smul, X.zModSubfieldEq _ (aevalIdentity_59 _), aevalIdentityIdentity_3, submoduleEqErase]
    congr 3
    rw [Finsupp.erase_single_ne ha.symm]
    simp [v0, add_assoc, add_comm (v i)]
  have hT : ∀ D r, Commute (X.a (submoduleInProof_42 0 (basisVec a)))
      (subgroupSub ((X.powBoundInProof_16 (Finsupp.single 0 1 + Finsupp.single a 1)).tor p D r)) := by
    refine commutePowBound X (submoduleInProof_133 fun l hl => Finsupp.single_eq_of_ne ?_)
    rintro rfl
    simp [ha] at hl
  have A := SubfieldActSubgroupZModModulesData.powBoundGt subfieldInProof_4 (AtTopOfForallCondition.zeroDivStab adjugateMatrix) t
  have B := SubfieldActSubgroupZModModulesData.powBoundGt EvalEvalCondition ValuationMvPolynomialCondition t
  simp only [map_mul, map_inv] at A B ⊢
  exact (mulGt_68 A B (fun D i => torIdentity (adjugateMatrix D i) D (t i)) hE fun D i => hT D (t i)).trans
    (AtTopCondition.of_eqImpl fun D i => (mul_smul _ _ _).symm)

section Right
open Classical in
def mulEqIsOfFinOrder (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (D : ℕ) (i : ι) : (mvPolynomialMatrix Ω)ˣ :=
  (𝔞.map fun l => if h : l.2 i = 0 then 1 else (X.nlImpl l.1).tor p D (Units.mk0 _ h)).prod
open Classical in
def inlIdentity (m : ℕ) (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (i : ι) : VectorModPow p m := (𝔞.map fun l => if l.2 i = 0 then 0 else basisVec l.1).sum
def rhs (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) (D : ℕ) (i : ι) : Ω.F := subgroupSub (mulEqIsOfFinOrder X 𝔞 D i) • X.ζ (aevalIdentity_2 (basisVec 0 + inlIdentity m 𝔞 i))

variable {𝔞 hHaSingleIdentity : List (ℕ × (ι → PrimeFieldClosure p))} {l : ℕ × (ι → PrimeFieldClosure p)} {i : ι}
theorem torUnitsEq (h : l.2 i = 0) (D : ℕ) : mulEqIsOfFinOrder X (l :: 𝔞) D i = mulEqIsOfFinOrder X 𝔞 D i := by simp [mulEqIsOfFinOrder, h]
theorem torIdentity_9 (h : l.2 i ≠ 0) (D : ℕ) :
    mulEqIsOfFinOrder X (l :: 𝔞) D i = (X.nlImpl l.1).tor p D (Units.mk0 _ h) * mulEqIsOfFinOrder X 𝔞 D i := by simp [mulEqIsOfFinOrder, h]
theorem inlIdentityIdentity_8 (h : l.2 i = 0) : inlIdentity m (l :: 𝔞) i = inlIdentity m 𝔞 i := by simp [inlIdentity, h]
theorem inlIdentityEqSubmoduleSubfield (h : l.2 i ≠ 0) : inlIdentity m (l :: 𝔞) i = basisVec l.1 + inlIdentity m 𝔞 i := by simp [inlIdentity, h]

theorem rangeInlIdentity (𝔞 : List (ℕ × (ι → PrimeFieldClosure p))) : (Set.range (inlIdentity m 𝔞)).Finite := by
  induction 𝔞 with
  | nil => exact (Set.finite_singleton 0).subset (by rintro _ ⟨i, rfl⟩; rfl)
  | cons l 𝔞 ih =>
    refine (ih.union (ih.image (basisVec l.1 + ·))).subset ?_
    rintro _ ⟨i, rfl⟩
    by_cases h : l.2 i = 0
    · exact Or.inl ⟨i, (inlIdentityIdentity_8 h).symm⟩
    · exact Or.inr ⟨_, ⟨i, rfl⟩, (inlIdentityEqSubmoduleSubfield h).symm⟩

theorem inlIdentityEqZMod {a : ℕ} (h : ∀ l ∈ 𝔞, l.1 ≠ a) (i : ι) : inlIdentity m 𝔞 i a = 0 := by
  induction 𝔞 with
  | nil => rfl
  | cons l 𝔞 ih =>
    have ih := ih fun l' hl' => h l' (List.mem_cons_of_mem _ hl')
    by_cases hl : l.2 i = 0
    · rwa [inlIdentityIdentity_8 hl]
    · rw [inlIdentityEqSubmoduleSubfield hl, Finsupp.add_apply, ih, Finsupp.single_eq_of_ne (h l List.mem_cons_self).symm, add_zero]

theorem prodInductionMemMap {P : (mvPolynomialMatrix Ω)ˣ → Prop} (one : P 1) (mul : ∀ u u', P u → P u' → P (u * u')) {D : ℕ}
    (tor : ∀ l ∈ 𝔞, ∀ t, P ((X.nlImpl l.1).tor p D t)) (i : ι) : P (mulEqIsOfFinOrder X 𝔞 D i) := by
  refine List.prod_induction P mul one fun u hu => ?_
  obtain ⟨l, hl, rfl⟩ := List.mem_map.1 hu
  split_ifs
  exacts [one, tor l hl _]

theorem commuteOneRight (a D : ℕ) (i : ι) : (X.nlImpl a).CommuteIsHomogeneousCondition (mulEqIsOfFinOrder X 𝔞 D i).1 :=
  prodInductionMemMap X (P := fun u => (X.nlImpl a).CommuteIsHomogeneousCondition u.1) (fun _ => Commute.one_right _) (fun _ _ => MatrixZModCondition.CommuteIsHomogeneousCondition.mul)
    (fun _ _ _ => X.powBoundInProof_116 _ _ _) i

theorem commuteSubmodule {a : ℕ} (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) (ha : ∀ l ∈ 𝔞, l.1 ≠ a) (D : ℕ) (i : ι) :
    Commute (X.a (submoduleInProof_42 0 (basisVec a))) (subgroupSub (mulEqIsOfFinOrder X 𝔞 D i)) := by
  refine prodInductionMemMap X (P := fun u => Commute (X.a (submoduleInProof_42 0 (basisVec a))) (subgroupSub u)) (by simp)
    (fun u u' h h' => by rw [map_mul]; exact h.mul_right h') (fun l hl t => ?_) i
  refine commutePowBound X (submoduleInProof_133 fun b hb => Finsupp.single_eq_of_ne ?_) D t
  rintro rfl
  exact hb (by rw [Finsupp.single_eq_of_ne (ha l hl).symm, Finsupp.single_eq_of_ne (h0 l hl).symm])

theorem rhsInProof_2 (h0 : ∀ l ∈ 𝔞, l.1 ≠ 0) : AtTopOfForallCondition (X.nlImpl 0) p (rhs X 𝔞) :=
  (aevalIdentityGt_6 X (v := fun i => basisVec 0 + inlIdentity m 𝔞 i)
    (((rangeInlIdentity 𝔞).image (basisVec 0 + ·)).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, ⟨i, rfl⟩, rfl⟩))
    fun i => by simp [inlIdentityEqZMod h0]).mvPolynomialIdentity fun D i => commuteOneRight X 0 D i

theorem rhsIdentity (h : 𝔞.Perm hHaSingleIdentity) (D : ℕ) (i : ι) : rhs X 𝔞 D i = rhs X hHaSingleIdentity D i := by
  have hvImpl : inlIdentity m 𝔞 i = inlIdentity m hHaSingleIdentity i := (h.map _).sum_eq
  have ht : mulEqIsOfFinOrder X 𝔞 D i = mulEqIsOfFinOrder X hHaSingleIdentity D i := by
    refine (h.map _).prod_eq' (List.pairwise_map.2 (List.pairwise_of_forall fun l l' => ?_))
    split_ifs
    · exact Commute.one_left _
    · exact Commute.one_left _
    · exact Commute.one_right _
    · exact Commute.units_val_iff.1 (X.powBoundInProof_116 _ _ _ _)
  rw [rhs, rhs, hvImpl, ht]

theorem gamGt (h0 : ∀ l' ∈ l :: 𝔞, l'.1 ≠ 0) (ha : ∀ l' ∈ 𝔞, l'.1 ≠ l.1) :
    AtTopCondition p (fun D i => X.gam 0 (basisVec l.1) D (l.2 i) • rhs X 𝔞 D i) (rhs X (l :: 𝔞)) := by
  have h0Impl : ∀ l' ∈ 𝔞, l'.1 ≠ 0 := fun l' hl' => h0 l' (List.mem_cons_of_mem _ hl')
  refine rhsInProof_3 (fun i => l.2 i = 0) (AtTopCondition.of_eqImpl fun D i => ?_) ?_
  · rw [rhs, rhs, torUnitsEq X i.2, inlIdentityIdentity_8 i.2, i.2, X.gamEqOne, one_smul]
  · have S := polynomialIdentity_2 X (ι := {i // ¬ l.2 i = 0}) (h0 l List.mem_cons_self) (fun i => Units.mk0 _ i.2)
      (s := fun D i => mulEqIsOfFinOrder X 𝔞 D i) (v := fun i => inlIdentity m 𝔞 i)
      ((rangeInlIdentity 𝔞).subset (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)) (fun i => inlIdentityEqZMod h0Impl _)
      (fun i => inlIdentityEqZMod ha _) (fun D i => commuteOneRight X _ D _) (fun D i => commuteOneRight X _ D _)
      fun D i => commuteSubmodule X h0Impl ha D _
    refine (AtTopCondition.of_eqImpl fun D i => ?_).trans (S.trans (AtTopCondition.of_eqImpl fun D i => ?_))
    · rw [SubfieldActSubgroupZModModulesData.gam, dite_eq_right i.2, rhs]
    · rw [rhs, torIdentity_9 X i.2, inlIdentityEqSubmoduleSubfield i.2]
end Right

end ArithmeticProofFramework.PrimePowerModules.UnitsValIffRightTheory
