module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GramRead
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.UnivInductionOnGt
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.SubBotLeMonoIntervalIntegralData

@[expose] public section

open Finset
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
open SubmoduleSystem SubmoduleSystem.Sub

variable {r : CardMonoCondition (PartitionPath BinaryIndex) (PartitionPath BinaryIndex)} {I : Finset BinaryIndex} {A : InjectiveIdentityMatrixAgreeTagData r I}
  {ι σ : Type} [Fintype ι] [Fintype σ] [DecidableEq σ]

theorem aevalIffIdentity_3 (x : PartitionPath BinaryIndex) : aevalIffEvalIff x 0 = PartitionPath.zero := ite_eq_left le_rfl

theorem arithmeticActionAevalIdentity (h : MatrixMoveTagData r) (A : InjectiveIdentityMatrixAgreeTagData r I) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) :
    EuclideanSpaceInnerCondition A.r (fun (_ : Bool) y => A.pc (aevalIffEvalIff x y)) (fun _ y => A.pr (aevalIffEvalIff x y))
      fun _ _ => PartitionPath.entropyProfilePairing I x x := by
  obtain ⟨q, ξ, r', hr', hξ, hN⟩ := h.chain I (fun _ => x) (fun _ => hx.1) hx.valueNonnegMatrix
  refine ⟨q, ξ, r', hr', hξ, fun b a m => (A.agree (fun k => ⟨aevalIffEvalIff x (b k).2.1, (b k).2.2⟩)
    (fun i => ⟨aevalIffEvalIff x (a i).2.1, (a i).2.2⟩) m (fun _ => hx.aevalIffEvalIff _) fun _ => hx.aevalIffEvalIff _).trans (hN b a m)⟩

abbrev submoduleMatrix_5 (ρ : PreorderSubMonotoneTagData A.r) : ρ.Sub Unit := ρ.K ⟨A.pr PartitionPath.zero, 0⟩
abbrev U0Impl (ρ : PreorderSubMonotoneTagData A.r) (c : ℝ) : ρ.Sub Unit := ρ.U ⟨A.pc PartitionPath.zero, c⟩
abbrev step1Impl (ρ : PreorderSubMonotoneTagData A.r) (x : PartitionPath BinaryIndex) (c b : ℝ) : ρ.Sub Unit :=
  ρ.aevalEqRange ⟨A.pr PartitionPath.zero, 0⟩ (fun y => A.pc (aevalIffEvalIff x y)) c b
def AevalIffInjectiveIdentityCondition (A : InjectiveIdentityMatrixAgreeTagData r I) (u : A.C) : Prop :=
  u = A.pc PartitionPath.zero ∨ ∃ x b, TagCondition I x ∧ 0 < valuationBound_22 I x ∧ u = A.injectiveIdentity x b

section cut
variable {C R : Type} {r : CardMonoCondition C R} (ρ : PreorderSubMonotoneTagData r) (k₀ : Tag R) (γ : ℝ → C) (c b : ℝ)

theorem traceEqZero_2 : ρ.K k₀ ≤ ρ.aevalEqRange k₀ γ c b :=
  (ρ.isGLBEqMul k₀ γ c b).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem leRflZeroMulLe {y : ℝ} (hy : 0 ≤ y) : ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ y, c - y * b⟩ ⊔ ρ.K k₀ :=
  (ρ.isGLBEqMul k₀ γ c b).1 ⟨y, hy, rfl⟩

theorem zeroMulSubZeroLe : ρ.aevalEqRange k₀ γ c b ≤ ρ.U ⟨γ 0, c⟩ ⊔ ρ.K k₀ := by
  simpa only [zero_mul, sub_zero] using leRflZeroMulLe ρ k₀ γ c b le_rfl
end cut

theorem unfoldEqInProof_3 (b : ℝ) : gaussianRealReal_2 0 b = if b ≤ 0 then 1 else 0 := by
  rw [gaussianRealReal_2]
  split_ifs with hb <;> simp [hb]

variable (ρ : PreorderSubMonotoneTagData A.r)

theorem submoduleMatrixBound_5 (x : PartitionPath BinaryIndex) (c b : ℝ) : step1Impl ρ x c b ≤ U0Impl ρ c ⊔ submoduleMatrix_5 ρ := by
  simpa only [aevalIffIdentity_3] using zeroMulSubZeroLe ρ ⟨A.pr PartitionPath.zero, 0⟩ (fun y => A.pc (aevalIffEvalIff x y)) c b

theorem submoduleMatrixIdentity_2 (h : MatrixMoveTagData r) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (b : ℝ) :
    (∃ u, AevalIffInjectiveIdentityCondition A u ∧ ∀ c, step1Impl ρ x c b = ρ.U ⟨u, c⟩ ⊔ submoduleMatrix_5 ρ) ∨ ∀ c, step1Impl ρ x c b = submoduleMatrix_5 ρ := by
  have hc : ∀ _ : Bool, A.pc (aevalIffEvalIff x 0) = A.pc PartitionPath.zero := fun _ => by rw [aevalIffIdentity_3]
  have hr : ∀ _ : Bool, A.pr (aevalIffEvalIff x 0) = A.pr PartitionPath.zero := fun _ => by rw [aevalIffIdentity_3]
  rcases (valueNonneg_53 I x).eq_or_lt with h₀ | h₀
  · have len : ∀ c, ρ.M.rel (step1Impl ρ x c b) (submoduleMatrix_5 ρ) = ENNReal.ofReal (Real.exp c * if b ≤ 0 then 1 else 0) :=
      fun c => by rw [(arithmeticActionAevalIdentity h A hx).relEqENNReal_8 hc hr ρ true c b, ← h₀, Real.sqrt_zero, unfoldEqInProof_3]
    by_cases hb : b ≤ 0
    · refine .inl ⟨_, .inl rfl, fun c => le_antisymm (submoduleMatrixBound_5 ρ x c b) (ρ.M.strict ?_)⟩
      have e := ρ.M.rel_add (traceEqZero_2 ρ _ _ c b) (submoduleMatrixBound_5 ρ x c b)
      have one := (arithmeticActionAevalIdentity h A hx).ackMembershipEqExp hc hr true le_rfl c 0
      rw [aevalIffIdentity_3] at one
      rw [ρ.M.relIdentity, ρ.relEqENNReal_3, one, len, ite_eq_left hb] at e
      simp only [sub_zero, mul_one, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul, zero_div,
        add_zero] at e
      exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 (e.symm.trans (zero_add _).symm)
    · refine .inr fun c => le_antisymm (ρ.M.strict ?_) (traceEqZero_2 ρ _ _ c b)
      rw [len, ite_eq_right hb, mul_zero, ENNReal.ofReal_zero]
  · have hs : 0 < valuationBound_22 I x := Real.sqrt_pos.2 h₀
    exact .inl ⟨_, .inr ⟨x, b, hx, hs, rfl⟩, fun c =>
      ((arithmeticActionAevalIdentity h A hx).supLeBelowEq hc hr ρ A.matrixInProof_95 true h₀ (A.source x b hx hs) c).symm⟩

omit [DecidableEq σ] in
theorem scalarColumnImageStrictBound (h : MatrixMoveTagData r) {x : PartitionPath BinaryIndex} (hx : TagCondition I x) (b : ℝ) (v : σ → ℚ) : ∃ u w, AevalIffInjectiveIdentityCondition A u ∧
    ∀ c, columnImage v (step1Impl ρ x c b) ⊔ pow σ (submoduleMatrix_5 ρ) = columnImage w (ρ.U ⟨u, c⟩) ⊔ pow σ (submoduleMatrix_5 ρ) := by
  rcases submoduleMatrixIdentity_2 ρ h hx b with ⟨u, hu, e⟩ | e
  · refine ⟨u, v, hu, fun c => ?_⟩
    rw [e, scalarColumnImageIdentity, sup_assoc, sup_eq_right.2 (scalarColumnImageBound _ _)]
  · refine ⟨_, fun _ => 0, .inl rfl, fun c => ?_⟩
    rw [e, scalarColumnImageEqBot, bot_sup_eq, sup_eq_right.2 (scalarColumnImageBound _ _)]

theorem relIdentity_27 {C R : Type} [Preorder C] [Preorder R] {r : PreorderMatrixColTagData C R} (ρ : PreorderSubMonotoneTagData r) (k : R) (a : ι → C)
    (w : Matrix σ ι ℚ) : ρ.M.rel (detNeZero_2 w (ρ.U ∘ a) ⊔ pow σ (ρ.K k)) (pow σ (ρ.K k)) = r.N (fun _ : σ => k) a w := by
  rw [ρ.M.relIdentity, ← matrixIdentity_109]
  exact (ρ.rel_eq a (fun _ => k) 1 w).trans (by rw [Matrix.one_mul])

def subInProof_9 (ρ : PreorderSubMonotoneTagData A.r) (σ : Type) [Fintype σ] (c : ℝ) : ρ.Sub σ := pow σ (U0Impl ρ c ⊔ submoduleMatrix_5 ρ)

def subInProof_161 (ρ : PreorderSubMonotoneTagData A.r) (u : ι → A.C) (w : Matrix σ ι ℚ) (c : ℝ) : ρ.Sub σ :=
  detNeZero_2 w (ρ.U ∘ fun i => ⟨u i, c⟩) ⊔ pow σ (submoduleMatrix_5 ρ)

section subInProof_161
variable (u : ι → A.C) (w : Matrix σ ι ℚ)

theorem relEqENNReal_48 (c : ℝ) : ρ.M.rel (subInProof_161 ρ u w c) (pow σ (submoduleMatrix_5 ρ)) =
    ENNReal.ofReal (Real.exp c * A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨u i, 0⟩) w) := by
  rw [subInProof_161, relIdentity_27, ← A.matrixInProof_95.col, ENNReal.ofReal_coe_nnreal]
  simp only [Function.comp_def, Tag.up, zero_add]

theorem relEqENNReal_37 (hu : ∀ i, AevalIffInjectiveIdentityCondition A (u i)) {c c' : ℝ} (hc : c' ≤ c) :
    ρ.M.rel (subInProof_161 ρ u w c ⊔ subInProof_9 ρ σ c') (pow σ (submoduleMatrix_5 ρ)) = ENNReal.ofReal ((Real.exp c - Real.exp c') *
      A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨u i, 0⟩) w + Real.exp c' * Fintype.card σ) := by
  have e : subInProof_161 ρ u w c ⊔ subInProof_9 ρ σ c' = detNeZero_2 (Matrix.fromCols w 1)
      (ρ.U ∘ Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc PartitionPath.zero, c'⟩) ⊔ pow σ (submoduleMatrix_5 ρ) := by
    rw [subInProof_161, subInProof_9, leAntisymmSupLeEq, Sum.comp_elim, matrixIdentity_68, ← sup_sup_distrib_right, ← matrixIdentity_65 (U0Impl ρ c')]
    rfl
  have tags : (Sum.elim (fun i => ⟨u i, c⟩) fun _ : σ => ⟨A.pc PartitionPath.zero, c'⟩ : ι ⊕ σ → Tag A.C) =
      Tag.up c' ∘ Sum.elim (fun i => ⟨u i, c - c'⟩) fun _ : σ => ⟨A.pc PartitionPath.zero, 0⟩ := by
    funext i
    cases i <;> simp [Tag.up]
  rw [e, relIdentity_27, ← ENNReal.ofReal_coe_nnreal, tags, A.matrixInProof_95.col, A.extendCondEqExp u w _ (sub_nonneg.2 hc) hu,
    Real.exp_sub]
  congr 1
  field_simp
end subInProof_161

variable (v : Matrix σ ι ℚ) (x : ι → PartitionPath BinaryIndex) (β₀ : ι → ℝ)

def cardBound_2 (β c : ℝ) : ρ.Sub σ := (detNeZero_2 v fun i => step1Impl ρ (x i) c (β - β₀ i)) ⊔ pow σ (submoduleMatrix_5 ρ)

def relCardBound (β : ℝ) : ℝ := (ρ.M.rel (cardBound_2 ρ v x β₀ β 0) (pow σ (submoduleMatrix_5 ρ))).toReal

omit [DecidableEq σ] in
theorem stepBoundInProof_14 {β β' c c' : ℝ} (hβ : β' ≤ β) (hc : c ≤ c') : cardBound_2 ρ v x β₀ β c ≤ cardBound_2 ρ v x β₀ β' c' :=
  sup_le_sup_right (supMonoFunLe _ fun _ => ρ.univInProof_2 _ _ hc (sub_le_sub_right hβ _)) _

omit [DecidableEq σ] in
theorem stepBoundInProof_4 (β c : ℝ) : cardBound_2 ρ v x β₀ β c ≤ subInProof_9 ρ σ c :=
  sup_le (bBoundSpanBoundLe _ fun _ => submoduleMatrixBound_5 ρ _ _ _) (spanBound_2 le_sup_right)

variable {x}

omit [DecidableEq σ] in
theorem matrixIdentity_647 (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) (β : ℝ) : ∃ (u : ι → A.C) (w : Matrix σ ι ℚ),
    (∀ i, AevalIffInjectiveIdentityCondition A (u i)) ∧ ∀ c, cardBound_2 ρ v x β₀ β c = subInProof_161 ρ u w c := by
  choose u w hu e using fun i => scalarColumnImageStrictBound ρ h (hx i) (β - β₀ i) fun m => v m i
  exact ⟨u, Matrix.of fun m i => w i m, hu, fun c => leAntisymmSupLeEq_4 fun i => e i c⟩

theorem addEqMin (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) :
    SubBotLeMonoIntervalIntegralData (pow σ (submoduleMatrix_5 ρ)) (cardBound_2 ρ v x β₀) (subInProof_9 ρ σ) (relCardBound ρ v x β₀) := by
  choose u w hu e using matrixIdentity_647 ρ v β₀ h hx
  have len : ∀ β, relCardBound ρ v x β₀ β = A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨u β i, 0⟩) (w β) :=
    fun β => by rw [relCardBound, e, relEqENNReal_48, Real.exp_zero, one_mul, ENNReal.toReal_ofReal (NNReal.coe_nonneg _)]
  have rel : ∀ β c, ρ.M.rel (cardBound_2 ρ v x β₀ β c) (pow σ (submoduleMatrix_5 ρ)) =
      ENNReal.ofReal (Real.exp c * relCardBound ρ v x β₀ β) := fun β c => by rw [len, e, relEqENNReal_48]
  refine ⟨fun _ _ => le_sup_right, stepBoundInProof_14 ρ v x β₀, fun c c' hc => ?_, stepBoundInProof_4 ρ v x β₀, fun β β' hβ => ?_,
    fun _ => ENNReal.toReal_nonneg, rel, fun β c c' hc => ?_⟩
  · exact spanBound_2 (sup_le_sup_right (ρ.monotoneInProof_7 (show (⟨_, c⟩ : Tag A.C) ≤ ⟨_, c'⟩ from ⟨rfl, hc⟩)) _)
  · exact ENNReal.toReal_mono (rel β 0 ▸ ENNReal.ofReal_ne_top)
      (ρ.M.relBound_3 (stepBoundInProof_14 ρ v x β₀ hβ le_rfl) _)
  · have low := relEqENNReal_37 ρ (u β) (w β) (hu β) (le_refl c')
    rw [← e, sup_eq_right.2 (stepBoundInProof_4 ρ v x β₀ β c'), sub_self, zero_mul, zero_add] at low
    have join := relEqENNReal_37 ρ (u β) (w β) (hu β) hc
    have h₁ : 0 ≤ Real.exp c - Real.exp c' := sub_nonneg.2 (Real.exp_le_exp.2 hc)
    rw [← e, ρ.M.rel_add (B := subInProof_9 ρ σ c') (spanBound_2 le_sup_right) le_sup_right, ρ.M.relIdentity, low,
      ENNReal.ofReal_add (by positivity) (by positivity), ← len] at join
    exact (ENNReal.add_left_inj ENNReal.ofReal_ne_top).1 join

def rangeConditionImage (ρ : PreorderSubMonotoneTagData A.r) (v : Matrix σ ι ℚ) (x : ι → PartitionPath BinaryIndex) (β₀ : ι → ℝ) (a : ℝ) : ρ.Sub σ :=
  detNeZero_2 v (ρ.U ∘ fun i => ⟨A.pc (aevalIffEvalIff (x i) a), a * β₀ i⟩) ⊔ pow σ (submoduleMatrix_5 ρ)

omit [DecidableEq σ] in
theorem cardBoundBound_2 {a : ℝ} (ha : 0 < a) (β : ℝ) : cardBound_2 ρ v x β₀ β (a * β) ≤ rangeConditionImage ρ v x β₀ a := by
  refine sup_le (Finset.sup_le fun i _ => ?_) le_sup_right
  have e : a * β - a * (β - β₀ i) = a * β₀ i := by ring
  refine (scalarColumnImageInclusion _ (leRflZeroMulLe ρ _ _ _ _ ha.le)).trans ((scalarColumnImageBound_6 _ _ _).trans (sup_le_sup_right ?_ _))
  rw [e]
  exact scalarColumnImageBound_4 v (ρ.U ∘ fun i => ⟨A.pc (aevalIffEvalIff (x i) a), a * β₀ i⟩) i

omit [DecidableEq σ] in
theorem relBound_73 (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) {a : ℝ} (ha : 0 < a) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ B : Finset ℝ, ρ.M.rel (rangeConditionImage ρ v x β₀ a)
      ((B.sup fun β => cardBound_2 ρ v x β₀ β (a * β)) ⊔ pow σ (submoduleMatrix_5 ρ)) ≤ ε := by
  classical
  obtain ⟨δ, hδ, hsum⟩ := ENNReal.exists_pos_sum_of_countable' hε.ne' ι
  choose B hB using fun i => (arithmeticActionAevalIdentity h A (hx i)).relBound_25 (fun _ => by rw [aevalIffIdentity_3]) (fun _ => by rw [aevalIffIdentity_3])
    ρ true ha (a * β₀ i) (hδ i)
  refine ⟨univ.biUnion fun i => (B i).image (β₀ i + ·), ?_⟩
  rw [rangeConditionImage]
  refine (relBound_12 _ _ _ _).trans ?_
  rw [ρ.M.rel_eq_zero_of_le le_sup_right, add_zero]
  refine (relBound_28 _ v _ _ fun i => ?_).trans
    ((sum_le_sum fun i _ => hB i).trans ((tsum_fintype δ).ge.trans hsum.le))
  refine (scalarColumnImageBound_6 _ _ _).trans (sup_le_sup_right (comapSubmoduleIff_3.2 (Finset.sup_le fun b hb => ?_)) _)
  refine comapSubmoduleIff_3.1 (le_trans ?_ (le_sup (f := fun β => cardBound_2 ρ v x β₀ β (a * β))
    (mem_biUnion.2 ⟨i, mem_univ i, mem_image_of_mem _ hb⟩)))
  refine le_sup_of_le_left (le_trans (le_of_eq ?_) (scalarColumnImageBound_4 v _ i))
  rw [add_sub_cancel_left, mul_add]
  rfl

theorem integrableEqExp (h : MatrixMoveTagData r) (hx : ∀ i, TagCondition I (x i)) {a : ℝ} (ha : 0 < a) :
    (MeasureTheory.Integrable fun β => a * Real.exp (a * β) * relCardBound ρ v x β₀ β) ∧
    (A.r.N (fun _ : σ => ⟨A.pr PartitionPath.zero, 0⟩) (fun i => ⟨A.pc (aevalIffEvalIff (x i) a), a * β₀ i⟩) v : ℝ) =
      ∫ β, a * Real.exp (a * β) * relCardBound ρ v x β₀ β :=
  (addEqMin ρ v β₀ h hx).bogomolovMiyaokaYauEqArithmetic ha (cardBoundBound_2 ρ v β₀ ha) (NNReal.coe_nonneg _)
    ((relIdentity_27 ρ _ _ v).trans ENNReal.ofReal_coe_nnreal.symm) fun _ => relBound_73 ρ v β₀ h hx ha

end ArithmeticProofFramework.FlatRealization.BotSupEqIntegrableOnExpMulIicTheory
