module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.EqvEvalIff
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.FlatEvaluations.SegmentSubsetConvexHullConvexHull

@[expose] public section

open Finset Filter Topology
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I : Finset BinaryIndex} {x : PartitionPath BinaryIndex} {j : ℕ}

theorem valueNonneg_286 (Y : SamplePartition BinaryIndex) : 0 ≤ logUniv_2 Y I j := Real.log_natCast_nonneg _

theorem logUnivLeLog (Y : SamplePartition BinaryIndex) : logUniv_2 Y I j ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I)) := by
  classical
  have h : #(univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j)) ≤ Fintype.card (MatrixAckData I) ^ 2 ^ j :=
    card_image_le.trans ((Fintype.card_subtype_le _).trans_eq (by rw [Fintype.card_fun, Fintype.card_fin]))
  have h' : Real.log ((Fintype.card (MatrixAckData I) ^ 2 ^ j : ℕ)) = 2 ^ j * Real.log (Fintype.card (MatrixAckData I)) := by
    push_cast
    rw [Real.log_pow]
    push_cast
    rfl
  rw [← h', logUniv_2]
  rcases Nat.eq_zero_or_pos #(univ.image (UniformDyadicSample.lab Y : UniformDyadicSample I j → OnePointZModCondition I j)) with h0 | h0
  · rw [h0, Nat.cast_zero, Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.2 h0) (Nat.cast_le.2 h)

private theorem castSuccEqSucc {n : ℕ} (e : Fin (n + 1) → ℝ) (h0 : e 0 = 0) (L : Fin (n + 2) → ℝ)
    (hL : L (Fin.last _) = 0) : ∑ i, e i * (L i.castSucc - L i.succ) =
      ∑ α : Fin n, (e α.succ - e α.castSucc) * L α.succ.castSucc := by
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, h0, zero_mul, zero_add, Fin.succ_last, hL, mul_zero, add_zero]
  rfl

def idealMemAdjoin {n : ℕ} (e : Fin n → ℝ) (N : Fin n → ℕ) (j : ℕ) (i : Fin n) : mvPolynomialMatrix (Fin (N i)) :=
  elimPos (Fin (N i)) (fun α => if α ≤ i then e α * derivMemW j else 0)
    (-(e i * derivMemW j / 2 * Real.log (Fintype.card (Fin (N i)))))

theorem cMFieldPropertiesLeLog (hx : TagCondition I x) : ∃ (n : ℕ) (e : Fin n → ℝ), Monotone e ∧ (∀ i, 0 ≤ e i) ∧ ∀ j, #I ≤ j →
    ∃ (N : Fin n → ℕ) (f : UniformDyadicSample I j ≃ ∀ i, Fin (N i)),
      (∀ i, Real.log (N i) ≤ 2 ^ j * Real.log (Fintype.card (MatrixAckData I))) ∧
      (cMFieldProperties_2 I j x).ZXCondition ((mvPolynomialMatrix.productSubmodules (idealMemAdjoin e N j)).comapSubmodule f) ∧ (mvPolynomialMatrix.subInProof_9 _).ZXCondition ((mvPolynomialMatrix.productSubmodules (idealMemAdjoin 0 N j)).comapSubmodule f) := by
  obtain ⟨n, e, he, h0, hE⟩ := strictMonoEqUniv fun e (he : e ∈ singleIdentity_5 x) => ePosInProof he
  refine ⟨n + 1, e, he.monotone, fun i => h0 ▸ he.monotone i.zero_le, fun j hj => ?_⟩
  let Y : Fin (n + 2) → SamplePartition BinaryIndex := Fin.snoc (fun α => x (e α)) ⊤
  have hLocGt : ∀ α, Y α.castSucc = x (e α) := Fin.snoc_castSucc _ _
  have logInProof_161 : Y (Fin.last _) = ⊤ := Fin.snoc_last _ _
  have hY0Impl : Y 0 = ⊥ := (hLocGt 0).trans (hx.1.2 _ h0.le)
  have hY : Monotone Y := fun a b hab => by
    induction b using Fin.lastCases with
    | last => exact logInProof_161 ▸ le_top
    | cast b =>
      obtain ⟨a, rfl⟩ := Fin.exists_castSucc_eq.2 (hab.trans_lt b.castSucc_lt_last).ne
      rw [hLocGt, hLocGt]
      exact hx.2.mono (he.monotone (Fin.castSucc_le_castSucc_iff.1 hab))
  obtain ⟨N, f, hN, hf⟩ := derivationIdentity hj Y hY (hY0Impl ▸ bot_le) logInProof_161
  have det : ∀ e', ImpCongrRightData ((mvPolynomialMatrix.productSubmodules (idealMemAdjoin e' N j)).comapSubmodule f) fun ω l => f ω l.1 := fun e' =>
    (ImpCongrRightData.productSubmodules fun i => elimPosGt _ _ _).comapSubmodule f
  have word : ∀ {e' ω ω'}, (∀ l, ((mvPolynomialMatrix.productSubmodules (idealMemAdjoin e' N j)).comapSubmodule f).d l = 0 → f ω l.1 = f ω' l.1) → ω = ω' :=
    fun h => f.injective (funext fun i => h ⟨i, none⟩ rfl)
  have level : ∀ u : singleIdentity_5 x, ∃ α : Fin (n + 1), e α = u := fun u =>
    let ⟨α, _, hα⟩ := mem_image.1 (hE.symm ▸ u.2 : (u : ℝ) ∈ univ.image fun α : Fin n => e α.succ)
    ⟨_, hα⟩
  have place : ∀ (u : singleIdentity_5 x) (α i : Fin (n + 1)), e α = u → α ≤ i →
      ((mvPolynomialMatrix.productSubmodules (idealMemAdjoin e N j)).comapSubmodule f).d ⟨i, some α⟩ = (cMFieldProperties_2 I j x).d (some u) := fun u α i hα hi => by
    simp only [mvPolynomialMatrix.comapSubmodule, mvPolynomialMatrix.productSubmodules, idealMemAdjoin, elimPos, cMFieldProperties_2, cMFieldProperties_3, Option.elim, hi, ite_true, hα]
  refine ⟨N, f, fun i => ?_, zXCondition_3 (recGt_2 _ _ _ _) (det e) ?_ ?_ (le_of_eq ?_),
    zXCondition_3 (ImpCongrRightData.subInProof_9 _) (det 0) (fun _ => .inl rfl) (fun _ _ _ => word) (le_of_eq ?_)⟩
  · linarith [hN i, logUnivLeLog (I := I) (j := j) (Y i.castSucc), valueNonneg_286 (I := I) (j := j) (Y i.succ)]
  · rintro (_ | u)
    · exact .inl rfl
    · obtain ⟨α, hα⟩ := level u
      exact .inr ⟨_, place u α α hα le_rfl⟩
  · rintro (_ | u) ω ω' h
    · exact word h
    · obtain ⟨α, hα⟩ := level u
      change ω.lab (x u) = ω'.lab (x u)
      rw [← hα, ← hLocGt]
      exact (hf _ ω ω').2 fun i hi => h _ (place u α i hα (Fin.castSucc_le_castSucc_iff.1 hi))
  · change -ioiLogUniv x I j = ∑ i, -(e i * derivMemW j / 2 * Real.log (Fintype.card (Fin (N i))))
    rw [succIdentity hx.1.1 e he h0 (hE.symm ▸ singleIdentity_16 hx.1.1)]
    simp only [← hLocGt, Fintype.card_fin, hN]
    rw [← castSuccEqSucc e h0 (fun i => logUniv_2 (Y i) I j) (by rw [logInProof_161, logUnivEqZero]), mul_sum, ← sum_neg_distrib]
    exact sum_congr rfl fun i _ => by ring
  · simp [mvPolynomialMatrix.subInProof_9, mvPolynomialMatrix.comapSubmodule, mvPolynomialMatrix.productSubmodules, idealMemAdjoin, elimPos]

private theorem mulMemIcc_2 {n : ℕ} {e : Fin n → ℝ} (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (j : ℕ) (i α : Fin n) :
    (if α ≤ i then e α * derivMemW j else 0) ∈ Set.Icc 0 (e i * derivMemW j) := by
  split_ifs with h
  · exact ⟨mul_nonneg (h0 α) (valuePos_10 j).le, mul_le_mul_of_nonneg_right (he h) (valuePos_10 j).le⟩
  · exact ⟨le_rfl, mul_nonneg (h0 i) (valuePos_10 j).le⟩

private theorem productSubmodulesLeExp (F : Flat) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) {n : ℕ} {e e' : Fin n → ℝ}
    (he : Monotone e) (h0 : ∀ i, 0 ≤ e i) (heImpl : Monotone e') (h0Impl : ∀ i, 0 ≤ e' i) {N : Fin n → ℕ}
    [Nonempty (∀ i, Fin (N i))] {C : ℝ} (hN : ∀ i, Real.log (N i) ≤ 2 ^ j * C) :
    (evalEqZero s (mvPolynomialMatrix.productSubmodules (idealMemAdjoin e N j)) (mvPolynomialMatrix.productSubmodules (idealMemAdjoin e' N j))).ex F G ≤
      ∏ i, Real.exp ((e' i - e i) ^ 2 / (2 * s) * C / G) := by
  refine (productSubmodulesLeProd F hs.le hG (fun i => elimPosGt _ _ _) fun i => elimPosGt _ _ _).trans
    (prod_le_prod₀ (fun i _ => kroneckerMapTraceEnd.valueNonneg_16 _ _ _) fun i _ => ?_)
  have : Nonempty (Fin (N i)) := Nonempty.map (fun f : ∀ i, Fin (N i) => f i) inferInstance
  refine (elimPosLeExp F (mul_nonneg (h0 i) (valuePos_10 j).le) (mul_nonneg (h0Impl i) (valuePos_10 j).le)
    (mulMemIcc_2 he h0 j i) (mulMemIcc_2 heImpl h0Impl j i) hs hG).trans (Real.exp_le_exp.2 (div_le_div_of_nonneg_right ?_ hG.le))
  rw [Fintype.card_fin]
  refine (mul_le_mul_of_nonneg_left (hN i) (by positivity)).trans_eq ?_
  rw [← sub_mul, mul_pow, powIdentity_43]
  field_simp
  ring

private theorem existsExpLog (F : Flat) (hx : TagCondition I x) {s G : ℝ} (hs : 0 < s) (hG : 0 < G) : ∃ B, ∀ j, #I ≤ j →
    (evalEqZero s (mvPolynomialMatrix.subInProof_9 _) (cMFieldProperties_2 I j x)).ex F G ≤ B ∧ (evalEqZero s (cMFieldProperties_2 I j x) (mvPolynomialMatrix.subInProof_9 _)).ex F G ≤ B := by
  obtain ⟨n, e, he, h0, h⟩ := cMFieldPropertiesLeLog hx
  refine ⟨∏ i, Real.exp (e i ^ 2 / (2 * s) * Real.log (Fintype.card (MatrixAckData I)) / G), fun j hj => ?_⟩
  obtain ⟨N, f, hN, h₁, h₂⟩ := h j hj
  have : Nonempty (∀ i, Fin (N i)) := (UniformDyadicSample.nonempty_of_isPushforward hj).map f
  constructor
  · refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 h₂ h₁) hG).trans ?_
    rw [comapSubmoduleIdentity_34]
    simpa using productSubmodulesLeExp F hs hG (e := 0) monotone_const (fun _ => le_rfl) he h0 hN
  · refine (kroneckerMapTraceEnd.ZXCondition.sumLeCard F (matrixInProof_132 h₁ h₂) hG).trans ?_
    rw [comapSubmoduleIdentity_34]
    simpa using productSubmodulesLeExp F hs hG (e' := 0) he h0 monotone_const (fun _ => le_rfl) hN

theorem atTopLeB (F : Flat) {x y : PartitionPath BinaryIndex} (hx : TagCondition I x) (hy : TagCondition I y) {s : ℝ} (hs : 0 < s) :
    ∃ B, ∀ᶠ j in atTop, (evalEqZero s (cMFieldProperties_2 I j y) (cMFieldProperties_2 I j x)).ex F s ≤ B := by
  obtain ⟨B, hB⟩ := existsExpLog F hx (half_pos hs) hs
  obtain ⟨B', hB'⟩ := existsExpLog F hy (half_pos hs) hs
  refine ⟨B * B', (eventually_ge_atTop #I).mono fun j hj => ?_⟩
  have h := kroneckerMapTraceEnd.ZXCondition.sumLeCard F (zXConditionShift (s / 2) (s / 2) (cMFieldProperties_2 I j y) (cMFieldProperties_2 I j x)) hs
  rw [add_halves, kroneckerMapTraceEnd.mulIdentity_46, shiftIdentity_6] at h
  exact h.trans (mul_le_mul (hB j hj).1 (hB' j hj).2 (kroneckerMapTraceEnd.valueNonneg_16 _ _ _) ((kroneckerMapTraceEnd.valueNonneg_16 _ _ _).trans (hB j hj).1))

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
