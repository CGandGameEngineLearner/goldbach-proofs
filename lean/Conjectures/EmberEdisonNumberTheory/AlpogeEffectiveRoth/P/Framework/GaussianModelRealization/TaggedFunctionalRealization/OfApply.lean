module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.TaggedFunctionalRealization.LeLengthAppendOfLengthEqZero

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory

def expBound (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def of_applyInProof (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => expBound (φ b) b x

section of_applyInProof
variable {φ : ℝ → ℝ}

theorem measurableExpBound (c b : ℝ) : Measurable (expBound c b) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem expBoundEqENNReal (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, expBound c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [← lintegral_indicator_const measurableSet_Ici]
  rfl

theorem ofApplyEqExpBound (b : ℝ) (B : Finset ℝ) (x : ℝ) : of_applyInProof φ (insert b B) x = expBound (φ b) b x ⊔ of_applyInProof φ B x :=
  Finset.sup_insert

theorem measurableOfApply (B : Finset ℝ) : Measurable (of_applyInProof φ B) := by
  induction B using Finset.induction_on with
  | empty => exact measurable_const
  | insert b B _ ih => exact funext (ofApplyEqExpBound b B) ▸ (measurableExpBound _ _).sup ih

theorem ofApplyLeENNReal (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) : of_applyInProof φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold expBound
    split_ifs with hb
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb))
    · exact zero_le

theorem expBoundIdentity_2 (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) (x : ℝ) : expBound (φ b) b x ⊓ of_applyInProof φ B x = expBound (φ b') b x := by
  by_cases hx : b ≤ x
  · have top : of_applyInProof φ B x = ENNReal.ofReal (Real.exp (φ b')) := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.le_sup_of_le hb' (ite_eq_left (hb.trans hx)).ge)
      rw [expBound, ite_eq_left (((last c hc).trans hb).trans hx)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ (last c hc)))
    rw [top, expBound, expBound, ite_eq_left hx, ite_eq_left hx,
      inf_eq_right.2 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)))]
  · simp [expBound, hx]

theorem eNNRealLeOfApply (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤ ⨆ t : Finset ℚ, ∫⁻ x, of_applyInProof φ (t.image (↑)) x ∂μ := by
  have mono : Monotone fun t : Finset ℚ => of_applyInProof φ (t.image (↑)) :=
    fun _ _ hst _ => Finset.sup_mono (Finset.image_subset_image hst)
  rw [← lintegral_iSup_directed_of_measurable (fun _ => measurableOfApply _) mono.directed_le]
  refine lintegral_mono fun x => ?_
  obtain ⟨u, -, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have cont : Continuous fun y => ENNReal.ofReal (Real.exp (φ y)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto' ((cont.tendsto x).comp lim) fun n => le_iSup_of_le {u n} ?_
  simp [of_applyInProof, expBound, (lt n).le]

end of_applyInProof

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : CardMonoCondition E E}

def extendGt_2 (ρ : PreorderSubMonotoneTagData r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.zMemRange e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem extendGtIdentity (ρ : PreorderSubMonotoneTagData r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    extendGt_2 ρ e φ (insert b B) = ρ.zMemRange e b ⟨0, φ b⟩ ⊔ extendGt_2 ρ e φ B := by
  rw [extendGt_2, Finset.sup_insert, sup_assoc, extendGt_2]

theorem extendGtBound (ρ : PreorderSubMonotoneTagData r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.K ⟨0, 0⟩ ≤ extendGt_2 ρ e φ B := le_sup_right

theorem extendGtBound_2 (ρ : PreorderSubMonotoneTagData r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.zMemRange e b ⟨0, φ b⟩ ≤ extendGt_2 ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.zMemRange e b ⟨0, φ b⟩) hb)

variable (h : TagMatrixIccData r) {ρ : PreorderSubMonotoneTagData r} (W : AddMonoidAlgebraCondition ρ) {φ : ℝ → ℝ}
include h

theorem relEqExpBound (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.zMemRange e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, expBound c b x ∂(existsLogCard h W e).rankMeasure := by
  rw [expBoundEqENNReal, h.relEqENNReal_17, ← eNNRealEqRel h, ← realIdentity_3 h W, ofReal_measureReal]

theorem extendGtIdentity_2 (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) : ρ.zMemRange e b ⟨0, φ b⟩ ⊓ extendGt_2 ρ e φ B = ρ.zMemRange e b ⟨0, φ b'⟩ := by
  refine le_antisymm (le_trans (inf_le_inf_left _ ?_) (h.isGLBIdentityMatrixLe ρ e b _ ⟨0, φ b'⟩))
    (le_inf (univLe ρ e (hφ hb) le_rfl) ((univLe ρ e le_rfl hb).trans (extendGtBound_2 ρ e φ hb')))
  refine sup_le (Finset.sup_le fun c hc => (univLe ρ e (hφ (last c hc)) le_rfl).trans ?_) le_sup_right
  exact leRflLe ρ e c _

theorem relEqOfApply (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (extendGt_2 ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, of_applyInProof φ B x ∂(existsLogCard h W e).rankMeasure := by
  induction B using Finset.induction_on_max with
  | empty => simp [extendGt_2, of_applyInProof, ρ.M.relEqZero_2]
  | insert b B hB ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simp [extendGt_2, of_applyInProof, ρ.M.relIdentity, relEqExpBound h W]
    have hb' := B.max'_mem ne
    have addBound_58 := relIdentity_5 (leSupRightLe ρ e b ⟨0, φ b⟩) (extendGtBound ρ e φ B)
    rw [← extendGtIdentity, extendGtIdentity_2 h hφ e hb' B.le_max' (hB _ hb').le, ih, relEqExpBound h W e b (φ b),
      ← lintegral_add_left (measurableExpBound _ _)] at addBound_58
    refine (ENNReal.add_left_inj (relDistinct_5 h ρ e b (φ (B.max' ne)))).1 (addBound_58.trans ?_)
    rw [relEqExpBound h W, ← lintegral_add_left (measurableOfApply _)]
    refine lintegral_congr fun x => ?_
    rw [ofApplyEqExpBound, ← expBoundIdentity_2 hφ hb' B.le_max' (hB _ hb').le, max_add_min]

theorem relEqENNReal_34 (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit} (hK : ρ.K ⟨0, 0⟩ ≤ T)
    (below : ∀ b, ρ.zMemRange e b ⟨0, φ b⟩ ≤ T) (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (extendGt_2 ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(existsLogCard h W e).rankMeasure := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
  · obtain ⟨B, hB⟩ := span ε (by exact_mod_cast hε)
    refine (ρ.M.relBound_2 T (extendGt_2 ρ e φ B) _).trans ?_
    rw [add_comm, relEqOfApply h W hφ]
    exact add_le_add (lintegral_mono (ofApplyLeENNReal hφ B)) hB
  · refine (eNNRealLeOfApply hφ' _).trans (iSup_le fun t => ?_)
    rw [← relEqOfApply h W hφ]
    exact ρ.M.relBound_3 (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem eNNRealIdentity_5 (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(existsLogCard h W e).rankMeasure = ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  have := relEqENNReal_34 h W (φ := fun b => 0 + b) (fun _ _ hb => by simpa using hb) (by fun_prop) e
    le_sup_right (fun b => addBound_193 ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.relBound_32 ρ e 0 hε
      refine ⟨B, le_trans ?_ hB⟩
      simpa only [extendGt_2, sup_assoc, sup_idem] using
        ρ.M.relLeENNReal (ρ.U ⟨e, 0⟩) (extendGt_2 ρ e (fun b => 0 + b) B) (ρ.K ⟨0, 0⟩)
  simpa only [relEqENNReal_20 h, zero_add] using this.symm

theorem relBound_65 (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.zMemRange e b ⟨0, c⟩) ≤ ε := by
  have lim : Tendsto (fun b => ENNReal.ofReal (Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b))) atBot (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_mul (Real.exp c))
  obtain ⟨b, hb⟩ := (lim.eventually (ge_mem_nhds hε)).exists
  refine ⟨b, le_trans ?_ hb⟩
  have add := ρ.M.rel_add (leSupRightLe ρ e b ⟨0, c⟩) (leRflLe ρ e b c)
  rw [relEqENNReal_20 h, h.relEqENNReal_17, ← eNNRealEqRel h, ← ENNReal.ofReal_mul (Real.exp_pos c).le] at add
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top add.symm,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (valueNonneg_100 ρ e b))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (subLeExp h ρ e b) (Real.exp_pos c).le
  simpa [mul_sub] using this

theorem relEqENNReal_19 (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(existsLogCard h W ξ).rankMeasure := by
  rw [← ρ.M.relIdentity]
  refine relEqENNReal_34 h W (φ := fun x => max (x + β) β')
    (fun _ _ hb => max_le_max_right _ (by simpa using hb)) (by fun_prop) ξ le_sup_right (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (leRflLe ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (addBound_193 ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.relBound_32 ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b, hb⟩ := relBound_65 h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b B, ?_⟩
  set φ : ℝ → ℝ := fun x => max (x + β) β'
  have h₁ : ρ.M.rel (ρ.U ⟨ξ, β⟩) (extendGt_2 ρ ξ φ (insert b B)) ≤ ε / 2 := by
    refine (ρ.M.relBound _ (sup_le (Finset.sup_le fun c hc => ?_) (extendGtBound ρ ξ φ _))).trans hB
    exact (univLe ρ ξ ((add_comm β c).trans_le (le_max_left _ _)) le_rfl).trans
      (extendGtBound_2 ρ ξ φ (Finset.mem_insert_of_mem hc))
  have h₂ : ρ.M.rel (ρ.U ⟨0, β'⟩ ⊔ ρ.K ⟨0, 0⟩) (extendGt_2 ρ ξ φ (insert b B)) ≤ ε / 2 :=
    (ρ.M.relBound _ ((univLe ρ ξ (le_max_right _ _) le_rfl).trans
      (extendGtBound_2 ρ ξ φ (Finset.mem_insert_self b B)))).trans hb
  rw [sup_assoc, ← ENNReal.add_halves ε]
  exact (relBound_12 _ _ _).trans (add_le_add h₁ h₂)

end ArithmeticProofFramework.FlatRealization.IciInnerProductSpaceTheory
