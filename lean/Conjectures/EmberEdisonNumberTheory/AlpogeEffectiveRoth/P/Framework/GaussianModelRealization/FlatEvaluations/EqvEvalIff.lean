module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.UltrafilterRec
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PartitionPaths.UniformSampleSplitting
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.GaussianModels.GramRead
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.GaussianModelRealization.PlanarTensorFamilies.ProductSubmodules2

@[expose] public section

open Finset Filter Topology MeasureTheory
noncomputable section
namespace ArithmeticProofFramework.FlatRealization.FlatRecTheory

variable {I I' : Finset BinaryIndex} {x x' : PartitionPath BinaryIndex} {j : ℕ} {E E' : Finset ℝ}

private theorem eraseInProof_11 (h : RenamingCondition_2 x E) (h' : RenamingCondition_2 x E') {e : ℝ} (he : e ∉ E') :
    RenamingCondition_2 x (E.erase e) := by
  refine ⟨fun u hu => h.1 u (mem_of_mem_erase hu), fun s t hs hst H => ?_⟩
  have hE : ∀ u ∈ E, u ≠ e → u < s ∨ t ≤ u := fun u hu hNeInProof => H u (mem_erase.2 ⟨hNeInProof, hu⟩)
  by_cases hinImpl : e < s ∨ t ≤ e
  · exact h.2 s t hs hst fun u hu => if hu' : u = e then hu' ▸ hinImpl else hE u hu hu'
  obtain ⟨constantZeroNumberField, het⟩ : s ≤ e ∧ e < t := by simpa [not_or] using hinImpl
  obtain ⟨e', heImpl, hminImpl⟩ := exists_min_image ((insert t E').filter (e < ·)) id ⟨t, by simp [het]⟩
  have hee' : e < e' := (mem_filter.1 heImpl).2
  have hMemFilterIdentity_10 : e' ≤ t := hminImpl t (by simp [het])
  have h₁ : x s = x e := h.2 s e hs constantZeroNumberField fun u hu =>
    if hu' : u = e then .inr hu'.ge else (hE u hu hu').imp_right (het.le.trans ·)
  have h₂ : x e = x e' := h'.2 e e' (hs.trans_le constantZeroNumberField) hee'.le fun u hu =>
    (lt_or_gt_of_ne fun H : u = e => he (H ▸ hu)).imp_right fun H => hminImpl u (by simp [hu, H])
  have h₃ : x e' = x t := h.2 e' t (hs.trans_le (constantZeroNumberField.trans hee'.le)) hMemFilterIdentity_10 fun u hu =>
    if hu' : u = e then .inl (hu' ▸ hee') else (hE u hu hu').imp_left (·.trans_le (constantZeroNumberField.trans hee'.le))
  exact h₁.trans (h₂.trans h₃)

open Classical in
private theorem eMembership_7 (E : Finset ℝ) (h : RenamingCondition_2 x E) :
    RenamingCondition_2 x (E.filter fun e => ∀ E', RenamingCondition_2 x E' → e ∈ E') := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hallImpl : ∀ e ∈ E, ∀ E', RenamingCondition_2 x E' → e ∈ E'
    · rwa [filter_true_of_mem hallImpl]
    push Not at hallImpl
    obtain ⟨e, heE, E', hEImpl, he⟩ := hallImpl
    have := ih (E.erase e) (erase_ssubset heE) (eraseInProof_11 h hEImpl he)
    rwa [filter_erase, erase_eq_of_notMem] at this
    exact fun H => he ((mem_filter.1 H).2 E' hEImpl)

theorem diteEqLeftEMembership (h : RenamingCondition_2 x E) : RenamingCondition_2 x (singleIdentity_5 x) := by
  have h' : ∃ E, RenamingCondition_2 x E := ⟨E, h⟩
  rw [singleIdentity_5, dite_eq_left h']
  exact eMembership_7 _ h'.choose_spec

theorem singleIdentity_16 (hx : x.IsFinitelySupportedFiltration) : RenamingCondition_2 x (singleIdentity_5 x) := diteEqLeftEMembership (existsElimInrMatrix hx).choose_spec

theorem eInclusion (h : RenamingCondition_2 x E) : singleIdentity_5 x ⊆ E := by
  classical
  intro e he
  rw [singleIdentity_5, dite_eq_left ⟨E, h⟩] at he
  exact (mem_filter.1 he).2 E h

theorem ePosInProof {e : ℝ} (he : e ∈ singleIdentity_5 x) : 0 < e := by
  by_cases h : ∃ E, RenamingCondition_2 x E
  · exact (diteEqLeftEMembership h.choose_spec).1 e he
  · simp [singleIdentity_5, dite_eq_right h] at he

theorem aevalIffEqTop_2 {t : ℝ} (ht : 0 < t) : (PartitionPath.zero : PartitionPath BinaryIndex) t = ⊤ := by
  simp [PartitionPath.zero, PartitionPath.F, ht.not_ge]

theorem aevalIffEqEmpty : singleIdentity_5 PartitionPath.zero = ∅ :=
  subset_empty.1 (eInclusion ⟨by simp, fun _ _ hs hst _ => by rw [aevalIffEqTop_2 hs, aevalIffEqTop_2 (hs.trans_le hst)]⟩)

theorem aevalIffEqZero_3 : ioiLogUniv PartitionPath.zero I j = 0 := by
  rw [ioiLogUniv, setIntegral_congr_fun (g := fun _ => 0) measurableSet_Ioi fun t ht => by
    simp only [aevalIffEqTop_2 ht, logUnivEqZero]]
  simp

private theorem evalIffImage (h : RenamingCondition_2 x E) {y : ℝ} (hy : 0 < y) :
    RenamingCondition_2 (x.dilate y) (E.image (y * ·)) := by
  refine ⟨fun u hu => ?_, fun s t hs hst H => ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hu
    exact mul_pos hy (h.1 e he)
  · refine h.2 _ _ (div_pos hs hy) (by gcongr) fun e he => ?_
    rw [lt_div_iff₀' hy, div_le_iff₀' hy]
    exact H _ (mem_image_of_mem _ he)

theorem evalIffIff_2 (hx : x.IsFinitelySupportedFiltration) {y : ℝ} (hy : 0 < y) {e : ℝ} : y * e ∈ singleIdentity_5 (x.dilate y) ↔ e ∈ singleIdentity_5 x := by
  have h₁ := evalIffImage (singleIdentity_16 hx) hy
  have h₂ := evalIffImage (diteEqLeftEMembership h₁) (inv_pos.2 hy)
  have hx' : (x.dilate y).dilate y⁻¹ = x := funext fun t => by
    rw [PartitionPath.dilate, PartitionPath.dilate, div_inv_eq_mul, mul_div_cancel_right₀ _ hy.ne']
  rw [hx'] at h₂
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨e', heImpl, h'⟩ := mem_image.1 (eInclusion h₁ h)
    exact mul_left_cancel₀ hy.ne' h' ▸ heImpl
  · obtain ⟨e', heImpl, rfl⟩ := mem_image.1 (eInclusion h₂ h)
    rwa [mul_inv_cancel_left₀ hy.ne']

theorem evalIffEqMul_9 {y : ℝ} (hy : 0 < y) : ioiLogUniv (x.dilate y) I j = y * ioiLogUniv x I j := by
  have h := integral_comp_mul_right_Ioi (fun t => logUniv_2 (x t) I j) 0 (inv_pos.2 hy)
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  simp only [ioiLogUniv, PartitionPath.dilate, div_eq_mul_inv _ y, h]
  ring

theorem strictMonoEqUniv (hE : ∀ e ∈ E, 0 < e) : ∃ (n : ℕ) (e : Fin (n + 1) → ℝ), StrictMono e ∧ e 0 = 0 ∧
    univ.image (fun α : Fin n => e α.succ) = E := by
  refine ⟨#E, Fin.cons 0 (E.orderEmbOfFin rfl), ?_, rfl, ?_⟩
  · exact Fin.strictMono_cons.2 ⟨fun α => hE _ (E.orderEmbOfFin_mem rfl α), (E.orderEmbOfFin rfl).strictMono⟩
  · simp only [Fin.cons_succ]
    exact E.image_orderEmbOfFin_univ rfl

theorem valuePos_10 (j : ℕ) : 0 < derivMemW j := by unfold derivMemW; positivity

theorem powIdentity_43 (j : ℕ) : derivMemW j ^ 2 = 2 / 2 ^ j := Real.sq_sqrt (by positivity)

theorem tendstoGtAtTop_48 : Tendsto (fun j : ℕ => derivMemW j * (j + 1)) atTop (𝓝 0) := by
  have h := (tendsto_pow_const_div_const_pow_of_one_lt 2 (one_lt_two (α := ℝ))).comp (tendsto_add_atTop_nat 1)
  have h' := (h.const_mul 4).sqrt
  rw [mul_zero, Real.sqrt_zero] at h'
  refine h'.congr fun j => ?_
  rw [Real.sqrt_eq_iff_mul_self_eq (by simp only [Function.comp]; positivity) (by have := valuePos_10 j; positivity),
    ← sq, mul_pow, powIdentity_43]
  simp only [Function.comp]
  push_cast
  field_simp
  ring

theorem tendstoAtTop_2 : Tendsto derivMemW atTop (𝓝 0) :=
  squeeze_zero (fun j => (valuePos_10 j).le)
    (fun j => le_mul_of_one_le_right (valuePos_10 j).le (le_add_of_nonneg_left j.cast_nonneg)) tendstoGtAtTop_48

theorem iteEqRightNotGeEq_2 {t : ℝ} (ht : 0 < t) : x.add x' t = x t ⊓ x' t := ite_eq_right ht.not_ge

theorem unionBound (hd : Disjoint I I') (hx : TagCondition I x) (hx' : TagCondition I' x') : ∃ C : ℝ, ∀ j, #(I ∪ I') ≤ j →
    |ioiLogUniv (x.add x') (I ∪ I') j - (ioiLogUniv x I j + ioiLogUniv x' I' j)| ≤ C * (derivMemW j * (j + 1)) := by
  obtain ⟨C, hC⟩ := subringLeLogUniv I I' hd
  have hp := (hx.add hx').1.1
  have hE : ∀ e ∈ singleIdentity_5 x ∪ singleIdentity_5 x' ∪ singleIdentity_5 (x.add x'), 0 < e := fun e he => by
    simp only [mem_union] at he
    rcases he with (he | he) | he <;> exact ePosInProof he
  obtain ⟨n, e, he, h0, hOneLeMul_5⟩ := strictMonoEqUniv hE
  refine ⟨(∑ α : Fin n, (e α.succ - e α.castSucc)) * C / 2, fun j hj => ?_⟩
  rw [succIdentity hp e he h0 (hOneLeMul_5 ▸ (singleIdentity_16 hp).mono subset_union_right hE),
    succIdentity hx.1.1 e he h0 (hOneLeMul_5 ▸ (singleIdentity_16 hx.1.1).mono (subset_union_left.trans subset_union_left) hE),
    succIdentity hx'.1.1 e he h0
      (hOneLeMul_5 ▸ (singleIdentity_16 hx'.1.1).mono (subset_union_right.trans subset_union_left) hE),
    ← mul_add, ← mul_sub, ← sum_add_distrib, ← sum_sub_distrib, abs_mul, abs_of_pos (half_pos (valuePos_10 j))]
  calc _ ≤ derivMemW j / 2 * ∑ α : Fin n, (e α.succ - e α.castSucc) * (C * (j + 1)) := by
        refine mul_le_mul_of_nonneg_left ((abs_sum_le_sum_abs _ _).trans (sum_le_sum fun α _ => ?_))
          (half_pos (valuePos_10 j)).le
        have hα : 0 < e α.succ := h0 ▸ he α.succ_pos
        have hstepImpl : 0 ≤ e α.succ - e α.castSucc := sub_nonneg.2 (he α.castSucc_lt_succ).le
        obtain ⟨h₁, h₂⟩ := hC j hj _ _ (hx.2.pos _ hα) (hx'.2.pos _ hα)
        rw [← mul_add, ← mul_sub, abs_mul, abs_of_nonneg hstepImpl, iteEqRightNotGeEq_2 hα, abs_sub_comm,
          abs_of_nonneg (sub_nonneg.2 h₁)]
        exact mul_le_mul_of_nonneg_left (by linarith) hstepImpl
    _ = _ := by rw [← sum_mul]; ring

theorem recGt_2 (I : Finset BinaryIndex) (j : ℕ) (x : PartitionPath BinaryIndex) (E : Finset ℝ) :
    ImpCongrRightData (cMFieldProperties_3 I j x E) fun ω => Option.rec ω fun e => ω.lab (x e) where
  one _ := by classical exact ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero _ _ h := by
    classical
    refine ite_eq_right fun H => h (funext ?_)
    rintro (_ | e)
    exacts [H.1, H.2 e]
  wt _ _ := rfl

theorem normIdentity_14 (a : ℝ) : ‖(!₂[a, 0] : EuclideanPlane)‖ = |a| := by
  simp [EuclideanSpace.norm_eq, Real.sqrt_sq_eq_abs]

theorem mulBoundInProof_110 {R : ℝ} (hR : 0 ≤ R) (h : ∀ e ∈ E, |e| ≤ R) : (cMFieldProperties_3 I j x E).idealMembership ≤ R * derivMemW j := by
  refine Real.iSup_le ?_ (mul_nonneg hR (valuePos_10 j).le)
  rintro (_ | e)
  · exact norm_zero.trans_le (mul_nonneg hR (valuePos_10 j).le)
  · refine (normIdentity_14 _).trans_le ?_
    rw [abs_mul, abs_of_pos (valuePos_10 j)]
    exact mul_le_mul_of_nonneg_right (h e e.2) (valuePos_10 j).le

theorem tendstoGtAtTop_12 (I : Finset BinaryIndex) (x : PartitionPath BinaryIndex) :
    Tendsto (fun j => (cMFieldProperties_2 I j x).idealMembership) atTop (𝓝 0) := by
  have h := tendstoAtTop_2.const_mul (∑ e ∈ singleIdentity_5 x, |e|)
  rw [mul_zero] at h
  exact squeeze_zero (fun j => mvPolynomialMatrix.valueNonneg_30 _) (fun j => mulBoundInProof_110 (sum_nonneg fun _ _ => abs_nonneg _)
    fun e he => single_le_sum (f := fun e : ℝ => |e|) (fun _ _ => abs_nonneg _) he) h

private theorem inlInProof_43 {e : mvPolynomialMatrix (UniformDyadicSample I j)} {ψ} (he : ImpCongrRightData e ψ) (hd : ∀ l, e.d l = 0) (hw : e.finsuppStrictBound = 0)
    (l₀ : e.L) (h₀ : ∀ ω ω', ψ ω l₀ = ψ ω' l₀ → ω = ω') : e.MvPolynomialLenData :=
  ⟨zXCondition_3 he (ImpCongrRightData.subInProof_9 _) (fun l => .inl (hd l)) (fun l _ _ h => by rw [h () (hd l).symm]) hw.le,
    zXCondition_3 (ImpCongrRightData.subInProof_9 _) he (fun _ => .inl rfl) (fun _ _ _ h => h₀ _ _ (h l₀ (hd l₀))) hw.ge⟩

theorem aevalIff_13 : (cMFieldProperties_2 I j PartitionPath.zero).MvPolynomialLenData := by
  refine inlInProof_43 (recGt_2 _ _ _ _) ?_ (neg_eq_zero.2 aevalIffEqZero_3) none fun _ _ h => h
  rintro (_ | ⟨e, he⟩)
  · rfl
  · simp [aevalIffEqEmpty] at he

theorem eqvInProof_12 : (cMFieldProperties_2 I j x).matrixGeneralLinearGroup.Eqv (cMFieldProperties_2 I j x) := by
  have hd : ∀ l, (cMFieldProperties_2 I j x).matrixGeneralLinearGroup.d l = (cMFieldProperties_2 I j x).d l := by
    rintro (_ | e) <;> ext i <;> fin_cases i <;> simp [mvPolynomialMatrix.matrixGeneralLinearGroup, cMFieldProperties_2, cMFieldProperties_3, recInProof_2]
  exact ⟨zXCondition_3 (recGt_2 _ _ _ _).matrixGeneralLinearGroup (recGt_2 _ _ _ _) (fun l => .inr ⟨l, (hd l).symm⟩)
      (fun l _ _ h => h l (hd l).symm) le_rfl,
    zXCondition_3 (recGt_2 _ _ _ _) (recGt_2 _ _ _ _).matrixGeneralLinearGroup (fun l => .inr ⟨l, hd l⟩) (fun l _ _ h => h l (hd l)) le_rfl⟩

theorem eqvEvalIff (hx : x.IsFinitelySupportedFiltration) {y : ℝ} (hy : 0 ≤ y) : (cMFieldProperties_2 I j (aevalIffEvalIff x y)).Eqv ((cMFieldProperties_2 I j x).evalIff y) := by
  rcases hy.eq_or_lt with rfl | hy
  · have h : ((cMFieldProperties_2 I j x).evalIff 0).MvPolynomialLenData :=
      inlInProof_43 ((recGt_2 _ _ _ _).evalIff 0) (fun l => zero_smul ℝ _) (zero_mul _) none fun _ _ h => h
    rw [aevalIffEvalIff, ite_eq_left le_rfl]
    exact ⟨aevalIff_13.1.trans h.2, h.1.trans aevalIff_13.2⟩
  rw [aevalIffEvalIff, ite_eq_right hy.not_ge]
  have hw : (cMFieldProperties_2 I j (x.dilate y)).finsuppStrictBound = ((cMFieldProperties_2 I j x).evalIff y).finsuppStrictBound :=
    (congrArg Neg.neg (evalIffEqMul_9 hy)).trans (mul_neg _ _).symm
  have hd : ∀ (e : singleIdentity_5 x) (e' : singleIdentity_5 (x.dilate y)), y * e = e' →
      ((cMFieldProperties_2 I j x).evalIff y).d (some e) = (cMFieldProperties_2 I j (x.dilate y)).d (some e') := fun e e' h => by
    ext i
    fin_cases i <;> simp [mvPolynomialMatrix.evalIff, cMFieldProperties_2, cMFieldProperties_3, ← h, mul_assoc]
  have hx' : ∀ (e e' : ℝ), y * e = e' → x.dilate y e' = x e := fun e e' h => by
    rw [← h, PartitionPath.dilate, mul_div_cancel_left₀ _ hy.ne']
  have h₀ : ((cMFieldProperties_2 I j x).evalIff y).d none = 0 := smul_zero y
  have down : ∀ e' : singleIdentity_5 (x.dilate y), ∃ e : singleIdentity_5 x, y * e = e' := fun e' =>
    have h : y * (e' / y) = e' := mul_div_cancel₀ _ hy.ne'
    ⟨⟨e' / y, (evalIffIff_2 hx hy).1 (h.symm ▸ e'.2)⟩, h⟩
  refine ⟨zXCondition_3 (recGt_2 _ _ _ _) ((recGt_2 _ _ _ _).evalIff y) ?_ ?_ hw.le,
    zXCondition_3 ((recGt_2 _ _ _ _).evalIff y) (recGt_2 _ _ _ _) ?_ ?_ hw.ge⟩
  · rintro (_ | e')
    · exact .inl rfl
    · exact .inr ⟨some _, hd _ _ (down e').choose_spec⟩
  · rintro (_ | e') ω ω' h
    · exact h none h₀
    · obtain ⟨e, he⟩ := down e'
      change ω.lab (x.dilate y e') = ω'.lab (x.dilate y e')
      rw [hx' _ _ he]
      exact h (some e) (hd _ _ he)
  · rintro (_ | e)
    · exact .inl h₀
    · exact .inr ⟨some ⟨_, (evalIffIff_2 hx hy).2 e.2⟩, (hd _ _ rfl).symm⟩
  · rintro (_ | e) ω ω' h
    · exact h none h₀.symm
    · change ω.lab (x e) = ω'.lab (x e)
      rw [← hx' e _ rfl]
      exact h (some ⟨_, (evalIffIff_2 hx hy).2 e.2⟩) (hd _ _ rfl).symm

end ArithmeticProofFramework.FlatRealization.FlatRecTheory
