module

public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.DistCondition
public import Conjectures.EmberEdisonNumberTheory.AlpogeEffectiveRoth.P.Framework.TensorValuations.LabelSpaceGeometry.DataAt

@[expose] public section

open Finset Filter Topology

namespace ArithmeticProofFramework

namespace SubNonnegConvexOnTheory
variable {P : Type} {G : IccMaxData P}

theorem tendstoGtHyperfilter_3 {ψ : ℝ → ℝ} {ψ' r : ℝ} (h : HasDerivAt ψ ψ' r) (k : ℝ) :
    Tendsto (fun n : ℕ => n * (ψ (r + k / n) - ψ r)) (hyperfilter ℕ) (𝓝 (k * ψ')) := by
  have hc : Tendsto (fun n : ℕ => ‖(n : ℝ)‖) atTop atTop := tendsto_norm_atTop_atTop.comp tendsto_natCast_atTop_atTop
  have := (h.hasFDerivAt.lim k hc).mono_left Nat.hyperfilter_le_atTop
  simpa [div_eq_inv_mul] using this

theorem addIdentity_573 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aMemIntermediateField (G.aMemIntermediateField a b r) b τ) = G.d q (G.aMemIntermediateField a b (r + τ * (1 - r))) := by
  have h0 : 0 ≤ τ * (1 - r) := mul_nonneg hτ.1 (sub_nonneg.2 hr.2)
  have hm : r + τ * (1 - r) ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith [hr.1], by nlinarith [hr.2, hτ.2]⟩
  refine (convexIccEq _ (valueEqZero_238 G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [mulIdentity_52 G a b hr hm, mulIdentity_118 G a b hr, sub_add_cancel_left, abs_neg, abs_of_nonneg h0, mul_assoc]
  · rw [mulIdentity_118 G a b hm, mulIdentity_118 G a b hr]; ring

theorem mulIdentity_761 (a b q : P) {r τ : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (hτ : τ ∈ Set.Icc (0 : ℝ) 1) :
    G.d q (G.aMemIntermediateField (G.aMemIntermediateField a b r) a τ) = G.d q (G.aMemIntermediateField a b (r - τ * r)) := by
  have h0 : 0 ≤ τ * r := mul_nonneg hτ.1 hr.1
  have hm : r - τ * r ∈ Set.Icc (0 : ℝ) 1 := ⟨by nlinarith [hr.1, hτ.2], by linarith [hr.2]⟩
  refine (convexIccEq _ (valueEqZero_238 G hτ (le_of_eq ?_) (le_of_eq ?_)) q).symm
  · rw [mulIdentity_52 G a b hr hm, G.orCommEq _ a, mulIdentity_108 G a b hr, sub_sub_cancel, abs_of_nonneg h0, mul_assoc]
  · rw [G.orCommEq _ a, G.orCommEq _ a, mulIdentity_108 G a b hm, mulIdentity_108 G a b hr]; ring

noncomputable def aevalNeIdeal {Q : Type} (mvPolynomialEqLam : P → ℝ → Q) (a b : P) (α β t : ℝ) : Q :=
  if 0 ≤ t then mvPolynomialEqLam b (t / β) else mvPolynomialEqLam a (-t / α)

namespace SmulBoxSpanDisjointUnionRightData
variable {Q : Type} {G₁ : TensorValuation Q} {mvPolynomialEqLam : P → ℝ → Q}

theorem srcEqConst {z a b : P} (h : SmulBoxSpanDisjointUnionRightData G z G₁ mvPolynomialEqLam) (hab : G.d a b = G.d z a + G.d z b) (ha : 0 < G.d z a)
    (hb : 0 < G.d z b) (s t : ℝ) :
    G₁.d (aevalNeIdeal mvPolynomialEqLam a b (G.d z a) (G.d z b) s) (aevalNeIdeal mvPolynomialEqLam a b (G.d z a) (G.d z b) t) = |s - t| := by
  have topInProof : ∀ s t : ℝ, 0 ≤ s → t < 0 → G₁.d (mvPolynomialEqLam a (-t / G.d z a)) (mvPolynomialEqLam b (s / G.d z b)) = s - t := fun s t hs ht => by
    rw [h.addIdentity_203 hab (div_nonneg (by linarith) ha.le) (div_nonneg hs hb.le), div_mul_cancel₀ _ ha.ne',
      div_mul_cancel₀ _ hb.ne']
    ring
  unfold aevalNeIdeal
  split_ifs with hs ht ht
  · rw [h.mulIdentity_261 b (div_nonneg hs hb.le) (div_nonneg ht hb.le), ← sub_div, abs_div, abs_of_pos hb,
      div_mul_cancel₀ _ hb.ne']
  · rw [G₁.orCommEq, topInProof s t hs (not_le.1 ht), abs_of_nonneg (by linarith)]
  · rw [topInProof t s ht (not_le.1 hs), abs_sub_comm, abs_of_nonneg (by linarith)]
  · rw [h.mulIdentity_261 a (div_nonneg (by linarith) ha.le) (div_nonneg (by linarith) ha.le), ← sub_div, abs_div,
      abs_of_pos ha, div_mul_cancel₀ _ ha.ne', neg_sub_neg, abs_sub_comm]

theorem powBoundInProof_831 {a b q : P} {r κ : ℝ} (h : SmulBoxSpanDisjointUnionRightData G (G.aMemIntermediateField a b r) G₁ mvPolynomialEqLam) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hab : 0 < G.d a b) (hd : HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-κ * G.d a b) r) {s : ℝ} (hs : 0 ≤ s)
    (t : ℝ) : G₁.d (mvPolynomialEqLam q s) (aevalNeIdeal mvPolynomialEqLam a b (r * G.d a b) ((1 - r) * G.d a b) t) ^ 2 ≤
      t ^ 2 - 2 * (s * G.d q (G.aMemIntermediateField a b r)) * κ * t + (s * G.d q (G.aMemIntermediateField a b r)) ^ 2 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have h0 := hr.1
  have h1 := sub_pos.2 hr.2
  unfold aevalNeIdeal
  split_ifs with ht
  · have hτ : 0 ≤ t / ((1 - r) * G.d a b) := by positivity
    refine (h.powBoundInProof_286 b q hs hτ ((tendstoGtHyperfilter_3        hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [iccDistinct hτ] with n         ⟨hn, hn'⟩
      rw [addIdentity_573 a b q hr' hn', G.orCommEq       _ q]
      congr 4
      field_simp
    · rw [mulIdentity_118 G a b hr', G.orCommEq _ q]
      field_simp
      ring
  · have hτ : 0 ≤ -t / (r * G.d a b) := div_nonneg (by linarith) (by positivity)
    refine (h.powBoundInProof_286 a q hs hτ ((tendstoGtHyperfilter_3 hd (t / G.d a b)).congr' ?_)).trans_eq ?_
    · filter_upwards [iccDistinct hτ] with n ⟨hn, hn'⟩
      rw [mulIdentity_761 a b q hr' hn', G.orCommEq _ q]
      congr 4
      field_simp
      ring
    · rw [G.orCommEq _ a, mulIdentity_108 G a b hr', G.orCommEq _ q]
      field_simp
      ring

theorem cosSin_2 {a b q : P} {r θ : ℝ} (h : SmulBoxSpanDisjointUnionRightData G (G.aMemIntermediateField a b r) G₁ mvPolynomialEqLam) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hd : HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-Real.cos θ * G.d a b) r) (hab : 0 < G.d a b)
    (hγ : ∀ s t, G₁.d (aevalNeIdeal mvPolynomialEqLam a b (r * G.d a b) ((1 - r) * G.d a b) s)
      (aevalNeIdeal mvPolynomialEqLam a b (r * G.d a b) ((1 - r) * G.d a b) t) = |s - t|) {s : ℝ} (hs : 0 ≤ s) :
    DistCondition_5 G₁ (aevalNeIdeal mvPolynomialEqLam a b (r * G.d a b) ((1 - r) * G.d a b)) (mvPolynomialEqLam q s)
      (s • G.d q (G.aMemIntermediateField a b r) • !₂[Real.cos θ, Real.sin θ]) := by
  have hdist : ∀ t : ℝ, dist (s • G.d q (G.aMemIntermediateField a b r) • !₂[Real.cos θ, Real.sin θ] : EuclideanPlane) !₂[t, 0] ^ 2 =
      t ^ 2 - 2 * (s * G.d q (G.aMemIntermediateField a b r)) * Real.cos θ * t + (s * G.d q (G.aMemIntermediateField a b r)) ^ 2 := fun t => by
    simp only [distEqPow_7, PiLp.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
    linear_combination (s * G.d q (G.aMemIntermediateField a b r)) ^ 2 * Real.sin_sq_add_cos_sq θ
  refine distCondition G₁ hγ (fun t => (h.powBoundInProof_831 hr hab hd hs t).trans_eq (hdist t).symm) 0 ?_
  refine (pow_left_inj₀ (G₁.valueNonneg_14 ..) dist_nonneg two_ne_zero).1 ?_
  rw [hdist, aevalNeIdeal, ite_eq_left le_rfl, zero_div, G₁.orCommEq, h.mulIdentity_276 b q hs, G.orCommEq _ q]
  ring

end SmulBoxSpanDisjointUnionRightData

theorem distEqZero_2 {Q₁ : Type} {G₁ : IccMaxData Q₁} {mvPolynomialEqLam : P → ℝ → Q₁} {a b q : P} {r θ : ℝ}
    (h : SmulBoxSpanDisjointUnionRightData G (G.aMemIntermediateField a b r) G₁.toTensorValuation mvPolynomialEqLam) (hr : r ∈ Set.Ioo (0 : ℝ) 1) (hab : 0 < G.d a b)
    (hd : HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-Real.cos θ * G.d a b) r) {A B Q : EuclideanPlane}
    (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.aMemIntermediateField a b r) • !₂[Real.cos θ, Real.sin θ]) (hQ1Impl : 0 < Q 1) {T : ℝ} (hT : 1 < T) :
    ∃ f : EuclideanPlane → Q₁, (∀ p ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < T * Q 1}, ∀ p' ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < T * Q 1},
      G₁.d (f p) (f p') = dist p p') ∧ ∀ i, G₁.d (f (![A, B, Q] i)) (mvPolynomialEqLam (![a, b, q] i) 1) = 0 := by
  have hr' : r ∈ Set.Icc (0 : ℝ) 1 := Set.Ioo_subset_Icc_self hr
  have hT0Impl : 0 < T := one_pos.trans hT
  have hα : 0 < r * G.d a b := mul_pos hr.1 hab
  have hβ : 0 < (1 - r) * G.d a b := mul_pos (sub_pos.2 hr.2) hab
  have ha : G.d (G.aMemIntermediateField a b r) a = r * G.d a b := by rw [G.orCommEq, mulIdentity_108 G a b hr']
  have hb := mulIdentity_118 G a b hr'
  have hγ := h.srcEqConst (a := a) (b := b) (by rw [ha, hb]; ring) (ha ▸ hα) (hb ▸ hβ)
  rw [ha, hb] at hγ
  have hCosSinIdentity := h.cosSin_2 hr hd hab hγ hT0Impl.le
  rw [← hQ] at hCosSinIdentity
  obtain ⟨f, hf, hExpIdentity_4⟩ := existsDifferentiableOnExp G₁ hγ (Q := T • Q) (mul_pos hT0Impl hQ1Impl) hCosSinIdentity
  have hFilterIdentity_7 : ∀ s, G₁.d (f !₂[s, 0]) (aevalNeIdeal mvPolynomialEqLam a b (r * G.d a b) ((1 - r) * G.d a b) s) = 0 := fun s => by
    have := hExpIdentity_4 s 0 one_pos
    rw [sub_zero, one_smul, zero_smul, add_zero] at this
    rw [this, leftMemIccZeroLeOneEq]
  refine ⟨f, hf, fun i => ?_⟩
  fin_cases i
  · have := hFilterIdentity_7 (-(r * G.d a b))
    rwa [aevalNeIdeal, ite_eq_right (by linarith), neg_neg, div_self hα.ne', ← hA] at this
  · have := hFilterIdentity_7 ((1 - r) * G.d a b)
    rwa [aevalNeIdeal, ite_eq_left hβ.le, div_self hβ.ne', ← hB] at this
  · have hl : T⁻¹ < 1 := inv_lt_one_of_one_lt₀ hT
    have hf := hExpIdentity_4 0 T⁻¹ hl
    have hptImpl : ((1 - T⁻¹) • !₂[0, 0] + T⁻¹ • T • Q : EuclideanPlane) = Q := by
      ext i; fin_cases i <;> simp [hT0Impl.ne']
    rw [hptImpl, aevalNeIdeal, ite_eq_left le_rfl, zero_div] at hf
    show G₁.d (f Q) (mvPolynomialEqLam q 1) = 0
    rw [hf, G₁.orCommEq]
    refine valueEqZero_238 G₁ ⟨inv_nonneg.2 hT0Impl.le, hl.le⟩ (le_of_eq ?_) (le_of_eq ?_)
    · rw [h.mulIdentity_276 b q zero_le_one, h.mulIdentity_276 b q hT0Impl.le]
      field_simp
    · rw [h.mulIdentity_261 q zero_le_one hT0Impl.le, h.mulIdentity_276 b q hT0Impl.le, abs_of_nonpos (by linarith)]
      field_simp
      ring

theorem convexBound (h : ℝ) : Convex ℝ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} :=
  (convex_Ico (0 : ℝ) h).is_linear_preimage (f := fun w : EuclideanPlane => w 1) ⟨fun _ _ => rfl, fun _ _ => rfl⟩

theorem funPropContinuousMem {h : ℝ} {c : EuclideanPlane} (h0 : 0 < c 1) (h1 : c 1 < h) : {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < h} ∈ 𝓝 c :=
  (by fun_prop : Continuous fun w : EuclideanPlane => w 1).continuousAt.preimage_mem_nhds (Ico_mem_nhds h0 h1)

theorem distNonneg (G : IccMaxData P) (a b q : P) (r θ : ℝ) (hr : r ∈ Set.Ioo (0 : ℝ) 1)
    (hθ : θ ∈ Set.Ioo 0 Real.pi) (hab : 0 < G.d a b) (hq : 0 < G.d q (G.aMemIntermediateField a b r))
    (hd : HasDerivAt (fun s => G.d q (G.aMemIntermediateField a b s)) (-Real.cos θ * G.d a b) r)
    (A B Q c : EuclideanPlane) (hA : A = !₂[-(r * G.d a b), 0]) (hB : B = !₂[(1 - r) * G.d a b, 0])
    (hQ : Q = G.d q (G.aMemIntermediateField a b r) • !₂[Real.cos θ, Real.sin θ]) (hc : 0 < c 1) :
    ∃ F' : Flat, F'.IsPositivelyHomogeneous ∧ (∀ O, G.distLeAdd O → F'.distLeAdd O) ∧
      ∀ (x : LabelledTensor P) (N ε : ℝ) (l : x.V → Fin 3 → ℝ), x.SupportBoxLogCardLE N → 0 ≤ ε →
        (∀ v, (∀ i, 0 ≤ l v i) ∧ ∑ i, l v i = 1) →
        (∀ v, ∑ i, l v i * (G.d (x.y v) (![a, b, q] i) ^ 2 -
          dist (∑ j, l v j • ![A, B, Q] j) (![A, B, Q] i) ^ 2) ≤ ε ^ 2) →
        F'.val { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } ≤ G.val x + ε * N := by
  obtain ⟨Q₁, G₁, mvPolynomialEqLam, hmodImpl, hvalImpl, hcone⟩ := blowupImpl G (G.aMemIntermediateField a b r)
  have hQ1Impl : 0 < Q 1 := by simpa [hQ] using mul_pos hq (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
  have hT : 1 < 1 + c 1 / Q 1 := lt_add_of_pos_right _ (div_pos hc hQ1Impl)
  have carrierInProof_15 : (1 + c 1 / Q 1) * Q 1 = Q 1 + c 1 := by field_simp
  obtain ⟨f, hf, hEvalLeSingle⟩ := distEqZero_2 hcone hr hab hd hA hB hQ hQ1Impl hT
  rw [carrierInProof_15] at hf
  have hH := convexBound (Q 1 + c 1)
  have hmem : ∀ i, ![A, B, Q] i ∈ {w : EuclideanPlane | 0 ≤ w 1 ∧ w 1 < Q 1 + c 1} := fun i => by
    fin_cases i
    · simpa [hA] using add_pos hQ1Impl hc
    · simpa [hB] using add_pos hQ1Impl hc
    · simpa [hQ1Impl.le] using hc
  obtain ⟨F', hhom, discriminantInProof_6, hle⟩ := G₁.existsFlat_2 f _ hH c (funPropContinuousMem hc (lt_add_of_pos_left _ hQ1Impl)) hf
  refine ⟨F', hhom, fun O hO => discriminantInProof_6 O (hmodImpl O hO), fun x N ε l hN hε hl hvar => ?_⟩
  have homogeneousComponentMemMove : ∀ v, G₁.d (mvPolynomialEqLam (x.y v) 1) (f (∑ j, l v j • ![A, B, Q] j)) ≤ ε := fun v => by
    refine bBound_3 _ hε ((sumLeDist_2 _ f _ hH hf _ hmem _ (hl v).1 (hl v).2 _).trans (le_trans ?_ (hvar v)))
    refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (sub_le_sub_right ?_ _) ((hl v).1 i)
    rw [convexIccEq _ (hEvalLeSingle i)]
    exact pow_le_pow_left₀ (G₁.valueNonneg_14 ..) (hcone.leOfTendstoZeroLeOneLe _ _) 2
  have h1 := hle { x with y := fun v => ∑ j, l v j • ![A, B, Q] j - c } fun v => by
    rw [add_sub_cancel]
    exact hH.sum_mem (fun i _ => (hl v).1 i) (hl v).2 fun i _ => hmem i
  have h2 := G₁.logBoundAddLeAdd (x := { x with y := fun v => mvPolynomialEqLam (x.y v) 1 }) hN _ hε homogeneousComponentMemMove
  simp only [add_sub_cancel] at h1
  exact h1.trans (h2.trans (add_le_add_left (hvalImpl x) _))

end SubNonnegConvexOnTheory

end ArithmeticProofFramework
