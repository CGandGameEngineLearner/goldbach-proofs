import Mathlib
import Conjectures.EdgePublic.FerroDiffusiveQuantumStatesAndTimeLaws.FreeDensExp

/-
Complete proof of Conjunct 1 (`conjunct1_bo3`, Eq. (Bo3)).
-/

noncomputable section
open scoped BigOperators Real ComplexConjugate Matrix Classical

namespace FerroDQSTL

private lemma re_integral_eq_integral_re_b3 {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {f : α → ℂ} (hf : MeasureTheory.Integrable f μ) :
    (∫ x, f x ∂μ).re = ∫ x, (f x).re ∂μ :=
  (Complex.reCLM.integral_comp_comm (φ := f) hf).symm

private lemma integrable_finset_sum_b3 {α ι : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    MeasureTheory.Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact MeasureTheory.integrable_zero _ _ _
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private lemma integral_finset_sum_b3 {α ι : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    (s : Finset ι) (f : ι → α → ℂ) (hf : ∀ i ∈ s, MeasureTheory.Integrable (f i) μ) :
    ∫ x, ∑ i ∈ s, f i x ∂μ = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [MeasureTheory.integral_add (hf a (Finset.mem_insert_self a s))
      (integrable_finset_sum_b3 s f fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private lemma integral_mul_le_sqrt_sq_b3 {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {a b : α → ℝ} (ha : ∀ x, 0 ≤ a x) (hb : ∀ x, 0 ≤ b x)
    (hi1 : MeasureTheory.Integrable (fun x => a x ^ 2) μ)
    (hi2 : MeasureTheory.Integrable (fun x => b x ^ 2) μ)
    (him : MeasureTheory.Integrable (fun x => a x * b x) μ) :
    ∫ x, a x * b x ∂μ ≤ Real.sqrt (∫ x, a x ^ 2 ∂μ) * Real.sqrt (∫ x, b x ^ 2 ∂μ) := by
  let A := ∫ x, a x ^ 2 ∂μ
  let B := ∫ x, b x ^ 2 ∂μ
  let C := ∫ x, a x * b x ∂μ
  have hA : 0 ≤ A := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hB : 0 ≤ B := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
  have hC : 0 ≤ C := MeasureTheory.integral_nonneg fun x => mul_nonneg (ha x) (hb x)
  have hq : ∀ s : ℝ, 0 ≤ s ^ 2 * A - 2 * s * C + B := fun s => by
    have hnn : 0 ≤ ∫ x, (s * a x - b x) ^ 2 ∂μ := MeasureTheory.integral_nonneg fun _ => sq_nonneg _
    have h1 := hi1.const_mul (s ^ 2)
    have h2 := him.const_mul (2 * s)
    have heq : ∫ x, (s * a x - b x) ^ 2 ∂μ = s ^ 2 * A - 2 * s * C + B := by
      have hfn : (fun x => (s * a x - b x) ^ 2) = fun x => (s ^ 2 * a x ^ 2 - (2 * s) * (a x * b x)) + b x ^ 2 :=
        funext fun _ => by ring
      have h12 : ∫ x, s ^ 2 * a x ^ 2 - 2 * s * (a x * b x) ∂μ = s ^ 2 * A - 2 * s * C := by
        have := MeasureTheory.integral_sub h1 h2
        rw [MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul] at this
        exact this
      have h123 : ∫ x, (s ^ 2 * a x ^ 2 - 2 * s * (a x * b x)) + b x ^ 2 ∂μ =
          (∫ x, s ^ 2 * a x ^ 2 - 2 * s * (a x * b x) ∂μ) + B :=
        MeasureTheory.integral_add (h1.sub h2) hi2
      rw [hfn, h123, h12]
    linarith
  have hsq : C ^ 2 ≤ A * B := by
    by_cases hA0 : A = 0
    · by_contra hlt; push Not at hlt
      have hCpos : 0 < C := by nlinarith
      have := hq ((B + 1) / (2 * C))
      rw [hA0, mul_zero, zero_sub] at this
      have hc : 2 * ((B + 1) / (2 * C)) * C = B + 1 := by field_simp [hCpos.ne']
      linarith
    · have hAp : 0 < A := lt_of_le_of_ne hA (Ne.symm hA0)
      have := hq (C / A)
      have he : (C / A) ^ 2 * A - 2 * (C / A) * C + B = (A * B - C ^ 2) / A := by
        field_simp [hAp.ne']; ring
      rw [he] at this
      have hnn := (div_nonneg_iff.mp this).resolve_right (fun h => by linarith [h.2])
      linarith [hnn.1]
  rw [← Real.sqrt_mul hA]
  exact Real.le_sqrt_of_sq_le hsq

private lemma freeDens_term_norm_le_b3 (sel : Bool) {t b : ℝ} {p : ℕ}
    (hw_nn : ∀ a : O, 0 ≤ w sel t b a) (hZ_pos : 0 < Zcont sel t b)
    (a : {a : O // number a = p}) (x y : Cp p) :
    ‖((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y)‖ ≤
      (w sel t b a.1 / Zcont sel t b) * (p.factorial : ℝ) := by
  have hc : 0 ≤ w sel t b a.1 / Zcont sel t b := div_nonneg (hw_nn a.1) hZ_pos.le
  rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
  calc (w sel t b a.1 / Zcont sel t b) * ‖Phi a.1 a.2 x‖ * ‖Phi a.1 a.2 y‖
      ≤ (w sel t b a.1 / Zcont sel t b) * (Real.sqrt (p.factorial : ℝ) * Real.sqrt (p.factorial : ℝ)) := by
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left (mul_le_mul (norm_Phi_le a.1 a.2 x) (norm_Phi_le a.1 a.2 y)
          (norm_nonneg _) (Real.sqrt_nonneg _)) hc
    _ = (w sel t b a.1 / Zcont sel t b) * (p.factorial : ℝ) := by
        rw [Real.mul_self_sqrt (Nat.cast_nonneg _)]

private lemma sec_l2_norm_eq_b3 {l p : ℕ} (v : FerroSpinGap.HSec l p → ℂ) :
    Real.sqrt (∫ x, ‖J_l v x‖ ^ 2 ∂mc p) = secNorm v := by
  unfold secNorm secNormSq; congr 1
  have h := congrArg Complex.re (J_l_isometry v v)
  have hre := re_integral_eq_integral_re_b3 (f := fun x => star (J_l v x) * J_l v x)
    ((J_l_memLp v).star.integrable_mul (J_l_memLp v))
  have hl : (∫ x, star (J_l v x) * J_l v x ∂mc p).re = ∫ x, ‖J_l v x‖ ^ 2 ∂mc p := by
    rw [hre]; exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re])
  have hr : (secInner v v).re = ∑ A, ‖v A‖ ^ 2 := by
    unfold secInner; rw [Complex.re_sum]
    exact Finset.sum_congr rfl fun A _ => by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  linarith

private lemma phi_l2_norm_eq_b3 {p : ℕ} (a : O) (ha : number a = p) :
    Real.sqrt (∫ x, ‖Phi a ha x‖ ^ 2 ∂mc p) = 1 := by
  have h := congrArg Complex.re (Phi_orthonormal a a ha ha)
  simp only [↓reduceIte, Complex.one_re] at h
  have hre := re_integral_eq_integral_re_b3 (f := fun x => star (Phi a ha x) * Phi a ha x)
    ((Phi_memLp a ha).star.integrable_mul (Phi_memLp a ha))
  have hl : (∫ x, star (Phi a ha x) * Phi a ha x ∂mc p).re = ∫ x, ‖Phi a ha x‖ ^ 2 ∂mc p := by
    rw [hre]; exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => by
      dsimp only; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re])
  rw [← hl, h, Real.sqrt_one]

private lemma sec_mu_res_norm_bound {k l p : ℕ} {μ : Fin k → ℝ} (hμ_nn : ∀ r, 0 ≤ μ r)
    {u wRes uPrj : Fin k → FerroSpinGap.HSec l p → ℂ}
    (hu_orth : ∀ i j, secInner (u i) (u j) = if i = j then 1 else 0)
    (hu_sub : ∀ r, u r + (-wRes r) = uPrj r)
    {δres η : ℝ} (hδres_pos : 0 < δres)
    (hδ1 : δres ≤ η / 9) (hδ2 : δres ≤ (η / 9) ^ 2)
    (hsum_mu_le : ∑ r : Fin k, μ r ≤ 1)
    (hR_le : ∑ r : Fin k, μ r * secNormSq (wRes r) ≤ δres) :
    ∑ r : Fin k, μ r * (secNorm (wRes r) * secNorm (u r) + secNorm (uPrj r) * secNorm (wRes r)) ≤ η / 3 := by
  have _ := hδres_pos
  have hnorm_sum : ∑ r : Fin k, μ r * secNorm (wRes r) ≤ Real.sqrt δres := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun r : Fin k => Real.sqrt (μ r))
      (fun r : Fin k => Real.sqrt (μ r) * secNorm (wRes r))
    have hl : ∑ r : Fin k, Real.sqrt (μ r) * (Real.sqrt (μ r) * secNorm (wRes r)) = ∑ r, μ r * secNorm (wRes r) :=
      Finset.sum_congr rfl fun r _ => by rw [← mul_assoc, Real.mul_self_sqrt (hμ_nn r)]
    have hr1 : ∑ r : Fin k, Real.sqrt (μ r) ^ 2 = ∑ r, μ r :=
      Finset.sum_congr rfl fun r _ => Real.sq_sqrt (hμ_nn r)
    have hr2 : ∑ r : Fin k, (Real.sqrt (μ r) * secNorm (wRes r)) ^ 2 = ∑ r, μ r * secNormSq (wRes r) :=
      Finset.sum_congr rfl fun r _ => by rw [mul_pow, Real.sq_sqrt (hμ_nn r), secNorm_sq]
    rw [hl, hr1, hr2] at hcs
    exact Real.le_sqrt_of_sq_le (hcs.trans (by
      nlinarith [Finset.sum_nonneg fun r (_ : r ∈ Finset.univ) => mul_nonneg (hμ_nn r) (secNormSq_nonneg (wRes r))]))
  calc ∑ r : Fin k, μ r * (secNorm (wRes r) * secNorm (u r) + secNorm (uPrj r) * secNorm (wRes r))
      ≤ ∑ r : Fin k, μ r * (2 * secNorm (wRes r) + secNormSq (wRes r)) :=
        Finset.sum_le_sum fun r _ => mul_le_mul_of_nonneg_left (by
          have hu1 : secNorm (u r) = 1 := by
            unfold secNorm
            have h := congrArg Complex.re (hu_orth r r)
            simp only [↓reduceIte, Complex.one_re] at h
            have hsq1 : secNormSq (u r) = 1 := by
              rw [← h]; unfold secInner secNormSq; rw [Complex.re_sum]
              exact Finset.sum_congr rfl fun A _ => by
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            rw [hsq1, Real.sqrt_one]
          have hp_le : secNorm (uPrj r) ≤ 1 + secNorm (wRes r) := by
            have h := secNorm_add_le (u r) (-wRes r)
            rw [hu_sub r] at h
            have hneg : secNorm (-wRes r) = secNorm (wRes r) := by
              unfold secNorm secNormSq; congr 1; exact Finset.sum_congr rfl fun A _ => by simp
            rw [hu1, hneg] at h; exact h
          nlinarith [secNorm_nonneg (wRes r), secNorm_sq (wRes r)]) (hμ_nn r)
    _ = 2 * (∑ r : Fin k, μ r * secNorm (wRes r)) + ∑ r : Fin k, μ r * secNormSq (wRes r) := by
        calc ∑ r : Fin k, μ r * (2 * secNorm (wRes r) + secNormSq (wRes r))
            = ∑ r : Fin k, (2 * (μ r * secNorm (wRes r)) + μ r * secNormSq (wRes r)) :=
              Finset.sum_congr rfl fun _ _ => by ring
          _ = (∑ r : Fin k, 2 * (μ r * secNorm (wRes r))) + ∑ r : Fin k, μ r * secNormSq (wRes r) :=
              Finset.sum_add_distrib
          _ = _ := by rw [← Finset.mul_sum]
    _ ≤ 2 * Real.sqrt δres + δres := by linarith
    _ ≤ η / 3 := by
        have hη_nn : 0 ≤ η / 9 := by nlinarith [hδres_pos, hδ1]
        have h1 : Real.sqrt δres ≤ η / 9 := Real.sqrt_le_iff.mpr ⟨hη_nn, hδ2⟩
        linarith

private lemma bessel_rank_one_scaled {M n : ℕ} {f g : (p : ℕ) → Fin n → Cp p → ℂ}
    (hf : orth M n f) (hg : orth M n g) {p : ℕ} (hp : p ≤ M)
    (c : ℂ) {a' b' : Cp p → ℂ} (ha : MeasureTheory.MemLp a' 2 (mc p)) (hb' : MeasureTheory.MemLp b' 2 (mc p)) :
    ‖∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (c * (a' x * star (b' y))) * g p i y ∂mc p ∂mc p‖ ≤
      ‖c‖ * Real.sqrt (∫ x, ‖a' x‖ ^ 2 ∂mc p) * Real.sqrt (∫ y, ‖b' y‖ ^ 2 ∂mc p) := by
  have hfac : ∀ i : Fin n,
      ∫ x, ∫ y, star (f p i x) * (c * (a' x * star (b' y))) * g p i y ∂mc p ∂mc p =
      c * ∫ x, ∫ y, star (f p i x) * (a' x * star (b' y)) * g p i y ∂mc p ∂mc p := fun i => by
    have hinner : ∀ x : Cp p,
        ∫ y, star (f p i x) * (c * (a' x * star (b' y))) * g p i y ∂mc p =
        c * ∫ y, star (f p i x) * (a' x * star (b' y)) * g p i y ∂mc p := fun x => by
      have heq : (fun y => star (f p i x) * (c * (a' x * star (b' y))) * g p i y) =
          fun y => c * (star (f p i x) * (a' x * star (b' y)) * g p i y) := funext fun _ => by ring
      rw [heq, MeasureTheory.integral_const_mul]
    rw [show (fun x => ∫ y, star (f p i x) * (c * (a' x * star (b' y))) * g p i y ∂mc p) = _ from
      funext hinner, MeasureTheory.integral_const_mul]
  rw [Finset.sum_congr rfl fun i _ => hfac i, ← Finset.mul_sum, norm_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (bessel_rank_one hf hg hp ha hb') (norm_nonneg c)

private lemma tsum_kernel_cont_and_bd_b3 (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (p : ℕ) (P : {a : O // number a = p} → Prop) :
    let K : Cp p → Cp p → ℂ := fun x y =>
      ∑' a : {a : O // number a = p},
        if P a then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y) else 0
    Continuous (fun q : Cp p × Cp p => K q.1 q.2) ∧ ∀ x y : Cp p, ‖K x y‖ ≤ (p.factorial : ℝ) := by
  intro K
  have hZ_pos : 0 < Zcont sel t b := Real.exp_pos _
  have hw_nn : ∀ a : O, 0 ≤ w sel t b a := fun a => by unfold w; split_ifs <;> positivity
  obtain ⟨hs_w, hZ_eq, _⟩ := summable_w_and_z_eq sel ht hb
  have hsc : Summable (fun a : {a : O // number a = p} => if P a then w sel t b a.1 / Zcont sel t b else 0) :=
    ((hs_w.div_const _).comp_injective Subtype.val_injective).of_nonneg_of_le
      (fun a => by split_ifs <;> [exact div_nonneg (hw_nn a.1) hZ_pos.le; exact le_rfl])
      (fun a => by split_ifs <;> [exact le_rfl; exact div_nonneg (hw_nn a.1) hZ_pos.le])
  have hnb : ∀ (a : {a : O // number a = p}) (x y : Cp p),
      ‖if P a then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y) else 0‖ ≤
      (if P a then w sel t b a.1 / Zcont sel t b else 0) * (p.factorial : ℝ) := fun a x y => by
    by_cases hP : P a
    · rw [ite_eq_left hP, ite_eq_left hP]; exact freeDens_term_norm_le_b3 sel hw_nn hZ_pos a x y
    · rw [ite_eq_right hP, ite_eq_right hP, norm_zero, zero_mul]
  constructor
  · exact continuous_tsum
      (fun a => by
        by_cases hP : P a
        · simp only [hP, ↓reduceIte]
          exact (continuous_const.mul ((continuous_Phi a.1 a.2).comp continuous_fst)).mul
            ((continuous_Phi a.1 a.2).comp continuous_snd).star
        · simp only [hP, ↓reduceIte]; exact continuous_const)
      (hsc.mul_right (p.factorial : ℝ)) (fun a q => hnb a q.1 q.2)
  · intro x y
    refine (norm_tsum_le_tsum_norm ((hsc.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun a => hnb a x y))).trans ?_
    have hle1 : (∑' a : {a : O // number a = p}, if P a then w sel t b a.1 / Zcont sel t b else 0) ≤ 1 := by
      have h1 : (∑' a : {a : O // number a = p}, if P a then w sel t b a.1 / Zcont sel t b else 0) ≤
          ∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b :=
        Summable.tsum_le_tsum
          (fun a => by split_ifs <;> [exact le_rfl; exact div_nonneg (hw_nn a.1) hZ_pos.le])
          hsc ((hs_w.div_const _).comp_injective Subtype.val_injective)
      have h2 : (∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b) ≤
          ∑' a : O, w sel t b a / Zcont sel t b := by
        calc (∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b)
            = ∑' a : {a : O // number a = p}, if number a.1 = p then w sel t b a.1 / Zcont sel t b else 0 :=
              tsum_congr fun a => (ite_eq_left a.2).symm
          _ = ∑' a : O, if number a = p then w sel t b a / Zcont sel t b else 0 :=
              tsum_subtype_eq_of_support_subset
                (f := fun a : O => if number a = p then w sel t b a / Zcont sel t b else 0)
                (s := {a : O | number a = p}) (fun a ha => by
                  show number a = p; by_contra h; exact ha (ite_eq_right h))
          _ ≤ ∑' a : O, w sel t b a / Zcont sel t b :=
              Summable.tsum_le_tsum
                (fun a => by split_ifs <;> [exact le_rfl; exact div_nonneg (hw_nn a) hZ_pos.le])
                ((hs_w.div_const _).of_nonneg_of_le
                  (fun a => by split_ifs <;> [exact div_nonneg (hw_nn a) hZ_pos.le; exact le_rfl])
                  (fun a => by split_ifs <;> [exact le_rfl; exact div_nonneg (hw_nn a) hZ_pos.le]))
                (hs_w.div_const _)
      have h3 : ∑' a : O, w sel t b a / Zcont sel t b = 1 := by
        rw [tsum_div_const]; change z sel t b / Zcont sel t b = 1; rw [hZ_eq, div_self hZ_pos.ne']
      linarith
    calc (∑' a : {a : O // number a = p}, ‖if P a then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y) else 0‖)
        ≤ ∑' a : {a : O // number a = p}, (if P a then w sel t b a.1 / Zcont sel t b else 0) * (p.factorial : ℝ) :=
          Summable.tsum_le_tsum (fun a => hnb a x y)
            ((hsc.mul_right _).of_nonneg_of_le (fun _ => norm_nonneg _) (fun a => hnb a x y))
            (hsc.mul_right _)
      _ = (∑' a : {a : O // number a = p}, if P a then w sel t b a.1 / Zcont sel t b else 0) * (p.factorial : ℝ) :=
          tsum_mul_right
      _ ≤ 1 * (p.factorial : ℝ) := mul_le_mul_of_nonneg_right hle1 (Nat.cast_nonneg _)
      _ = (p.factorial : ℝ) := one_mul _

private lemma kernel_int_y_x_b3 {M n p : ℕ} (hpM : p ≤ M)
    {f g : (q : ℕ) → Fin n → Cp q → ℂ} (hf : orth M n f) (hg : orth M n g)
    {K : Cp p → Cp p → ℂ} {B : ℝ} (hcont : Continuous (fun q : Cp p × Cp p => K q.1 q.2))
    (hbd : ∀ x y : Cp p, ‖K x y‖ ≤ B) (i : Fin n) :
    (∀ x, MeasureTheory.Integrable (fun y => star (f p i x) * K x y * g p i y) (mc p)) ∧
    MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * K x y * g p i y ∂mc p) (mc p) := by
  have : MeasureTheory.IsFiniteMeasure (mc p) := isFiniteMeasure_mc p
  have hiy : ∀ x, MeasureTheory.Integrable (fun y => star (f p i x) * K x y * g p i y) (mc p) := fun x =>
    (((hg.1 p hpM i).integrable one_le_two).norm.const_mul (‖f p i x‖ * B)).mono'
      ((MeasureTheory.aestronglyMeasurable_const.mul (hcont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable).mul
        (hg.1 p hpM i).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun y => by
        rw [norm_mul, norm_mul, norm_star]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd x y) (norm_nonneg _)) (norm_nonneg _))
  refine ⟨hiy, (((hf.1 p hpM i).integrable one_le_two).norm.const_mul (B * ∫ y, ‖g p i y‖ ∂mc p)).mono'
    (MeasureTheory.AEStronglyMeasurable.integral_prod_right'
      (((hf.1 p hpM i).star.aestronglyMeasurable.comp_fst.mul hcont.aestronglyMeasurable).mul
        (hg.1 p hpM i).aestronglyMeasurable.comp_snd))
    (Filter.Eventually.of_forall fun x => (MeasureTheory.norm_integral_le_integral_norm _).trans (
      (MeasureTheory.integral_mono (hiy x).norm
        (((hg.1 p hpM i).integrable one_le_two).norm.const_mul (‖f p i x‖ * B))
        fun y => by
          rw [norm_mul, norm_mul, norm_star]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hbd x y) (norm_nonneg _)) (norm_nonneg _)).trans_eq
        (by rw [MeasureTheory.integral_const_mul]; ring)))⟩

private lemma double_int_add_sub_b3 {α : Type*} [MeasurableSpace α] {μ : MeasureTheory.Measure α}
    {fi gi : α → ℂ} {K0 K1 K2 K3 : α → α → ℂ}
    (hrew : ∀ x y, K0 x y = K1 x y + K2 x y - K3 x y)
    (hy1 : ∀ x, MeasureTheory.Integrable (fun y => star (fi x) * K1 x y * gi y) μ)
    (hy2 : ∀ x, MeasureTheory.Integrable (fun y => star (fi x) * K2 x y * gi y) μ)
    (hy3 : ∀ x, MeasureTheory.Integrable (fun y => star (fi x) * K3 x y * gi y) μ)
    (hx1 : MeasureTheory.Integrable (fun x => ∫ y, star (fi x) * K1 x y * gi y ∂μ) μ)
    (hx2 : MeasureTheory.Integrable (fun x => ∫ y, star (fi x) * K2 x y * gi y ∂μ) μ)
    (hx3 : MeasureTheory.Integrable (fun x => ∫ y, star (fi x) * K3 x y * gi y ∂μ) μ) :
    ∫ x, ∫ y, star (fi x) * K0 x y * gi y ∂μ ∂μ =
      (∫ x, ∫ y, star (fi x) * K1 x y * gi y ∂μ ∂μ) +
      (∫ x, ∫ y, star (fi x) * K2 x y * gi y ∂μ ∂μ) -
      (∫ x, ∫ y, star (fi x) * K3 x y * gi y ∂μ ∂μ) := by
  let F1 : α → ℂ := fun x => ∫ y, star (fi x) * K1 x y * gi y ∂μ
  let F2 : α → ℂ := fun x => ∫ y, star (fi x) * K2 x y * gi y ∂μ
  let F3 : α → ℂ := fun x => ∫ y, star (fi x) * K3 x y * gi y ∂μ
  have h12 : ∫ x, F1 x + F2 x ∂μ = ∫ x, F1 x ∂μ + ∫ x, F2 x ∂μ := MeasureTheory.integral_add hx1 hx2
  have h123 : ∫ x, (F1 x + F2 x) - F3 x ∂μ = ∫ x, F1 x + F2 x ∂μ - ∫ x, F3 x ∂μ :=
    MeasureTheory.integral_sub (hx1.add hx2) hx3
  rw [← h12, ← h123]
  refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
  dsimp only [F1, F2, F3]
  have hy12 : ∫ y, star (fi x) * K1 x y * gi y + star (fi x) * K2 x y * gi y ∂μ =
      ∫ y, star (fi x) * K1 x y * gi y ∂μ + ∫ y, star (fi x) * K2 x y * gi y ∂μ :=
    MeasureTheory.integral_add (hy1 x) (hy2 x)
  have hy123 : ∫ y, (star (fi x) * K1 x y * gi y + star (fi x) * K2 x y * gi y) - star (fi x) * K3 x y * gi y ∂μ =
      ∫ y, star (fi x) * K1 x y * gi y + star (fi x) * K2 x y * gi y ∂μ -
        ∫ y, star (fi x) * K3 x y * gi y ∂μ :=
    MeasureTheory.integral_sub ((hy1 x).add (hy2 x)) (hy3 x)
  rw [← hy12, ← hy123]
  exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by dsimp only; rw [hrew x y]; ring)

private lemma free_tail_sum_eq_b3 (sel : Bool) {t b : ℝ} (ht : 0 < t) (hb : 0 < b)
    (p : ℕ) (S : Finset {a : O // keepOcc sel p a}) :
    (∑' a : {a : O // number a = p}, if ∀ x' ∈ S, x'.1 ≠ a.1 then w sel t b a.1 / Zcont sel t b else 0) =
    ((∑' a : {a : O // keepOcc sel p a}, w sel t b a.1) - ∑ a ∈ S, w sel t b a.1) / Zcont sel t b := by
  obtain ⟨hs_w, _, _⟩ := summable_w_and_z_eq sel ht hb
  have hs_all : Summable (fun a : {a : O // number a = p} => w sel t b a.1 / Zcont sel t b) :=
    (hs_w.div_const _).comp_injective Subtype.val_injective
  have hkeep_eq : ∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b =
      ∑' a : {a : O // keepOcc sel p a}, w sel t b a.1 / Zcont sel t b := by
    have h1 : ∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b =
        ∑' a : O, if number a = p then w sel t b a / Zcont sel t b else 0 := by
      rw [← tsum_subtype_eq_of_support_subset
        (f := fun a : O => if number a = p then w sel t b a / Zcont sel t b else 0)
        (s := {a : O | number a = p}) fun a ha => by
          show number a = p; by_contra h; exact ha (ite_eq_right h)]
      exact tsum_congr fun a => (ite_eq_left a.2).symm
    have h2 : ∑' a : {a : O // keepOcc sel p a}, w sel t b a.1 / Zcont sel t b =
        ∑' a : O, if number a = p then w sel t b a / Zcont sel t b else 0 := by
      rw [← tsum_subtype_eq_of_support_subset
        (f := fun a : O => if number a = p then w sel t b a / Zcont sel t b else 0)
        (s := {a : O | keepOcc sel p a}) fun a ha => by
          show keepOcc sel p a; by_contra h
          simp only [keepOcc, not_and] at h
          cases hsel : sel with
          | false =>
            have hne : number a ≠ p := fun hn => by simp [hsel] at h; exact h hn
            exact ha (ite_eq_right hne)
          | true =>
            by_cases hn : number a = p
            · have ha0 : a 0 ≠ 0 := by have := h hn; simp [hsel] at this; exact this
              have hw0 : w sel t b a = 0 := by unfold w; simp [hsel, ha0]
              exact ha (by simp [hn, hw0])
            · exact ha (ite_eq_right hn)]
      exact tsum_congr fun a => (ite_eq_left a.2.1).symm
    exact h1.trans h2.symm
  let emb : {a : O // keepOcc sel p a} → {a : O // number a = p} := fun a => ⟨a.1, a.2.1⟩
  let S' : Finset {a : O // number a = p} := S.image emb
  have hsp := hs_all.sum_add_tsum_compl (s := S')
  have hS_sum : ∑ a ∈ S', w sel t b a.1 / Zcont sel t b = (∑ a ∈ S, w sel t b a.1) / Zcont sel t b := by
    dsimp only [S']
    have hinj : ∀ a1 ∈ S, ∀ a2 ∈ S, emb a1 = emb a2 → a1 = a2 :=
      fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {a : O // number a = p} => z.1) h)
    rw [Finset.sum_image (f := fun a : {a : O // number a = p} => w sel t b a.1 / Zcont sel t b) (g := emb) hinj,
      Finset.sum_div]
  have hrest : ∑' a : {a : O // number a = p}, (if ∀ x' ∈ S, x'.1 ≠ a.1 then w sel t b a.1 / Zcont sel t b else 0) =
      ∑' a : ↥(S'ᶜ : Set {a : O // number a = p}), w sel t b a.1.1 / Zcont sel t b := by
    rw [← tsum_subtype_eq_of_support_subset (f := fun a : {a : O // number a = p} =>
      if ∀ x' ∈ S, x'.1 ≠ a.1 then w sel t b a.1 / Zcont sel t b else 0)
      (s := (S'ᶜ : Set {a : O // number a = p})) fun a ha => by
        by_contra hm; simp only [Set.mem_compl_iff, not_not, Finset.mem_coe, S', Finset.mem_image] at hm
        obtain ⟨x', hx', heq⟩ := hm
        exact ha (ite_eq_right fun hall => hall x' hx' (congrArg Subtype.val heq))]
    exact tsum_congr fun a => ite_eq_left fun x' hx' heq => a.2 (Finset.mem_image.mpr ⟨x', hx', Subtype.ext heq⟩)
  rw [hrest, sub_div, ← tsum_div_const, ← hkeep_eq, ← hS_sum]; linarith

lemma conjunct1_bo3 {t b : ℝ} (ht : 0 < t) (hb : 0 < b) (sel : Bool) :
    (∀ l, Matrix.trace (rho sel t b l) = 1) ∧
    Filter.Tendsto (fun l => if sel then (Matrix.trace (heat l t)).re / ((V l : ℝ) + 1)
      else ∑ A : Q l, Real.exp (-b * A.card) * (heat l t A A).re)
      Filter.atTop (nhds (Zcont sel t b)) ∧
    ∀ ε : ℝ, 0 < ε → ∃ L : ℕ, ∀ l ≥ L, ∀ M n : ℕ,
      ∀ f g : (p : ℕ) → Fin n → Cp p → ℂ, orth M n f → orth M n g →
      ‖∑ p ∈ Finset.range (M + 1), ∑ i : Fin n,
        ∫ x, ∫ y, star (f p i x) * (actualDens sel t b p l x y - freeDens sel t b p x y) * g p i y ∂mc p ∂mc p‖ ≤ ε := by
  refine ⟨trace_rho_eq_one sel ht, ?_, ?_⟩
  · cases sel with
    | true => simpa using tendsto_part_true ht hb
    | false => simpa using tendsto_part_false ht hb
  · intro ε hε
    have : ∀ p, MeasureTheory.IsFiniteMeasure (mc p) := fun p => isFiniteMeasure_mc p
    have hZ_pos : 0 < Zcont sel t b := Real.exp_pos _
    have hw_nn : ∀ a : O, 0 ≤ w sel t b a := fun a => by unfold w; split_ifs <;> positivity
    obtain ⟨hs_w, hz_eq, _⟩ := summable_w_and_z_eq sel ht hb
    have hZ_eq : z sel t b = Zcont sel t b := hz_eq
    -- Step 1: pick cutoff `P0` for high-particle tails of BOTH `actual` and `free`!
    obtain ⟨cT, CT, hcT, hCT, LT, hLT⟩ := trace_rho_sector_tail sel ht hb 0
    have hP_tail_a : ∃ P1 : ℕ, CT * Real.exp (-cT * P1) ≤ ε / 5 := by
      have htend : Filter.Tendsto (fun P : ℕ => CT * Real.exp (-cT * (P : ℝ))) Filter.atTop (nhds 0) := by
        have h1 : Filter.Tendsto (fun P : ℕ => -cT * (P : ℝ)) Filter.atTop Filter.atBot :=
          Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_natCast_atTop_atTop
        simpa using (Real.tendsto_exp_atBot.comp h1).const_mul CT
      obtain ⟨P1, hP1⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 5)))
      exact ⟨P1, (hP1 P1 le_rfl).le⟩
    have hP_tail_f : ∃ P2 : ℕ, (∑' a : O, if P2 ≤ number a then w sel t b a / Zcont sel t b else 0) ≤ ε / 5 := by
      have hnum_sum : HasSum (fun p : ℕ => ∑' a : O, if number a = p then w sel t b a / Zcont sel t b else 0) 1 := by
        cases sel with
        | true =>
          have h := (sum_Wfree_eq_Zcont_true ht hb).div_const (Zcont true t b)
          rw [div_self hZ_pos.ne'] at h
          refine h.congr_fun fun p => ?_
          unfold Wfree; rw [← tsum_div_const]; refine tsum_congr fun a => ?_
          unfold w; simp only [↓reduceIte]
          by_cases h1 : number a = p <;> by_cases h2 : a 0 = 0 <;> simp [h1, h2]
        | false =>
          have h := (sum_exp_neg_b_Tfree_eq_Zcont_false ht hb).div_const (Zcont false t b)
          rw [div_self hZ_pos.ne'] at h
          refine h.congr_fun fun p => ?_
          unfold Tfree; rw [mul_div_assoc, ← tsum_div_const, ← tsum_mul_left]; refine tsum_congr fun a => ?_
          unfold w; simp only [Bool.false_eq_true, ↓reduceIte]
          split_ifs with hp
          · rw [hp, ← mul_div_assoc, ← Real.exp_add]; congr 2; ring
          · simp
      have htend : Filter.Tendsto (fun P : ℕ =>
          1 - ∑ p ∈ Finset.range P, ∑' a : O, if number a = p then w sel t b a / Zcont sel t b else 0)
          Filter.atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hnum_sum.tendsto_sum_nat
      obtain ⟨P2, hP2⟩ := Filter.eventually_atTop.mp (htend.eventually (Iio_mem_nhds (by linarith : (0 : ℝ) < ε / 5)))
      refine ⟨P2, ?_⟩
      have heq_t : ∑' a : O, (if P2 ≤ number a then w sel t b a / Zcont sel t b else 0) =
          1 - ∑ p ∈ Finset.range P2, ∑' a : O, if number a = p then w sel t b a / Zcont sel t b else 0 := by
        have htot : ∑' a : O, w sel t b a / Zcont sel t b = 1 := by
          rw [tsum_div_const]; change z sel t b / Zcont sel t b = 1; rw [hZ_eq, div_self hZ_pos.ne']
        have hfin : ∑ p ∈ Finset.range P2, ∑' a : O, (if number a = p then w sel t b a / Zcont sel t b else 0) =
            ∑' a : O, if number a < P2 then w sel t b a / Zcont sel t b else 0 := by
          rw [← Summable.tsum_finsetSum fun p _ => (hs_w.div_const _).of_nonneg_of_le
            (fun a => by split_ifs <;> [exact div_nonneg (hw_nn a) hZ_pos.le; exact le_rfl])
            (fun a => by split_ifs <;> [exact le_rfl; exact div_nonneg (hw_nn a) hZ_pos.le])]
          refine tsum_congr fun a => ?_
          by_cases hlt : number a < P2
          · rw [ite_eq_left hlt, Finset.sum_eq_single (number a)]
            · simp
            · intro p _ hp; simp [hp.symm]
            · intro hc; exact absurd (Finset.mem_range.mpr hlt) hc
          · rw [ite_eq_right hlt]; exact Finset.sum_eq_zero fun p hp => by
              simp [show number a ≠ p by have := Finset.mem_range.mp hp; omega]
        rw [hfin, ← htot]
        have hs1 : Summable (fun a : O => if P2 ≤ number a then w sel t b a / Zcont sel t b else 0) :=
          (hs_w.div_const _).of_nonneg_of_le
            (fun a => by split_ifs <;> [exact div_nonneg (hw_nn a) hZ_pos.le; exact le_rfl])
            (fun a => by split_ifs <;> [exact le_rfl; exact div_nonneg (hw_nn a) hZ_pos.le])
        have hs2 : Summable (fun a : O => if number a < P2 then w sel t b a / Zcont sel t b else 0) :=
          (hs_w.div_const _).of_nonneg_of_le
            (fun a => by split_ifs <;> [exact div_nonneg (hw_nn a) hZ_pos.le; exact le_rfl])
            (fun a => by split_ifs <;> [exact le_rfl; exact div_nonneg (hw_nn a) hZ_pos.le])
        have hsum_eq : (∑' a : O, w sel t b a / Zcont sel t b) =
            (∑' a : O, if P2 ≤ number a then w sel t b a / Zcont sel t b else 0) +
            (∑' a : O, if number a < P2 then w sel t b a / Zcont sel t b else 0) := by
          rw [← hs1.tsum_add hs2]; refine tsum_congr fun a => by
            by_cases h : P2 ≤ number a
            · simp [h, not_lt.mpr h]
            · simp [h, lt_of_not_ge h]
        linarith
      rw [heq_t]; exact (hP2 P2 le_rfl).le
    obtain ⟨P1, hP1⟩ := hP_tail_a
    obtain ⟨P2, hP2⟩ := hP_tail_f
    let P0 : ℕ := max P1 P2
    have htail_a_P0 : ∀ l ≥ LT, ∀ M : ℕ,
        ∑ p ∈ (Finset.range (M + 1)).filter (fun p => P0 ≤ p),
          ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re ≤ ε / 5 := fun l hl M => by
      have hsub : ((Finset.range (M + 1)).filter (fun p => P0 ≤ p)).filter (fun p => p ≤ V l) ⊆
          (Finset.range (V l + 1)).filter (fun p => P1 ≤ p) := fun p hp => by
        have h1 := (Finset.mem_filter.mp hp).2
        have h2 := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le h1), (le_max_left P1 P2).trans h2⟩
      have hdrop : ∑ p ∈ (Finset.range (M + 1)).filter (fun p => P0 ≤ p),
          ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re =
          ∑ p ∈ ((Finset.range (M + 1)).filter (fun p => P0 ≤ p)).filter (fun p => p ≤ V l),
            ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re := by
        rw [Finset.sum_filter (s := (Finset.range (M + 1)).filter (fun p => P0 ≤ p)) (p := fun p => p ≤ V l)]
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hpv : p ≤ V l
        · rw [ite_eq_left hpv]
          exact Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
            (fun _ _ _ _ h => Subtype.ext h) (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
            (fun _ _ => rfl)
        · rw [ite_eq_right hpv]; exact Finset.sum_eq_zero fun A _ => by
            have := Finset.card_le_univ A.1; rw [card_X, A.2] at this; omega
      rw [hdrop]
      refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun p _ _ => trace_rho_sector_nonneg sel ht l p).trans ?_
      have hlt' := hLT l hl P1
      simp only [pow_zero, one_mul] at hlt'
      exact hlt'.trans hP1
    have htail_f_P0 : ∀ M : ℕ,
        ∑ p ∈ (Finset.range (M + 1)).filter (fun p => P0 ≤ p),
          ∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b ≤ ε / 5 := fun M => by
      have hs_p : ∀ p : ℕ, Summable (fun a : O => if number a = p then w sel t b a / Zcont sel t b else 0) :=
        fun p => (hs_w.div_const _).of_nonneg_of_le
          (fun a => by split_ifs <;> [exact div_nonneg (hw_nn a) hZ_pos.le; exact le_rfl])
          (fun a => by split_ifs <;> [exact le_rfl; exact div_nonneg (hw_nn a) hZ_pos.le])
      have hrew : ∀ p : ℕ, ∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b =
          ∑' a : O, if number a = p then w sel t b a / Zcont sel t b else 0 := fun p => by
        rw [← tsum_subtype_eq_of_support_subset (f := fun a : O => if number a = p then w sel t b a / Zcont sel t b else 0)
          (s := {a : O | number a = p}) fun a ha => by
            show number a = p; by_contra h; simp [h] at ha]
        exact tsum_congr fun a => (ite_eq_left a.2).symm
      simp_rw [hrew]
      rw [← Summable.tsum_finsetSum fun p _ => hs_p p]
      have hs_P2 : Summable (fun a : O => if P2 ≤ number a then w sel t b a / Zcont sel t b else 0) :=
        (hs_w.div_const _).of_nonneg_of_le
          (fun a => by split_ifs <;> [exact div_nonneg (hw_nn a) hZ_pos.le; exact le_rfl])
          (fun a => by split_ifs <;> [exact le_rfl; exact div_nonneg (hw_nn a) hZ_pos.le])
      refine (Summable.tsum_le_tsum (fun a => ?_) (summable_sum fun p _ => hs_p p) hs_P2).trans hP2
      by_cases hmem : number a ∈ (Finset.range (M + 1)).filter (fun p => P0 ≤ p)
      · rw [Finset.sum_eq_single (number a)]
        · rw [ite_eq_left rfl, ite_eq_left ((le_max_right P1 P2).trans (Finset.mem_filter.mp hmem).2)]
        · intro p _ hp; simp [hp.symm]
        · intro hc; exact absurd hmem hc
      · rw [Finset.sum_eq_zero fun p hp => ite_eq_right (show number a ≠ p from fun heq => hmem (heq ▸ hp))]
        split_ifs <;> [exact div_nonneg (hw_nn a) hZ_pos.le; exact le_rfl]
    -- Step 2: for each `p < P0`, choose finite `S_p` and `L_p` so Pieces 2, 3, 4 each `≤ ε / (5 * (P0 + 1))`!
    let η : ℝ := ε / (5 * (P0 + 1 : ℝ))
    have hη_pos : 0 < η := by positivity
    let δres : ℝ := min (η / 9) ((η / 9) ^ 2)
    have hδres_pos : 0 < δres := lt_min (by positivity) (by positivity)
    have hsec_bound : ∀ p : ℕ, ∃ L_p : ℕ, ∀ l ≥ L_p, ∀ M n : ℕ, p ≤ M →
        ∀ f g : (q : ℕ) → Fin n → Cp q → ℂ, orth M n f → orth M n g →
        ‖∑ i : Fin n, ∫ x, ∫ y,
          star (f p i x) * (actualDens sel t b p l x y - freeDens sel t b p x y) * g p i y ∂mc p ∂mc p‖ ≤ η :=
      fun p => by
        have hsub_s : Summable (fun a : {a : O // keepOcc sel p a} => w sel t b a.1 / Zcont sel t b) :=
          ((hs_w.div_const (Zcont sel t b)).comp_injective Subtype.val_injective)
        obtain ⟨S, hS⟩ : ∃ S : Finset {a : O // keepOcc sel p a},
            ((∑' a : {a : O // keepOcc sel p a}, w sel t b a.1) - ∑ a ∈ S, w sel t b a.1) / Zcont sel t b ≤ δres / 2 := by
          have ht := hsub_s.hasSum
          obtain ⟨S, hS⟩ := Filter.eventually_atTop.mp (ht.eventually (Ioi_mem_nhds
            (by linarith : (∑' a : {a : O // keepOcc sel p a}, w sel t b a.1 / Zcont sel t b) - δres / 2 < _)))
          refine ⟨S, ?_⟩
          have h1 := (hS S le_rfl).le
          rw [tsum_div_const, ← Finset.sum_div] at h1
          rw [sub_div]; linarith
        -- Pick `L_p` so that:
        -- (a) residual `R_p ≤ δres`,
        -- (b) each `‖⟨v b', rho_p v a⟩ - δ_{a,b'} w a / Z‖ * ‖v a‖ * ‖v b'‖ ≤ η / (6 * (S.card^2 + 1))`,
        -- (c) each `(w a / Z) * (‖J_l v a - Phi a‖ * ‖v a‖ + ‖Phi a‖ * ‖J_l v a - Phi a‖) ≤ η / (6 * (S.card + 1))`!
        have hres_lim := sector_proj_residual_tendsto sel ht hb p S
        have hev_res : ∀ᶠ l : ℕ in Filter.atTop,
            (∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re) -
            2 * (∑ a ∈ S, (secInner (vVec sel l p a.1 a.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a.1 a.2.1)).re) +
            (∑ a ∈ S, ∑ b' ∈ S, (secInner (vVec sel l p b'.1 b'.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p a.1 a.2.1) *
              secInner (vVec sel l p a.1 a.2.1) (vVec sel l p b'.1 b'.2.1)).re) ≤ δres :=
          (hres_lim.eventually (Iio_mem_nhds (by linarith : _ < δres))).mono fun _ h => h.le
        have hJv_lim : ∀ a ∈ S, Filter.Tendsto (fun l : ℕ =>
            Real.sqrt (∫ x, ‖J_l (vVec sel l p a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2 ∂mc p)) Filter.atTop (nhds 0) :=
          fun a _ => by
            have h1 := (Real.continuous_sqrt.tendsto 0).comp (J_l_psi_L2_tendsto a.1 a.2.1)
            rw [Real.sqrt_zero] at h1
            have h2 := tendsto_vVec_sub_psi sel p a.1 a.2
            refine squeeze_zero (fun _ => Real.sqrt_nonneg _) (fun l => ?_) (by simpa using h2.add h1)
            have htri : ∀ x, ‖J_l (vVec sel l p a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ≤
                ‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ + ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖ :=
              fun x => by
                have he : J_l (vVec sel l p a.1 a.2.1) x - J_l (psi l a.1 a.2.1) x =
                    J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x := by
                  unfold J_l; split_ifs <;> simp [mul_sub]
                calc _ = ‖(J_l (vVec sel l p a.1 a.2.1) x - J_l (psi l a.1 a.2.1) x) + (J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x)‖ := by ring_nf
                  _ ≤ _ := (norm_add_le _ _).trans (by rw [he])
            have hml1 := J_l_memLp (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1)
            have hml2 := (J_l_memLp (psi l a.1 a.2.1)).sub (Phi_memLp a.1 a.2.1)
            have hmink : Real.sqrt (∫ x, ‖J_l (vVec sel l p a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2 ∂mc p) ≤
                Real.sqrt (∫ x, ‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ ^ 2 ∂mc p) +
                Real.sqrt (∫ x, ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2 ∂mc p) := by
              refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
              have hi1 : MeasureTheory.Integrable (fun x => ‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ ^ 2) (mc p) :=
                hml1.integrable_norm_rpow (by norm_num) (by norm_num) |>.congr (Filter.Eventually.of_forall fun _ => by simp)
              have hi2 : MeasureTheory.Integrable (fun x => ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2) (mc p) :=
                hml2.integrable_norm_rpow (by norm_num) (by norm_num) |>.congr (Filter.Eventually.of_forall fun _ => by simp)
              have hi0 : MeasureTheory.Integrable (fun x => ‖J_l (vVec sel l p a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2) (mc p) :=
                ((J_l_memLp (vVec sel l p a.1 a.2.1)).sub (Phi_memLp a.1 a.2.1)).integrable_norm_rpow (by norm_num) (by norm_num) |>.congr (Filter.Eventually.of_forall fun _ => by simp)
              have him : MeasureTheory.Integrable (fun x => ‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ * ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖) (mc p) :=
                hml1.norm.integrable_mul hml2.norm
              calc _ ≤ ∫ x, (‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ + ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖) ^ 2 ∂mc p :=
                    MeasureTheory.integral_mono hi0
                      (((hi1.add hi2).add (him.const_mul 2)).congr (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.add_apply]; ring))
                      fun x => pow_le_pow_left₀ (norm_nonneg _) (htri x) 2
                _ = (∫ x, ‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ ^ 2 ∂mc p) +
                    (∫ x, ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2 ∂mc p) +
                    2 * ∫ x, ‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ * ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ∂mc p := by
                    have hfn : (fun x => (‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ + ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖) ^ 2) =
                      fun x => (‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ ^ 2 + ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2) +
                      2 * (‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ * ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖) := funext fun _ => by ring
                    have h12 : ∫ x, ‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ ^ 2 + ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2 ∂mc p =
                        (∫ x, ‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ ^ 2 ∂mc p) +
                        (∫ x, ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2 ∂mc p) := MeasureTheory.integral_add hi1 hi2
                    have h123 : ∫ x, (‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ ^ 2 + ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2) +
                        2 * (‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ * ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖) ∂mc p =
                        (∫ x, ‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ ^ 2 + ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2 ∂mc p) +
                        ∫ x, 2 * (‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ * ‖J_l (psi l a.1 a.2.1) x - Phi a.1 a.2.1 x‖) ∂mc p :=
                      MeasureTheory.integral_add (hi1.add hi2) (him.const_mul 2)
                    rw [hfn, h123, h12, MeasureTheory.integral_const_mul]
                _ ≤ _ := by
                    rw [add_sq, Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _),
                      Real.sq_sqrt (MeasureTheory.integral_nonneg fun _ => sq_nonneg _)]
                    have hcs' := integral_mul_le_sqrt_sq_b3 (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hi1 hi2 him
                    linarith
            have hiso : Real.sqrt (∫ x, ‖J_l (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) x‖ ^ 2 ∂mc p) =
                secNorm (vVec sel l p a.1 a.2.1 - psi l a.1 a.2.1) :=
              sec_l2_norm_eq_b3 _
            linarith [hmink, hiso]
        have hnv_lim : ∀ a ∈ S, Filter.Tendsto (fun l : ℕ => secNorm (vVec sel l p a.1 a.2.1)) Filter.atTop (nhds 1) :=
          fun a _ => by
            have hsq : Filter.Tendsto (fun l : ℕ => secNormSq (vVec sel l p a.1 a.2.1)) Filter.atTop (nhds 1) := by
              have h0 := tendsto_vVec_inner sel p a.1 a.1 a.2 a.2
              rw [ite_eq_left rfl] at h0
              have h := (Complex.continuous_re.tendsto (1 : ℂ)).comp h0
              rw [Complex.one_re] at h
              refine h.congr fun l => ?_
              change (secInner _ _).re = secNormSq _
              unfold secInner secNormSq; rw [Complex.re_sum]
              exact Finset.sum_congr rfl fun A _ => by
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
            have hsr := (Real.continuous_sqrt.tendsto (1 : ℝ)).comp hsq
            rw [Real.sqrt_one] at hsr
            exact hsr
        have hev_m : ∀ᶠ l : ℕ in Filter.atTop, ∀ a ∈ S, ∀ b' ∈ S,
            ‖secInner (vVec sel l p a.1 a.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p b'.1 b'.2.1) -
              (if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0)‖ *
              secNorm (vVec sel l p a.1 a.2.1) * secNorm (vVec sel l p b'.1 b'.2.1) ≤
            η / (6 * ((S.card : ℝ) ^ 2 + 1)) :=
          (Filter.eventually_all_finset S).mpr fun a ha => (Filter.eventually_all_finset S).mpr fun b' hb' => by
            have htend : Filter.Tendsto (fun l : ℕ =>
                ‖secInner (vVec sel l p a.1 a.2.1) (rhoSec sel t b l p *ᵥ vVec sel l p b'.1 b'.2.1) -
                  (if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0)‖ *
                  secNorm (vVec sel l p a.1 a.2.1) * secNorm (vVec sel l p b'.1 b'.2.1)) Filter.atTop (nhds 0) := by
              have h1 := tendsto_vVec_rhoSec_vVec sel ht hb p a.1 b'.1 a.2 b'.2
              have heq : (if a.1 = b'.1 then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0) =
                  if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0 := by
                by_cases h : a = b'
                · rw [ite_eq_left h, ite_eq_left (congrArg Subtype.val h)]
                · rw [ite_eq_right h, ite_eq_right (fun he => h (Subtype.ext he))]
              rw [heq] at h1
              simpa using ((tendsto_iff_norm_sub_tendsto_zero.mp h1).mul (hnv_lim a ha)).mul (hnv_lim b' hb')
            exact (htend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / (6 * ((S.card : ℝ) ^ 2 + 1))))).mono fun _ h => h.le
        have hev_j : ∀ᶠ l : ℕ in Filter.atTop, ∀ a ∈ S,
            (w sel t b a.1 / Zcont sel t b) *
              (Real.sqrt (∫ x, ‖J_l (vVec sel l p a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2 ∂mc p) *
                (secNorm (vVec sel l p a.1 a.2.1) + 1)) ≤
            η / (6 * ((S.card : ℝ) + 1)) :=
          (Filter.eventually_all_finset S).mpr fun a ha => by
            have htend : Filter.Tendsto (fun l : ℕ =>
                (w sel t b a.1 / Zcont sel t b) *
                  (Real.sqrt (∫ x, ‖J_l (vVec sel l p a.1 a.2.1) x - Phi a.1 a.2.1 x‖ ^ 2 ∂mc p) *
                    (secNorm (vVec sel l p a.1 a.2.1) + 1))) Filter.atTop (nhds 0) := by
              simpa using ((hJv_lim a ha).mul ((hnv_lim a ha).add tendsto_const_nhds)).const_mul _
            exact (htend.eventually (Iio_mem_nhds (by positivity : (0 : ℝ) < η / (6 * ((S.card : ℝ) + 1))))).mono fun _ h => h.le
        obtain ⟨L_p, hLp⟩ := Filter.eventually_atTop.mp (hev_res.and (hev_m.and hev_j))
        refine ⟨L_p, fun l hl M n hpM f g hf hg => ?_⟩
        obtain ⟨hres, hm, hj⟩ := hLp l hl
        obtain ⟨k, μ, u, hμ_nn, hu_orth, hu_mat, hu_tr⟩ := rhoSec_spectral sel (b := b) ht l p
        have hJnorm : ∀ v : FerroSpinGap.HSec l p → ℂ,
            Real.sqrt (∫ x, ‖J_l v x‖ ^ 2 ∂mc p) = secNorm v := fun v => sec_l2_norm_eq_b3 v
        have hPhi_norm : ∀ a : O, ∀ ha : number a = p, Real.sqrt (∫ x, ‖Phi a ha x‖ ^ 2 ∂mc p) = 1 :=
          fun a ha => phi_l2_norm_eq_b3 a ha
        let v := fun a : {a : O // keepOcc sel p a} => vVec sel l p a.1 a.2.1
        let wRes : Fin k → (FerroSpinGap.HSec l p → ℂ) := fun r A => u r A - ∑ a ∈ S, secInner (v a) (u r) * v a A
        let uPrj : Fin k → (FerroSpinGap.HSec l p → ℂ) := fun r A => ∑ a ∈ S, secInner (v a) (u r) * v a A
        let Kfin : Cp p → Cp p → ℂ := fun x y =>
          ∑ a ∈ S, ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (Phi a.1 a.2.1 x * star (Phi a.1 a.2.1 y))
        let Ktail : Cp p → Cp p → ℂ := fun x y =>
          ∑' a : {a : O // number a = p},
            if ∀ x' ∈ S, x'.1 ≠ a.1 then
              ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y)
            else 0
        have hKfree_split : ∀ x y, freeDens sel t b p x y = Kfin x y + Ktail x y := fun x y => by
          rw [freeDens_eq_tsum_Phi sel ht hb p x y]
          let hterm : {a : O // number a = p} → ℂ := fun a =>
            ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y)
          have hsm : Summable hterm := Summable.of_norm_bounded
            (((summable_w_and_z_eq sel ht hb).1.div_const (Zcont sel t b)).comp_injective Subtype.val_injective |>.mul_right (p.factorial : ℝ))
            fun a => freeDens_term_norm_le_b3 sel hw_nn hZ_pos a x y
          let emb : {a : O // keepOcc sel p a} → {a : O // number a = p} := fun a => ⟨a.1, a.2.1⟩
          let S' : Finset {a : O // number a = p} := S.image emb
          have hsum_eq : ∑ a ∈ S', hterm a = Kfin x y := by
            dsimp only [S', Kfin]
            have hinj : ∀ a1 ∈ S, ∀ a2 ∈ S, emb a1 = emb a2 → a1 = a2 :=
              fun _ _ _ _ h => Subtype.ext (congrArg (fun z : {a : O // number a = p} => z.1) h)
            rw [Finset.sum_image (f := hterm) (g := emb) hinj]
            exact Finset.sum_congr rfl fun a _ => by dsimp only [hterm, emb]; ring
          have htail_eq : ∑' a : ↥(S'ᶜ : Set {a : O // number a = p}), hterm a.1 = Ktail x y := by
            symm
            rw [show Ktail x y = ∑' a : {a : O // number a = p},
                if ∀ x' ∈ S, x'.1 ≠ a.1 then hterm a else 0 from rfl]
            rw [← tsum_subtype_eq_of_support_subset (f := fun a : {a : O // number a = p} =>
              if ∀ x' ∈ S, x'.1 ≠ a.1 then hterm a else 0) (s := (S'ᶜ : Set {a : O // number a = p}))
              fun a ha => by
                by_contra hm; simp only [Set.mem_compl_iff, not_not, Finset.mem_coe, S', Finset.mem_image] at hm
                obtain ⟨x', hx', heq⟩ := hm
                have hno : ¬ ∀ x'' ∈ S, x''.1 ≠ a.1 := fun hall => hall x' hx' (congrArg Subtype.val heq)
                exact ha (ite_eq_right hno)]
            exact tsum_congr fun a => by
              have hno : ∀ x' ∈ S, x'.1 ≠ a.1.1 := fun x' hx' heq => a.2 (Finset.mem_image.mpr ⟨x', hx', Subtype.ext heq⟩)
              exact ite_eq_left hno
          rw [← hsum_eq, ← htail_eq, hsm.sum_add_tsum_compl (s := S')]
        let Kmid' : Cp p → Cp p → ℂ := fun x y =>
          ∑ a ∈ S, ∑ b' ∈ S, secInner (v a) (rhoSec sel t b l p *ᵥ v b') * (J_l (v a) x * star (J_l (v b') y))
        have hKmid'_eq : ∀ x y, Kmid' x y = ∑ r : Fin k, (μ r : ℂ) * J_l (uPrj r) x * star (J_l (uPrj r) y) :=
          fun x y => by
            have hq : ∀ a b' : {a : O // keepOcc sel p a},
                secInner (v a) (rhoSec sel t b l p *ᵥ v b') =
                ∑ r : Fin k, (μ r : ℂ) * secInner (v a) (u r) * star (secInner (v b') (u r)) := fun a b' => by
              unfold secInner
              have hlhs : ∑ A, star (v a A) * (rhoSec sel t b l p *ᵥ v b') A =
                  ∑ A, ∑ B, ∑ r : Fin k, star (v a A) * ((μ r : ℂ) * u r A * star (u r B) * v b' B) :=
                Finset.sum_congr rfl fun A _ => by
                  rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
                  exact Finset.sum_congr rfl fun B _ => by
                    rw [hu_mat A B, Finset.sum_mul, Finset.mul_sum]
              rw [hlhs]
              have hsw : ∑ A, ∑ B, ∑ r : Fin k, star (v a A) * ((μ r : ℂ) * u r A * star (u r B) * v b' B) =
                  ∑ r : Fin k, ∑ A, ∑ B, star (v a A) * ((μ r : ℂ) * u r A * star (u r B) * v b' B) := by
                calc _ = ∑ A, ∑ r : Fin k, ∑ B, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = _ := Finset.sum_comm
              rw [hsw]
              refine Finset.sum_congr rfl fun r _ => ?_
              have hA : ∑ A, ∑ B, star (v a A) * ((μ r : ℂ) * u r A * star (u r B) * v b' B) =
                  (μ r : ℂ) * (∑ A, star (v a A) * u r A) * (∑ B, star (u r B) * v b' B) := by
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun B _ => ?_
                rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun A _ => by ring
              have hst : ∑ B, star (u r B) * v b' B = star (∑ B, star (v b' B) * u r B) := by
                rw [star_sum]; exact Finset.sum_congr rfl fun B _ => by rw [star_mul, star_star, mul_comm]
              rw [hA, hst]
            have hJ_lin : ∀ r : Fin k, ∀ z : Cp p, J_l (uPrj r) z = ∑ a ∈ S, secInner (v a) (u r) * J_l (v a) z :=
              fun r z => by
                unfold J_l; dsimp [uPrj]; split_ifs
                · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
                · simp
            symm
            calc ∑ r : Fin k, (μ r : ℂ) * J_l (uPrj r) x * star (J_l (uPrj r) y)
                = ∑ r : Fin k, ∑ a ∈ S, ∑ b' ∈ S,
                    ((μ r : ℂ) * secInner (v a) (u r) * star (secInner (v b') (u r))) *
                      (J_l (v a) x * star (J_l (v b') y)) :=
                  Finset.sum_congr rfl fun r _ => by
                    rw [hJ_lin r x, hJ_lin r y, star_sum, Finset.mul_sum]
                    calc ∑ b' ∈ S, ((μ r : ℂ) * ∑ a ∈ S, secInner (v a) (u r) * J_l (v a) x) *
                            star (secInner (v b') (u r) * J_l (v b') y)
                        = ∑ b' ∈ S, ∑ a ∈ S,
                            ((μ r : ℂ) * secInner (v a) (u r) * star (secInner (v b') (u r))) *
                              (J_l (v a) x * star (J_l (v b') y)) :=
                          Finset.sum_congr rfl fun b' _ => by
                            rw [Finset.mul_sum, Finset.sum_mul]
                            exact Finset.sum_congr rfl fun a _ => by rw [star_mul]; ring
                      _ = ∑ a ∈ S, ∑ b' ∈ S, _ := Finset.sum_comm
              _ = ∑ a ∈ S, ∑ r : Fin k, ∑ b' ∈ S, _ := Finset.sum_comm
              _ = ∑ a ∈ S, ∑ b' ∈ S, ∑ r : Fin k, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = Kmid' x y := Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b' _ => by
                    rw [← Finset.sum_mul, ← hq a b']
        -- Split `actualDens - freeDens = (actualDens - Kmid') + (Kmid' - Kfin) - Ktail`!
        have hpiece1 : ‖∑ i : Fin n, ∫ x, ∫ y,
            star (f p i x) * (actualDens sel t b p l x y - Kmid' x y) * g p i y ∂mc p ∂mc p‖ ≤ η / 3 := by
          have hdec : ∀ x y, actualDens sel t b p l x y - Kmid' x y =
              ∑ r : Fin k, (μ r : ℂ) *
                (J_l (wRes r) x * star (J_l (u r) y) + J_l (uPrj r) x * star (J_l (wRes r) y)) := fun x y => by
            rw [actualDens_eq_sum_J_l sel ht p l μ u hu_mat x y, hKmid'_eq x y, ← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            have hadd : ∀ z : Cp p, J_l (u r) z = J_l (uPrj r) z + J_l (wRes r) z := fun z => by
              unfold J_l; dsimp [uPrj, wRes]; split_ifs <;> simp [mul_sub]
            rw [hadd x, hadd y, star_add]; ring
          have hiy_rk : ∀ (a' b' : Cp p → ℂ) (i : Fin n) (x : Cp p), MeasureTheory.MemLp b' 2 (mc p) →
              MeasureTheory.Integrable (fun y => star (f p i x) * (a' x * star (b' y)) * g p i y) (mc p) :=
            fun a' b' i x hb' => ((hb'.star.integrable_mul (hg.1 p hpM i)).const_mul (star (f p i x) * a' x)).congr
              (Filter.Eventually.of_forall fun y => by change _ * (star (b' y) * g p i y) = _; ring)
          have hlin : ∀ (a' b' : Cp p → ℂ) (i : Fin n),
              MeasureTheory.MemLp a' 2 (mc p) → MeasureTheory.MemLp b' 2 (mc p) →
              MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * (a' x * star (b' y)) * g p i y ∂mc p) (mc p) :=
            fun a' b' i ha hb' => by
              have hrew : (fun x => ∫ y, star (f p i x) * (a' x * star (b' y)) * g p i y ∂mc p) =
                  fun x => (∫ y, star (b' y) * g p i y ∂mc p) * (star (f p i x) * a' x) := funext fun x => by
                have hy : (fun y => star (f p i x) * (a' x * star (b' y)) * g p i y) =
                    fun y => (star (f p i x) * a' x) * (star (b' y) * g p i y) := funext fun _ => by ring
                rw [hy, MeasureTheory.integral_const_mul, mul_comm]
              rw [hrew]; exact ((hf.1 p hpM i).star.integrable_mul ha).const_mul _
          have hsum_i : ∑ i : Fin n, ∫ x, ∫ y,
              star (f p i x) * (actualDens sel t b p l x y - Kmid' x y) * g p i y ∂mc p ∂mc p =
              ∑ r : Fin k, (μ r : ℂ) *
                ((∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (J_l (wRes r) x * star (J_l (u r) y)) * g p i y ∂mc p ∂mc p) +
                 (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (J_l (uPrj r) x * star (J_l (wRes r) y)) * g p i y ∂mc p ∂mc p)) := by
            have hstep_i : ∀ i : Fin n,
                ∫ x, ∫ y, star (f p i x) * (actualDens sel t b p l x y - Kmid' x y) * g p i y ∂mc p ∂mc p =
                ∑ r : Fin k, (μ r : ℂ) *
                  ((∫ x, ∫ y, star (f p i x) * (J_l (wRes r) x * star (J_l (u r) y)) * g p i y ∂mc p ∂mc p) +
                   (∫ x, ∫ y, star (f p i x) * (J_l (uPrj r) x * star (J_l (wRes r) y)) * g p i y ∂mc p ∂mc p)) :=
              fun i => by
                have hiy_r : ∀ (r : Fin k) (x : Cp p),
                    MeasureTheory.Integrable (fun y => (μ r : ℂ) *
                      (star (f p i x) * (J_l (wRes r) x * star (J_l (u r) y)) * g p i y +
                       star (f p i x) * (J_l (uPrj r) x * star (J_l (wRes r) y)) * g p i y)) (mc p) :=
                  fun r x => ((hiy_rk _ _ i x (J_l_memLp (u r))).add (hiy_rk _ _ i x (J_l_memLp (wRes r)))).const_mul _
                have hix_r : ∀ (r : Fin k),
                    MeasureTheory.Integrable (fun x => (μ r : ℂ) *
                      ((∫ y, star (f p i x) * (J_l (wRes r) x * star (J_l (u r) y)) * g p i y ∂mc p) +
                       (∫ y, star (f p i x) * (J_l (uPrj r) x * star (J_l (wRes r) y)) * g p i y ∂mc p))) (mc p) :=
                  fun r => ((hlin _ _ i (J_l_memLp (wRes r)) (J_l_memLp (u r))).add
                    (hlin _ _ i (J_l_memLp (uPrj r)) (J_l_memLp (wRes r)))).const_mul _
                have hpt_x : ∀ x : Cp p,
                    ∫ y, star (f p i x) * (actualDens sel t b p l x y - Kmid' x y) * g p i y ∂mc p =
                    ∑ r : Fin k, (μ r : ℂ) *
                      ((∫ y, star (f p i x) * (J_l (wRes r) x * star (J_l (u r) y)) * g p i y ∂mc p) +
                       (∫ y, star (f p i x) * (J_l (uPrj r) x * star (J_l (wRes r) y)) * g p i y ∂mc p)) :=
                  fun x => by
                    have hfn : (fun y => star (f p i x) * (actualDens sel t b p l x y - Kmid' x y) * g p i y) =
                        fun y => ∑ r : Fin k, (μ r : ℂ) *
                          (star (f p i x) * (J_l (wRes r) x * star (J_l (u r) y)) * g p i y +
                           star (f p i x) * (J_l (uPrj r) x * star (J_l (wRes r) y)) * g p i y) :=
                      funext fun y => by
                        rw [hdec x y, Finset.mul_sum, Finset.sum_mul]
                        exact Finset.sum_congr rfl fun _ _ => by ring
                    rw [hfn, integral_finset_sum_b3 Finset.univ _ fun r _ => hiy_r r x]
                    refine Finset.sum_congr rfl fun r _ => ?_
                    rw [MeasureTheory.integral_const_mul,
                      MeasureTheory.integral_add (hiy_rk _ _ i x (J_l_memLp (u r))) (hiy_rk _ _ i x (J_l_memLp (wRes r)))]
                rw [show (fun x => ∫ y, star (f p i x) * (actualDens sel t b p l x y - Kmid' x y) * g p i y ∂mc p) = _ from
                  funext hpt_x, integral_finset_sum_b3 Finset.univ _ fun r _ => hix_r r]
                refine Finset.sum_congr rfl fun r _ => ?_
                rw [MeasureTheory.integral_const_mul,
                  MeasureTheory.integral_add (hlin _ _ i (J_l_memLp (wRes r)) (J_l_memLp (u r)))
                    (hlin _ _ i (J_l_memLp (uPrj r)) (J_l_memLp (wRes r)))]
            calc ∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (actualDens sel t b p l x y - Kmid' x y) * g p i y ∂mc p ∂mc p
                = ∑ i : Fin n, ∑ r : Fin k, (μ r : ℂ) *
                    ((∫ x, ∫ y, star (f p i x) * (J_l (wRes r) x * star (J_l (u r) y)) * g p i y ∂mc p ∂mc p) +
                     (∫ x, ∫ y, star (f p i x) * (J_l (uPrj r) x * star (J_l (wRes r) y)) * g p i y ∂mc p ∂mc p)) :=
                  Finset.sum_congr rfl fun i _ => hstep_i i
              _ = ∑ r : Fin k, ∑ i : Fin n, _ := Finset.sum_comm
              _ = _ := Finset.sum_congr rfl fun r _ => by rw [← Finset.mul_sum, Finset.sum_add_distrib]
          rw [hsum_i]
          have hres_eq := sum_mu_res_normSq_eq μ u (rhoSec sel t b l p) hu_mat hu_tr
            (fun r => by
              have h := congrArg Complex.re (hu_orth r r)
              simp only [↓reduceIte, Complex.one_re] at h
              rw [← h]; unfold secInner secNormSq; rw [Complex.re_sum]
              exact Finset.sum_congr rfl fun A _ => by
                rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]) S v
          have hR_le : ∑ r : Fin k, μ r * secNormSq (wRes r) ≤ δres := by
            rw [hres_eq]; exact hres
          have hsum_mu_le : ∑ r : Fin k, μ r ≤ 1 := by
            rw [hu_tr]
            have htot : ∑ q ∈ Finset.range (V l + 1),
                ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = q), (rho sel t b l A A).re = 1 := by
              have h1 := congrArg Complex.re (trace_rho_eq_one sel ht (b := b) l)
              rw [Complex.one_re] at h1; rw [← h1]
              simp only [Matrix.trace, Matrix.diag, Complex.re_sum]
              rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Finset.range (V l + 1))
                (g := fun A : Q l => A.card) (fun A _ => Finset.mem_range.mpr (Nat.lt_succ_of_le (by
                  have := Finset.card_le_univ A; rwa [card_X] at this)))]
            by_cases hpv : p ≤ V l
            · rw [show ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re =
                  ∑ A ∈ Finset.univ.filter (fun A : Q l => A.card = p), (rho sel t b l A A).re from
                Finset.sum_bij (fun A _ => A.1) (fun A _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, A.2⟩)
                  (fun _ _ _ _ h => Subtype.ext h) (fun A hA => ⟨⟨A, (Finset.mem_filter.mp hA).2⟩, Finset.mem_univ _, rfl⟩)
                  (fun _ _ => rfl)]
              rw [← htot]
              exact Finset.single_le_sum (fun q _ => trace_rho_sector_nonneg sel ht l q) (Finset.mem_range.mpr (Nat.lt_succ_of_le hpv))
            · rw [Finset.sum_eq_zero fun A _ => by have := Finset.card_le_univ A.1; rw [card_X, A.2] at this; omega]; norm_num
          calc ‖∑ r : Fin k, (μ r : ℂ) *
                ((∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (J_l (wRes r) x * star (J_l (u r) y)) * g p i y ∂mc p ∂mc p) +
                 (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (J_l (uPrj r) x * star (J_l (wRes r) y)) * g p i y ∂mc p ∂mc p))‖
              ≤ ∑ r : Fin k, μ r * (secNorm (wRes r) * secNorm (u r) + secNorm (uPrj r) * secNorm (wRes r)) :=
                (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => by
                  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_nn r)]
                  refine mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add ?_ ?_)) (hμ_nn r)
                  · have hb1 := bessel_rank_one hf hg hpM (J_l_memLp (wRes r)) (J_l_memLp (u r))
                    rw [hJnorm, hJnorm] at hb1; exact hb1
                  · have hb2 := bessel_rank_one hf hg hpM (J_l_memLp (uPrj r)) (J_l_memLp (wRes r))
                    rw [hJnorm, hJnorm] at hb2; exact hb2)
            _ ≤ η / 3 := sec_mu_res_norm_bound hμ_nn hu_orth
                (fun r => funext fun A => by dsimp [wRes, uPrj]; ring)
                hδres_pos (min_le_left _ _) (min_le_right _ _) hsum_mu_le hR_le
        have hpiece2 : ‖∑ i : Fin n, ∫ x, ∫ y,
            star (f p i x) * (Kmid' x y - Kfin x y) * g p i y ∂mc p ∂mc p‖ ≤ η / 3 := by
          have hsub : ∀ x y, Kmid' x y - Kfin x y =
              (∑ a ∈ S, ∑ b' ∈ S,
                (secInner (v a) (rhoSec sel t b l p *ᵥ v b') - if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0) *
                  (J_l (v a) x * star (J_l (v b') y))) +
              (∑ a ∈ S, ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) *
                ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y) +
                  Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) := fun x y => by
            have hd : ∑ a ∈ S, ∑ b' ∈ S, (if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0) *
                (J_l (v a) x * star (J_l (v b') y)) =
                ∑ a ∈ S, ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (J_l (v a) x * star (J_l (v a) y)) :=
              Finset.sum_congr rfl fun a ha => by
                rw [Finset.sum_eq_single a]
                · rw [ite_eq_left rfl]
                · intro b' _ hb'; rw [ite_eq_right hb'.symm, zero_mul]
                · intro hc; exact absurd ha hc
            let diag : ℂ := ∑ a ∈ S, ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (J_l (v a) x * star (J_l (v a) y))
            have h1 : (∑ a ∈ S, ∑ b' ∈ S,
                (secInner (v a) (rhoSec sel t b l p *ᵥ v b') - if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0) *
                  (J_l (v a) x * star (J_l (v b') y))) = Kmid' x y - diag := by
              change _ = Kmid' x y - ∑ a ∈ S, ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (J_l (v a) x * star (J_l (v a) y))
              rw [← hd, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [← Finset.sum_sub_distrib]
              exact Finset.sum_congr rfl fun b' _ => sub_mul _ _ _
            have h2 : (∑ a ∈ S, ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) *
                ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y) +
                  Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) = diag - Kfin x y := by
              dsimp only [diag, Kfin]; rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun a _ => ?_
              rw [show star (J_l (v a) y - Phi a.1 a.2.1 y) = star (J_l (v a) y) - star (Phi a.1 a.2.1 y) from star_sub _ _]; ring
            rw [show Kmid' x y - Kfin x y = (Kmid' x y - diag) + (diag - Kfin x y) by ring, h1, h2]
          -- Bound the two finite sums directly by `bessel_rank_one_scaled`!
          have hbd_rk : ∀ (c : ℂ) (a' b' : Cp p → ℂ),
              MeasureTheory.MemLp a' 2 (mc p) → MeasureTheory.MemLp b' 2 (mc p) →
              ‖∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (c * (a' x * star (b' y))) * g p i y ∂mc p ∂mc p‖ ≤
              ‖c‖ * Real.sqrt (∫ x, ‖a' x‖ ^ 2 ∂mc p) * Real.sqrt (∫ y, ‖b' y‖ ^ 2 ∂mc p) :=
            fun c _ _ ha hb' => bessel_rank_one_scaled hf hg hpM c ha hb'
          have hS_sq : ((S.card : ℝ) ^ 2) * (η / (6 * ((S.card : ℝ) ^ 2 + 1))) ≤ η / 6 := by
            have : (S.card : ℝ) ^ 2 ≤ (S.card : ℝ) ^ 2 + 1 := by linarith
            calc _ ≤ ((S.card : ℝ) ^ 2 + 1) * (η / (6 * ((S.card : ℝ) ^ 2 + 1))) :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ = η / 6 := by field_simp [show ((S.card : ℝ) ^ 2 + 1) ≠ 0 by positivity]
          have hS_1 : (S.card : ℝ) * (η / (6 * ((S.card : ℝ) + 1))) ≤ η / 6 := by
            have : (S.card : ℝ) ≤ (S.card : ℝ) + 1 := by linarith
            calc _ ≤ ((S.card : ℝ) + 1) * (η / (6 * ((S.card : ℝ) + 1))) :=
                  mul_le_mul_of_nonneg_right this (by positivity)
              _ = η / 6 := by field_simp [show ((S.card : ℝ) + 1) ≠ 0 by positivity]
          have hsum_split : ∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (Kmid' x y - Kfin x y) * g p i y ∂mc p ∂mc p =
              (∑ a ∈ S, ∑ b' ∈ S,
                ∑ i : Fin n, ∫ x, ∫ y, star (f p i x) *
                  ((secInner (v a) (rhoSec sel t b l p *ᵥ v b') - if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0) *
                    (J_l (v a) x * star (J_l (v b') y))) * g p i y ∂mc p ∂mc p) +
              (∑ a ∈ S,
                ((∑ i : Fin n, ∫ x, ∫ y, star (f p i x) *
                  (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y ∂mc p ∂mc p) +
                (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) *
                  (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y ∂mc p ∂mc p))) := by
            -- Pure finite linearity of `∫`!
            have hiy : ∀ (c : ℂ) (a' b' : Cp p → ℂ) (i : Fin n) (x : Cp p),
                MeasureTheory.MemLp b' 2 (mc p) →
                MeasureTheory.Integrable (fun y => star (f p i x) * (c * (a' x * star (b' y))) * g p i y) (mc p) :=
              fun c a' b' i x hb' => ((hb'.star.integrable_mul (hg.1 p hpM i)).const_mul (c * (star (f p i x) * a' x))).congr
                (Filter.Eventually.of_forall fun y => by change _ * (star (b' y) * g p i y) = _; ring)
            have hix : ∀ (c : ℂ) (a' b' : Cp p → ℂ) (i : Fin n),
                MeasureTheory.MemLp a' 2 (mc p) → MeasureTheory.MemLp b' 2 (mc p) →
                MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * (c * (a' x * star (b' y))) * g p i y ∂mc p) (mc p) :=
              fun c a' b' i ha hb' => (((hf.1 p hpM i).star.integrable_mul ha).const_mul (c * ∫ y, star (b' y) * g p i y ∂mc p)).congr
                (Filter.Eventually.of_forall fun x => by
                  change _ * (star (f p i x) * a' x) = _
                  have hy : (fun y => star (f p i x) * (c * (a' x * star (b' y))) * g p i y) =
                      fun y => (c * (star (f p i x) * a' x)) * (star (b' y) * g p i y) := funext fun _ => by ring
                  dsimp only; rw [hy, MeasureTheory.integral_const_mul]; ring)
            have hlin_s : ∀ (i : Fin n),
                ∫ x, ∫ y, star (f p i x) * (Kmid' x y - Kfin x y) * g p i y ∂mc p ∂mc p =
                (∑ a ∈ S, ∑ b' ∈ S, ∫ x, ∫ y, star (f p i x) *
                  ((secInner (v a) (rhoSec sel t b l p *ᵥ v b') - if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0) *
                    (J_l (v a) x * star (J_l (v b') y))) * g p i y ∂mc p ∂mc p) +
                (∑ a ∈ S, (∫ x, ∫ y, star (f p i x) *
                    (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y ∂mc p ∂mc p +
                  ∫ x, ∫ y, star (f p i x) *
                    (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y ∂mc p ∂mc p)) :=
              fun i => by
                let cM : {a : O // keepOcc sel p a} → {a : O // keepOcc sel p a} → ℂ := fun a b' =>
                  secInner (v a) (rhoSec sel t b l p *ᵥ v b') - if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0
                let cW : {a : O // keepOcc sel p a} → ℂ := fun a => ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ)
                have hiy1 : ∀ a b' x, MeasureTheory.Integrable (fun y => star (f p i x) * (cM a b' * (J_l (v a) x * star (J_l (v b') y))) * g p i y) (mc p) :=
                  fun a b' x => hiy (cM a b') (J_l (v a)) (J_l (v b')) i x (J_l_memLp (v b'))
                have hiy2 : ∀ a x, MeasureTheory.Integrable (fun y => star (f p i x) * (cW a * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y) (mc p) :=
                  fun a x => hiy (cW a) (fun z => J_l (v a) z - Phi a.1 a.2.1 z) (J_l (v a)) i x (J_l_memLp (v a))
                have hiy3 : ∀ a x, MeasureTheory.Integrable (fun y => star (f p i x) * (cW a * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y) (mc p) :=
                  fun a x => hiy (cW a) (Phi a.1 a.2.1) (fun z => J_l (v a) z - Phi a.1 a.2.1 z) i x ((J_l_memLp (v a)).sub (Phi_memLp a.1 a.2.1))
                have hix1 : ∀ a b', MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * (cM a b' * (J_l (v a) x * star (J_l (v b') y))) * g p i y ∂mc p) (mc p) :=
                  fun a b' => hix (cM a b') (J_l (v a)) (J_l (v b')) i (J_l_memLp (v a)) (J_l_memLp (v b'))
                have hix2 : ∀ a, MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * (cW a * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y ∂mc p) (mc p) :=
                  fun a => hix (cW a) (fun z => J_l (v a) z - Phi a.1 a.2.1 z) (J_l (v a)) i ((J_l_memLp (v a)).sub (Phi_memLp a.1 a.2.1)) (J_l_memLp (v a))
                have hix3 : ∀ a, MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * (cW a * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y ∂mc p) (mc p) :=
                  fun a => hix (cW a) (Phi a.1 a.2.1) (fun z => J_l (v a) z - Phi a.1 a.2.1 z) i (Phi_memLp a.1 a.2.1) ((J_l_memLp (v a)).sub (Phi_memLp a.1 a.2.1))
                have hAy : ∀ x, MeasureTheory.Integrable (fun y => ∑ a ∈ S, ∑ b' ∈ S, star (f p i x) * (cM a b' * (J_l (v a) x * star (J_l (v b') y))) * g p i y) (mc p) :=
                  fun x => integrable_finset_sum_b3 S _ fun a _ => integrable_finset_sum_b3 S _ fun b' _ => hiy1 a b' x
                have hBy : ∀ x, MeasureTheory.Integrable (fun y => ∑ a ∈ S, (star (f p i x) * (cW a * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y +
                    star (f p i x) * (cW a * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y)) (mc p) :=
                  fun x => integrable_finset_sum_b3 S _ fun a _ => (hiy2 a x).add (hiy3 a x)
                have hAx : MeasureTheory.Integrable (fun x => ∑ a ∈ S, ∑ b' ∈ S, ∫ y, star (f p i x) * (cM a b' * (J_l (v a) x * star (J_l (v b') y))) * g p i y ∂mc p) (mc p) :=
                  integrable_finset_sum_b3 S _ fun a _ => integrable_finset_sum_b3 S _ fun b' _ => hix1 a b'
                have hBx : MeasureTheory.Integrable (fun x => ∑ a ∈ S, ((∫ y, star (f p i x) * (cW a * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y ∂mc p) +
                    (∫ y, star (f p i x) * (cW a * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y ∂mc p))) (mc p) :=
                  integrable_finset_sum_b3 S _ fun a _ => (hix2 a).add (hix3 a)
                have hpt_x : ∀ x : Cp p,
                    ∫ y, star (f p i x) * (Kmid' x y - Kfin x y) * g p i y ∂mc p =
                    (∑ a ∈ S, ∑ b' ∈ S, ∫ y, star (f p i x) * (cM a b' * (J_l (v a) x * star (J_l (v b') y))) * g p i y ∂mc p) +
                    (∑ a ∈ S, ((∫ y, star (f p i x) * (cW a * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y ∂mc p) +
                      (∫ y, star (f p i x) * (cW a * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y ∂mc p))) :=
                  fun x => by
                    have hfn : (fun y => star (f p i x) * (Kmid' x y - Kfin x y) * g p i y) =
                        fun y => (∑ a ∈ S, ∑ b' ∈ S, star (f p i x) * (cM a b' * (J_l (v a) x * star (J_l (v b') y))) * g p i y) +
                          (∑ a ∈ S, (star (f p i x) * (cW a * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y +
                            star (f p i x) * (cW a * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y)) :=
                      funext fun y => by
                        rw [hsub x y, mul_add, add_mul]; congr 1
                        · rw [Finset.mul_sum, Finset.sum_mul]
                          exact Finset.sum_congr rfl fun a _ => by rw [Finset.mul_sum, Finset.sum_mul]
                        · rw [Finset.mul_sum, Finset.sum_mul]
                          exact Finset.sum_congr rfl fun a _ => by dsimp only [cW]; ring
                    rw [hfn, MeasureTheory.integral_add (hAy x) (hBy x),
                      integral_finset_sum_b3 S (fun a y => ∑ b' ∈ S, star (f p i x) * (cM a b' * (J_l (v a) x * star (J_l (v b') y))) * g p i y)
                        fun a _ => integrable_finset_sum_b3 S _ fun b' _ => hiy1 a b' x,
                      integral_finset_sum_b3 S (fun a y => star (f p i x) * (cW a * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y +
                          star (f p i x) * (cW a * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y)
                        fun a _ => (hiy2 a x).add (hiy3 a x)]
                    congr 1
                    · exact Finset.sum_congr rfl fun a _ =>
                        integral_finset_sum_b3 S (fun b' y => star (f p i x) * (cM a b' * (J_l (v a) x * star (J_l (v b') y))) * g p i y)
                          fun b' _ => hiy1 a b' x
                    · exact Finset.sum_congr rfl fun a _ => MeasureTheory.integral_add (hiy2 a x) (hiy3 a x)
                rw [show (fun x => ∫ y, star (f p i x) * (Kmid' x y - Kfin x y) * g p i y ∂mc p) = _ from funext hpt_x,
                  MeasureTheory.integral_add hAx hBx,
                  integral_finset_sum_b3 S (fun a x => ∑ b' ∈ S, ∫ y, star (f p i x) * (cM a b' * (J_l (v a) x * star (J_l (v b') y))) * g p i y ∂mc p)
                    fun a _ => integrable_finset_sum_b3 S _ fun b' _ => hix1 a b',
                  integral_finset_sum_b3 S (fun a x => (∫ y, star (f p i x) * (cW a * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y ∂mc p) +
                      (∫ y, star (f p i x) * (cW a * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y ∂mc p))
                    fun a _ => (hix2 a).add (hix3 a)]
                congr 1
                · exact Finset.sum_congr rfl fun a _ =>
                    integral_finset_sum_b3 S (fun b' x => ∫ y, star (f p i x) * (cM a b' * (J_l (v a) x * star (J_l (v b') y))) * g p i y ∂mc p)
                      fun b' _ => hix1 a b'
                · exact Finset.sum_congr rfl fun a _ => MeasureTheory.integral_add (hix2 a) (hix3 a)
            rw [Finset.sum_congr rfl fun i _ => hlin_s i, Finset.sum_add_distrib]
            congr 1
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
            · rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun a _ => Finset.sum_add_distrib
          rw [hsum_split]
          have hA_bd : ‖∑ a ∈ S, ∑ b' ∈ S, ∑ i : Fin n, ∫ x, ∫ y, star (f p i x) *
              ((secInner (v a) (rhoSec sel t b l p *ᵥ v b') - if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0) *
                (J_l (v a) x * star (J_l (v b') y))) * g p i y ∂mc p ∂mc p‖ ≤ η / 6 := by
            calc _ ≤ ∑ a ∈ S, ∑ b' ∈ S, η / (6 * ((S.card : ℝ) ^ 2 + 1)) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha =>
                    (norm_sum_le _ _).trans (Finset.sum_le_sum fun b' hb' => by
                      have h := hbd_rk
                        (secInner (v a) (rhoSec sel t b l p *ᵥ v b') - if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0)
                        (J_l (v a)) (J_l (v b')) (J_l_memLp _) (J_l_memLp _)
                      rw [hJnorm, hJnorm] at h
                      refine h.trans ?_
                      exact hm a ha b' hb'))
              _ = ((S.card : ℝ) ^ 2) * (η / (6 * ((S.card : ℝ) ^ 2 + 1))) := by
                  simp only [Finset.sum_const, nsmul_eq_mul]; ring
              _ ≤ η / 6 := hS_sq
          have hB_bd : ‖∑ a ∈ S,
              ((∑ i : Fin n, ∫ x, ∫ y, star (f p i x) *
                (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y ∂mc p ∂mc p) +
               (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) *
                (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y ∂mc p ∂mc p))‖ ≤ η / 6 := by
            calc _ ≤ ∑ a ∈ S, η / (6 * ((S.card : ℝ) + 1)) :=
                  (norm_sum_le _ _).trans (Finset.sum_le_sum fun a ha => (norm_add_le _ _).trans (by
                    have h1 := hbd_rk (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ))
                      (fun x => J_l (v a) x - Phi a.1 a.2.1 x) (J_l (v a))
                      ((J_l_memLp (v a)).sub (Phi_memLp a.1 a.2.1)) (J_l_memLp (v a))
                    have h2 := hbd_rk (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ))
                      (Phi a.1 a.2.1) (fun x => J_l (v a) x - Phi a.1 a.2.1 x)
                      (Phi_memLp a.1 a.2.1) ((J_l_memLp (v a)).sub (Phi_memLp a.1 a.2.1))
                    rw [hJnorm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hw_nn a.1) hZ_pos.le)] at h1
                    rw [hPhi_norm, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (hw_nn a.1) hZ_pos.le)] at h2
                    linarith [hj a ha, h1, h2]))
              _ = (S.card : ℝ) * (η / (6 * ((S.card : ℝ) + 1))) := by
                  simp only [Finset.sum_const, nsmul_eq_mul]
              _ ≤ η / 6 := hS_1
          linarith [norm_add_le
            (∑ a ∈ S, ∑ b' ∈ S, ∑ i : Fin n, ∫ x, ∫ y, star (f p i x) *
              ((secInner (v a) (rhoSec sel t b l p *ᵥ v b') - if a = b' then ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) else 0) *
                (J_l (v a) x * star (J_l (v b') y))) * g p i y ∂mc p ∂mc p)
            (∑ a ∈ S,
              ((∑ i : Fin n, ∫ x, ∫ y, star (f p i x) *
                (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * ((J_l (v a) x - Phi a.1 a.2.1 x) * star (J_l (v a) y))) * g p i y ∂mc p ∂mc p) +
               (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) *
                (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (Phi a.1 a.2.1 x * star (J_l (v a) y - Phi a.1 a.2.1 y))) * g p i y ∂mc p ∂mc p))),
            hA_bd, hB_bd]
        have hpiece3 : ‖∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * Ktail x y * g p i y ∂mc p ∂mc p‖ ≤ η / 3 := by
          have hbt := bessel_free_tsum sel ht hb hf hg hpM (fun a : {a : O // number a = p} => ∀ x' ∈ S, x'.1 ≠ a.1)
          have htail_eq := free_tail_sum_eq_b3 sel ht hb p S
          have hdec_eq : (∑' a : {a : O // number a = p},
              @ite ℝ (∀ x' ∈ S, x'.1 ≠ a.1) (Classical.propDecidable _) (w sel t b a.1 / Zcont sel t b) 0) =
              ∑' a : {a : O // number a = p},
              @ite ℝ (∀ x' ∈ S, x'.1 ≠ a.1) Finset.decidableDforallFinset (w sel t b a.1 / Zcont sel t b) 0 :=
            tsum_congr fun a => by by_cases hP : ∀ x' ∈ S, x'.1 ≠ a.1 <;> simp [hP]
          have htail_le : (∑' a : {a : O // number a = p},
              @ite ℝ (∀ x' ∈ S, x'.1 ≠ a.1) (Classical.propDecidable _) (w sel t b a.1 / Zcont sel t b) 0) ≤ η / 3 := by
            rw [hdec_eq, htail_eq]
            exact hS.trans ((div_le_self hδres_pos.le (by norm_num)).trans ((min_le_left _ _).trans (by linarith)))
          have heq_lhs : (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * Ktail x y * g p i y ∂mc p ∂mc p) =
              ∑ i : Fin n, ∫ x, ∫ y, star (f p i x) *
                (∑' a : {a : O // number a = p},
                  @ite ℂ (∀ x' ∈ S, x'.1 ≠ a.1) (Classical.propDecidable _)
                    (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y)) 0) *
                g p i y ∂mc p ∂mc p :=
            Finset.sum_congr rfl fun i _ => MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x =>
              MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by
                dsimp only [Ktail]; congr 2; exact tsum_congr fun a => by
                  by_cases hP : ∀ x' ∈ S, x'.1 ≠ a.1 <;> simp [hP]))
          rw [heq_lhs]; exact hbt.trans htail_le
        have htot_split : ∑ i : Fin n, ∫ x, ∫ y,
            star (f p i x) * (actualDens sel t b p l x y - freeDens sel t b p x y) * g p i y ∂mc p ∂mc p =
            (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (actualDens sel t b p l x y - Kmid' x y) * g p i y ∂mc p ∂mc p) +
            (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (Kmid' x y - Kfin x y) * g p i y ∂mc p ∂mc p) -
            (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * Ktail x y * g p i y ∂mc p ∂mc p) := by
          have hrew : ∀ x y, actualDens sel t b p l x y - freeDens sel t b p x y =
              (actualDens sel t b p l x y - Kmid' x y) + (Kmid' x y - Kfin x y) - Ktail x y := fun x y => by
            rw [hKfree_split x y]; ring
          obtain ⟨hcont_tl0, hbd_tl0⟩ := tsum_kernel_cont_and_bd_b3 sel ht hb p (fun a => ∀ x' ∈ S, x'.1 ≠ a.1)
          have htl_eq_c : ∀ x y : Cp p,
              (∑' a : {a : O // number a = p},
                @ite ℂ (∀ x' ∈ S, x'.1 ≠ a.1) (Classical.propDecidable _)
                  (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * Phi a.1 a.2 x * star (Phi a.1 a.2 y)) 0) =
              Ktail x y := fun x y => by
            dsimp only [Ktail]; exact tsum_congr fun a => by
              by_cases hP : ∀ x' ∈ S, x'.1 ≠ a.1
              · rw [ite_eq_left hP, ite_eq_left hP]
              · rw [ite_eq_right hP, ite_eq_right hP]
          have hcont_tl : Continuous (fun q : Cp p × Cp p => Ktail q.1 q.2) :=
            hcont_tl0.congr fun q => htl_eq_c q.1 q.2
          have hbd_tl : ∀ x y : Cp p, ‖Ktail x y‖ ≤ (p.factorial : ℝ) := fun x y => by
            rw [← htl_eq_c x y]; exact hbd_tl0 x y
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          have htl_yx := kernel_int_y_x_b3 (K := Ktail) hpM hf hg hcont_tl hbd_tl i
          have hi_rk_y : ∀ (c : ℂ) (a' b' : Cp p → ℂ) (x : Cp p), MeasureTheory.MemLp b' 2 (mc p) →
              MeasureTheory.Integrable (fun y => star (f p i x) * (c * (a' x * star (b' y))) * g p i y) (mc p) :=
            fun c a' b' x hb' => ((hb'.star.integrable_mul (hg.1 p hpM i)).const_mul (c * (star (f p i x) * a' x))).congr
              (Filter.Eventually.of_forall fun y => by change _ * (star (b' y) * g p i y) = _; ring)
          have hi_rk_x : ∀ (c : ℂ) (a' b' : Cp p → ℂ), MeasureTheory.MemLp a' 2 (mc p) → MeasureTheory.MemLp b' 2 (mc p) →
              MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * (c * (a' x * star (b' y))) * g p i y ∂mc p) (mc p) :=
            fun c a' b' ha hb' => (((hf.1 p hpM i).star.integrable_mul ha).const_mul (c * ∫ y, star (b' y) * g p i y ∂mc p)).congr
              (Filter.Eventually.of_forall fun x => by
                change _ * (star (f p i x) * a' x) = _
                have hy : (fun y => star (f p i x) * (c * (a' x * star (b' y))) * g p i y) =
                    fun y => (c * (star (f p i x) * a' x)) * (star (b' y) * g p i y) := funext fun _ => by ring
                dsimp only; rw [hy, MeasureTheory.integral_const_mul]; ring)
          have hact_y : ∀ x, MeasureTheory.Integrable (fun y => star (f p i x) * actualDens sel t b p l x y * g p i y) (mc p) := fun x => by
            have hfn : (fun y => star (f p i x) * actualDens sel t b p l x y * g p i y) =
                fun y => ∑ r : Fin k, star (f p i x) * ((μ r : ℂ) * (J_l (u r) x * star (J_l (u r) y))) * g p i y :=
              funext fun y => by
                rw [actualDens_eq_sum_J_l sel ht p l μ u hu_mat x y, Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by ring
            rw [hfn]; exact integrable_finset_sum_b3 _ _ fun r _ => hi_rk_y (μ r : ℂ) (J_l (u r)) (J_l (u r)) x (J_l_memLp (u r))
          have hmid_y : ∀ x, MeasureTheory.Integrable (fun y => star (f p i x) * Kmid' x y * g p i y) (mc p) := fun x => by
            have hfn : (fun y => star (f p i x) * Kmid' x y * g p i y) =
                fun y => ∑ a ∈ S, ∑ b' ∈ S, star (f p i x) * (secInner (v a) (rhoSec sel t b l p *ᵥ v b') * (J_l (v a) x * star (J_l (v b') y))) * g p i y :=
              funext fun y => by
                dsimp only [Kmid']; rw [Finset.mul_sum, Finset.sum_mul]
                exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.sum_mul]
            rw [hfn]; exact integrable_finset_sum_b3 S _ fun a _ => integrable_finset_sum_b3 S _ fun b' _ =>
              hi_rk_y _ (J_l (v a)) (J_l (v b')) x (J_l_memLp (v b'))
          have hfin_y : ∀ x, MeasureTheory.Integrable (fun y => star (f p i x) * Kfin x y * g p i y) (mc p) := fun x => by
            have hfn : (fun y => star (f p i x) * Kfin x y * g p i y) =
                fun y => ∑ a ∈ S, star (f p i x) * (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (Phi a.1 a.2.1 x * star (Phi a.1 a.2.1 y))) * g p i y :=
              funext fun y => by dsimp only [Kfin]; rw [Finset.mul_sum, Finset.sum_mul]
            rw [hfn]; exact integrable_finset_sum_b3 S _ fun a _ => hi_rk_y _ (Phi a.1 a.2.1) (Phi a.1 a.2.1) x (Phi_memLp a.1 a.2.1)
          have hact_x : MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * actualDens sel t b p l x y * g p i y ∂mc p) (mc p) :=
            (integrable_finset_sum_b3 Finset.univ _ fun r _ => hi_rk_x (μ r : ℂ) (J_l (u r)) (J_l (u r)) (J_l_memLp (u r)) (J_l_memLp (u r))).congr
              (Filter.Eventually.of_forall fun x => by
                have hfn : (fun y => star (f p i x) * actualDens sel t b p l x y * g p i y) =
                    fun y => ∑ r : Fin k, star (f p i x) * ((μ r : ℂ) * (J_l (u r) x * star (J_l (u r) y))) * g p i y :=
                  funext fun y => by
                    rw [actualDens_eq_sum_J_l sel ht p l μ u hu_mat x y, Finset.mul_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ => by ring
                dsimp only; rw [hfn, integral_finset_sum_b3 Finset.univ _ fun r _ => hi_rk_y (μ r : ℂ) (J_l (u r)) (J_l (u r)) x (J_l_memLp (u r))])
          have hmid_x : MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * Kmid' x y * g p i y ∂mc p) (mc p) :=
            (integrable_finset_sum_b3 S _ fun a _ => integrable_finset_sum_b3 S _ fun b' _ =>
              hi_rk_x (secInner (v a) (rhoSec sel t b l p *ᵥ v b')) (J_l (v a)) (J_l (v b')) (J_l_memLp (v a)) (J_l_memLp (v b'))).congr
              (Filter.Eventually.of_forall fun x => by
                have hfn : (fun y => star (f p i x) * Kmid' x y * g p i y) =
                    fun y => ∑ a ∈ S, ∑ b' ∈ S, star (f p i x) * (secInner (v a) (rhoSec sel t b l p *ᵥ v b') * (J_l (v a) x * star (J_l (v b') y))) * g p i y :=
                  funext fun y => by
                    dsimp only [Kmid']; rw [Finset.mul_sum, Finset.sum_mul]
                    exact Finset.sum_congr rfl fun _ _ => by rw [Finset.mul_sum, Finset.sum_mul]
                dsimp only; rw [hfn, integral_finset_sum_b3 S _ fun a _ => integrable_finset_sum_b3 S _ fun b' _ => hi_rk_y _ (J_l (v a)) (J_l (v b')) x (J_l_memLp (v b'))]
                exact (Finset.sum_congr rfl fun a _ => integral_finset_sum_b3 S _ fun b' _ => hi_rk_y _ (J_l (v a)) (J_l (v b')) x (J_l_memLp (v b'))).symm)
          have hfin_x : MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * Kfin x y * g p i y ∂mc p) (mc p) :=
            (integrable_finset_sum_b3 S _ fun a _ => hi_rk_x ((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) (Phi a.1 a.2.1) (Phi a.1 a.2.1) (Phi_memLp a.1 a.2.1) (Phi_memLp a.1 a.2.1)).congr
              (Filter.Eventually.of_forall fun x => by
                have hfn : (fun y => star (f p i x) * Kfin x y * g p i y) =
                    fun y => ∑ a ∈ S, star (f p i x) * (((w sel t b a.1 / Zcont sel t b : ℝ) : ℂ) * (Phi a.1 a.2.1 x * star (Phi a.1 a.2.1 y))) * g p i y :=
                  funext fun y => by dsimp only [Kfin]; rw [Finset.mul_sum, Finset.sum_mul]
                dsimp only; rw [hfn, integral_finset_sum_b3 S _ fun a _ => hi_rk_y _ (Phi a.1 a.2.1) (Phi a.1 a.2.1) x (Phi_memLp a.1 a.2.1)])
          have hy1 : ∀ x, MeasureTheory.Integrable (fun y => star (f p i x) * (actualDens sel t b p l x y - Kmid' x y) * g p i y) (mc p) :=
            fun x => ((hact_y x).sub (hmid_y x)).congr (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.sub_apply]; ring)
          have hy2 : ∀ x, MeasureTheory.Integrable (fun y => star (f p i x) * (Kmid' x y - Kfin x y) * g p i y) (mc p) :=
            fun x => ((hmid_y x).sub (hfin_y x)).congr (Filter.Eventually.of_forall fun _ => by dsimp only [Pi.sub_apply]; ring)
          have hx1 : MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * (actualDens sel t b p l x y - Kmid' x y) * g p i y ∂mc p) (mc p) :=
            (hact_x.sub hmid_x).congr (Filter.Eventually.of_forall fun x => by
              dsimp only [Pi.sub_apply]
              rw [← MeasureTheory.integral_sub (hact_y x) (hmid_y x)]
              exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring))
          have hx2 : MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * (Kmid' x y - Kfin x y) * g p i y ∂mc p) (mc p) :=
            (hmid_x.sub hfin_x).congr (Filter.Eventually.of_forall fun x => by
              dsimp only [Pi.sub_apply]
              rw [← MeasureTheory.integral_sub (hmid_y x) (hfin_y x)]
              exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => by ring))
          exact double_int_add_sub_b3 hrew hy1 hy2 htl_yx.1 hx1 hx2 htl_yx.2
        rw [htot_split]
        exact ((norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add hpiece1 hpiece2)) hpiece3)).trans (by linarith)
    -- Step 3: combine `p < P0` (sum `≤ P0 * η ≤ ε/5`!) and `p ≥ P0` (`≤ ε/5 + ε/5`!)
    have hL_all : ∃ L1 : ℕ, ∀ l ≥ L1, ∀ p < P0, ∀ M n : ℕ, p ≤ M →
        ∀ f g : (q : ℕ) → Fin n → Cp q → ℂ, orth M n f → orth M n g →
        ‖∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (actualDens sel t b p l x y - freeDens sel t b p x y) * g p i y ∂mc p ∂mc p‖ ≤ η := by
      choose Lp hLp using hsec_bound
      exact ⟨(Finset.range P0).sup Lp, fun l hl p hp => hLp p l ((Finset.le_sup (Finset.mem_range.mpr hp)).trans hl)⟩
    obtain ⟨L1, hL1⟩ := hL_all
    refine ⟨max LT L1, fun l hl M n f g hf hg => ?_⟩
    rw [← Finset.sum_filter_add_sum_filter_not (Finset.range (M + 1)) (fun p => p < P0)]
    refine (norm_add_le _ _).trans ?_
    have hlo : ‖∑ p ∈ (Finset.range (M + 1)).filter (fun p => p < P0),
        ∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (actualDens sel t b p l x y - freeDens sel t b p x y) * g p i y ∂mc p ∂mc p‖ ≤
        ε / 5 := by
      calc _ ≤ ∑ p ∈ (Finset.range (M + 1)).filter (fun p => p < P0), η :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp =>
              hL1 l ((le_max_right _ _).trans hl) p (Finset.mem_filter.mp hp).2 M n
                (Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)) f g hf hg)
        _ ≤ (P0 : ℝ) * η := by
            rw [Finset.sum_const, nsmul_eq_mul]
            refine mul_le_mul_of_nonneg_right ?_ hη_pos.le
            have : ((Finset.range (M + 1)).filter (fun p => p < P0)).card ≤ P0 :=
              (Finset.card_le_card fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2).trans_eq (Finset.card_range P0)
            exact_mod_cast this
        _ ≤ ε / 5 := by
            dsimp [η]
            calc (P0 : ℝ) * (ε / (5 * ((P0 : ℝ) + 1)))
                ≤ ((P0 : ℝ) + 1) * (ε / (5 * ((P0 : ℝ) + 1))) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
              _ = ε / 5 := by field_simp [show ((P0 : ℝ) + 1) ≠ 0 by positivity]
    have hhi : ‖∑ p ∈ (Finset.range (M + 1)).filter (fun p => ¬ p < P0),
        ∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (actualDens sel t b p l x y - freeDens sel t b p x y) * g p i y ∂mc p ∂mc p‖ ≤
        2 * ε / 5 := by
      have hf_eq : (Finset.range (M + 1)).filter (fun p => ¬ p < P0) =
          (Finset.range (M + 1)).filter (fun p => P0 ≤ p) := by ext p; simp [not_lt]
      rw [hf_eq]
      have hpa : ∀ p ∈ (Finset.range (M + 1)).filter (fun p => P0 ≤ p),
          ‖∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (actualDens sel t b p l x y - freeDens sel t b p x y) * g p i y ∂mc p ∂mc p‖ ≤
          (∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re) +
          (∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b) := fun p hp => by
        have hpM : p ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hp).1)
        obtain ⟨k, μ, u, hμ_nn, hu_orth, hu_mat, hu_tr⟩ := rhoSec_spectral sel (b := b) ht l p
        have hact : ‖∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * actualDens sel t b p l x y * g p i y ∂mc p ∂mc p‖ ≤
            ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re := by
          rw [← hu_tr]
          have hiy_r : ∀ (r : Fin k) (i : Fin n) (x : Cp p),
              MeasureTheory.Integrable (fun y => star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y) (mc p) :=
            fun r i x => (((J_l_memLp (u r)).star.integrable_mul (hg.1 p hpM i)).const_mul ((μ r : ℂ) * (star (f p i x) * J_l (u r) x))).congr
              (Filter.Eventually.of_forall fun _ => by change _ * (star (J_l (u r) _) * g p i _) = _; ring)
          have hix_r : ∀ (r : Fin k) (i : Fin n),
              MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y ∂mc p) (mc p) :=
            fun r i => (((hf.1 p hpM i).star.integrable_mul (J_l_memLp (u r))).const_mul ((μ r : ℂ) * ∫ y, star (J_l (u r) y) * g p i y ∂mc p)).congr
              (Filter.Eventually.of_forall fun x => by
                change _ * (star (f p i x) * J_l (u r) x) = _
                have hy : (fun y => star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y) =
                    fun y => ((μ r : ℂ) * (star (f p i x) * J_l (u r) x)) * (star (J_l (u r) y) * g p i y) := funext fun _ => by ring
                dsimp only; rw [hy, MeasureTheory.integral_const_mul]; ring)
          have hlin : ∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * actualDens sel t b p l x y * g p i y ∂mc p ∂mc p =
              ∑ r : Fin k, (μ r : ℂ) * ∑ i : Fin n, ∫ x, ∫ y,
                star (f p i x) * (J_l (u r) x * star (J_l (u r) y)) * g p i y ∂mc p ∂mc p := by
            have hstep_i : ∀ i : Fin n,
                ∫ x, ∫ y, star (f p i x) * actualDens sel t b p l x y * g p i y ∂mc p ∂mc p =
                ∑ r : Fin k, (μ r : ℂ) * ∫ x, ∫ y, star (f p i x) * (J_l (u r) x * star (J_l (u r) y)) * g p i y ∂mc p ∂mc p :=
              fun i => by
                have hpt_x : ∀ x : Cp p,
                    ∫ y, star (f p i x) * actualDens sel t b p l x y * g p i y ∂mc p =
                    ∑ r : Fin k, ∫ y, star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y ∂mc p :=
                  fun x => by
                    have hfn : (fun y => star (f p i x) * actualDens sel t b p l x y * g p i y) =
                        fun y => ∑ r : Fin k, star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y :=
                      funext fun y => by rw [actualDens_eq_sum_J_l sel ht p l μ u hu_mat x y, Finset.mul_sum, Finset.sum_mul]
                    rw [hfn, integral_finset_sum_b3 Finset.univ _ fun r _ => hiy_r r i x]
                rw [show (fun x => ∫ y, star (f p i x) * actualDens sel t b p l x y * g p i y ∂mc p) = _ from funext hpt_x,
                  integral_finset_sum_b3 Finset.univ _ fun r _ => hix_r r i]
                refine Finset.sum_congr rfl fun r _ => ?_
                have hi : ∀ x, ∫ y, star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y ∂mc p =
                    (μ r : ℂ) * ∫ y, star (f p i x) * (J_l (u r) x * star (J_l (u r) y)) * g p i y ∂mc p := fun x => by
                  have hfn : (fun y => star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y) =
                      fun y => (μ r : ℂ) * (star (f p i x) * (J_l (u r) x * star (J_l (u r) y)) * g p i y) := funext fun _ => by ring
                  rw [hfn, MeasureTheory.integral_const_mul]
                rw [show (fun x => ∫ y, star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y ∂mc p) = _ from
                  funext hi, MeasureTheory.integral_const_mul]
            rw [Finset.sum_congr rfl fun i _ => hstep_i i, Finset.sum_comm]
            exact Finset.sum_congr rfl fun _ _ => (Finset.mul_sum _ _ _).symm
          rw [hlin]
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun r _ => ?_)
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hμ_nn r)]
          refine mul_le_of_le_one_right (hμ_nn r) ((bessel_rank_one hf hg hpM (J_l_memLp (u r)) (J_l_memLp (u r))).trans_eq ?_)
          have h := congrArg Complex.re (J_l_isometry (u r) (u r))
          rw [hu_orth r r, ite_eq_left rfl, Complex.one_re] at h
          have hl1 : ∫ x, ‖J_l (u r) x‖ ^ 2 ∂mc p = 1 := by
            rw [← h, re_integral_eq_integral_re_b3 (f := fun x => star (J_l (u r) x) * J_l (u r) x)
              ((J_l_memLp (u r)).star.integrable_mul (J_l_memLp (u r)))]
            exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun _ => by
              dsimp only; rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re])
          rw [hl1, Real.sqrt_one, mul_one]
        have hfr : ‖∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * freeDens sel t b p x y * g p i y ∂mc p ∂mc p‖ ≤
            ∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b := by
          have hbt := bessel_free_tsum sel ht hb hf hg hpM (fun _ : {a : O // number a = p} => True)
          simpa [freeDens_eq_tsum_Phi sel ht hb p] using hbt
        have hsplit_af : ∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * (actualDens sel t b p l x y - freeDens sel t b p x y) * g p i y ∂mc p ∂mc p =
            (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * actualDens sel t b p l x y * g p i y ∂mc p ∂mc p) -
            (∑ i : Fin n, ∫ x, ∫ y, star (f p i x) * freeDens sel t b p x y * g p i y ∂mc p ∂mc p) := by
          obtain ⟨hcont_fr, hbd_fr⟩ := tsum_kernel_cont_and_bd_b3 sel ht hb p (fun _ => True)
          have hcont_f : Continuous (fun q : Cp p × Cp p => freeDens sel t b p q.1 q.2) := by
            refine hcont_fr.congr fun q => ?_
            rw [freeDens_eq_tsum_Phi sel ht hb p q.1 q.2]; exact tsum_congr fun a => by simp
          have hbd_f : ∀ x y : Cp p, ‖freeDens sel t b p x y‖ ≤ (p.factorial : ℝ) := fun x y => by
            refine (le_of_eq (congrArg norm ?_)).trans (hbd_fr x y)
            rw [freeDens_eq_tsum_Phi sel ht hb p x y]; exact tsum_congr fun _ => by simp
          rw [← Finset.sum_sub_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
          have hfr_yx := kernel_int_y_x_b3 hpM hf hg hcont_f hbd_f i
          have hiy_a : ∀ x, MeasureTheory.Integrable (fun y => star (f p i x) * actualDens sel t b p l x y * g p i y) (mc p) := fun x => by
            have hfn : (fun y => star (f p i x) * actualDens sel t b p l x y * g p i y) =
                fun y => ∑ r : Fin k, star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y :=
              funext fun y => by rw [actualDens_eq_sum_J_l sel ht p l μ u hu_mat x y, Finset.mul_sum, Finset.sum_mul]
            rw [hfn]; exact integrable_finset_sum_b3 _ _ fun r _ =>
              (((J_l_memLp (u r)).star.integrable_mul (hg.1 p hpM i)).const_mul ((μ r : ℂ) * (star (f p i x) * J_l (u r) x))).congr
                (Filter.Eventually.of_forall fun _ => by change _ * (star (J_l (u r) _) * g p i _) = _; ring)
          have hix_a : MeasureTheory.Integrable (fun x => ∫ y, star (f p i x) * actualDens sel t b p l x y * g p i y ∂mc p) (mc p) :=
            (integrable_finset_sum_b3 Finset.univ _ fun r _ =>
              (((hf.1 p hpM i).star.integrable_mul (J_l_memLp (u r))).const_mul ((μ r : ℂ) * ∫ y, star (J_l (u r) y) * g p i y ∂mc p))).congr
              (Filter.Eventually.of_forall fun x => by
                have hfn : (fun y => star (f p i x) * actualDens sel t b p l x y * g p i y) =
                    fun y => ∑ r : Fin k, star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y :=
                  funext fun y => by rw [actualDens_eq_sum_J_l sel ht p l μ u hu_mat x y, Finset.mul_sum, Finset.sum_mul]
                dsimp only; rw [hfn, integral_finset_sum_b3 Finset.univ _ fun r _ =>
                  (((J_l_memLp (u r)).star.integrable_mul (hg.1 p hpM i)).const_mul ((μ r : ℂ) * (star (f p i x) * J_l (u r) x))).congr
                    (Filter.Eventually.of_forall fun _ => by change _ * (star (J_l (u r) _) * g p i _) = _; ring)]
                exact Finset.sum_congr rfl fun r _ => by
                  have hy : (fun y => star (f p i x) * ((μ r : ℂ) * J_l (u r) x * star (J_l (u r) y)) * g p i y) =
                      fun y => ((μ r : ℂ) * (star (f p i x) * J_l (u r) x)) * (star (J_l (u r) y) * g p i y) := funext fun _ => by ring
                  change _ * (star (f p i x) * J_l (u r) x) = _
                  rw [hy, MeasureTheory.integral_const_mul]; ring)
          rw [← MeasureTheory.integral_sub hix_a hfr_yx.2]
          refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
          dsimp only; rw [← MeasureTheory.integral_sub (hiy_a x) (hfr_yx.1 x)]
          exact MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun y => by ring)
        rw [hsplit_af]; exact (norm_sub_le _ _).trans (add_le_add hact hfr)
      calc _ ≤ ∑ p ∈ (Finset.range (M + 1)).filter (fun p => P0 ≤ p),
              ((∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re) +
                ∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum hpa)
        _ = (∑ p ∈ (Finset.range (M + 1)).filter (fun p => P0 ≤ p), ∑ A : FerroSpinGap.HSec l p, (rhoSec sel t b l p A A).re) +
            (∑ p ∈ (Finset.range (M + 1)).filter (fun p => P0 ≤ p), ∑' a : {a : O // number a = p}, w sel t b a.1 / Zcont sel t b) :=
            Finset.sum_add_distrib
        _ ≤ ε / 5 + ε / 5 := add_le_add (htail_a_P0 l ((le_max_left _ _).trans hl) M) (htail_f_P0 M)
        _ = 2 * ε / 5 := by ring
    linarith

end FerroDQSTL
