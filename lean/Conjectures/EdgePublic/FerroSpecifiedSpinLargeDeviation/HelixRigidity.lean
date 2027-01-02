import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.DiscreteFourier

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

open scoped Classical BigOperators

noncomputable def mZero (l : ℕ) (u : Field l) : Vec3 :=
  fun a => (V l : ℝ)⁻¹ * ∑ x : X l, u x a

noncomputable def cVec (l : ℕ) (u : Field l) (k : Fin 3) : Vec3 :=
  fun a => (V l : ℝ)⁻¹ * ∑ x : X l, (2 * Real.cos (2 * Real.pi * ((x k).val : ℝ) / R l)) * u x a

noncomputable def sVec (l : ℕ) (u : Field l) (k : Fin 3) : Vec3 :=
  fun a => (V l : ℝ)⁻¹ * ∑ x : X l, (2 * Real.sin (2 * Real.pi * ((x k).val : ℝ) / R l)) * u x a

noncomputable def bVec (l : ℕ) (b : ℝ) (u : Field l) (k : Fin 3) : Vec3 :=
  fun a => b⁻¹ * vcross (cVec l u k) (sVec l u k) a

noncomputable def KMacro (l : ℕ) (b : ℝ) (u : Field l) (a c : Fin 3) : ℝ :=
  ∑ k : Fin 3, (cVec l u k a * cVec l u k c + sVec l u k a * sVec l u k c + bVec l b u k a * bVec l b u k c)

noncomputable def higherModeMass (l : ℕ) (u : Field l) : ℝ :=
  ∑ k ∈ Finset.univ.filter (fun k : X l => k ≠ 0 ∧ k ∉ fundModes l), fHatNormSq l u k

def eAxis (l : ℕ) (k : Fin 3) : X l :=
  fun i => if i = k then 1 else 0

lemma eAxis_eq_axisStep (l : ℕ) (k : Fin 3) : eAxis l k = axisStep l k 1 := by
  ext i; unfold eAxis axisStep; simp

lemma phase_eAxis (l : ℕ) (k : Fin 3) (x : X l) :
    phase l (eAxis l k) x =
      Complex.exp (((2 * Real.pi * ((x k).val : ℝ) / R l : ℝ) : ℂ) * Complex.I) := by
  rw [phase_comm, eAxis_eq_axisStep, phase_axisStep, phase1D_natCast_eq]
  congr 1
  rw [show 2 * Real.pi * ((x k).val : ℝ) * ((1 : ℕ) : ℝ) / R l = 2 * Real.pi * ((x k).val : ℝ) / R l by norm_num]

lemma re_star_phase_eAxis (l : ℕ) (k : Fin 3) (x : X l) :
    (star (phase l (eAxis l k) x)).re = Real.cos (2 * Real.pi * ((x k).val : ℝ) / R l) := by
  rw [phase_eAxis, Complex.star_def, Complex.conj_re, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im, Complex.ofReal_im]
  ring

lemma im_star_phase_eAxis (l : ℕ) (k : Fin 3) (x : X l) :
    (star (phase l (eAxis l k) x)).im = -Real.sin (2 * Real.pi * ((x k).val : ℝ) / R l) := by
  rw [phase_eAxis, Complex.star_def, Complex.conj_im, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re]
  ring

lemma cVec_eq_re_fHat (l : ℕ) (u : Field l) (k : Fin 3) (a : Fin 3) :
    cVec l u k a = 2 * (fHat l u (eAxis l k) a).re := by
  unfold cVec fHat
  have hinv : ((V l : ℂ)⁻¹) = (((V l : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.re_ofReal_mul, Complex.re_sum]
  simp_rw [Complex.re_ofReal_mul, re_star_phase_eAxis]
  rw [show 2 * ((V l : ℝ)⁻¹ * ∑ x : X l, u x a * Real.cos (2 * Real.pi * ((x k).val : ℝ) / R l)) =
      (V l : ℝ)⁻¹ * ∑ x : X l, 2 * (u x a * Real.cos (2 * Real.pi * ((x k).val : ℝ) / R l)) by
        rw [← Finset.mul_sum]; ring]
  congr 1; exact Finset.sum_congr rfl fun x _ => by ring

lemma sVec_eq_im_fHat (l : ℕ) (u : Field l) (k : Fin 3) (a : Fin 3) :
    sVec l u k a = -2 * (fHat l u (eAxis l k) a).im := by
  unfold sVec fHat
  have hinv : ((V l : ℂ)⁻¹) = (((V l : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [hinv, Complex.im_ofReal_mul, Complex.im_sum]
  simp_rw [Complex.im_ofReal_mul, im_star_phase_eAxis]
  rw [show -2 * ((V l : ℝ)⁻¹ * ∑ x : X l, u x a * (-Real.sin (2 * Real.pi * ((x k).val : ℝ) / R l))) =
      (V l : ℝ)⁻¹ * ∑ x : X l, (-2) * (u x a * (-Real.sin (2 * Real.pi * ((x k).val : ℝ) / R l))) by
        rw [← Finset.mul_sum]; ring]
  congr 1; exact Finset.sum_congr rfl fun x _ => by ring

lemma fHat_eAxis_eq_cVec_sVec (l : ℕ) (u : Field l) (k : Fin 3) (a : Fin 3) :
    2 * fHat l u (eAxis l k) a = (cVec l u k a : ℂ) - (sVec l u k a : ℂ) * Complex.I := by
  apply Complex.ext <;> simp [cVec_eq_re_fHat, sVec_eq_im_fHat]

lemma fHatNormSq_eAxis (l : ℕ) (u : Field l) (k : Fin 3) :
    fHatNormSq l u (eAxis l k) = (1 / 4 : ℝ) * (vnormSq (cVec l u k) + vnormSq (sVec l u k)) := by
  unfold fHatNormSq vnormSq vdot
  rw [← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, cVec_eq_re_fHat, sVec_eq_im_fHat]; ring

lemma fHatNormSq_neg (l : ℕ) (u : Field l) (k : X l) : fHatNormSq l u (-k) = fHatNormSq l u k :=
  Finset.sum_congr rfl fun a _ => by rw [fHat_neg, norm_star]

lemma vnorm_smul (c : ℝ) (u : Vec3) : vnorm (fun a => c * u a) = |c| * vnorm u := by
  unfold vnorm vnormSq vdot
  rw [show (∑ a : Fin 3, (c * u a) * (c * u a)) = c ^ 2 * ∑ a : Fin 3, u a * u a by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring,
    Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

lemma vnorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → Vec3) :
    vnorm (fun a => ∑ i ∈ s, f i a) ≤ ∑ i ∈ s, vnorm (f i) := by
  induction s using Finset.cons_induction with
  | empty => simp [vnorm_zero_vec]
  | cons x s hx ih =>
    simp only [Finset.sum_cons]
    exact (vnorm_add_le (f x) (fun a => ∑ i ∈ s, f i a)).trans (by linarith)

lemma vnorm_weighted_avg_le {l : ℕ} {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1)
    (w : X l → ℝ) {B : ℝ} (hB : 0 ≤ B) (hw : ∀ x : X l, |w x| ≤ B) :
    vnorm (fun a => (V l : ℝ)⁻¹ * ∑ x : X l, w x * u x a) ≤ B := by
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  rw [vnorm_smul, abs_of_pos (inv_pos.mpr hVpos)]
  have hsum : vnorm (fun a => ∑ x : X l, w x * u x a) ≤ ∑ _x : X l, B :=
    (vnorm_sum_le Finset.univ (fun x a => w x * u x a)).trans (Finset.sum_le_sum fun x _ => by
      rw [vnorm_smul]
      exact (mul_le_mul (hw x) (hu x) (vnorm_nonneg _) hB).trans_eq (mul_one B))
  calc (V l : ℝ)⁻¹ * vnorm (fun a => ∑ x : X l, w x * u x a)
      ≤ (V l : ℝ)⁻¹ * ∑ _x : X l, B := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hVpos.le)
    _ = B := by rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul, ← mul_assoc, inv_mul_cancel₀ hVpos.ne', one_mul]

lemma vnorm_mZero_le {l : ℕ} {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) :
    vnorm (mZero l u) ≤ 1 := by
  have heq : mZero l u = fun a => (V l : ℝ)⁻¹ * ∑ x : X l, (1 : ℝ) * u x a := by
    funext a; unfold mZero; simp
  rw [heq]; exact vnorm_weighted_avg_le hu (fun _ => 1) zero_le_one (fun _ => by norm_num)

lemma vnorm_cVec_le {l : ℕ} {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) (k : Fin 3) :
    vnorm (cVec l u k) ≤ 2 :=
  vnorm_weighted_avg_le hu (fun x => 2 * Real.cos (2 * Real.pi * ((x k).val : ℝ) / R l))
    (by norm_num) (fun x => by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [Real.abs_cos_le_one (2 * Real.pi * ((x k).val : ℝ) / R l)])

lemma vnorm_sVec_le {l : ℕ} {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) (k : Fin 3) :
    vnorm (sVec l u k) ≤ 2 :=
  vnorm_weighted_avg_le hu (fun x => 2 * Real.sin (2 * Real.pi * ((x k).val : ℝ) / R l))
    (by norm_num) (fun x => by rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]; linarith [Real.abs_sin_le_one (2 * Real.pi * ((x k).val : ℝ) / R l)])

lemma vnormSq_vcross (u v : Vec3) :
    vnormSq (vcross u v) + vdot u v ^ 2 = vnormSq u * vnormSq v := by
  unfold vnormSq vdot vcross
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private lemma vnormSq_vcross_le (u v : Vec3) : vnormSq (vcross u v) ≤ vnormSq u * vnormSq v := by
  linarith [vnormSq_vcross u v, sq_nonneg (vdot u v)]

lemma abs_mul_coord_le_vnormSq (u : Vec3) (a c : Fin 3) : |u a * u c| ≤ vnormSq u := by
  rw [abs_mul, ← vnorm_sq, sq]
  exact mul_le_mul (abs_coord_le_vnorm u a) (abs_coord_le_vnorm u c) (abs_nonneg _) (vnorm_nonneg _)

lemma vnormSq_bVec_le (l : ℕ) (b : ℝ) (u : Field l) (k : Fin 3) :
    vnormSq (bVec l b u k) ≤ b⁻¹ ^ 2 * (vnormSq (cVec l u k) * vnormSq (sVec l u k)) := by
  have heq : vnormSq (bVec l b u k) = b⁻¹ ^ 2 * vnormSq (vcross (cVec l u k) (sVec l u k)) := by
    unfold bVec vnormSq vdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun a _ => by ring
  rw [heq]; exact mul_le_mul_of_nonneg_left (vnormSq_vcross_le _ _) (sq_nonneg _)

theorem KMacro_abs_le {l : ℕ} (b : ℝ) {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) (a c : Fin 3) :
    |KMacro l b u a c| ≤ 3 * (4 + 4 + 16 * b⁻¹ ^ 2) := by
  unfold KMacro
  calc |∑ k : Fin 3, (cVec l u k a * cVec l u k c + sVec l u k a * sVec l u k c + bVec l b u k a * bVec l b u k c)|
      ≤ ∑ k : Fin 3, |cVec l u k a * cVec l u k c + sVec l u k a * sVec l u k c + bVec l b u k a * bVec l b u k c| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _k : Fin 3, (4 + 4 + 16 * b⁻¹ ^ 2) := Finset.sum_le_sum fun k _ => by
        have hc4 : vnormSq (cVec l u k) ≤ 4 := by rw [← vnorm_sq]; nlinarith [vnorm_cVec_le hu k, vnorm_nonneg (cVec l u k)]
        have hs4 : vnormSq (sVec l u k) ≤ 4 := by rw [← vnorm_sq]; nlinarith [vnorm_sVec_le hu k, vnorm_nonneg (sVec l u k)]
        have hb16 : vnormSq (bVec l b u k) ≤ 16 * b⁻¹ ^ 2 := by
          have h2 : vnormSq (cVec l u k) * vnormSq (sVec l u k) ≤ 16 := by
            linarith [mul_le_mul hc4 hs4 (vnormSq_nonneg _) (by norm_num)]
          linarith [vnormSq_bVec_le l b u k, mul_le_mul_of_nonneg_left h2 (sq_nonneg b⁻¹)]
        linarith [abs_mul_coord_le_vnormSq (cVec l u k) a c, abs_mul_coord_le_vnormSq (sVec l u k) a c,
          abs_mul_coord_le_vnormSq (bVec l b u k) a c,
          abs_add_le (cVec l u k a * cVec l u k c + sVec l u k a * sVec l u k c) (bVec l b u k a * bVec l b u k c),
          abs_add_le (cVec l u k a * cVec l u k c) (sVec l u k a * sVec l u k c)]
    _ = 3 * (4 + 4 + 16 * b⁻¹ ^ 2) := by
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num

lemma zmod_nat_ne_zero {l n : ℕ} (hn1 : 0 < n) (hn2 : n < l + 3) : (n : ZMod (l + 3)) ≠ 0 := by
  intro h; have hv := congr_arg ZMod.val h; rw [ZMod.val_natCast_of_lt hn2, ZMod.val_zero] at hv; omega

lemma symDist_eq_one_iff (l : ℕ) (z : ZMod (l + 3)) : symDist l z = 1 ↔ z = 1 ∨ z = -1 := by
  unfold symDist
  have hlt : z.val < l + 3 := ZMod.val_lt z
  have hv1 : (1 : ZMod (l + 3)).val = 1 := by
    rw [show (1 : ZMod (l + 3)) = ((1 : ℕ) : ZMod (l + 3)) by simp, ZMod.val_natCast_of_lt (by omega)]
  constructor
  · intro h
    by_cases hle : z.val ≤ l + 3 - z.val
    · rw [min_eq_left hle] at h; left; rw [← ZMod.natCast_zmod_val z, h, Nat.cast_one]
    · rw [min_eq_right (by omega)] at h; right
      have hcast : ((z.val + 1 : ℕ) : ZMod (l + 3)) = 0 := by rw [show z.val + 1 = l + 3 by omega, ZMod.natCast_self]
      push_cast at hcast; rw [ZMod.natCast_zmod_val] at hcast
      calc z = z + 1 - 1 := by abel
        _ = 0 - 1 := by rw [hcast]
        _ = -1 := by abel
  · rintro (rfl | rfl)
    · rw [hv1]; omega
    · have hneg := symDist_neg l (1 : ZMod (l + 3)); unfold symDist at hneg; rw [hneg, hv1]; omega

lemma mem_fundModes_iff (l : ℕ) (k : X l) :
    k ∈ fundModes l ↔ ∃ j : Fin 3, k = eAxis l j ∨ k = -eAxis l j := by
  unfold fundModes; rw [Finset.mem_filter]; simp only [Finset.mem_univ, true_and]
  constructor
  · intro h
    have hsum : symDist l (k 0) + symDist l (k 1) + symDist l (k 2) = 1 := by simpa only [Fin.sum_univ_three] using h
    have hmk : ∀ j : Fin 3, symDist l (k j) = 1 → (∀ i ≠ j, k i = 0) → k = eAxis l j ∨ k = -eAxis l j := by
      intro j hj hoth
      rcases (symDist_eq_one_iff l (k j)).mp hj with h1 | h1
      · left; ext i; by_cases hij : i = j
        · subst hij; simp [eAxis, h1]
        · simp [eAxis, hij, hoth i hij]
      · right; ext i; by_cases hij : i = j
        · subst hij; simp [eAxis, h1]
        · simp [eAxis, hij, hoth i hij]
    by_cases h0 : symDist l (k 0) = 1
    · exact ⟨0, hmk 0 h0 fun i hi => (symDist_eq_zero_iff l (k i)).mp (by fin_cases i <;> simp_all <;> omega)⟩
    · by_cases h1 : symDist l (k 1) = 1
      · exact ⟨1, hmk 1 h1 fun i hi => (symDist_eq_zero_iff l (k i)).mp (by fin_cases i <;> simp_all <;> omega)⟩
      · exact ⟨2, hmk 2 (by omega) fun i hi => (symDist_eq_zero_iff l (k i)).mp (by fin_cases i <;> simp_all <;> omega)⟩
  · rintro ⟨j, rfl | rfl⟩
    · rw [Finset.sum_eq_single j]
      · simp only [eAxis, ↓reduceIte]; exact (symDist_eq_one_iff l 1).mpr (Or.inl rfl)
      · intro i _ hij; simp only [eAxis, hij, ↓reduceIte]; exact (symDist_eq_zero_iff l 0).mpr rfl
      · intro h; exact absurd (Finset.mem_univ j) h
    · rw [Finset.sum_eq_single j]
      · simp only [Pi.neg_apply, eAxis, ↓reduceIte]; exact (symDist_eq_one_iff l (-1)).mpr (Or.inr rfl)
      · intro i _ hij; simp only [Pi.neg_apply, eAxis, hij, ↓reduceIte, neg_zero]; exact (symDist_eq_zero_iff l 0).mpr rfl
      · intro h; exact absurd (Finset.mem_univ j) h

lemma zero_notMem_fundModes (l : ℕ) : (0 : X l) ∉ fundModes l := by
  rw [mem_fundModes_iff]
  rintro ⟨j, h | h⟩
  · have := congr_fun h j; simp only [Pi.zero_apply, eAxis, ↓reduceIte] at this
    exact zmod_nat_ne_zero (l := l) (n := 1) (by omega) (by omega) (by simpa using this.symm)
  · have := congr_fun h j; simp only [Pi.zero_apply, Pi.neg_apply, eAxis, ↓reduceIte] at this
    exact zmod_nat_ne_zero (l := l) (n := 1) (by omega) (by omega) (by linear_combination this)

lemma sum_fundModes {l : ℕ} (hl : 1 ≤ l) {β : Type*} [AddCommMonoid β] (f : X l → β) :
    ∑ k ∈ fundModes l, f k = ∑ j : Fin 3, (f (eAxis l j) + f (-eAxis l j)) := by
  have h1ne0 : (1 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 1) (by omega) (by omega)
  have h2ne0 : (2 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 2) (by omega) (by omega)
  have h1neneg1 : (1 : ZMod (l + 3)) ≠ -1 := fun h => h2ne0 (by linear_combination h)
  have hbij : ∑ k ∈ fundModes l, f k = ∑ p : Fin 3 × Bool, f (if p.2 then eAxis l p.1 else -eAxis l p.1) := by
    refine (Finset.sum_bij (fun (p : Fin 3 × Bool) _ => if p.2 then eAxis l p.1 else -eAxis l p.1)
      ?_ ?_ ?_ (fun _ _ => rfl)).symm
    · intro p _; rw [mem_fundModes_iff]; cases p.2 <;> [exact ⟨p.1, Or.inr rfl⟩; exact ⟨p.1, Or.inl rfl⟩]
    · intro ⟨j₁, b₁⟩ _ ⟨j₂, b₂⟩ _ heq
      have hj : j₁ = j₂ := by
        by_contra hne; have hv := congr_fun heq j₁
        cases b₁ <;> cases b₂ <;> simp [eAxis, hne] at hv <;> exact h1ne0 hv
      subst hj
      have hb : b₁ = b₂ := by
        have hv := congr_fun heq j₁
        cases b₁ <;> cases b₂ <;> simp [eAxis] at hv ⊢
        · exact h1neneg1 hv.symm
        · exact h1neneg1 hv
      subst hb; rfl
    · intro k hk
      rcases (mem_fundModes_iff l k).mp hk with ⟨j, rfl | rfl⟩
      · exact ⟨(j, true), Finset.mem_univ _, rfl⟩
      · exact ⟨(j, false), Finset.mem_univ _, rfl⟩
  rw [hbij, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl fun j _ => by simp [Fintype.sum_bool]

theorem parseval_split {l : ℕ} (hl : 1 ≤ l) (u : Field l) :
    vnormSq (mZero l u) + (1 / 2 : ℝ) * ∑ k : Fin 3, (vnormSq (cVec l u k) + vnormSq (sVec l u k)) +
      higherModeMass l u = (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (u x) := by
  rw [parseval_field]
  have hfund : ∑ k ∈ fundModes l, fHatNormSq l u k =
      (1 / 2 : ℝ) * ∑ k : Fin 3, (vnormSq (cVec l u k) + vnormSq (sVec l u k)) := by
    rw [sum_fundModes hl, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => by rw [fHatNormSq_neg, fHatNormSq_eAxis]; ring
  have h0 : fHatNormSq l u 0 = vnormSq (mZero l u) := fHat_zero l u
  have hdisj : Disjoint (insert 0 (fundModes l))
      (Finset.univ.filter (fun k : X l => k ≠ 0 ∧ k ∉ fundModes l)) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    rw [Finset.mem_filter] at hk2; rw [Finset.mem_insert] at hk1
    rcases hk1 with rfl | hkf
    · exact hk2.2.1 rfl
    · exact hk2.2.2 hkf
  have hunion : insert 0 (fundModes l) ∪
      Finset.univ.filter (fun k : X l => k ≠ 0 ∧ k ∉ fundModes l) = Finset.univ := by
    ext k; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    by_cases h0k : k = 0
    · exact Or.inl (Or.inl h0k)
    · by_cases hfk : k ∈ fundModes l
      · exact Or.inl (Or.inr hfk)
      · exact Or.inr ⟨h0k, hfk⟩
  have hsplit : ∑ k : X l, fHatNormSq l u k =
      fHatNormSq l u 0 + ∑ k ∈ fundModes l, fHatNormSq l u k + higherModeMass l u := by
    unfold higherModeMass
    conv_lhs => rw [← hunion]
    rw [Finset.sum_union hdisj, Finset.sum_insert (zero_notMem_fundModes l)]
  linarith only [hfund, h0, hsplit]

lemma lapEig_fundModes {l : ℕ} {k : X l} (hk : k ∈ fundModes l) : lapEig l k = 2 * gap l := by
  rcases (mem_fundModes_iff l k).mp hk with ⟨j, rfl | rfl⟩
  · unfold lapEig; rw [Finset.sum_eq_single j]
    · simp only [eAxis, ↓reduceIte]
      have hv : (1 : ZMod (l + 3)).val = 1 := by
        rw [show (1 : ZMod (l + 3)) = ((1 : ℕ) : ZMod (l + 3)) by simp, ZMod.val_natCast_of_lt (by omega)]
      rw [hv, Nat.cast_one, mul_one]; unfold gap; rfl
    · intro i _ hij; simp only [eAxis, hij, ↓reduceIte, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  · unfold lapEig; rw [Finset.sum_eq_single j]
    · simp only [Pi.neg_apply, eAxis, ↓reduceIte]
      have hcos : Real.cos (2 * Real.pi * ((-1 : ZMod (l + 3)).val : ℝ) / R l) =
          Real.cos (2 * Real.pi * (symDist l (-1) : ℝ) / R l) := by
        simpa only [Nat.cast_one, mul_one] using cos_zmod_eq_symDist l (-1) 1
      rw [hcos, (symDist_eq_one_iff l (-1)).mpr (Or.inr rfl), Nat.cast_one, mul_one]; unfold gap; rfl
    · intro i _ hij; simp only [Pi.neg_apply, eAxis, hij, ↓reduceIte, neg_zero, ZMod.val_zero, Nat.cast_zero, mul_zero, zero_div, Real.cos_zero, sub_self, mul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h

theorem energy_excess_controls_higherModeMass {l K : ℕ} (hl : 9 ≤ l) (hK1 : 1 ≤ K) (hK4 : 4 * K ≤ l + 3)
    {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) :
    higherModeMass l u ≤
      2 * ((2 * gap l)⁻¹ * (∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l u k) -
        ((V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (u x) - vnormSq (mZero l u))) +
      (72 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e)) := by
  have hgap_pos : 0 < gap l := by rw [gap_eq_gap]; exact FerroSpinGap.gap_pos l
  have h00 : modeInfNorm l 0 = 0 := by unfold modeInfNorm; simp [(symDist_eq_zero_iff l 0).mpr rfl]
  have hpos_of_ne0 : ∀ k : X l, k ≠ 0 → 0 < modeInfNorm l k := fun k hne => by
    by_contra h0; apply hne; ext i
    exact (symDist_eq_zero_iff l (k i)).mp (by have := symDist_le_modeInfNorm l k i; omega)
  let highM : Finset (X l) := Finset.univ.filter (fun k : X l => K < modeInfNorm l k)
  let midM : Finset (X l) := lowModes l K \ fundModes l
  have hfund_sub : fundModes l ⊆ lowModes l K := by
    intro k hk; rw [mem_lowModes_iff]
    have hinf1 : modeInfNorm l k = 1 := by
      rcases (mem_fundModes_iff l k).mp hk with ⟨j, rfl | rfl⟩
      · unfold modeInfNorm; fin_cases j <;> simp [eAxis, (symDist_eq_one_iff l 1).mpr (Or.inl rfl), (symDist_eq_zero_iff l 0).mpr rfl]
      · unfold modeInfNorm; fin_cases j <;> simp [eAxis, (symDist_eq_one_iff l (-1)).mpr (Or.inr rfl), (symDist_eq_zero_iff l 0).mpr rfl]
    omega
  have hE_lb : (2 * gap l) * (∑ k ∈ lowModes l K, fHatNormSq l u k) +
      gap l * (∑ k ∈ midM, fHatNormSq l u k) ≤
      ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l u k := by
    rw [← Finset.sum_sdiff hfund_sub, ← Finset.sum_sdiff hfund_sub]
    have h1 : ∑ k ∈ fundModes l, lapEig l k * fHatNormSq l u k =
        (2 * gap l) * ∑ k ∈ fundModes l, fHatNormSq l u k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun k hk => by rw [lapEig_fundModes hk]
    have h2 : (3 * gap l) * ∑ k ∈ midM, fHatNormSq l u k ≤
        ∑ k ∈ midM, lapEig l k * fHatNormSq l u k := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk => ?_
      have hk_low := (Finset.mem_sdiff.mp hk).1
      have hk_nf := (Finset.mem_sdiff.mp hk).2
      have hk_ne0 : k ≠ 0 := by intro h0; subst h0; have := ((mem_lowModes_iff l K 0).mp hk_low).1; omega
      exact mul_le_mul_of_nonneg_right (lapEig_ge_three_gap hl hk_ne0 hk_nf) (fHatNormSq_nonneg l u k)
    linarith
  have hE_div : (∑ k ∈ lowModes l K, fHatNormSq l u k) + (1 / 2 : ℝ) * (∑ k ∈ midM, fHatNormSq l u k) ≤
      (2 * gap l)⁻¹ * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l u k := by
    have h2gap : 0 < 2 * gap l := by linarith
    have hmul := mul_le_mul_of_nonneg_left hE_lb (inv_nonneg.mpr h2gap.le)
    rw [mul_add, ← mul_assoc, inv_mul_cancel₀ h2gap.ne', one_mul,
      show (2 * gap l)⁻¹ * (gap l * ∑ k ∈ midM, fHatNormSq l u k) =
        (1 / 2 : ℝ) * ((2 * gap l)⁻¹ * (2 * gap l)) * ∑ k ∈ midM, fHatNormSq l u k by ring,
      inv_mul_cancel₀ h2gap.ne', mul_one] at hmul
    exact hmul
  have htot_split : (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (u x) - vnormSq (mZero l u) =
      (∑ k ∈ lowModes l K, fHatNormSq l u k) + ∑ k ∈ highM, fHatNormSq l u k := by
    have h0_eq : vnormSq (mZero l u) = fHatNormSq l u 0 := (fHat_zero l u).symm
    rw [parseval_field, h0_eq]
    have hdisj1 : Disjoint (lowModes l K) highM := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have := ((mem_lowModes_iff l K k).mp hk1).2; have := (Finset.mem_filter.mp hk2).2; omega
    have h0_nm : (0 : X l) ∉ lowModes l K ∪ highM := by
      simp only [Finset.mem_union, mem_lowModes_iff, highM, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    have hunion : insert 0 (lowModes l K ∪ highM) = Finset.univ := by
      ext k; simp only [Finset.mem_insert, Finset.mem_union, mem_lowModes_iff, highM, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      by_cases h0k : k = 0
      · exact Or.inl h0k
      · right; by_cases hle : modeInfNorm l k ≤ K
        · exact Or.inl ⟨hpos_of_ne0 k h0k, hle⟩
        · exact Or.inr (by omega)
    have hsum := congr_arg (fun s : Finset (X l) => ∑ k ∈ s, fHatNormSq l u k) hunion
    rw [Finset.sum_insert h0_nm, Finset.sum_union hdisj1] at hsum; linarith
  have hhigher_split : higherModeMass l u = (∑ k ∈ midM, fHatNormSq l u k) + ∑ k ∈ highM, fHatNormSq l u k := by
    have hdisj : Disjoint midM highM := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      have := ((mem_lowModes_iff l K k).mp (Finset.mem_sdiff.mp hk1).1).2
      have := (Finset.mem_filter.mp hk2).2; omega
    have hunion : midM ∪ highM = Finset.univ.filter (fun k : X l => k ≠ 0 ∧ k ∉ fundModes l) := by
      ext k; simp only [Finset.mem_union, midM, Finset.mem_sdiff, mem_lowModes_iff, highM, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro (⟨⟨hpos, _⟩, hnf⟩ | hgt)
        · exact ⟨fun h0 => by subst h0; omega, hnf⟩
        · exact ⟨fun h0 => by subst h0; omega, fun hf => by have := ((mem_lowModes_iff l K k).mp (hfund_sub hf)).2; omega⟩
      · rintro ⟨hne0, hnf⟩
        by_cases hle : modeInfNorm l k ≤ K
        · exact Or.inl ⟨⟨hpos_of_ne0 k hne0, hle⟩, hnf⟩
        · exact Or.inr (by omega)
    unfold higherModeMass; rw [← hunion, Finset.sum_union hdisj]
  have htail : ∑ k ∈ highM, fHatNormSq l u k ≤ (24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e)) :=
    high_mode_tail_bound hK1 hK4 hu
  have h72 : 3 * ((24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e))) =
      (72 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF u e)) := by ring
  linarith

noncomputable def u1Field (l : ℕ) (u : Field l) : Field l :=
  fun x a => mZero l u a + ∑ k : Fin 3,
    (Real.cos (2 * Real.pi * ((x k).val : ℝ) / R l) * cVec l u k a +
     Real.sin (2 * Real.pi * ((x k).val : ℝ) / R l) * sVec l u k a)

lemma u1Field_ofReal {l : ℕ} (hl : 1 ≤ l) (u : Field l) (x : X l) (a : Fin 3) :
    (u1Field l u x a : ℂ) = ∑ k ∈ insert 0 (fundModes l), fHat l u k a * phase l k x := by
  rw [Finset.sum_insert (zero_notMem_fundModes l), sum_fundModes hl]
  unfold u1Field
  rw [Complex.ofReal_add, Complex.ofReal_sum]
  refine congrArg₂ (· + ·) ?_ ?_
  · unfold mZero fHat
    simp only [phase_zero_left, star_one, mul_one, Complex.ofReal_mul, Complex.ofReal_inv,
      Complex.ofReal_natCast, Complex.ofReal_sum]
  · refine Finset.sum_congr rfl fun k _ => ?_
    have hneg : fHat l u (-eAxis l k) a * phase l (-eAxis l k) x =
        star (fHat l u (eAxis l k) a * phase l (eAxis l k) x) := by
      rw [star_mul_complex, fHat_neg, star_phase]
    rw [hneg]
    have hadd_conj : ∀ z : ℂ, z + star z = ((2 * z.re : ℝ) : ℂ) := fun z => by
      apply Complex.ext
      · rw [Complex.add_re, Complex.star_def, Complex.conj_re, Complex.ofReal_re]; ring
      · rw [Complex.add_im, Complex.star_def, Complex.conj_im, Complex.ofReal_im]; ring
    rw [hadd_conj]
    have hre : 2 * (fHat l u (eAxis l k) a * phase l (eAxis l k) x).re =
        Real.cos (2 * Real.pi * ((x k).val : ℝ) / R l) * cVec l u k a +
        Real.sin (2 * Real.pi * ((x k).val : ℝ) / R l) * sVec l u k a := by
      rw [Complex.mul_re, phase_eAxis, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, Complex.add_im, Complex.mul_im]
      rw [cVec_eq_re_fHat, sVec_eq_im_fHat]; ring
    exact congrArg Complex.ofReal hre.symm

lemma fHat_u1Field {l : ℕ} (hl : 1 ≤ l) (u : Field l) (k : X l) (a : Fin 3) :
    fHat l (u1Field l u) k a = if k ∈ insert 0 (fundModes l) then fHat l u k a else 0 := by
  conv_lhs => unfold fHat
  simp_rw [u1Field_ofReal hl, Finset.sum_mul]; rw [Finset.sum_comm]
  have hinner : ∀ k' ∈ insert 0 (fundModes l),
      ∑ x : X l, fHat l u k' a * phase l k' x * star (phase l k x) =
        if k' = k then fHat l u k a * (V l : ℂ) else 0 := fun k' _ => by
    simp_rw [show ∀ x : X l, fHat l u k' a * phase l k' x * star (phase l k x) =
        fHat l u k' a * (phase l k' x * star (phase l k x)) by intro x; ring]
    rw [← Finset.mul_sum, phase_orth]; split_ifs with hk'
    · subst hk'; rfl
    · ring
  rw [Finset.sum_congr rfl hinner]; simp only [Finset.sum_ite_eq']
  split_ifs with hk
  · rw [show (V l : ℂ)⁻¹ * (fHat l u k a * (V l : ℂ)) = ((V l : ℂ)⁻¹ * (V l : ℂ)) * fHat l u k a by ring,
      inv_mul_cancel₀ (V_complex_ne_zero l), one_mul]
  · ring

lemma u1_L2_error {l : ℕ} (hl : 1 ≤ l) (u : Field l) :
    (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (fun a => u x a - u1Field l u x a) = higherModeMass l u := by
  let d : Field l := fun x a => u x a - u1Field l u x a
  change (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (d x) = higherModeMass l u
  rw [parseval_field]
  have hd_hat : ∀ k a, fHat l d k a = if k ∈ insert 0 (fundModes l) then 0 else fHat l u k a := by
    intro k a
    have hlin : fHat l d k a = fHat l u k a - fHat l (u1Field l u) k a := by
      unfold fHat d
      simp_rw [show ∀ x : X l, ((u x a - u1Field l u x a : ℝ) : ℂ) * star (phase l k x) =
          (u x a : ℂ) * star (phase l k x) - (u1Field l u x a : ℂ) * star (phase l k x) by intro x; push_cast; ring]
      rw [Finset.sum_sub_distrib, mul_sub]
    rw [hlin, fHat_u1Field hl]; split_ifs <;> ring
  have hterm : ∀ k : X l, fHatNormSq l d k = if k ≠ 0 ∧ k ∉ fundModes l then fHatNormSq l u k else 0 := fun k => by
    unfold fHatNormSq; simp_rw [hd_hat]
    by_cases h : k ∈ insert 0 (fundModes l)
    · have hnot : ¬ (k ≠ 0 ∧ k ∉ fundModes l) := by
        rw [Finset.mem_insert] at h; rintro ⟨h1, h2⟩; rcases h with rfl | hf <;> [exact h1 rfl; exact h2 hf]
      simp [h, hnot]
    · have hcond : k ≠ 0 ∧ k ∉ fundModes l := by
        rw [Finset.mem_insert] at h; exact ⟨fun h0 => h (Or.inl h0), fun hf => h (Or.inr hf)⟩
      simp [h, hcond]
  simp_rw [hterm]; unfold higherModeMass; rw [Finset.sum_filter]

lemma sq_avg_le_avg_sq (l : ℕ) (f : X l → ℝ) :
    ((V l : ℝ)⁻¹ * ∑ x : X l, f x) ^ 2 ≤ (V l : ℝ)⁻¹ * ∑ x : X l, f x ^ 2 := by
  have hVne : (V l : ℝ) ≠ 0 := (V_real_pos l).ne'
  set S : ℝ := ∑ x : X l, f x
  have hnn : 0 ≤ ∑ x : X l, ∑ y : X l, (f x - f y) ^ 2 :=
    Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => sq_nonneg _
  have hexp : ∑ x : X l, ∑ y : X l, (f x - f y) ^ 2 =
      2 * (V l : ℝ) * (∑ x : X l, f x ^ 2) - 2 * S ^ 2 := by
    simp_rw [show ∀ x y : X l, (f x - f y) ^ 2 = f x ^ 2 - 2 * (f x * f y) + f y ^ 2 by intro _ _; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ha : ∑ x : X l, ∑ _y : X l, f x ^ 2 = (V l : ℝ) * ∑ x : X l, f x ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
    have hb : ∑ _x : X l, ∑ y : X l, f y ^ 2 = (V l : ℝ) * ∑ y : X l, f y ^ 2 := by
      rw [Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul]
    have hc : ∑ x : X l, ∑ y : X l, 2 * (f x * f y) = 2 * S ^ 2 := by
      have hc1 : ∀ x : X l, ∑ y : X l, 2 * (f x * f y) = 2 * f x * S := fun x => by
        dsimp only [S]; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun y _ => by ring
      simp_rw [hc1, ← Finset.sum_mul, ← Finset.mul_sum]; ring
    rw [ha, hb, hc]; ring
  have hmul := mul_le_mul_of_nonneg_left (show S ^ 2 ≤ (V l : ℝ) * ∑ x : X l, f x ^ 2 by linarith) (sq_nonneg (V l : ℝ)⁻¹)
  rw [show (V l : ℝ)⁻¹ ^ 2 * S ^ 2 = ((V l : ℝ)⁻¹ * S) ^ 2 by ring,
    show (V l : ℝ)⁻¹ ^ 2 * ((V l : ℝ) * ∑ x : X l, f x ^ 2) =
      ((V l : ℝ)⁻¹ * (V l : ℝ)) * ((V l : ℝ)⁻¹ * ∑ x : X l, f x ^ 2) by ring,
    inv_mul_cancel₀ hVne, one_mul] at hmul
  exact hmul

lemma u1_normSq_L1_bound {l : ℕ} (hl : 1 ≤ l) {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1)
    {η1 η3 : ℝ} (hη3 : 0 ≤ η3)
    (h1 : (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (u x)) ≤ η1)
    (h3 : higherModeMass l u ≤ η3) :
    (V l : ℝ)⁻¹ * ∑ x : X l, |vnormSq (u1Field l u x) - 1| ≤ η1 + 2 * Real.sqrt η3 + η3 := by
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hpt : ∀ x : X l, |vnormSq (u1Field l u x) - 1| ≤
      (1 - vnormSq (u x)) + 2 * vnorm (fun a => u x a - u1Field l u x a) +
      vnormSq (fun a => u x a - u1Field l u x a) := by
    intro x
    set a := vnorm (u1Field l u x)
    set b := vnorm (u x)
    set d := vnorm (fun c => u x c - u1Field l u x c)
    have ha_nn : 0 ≤ a := vnorm_nonneg _
    have hb_nn : 0 ≤ b := vnorm_nonneg _
    have hb_le1 : b ≤ 1 := hu x
    have hd_nn : 0 ≤ d := vnorm_nonneg _
    have hdiff_le : |a - b| ≤ d := by
      have hle1 : a - b ≤ d := by
        have htri : a ≤ b + vnorm (fun c => u1Field l u x c - u x c) := by
          have heq : u1Field l u x = fun c => u x c + (u1Field l u x c - u x c) := by funext c; ring
          calc a = vnorm (fun c => u x c + (u1Field l u x c - u x c)) := by rw [← heq]
            _ ≤ b + vnorm (fun c => u1Field l u x c - u x c) := vnorm_add_le _ _
        have hneg : vnorm (fun c => u1Field l u x c - u x c) = d := by
          rw [show (fun c => u1Field l u x c - u x c) = fun c => -(u x c - u1Field l u x c) by funext c; ring, vnorm_neg]
        linarith
      have hle2 : b - a ≤ d := by
        have heq : u x = fun c => u1Field l u x c + (u x c - u1Field l u x c) := by funext c; ring
        have htri : b ≤ a + d := by
          calc b = vnorm (fun c => u1Field l u x c + (u x c - u1Field l u x c)) := by rw [← heq]
            _ ≤ a + d := vnorm_add_le _ _
        linarith
      exact abs_le.mpr ⟨by linarith, hle1⟩
    have hsq_diff : |vnormSq (u1Field l u x) - vnormSq (u x)| ≤ 2 * d + d ^ 2 := by
      rw [← vnorm_sq, ← vnorm_sq, show a ^ 2 - b ^ 2 = (a - b) * (a + b) by ring,
        abs_mul, abs_of_nonneg (by linarith : 0 ≤ a + b)]
      have ha_le : a ≤ 1 + d := by linarith [(abs_le.mp hdiff_le).2]
      calc |a - b| * (a + b) ≤ d * (2 + d) := mul_le_mul hdiff_le (by linarith) (by linarith) hd_nn
        _ = 2 * d + d ^ 2 := by ring
    have h1mb : 0 ≤ 1 - vnormSq (u x) := by rw [← vnorm_sq]; nlinarith
    have htri := abs_sub_le (vnormSq (u1Field l u x)) (vnormSq (u x)) 1
    rw [abs_sub_comm (vnormSq (u x)) 1, abs_of_nonneg h1mb] at htri
    rw [← vnorm_sq (fun c => u x c - u1Field l u x c)]; linarith
  have hL2 : (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (fun a => u x a - u1Field l u x a) ≤ η3 := by
    rw [u1_L2_error hl]; exact h3
  have hL1 : (V l : ℝ)⁻¹ * ∑ x : X l, vnorm (fun a => u x a - u1Field l u x a) ≤ Real.sqrt η3 := by
    have hcs := sq_avg_le_avg_sq l (fun x => vnorm (fun a => u x a - u1Field l u x a))
    simp_rw [vnorm_sq] at hcs
    have hsq : ((V l : ℝ)⁻¹ * ∑ x : X l, vnorm (fun a => u x a - u1Field l u x a)) ^ 2 ≤ Real.sqrt η3 ^ 2 := by
      rw [Real.sq_sqrt hη3]; exact hcs.trans hL2
    have hnn1 : 0 ≤ (V l : ℝ)⁻¹ * ∑ x : X l, vnorm (fun a => u x a - u1Field l u x a) :=
      mul_nonneg (inv_nonneg.mpr hVpos.le) (Finset.sum_nonneg fun x _ => vnorm_nonneg _)
    nlinarith [Real.sqrt_nonneg η3]
  have hsum_pt : ∑ x : X l, |vnormSq (u1Field l u x) - 1| ≤
      ∑ x : X l, ((1 - vnormSq (u x)) + 2 * vnorm (fun a => u x a - u1Field l u x a) +
        vnormSq (fun a => u x a - u1Field l u x a)) :=
    Finset.sum_le_sum fun x _ => hpt x
  have hsum := mul_le_mul_of_nonneg_left hsum_pt (inv_nonneg.mpr hVpos.le)
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, mul_add] at hsum
  have hmul2 : (V l : ℝ)⁻¹ * (2 * ∑ x : X l, vnorm (fun a => u x a - u1Field l u x a)) =
      2 * ((V l : ℝ)⁻¹ * ∑ x : X l, vnorm (fun a => u x a - u1Field l u x a)) := by ring
  linarith only [hsum, h1, hL1, hL2, hmul2]

lemma u1_sq_fourier {l : ℕ} (hl : 1 ≤ l) (u : Field l) {m : X l} (hm : m ≠ 0) :
    (V l : ℂ)⁻¹ * ∑ x : X l, ((vnormSq (u1Field l u x) - 1 : ℝ) : ℂ) * star (phase l m x) =
      ∑ p ∈ insert 0 (fundModes l), ∑ q ∈ insert 0 (fundModes l),
        if p + q = m then (∑ a : Fin 3, fHat l u p a * fHat l u q a) else 0 := by
  let S : Finset (X l) := insert 0 (fundModes l)
  have h1zero : ∑ x : X l, (1 : ℂ) * star (phase l m x) = 0 := by
    simp_rw [one_mul, star_phase]; rw [phase_sum]
    have hne : -m ≠ 0 := fun h => hm (neg_eq_zero.mp h)
    simp [hne]
  have hsub : ∑ x : X l, ((vnormSq (u1Field l u x) - 1 : ℝ) : ℂ) * star (phase l m x) =
      ∑ x : X l, ((vnormSq (u1Field l u x) : ℝ) : ℂ) * star (phase l m x) := by
    simp_rw [show ∀ x : X l, ((vnormSq (u1Field l u x) - 1 : ℝ) : ℂ) * star (phase l m x) =
        ((vnormSq (u1Field l u x) : ℝ) : ℂ) * star (phase l m x) - (1 : ℂ) * star (phase l m x) by intro x; push_cast; ring]
    rw [Finset.sum_sub_distrib, h1zero, sub_zero]
  rw [hsub]
  have hexp : ∀ x : X l, ((vnormSq (u1Field l u x) : ℝ) : ℂ) * star (phase l m x) =
      ∑ p ∈ S, ∑ q ∈ S, (∑ a : Fin 3, fHat l u p a * fHat l u q a) *
        (phase l (p + q) x * star (phase l m x)) := by
    intro x; unfold vnormSq vdot; rw [Complex.ofReal_sum, Finset.sum_mul]
    have hcoord : ∀ a : Fin 3, ((u1Field l u x a * u1Field l u x a : ℝ) : ℂ) * star (phase l m x) =
        ∑ p ∈ S, ∑ q ∈ S, (fHat l u p a * fHat l u q a) * (phase l (p + q) x * star (phase l m x)) := fun a => by
      rw [Complex.ofReal_mul, u1Field_ofReal hl, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_; rw [Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun q _ => by rw [phase_add_left]; ring
    simp_rw [hcoord]
    calc ∑ a : Fin 3, ∑ p ∈ S, ∑ q ∈ S, (fHat l u p a * fHat l u q a) * (phase l (p + q) x * star (phase l m x))
        = ∑ p ∈ S, ∑ a : Fin 3, ∑ q ∈ S, (fHat l u p a * fHat l u q a) * (phase l (p + q) x * star (phase l m x)) := Finset.sum_comm
      _ = ∑ p ∈ S, ∑ q ∈ S, ∑ a : Fin 3, (fHat l u p a * fHat l u q a) * (phase l (p + q) x * star (phase l m x)) :=
          Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => (Finset.sum_mul _ _ _).symm
  simp_rw [hexp]
  have hswap : ∑ x : X l, ∑ p ∈ S, ∑ q ∈ S, (∑ a : Fin 3, fHat l u p a * fHat l u q a) * (phase l (p + q) x * star (phase l m x)) =
      ∑ p ∈ S, ∑ q ∈ S, ∑ x : X l, (∑ a : Fin 3, fHat l u p a * fHat l u q a) * (phase l (p + q) x * star (phase l m x)) := by
    calc _ = ∑ p ∈ S, ∑ x : X l, ∑ q ∈ S, (∑ a : Fin 3, fHat l u p a * fHat l u q a) * (phase l (p + q) x * star (phase l m x)) := Finset.sum_comm
      _ = _ := Finset.sum_congr rfl fun p _ => Finset.sum_comm
  rw [hswap, Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ => ?_
  rw [← Finset.mul_sum, phase_orth]
  split_ifs with hpq
  · rw [show (V l : ℂ)⁻¹ * ((∑ a : Fin 3, fHat l u p a * fHat l u q a) * (V l : ℂ)) =
        ((V l : ℂ)⁻¹ * (V l : ℂ)) * (∑ a : Fin 3, fHat l u p a * fHat l u q a) by ring,
      inv_mul_cancel₀ (V_complex_ne_zero l), one_mul]
  · ring

lemma norm_u1_sq_fourier_le {l : ℕ} (hl : 1 ≤ l) (u : Field l) {m : X l} (hm : m ≠ 0) :
    ‖∑ p ∈ insert 0 (fundModes l), ∑ q ∈ insert 0 (fundModes l),
        if p + q = m then (∑ a : Fin 3, fHat l u p a * fHat l u q a) else 0‖ ≤
      (V l : ℝ)⁻¹ * ∑ x : X l, |vnormSq (u1Field l u x) - 1| := by
  rw [← u1_sq_fourier hl u hm, norm_mul, norm_inv, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (V_real_pos l).le)
  calc ‖∑ x : X l, ((vnormSq (u1Field l u x) - 1 : ℝ) : ℂ) * star (phase l m x)‖
      ≤ ∑ x : X l, ‖((vnormSq (u1Field l u x) - 1 : ℝ) : ℂ) * star (phase l m x)‖ := norm_sum_le _ _
    _ = ∑ x : X l, |vnormSq (u1Field l u x) - 1| := Finset.sum_congr rfl fun x _ => by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_star, norm_phase, mul_one]

lemma zmod_sum_two {l : ℕ} (hl : 2 ≤ l) {a b : ZMod (l + 3)}
    (ha : a = 0 ∨ a = 1 ∨ a = -1) (hb : b = 0 ∨ b = 1 ∨ b = -1) (h : a + b = 2) :
    a = 1 ∧ b = 1 := by
  have h1 : (1 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 1) (by omega) (by omega)
  have h2 : (2 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 2) (by omega) (by omega)
  have h3 : (3 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 3) (by omega) (by omega)
  have h4 : (4 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 4) (by omega) (by omega)
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
  · exact (h2 (by linear_combination -h)).elim
  · exact (h1 (by linear_combination -h)).elim
  · exact (h3 (by linear_combination -h)).elim
  · exact (h1 (by linear_combination -h)).elim
  · exact ⟨rfl, rfl⟩
  · exact (h2 (by linear_combination -h)).elim
  · exact (h3 (by linear_combination -h)).elim
  · exact (h2 (by linear_combination -h)).elim
  · exact (h4 (by linear_combination -h)).elim

lemma mem_S_coord {l : ℕ} {p : X l} (hp : p ∈ insert 0 (fundModes l)) (k : Fin 3) :
    p k = 0 ∨ p k = 1 ∨ p k = -1 := by
  rw [Finset.mem_insert, mem_fundModes_iff] at hp
  rcases hp with rfl | ⟨j, rfl | rfl⟩
  · exact Or.inl rfl
  · by_cases h : k = j
    · subst h; exact Or.inr (Or.inl (by simp [eAxis]))
    · exact Or.inl (by simp [eAxis, h])
  · by_cases h : k = j
    · subst h; exact Or.inr (Or.inr (by simp [eAxis]))
    · exact Or.inl (by simp [eAxis, h])

lemma mem_S_eq_eAxis_of_one {l : ℕ} (hl : 1 ≤ l) {p : X l} (hp : p ∈ insert 0 (fundModes l))
    {k : Fin 3} (hpk : p k = 1) : p = eAxis l k := by
  have h1ne0 : (1 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 1) (by omega) (by omega)
  have h2ne0 : (2 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 2) (by omega) (by omega)
  rw [Finset.mem_insert, mem_fundModes_iff] at hp
  rcases hp with rfl | ⟨j, rfl | rfl⟩
  · simp only [Pi.zero_apply] at hpk; exact (h1ne0 hpk.symm).elim
  · by_cases h : k = j
    · subst h; rfl
    · simp [eAxis, h] at hpk; exact (h1ne0 hpk.symm).elim
  · by_cases h : k = j
    · subst h; simp [eAxis] at hpk; exact (h2ne0 (by linear_combination -hpk)).elim
    · simp [eAxis, h] at hpk; exact (h1ne0 hpk.symm).elim

lemma mem_S_eq_neg_eAxis_of_neg_one {l : ℕ} (hl : 1 ≤ l) {p : X l} (hp : p ∈ insert 0 (fundModes l))
    {k : Fin 3} (hpk : p k = -1) : p = -eAxis l k := by
  have h1ne0 : (1 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 1) (by omega) (by omega)
  have h2ne0 : (2 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 2) (by omega) (by omega)
  rw [Finset.mem_insert, mem_fundModes_iff] at hp
  rcases hp with rfl | ⟨j, rfl | rfl⟩
  · simp only [Pi.zero_apply] at hpk; exact (h1ne0 (by linear_combination hpk)).elim
  · by_cases h : k = j
    · subst h; simp [eAxis] at hpk; exact (h2ne0 (by linear_combination hpk)).elim
    · simp [eAxis, h] at hpk; exact (h1ne0 (by linear_combination hpk)).elim
  · by_cases h : k = j
    · subst h; rfl
    · simp [eAxis, h] at hpk; exact (h1ne0 (by linear_combination hpk)).elim

lemma mem_S_other_zero {l : ℕ} {p : X l} (hp : p ∈ insert 0 (fundModes l))
    {j k : Fin 3} (hjk : j ≠ k) (hpj : p j ≠ 0) : p k = 0 := by
  rw [Finset.mem_insert, mem_fundModes_iff] at hp
  rcases hp with rfl | ⟨r, rfl | rfl⟩
  · exact (hpj rfl).elim
  · have hrj : j = r := by by_contra h; exact hpj (by simp [eAxis, h])
    subst hrj; simp [eAxis, hjk.symm]
  · have hrj : j = r := by by_contra h; exact hpj (by simp [eAxis, h])
    subst hrj; simp [eAxis, hjk.symm]

lemma u1_fourier_pair_sum {l : ℕ} (u : Field l) {p0 q0 : X l}
    (hp0 : p0 ∈ insert 0 (fundModes l)) (hq0 : q0 ∈ insert 0 (fundModes l)) (hne : p0 ≠ q0)
    (hpair : ∀ p ∈ insert 0 (fundModes l), ∀ q ∈ insert 0 (fundModes l),
      p + q = p0 + q0 ↔ (p = p0 ∧ q = q0) ∨ (p = q0 ∧ q = p0)) :
    (∑ p ∈ insert 0 (fundModes l), ∑ q ∈ insert 0 (fundModes l),
        if p + q = p0 + q0 then (∑ a : Fin 3, fHat l u p a * fHat l u q a) else 0) =
      2 * ∑ a : Fin 3, fHat l u p0 a * fHat l u q0 a := by
  let S : Finset (X l) := insert 0 (fundModes l)
  have hinner : ∀ p ∈ S, (∑ q ∈ S, if p + q = p0 + q0 then (∑ a : Fin 3, fHat l u p a * fHat l u q a) else 0) =
      if p = p0 then ∑ a : Fin 3, fHat l u p0 a * fHat l u q0 a
      else if p = q0 then ∑ a : Fin 3, fHat l u q0 a * fHat l u p0 a
      else 0 := by
    intro p hp
    split_ifs with hp1 hp2
    · subst hp1
      rw [Finset.sum_eq_single q0]
      · simp
      · intro q hq hqne; rw [if_neg]; intro h
        rcases (hpair _ hp q hq).mp h with ⟨_, h2⟩ | ⟨h1, _⟩
        · exact hqne h2
        · exact hne h1
      · intro h; exact (h hq0).elim
    · subst hp2
      rw [Finset.sum_eq_single p0]
      · simp [add_comm]
      · intro q hq hqne; rw [if_neg]; intro h
        rcases (hpair _ hp q hq).mp h with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact hne h1.symm
        · exact hqne h2
      · intro h; exact (h hp0).elim
    · refine Finset.sum_eq_zero fun q hq => ?_; rw [if_neg]; intro h
      rcases (hpair p hp q hq).mp h with ⟨h1, _⟩ | ⟨h1, _⟩
      · exact hp1 h1
      · exact hp2 h1
  rw [Finset.sum_congr rfl hinner]
  have hcomm : ∑ a : Fin 3, fHat l u q0 a * fHat l u p0 a = ∑ a : Fin 3, fHat l u p0 a * fHat l u q0 a :=
    Finset.sum_congr rfl fun a _ => mul_comm _ _
  rw [← Finset.add_sum_erase S _ hp0,
    ← Finset.add_sum_erase (S.erase p0) _ (Finset.mem_erase.mpr ⟨hne.symm, hq0⟩)]
  have hrest : ∑ p ∈ (S.erase p0).erase q0,
      (if p = p0 then ∑ a : Fin 3, fHat l u p0 a * fHat l u q0 a
       else if p = q0 then ∑ a : Fin 3, fHat l u q0 a * fHat l u p0 a else 0) = 0 :=
    Finset.sum_eq_zero fun p hp => by
      have h1 : p ≠ q0 := (Finset.mem_erase.mp hp).1
      have h2 : p ≠ p0 := (Finset.mem_erase.mp (Finset.mem_erase.mp hp).2).1
      simp [h1, h2]
  rw [hrest, add_zero]; simp [hne.symm, hcomm]; ring

lemma u1_fourier_self_bounds {l : ℕ} (hl : 2 ≤ l) (u : Field l) (k : Fin 3) :
    let ηg : ℝ := (V l : ℝ)⁻¹ * ∑ x : X l, |vnormSq (u1Field l u x) - 1|
    |vnormSq (cVec l u k) - vnormSq (sVec l u k)| ≤ 4 * ηg ∧
    |vdot (cVec l u k) (sVec l u k)| ≤ 2 * ηg := by
  dsimp only
  set ηg : ℝ := (V l : ℝ)⁻¹ * ∑ x : X l, |vnormSq (u1Field l u x) - 1|
  let S : Finset (X l) := insert 0 (fundModes l)
  have hm_ne : eAxis l k + eAxis l k ≠ 0 := by
    intro h; have hv := congr_fun h k; simp only [Pi.add_apply, Pi.zero_apply, eAxis, ↓reduceIte] at hv
    have h2 : ((2 : ℕ) : ZMod (l + 3)) = 0 := by rw [show ((2 : ℕ) : ZMod (l + 3)) = 1 + 1 by norm_num]; exact hv
    exact zmod_nat_ne_zero (l := l) (n := 2) (by omega) (by omega) h2
  have hbd := norm_u1_sq_fourier_le (by omega) u hm_ne
  have heq : (∑ p ∈ S, ∑ q ∈ S, if p + q = eAxis l k + eAxis l k then
        (∑ a : Fin 3, fHat l u p a * fHat l u q a) else 0) =
      ∑ a : Fin 3, fHat l u (eAxis l k) a * fHat l u (eAxis l k) a := by
    have hk_mem : eAxis l k ∈ S := Finset.mem_insert_of_mem ((mem_fundModes_iff l _).mpr ⟨k, Or.inl rfl⟩)
    rw [Finset.sum_eq_single (eAxis l k)]
    · rw [Finset.sum_eq_single (eAxis l k)]
      · simp
      · intro q hq hqne; rw [if_neg]; intro hsum
        have hc := congr_fun hsum k; simp only [Pi.add_apply, eAxis, ↓reduceIte] at hc
        have h2 : (1 : ZMod (l + 3)) + q k = 2 := by rw [← one_add_one_eq_two]; exact hc
        exact hqne (mem_S_eq_eAxis_of_one (by omega) hq (zmod_sum_two hl (Or.inr (Or.inl rfl)) (mem_S_coord hq k) h2).2)
      · intro h; exact (h hk_mem).elim
    · intro p hp hpne; refine Finset.sum_eq_zero fun q hq => ?_; rw [if_neg]; intro hsum
      have hc := congr_fun hsum k; simp only [Pi.add_apply, eAxis, ↓reduceIte] at hc
      have h2 : p k + q k = 2 := by rw [← one_add_one_eq_two]; exact hc
      exact hpne (mem_S_eq_eAxis_of_one (by omega) hp (zmod_sum_two hl (mem_S_coord hp k) (mem_S_coord hq k) h2).1)
    · intro h; exact (h hk_mem).elim
  rw [heq] at hbd
  have h4eq : 4 * (∑ a : Fin 3, fHat l u (eAxis l k) a * fHat l u (eAxis l k) a) =
      ((vnormSq (cVec l u k) - vnormSq (sVec l u k) : ℝ) : ℂ) -
      ((2 * vdot (cVec l u k) (sVec l u k) : ℝ) : ℂ) * Complex.I := by
    rw [Finset.mul_sum]
    have hterm : ∀ a : Fin 3, 4 * (fHat l u (eAxis l k) a * fHat l u (eAxis l k) a) =
        ((cVec l u k a * cVec l u k a - sVec l u k a * sVec l u k a : ℝ) : ℂ) -
        ((2 * (cVec l u k a * sVec l u k a) : ℝ) : ℂ) * Complex.I := fun a => by
      rw [show 4 * (fHat l u (eAxis l k) a * fHat l u (eAxis l k) a) =
          (2 * fHat l u (eAxis l k) a) * (2 * fHat l u (eAxis l k) a) by ring, fHat_eAxis_eq_cVec_sVec]
      push_cast; linear_combination (sVec l u k a : ℂ) ^ 2 * Complex.I_mul_I
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
    unfold vnormSq vdot; rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hnorm4 : ‖((vnormSq (cVec l u k) - vnormSq (sVec l u k) : ℝ) : ℂ) -
      ((2 * vdot (cVec l u k) (sVec l u k) : ℝ) : ℂ) * Complex.I‖ ≤ 4 * ηg := by
    change ‖∑ a : Fin 3, fHat l u (eAxis l k) a * fHat l u (eAxis l k) a‖ ≤ ηg at hbd
    rw [← h4eq, norm_mul, Complex.norm_ofNat]; linarith only [hbd]
  have hre := Complex.abs_re_le_norm (((vnormSq (cVec l u k) - vnormSq (sVec l u k) : ℝ) : ℂ) -
    ((2 * vdot (cVec l u k) (sVec l u k) : ℝ) : ℂ) * Complex.I)
  have him := Complex.abs_im_le_norm (((vnormSq (cVec l u k) - vnormSq (sVec l u k) : ℝ) : ℂ) -
    ((2 * vdot (cVec l u k) (sVec l u k) : ℝ) : ℂ) * Complex.I)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero] at hre
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, zero_mul, mul_one, zero_sub, add_zero, abs_neg, abs_mul,
    abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)] at him
  exact ⟨by linarith only [hre, hnorm4], by linarith only [him, hnorm4]⟩

lemma u1_fourier_cross_bounds {l : ℕ} (hl : 2 ≤ l) (u : Field l) {j k : Fin 3} (hjk : j ≠ k) :
    let ηg : ℝ := (V l : ℝ)⁻¹ * ∑ x : X l, |vnormSq (u1Field l u x) - 1|
    |vdot (cVec l u j) (cVec l u k)| ≤ 2 * ηg ∧
    |vdot (sVec l u j) (sVec l u k)| ≤ 2 * ηg ∧
    |vdot (cVec l u j) (sVec l u k)| ≤ 2 * ηg ∧
    |vdot (sVec l u j) (cVec l u k)| ≤ 2 * ηg := by
  dsimp only
  set ηg : ℝ := (V l : ℝ)⁻¹ * ∑ x : X l, |vnormSq (u1Field l u x) - 1|
  let S : Finset (X l) := insert 0 (fundModes l)
  have h1ne0 : (1 : ZMod (l + 3)) ≠ 0 := by simpa using zmod_nat_ne_zero (l := l) (n := 1) (by omega) (by omega)
  have hj_mem : eAxis l j ∈ S := Finset.mem_insert_of_mem ((mem_fundModes_iff l _).mpr ⟨j, Or.inl rfl⟩)
  have hk_mem : eAxis l k ∈ S := Finset.mem_insert_of_mem ((mem_fundModes_iff l _).mpr ⟨k, Or.inl rfl⟩)
  have hnk_mem : -eAxis l k ∈ S := Finset.mem_insert_of_mem ((mem_fundModes_iff l _).mpr ⟨k, Or.inr rfl⟩)
  have hej_ne_ek : eAxis l j ≠ eAxis l k := fun h => h1ne0 (by have := congr_fun h j; simpa [eAxis, hjk] using this)
  have hej_ne_nek : eAxis l j ≠ -eAxis l k := fun h => h1ne0 (by have := congr_fun h j; simpa [eAxis, hjk] using this)
  have hm1_ne : eAxis l j + eAxis l k ≠ 0 := fun h => h1ne0 (by have := congr_fun h j; simpa [eAxis, hjk] using this)
  have hm2_ne : eAxis l j + (-eAxis l k) ≠ 0 := fun h => h1ne0 (by have := congr_fun h j; simpa [eAxis, hjk] using this)
  have hpair1 : ∀ p ∈ S, ∀ q ∈ S, p + q = eAxis l j + eAxis l k ↔
      (p = eAxis l j ∧ q = eAxis l k) ∨ (p = eAxis l k ∧ q = eAxis l j) := by
    intro p hp q hq; constructor
    · intro h
      have hcj : p j + q j = 1 := by have := congr_fun h j; simpa [eAxis, hjk] using this
      have hck : p k + q k = 1 := by have := congr_fun h k; simpa [eAxis, hjk.symm] using this
      by_cases hpj : p j = 0
      · have hqeq := mem_S_eq_eAxis_of_one (by omega) hq (by rw [hpj, zero_add] at hcj; exact hcj)
        have hqk : q k = 0 := by rw [hqeq]; simp [eAxis, hjk.symm]
        exact Or.inr ⟨mem_S_eq_eAxis_of_one (by omega) hp (by rw [hqk, add_zero] at hck; exact hck), hqeq⟩
      · have hpk := mem_S_other_zero hp hjk hpj
        have hqeq := mem_S_eq_eAxis_of_one (by omega) hq (by rw [hpk, zero_add] at hck; exact hck)
        have hqj : q j = 0 := by rw [hqeq]; simp [eAxis, hjk]
        exact Or.inl ⟨mem_S_eq_eAxis_of_one (by omega) hp (by rw [hqj, add_zero] at hcj; exact hcj), hqeq⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact add_comm _ _]
  have hpair2 : ∀ p ∈ S, ∀ q ∈ S, p + q = eAxis l j + (-eAxis l k) ↔
      (p = eAxis l j ∧ q = -eAxis l k) ∨ (p = -eAxis l k ∧ q = eAxis l j) := by
    intro p hp q hq; constructor
    · intro h
      have hcj : p j + q j = 1 := by have := congr_fun h j; simpa [eAxis, hjk] using this
      have hck : p k + q k = -1 := by have := congr_fun h k; simpa [eAxis, hjk.symm] using this
      by_cases hpj : p j = 0
      · have hqeq := mem_S_eq_eAxis_of_one (by omega) hq (by rw [hpj, zero_add] at hcj; exact hcj)
        have hqk : q k = 0 := by rw [hqeq]; simp [eAxis, hjk.symm]
        exact Or.inr ⟨mem_S_eq_neg_eAxis_of_neg_one (by omega) hp (by rw [hqk, add_zero] at hck; exact hck), hqeq⟩
      · have hpk := mem_S_other_zero hp hjk hpj
        have hqeq := mem_S_eq_neg_eAxis_of_neg_one (by omega) hq (by rw [hpk, zero_add] at hck; exact hck)
        have hqj : q j = 0 := by rw [hqeq]; simp [eAxis, hjk]
        exact Or.inl ⟨mem_S_eq_eAxis_of_one (by omega) hp (by rw [hqj, add_zero] at hcj; exact hcj), hqeq⟩
    · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> [rfl; exact add_comm _ _]
  have hbd1 : ‖2 * ∑ a : Fin 3, fHat l u (eAxis l j) a * fHat l u (eAxis l k) a‖ ≤ ηg := by
    rw [← u1_fourier_pair_sum u hj_mem hk_mem hej_ne_ek hpair1]; exact norm_u1_sq_fourier_le (by omega) u hm1_ne
  have hbd2 : ‖2 * ∑ a : Fin 3, fHat l u (eAxis l j) a * star (fHat l u (eAxis l k) a)‖ ≤ ηg := by
    have hstar : ∑ a : Fin 3, fHat l u (eAxis l j) a * fHat l u (-eAxis l k) a =
        ∑ a : Fin 3, fHat l u (eAxis l j) a * star (fHat l u (eAxis l k) a) :=
      Finset.sum_congr rfl fun a _ => by rw [fHat_neg]
    rw [← hstar, ← u1_fourier_pair_sum u hj_mem hnk_mem hej_ne_nek hpair2]
    exact norm_u1_sq_fourier_le (by omega) u hm2_ne
  have h4eq1 : 4 * (∑ a : Fin 3, fHat l u (eAxis l j) a * fHat l u (eAxis l k) a) =
      ((vdot (cVec l u j) (cVec l u k) - vdot (sVec l u j) (sVec l u k) : ℝ) : ℂ) -
      ((vdot (cVec l u j) (sVec l u k) + vdot (sVec l u j) (cVec l u k) : ℝ) : ℂ) * Complex.I := by
    rw [Finset.mul_sum]
    have hterm : ∀ a : Fin 3, 4 * (fHat l u (eAxis l j) a * fHat l u (eAxis l k) a) =
        ((cVec l u j a * cVec l u k a - sVec l u j a * sVec l u k a : ℝ) : ℂ) -
        ((cVec l u j a * sVec l u k a + sVec l u j a * cVec l u k a : ℝ) : ℂ) * Complex.I := fun a => by
      rw [show 4 * (fHat l u (eAxis l j) a * fHat l u (eAxis l k) a) =
          (2 * fHat l u (eAxis l j) a) * (2 * fHat l u (eAxis l k) a) by ring,
        fHat_eAxis_eq_cVec_sVec, fHat_eAxis_eq_cVec_sVec]
      push_cast; linear_combination (sVec l u j a : ℂ) * (sVec l u k a : ℂ) * Complex.I_mul_I
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
    unfold vdot; rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have h4eq2 : 4 * (∑ a : Fin 3, fHat l u (eAxis l j) a * star (fHat l u (eAxis l k) a)) =
      ((vdot (cVec l u j) (cVec l u k) + vdot (sVec l u j) (sVec l u k) : ℝ) : ℂ) +
      ((vdot (cVec l u j) (sVec l u k) - vdot (sVec l u j) (cVec l u k) : ℝ) : ℂ) * Complex.I := by
    rw [Finset.mul_sum]
    have hterm : ∀ a : Fin 3, 4 * (fHat l u (eAxis l j) a * star (fHat l u (eAxis l k) a)) =
        ((cVec l u j a * cVec l u k a + sVec l u j a * sVec l u k a : ℝ) : ℂ) +
        ((cVec l u j a * sVec l u k a - sVec l u j a * cVec l u k a : ℝ) : ℂ) * Complex.I := fun a => by
      have h2star : 2 * star (fHat l u (eAxis l k) a) = (cVec l u k a : ℂ) + (sVec l u k a : ℂ) * Complex.I := by
        have h1 := congr_arg star (fHat_eAxis_eq_cVec_sVec l u k a)
        rw [star_mul_complex, show star (2 : ℂ) = 2 by rw [Complex.star_def, map_ofNat]] at h1
        rw [h1, Complex.star_def, map_sub, map_mul, Complex.conj_ofReal, Complex.conj_ofReal, Complex.conj_I]; ring
      rw [show 4 * (fHat l u (eAxis l j) a * star (fHat l u (eAxis l k) a)) =
          (2 * fHat l u (eAxis l j) a) * (2 * star (fHat l u (eAxis l k) a)) by ring,
        fHat_eAxis_eq_cVec_sVec, h2star]
      push_cast; linear_combination -(sVec l u j a : ℂ) * (sVec l u k a : ℂ) * Complex.I_mul_I
    simp_rw [hterm]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Complex.ofReal_sum]
    unfold vdot; rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  have hnorm1 : ‖((vdot (cVec l u j) (cVec l u k) - vdot (sVec l u j) (sVec l u k) : ℝ) : ℂ) -
      ((vdot (cVec l u j) (sVec l u k) + vdot (sVec l u j) (cVec l u k) : ℝ) : ℂ) * Complex.I‖ ≤ 2 * ηg := by
    rw [← h4eq1, show (4 : ℂ) * ∑ a : Fin 3, fHat l u (eAxis l j) a * fHat l u (eAxis l k) a =
        2 * (2 * ∑ a : Fin 3, fHat l u (eAxis l j) a * fHat l u (eAxis l k) a) by ring,
      norm_mul, Complex.norm_ofNat]; linarith only [hbd1]
  have hnorm2 : ‖((vdot (cVec l u j) (cVec l u k) + vdot (sVec l u j) (sVec l u k) : ℝ) : ℂ) +
      ((vdot (cVec l u j) (sVec l u k) - vdot (sVec l u j) (cVec l u k) : ℝ) : ℂ) * Complex.I‖ ≤ 2 * ηg := by
    rw [← h4eq2, show (4 : ℂ) * ∑ a : Fin 3, fHat l u (eAxis l j) a * star (fHat l u (eAxis l k) a) =
        2 * (2 * ∑ a : Fin 3, fHat l u (eAxis l j) a * star (fHat l u (eAxis l k) a)) by ring,
      norm_mul, Complex.norm_ofNat]; linarith only [hbd2]
  have hre1 := Complex.abs_re_le_norm (((vdot (cVec l u j) (cVec l u k) - vdot (sVec l u j) (sVec l u k) : ℝ) : ℂ) -
    ((vdot (cVec l u j) (sVec l u k) + vdot (sVec l u j) (cVec l u k) : ℝ) : ℂ) * Complex.I)
  have him1 := Complex.abs_im_le_norm (((vdot (cVec l u j) (cVec l u k) - vdot (sVec l u j) (sVec l u k) : ℝ) : ℂ) -
    ((vdot (cVec l u j) (sVec l u k) + vdot (sVec l u j) (cVec l u k) : ℝ) : ℂ) * Complex.I)
  have hre2 := Complex.abs_re_le_norm (((vdot (cVec l u j) (cVec l u k) + vdot (sVec l u j) (sVec l u k) : ℝ) : ℂ) +
    ((vdot (cVec l u j) (sVec l u k) - vdot (sVec l u j) (cVec l u k) : ℝ) : ℂ) * Complex.I)
  have him2 := Complex.abs_im_le_norm (((vdot (cVec l u j) (cVec l u k) + vdot (sVec l u j) (sVec l u k) : ℝ) : ℂ) +
    ((vdot (cVec l u j) (sVec l u k) - vdot (sVec l u j) (cVec l u k) : ℝ) : ℂ) * Complex.I)
  simp only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero] at hre1
  simp only [Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, zero_mul, mul_one, zero_sub, add_zero, abs_neg] at him1
  simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
    Complex.ofReal_im, mul_zero, zero_mul, mul_one, sub_zero, add_zero] at hre2
  simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.ofReal_re, mul_zero, zero_mul, mul_one, zero_add, add_zero] at him2
  have hr1 : |vdot (cVec l u j) (cVec l u k) - vdot (sVec l u j) (sVec l u k)| ≤ 2 * ηg := by linarith only [hre1, hnorm1]
  have hi1 : |vdot (cVec l u j) (sVec l u k) + vdot (sVec l u j) (cVec l u k)| ≤ 2 * ηg := by linarith only [him1, hnorm1]
  have hr2 : |vdot (cVec l u j) (cVec l u k) + vdot (sVec l u j) (sVec l u k)| ≤ 2 * ηg := by linarith only [hre2, hnorm2]
  have hi2 : |vdot (cVec l u j) (sVec l u k) - vdot (sVec l u j) (cVec l u k)| ≤ 2 * ηg := by linarith only [him2, hnorm2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [abs_le]; constructor <;> linarith only [(abs_le.mp hr1).1, (abs_le.mp hr1).2, (abs_le.mp hr2).1, (abs_le.mp hr2).2]
  · rw [abs_le]; constructor <;> linarith only [(abs_le.mp hr1).1, (abs_le.mp hr1).2, (abs_le.mp hr2).1, (abs_le.mp hr2).2]
  · rw [abs_le]; constructor <;> linarith only [(abs_le.mp hi1).1, (abs_le.mp hi1).2, (abs_le.mp hi2).1, (abs_le.mp hi2).2]
  · rw [abs_le]; constructor <;> linarith only [(abs_le.mp hi1).1, (abs_le.mp hi1).2, (abs_le.mp hi2).1, (abs_le.mp hi2).2]

lemma gram4_prod_le (v : Fin 4 → Vec3) {γ : ℝ} (hγ : 0 ≤ γ)
    (hnorm : ∀ p : Fin 4, vnorm (v p) ≤ 2)
    (hoff : ∀ p q : Fin 4, p ≠ q → |vdot (v p) (v q)| ≤ γ) :
    vnormSq (v 0) * vnormSq (v 1) * vnormSq (v 2) * vnormSq (v 3) ≤ 368 * γ ^ 2 := by
  let G : Matrix (Fin 4) (Fin 4) ℝ := fun p q => vdot (v p) (v q)
  let A : Matrix (Fin 4) (Fin 4) ℝ := fun p j => match j with
    | 0 => v p 0 | 1 => v p 1 | 2 => v p 2 | 3 => 0
  have hGA : G = A * A.transpose := by
    ext p q
    change vdot (v p) (v q) = ∑ j : Fin 4, A p j * A q j
    unfold vdot
    rw [Fin.sum_univ_three, Fin.sum_univ_four]
    change _ = v p 0 * v q 0 + v p 1 * v q 1 + v p 2 * v q 2 + 0 * 0
    ring
  have hAdet : A.det = 0 := Matrix.det_eq_zero_of_column_eq_zero (3 : Fin 4) (fun _ => rfl)
  have hGdet : G.det = 0 := by rw [hGA, Matrix.det_mul, hAdet, zero_mul]
  rw [Matrix.det_apply] at hGdet
  have hsplit : (∑ σ : Equiv.Perm (Fin 4), Equiv.Perm.sign σ • ∏ p : Fin 4, G (σ p) p) =
      (∏ p : Fin 4, G p p) +
      ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)), Equiv.Perm.sign σ • ∏ p : Fin 4, G (σ p) p := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ (1 : Equiv.Perm (Fin 4)))]; simp
  have hdiag : (∏ p : Fin 4, G p p) = vnormSq (v 0) * vnormSq (v 1) * vnormSq (v 2) * vnormSq (v 3) := by
    simp only [Fin.prod_univ_four, G, vnormSq]
  have hG4 : ∀ p q : Fin 4, |G p q| ≤ 4 := fun p q => by
    have hcs1 := vdot_le_vnorm_mul (v p) (v q)
    have hcs2 := vdot_le_vnorm_mul (fun a => -v p a) (v q)
    rw [vnorm_neg, show vdot (fun a => -v p a) (v q) = -vdot (v p) (v q) by
      unfold vdot; rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun a _ => by ring] at hcs2
    exact (abs_le.mpr ⟨by linarith, hcs1⟩).trans (by linarith [mul_le_mul (hnorm p) (hnorm q) (vnorm_nonneg _) (by norm_num)])
  have hterm_bd : ∀ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)),
      |Equiv.Perm.sign σ • ∏ p : Fin 4, G (σ p) p| ≤ 16 * γ ^ 2 := by
    intro σ hσ
    have hne1 : σ ≠ 1 := (Finset.mem_erase.mp hσ).1
    have hsign_abs : |Equiv.Perm.sign σ • ∏ p : Fin 4, G (σ p) p| = ∏ p : Fin 4, |G (σ p) p| := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h, Finset.abs_prod]
    rw [hsign_abs]
    have hex : ∃ p1 : Fin 4, σ p1 ≠ p1 := by by_contra hall; push Not at hall; exact hne1 (Equiv.ext hall)
    rcases hex with ⟨p1, hp1⟩
    set p2 : Fin 4 := σ p1
    have hp12 : p1 ≠ p2 := hp1.symm
    have hp2 : σ p2 ≠ p2 := fun h => hp1 (σ.injective h)
    let pair : Finset (Fin 4) := {p1, p2}
    have hcomp_card : (Finset.univ \ pair).card = 2 := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        Finset.card_pair hp12]
    rw [← Finset.prod_sdiff (Finset.subset_univ pair)]
    have hP1 : ∏ p ∈ pair, |G (σ p) p| ≤ γ ^ 2 := by
      rw [Finset.prod_pair hp12, sq]; exact mul_le_mul (hoff (σ p1) p1 hp1) (hoff (σ p2) p2 hp2) (abs_nonneg _) hγ
    have hP2 : ∏ p ∈ Finset.univ \ pair, |G (σ p) p| ≤ 16 := by
      rcases Finset.card_eq_two.mp hcomp_card with ⟨q1, q2, hq12, hqeq⟩
      rw [hqeq, Finset.prod_pair hq12]
      linarith [mul_le_mul (hG4 (σ q1) q1) (hG4 (σ q2) q2) (abs_nonneg _) (by norm_num)]
    linarith [mul_le_mul hP2 hP1 (Finset.prod_nonneg fun p _ => abs_nonneg _) (by norm_num)]
  have hcard_erase : (Finset.univ.erase (1 : Equiv.Perm (Fin 4))).card = 23 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    norm_num [Nat.factorial]
  have hsum_le : |∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)),
      Equiv.Perm.sign σ • ∏ p : Fin 4, G (σ p) p| ≤ 368 * γ ^ 2 := by
    calc _ ≤ ∑ σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)),
          |Equiv.Perm.sign σ • ∏ p : Fin 4, G (σ p) p| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _σ ∈ Finset.univ.erase (1 : Equiv.Perm (Fin 4)), (16 * γ ^ 2) := Finset.sum_le_sum hterm_bd
      _ = 368 * γ ^ 2 := by rw [Finset.sum_const, hcard_erase, nsmul_eq_mul]; norm_num; ring
  rw [hsplit, hdiag] at hGdet; linarith [(abs_le.mp hsum_le).1]

lemma min_cVec_normSq_le {l : ℕ} (hl : 2 ≤ l) {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1)
    {j k : Fin 3} (hjk : j ≠ k) :
    let ηg : ℝ := (V l : ℝ)⁻¹ * ∑ x : X l, |vnormSq (u1Field l u x) - 1|
    min (vnormSq (cVec l u j)) (vnormSq (cVec l u k)) ≤ 7 * Real.sqrt ηg + 4 * ηg := by
  dsimp only
  set ηg : ℝ := (V l : ℝ)⁻¹ * ∑ x : X l, |vnormSq (u1Field l u x) - 1|
  have hηg_nn : 0 ≤ ηg := mul_nonneg (inv_nonneg.mpr (V_real_pos l).le) (Finset.sum_nonneg fun x _ => abs_nonneg _)
  have hself_j := u1_fourier_self_bounds hl u j
  have hself_k := u1_fourier_self_bounds hl u k
  have hcross := u1_fourier_cross_bounds hl u hjk
  let v : Fin 4 → Vec3 := ![cVec l u j, sVec l u j, cVec l u k, sVec l u k]
  have hv_norm : ∀ p : Fin 4, vnorm (v p) ≤ 2 := fun p => by
    fin_cases p
    · exact vnorm_cVec_le hu j
    · exact vnorm_sVec_le hu j
    · exact vnorm_cVec_le hu k
    · exact vnorm_sVec_le hu k
  have hv_off : ∀ p q : Fin 4, p ≠ q → |vdot (v p) (v q)| ≤ 2 * ηg := by
    have hdot_comm : ∀ a b : Vec3, vdot a b = vdot b a := fun a b => Finset.sum_congr rfl fun i _ => mul_comm _ _
    intro p q hpq
    fin_cases p <;> fin_cases q <;> try exact (hpq rfl).elim
    · exact hself_j.2
    · exact hcross.1
    · exact hcross.2.2.1
    · rw [hdot_comm]; exact hself_j.2
    · exact hcross.2.2.2
    · exact hcross.2.1
    · rw [hdot_comm]; exact hcross.1
    · rw [hdot_comm]; exact hcross.2.2.2
    · exact hself_k.2
    · rw [hdot_comm]; exact hcross.2.2.1
    · rw [hdot_comm]; exact hcross.2.1
    · rw [hdot_comm]; exact hself_k.2
  have hprod := gram4_prod_le v (by linarith) hv_norm hv_off
  simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hprod
  set m : ℝ := min (vnormSq (cVec l u j)) (vnormSq (cVec l u k))
  by_cases hm : m ≤ 4 * ηg
  · linarith [Real.sqrt_nonneg ηg]
  · push Not at hm
    have hm_pos : 0 < m - 4 * ηg := by linarith
    have hcj : m - 4 * ηg ≤ vnormSq (cVec l u j) := by linarith [min_le_left (vnormSq (cVec l u j)) (vnormSq (cVec l u k))]
    have hck : m - 4 * ηg ≤ vnormSq (cVec l u k) := by linarith [min_le_right (vnormSq (cVec l u j)) (vnormSq (cVec l u k))]
    have hsj : m - 4 * ηg ≤ vnormSq (sVec l u j) := by linarith [min_le_left (vnormSq (cVec l u j)) (vnormSq (cVec l u k)), (abs_le.mp hself_j.1).2]
    have hsk : m - 4 * ηg ≤ vnormSq (sVec l u k) := by linarith [min_le_right (vnormSq (cVec l u j)) (vnormSq (cVec l u k)), (abs_le.mp hself_k.1).2]
    have hpow4 : (m - 4 * ηg) ^ 4 ≤ (7 * Real.sqrt ηg) ^ 4 := by
      have h1 := mul_le_mul hcj hsj hm_pos.le (vnormSq_nonneg _)
      have h2 := mul_le_mul hck hsk hm_pos.le (vnormSq_nonneg _)
      have h3 := mul_le_mul h1 h2 (mul_nonneg hm_pos.le hm_pos.le) (mul_nonneg (vnormSq_nonneg _) (vnormSq_nonneg _))
      have h4 : (7 * Real.sqrt ηg) ^ 4 = 2401 * ηg ^ 2 := by
        rw [mul_pow, show (Real.sqrt ηg) ^ 4 = (Real.sqrt ηg ^ 2) ^ 2 by ring, Real.sq_sqrt hηg_nn]; norm_num
      have h5 : 368 * (2 * ηg) ^ 2 ≤ 2401 * ηg ^ 2 := by
        linarith [sq_nonneg ηg, show 368 * (2 * ηg) ^ 2 = 1472 * ηg ^ 2 by ring]
      linarith [show (m - 4 * ηg) ^ 4 = ((m - 4 * ηg) * (m - 4 * ηg)) * ((m - 4 * ηg) * (m - 4 * ηg)) by ring,
        show vnormSq (cVec l u j) * vnormSq (sVec l u j) * (vnormSq (cVec l u k) * vnormSq (sVec l u k)) =
          vnormSq (cVec l u j) * vnormSq (sVec l u j) * vnormSq (cVec l u k) * vnormSq (sVec l u k) by ring]
    linarith [le_of_pow_le_pow_left₀ (by norm_num : 4 ≠ 0) (by positivity) hpow4]

lemma frame_completeness (e1 e2 : Vec3)
    (h1 : vnormSq e1 = 1) (h2 : vnormSq e2 = 1) (h12 : vdot e1 e2 = 0) (a c : Fin 3) :
    e1 a * e1 c + e2 a * e2 c + vcross e1 e2 a * vcross e1 e2 c = if a = c then 1 else 0 := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ := fun i => match i with
    | 0 => e1 | 1 => e2 | 2 => vcross e1 e2
  have h3 : vnormSq (vcross e1 e2) = 1 := by
    have hlag := vnormSq_vcross e1 e2
    rw [h1, h2, h12] at hlag
    linarith only [hlag]
  have h13 : vdot e1 (vcross e1 e2) = 0 := by
    unfold vdot vcross; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have h23 : vdot e2 (vcross e1 e2) = 0 := by
    unfold vdot vcross; simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring
  have hdot_comm : ∀ u v : Vec3, vdot u v = vdot v u := fun u v => Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hQQ : Q * Q.transpose = 1 := by
    ext i j
    have hij : (Q * Q.transpose) i j = vdot (Q i) (Q j) := rfl
    rw [hij, Matrix.one_apply]
    fin_cases i <;> fin_cases j
    · rw [if_pos rfl]; exact h1
    · rw [if_neg (by decide)]; exact h12
    · rw [if_neg (by decide)]; exact h13
    · rw [if_neg (by decide), hdot_comm]; exact h12
    · rw [if_pos rfl]; exact h2
    · rw [if_neg (by decide)]; exact h23
    · rw [if_neg (by decide), hdot_comm]; exact h13
    · rw [if_neg (by decide), hdot_comm]; exact h23
    · rw [if_pos rfl]; exact h3
  have hdet : Q.det ≠ 0 := by
    intro h0; have h1 := congr_arg Matrix.det hQQ
    rw [Matrix.det_mul, h0, zero_mul, Matrix.det_one] at h1; norm_num at h1
  have hinv : Q.transpose = Q⁻¹ := by
    have hL : Q⁻¹ * Q = 1 := Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hdet)
    calc Q.transpose = 1 * Q.transpose := (one_mul _).symm
      _ = (Q⁻¹ * Q) * Q.transpose := by rw [hL]
      _ = Q⁻¹ * (Q * Q.transpose) := mul_assoc _ _ _
      _ = Q⁻¹ * 1 := by rw [hQQ]
      _ = Q⁻¹ := mul_one _
  have hQtQ : Q.transpose * Q = 1 := by
    rw [hinv, Matrix.nonsing_inv_mul Q (isUnit_iff_ne_zero.mpr hdet)]
  have hac : ∑ i : Fin 3, Q i a * Q i c = if a = c then 1 else 0 := by
    have h := congr_fun (congr_fun hQtQ a) c
    rw [Matrix.one_apply] at h
    exact h
  rw [Fin.sum_univ_three] at hac
  exact hac

lemma dominant_axis_KMacro_error {b b_min τ : ℝ} (hb_min : 0 < b_min) (hb_lo : b_min ≤ b) (hb_hi : b ≤ 1)
    (hτ_nn : 0 ≤ τ) (hτ_small : τ ≤ b_min ^ 2 / 4)
    (u w : Vec3) (hw_le : vnorm w ≤ 2)
    (hu_sq : |vnormSq u - b ^ 2| ≤ τ) (hw_sq : |vnormSq w - b ^ 2| ≤ τ) (huw : |vdot u w| ≤ τ)
    (a c : Fin 3) :
    |u a * u c + w a * w c + (b⁻¹ * vcross u w a) * (b⁻¹ * vcross u w c) -
      (if a = c then b ^ 2 else 0)| ≤ 18 * τ / b_min ^ 2 := by
  have hb_pos : 0 < b := lt_of_lt_of_le hb_min hb_lo
  have hb_sq_lo : b_min ^ 2 ≤ b ^ 2 := by nlinarith only [hb_min, hb_lo]
  have hτ_b : τ ≤ b ^ 2 / 4 := by linarith only [hτ_small, hb_sq_lo]
  have hu_sq_lo : 3 / 4 * b ^ 2 ≤ vnormSq u := by linarith only [(abs_le.mp hu_sq).1, hτ_b]
  have hu_pos : 0 < vnorm u := Real.sqrt_pos.mpr (by nlinarith only [hu_sq_lo, hb_pos])
  have hu_ge_half : b / 2 ≤ vnorm u := by
    have h1 : (b / 2) ^ 2 ≤ vnorm u ^ 2 := by rw [vnorm_sq]; nlinarith only [hu_sq_lo, hb_pos]
    nlinarith only [h1, hu_pos, hb_pos]
  let e1 : Vec3 := fun i => (vnorm u)⁻¹ * u i
  have he1_sq : vnormSq e1 = 1 := by
    unfold e1 vnormSq vdot
    rw [show (∑ i : Fin 3, ((vnorm u)⁻¹ * u i) * ((vnorm u)⁻¹ * u i)) = (vnorm u)⁻¹ ^ 2 * vnormSq u by
      unfold vnormSq vdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
      ← vnorm_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hu_pos.ne')]
  let α : ℝ := vdot w e1
  have hα_eq : α = (vnorm u)⁻¹ * vdot u w := by
    unfold α e1 vdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have hα_abs : |α| ≤ 2 * τ / b := by
    rw [hα_eq, abs_mul, abs_of_pos (inv_pos.mpr hu_pos)]
    have h1 := mul_le_mul (inv_anti₀ (by linarith only [hb_pos]) hu_ge_half) huw (abs_nonneg _) (by positivity)
    rwa [show (b / 2)⁻¹ * τ = 2 * τ / b by rw [inv_div]; ring] at h1
  have hα_sq : α ^ 2 ≤ τ := by
    have h1 : α ^ 2 ≤ (2 * τ / b) ^ 2 := by
      rw [← sq_abs]; nlinarith only [hα_abs, abs_nonneg α, show 0 ≤ 2 * τ / b by positivity]
    have h2 : (2 * τ / b) ^ 2 ≤ τ := by
      rw [div_pow, div_le_iff₀ (pow_pos hb_pos 2)]; nlinarith only [hτ_nn, hτ_b]
    exact h1.trans h2
  let w' : Vec3 := fun i => w i - α * e1 i
  have hw'_orth : vdot e1 w' = 0 := by
    unfold w' vdot
    simp_rw [show ∀ i : Fin 3, e1 i * (w i - α * e1 i) = w i * e1 i - α * (e1 i * e1 i) by intro _; ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]
    change α - α * vnormSq e1 = 0; rw [he1_sq]; ring
  have hw'_sq : vnormSq w' = vnormSq w - α ^ 2 := by
    unfold w' vnormSq vdot
    simp_rw [show ∀ i : Fin 3, (w i - α * e1 i) * (w i - α * e1 i) =
        w i * w i - 2 * α * (w i * e1 i) + α ^ 2 * (e1 i * e1 i) by intro _; ring,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change vnormSq w - 2 * α * α + α ^ 2 * vnormSq e1 = vnormSq w - α ^ 2; rw [he1_sq]; ring
  have hw'_sq_lo : 1 / 2 * b ^ 2 ≤ vnormSq w' := by
    rw [hw'_sq]; linarith only [(abs_le.mp hw_sq).1, hα_sq, hτ_b]
  have hw'_sq_le4 : vnormSq w' ≤ 4 := by
    have hw4 : vnormSq w ≤ 4 := by rw [← vnorm_sq]; nlinarith only [hw_le, vnorm_nonneg w]
    rw [hw'_sq]; linarith only [hw4, sq_nonneg α]
  have hw'_pos : 0 < vnorm w' := Real.sqrt_pos.mpr (by nlinarith only [hw'_sq_lo, hb_pos])
  have hw'_le2 : vnorm w' ≤ 2 := by
    have h1 : vnorm w' ^ 2 ≤ 4 := by rw [vnorm_sq]; exact hw'_sq_le4
    nlinarith only [h1, hw'_pos]
  let e2 : Vec3 := fun i => (vnorm w')⁻¹ * w' i
  have he2_sq : vnormSq e2 = 1 := by
    unfold e2 vnormSq vdot
    rw [show (∑ i : Fin 3, ((vnorm w')⁻¹ * w' i) * ((vnorm w')⁻¹ * w' i)) = (vnorm w')⁻¹ ^ 2 * vnormSq w' by
      unfold vnormSq vdot; rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring,
      ← vnorm_sq, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hw'_pos.ne')]
  have he12 : vdot e1 e2 = 0 := by
    unfold e2 vdot
    simp_rw [show ∀ i : Fin 3, e1 i * ((vnorm w')⁻¹ * w' i) = (vnorm w')⁻¹ * (e1 i * w' i) by intro _; ring,
      ← Finset.mul_sum]
    change (vnorm w')⁻¹ * vdot e1 w' = 0; rw [hw'_orth, mul_zero]
  let e3 : Vec3 := vcross e1 e2
  have he3_sq : vnormSq e3 = 1 := by
    have hlag := vnormSq_vcross e1 e2
    rw [he1_sq, he2_sq, he12] at hlag
    dsimp only [e3]
    linarith only [hlag]
  have hu_rep : ∀ i : Fin 3, u i = vnorm u * e1 i := fun i => by
    dsimp only [e1]; rw [← mul_assoc, mul_inv_cancel₀ hu_pos.ne', one_mul]
  have hw_rep : ∀ i : Fin 3, w i = α * e1 i + vnorm w' * e2 i := fun i => by
    have h1 : vnorm w' * e2 i = w' i := by
      dsimp only [e2]; rw [← mul_assoc, mul_inv_cancel₀ hw'_pos.ne', one_mul]
    rw [h1]; dsimp only [w']; ring
  have hcr_rep : ∀ i : Fin 3, vcross u w i = vnorm u * vnorm w' * e3 i := fun i => by
    fin_cases i
    · change u 1 * w 2 - u 2 * w 1 = vnorm u * vnorm w' * (e1 1 * e2 2 - e1 2 * e2 1)
      rw [hu_rep 1, hu_rep 2, hw_rep 1, hw_rep 2]; ring
    · change u 2 * w 0 - u 0 * w 2 = vnorm u * vnorm w' * (e1 2 * e2 0 - e1 0 * e2 2)
      rw [hu_rep 0, hu_rep 2, hw_rep 0, hw_rep 2]; ring
    · change u 0 * w 1 - u 1 * w 0 = vnorm u * vnorm w' * (e1 0 * e2 1 - e1 1 * e2 0)
      rw [hu_rep 0, hu_rep 1, hw_rep 0, hw_rep 1]; ring
  have hdiff_eq : u a * u c + w a * w c + (b⁻¹ * vcross u w a) * (b⁻¹ * vcross u w c) -
      (if a = c then b ^ 2 else 0) =
      (vnormSq u + α ^ 2 - b ^ 2) * (e1 a * e1 c) + (α * vnorm w') * (e1 a * e2 c + e2 a * e1 c) +
      (vnormSq w' - b ^ 2) * (e2 a * e2 c) + (b⁻¹ ^ 2 * vnormSq u * vnormSq w' - b ^ 2) * (e3 a * e3 c) := by
    have hite : (if a = c then b ^ 2 else 0) = b ^ 2 * (e1 a * e1 c + e2 a * e2 c + e3 a * e3 c) := by
      dsimp only [e3]; rw [frame_completeness e1 e2 he1_sq he2_sq he12 a c]; split_ifs <;> ring
    rw [hite, hu_rep a, hu_rep c, hw_rep a, hw_rep c, hcr_rep a, hcr_rep c]
    have hu2 : vnorm u * vnorm u = vnormSq u := by rw [← sq, vnorm_sq]
    have hw2 : vnorm w' * vnorm w' = vnormSq w' := by rw [← sq, vnorm_sq]
    linear_combination (e1 a * e1 c) * hu2 + (e2 a * e2 c) * hw2 +
      (b⁻¹ ^ 2 * e3 a * e3 c * vnormSq w') * hu2 + (b⁻¹ ^ 2 * e3 a * e3 c * vnorm u * vnorm u) * hw2
  have he1_le1 : |e1 a * e1 c| ≤ 1 := by simpa [he1_sq] using abs_mul_coord_le_vnormSq e1 a c
  have he2_le1 : |e2 a * e2 c| ≤ 1 := by simpa [he2_sq] using abs_mul_coord_le_vnormSq e2 a c
  have he3_le1 : |e3 a * e3 c| ≤ 1 := by simpa [he3_sq] using abs_mul_coord_le_vnormSq e3 a c
  have he12_le2 : |e1 a * e2 c + e2 a * e1 c| ≤ 2 := by
    have hle : ∀ (z : Vec3) (i : Fin 3), vnormSq z = 1 → |z i| ≤ 1 := fun z i hz => by
      have := abs_coord_le_vnorm z i; unfold vnorm at this; rw [hz, Real.sqrt_one] at this; exact this
    have h1 := mul_le_mul (hle e1 a he1_sq) (hle e2 c he2_sq) (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul (hle e2 a he2_sq) (hle e1 c he1_sq) (abs_nonneg _) zero_le_one
    rw [← abs_mul] at h1 h2; linarith only [h1, h2, abs_add_le (e1 a * e2 c) (e2 a * e1 c)]
  have hc1 : |vnormSq u + α ^ 2 - b ^ 2| ≤ 2 * τ := by
    rw [abs_le]; constructor <;> linarith only [(abs_le.mp hu_sq).1, (abs_le.mp hu_sq).2, hα_sq, sq_nonneg α]
  have hc2 : |α * vnorm w'| * 2 ≤ 8 * τ / b := by
    rw [abs_mul, abs_of_pos hw'_pos]
    have hm := mul_le_mul hα_abs hw'_le2 hw'_pos.le (by positivity)
    linarith only [hm, show (2 * τ / b) * 2 * 2 = 8 * τ / b by ring]
  have hc3 : |vnormSq w' - b ^ 2| ≤ 2 * τ := by
    rw [hw'_sq, abs_le]; constructor <;> linarith only [(abs_le.mp hw_sq).1, (abs_le.mp hw_sq).2, hα_sq, sq_nonneg α]
  have hc4 : |b⁻¹ ^ 2 * vnormSq u * vnormSq w' - b ^ 2| ≤ 6 * τ / b ^ 2 := by
    have heq4 : b⁻¹ ^ 2 * vnormSq u * vnormSq w' - b ^ 2 =
        b⁻¹ ^ 2 * ((vnormSq u - b ^ 2) * vnormSq w' + b ^ 2 * (vnormSq w' - b ^ 2)) := by
      rw [show b⁻¹ ^ 2 * ((vnormSq u - b ^ 2) * vnormSq w' + b ^ 2 * (vnormSq w' - b ^ 2)) =
          b⁻¹ ^ 2 * vnormSq u * vnormSq w' - (b⁻¹ ^ 2 * b ^ 2) * b ^ 2 by ring,
        inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hb_pos.ne'), one_mul]
    rw [heq4, abs_mul, abs_of_nonneg (sq_nonneg b⁻¹)]
    have h1 : |(vnormSq u - b ^ 2) * vnormSq w'| ≤ 4 * τ := by
      rw [abs_mul, abs_of_nonneg (vnormSq_nonneg w')]
      have hm := mul_le_mul hu_sq hw'_sq_le4 (vnormSq_nonneg w') hτ_nn
      linarith only [hm]
    have h2 : |b ^ 2 * (vnormSq w' - b ^ 2)| ≤ 2 * τ := by
      rw [abs_mul, abs_of_nonneg (sq_nonneg b)]
      have hm := mul_le_mul (show b ^ 2 ≤ 1 by nlinarith only [hb_pos, hb_hi]) hc3 (abs_nonneg _) zero_le_one
      linarith only [hm]
    have hmul := mul_le_mul_of_nonneg_left
      (show |(vnormSq u - b ^ 2) * vnormSq w' + b ^ 2 * (vnormSq w' - b ^ 2)| ≤ 6 * τ by
        linarith only [h1, h2, abs_add_le ((vnormSq u - b ^ 2) * vnormSq w') (b ^ 2 * (vnormSq w' - b ^ 2))])
      (sq_nonneg b⁻¹)
    rwa [show b⁻¹ ^ 2 * (6 * τ) = 6 * τ / b ^ 2 by rw [inv_pow, div_eq_mul_inv]; ring] at hmul
  rw [hdiff_eq]
  have ht1 : |(vnormSq u + α ^ 2 - b ^ 2) * (e1 a * e1 c)| ≤ 2 * τ := by
    rw [abs_mul]; have hm := mul_le_mul hc1 he1_le1 (abs_nonneg _) (by linarith only [hτ_nn]); linarith only [hm]
  have ht2 : |(α * vnorm w') * (e1 a * e2 c + e2 a * e1 c)| ≤ 8 * τ / b := by
    rw [abs_mul]; have hm := mul_le_mul_of_nonneg_left he12_le2 (abs_nonneg (α * vnorm w')); linarith only [hm, hc2]
  have ht3 : |(vnormSq w' - b ^ 2) * (e2 a * e2 c)| ≤ 2 * τ := by
    rw [abs_mul]; have hm := mul_le_mul hc3 he2_le1 (abs_nonneg _) (by linarith only [hτ_nn]); linarith only [hm]
  have ht4 : |(b⁻¹ ^ 2 * vnormSq u * vnormSq w' - b ^ 2) * (e3 a * e3 c)| ≤ 6 * τ / b ^ 2 := by
    rw [abs_mul]; have hm := mul_le_mul hc4 he3_le1 (abs_nonneg _) (by positivity); linarith only [hm]
  have hbm_le1 : b_min ≤ 1 := le_trans hb_lo hb_hi
  have hbm2_le1 : b_min ^ 2 ≤ 1 := by nlinarith only [hb_min, hbm_le1]
  have h1_le_bm2 : τ ≤ τ / b_min ^ 2 := by rw [le_div_iff₀ (pow_pos hb_min 2)]; nlinarith only [hτ_nn, hbm2_le1]
  have hb_le_bm2 : τ / b ≤ τ / b_min ^ 2 := div_le_div_of_nonneg_left hτ_nn (pow_pos hb_min 2) (by nlinarith only [hb_min, hb_lo, hbm_le1])
  have hb2_le_bm2 : τ / b ^ 2 ≤ τ / b_min ^ 2 := div_le_div_of_nonneg_left hτ_nn (pow_pos hb_min 2) hb_sq_lo
  have htri1 := abs_add_le
    ((vnormSq u + α ^ 2 - b ^ 2) * (e1 a * e1 c) + (α * vnorm w') * (e1 a * e2 c + e2 a * e1 c) +
      (vnormSq w' - b ^ 2) * (e2 a * e2 c)) ((b⁻¹ ^ 2 * vnormSq u * vnormSq w' - b ^ 2) * (e3 a * e3 c))
  have htri2 := abs_add_le
    ((vnormSq u + α ^ 2 - b ^ 2) * (e1 a * e1 c) + (α * vnorm w') * (e1 a * e2 c + e2 a * e1 c))
    ((vnormSq w' - b ^ 2) * (e2 a * e2 c))
  have htri3 := abs_add_le ((vnormSq u + α ^ 2 - b ^ 2) * (e1 a * e1 c)) ((α * vnorm w') * (e1 a * e2 c + e2 a * e1 c))
  linarith only [ht1, ht2, ht3, ht4, h1_le_bm2, hb_le_bm2, hb2_le_bm2, htri1, htri2, htri3,
    show 8 * τ / b = 8 * (τ / b) by ring, show 6 * τ / b ^ 2 = 6 * (τ / b ^ 2) by ring,
    show 18 * τ / b_min ^ 2 = 18 * (τ / b_min ^ 2) by ring]

theorem KMacro_rigidity_eps (b_min : ℝ) (hb_min : 0 < b_min) (ε : ℝ) (hε : 0 < ε) :
    ∃ η0 : ℝ, 0 < η0 ∧
    ∀ (l : ℕ), 2 ≤ l → ∀ (b : ℝ), b_min ≤ b → b ≤ 1 →
    ∀ (u : Field l), (∀ x, vnorm (u x) ≤ 1) →
    (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (u x)) ≤ η0 →
    |vnormSq (mZero l u) - (1 - b ^ 2)| ≤ η0 →
    higherModeMass l u ≤ η0 →
    ∀ a c : Fin 3, |KMacro l b u a c - (if a = c then b ^ 2 else 0)| ≤ ε := by
  let s : ℝ := min (1 / 10) (min (b_min ^ 2 / 1000) (ε * b_min ^ 2 / 1000))
  have hs_pos : 0 < s := lt_min (by norm_num) (lt_min (by positivity) (by positivity))
  have hs_10 : s ≤ 1 / 10 := min_le_left _ _
  have hs_b : s ≤ b_min ^ 2 / 1000 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hs_eps : s ≤ ε * b_min ^ 2 / 1000 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨s ^ 4, pow_pos hs_pos 4, fun l hl b hb_lo hb_hi u hu hη1 hη2 hη3 a c => ?_⟩
  have hsqrt_η0 : Real.sqrt (s ^ 4) = s ^ 2 := by rw [show s ^ 4 = (s ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg s)]
  set ηg : ℝ := (V l : ℝ)⁻¹ * ∑ x : X l, |vnormSq (u1Field l u x) - 1|
  have hηg_le : ηg ≤ (2 * s) ^ 2 := by
    have h1 := u1_normSq_L1_bound (by omega) hu (pow_nonneg hs_pos.le 4) hη1 hη3
    change ηg ≤ s ^ 4 + 2 * Real.sqrt (s ^ 4) + s ^ 4 at h1
    rw [hsqrt_η0] at h1
    have hs4_le : s ^ 4 ≤ s ^ 2 := by
      have hs2_le : s ^ 2 ≤ 1 := by nlinarith only [hs_pos, hs_10]
      nlinarith only [hs2_le, sq_nonneg s]
    linarith only [h1, hs4_le, show (2 * s) ^ 2 = 4 * s ^ 2 by ring]
  have hsqrt_ηg : Real.sqrt ηg ≤ 2 * s :=
    (Real.sqrt_le_sqrt hηg_le).trans_eq (Real.sqrt_sq (by linarith only [hs_pos]))
  have hηg_le_s : ηg ≤ s := by
    have h2s : (2 * s) ^ 2 ≤ s := by nlinarith only [hs_pos, hs_10]
    linarith only [hηg_le, h2s]
  have hs4_le_s : s ^ 4 ≤ s := by
    have h2 : s ^ 2 ≤ s := by nlinarith only [hs_pos, hs_10]
    have h3 : s ^ 3 ≤ s := by nlinarith only [h2, hs_pos, hs_10]
    nlinarith only [h3, hs_pos, hs_10]
  set ρ : ℝ := 18 * s
  have hρ_nn : 0 ≤ ρ := by dsimp only [ρ]; linarith only [hs_pos]
  have hρ_ge : 7 * Real.sqrt ηg + 8 * ηg ≤ ρ := by
    dsimp only [ρ]
    have h8 : 8 * (2 * s) ^ 2 ≤ 4 * s := by nlinarith only [hs_pos, hs_10]
    linarith only [hsqrt_ηg, hηg_le, h8]
  let k0 : Fin 3 :=
    if vnormSq (cVec l u 1) ≤ vnormSq (cVec l u 0) ∧ vnormSq (cVec l u 2) ≤ vnormSq (cVec l u 0) then 0
    else if vnormSq (cVec l u 2) ≤ vnormSq (cVec l u 1) then 1 else 2
  have hk0_max : ∀ k : Fin 3, vnormSq (cVec l u k) ≤ vnormSq (cVec l u k0) := by
    intro k; dsimp only [k0]; split_ifs with h1 h2
    · fin_cases k <;> [exact le_rfl; exact h1.1; exact h1.2]
    · fin_cases k
      · by_contra hlt; push Not at hlt; exact h1 ⟨hlt.le, le_trans h2 hlt.le⟩
      · exact le_rfl
      · exact h2
    · push Not at h2
      fin_cases k
      · by_contra hlt; push Not at hlt; exact h1 ⟨le_trans h2.le hlt.le, hlt.le⟩
      · exact h2.le
      · exact le_rfl
  have hother_bd : ∀ k : Fin 3, k ≠ k0 → vnormSq (cVec l u k) ≤ ρ ∧ vnormSq (sVec l u k) ≤ ρ := by
    intro k hne
    have hmin := min_cVec_normSq_le hl hu hne
    change min (vnormSq (cVec l u k)) (vnormSq (cVec l u k0)) ≤ 7 * Real.sqrt ηg + 4 * ηg at hmin
    rw [min_eq_left (hk0_max k)] at hmin
    have hself := (u1_fourier_self_bounds hl u k).1
    change |vnormSq (cVec l u k) - vnormSq (sVec l u k)| ≤ 4 * ηg at hself
    have hηg_nn : 0 ≤ ηg := mul_nonneg (inv_nonneg.mpr (V_real_pos l).le) (Finset.sum_nonneg fun x _ => abs_nonneg _)
    exact ⟨by linarith only [hmin, hρ_ge, hηg_nn], by linarith only [hmin, hρ_ge, (abs_le.mp hself).1]⟩
  have havg_err : |(V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (u x) - 1| ≤ s ^ 4 := by
    have hVpos : (0 : ℝ) < V l := V_real_pos l
    have h1_avg : (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (u x)) = 1 - (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (u x) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_X, nsmul_eq_mul,
        mul_one, mul_sub, inv_mul_cancel₀ hVpos.ne']
    have hnn : 0 ≤ (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (u x)) :=
      mul_nonneg (inv_nonneg.mpr hVpos.le) (Finset.sum_nonneg fun x _ => by rw [← vnorm_sq]; nlinarith only [hu x, vnorm_nonneg (u x)])
    rw [abs_le]; constructor <;> linarith only [h1_avg, hnn, hη1]
  have hother_sum_le : ∑ k ∈ Finset.univ.erase k0, (vnormSq (cVec l u k) + vnormSq (sVec l u k)) ≤ 4 * ρ := by
    calc _ ≤ ∑ _k ∈ Finset.univ.erase k0, (2 * ρ) := Finset.sum_le_sum fun k hk => by
          have h := hother_bd k (Finset.mem_erase.mp hk).1; linarith only [h.1, h.2]
      _ = 4 * ρ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
  have hother_sum_nn : 0 ≤ ∑ k ∈ Finset.univ.erase k0, (vnormSq (cVec l u k) + vnormSq (sVec l u k)) :=
    Finset.sum_nonneg fun k _ => by linarith only [vnormSq_nonneg (cVec l u k), vnormSq_nonneg (sVec l u k)]
  have hsplit := parseval_split (by omega) u
  rw [← Finset.add_sum_erase Finset.univ (fun k : Fin 3 => vnormSq (cVec l u k) + vnormSq (sVec l u k)) (Finset.mem_univ k0)] at hsplit
  have hhigher_nn : 0 ≤ higherModeMass l u := Finset.sum_nonneg fun k _ => fHatNormSq_nonneg l u k
  have hmid_k0 : |(1 / 2 : ℝ) * (vnormSq (cVec l u k0) + vnormSq (sVec l u k0)) - b ^ 2| ≤ 3 * s ^ 4 + 2 * ρ := by
    rw [abs_le]; constructor <;> linarith only [hsplit, (abs_le.mp havg_err).1, (abs_le.mp havg_err).2,
      (abs_le.mp hη2).1, (abs_le.mp hη2).2, hη3, hhigher_nn, hother_sum_le, hother_sum_nn]
  have hself_k0 := u1_fourier_self_bounds hl u k0
  change |vnormSq (cVec l u k0) - vnormSq (sVec l u k0)| ≤ 4 * ηg ∧ |vdot (cVec l u k0) (sVec l u k0)| ≤ 2 * ηg at hself_k0
  set τ : ℝ := 41 * s
  have hc_k0 : |vnormSq (cVec l u k0) - b ^ 2| ≤ τ := by
    dsimp only [τ, ρ]; rw [abs_le]; constructor <;> linarith only [(abs_le.mp hmid_k0).1, (abs_le.mp hmid_k0).2,
      (abs_le.mp hself_k0.1).1, (abs_le.mp hself_k0.1).2, hs4_le_s, hηg_le_s]
  have hs_k0 : |vnormSq (sVec l u k0) - b ^ 2| ≤ τ := by
    dsimp only [τ, ρ]; rw [abs_le]; constructor <;> linarith only [(abs_le.mp hmid_k0).1, (abs_le.mp hmid_k0).2,
      (abs_le.mp hself_k0.1).1, (abs_le.mp hself_k0.1).2, hs4_le_s, hηg_le_s]
  have hdom := dominant_axis_KMacro_error hb_min hb_lo hb_hi
    (by dsimp only [τ]; linarith only [hs_pos]) (by dsimp only [τ]; linarith only [hs_b, sq_nonneg b_min])
    (cVec l u k0) (sVec l u k0) (vnorm_sVec_le hu k0) hc_k0 hs_k0
    (by dsimp only [τ]; linarith only [hself_k0.2, hηg_le_s, hs_pos]) a c
  have hother_K : |∑ k ∈ Finset.univ.erase k0,
      (cVec l u k a * cVec l u k c + sVec l u k a * sVec l u k c + bVec l b u k a * bVec l b u k c)| ≤ 6 * ρ := by
    have hb_pos : 0 < b := lt_of_lt_of_le hb_min hb_lo
    have hρ_le_b2 : ρ ≤ b ^ 2 := by dsimp only [ρ]; nlinarith only [hs_b, hb_min, hb_lo]
    calc _ ≤ ∑ k ∈ Finset.univ.erase k0,
          |cVec l u k a * cVec l u k c + sVec l u k a * sVec l u k c + bVec l b u k a * bVec l b u k c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.univ.erase k0, (3 * ρ) := Finset.sum_le_sum fun k hk => by
          have hk_bd := hother_bd k (Finset.mem_erase.mp hk).1
          have h1 := (abs_mul_coord_le_vnormSq (cVec l u k) a c).trans hk_bd.1
          have h2 := (abs_mul_coord_le_vnormSq (sVec l u k) a c).trans hk_bd.2
          have h3 : |bVec l b u k a * bVec l b u k c| ≤ ρ := by
            have hb_sq := (vnormSq_bVec_le l b u k).trans
              (mul_le_mul_of_nonneg_left (mul_le_mul hk_bd.1 hk_bd.2 (vnormSq_nonneg _) hρ_nn) (sq_nonneg _))
            have hle_ρ : b⁻¹ ^ 2 * (ρ * ρ) ≤ ρ := by
              rw [inv_pow, show (b ^ 2)⁻¹ * (ρ * ρ) = (ρ * ρ) / b ^ 2 by rw [div_eq_mul_inv]; ring,
                div_le_iff₀ (pow_pos hb_pos 2)]
              exact mul_le_mul_of_nonneg_left hρ_le_b2 hρ_nn
            exact (abs_mul_coord_le_vnormSq (bVec l b u k) a c).trans (hb_sq.trans hle_ρ)
          linarith only [h1, h2, h3,
            abs_add_le (cVec l u k a * cVec l u k c + sVec l u k a * sVec l u k c) (bVec l b u k a * bVec l b u k c),
            abs_add_le (cVec l u k a * cVec l u k c) (sVec l u k a * sVec l u k c)]
      _ = 6 * ρ := by
          rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k0),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; norm_num; ring
  have hK_split : KMacro l b u a c - (if a = c then b ^ 2 else 0) =
      (cVec l u k0 a * cVec l u k0 c + sVec l u k0 a * sVec l u k0 c +
        (b⁻¹ * vcross (cVec l u k0) (sVec l u k0) a) * (b⁻¹ * vcross (cVec l u k0) (sVec l u k0) c) -
        (if a = c then b ^ 2 else 0)) +
      ∑ k ∈ Finset.univ.erase k0,
        (cVec l u k a * cVec l u k c + sVec l u k a * sVec l u k c + bVec l b u k a * bVec l b u k c) := by
    unfold KMacro
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k0)]
    unfold bVec; ring
  rw [hK_split]
  have htri := abs_add_le
    (cVec l u k0 a * cVec l u k0 c + sVec l u k0 a * sVec l u k0 c +
      (b⁻¹ * vcross (cVec l u k0) (sVec l u k0) a) * (b⁻¹ * vcross (cVec l u k0) (sVec l u k0) c) -
      (if a = c then b ^ 2 else 0))
    (∑ k ∈ Finset.univ.erase k0,
      (cVec l u k a * cVec l u k c + sVec l u k a * sVec l u k c + bVec l b u k a * bVec l b u k c))
  have hbm_le1 : b_min ≤ 1 := le_trans hb_lo hb_hi
  have hbm2_le1 : b_min ^ 2 ≤ 1 := by nlinarith only [hb_min, hbm_le1]
  have hs_div : s ≤ s / b_min ^ 2 := by rw [le_div_iff₀ (pow_pos hb_min 2)]; nlinarith only [hs_pos, hbm2_le1]
  have h2 : s / b_min ^ 2 ≤ ε / 1000 := by
    rw [div_le_div_iff₀ (pow_pos hb_min 2) (by norm_num : (0 : ℝ) < 1000)]; linarith only [hs_eps]
  have hfinal : 18 * τ / b_min ^ 2 + 6 * ρ ≤ ε := by
    dsimp only [τ, ρ]
    linarith only [hs_div, h2, hε, show 18 * (41 * s) / b_min ^ 2 = 738 * (s / b_min ^ 2) by ring]
  linarith only [htri, hdom, hother_K, hfinal]

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
