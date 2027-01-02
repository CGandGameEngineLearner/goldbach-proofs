import Mathlib
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.QuantumClassical
import Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation.HelixUpper

open scoped Classical BigOperators Matrix ComplexOrder
open Matrix

namespace Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation

section CaseBLower

noncomputable def C_lowGrad (K : ℕ) : ℝ :=
  4 * Real.pi * (K : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ 3

lemma C_lowGrad_nonneg (K : ℕ) : 0 ≤ C_lowGrad K := by
  unfold C_lowGrad; positivity

lemma grad_lowField_le_C_lowGrad {l K : ℕ} {u : Field l} (hu : ∀ x : X l, vnorm (u x) ≤ 1) (e : E l) :
    vnorm (gradF (lowField l K u) e) ≤ C_lowGrad K / R l := by
  have h1 := grad_lowField_bound (K := K) hu e
  have hsqrt3 : Real.sqrt 3 ≤ 2 := by
    have hsq : Real.sqrt 3 ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
    nlinarith only [hsq, Real.sqrt_nonneg 3]
  refine h1.trans (div_le_div_of_nonneg_right ?_ (R_pos l).le)
  unfold C_lowGrad
  have hnn : 0 ≤ 2 * Real.pi * (K : ℝ) * ((2 * K + 1 : ℕ) : ℝ) ^ 3 := by positivity
  linarith only [mul_le_mul_of_nonneg_left hsqrt3 hnn]

lemma vdot_vcross_self_zero (a b : Vec3) : vdot (vcross a b) a = 0 := by
  unfold vdot vcross
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

lemma vdot_vcross_swap (a b c : Vec3) : vdot (vcross a b) c = -vdot b (vcross a c) := by
  unfold vdot vcross
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

theorem low_energy_from_ensemble {l K : ℕ} {β Q_bd G_err : ℝ}
    (hβ : 0 < β) (hQ_nn : 0 ≤ Q_bd)
    {Ω0 : Type} [Fintype Ω0] (E0 : Ensemble l Ω0)
    (n0 : Ω0 → X l → Vec3) (mBar : Ω0 → Field l)
    (hn0 : ∀ ω0 x, vnormSq (n0 ω0 x) = 1) (hmBar : ∀ ω0 x, vnorm (mBar ω0 x) ≤ 1)
    (hQ : ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤ (V l : ℝ) * Q_bd)
    (hgrad : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
      vnorm (fun a => gradF (mBar ω0) e a +
        4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) ≤ G_err) :
    (1 / 8 : ℝ) * R l ^ 2 * ∑ ω0 : Ω0, E0.prob ω0 *
        (∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) ≤
      E0.avgRelEnt β / (β * R l) +
      (C_lowGrad K / 4) * G_err +
      C_lowGrad K ^ 2 * Real.sqrt Q_bd +
      C_lowGrad K ^ 3 / (4 * R l) := by
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVR : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  set CK : ℝ := C_lowGrad K
  have hCK_nn : 0 ≤ CK := C_lowGrad_nonneg K
  have hω_bd : ∀ ω0 : Ω0,
      (1 / 8 : ℝ) * (V l : ℝ) * (∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) -
      (CK / (4 * R l)) * ∑ e : E l, vnorm (fun a => gradF (mBar ω0) e a +
        4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) -
      ((1 / 8 : ℝ) * (CK / R l) ^ 2) * ∑ e : E l, Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1)) -
      (1 / 4 : ℝ) * CK ^ 3 ≤
      relEntGibbs (E0.state_dens ω0).hermitian (H_R_herm l) β / β := by
    intro ω0
    let ψ : E l → Vec3 := fun e => gradF (lowField l K (mBar ω0)) e
    let A : E l → Fin 3 → ℝ := fun e => vcross (n0 ω0 e.1) (ψ e)
    let j : E l → Vec3 := fun e c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)
    have htw := twist_var_bound_perp l (E0.state_dens ω0) A (fun e => n0 ω0 e.1)
      (fun e => by
        have h := hn0 ω0 e.1; unfold vnormSq vdot at h
        exact (Finset.sum_congr rfl fun a _ => sq _).trans h)
      (fun e => vdot_vcross_self_zero (n0 ω0 e.1) (ψ e)) hβ
    have hA_sq : ∀ e : E l, ∑ a : Fin 3, A e a ^ 2 ≤ vnormSq (ψ e) := fun e => by
      have heq : ∑ a : Fin 3, A e a ^ 2 = vnormSq (vcross (n0 ω0 e.1) (ψ e)) := by
        unfold vnormSq vdot; exact Finset.sum_congr rfl fun a _ => sq _
      rw [heq]
      exact (vnormSq_vcross_le _ _).trans_eq (by rw [hn0 ω0 e.1, one_mul])
    have hψ_bd : ∀ e : E l, vnorm (ψ e) ≤ CK / R l := fun e => grad_lowField_le_C_lowGrad (hmBar ω0) e
    have hA_norm : ∀ e : E l, Real.sqrt (∑ a : Fin 3, A e a ^ 2) ≤ CK / R l := fun e => by
      calc Real.sqrt (∑ a : Fin 3, A e a ^ 2) ≤ Real.sqrt (vnormSq (ψ e)) := Real.sqrt_le_sqrt (hA_sq e)
        _ = vnorm (ψ e) := rfl
        _ ≤ CK / R l := hψ_bd e
    have hlin : ∀ e : E l,
        (1 / 4 : ℝ) * vdot (ψ e) (gradF (mBar ω0) e) -
        (CK / (4 * R l)) * vnorm (fun a => gradF (mBar ω0) e a + 4 * vcross (n0 ω0 e.1) (j e) a) ≤
        ∑ a : Fin 3, A e a * j e a := fun e => by
      have hsw : ∑ a : Fin 3, A e a * j e a = -vdot (ψ e) (vcross (n0 ω0 e.1) (j e)) :=
        vdot_vcross_swap (n0 ω0 e.1) (ψ e) (j e)
      have hid : -vdot (ψ e) (vcross (n0 ω0 e.1) (j e)) =
          (1 / 4 : ℝ) * vdot (ψ e) (gradF (mBar ω0) e) -
          (1 / 4 : ℝ) * vdot (ψ e) (fun a => gradF (mBar ω0) e a + 4 * vcross (n0 ω0 e.1) (j e) a) := by
        unfold vdot; simp only [Fin.sum_univ_three]; ring
      have hcs := vdot_le_vnorm_mul (ψ e) (fun a => gradF (mBar ω0) e a + 4 * vcross (n0 ω0 e.1) (j e) a)
      have hm := mul_le_mul_of_nonneg_right (hψ_bd e) (vnorm_nonneg (fun a => gradF (mBar ω0) e a + 4 * vcross (n0 ω0 e.1) (j e) a))
      have h14 := mul_le_mul_of_nonneg_left (hcs.trans hm) (by norm_num : (0 : ℝ) ≤ 1 / 4)
      rw [hsw, hid]
      linarith only [h14, show (1 / 4 : ℝ) * (CK / R l * vnorm (fun a => gradF (mBar ω0) e a + 4 * vcross (n0 ω0 e.1) (j e) a)) =
        CK / (4 * R l) * vnorm (fun a => gradF (mBar ω0) e a + 4 * vcross (n0 ω0 e.1) (j e) a) by ring]
    have hquad : ∀ e : E l,
        (1 / 8 : ℝ) * (∑ a : Fin 3, A e a ^ 2) * (1 + Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1))) ≤
        (1 / 8 : ℝ) * vnormSq (ψ e) +
        ((1 / 8 : ℝ) * (CK / R l) ^ 2) * Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1)) := fun e => by
      have hsq_le : ∑ a : Fin 3, A e a ^ 2 ≤ (CK / R l) ^ 2 := by
        have h1 := hA_sq e
        have h2 : vnormSq (ψ e) ≤ (CK / R l) ^ 2 := by
          rw [← vnorm_sq]; exact pow_le_pow_left₀ (vnorm_nonneg _) (hψ_bd e) 2
        linarith only [h1, h2]
      have hm1 := mul_le_mul_of_nonneg_left (hA_sq e) (by norm_num : (0 : ℝ) ≤ 1 / 8)
      have hm2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsq_le (by norm_num : (0 : ℝ) ≤ 1 / 8))
        (Real.sqrt_nonneg (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1)))
      linarith only [hm1, hm2,
        show (1 / 8 : ℝ) * (∑ a : Fin 3, A e a ^ 2) * (1 + Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1))) =
          (1 / 8 : ℝ) * (∑ a : Fin 3, A e a ^ 2) +
          (1 / 8 : ℝ) * (∑ a : Fin 3, A e a ^ 2) * Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1)) by ring]
    have hcub : ∀ e : E l,
        (1 / 12 : ℝ) * (Real.sqrt (∑ a : Fin 3, A e a ^ 2)) ^ 3 ≤ (1 / 12 : ℝ) * (CK / R l) ^ 3 := fun e =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.sqrt_nonneg _) (hA_norm e) 3) (by norm_num)
    have hpt : ∀ e : E l,
        (1 / 4 : ℝ) * vdot (ψ e) (gradF (mBar ω0) e) - (1 / 8 : ℝ) * vnormSq (ψ e) -
        (CK / (4 * R l)) * vnorm (fun a => gradF (mBar ω0) e a + 4 * vcross (n0 ω0 e.1) (j e) a) -
        ((1 / 8 : ℝ) * (CK / R l) ^ 2) * Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1)) -
        (1 / 12 : ℝ) * (CK / R l) ^ 3 ≤
        (∑ a : Fin 3, A e a * j e a) -
        (1 / 8 : ℝ) * (∑ a : Fin 3, A e a ^ 2) * (1 + Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1))) -
        (1 / 12 : ℝ) * (Real.sqrt (∑ a : Fin 3, A e a ^ 2)) ^ 3 := fun e => by
      linarith only [hlin e, hquad e, hcub e]
    have hsum := (Finset.sum_le_sum fun e _ => hpt e).trans htw
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
    have hp1 : ∑ e : E l, vdot (ψ e) (gradF (mBar ω0) e) =
        (V l : ℝ) * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k :=
      parseval_grad_low l K (mBar ω0)
    have hp2 : ∑ e : E l, vnormSq (ψ e) =
        (V l : ℝ) * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k :=
      parseval_grad_low_self l K (mBar ω0)
    have hcub_sum : (1 / 12 : ℝ) * ∑ _e : E l, (CK / R l) ^ 3 = (1 / 4 : ℝ) * CK ^ 3 := by
      rw [Finset.sum_const, Finset.card_univ, card_E_eq_three_V, nsmul_eq_mul,
        Nat.cast_mul, Nat.cast_ofNat, hVR]
      field_simp [hRpos.ne']; ring
    rw [hp1, hp2, hcub_sum] at hsum
    linarith only [hsum]
  have havg := Finset.sum_le_sum fun ω0 (_ : ω0 ∈ Finset.univ) =>
    mul_le_mul_of_nonneg_left (hω_bd ω0) (E0.prob_nn ω0)
  have hLHS_rew : ∑ ω0 : Ω0, E0.prob ω0 *
      ((1 / 8 : ℝ) * (V l : ℝ) * (∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) -
       (CK / (4 * R l)) * ∑ e : E l, vnorm (fun a => gradF (mBar ω0) e a +
         4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) -
       ((1 / 8 : ℝ) * (CK / R l) ^ 2) * ∑ e : E l, Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1)) -
       (1 / 4 : ℝ) * CK ^ 3) =
      (1 / 8 : ℝ) * (V l : ℝ) * (∑ ω0 : Ω0, E0.prob ω0 *
          ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) -
      (CK / (4 * R l)) * (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (fun a => gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)) -
      ((1 / 8 : ℝ) * (CK / R l) ^ 2) * (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1))) -
      (1 / 4 : ℝ) * CK ^ 3 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have h1 : ∑ ω0 : Ω0, E0.prob ω0 * ((1 / 8 : ℝ) * (V l : ℝ) *
        ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) =
        (1 / 8 : ℝ) * (V l : ℝ) * ∑ ω0 : Ω0, E0.prob ω0 *
          ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω0 _ => by ring
    have h2 : ∑ ω0 : Ω0, E0.prob ω0 * ((CK / (4 * R l)) * ∑ e : E l, vnorm (fun a => gradF (mBar ω0) e a +
        4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)) =
        (CK / (4 * R l)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (fun a => gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω0 _ => by ring
    have h3 : ∑ ω0 : Ω0, E0.prob ω0 * (((1 / 8 : ℝ) * (CK / R l) ^ 2) * ∑ e : E l,
        Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1))) =
        ((1 / 8 : ℝ) * (CK / R l) ^ 2) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1)) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω0 _ => by ring
    have h4 : ∑ ω0 : Ω0, E0.prob ω0 * ((1 / 4 : ℝ) * CK ^ 3) = (1 / 4 : ℝ) * CK ^ 3 := by
      rw [← Finset.sum_mul, E0.prob_sum, one_mul]
    rw [h1, h2, h3, h4]
  have hRHS_rew : ∑ ω0 : Ω0, E0.prob ω0 * (relEntGibbs (E0.state_dens ω0).hermitian (H_R_herm l) β / β) =
      E0.avgRelEnt β / β := by
    unfold Ensemble.avgRelEnt; rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun ω0 _ => by ring
  rw [hLHS_rew, hRHS_rew] at havg
  have hq_cs : ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1)) ≤
      5 * (V l : ℝ) * Real.sqrt Q_bd := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω0 × E l))
      (fun p => Real.sqrt (E0.prob p.1))
      (fun p => Real.sqrt (E0.prob p.1) * Real.sqrt (2 * q_site l (E0.state p.1) p.2.1 (n0 p.1 p.2.1)))
    have hq_nn : ∀ ω0 x, 0 ≤ q_site l (E0.state ω0) x (n0 ω0 x) := fun ω0 x =>
      q_site_nonneg l (E0.state_dens ω0) x (by
        have h := hn0 ω0 x; unfold vnormSq vdot at h
        exact (Finset.sum_congr rfl fun c _ => sq _).trans h)
    have hl : ∑ p : Ω0 × E l, Real.sqrt (E0.prob p.1) *
        (Real.sqrt (E0.prob p.1) * Real.sqrt (2 * q_site l (E0.state p.1) p.2.1 (n0 p.1 p.2.1))) =
        ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1)) := by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun ω0 _ => ?_
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun e _ => by rw [← mul_assoc, Real.mul_self_sqrt (E0.prob_nn ω0)]
    have hr1 : ∑ p : Ω0 × E l, Real.sqrt (E0.prob p.1) ^ 2 = 3 * (V l : ℝ) := by
      simp_rw [Real.sq_sqrt (E0.prob_nn _)]
      rw [Fintype.sum_prod_type]
      simp_rw [Finset.sum_const, Finset.card_univ, card_E_eq_three_V, nsmul_eq_mul, ← Finset.mul_sum,
        E0.prob_sum, mul_one]
      push_cast; ring
    have hr2 : ∑ p : Ω0 × E l, (Real.sqrt (E0.prob p.1) *
        Real.sqrt (2 * q_site l (E0.state p.1) p.2.1 (n0 p.1 p.2.1))) ^ 2 ≤ 6 * (V l : ℝ) * Q_bd := by
      have h1 : ∑ p : Ω0 × E l, (Real.sqrt (E0.prob p.1) *
          Real.sqrt (2 * q_site l (E0.state p.1) p.2.1 (n0 p.1 p.2.1))) ^ 2 =
          6 * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) := by
        rw [Fintype.sum_prod_type, Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω0 _ => ?_
        have he : ∑ e : E l, (Real.sqrt (E0.prob ω0) *
            Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1))) ^ 2 =
            E0.prob ω0 * ∑ x : X l, ∑ _d : Fin 3, (2 * q_site l (E0.state ω0) x (n0 ω0 x)) := by
          rw [Fintype.sum_prod_type, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun d _ => by
            rw [mul_pow, Real.sq_sqrt (E0.prob_nn ω0), Real.sq_sqrt (by linarith only [hq_nn ω0 x])]
        rw [he]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
        ring
      rw [h1]; linarith only [hQ]
    rw [hl, hr1] at hcs
    have hsq : (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1))) ^ 2 ≤
        (5 * (V l : ℝ) * Real.sqrt Q_bd) ^ 2 := by
      have h18 := hcs.trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
      rw [mul_pow, mul_pow, Real.sq_sqrt hQ_nn]
      have hnn : 0 ≤ (V l : ℝ) ^ 2 * Q_bd := by positivity
      linarith only [h18, hnn,
        show 3 * (V l : ℝ) * (6 * (V l : ℝ) * Q_bd) = 18 * ((V l : ℝ) ^ 2 * Q_bd) by ring,
        show (5 : ℝ) ^ 2 * (V l : ℝ) ^ 2 * Q_bd = 25 * ((V l : ℝ) ^ 2 * Q_bd) by ring]
    have hnn1 : 0 ≤ ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1)) :=
      Finset.sum_nonneg fun ω0 _ => mul_nonneg (E0.prob_nn ω0) (Finset.sum_nonneg fun e _ => Real.sqrt_nonneg _)
    nlinarith only [hsq, hnn1, show 0 ≤ 5 * (V l : ℝ) * Real.sqrt Q_bd by positivity]
  have hdiv := div_le_div_of_nonneg_right havg hRpos.le
  have hterm1 : (1 / 8 : ℝ) * (V l : ℝ) * (∑ ω0 : Ω0, E0.prob ω0 *
      ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k) / R l =
      (1 / 8 : ℝ) * R l ^ 2 * ∑ ω0 : Ω0, E0.prob ω0 *
        ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k := by
    rw [hVR]; field_simp [hRpos.ne']
  have hterm2 : (CK / (4 * R l)) * (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
      vnorm (fun a => gradF (mBar ω0) e a +
        4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)) / R l ≤
      (CK / 4) * G_err := by
    have heq : (CK / (4 * R l)) * (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        vnorm (fun a => gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)) / R l =
        (CK / 4) * ((R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          vnorm (fun a => gradF (mBar ω0) e a +
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)) := by
      rw [hVR]; field_simp [hRpos.ne']
    rw [heq]; exact mul_le_mul_of_nonneg_left hgrad (by positivity)
  have hterm3 : ((1 / 8 : ℝ) * (CK / R l) ^ 2) * (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
      Real.sqrt (2 * q_site l (E0.state ω0) e.1 (n0 ω0 e.1))) / R l ≤ CK ^ 2 * Real.sqrt Q_bd := by
    have hm := mul_le_mul_of_nonneg_left hq_cs (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) * (CK / R l) ^ 2)
    have hd := div_le_div_of_nonneg_right hm hRpos.le
    have heq : ((1 / 8 : ℝ) * (CK / R l) ^ 2) * (5 * (V l : ℝ) * Real.sqrt Q_bd) / R l =
        (5 / 8 : ℝ) * (CK ^ 2 * Real.sqrt Q_bd) := by
      rw [hVR]; field_simp [hRpos.ne']
    rw [heq] at hd
    have hnn : 0 ≤ CK ^ 2 * Real.sqrt Q_bd := by positivity
    linarith only [hd, hnn]
  have hterm4 : (1 / 4 : ℝ) * CK ^ 3 / R l = CK ^ 3 / (4 * R l) := by ring
  have htermR : E0.avgRelEnt β / β / R l = E0.avgRelEnt β / (β * R l) := by
    rw [div_div]
  simp only [sub_div] at hdiv
  rw [hterm1, hterm4, htermR] at hdiv
  linarith only [hdiv, hterm2, hterm3]

lemma gap_lower_bound (l : ℕ) :
    (Real.pi ^ 2 / 2) * (1 - Real.pi ^ 2 / (3 * R l ^ 2)) ≤ (1 / 4 : ℝ) * R l ^ 2 * gap l := by
  have hRpos : 0 < R l := R_pos l
  have hR3 : 3 ≤ R l := R_ge_three l
  set x : ℝ := Real.pi / R l
  have hx_nn : 0 ≤ x := by dsimp only [x]; positivity
  have hx_le : x ≤ 4 / 3 := by
    dsimp only [x]; rw [div_le_div_iff₀ hRpos (by norm_num : (0 : ℝ) < 3)]
    nlinarith only [Real.pi_lt_four, hR3]
  have hsin_ge : x - x ^ 3 / 6 ≤ Real.sin x := by
    have h := trig_sub_sin_le hx_nn; linarith only [h]
  have hbase_nn : 0 ≤ x - x ^ 3 / 6 := by
    have hsq : x ^ 2 ≤ 16 / 9 := by nlinarith only [hx_nn, hx_le]
    nlinarith only [hx_nn, hsq]
  have hsin_sq : (x - x ^ 3 / 6) ^ 2 ≤ Real.sin x ^ 2 :=
    pow_le_pow_left₀ hbase_nn hsin_ge 2
  have hgap_eq : gap l = 2 * Real.sin x ^ 2 := by
    unfold gap
    rw [show 2 * Real.pi / R l = 2 * x by dsimp only [x]; ring]
    linarith only [Real.cos_two_mul x, Real.sin_sq_add_cos_sq x]
  have hsq_exp : x ^ 2 * (1 - x ^ 2 / 3) ≤ (x - x ^ 3 / 6) ^ 2 := by
    nlinarith only [sq_nonneg (x ^ 3)]
  have hprod : (1 / 2 : ℝ) * R l ^ 2 * (x ^ 2 * (1 - x ^ 2 / 3)) ≤ (1 / 4 : ℝ) * R l ^ 2 * gap l := by
    rw [hgap_eq]
    have h1 := mul_le_mul_of_nonneg_left (hsq_exp.trans hsin_sq) (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) * R l ^ 2)
    linarith only [h1]
  have heq : (1 / 2 : ℝ) * R l ^ 2 * (x ^ 2 * (1 - x ^ 2 / 3)) =
      (Real.pi ^ 2 / 2) * (1 - Real.pi ^ 2 / (3 * R l ^ 2)) := by
    dsimp only [x]; field_simp [hRpos.ne']
  linarith only [hprod, heq]

theorem caseB_sector_lower_bound {l sMin s0 K : ℕ} {β d : ℝ} {q : ℕ}
    (hq : 2 * q ≤ V l) (hβ : 2 ≤ β) (hd : 0 < d)
    (hsMin : 1 ≤ sMin) (hs0_ge : sMin ≤ s0) (hs0_le : 8 * s0 ≤ l + 3)
    (h_s0_d : (s0 : ℝ) * Real.sqrt d ≤ 1) (h_sMin_d : 16 ≤ (sMin : ℝ) ^ 5 * d)
    (hK1 : 1 ≤ K) (hK4 : 4 * K ≤ l + 3)
    (hd_ge : 20 / R l ^ 2 + (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * FerroThermalTraceUniformBound.ferroC) * β ^ (-(5 : ℝ) / 2) ≤ d) :
    let M0 : ℕ := M_of d s0
    let D0_bd : ℝ := 10 * β * R l + 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)
    let D_meas : ℝ := (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
      108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l)
    let D_tot : ℝ := 10 + D_meas
    let G_err : ℝ := R l * (30000000 * (sMin : ℝ) * d +
      4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt (D0_bd / (β * (V l : ℝ))) +
        252000000000000 * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
        210000000 / (sMin : ℝ) ^ 4 +
        200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
        50000 / ((sMin : ℝ) ^ 9 * d)))
    let Q_bd : ℝ := 90000000000 * (s0 : ℝ) ^ 2 * d
    let δ_m : ℝ := 1088 / ((sMin : ℝ) ^ 8 * d)
    let δ_s : ℝ := 1 / ((s0 : ℝ) ^ 8 * d)
    let r_q : ℝ := 1 - 2 * (q : ℝ) / (V l : ℝ)
    Real.pi ^ 2 / 2 * (1 - r_q ^ 2) -
      (Real.pi ^ 2 / 2 * (Real.pi ^ 2 / (3 * R l ^ 2) +
        2 * Q_bd + 4 * δ_m +
        2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) +
        24 / (K : ℝ) * (G_err + 14 * Real.sqrt D_tot)) +
       D_meas + (C_lowGrad K / 4) * G_err + C_lowGrad K ^ 2 * Real.sqrt Q_bd + C_lowGrad K ^ 3 / (4 * R l)) ≤
      -Real.log (pr l β q) / (β * R l) := by
  intro M0 D0_bd D_meas D_tot G_err Q_bd δ_m δ_s r_q
  have hβpos : 0 < β := by linarith only [hβ]
  have hRpos : 0 < R l := R_pos l
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hVR : (V l : ℝ) = R l ^ 3 := V_eq_R_pow l
  have hD_meas_nn : 0 ≤ D_meas := by
    dsimp only [D_meas]
    have hlog : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
    positivity
  have hD_tot_nn : 0 ≤ D_tot := by dsimp only [D_tot]; linarith only [hD_meas_nn]
  have hQ_nn : 0 ≤ Q_bd := by dsimp only [Q_bd]; positivity
  have hδm_nn : 0 ≤ δ_m := by dsimp only [δ_m]; positivity
  have hδs_nn : 0 ≤ δ_s := by dsimp only [δ_s]; positivity
  have hG_nn : 0 ≤ G_err := by
    dsimp only [G_err, D0_bd]
    have hlog : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
    positivity
  by_cases hF10 : 10 ≤ -Real.log (pr l β q) / (β * R l)
  · have hpi8 : Real.pi ^ 2 / 2 * (1 - r_q ^ 2) ≤ 8 := by
      have hp : Real.pi ^ 2 ≤ 16 := by nlinarith only [Real.pi_pos, Real.pi_lt_four]
      nlinarith only [hp, sq_nonneg r_q]
    have herr_nn : 0 ≤ Real.pi ^ 2 / 2 * (Real.pi ^ 2 / (3 * R l ^ 2) +
        2 * Q_bd + 4 * δ_m +
        2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) +
        24 / (K : ℝ) * (G_err + 14 * Real.sqrt D_tot)) +
       D_meas + (C_lowGrad K / 4) * G_err + C_lowGrad K ^ 2 * Real.sqrt Q_bd + C_lowGrad K ^ 3 / (4 * R l) := by
      have hCK := C_lowGrad_nonneg K
      positivity
    linarith only [hF10, hpi8, herr_nn]
  · push_neg at hF10
    set τ : Mat l := tau_sec l β q
    have hτ : IsDensity τ := tau_sec_dens l β hβpos hq
    have hrel_eq : relEntGibbs hτ.hermitian (H_R_herm l) β = -Real.log (pr l β q) :=
      tau_sec_relEnt l β hβpos hq
    have hrel_10 : relEntGibbs hτ.hermitian (H_R_herm l) β ≤ 10 * β * R l := by
      rw [hrel_eq]
      have := (div_le_iff₀ (mul_pos hβpos hRpos)).mp hF10.le
      linarith only [this]
    have hE_init : qExpR τ (H_R l) ≤ (V l : ℝ) * d := by
      have hgb := gibbs_energy_uniform_bound l hβ hτ
      have h1 : (2 / (β * (V l : ℝ))) * relEntGibbs hτ.hermitian (H_R_herm l) β ≤ 20 / R l ^ 2 := by
        have hm := mul_le_mul_of_nonneg_left hrel_10 (by positivity : (0 : ℝ) ≤ 2 / (β * (V l : ℝ)))
        exact hm.trans_eq (by rw [hVR]; field_simp [hβpos.ne', hRpos.ne']; ring)
      have hdiv : qExpR τ (H_R l) / (V l : ℝ) ≤ d := by linarith only [hgb, h1, hd_ge]
      exact (div_le_iff₀ hVpos).mp hdiv |>.trans_eq (mul_comm d (V l : ℝ))
    rcases multiscale_coarse_ensemble hτ hβpos hd hsMin hs0_ge hs0_le h_s0_d h_sMin_d hE_init with
      ⟨Ω0, inst0, E0, n0, mBar, hn0, hmBar, hE0_D, hE0_Q, hE0_drift, hE0_grad, hE0_supp⟩
    letI : Fintype Ω0 := inst0
    have hD_rel : E0.avgRelEnt β / (β * R l) ≤ -Real.log (pr l β q) / (β * R l) + D_meas := by
      have hd1 := div_le_div_of_nonneg_right hE0_D (mul_pos hβpos hRpos).le
      rw [hrel_eq] at hd1
      dsimp only [D_meas]
      have hadd : (-Real.log (pr l β q) + 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
          108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l) =
          -Real.log (pr l β q) / (β * R l) +
          (3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) +
            108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l) := by ring
      linarith only [hd1, hadd]
    have hD_tot_le : E0.avgRelEnt β / (β * R l) ≤ D_tot := by
      dsimp only [D_tot]; linarith only [hD_rel, hF10]
    have hG_bd : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        vnorm (fun a => gradF (mBar ω0) e a +
          4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) ≤ G_err := by
      have hD0_le : relEntGibbs hτ.hermitian (H_R_herm l) β +
          3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ) ≤ D0_bd := by
        dsimp only [D0_bd]; linarith only [hrel_10]
      have hsqrt_le : Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
          3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) / (V l : ℝ) ≤
          Real.sqrt (D0_bd / (β * (V l : ℝ))) := by
        have h1 : Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
            3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) ≤
            Real.sqrt ((V l : ℝ) * D0_bd / β) :=
          Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hD0_le hVpos.le) hβpos.le)
        have h2 := div_le_div_of_nonneg_right h1 hVpos.le
        have hD0_nn : 0 ≤ D0_bd := by
          dsimp only [D0_bd]
          have hlog : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
            Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
          positivity
        have heq : Real.sqrt ((V l : ℝ) * D0_bd / β) / (V l : ℝ) = Real.sqrt (D0_bd / (β * (V l : ℝ))) := by
          have hsq : (Real.sqrt ((V l : ℝ) * D0_bd / β) / (V l : ℝ)) ^ 2 =
              Real.sqrt (D0_bd / (β * (V l : ℝ))) ^ 2 := by
            rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
            field_simp [hVpos.ne', hβpos.ne']
          nlinarith only [hsq, show 0 ≤ Real.sqrt ((V l : ℝ) * D0_bd / β) / (V l : ℝ) by positivity,
            Real.sqrt_nonneg (D0_bd / (β * (V l : ℝ)))]
        linarith only [h2, heq]
      have hm := mul_le_mul_of_nonneg_left hE0_grad (div_nonneg hRpos.le hVpos.le)
      have hrew : (R l / (V l : ℝ)) * (30000000 * (V l : ℝ) * (sMin : ℝ) * d +
          4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
              3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) +
            252000000000000 * (V l : ℝ) * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
            210000000 * (V l : ℝ) / (sMin : ℝ) ^ 4 +
            200000 * (V l : ℝ) / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
            50000 * (V l : ℝ) / ((sMin : ℝ) ^ 9 * d))) =
          R l * (30000000 * (sMin : ℝ) * d +
          4 * (7000000 * (s0 : ℝ) * Real.sqrt d * (Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
              3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) / (V l : ℝ)) +
            252000000000000 * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
            210000000 / (sMin : ℝ) ^ 4 +
            200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
            50000 / ((sMin : ℝ) ^ 9 * d))) := by field_simp [hVpos.ne']
      rw [hrew] at hm
      have hmono := mul_le_mul_of_nonneg_left hsqrt_le (by positivity : (0 : ℝ) ≤ R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d)))
      dsimp only [G_err]
      linarith only [hm, hmono,
        show R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d)) *
            (Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
              3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) / (V l : ℝ)) =
            R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d * (Real.sqrt ((V l : ℝ) * (relEntGibbs hτ.hermitian (H_R_herm l) β +
              3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)) / β) / (V l : ℝ)))) by ring,
        show R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d)) * Real.sqrt (D0_bd / (β * (V l : ℝ))) =
            R l * (4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt (D0_bd / (β * (V l : ℝ))))) by ring]
    have hlow := low_energy_from_ensemble (K := K) hβpos hQ_nn E0 n0 mBar hn0 hmBar
      (hE0_Q.trans_eq (by dsimp only [Q_bd]; ring)) hG_bd
    have hJ_avg : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) ≤ 14 * Real.sqrt D_tot := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Ω0 × E l))
        (fun p => Real.sqrt (E0.prob p.1))
        (fun p => Real.sqrt (E0.prob p.1) * vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c)))
      have hl : ∑ p : Ω0 × E l, Real.sqrt (E0.prob p.1) *
          (Real.sqrt (E0.prob p.1) * vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c))) =
          ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) := by
        rw [Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun ω0 _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun e _ => by rw [← mul_assoc, Real.mul_self_sqrt (E0.prob_nn ω0)]
      have hr1 : ∑ p : Ω0 × E l, Real.sqrt (E0.prob p.1) ^ 2 = 3 * (V l : ℝ) := by
        simp_rw [Real.sq_sqrt (E0.prob_nn _)]
        rw [Fintype.sum_prod_type]
        simp_rw [Finset.sum_const, Finset.card_univ, card_E_eq_three_V, nsmul_eq_mul, ← Finset.mul_sum,
          E0.prob_sum, mul_one]
        push_cast; ring
      have hr2 : ∑ p : Ω0 × E l, (Real.sqrt (E0.prob p.1) *
          vnorm (fun c => qExpR (E0.state p.1) (J_bond l p.2.1 (tip p.2) c))) ^ 2 ≤
          4 * (E0.avgRelEnt β / β) := by
        rw [Fintype.sum_prod_type]
        have h1 : ∀ ω0 : Ω0, ∑ e : E l, (Real.sqrt (E0.prob ω0) *
            vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))) ^ 2 =
            E0.prob ω0 * ∑ e : E l, ∑ c : Fin 3, qExpR (E0.state ω0) (J_bond l e.1 (tip e) c) ^ 2 := fun ω0 => by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [mul_pow, Real.sq_sqrt (E0.prob_nn ω0), vnorm_sq]
          unfold vnormSq vdot
          exact congrArg (E0.prob ω0 * ·) (Finset.sum_congr rfl fun c _ => (sq _).symm)
        simp_rw [h1]
        calc ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, ∑ c : Fin 3, qExpR (E0.state ω0) (J_bond l e.1 (tip e) c) ^ 2
            ≤ ∑ ω0 : Ω0, E0.prob ω0 * (4 * (relEntGibbs (E0.state_dens ω0).hermitian (H_R_herm l) β / β)) :=
              Finset.sum_le_sum fun ω0 _ => mul_le_mul_of_nonneg_left (current_l2_bound l (E0.state_dens ω0) hβpos) (E0.prob_nn ω0)
          _ = 4 * (E0.avgRelEnt β / β) := by
              unfold Ensemble.avgRelEnt; rw [Finset.sum_div, Finset.mul_sum]
              exact Finset.sum_congr rfl fun ω0 _ => by ring
      rw [hl, hr1] at hcs
      have h4pull : ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) =
          4 * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω0 _ => ?_
        rw [← Finset.mul_sum]; ring
      rw [h4pull]
      have hsq : ((R l / (V l : ℝ)) * (4 * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)))) ^ 2 ≤ (14 * Real.sqrt D_tot) ^ 2 := by
        rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt hD_tot_nn]
        have h12 := hcs.trans (mul_le_mul_of_nonneg_left hr2 (by positivity))
        have h2 : (R l / (V l : ℝ)) ^ 2 * (4 ^ 2 * (3 * (V l : ℝ) * (4 * (E0.avgRelEnt β / β)))) =
            192 * (E0.avgRelEnt β / (β * R l)) := by
          rw [hVR]; field_simp [hRpos.ne', hβpos.ne']; ring
        have h3 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h12 (by positivity : (0 : ℝ) ≤ 4 ^ 2)) (sq_nonneg (R l / (V l : ℝ)))
        rw [h2] at h3
        linarith only [h3, hD_tot_le, hD_tot_nn, show (14 : ℝ) ^ 2 = 196 by norm_num]
      have hnn1 : 0 ≤ (R l / (V l : ℝ)) * (4 * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))) :=
        mul_nonneg (div_nonneg hRpos.le hVpos.le) (mul_nonneg (by norm_num)
          (Finset.sum_nonneg fun ω0 _ => mul_nonneg (E0.prob_nn ω0) (Finset.sum_nonneg fun e _ => vnorm_nonneg _)))
      nlinarith only [hsq, hnn1, show 0 ≤ 14 * Real.sqrt D_tot by positivity]
    have hGrad_tot : (R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
        vnorm (gradF (mBar ω0) e) ≤ G_err + 14 * Real.sqrt D_tot := by
      have hpt : ∀ ω0 : Ω0, ∀ e : E l, vnorm (gradF (mBar ω0) e) ≤
          vnorm (fun a => gradF (mBar ω0) e a +
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) +
          4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) := fun ω0 e => by
        have h1 := vnorm_sub_le_add
          (fun a => gradF (mBar ω0) e a +
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)
          (fun a => 4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)
        have heq : (fun a => (gradF (mBar ω0) e a +
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) -
            4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) =
            gradF (mBar ω0) e := funext fun a => by ring
        rw [heq, vnorm_smul_vec, show |(4 : ℝ)| = 4 by norm_num] at h1
        have hvn : vnorm (n0 ω0 e.1) = 1 := by unfold vnorm; rw [hn0 ω0 e.1, Real.sqrt_one]
        have hcr := (vnorm_vcross_le (n0 ω0 e.1)
          (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))).trans_eq (by rw [hvn, one_mul])
        linarith only [h1, hcr]
      have hsum := Finset.sum_le_sum fun ω0 (_ : ω0 ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e (_ : e ∈ Finset.univ) => hpt ω0 e) (E0.prob_nn ω0)
      have hsplit : ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
          (vnorm (fun a => gradF (mBar ω0) e a +
              4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a) +
            4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))) =
          (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
            vnorm (fun a => gradF (mBar ω0) e a +
              4 * vcross (n0 ω0 e.1) (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c)) a)) +
          (∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l,
            4 * vnorm (fun c => qExpR (E0.state ω0) (J_bond l e.1 (tip e) c))) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ω0 _ => by rw [← mul_add, ← Finset.sum_add_distrib]
      rw [hsplit] at hsum
      have hm := mul_le_mul_of_nonneg_left hsum (div_nonneg hRpos.le hVpos.le)
      rw [mul_add] at hm
      linarith only [hm, hG_bd, hJ_avg]
    have hlow_mass : ∀ ω0 : Ω0,
        (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (mBar ω0 x) - vnormSq (mZero l (mBar ω0)) -
          (24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e)) ≤
        ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k := fun ω0 => by
      have hhi := high_mode_tail_bound hK1 hK4 (hmBar ω0)
      have h00 : modeInfNorm l 0 = 0 := by unfold modeInfNorm; simp [(symDist_eq_zero_iff l 0).mpr rfl]
      have hpos_ne0 : ∀ k : X l, k ≠ 0 → 0 < modeInfNorm l k := fun k hne => by
        by_contra h0; apply hne; ext i
        exact (symDist_eq_zero_iff l (k i)).mp (by have := symDist_le_modeInfNorm l k i; omega)
      let highM : Finset (X l) := Finset.univ.filter (fun k => K < modeInfNorm l k)
      have hdisj : Disjoint (lowModes l K) highM := by
        rw [Finset.disjoint_left]; intro k hk1 hk2
        have := ((mem_lowModes_iff l K k).mp hk1).2; have := (Finset.mem_filter.mp hk2).2; omega
      have h0nm : (0 : X l) ∉ lowModes l K ∪ highM := by
        simp only [Finset.mem_union, mem_lowModes_iff, highM, Finset.mem_filter, Finset.mem_univ, true_and]; omega
      have hunion : insert 0 (lowModes l K ∪ highM) = Finset.univ := by
        ext k; simp only [Finset.mem_insert, Finset.mem_union, mem_lowModes_iff, highM, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases h0k : k = 0
        · exact Or.inl h0k
        · right; by_cases hle : modeInfNorm l k ≤ K
          · exact Or.inl ⟨hpos_ne0 k h0k, hle⟩
          · exact Or.inr (by omega)
      have hpf := parseval_field l (mBar ω0)
      have hf0 : fHatNormSq l (mBar ω0) 0 = vnormSq (mZero l (mBar ω0)) := fHat_zero l (mBar ω0)
      have hsum := congr_arg (fun s : Finset (X l) => ∑ k ∈ s, fHatNormSq l (mBar ω0) k) hunion
      rw [Finset.sum_insert h0nm, Finset.sum_union hdisj, hf0] at hsum
      dsimp only [highM] at hsum
      linarith only [hpf, hsum, hhi]
    have hlap_ge : ∀ ω0 : Ω0,
        (2 * gap l) * (∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k) ≤
        ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k := fun ω0 => by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_ne0 : k ≠ 0 := by
        intro h0; subst h0
        have := ((mem_lowModes_iff l K 0).mp hk).1
        have h00 : modeInfNorm l 0 = 0 := by unfold modeInfNorm; simp [(symDist_eq_zero_iff l 0).mpr rfl]
        omega
      exact mul_le_mul_of_nonneg_right (lapEig_ge_two_gap hk_ne0) (fHatNormSq_nonneg l (mBar ω0) k)
    have h1_sub_vnormSq : (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) ≤
        2 * Q_bd + 4 * δ_m := by
      have hsqrt3 : Real.sqrt 3 ≤ 2 := by
        have hsq : Real.sqrt 3 ^ 2 ≤ 2 ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
        nlinarith only [hsq, Real.sqrt_nonneg 3]
      have hpt : ∀ ω0 : Ω0, 0 < E0.prob ω0 → ∀ x : X l,
          1 - vnormSq (mBar ω0 x) ≤ 2 * q_site l (E0.state ω0) x (n0 ω0 x) + 4 * δ_m := fun ω0 hp x => by
        have hvn : vnorm (n0 ω0 x) = 1 := by unfold vnorm; rw [hn0 ω0 x, Real.sqrt_one]
        have hdot : vdot (n0 ω0 x) (mBar ω0 x) ≤ vnorm (mBar ω0 x) :=
          (vdot_le_vnorm_mul (n0 ω0 x) (mBar ω0 x)).trans_eq (by rw [hvn, one_mul])
        have hdiff_v : vnorm (fun a => mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a)) ≤ 2 * δ_m :=
          (vnorm_le_of_coord_le _ hδm_nn (fun a => hE0_drift ω0 x a hp)).trans
            ((mul_le_mul_of_nonneg_left hsqrt3 hδm_nn).trans_eq (mul_comm δ_m 2))
        have hdot_diff : vdot (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a)) -
            vdot (n0 ω0 x) (mBar ω0 x) ≤ 2 * δ_m := by
          have heq : vdot (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a)) -
              vdot (n0 ω0 x) (mBar ω0 x) =
              vdot (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a) := by
            unfold vdot; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_congr rfl fun a _ => by ring
          rw [heq]
          have hcs := (vdot_le_vnorm_mul (n0 ω0 x) (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a)).trans_eq
            (by rw [hvn, one_mul])
          have hsym : vnorm (fun a => qExpR (E0.state ω0) (sigma l x a) - mBar ω0 x a) =
              vnorm (fun a => mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a)) := by
            rw [← vnorm_neg (fun a => mBar ω0 x a - qExpR (E0.state ω0) (sigma l x a))]
            congr 1; funext a; ring
          linarith only [hcs, hsym, hdiff_v]
        have hqs := q_site_eq_one_sub_vdot l (E0.state_dens ω0) x (n0 ω0 x)
        have h1m : 1 - vnorm (mBar ω0 x) ≤ q_site l (E0.state ω0) x (n0 ω0 x) + 2 * δ_m :=
          by linarith only [hdot, hdot_diff, hqs]
        rw [← vnorm_sq]
        have h12 : 1 - vnorm (mBar ω0 x) ^ 2 ≤ 2 * (1 - vnorm (mBar ω0 x)) := by
          nlinarith only [hmBar ω0 x, vnorm_nonneg (mBar ω0 x)]
        linarith only [h1m, h12]
      have hsum : ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) ≤
          ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, (2 * q_site l (E0.state ω0) x (n0 ω0 x) + 4 * δ_m) := by
        refine Finset.sum_le_sum fun ω0 _ => ?_
        by_cases hp : 0 < E0.prob ω0
        · exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hpt ω0 hp x) hp.le
        · have h0 : E0.prob ω0 = 0 := le_antisymm (not_lt.mp hp) (E0.prob_nn ω0)
          simp [h0]
      have hr : (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l,
            (2 * q_site l (E0.state ω0) x (n0 ω0 x) + 4 * δ_m) =
          2 * ((V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x)) + 4 * δ_m := by
        have h1 : ∀ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, (2 * q_site l (E0.state ω0) x (n0 ω0 x) + 4 * δ_m) =
            2 * (E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x)) + E0.prob ω0 * ((V l : ℝ) * (4 * δ_m)) := fun ω0 => by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, card_X_eq_V,
            nsmul_eq_mul]; ring
        simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul, E0.prob_sum, one_mul]
        field_simp [hVpos.ne']
      have hmul := (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hVpos.le)).trans_eq hr
      have hQ_div : (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, q_site l (E0.state ω0) x (n0 ω0 x) ≤ Q_bd := by
        have h1 := mul_le_mul_of_nonneg_left hE0_Q (inv_nonneg.mpr hVpos.le)
        exact h1.trans_eq (by dsimp only [Q_bd]; field_simp [hVpos.ne'])
      linarith only [hmul, hQ_div]
    have hm0_approx := avg_mZero_sq_approx hq hτ (tau_sec_supp l β q) E0 n0 mBar hn0 hmBar
      hQ_nn hδm_nn hδs_nn (hE0_Q.trans_eq (by dsimp only [Q_bd]; ring)) hE0_drift
      (fun S A hA => (hE0_supp S A hA).trans_eq (by dsimp only [δ_s]; ring))
    have hmass_avg : (1 - r_q ^ 2) -
        (2 * Q_bd + 4 * δ_m +
         2 / (V l : ℝ) + 12 * (8704 * δ_s + 8 / (V l : ℝ) + 10 * Real.sqrt Q_bd + 2 * δ_m) +
         24 / (K : ℝ) * (G_err + 14 * Real.sqrt D_tot)) ≤
        ∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k := by
      have hsum_lm := Finset.sum_le_sum fun ω0 (_ : ω0 ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hlow_mass ω0) (E0.prob_nn ω0)
      have hLHS : ∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (mBar ω0 x) -
            vnormSq (mZero l (mBar ω0)) - (24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e))) =
          1 - ((V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, (1 - vnormSq (mBar ω0 x))) -
          (∑ ω0 : Ω0, E0.prob ω0 * vnormSq (mZero l (mBar ω0))) -
          (24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (gradF (mBar ω0) e)) := by
        have h1 : ∀ ω0 : Ω0, (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (mBar ω0 x) =
            1 - (V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) := fun ω0 => by
          rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_X_eq_V, nsmul_eq_mul,
            mul_one, mul_sub, inv_mul_cancel₀ hVpos.ne']; ring
        have hstep : ∀ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (mBar ω0 x) -
              vnormSq (mZero l (mBar ω0)) - (24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e))) =
            E0.prob ω0 - E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x))) -
            E0.prob ω0 * vnormSq (mZero l (mBar ω0)) -
            E0.prob ω0 * ((24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e))) := fun ω0 => by
          rw [h1 ω0]; ring
        have ha : ∑ ω0 : Ω0, E0.prob ω0 * ((V l : ℝ)⁻¹ * ∑ x : X l, (1 - vnormSq (mBar ω0 x))) =
            (V l : ℝ)⁻¹ * ∑ ω0 : Ω0, E0.prob ω0 * ∑ x : X l, (1 - vnormSq (mBar ω0 x)) := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun ω0 _ => by ring
        have hb : ∑ ω0 : Ω0, E0.prob ω0 * ((24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ e : E l, vnorm (gradF (mBar ω0) e))) =
            (24 : ℝ) / (K : ℝ) * ((R l / (V l : ℝ)) * ∑ ω0 : Ω0, E0.prob ω0 * ∑ e : E l, vnorm (gradF (mBar ω0) e)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun ω0 _ => by ring
        simp_rw [hstep]
        rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, E0.prob_sum, ha, hb]
      rw [hLHS] at hsum_lm
      have hK_prod := mul_le_mul_of_nonneg_left hGrad_tot (by positivity : (0 : ℝ) ≤ (24 : ℝ) / (K : ℝ))
      linarith only [hsum_lm, h1_sub_vnormSq, (abs_le.mp hm0_approx).2, hK_prod]
    have hgap_pos : 0 < gap l := by rw [gap_eq_gap]; exact FerroSpinGap.gap_pos l
    have hmass_nn : 0 ≤ ∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k :=
      Finset.sum_nonneg fun ω0 _ => mul_nonneg (E0.prob_nn ω0) (Finset.sum_nonneg fun k _ => fHatNormSq_nonneg l (mBar ω0) k)
    have hstep_gap : ((1 / 4 : ℝ) * R l ^ 2 * gap l) *
        (∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k) ≤
        (1 / 8 : ℝ) * R l ^ 2 * ∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, lapEig l k * fHatNormSq l (mBar ω0) k := by
      have h1 := Finset.sum_le_sum fun ω0 (_ : ω0 ∈ Finset.univ) =>
        mul_le_mul_of_nonneg_left (hlap_ge ω0) (E0.prob_nn ω0)
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (1 / 8 : ℝ) * R l ^ 2)
      refine h2.trans_eq' ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun ω0 _ => by ring
    have hgap_lb := gap_lower_bound l
    have hpi2_nn : 0 ≤ Real.pi ^ 2 / 2 := by positivity
    have hmass_le1 : ∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k ≤ 1 := by
      calc _ ≤ ∑ ω0 : Ω0, E0.prob ω0 * (1 : ℝ) := Finset.sum_le_sum fun ω0 _ =>
            mul_le_mul_of_nonneg_left (by
              have hpf := parseval_field l (mBar ω0)
              have hsub : ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k ≤ ∑ k : X l, fHatNormSq l (mBar ω0) k :=
                Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ => fHatNormSq_nonneg l (mBar ω0) k
              have hv1 : (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (mBar ω0 x) ≤ 1 := by
                calc (V l : ℝ)⁻¹ * ∑ x : X l, vnormSq (mBar ω0 x)
                    ≤ (V l : ℝ)⁻¹ * ∑ _x : X l, (1 : ℝ) := mul_le_mul_of_nonneg_left
                      (Finset.sum_le_sum fun x _ => by rw [← vnorm_sq]; nlinarith only [hmBar ω0 x, vnorm_nonneg (mBar ω0 x)])
                      (inv_nonneg.mpr hVpos.le)
                  _ = 1 := by rw [Finset.sum_const, Finset.card_univ, card_X_eq_V, nsmul_eq_mul, mul_one, inv_mul_cancel₀ hVpos.ne']
              linarith only [hsub, hpf, hv1]) (E0.prob_nn ω0)
        _ = 1 := by rw [← Finset.sum_mul, E0.prob_sum, one_mul]
    have hprod_lb : (Real.pi ^ 2 / 2) * (∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k) -
        (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / (3 * R l ^ 2)) ≤
        ((1 / 4 : ℝ) * R l ^ 2 * gap l) * (∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k) := by
      have hm := mul_le_mul_of_nonneg_right hgap_lb hmass_nn
      have hrem : (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / (3 * R l ^ 2)) *
          (∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k) ≤
          (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / (3 * R l ^ 2)) :=
        (mul_le_mul_of_nonneg_left hmass_le1 (by positivity)).trans_eq (mul_one _)
      linarith only [hm, hrem,
        show (Real.pi ^ 2 / 2) * (1 - Real.pi ^ 2 / (3 * R l ^ 2)) *
            (∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k) =
            (Real.pi ^ 2 / 2) * (∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k) -
            (Real.pi ^ 2 / 2) * (Real.pi ^ 2 / (3 * R l ^ 2)) *
            (∑ ω0 : Ω0, E0.prob ω0 * ∑ k ∈ lowModes l K, fHatNormSq l (mBar ω0) k) by ring]
    have hm_pi := mul_le_mul_of_nonneg_left hmass_avg hpi2_nn
    linarith only [hm_pi, hprod_lb, hstep_gap, hlow, hD_rel]

theorem exists_nearby_good_sector {l sMin s0 : ℕ} {β d r δ : ℝ}
    (hβ : 2 ≤ β) (hd : 0 < d)
    (hsMin : 1 ≤ sMin) (hs0_ge : sMin ≤ s0) (hs0_le : 8 * s0 ≤ l + 3)
    (h_s0_d : (s0 : ℝ) * Real.sqrt d ≤ 1) (h_sMin_d : 16 ≤ (sMin : ℝ) ^ 5 * d)
    (hd_ge : (2 * (2 : ℝ) ^ ((3 : ℝ) / 2) * FerroThermalTraceUniformBound.ferroC) * β ^ (-(5 : ℝ) / 2) ≤ d)
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (hδ : 0 < δ) (hVδ : 4 / (V l : ℝ) ≤ δ ^ 2) :
    let M0 : ℕ := M_of d s0
    let D0_bd : ℝ := 3 * ((V l : ℝ) / (s0 : ℝ) ^ 3) * Real.log ((8 * M0 + 1 : ℕ) : ℝ)
    let D_err : ℝ := (D0_bd + 108 * β * (V l : ℝ) / ((s0 : ℝ) ^ 10 * d)) / (β * R l)
    let R_err : ℝ := R l * (30000000 * (sMin : ℝ) * d +
        4 * (7000000 * (s0 : ℝ) * Real.sqrt d * Real.sqrt (D0_bd / (β * (V l : ℝ))) +
          252000000000000 * Real.sqrt (d / β) / Real.sqrt (sMin : ℝ) +
          210000000 / (sMin : ℝ) ^ 4 +
          200000 / ((sMin : ℝ) ^ 8 * Real.sqrt d) +
          50000 / ((sMin : ℝ) ^ 9 * d)))
    let B_tot : ℝ := D_err + 90000000000 * (s0 : ℝ) ^ 2 * d + R_err + 14 * Real.sqrt D_err
    let η : ℝ := 2 * B_tot + 12000 / ((sMin : ℝ) ^ 8 * d)
    η ≤ 1 → helixCS * (Real.sqrt η + 1 / (V l : ℝ)) / δ ^ 4 ≤ 1 / 2 →
    ∃ q0 : ℕ, 2 * q0 ≤ V l ∧ |1 - 2 * (q0 : ℝ) / (V l : ℝ) - r| < δ ∧
      -Real.log (pr l β q0) / (β * R l) ≤
        (Real.pi ^ 2 / 2 * (1 - r ^ 2) + η + helixCE * Real.sqrt η + Real.log 2 / (β * R l)) /
          (1 - helixCS * (Real.sqrt η + 1 / (V l : ℝ)) / δ ^ 4) +
        Real.log ((V l : ℝ) + 1) / (β * R l) := by
  intro M0 D0_bd D_err R_err B_tot η hη1 hsmall
  have hβpos : 0 < β := by linarith only [hβ]
  have hVpos : (0 : ℝ) < V l := V_real_pos l
  have hRpos : 0 < R l := R_pos l
  have hE_gibbs : qExpR (gibbsState_H_R l β) (H_R l) ≤ (V l : ℝ) * d := by
    have hgb := gibbs_energy_uniform_bound l hβ (gibbsState_H_R_dens l β)
    rw [gibbsState_H_R_relEnt, mul_zero, zero_add] at hgb
    have hdiv : qExpR (gibbsState_H_R l β) (H_R l) / (V l : ℝ) ≤ d := hgb.trans hd_ge
    exact ((div_le_iff₀ hVpos).mp hdiv).trans_eq (mul_comm d (V l : ℝ))
  rcases exists_coarse_polarized_state hβpos hd hsMin hs0_ge hs0_le h_s0_d h_sMin_d hE_gibbs with
    ⟨σ, hσ, hσ_rel, hσ_pol⟩
  set mbar : Vec3 := fun a => (V l : ℝ)⁻¹ * ∑ x : X l, qExpR σ (sigma l x a)
  have hη_pos : 0 < η := by
    dsimp only [η, B_tot, R_err, D_err, D0_bd]
    have hlog : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
    positivity
  have hB_nn : 0 ≤ B_tot := by
    dsimp only [B_tot, R_err, D_err, D0_bd]
    have hlog : 0 ≤ Real.log ((8 * M0 + 1 : ℕ) : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ 8 * M0 + 1 by omega))
    positivity
  have hB_le_η : B_tot ≤ η := by dsimp only [η]; linarith only [hB_nn, show 0 ≤ 12000 / ((sMin : ℝ) ^ 8 * d) by positivity]
  let u : Vec3 := unitOfVec mbar
  have hu : vnormSq u = 1 := unitOfVec_vnormSq mbar
  rcases global_rot_to_e3 l hσ u hu β with ⟨γ, hγ, hγ_rel, hγ_q⟩
  have hγ_rel_bd : relEntGibbs hγ.hermitian (H_R_herm l) β ≤ η * β * R l := by
    rw [hγ_rel hγ]
    have h1 := (div_le_iff₀ (mul_pos hβpos hRpos)).mp (hσ_rel.trans hB_le_η)
    linarith only [h1]
  have hγ_pol_bd : (V l : ℝ)⁻¹ * ∑ x : X l, q_site l γ x e3Vec ≤ η := by
    simp_rw [hγ_q]
    have hq_avg : (V l : ℝ)⁻¹ * ∑ x : X l, q_site l σ x u = 1 - vdot u mbar := by
      simp_rw [q_site_eq_one_sub_vdot l hσ _ u]
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_X_eq_V, nsmul_eq_mul,
        mul_one, mul_sub, inv_mul_cancel₀ hVpos.ne']
      congr 1
      unfold vdot mbar
      rw [Finset.sum_comm, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← Finset.mul_sum]; ring
    rw [hq_avg]
    have hm_le1 : vnorm mbar ≤ 1 := by
      dsimp only [mbar]
      rw [vnorm_smul_vec, abs_of_nonneg (inv_nonneg.mpr hVpos.le)]
      have hs : vnorm (fun a => ∑ x : X l, qExpR σ (sigma l x a)) ≤ (V l : ℝ) := by
        refine (vnorm_finset_sum_le Finset.univ (fun x a => qExpR σ (sigma l x a))).trans ?_
        calc ∑ x : X l, vnorm (fun a => qExpR σ (sigma l x a))
            ≤ ∑ _x : X l, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
              have hsq : vnorm (fun a => qExpR σ (sigma l x a)) ^ 2 ≤ 1 := by
                rw [vnorm_sq]; exact qExpR_sigma_normSq_le_one l hσ x
              nlinarith only [hsq, vnorm_nonneg (fun a => qExpR σ (sigma l x a))]
          _ = (V l : ℝ) := by rw [Finset.sum_const, Finset.card_univ, card_X_eq_V, nsmul_eq_mul, mul_one]
      calc (V l : ℝ)⁻¹ * vnorm (fun a => ∑ x : X l, qExpR σ (sigma l x a))
          ≤ (V l : ℝ)⁻¹ * (V l : ℝ) := mul_le_mul_of_nonneg_left hs (inv_nonneg.mpr hVpos.le)
        _ = 1 := inv_mul_cancel₀ hVpos.ne'
    have hdot_eq : vdot u mbar = vnorm mbar := by
      dsimp only [u]; unfold unitOfVec
      by_cases h0 : vnorm mbar = 0
      · rw [if_pos h0, h0]
        have hmb0 : ∀ a, mbar a = 0 := fun a => by
          have := abs_coord_le_vnorm mbar a; rw [h0] at this; exact abs_eq_zero.mp (le_antisymm this (abs_nonneg _))
        unfold vdot; simp [hmb0]
      · rw [if_neg h0]; unfold vdot
        have hnum : ∑ a : Fin 3, mbar a / vnorm mbar * mbar a = vnormSq mbar / vnorm mbar := by
          unfold vnormSq vdot; rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun a _ => by ring
        rw [hnum, ← vnorm_sq, sq, mul_div_cancel_right₀ _ h0]
    rw [hdot_eq]
    have h12 : 1 - vnorm mbar ≤ 1 - vnormSq mbar := by
      rw [← vnorm_sq]; nlinarith only [hm_le1, vnorm_nonneg mbar]
    linarith only [h12, hσ_pol]
  exact exists_good_sector_of_polarized l (by linarith only [hβ]) hr0 hr1 hδ hη_pos hη1 hVδ hsmall hγ
    hγ_rel_bd hγ_pol_bd

end CaseBLower

end Conjectures.EdgePublic.FerroSpecifiedSpinLargeDeviation
