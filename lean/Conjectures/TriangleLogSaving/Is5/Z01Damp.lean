import Conjectures.TriangleLogSaving.Is2.Z19Link

section PartDamp
noncomputable section
namespace Swing
open Shape Extend BH04 Finset Set MeasureTheory
open scoped Classical

def Damp (s C : ℝ) (f : AF) :=
  ∀ x : ℝ, 0 ≤ x → |scanAF true f ⌊x⌋₊| ≤ C*x^s
def w (s : ℝ) (n : ℕ) := (n:ℝ)^(-s)
def cost (s : ℝ) := (1-w s 2)⁻¹

variable {s C x : ℝ} {n : ℕ} {f : AF}
lemma w_pos (hs : 0 < s) (hn : 2 ≤ n) : 0 < w s n :=
  Real.rpow_pos_of_pos (by positivity) _
lemma w_small (hs : 0 < s) (hn : 2 ≤ n) : w s n < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hn) (neg_neg_of_pos hs)
lemma w_mono (hs : 0 < s) {i : ℕ} (hi : 1 ≤ i) (hle : i ≤ n) : w s n ≤ w s i :=
  Real.rpow_le_rpow_of_nonpos (by positivity) (Nat.cast_le.mpr hle) (neg_nonpos.mpr hs.le)
lemma cost_pos (hs : 0 < s) : 0 < cost s :=
  inv_pos.mpr (sub_pos.mpr (w_small hs le_rfl))
lemma w_add (hn : 2 ≤ n) (hx : 0 ≤ x) (s : ℝ) : (x/n)^s = w s n * x^s := by
  rw [w,Real.div_rpow hx (Nat.cast_nonneg _),Real.rpow_neg (Nat.cast_nonneg _),div_eq_mul_inv,
    mul_comm]
lemma cap_factor (hs : 0 < s) (hn : 2 ≤ n) :
    1 / (1 - w s n) ≤ Real.exp (cost s * w s n) := by
  have hh := sub_pos.mpr (w_small hs hn)
  have hu : (1 - w s n)⁻¹ ≤ cost s := by
    unfold cost
    rw [←one_div,←one_div]
    exact one_div_le_one_div_of_le (sub_pos.mpr (w_small hs le_rfl))
      (sub_le_sub_left (w_mono hs (by decide) hn) 1)
  apply le_trans _ (Real.add_one_le_exp _)
  rw [show 1/(1-w s n) = (1-w s n)⁻¹*w s n+1 by field_simp;ring]
  exact add_le_add (mul_le_mul_of_nonneg_right hu (w_pos hs hn).le) le_rfl

lemma damp_one (hs : 0 < s) : Damp s 1 1 := by
  intro x hx
  rcases lt_or_ge x 1 with hu|hu
  · rw [Nat.floor_eq_zero.mpr hu,scan_zero,abs_zero];positivity
  have hm : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hu)
  simpa only [scan_one,answer_true hm,abs_one,one_mul] using (Real.one_le_rpow hu hs.le)

lemma Damp.raise (h : Damp s C f) {D : ℝ} (hle : C ≤ D) : Damp s D f :=
  fun x hx => (h _ hx).trans (mul_le_mul_of_nonneg_right hle (Real.rpow_nonneg hx _))

lemma Damp.remove (h : Damp s C f) (hs : 0 < s) (hc : 0 < C) (hn : 2 ≤ n) :
    Damp s (C / (1-w s n)) (muAF n * f) := by
  intro x hx
  rw [scan_remove _ hn,←Nat.floor_div_natCast]
  apply (abs_sub ..).trans
  apply (add_le_add (h x hx) (h _ (by positivity))).trans
  rw [w_add hn hx,←mul_assoc,←add_mul]
  apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx _)
  rw [le_div_iff₀ (sub_pos.mpr (w_small hs hn))]
  nlinarith [mul_nonneg hc.le (sq_nonneg (w s n))]
end Swing
end
end PartDamp

section PartFactors
noncomputable section
namespace Swing
open Shape Extend BH04 Finset
open scoped Classical
variable {s C : ℝ} {f : AF} {n : ℕ} {u : Finset ℕ}

lemma Damp.add (h : Damp s C f) (hs : 0 < s) (hc : 0 < C) (hn : 2 ≤ n) :
    Damp s (C / (1-w s n)) (geoAF n * f) := by
  have ht := sub_pos.mpr (w_small hs hn)
  have he : C / (1-w s n) = C + C/(1-w s n)*w s n := by field_simp;ring
  suffices ∀ m : ℕ, ∀ x : ℝ, 0 ≤ x → ⌊x⌋₊ ≤ m →
      |scanAF true (geoAF n*f) ⌊x⌋₊| ≤ C/(1-w s n)*x^s from fun x hx => this _ x hx le_rfl
  intro m
  induction m with
  | zero =>
    intro x hx hf
    rw [show ⌊x⌋₊ = 0 by omega,scan_zero,abs_zero];positivity
  | succ m ih =>
    intro x hx hf
    rcases lt_or_ge x 1 with hu|hu
    · rw [Nat.floor_eq_zero.mpr hu,scan_zero,abs_zero];positivity
    have h1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hu)
    have hm : ⌊x/(n:ℝ)⌋₊ ≤ m := by
      rw [Nat.floor_div_natCast]
      exact Nat.le_of_lt_succ ((Nat.div_lt_self h1 hn).trans_le hf)
    have hr := scan_remove true hn (geoAF n*f) ⌊x⌋₊
    rw [←mul_assoc,muAF_mul_geoAF hn,one_mul,←Nat.floor_div_natCast] at hr
    rw [eq_add_of_sub_eq hr.symm]
    apply (abs_add_le ..).trans
    apply (add_le_add (h x hx) (ih _ (by positivity) hm)).trans_eq
    rw [w_add hn hx,←mul_assoc,←add_mul,←he]

lemma Damp.change (h : Damp s C f) (hs : 0 < s) (hc : 0 < C) (hn : 2 ≤ n) :
    Damp s (C * Real.exp (cost s*w s n)) (changeAF n * f) := by
  have hh : Damp s (C/(1-w s n)) (changeAF n * f) := by
    rw [changeAF];split
    · exact h.remove hs hc hn
    · exact h.add hs hc hn
  apply hh.raise
  rw [div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (cap_factor hs hn) hc.le

lemma damp_finite (hs : 0 < s) (hu : ∀ n ∈ u, 2 ≤ n) :
    Damp s (Real.exp (cost s * ∑ n ∈ u, w s n)) (changes u) := by
  induction u using Finset.induction_on with
  | empty => simpa [changes] using damp_one hs
  | @insert n u hn ih =>
    have ht := ih (fun i hi => hu i (mem_insert_of_mem hi))
    rw [sum_insert hn,add_comm,mul_add,Real.exp_add,changes,prod_insert hn]
    exact ht.change hs (Real.exp_pos _) (hu n (mem_insert_self ..))

lemma finite_slow (hu : ∀ n ∈ u, 2 ≤ n) :
    Slow (Real.exp (cost thetaB * ∑ n ∈ u, w thetaB n)) (changes u) :=
  fun x hx => damp_finite thetaB_pos hu x (zero_le_one.trans hx)

lemma finite_value (hu : ∀ n ∈ u, 2 ≤ n) : 0 < value (changes u) := by
  induction u using Finset.induction_on with
  | empty =>
    have he := empty_value
    rw [empty_quotient] at he
    simp only [changes,prod_empty]
    exact pos_of_mul_pos_right (he.symm ▸ zero_lt_one) beta_pos.le
  | @insert n u hn ih =>
    have ht : ∀ i ∈ u, 2 ≤ i := fun i hi => hu i (mem_insert_of_mem hi)
    have hh := ih ht
    have hm := hu n (mem_insert_self ..)
    have he : changes (insert n u) = changeAF n * changes u := by rw [changes,prod_insert hn];rfl
    by_cases hp : n.Prime
    · rw [he,changeAF,if_pos hp,(finite_slow ht).remove hm]
      exact mul_pos (factor_pos hm) hh
    · have hw := (finite_slow hu).remove hm
      rw [he,changeAF,if_neg hp,←mul_assoc,muAF_mul_geoAF hm,one_mul] at hw
      rw [he,changeAF,if_neg hp]
      exact pos_of_mul_pos_right (hw ▸ hh) (factor_pos hm).le
end Swing
end
end PartFactors

section PartDiverge
noncomputable section
namespace Swing
open Shape Extend BH04 Set MeasureTheory Filter
open scoped Classical Topology
variable {s C : ℝ} {R : ℕ → Bool} {f : AF}

lemma Damp.major (h : Damp s C f) {x : ℝ} (hx : 1 ≤ x) :
    ‖weightAF f x‖ ≤ C * x^(s+(-beta-1)) := by
  have hp := zero_lt_one.trans_le hx
  rw [weightAF,Real.norm_eq_abs,abs_mul,abs_of_pos (Real.rpow_pos_of_pos hp _),
    Real.rpow_add hp,←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h x hp.le) (by positivity)

theorem exceed (hv : value (quotient R) < 0) (hs : 0 < s) (hb : s < beta) (A : ℝ) :
    ∃ N, A < ∑ n ∈ sectionAt R N, w s n := by
  by_contra! hu
  let C := Real.exp (cost s * A)
  let g := fun k => changes (sectionAt R k)
  have hh (k : ℕ) (i : ℕ) (hi : i ∈ sectionAt R k) := (mem_section.mp hi).1
  have he (k : ℕ) : Damp s C (g k) :=
    (damp_finite hs (hh k)).raise
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hu k) (cost_pos hs).le))
  have hi : IntegrableOn (fun x : ℝ => C*x^(s+(-beta-1))) (Ici 1) :=
    ((integrableOn_Ioi_rpow_of_lt (by linarith : s+(-beta-1) < -1)
      (by norm_num : (0:ℝ) < 1)).congr_set_ae Ioi_ae_eq_Ici.symm).const_mul C
  have ht : Tendsto (fun k => value (g k)) atTop (𝓝 (value (quotient R))) := by
    simp_rw [value_set]
    refine tendsto_integral_of_dominated_convergence _ (fun k =>
      (weightAF_meas (g k)).aestronglyMeasurable.restrict) hi (fun k => ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ici] with x hx
      exact (he k).major hx
    · apply Eventually.of_forall
      intro x
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_ge_atTop ⌊x⌋₊] with k hk
      exact congrArg (fun t => t * x^(-beta-1)) ((local_quotient R k).scan true hk).symm
  exact hv.not_ge (ge_of_tendsto ht (Eventually.of_forall fun k => (finite_value (hh k)).le))
end Swing
end
end PartDiverge
