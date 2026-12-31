import Conjectures.TriangleLogSaving.Dc04.Fourier
import Conjectures.TriangleLogSaving.Dc04.AP
import Conjectures.TriangleLogSaving.Dc04.Crowd

open Finset Real
open scoped Classical ComplexConjugate
noncomputable section
namespace DR

private theorem chord (x : ℝ) : 4 * |x - round x| ≤ ‖e x - 1‖ := by
  have hz : e (round x) = 1 := by
    apply Complex.exp_eq_one_iff.mpr
    refine ⟨round x, ?_⟩
    push_cast
    ring
  have h : e x = e (x - round x) := by
    rw [sub_eq_add_neg, e_add, e_neg, hz, star_one, mul_one]
  rw [h, e, mul_comm _ Complex.I, Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  rw [show 2*π*(x-round x)/2 = π*(x-round x) by ring]
  have hb : |π*(x-round x)| ≤ π/2 := by
    rw [abs_mul, abs_of_pos Real.pi_pos]
    simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left (abs_sub_round x) Real.pi_pos.le
  have hh := Real.mul_abs_le_abs_sin hb
  rw [abs_mul, abs_of_pos Real.pi_pos, ← mul_assoc, div_mul_cancel₀ _ Real.pi_pos.ne'] at hh
  linarith

private theorem geob {P : ℕ} (x W : ℝ)
    (hx : W ≤ |x - round x| * P) :
    ‖∑ p ∈ range P, e (x*p)‖ * W ≤ P := by
  have hh : (∑ p ∈ range P, e (x*p)) * (e x - 1) = e x ^ P - 1 := by
    have hpow (p : ℕ) : e (x*p) = e x ^ p := by
      unfold e
      rw [← Complex.exp_nat_mul]
      push_cast
      congr 1
      ring
    simp_rw [hpow]
    exact geom_sum_mul _ _
  have hd := norm_sub_le (e x ^ P) 1
  rw [← hh, norm_mul, norm_pow, norm_e, one_pow, norm_one] at hd
  have hf := mul_le_mul_of_nonneg_left (chord x) (norm_nonneg (∑ p ∈ range P, e (x*p)))
  apply le_trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  rw [← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) (by nlinarith [hf.trans hd])

private theorem expandB (P l u : ℕ) (a : ℝ) :
    (∑ p ∈ range P, ‖block l u (a*p)‖^2) ≤
    ∑ x ∈ Ico l u, ∑ y ∈ Ico l u, |wt x| * |wt y| *
      ‖∑ p ∈ range P, e ((a*x-a*y)*p)‖ := by
  let g (x y : ℕ) := ((wt x : ℂ) * wt y) * ∑ p ∈ range P, e ((a*x-a*y)*p)
  have he : ((∑ p ∈ range P, ‖block l u (a*p)‖^2 : ℝ) : ℂ) =
      ∑ x ∈ Ico l u, ∑ y ∈ Ico l u, g x y := by
    simp only [Complex.ofReal_sum, Complex.sq_norm, ← Complex.mul_conj, block, map_sum,
      map_mul, Complex.conj_ofReal, sum_mul, mul_sum]
    rw [sum_comm]
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun y _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    unfold g
    rw [mul_sum]
    refine sum_congr rfl fun p _ => ?_
    rw [show (a*x-a*y)*(p:ℝ) = a*p*x + -(a*p*y) by ring, e_add, e_neg, Complex.star_def]
    ring
  apply le_trans (le_abs_self _)
  rw [← Real.norm_eq_abs, ← Complex.norm_real, he]
  apply le_trans (norm_sum_le _ _)
  refine sum_le_sum fun x _ => (norm_sum_le _ _).trans ?_
  simp only [g, norm_mul, Complex.norm_real, Real.norm_eq_abs, le_refl]

private theorem avoid {x y B P : ℕ} {a W : ℝ} (hx : x ≤ B) (hy : y ≤ B)
    (D : Finset ℕ) (hd : ∀ d ∈ Icc 1 B, ∀ z : ℤ, |a*d-z| * P ≤ W → d ∈ D)
    (hb : y ∉ insert x ((D.image (x + ·)) ∪ (D.image (x - ·)))) :
    W ≤ |a*x-a*y - round (a*x-a*y)| * P := by
  by_contra! hh
  apply hb
  let z := round (a*x-a*y)
  rcases lt_trichotomy x y with h|h|h
  · apply mem_insert_of_mem
    apply mem_union_left
    apply mem_image.mpr
    refine ⟨y-x, hd _ (mem_Icc.mpr ⟨by omega, by omega⟩) (-z) ?_, by omega⟩
    rw [Nat.cast_sub h.le, Int.cast_neg, show a*((y:ℝ)-x) - -↑z = -(a*x-a*y-z) by ring,
      abs_neg]
    exact hh.le
  · exact mem_insert.mpr (Or.inl h.symm)
  · apply mem_insert_of_mem
    apply mem_union_right
    apply mem_image.mpr
    refine ⟨x-y, hd _ (mem_Icc.mpr ⟨by omega, by omega⟩) z ?_, by omega⟩
    rw [Nat.cast_sub h.le, mul_sub]
    exact hh.le

private theorem rowB {x l u T B P : ℕ} {a W R : ℝ} (h : Scale T B) (hx : x ≤ B)
    (hu : u ≤ B) (D : Finset ℕ) (hd : ∀ d ∈ Icc 1 B, ∀ z : ℤ, |a*d-z| * P ≤ W → d ∈ D)
    (hr : 0 ≤ R) (hw : R ≤ W) (hb : R ≤ B) (hc : D.card * R ≤ B) :
    (∑ y ∈ Ico l u, |wt x| * |wt y| * ‖∑ p ∈ range P, e ((a*x-a*y)*p)‖) * R ≤
      (T:ℝ)^2 * P * (4*B) := by
  let S := insert x ((D.image (x + ·)) ∪ (D.image (x - ·)))
  have hs : S.card ≤ 1 + (D.card + D.card) := by
    have hh := card_insert_le x ((D.image (x + ·)) ∪ (D.image (x - ·)))
    apply hh.trans
    rw [add_comm]
    exact Nat.add_le_add_left ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le)) _
  have hs' : (S.card:ℝ)*R ≤ 3*B := by
    have ht : (S.card:ℝ) ≤ 1 + (D.card + (D.card:ℝ)) := by exact_mod_cast hs
    linarith [mul_le_mul_of_nonneg_right ht hr]
  have hI : ((Ico l u).card:ℝ) ≤ B := by exact_mod_cast (by rw [Nat.card_Ico]; omega : (Ico l u).card ≤ B)
  calc
    _ ≤ ∑ y ∈ Ico l u, (T:ℝ)^2 * P * (1 + if y ∈ S then R else 0) := by
      rw [sum_mul]
      refine sum_le_sum fun y hy => ?_
      have hy' := (mem_Ico.mp hy).2.le.trans hu
      have hw' : |wt x| * |wt y| ≤ (T:ℝ)^2 := by
        rw [sq]
        exact mul_le_mul (wt_bound h hx) (wt_bound h hy') (abs_nonneg _) (by positivity)
      rw [mul_assoc, mul_assoc ((T:ℝ)^2)]
      apply mul_le_mul hw' _ (by positivity) (by positivity)
      split
      next =>
        have hn : ‖∑ p ∈ range P, e ((a*x-a*y)*p)‖ ≤ P := by
          apply (norm_sum_le _ _).trans
          simp [norm_e]
        exact mul_le_mul hn (by linarith) hr (by positivity)
      next hyS =>
        rw [add_zero, mul_one]
        exact geob _ _ (hw.trans (avoid hx hy' D hd hyS))
    _ ≤ _ := by
      rw [← mul_sum, sum_add_distrib, ← sum_filter, sum_const, sum_const, nsmul_eq_mul,
        nsmul_eq_mul, mul_one]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      have he : (((Ico l u).filter (· ∈ S)).card:ℝ) ≤ S.card := by
        exact_mod_cast card_le_card (show (Ico l u).filter (· ∈ S) ⊆ S from
          fun _ hy => (mem_filter.mp hy).2)
      linarith [mul_le_mul_of_nonneg_right he hr]

private theorem finishB {T B P : ℕ} {V : ℝ} (h : Scale T B)
    (hv : V * (T:ℝ)^90 ≤ (B:ℝ) * ((T:ℝ)^2 * P * (4*B))) :
    V * (T:ℝ)^84 ≤ (P:ℝ)*(B:ℝ)^2 := by
  have ht := h.pos
  have hg : (4:ℝ) ≤ (T:ℝ)^4 :=
    le_trans (by linarith [h.huge]) (le_self_pow₀ h.one (by decide))
  apply le_of_mul_le_mul_right _ (show 0 < (T:ℝ)^6 by positivity)
  calc
    _ = V * (T:ℝ)^90 := by rw [mul_assoc, ← pow_add]
    _ ≤ _ := hv
    _ = (P:ℝ)*B^2*T^2*4 := by ring
    _ ≤ (P:ℝ)*B^2*T^2*T^4 := mul_le_mul_of_nonneg_left hg (by positivity)
    _ = _ := by ring

theorem minor {T M P B : ℕ} (h : Okay T M P B) {a : ℝ} (ha : ¬near M a (T^400))
    (l u : ℕ) (hu : u ≤ B) :
    (∑ p ∈ range P, ‖block l u (a*p)‖^2) * (T:ℝ)^84 ≤ (P:ℝ)*(B:ℝ)^2 := by
  have hb := h.2.2.1
  let D := (Icc 1 B).filter fun (d : ℕ) => ∃ z : ℤ, |a*d-z| * P ≤ (T:ℝ)^100
  have hc : (D.card:ℝ) * (T:ℝ)^90 ≤ B := crowd h ha
  apply finishB hb
  apply (mul_le_mul_of_nonneg_right (expandB P l u a) (by positivity : 0 ≤ (T:ℝ)^90)).trans
  rw [sum_mul]
  apply le_trans (b := ∑ _x ∈ Ico l u, (T:ℝ)^2 * P * (4*B))
  · refine sum_le_sum fun x hx => rowB (R := (T:ℝ)^90) (P := P) (a := a) (W := (T:ℝ)^100) hb
      ((mem_Ico.mp hx).2.le.trans hu) hu D ?_ (by positivity)
      (pow_le_pow_right₀ hb.one (by decide)) (hb.more (by decide)) hc
    exact fun d hd z hz => mem_filter.mpr ⟨hd, z, hz⟩
  · rw [sum_const, nsmul_eq_mul]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact_mod_cast (by rw [Nat.card_Ico]; omega : (Ico l u).card ≤ B)

end DR
