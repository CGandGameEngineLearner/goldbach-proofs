import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_010
import Conjectures.CenterManuscripts.BaysDagger.B_010
import Conjectures.CenterManuscripts.BaysDagger.B_010
import Conjectures.CenterManuscripts.BaysDagger.B_004
import Conjectures.CenterManuscripts.BaysDagger.B_010
import Conjectures.CenterManuscripts.BaysDagger.B_010
import Conjectures.CenterManuscripts.BaysDagger.B_010
import Conjectures.CenterManuscripts.BaysDagger.B_004

section BaysSec_126




 









































































 

public section

namespace Finsupp

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] {α β γ : Type*}








 


 
lemma exists_min_eq_iSup_apply {δ : Type*} [LinearOrder δ] (f : α → δ) {x : α →₀ K} (hx : x ≠ 0)
    (v : AbsoluteValue K ℝ) :
    ∃ i, v (x i) = (⨆ m : α, v (x m)) ∧ ∀ a, f a < f i → v (x a) < ⨆ m : α, v (x m) := by
  classical
  obtain ⟨i₁, hi₁⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hpos : 0 < ⨆ m : α, v (x m) :=
    lt_of_lt_of_le (v.pos (Finsupp.mem_support_iff.mp hi₁))
      (le_ciSup (bddAbove_range_apply x v) i₁)
  have hne : Nonempty x.support := ⟨⟨i₁, hi₁⟩⟩
  obtain ⟨i₀, hi₀⟩ : ∃ i : x.support, v (x i.val) = ⨆ i : x.support, v (x i.val) :=
    exists_eq_ciSup_of_finite
  have hSne : (x.support.filter fun m ↦ v (x m) = ⨆ m : α, v (x m)).Nonempty :=
    ⟨i₀.val, by simp [i₀.prop, hi₀, iSup_apply_eq_iSup_support x]⟩
  obtain ⟨i, hiS, hmin⟩ := Finset.exists_min_image _ f hSne
  refine ⟨i, (Finset.mem_filter.mp hiS).2, fun a ha ↦ ?_⟩
  rcases eq_or_lt_of_le (le_ciSup (bddAbove_range_apply x v) a) with h | h
  · refine absurd (hmin a (Finset.mem_filter.mpr ⟨?_, h⟩)) ha.not_ge
    refine Finsupp.mem_support_iff.mpr fun hc ↦ ?_
    rw [hc, map_zero] at h
    exact hpos.ne h
  · exact h







 

variable [AdmissibleAbsValues K]

private lemma bp126_prod_le_prod_of_forall {F G : AbsoluteValue K ℝ → ℝ} {C : ℝ}
    (hF : ∀ v, 0 ≤ F v) (hG : ∀ v, 0 ≤ G v)
    (harch : ∀ v ∈ archAbsVal (K := K), G v ≤ C * F v)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), G v = F v) :
    (archAbsVal.map G).prod * ∏ᶠ v : nonarchAbsVal (K := K), G v.val
      ≤ C ^ totalWeight K * ((archAbsVal.map F).prod * ∏ᶠ v : nonarchAbsVal (K := K), F v.val) := by
  have hfin : ∏ᶠ v : nonarchAbsVal (K := K), G v.val = ∏ᶠ v : nonarchAbsVal (K := K), F v.val :=
    finprod_congr fun v ↦ hnon v.val v.prop
  have harch' : (archAbsVal.map G).prod ≤ C ^ totalWeight K * (archAbsVal.map F).prod := by
    calc (archAbsVal.map G).prod
        ≤ (archAbsVal.map fun v ↦ C * F v).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ hG v) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod * (archAbsVal.map F).prod :=
          Multiset.prod_map_mul
      _ = C ^ totalWeight K * (archAbsVal.map F).prod := by
          rw [Multiset.map_const', Multiset.prod_replicate]
          rfl
  rw [hfin, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right harch' (finprod_nonneg fun v ↦ hF v.val)

omit [AdmissibleAbsValues K] in
private lemma bp126_iSup_fun_mul_eq (x : α →₀ K) (y : β →₀ K) (v : AbsoluteValue K ℝ) :
    (⨆ a : x.support × y.support, v (x a.1.val * y a.2.val))
      = (⨆ i : α, v (x i)) * ⨆ i : β, v (y i) := by
  rw [Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v (fun i : x.support ↦ x i.val)
    (fun i : y.support ↦ y i.val), ← iSup_apply_eq_iSup_support x v,
    ← iSup_apply_eq_iSup_support y v]

omit [AdmissibleAbsValues K] in
private lemma bp126_ne_zero_restrict {x : α →₀ K} (hx : x ≠ 0) : (fun i : x.support ↦ x i.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩

omit [AdmissibleAbsValues K] in
private lemma bp126_ne_zero_table {x : α →₀ K} {y : β →₀ K} (hx : x ≠ 0) (hy : y ≠ 0) :
    (fun a : x.support × y.support ↦ x a.1.val * y a.2.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  obtain ⟨j, hj⟩ := Finsupp.support_nonempty_iff.mpr hy
  exact Function.ne_iff.mpr ⟨⟨⟨i, hi⟩, ⟨j, hj⟩⟩,
    mul_ne_zero (Finsupp.mem_support_iff.mp hi) (Finsupp.mem_support_iff.mp hj)⟩




 
theorem mulHeight_le_of_forall_iSup_le {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K} {C : ℝ}
    (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ i : γ, v (z i)) ≤ C * ((⨆ i : α, v (x i)) * ⨆ i : β, v (y i)))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i : γ, v (z i)) = (⨆ i : α, v (x i)) * ⨆ i : β, v (y i)) :
    z.mulHeight ≤ C ^ totalWeight K * (x.mulHeight * y.mulHeight) := by
  have hzc : ⇑z ≠ 0 := fun h ↦ hz (DFunLike.coe_injective h)
  rw [← Finsupp.mulHeight_coe_eq z, Height.mulHeight_eq hzc, Finsupp.mulHeight, Finsupp.mulHeight,
    ← Height.mulHeight_fun_mul_eq (bp126_ne_zero_restrict hx) (bp126_ne_zero_restrict hy),
    Height.mulHeight_eq (bp126_ne_zero_table hx hy)]
  simp only [bp126_iSup_fun_mul_eq x y]
  exact bp126_prod_le_prod_of_forall
    (fun v ↦ mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _) harch hnon



 
theorem mulHeight_mul_mulHeight_le_of_forall_le_iSup {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {C : ℝ} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ i : α, v (x i)) * ⨆ i : β, v (y i)) ≤ C * ⨆ i : γ, v (z i))
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ i : γ, v (z i)) = (⨆ i : α, v (x i)) * ⨆ i : β, v (y i)) :
    x.mulHeight * y.mulHeight ≤ C ^ totalWeight K * z.mulHeight := by
  have hzc : ⇑z ≠ 0 := fun h ↦ hz (DFunLike.coe_injective h)
  rw [← Finsupp.mulHeight_coe_eq z, Height.mulHeight_eq hzc, Finsupp.mulHeight, Finsupp.mulHeight,
    ← Height.mulHeight_fun_mul_eq (bp126_ne_zero_restrict hx) (bp126_ne_zero_restrict hy),
    Height.mulHeight_eq (bp126_ne_zero_table hx hy)]
  simp only [bp126_iSup_fun_mul_eq x y]
  exact bp126_prod_le_prod_of_forall (fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _)
    (fun v ↦ mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _)) harch fun v hv ↦ (hnon v hv).symm

end Finsupp

namespace Polynomial

open Height AdmissibleAbsValues

section LocalFactor

variable {K : Type*} [Field K]






 

 
theorem iSup_coeff_eq_gaussNorm (v : AbsoluteValue K ℝ) (p : K[X]) :
    (⨆ n : ℕ, v (p.coeff n)) = p.gaussNorm v 1 := by
  rw [← Polynomial.gaussNorm_coe_powerSeries v p zero_le_one, PowerSeries.gaussNorm_eq]
  simp


 
theorem iSup_coeff_eq_iSup_fin (v : AbsoluteValue K ℝ) (p : K[X]) :
    (⨆ n : ℕ, v (p.coeff n)) = ⨆ i : Fin (p.natDegree + 1), v (p.coeff i.val) := by
  refine le_antisymm (Real.iSup_le (fun n ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun i ↦ le_ciSup (Finsupp.bddAbove_range_apply p.coeff v) i.val)
      (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  rcases le_or_gt n p.natDegree with h | h
  · exact Finite.le_ciSup_of_le (⟨n, Nat.lt_succ_of_le h⟩ : Fin (p.natDegree + 1)) le_rfl
  · rw [p.coeff_eq_zero_of_natDegree_lt h, map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _

 
theorem iSup_coeff_pos {v : AbsoluteValue K ℝ} {p : K[X]} (hp : p ≠ 0) :
    0 < ⨆ n : ℕ, v (p.coeff n) := by
  obtain ⟨n, hn⟩ := Polynomial.support_nonempty.mpr hp
  exact lt_of_lt_of_le (v.pos (Polynomial.mem_support_iff.mp hn))
    (le_ciSup (Finsupp.bddAbove_range_apply p.coeff v) n)




 
theorem iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (p q : K[X]) :
    (⨆ n : ℕ, v ((p * q).coeff n)) = (⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n) := by
  simp only [iSup_coeff_eq_gaussNorm]
  exact Polynomial.gaussNorm_mul hv one_pos p q

 
theorem log_iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {p q : K[X]}
    (hp : p ≠ 0) (hq : q ≠ 0) :
    Real.log (⨆ n : ℕ, v ((p * q).coeff n))
      = Real.log (⨆ n : ℕ, v (p.coeff n)) + Real.log (⨆ n : ℕ, v (q.coeff n)) := by
  rw [iSup_coeff_mul hv, Real.log_mul (iSup_coeff_pos hp).ne' (iSup_coeff_pos hq).ne']

end LocalFactor

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K]







 

omit [AdmissibleAbsValues K] in
private lemma bp126_coeff_ne_zero {p : K[X]} (hp : p ≠ 0) : p.coeff ≠ 0 :=
  Finsupp.support_nonempty_iff.mp (Polynomial.support_nonempty.mpr hp)




 
theorem mulHeight_mul_le_of_forall_iSup_le {p q : K[X]} {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ n : ℕ, v ((p * q).coeff n)) ≤ C * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n))) :
    (p * q).mulHeight ≤ C ^ totalWeight K * (p.mulHeight * q.mulHeight) := by
  have hCw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_mul, Polynomial.mulHeight_zero, one_mul]
    exact one_le_mul_of_one_le_of_one_le hCw q.one_le_mulHeight
  rcases eq_or_ne q 0 with rfl | hq
  · rw [mul_zero, Polynomial.mulHeight_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le hCw p.one_le_mulHeight
  exact Finsupp.mulHeight_le_of_forall_iSup_le (bp126_coeff_ne_zero hp) (bp126_coeff_ne_zero hq)
    (bp126_coeff_ne_zero (mul_ne_zero hp hq)) harch
    fun v hv ↦ iSup_coeff_mul (AdmissibleAbsValues.isNonarchimedean v hv) p q

 
theorem logHeight_mul_le_of_forall_iSup_le {p q : K[X]} {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ n : ℕ, v ((p * q).coeff n)) ≤ C * ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n))) :
    (p * q).logHeight ≤ totalWeight K * Real.log C + (p.logHeight + q.logHeight) := by
  have hC₀ : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one hC
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_pow, ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q),
    ← Real.log_mul (pow_ne_zero _ hC₀.ne')
      (mul_ne_zero (mulHeight_ne_zero p) (mulHeight_ne_zero q))]
  exact Real.log_le_log (mulHeight_pos _) (mulHeight_mul_le_of_forall_iSup_le hC harch)



 
theorem mulHeight_mul_mulHeight_le_of_forall_le_iSup {p q : K[X]} {C : ℝ} (hp : p ≠ 0)
    (hq : q ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) ≤ C * ⨆ n : ℕ, v ((p * q).coeff n)) :
    p.mulHeight * q.mulHeight ≤ C ^ totalWeight K * (p * q).mulHeight :=
  Finsupp.mulHeight_mul_mulHeight_le_of_forall_le_iSup (bp126_coeff_ne_zero hp) (bp126_coeff_ne_zero hq)
    (bp126_coeff_ne_zero (mul_ne_zero hp hq)) harch
    fun v hv ↦ iSup_coeff_mul (AdmissibleAbsValues.isNonarchimedean v hv) p q

 
theorem logHeight_add_logHeight_le_of_forall_le_iSup {p q : K[X]} {C : ℝ} (hC : 0 < C)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ n : ℕ, v (p.coeff n)) * ⨆ n : ℕ, v (q.coeff n)) ≤ C * ⨆ n : ℕ, v ((p * q).coeff n)) :
    p.logHeight + q.logHeight ≤ totalWeight K * Real.log C + (p * q).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_pow, ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q),
    ← Real.log_mul (pow_ne_zero _ hC.ne') (mulHeight_ne_zero (p * q))]
  exact Real.log_le_log (mul_pos (mulHeight_pos p) (mulHeight_pos q))
    (mulHeight_mul_mulHeight_le_of_forall_le_iSup hp hq harch)



 
theorem mulHeight_mul (h : totalWeight K = 0) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).mulHeight = p.mulHeight * q.mulHeight := by
  have harch : archAbsVal (K := K) = 0 := Multiset.card_eq_zero.mp h
  refine le_antisymm ?_ ?_
  · simpa [h] using mulHeight_mul_le_of_forall_iSup_le (C := 1) le_rfl (by simp [harch])
  · simpa [h] using
      mulHeight_mul_mulHeight_le_of_forall_le_iSup (C := 1) hp hq (by simp [harch])

 
theorem logHeight_mul (h : totalWeight K = 0) {p q : K[X]} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).logHeight = p.logHeight + q.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_mul h hp hq, Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q)]

end Heights

end Polynomial

namespace MvPolynomial

open Height AdmissibleAbsValues

section LocalFactor

variable {K : Type*} [Field K] {σ : Type*}








 

omit [Field K] in
private lemma bp126_coeff_ne_zero [CommSemiring K] {p : MvPolynomial σ K} (hp : p ≠ 0) :
    p.coeff ≠ 0 :=
  Finsupp.support_nonempty_iff.mp (MvPolynomial.support_nonempty.mpr hp)

 
theorem iSup_coeff_pos {v : AbsoluteValue K ℝ} {p : MvPolynomial σ K} (hp : p ≠ 0) :
    0 < ⨆ m : σ →₀ ℕ, v (p.coeff m) := by
  obtain ⟨m, hm⟩ := Finsupp.support_nonempty_iff.mpr (bp126_coeff_ne_zero hp)
  exact lt_of_lt_of_le (v.pos (Finsupp.mem_support_iff.mp hm))
    (le_ciSup (Finsupp.bddAbove_range_apply p.coeff v) m)

private lemma bp126_iSup_coeff_mul_le {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) := by
  classical
  have hbp := Finsupp.bddAbove_range_apply p.coeff v
  have hbq := Finsupp.bddAbove_range_apply q.coeff v
  have hnp : (0 : ℝ) ≤ ⨆ m : σ →₀ ℕ, v (p.coeff m) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hnq : (0 : ℝ) ≤ ⨆ m : σ →₀ ℕ, v (q.coeff m) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun m ↦ ?_) (by positivity)
  rw [MvPolynomial.coeff_mul]
  refine hv.apply_sum_le.trans (Real.iSup_le ?_ (by positivity))
  rintro ⟨⟨a, b⟩, hab⟩
  rw [map_mul]
  exact mul_le_mul (le_ciSup hbp a) (le_ciSup hbq b) (v.nonneg _) hnp

private lemma bp126_le_iSup_coeff_mul [LinearOrder σ] {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (⨆ m : σ →₀ ℕ, v (p.coeff m)) * (⨆ m : σ →₀ ℕ, v (q.coeff m))
      ≤ ⨆ m : σ →₀ ℕ, v ((p * q).coeff m) := by
  classical
  have hbp := Finsupp.bddAbove_range_apply p.coeff v
  have hbq := Finsupp.bddAbove_range_apply q.coeff v
  have hbpq := Finsupp.bddAbove_range_apply (p * q).coeff v
  obtain ⟨i, hi, hilt⟩ :=
    Finsupp.exists_min_eq_iSup_apply (toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) (bp126_coeff_ne_zero hp) v
  obtain ⟨j, hj, hjlt⟩ :=
    Finsupp.exists_min_eq_iSup_apply (toLex : (σ →₀ ℕ) → Lex (σ →₀ ℕ)) (bp126_coeff_ne_zero hq) v
  have key : v ((p * q).coeff (i + j)) = v (p.coeff i * q.coeff j) := by
    rw [MvPolynomial.coeff_mul]
    refine hv.apply_sum_eq_of_lt (fun x : (σ →₀ ℕ) × (σ →₀ ℕ) ↦ p.coeff x.1 * q.coeff x.2)
      v.map_neg (k := (i, j)) (Finset.HasAntidiagonal.mem_antidiagonal.mpr rfl) ?_
    rintro ⟨a, b⟩ hab hne
    have hsum : a + b = i + j := Finset.HasAntidiagonal.mem_antidiagonal.mp hab
    have hane : a ≠ i := by
      rintro rfl
      exact hne (by simp [add_left_cancel hsum])
    rw [map_mul, map_mul, hi, hj]
    rcases lt_or_gt_of_ne (fun h ↦ hane (toLex.injective h)) with h | h
    · exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (le_ciSup hbq b) (v.nonneg _))
        (mul_lt_mul_of_pos_right (hilt a h) (iSup_coeff_pos hq))
    · have hb : toLex b < toLex j := by
        have heq : toLex a + toLex b = toLex i + toLex j := by
          rw [← toLex_add, ← toLex_add, hsum]
        by_contra hcon
        exact absurd heq (ne_of_gt (add_lt_add_of_lt_of_le h (not_lt.mp hcon)))
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_ciSup hbp a) (v.nonneg _))
        (mul_lt_mul_of_pos_left (hjlt b hb) (iSup_coeff_pos hp))
  calc (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m)
      = v ((p * q).coeff (i + j)) := by rw [key, map_mul, hi, hj]
    _ ≤ ⨆ m : σ →₀ ℕ, v ((p * q).coeff m) := le_ciSup hbpq _




 
theorem iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (p q : MvPolynomial σ K) :
    (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      = (⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  rcases eq_or_ne q 0 with rfl | hq
  · simp
  classical
  let _ : LinearOrder σ := linearOrderOfSTO WellOrderingRel
  exact le_antisymm (bp126_iSup_coeff_mul_le hv p q) (bp126_le_iSup_coeff_mul hv hp hq)

 
theorem log_iSup_coeff_mul {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    Real.log (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      = Real.log (⨆ m : σ →₀ ℕ, v (p.coeff m)) + Real.log (⨆ m : σ →₀ ℕ, v (q.coeff m)) := by
  rw [iSup_coeff_mul hv, Real.log_mul (iSup_coeff_pos hp).ne' (iSup_coeff_pos hq).ne']

end LocalFactor

section Heights

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}

 
theorem mulHeight_mul_le_of_forall_iSup_le {p q : MvPolynomial σ K} {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ C * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m))) :
    (p * q).mulHeight ≤ C ^ totalWeight K * (p.mulHeight * q.mulHeight) := by
  have hCw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  rcases eq_or_ne p 0 with rfl | hp
  · rw [zero_mul, MvPolynomial.mulHeight_zero, one_mul]
    exact one_le_mul_of_one_le_of_one_le hCw q.one_le_mulHeight
  rcases eq_or_ne q 0 with rfl | hq
  · rw [mul_zero, MvPolynomial.mulHeight_zero, mul_one]
    exact one_le_mul_of_one_le_of_one_le hCw p.one_le_mulHeight
  exact Finsupp.mulHeight_le_of_forall_iSup_le (bp126_coeff_ne_zero hp) (bp126_coeff_ne_zero hq)
    (bp126_coeff_ne_zero (mul_ne_zero hp hq)) harch
    fun v hv ↦ iSup_coeff_mul (AdmissibleAbsValues.isNonarchimedean v hv) p q

 
theorem logHeight_mul_le_of_forall_iSup_le {p q : MvPolynomial σ K} {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ m : σ →₀ ℕ, v ((p * q).coeff m))
      ≤ C * ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m))) :
    (p * q).logHeight ≤ totalWeight K * Real.log C + (p.logHeight + q.logHeight) := by
  have hC₀ : (0 : ℝ) < C := lt_of_lt_of_le zero_lt_one hC
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_pow, ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q),
    ← Real.log_mul (pow_ne_zero _ hC₀.ne')
      (mul_ne_zero (mulHeight_ne_zero p) (mulHeight_ne_zero q))]
  exact Real.log_le_log (mulHeight_pos _) (mulHeight_mul_le_of_forall_iSup_le hC harch)

 
theorem mulHeight_mul_mulHeight_le_of_forall_le_iSup {p q : MvPolynomial σ K} {C : ℝ}
    (hp : p ≠ 0) (hq : q ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m))
        ≤ C * ⨆ m : σ →₀ ℕ, v ((p * q).coeff m)) :
    p.mulHeight * q.mulHeight ≤ C ^ totalWeight K * (p * q).mulHeight :=
  Finsupp.mulHeight_mul_mulHeight_le_of_forall_le_iSup (bp126_coeff_ne_zero hp) (bp126_coeff_ne_zero hq)
    (bp126_coeff_ne_zero (mul_ne_zero hp hq)) harch
    fun v hv ↦ iSup_coeff_mul (AdmissibleAbsValues.isNonarchimedean v hv) p q

 
theorem logHeight_add_logHeight_le_of_forall_le_iSup {p q : MvPolynomial σ K} {C : ℝ} (hC : 0 < C)
    (hp : p ≠ 0) (hq : q ≠ 0)
    (harch : ∀ v ∈ archAbsVal (K := K),
      ((⨆ m : σ →₀ ℕ, v (p.coeff m)) * ⨆ m : σ →₀ ℕ, v (q.coeff m))
        ≤ C * ⨆ m : σ →₀ ℕ, v ((p * q).coeff m)) :
    p.logHeight + q.logHeight ≤ totalWeight K * Real.log C + (p * q).logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    ← Real.log_pow, ← Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q),
    ← Real.log_mul (pow_ne_zero _ hC.ne') (mulHeight_ne_zero (p * q))]
  exact Real.log_le_log (mul_pos (mulHeight_pos p) (mulHeight_pos q))
    (mulHeight_mul_mulHeight_le_of_forall_le_iSup hp hq harch)

 
theorem mulHeight_mul (h : totalWeight K = 0) {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).mulHeight = p.mulHeight * q.mulHeight := by
  have harch : archAbsVal (K := K) = 0 := Multiset.card_eq_zero.mp h
  refine le_antisymm ?_ ?_
  · simpa [h] using mulHeight_mul_le_of_forall_iSup_le (C := 1) le_rfl (by simp [harch])
  · simpa [h] using
      mulHeight_mul_mulHeight_le_of_forall_le_iSup (C := 1) hp hq (by simp [harch])

 
theorem logHeight_mul (h : totalWeight K = 0) {p q : MvPolynomial σ K} (hp : p ≠ 0) (hq : q ≠ 0) :
    (p * q).logHeight = p.logHeight + q.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_mul h hp hq, Real.log_mul (mulHeight_ne_zero p) (mulHeight_ne_zero q)]

end Heights

end MvPolynomial







 

section Examples

open Height Polynomial


 
example : (⨆ n : ℕ, AbsoluteValue.abs (((X : ℝ[X]) + 1).coeff n)) = 1 := by
  refine le_antisymm (Real.iSup_le (fun n ↦ ?_) zero_le_one)
    (le_ciSup_of_le (Finsupp.bddAbove_range_apply _ _) 0 (by simp))
  match n with
  | 0 => simp
  | 1 => simp [coeff_one]
  | (k + 2) => simp [coeff_X, coeff_one]




 
example : (⨆ n : ℕ, AbsoluteValue.abs ((((X : ℝ[X]) + 1) ^ 2).coeff n)) = 2 := by
  have hexp : ((X : ℝ[X]) + 1) ^ 2 = X ^ 2 + C 2 * X + C 1 := by
    simp only [map_ofNat, map_one]; ring
  refine le_antisymm (Real.iSup_le (fun n ↦ ?_) zero_le_two)
    (le_ciSup_of_le (Finsupp.bddAbove_range_apply _ _) 1 (by simp [hexp, coeff_one]))
  match n with
  | 0 => simp [hexp]
  | 1 => simp [hexp, coeff_one]
  | 2 => simp [hexp, coeff_one]
  | (k + 3) => simp [hexp, coeff_one]




 
example : (0 : ℚ[X]).mulHeight * ((X : ℚ[X]) - C 100).mulHeight = 100 ∧
    ((0 : ℚ[X]) * ((X : ℚ[X]) - C 100)).mulHeight = 1 := by
  refine ⟨?_, by rw [zero_mul, Polynomial.mulHeight_zero]⟩
  rw [Polynomial.mulHeight_zero, one_mul, mulHeight_X_sub_C]
  simpa using Rat.mulHeight₁_natCast 100




 
example : (((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3)).mulHeight
    = ((X : ℚ[X]) - C 2).mulHeight * ((X : ℚ[X]) - C 3).mulHeight := by
  have hdeg : (((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3)).natDegree = 2 := by
    rw [natDegree_mul (X_sub_C_ne_zero 2) (X_sub_C_ne_zero 3), natDegree_X_sub_C,
      natDegree_X_sub_C]
  have hexp : ((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3) = X ^ 2 - C 5 * X + C 6 := by
    simp only [map_ofNat]; ring
  have hcoeff : (fun i : Fin 3 ↦ (((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3)).coeff i.val)
      = (Int.cast : ℤ → ℚ) ∘ (![6, -5, 1] : Fin 3 → ℤ) := by
    funext i
    fin_cases i <;> simp [hexp]
  have hcov : ∀ m ∈ (((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3)).coeff.support,
      m ∈ Set.range (Fin.val : Fin 3 → ℕ) := by
    intro m hm
    have hm2 : m ∈ (((X : ℚ[X]) - C 2) * ((X : ℚ[X]) - C 3)).support := hm
    have h1 := le_natDegree_of_mem_supp m hm2
    rw [hdeg] at h1
    exact ⟨⟨m, by omega⟩, rfl⟩
  have hsup : (⨆ i : Fin 3, |(![6, -5, 1] : Fin 3 → ℤ) i|) = 6 := by
    refine le_antisymm (ciSup_le fun i ↦ ?_) (Finite.le_ciSup_of_le 0 (by decide))
    fin_cases i <;> decide
  rw [Polynomial.mulHeight, Finsupp.mulHeight_eq_mulHeight_comp _ _ Fin.val_injective hcov,
    hcoeff, Rat.mulHeight_eq_max_abs_of_gcd_eq_one (by decide), hsup, mulHeight_X_sub_C,
    mulHeight_X_sub_C, show ((2 : ℚ)) = ((2 : ℕ) : ℚ) by norm_num,
    show ((3 : ℚ)) = ((3 : ℕ) : ℚ) by norm_num, Rat.mulHeight₁_natCast, Rat.mulHeight₁_natCast]
  norm_num


 
example {K : Type*} [Field K] [AdmissibleAbsValues K] (p : K[X]) {c : K} (hc : c ≠ 0) :
    (C c * p).mulHeight = (C c).mulHeight * p.mulHeight := by
  rw [mulHeight_C_mul p hc, mulHeight_C, one_mul]

end Examples
end
end BaysSec_126

section BaysSec_127




 

















































 

 public section

open Finsupp

noncomputable section

namespace MvPolynomial

 

section Monomials

variable {σ : Type*} [Fintype σ] {d : σ → ℕ}

 
def boxMonomial (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) : σ →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun j ↦ (I j : ℕ)

@[simp]
theorem boxMonomial_apply (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) (j : σ) :
    boxMonomial d I j = (I j : ℕ) := rfl

 
theorem boxMonomial_le (d : σ → ℕ) (I : ∀ j, Fin (d j + 1)) (j : σ) :
    boxMonomial d I j ≤ d j := by
  simpa using Nat.lt_succ_iff.mp (I j).isLt

 
theorem boxMonomial_injective : Function.Injective (boxMonomial d) := by
  intro I J h
  funext j
  exact Fin.ext (by simpa using congrFun (congrArg (⇑) h) j)

 
theorem exists_boxMonomial_eq {ν : σ →₀ ℕ} (h : ∀ j, ν j ≤ d j) :
    ∃ I : ∀ j, Fin (d j + 1), boxMonomial d I = ν := by
  refine ⟨fun j ↦ ⟨ν j, Nat.lt_succ_of_le (h j)⟩, ?_⟩
  ext j
  simp

 
theorem mem_range_boxMonomial_of_mem_support {R : Type*} [CommSemiring R] {P : MvPolynomial σ R}
    (hP : ∀ j, P.degreeOf j ≤ d j) {ν : σ →₀ ℕ} (hν : ν ∈ P.support) :
    ν ∈ Set.range (boxMonomial d) :=
  exists_boxMonomial_eq fun j ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)

omit [Fintype σ] in


 
theorem hasseDeriv_eq_zero_of_lt {R : Type*} [CommSemiring R] {P : MvPolynomial σ R} {j : σ}
    {μ : σ →₀ ℕ} (h : P.degreeOf j < μ j) : hasseDeriv μ P = 0 := by
  classical
  rw [hasseDeriv_apply]
  refine Finset.sum_eq_zero fun m hm ↦ ?_
  have hmj : m j < μ j := lt_of_le_of_lt (degreeOf_le_iff.mp le_rfl m hm) h
  rw [prod_choose_eq_zero (fun hle ↦ absurd (hle j) (by omega))]
  simp

end Monomials

 

section OfBox

variable {σ : Type*} [Fintype σ] [DecidableEq σ] {K : Type*} [Field K] {d : σ → ℕ}

 
def ofBox (d : σ → ℕ) : ((∀ j, Fin (d j + 1)) → K) →ₗ[K] MvPolynomial σ K :=
  ∑ I : (∀ j, Fin (d j + 1)), (monomial (boxMonomial d I)).comp (LinearMap.proj I)

 
theorem ofBox_apply (x : (∀ j, Fin (d j + 1)) → K) :
    ofBox d x = ∑ I : (∀ j, Fin (d j + 1)), monomial (boxMonomial d I) (x I) := by
  simp [ofBox, LinearMap.sum_apply]

@[simp]
theorem coeff_ofBox (x : (∀ j, Fin (d j + 1)) → K) (I : ∀ j, Fin (d j + 1)) :
    (ofBox d x).coeff (boxMonomial d I) = x I := by
  classical
  rw [ofBox_apply, MvPolynomial.coeff_sum, Finset.sum_eq_single I ?_ (by simp)]
  · simp [coeff_monomial]
  · intro J _ hJ
    rw [coeff_monomial]
    exact ite_eq_right fun h ↦ absurd (boxMonomial_injective h) hJ

 
theorem coeff_ofBox_of_not_le (x : (∀ j, Fin (d j + 1)) → K) {ν : σ →₀ ℕ}
    (hν : ¬ ∀ j, ν j ≤ d j) : (ofBox d x).coeff ν = 0 := by
  classical
  rw [ofBox_apply, MvPolynomial.coeff_sum]
  refine Finset.sum_eq_zero fun I _ ↦ ?_
  have hne : boxMonomial d I ≠ ν := fun h ↦ hν (h ▸ boxMonomial_le d I)
  simp [coeff_monomial, hne]

 
theorem degreeOf_ofBox_le (x : (∀ j, Fin (d j + 1)) → K) (j : σ) :
    (ofBox d x).degreeOf j ≤ d j := by
  rw [degreeOf_le_iff]
  intro ν hν
  by_contra h
  exact (mem_support_iff.mp hν) (coeff_ofBox_of_not_le x fun hle ↦ h (hle j))


 
theorem ofBox_coeff (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    ofBox d (fun I ↦ P.coeff (boxMonomial d I)) = P := by
  refine MvPolynomial.ext _ _ fun ν ↦ ?_
  by_cases hν : ∀ j, ν j ≤ d j
  · obtain ⟨I, rfl⟩ := exists_boxMonomial_eq hν
    exact coeff_ofBox _ I
  · rw [coeff_ofBox_of_not_le _ hν]
    by_contra h
    exact hν fun j ↦
      le_trans (degreeOf_le_iff.mp le_rfl ν (mem_support_iff.mpr (Ne.symm h))) (hP j)

 
theorem ofBox_injective : Function.Injective (ofBox (K := K) (σ := σ) d) := by
  intro x y h
  funext I
  rw [← coeff_ofBox x I, h, coeff_ofBox]

end OfBox

 

section Row

variable {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R]



 
def hasseDerivRow (d : σ → ℕ) (α : σ → R) (μ : σ →₀ ℕ) : (∀ j, Fin (d j + 1)) → R :=
  fun I ↦ ((μ.prod fun j k ↦ (I j : ℕ).choose k : ℕ) : R) * ∏ j, α j ^ ((I j : ℕ) - μ j)


 
theorem hasseDerivRow_eq_prod (d : σ → ℕ) (α : σ → R) (μ : σ →₀ ℕ) (I : ∀ j, Fin (d j + 1)) :
    hasseDerivRow d α μ I
      = ∏ j, (((I j : ℕ).choose (μ j) : ℕ) : R) * α j ^ ((I j : ℕ) - μ j) := by
  classical
  rw [hasseDerivRow, Finset.prod_mul_distrib]
  congr 1
  rw [← Nat.cast_prod]
  congr 1
  exact Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (by simp)

end Row

 

section Height

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [Height.AdmissibleAbsValues K]
  {d : σ → ℕ}


 
theorem mulHeight_eq_mulHeight_coeff_box (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    P.mulHeight = Height.mulHeight fun I : (∀ j, Fin (d j + 1)) ↦ P.coeff (boxMonomial d I) :=
  Finsupp.mulHeight_eq_mulHeight_comp _ (boxMonomial d) boxMonomial_injective
    fun _ ha ↦ mem_range_boxMonomial_of_mem_support hP ha

end Height

section Absolute

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K] [NumberField K] {d : σ → ℕ}



 
theorem absMulHeight_coeff_box (P : MvPolynomial σ K) (hP : ∀ j, P.degreeOf j ≤ d j) :
    NumberField.absMulHeight (fun I : (∀ j, Fin (d j + 1)) ↦ P.coeff (boxMonomial d I))
      = P.mulHeight ^ ((Module.finrank ℚ K : ℝ))⁻¹ := by
  rw [NumberField.absMulHeight_eq, mulHeight_eq_mulHeight_coeff_box P hP]

end Absolute

 

section Acceptance


 
example {σ : Type*} [Fintype σ] [DecidableEq σ] (d : σ → ℕ) :
    Fintype.card (∀ j, Fin (d j + 1)) = ∏ j, (d j + 1) := by simp


 
example {σ : Type*} [Fintype σ] {R : Type*} [CommSemiring R] (d : σ → ℕ) (α : σ → R)
    (I : ∀ j, Fin (d j + 1)) : hasseDerivRow d α 0 I = ∏ j, α j ^ (I j : ℕ) := by
  simp [hasseDerivRow]


 
example : hasseDeriv (Finsupp.single (0 : Fin 1) 1) (X 0 : MvPolynomial (Fin 1) ℚ) = 1 := by
  rw [X, hasseDeriv_monomial]
  simp

end Acceptance

end MvPolynomial

end
end
end BaysSec_127

section BaysSec_128




 





































































 

 public section

noncomputable section

namespace Finsupp

open Height

variable {K : Type*} [Field K] {α β γ : Type*}







 

 
theorem restrict_ne_zero {x : α →₀ K} (hx : x ≠ 0) : (fun i : x.support ↦ x i.val) ≠ 0 := by
  obtain ⟨i, hi⟩ := Finsupp.support_nonempty_iff.mpr hx
  exact Function.ne_iff.mpr ⟨⟨i, hi⟩, Finsupp.mem_support_iff.mp hi⟩



 
theorem iSup_apply_eq_iSup_mul_iSup {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K} {e : α × β → γ}
    (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2) (hzero : ∀ c, c ∉ Set.range e → z c = 0)
    (v : AbsoluteValue K ℝ) :
    (⨆ c : γ, v (z c)) = (⨆ a : α, v (x a)) * ⨆ b : β, v (y b) := by
  have hx0 : (0 : ℝ) ≤ ⨆ a : α, v (x a) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hy0 : (0 : ℝ) ≤ ⨆ b : β, v (y b) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine le_antisymm (Real.iSup_le (fun c ↦ ?_) (by positivity)) ?_
  · rcases em (c ∈ Set.range e) with ⟨p, rfl⟩ | hc
    · rw [hmul p, map_mul]
      exact mul_le_mul (le_ciSup (bddAbove_range_apply x v) p.1)
        (le_ciSup (bddAbove_range_apply y v) p.2) (v.nonneg _) hx0
    · rw [hzero c hc, map_zero]
      positivity
  · rw [iSup_apply_eq_iSup_support x v, iSup_apply_eq_iSup_support y v,
      ← Real.iSup_fun_mul_eq_iSup_mul_iSup_of_nonneg v (fun i : x.support ↦ x i.val)
        (fun i : y.support ↦ y i.val)]
    refine Real.iSup_le (fun p ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
    rw [← hmul (p.1.val, p.2.val)]
    exact le_ciSup (bddAbove_range_apply z v) _

variable [AdmissibleAbsValues K]



 
theorem mulHeight_eq_mulHeight_mul_mulHeight {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {e : α × β → γ} (he : Function.Injective e) (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2)
    (hzero : ∀ c, c ∉ Set.range e → z c = 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    z.mulHeight = x.mulHeight * y.mulHeight := by
  have hinj : Function.Injective fun p : x.support × y.support ↦ e (p.1.val, p.2.val) := by
    intro p q h
    have h' := he h
    exact Prod.ext (Subtype.ext (congrArg Prod.fst h')) (Subtype.ext (congrArg Prod.snd h'))
  have hcov : ∀ c ∈ z.support,
      c ∈ Set.range fun p : x.support × y.support ↦ e (p.1.val, p.2.val) := by
    intro c hc
    have hc' : z c ≠ 0 := Finsupp.mem_support_iff.mp hc
    obtain ⟨p, rfl⟩ : c ∈ Set.range e := by
      by_contra h
      exact hc' (hzero c h)
    rw [hmul p] at hc'
    exact ⟨⟨⟨p.1, mem_support_iff.mpr (left_ne_zero_of_mul hc')⟩,
      ⟨p.2, mem_support_iff.mpr (right_ne_zero_of_mul hc')⟩⟩, rfl⟩
  have h1 : z.mulHeight
      = Height.mulHeight fun p : x.support × y.support ↦ z (e (p.1.val, p.2.val)) :=
    mulHeight_eq_mulHeight_comp z _ hinj hcov
  have h2 : (fun p : x.support × y.support ↦ z (e (p.1.val, p.2.val)))
      = fun p : x.support × y.support ↦ x p.1.val * y p.2.val :=
    funext fun p ↦ hmul _
  have h3 : Height.mulHeight (fun p : x.support × y.support ↦ x p.1.val * y p.2.val)
      = Height.mulHeight (fun i : x.support ↦ x i.val)
        * Height.mulHeight (fun i : y.support ↦ y i.val) :=
    Height.mulHeight_fun_mul_eq (restrict_ne_zero hx) (restrict_ne_zero hy)
  rw [h1, h2, h3, ← mulHeight_eq_mulHeight_subtype x (Finset.Subset.refl _),
    ← mulHeight_eq_mulHeight_subtype y (Finset.Subset.refl _)]

 
theorem logHeight_eq_logHeight_add_logHeight {x : α →₀ K} {y : β →₀ K} {z : γ →₀ K}
    {e : α × β → γ} (he : Function.Injective e) (hmul : ∀ p : α × β, z (e p) = x p.1 * y p.2)
    (hzero : ∀ c, c ∉ Set.range e → z c = 0) (hx : x ≠ 0) (hy : y ≠ 0) :
    z.logHeight = x.logHeight + y.logHeight := by
  rw [logHeight_eq, logHeight_eq, logHeight_eq,
    mulHeight_eq_mulHeight_mul_mulHeight he hmul hzero hx hy,
    Real.log_mul (mulHeight_ne_zero x) (mulHeight_ne_zero y)]

end Finsupp

namespace Finsupp

variable {M : Type*} [AddCommMonoid M] {α β : Type*}

 
theorem mapDomain_inl_apply_inr (m : α →₀ M) (b : β) :
    Finsupp.mapDomain (Sum.inl : α → α ⊕ β) m (Sum.inr b) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨a, ha⟩; simp at ha)

 
theorem mapDomain_inr_apply_inl (n : β →₀ M) (a : α) :
    Finsupp.mapDomain (Sum.inr : β → α ⊕ β) n (Sum.inl a) = 0 :=
  Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨b, hb⟩; simp at hb)



 
theorem sumElim_eq_mapDomain_add (m : α →₀ M) (n : β →₀ M) :
    Finsupp.sumElim m n
      = Finsupp.mapDomain (Sum.inl : α → α ⊕ β) m + Finsupp.mapDomain (Sum.inr : β → α ⊕ β) n := by
  ext c
  cases c with
  | inl a =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inl_injective,
        mapDomain_inr_apply_inl, add_zero]
      rfl
  | inr b =>
      rw [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective Sum.inr_injective,
        mapDomain_inl_apply_inr, zero_add]
      rfl

 
theorem sumElim_inj {m m' : α →₀ M} {n n' : β →₀ M}
    (h : Finsupp.sumElim m n = Finsupp.sumElim m' n') : m = m' ∧ n = n' :=
  ⟨by ext a; exact congrArg (fun t : α ⊕ β →₀ M ↦ t (Sum.inl a)) h,
    by ext b; exact congrArg (fun t : α ⊕ β →₀ M ↦ t (Sum.inr b)) h⟩

 
theorem sumElim_injective :
    Function.Injective fun p : (α →₀ M) × (β →₀ M) ↦ Finsupp.sumElim p.1 p.2 :=
  fun _ _ h ↦ Prod.ext (sumElim_inj h).1 (sumElim_inj h).2

 
theorem sumElim_surjective :
    Function.Surjective fun p : (α →₀ M) × (β →₀ M) ↦ Finsupp.sumElim p.1 p.2 := by
  intro k
  refine ⟨⟨k.comapDomain Sum.inl Sum.inl_injective.injOn,
    k.comapDomain Sum.inr Sum.inr_injective.injOn⟩, ?_⟩
  ext c
  cases c <;> simp

end Finsupp

namespace MvPolynomial

open Height

variable {σ τ υ : Type*}

section Coeff

variable {R : Type*} [CommSemiring R]



 
theorem coeff_sumElim_rename_mul_rename (f : MvPolynomial σ R) (g : MvPolynomial τ R)
    (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (rename Sum.inl f * rename Sum.inr g).coeff (Finsupp.sumElim m n) = f.coeff m * g.coeff n := by
  classical
  have hsum : Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) m
      + Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) n = Finsupp.sumElim m n :=
    (Finsupp.sumElim_eq_mapDomain_add m n).symm
  have key : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal (Finsupp.sumElim m n),
      p ≠ (Finsupp.mapDomain (Sum.inl : σ → σ ⊕ τ) m,
        Finsupp.mapDomain (Sum.inr : τ → σ ⊕ τ) n) →
      (rename Sum.inl f).coeff p.1 * (rename Sum.inr g).coeff p.2 = 0 := by
    intro p hp hne
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    by_contra hc
    obtain ⟨u, hu, -⟩ := coeff_rename_ne_zero (Sum.inl : σ → σ ⊕ τ) f p.1 (left_ne_zero_of_mul hc)
    obtain ⟨w, hw, -⟩ := coeff_rename_ne_zero (Sum.inr : τ → σ ⊕ τ) g p.2 (right_ne_zero_of_mul hc)
    rw [← hu, ← hw, ← Finsupp.sumElim_eq_mapDomain_add] at hp
    obtain ⟨rfl, rfl⟩ := Finsupp.sumElim_inj hp
    exact hne (Prod.ext hu.symm hw.symm)
  rw [coeff_mul, Finset.sum_eq_single_of_mem
      (f := fun p : (σ ⊕ τ →₀ ℕ) × (σ ⊕ τ →₀ ℕ) ↦
        (rename Sum.inl f).coeff p.1 * (rename Sum.inr g).coeff p.2)
      _ (Finset.HasAntidiagonal.mem_antidiagonal.mpr hsum) key,
    coeff_rename_mapDomain _ Sum.inl_injective, coeff_rename_mapDomain _ Sum.inr_injective]

 
theorem coeff_ne_zero_of_ne_zero {p : MvPolynomial σ R} (hp : p ≠ 0) : p.coeff ≠ 0 :=
  fun h ↦ hp (MvPolynomial.ext _ _ fun m ↦ by rw [h]; simp)

 
theorem rename_mul_rename_eq_rename_sumElim {u : σ → υ} {w : τ → υ} (f : MvPolynomial σ R)
    (g : MvPolynomial τ R) :
    rename u f * rename w g = rename (Sum.elim u w) (rename Sum.inl f * rename Sum.inr g) := by
  rw [map_mul, rename_rename, rename_rename, Sum.elim_comp_inl, Sum.elim_comp_inr]

 
theorem sumElim_injective_of_disjoint {u : σ → υ} {w : τ → υ} (hu : Function.Injective u)
    (hw : Function.Injective w) (hd : Disjoint (Set.range u) (Set.range w)) :
    Function.Injective (Sum.elim u w) :=
  Sum.elim_injective.mpr ⟨hu, hw, fun a b h ↦ Set.disjoint_left.mp hd ⟨a, rfl⟩ ⟨b, h.symm⟩⟩

end Coeff

section LocalFactor

variable {K : Type*} [Field K]


 
theorem iSup_coeff_rename_inl_mul_rename_inr (f : MvPolynomial σ K) (g : MvPolynomial τ K)
    (v : AbsoluteValue K ℝ) :
    (⨆ k : σ ⊕ τ →₀ ℕ, v ((rename Sum.inl f * rename Sum.inr g).coeff k))
      = (⨆ m : σ →₀ ℕ, v (f.coeff m)) * ⨆ n : τ →₀ ℕ, v (g.coeff n) :=
  Finsupp.iSup_apply_eq_iSup_mul_iSup (x := f.coeff) (y := g.coeff)
    (z := (rename Sum.inl f * rename Sum.inr g).coeff)
    (e := fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦ Finsupp.sumElim p.1 p.2)
    (fun p ↦ coeff_sumElim_rename_mul_rename f g p.1 p.2)
    (fun c hc ↦ absurd (Finsupp.sumElim_surjective c) (by simpa using hc)) v


 
theorem iSup_coeff_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (v : AbsoluteValue K ℝ) (P : MvPolynomial σ K) :
    (⨆ d : τ →₀ ℕ, v ((rename e P).coeff d)) = ⨆ m : σ →₀ ℕ, v (P.coeff m) := by
  refine le_antisymm (Real.iSup_le (fun d ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
    (Real.iSup_le (fun m ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _))
  · rcases eq_or_ne ((rename e P).coeff d) 0 with h | h
    · rw [h, map_zero]
      exact Real.iSup_nonneg fun _ ↦ v.nonneg _
    · obtain ⟨u, rfl, -⟩ := coeff_rename_ne_zero e P d h
      rw [coeff_rename_mapDomain e he P u]
      exact le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) u
  · rw [← coeff_rename_mapDomain e he P m]
    exact le_ciSup (Finsupp.bddAbove_range_apply (rename e P).coeff v) _

 
theorem iSup_coeff_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) (f : MvPolynomial σ K) (g : MvPolynomial τ K)
    (v : AbsoluteValue K ℝ) :
    (⨆ k : υ →₀ ℕ, v ((rename u f * rename w g).coeff k))
      = (⨆ m : σ →₀ ℕ, v (f.coeff m)) * ⨆ n : τ →₀ ℕ, v (g.coeff n) := by
  rw [rename_mul_rename_eq_rename_sumElim,
    iSup_coeff_rename_of_injective (sumElim_injective_of_disjoint hu hw hd),
    iSup_coeff_rename_inl_mul_rename_inr]

end LocalFactor

section Height

variable {K : Type*} [Field K] [AdmissibleAbsValues K]


 
theorem mulHeight_rename_inl_mul_rename_inr {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).mulHeight = f.mulHeight * g.mulHeight := by
  change Finsupp.mulHeight (rename Sum.inl f * rename Sum.inr g).coeff
    = Finsupp.mulHeight f.coeff * Finsupp.mulHeight g.coeff
  exact Finsupp.mulHeight_eq_mulHeight_mul_mulHeight
    (e := fun p : (σ →₀ ℕ) × (τ →₀ ℕ) ↦ Finsupp.sumElim p.1 p.2) Finsupp.sumElim_injective
    (fun p ↦ coeff_sumElim_rename_mul_rename f g p.1 p.2)
    (fun c hc ↦ absurd (Finsupp.sumElim_surjective c) (by simpa using hc))
    (coeff_ne_zero_of_ne_zero hf) (coeff_ne_zero_of_ne_zero hg)


 
theorem logHeight_rename_inl_mul_rename_inr {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).logHeight = f.logHeight + g.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_rename_inl_mul_rename_inr hf hg,
    Real.log_mul (mulHeight_ne_zero f) (mulHeight_ne_zero g)]

 
theorem mulHeight_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (P : MvPolynomial σ K) : (rename e P).mulHeight = P.mulHeight := by
  have hinj : Function.Injective fun m : P.coeff.support ↦ Finsupp.mapDomain e m.val :=
    fun m n h ↦ Subtype.ext (Finsupp.mapDomain_injective he h)
  have hcov : ∀ d ∈ (rename e P).coeff.support,
      d ∈ Set.range fun m : P.coeff.support ↦ Finsupp.mapDomain e m.val := by
    intro d hd
    obtain ⟨u, hu, hu0⟩ := coeff_rename_ne_zero e P d (Finsupp.mem_support_iff.mp hd)
    exact ⟨⟨u, Finsupp.mem_support_iff.mpr hu0⟩, hu⟩
  have hfun : (fun m : P.coeff.support ↦ (rename e P).coeff (Finsupp.mapDomain e m.val))
      = fun m : P.coeff.support ↦ P.coeff m.val :=
    by
      ext m
      exact coeff_rename_mapDomain e he P m.val
  change Finsupp.mulHeight (rename e P).coeff = Finsupp.mulHeight P.coeff
  rw [Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    Finsupp.mulHeight_eq_mulHeight_subtype P.coeff (Finset.Subset.refl _)]

 
theorem logHeight_rename_of_injective {e : σ → τ} (he : Function.Injective e)
    (P : MvPolynomial σ K) : (rename e P).logHeight = P.logHeight :=
  congrArg Real.log (mulHeight_rename_of_injective he P)


 
theorem mulHeight_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename u f * rename w g).mulHeight = f.mulHeight * g.mulHeight := by
  rw [rename_mul_rename_eq_rename_sumElim,
    mulHeight_rename_of_injective (sumElim_injective_of_disjoint hu hw hd),
    mulHeight_rename_inl_mul_rename_inr hf hg]

 
theorem logHeight_rename_mul_rename_of_disjoint {u : σ → υ} {w : τ → υ}
    (hu : Function.Injective u) (hw : Function.Injective w)
    (hd : Disjoint (Set.range u) (Set.range w)) {f : MvPolynomial σ K} {g : MvPolynomial τ K}
    (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename u f * rename w g).logHeight = f.logHeight + g.logHeight := by
  rw [logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight, logHeight_eq_log_mulHeight,
    mulHeight_rename_mul_rename_of_disjoint hu hw hd hf hg,
    Real.log_mul (mulHeight_ne_zero f) (mulHeight_ne_zero g)]

end Height

end MvPolynomial






 

section Examples

open Height MvPolynomial

 
private theorem bp128_zero_ne_single_one : (0 : Unit →₀ ℕ) ≠ Finsupp.single () 1 :=
  fun h ↦ by simpa using h.symm


 
private theorem bp128_mulHeight_X_add_C_unit (a : ℚ) :
    (X () + C a : MvPolynomial Unit ℚ).mulHeight = Height.mulHeight₁ a := by
  have h01 := bp128_zero_ne_single_one
  have hinj : Function.Injective (![0, Finsupp.single () 1] : Fin 2 → (Unit →₀ ℕ)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all
  have hcov : ∀ k ∈ (X () + C a : MvPolynomial Unit ℚ).coeff.support,
      k ∈ Set.range (![0, Finsupp.single () 1] : Fin 2 → (Unit →₀ ℕ)) := by
    intro k hk
    by_cases h0 : (0 : Unit →₀ ℕ) = k
    · exact ⟨0, by simp [h0]⟩
    by_cases h1 : (Finsupp.single () 1 : Unit →₀ ℕ) = k
    · exact ⟨1, by simp [h1]⟩
    · exact absurd (by simp [coeff_X, coeff_C, h0, h1]) (Finsupp.mem_support_iff.mp hk)
  have hfun : (fun i : Fin 2 ↦ (X () + C a : MvPolynomial Unit ℚ).coeff
      (![0, Finsupp.single () 1] i)) = ![a, 1] := by
    funext i
    fin_cases i <;> simp [coeff_X, coeff_C, h01, Ne.symm h01]
  change Finsupp.mulHeight (X () + C a : MvPolynomial Unit ℚ).coeff = Height.mulHeight₁ a
  rw [Finsupp.mulHeight_eq_mulHeight_comp _ _ hinj hcov, hfun,
    ← Height.mulHeight₁_eq_mulHeight]

 
example {σ τ R : Type*} [CommSemiring R] (f : MvPolynomial σ R) (g : MvPolynomial τ R)
    (m : σ →₀ ℕ) (n : τ →₀ ℕ) :
    (rename Sum.inl f * rename Sum.inr g).coeff (Finsupp.sumElim m n) = f.coeff m * g.coeff n :=
  coeff_sumElim_rename_mul_rename f g m n

 
example {σ τ K : Type*} [Field K] (f : MvPolynomial σ K) (g : MvPolynomial τ K)
    (v : AbsoluteValue K ℝ) :
    (⨆ k : σ ⊕ τ →₀ ℕ, v ((rename Sum.inl f * rename Sum.inr g).coeff k))
      = (⨆ m : σ →₀ ℕ, v (f.coeff m)) * ⨆ n : τ →₀ ℕ, v (g.coeff n) :=
  iSup_coeff_rename_inl_mul_rename_inr f g v

 
example {σ τ K : Type*} [Field K] [AdmissibleAbsValues K] {f : MvPolynomial σ K}
    {g : MvPolynomial τ K} (hf : f ≠ 0) (hg : g ≠ 0) :
    (rename Sum.inl f * rename Sum.inr g).mulHeight = f.mulHeight * g.mulHeight :=
  mulHeight_rename_inl_mul_rename_inr hf hg



 
example : ((rename Sum.inl (X () + C 2 : MvPolynomial Unit ℚ)) *
    rename Sum.inr (X () + C 3 : MvPolynomial Unit ℚ)).mulHeight = 6 := by
  have h2 : (X () + C 2 : MvPolynomial Unit ℚ).mulHeight = 2 := by
    rw [bp128_mulHeight_X_add_C_unit]
    simpa using Rat.mulHeight₁_natCast 2
  have h3 : (X () + C 3 : MvPolynomial Unit ℚ).mulHeight = 3 := by
    rw [bp128_mulHeight_X_add_C_unit]
    simpa using Rat.mulHeight₁_natCast 3
  have hne2 : (X () + C 2 : MvPolynomial Unit ℚ) ≠ 0 := by
    intro h
    rw [h, MvPolynomial.mulHeight_zero] at h2
    norm_num at h2
  have hne3 : (X () + C 3 : MvPolynomial Unit ℚ) ≠ 0 := by
    intro h
    rw [h, MvPolynomial.mulHeight_zero] at h3
    norm_num at h3
  rw [mulHeight_rename_inl_mul_rename_inr hne2 hne3, h2, h3]
  norm_num




 
example : ((rename Sum.inl (0 : MvPolynomial Unit ℚ)) *
      rename Sum.inr (X () + C 2 : MvPolynomial Unit ℚ)).mulHeight = 1 ∧
    (0 : MvPolynomial Unit ℚ).mulHeight * (X () + C 2 : MvPolynomial Unit ℚ).mulHeight = 2 := by
  refine ⟨by rw [map_zero, zero_mul, MvPolynomial.mulHeight_zero], ?_⟩
  rw [MvPolynomial.mulHeight_zero, one_mul, bp128_mulHeight_X_add_C_unit]
  simpa using Rat.mulHeight₁_natCast 2






 
example : ((X () + 1 : MvPolynomial Unit ℚ) * (X () + 1)).coeff (Finsupp.single () 1) = 2 ∧
    (X () + 1 : MvPolynomial Unit ℚ).coeff (Finsupp.single () 1) *
      (X () + 1 : MvPolynomial Unit ℚ).coeff (Finsupp.single () 1) = 1 := by
  have h01 := bp128_zero_ne_single_one
  have h21 : (Finsupp.single () 2 : Unit →₀ ℕ) ≠ Finsupp.single () 1 := by
    intro h
    have h' := congrArg (fun t : Unit →₀ ℕ ↦ t ()) h
    simp at h'
  refine ⟨?_, by simp [coeff_X, coeff_one, h01]⟩
  have h : (X () + 1 : MvPolynomial Unit ℚ) * (X () + 1)
      = monomial (Finsupp.single () 2) 1 + (X () + X ()) + 1 := by
    rw [← X_pow_eq_monomial]
    ring
  rw [h]
  simp [coeff_monomial, coeff_X, coeff_one, h01, h21]
  norm_num

end Examples

end
end
end BaysSec_128

section BaysSec_129




 










































 

 public section

open Height AdmissibleAbsValues

namespace Finsupp

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {α γ : Type*}



 
theorem hasFiniteMulSupport_iSup_apply {x : α →₀ K} (hx : x ≠ 0) :
    (fun v : nonarchAbsVal (K := K) ↦ ⨆ i : α, v.val (x i)).HasFiniteMulSupport := by
  classical
  obtain ⟨i₀, hi₀⟩ := Finsupp.support_nonempty_iff.mpr hx
  have hne : Nonempty x.support := ⟨⟨i₀, hi₀⟩⟩
  refine Set.Finite.subset (Set.Finite.biUnion x.support.finite_toSet fun i hi ↦
    AdmissibleAbsValues.hasFiniteMulSupport (Finsupp.mem_support_iff.mp hi)) ?_
  intro v hv
  by_contra hmem
  refine hv ?_
  have h1 : ∀ i : x.support, v.val (x i.val) = 1 := fun i ↦ by
    by_contra hne'
    exact hmem (Set.mem_biUnion (Finset.mem_coe.mpr i.prop) hne')
  change (⨆ i : α, v.val (x i)) = 1
  rw [iSup_apply_eq_iSup_support x v.val]
  simp only [h1, ciSup_const]






 
theorem mulHeight_le_pow_of_forall_iSup_le {x : α →₀ K} {z : γ →₀ K} {C : ℝ} {p : ℕ}
    (hx : x ≠ 0) (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i : γ, v (z i)) ≤ C * (⨆ i : α, v (x i)) ^ p)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), (⨆ i : γ, v (z i)) ≤ (⨆ i : α, v (x i)) ^ p) :
    z.mulHeight ≤ C ^ totalWeight K * x.mulHeight ^ p := by
  have hCtw : (1 : ℝ) ≤ C ^ totalWeight K := one_le_pow₀ hC
  have hxh : (1 : ℝ) ≤ x.mulHeight ^ p := one_le_pow₀ x.one_le_mulHeight
  rcases eq_or_ne z 0 with rfl | hz
  · rw [Finsupp.mulHeight_zero]
    exact one_le_mul_of_one_le_of_one_le hCtw hxh
  have hzc : ⇑z ≠ 0 := fun h ↦ hz (DFunLike.coe_injective h)
  have hxc : ⇑x ≠ 0 := fun h ↦ hx (DFunLike.coe_injective h)
  have hFnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : α, v (x i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  have hGnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ ⨆ i : γ, v (z i) :=
    fun v ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _
  rw [← Finsupp.mulHeight_coe_eq z, ← Finsupp.mulHeight_coe_eq x, Height.mulHeight_eq hzc,
    Height.mulHeight_eq hxc]
  have harchprod :
      (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
        ≤ C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p := by
    calc (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
        ≤ (archAbsVal.map fun v ↦ C * (⨆ i : α, v (x i)) ^ p).prod :=
          Multiset.prod_map_le_prod_map₀ _ _ (fun v _ ↦ hGnn v) harch
      _ = (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod
            * (archAbsVal.map fun v ↦ (⨆ i : α, v (x i)) ^ p).prod := Multiset.prod_map_mul
      _ = C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p := by
          rw [Multiset.map_const', Multiset.prod_replicate, ← Multiset.prod_map_pow]
          rfl
  have hnonprod :
      (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : γ, v.val (z i))
        ≤ (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p := by
    have hFp : (fun v : nonarchAbsVal (K := K) ↦ (⨆ i : α, v.val (x i)) ^ p).HasFiniteMulSupport :=
      Set.Finite.subset (hasFiniteMulSupport_iSup_apply hx) fun v hv ↦ by
        simp only [Function.mem_mulSupport] at hv ⊢
        exact fun h ↦ hv (by rw [h, one_pow])
    rw [finprod_pow (hasFiniteMulSupport_iSup_apply hx)]
    exact finprod_le_finprod₀ (hasFiniteMulSupport_iSup_apply hz) (fun v ↦ hGnn v.val)
      hFp fun v ↦ hnon v.val v.prop
  have hXnn : (0 : ℝ) ≤ (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod :=
    Multiset.prod_nonneg fun a ha ↦ by
      obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp ha
      exact hFnn v
  calc (archAbsVal.map fun v ↦ ⨆ i : γ, v (z i)).prod
          * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : γ, v.val (z i)
      ≤ (C ^ totalWeight K * (archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod ^ p)
          * (∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p :=
        mul_le_mul harchprod hnonprod (finprod_nonneg fun v ↦ hGnn v.val)
          (mul_nonneg (by positivity) (pow_nonneg hXnn p))
    _ = C ^ totalWeight K * ((archAbsVal.map fun v ↦ ⨆ i : α, v (x i)).prod
          * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i : α, v.val (x i)) ^ p := by
        rw [mul_pow, mul_assoc]

end Finsupp

namespace MvPolynomial

open Height AdmissibleAbsValues

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {σ : Type*}


 
theorem mulHeight_le_pow_of_forall_iSup_le {P Q : MvPolynomial σ K} {C : ℝ} {p : ℕ}
    (hP : P ≠ 0) (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K),
      (⨆ ν, v (Q.coeff ν)) ≤ C * (⨆ ν, v (P.coeff ν)) ^ p)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K),
      (⨆ ν, v (Q.coeff ν)) ≤ (⨆ ν, v (P.coeff ν)) ^ p) :
    Q.mulHeight ≤ C ^ totalWeight K * P.mulHeight ^ p :=
  Finsupp.mulHeight_le_pow_of_forall_iSup_le
    (fun h ↦ hP (by ext ν; exact congrFun (congrArg DFunLike.coe h) ν)) hC harch hnon

end MvPolynomial
end
end BaysSec_129

section BaysSec_130




 



















































 

 public section

open Nat

noncomputable section

namespace AbsoluteValue

variable {K : Type*} [Field K]


 
theorem apply_natCast_le (v : AbsoluteValue K ℝ) (n : ℕ) : v (n : K) ≤ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have h1 : ((n + 1 : ℕ) : K) = (n : K) + 1 := by push_cast; ring
      have h2 : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
      rw [h1, h2]
      calc v ((n : K) + 1) ≤ v (n : K) + v 1 := v.add_le _ _
        _ ≤ (n : ℝ) + 1 := by rw [v.map_one]; linarith

end AbsoluteValue

namespace MvPolynomial

variable {σ K : Type*} [Field K]

 
theorem prod_choose_le_two_pow (μ m : σ →₀ ℕ) :
    (μ.prod fun j k ↦ (m j).choose k) ≤ 2 ^ (m.sum fun _ k ↦ k) := by
  classical
  calc (μ.prod fun j k ↦ (m j).choose k) ≤ ∏ j ∈ μ.support, 2 ^ m j :=
        Finset.prod_le_prod fun j _ ↦ Nat.choose_le_two_pow (m j) (μ j)
    _ = 2 ^ ∑ j ∈ μ.support, m j := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ ∑ j ∈ μ.support ∪ m.support, m j :=
        Nat.pow_le_pow_right (by norm_num)
          (Finset.sum_le_sum_of_subset Finset.subset_union_left)
    _ = 2 ^ (m.sum fun _ k ↦ k) := by
        rw [Finsupp.sum]
        congr 1
        exact (Finset.sum_subset Finset.subset_union_right fun j _ hj ↦
          Finsupp.notMem_support_iff.mp hj).symm

 
theorem sum_le_totalDegree_of_coeff_ne_zero {P : MvPolynomial σ K} {m : σ →₀ ℕ}
    (h : P.coeff m ≠ 0) : (m.sum fun _ k ↦ k) ≤ P.totalDegree :=
  le_totalDegree (mem_support_iff.mpr h)


 
theorem iSup_coeff_hasseDeriv_le (v : AbsoluteValue K ℝ) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n))
      ≤ 2 ^ P.totalDegree * ⨆ n : σ →₀ ℕ, v (P.coeff n) := by
  have hnn : (0 : ℝ) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun n ↦ ?_) (by positivity)
  rw [hasseDeriv_coeff, map_mul]
  rcases eq_or_ne (P.coeff (n + μ)) 0 with h | h
  · rw [h, map_zero, mul_zero]
    positivity
  · have hc : v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) ≤ 2 ^ P.totalDegree := by
      refine (v.apply_natCast_le _).trans ?_
      have h1 : (μ.prod fun j k ↦ (n j + k).choose k) ≤ 2 ^ ((n + μ).sum fun _ k ↦ k) := by
        refine le_trans (le_of_eq ?_) (prod_choose_le_two_pow μ (n + μ))
        exact Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
      have h2 : ((n + μ).sum fun _ k ↦ k) ≤ P.totalDegree := sum_le_totalDegree_of_coeff_ne_zero h
      calc ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : ℝ)
          ≤ ((2 ^ ((n + μ).sum fun _ k ↦ k) : ℕ) : ℝ) := by exact_mod_cast h1
        _ ≤ ((2 ^ P.totalDegree : ℕ) : ℝ) := by
            exact_mod_cast Nat.pow_le_pow_right (by norm_num) h2
        _ = 2 ^ P.totalDegree := by push_cast; ring
    exact mul_le_mul hc (le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) (n + μ))
      (v.nonneg _) (by positivity)



 
theorem iSup_coeff_hasseDeriv_le_of_isNonarchimedean {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n)) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := by
  have hnn : (0 : ℝ) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) := Real.iSup_nonneg fun _ ↦ v.nonneg _
  refine Real.iSup_le (fun n ↦ ?_) hnn
  rw [hasseDeriv_coeff, map_mul]
  have hc : v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) ≤ 1 :=
    hv.apply_natCast_le_one (by simp) (by simp)
  calc v ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : K) * v (P.coeff (n + μ))
      ≤ 1 * v (P.coeff (n + μ)) := by gcongr
    _ = v (P.coeff (n + μ)) := one_mul _
    _ ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) :=
        le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) (n + μ)

 

 
example (v : AbsoluteValue K ℝ) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n))
      ≤ 2 ^ P.totalDegree * ⨆ n : σ →₀ ℕ, v (P.coeff n) :=
  iSup_coeff_hasseDeriv_le v μ P

 
example {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) (μ : σ →₀ ℕ) (P : MvPolynomial σ K) :
    (⨆ n : σ →₀ ℕ, v ((hasseDeriv μ P).coeff n)) ≤ ⨆ n : σ →₀ ℕ, v (P.coeff n) :=
  iSup_coeff_hasseDeriv_le_of_isNonarchimedean hv μ P

end MvPolynomial
end
end
end BaysSec_130
