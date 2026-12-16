module

public import EHP.ReflectedRootProduct
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section
noncomputable section
open Finset Complex Polynomial
open scoped ComplexConjugate

namespace EHP

theorem norm_product_of_monic_roots (P : ℂ[X]) (hp : P.Monic) {m : ℕ}
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ) = P.roots) :
    (∏ i, ‖ξ i‖) = ‖P.coeff 0‖ := by
  rw [(IsAlgClosed.splits P).coeff_zero_eq_prod_roots_of_monic hp,←hξ]
  simp only [norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul,Multiset.prod_coe,
    List.prod_ofFn,norm_prod]

private theorem radius_pos_of_prod_one {m : ℕ} (ξ : Fin m → ℂ) (hprod : (∏ i, ‖ξ i‖)=1)
    (i : Fin m) : 0<‖ξ i‖ := by
  apply lt_of_le_of_ne (norm_nonneg _)
  intro he
  have hz : (∏ j, ‖ξ j‖) = 0 := prod_eq_zero (mem_univ i) he.symm
  linarith only [hz,hprod]

/-- The arithmetic mean of the squared root moduli is at least one
when the product of the moduli is one. -/
theorem root_square_sum_of_unit_product {m : ℕ} (ξ : Fin m → ℂ) (hprod : (∏ i, ‖ξ i‖)=1) :
    (m : ℝ) ≤ ∑ i, ‖ξ i‖^2 := by
  have hsum : ∑ i, Real.log ‖ξ i‖ = 0 := by
    rw [←Real.log_prod (fun i _ => (radius_pos_of_prod_one ξ hprod i).ne'),hprod,Real.log_one]
  have hbound (i : Fin m) : 2 * Real.log ‖ξ i‖ ≤ ‖ξ i‖^2 - 1 := by
    have h := Real.log_le_sub_one_of_pos (pow_pos (radius_pos_of_prod_one ξ hprod i) 2)
    simpa only [Real.log_pow,Nat.cast_ofNat] using h
  have h := sum_le_sum (s:=univ) fun i _ => hbound i
  simpa [←mul_sum,hsum,sum_sub_distrib] using h

private theorem log_ge_symmetric_quotient (s : ℝ) (hs : 1≤s) :
    2*(s-1)/(s+1) ≤ Real.log s := by
  have hd : 0<s+1 := by linarith
  let t := (s-1)/(s+1)
  have ht : 0≤t := div_nonneg (sub_nonneg.mpr hs) hd.le
  have ht' : t<1 := (div_lt_one hd).mpr (by linarith)
  have he : (1+t)/(1-t)=s := by
    apply (div_eq_iff (by linarith only [ht'] : 1-t≠0)).mpr
    dsimp [t]
    field_simp
    ring
  have h := Real.sum_range_le_log_div ht ht' 1
  simp only [sum_range_one,mul_zero,zero_add,pow_one,Nat.cast_zero,div_one,he] at h
  calc
    2*(s-1)/(s+1) = 2*t := by dsimp [t]; ring
    _ ≤ _ := by linarith only [h]

private theorem mixed_term_bound (z : ℂ) (r : ℝ) (k : ℕ) (hs : 0<‖z‖) (hr : ‖z‖≤r) :
    ‖conj z*z^(k+1)-z^k‖ ≤
      (-2)*Real.log (min 1 ‖z‖) + (r^k*(r+1)^2/2)*Real.log (max 1 ‖z‖) := by
  have he : conj z*z^(k+1)-z^k = ((‖z‖^2-1 : ℝ):ℂ)*z^k := by
    rw [pow_succ',←mul_assoc,Complex.conj_mul']
    push_cast
    ring
  rw [he,norm_mul,Complex.norm_real,Real.norm_eq_abs,norm_pow]
  rcases le_total ‖z‖ 1 with h|h
  · have hs2 : ‖z‖^2 ≤ 1 := by simpa using pow_le_pow_left₀ hs.le h 2
    rw [min_eq_right h,max_eq_left h,Real.log_one,mul_zero,add_zero,abs_of_nonpos (sub_nonpos.mpr hs2)]
    have hlog := Real.log_le_sub_one_of_pos (pow_pos hs 2)
    rw [Real.log_pow] at hlog
    have hpow : ‖z‖^k≤1 := by simpa using pow_le_pow_left₀ hs.le h k
    calc
      _ ≤ -(‖z‖^2-1)*1 := mul_le_mul_of_nonneg_left hpow (by linarith only [hs2])
      _ ≤ _ := by norm_num at hlog ⊢; linarith only [hlog]
  · have hs2 : 1 ≤ ‖z‖^2 := by simpa using pow_le_pow_left₀ zero_le_one h 2
    rw [min_eq_left h,max_eq_right h,Real.log_one,mul_zero,zero_add,abs_of_nonneg (sub_nonneg.mpr hs2)]
    have hsplus : 0<‖z‖+1 := by positivity
    have he := (div_le_iff₀ hsplus).mp (log_ge_symmetric_quotient ‖z‖ h)
    have hh := mul_le_mul_of_nonneg_right he hsplus.le
    have h1 : ‖z‖^2-1 ≤ (‖z‖+1)^2/2 * Real.log ‖z‖ := by linarith only [hh]
    have h2 : 0≤Real.log ‖z‖ := Real.log_nonneg h
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsplus.le (by linarith only [hr] : ‖z‖+1≤r+1) 2) h2
    have h4 : ‖z‖^2-1 ≤ (r+1)^2/2*Real.log ‖z‖ := by linarith only [h1,h3]
    calc
      _ ≤ ((r+1)^2/2*Real.log ‖z‖)*r^k := mul_le_mul h4 (pow_le_pow_left₀ hs.le hr k)
        (pow_nonneg hs.le k) (by positivity)
      _ = _ := by ring

/-- The logarithms of the radii outside the unit circle control the
difference between the conjugate and holomorphic power sums. -/
theorem mixed_moment_of_root_log {m : ℕ} (ξ : Fin m → ℂ) (hprod : (∏ i, ‖ξ i‖)=1)
    (r B : ℝ) (hr : ∀ i, ‖ξ i‖≤r) (hr₀ : 0≤r)
    (hlog : 2*Real.log (∏ i, max 1 ‖ξ i‖)≤B) (k : ℕ) :
    ‖∑ i, conj (ξ i)*(ξ i)^(k+1)‖ ≤
      ‖∑ i, (ξ i)^k‖ + B*(1+(r+1)^2*r^k/4) := by
  let J := ∏ i, max 1 ‖ξ i‖
  let A := r^k*(r+1)^2/2
  have hup : (∑ i, Real.log (max 1 ‖ξ i‖)) = Real.log J :=
    (Real.log_prod (fun i _ => (lt_of_lt_of_le zero_lt_one (le_max_left 1 ‖ξ i‖)).ne')).symm
  have hsum : ∑ i, Real.log ‖ξ i‖=0 := by
    rw [←Real.log_prod (fun i _ => (radius_pos_of_prod_one ξ hprod i).ne'),hprod,Real.log_one]
  have hsplit (i : Fin m) : Real.log ‖ξ i‖ =
      Real.log (min 1 ‖ξ i‖) + Real.log (max 1 ‖ξ i‖) := by
    rcases le_total 1 ‖ξ i‖ with h|h
    · simp [min_eq_left h,max_eq_right h]
    · simp [min_eq_right h,max_eq_left h]
  have hlow : (∑ i, Real.log (min 1 ‖ξ i‖)) = -Real.log J := by
    simp_rw [hsplit] at hsum
    rw [sum_add_distrib,hup] at hsum
    linarith only [hsum]
  have hdiff := (norm_sum_le univ (fun i => conj (ξ i)*ξ i^(k+1)-ξ i^k)).trans
    (sum_le_sum (fun i _ => mixed_term_bound (ξ i) r k (radius_pos_of_prod_one ξ hprod i) (hr i)))
  change _ ≤ ∑ i, ((-2)*Real.log (min 1 ‖ξ i‖)+A*Real.log (max 1 ‖ξ i‖)) at hdiff
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,←mul_sum,hlow,hup] at hdiff
  have hA : 0≤1+(r+1)^2*r^k/4 := by positivity
  change 2*Real.log J≤B at hlog
  have hbound := mul_le_mul_of_nonneg_right hlog hA
  have htri := norm_sub_norm_le (∑ i, conj (ξ i)*ξ i^(k+1)) (∑ i, ξ i^k)
  dsimp only [A] at hdiff
  linarith only [htri,hdiff,hbound]

/-- Coefficient energy bounds the sum of the positive logarithms of the
root moduli. This uses Gonçalves' two-coefficient form of Parseval. -/
theorem root_log_of_coefficient_energy (P : ℂ[X]) {m : ℕ} (hm : 0<m)
    (hp : P.Monic) (hd : P.natDegree=m) (hc : ‖P.coeff 0‖=1)
    (ξ : Fin m → ℂ) (hξ : (List.ofFn ξ : Multiset ℂ)=P.roots) (B : ℝ) (hB : 0≤B)
    (henergy : (∑ j ∈ range (m-1), ‖P.coeff (j+1)‖^2)≤B^2) :
    2*Real.log (∏ i, max 1 ‖ξ i‖)≤B := by
  let J := ∏ i, max 1 ‖ξ i‖
  have hj : 1≤J := one_le_prod₀ fun i _ => le_max_left _ _
  have hj₀ := zero_lt_one.trans_le hj
  have h := goncalves_root_product P hm hp hd hc ξ hξ
  change J^2 + (J⁻¹)^2 ≤ _ at h
  have hmul := mul_inv_cancel₀ hj₀.ne'
  have hsq : (J-J⁻¹)^2≤B^2 := by nlinarith only [h,henergy,hmul]
  have habs := (sq_le_sq.mp hsq)
  rw [abs_of_nonneg hB] at habs
  have hx := Real.self_le_sinh_iff.mpr (Real.log_nonneg hj)
  rw [Real.sinh_eq,Real.exp_log hj₀,Real.exp_neg,Real.exp_log hj₀] at hx
  change 2*Real.log J ≤ B
  linarith only [hx,le_abs_self (J-J⁻¹),habs]

end EHP
