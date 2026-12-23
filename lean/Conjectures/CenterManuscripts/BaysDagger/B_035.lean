import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_028
import Conjectures.CenterManuscripts.BaysDagger.B_025
import Conjectures.CenterManuscripts.BaysDagger.B_033
import Conjectures.CenterManuscripts.BaysDagger.B_032
import Conjectures.CenterManuscripts.BaysDagger.B_034
import Conjectures.CenterManuscripts.BaysDagger.B_022
import Conjectures.CenterManuscripts.BaysDagger.B_023
import Conjectures.CenterManuscripts.BaysDagger.B_034
import Conjectures.CenterManuscripts.BaysDagger.B_003
import Conjectures.CenterManuscripts.BaysDagger.B_034
import Conjectures.CenterManuscripts.BaysDagger.B_011
import Conjectures.CenterManuscripts.BaysDagger.B_027

section BaysSec_238




 
















































































 

 public section

open Finset Module

noncomputable section

namespace Height

variable {K : Type*} [Field K]

 
set_option maxHeartbeats 800000 in
theorem one_le_prod_max_one' {Θ : Type*} (v : AbsoluteValue K ℝ) (β : Θ → K)
    (s : Finset Θ) : (1 : ℝ) ≤ ∏ θ' ∈ s, max (v (β θ')) 1 := by
  calc (1 : ℝ) = ∏ _θ' ∈ s, (1 : ℝ) := Finset.prod_const_one.symm
    _ ≤ ∏ θ' ∈ s, max (v (β θ')) 1 :=
        Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) (fun _ _ ↦ le_max_right _ _)

set_option maxHeartbeats 800000 in
theorem le_prod_max_one {Θ : Type*} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K) (θ : Θ) :
    max (v (β θ)) 1 ≤ ∏ θ', max (v (β θ')) 1 := by
  classical
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ θ)]
  exact le_mul_of_one_le_right (le_trans zero_le_one (le_max_right _ _))
    (one_le_prod_max_one' v β _)

 
set_option maxHeartbeats 800000 in
theorem apply_le_prod_max_one {Θ : Type*} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K)
    (θ : Θ) : v (β θ) ≤ ∏ θ', max (v (β θ')) 1 :=
  le_trans (le_max_left _ _) (le_prod_max_one v β θ)

 
set_option maxHeartbeats 800000 in
theorem one_le_prod_max_one {Θ : Type*} [Fintype Θ] (v : AbsoluteValue K ℝ) (β : Θ → K) :
    (1 : ℝ) ≤ ∏ θ', max (v (β θ')) 1 :=
  one_le_prod_max_one' v β _

 
set_option maxHeartbeats 800000 in
theorem iSup_sup_one_le_prod_max_one {Θ σ : Type*} [Fintype Θ]
    (v : AbsoluteValue K ℝ) (β : Θ → K) (g : σ → Θ) (x : σ → K) (hx : ∀ s, x s = β (g s)) :
    (⨆ s, v (x s)) ⊔ 1 ≤ ∏ θ', max (v (β θ')) 1 := by
  refine sup_le (Real.iSup_le (fun s ↦ ?_) (le_trans zero_le_one (one_le_prod_max_one v β)))
    (one_le_prod_max_one v β)
  rw [hx s]
  exact apply_le_prod_max_one v β (g s)

end Height

namespace AbsoluteValue

variable {K : Type*} [Field K] {ι : Type*}

 
set_option maxHeartbeats 800000 in
theorem apply_dual_sum_smul_le {ρ : Type*} [Fintype ρ] (v : AbsoluteValue K ℝ)
    (l : Module.Dual K (ι → K)) (y : ρ → ι → K) (z : ρ → K) {Zb G : ℝ}
    (hZb : 0 ≤ Zb) (hz : ∀ r, v (z r) ≤ Zb) (hy : ∀ r, v (l (y r)) ≤ G) :
    v (l (∑ r, z r • y r)) ≤ (Fintype.card ρ : ℝ) * (Zb * G) := by
  rw [map_sum]
  refine le_trans (v.sum_le _ _) ?_
  calc ∑ r, v (l (z r • y r)) ≤ ∑ _r : ρ, Zb * G := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        rw [map_smul, smul_eq_mul, map_mul]
        exact mul_le_mul (hz r) (hy r) (v.nonneg _) hZb
    _ = (Fintype.card ρ : ℝ) * (Zb * G) := by
        rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]

 
set_option maxHeartbeats 800000 in
theorem apply_dual_sum_smul_le_of_isNonarchimedean {ρ : Type*} [Fintype ρ]
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (l : Module.Dual K (ι → K)) (y : ρ → ι → K) (z : ρ → K) {Zb G : ℝ}
    (hZb : 0 ≤ Zb) (hG : 0 ≤ G) (hz : ∀ r, v (z r) ≤ Zb) (hy : ∀ r, v (l (y r)) ≤ G) :
    v (l (∑ r, z r • y r)) ≤ Zb * G := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Finset.univ_eq_empty, Finset.sum_empty, map_zero, AbsoluteValue.map_zero]
    exact mul_nonneg hZb hG
  rw [map_sum]
  obtain ⟨r, _, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun r ↦ l (z r • y r)) Finset.univ_nonempty
  refine le_trans hle ?_
  rw [map_smul, smul_eq_mul, map_mul]
  exact mul_le_mul (hz r) (hy r) (v.nonneg _) hZb

end AbsoluteValue

namespace NumberField

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]


 
def formMatrix (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (v : AbsoluteValue K ℝ) :
    Matrix ι ι K := LinearMap.toMatrix' (LinearMap.pi (L v))

set_option maxHeartbeats 800000 in
theorem formMatrix_apply (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (v : AbsoluteValue K ℝ)
    (j i : ι) : formMatrix L v j i = L v j (Pi.single i 1) :=
  LinearMap.toMatrix'_pi_apply _ _ _

 
set_option maxHeartbeats 800000 in
theorem sum_formMatrix_mul (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (v : AbsoluteValue K ℝ) (j : ι) (x : ι → K) :
    ∑ i, formMatrix L v j i * x i = L v j x := by
  have hx : x = ∑ i, x i • (Pi.single i 1 : ι → K) := by
    funext i'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_rhs => rw [hx]
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [map_smul, smul_eq_mul, formMatrix_apply, mul_comm]

 
set_option maxHeartbeats 800000 in
theorem isUnit_det_formMatrix {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {v : AbsoluteValue K ℝ} (hL : LinearIndependent K (L v)) :
    IsUnit (formMatrix L v).det := by
  rw [formMatrix, LinearMap.det_toMatrix']
  exact isUnit_iff_ne_zero.mpr (LinearMap.det_pi_ne_zero hL)

set_option maxHeartbeats 800000 in
theorem inv_mul_formMatrix {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {v : AbsoluteValue K ℝ} (hL : LinearIndependent K (L v)) :
    (formMatrix L v)⁻¹ * formMatrix L v = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_det_formMatrix hL)

variable [NumberField K]

 
def approxAbsWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * ∑ i, |c v.1 i| + ∑ v ∈ Sfin, ∑ i, |c v.1 i|

set_option maxHeartbeats 800000 in
omit [DecidableEq ι] in
theorem approxAbsWeight_nonneg (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) : 0 ≤ approxAbsWeight Sfin c := by
  refine add_nonneg (Finset.sum_nonneg fun v _ ↦ ?_) (Finset.sum_nonneg fun v _ ↦ ?_)
  · exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ abs_nonneg _)
  · exact Finset.sum_nonneg fun i _ ↦ abs_nonneg _





 
def rowDev (c : ι → ℝ) : ℝ :=
  2 * (Fintype.card ι * (⨆ i, c i) - ∑ i, c i) + max (-⨆ i, c i) 0

omit [DecidableEq ι] in
 
set_option maxHeartbeats 800000 in
theorem rowDev_le [Nonempty ι] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    (c : ι → ℝ) : rowDev c ≤ 2 * n * ∑ i, |c i| := by
  classical
  obtain ⟨k, hk⟩ := exists_eq_ciSup_of_finite (f := c)
  have hsum := Finset.add_sum_erase Finset.univ c (Finset.mem_univ k)
  have habs := Finset.add_sum_erase Finset.univ (fun i ↦ |c i|) (Finset.mem_univ k)
  have hneg : ∑ i ∈ Finset.univ.erase k, -c i ≤ ∑ i ∈ Finset.univ.erase k, |c i| :=
    Finset.sum_le_sum fun i _ ↦ neg_le_abs _
  have h0 : 0 ≤ ∑ i ∈ Finset.univ.erase k, |c i| :=
    Finset.sum_nonneg fun i _ ↦ abs_nonneg _
  rw [Finset.sum_neg_distrib] at hneg
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : 0 ≤ ((n : ℝ) - 1) * ∑ i ∈ Finset.univ.erase k, |c i| :=
    mul_nonneg (by linarith) h0
  rw [rowDev, ← hk, hcard, ← hsum, ← habs]
  push_cast
  rcases le_total 0 (c k) with h | h
  · rw [max_eq_right (by linarith), abs_of_nonneg h]
    nlinarith
  · rw [max_eq_left (by linarith), abs_of_nonpos h]
    nlinarith

omit [DecidableEq ι] in
 
set_option maxHeartbeats 800000 in
theorem rowDev_const_mul (c : ι → ℝ) {k : ℝ} (hk : 0 ≤ k) :
    rowDev (fun i ↦ k * c i) = k * rowDev c := by
  rw [rowDev, rowDev, ← Real.mul_iSup_of_nonneg hk, ← Finset.mul_sum]
  have h : max (-(k * ⨆ i, c i)) 0 = k * max (-⨆ i, c i) 0 := by
    rw [mul_max_of_nonneg _ _ hk, mul_zero, mul_neg]
  rw [h]
  ring



 
def approxDevWeight (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) : ℝ :=
  ∑ v : InfinitePlace K, (v.mult : ℝ) * rowDev (c v.1) + ∑ v ∈ Sfin, rowDev (c v.1)

omit [DecidableEq ι] in
 
set_option maxHeartbeats 800000 in
theorem approxDevWeight_le [Nonempty ι] {n : ℕ} (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    (Sfin : Finset (FinitePlace K)) (c : AbsoluteValue K ℝ → ι → ℝ) :
    approxDevWeight Sfin c ≤ 2 * n * approxAbsWeight Sfin c := by
  rw [approxDevWeight, approxAbsWeight, mul_add, Finset.mul_sum, Finset.mul_sum]
  refine add_le_add (Finset.sum_le_sum fun v _ ↦ ?_)
    (Finset.sum_le_sum fun v _ ↦ rowDev_le hn hcard _)
  calc (v.mult : ℝ) * rowDev (c v.1) ≤ (v.mult : ℝ) * (2 * n * ∑ i, |c v.1 i|) :=
        mul_le_mul_of_nonneg_left (rowDev_le hn hcard _) (Nat.cast_nonneg _)
    _ = 2 * n * ((v.mult : ℝ) * ∑ i, |c v.1 i|) := by ring


 
def sPlace (Sfin : Finset (FinitePlace K)) :
    InfinitePlace K ⊕ ↥Sfin → AbsoluteValue K ℝ :=
  Sum.elim (fun w ↦ w.1) fun w ↦ (w : FinitePlace K).1


 
def refFamily (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (Sfin : Finset (FinitePlace K))
    (B : ℕ) :
    ((InfinitePlace K ⊕ ↥Sfin) × ι × ι) ⊕ ↥(Finset.Icc (-(B : ℤ)) (B : ℤ)) → K :=
  Sum.elim (fun t ↦ (formMatrix L (sPlace Sfin t.1))⁻¹ t.2.1 t.2.2) fun k ↦ ((k : ℤ) : K)

section Point

variable {ρ : Type*} [Fintype ρ]

omit [Fintype ι] [DecidableEq ι] [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem funext_point (z : ρ → ℤ) (y : ρ → ι → K) :
    (fun i ↦ ∑ l, (z l : K) * y l i) = ∑ l, (z l : K) • y l := by
  funext i
  rw [Finset.sum_apply]
  exact Finset.sum_congr rfl fun l _ ↦ rfl

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem apply_form_point_le (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    (v : AbsoluteValue K ℝ) {cc : ι → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb)
    (hyQ : ∀ (l : ρ) (j : ι), v (L v j (y l)) ≤ Q ^ cc j) (j : ι) :
    v (∑ i, formMatrix L v j i * (∑ l, (z l : K) * y l i))
      ≤ (Fintype.card ρ : ℝ) * Pb * Real.exp (cc j * Real.log Q) := by
  rw [sum_formMatrix_mul, funext_point]
  have hexp : Q ^ cc j = Real.exp (cc j * Real.log Q) := by
    rw [Real.rpow_def_of_pos hQ, mul_comm]
  rw [mul_assoc]
  refine le_trans (AbsoluteValue.apply_dual_sum_smul_le v (L v j) y (fun l ↦ ((z l : K)))
    (le_trans zero_le_one hPb) hzPb fun l ↦ hyQ l j) ?_
  rw [hexp]

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem apply_form_point_le_of_isNonarchimedean (L : AbsoluteValue K ℝ → ι → Dual K (ι → K))
    {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v) {cc : ι → ℝ} {Q : ℝ} (hQ : 0 < Q)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb)
    (hyQ : ∀ (l : ρ) (j : ι), v (L v j (y l)) ≤ Q ^ cc j) (j : ι) :
    v (∑ i, formMatrix L v j i * (∑ l, (z l : K) * y l i))
      ≤ Pb * Real.exp (cc j * Real.log Q) := by
  rw [sum_formMatrix_mul, funext_point]
  have hexp : Q ^ cc j = Real.exp (cc j * Real.log Q) := by
    rw [Real.rpow_def_of_pos hQ, mul_comm]
  refine le_trans (AbsoluteValue.apply_dual_sum_smul_le_of_isNonarchimedean hv (L v j) y
    (fun l ↦ ((z l : K))) (le_trans zero_le_one hPb) (Real.rpow_nonneg hQ.le _) hzPb
    fun l ↦ hyQ l j) ?_
  rw [hexp]

omit [Fintype ι] [DecidableEq ι] [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem apply_point_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {y : ρ → ι → K} {z : ρ → ℤ} {Pb : ℝ} (hPb : 1 ≤ Pb)
    (hzPb : ∀ l, v ((z l : K)) ≤ Pb) (hyv : ∀ (l : ρ) (i : ι), v (y l i) ≤ 1) (i : ι) :
    v (∑ l, (z l : K) * y l i) ≤ Pb := by
  rcases isEmpty_or_nonempty ρ with hρ | hρ
  · rw [Finset.univ_eq_empty, Finset.sum_empty, AbsoluteValue.map_zero]
    exact le_trans zero_le_one hPb
  obtain ⟨l, _, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun l ↦ (z l : K) * y l i) Finset.univ_nonempty
  refine le_trans hle ?_
  rw [map_mul]
  calc v ((z l : K)) * v (y l i) ≤ Pb * 1 :=
        mul_le_mul (hzPb l) (hyv l i) (v.nonneg _) (le_trans zero_le_one hPb)
    _ = Pb := mul_one Pb

end Point


 

section KeyInequality

open MvPolynomial Height

variable {κ ρ : Type*} [Fintype κ] [Fintype ρ] [Nonempty ρ] [Nonempty ι]






 
set_option maxHeartbeats 800000 in
theorem subspace_key_inequality_of_sum_le
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {Q : κ → ℝ} (hQ : ∀ h, 1 < Q h)
    {y : κ → ρ → ι → K} (hy : ∀ h l, y h l ∈ approxDomain Sfin L cf (Q h))
    {B : ℕ} {z : κ → ρ → ℤ} (hz : ∀ h l, (z h l).natAbs ≤ B)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * Real.log (Q h))
    (hdq' : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ D + Real.log (Q h))
    {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous d P)
    {I : κ × ι →₀ ℕ}
    (hne : eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : K) * y p.1 l p.2) (hasseDeriv I P) ≠ 0)
    (G : AbsoluteValue K ℝ → ℝ)
    (hpat : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (J : κ × ι →₀ ℕ),
      (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I P)).coeff J ≠ 0 →
      ∑ j, cf (sPlace Sfin a) j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ G (sPlace Sfin a)) :
    0 ≤ (Height.totalWeight K : ℝ)
        * Real.log ((∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
          * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
      + P.logHeight
      + 2 * ((∑ h, d h : ℕ) : ℝ) * ∑ θ, Real.log (Height.mulHeight₁ (refFamily L Sfin B θ))
      + D * (∑ v : InfinitePlace K, (v.mult : ℝ) * G v.1 + ∑ v ∈ Sfin, G v.1)
      + (∑ h, Real.log (Q h)) * approxAbsWeight Sfin cf := by
  classical
  set Dsum := ∑ h, d h with hDsum
  set X : κ × ι → K := fun p ↦ ∑ l, (z p.1 l : K) * y p.1 l p.2 with hXdef
  set dd : κ × ι → ℕ := fun p ↦ d p.1 with hdd
  have hdeg : ∀ p, P.degreeOf p ≤ dd p := fun p ↦ hP.degreeOf_le p.1 p.2
  set xc : (∀ p : κ × ι, Fin (dd p + 1)) → K := fun bx ↦ P.coeff (boxMonomial dd bx) with hxcdef
  set β := refFamily L Sfin B with hβdef
  set Pb : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ θ, max (v (β θ)) 1 with hPbdef
  set q : κ → ℝ := fun h ↦ Real.log (Q h) with hqdef
  set gain : AbsoluteValue K ℝ → ℝ := fun v ↦
    Real.exp (D * G v + (∑ h, q h) * ∑ j, |cf v j|)
    with hgaindef
  set C : ℝ := (∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
      * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ Dsum with hCdef
  
  have hq : ∀ h, 0 < q h := fun h ↦ Real.log_pos (hQ h)
  have hQ0 : ∀ h, 0 < Q h := fun h ↦ lt_trans zero_lt_one (hQ h)
  have hPb1 : ∀ v, (1 : ℝ) ≤ Pb v := fun v ↦ one_le_prod_max_one v β
  have hC1 : (1 : ℝ) ≤ C := by
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · refine one_le_pow₀ (Finset.one_le_prod₀ fun p _ ↦ ?_)
      have : (0 : ℝ) ≤ (d p.1 : ℝ) := Nat.cast_nonneg _
      linarith
    · refine one_le_pow₀ ?_
      have h1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by exact_mod_cast Fintype.card_pos
      have h2 : (1 : ℝ) ≤ (Fintype.card ρ : ℝ) := by exact_mod_cast Fintype.card_pos
      nlinarith
  
  have hzmem : ∀ (h : κ) (l : ρ) (v : AbsoluteValue K ℝ), v ((z h l : K)) ≤ Pb v := by
    intro h l v
    have hmem : z h l ∈ Finset.Icc (-(B : ℤ)) (B : ℤ) := by
      rw [Finset.mem_Icc]
      have := hz h l
      omega
    exact apply_le_prod_max_one v β (Sum.inr ⟨z h l, hmem⟩)
  have hWmem : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (v : AbsoluteValue K ℝ),
      (⨆ p : ι × ι, v ((formMatrix L (sPlace Sfin a))⁻¹ p.1 p.2)) ⊔ 1 ≤ Pb v := by
    intro a v
    exact iSup_sup_one_le_prod_max_one v β (fun p : ι × ι ↦ Sum.inl (a, p.1, p.2))
      (fun p ↦ (formMatrix L (sPlace Sfin a))⁻¹ p.1 p.2) fun p ↦ rfl
  
  have hiSup : ∀ v : AbsoluteValue K ℝ, (⨆ bx, v (xc bx)) = ⨆ ν, v (P.coeff ν) :=
    fun v ↦ iSup_coeff_boxMonomial v hdeg
  have hxc0 : xc ≠ 0 := by
    obtain ⟨ν, hν⟩ := support_nonempty.mpr hP0
    obtain ⟨bx, hbx⟩ := mem_range_boxMonomial_of_mem_support hdeg hν
    refine Function.ne_iff.mpr ⟨bx, ?_⟩
    change P.coeff (boxMonomial dd bx) ≠ (0 : K)
    rw [hbx]
    exact mem_support_iff.mp hν
  
  have hJc : ∀ (a : InfinitePlace K ⊕ ↥Sfin),
      ∀ J ∈ (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I P)).support,
        ∑ j, cf (sPlace Sfin a) j * ∑ h, (J (h, j) : ℝ) / (d h : ℝ) ≤ G (sPlace Sfin a) :=
    fun a J hJ ↦ hpat a J (mem_support_iff.mp hJ)
  set t : FinitePlace K → ℝ := fun v ↦ if v ∈ Sfin then gain v.1 else 1 with htdef
  have hprodpow : ∀ v : AbsoluteValue K ℝ,
      (∏ θ, max (v (β θ)) 1 ^ (2 * Dsum)) = Pb v ^ (2 * Dsum) := fun v ↦ by
    rw [hPbdef, ← Finset.prod_pow]
  
  have hinf : ∀ w : InfinitePlace K,
      w (eval X (hasseDeriv I P))
        ≤ C * (⨆ bx, w.1 (xc bx)) * (∏ θ, max (w.1 (β θ)) 1 ^ (2 * Dsum)) * gain w.1 := by
    intro w
    have hMA : ((formMatrix L w.1)⁻¹) * formMatrix L w.1 = 1 := inv_mul_formMatrix (hLinf w)
    have hXb : ∀ (h : κ) (j : ι), w.1 (∑ i, formMatrix L w.1 j i * X (h, i))
        ≤ (Fintype.card ρ : ℝ) * Pb w.1 * Real.exp (cf w.1 j * q h) :=
      fun h j ↦ apply_form_point_le L w.1 (hQ0 h) (hPb1 w.1) (fun l ↦ hzmem h l w.1)
        (fun l j' ↦ (hy h l).1 w j') j
    have hbound := apply_eval_hasseDeriv_le_place (ρ := ρ) w.1 hMA hd hP I (hPb1 w.1)
      (hWmem (Sum.inl w) w.1) hq hD hdq hdq' hXb (hJc (Sum.inl w))
    rw [hprodpow, hiSup w.1, mul_assoc]
    exact hbound
  
  have hfin : ∀ v : FinitePlace K,
      v (eval X (hasseDeriv I P))
        ≤ (⨆ bx, v.1 (xc bx)) * (∏ θ, max (v.1 (β θ)) 1 ^ (2 * Dsum)) * t v := by
    intro v
    have hna : IsNonarchimedean (v.1 : K → ℝ) := fun a b ↦ v.add_le a b
    by_cases hv : v ∈ Sfin
    · have hMA : ((formMatrix L v.1)⁻¹) * formMatrix L v.1 = 1 :=
        inv_mul_formMatrix (hLfin v hv)
      have hXb : ∀ (h : κ) (j : ι), v.1 (∑ i, formMatrix L v.1 j i * X (h, i))
          ≤ Pb v.1 * Real.exp (cf v.1 j * q h) :=
        fun h j ↦ apply_form_point_le_of_isNonarchimedean L hna (hQ0 h) (hPb1 v.1)
          (fun l ↦ hzmem h l v.1) (fun l j' ↦ (hy h l).2.1 v hv j') j
      have hbound := apply_eval_hasseDeriv_le_place_of_isNonarchimedean hna hMA hd hP I
        (hPb1 v.1) (hWmem (Sum.inr ⟨v, hv⟩) v.1) hq hD hdq hdq' hXb (hJc (Sum.inr ⟨v, hv⟩))
      have htv : t v = gain v.1 := by rw [htdef]; simp only [hv, ite_true]
      rw [hprodpow, hiSup v.1, htv, mul_assoc]
      exact hbound
    · have hXle : ∀ p : κ × ι, v.1 (X p) ≤ Pb v.1 := fun p ↦
        apply_point_le_of_isNonarchimedean hna (hPb1 v.1) (fun l ↦ hzmem p.1 l v.1)
          (fun l i ↦ (hy p.1 l).2.2 v hv i) p.2
      have hbound := apply_eval_hasseDeriv_le_of_isNonarchimedean hna hP I
        (hPb1 v.1) hXle
      have htv : t v = 1 := by rw [htdef]; simp only [hv, ite_false]
      rw [hprodpow, hiSup v.1, htv, mul_one]
      exact hbound
  
  have hmain := one_le_of_forall_apply_le (Sinf := (Finset.univ : Finset (InfinitePlace K)))
    (Sfin := Sfin) hne hxc0 β (fun _ ↦ 2 * Dsum) hC1 (s := fun w : InfinitePlace K ↦ gain w.1)
    (t := t) (fun w ↦ Real.exp_nonneg _) (fun w hw ↦ absurd (Finset.mem_univ w) hw)
    (fun v hv ↦ by rw [htdef]; simp only [hv, ite_false]) hinf hfin
  
  have hgpos : ∀ v : AbsoluteValue K ℝ, (0 : ℝ) < gain v := fun v ↦ by
    rw [hgaindef]; exact Real.exp_pos _
  have htpos : ∀ v ∈ Sfin, (0 : ℝ) < t v := fun v hv ↦ by
    rw [htdef]; simp only [hv, ite_true]; exact hgpos v.1
  have hpos1 : (0 : ℝ) < C ^ Height.totalWeight K := by positivity
  have hpos2 : (0 : ℝ) < Height.mulHeight xc :=
    lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight xc)
  have hpos3 : (0 : ℝ) < ∏ θ, Height.mulHeight₁ (β θ) ^ (2 * Dsum) :=
    Finset.prod_pos fun θ _ ↦
      pow_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) _
  have hpos4 : (0 : ℝ) < (∏ w : InfinitePlace K, gain w.1 ^ w.mult) * ∏ v ∈ Sfin, t v :=
    mul_pos (Finset.prod_pos fun w _ ↦ pow_pos (hgpos w.1) _)
      (Finset.prod_pos fun v hv ↦ htpos v hv)
  have hlog := Real.log_nonneg hmain
  rw [Real.log_mul (by positivity) hpos4.ne', Real.log_mul (by positivity) hpos3.ne',
    Real.log_mul hpos1.ne' hpos2.ne'] at hlog
  
  have hL1 : Real.log (C ^ Height.totalWeight K) = (Height.totalWeight K : ℝ) * Real.log C :=
    Real.log_pow _ _
  have hL2 : Real.log (Height.mulHeight xc) = P.logHeight := by
    rw [MvPolynomial.logHeight_eq_log_mulHeight, MvPolynomial.mulHeight_eq_mulHeight_coeff_box P
      hdeg]
  have hL3 : Real.log (∏ θ, Height.mulHeight₁ (β θ) ^ (2 * Dsum))
      = 2 * (Dsum : ℝ) * ∑ θ, Real.log (Height.mulHeight₁ (β θ)) := by
    rw [Real.log_prod fun θ _ ↦
      (pow_pos (lt_of_lt_of_le zero_lt_one (Height.one_le_mulHeight₁ _)) _).ne']
    have hterm : ∀ θ, Real.log (Height.mulHeight₁ (β θ) ^ (2 * Dsum))
        = 2 * (Dsum : ℝ) * Real.log (Height.mulHeight₁ (β θ)) := by
      intro θ
      rw [Real.log_pow]
      push_cast
      ring
    rw [Finset.sum_congr rfl fun θ _ ↦ hterm θ, ← Finset.mul_sum]
  have e1 : ∀ v : AbsoluteValue K ℝ, Real.log (gain v)
      = D * G v + (∑ h, q h) * ∑ j, |cf v j| := by
    intro v
    simp only [hgaindef, Real.log_exp]
  have hL4 : Real.log ((∏ w : InfinitePlace K, gain w.1 ^ w.mult) * ∏ v ∈ Sfin, t v)
      = D * (∑ v : InfinitePlace K, (v.mult : ℝ) * G v.1 + ∑ v ∈ Sfin, G v.1)
        + (∑ h, q h) * approxAbsWeight Sfin cf := by
    rw [Real.log_mul (Finset.prod_pos fun w _ ↦ pow_pos (hgpos w.1) _).ne'
        (Finset.prod_pos fun v hv ↦ htpos v hv).ne',
      Real.log_prod fun w _ ↦ (pow_pos (hgpos w.1) _).ne',
      Real.log_prod fun v hv ↦ (htpos v hv).ne']
    have e2 : ∑ w : InfinitePlace K, Real.log (gain w.1 ^ w.mult)
        = D * (∑ w : InfinitePlace K, (w.mult : ℝ) * G w.1)
          + (∑ h, q h) * ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ j, |cf w.1 j| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      rw [Real.log_pow, e1]
      ring
    have e3 : ∑ v ∈ Sfin, Real.log (t v)
        = D * (∑ v ∈ Sfin, G v.1) + (∑ h, q h) * ∑ v ∈ Sfin, ∑ j, |cf v.1 j| := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have htv : t v = gain v.1 := by rw [htdef]; simp only [hv, ite_true]
      rw [htv, e1]
    rw [e2, e3, approxAbsWeight]
    ring
  rw [hL1, hL2, hL3, hL4] at hlog
  linarith



 
set_option maxHeartbeats 800000 in
theorem subspace_key_inequality
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    {cf : AbsoluteValue K ℝ → ι → ℝ}
    (hLinf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLfin : ∀ w ∈ Sfin, LinearIndependent K (L w.1))
    {Q : κ → ℝ} (hQ : ∀ h, 1 < Q h)
    {y : κ → ρ → ι → K} (hy : ∀ h l, y h l ∈ approxDomain Sfin L cf (Q h))
    {B : ℕ} {z : κ → ρ → ℤ} (hz : ∀ h l, (z h l).natAbs ≤ B)
    {d : κ → ℕ} (hd : ∀ h, 0 < d h) {D : ℝ} (hD : 0 ≤ D)
    (hdq : ∀ h, D ≤ (d h : ℝ) * Real.log (Q h))
    (hdq' : ∀ h, (d h : ℝ) * Real.log (Q h) ≤ D + Real.log (Q h))
    {P : MvPolynomial (κ × ι) K} (hP0 : P ≠ 0) (hP : IsMultiHomogeneous d P)
    {I : κ × ι →₀ ℕ}
    (hne : eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : K) * y p.1 l p.2) (hasseDeriv I P) ≠ 0)
    {Δ mean : ℝ}
    (hpat : ∀ (a : InfinitePlace K ⊕ ↥Sfin) (J : κ × ι →₀ ℕ),
      (blockSubst (formMatrix L (sPlace Sfin a))⁻¹ (hasseDeriv I P)).coeff J ≠ 0 →
      ∀ j, |(∑ h, (J (h, j) : ℝ) / (d h : ℝ)) - mean| ≤ Δ) :
    0 ≤ (Height.totalWeight K : ℝ)
        * Real.log ((∏ p : κ × ι, ((d p.1 : ℝ) + 1)) ^ 2
          * (2 * Fintype.card ι * Fintype.card ρ : ℝ) ^ (∑ h, d h))
      + P.logHeight
      + 2 * ((∑ h, d h : ℕ) : ℝ) * ∑ θ, Real.log (Height.mulHeight₁ (refFamily L Sfin B θ))
      + D * (mean * approxWeight Sfin cf + Δ * approxAbsWeight Sfin cf)
      + (∑ h, Real.log (Q h)) * approxAbsWeight Sfin cf := by
  have h := subspace_key_inequality_of_sum_le hLinf hLfin hQ hy hz hd hD hdq hdq' hP0 hP hne
    (fun v ↦ mean * ∑ j, cf v j + Δ * ∑ j, |cf v j|)
    fun a J hJ ↦ MvPolynomial.sum_mul_le_of_abs_sub_le (hpat a J hJ)
  have e : ∑ v : InfinitePlace K, (v.mult : ℝ) * (mean * ∑ j, cf v.1 j + Δ * ∑ j, |cf v.1 j|)
      + ∑ v ∈ Sfin, (mean * ∑ j, cf v.1 j + Δ * ∑ j, |cf v.1 j|)
      = mean * approxWeight Sfin cf + Δ * approxAbsWeight Sfin cf := by
    have h1 : ∀ v : InfinitePlace K,
        (v.mult : ℝ) * (mean * ∑ j, cf v.1 j + Δ * ∑ j, |cf v.1 j|)
          = mean * ((v.mult : ℝ) * ∑ j, cf v.1 j) + Δ * ((v.mult : ℝ) * ∑ j, |cf v.1 j|) :=
      fun v ↦ by ring
    simp only [approxWeight, approxAbsWeight, h1, Finset.sum_add_distrib, ← Finset.mul_sum]
    ring
  rwa [e] at h



end KeyInequality

end NumberField

end

end
end BaysSec_238

section BaysSec_239




 








































 

 public section

open Finset Module NumberField NumberField.mixedEmbedding exteriorPower

namespace Real

 
set_option maxHeartbeats 800000 in
theorem abs_logb_le {Q X G : ℝ} (hQ : 1 < Q) (hX : 0 < X) (h1 : Q ^ (-G) ≤ X) (h2 : X ≤ Q ^ G) :
    |Real.logb Q X| ≤ G := by
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ
  have hlogQ : 0 < Real.log Q := Real.log_pos hQ
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · rw [Real.logb, le_div_iff₀ hlogQ]
    have h := Real.log_le_log (Real.rpow_pos_of_pos hQ0 (-G)) h1
    rwa [Real.log_rpow hQ0] at h
  · rw [Real.logb, div_le_iff₀ hlogQ]
    have h := Real.log_le_log hX h2
    rwa [Real.log_rpow hQ0] at h



 
set_option maxHeartbeats 800000 in
theorem le_div_of_rpow_pow_le {a W Q C : ℝ} {s N : ℕ} (hQ : 1 < Q) (hs : 0 < s)
    (hsN : s ≤ N ^ 2) (hW : W < 0) (hC : 1 ≤ C)
    (hlogQ : 2 * Real.log C ≤ (-W) * Real.log Q) (h : (Q ^ a) ^ s ≤ C * Q ^ W) :
    a ≤ W / (2 * (N : ℝ) ^ 2) := by
  have hQ0 : (0 : ℝ) < Q := lt_trans one_pos hQ
  have hlog : 0 < Real.log Q := Real.log_pos hQ
  have hpow : (Q ^ a) ^ s = Q ^ (a * s) := by
    rw [← Real.rpow_natCast (Q ^ a) s, ← Real.rpow_mul hQ0.le]
  rw [hpow] at h
  have hlogle : a * s * Real.log Q ≤ Real.log C + W * Real.log Q := by
    have hle := Real.log_le_log (Real.rpow_pos_of_pos hQ0 _) h
    rwa [Real.log_rpow hQ0, Real.log_mul (by linarith) (Real.rpow_pos_of_pos hQ0 W).ne',
      Real.log_rpow hQ0] at hle
  have hs0 : (0 : ℝ) < s := by exact_mod_cast hs
  have hsN' : (s : ℝ) ≤ (N : ℝ) ^ 2 := by exact_mod_cast hsN
  have hN0 : (0 : ℝ) < (N : ℝ) ^ 2 := lt_of_lt_of_le hs0 hsN'
  have hhalf : a * s ≤ W / 2 := by
    have : a * s * Real.log Q ≤ (W / 2) * Real.log Q := by nlinarith
    exact le_of_mul_le_mul_right (by linarith) hlog
  have hwc : a < 0 := by nlinarith
  rw [le_div_iff₀ (by positivity)]
  have hstep : a * (2 * (N : ℝ) ^ 2) ≤ a * (2 * s) :=
    mul_le_mul_of_nonpos_left (by linarith) hwc.le
  nlinarith

end Real

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Classical in


 
noncomputable def wedgeWeightConst (Sfin : Finset (FinitePlace K))
    (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)) (C : ℝ) (p : ℕ) : ℝ :=
  max (max (C ^ (Fintype.card (Set.powersetCard ι p) * finrank ℚ K) *
      (2 ^ (finrank ℚ K * Fintype.card ι) *
        (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ Fintype.card ι) /
          approxConst Sfin L) ^ ((Fintype.card ι - 1).choose (p - 1))) 1 ^
      (Fintype.card ι ^ 2) *
    (2 ^ (finrank ℚ K * Fintype.card ι) / ((finrank ℚ K * Fintype.card ι).factorial *
      integralBasisHouse K ^ (finrank ℚ K * Fintype.card ι) * approxConst Sfin L))⁻¹) 1

omit [LinearOrder ι] in
open scoped Classical in




 
set_option maxHeartbeats 800000 in
theorem exists_forall_approxWeight_wedgeExponent_le [Nonempty ι]
    {Sfin : Finset (FinitePlace K)} {L : AbsoluteValue K ℝ → ι → Dual K (ι → K)}
    (hLInf : ∀ w : InfinitePlace K, LinearIndependent K (L w.1))
    (hLFin : ∀ v ∈ Sfin, LinearIndependent K (L v.1)) {c : AbsoluteValue K ℝ → ι → ℝ}
    (hc : approxWeight Sfin c < 0) {C : ℝ} (hC : 0 < C) {k p : ℕ}
    (hkp : k + p = Fintype.card ι) (hp : 0 < p) :
    ∃ Q₂ : ℝ, 1 < Q₂ ∧ Q₂ = max 2 (Real.exp (2 * Real.log (wedgeWeightConst Sfin L C p) /
        (-approxWeight Sfin c))) ∧ ∀ Q : ℝ, Q₂ ≤ Q → ∀ R : ℕ, 1 ≤ R → R ≤ k →
      (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
          successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k) ^ (Fintype.card ι - R)
        ≤ (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q)
            (Fintype.card ι - 1))⁻¹ →
      ∀ c' : AbsoluteValue K ℝ → Set.powersetCard ι p → ℝ,
      Q ^ approxWeight Sfin c' =
        Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
          (C ^ Fintype.card (Set.powersetCard ι p) *
            (∏ j ∈ Finset.range (Fintype.card ι),
              successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) j) ^
                (Fintype.card ι - 1).choose (p - 1) *
              (successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) (k - 1) /
                successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) k)) ^
            finrank ℚ K →
        approxWeight Sfin c' ≤ approxWeight Sfin c / (2 * (Fintype.card ι : ℝ) ^ 2) := by
  set N := Fintype.card ι with hN
  set d := finrank ℚ K with hd
  set W := approxWeight Sfin c with hW
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set a₂ : ℝ := 2 ^ (d * N) *
    (∏ v ∈ Sfin, (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ N) / approxConst Sfin L with ha₂
  set C₁ : ℝ := C ^ (M * d) * a₂ ^ ((N - 1).choose (p - 1)) with hC₁
  set A₃ : ℝ := 2 ^ (d * N) / ((d * N).factorial * integralBasisHouse K ^ (d * N) *
    approxConst Sfin L) with hA₃
  have hconst : 0 < approxConst Sfin L := approxConst_pos hLInf hLFin
  have hA₃0 : 0 < A₃ := by
    have := zero_lt_one.trans_le (one_le_integralBasisHouse K)
    rw [hA₃]
    positivity
  have ha₂0 : 0 ≤ a₂ := by
    rw [ha₂]
    positivity
  have hC₁0 : 0 ≤ C₁ := by
    rw [hC₁]
    positivity
  set C₂ : ℝ := max (max C₁ 1 ^ (N ^ 2) * A₃⁻¹) 1 with hC₂
  have hC₂1 : 1 ≤ C₂ := le_max_right _ _
  have hC₂0 : 0 < C₂ := lt_of_lt_of_le one_pos hC₂1
  refine ⟨max 2 (Real.exp (2 * Real.log C₂ / (-W))), lt_of_lt_of_le one_lt_two (le_max_left _ _),
    by rw [hC₂, hC₁, ha₂, hA₃, wedgeWeightConst], fun Q hQ R hR1 hRk hjump c' hc' ↦ ?_⟩
  have hQ2 : (2 : ℝ) ≤ Q := le_trans (le_max_left _ _) hQ
  have hQ1 : (1 : ℝ) < Q := by linarith
  have hQ0 : (0 : ℝ) < Q := by linarith
  have hlogQ : 2 * Real.log C₂ ≤ (-W) * Real.log Q := by
    have hexp : Real.exp (2 * Real.log C₂ / (-W)) ≤ Q := le_trans (le_max_right _ _) hQ
    have hle : 2 * Real.log C₂ / (-W) ≤ Real.log Q := by
      have := Real.log_le_log (Real.exp_pos _) hexp
      rwa [Real.log_exp] at this
    rw [div_le_iff₀ (by linarith)] at hle
    linarith
  set μ := successiveMinimum (approxModule Sfin L c Q) (approxBody L c Q) with hμ
  have hDt : DiscreteTopology (approxLattice Sfin L c Q) :=
    discreteTopology_approxLattice hLFin c hQ0.ne'
  have : DiscreteTopology (approxModule Sfin L c Q).mixedImage := hDt
  have hZ : IsZLattice ℝ (approxLattice Sfin L c Q) := isZLattice_approxLattice hLFin c hQ0.ne'
  have : IsZLattice ℝ (approxModule Sfin L c Q).mixedImage := hZ
  have hNpos : 0 < N := Fintype.card_pos
  have hkN : k < N := by omega
  have hμpos : ∀ j, j < N → 0 < μ j := fun j hj ↦
    successiveMinimum_pos _ (convex_approxBody L c Q) (fun z hz ↦ neg_mem_approxBody hz)
      ⟨0, mem_interior_iff_mem_nhds.2 (approxBody_mem_nhds_zero L c hQ0)⟩
      (isBounded_approxBody hLInf c Q) hj
  set r : ℝ := μ (k - 1) / μ k with hr
  have hr0 : 0 ≤ r := le_of_lt (div_pos (hμpos _ (by omega)) (hμpos k hkN))
  set s : ℕ := N * (N - R) with hs
  have hs0 : 0 < s := Nat.mul_pos hNpos (by omega)
  have hsN : s ≤ N ^ 2 := by
    rw [hs, sq]
    exact Nat.mul_le_mul_left N (by omega)
  have hmink := le_successiveMinimum_approx_pow (Sfin := Sfin) (L := L) hLInf hLFin c hQ0
  have hchain : r ^ (d * s) ≤ A₃⁻¹ * Q ^ W := by
    have h1 : r ^ (d * s) = (r ^ (N - R)) ^ (d * N) := by
      rw [← pow_mul]
      congr 1
      rw [hs]
      ring
    have h2 : (r ^ (N - R)) ^ (d * N) ≤ ((μ (N - 1))⁻¹) ^ (d * N) :=
      pow_le_pow_left₀ (pow_nonneg hr0 _) hjump _
    have h4 : (μ (N - 1) ^ (d * N))⁻¹ ≤ (A₃ * Q ^ (-W))⁻¹ := inv_anti₀ (by positivity) hmink
    calc r ^ (d * s) = (r ^ (N - R)) ^ (d * N) := h1
      _ ≤ ((μ (N - 1))⁻¹) ^ (d * N) := h2
      _ = (μ (N - 1) ^ (d * N))⁻¹ := by rw [inv_pow]
      _ ≤ (A₃ * Q ^ (-W))⁻¹ := h4
      _ = A₃⁻¹ * Q ^ W := by rw [mul_inv, Real.rpow_neg hQ0.le, inv_inv]
  have hwedge := rpow_approxWeight_le_of_eq hLInf hLFin c hQ1 hC hkp hp hc'
  have hQw0 : (0 : ℝ) ≤ Q ^ approxWeight Sfin (c') :=
    (Real.rpow_pos_of_pos hQ0 _).le
  have hfinal : (Q ^ approxWeight Sfin (c')) ^ s ≤ C₂ * Q ^ W := by
    have h1 : (Q ^ approxWeight Sfin (c')) ^ s ≤ (C₁ * r ^ d) ^ s :=
      pow_le_pow_left₀ hQw0 hwedge s
    have h2 : (C₁ * r ^ d) ^ s = C₁ ^ s * r ^ (d * s) := by
      rw [mul_pow, ← pow_mul]
    have h3 : C₁ ^ s ≤ max C₁ 1 ^ (N ^ 2) :=
      le_trans (pow_le_pow_left₀ hC₁0 (le_max_left _ _) s)
        (pow_le_pow_right₀ (le_max_right _ _) hsN)
    have h4 : C₁ ^ s * r ^ (d * s) ≤ max C₁ 1 ^ (N ^ 2) * (A₃⁻¹ * Q ^ W) :=
      mul_le_mul h3 hchain (pow_nonneg hr0 _) (by positivity)
    have h5 : max C₁ 1 ^ (N ^ 2) * (A₃⁻¹ * Q ^ W) ≤ C₂ * Q ^ W := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.rpow_nonneg hQ0.le _)
    rw [h2] at h1
    linarith
  exact Real.le_div_of_rpow_pow_le hQ1 hs0 hsN hc hC₂1 hlogQ hfinal

end NumberField
end
end BaysSec_239

section BaysSec_240

open Filter
namespace Q475

set_option maxHeartbeats 800000 in
theorem finite_rank (HL : LaurentLog) (HC : LaurentConstant) (HG : Gunaydin)
    (hdiv : FunctionFieldDivisors) (hder : FunctionFieldDerivations)
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (ht : Toric V) (hc : TorusClosed V)
    (hir : Irred V) (hfree : MultFree V) (hd : DimLE V n)
    (hs : (pureStabilizer V).Finite) (Λ : AddSubgroup (Fin n → ℂ))
    (Γ : Submodule ℚ ℂ) (hΓ : Γ.FG) (hx : ∀ x ∈ Λ, ∀ i, x i ∈ Γ) :
    ¬ DenseGraph V Λ := by
  classical
  intro h
  obtain ⟨U,hU⟩ := generic_filter V Λ hir h
  haveI : Module.Finite ℚ Γ := (Module.Finite.iff_fg).mpr hΓ
  let β := Module.finBasis ℚ Γ
  have hli := β.linearIndependent.map' Γ.subtype (Submodule.ker_subtype Γ)
  have hr : ∀ x ∈ Λ, ∀ i, x i ∈ Submodule.span ℚ (Set.range (Γ.subtype ∘ β)) := by
    intro x hm i
    rw [Set.range_comp, ← Submodule.map_span, β.span_eq, Submodule.map_top,
      Submodule.range_subtype]
    exact hx x hm i
  obtain ⟨B,γ,G,hspan,hfg,hh⟩ := denominator_reduction HG V ht hc hs Λ
    (Γ.subtype ∘ β) hli hr U hU
  have hxG : ∀ᶠ a in (U : Filter (Hits V Λ)), a.val ∈ G := hh.mono fun _ ha => ha.2.1
  obtain ⟨b,hb,hal⟩ := algebraic_coset_of_blocks hdiv hder U (fun a => a.val)
    G hfg hxG B hspan (hh.mono fun _ ha => ha.1)
  exact coset_contradiction HL HC hn V hir hfree hd Λ U hU G hfg hxG b hb hal

end Q475
end BaysSec_240

section BaysSec_241




 













































































































 

 public section

open Height MvPolynomial Module

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]







 


 
noncomputable def rothEps (κ : ℝ) : ℝ := (1 / 2 - 1 / κ) / 16


 
noncomputable def rothClassSize (κ : ℝ) (s : ℕ) : ℕ := ⌈2 * (s : ℝ) / (1 / 2 - 1 / κ)⌉₊ + 1




 
noncomputable def rothChainLength (κ : ℝ) (s r : ℕ) : ℕ :=
  ⌈Real.log (2 * (r : ℝ) * s + 1) / (6 * rothEps κ ^ 2)⌉₊


 
noncomputable def rothRatio (κ : ℝ) (s r : ℕ) : ℝ := 2 / rothEps κ ^ 2 ^ rothChainLength κ s r









 
noncomputable def rothDelta (κ : ℝ) (s r : ℕ) (rF : ℝ) : ℝ :=
  min (rothEps κ ^ 2 ^ rothChainLength κ s r / (12 * ((rothChainLength κ s r : ℝ) + 1)))
    ((κ * (1 - (s : ℝ) / rothClassSize κ s) * (1 / 2 - 4 * rothEps κ) - 1)
      / (2 * (8 * rF * s + 8)))

 
set_option maxHeartbeats 800000 in
theorem rothEps_spec {κ : ℝ} (hκ : 2 < κ) :
    0 < rothEps κ ∧ rothEps κ < 1 / 2 ∧ 0 < 1 / 2 - 4 * rothEps κ := by
  have hκ0 : (0 : ℝ) < κ := by linarith
  have hη0 : 0 < 1 / 2 - 1 / κ := by
    have h : 1 / κ < 1 / 2 := by
      rw [div_lt_div_iff₀ hκ0 two_pos]
      linarith
    linarith
  have hη1 : 1 / 2 - 1 / κ < 1 / 2 := by
    have : (0 : ℝ) < 1 / κ := by positivity
    linarith
  unfold rothEps
  exact ⟨by positivity, by linarith, by linarith⟩


 
set_option maxHeartbeats 800000 in
theorem rothClassSize_spec {κ : ℝ} (hκ : 2 < κ) (s : ℕ) :
    0 < rothClassSize κ s ∧ (s : ℝ) / rothClassSize κ s ≤ 1 ∧
      1 < κ * (1 - (s : ℝ) / rothClassSize κ s) * (1 / 2 - 4 * rothEps κ) := by
  have hκ0 : (0 : ℝ) < κ := by linarith
  obtain ⟨η, hηdef⟩ : ∃ η : ℝ, η = 1 / 2 - 1 / κ := ⟨_, rfl⟩
  have hη0 : 0 < η := by
    rw [hηdef]
    have h : 1 / κ < 1 / 2 := by
      rw [div_lt_div_iff₀ hκ0 two_pos]
      linarith
    linarith
  have hη1 : η < 1 / 2 := by
    rw [hηdef]
    have : (0 : ℝ) < 1 / κ := by positivity
    linarith
  have hε : rothEps κ = η / 16 := by rw [rothEps, hηdef]
  have hNdef : (rothClassSize κ s : ℝ) = (⌈2 * (s : ℝ) / η⌉₊ : ℝ) + 1 := by
    rw [rothClassSize, hηdef]
    push_cast
    ring
  have hNbig : 2 * (s : ℝ) / η < (rothClassSize κ s : ℝ) := by
    rw [hNdef]
    linarith [Nat.le_ceil (2 * (s : ℝ) / η)]
  have hNpos : (0 : ℝ) < (rothClassSize κ s : ℝ) := by
    rw [hNdef]
    positivity
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  rw [div_lt_iff₀ hη0] at hNbig
  refine ⟨Nat.succ_pos _, ?_, ?_⟩
  · rw [div_le_one hNpos]
    nlinarith [mul_lt_mul_of_pos_left hη1 hNpos]
  rw [hε]
  set N : ℝ := (rothClassSize κ s : ℝ) with hN
  have hx : (s : ℝ) / N < η / 2 := by
    rw [div_lt_div_iff₀ hNpos two_pos]
    linarith
  have hx0 : (0 : ℝ) ≤ (s : ℝ) / N := by positivity
  have h1 : (1 / 2 - 4 * (η / 16)) - (s : ℝ) / N
      ≤ (1 - (s : ℝ) / N) * (1 / 2 - 4 * (η / 16)) := by nlinarith
  have hinv : κ * (1 / κ) = 1 := by field_simp
  have hstep1 : κ * ((1 / 2 - 4 * (η / 16)) - (s : ℝ) / N)
      ≤ κ * ((1 - (s : ℝ) / N) * (1 / 2 - 4 * (η / 16))) :=
    mul_le_mul_of_nonneg_left h1 hκ0.le
  have hk : 1 / κ < (1 / 2 - 4 * (η / 16)) - (s : ℝ) / N := by
    have hkk : 1 / κ = 1 / 2 - η := by rw [hηdef]; ring
    rw [hkk]
    linarith
  have hstep2 : 1 < κ * ((1 / 2 - 4 * (η / 16)) - (s : ℝ) / N) := by
    calc (1 : ℝ) = κ * (1 / κ) := hinv.symm
      _ < κ * ((1 / 2 - 4 * (η / 16)) - (s : ℝ) / N) := mul_lt_mul_of_pos_left hk hκ0
  rw [mul_assoc]
  linarith


 
set_option maxHeartbeats 800000 in
theorem rothChainLength_spec {κ : ℝ} (hκ : 2 < κ) (s r : ℕ) :
    (r : ℝ) * s * Real.exp (-(6 * ((rothChainLength κ s r : ℝ) + 1) * rothEps κ ^ 2)) < 1 / 2 := by
  obtain ⟨hε0, -, -⟩ := rothEps_spec hκ
  set ε := rothEps κ with hεdef
  have hr0 : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg _
  have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg _
  have hY : (0 : ℝ) < 2 * (r : ℝ) * s + 1 := by positivity
  have hε2 : (0 : ℝ) < 6 * ε ^ 2 := by positivity
  have hm : (rothChainLength κ s r : ℝ)
      = (⌈Real.log (2 * (r : ℝ) * s + 1) / (6 * ε ^ 2)⌉₊ : ℝ) := by
    rw [rothChainLength]
  rw [hm]
  have hmbig : Real.log (2 * (r : ℝ) * s + 1)
      < 6 * ((⌈Real.log (2 * (r : ℝ) * s + 1) / (6 * ε ^ 2)⌉₊ : ℝ) + 1) * ε ^ 2 := by
    have h := Nat.le_ceil (Real.log (2 * (r : ℝ) * s + 1) / (6 * ε ^ 2))
    rw [div_le_iff₀ hε2] at h
    nlinarith
  have h1 : Real.exp (-(6 * ((⌈Real.log (2 * (r : ℝ) * s + 1)
        / (6 * ε ^ 2)⌉₊ : ℝ) + 1) * ε ^ 2))
      ≤ 1 / (2 * (r : ℝ) * s + 1) := by
    rw [show (1 : ℝ) / (2 * (r : ℝ) * s + 1)
        = Real.exp (-(Real.log (2 * (r : ℝ) * s + 1))) by
      rw [Real.exp_neg, Real.exp_log hY, one_div]]
    exact Real.exp_le_exp.mpr (by linarith)
  calc (r : ℝ) * s * Real.exp (-(6 * ((⌈Real.log
          (2 * (r : ℝ) * s + 1) / (6 * ε ^ 2)⌉₊ : ℝ) + 1) * ε ^ 2))
      ≤ (r : ℝ) * s * (1 / (2 * (r : ℝ) * s + 1)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = ((r : ℝ) * s) / (2 * (r : ℝ) * s + 1) := by rw [mul_one_div]
    _ < 1 / 2 := by
        rw [div_lt_div_iff₀ hY two_pos]
        nlinarith

 
set_option maxHeartbeats 800000 in
theorem one_le_rothRatio {κ : ℝ} (hκ : 2 < κ) (s r : ℕ) : 1 ≤ rothRatio κ s r := by
  obtain ⟨hε0, hε1, -⟩ := rothEps_spec hκ
  have hσ0 : 0 < rothEps κ ^ 2 ^ rothChainLength κ s r := pow_pos hε0 _
  have hσ1 : rothEps κ ^ 2 ^ rothChainLength κ s r ≤ 1 / 2 :=
    le_trans (pow_le_of_le_one hε0.le (by linarith) (by positivity)) hε1.le
  rw [rothRatio, le_div_iff₀ hσ0]
  linarith


 
set_option maxHeartbeats 800000 in
theorem rothDelta_spec {κ : ℝ} (hκ : 2 < κ) (s r : ℕ) {rF : ℝ} (hrF : 0 ≤ rF) :
    0 < rothDelta κ s r rF ∧
      12 * ((rothChainLength κ s r : ℝ) + 1) * rothDelta κ s r rF
        ≤ rothEps κ ^ 2 ^ rothChainLength κ s r ∧
      2 * (8 * rF * s + 8) * rothDelta κ s r rF
        ≤ κ * (1 - (s : ℝ) / rothClassSize κ s) * (1 / 2 - 4 * rothEps κ) - 1 := by
  obtain ⟨hε0, -, -⟩ := rothEps_spec hκ
  have hΘ := (rothClassSize_spec hκ s).2.2
  have hm : (0 : ℝ) < (rothChainLength κ s r : ℝ) + 1 := by positivity
  have hW : (0 : ℝ) < 2 * (8 * rF * s + 8) := by positivity
  refine ⟨lt_min (by positivity) (div_pos (by linarith) hW), ?_, ?_⟩
  · rw [← le_div_iff₀' (by positivity)]
    exact min_le_left _ _
  · rw [← le_div_iff₀' hW]
    exact min_le_right _ _

 
set_option maxHeartbeats 800000 in
theorem rothDelta_pos {κ : ℝ} (hκ : 2 < κ) (s r : ℕ) {rF : ℝ} (hrF : 0 ≤ rF) :
    0 < rothDelta κ s r rF :=
  (rothDelta_spec hκ s r hrF).1

 


 
set_option maxHeartbeats 800000 in
theorem max_apply_one_le_mulHeight₁_sPlaceAbsValue {Sinf : Finset (InfinitePlace K)}
    {Sfin : Finset (FinitePlace K)} {w : AbsoluteValue K ℝ → AbsoluteValue F ℝ}
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (a : ↥Sinf ⊕ ↥Sfin) (x : F) : max (w (sPlaceAbsValue a) x) 1 ≤ mulHeight₁ x := by
  rcases a with v | v
  · have := hwInf v.1 v.2
    exact max_apply_one_le_mulHeight₁_of_liesOver_infinitePlace v.1 (w v.1.1) x
  · have := hwFin v.1 v.2
    exact max_apply_one_le_mulHeight₁_of_liesOver_finitePlace v.1 (w v.1.1) x


 
private theorem bp241_roth_no_moving_chain_aux (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    {κ : ℝ} (hκ0 : 0 < κ) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2)
    (hε4 : 0 < 1 / 2 - 4 * ε) {N : ℕ}
    (hΘ : 1 < κ * (1 - ((Sinf.card + Sfin.card : ℕ) : ℝ) / N) * (1 / 2 - 4 * ε)) {mnum : ℕ}
    (hfeasA : (finrank K F : ℝ) * ((Sinf.card + Sfin.card : ℕ) : ℝ)
      * Real.exp (-(6 * ((mnum : ℝ) + 1) * ε ^ 2)) < 1 / 2)
    {δ : ℝ} (hδ0 : 0 < δ) (hδσ : 12 * ((mnum : ℝ) + 1) * δ ≤ ε ^ 2 ^ mnum)
    (hδΘ : 2 * (8 * (finrank ℚ F : ℝ) * ((Sinf.card + Sfin.card : ℕ) : ℝ) + 8) * δ
      ≤ κ * (1 - ((Sinf.card + Sfin.card : ℕ) : ℝ) / N) * (1 / 2 - 4 * ε) - 1) :
    ∀ lam : (↥Sinf ⊕ ↥Sfin) → ℝ, (∀ a, 0 ≤ lam a) →
      1 - ((Sinf.card + Sfin.card : ℕ) : ℝ) / N ≤ ∑ a, lam a →
      ∀ (α : Fin (mnum + 1) → AbsoluteValue K ℝ → F) (β : Fin (mnum + 1) → K),
        (∀ j, 1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α j (sPlaceAbsValue a))
          ≤ δ * absLogHeight₁ (β j)) →
        (∀ j : Fin mnum, 2 / ε ^ 2 ^ mnum * logHeight₁ (β j.castSucc) ≤ logHeight₁ (β j.succ)) →
        ¬ ∀ j a, localApprox Sinf Sfin w (α j) a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a) := by
  have hwA : ∀ a : ↥Sinf ⊕ ↥Sfin, (w (sPlaceAbsValue a)).LiesOver (sPlaceAbsValue a) := by
    rintro (v | v)
    · exact hwInf v v.2
    · exact hwFin v v.2
  set SA : ℕ := Sinf.card + Sfin.card with hSAdef
  have hSAcard : Fintype.card (↥Sinf ⊕ ↥Sfin) = SA := by
    rw [hSAdef, Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  clear_value SA
  set Θ : ℝ := κ * (1 - (SA : ℝ) / N) * (1 / 2 - 4 * ε) with hΘdef
  clear_value Θ
  have hΘ1 : (0 : ℝ) < Θ - 1 := by linarith
  rw [← hSAcard] at hfeasA
  
  set σ : ℝ := ε ^ 2 ^ mnum with hσdef
  have hσ0 : (0 : ℝ) < σ := pow_pos hε0 _
  have hσ1 : σ ≤ 1 / 2 := by
    rw [hσdef]
    calc ε ^ 2 ^ mnum ≤ ε ^ 1 := pow_le_pow_of_le_one hε0.le (by linarith) Nat.one_le_two_pow
      _ = ε := pow_one _
      _ ≤ 1 / 2 := hε1.le
  clear_value σ
  set tw : ℕ := totalWeight K with htwdef
  have htw1 : (1 : ℝ) ≤ (tw : ℝ) := by
    rw [htwdef]
    exact_mod_cast totalWeight_pos K
  clear_value tw
  set Wsum : ℕ := ∑ a : ↥Sinf ⊕ ↥Sfin, sPlaceWeight a with hWdef
  clear_value Wsum
  set rF : ℝ := (finrank ℚ F : ℝ) with hrFdef
  have hrF1 : (1 : ℝ) ≤ rF := by
    rw [hrFdef]
    exact_mod_cast Module.finrank_pos
  set Mind : ℝ := 2 / σ with hMdef
  have hM1 : (1 : ℝ) ≤ Mind := by
    rw [hMdef, le_div_iff₀ hσ0]
    linarith
  clear_value Mind
  have hm1 : (0 : ℝ) < (mnum : ℝ) + 1 := by positivity
  have hW0 : (0 : ℝ) ≤ (Wsum : ℝ) := Nat.cast_nonneg _
  have hWle : (Wsum : ℝ) ≤ 2 * (SA : ℝ) := by
    rw [hWdef, hSAdef]
    exact_mod_cast sum_sPlaceWeight_le
  have hδΘ : 2 * (4 * rF * (Wsum : ℝ) + 8) * δ ≤ Θ - 1 := by
    have h1 : 4 * rF * (Wsum : ℝ) ≤ 8 * rF * (SA : ℝ) := by nlinarith
    have h2 : 2 * (4 * rF * (Wsum : ℝ) + 8) * δ ≤ 2 * (8 * rF * (SA : ℝ) + 8) * δ :=
      mul_le_mul_of_nonneg_right (by linarith) hδ0.le
    linarith
  have hδ1 : δ ≤ 1 := by
    have := mul_nonneg (Nat.cast_nonneg mnum : (0 : ℝ) ≤ mnum) hδ0.le
    linarith
  intro lam hlam0 hlamsum α β hαβ hchain hblocal
  
  set Hα : Fin (mnum + 1) → ℝ :=
    fun j ↦ ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α j (sPlaceAbsValue a)) with hHαdef
  have hHα0 : ∀ j, 0 ≤ Hα j := fun j ↦ Finset.sum_nonneg fun a _ ↦ absLogHeight₁_nonneg _
  have hsingle : ∀ j a, absLogHeight₁ (α j (sPlaceAbsValue a)) ≤ Hα j := fun j a ↦
    Finset.single_le_sum (f := fun b : ↥Sinf ⊕ ↥Sfin ↦ absLogHeight₁ (α j (sPlaceAbsValue b)))
      (fun b _ ↦ absLogHeight₁_nonneg _) (Finset.mem_univ a)
  have hαβ' : ∀ j, 1 + Hα j ≤ δ * absLogHeight₁ (β j) := fun j ↦ hαβ j
  have hfrK : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have habs : ∀ j, (tw : ℝ) * absLogHeight₁ (β j) = logHeight₁ (β j) := fun j ↦ by
    rw [absLogHeight₁_eq_inv_mul, htwdef, totalWeight_eq_finrank, logHeight₁_eq_log_mulHeight₁]
    field_simp
  have habsF : ∀ x : F, Real.log (mulHeight₁ x) = rF * absLogHeight₁ x := fun x ↦ by
    have hfrF : (0 : ℝ) < (finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos
    rw [absLogHeight₁_eq_inv_mul, hrFdef]
    field_simp
  have hsmall : ∀ j, (tw : ℝ) * (1 + Hα j) ≤ δ * logHeight₁ (β j) := fun j ↦ by
    rw [← habs j]
    have h := mul_le_mul_of_nonneg_left (hαβ' j) (by linarith : (0 : ℝ) ≤ (tw : ℝ))
    linarith
  have hβpos : ∀ j, 0 < logHeight₁ (β j) := fun j ↦ by
    have h1 := hsmall j
    have h2 : (0 : ℝ) < (tw : ℝ) * (1 + Hα j) := by
      have := hHα0 j
      positivity
    by_contra hneg
    push Not at hneg
    have h3 := mul_le_mul_of_nonneg_left hneg hδ0.le
    linarith
  have hβ1 : ∀ j, (1 : ℝ) ≤ logHeight₁ (β j) := fun j ↦ by
    have h1 := hsmall j
    have h2 : (1 : ℝ) ≤ (tw : ℝ) * (1 + Hα j) :=
      one_le_mul_of_one_le_of_one_le htw1 (by linarith [hHα0 j])
    have h3 := mul_le_mul_of_nonneg_right hδ1 (hβpos j).le
    linarith
  have hmono : Monotone fun j ↦ logHeight₁ (β j) :=
    Fin.monotone_iff_le_succ.mpr fun j ↦
      le_trans (le_mul_of_one_le_left (hβpos _).le hM1) (hchain j)
  set Hmax : ℝ := logHeight₁ (β (Fin.last mnum)) with hHmaxdef
  have hHmax0 : (0 : ℝ) < Hmax := hβpos _
  have hβle : ∀ j : Fin (mnum + 1), logHeight₁ (β j) ≤ Hmax := fun j ↦ hmono (Fin.le_last j)
  clear_value Hmax
  set Hβ : ℝ := ∑ j : Fin (mnum + 1), logHeight₁ (β j) with hHβdef
  have hHβ0 : (0 : ℝ) ≤ Hβ := Finset.sum_nonneg fun j _ ↦ (hβpos j).le
  clear_value Hβ
  
  set tgt : (↥Sinf ⊕ ↥Sfin) → Fin (mnum + 1) → F := fun a j ↦ α j (sPlaceAbsValue a)
    with htgtdef
  have hlog2 : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2' : Real.log 2 < 1 := by
    have := Real.log_two_lt_d9
    linarith
  set C₁ : Fin (mnum + 1) → ℝ := fun j ↦ Real.log 2 + 1 + Hα j with hC₁def
  have hC₁0 : ∀ j, 0 ≤ C₁ j := fun j ↦ by
    simp only [hC₁def]
    linarith [hHα0 j]
  have hC₁ : ∀ a j, absLogHeight₁ (tgt a j) + Real.log 2 + 1 ≤ C₁ j := fun a j ↦ by
    simp only [htgtdef, hC₁def]
    linarith [hsingle j a]
  have hC₁le : ∀ j, (tw : ℝ) * C₁ j ≤ 2 * δ * logHeight₁ (β j) := fun j ↦ by
    have h := hsmall j
    have h2 : C₁ j ≤ 2 * (1 + Hα j) := by
      simp only [hC₁def]
      linarith [hHα0 j]
    have h3 := mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ (tw : ℝ))
    linarith
  set Cα : Fin (mnum + 1) → ℝ := fun j ↦ Real.exp (rF * Hα j) with hCαdef
  have hCα1 : ∀ j, 1 ≤ Cα j := fun j ↦ Real.one_le_exp (by
    have := hHα0 j
    positivity)
  have hCα : ∀ (a : ↥Sinf ⊕ ↥Sfin) j, w (sPlaceAbsValue a) (α j (sPlaceAbsValue a)) ≤ Cα j := by
    intro a j
    have h1 := max_apply_one_le_mulHeight₁_sPlaceAbsValue hwInf hwFin a (α j (sPlaceAbsValue a))
    have h2 : mulHeight₁ (α j (sPlaceAbsValue a)) ≤ Cα j := by
      rw [← Real.exp_log (mulHeight₁_pos _), habsF]
      exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hsingle j a) (by linarith))
    exact le_trans (le_max_left _ _) (le_trans h1 h2)
  have hlogCα : ∀ j, Real.log 4 + 2 * Real.log (Cα j) ≤ 2 * rF * δ * logHeight₁ (β j) := by
    intro j
    rw [show Real.log (Cα j) = rF * Hα j from Real.log_exp _]
    have h := hsmall j
    have hlog4 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        norm_num
      linarith
    have h2 : Real.log 4 + 2 * (rF * Hα j) ≤ 2 * rF * (1 + Hα j) := by linarith
    have h3 : 2 * rF * (1 + Hα j) ≤ 2 * rF * ((tw : ℝ) * (1 + Hα j)) :=
      mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by linarith [hHα0 j]) htw1)
        (by linarith)
    have h4 := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℝ) ≤ 2 * rF)
    linarith
  
  obtain ⟨D₀, hD₀⟩ := exists_auxiliary_deriv tgt hε0 hε1 hfeasA hC₁0 hC₁
  rw [← hσdef, ← htwdef] at hD₀
  
  obtain ⟨D, hDbig, hD0, hDlog⟩ := Real.exists_le_and_mul_log_add_lt
    (B := (tw : ℝ) + 2 * (Wsum : ℝ)) (E := Hβ) (c := (Θ - 1) / 2)
    (D₁ := max (((max D₀ 1 : ℕ) : ℝ) * Hmax) (2 * Hmax / σ))
    (by positivity) (by linarith only [hΘ1])
  have hDD₀ : ((max D₀ 1 : ℕ) : ℝ) * Hmax ≤ D := le_trans (le_max_left _ _) hDbig
  have hDσ : 2 * Hmax / σ ≤ D := le_trans (le_max_right _ _) hDbig
  have hmax1 : (1 : ℝ) ≤ ((max D₀ 1 : ℕ) : ℝ) := by exact_mod_cast le_max_right D₀ 1
  have hDH : ∀ j, logHeight₁ (β j) ≤ D := fun j ↦
    le_trans (hβle j) (le_trans (le_mul_of_one_le_left hHmax0.le hmax1) hDD₀)
  
  set d : Fin (mnum + 1) → ℕ := fun j ↦ ⌈D / logHeight₁ (β j)⌉₊ with hddef
  have hdlow : ∀ j, D / logHeight₁ (β j) ≤ (d j : ℝ) := fun j ↦ Nat.le_ceil _
  have hdhigh : ∀ j, (d j : ℝ) < D / logHeight₁ (β j) + 1 := fun j ↦
    Nat.ceil_lt_add_one (div_nonneg hD0.le (hβpos j).le)
  have hdD : ∀ j, D ≤ (d j : ℝ) * logHeight₁ (β j) := fun j ↦ by
    rw [← div_le_iff₀ (hβpos j)]
    exact hdlow j
  have hdone : ∀ j, (1 : ℝ) ≤ D / logHeight₁ (β j) := fun j ↦ by
    rw [le_div_iff₀ (hβpos j), one_mul]
    exact hDH j
  have hd2 : ∀ j, (d j : ℝ) * logHeight₁ (β j) ≤ 2 * D := fun j ↦ by
    have h : (d j : ℝ) ≤ 2 * (D / logHeight₁ (β j)) := by linarith only [hdhigh j, hdone j]
    calc (d j : ℝ) * logHeight₁ (β j) ≤ 2 * (D / logHeight₁ (β j)) * logHeight₁ (β j) :=
          mul_le_mul_of_nonneg_right h (hβpos j).le
      _ = 2 * D := by rw [mul_assoc, div_mul_cancel₀ D (hβpos j).ne']
  have hdD₀ : ∀ j, max D₀ 1 ≤ d j := fun j ↦ by
    have h1 : ((max D₀ 1 : ℕ) : ℝ) ≤ (d j : ℝ) := by
      calc ((max D₀ 1 : ℕ) : ℝ) ≤ D / Hmax := by rw [le_div_iff₀ hHmax0]; exact hDD₀
        _ ≤ D / logHeight₁ (β j) := by
            rw [div_le_div_iff₀ hHmax0 (hβpos j)]
            exact mul_le_mul_of_nonneg_left (hβle j) hD0.le
        _ ≤ (d j : ℝ) := hdlow j
    exact_mod_cast h1
  have hd1 : ∀ j, 1 ≤ d j := fun j ↦ le_trans (le_max_right D₀ 1) (hdD₀ j)
  
  have hratio : ∀ j : Fin mnum, (d j.succ : ℝ) ≤ σ * (d j.castSucc : ℝ) := by
    intro j
    have hsucc : Mind * logHeight₁ (β j.castSucc) ≤ logHeight₁ (β j.succ) := hchain j
    have hquo0 : (0 : ℝ) ≤ σ / 2 * (D / logHeight₁ (β j.castSucc)) :=
      mul_nonneg (by positivity) (div_nonneg hD0.le (hβpos _).le)
    have heq : σ / 2 * (D / logHeight₁ (β j.castSucc))
        * (Mind * logHeight₁ (β j.castSucc)) = D := by
      rw [hMdef, show σ / 2 * (D / logHeight₁ (β j.castSucc))
          * (2 / σ * logHeight₁ (β j.castSucc))
          = σ / 2 * (2 / σ) * (D / logHeight₁ (β j.castSucc) * logHeight₁ (β j.castSucc)) from
        by ring, div_mul_cancel₀ D (hβpos _).ne', show σ / 2 * (2 / σ) = 1 from by field_simp,
        one_mul]
    have hstep : D / logHeight₁ (β j.succ) ≤ σ / 2 * (D / logHeight₁ (β j.castSucc)) := by
      rw [div_le_iff₀ (hβpos _)]
      calc D = σ / 2 * (D / logHeight₁ (β j.castSucc))
              * (Mind * logHeight₁ (β j.castSucc)) := heq.symm
        _ ≤ σ / 2 * (D / logHeight₁ (β j.castSucc)) * logHeight₁ (β j.succ) :=
            mul_le_mul_of_nonneg_left hsucc hquo0
    have hu2 : 2 / σ ≤ D / logHeight₁ (β j.castSucc) := by
      rw [div_le_div_iff₀ hσ0 (hβpos _)]
      rw [div_le_iff₀ hσ0] at hDσ
      linarith only [hDσ, hβle j.castSucc]
    have hone : (1 : ℝ) ≤ σ / 2 * (D / logHeight₁ (β j.castSucc)) := by
      have h := mul_le_mul_of_nonneg_left hu2 (by positivity : (0 : ℝ) ≤ σ / 2)
      rwa [show σ / 2 * (2 / σ) = 1 by field_simp] at h
    calc (d j.succ : ℝ) ≤ D / logHeight₁ (β j.succ) + 1 := (hdhigh _).le
      _ ≤ σ / 2 * (D / logHeight₁ (β j.castSucc)) + 1 := by linarith only [hstep]
      _ ≤ σ * (D / logHeight₁ (β j.castSucc)) := by linarith only [hone]
      _ ≤ σ * (d j.castSucc : ℝ) := mul_le_mul_of_nonneg_left (hdlow _) hσ0.le
  
  have hterm : ∀ i, (tw : ℝ) * (C₁ i * (d i : ℝ)) ≤ 4 * δ * D := fun i ↦ by
    have hdi : (0 : ℝ) ≤ d i := Nat.cast_nonneg _
    calc (tw : ℝ) * (C₁ i * (d i : ℝ)) = ((tw : ℝ) * C₁ i) * (d i : ℝ) := by ring
      _ ≤ (2 * δ * logHeight₁ (β i)) * (d i : ℝ) := mul_le_mul_of_nonneg_right (hC₁le i) hdi
      _ = 2 * δ * ((d i : ℝ) * logHeight₁ (β i)) := by ring
      _ ≤ 2 * δ * (2 * D) := mul_le_mul_of_nonneg_left (hd2 i) (by positivity)
      _ = 4 * δ * D := by ring
  have hsumC₁ : (tw : ℝ) * ∑ i, C₁ i * (d i : ℝ) ≤ ((mnum : ℝ) + 1) * (4 * δ * D) := by
    rw [Finset.mul_sum]
    calc ∑ i, (tw : ℝ) * (C₁ i * (d i : ℝ)) ≤ ∑ _i : Fin (mnum + 1), 4 * δ * D :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = ((mnum : ℝ) + 1) * (4 * δ * D) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          push_cast
          ring
  
  have hRothH : ∀ j, (tw : ℝ) * ∑ i, C₁ i * (d i : ℝ)
      + 4 * ((mnum : ℝ) + 1) * (d 0 : ℝ) * (tw : ℝ)
      ≤ σ * ((d j : ℝ) * logHeight₁ (β j)) := by
    intro j
    have hd0term : (d 0 : ℝ) * (tw : ℝ) ≤ 2 * δ * D := by
      have h1 : (tw : ℝ) ≤ δ * logHeight₁ (β 0) := by
        have := mul_nonneg (by linarith only [htw1] : (0 : ℝ) ≤ (tw : ℝ)) (hHα0 0)
        linarith only [hsmall 0, this]
      calc (d 0 : ℝ) * (tw : ℝ) ≤ (d 0 : ℝ) * (δ * logHeight₁ (β 0)) :=
            mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg _)
        _ = δ * ((d 0 : ℝ) * logHeight₁ (β 0)) := by ring
        _ ≤ δ * (2 * D) := mul_le_mul_of_nonneg_left (hd2 0) hδ0.le
        _ = 2 * δ * D := by ring
    have h4 := mul_le_mul_of_nonneg_left hd0term (by positivity : (0 : ℝ) ≤ 4 * ((mnum : ℝ) + 1))
    have h5 := mul_le_mul_of_nonneg_right hδσ hD0.le
    have h3 : σ * D ≤ σ * ((d j : ℝ) * logHeight₁ (β j)) :=
      mul_le_mul_of_nonneg_left (hdD j) hσ0.le
    linarith only [hsumC₁, h4, h5, h3]
  
  obtain ⟨Q, hQβ, hQdeg, hQindex, hQheight⟩ :=
    hD₀ d (fun j ↦ le_trans (le_max_left D₀ 1) (hdD₀ j)) β hratio hRothH
  
  simp only [htgtdef] at hQindex
  have hkey := roth_key_inequality hwA α (fun j ↦ hd1 j) hQdeg hQβ hQindex hlam0 hκ0.le hD0.le
    hblocal hdD hCα1 hCα
  have hWcast : ∑ a : ↥Sinf ⊕ ↥Sfin, ((sPlaceWeight a : ℕ) : ℝ) = (Wsum : ℝ) := by
    rw [hWdef]
    push_cast
    ring
  rw [← htwdef, hWcast] at hkey
  
  have hsumlog : (∑ j, Real.log ((d j : ℝ) + 1)) ≤ ((mnum : ℝ) + 1) * Real.log (D + 2) := by
    calc (∑ j : Fin (mnum + 1), Real.log ((d j : ℝ) + 1))
        ≤ ∑ _j : Fin (mnum + 1), Real.log (D + 2) := by
          refine Finset.sum_le_sum fun j _ ↦ Real.log_le_log ?_ ?_
          · positivity
          · have h1 : D / logHeight₁ (β j) ≤ D := div_le_self hD0.le (hβ1 j)
            linarith only [hdhigh j, h1]
      _ = ((mnum : ℝ) + 1) * Real.log (D + 2) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          push_cast
          ring
  have hsumCα : (∑ j, (d j : ℝ) * (Real.log 4 + 2 * Real.log (Cα j)))
      ≤ ((mnum : ℝ) + 1) * (4 * rF * δ * D) := by
    calc (∑ j : Fin (mnum + 1), (d j : ℝ) * (Real.log 4 + 2 * Real.log (Cα j)))
        ≤ ∑ _j : Fin (mnum + 1), 4 * rF * δ * D := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          calc (d j : ℝ) * (Real.log 4 + 2 * Real.log (Cα j))
              ≤ (d j : ℝ) * (2 * rF * δ * logHeight₁ (β j)) :=
                mul_le_mul_of_nonneg_left (hlogCα j) (Nat.cast_nonneg _)
            _ = 2 * rF * δ * ((d j : ℝ) * logHeight₁ (β j)) := by ring
            _ ≤ 2 * rF * δ * (2 * D) :=
                mul_le_mul_of_nonneg_left (hd2 j) (by positivity)
            _ = 4 * rF * δ * D := by ring
      _ = ((mnum : ℝ) + 1) * (4 * rF * δ * D) := by
          rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
          push_cast
          ring
  have hQh : Real.log Q.mulHeight ≤ ((mnum : ℝ) + 1) * (8 * δ * D) := by
    have hle : (tw : ℝ) * ∑ i, (C₁ i + Real.log 2) * (d i : ℝ)
        ≤ 2 * ((tw : ℝ) * ∑ i, C₁ i * (d i : ℝ)) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have hC : Real.log 2 ≤ C₁ i := by
        simp only [hC₁def]
        linarith only [hHα0 i]
      have hdi : (0 : ℝ) ≤ d i := Nat.cast_nonneg _
      have h3 := mul_le_mul_of_nonneg_left hC
        (mul_nonneg (by linarith only [htw1] : (0 : ℝ) ≤ (tw : ℝ)) hdi)
      linarith only [h3]
    linarith only [hsumC₁, hle, hQheight]
  have hsumdh : (∑ j, (d j : ℝ) * logHeight₁ (β j)) ≤ ((mnum : ℝ) + 1) * D + Hβ := by
    have hterm' : ∀ j : Fin (mnum + 1),
        (d j : ℝ) * logHeight₁ (β j) ≤ D + logHeight₁ (β j) := fun j ↦ by
      have h := mul_le_mul_of_nonneg_right (hdhigh j).le (hβpos j).le
      rwa [add_mul, div_mul_cancel₀ D (hβpos j).ne', one_mul] at h
    calc (∑ j : Fin (mnum + 1), (d j : ℝ) * logHeight₁ (β j))
        ≤ ∑ j : Fin (mnum + 1), (D + logHeight₁ (β j)) := Finset.sum_le_sum fun j _ ↦ hterm' j
      _ = ((mnum : ℝ) + 1) * D + Hβ := by
          rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, Finset.card_univ,
            Fintype.card_fin, hHβdef]
          push_cast
          ring
  
  have hlhs : Θ * (((mnum : ℝ) + 1) * D)
      ≤ κ * (∑ a, lam a) * ((1 / 2 - 4 * ε) * ((mnum : ℝ) + 1)) * D := by
    have hfac : (0 : ℝ) ≤ κ * ((1 / 2 - 4 * ε) * (((mnum : ℝ) + 1) * D)) :=
      mul_nonneg hκ0.le (mul_nonneg hε4.le (mul_nonneg hm1.le hD0.le))
    have h := mul_le_mul_of_nonneg_left hlamsum hfac
    calc Θ * (((mnum : ℝ) + 1) * D)
        = κ * ((1 / 2 - 4 * ε) * (((mnum : ℝ) + 1) * D)) * (1 - (SA : ℝ) / N) := by
          rw [hΘdef]; ring
      _ ≤ κ * ((1 / 2 - 4 * ε) * (((mnum : ℝ) + 1) * D)) * (∑ a, lam a) := h
      _ = κ * (∑ a, lam a) * ((1 / 2 - 4 * ε) * ((mnum : ℝ) + 1)) * D := by ring
  have hb1 := mul_le_mul_of_nonneg_left hsumlog
    (by positivity : (0 : ℝ) ≤ (tw : ℝ) + 2 * (Wsum : ℝ))
  have hb2 := mul_le_mul_of_nonneg_left hsumCα hW0
  have hδD := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hδΘ hD0.le) hm1.le
  have hDlog' := mul_lt_mul_of_pos_left hDlog hm1
  have hmH : (0 : ℝ) ≤ (mnum : ℝ) * Hβ := mul_nonneg (Nat.cast_nonneg _) hHβ0
  linarith only [hlhs, hkey, hb1, hb2, hQh, hsumdh, hδD, hDlog', hmH]









 
set_option maxHeartbeats 800000 in
theorem roth_no_moving_chain (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    {κ : ℝ} (hκ : 2 < κ) :
    ∀ lam : (↥Sinf ⊕ ↥Sfin) → ℝ, (∀ a, 0 ≤ lam a) →
      1 - ((Sinf.card + Sfin.card : ℕ) : ℝ) / rothClassSize κ (Sinf.card + Sfin.card)
        ≤ ∑ a, lam a →
      ∀ (α : Fin (rothChainLength κ (Sinf.card + Sfin.card) (finrank K F) + 1) →
          AbsoluteValue K ℝ → F)
        (β : Fin (rothChainLength κ (Sinf.card + Sfin.card) (finrank K F) + 1) → K),
        (∀ j, 1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α j (sPlaceAbsValue a))
          ≤ rothDelta κ (Sinf.card + Sfin.card) (finrank K F) (finrank ℚ F)
            * absLogHeight₁ (β j)) →
        (∀ j : Fin (rothChainLength κ (Sinf.card + Sfin.card) (finrank K F)),
          rothRatio κ (Sinf.card + Sfin.card) (finrank K F) * logHeight₁ (β j.castSucc)
            ≤ logHeight₁ (β j.succ)) →
        ¬ ∀ j a, localApprox Sinf Sfin w (α j) a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a) := by
  obtain ⟨hε0, hε1, hε4⟩ := rothEps_spec hκ
  obtain ⟨hδ0, hδσ, hδΘ⟩ := rothDelta_spec hκ (Sinf.card + Sfin.card) (finrank K F)
    (Nat.cast_nonneg (finrank ℚ F))
  exact bp241_roth_no_moving_chain_aux Sinf Sfin w hwInf hwFin (by linarith) hε0 hε1 hε4
    (rothClassSize_spec hκ _).2.2 (rothChainLength_spec hκ _ _) hδ0 hδσ (by exact_mod_cast hδΘ)




 
noncomputable def rothThreshold (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (α : AbsoluteValue K ℝ → F) (κ : ℝ) : ℝ :=
  (totalWeight K : ℝ) * (1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α (sPlaceAbsValue a)))
    / rothDelta κ (Sinf.card + Sfin.card) (finrank K F) (finrank ℚ F)







 
set_option maxHeartbeats 800000 in
theorem roth_no_chain (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (α : AbsoluteValue K ℝ → F) {κ : ℝ} (hκ : 2 < κ) :
    ∀ lam : (↥Sinf ⊕ ↥Sfin) → ℝ, (∀ a, 0 ≤ lam a) →
      1 - ((Sinf.card + Sfin.card : ℕ) : ℝ) / rothClassSize κ (Sinf.card + Sfin.card)
        ≤ ∑ a, lam a →
      ∀ β : Fin (rothChainLength κ (Sinf.card + Sfin.card) (finrank K F) + 1) → K,
        rothThreshold Sinf Sfin α κ ≤ logHeight₁ (β 0) →
        (∀ j : Fin (rothChainLength κ (Sinf.card + Sfin.card) (finrank K F)),
          rothRatio κ (Sinf.card + Sfin.card) (finrank K F) * logHeight₁ (β j.castSucc)
            ≤ logHeight₁ (β j.succ)) →
        ¬ ∀ j a, localApprox Sinf Sfin w α a (β j) ≤ mulHeight₁ (β j) ^ (-κ * lam a) := by
  have hδ0 := rothDelta_pos hκ (Sinf.card + Sfin.card) (finrank K F)
    (Nat.cast_nonneg (finrank ℚ F))
  have hδ := roth_no_moving_chain Sinf Sfin w hwInf hwFin hκ
  set δ := rothDelta κ (Sinf.card + Sfin.card) (finrank K F) (finrank ℚ F) with hδdef
  intro lam hlam0 hlamsum β hβL hchain
  refine hδ lam hlam0 hlamsum (fun _ ↦ α) β (fun j ↦ ?_) hchain
  rw [rothThreshold, ← hδdef] at hβL
  have hmono : Monotone fun j ↦ logHeight₁ (β j) :=
    Fin.monotone_iff_le_succ.mpr fun j ↦
      le_trans (le_mul_of_one_le_left (zero_le_logHeight₁ _) (one_le_rothRatio hκ _ _))
        (hchain j)
  have hLj : (totalWeight K : ℝ) * (1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α (sPlaceAbsValue a)))
      / δ ≤ logHeight₁ (β j) := le_trans hβL (hmono (Fin.zero_le j))
  have htw : (0 : ℝ) < totalWeight K := by exact_mod_cast totalWeight_pos K
  have hfrK : (0 : ℝ) < (finrank ℚ K : ℝ) := by exact_mod_cast Module.finrank_pos
  have habs : (totalWeight K : ℝ) * absLogHeight₁ (β j) = logHeight₁ (β j) := by
    rw [absLogHeight₁_eq_inv_mul, totalWeight_eq_finrank, logHeight₁_eq_log_mulHeight₁]
    field_simp
  rw [div_le_iff₀ hδ0, ← habs] at hLj
  change 1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α (sPlaceAbsValue a)) ≤ δ * absLogHeight₁ (β j)
  refine le_of_mul_le_mul_left ?_ htw
  calc (totalWeight K : ℝ) * (1 + ∑ a : ↥Sinf ⊕ ↥Sfin, absLogHeight₁ (α (sPlaceAbsValue a)))
      ≤ (totalWeight K : ℝ) * absLogHeight₁ (β j) * δ := hLj
    _ = (totalWeight K : ℝ) * (δ * absLogHeight₁ (β j)) := by ring

 

 
set_option maxHeartbeats 800000 in
theorem finite_setOf_prod_min_one_le (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (α : AbsoluteValue K ℝ → F) {κ : ℝ} (hκ : 2 < κ) :
    {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
        ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) ≤ mulHeight₁ β ^ (-κ)}.Finite := by
  by_contra hinf
  rw [Set.not_finite] at hinf
  have hκ0 : (0 : ℝ) < κ := by linarith
  
  have hbad : ({β : K | mulHeight₁ β ≤ 1}
      ∪ ⋃ a : ↥Sinf ⊕ ↥Sfin, {β : K | algebraMap K F β = α (sPlaceAbsValue a)}).Finite := by
    refine Set.Finite.union (finite_setOfPred_mulHeight₁_le (K := K) 1)
      (Set.finite_iUnion fun a ↦ ?_)
    exact Set.Subsingleton.finite fun x hx y hy ↦
      (algebraMap K F).injective ((Set.mem_ofPred_eq ▸ hx).trans (Set.mem_ofPred_eq ▸ hy).symm)
  have hXinf := hinf.sdiff hbad
  set X : Set K := {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
        ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) ≤ mulHeight₁ β ^ (-κ)}
      \ ({β : K | mulHeight₁ β ≤ 1}
        ∪ ⋃ a : ↥Sinf ⊕ ↥Sfin, {β : K | algebraMap K F β = α (sPlaceAbsValue a)}) with hXdef
  have hXh : ∀ β ∈ X, 1 < mulHeight₁ β := fun β hβ ↦ by
    by_contra h
    exact hβ.2 (Set.mem_union_left _ (not_lt.mp h))
  have hXne : ∀ (a : ↥Sinf ⊕ ↥Sfin), ∀ β ∈ X, algebraMap K F β ≠ α (sPlaceAbsValue a) :=
    fun a β hβ h ↦ hβ.2 (Set.mem_union_right _ (Set.mem_iUnion.mpr ⟨a, h⟩))
  have hXsub : ∀ β ∈ X, (∏ a, localApprox Sinf Sfin w α a β) ≤ mulHeight₁ β ^ (-κ) := by
    intro β hβ
    rw [prod_localApprox]
    exact hβ.1
  have hfpos : ∀ a, ∀ β ∈ X, 0 < localApprox Sinf Sfin w α a β := fun a β hβ ↦
    pow_pos (lt_min one_pos ((w _).pos (sub_ne_zero.mpr (hXne a β hβ)))) _
  have hfle : ∀ a, ∀ β ∈ X, localApprox Sinf Sfin w α a β ≤ 1 :=
    fun a β _ ↦ localApprox_le_one _ _ _ _ _ _
  
  
  have hL := roth_no_chain Sinf Sfin w hwInf hwFin α hκ
  have hcard : Fintype.card (↥Sinf ⊕ ↥Sfin) = Sinf.card + Sfin.card := by
    rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  obtain ⟨lam, hlam0, hlamsum, b, -, hbind, hblocal⟩ :=
    exists_isHeightIndependent_forall_le_rpow (localApprox Sinf Sfin w α) hXinf hfpos hfle hκ0
      hXsub hXh (rothClassSize_spec hκ (Sinf.card + Sfin.card)).1 (rothThreshold Sinf Sfin α κ)
      (rothRatio κ (Sinf.card + Sfin.card) (finrank K F))
  rw [hcard] at hlamsum
  refine hL lam hlam0 hlamsum (fun j ↦ b j.val) (by simpa using hbind.1) (fun j ↦ ?_)
    fun j a ↦ hblocal j.val a
  simpa [Fin.val_succ, Fin.val_castSucc] using hbind.2 j.val


 


 
example (v : InfinitePlace K) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hw : (w v.1).LiesOver v.1) (α : AbsoluteValue K ℝ → F) {κ : ℝ} (hκ : 2 < κ) :
    {β : K | min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult
      ≤ mulHeight₁ β ^ (-κ)}.Finite := by
  have h := finite_setOf_prod_min_one_le {v} (∅ : Finset (FinitePlace K)) w
    (fun u hu ↦ by rwa [Finset.mem_singleton.mp hu])
    (fun u hu ↦ absurd hu (Finset.notMem_empty u)) α hκ
  simpa using h

omit [NumberField F] in
 
private theorem bp241_prod_min_one_le_one (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (α : AbsoluteValue K ℝ → F) (β : K) :
    (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) ≤ 1 := by
  have hnn : ∀ u : AbsoluteValue K ℝ, (0 : ℝ) ≤ min 1 (w u (algebraMap K F β - α u)) :=
    fun u ↦ le_min zero_le_one ((w u).nonneg _)
  have hA : (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ pow_nonneg (hnn v.1) _)
      fun v _ ↦ pow_le_one₀ (hnn v.1) (min_le_left _ _)
  have hB : (∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))) ≤ 1 :=
    Finset.prod_le_one₀ (fun v _ ↦ hnn v.1) fun v _ ↦ min_le_left _ _
  have hB0 : (0 : ℝ) ≤ ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) :=
    Finset.prod_nonneg fun v _ ↦ hnn v.1
  calc (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
        ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1)) ≤ 1 * 1 :=
      mul_le_mul hA hB hB0 zero_le_one
    _ = 1 := one_mul 1



 
example (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (κ : ℝ) :
    (0 : K) ∈ {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - (fun _ ↦ 0) v.1)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - (fun _ ↦ 0) v.1))
        ≤ mulHeight₁ β ^ (-κ)} := by
  rw [Set.mem_ofPred_eq, mulHeight₁_zero, Real.one_rpow]
  exact bp241_prod_min_one_le_one Sinf Sfin w (fun _ ↦ 0) 0




 
example (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ) (α : AbsoluteValue K ℝ → F) :
    {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))
        ≤ mulHeight₁ β ^ (-(0 : ℝ))}.Infinite := by
  have huniv : {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))
        ≤ mulHeight₁ β ^ (-(0 : ℝ))} = Set.univ := by
    refine Set.eq_univ_of_forall fun β ↦ ?_
    rw [Set.mem_ofPred_eq, neg_zero, Real.rpow_zero]
    exact bp241_prod_min_one_le_one Sinf Sfin w α β
  rw [huniv]
  exact Set.infinite_univ

end NumberField

end
end BaysSec_241
