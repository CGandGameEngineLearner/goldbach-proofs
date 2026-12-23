import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti

section BaysSec_24




 
























































 

 public section

noncomputable section

open scoped ENNReal

namespace Finsupp

 
theorem weight_ne_top {σ : Type*} {w : σ → ℝ≥0∞} (hw : ∀ j, w j ≠ ⊤) (μ : σ →₀ ℕ) :
    Finsupp.weight w μ ≠ ⊤ := by
  rw [Finsupp.weight_apply, Finsupp.sum, ← lt_top_iff_ne_top, ENNReal.sum_lt_top]
  exact fun j _ ↦ lt_top_iff_ne_top.mpr
    (by rw [nsmul_eq_mul]; exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (hw j))

end Finsupp

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R] {w : σ → ℝ≥0∞} {μ : σ →₀ ℕ} {P Q : MvPolynomial σ R}


 
def weightedOrder (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) : ℝ≥0∞ :=
  P.support.inf (Finsupp.weight w)

 
theorem weightedOrder_le_of_coeff_ne_zero (h : P.coeff μ ≠ 0) :
    weightedOrder w P ≤ Finsupp.weight w μ :=
  Finset.inf_le (mem_support_iff.mpr h)


 
theorem le_weightedOrder {c : ℝ≥0∞} (h : ∀ μ, P.coeff μ ≠ 0 → c ≤ Finsupp.weight w μ) :
    c ≤ weightedOrder w P :=
  Finset.le_inf fun _ hμ ↦ h _ (mem_support_iff.mp hμ)

 
theorem exists_coeff_ne_zero_weightedOrder_eq (w : σ → ℝ≥0∞) (hP : P ≠ 0) :
    ∃ μ, P.coeff μ ≠ 0 ∧ weightedOrder w P = Finsupp.weight w μ := by
  obtain ⟨μ, hμ, h⟩ :=
    Finset.exists_mem_eq_inf P.support (support_nonempty.mpr hP) (Finsupp.weight w)
  exact ⟨μ, mem_support_iff.mp hμ, h⟩

@[simp]
theorem weightedOrder_zero : weightedOrder w (0 : MvPolynomial σ R) = ⊤ := by
  rw [weightedOrder, support_zero, Finset.inf_empty]


 
theorem weightedOrder_eq_top_iff (hw : ∀ j, w j ≠ ⊤) : weightedOrder w P = ⊤ ↔ P = 0 := by
  refine ⟨fun h ↦ by_contra fun hP ↦ ?_, fun h ↦ by rw [h, weightedOrder_zero]⟩
  obtain ⟨μ, _, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  exact Finsupp.weight_ne_top hw μ (hval ▸ h)

 
theorem weightedOrder_monomial {a : R} (ha : a ≠ 0) :
    weightedOrder w (monomial μ a) = Finsupp.weight w μ := by
  classical
  rw [weightedOrder, support_monomial, ite_eq_right ha, Finset.inf_singleton]

@[simp]
theorem weightedOrder_one [Nontrivial R] : weightedOrder w (1 : MvPolynomial σ R) = 0 := by
  have h1 : (1 : MvPolynomial σ R) = monomial 0 1 := by rw [monomial_zero', C_1]
  rw [h1, weightedOrder_monomial (one_ne_zero (α := R)), map_zero]

 
theorem le_weightedOrder_add (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    min (weightedOrder w P) (weightedOrder w Q) ≤ weightedOrder w (P + Q) := by
  refine le_weightedOrder fun μ hμ ↦ ?_
  have hor : P.coeff μ ≠ 0 ∨ Q.coeff μ ≠ 0 := by
    by_contra hc
    rw [not_or, not_not, not_not] at hc
    exact hμ (by simp [hc.1, hc.2])
  rcases hor with h | h
  · exact le_trans (min_le_left _ _) (weightedOrder_le_of_coeff_ne_zero h)
  · exact le_trans (min_le_right _ _) (weightedOrder_le_of_coeff_ne_zero h)


 
theorem le_weightedOrder_add_const {c A : ℝ≥0∞}
    (h : ∀ μ, Q.coeff μ ≠ 0 → A ≤ Finsupp.weight w μ + c) : A ≤ weightedOrder w Q + c := by
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [weightedOrder_zero, top_add]; exact le_top
  · obtain ⟨μ, hμ, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
    rw [hval]
    exact h μ hμ


 
theorem add_le_weightedOrder_mul (w : σ → ℝ≥0∞) (P Q : MvPolynomial σ R) :
    weightedOrder w P + weightedOrder w Q ≤ weightedOrder w (P * Q) := by
  classical
  refine le_weightedOrder fun μ hμ ↦ ?_
  rw [coeff_mul] at hμ
  obtain ⟨⟨a, b⟩, hab, H⟩ := Finset.exists_ne_zero_of_sum_ne_zero hμ
  rw [Finset.HasAntidiagonal.mem_antidiagonal] at hab
  calc weightedOrder w P + weightedOrder w Q
      ≤ Finsupp.weight w a + Finsupp.weight w b := add_le_add (weightedOrder_le_of_coeff_ne_zero (left_ne_zero_of_mul H))
          (weightedOrder_le_of_coeff_ne_zero (right_ne_zero_of_mul H))
    _ = Finsupp.weight w μ := by rw [← map_add, hab]


 
theorem weightedOrder_mul [NoZeroDivisors R] (hw : ∀ j, w j ≠ ⊤) (P Q : MvPolynomial σ R) :
    weightedOrder w (P * Q) = weightedOrder w P + weightedOrder w Q := by
  classical
  rcases eq_or_ne P 0 with rfl | hP
  · rw [zero_mul, weightedOrder_zero, top_add]
  rcases eq_or_ne Q 0 with rfl | hQ
  · rw [mul_zero, weightedOrder_zero, add_top]
  refine le_antisymm ?_ (add_le_weightedOrder_mul w P Q)
  obtain ⟨ν, hν, hmν⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  obtain ⟨ρ, hρ, hmρ⟩ := exists_coeff_ne_zero_weightedOrder_eq w hQ
  set m := weightedOrder w P with hm
  set n := weightedOrder w Q with hn
  have hmtop : m ≠ ⊤ := hmν ▸ Finsupp.weight_ne_top hw ν
  have hntop : n ≠ ⊤ := hmρ ▸ Finsupp.weight_ne_top hw ρ
  have hP₀ : weightedHomogeneousComponent w m P ≠ 0 := fun h ↦ hν <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) m P ν
    rw [h, ite_eq_left hmν.symm] at h2
    simpa using h2.symm
  have hQ₀ : weightedHomogeneousComponent w n Q ≠ 0 := fun h ↦ hρ <| by
    have h2 := coeff_weightedHomogeneousComponent (w := w) n Q ρ
    rw [h, ite_eq_left hmρ.symm] at h2
    simpa using h2.symm
  obtain ⟨μ, hμ⟩ := ne_zero_iff.mp (mul_ne_zero hP₀ hQ₀)
  have hdeg : Finsupp.weight w μ = m + n :=
    IsWeightedHomogeneous.mul (weightedHomogeneousComponent_isWeightedHomogeneous m P)
      (weightedHomogeneousComponent_isWeightedHomogeneous n Q) hμ
  have key : ∀ p : (σ →₀ ℕ) × (σ →₀ ℕ), p.1 + p.2 = μ → P.coeff p.1 ≠ 0 → Q.coeff p.2 ≠ 0 →
      Finsupp.weight w p.1 = m ∧ Finsupp.weight w p.2 = n := by
    intro p hp h1 h2
    have e1 : m ≤ Finsupp.weight w p.1 := weightedOrder_le_of_coeff_ne_zero h1
    have e2 : n ≤ Finsupp.weight w p.2 := weightedOrder_le_of_coeff_ne_zero h2
    have esum : Finsupp.weight w p.1 + Finsupp.weight w p.2 = m + n := by
      rw [← map_add, hp, hdeg]
    exact ⟨(ENNReal.add_left_inj hntop).mp (le_antisymm
        (le_trans (add_le_add le_rfl e2) (le_of_eq esum)) (add_le_add e1 le_rfl)),
      (ENNReal.add_right_inj hmtop).mp (le_antisymm
        (le_trans (add_le_add e1 le_rfl) (le_of_eq esum)) (add_le_add le_rfl e2))⟩
  have hcoeff : (P * Q).coeff μ = (weightedHomogeneousComponent w m P *
      weightedHomogeneousComponent w n Q).coeff μ := by
    rw [coeff_mul, coeff_mul]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    rw [coeff_weightedHomogeneousComponent, coeff_weightedHomogeneousComponent]
    by_cases h1 : P.coeff p.1 = 0
    · rw [h1]; simp
    by_cases h2 : Q.coeff p.2 = 0
    · rw [h2]; simp
    obtain ⟨e1, e2⟩ := key p hp h1 h2
    rw [ite_eq_left e1, ite_eq_left e2]
  calc weightedOrder w (P * Q)
      ≤ Finsupp.weight w μ := weightedOrder_le_of_coeff_ne_zero (hcoeff ▸ hμ)
    _ = m + n := hdeg

 
theorem weightedOrder_pow [NoZeroDivisors R] [Nontrivial R] (hw : ∀ j, w j ≠ ⊤)
    (P : MvPolynomial σ R) (k : ℕ) : weightedOrder w (P ^ k) = k * weightedOrder w P := by
  induction k with
  | zero => rw [pow_zero, weightedOrder_one, Nat.cast_zero, zero_mul]
  | succ k ih =>
      rw [pow_succ, weightedOrder_mul hw, ih, Nat.cast_succ, add_mul, one_mul]


 
theorem weightedOrder_map {S : Type*} [CommSemiring S] {f : R →+* S}
    (hf : Function.Injective f) (P : MvPolynomial σ R) :
    weightedOrder w (map f P) = weightedOrder w P := by
  rw [weightedOrder, weightedOrder, support_map_of_injective P hf]


 
theorem weightedOrder_const_mul {c : ℝ≥0∞} (hc : c ≠ 0) (w : σ → ℝ≥0∞) (P : MvPolynomial σ R) :
    weightedOrder (fun j ↦ c * w j) P = c * weightedOrder w P := by
  have hweight : ∀ μ : σ →₀ ℕ,
      Finsupp.weight (fun j ↦ c * w j) μ = c * Finsupp.weight w μ := by
    intro μ
    rw [Finsupp.weight_apply, Finsupp.weight_apply, Finsupp.sum, Finsupp.sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [nsmul_eq_mul, nsmul_eq_mul, mul_left_comm]
  rcases eq_or_ne P 0 with rfl | hP
  · rw [weightedOrder_zero, weightedOrder_zero, ENNReal.mul_top hc]
  obtain ⟨μ, hμ, hval⟩ := exists_coeff_ne_zero_weightedOrder_eq w hP
  refine le_antisymm ?_ (le_weightedOrder fun ν hν ↦ ?_)
  · rw [hval, ← hweight μ]
    exact weightedOrder_le_of_coeff_ne_zero hμ
  · rw [hweight ν]
    gcongr
    exact weightedOrder_le_of_coeff_ne_zero hν

 

 
example {a : R} (ha : a ≠ 0) : weightedOrder w (monomial μ a) = Finsupp.weight w μ :=
  weightedOrder_monomial ha

 
example [NoZeroDivisors R] (hw : ∀ j, w j ≠ ⊤) (P Q : MvPolynomial σ R) :
    weightedOrder w (P * Q) = weightedOrder w P + weightedOrder w Q :=
  weightedOrder_mul hw P Q


 
example : weightedOrder (fun _ ↦ (1 : ℝ≥0∞))
      ((C 2 * X () : MvPolynomial Unit (ZMod 4)) * (C 2 * X ())) = ⊤ ∧
    weightedOrder (fun _ ↦ (1 : ℝ≥0∞)) (C 2 * X () : MvPolynomial Unit (ZMod 4))
      + weightedOrder (fun _ ↦ (1 : ℝ≥0∞)) (C 2 * X () : MvPolynomial Unit (ZMod 4)) = 2 := by
  have h2 : (2 : ZMod 4) ≠ 0 := by decide
  have horder : weightedOrder (fun _ ↦ (1 : ℝ≥0∞))
      (C 2 * X () : MvPolynomial Unit (ZMod 4)) = 1 := by
    rw [C_mul_X_eq_monomial, weightedOrder_monomial h2]
    simp [Finsupp.weight_single]
  refine ⟨?_, by rw [horder]; norm_num⟩
  rw [C_mul_X_eq_monomial, monomial_mul_monomial, show (2 : ZMod 4) * 2 = 0 from by decide,
    monomial_zero, weightedOrder_zero]


 
example : weightedOrder (fun _ ↦ (⊤ : ℝ≥0∞)) (X () : MvPolynomial Unit ℚ) = ⊤ ∧
    (X () : MvPolynomial Unit ℚ) ≠ 0 := by
  refine ⟨?_, X_ne_zero ()⟩
  have hX : (X () : MvPolynomial Unit ℚ) = monomial (Finsupp.single () 1) 1 := by
    rw [← C_mul_X_eq_monomial, C_1, one_mul]
  rw [hX, weightedOrder_monomial (one_ne_zero (α := ℚ))]
  simp [Finsupp.weight_single]

end MvPolynomial

end

end
end BaysSec_24

section BaysSec_25




 


































































 

 public section

noncomputable section

namespace Polynomial

 

variable {R : Type*} [CommSemiring R] {ι : Type*}


 
theorem coeff_mul_of_natDegree_le {p q : R[X]} {a b : ℕ} (hp : p.natDegree ≤ a)
    (hq : q.natDegree ≤ b) : (p * q).coeff (a + b) = p.coeff a * q.coeff b := by
  classical
  rw [coeff_mul]
  refine Finset.sum_eq_single (a, b) (fun x hx hne ↦ ?_) fun h ↦ ?_
  · rcases le_or_gt x.1 a with h1 | h1
    · have hx' := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
      have hne' : ¬(x.1 = a ∧ x.2 = b) := fun h ↦ hne (Prod.ext_iff.mpr ⟨h.1, h.2⟩)
      rw [coeff_eq_zero_of_natDegree_lt (hq.trans_lt (by omega)), mul_zero]
    · rw [coeff_eq_zero_of_natDegree_lt (hp.trans_lt h1), zero_mul]
  · exact absurd (by simp : ((a, b) : ℕ × ℕ) ∈ Finset.HasAntidiagonal.antidiagonal (a + b)) h



 
theorem coeff_prod_of_natDegree_le' (s : Finset ι) (f : ι → R[X]) (m : ι → ℕ)
    (h : ∀ i ∈ s, (f i).natDegree ≤ m i) :
    (∏ i ∈ s, f i).coeff (∑ i ∈ s, m i) = ∏ i ∈ s, (f i).coeff (m i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.prod_insert ha,
        coeff_mul_of_natDegree_le (h a (Finset.mem_insert_self a s))
          ((Polynomial.natDegree_prod_le s f).trans (Finset.sum_le_sum fun i hi ↦
            h i (Finset.mem_insert_of_mem hi))),
        ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi)]

 

variable {S : Type*} [CommRing S] {n : ℕ}


 
def wronskianMatrix (ψ : Fin n → S[X]) : Matrix (Fin n) (Fin n) S[X] :=
  .of fun i j ↦ derivative^[i] (ψ j)

 
def wronskianDet (ψ : Fin n → S[X]) : S[X] := (wronskianMatrix ψ).det

 
def hasseWronskianMatrix (ψ : Fin n → S[X]) : Matrix (Fin n) (Fin n) S[X] :=
  .of fun i j ↦ hasseDeriv i (ψ j)


 
def hasseWronskianDet (ψ : Fin n → S[X]) : S[X] := (hasseWronskianMatrix ψ).det

@[simp]
theorem wronskianMatrix_apply (ψ : Fin n → S[X]) (i j : Fin n) :
    wronskianMatrix ψ i j = derivative^[i] (ψ j) := rfl

@[simp]
theorem hasseWronskianMatrix_apply (ψ : Fin n → S[X]) (i j : Fin n) :
    hasseWronskianMatrix ψ i j = hasseDeriv i (ψ j) := rfl

 
theorem wronskianDet_fin_two (a b : S[X]) : wronskianDet ![a, b] = wronskian a b := by
  simp [wronskianDet, wronskianMatrix, Matrix.det_fin_two, wronskian]
  ring

 
theorem wronskianDet_eq_C_mul (ψ : Fin n → S[X]) :
    wronskianDet ψ = C (∏ i : Fin n, (Nat.factorial (i : ℕ) : S)) * hasseWronskianDet ψ := by
  have hrow : wronskianMatrix ψ
      = Matrix.diagonal (fun i : Fin n ↦ (C (Nat.factorial (i : ℕ) : S) : S[X]))
        * hasseWronskianMatrix ψ := by
    refine Matrix.ext fun i j ↦ ?_
    rw [Matrix.diagonal_mul, wronskianMatrix_apply, hasseWronskianMatrix_apply,
      ← factorial_smul_hasseDeriv (k := (i : ℕ))]
    simp [nsmul_eq_mul]
  rw [wronskianDet, hrow, Matrix.det_mul, Matrix.det_diagonal, hasseWronskianDet, map_prod]

 

variable {K : Type*} [Field K]

 
theorem dvd_derivative_of_pow_succ_dvd {a : K} {m : ℕ} {p : K[X]}
    (h : ((X : K[X]) - C a) ^ (m + 1) ∣ p) : ((X : K[X]) - C a) ^ m ∣ derivative p := by
  obtain ⟨q, rfl⟩ := h
  rw [derivative_mul, derivative_pow, derivative_X_sub_C, mul_one, Nat.add_sub_cancel]
  exact dvd_add (dvd_mul_of_dvd_left (dvd_mul_left _ _) q)
    (dvd_mul_of_dvd_left (pow_dvd_pow _ (Nat.le_succ m)) _)



 
theorem eq_zero_of_pow_dvd_sum [CharZero K] {n : ℕ} {c : Fin n → K} {d : Fin n → ℕ}
    (hd : Function.Injective d)
    (hdvd : ((X : K[X]) - C 1) ^ n ∣ ∑ j, C (c j) * X ^ d j) : c = 0 := by
  classical
  set f : K[X] := ∑ j, C (c j) * X ^ d j with hf
  have hterm : ∀ (u : K) (k : ℕ),
      (X : K[X]) * derivative (C u * X ^ k) = C (u * (k : K)) * X ^ k := by
    intro u k
    cases k with
    | zero => simp
    | succ k => rw [derivative_C_mul, derivative_X_pow, C_mul, Nat.add_sub_cancel]; ring
  have hstep : ∀ b : Fin n → K, (X : K[X]) * derivative (∑ j, C (b j) * X ^ d j)
      = ∑ j, C (b j * (d j : K)) * X ^ d j := fun b ↦ by
    rw [derivative_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ hterm (b j) (d j)
  have hiter : ∀ i : ℕ, (fun p ↦ (X : K[X]) * derivative p)^[i] f
      = ∑ j, C (c j * (d j : K) ^ i) * X ^ d j := by
    intro i
    induction i with
    | zero => simp [hf]
    | succ i ih =>
        rw [Function.iterate_succ_apply', ih, hstep]
        exact Finset.sum_congr rfl fun j _ ↦ by rw [pow_succ, mul_assoc]
  have hdvd' : ∀ i, i ≤ n → ((X : K[X]) - C 1) ^ (n - i)
      ∣ (fun p ↦ (X : K[X]) * derivative p)^[i] f := by
    intro i
    induction i with
    | zero => simpa using hdvd
    | succ i ih =>
        intro hi
        have h2 := ih (by omega)
        rw [show n - i = (n - (i + 1)) + 1 by omega] at h2
        rw [Function.iterate_succ_apply']
        exact (dvd_derivative_of_pow_succ_dvd h2).mul_left X
  have hroot : ∀ i : Fin n, ∑ j, c j * (d j : K) ^ (i : ℕ) = 0 := by
    intro i
    have h1 : ((X : K[X]) - C 1) ∣ (fun p ↦ (X : K[X]) * derivative p)^[(i : ℕ)] f :=
      dvd_trans (dvd_pow_self _ (by have := i.isLt; omega)) (hdvd' i i.isLt.le)
    obtain ⟨q, hq⟩ := h1
    have h2 : ((fun p ↦ (X : K[X]) * derivative p)^[(i : ℕ)] f).eval 1 = 0 := by
      rw [hq]; simp
    rw [hiter, eval_finsetSum] at h2
    simpa using h2
  have hvan : (Matrix.vandermonde fun j ↦ (d j : K)).det ≠ 0 :=
    Matrix.det_vandermonde_ne_zero_iff.mpr fun x y h ↦ hd (Nat.cast_injective h)
  have hker : (Matrix.vandermonde fun j ↦ (d j : K)).transpose.mulVec c = 0 := by
    funext i
    have h := hroot i
    simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.vandermonde_apply,
      Pi.zero_apply]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  exact Matrix.eq_zero_of_mulVec_eq_zero (by rwa [Matrix.det_transpose]) hker




 
theorem det_choose_ne_zero [CharZero K] {n : ℕ} {d : Fin n → ℕ} (hd : Function.Injective d) :
    (Matrix.of fun (i j : Fin n) ↦ (((d j).choose (i : ℕ) : ℕ) : K)).det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨c, hc0, hc⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  refine hc0 (eq_zero_of_pow_dvd_sum hd ?_)
  have htaylor : taylor (1 : K) (∑ j, C (c j) * X ^ d j)
      = ∑ j, C (c j) * (X + C 1) ^ d j := by
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [taylor_apply, mul_comp, C_comp, X_pow_comp]
  have hcoeff : ∀ i < n, (taylor (1 : K) (∑ j, C (c j) * X ^ d j)).coeff i = 0 := by
    intro i hi
    have h := congrFun hc ⟨i, hi⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, Pi.zero_apply] at h
    rw [htaylor, finsetSum_coeff]
    simp only [coeff_C_mul, C_1, coeff_X_add_one_pow]
    rw [← h]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  obtain ⟨g, hg⟩ := (X_pow_dvd_iff (n := n)).mpr hcoeff
  refine ⟨g.comp ((X : K[X]) - C 1), ?_⟩
  have h := congrArg (fun p ↦ p.comp ((X : K[X]) - C 1)) hg
  simp only [taylor_apply, comp_assoc, add_comp, X_comp, C_comp, sub_add_cancel, comp_X,
    mul_comp, pow_comp] at h
  exact h

 



 
theorem exists_natDegree_injective {n : ℕ} {ψ : Fin n → K[X]} (hψ : LinearIndependent K ψ) :
    ∃ g : Fin n → K[X], (∀ i, g i ∈ Submodule.span K (Set.range ψ)) ∧ (∀ i, g i ≠ 0) ∧
      Function.Injective fun i ↦ (g i).natDegree := by
  classical
  set V : Submodule K K[X] := Submodule.span K (Set.range ψ) with hV
  obtain ⟨B, hB⟩ : ∃ B : ℕ, ∀ f ∈ V, f.natDegree ≤ B := by
    refine ⟨Finset.univ.sup fun j ↦ (ψ j).natDegree, fun f hf ↦ ?_⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun K).mp hf
    refine natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
    rw [smul_eq_C_mul]
    exact (natDegree_C_mul_le _ _).trans
      (Finset.le_sup (f := fun j ↦ (ψ j).natDegree) (Finset.mem_univ j))
  set D : Finset ℕ := (Finset.range (B + 1)).filter
    (fun m ↦ ∃ f ∈ V, f ≠ 0 ∧ f.natDegree = m) with hD
  have hex : ∀ m : ℕ, ∃ f : K[X], m ∈ D → (f ∈ V ∧ f ≠ 0 ∧ f.natDegree = m) := by
    intro m
    by_cases hm : m ∈ D
    · obtain ⟨f, hf1, hf2, hf3⟩ := (Finset.mem_filter.mp hm).2
      exact ⟨f, fun _ ↦ ⟨hf1, hf2, hf3⟩⟩
    · exact ⟨0, fun h ↦ absurd h hm⟩
  choose g hg using hex
  have hmemD : ∀ f ∈ V, f ≠ 0 → f.natDegree ∈ D := fun f hf hf0 ↦
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hB f hf)), f, hf, hf0, rfl⟩
  have hspan : ∀ m : ℕ, ∀ f ∈ V, f.natDegree = m → f ∈ Submodule.span K (g '' ↑D) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro f hf hfdeg
      rcases eq_or_ne f 0 with rfl | hf0
      · exact Submodule.zero_mem _
      have hmD : m ∈ D := hfdeg ▸ hmemD f hf hf0
      obtain ⟨hgV, hg0, hgdeg⟩ := hg m hmD
      set c : K := f.leadingCoeff / (g m).leadingCoeff with hc
      have hcne : c ≠ 0 :=
        div_ne_zero (leadingCoeff_ne_zero.mpr hf0) (leadingCoeff_ne_zero.mpr hg0)
      have hmem : C c * g m ∈ Submodule.span K (g '' ↑D) := by
        rw [← smul_eq_C_mul]
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hmD, rfl⟩)
      have hCmemV : C c * g m ∈ V := by
        rw [← smul_eq_C_mul]; exact Submodule.smul_mem _ _ hgV
      have hdeg : (f - C c * g m).degree < f.degree := by
        refine degree_sub_lt_left ?_ hf0 ?_
        · rw [degree_C_mul hcne, degree_eq_natDegree hf0, degree_eq_natDegree hg0, hfdeg, hgdeg]
        · rw [leadingCoeff_mul, leadingCoeff_C, hc,
            div_mul_cancel₀ _ (leadingCoeff_ne_zero.mpr hg0)]
      rcases eq_or_ne (f - C c * g m) 0 with h0 | h0
      · rw [sub_eq_zero] at h0
        exact h0 ▸ hmem
      · have hlt : (f - C c * g m).natDegree < m := by
          have h := natDegree_lt_natDegree h0 hdeg
          rwa [hfdeg] at h
        have hsub := ih _ hlt (f - C c * g m) (Submodule.sub_mem _ hf hCmemV) rfl
        have hfeq : f = (f - C c * g m) + C c * g m := by ring
        rw [hfeq]
        exact Submodule.add_mem _ hsub hmem
  have hcard : n ≤ D.card := by
    have h1 : Module.finrank K V = n := by
      rw [hV, finrank_span_eq_card hψ, Fintype.card_fin]
    have : FiniteDimensional K (Submodule.span K ((D.image g : Finset K[X]) : Set K[X])) :=
      FiniteDimensional.span_of_finite _ (Finset.finite_toSet _)
    have h2 : V ≤ Submodule.span K ((D.image g : Finset K[X]) : Set K[X]) := by
      intro f hf
      refine Submodule.span_mono ?_ (hspan _ f hf rfl)
      rintro x ⟨m, hm, rfl⟩
      exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨m, hm, rfl⟩)
    calc n = Module.finrank K V := h1.symm
      _ ≤ Module.finrank K (Submodule.span K ((D.image g : Finset K[X]) : Set K[X])) :=
          Submodule.finrank_mono h2
      _ ≤ (D.image g).card := finrank_span_finset_le_card _
      _ ≤ D.card := Finset.card_image_le
  obtain ⟨t, htD, htcard⟩ := Finset.exists_subset_card_eq hcard
  have hmem : ∀ i : Fin n, ((t.orderIsoOfFin htcard i : ℕ)) ∈ D :=
    fun i ↦ htD (t.orderIsoOfFin htcard i).2
  refine ⟨fun i ↦ g (t.orderIsoOfFin htcard i), fun i ↦ (hg _ (hmem i)).1,
    fun i ↦ (hg _ (hmem i)).2.1, fun i₁ i₂ h ↦ ?_⟩
  have h1 := (hg _ (hmem i₁)).2.2
  have h2 := (hg _ (hmem i₂)).2.2
  exact (t.orderIsoOfFin htcard).injective (Subtype.ext (by rw [← h1, ← h2]; exact h))

 



 
theorem coeff_prod_hasseDeriv {n : ℕ} (g : Fin n → K[X]) (τ : Equiv.Perm (Fin n)) :
    (∏ i, hasseDeriv (τ i : ℕ) (g i)).coeff ((∑ i, (g i).natDegree) - ∑ i : Fin n, (i : ℕ))
      = (∏ i, (g i).leadingCoeff) * ∏ i, (((g i).natDegree.choose (τ i : ℕ) : ℕ) : K) := by
  classical
  by_cases hgood : ∀ i, (τ i : ℕ) ≤ (g i).natDegree
  · have hsum : ∑ i, ((g i).natDegree - (τ i : ℕ))
        = (∑ i, (g i).natDegree) - ∑ i : Fin n, (i : ℕ) := by
      have h1 : (∑ i, ((g i).natDegree - (τ i : ℕ))) + ∑ i, ((τ i : ℕ))
          = ∑ i, (g i).natDegree := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hgood i)
      have h2 : ∑ i, ((τ i : ℕ)) = ∑ i : Fin n, (i : ℕ) := Equiv.sum_comp τ fun i ↦ (i : ℕ)
      omega
    rw [← hsum, coeff_prod_of_natDegree_le' _ _ _ fun i _ ↦ natDegree_hasseDeriv_le _ _,
      ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hasseDeriv_coeff, Nat.sub_add_cancel (hgood i), coeff_natDegree, mul_comm]
  · simp only [not_forall, not_le] at hgood
    obtain ⟨i₀, hi₀⟩ := hgood
    have h1 : hasseDeriv (τ i₀ : ℕ) (g i₀) = 0 := hasseDeriv_eq_zero_of_lt_natDegree _ _ hi₀
    have h2 : (((g i₀).natDegree.choose (τ i₀ : ℕ) : ℕ) : K) = 0 := by
      rw [Nat.choose_eq_zero_of_lt hi₀, Nat.cast_zero]
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) h1, coeff_zero,
      show (∏ i, (((g i).natDegree.choose (τ i : ℕ) : ℕ) : K)) = 0 from
        Finset.prod_eq_zero (Finset.mem_univ i₀) h2, mul_zero]

 
theorem coeff_hasseWronskianDet {n : ℕ} (g : Fin n → K[X]) :
    (hasseWronskianDet g).coeff ((∑ i, (g i).natDegree) - ∑ i : Fin n, (i : ℕ))
      = (∏ i, (g i).leadingCoeff)
        * (Matrix.of fun (i j : Fin n) ↦ (((g j).natDegree.choose (i : ℕ) : ℕ) : K)).det := by
  classical
  rw [hasseWronskianDet, Matrix.det_apply', finsetSum_coeff, Matrix.det_apply', Finset.mul_sum]
  refine Finset.sum_congr rfl fun τ _ ↦ ?_
  have hc : ((Equiv.Perm.sign τ : ℤ) : K[X]) = C ((Equiv.Perm.sign τ : ℤ) : K) := by simp
  simp only [hasseWronskianMatrix, Matrix.of_apply]
  rw [hc, coeff_C_mul, coeff_prod_hasseDeriv]
  ring

 



 
theorem hasseWronskianDet_ne_zero [CharZero K] {n : ℕ} {ψ : Fin n → K[X]}
    (hψ : LinearIndependent K ψ) : hasseWronskianDet ψ ≠ 0 := by
  classical
  obtain ⟨g, hgV, hg0, hginj⟩ := exists_natDegree_injective hψ
  have hgdet : hasseWronskianDet g ≠ 0 := by
    intro h
    have hco := coeff_hasseWronskianDet g
    rw [h, coeff_zero] at hco
    exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun i _ ↦ leadingCoeff_ne_zero.mpr (hg0 i))
      (det_choose_ne_zero hginj) hco.symm
  choose M hM using fun i ↦ (Submodule.mem_span_range_iff_exists_fun K).mp (hgV i)
  have hmat : hasseWronskianMatrix g
      = hasseWronskianMatrix ψ * Matrix.of fun k i ↦ C (M i k) := by
    refine Matrix.ext fun i j ↦ ?_
    rw [hasseWronskianMatrix_apply, ← hM j, map_sum, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun k _ ↦ by
      rw [hasseWronskianMatrix_apply, Matrix.of_apply, map_smul, smul_eq_C_mul, mul_comm]
  intro h
  refine hgdet ?_
  rw [hasseWronskianDet, hmat, Matrix.det_mul, ← hasseWronskianDet, h, zero_mul]



 
theorem hasseWronskianDet_eq_zero_of_not_linearIndependent {n : ℕ} {ψ : Fin n → K[X]}
    (hψ : ¬ LinearIndependent K ψ) : hasseWronskianDet ψ = 0 := by
  classical
  obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hψ
  have hker : (hasseWronskianMatrix ψ).mulVec (fun j ↦ C (c j)) = 0 := by
    funext i
    have hz : (hasseDeriv (i : ℕ)) (∑ j, c j • ψ j) = 0 := by rw [hc, map_zero]
    rw [map_sum] at hz
    simp only [Matrix.mulVec, dotProduct, hasseWronskianMatrix_apply, Pi.zero_apply]
    rw [← hz]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, smul_eq_C_mul, mul_comm]
  exact Matrix.exists_mulVec_eq_zero_iff.mp
    ⟨fun j ↦ C (c j), fun h ↦ hi₀ (by simpa using congrFun h i₀), hker⟩

 
theorem linearIndependent_iff_hasseWronskianDet_ne_zero [CharZero K] {n : ℕ} (ψ : Fin n → K[X]) :
    LinearIndependent K ψ ↔ hasseWronskianDet ψ ≠ 0 :=
  ⟨hasseWronskianDet_ne_zero, fun h ↦ by
    by_contra hn
    exact h (hasseWronskianDet_eq_zero_of_not_linearIndependent hn)⟩



 
theorem linearIndependent_iff_wronskianDet_ne_zero [CharZero K] {n : ℕ} (ψ : Fin n → K[X]) :
    LinearIndependent K ψ ↔ wronskianDet ψ ≠ 0 := by
  have hfac : (C (∏ i : Fin n, (Nat.factorial (i : ℕ) : K)) : K[X]) ≠ 0 := by
    rw [Ne, C_eq_zero]
    exact Finset.prod_ne_zero_iff.mpr fun i _ ↦ Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  rw [linearIndependent_iff_hasseWronskianDet_ne_zero, wronskianDet_eq_C_mul]
  exact ⟨fun h ↦ mul_ne_zero hfac h, fun h hz ↦ h (by rw [hz, mul_zero])⟩

 

 
example (a b : ℚ[X]) : wronskianDet ![a, b] = wronskian a b := wronskianDet_fin_two a b

 
example : wronskianDet ![(1 : ℚ[X]), X, X ^ 2] = 2 := by
  simp [wronskianDet, wronskianMatrix, Matrix.det_fin_three, Function.iterate_succ_apply']
  ring



 
example : LinearIndependent (ZMod 2) ![(1 : (ZMod 2)[X]), X ^ 2] ∧
    wronskianDet ![(1 : (ZMod 2)[X]), X ^ 2] = 0 ∧
    hasseWronskianDet ![(1 : (ZMod 2)[X]), X ^ 2] = 0 := by
  have hd : derivative (X ^ 2 : (ZMod 2)[X]) = 0 := by
    rw [derivative_X_pow, show ((2 : ℕ) : ZMod 2) = 0 by decide, map_zero, zero_mul]
  refine ⟨LinearIndependent.pair_iff.mpr fun s t h ↦ ⟨?_, ?_⟩, ?_, ?_⟩
  · simpa [Polynomial.coeff_one] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 0) h
  · simpa [Polynomial.coeff_one] using congrArg (fun p : (ZMod 2)[X] ↦ p.coeff 2) h
  · rw [wronskianDet_fin_two, wronskian, hd]
    simp
  · simp only [hasseWronskianDet, hasseWronskianMatrix, Matrix.det_fin_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.val_zero,
      Fin.val_one, hasseDeriv_zero', hasseDeriv_one', derivative_one, hd, mul_zero, sub_zero]

end Polynomial

end

end
end BaysSec_25

section BaysSec_26
























 

open Polynomial

namespace Matveev.Baker

 
abbrev Idx (N : ℕ) := ℕ × (Fin N → ℕ) × ℕ


 
structure Data (N : ℕ) where
  ℓ : Fin N → ℂ
  β : Fin N → ℂ
  β₀ : ℂ

variable {N : ℕ} (D : Data N)

namespace Data

 
def γ (j : Idx N) (r : Fin N) : ℂ := j.2.1 r + j.2.2 * D.β r

 
def c (j : Idx N) : ℂ := j.2.2 * D.β₀

 
def W (j : Idx N) : ℂ := D.c j + ∑ r, D.γ j r * D.ℓ r

 
noncomputable def P (j : Idx N) (m : Fin N → ℕ) : ℂ := ∏ r, (D.γ j r * D.ℓ r) ^ m r

end Data

 
noncomputable def Q {R : Type*} [CommRing R] (c : R) (k : ℕ) : ℕ → R[X]
  | 0 => X ^ k
  | m + 1 => derivative (Q c k m) + C c * Q c k m

namespace Data

 
noncomputable def term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j)


 
noncomputable def f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) : ℂ :=
  ∑ j ∈ S, p j * D.term j m₀ m z

lemma P_add_single (j : Idx N) (m : Fin N → ℕ) (r : Fin N) :
    D.P j (m + Pi.single r 1) = D.P j m * (D.γ j r * D.ℓ r) := by
  classical
  simp only [P, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
  congr 1
  rw [Finset.prod_eq_single r (fun s _ hs ↦ by simp [hs]) (by simp)]
  simp

lemma sum_term_add_single (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    ∑ r, D.term j m₀ (m + Pi.single r 1) z =
      (Q (D.c j) j.1 m₀).eval z * D.P j m * Complex.exp (z * D.W j) *
        ∑ r, D.γ j r * D.ℓ r := by
  simp only [term, P_add_single]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun r _ ↦ by ring

 
theorem hasDerivAt_term (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.term j m₀ m)
      (D.term j (m₀ + 1) m z + ∑ r, D.term j m₀ (m + Pi.single r 1) z) z := by
  have h1 := (Q (D.c j) j.1 m₀).hasDerivAt z
  have h2 : HasDerivAt (fun z ↦ Complex.exp (z * D.W j))
      (Complex.exp (z * D.W j) * (1 * D.W j)) z :=
    ((hasDerivAt_id z).mul_const (D.W j)).cexp
  refine ((h1.mul_const (D.P j m)).mul h2).congr_deriv ?_
  rw [sum_term_add_single]
  simp only [term, Q, eval_add, eval_mul, eval_C, W]
  ring

 
theorem hasDerivAt_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) (z : ℂ) :
    HasDerivAt (D.f S p m₀ m)
      (D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z := by
  have h := HasDerivAt.fun_sum (u := S) fun j _ ↦ (D.hasDerivAt_term j m₀ m z).const_mul (p j)
  refine h.congr_deriv ?_
  simp only [f, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
  rw [Finset.sum_comm]

theorem differentiable_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    Differentiable ℂ (D.f S p m₀ m) :=
  fun z ↦ (D.hasDerivAt_f S p m₀ m z).differentiableAt

theorem deriv_f (S : Finset (Idx N)) (p : Idx N → ℂ) (m₀ : ℕ) (m : Fin N → ℕ) :
    deriv (D.f S p m₀ m) =
      fun z ↦ D.f S p (m₀ + 1) m z + ∑ r, D.f S p m₀ (m + Pi.single r 1) z :=
  funext fun z ↦ (D.hasDerivAt_f S p m₀ m z).deriv

lemma sum_add_single (m : Fin N → ℕ) (r : Fin N) :
    ∑ s, (m + Pi.single r 1 : Fin N → ℕ) s = ∑ s, m s + 1 := by
  simp [Finset.sum_add_distrib, Finset.sum_pi_single']




 
theorem iteratedDeriv_f_eq_zero (S : Finset (Idx N)) (p : Idx N → ℂ) {z : ℂ} {T : ℕ}
    (h : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ r, m r ≤ T → D.f S p m₀ m z = 0) :
    ∀ k m₀ (m : Fin N → ℕ), k + (m₀ + ∑ r, m r) ≤ T →
      iteratedDeriv k (D.f S p m₀ m) z = 0 := by
  intro k
  induction k with
  | zero =>
    intro m₀ m hk
    rw [iteratedDeriv_zero]
    exact h m₀ m (by omega)
  | succ k ih =>
    intro m₀ m hk
    have hcd : ∀ m₀' (m' : Fin N → ℕ), ContDiffAt ℂ k (D.f S p m₀' m') z := fun _ _ ↦
      (Differentiable.contDiff (D.differentiable_f S p _ _)).contDiffAt
    have hsumd : ContDiffAt ℂ k (fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z :=
      (Differentiable.contDiff
        (Differentiable.fun_sum fun r _ ↦ D.differentiable_f S p _ _)).contDiffAt
    rw [iteratedDeriv_succ', D.deriv_f]
    change iteratedDeriv k
      (D.f S p (m₀ + 1) m + fun z ↦ ∑ r, D.f S p m₀ (m + Pi.single r 1) z) z = 0
    rw [iteratedDeriv_add (hcd _ _) hsumd, iteratedDeriv_fun_sum fun r _ ↦ hcd _ _,
      ih (m₀ + 1) m (by omega), zero_add]
    refine Finset.sum_eq_zero fun r _ ↦ ih m₀ _ ?_
    rw [sum_add_single]
    omega

end Data

end Matveev.Baker
end BaysSec_26

section BaysSec_27








 

open Metric

namespace Matveev

variable {ι : Type*}

 
noncomputable def expPoly (s : Finset ι) (a : ι → ℂ) (k : ι → ℕ) (w : ι → ℂ) : ℂ → ℂ :=
  fun z ↦ ∑ i ∈ s, a i * z ^ k i * Complex.exp (w i * z)

variable (s : Finset ι) (a : ι → ℂ) (k : ι → ℕ) (w : ι → ℂ)

lemma expPoly_apply (z : ℂ) :
    expPoly s a k w z = ∑ i ∈ s, a i * z ^ k i * Complex.exp (w i * z) := rfl

theorem differentiable_expPoly : Differentiable ℂ (expPoly s a k w) :=
  Differentiable.fun_sum fun _i _ ↦
    ((differentiable_const _).mul (differentiable_id.pow _)).mul
      ((differentiable_const _).mul differentiable_id).cexp

theorem analyticOnNhd_expPoly (U : Set ℂ) : AnalyticOnNhd ℂ (expPoly s a k w) U :=
  fun z _ ↦ (differentiable_expPoly s a k w).analyticAt z

 
theorem norm_expPoly_le (z : ℂ) :
    ‖expPoly s a k w z‖ ≤ ∑ i ∈ s, ‖a i‖ * ‖z‖ ^ k i * Real.exp (‖w i‖ * ‖z‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  rw [norm_mul, norm_mul, norm_pow, Complex.norm_exp]
  gcongr
  exact (Complex.re_le_norm _).trans_eq (norm_mul _ _)

 
theorem norm_expPoly_le_of_norm_le {z : ℂ} {R : ℝ} (hz : ‖z‖ ≤ R) :
    ‖expPoly s a k w z‖ ≤ ∑ i ∈ s, ‖a i‖ * R ^ k i * Real.exp (‖w i‖ * R) := by
  have hR : 0 ≤ R := (norm_nonneg z).trans hz
  refine (norm_expPoly_le s a k w z).trans (Finset.sum_le_sum fun i _ ↦ ?_)
  gcongr


 
theorem norm_iteratedDeriv_le_of_differentiable {f : ℂ → ℂ} (hf : Differentiable ℂ f) (n : ℕ)
    {c : ℂ} {R C : ℝ} (hR : 0 < R) (hC : ∀ z ∈ sphere c R, ‖f z‖ ≤ C) :
    ‖iteratedDeriv n f c‖ ≤ n.factorial * C / R ^ n :=
  Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le n hR hf.diffContOnCl hC

end Matveev
end BaysSec_27

section BaysSec_28








 

open Height Real AdmissibleAbsValues

namespace Matveev

variable {K : Type*} [Field K] [AdmissibleAbsValues K]

 
theorem logHeight₁_natCast_le (n : ℕ) : logHeight₁ (n : K) ≤ totalWeight K * log n := by
  rw [Height.logHeight₁_eq]
  have hnonarch : ∑ᶠ v : nonarchAbsVal (K := K), log⁺ (v.val (n : K)) = 0 :=
    finsum_eq_zero_of_forall_eq_zero fun v ↦ by
      rw [posLog_eq_zero_iff, abs_of_nonneg (v.val.nonneg _)]
      exact IsNonarchimedean.apply_natCast_le_one (by simp) v.val.map_one
        (isNonarchimedean _ v.prop)
  rw [hnonarch, add_zero]
  calc (archAbsVal.map fun v ↦ log⁺ (v (n : K))).sum
      ≤ (archAbsVal.map fun _ ↦ log (n : ℝ)).sum :=
        Multiset.sum_map_le_sum_map _ _ fun v _ ↦ by
          rw [← log_of_nat_eq_posLog]
          exact posLog_le_posLog (by linarith [v.nonneg (n : K)]) (v.apply_nat_le_self n)
    _ = totalWeight K * log n := by
        rw [Multiset.map_const', Multiset.sum_replicate, nsmul_eq_mul]
        rfl

 
theorem logHeight₁_intCast_le (z : ℤ) :
    logHeight₁ (z : K) ≤ totalWeight K * log z.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · simpa using logHeight₁_natCast_le (K := K) n
  · simpa using logHeight₁_natCast_le (K := K) n

end Matveev
end BaysSec_28

section BaysSec_29










 

open NumberField Height Real

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

 
theorem log_norm_le_logHeight₁ (σ : K →+* ℂ) (x : K) : log ‖σ x‖ ≤ logHeight₁ x := by
  set w := InfinitePlace.mk σ
  have hw : w x = ‖σ x‖ := InfinitePlace.apply σ x
  calc log ‖σ x‖ ≤ log⁺ (w x) := by rw [← hw]; exact le_max_right _ _
    _ ≤ w.mult * log⁺ (w x) := le_mul_of_one_le_left posLog_nonneg InfinitePlace.one_le_mult
    _ ≤ ∑ v : InfinitePlace K, v.mult * log⁺ (v x) :=
        Finset.single_le_sum (f := fun v : InfinitePlace K ↦ (v.mult : ℝ) * log⁺ (v x))
          (fun v _ ↦ mul_nonneg (Nat.cast_nonneg _) posLog_nonneg) (Finset.mem_univ w)
    _ ≤ (∑ v : InfinitePlace K, v.mult * log⁺ (v x)) + ∑ᶠ v : FinitePlace K, log⁺ (v x) :=
        le_add_of_nonneg_right (finsum_nonneg fun _ ↦ posLog_nonneg)
    _ = logHeight₁ x := (NumberField.logHeight₁_eq x).symm



 
theorem neg_logHeight₁_le_log_norm (σ : K →+* ℂ) (x : K) :
    -logHeight₁ x ≤ log ‖σ x‖ := by
  have h := log_norm_le_logHeight₁ σ x⁻¹
  rw [map_inv₀, norm_inv, log_inv, logHeight₁_inv] at h
  linarith

 
theorem logHeight₁_prod_zpow_le {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    logHeight₁ (∏ i ∈ s, α i ^ b i) ≤ ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i) := by
  refine (logHeight₁_prod_le s _).trans (le_of_eq ?_)
  exact Finset.sum_congr rfl fun i _ ↦ logHeight₁_zpow (α i) (b i)



 
theorem trivial_lower_bound (σ : K →+* ℂ) {ι : Type*} (s : Finset ι) (α : ι → K) (b : ι → ℤ) :
    -(Module.finrank ℚ K * log 2 + ∑ i ∈ s, (b i).natAbs * logHeight₁ (α i))
      ≤ log ‖σ (∏ i ∈ s, α i ^ b i) - 1‖ := by
  set P := ∏ i ∈ s, α i ^ b i
  have hL := neg_logHeight₁_le_log_norm σ (P - 1)
  rw [map_sub, map_one] at hL
  have hadd : logHeight₁ (P - 1) ≤ totalWeight K * log 2 + logHeight₁ P := by
    have := logHeight₁_add_le P (-1)
    rwa [logHeight₁_neg, logHeight₁_one, add_zero, ← sub_eq_add_neg] at this
  rw [NumberField.totalWeight_eq_finrank] at hadd
  have hP := logHeight₁_prod_zpow_le s α b
  linarith

end Matveev
end BaysSec_29

section BaysSec_30











 

namespace Matveev


 
theorem natCast_le_analyticOrderAt_iff_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero hf


 
theorem natCast_le_analyticOrderAt_of_iteratedDeriv {f : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv hf n).mpr h

 
theorem natCast_le_analyticOrderAt_iff_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) (z : ℂ) (n : ℕ) :
    (n : ℕ∞) ≤ analyticOrderAt f z ↔ ∀ k < n, iteratedDeriv k f z = 0 :=
  natCast_le_analyticOrderAt_iff_iteratedDeriv (hf.analyticAt z) n


 
theorem natCast_le_analyticOrderAt_of_iteratedDeriv' {f : ℂ → ℂ}
    (hf : Differentiable ℂ f) {z : ℂ} {n : ℕ} (h : ∀ k < n, iteratedDeriv k f z = 0) :
    (n : ℕ∞) ≤ analyticOrderAt f z :=
  (natCast_le_analyticOrderAt_iff_iteratedDeriv' hf z n).mpr h


 
theorem natCast_le_analyticOrderAt_on {f : ℂ → ℂ} (hf : Differentiable ℂ f)
    {s : Set ℂ} {m : ℂ → ℕ} (h : ∀ z ∈ s, ∀ k < m z, iteratedDeriv k f z = 0) :
    ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z := fun z hz ↦
  natCast_le_analyticOrderAt_of_iteratedDeriv' hf (h z hz)

end Matveev
end BaysSec_30

section BaysSec_31














 

open Metric Real MeromorphicOn

namespace Matveev


 
lemma sum_le_finsum_divisor {f : ℂ → ℂ} {c : ℂ} {r : ℝ} (hr : 0 < r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hfc : f c ≠ 0)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ∑ z ∈ s, (m z : ℤ) ≤ ∑ᶠ u, divisor f (closedBall c r) u := by
  classical
  have hc : c ∈ closedBall c r := mem_closedBall_self hr.le
  have hne : ∀ z ∈ closedBall c r, analyticOrderAt f z ≠ ⊤ := fun z hz ↦
    hf.analyticOrderAt_ne_top_of_isPreconnected (convex_closedBall c r).isPreconnected hc hz
      (by rw [analyticOrderAt_eq_zero.mpr (Or.inr hfc)]; exact ENat.zero_ne_top)
  have hdiv : ∀ z ∈ s, (m z : ℤ) ≤ divisor f (closedBall c r) z := fun z hz ↦ by
    obtain ⟨k, hk⟩ := ENat.ne_top_iff_exists.mp (hne z (hs z hz))
    rw [hf.divisor_apply (hs z hz), ← hk]
    have hmk : m z ≤ k := by exact_mod_cast hk ▸ hm z hz
    simpa using (Nat.cast_le (α := ℤ)).mpr hmk
  have hfin := (divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)
  rw [finsum_eq_sum_of_support_subset _ (s := s ∪ hfin.toFinset)
    (fun u hu ↦ by simp [hu])]
  calc ∑ z ∈ s, (m z : ℤ) ≤ ∑ z ∈ s, divisor f (closedBall c r) z := Finset.sum_le_sum hdiv
    _ ≤ ∑ z ∈ s ∪ hfin.toFinset, divisor f (closedBall c r) z :=
        Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
          fun u _ _ ↦ by simpa using hf.divisor_nonneg u



 
theorem norm_le_of_zeros {f : ℂ → ℂ} {c : ℂ} {r R M : ℝ} (hr : 0 < r) (hrR : r < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ sphere c R, ‖f z‖ ≤ M)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c r) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f c‖ ≤ M * (r / R) ^ (∑ z ∈ s, m z) := by
  have hR : 0 < R := hr.trans hrR
  have hM0 : 0 < M := zero_lt_one.trans_le hM
  rcases eq_or_ne (f c) 0 with hfc | hfc
  · rw [hfc, norm_zero]
    positivity
  have hfr : AnalyticOnNhd ℂ f (closedBall c r) := hf.mono (closedBall_subset_closedBall hrR.le)
  have hJ := AnalyticOnNhd.sum_divisor_le (c := c) (r := r) (R := R) (M := M) (f := f)
    (abs_pos.mpr hr.ne') (by rw [abs_of_pos hr, abs_of_pos hR]; exact hrR) hM
    (by rwa [abs_of_pos hR]) hfc (by rwa [abs_of_pos hR])
  rw [abs_of_pos hr] at hJ
  have hsub := sum_le_finsum_divisor hr hfr hfc s hs m hm
  have hcast : ((∑ z ∈ s, m z : ℕ) : ℝ) ≤ ((∑ᶠ u, divisor f (closedBall c r) u : ℤ) : ℝ) := by
    exact_mod_cast hsub
  have hpos : 0 < log (R / r) := log_pos ((one_lt_div hr).mpr hrR)
  have hfcpos : 0 < ‖f c‖ := norm_pos_iff.mpr hfc
  have hN : ((∑ z ∈ s, m z : ℕ) : ℝ) * log (R / r) ≤ log M - log ‖f c‖ := by
    rw [← log_div hM0.ne' hfcpos.ne']
    exact (le_div_iff₀ hpos).mp (hcast.trans hJ)
  have hrev : log (r / R) = -log (R / r) := by rw [← log_inv, inv_div]
  rw [← log_le_log_iff hfcpos (by positivity), log_mul hM0.ne' (by positivity), log_pow, hrev]
  linarith




 
theorem norm_le_of_zeros' {f : ℂ → ℂ} {c w : ℂ} {ρ R M : ℝ} (hρ : 0 < ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M) (hf : AnalyticOnNhd ℂ f (closedBall c R))
    (hbound : ∀ z ∈ closedBall c R, ‖f z‖ ≤ M) (hw : w ∈ closedBall c ρ)
    (s : Finset ℂ) (hs : ∀ z ∈ s, z ∈ closedBall c ρ) (m : ℂ → ℕ)
    (hm : ∀ z ∈ s, (m z : ℕ∞) ≤ analyticOrderAt f z) :
    ‖f w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (∑ z ∈ s, m z) := by
  have hwc : dist w c ≤ ρ := mem_closedBall.mp hw
  
  have hsubset : closedBall w (R - ρ) ⊆ closedBall c R := fun z hz ↦ by
    rw [mem_closedBall] at hz ⊢
    linarith [dist_triangle z w c]
  refine norm_le_of_zeros (c := w) (by linarith) (by linarith) hM (hf.mono hsubset)
    (fun z hz ↦ hbound z (hsubset (sphere_subset_closedBall hz))) s (fun z hz ↦ ?_) m hm
  have hzc : dist z c ≤ ρ := mem_closedBall.mp (hs z hz)
  rw [mem_closedBall]
  linarith [dist_triangle z c w, dist_comm w c]

end Matveev
end BaysSec_31

section BaysSec_32



















 

open NumberField Module Matrix Finset

namespace Matveev

variable (K : Type*) [Field K] [NumberField K]

local instance baysLocalMatNorm {m n α : Type*} [Fintype m] [Fintype n] [SeminormedAddCommGroup α] : SeminormedAddCommGroup (Matrix m n α) := Matrix.seminormedAddCommGroup



 
theorem exists_abs_basis_repr_le :
    ∃ C : ℝ, 0 < C ∧ ∀ (x : 𝓞 K) (k : Free.ChooseBasisIndex ℤ (𝓞 K)),
      |((RingOfIntegers.basis K).repr x k : ℝ)| ≤ C * house (x : K) := by
  classical
  have remark := NumberField.house.basis_repr_norm_le_const_mul_house K
  simp only [Basis.repr_reindex, Finsupp.equivMapDomain_apply, Equiv.symm_symm,
    integralBasis_repr_apply, algebraMap_int_eq, eq_intCast, Rat.cast_intCast,
    Complex.norm_intCast] at remark
  obtain ⟨C, hC⟩ : ∃ C : ℝ, ∀ (x : 𝓞 K) i,
      |((RingOfIntegers.basis K).repr x (NumberField.equivReindex K i) : ℝ)| ≤
        C * house (algebraMap (𝓞 K) K x) := ⟨_, remark⟩
  refine ⟨max C 1, by positivity, fun x k => ?_⟩
  have := hC x ((NumberField.equivReindex K).symm k)
  simp only [Equiv.apply_symm_apply] at this
  exact this.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (house_nonneg _))



 
noncomputable def siegelConst : ℝ := Classical.choose (exists_abs_basis_repr_le K)

theorem siegelConst_pos : 0 < siegelConst K :=
  (Classical.choose_spec (exists_abs_basis_repr_le K)).1

theorem abs_basis_repr_le (x : 𝓞 K) (k : Free.ChooseBasisIndex ℤ (𝓞 K)) :
    |((RingOfIntegers.basis K).repr x k : ℝ)| ≤ siegelConst K * house (x : K) :=
  (Classical.choose_spec (exists_abs_basis_repr_le K)).2 x k




 
theorem exists_ne_zero_int_vec_sum_eq_zero {α β : Type*} [Fintype α] [Fintype β]
    (a : α → β → 𝓞 K) {A : ℝ} (hA : ∀ i j, house (a i j : K) ≤ A)
    (hMN : Fintype.card α * finrank ℚ K < Fintype.card β) :
    ∃ x : β → ℤ, x ≠ 0 ∧ (∀ i, ∑ j, (a i j : K) * x j = 0) ∧
      ∀ j, (|x j| : ℝ) ≤ ((Fintype.card β : ℝ) * max 1 (siegelConst K * A)) ^
        (((Fintype.card α * finrank ℚ K : ℕ) : ℝ) /
          ((Fintype.card β : ℝ) - (Fintype.card α * finrank ℚ K : ℕ))) := by
  classical
  let b := RingOfIntegers.basis K
  have hN : 0 < Fintype.card β := lt_of_le_of_lt (Nat.zero_le _) hMN
  have hcard : Fintype.card (α × Free.ChooseBasisIndex ℤ (𝓞 K)) = Fintype.card α * finrank ℚ K := by
    rw [Fintype.card_prod, ← finrank_eq_card_basis b, RingOfIntegers.rank]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with hM | hM
  · 
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hM
    obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hN
    refine ⟨Pi.single j₀ 1, ?_, fun i => isEmptyElim i, fun j => ?_⟩
    · intro h
      have := congrFun h j₀
      simp at this
    · simp only [hM, zero_mul, Nat.cast_zero, zero_div, Real.rpow_zero]
      by_cases hj : j = j₀
      · subst hj; simp
      · simp [hj]
  · let B : Matrix (α × Free.ChooseBasisIndex ℤ (𝓞 K)) β ℤ := fun p j => b.repr (a p.1 j) p.2
    obtain ⟨t, ht0, htB, htn⟩ := Int.Matrix.exists_ne_zero_int_vec_norm_le B
      (by rw [hcard]; exact hMN) (by rw [hcard]; exact Nat.mul_pos hM finrank_pos)
    rw [hcard] at htn
    refine ⟨t, ht0, fun i => ?_, fun j => ?_⟩
    · have h1 : ∑ j, t j • a i j = 0 := by
        apply b.repr.injective
        ext k
        have := congrFun htB (i, k)
        simp only [mulVec, dotProduct, Pi.zero_apply, B] at this
        rw [map_sum, Finsupp.finsetSum_apply, map_zero, Finsupp.coe_zero, Pi.zero_apply,
          ← this]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      have h2 := congrArg (algebraMap (𝓞 K) K) h1
      simp only [map_sum, map_zsmul, map_zero] at h2
      rw [← h2]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [zsmul_eq_mul, mul_comm]
    · obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hM
      obtain ⟨j₀⟩ := Fintype.card_pos_iff.mp hN
      have hA0 : 0 ≤ A := (house_nonneg _).trans (hA i₀ j₀)
      have hCA : 0 ≤ siegelConst K * A := mul_nonneg (siegelConst_pos K).le hA0
      have hB : ‖B‖ ≤ siegelConst K * A := by
        rw [Matrix.norm_le_iff hCA]
        intro p j
        rw [Int.norm_eq_abs]
        change |((b.repr (a p.1 j) p.2 : ℤ) : ℝ)| ≤ _
        exact (abs_basis_repr_le K (a p.1 j) p.2).trans
          (mul_le_mul_of_nonneg_left (hA p.1 j) (siegelConst_pos K).le)
      have he : 0 ≤ (((Fintype.card α * finrank ℚ K : ℕ) : ℝ) /
          ((Fintype.card β : ℝ) - (Fintype.card α * finrank ℚ K : ℕ))) := by
        apply div_nonneg (Nat.cast_nonneg _)
        rw [sub_nonneg]
        exact_mod_cast hMN.le
      calc (|t j| : ℝ) = ‖t j‖ := (Int.norm_eq_abs _).symm
        _ ≤ ‖t‖ := norm_le_pi_norm t j
        _ ≤ _ := htn
        _ ≤ _ := by
          apply Real.rpow_le_rpow (by positivity) _ he
          gcongr

end Matveev
end BaysSec_32

section BaysSec_33

namespace Q475
open Module
theorem algebraic_projection (K : Type) [Field K] [NumberField K] [Algebra K ℂ]
    (W : Submodule K ℂ) [FiniteDimensional K W] :
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra K L)
      (g : ℂ →ₗ[K] L), ∀ x ∈ W, g x = 0 → x = 0 := by
  obtain ⟨p,hp,hprime⟩ := Nat.exists_infinite_primes (finrank ℚ K * finrank K W + 1)
  letI : NeZero p := ⟨hprime.ne_zero⟩
  let L := CyclotomicField p K
  have hz := IsCyclotomicExtension.zeta_spec p K L
  have hh := IsPrimitiveRoot.lcm_totient_le_finrank hz hz
    (Polynomial.cyclotomic.irreducible_rat (Nat.lcm_pos hprime.pos hprime.pos))
  rw [Nat.lcm_self,Nat.totient_prime hprime,← finrank_mul_finrank ℚ K L] at hh
  have hle : finrank K W ≤ finrank K L :=
    Nat.le_of_mul_le_mul_left (by omega : finrank ℚ K * finrank K W ≤ finrank ℚ K * finrank K L)
      (finrank_pos (R := ℚ) (M := K))
  obtain ⟨v,hv⟩ := exists_linearIndependent_of_le_finrank hle
  let f := (finBasis K W).constr K v
  have hi : Function.Injective f :=
    (finBasis K W).injective_constr_of_linearIndependent (R₂ := K) hv
  obtain ⟨g,hg⟩ := LinearMap.exists_extend f
  refine ⟨L,inferInstance,inferInstance,inferInstance,g,?_⟩
  intro x hx he
  have h : f (⟨x,hx⟩ : W) = f 0 := by
    rw [map_zero,← hg]
    exact he
  exact congrArg Subtype.val (hi h)
end Q475
end BaysSec_33

section BaysSec_34

namespace Q475


 
def AlgebraicSupport : Prop :=
  ∀ {r : ℕ} (α : Fin r → ℂ), (∀ t, α t ≠ 0) →
    (∀ t, IsAlgebraic ℚ (α t)) →
    (∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0) →
    ∀ (I : Type) [Fintype I] (p : I → Polynomial ℂ),
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℤ) (x : I → Fin r → ℤ),
      (∑ a, (p a).eval (d : ℂ) * ∏ t, α t ^ (x a t)) = 0 →
      (∀ R : Finset I, R.Nonempty → R ≠ Finset.univ →
        (∑ a ∈ R, (p a).eval (d : ℂ) * ∏ t, α t ^ (x a t)) ≠ 0) →
      ∀ v w, ‖x v - x w‖ ≤ C * Real.log (2 + ‖d‖)

end Q475
end BaysSec_34

section BaysSec_35

namespace Q475


 
theorem denominator_rows {n r : ℕ} (D : Set (Fin n → ℚ)) (hfull : Submodule.span ℚ D = ⊤)
    (P : (Fin n → Fin r → ℚ) → Prop)
    (h : ∀ v ∈ D, ∃ N : ℕ, 0 < N ∧ ∀ Q, P Q → ∀ j : Fin r, ∃ a : ℤ,
      (N : ℚ) * (∑ i, v i * Q i j) = a) :
    ∃ N : ℕ, 0 < N ∧ ∀ Q, P Q → ∀ i j, ∃ a : ℤ, (N : ℚ) * Q i j = a := by
  have hspan (v : Fin n → ℚ) (hv : v ∈ Submodule.span ℚ D) :
      ∃ N : ℕ, 0 < N ∧ ∀ Q, P Q → ∀ j : Fin r, ∃ a : ℤ,
        (N : ℚ) * (∑ i, v i * Q i j) = a := by
    induction hv using Submodule.span_induction with
    | mem x hx => exact h x hx
    | zero => exact ⟨1, one_pos, fun _ _ _ => ⟨0, by simp⟩⟩
    | add x y _ _ ihx ihy =>
      obtain ⟨M, hM, hx⟩ := ihx
      obtain ⟨N, hN, hy⟩ := ihy
      refine ⟨M * N, mul_pos hM hN, ?_⟩
      intro Q hQ j
      obtain ⟨a, ha⟩ := hx Q hQ j
      obtain ⟨b, hb⟩ := hy Q hQ j
      refine ⟨(N : ℤ) * a + (M : ℤ) * b, ?_⟩
      simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib, Nat.cast_mul, Int.cast_add,
        Int.cast_mul, Int.cast_natCast, ← ha, ← hb]
      ring
    | smul q x _ ih =>
      obtain ⟨N, hN, hx⟩ := ih
      refine ⟨q.den * N, mul_pos q.den_pos hN, ?_⟩
      intro Q hQ j
      obtain ⟨a, ha⟩ := hx Q hQ j
      refine ⟨q.num * a, ?_⟩
      have hq : q * (q.den : ℚ) = q.num :=
        (eq_div_iff (Nat.cast_ne_zero.mpr q.den_ne_zero)).mp (Rat.num_div_den q).symm
      simp only [Pi.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum, Nat.cast_mul,
        Int.cast_mul, ← ha, ← hq]
      ring
  have hrow (i : Fin n) : ∃ N : ℕ, 0 < N ∧ ∀ Q, P Q → ∀ j : Fin r,
      ∃ a : ℤ, (N : ℚ) * Q i j = a := by
    simpa [ite_mul] using hspan (fun k => if k = i then 1 else 0) (by rw [hfull]; trivial)
  choose N hN using hrow
  refine ⟨∏ i, N i, Finset.prod_pos (fun i _ => (hN i).1), ?_⟩
  intro Q hQ i j
  obtain ⟨a, ha⟩ := (hN i).2 Q hQ j
  obtain ⟨t, ht⟩ := Finset.dvd_prod_of_mem N (Finset.mem_univ i)
  refine ⟨(t : ℤ) * a, ?_⟩
  rw [ht, Nat.cast_mul, Int.cast_mul, Int.cast_natCast, ← ha]
  ring

end Q475
end BaysSec_35

section BaysSec_36

namespace Q475


 
theorem algebraicIndependent_of_character_linear {n : ℕ} {F : Type*}
    [Field F] [Algebra ℂ F] (y : Fin n → F)
    (hlin : ∀ (S : Finset (Fin n → ℤ)) (p : (Fin n → ℤ) → ℂ),
      (∃ u ∈ S, p u ≠ 0) →
      ∑ u ∈ S, algebraMap ℂ F (p u) * (∏ i, y i ^ (u i)) ≠ 0) :
    AlgebraicIndependent ℂ y := by
  classical
  apply algebraicIndependent_iff.mpr
  intro P he
  by_contra hP
  let e : (Fin n →₀ ℕ) → (Fin n → ℤ) := fun d i => (d i : ℤ)
  have hi : Function.Injective e := by
    intro d f h
    ext i
    exact Int.ofNat_inj.mp (congrFun h i)
  let c : (Fin n → ℤ) → ℂ := fun u => P.coeff (Function.invFun e u)
  have hc (d : Fin n →₀ ℕ) : c (e d) = P.coeff d :=
    congrArg P.coeff (Function.leftInverse_invFun hi d)
  obtain ⟨d, hd⟩ := MvPolynomial.support_nonempty.mpr hP
  have hn : c (e d) ≠ 0 := by
    rw [hc]
    exact MvPolynomial.mem_support_iff.mp hd
  apply hlin (P.support.image e) c ⟨e d, Finset.mem_image_of_mem e hd, hn⟩
  rw [Finset.sum_image hi.injOn]
  rw [P.as_sum, map_sum] at he
  refine Eq.trans (Finset.sum_congr rfl ?_) he
  intro u _
  rw [hc, MvPolynomial.aeval_monomial, Finsupp.prod_pow]
  simp only [e, zpow_natCast]

end Q475
end BaysSec_36

section BaysSec_37

 

namespace Q475

open Polynomial
open scoped IntermediateField.algebraAdjoinAdjoin

variable {A F : Type*} [AddCommGroup A] [Field F] [Algebra ℂ F]

noncomputable local instance baysLocalPolyAlg (R A : Type*) [CommSemiring R] [Semiring A] [Algebra R A] : Algebra (Polynomial R) (Polynomial A) := Polynomial.algebra R A


private theorem bp37_character_coeff_mem_span (χ : A → F) (hzero : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (L : Submodule ℤ A)
    (a : F) (ha : a ∈ Algebra.adjoin ℂ (χ '' (L : Set A))) :
    C a ∈ Submodule.span ℂ[X] ((fun u => C (χ u)) '' (L : Set A)) := by
  let M : Submonoid F :=
    { carrier := χ '' (L : Set A)
      one_mem' := ⟨0, L.zero_mem, hzero⟩
      mul_mem' := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact ⟨u + v, L.add_mem hu hv, hadd u v⟩ }
  have h : a ∈ Submodule.span ℂ (M : Set F) := by
    change a ∈ (Algebra.adjoin ℂ (M : Set F)).toSubmodule at ha
    rwa [Algebra.adjoin_eq_span, M.closure_eq] at ha
  clear ha
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨u, hu, rfl⟩ := hx
    exact Submodule.subset_span ⟨u, hu, rfl⟩
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
  | smul c x _ hx =>
    have e : C (c • x) = (C c) • C x := by
      rw [Algebra.smul_def, Algebra.smul_def, Polynomial.algebraMap_def,
        coe_mapRingHom, map_C, map_mul]
    rw [e]
    exact Submodule.smul_mem _ _ hx

private theorem bp37_character_poly_mem_span (χ : A → F) (hzero : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (L : Submodule ℤ A)
    (q : Polynomial (Algebra.adjoin ℂ (χ '' (L : Set A)))) :
    q.map (algebraMap (Algebra.adjoin ℂ (χ '' (L : Set A))) F) ∈
      Submodule.span ℂ[X] ((fun u => C (χ u)) '' (L : Set A)) := by
  induction q using Polynomial.induction_on with
  | C a =>
    rw [map_C]
    exact bp37_character_coeff_mem_span χ hzero hadd L a.val a.property
  | add p q hp hq => rw [Polynomial.map_add]; exact Submodule.add_mem _ hp hq
  | monomial n a ih =>
    have h := Submodule.smul_mem _ (X : ℂ[X]) ih
    rw [Algebra.smul_def, Polynomial.algebraMap_def, coe_mapRingHom, map_X] at h
    rw [pow_succ, ← mul_assoc, Polynomial.map_mul, map_X, mul_comm]
    exact h


 
theorem exists_character_polynomial_relation (χ : A → F) (hzero : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v) (L : Submodule ℤ A) (T : F)
    (hT : IsAlgebraic (IntermediateField.adjoin ℂ (χ '' (L : Set A))) T) :
    ∃ S : Finset A, ∃ p : A → Polynomial ℂ, S.Nonempty ∧
      (∀ u ∈ S, u ∈ L ∧ p u ≠ 0) ∧ ∑ u ∈ S, Polynomial.aeval T (p u) * χ u = 0 := by
  obtain ⟨q, hq, hroot⟩ := hT.restrictScalars (Algebra.adjoin ℂ (χ '' (L : Set A)))
  obtain ⟨p, hp, he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ[X]).mp
    (bp37_character_poly_mem_span χ hzero hadd L q)
  refine ⟨p.support, p, Finsupp.support_nonempty_iff.mpr ?_, ?_, ?_⟩
  · intro hz
    rw [hz, map_zero] at he
    have hi : Function.Injective (algebraMap (Algebra.adjoin ℂ (χ '' (L : Set A))) F) :=
      fun _ _ e => Subtype.ext e
    exact (Polynomial.map_ne_zero_iff hi).mpr hq he.symm
  · intro u hu
    exact ⟨(Finsupp.mem_supported ℂ[X] p).mp hp hu, Finsupp.mem_support_iff.mp hu⟩
  · have h := congrArg (Polynomial.eval T) he
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Algebra.smul_def,
      Polynomial.algebraMap_def, coe_mapRingHom, eval_finsetSum, eval_mul, eval_C,
      eval_map_algebraMap, hroot] at h
    exact h

end Q475
end BaysSec_37

section BaysSec_38

namespace Q475

open Polynomial


 
theorem isAlgebraic_of_support_differences
    {A F : Type*} [AddCommGroup A] [Field F] [Algebra ℂ F]
    (χ : A → F) (hzero : χ 0 = 1) (hadd : ∀ u v, χ (u + v) = χ u * χ v)
    (hlin : ∀ (S : Finset A) (p : A → ℂ), (∃ u ∈ S, p u ≠ 0) →
      ∑ u ∈ S, algebraMap ℂ F (p u) * χ u ≠ 0)
    (T : F) (S : Finset A) (p : A → Polynomial ℂ)
    (hp : ∃ u ∈ S, p u ≠ 0)
    (hrel : ∑ u ∈ S, Polynomial.aeval T (p u) * χ u = 0)
    (L : Submodule ℤ A) (hL : ∀ u ∈ S, ∀ v ∈ S, u - v ∈ L) :
    IsAlgebraic (IntermediateField.adjoin ℂ (χ '' (L : Set A))) T := by
  classical
  obtain ⟨v, hv, hpv⟩ := hp
  let K := IntermediateField.adjoin ℂ (χ '' (L : Set A))
  change IsAlgebraic K T
  let c : A → K := fun u => if hu : u ∈ S then
      ⟨χ (u - v), IntermediateField.subset_adjoin ℂ (χ '' (L : Set A))
        ⟨u - v, hL u hu v hv, rfl⟩⟩ else 0
  
  have hsum (q : A → F) :
      (∑ u ∈ S, q u * algebraMap K F (c u)) * χ v = ∑ u ∈ S, q u * χ u := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u hu => ?_
    have hc : algebraMap K F (c u) = χ (u - v) := by
      unfold c
      rw [dite_eq_left hu] <;> rfl
    rw [mul_assoc, hc, ← hadd, sub_add_cancel]
  refine ⟨∑ u ∈ S, (p u).map (algebraMap ℂ K) * C (c u), ?_, ?_⟩
  · intro h
    have hn : ∃ n, (p v).coeff n ≠ 0 := by
      by_contra! hcoeff
      apply hpv
      ext n
      exact (hcoeff n).trans (coeff_zero n).symm
    obtain ⟨n, hn⟩ := hn
    apply hlin S (fun u => (p u).coeff n) ⟨v, hv, hn⟩
    rw [← hsum (fun u => algebraMap ℂ F ((p u).coeff n))]
    have hcoeff := congrArg (fun P : Polynomial K => algebraMap K F (P.coeff n)) h
    simp only [finsetSum_coeff, coeff_mul_C, coeff_map, coeff_zero, map_zero,
      map_sum, map_mul, ← IsScalarTower.algebraMap_apply ℂ K F] at hcoeff
    rw [hcoeff, zero_mul]
  · have hv' : χ v ≠ 0 := by
      intro heq
      have h := hadd v (-v)
      simp [heq, hzero] at h
    have heval (u : A) : Polynomial.aeval T ((p u).map (algebraMap ℂ K)) =
        Polynomial.aeval T (p u) := Polynomial.aeval_map_algebraMap K T (p u)
    apply mul_right_cancel₀ hv'
    simp only [map_sum, map_mul, heval, aeval_C, zero_mul]
    exact (hsum (fun u => Polynomial.aeval T (p u))).trans hrel

end Q475
end BaysSec_38

section BaysSec_39

namespace Q475

open MvPolynomial

theorem aeval_apply_point {n : ℕ} {W : Type} (f : Fin n → W → ℂ)
    (p : MvPolynomial (Fin n) ℂ) (w : W) :
    aeval f p w = eval (fun i => f i w) p :=
  comp_aeval_apply f (Pi.evalAlgHom ℂ (fun _ : W => ℂ) w) p


 
theorem independent_cons_of_infinite_fibers {m : ℕ} {V W : Type} (π : W → V)
    (g : Fin m → V → ℂ) (u : W → ℂ)
    (hg : AlgebraicIndependent ℂ (fun i => g i ∘ π))
    (hu : ∀ w : W, Set.Infinite (u '' {z | π z = π w})) :
    AlgebraicIndependent ℂ (Fin.cons u (fun i => g i ∘ π) : Fin (m+1) → W → ℂ) := by
  refine algebraicIndependent_iff.mpr ?_
  intro p hp
  have fiber (w : W) :
      Polynomial.map (eval (fun i => g i (π w))) (finSuccEquiv ℂ m p) = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    refine (hu w).mono ?_
    rintro _ ⟨z, hz, rfl⟩
    change π z = π w at hz
    change Polynomial.eval (u z)
      (Polynomial.map (eval (fun i => g i (π w))) (finSuccEquiv ℂ m p)) = 0
    rw [← eval_eq_eval_mv_eval']
    have hpoint := congrFun hp z
    rw [aeval_apply_point] at hpoint
    have heq :
        (fun i => (Fin.cons u (fun k => g k ∘ π) : Fin (m+1) → W → ℂ) i z) =
          (Fin.cons (u z) (fun k => g k (π w)) : Fin (m+1) → ℂ) := by
      funext i
      cases i using Fin.cases with
      | zero => simp
      | succ k => simp [hz]
    rw [heq] at hpoint
    exact hpoint
  apply (finSuccEquiv ℂ m).injective
  rw [map_zero]
  apply Polynomial.ext
  intro k
  rw [Polynomial.coeff_zero]
  apply hg.eq_zero_of_aeval_eq_zero
  funext w
  rw [aeval_apply_point]
  simpa only [Polynomial.coeff_map, Polynomial.coeff_zero, Function.comp_apply,
    Pi.zero_apply] using congrArg (fun q : Polynomial ℂ => q.coeff k) (fiber w)

end Q475
end BaysSec_39

section BaysSec_40

namespace Q475

open MvPolynomial

private noncomputable def bp40_translateVariables (K ι : Type*) [Field K] :
    MvPolynomial ι K ≃ₐ[K] MvPolynomial ι K :=
  AlgEquiv.ofAlgHom (aeval fun i => X i + 1) (aeval fun i => X i - 1)
    (by ext i; simp) (by ext i; simp)

private theorem bp40_translateVariables_X (K ι : Type*) [Field K] (i : ι) :
    bp40_translateVariables K ι (X i) = X i + 1 := by
  simp [bp40_translateVariables]


 
private theorem bp40_translateBasis {K L ι : Type*} [Field K] [Field L] [Algebra K L]
    [IsAlgClosed L] {v : ι → L} (hv : IsTranscendenceBasis K v) (i : ι) :
    ∃ σ : L ≃ₐ[K] L, σ (v i) = v i + 1 := by
  letI := IsAlgClosed.isAlgClosure_of_transcendence_basis v hv
  let e := (hv.1.aevalEquiv.symm.trans (bp40_translateVariables K ι)).trans hv.1.aevalEquiv
  let σ := IsAlgClosure.equivOfEquiv L L e.toRingEquiv
  have hσ (a : Algebra.adjoin K (Set.range v)) :
      σ (algebraMap (Algebra.adjoin K (Set.range v)) L a) =
        algebraMap (Algebra.adjoin K (Set.range v)) L (e a) :=
    IsAlgClosure.equivOfEquiv_algebraMap L L e.toRingEquiv a
  have hK (x : K) : σ (algebraMap K L x) = algebraMap K L x := by
    have h := hσ (algebraMap K (Algebra.adjoin K (Set.range v)) x)
    rw [e.commutes] at h
    exact h
  refine ⟨AlgEquiv.ofRingEquiv (f := σ) hK, ?_⟩
  have h := hσ (hv.1.aevalEquiv (X i))
  have he : e (hv.1.aevalEquiv (X i)) = hv.1.aevalEquiv (X i + 1) := by
    simp only [e, AlgEquiv.trans_apply, AlgEquiv.symm_apply_apply, bp40_translateVariables_X]
  rw [he, hv.1.algebraMap_aevalEquiv, hv.1.algebraMap_aevalEquiv,
    map_add, map_one, aeval_X] at h
  exact h

theorem fixed_mem_algClosure (z : ℂ)
    (hz : ∀ σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ, σ z = z) :
    z ∈ algebraicClosure ℚ ℂ := by
  rw [mem_algebraicClosure_iff]
  by_contra h
  have ht : Transcendental ℚ z := h
  have hi : AlgebraicIndepOn (algebraicClosure ℚ ℂ) id ({z} : Set ℂ) :=
    algebraicIndependent_unique_type_iff.mpr ht.algebraicClosure
  obtain ⟨s, hs, hb⟩ := exists_isTranscendenceBasis_superset hi
  obtain ⟨σ, hσ⟩ := bp40_translateBasis hb ⟨z, hs (Set.mem_singleton z)⟩
  change σ z = z + 1 at hσ
  rw [hz σ] at hσ
  exact one_ne_zero (add_left_cancel (hσ.symm.trans (add_zero z).symm))

end Q475
end BaysSec_40

section BaysSec_41

namespace Q475

 
theorem generator_basis (s : Finset ℂ)
    (hs : ∀ z ∈ s, IsAlgebraic ℚ (Complex.exp z)) :
    ∃ (r : ℕ) (β : Fin r → ℂ),
      LinearIndependent ℚ (Fin.cons (2 * Real.pi * Complex.I : ℂ) β) ∧
      (∀ j, IsAlgebraic ℚ (Complex.exp (β j))) ∧
      ∀ z ∈ s, z ∈ Submodule.span ℚ
        (Set.range (Fin.cons (2 * Real.pi * Complex.I : ℂ) β)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, Fin.elim0, ?_, (fun j => Fin.elim0 j), ?_⟩
    · apply LinearIndependent.finCons
      · exact linearIndependent_empty_type
      · have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
          mul_ne_zero (mul_ne_zero two_ne_zero (by exact_mod_cast Real.pi_ne_zero))
            Complex.I_ne_zero
        simpa using hpi
    · simp
  | @insert z s _ ih =>
    obtain ⟨r, β, hli, ha, hspan⟩ :=
      ih (fun w hw => hs w (Finset.mem_insert_of_mem hw))
    by_cases hz : z ∈ Submodule.span ℚ
        (Set.range (Fin.cons (2 * Real.pi * Complex.I : ℂ) β))
    · refine ⟨r, β, hli, ha, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact hz
      · exact hspan w hw
    · refine ⟨r + 1, Fin.snoc β z, ?_, ?_, ?_⟩
      · rw [Fin.cons_snoc_eq_snoc_cons]
        exact hli.finSnoc hz
      · intro j
        refine Fin.lastCases ?_ (fun i => ?_) j
        · rw [Fin.snoc_last]
          exact hs z (Finset.mem_insert_self _ _)
        · rw [Fin.snoc_castSucc]
          exact ha i
      · rw [Fin.cons_snoc_eq_snoc_cons]
        intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hw
        · exact Submodule.subset_span ⟨Fin.last (r + 1), by rw [Fin.snoc_last]⟩
        · refine Submodule.span_mono ?_ (hspan w hw)
          rintro _ ⟨i, rfl⟩
          exact ⟨i.castSucc, by rw [Fin.snoc_castSucc]⟩

end Q475
end BaysSec_41

section BaysSec_42

namespace Q475

private theorem bp42_integral_coeff_of_den_dvd (q : ℚ) (N : ℕ) (h : q.den ∣ N) :
    ∃ m : ℤ, (N : ℂ) * (q : ℂ) = (m : ℂ) := by
  obtain ⟨t, rfl⟩ := h
  refine ⟨(t : ℤ) * q.num, ?_⟩
  have hden : (q.den : ℂ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  rw [Rat.cast_def, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
  field_simp <;> ring


 
theorem generator_clear {n r : ℕ} (s : Finset (Fin n → ℂ)) (β : Fin r → ℂ)
    (h : ∀ x ∈ s, ∀ i, x i ∈ Submodule.span ℚ
      (Set.range (Fin.cons (2 * Real.pi * Complex.I : ℂ) β))) :
    ∃ N : ℕ, 0 < N ∧ ∀ x ∈ AddSubgroup.closure (↑s : Set (Fin n → ℂ)),
      ∃ M : Fin n → Fin r → ℤ, ∃ k : Fin n → ℤ, ∀ i,
        (N : ℂ) * x i = (∑ j, (M i j : ℂ) * β j) +
          (k i : ℂ) * (2 * Real.pi * Complex.I) := by
  classical
  let b : Fin (r + 1) → ℂ := Fin.cons (2 * Real.pi * Complex.I : ℂ) β
  have hcoeff (x : ↥s) (i : Fin n) :
      ∃ c : Fin (r + 1) → ℚ, ∑ j, c j • b j = x.val i :=
    (Submodule.mem_span_range_iff_exists_fun ℚ).mp (h x.val x.property i)
  choose c hc using hcoeff
  let d : ↥s × Fin n × Fin (r + 1) → ℕ := fun a => (c a.1 a.2.1 a.2.2).den
  let N : ℕ := ∏ a, d a
  have hpos : 0 < N := Finset.prod_pos fun a _ => (c a.1 a.2.1 a.2.2).den_pos
  have hgen (x : ↥s) (i : Fin n) :
      (N : ℂ) * x.val i ∈ Submodule.span ℤ (Set.range b) := by
    rw [← hc x i, Finset.mul_sum]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hd : (c x i j).den ∣ N :=
      Finset.dvd_prod_of_mem d (Finset.mem_univ (x, i, j))
    obtain ⟨m, hm⟩ := bp42_integral_coeff_of_den_dvd (c x i j) N hd
    rw [Rat.smul_def, ← mul_assoc, hm, ← zsmul_eq_mul]
    exact Submodule.smul_mem _ m (Submodule.subset_span (Set.mem_range_self j))
  have hclosure (x : Fin n → ℂ) (hx : x ∈ AddSubgroup.closure (↑s : Set (Fin n → ℂ)))
      (i : Fin n) : (N : ℂ) * x i ∈ Submodule.span ℤ (Set.range b) := by
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact hgen ⟨x, hx⟩ i
    | zero => simp
    | add x y _ _ hx hy =>
      rw [Pi.add_apply, mul_add]
      exact Submodule.add_mem _ hx hy
    | neg x _ hx =>
      rw [Pi.neg_apply, mul_neg]
      exact Submodule.neg_mem _ hx
  refine ⟨N, hpos, ?_⟩
  intro x hx
  have hrepr (i : Fin n) := (Submodule.mem_span_range_iff_exists_fun ℤ).mp
    (hclosure x hx i)
  choose m hm using hrepr
  refine ⟨fun i j => m i j.succ, fun i => m i 0, ?_⟩
  intro i
  rw [← hm i, Fin.sum_univ_succ, add_comm]
  simp only [b, Fin.cons_zero, Fin.cons_succ, zsmul_eq_mul]

end Q475
end BaysSec_42

section BaysSec_43

open Filter

namespace Q475

theorem generator_exp {n r : ℕ} (β : Fin r → ℂ) (N : ℕ)
    (x : Fin n → ℂ) (M : Fin n → Fin r → ℤ) (k : Fin n → ℤ)
    (hx : ∀ i, (N : ℂ) * x i = (∑ j, (M i j : ℂ) * β j) +
      (k i : ℂ) * (2 * Real.pi * Complex.I)) (i : Fin n) :
    Complex.exp ((N : ℂ) * x i) = ∏ j, Complex.exp (β j) ^ M i j := by
  have hp : Complex.exp ((k i : ℂ) * (2 * Real.pi * Complex.I)) = 1 :=
    Complex.exp_eq_one_iff.mpr ⟨k i, by ring⟩
  rw [hx, Complex.exp_add, hp, mul_one, Complex.exp_sum]
  exact Finset.prod_congr rfl fun j _ => Complex.exp_int_mul _ _

theorem generator_exp_div_pow (β : ℂ) (N : ℕ) (hN : 0 < N) :
    Complex.exp (β / (N : ℂ)) ^ N = Complex.exp β := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Complex.exp_nat_mul, mul_div_cancel₀ _ hn]

theorem generator_exp_div_algebraic (β : ℂ) (N : ℕ) (hN : 0 < N)
    (ha : IsAlgebraic ℚ (Complex.exp β)) :
    IsAlgebraic ℚ (Complex.exp (β / (N : ℂ))) := by
  apply IsAlgebraic.of_pow hN
  rwa [generator_exp_div_pow β N hN]

theorem generator_prod_div_pow {r : ℕ} (β : Fin r → ℂ)
    (N : ℕ) (hN : 0 < N) (u : Fin r → ℤ) :
    (∏ j, Complex.exp (β j / (N : ℂ)) ^ u j) ^ N =
      ∏ j, Complex.exp (β j) ^ u j := by
  have hn : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  rw [← Finset.prod_pow]
  apply Finset.prod_congr rfl
  intro j _
  rw [← Complex.exp_int_mul, ← Complex.exp_nat_mul, ← Complex.exp_int_mul,
    mul_left_comm (N : ℂ), mul_div_cancel₀ _ hn]

 
theorem generator_untwist {ι : Type*} {n r : ℕ} (𝓤 : Ultrafilter ι)
    (β : Fin r → ℂ) (N : ℕ) (hN : 0 < N)
    (x : ι → Fin n → ℂ) (M : ι → Fin n → Fin r → ℤ) (k : ι → Fin n → ℤ)
    (hx : ∀ a i, (N : ℂ) * x a i = (∑ j, (M a i j : ℂ) * β j) +
      (k a i : ℂ) * (2 * Real.pi * Complex.I)) :
    ∃ ζ : Fin n → ℂ, (∀ i, ζ i ^ N = 1) ∧
      ∀ᶠ a in (𝓤 : Filter ι), ∀ i, Complex.exp (x a i) =
        ζ i * ∏ j, Complex.exp (β j / (N : ℂ)) ^ M a i j := by
  classical
  let p (a : ι) (i : Fin n) := ∏ j, Complex.exp (β j / (N : ℂ)) ^ M a i j
  have hp (a : ι) (i : Fin n) : p a i ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => zpow_ne_zero _ (Complex.exp_ne_zero _)
  have hpow (a : ι) (i : Fin n) : (Complex.exp (x a i) / p a i) ^ N = 1 := by
    rw [div_pow, ← Complex.exp_nat_mul, generator_exp β N (x a) (M a) (k a) (hx a) i]
    have he : p a i ^ N = ∏ j, Complex.exp (β j) ^ M a i j :=
      generator_prod_div_pow β N hN (M a i)
    rw [← he, div_self (pow_ne_zero _ (hp a i))]
  let roots := Polynomial.nthRootsFinset N (1 : ℂ)
  have hev : ∀ᶠ a in (𝓤 : Filter ι), ∃ ζ : Fin n → ↥roots,
      ∀ i, Complex.exp (x a i) = (ζ i : ℂ) * p a i := by
    filter_upwards with a
    refine ⟨fun i => ⟨Complex.exp (x a i) / p a i,
      (Polynomial.mem_nthRootsFinset hN (1 : ℂ)).mpr (hpow a i)⟩, ?_⟩
    intro i
    exact (div_mul_cancel₀ _ (hp a i)).symm
  obtain ⟨ζ, hζ⟩ := Ultrafilter.eventually_exists_iff.mp hev
  exact ⟨fun i => (ζ i : ℂ), fun i =>
    (Polynomial.mem_nthRootsFinset hN (1 : ℂ)).mp (ζ i).property, hζ⟩

end Q475
end BaysSec_43

section BaysSec_44

namespace Q475


 
theorem generator_exp_independent {r : ℕ} (β : Fin r → ℂ)
    (hβ : LinearIndependent ℚ (Fin.cons (2 * Real.pi * Complex.I : ℂ) β))
    (u : Fin r → ℤ) (d : ℕ) (hd : 0 < d)
    (hu : (∏ j, (Complex.exp (β j)) ^ (u j)) ^ d = 1) :
    ∀ j, u j = 0 := by
  have hexp : Complex.exp ((d : ℂ) * ∑ j, (u j : ℂ) * β j) = 1 := by
    simpa only [Complex.exp_nat_mul, Complex.exp_sum, Complex.exp_int_mul] using hu
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp hexp
  let c : Fin (r + 1) → ℚ :=
    Fin.cons ((-k : ℤ) : ℚ) (fun j : Fin r => (((d : ℤ) * u j : ℤ) : ℚ))
  have hrel : ∑ i, c i • (Fin.cons (2 * Real.pi * Complex.I : ℂ) β :
      Fin (r + 1) → ℂ) i = 0 := by
    rw [Fin.sum_univ_succ]
    simp only [c, Fin.cons_zero, Fin.cons_succ, Rat.smul_def, Rat.cast_intCast]
    simp only [Int.cast_neg, Int.cast_mul, Int.cast_natCast, neg_mul, mul_assoc]
    rw [← Finset.mul_sum, hk]
    ring
  intro j
  have hj := Fintype.linearIndependent_iff.mp hβ c hrel j.succ
  simp only [c, Fin.cons_succ] at hj
  have hprod : (d : ℤ) * u j = 0 := by exact_mod_cast hj
  exact (mul_eq_zero.mp hprod).resolve_left (by exact_mod_cast hd.ne')

end Q475
end BaysSec_44

section BaysSec_45

namespace Q475

 
theorem growth_generators {n : ℕ} (L : Submodule ℤ (Fin n → ℤ)) :
    ∃ (s : ℕ) (g : Fin s → Fin n → ℤ), (∀ k, g k ∈ L) ∧
      ∀ v ∈ L, ∃ a : Fin s → ℤ, v = ∑ k, a k • g k := by
  classical
  let b := Module.finBasis ℤ L
  refine ⟨Module.finrank ℤ L, fun k => L.subtype (b k), fun k => (b k).property, ?_⟩
  intro v hv
  refine ⟨fun k => b.repr ⟨v, hv⟩ k, ?_⟩
  have h := congrArg L.subtype (b.sum_repr (⟨v, hv⟩ : L)).symm
  simp only [map_sum, map_smul] at h
  exact h

end Q475
end BaysSec_45
