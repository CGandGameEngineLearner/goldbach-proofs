import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006
import Conjectures.CenterManuscripts.BaysDagger.B_006

section BaysSec_81

















 

open Polynomial

namespace Matveev.Baker

lemma Q_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (c : R) (k : ℕ) :
    ∀ m, (Q c k m).map φ = Q (φ c) k m
  | 0 => by simp [Q]
  | m + 1 => by
    simp only [Q, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ← derivative_map,
      Q_map φ c k m]

 
structure AlgData (K : Type*) [Field K] (N : ℕ) where
  α : Fin N → K
  αn : K
  β : Fin N → K
  β₀ : K

variable {K : Type*} [Field K] {N : ℕ} (A : AlgData K N) (σ : K →+* ℂ)

namespace AlgData

 
def toData (ℓ : Fin N → ℂ) : Data N := ⟨ℓ, fun r ↦ σ (A.β r), σ A.β₀⟩

 
def γ (j : Idx N) (r : Fin N) : K := j.2.1 r + j.2.2 * A.β r

 
noncomputable def τ (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  (Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K) * (∏ r, A.γ j r ^ m r) *
    ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2))

 
noncomputable def ξ (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) : K :=
  ∑ j ∈ S, (p j : K) * A.τ j m₀ m l

variable {A σ}
variable {ℓ : Fin N → ℂ} {ℓn : ℂ} (hℓ : ∀ r, Complex.exp (ℓ r) = σ (A.α r))
  (hℓn : Complex.exp ℓn = σ A.αn) (hrel : ℓn = σ A.β₀ + ∑ r, σ (A.β r) * ℓ r)
include hℓ hℓn hrel

omit hℓ hℓn in
 
lemma W_eq (j : Idx N) : (A.toData σ ℓ).W j = ∑ r, (j.2.1 r : ℂ) * ℓ r + j.2.2 * ℓn := by
  simp only [Data.W, Data.c, Data.γ, toData, hrel, add_mul, Finset.sum_add_distrib, mul_add,
    Finset.mul_sum]
  have : ∀ r, (j.2.2 : ℂ) * σ (A.β r) * ℓ r = j.2.2 * (σ (A.β r) * ℓ r) := fun r ↦ by ring
  simp only [this]
  ring

 
lemma exp_natCast_mul_W (j : Idx N) (l : ℕ) :
    Complex.exp ((l : ℂ) * (A.toData σ ℓ).W j) =
      σ ((∏ r, A.α r ^ (l * j.2.1 r)) * A.αn ^ (l * j.2.2)) := by
  rw [W_eq hrel, mul_add, Complex.exp_add, Finset.mul_sum, Complex.exp_sum, map_mul,
    map_prod, map_pow]
  congr 1
  · refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [map_pow, ← hℓ r, ← Complex.exp_nat_mul]
    push_cast
    ring_nf
  · rw [← hℓn, ← Complex.exp_nat_mul]
    push_cast
    ring_nf

omit hℓ hℓn hrel in
lemma γ_toData (j : Idx N) (r : Fin N) : (A.toData σ ℓ).γ j r = σ (A.γ j r) := by
  simp [Data.γ, γ, toData]

 
theorem term_natCast (j : Idx N) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).term j m₀ m l = (∏ r, ℓ r ^ m r) * σ (A.τ j m₀ m l) := by
  have hc : (A.toData σ ℓ).c j = σ (j.2.2 * A.β₀) := by simp [Data.c, toData]
  have hQ : (Q ((A.toData σ ℓ).c j) j.1 m₀).eval (l : ℂ) =
      σ ((Q (j.2.2 * A.β₀) j.1 m₀).eval (l : K)) := by
    rw [hc, ← Q_map, ← map_natCast σ l, eval_map_apply]
  have hP : (A.toData σ ℓ).P j m = σ (∏ r, A.γ j r ^ m r) * ∏ r, ℓ r ^ m r := by
    simp only [Data.P, γ_toData, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rfl
  rw [Data.term, hQ, hP, exp_natCast_mul_W hℓ hℓn hrel, τ]
  simp only [map_mul]
  ring

 
theorem f_natCast (S : Finset (Idx N)) (p : Idx N → ℤ) (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l =
      (∏ r, ℓ r ^ m r) * σ (A.ξ S p m₀ m l) := by
  simp only [Data.f, term_natCast hℓ hℓn hrel, ξ, map_sum, map_mul, map_intCast,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ by ring

 
theorem f_natCast_eq_zero_iff (hℓ0 : ∀ r, ℓ r ≠ 0) (S : Finset (Idx N)) (p : Idx N → ℤ)
    (m₀ : ℕ) (m : Fin N → ℕ) (l : ℕ) :
    (A.toData σ ℓ).f S (fun j ↦ (p j : ℂ)) m₀ m l = 0 ↔ A.ξ S p m₀ m l = 0 := by
  rw [f_natCast hℓ hℓn hrel, mul_eq_zero, map_eq_zero]
  exact or_iff_right (Finset.prod_ne_zero_iff.mpr fun r _ ↦ pow_ne_zero _ (hℓ0 r))

end AlgData

end Matveev.Baker
end BaysSec_81

section BaysSec_82













 

open NumberField Height Real

namespace Matveev

variable {K : Type*} [Field K] [NumberField K]

omit [NumberField K] in
 
lemma map_prod_zpow_eq_exp {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (ℓ : Fin n → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = σ (α i)) (t : Fin n → ℤ) :
    σ (∏ i, α i ^ t i) = Complex.exp (∑ i, (t i : ℂ) * ℓ i) := by
  rw [map_prod, Complex.exp_sum]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [map_zpow₀, ← hℓ i, Complex.exp_int_mul]


 
lemma sum_intCast_mul_ne_zero {n : ℕ} {ℓ : Fin n → ℂ} (hind : LinearIndependent ℚ ℓ)
    {t : Fin n → ℤ} (ht : t ≠ 0) : ∑ i, (t i : ℂ) * ℓ i ≠ 0 := by
  intro h0
  have key := Fintype.linearIndependent_iff.mp hind (fun i ↦ (t i : ℚ))
    (by simpa only [Rat.smul_def, Rat.cast_intCast] using h0)
  exact ht (baysFunext fun i ↦ by simpa using key i)


 
theorem half_mul_exp_le_norm_sum {n : ℕ} (σ : K →+* ℂ) (α : Fin n → K) (ℓ : Fin n → ℂ)
    (hℓ : ∀ i, Complex.exp (ℓ i) = σ (α i)) (hind : LinearIndependent ℚ ℓ)
    {t : Fin n → ℤ} (ht : t ≠ 0) {T : ℕ} (hT : ∀ i, (t i).natAbs ≤ T) :
    1 / 2 * exp (-(Module.finrank ℚ K * log 2 + T * ∑ i, logHeight₁ (α i)))
      ≤ ‖∑ i, (t i : ℂ) * ℓ i‖ := by
  have hΩ := sum_intCast_mul_ne_zero hind ht
  have hB : 0 ≤ (Module.finrank ℚ K : ℝ) * log 2 + T * ∑ i, logHeight₁ (α i) := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (log_nonneg one_le_two))
      (mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun i _ ↦ zero_le_logHeight₁ _))
  have hexp_le_one := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hB)
  rcases le_or_gt 1 ‖∑ i, (t i : ℂ) * ℓ i‖ with h1 | h1
  · linarith
  
  have hw : Complex.exp (∑ i, (t i : ℂ) * ℓ i) - 1 ≠ 0 := by
    intro h
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp (sub_eq_zero.mp h)
    rcases eq_or_ne k 0 with rfl | hk0
    · exact hΩ (by simpa using hk)
    · have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast Int.one_le_abs hk0
      have hnorm : ‖(k : ℂ) * (2 * π * Complex.I)‖ = |(k : ℝ)| * (2 * π) := by
        simp [Complex.norm_I, abs_of_pos pi_pos]
      have : 2 * π ≤ ‖∑ i, (t i : ℂ) * ℓ i‖ := by
        rw [hk, hnorm]
        nlinarith [pi_pos]
      linarith [two_le_pi]
  
  have hL := trivial_lower_bound σ Finset.univ α t
  rw [map_prod_zpow_eq_exp σ α ℓ hℓ t] at hL
  have hsum : ∑ i, ((t i).natAbs : ℝ) * logHeight₁ (α i) ≤ T * ∑ i, logHeight₁ (α i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_right (by exact_mod_cast hT i) (zero_le_logHeight₁ _)
  have hlow : exp (-(Module.finrank ℚ K * log 2 + T * ∑ i, logHeight₁ (α i)))
      ≤ ‖Complex.exp (∑ i, (t i : ℂ) * ℓ i) - 1‖ :=
    (le_log_iff_exp_le (norm_pos_iff.mpr hw)).mp (by linarith)
  have hup := Complex.norm_exp_sub_one_le h1.le
  linarith

end Matveev
end BaysSec_82

section BaysSec_83



















 

open Height Real MvPolynomial Finset AdmissibleAbsValues NumberField

namespace Matveev

variable {ι : Type*} [Fintype ι]


 
def length (P : MvPolynomial ι ℤ) : ℕ := ∑ d ∈ P.support, (P.coeff d).natAbs

section Local

variable {K : Type*} [Field K]

lemma abv_intCast_le (v : AbsoluteValue K ℝ) (c : ℤ) : v (c : K) ≤ c.natAbs := by
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg c <;> simpa using v.apply_nat_le_self n

lemma one_le_prod_max_pow (v : AbsoluteValue K ℝ) (x : ι → K) (e : ι → ℕ) :
    1 ≤ ∏ i, max (v (x i)) 1 ^ e i := by
  calc (1 : ℝ) = ∏ _i : ι, (1 : ℝ) := by simp
    _ ≤ _ := Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one)
        (fun i _ ↦ one_le_pow₀ (le_max_right _ _))

 
lemma abv_monomial_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) (x : ι → K)
    {d : ι →₀ ℕ} (hd : d ∈ P.support) :
    v (∏ i, x i ^ d i) ≤ ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rw [v.map_prod]
  refine Finset.prod_le_prod₀ (fun _ _ ↦ v.nonneg _) fun i _ ↦ ?_
  rw [v.map_pow]
  calc v (x i) ^ d i ≤ max (v (x i)) 1 ^ d i :=
        pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
    _ ≤ max (v (x i)) 1 ^ P.degreeOf i :=
        pow_le_pow_right₀ (le_max_right _ _) (monomial_le_degreeOf i hd)

 
lemma abv_aeval_le (v : AbsoluteValue K ℝ) (P : MvPolynomial ι ℤ) (x : ι → K) :
    v (aeval x P) ≤ length P * ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rw [aeval_def, eval₂_eq', length, Nat.cast_sum, Finset.sum_mul]
  grw [AbsoluteValue.sum_le]
  refine Finset.sum_le_sum fun d hd ↦ ?_
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  exact mul_le_mul (abv_intCast_le v _) (abv_monomial_le v P x hd) (v.nonneg _)
    (Nat.cast_nonneg _)

 
lemma abv_aeval_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    (P : MvPolynomial ι ℤ) (x : ι → K) :
    v (aeval x P) ≤ ∏ i, max (v (x i)) 1 ^ P.degreeOf i := by
  rcases eq_or_ne P 0 with rfl | hP
  · rw [map_zero, v.map_zero]
    exact zero_le_one.trans (one_le_prod_max_pow v x _)
  rw [aeval_def, eval₂_eq']
  obtain ⟨d, hd, hle⟩ := hv.finset_image_add_of_nonempty
    (fun d ↦ algebraMap ℤ K (P.coeff d) * ∏ i, x i ^ d i)
    (support_nonempty.mpr hP)
  refine hle.trans ?_
  rw [v.map_mul, algebraMap_int_eq, eq_intCast]
  calc _ ≤ 1 * ∏ i, max (v (x i)) 1 ^ P.degreeOf i :=
        mul_le_mul (IsNonarchimedean.apply_intCast_le_one (by simp) v.map_one v.map_neg hv)
          (abv_monomial_le v P x hd) (v.nonneg _) zero_le_one
    _ = _ := one_mul _

end Local

section NumberField

variable {K : Type*} [Field K] [NumberField K]


lemma hasFiniteMulSupport_max_one (z : K) :
    (fun v : nonarchAbsVal (K := K) ↦ max (v.val z) 1).HasFiniteMulSupport := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [Function.HasFiniteMulSupport]
  fun_prop (disch := assumption)


 
theorem mulHeight₁_aeval_le (P : MvPolynomial ι ℤ) (x : ι → K) :
    mulHeight₁ (aeval x P) ≤
      max (length P : ℝ) 1 ^ Module.finrank ℚ K * ∏ i, mulHeight₁ (x i) ^ P.degreeOf i := by
  set L : ℝ := max (length P : ℝ) 1 with hL_def
  have hL : 1 ≤ L := le_max_right _ _
  set y := aeval x P
  set M : AbsoluteValue K ℝ → ℝ := fun v ↦ ∏ i, max (v (x i)) 1 ^ P.degreeOf i with hM_def
  have hM : ∀ v, 1 ≤ M v := fun v ↦ one_le_prod_max_pow v x _
  
  simp only [Height.mulHeight₁_eq, NumberField.prod_archAbsVal_eq, mul_pow,
    Finset.prod_mul_distrib]
  rw [← mul_assoc]
  refine mul_le_mul ?_ ?_ (finprod_nonneg fun _ ↦ by positivity)
    (mul_nonneg (pow_nonneg (zero_le_one.trans hL) _) (Finset.prod_nonneg fun _ _ ↦ by positivity))
  · 
    have hloc : ∀ w : InfinitePlace K, max (w.val y) 1 ≤ L * M w.val := fun w ↦
      max_le ((abv_aeval_le w.val P x).trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (zero_le_one.trans (hM _))))
        (one_le_mul_of_one_le_of_one_le hL (hM _))
    calc ∏ w : InfinitePlace K, max (w.val y) 1 ^ w.mult
        ≤ ∏ w : InfinitePlace K, (L * M w.val) ^ w.mult :=
          Finset.prod_le_prod₀ (fun _ _ ↦ by positivity)
            fun w _ ↦ pow_le_pow_left₀ (by positivity) (hloc w) _
      _ = L ^ Module.finrank ℚ K *
            ∏ i, (∏ w : InfinitePlace K, max (w.val (x i)) 1 ^ w.mult) ^ P.degreeOf i := by
          simp only [mul_pow, Finset.prod_mul_distrib]
          rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
          congr 1
          simp only [hM_def, ← Finset.prod_pow]
          rw [Finset.prod_comm]
          refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun w _ ↦ ?_
          rw [← pow_mul, ← pow_mul, mul_comm]
  · 
    have hfin : ∀ i, (fun v : nonarchAbsVal (K := K) ↦
        max (v.val (x i)) 1 ^ P.degreeOf i).HasFiniteMulSupport := fun i ↦ by fun_prop
    calc ∏ᶠ v : nonarchAbsVal (K := K), max (v.val y) 1
        ≤ ∏ᶠ v : nonarchAbsVal (K := K), M v.val := by
          refine finprod_le_finprod₀ (hasFiniteMulSupport_max_one y) (fun _ ↦ by positivity) ?_
            fun v ↦ ?_
          · simp only [hM_def]
            fun_prop
          · exact max_le (abv_aeval_le_of_isNonarchimedean (isNonarchimedean _ v.prop) P x)
              (hM _)
      _ = ∏ i, (∏ᶠ v : nonarchAbsVal (K := K), max (v.val (x i)) 1) ^ P.degreeOf i := by
          simp only [hM_def]
          rw [finprod_prod_comm _ _ fun i _ ↦ hfin i]
          exact Finset.prod_congr rfl fun i _ ↦
            (finprod_pow (hasFiniteMulSupport_max_one (x i)) _).symm

 
theorem logHeight₁_aeval_le (P : MvPolynomial ι ℤ) (x : ι → K) :
    logHeight₁ (aeval x P) ≤
      Module.finrank ℚ K * log (length P) + ∑ i, P.degreeOf i * logHeight₁ (x i) := by
  have hlog : log (max (length P : ℝ) 1) = log (length P) := by
    rcases Nat.eq_zero_or_pos (length P) with h | h
    · simp [h]
    · rw [max_eq_left (by exact_mod_cast Nat.succ_le_of_lt h)]
  have h := log_le_log (by positivity) (mulHeight₁_aeval_le P x)
  rw [log_mul (by positivity) (by positivity), log_pow, hlog, log_prod (fun i _ ↦ by positivity)]
    at h
  simpa only [logHeight₁_eq_log_mulHeight₁, log_pow] using h



 
theorem neg_le_log_norm_aeval (σ : K →+* ℂ) (P : MvPolynomial ι ℤ) (x : ι → K) :
    -(Module.finrank ℚ K * log (length P) + ∑ i, P.degreeOf i * logHeight₁ (x i))
      ≤ log ‖σ (aeval x P)‖ := by
  have h₁ := logHeight₁_aeval_le P x
  have h₂ := neg_logHeight₁_le_log_norm σ (aeval x P)
  linarith

end NumberField

end Matveev
end BaysSec_83

section BaysSec_84



















 

open Metric

namespace Matveev.Baker.Data

variable {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ)

 
def Vanishes (R T : ℕ) : Prop :=
  ∀ r : ℕ, 1 ≤ r → r ≤ R → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T → D.f S p m₀ m r = 0

variable {D S p}

theorem Vanishes.mono {R T R' T' : ℕ} (h : D.Vanishes S p R T) (hR : R' ≤ R) (hT : T' ≤ T) :
    D.Vanishes S p R' T' :=
  fun r h1 h2 m₀ m hm ↦ h r h1 (h2.trans hR) m₀ m (hm.trans hT)




 
theorem norm_f_le_of_vanishes {R₀ T s : ℕ} (hvan : D.Vanishes S p R₀ T) {m₀ : ℕ}
    {m : Fin N → ℕ} (hm : s + (m₀ + ∑ i, m i) ≤ T) {ρ R M : ℝ} (hρ0 : 0 < ρ)
    (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hρR : 3 * ρ < R) (hM : 1 ≤ M)
    (hbound : ∀ z ∈ closedBall (0 : ℂ) R, ‖D.f S p m₀ m z‖ ≤ M) {w : ℂ} (hw : ‖w‖ ≤ ρ) :
    ‖D.f S p m₀ m w‖ ≤ M * (2 * ρ / (R - ρ)) ^ (R₀ * s) := by
  classical
  let Z : Finset ℂ := (Finset.Icc 1 R₀).image (fun r : ℕ ↦ (r : ℂ))
  have hsum : ∑ _z ∈ Z, s = R₀ * s := by
    rw [Finset.sum_const, Finset.card_image_of_injective _ Nat.cast_injective, Nat.card_Icc,
      smul_eq_mul, Nat.add_sub_cancel]
  rw [← hsum]
  have hdiff := D.differentiable_f S p m₀ m
  refine norm_le_of_zeros' hρ0 hρR hM (fun z _ ↦ hdiff.analyticAt z) hbound
    (by simpa using hw) Z ?_ (fun _ ↦ s) ?_
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hr
    rw [mem_closedBall, dist_zero_right, Complex.norm_natCast]
    exact (Nat.cast_le.mpr hr.2).trans hR₀ρ
  · intro z hz
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hz
    rw [Finset.mem_Icc] at hr
    refine natCast_le_analyticOrderAt_of_iteratedDeriv' hdiff fun k hk ↦ ?_
    exact D.iteratedDeriv_f_eq_zero S p (hvan r hr.1 hr.2) k m₀ m (by omega)






 
theorem vanishes_step {R₀ R₁ T T' s : ℕ} (hvan : D.Vanishes S p R₀ T) (hs : s + T' ≤ T)
    {ρ R M : ℝ} (hρ0 : 0 < ρ) (hR₀ρ : (R₀ : ℝ) ≤ ρ) (hR₁ρ : (R₁ : ℝ) ≤ ρ) (hρR : 3 * ρ < R)
    (hM : 1 ≤ M)
    (hbound : ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T' →
      ∀ z ∈ closedBall (0 : ℂ) R, ‖D.f S p m₀ m z‖ ≤ M)
    (hlower : ∀ l : ℕ, R₀ < l → l ≤ R₁ → ∀ m₀ (m : Fin N → ℕ), m₀ + ∑ i, m i ≤ T' →
      D.f S p m₀ m l ≠ 0 → M * (2 * ρ / (R - ρ)) ^ (R₀ * s) < ‖D.f S p m₀ m l‖) :
    D.Vanishes S p R₁ T' := by
  intro l hl1 hlR₁ m₀ m hm
  rcases le_or_gt l R₀ with hlR₀ | hlR₀
  · exact hvan l hl1 hlR₀ m₀ m (by omega)
  by_contra hne
  have hup := norm_f_le_of_vanishes hvan (s := s) (by omega) hρ0 hR₀ρ hρR hM
    (hbound m₀ m hm) (w := l)
    (by rw [Complex.norm_natCast]; exact (Nat.cast_le.mpr hlR₁).trans hR₁ρ)
  exact absurd (hlower l hlR₀ hlR₁ m₀ m hm hne) (not_lt.mpr hup)



 
theorem vanishes_of_steps (R T : ℕ → ℕ) {J₀ : ℕ} (h0 : D.Vanishes S p (R 0) (T 0))
    (hstep : ∀ K < J₀, D.Vanishes S p (R K) (T K) → D.Vanishes S p (R (K + 1)) (T (K + 1))) :
    ∀ J ≤ J₀, D.Vanishes S p (R J) (T J) := by
  intro J
  induction J with
  | zero => exact fun _ ↦ h0
  | succ K ih => exact fun hK ↦ hstep K (by omega) (ih (by omega))

end Matveev.Baker.Data
end BaysSec_84

section BaysSec_85

namespace Q475

variable {A F J : Type*} [AddCommGroup A] [Field F] [Algebra ℂ F]

 
theorem minimal_character_relation (χ : A → F) (h0 : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v)
    (L : Submodule ℤ A) (T : F)
    (hT : IsAlgebraic (IntermediateField.adjoin ℂ (χ '' (L : Set A))) T) :
    ∃ (S : Finset A) (p : A → Polynomial ℂ),
      S.Nonempty ∧ (∀ v ∈ S, v ∈ L ∧ p v ≠ 0) ∧
      (∑ v ∈ S, Polynomial.aeval T (p v) * χ v) = 0 ∧
      ∀ R : Finset A, R ⊂ S → R.Nonempty →
        (∑ v ∈ R, Polynomial.aeval T (p v) * χ v) ≠ 0 := by
  classical
  obtain ⟨S, p, hS, hp, he⟩ :=
    exists_character_polynomial_relation χ h0 hadd L T hT
  let P : ℕ → Prop := fun n => ∃ R : Finset A, R.card = n ∧ R ⊆ S ∧
    R.Nonempty ∧ (∑ v ∈ R, Polynomial.aeval T (p v) * χ v) = 0
  have ex : ∃ n, P n := ⟨S.card, S, rfl, Finset.Subset.refl _, hS, he⟩
  obtain ⟨R, hcard, hsub, hne, hsum⟩ := Nat.find_spec ex
  refine ⟨R, p, hne, fun v hv => hp v (hsub hv), hsum, ?_⟩
  intro B hB hneB hsumB
  have hlt : B.card < Nat.find ex := hcard ▸ Finset.card_lt_card hB
  exact Nat.find_min ex hlt ⟨B, rfl, fun v hv => hsub (hB.1 hv), hneB, hsumB⟩


 
theorem nonzero_difference_lattice (χ : A → F) (h0 : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v)
    (T : F) (hT : ¬ IsAlgebraic ℂ T)
    (S : Finset A) (p : A → Polynomial ℂ)
    (hS : S.Nonempty) (hp : ∀ v ∈ S, p v ≠ 0)
    (he : (∑ v ∈ S, Polynomial.aeval T (p v) * χ v) = 0)
    (L : Submodule ℤ A) (hd : ∀ v ∈ S, ∀ w ∈ S, v - w ∈ L) : L ≠ ⊥ := by
  classical
  intro hbot
  obtain ⟨v, hv⟩ := hS
  have hsingle : S = {v} := by
    ext w
    rw [Finset.mem_singleton]
    refine ⟨fun hw => sub_eq_zero.mp ?_, fun hw => hw.symm ▸ hv⟩
    have hmem := hd w hw v hv
    rwa [hbot, Submodule.mem_bot] at hmem
  rw [hsingle, Finset.sum_singleton] at he
  have hχ : χ v ≠ 0 := by
    intro h
    have hprod := hadd v (-v)
    rw [add_neg_cancel, h0, h, zero_mul] at hprod
    exact one_ne_zero hprod
  exact hT ⟨p v, hp v hv, (mul_eq_zero.mp he).resolve_right hχ⟩


 
theorem descent_false (χ : A → F) (m : A → J → F) (h0 : χ 0 = 1)
    (hadd : ∀ u v, χ (u + v) = χ u * χ v)
    (hlin : ∀ (S : Finset A) (p : A → ℂ), (∃ u ∈ S, p u ≠ 0) →
      ∑ u ∈ S, algebraMap ℂ F (p u) * χ u ≠ 0)
    (hvar : ∃ u : A, u ≠ 0)
    (hfaith : ∀ u : A, (∀ j, IsAlgebraic ℂ (m u j)) → u = 0)
    (hslow : ∀ L : Submodule ℤ A, L ≠ ⊥ →
      ∃ L' : Submodule ℤ A, L' ≤ L ∧ Module.finrank ℤ L' < Module.finrank ℤ L ∧
        ∀ u ∈ L, ∀ j : J, ¬ IsAlgebraic ℂ (m u j) →
        ∀ (S : Finset A) (p : A → Polynomial ℂ), S.Nonempty →
          (∀ v ∈ S, v ∈ L ∧ p v ≠ 0) →
          (∑ v ∈ S, Polynomial.aeval (m u j) (p v) * χ v) = 0 →
          (∀ R : Finset A, R ⊂ S → R.Nonempty →
            (∑ v ∈ R, Polynomial.aeval (m u j) (p v) * χ v) ≠ 0) →
          ∀ v ∈ S, ∀ w ∈ S, v - w ∈ L')
    (halg : ∀ u j, IsAlgebraic (IntermediateField.adjoin ℂ (Set.range χ)) (m u j)) :
    False := by
  classical
  let P : ℕ → Prop := fun d => ∃ L : Submodule ℤ A, Module.finrank ℤ L = d ∧
    L ≠ ⊥ ∧ ∀ u ∈ L, ∀ j, ¬ IsAlgebraic ℂ (m u j) →
      IsAlgebraic (IntermediateField.adjoin ℂ (χ '' (L : Set A))) (m u j)
  have ex : ∃ d, P d := by
    refine ⟨_, ⊤, rfl, ?_, ?_⟩
    · obtain ⟨u, hu⟩ := hvar
      intro he
      have hm : u ∈ (⊤ : Submodule ℤ A) := Submodule.mem_top
      rw [he, Submodule.mem_bot] at hm
      exact hu hm
    · intro u _ j _
      have htop : χ '' ((⊤ : Submodule ℤ A) : Set A) = Set.range χ := by
        change χ '' Set.univ = Set.range χ
        exact Set.image_univ
      exact Eq.mpr (congrArg (fun s : Set F =>
        IsAlgebraic (IntermediateField.adjoin ℂ s) (m u j)) htop) (halg u j)
  obtain ⟨L, hrank, hne, hL⟩ := Nat.find_spec ex
  obtain ⟨L', hsub, hlt, hstep⟩ := hslow L hne
  apply Nat.find_min ex (hlt.trans_eq hrank)
  refine ⟨L', rfl, ?_, ?_⟩
  · obtain ⟨u, hu, hnu⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
    have hv : ¬ ∀ j, IsAlgebraic ℂ (m u j) := fun h => hnu (hfaith u h)
    obtain ⟨j, hj⟩ := not_forall.mp hv
    obtain ⟨S, p, hS, hp, he, hmin⟩ :=
      minimal_character_relation χ h0 hadd L (m u j) (hL u hu j hj)
    exact nonzero_difference_lattice χ h0 hadd (m u j) hj S p hS
      (fun v h => (hp v h).2) he L' (hstep u hu j hj S p hS hp he hmin)
  · intro u hu j hj
    obtain ⟨S, p, hS, hp, he, hmin⟩ :=
      minimal_character_relation χ h0 hadd L (m u j) (hL u (hsub hu) j hj)
    obtain ⟨v, hv⟩ := hS
    exact isAlgebraic_of_support_differences χ h0 hadd hlin (m u j) S p
      ⟨v, hv, (hp v hv).2⟩ he L' (hstep u (hsub hu) j hj S p ⟨v, hv⟩ hp he hmin)

end Q475
end BaysSec_85

section BaysSec_86

namespace Q475

 
theorem generator_representation {n : ℕ} (Λ : AddSubgroup (Fin n → ℂ))
    (hfg : Λ.FG) (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) :
    ∃ (r : ℕ) (β : Fin r → ℂ),
      LinearIndependent ℚ (Fin.cons (2 * Real.pi * Complex.I : ℂ) β) ∧
      (∀ j, IsAlgebraic ℚ (Complex.exp (β j))) ∧
      ∃ N : ℕ, 0 < N ∧ ∀ x ∈ Λ,
        ∃ M : Fin n → Fin r → ℤ, ∃ k : Fin n → ℤ, ∀ i,
          (N : ℂ) * x i = (∑ j, (M i j : ℂ) * β j) +
            (k i : ℂ) * (2 * Real.pi * Complex.I) := by
  classical
  obtain ⟨S, hS, hfin⟩ := (AddSubgroup.fg_iff Λ).mp hfg
  let s := hfin.toFinset
  have hs : AddSubgroup.closure (↑s : Set (Fin n → ℂ)) = Λ := by
    simpa [s] using hS
  let u := s.biUnion fun x => Finset.univ.image x
  have hu : ∀ z ∈ u, IsAlgebraic ℚ (Complex.exp z) := by
    intro z hz
    obtain ⟨x, hx, hz⟩ := Finset.mem_biUnion.mp hz
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
    apply halg x _ i
    rw [← hs]
    exact AddSubgroup.subset_closure hx
  obtain ⟨r, β, hli, ha, hspan⟩ := generator_basis u hu
  refine ⟨r, β, hli, ha, ?_⟩
  rw [← hs]
  apply generator_clear s β
  intro x hx i
  exact hspan (x i) (Finset.mem_biUnion.mpr
    ⟨x, hx, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)

theorem generator_exp_div_independent {r : ℕ} (β : Fin r → ℂ)
    (hβ : LinearIndependent ℚ (Fin.cons (2 * Real.pi * Complex.I : ℂ) β))
    (N : ℕ) (hN : 0 < N) (u : Fin r → ℤ) (d : ℕ) (hd : 0 < d)
    (hu : (∏ j, Complex.exp (β j / (N : ℂ)) ^ u j) ^ d = 1) :
    ∀ j, u j = 0 := by
  apply generator_exp_independent β hβ u d hd
  have hprod := generator_prod_div_pow β N hN u
  rw [← hprod, ← pow_mul, mul_comm N d, pow_mul, hu, one_pow]

end Q475
end BaysSec_86

section BaysSec_87

open Filter

namespace Q475

variable {ι : Type} {n r : ℕ}



 
theorem logGrowthSubmodule_finrank_lt {s : ℕ} (F : Filter ι) [F.NeBot]
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (L : Submodule ℤ (Fin n → ℤ)) (g : Fin s → Fin n → ℤ)
    (hg : ∀ k, g k ∈ L)
    (hH : Tendsto (fun i => ‖fun k => m i (g k)‖) F atTop) :
    Module.finrank ℤ (logGrowthSubmodule F m L (fun i => ‖fun k => m i (g k)‖)) <
      Module.finrank ℤ L := by
  let H := fun i => ‖fun k => m i (g k)‖
  let K := logGrowthSubmodule F m L H
  have hKL : K ≤ L := fun _ hv => hv.1
  refine lt_of_le_of_ne (Submodule.finrank_mono hKL) ?_
  intro heq
  have hsmall : ∀ᶠ i in F, ∀ k, ‖m i (g k)‖ ≤ H i / 2 := by
    apply eventually_all.mpr
    intro k
    obtain ⟨a, ha, hmem⟩ := exists_smul_mem_of_finrank_eq hKL heq (hg k)
    obtain ⟨C, hC⟩ := hmem.2
    filter_upwards [hC, log_bound_eventually_half hH C] with i hi hhalf
    rw [map_smul] at hi
    exact (int_vector_norm_le_smul ha _).trans (hi.trans hhalf)
  obtain ⟨i, hi, hpos⟩ := (hsmall.and (hH.eventually (eventually_gt_atTop 0))).exists
  change 0 < H i at hpos
  have hle : H i ≤ H i / 2 :=
    (pi_norm_le_iff_of_nonneg (half_pos hpos).le).2 (hi)
  exact (half_lt_self hpos).not_ge hle


 
theorem slow_growth (U : Ultrafilter ι)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (L : Submodule ℤ (Fin n → ℤ)) (hL : L ≠ ⊥)
    (hdiv : ∀ v ∈ L, v ≠ 0 → Tendsto (fun i => ‖m i v‖) (U : Filter ι) atTop) :
    ∃ (s : ℕ) (g : Fin s → Fin n → ℤ) (K : Submodule ℤ (Fin n → ℤ)),
      (∀ k, g k ∈ L) ∧
      (∀ v ∈ L, ∃ a : Fin s → ℤ, v = ∑ k, a k • g k) ∧
      K ≤ L ∧ Module.finrank ℤ K < Module.finrank ℤ L ∧
      Tendsto (fun i => ‖fun k => m i (g k)‖) (U : Filter ι) atTop ∧
      (∀ v ∈ L, ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ‖m i v‖ ≤ C * ‖fun k => m i (g k)‖) ∧
      ∀ v ∈ L, (∃ C : ℝ, ∀ᶠ i in (U : Filter ι),
        ‖m i v‖ ≤ C * Real.log (2 + ‖fun k => m i (g k)‖)) → v ∈ K := by
  obtain ⟨s, g, hg, hspan⟩ := growth_generators L
  have hne : ∃ k, g k ≠ 0 := by
    by_contra! hz
    obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hL
    obtain ⟨a, ha⟩ := hspan v hv
    exact hv0 (by simpa [hz] using ha)
  obtain ⟨k, hk⟩ := hne
  have hH : Tendsto (fun i => ‖fun j => m i (g j)‖) (U : Filter ι) atTop :=
    tendsto_atTop_mono (fun i => norm_le_pi_norm (fun j => m i (g j)) k) (hdiv _ (hg k) hk)
  refine ⟨s, g, logGrowthSubmodule (U : Filter ι) m L (fun i => ‖fun j => m i (g j)‖),
    hg, hspan, fun _ hv => hv.1, logGrowthSubmodule_finrank_lt _ m L g hg hH,
    hH, ?_, fun _ hv h => ⟨hv, h⟩⟩
  intro v hv
  obtain ⟨a, ha⟩ := hspan v hv
  rw [ha]
  exact ⟨∑ j, ‖a j‖, Finset.sum_nonneg fun _ _ => norm_nonneg _, generator_norm_bound m g a⟩

end Q475
end BaysSec_87

section BaysSec_88

namespace Q475

private theorem bp88_norm_of_finite_height_balls {r : ℕ} (h : (Fin r → ℤ) → ℝ)
    (hadd : ∀ x y, h (x + y) ≤ h x + h y)
    (hsmul : ∀ (k : ℤ) x, h (k • x) = ‖k‖ * h x)
    (hfinite : ∀ R : ℝ, {x | h x ≤ R}.Finite) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, ‖z‖ ≤ C * (h z + 2) := by
  obtain ⟨H, hH⟩ := (Set.finite_range (fun i : Fin r => h (Pi.single i 1))).bddAbove
  have upper := lattice_height_bound h hadd hsmul (le_max_right H 0)
    (fun i => (hH (Set.mem_range_self i)).trans (le_max_left H 0))
  obtain ⟨B, hB⟩ := ((hfinite (1 + (r : ℝ) * max H 0)).image (fun q => ‖q‖)).bddAbove
  have hC : 0 ≤ max B 0 + 1 := by positivity
  refine ⟨max B 0 + 1, hC, fun z => ?_⟩
  have hneg (x) : h (-x) = h x := by simpa using hsmul (-1) x
  have hz : 0 ≤ h z := by
    have hzero : h 0 = 0 := by simpa using hsmul 0 0
    have hh := hadd z (-z)
    rw [add_neg_cancel, hzero, hneg] at hh
    linarith
  let m : ℤ := ⌊h z⌋ + 1
  have hlow : h z < (m : ℝ) := by simp [m]
  have hhigh : (m : ℝ) ≤ h z + 2 := by
    simp only [m, Int.cast_add, Int.cast_one]
    linarith [Int.floor_le (h z)]
  have hm : 0 < (m : ℝ) := hz.trans_lt hlow
  have hm' : 0 < m := by exact_mod_cast hm
  have hmn : ‖m‖ = (m : ℝ) := by rw [Int.norm_eq_abs, abs_of_pos hm]
  let q := fun i => z i / m
  let t := fun i => z i % m
  have he : t + m • q = z := by
    ext i
    exact Int.emod_add_mul_ediv (z i) m
  have ht : ‖t‖ ≤ (m : ℝ) := by
    refine (pi_norm_le_iff_of_nonneg hm.le).2 fun i => ?_
    have ht0 : 0 ≤ (t i : ℝ) := by exact_mod_cast Int.emod_nonneg (z i) hm'.ne'
    rw [Int.norm_eq_abs, abs_of_nonneg ht0]
    exact_mod_cast (Int.emod_lt_of_pos (z i) hm').le
  have hq : h q ≤ 1 + (r : ℝ) * max H 0 := by
    apply le_of_mul_le_mul_left _ hm
    have hsum := hadd z (-t)
    rw [show z + -t = m • q by rw [← he]; abel, hsmul, hmn, hneg] at hsum
    calc
      _ ≤ h z + h t := hsum
      _ ≤ (m : ℝ) + (r : ℝ) * max H 0 * m := add_le_add hlow.le ((upper t).trans (mul_le_mul_of_nonneg_left ht (by positivity)))
      _ = _ := by ring
  have hbq : ‖q‖ ≤ max B 0 := le_trans (hB ⟨q, hq, rfl⟩) (le_max_left B 0)
  calc
    ‖z‖ = ‖t + m • q‖ := congrArg norm he.symm
    _ ≤ ‖t‖ + ‖m • q‖ := norm_add_le _ _
    _ ≤ (m : ℝ) + (m : ℝ) * max B 0 := by
      refine add_le_add ht ((norm_zsmul_le m q).trans ?_)
      rw [hmn]
      exact mul_le_mul_of_nonneg_left hbq hm.le
    _ = (max B 0 + 1) * m := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hhigh hC


 
theorem exponent_norm_height {K : Type} [Field K] [NumberField K] {r : ℕ}
    (α : Fin r → K) (ha : ∀ i, α i ≠ 0)
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : Fin r → ℤ,
      ‖z‖ ≤ C * (Height.logHeight₁ (∏ t, α t ^ z t) + 2) := by
  let χ : (Fin r → ℤ) →+ Additive Kˣ :=
    { toFun := fun z => Additive.ofMul (∏ i, (Units.mk0 (α i) (ha i)) ^ z i)
      map_zero' := by simp
      map_add' := by
        intro v w
        simp only [Pi.add_apply, zpow_add, Finset.prod_mul_distrib]
        rfl }
  let f (z : Fin r → ℤ) : K := (χ z).toMul
  have hf (z) : f z = ∏ i, α i ^ z i := by
    simp [f, χ, Units.val_zpow_eq_zpow_val]
  have hinj : Function.Injective f := by
    intro x y e
    have e' : χ x = χ y := congrArg Additive.ofMul (Units.ext e)
    have hx : f (x - y) = 1 := by simp [f, map_sub, e']
    rw [hf] at hx
    exact sub_eq_zero.mp (baysFunext (hi _ hx))
  simp_rw [← hf]
  apply bp88_norm_of_finite_height_balls (fun z => Height.logHeight₁ (f z))
  · intro x y
    unfold f
    rw [map_add]
    exact Height.logHeight₁_mul_le _ _
  · intro k x
    unfold f
    rw [map_zsmul]
    change Height.logHeight₁ (((χ x).toMul ^ k : Kˣ) : K) = _
    simp only [Units.val_zpow_eq_zpow_val, Height.logHeight₁_zpow, Int.norm_eq_abs]
    simp
  · intro R
    exact (NumberField.finite_setOfPred_logHeight₁_le K R).preimage hinj.injOn

end Q475
end BaysSec_88

section BaysSec_89

namespace Q475

variable {n r : ℕ}

theorem AlgebraicSupport.on_finset (H : AlgebraicSupport)
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0) (ha : ∀ t, IsAlgebraic ℚ (α t))
    (hi : ∀ z : Fin r → ℤ, (∏ t, α t ^ z t) = 1 → ∀ t, z t = 0)
    (ζ : (Fin n → ℤ) → ℂ) (S : Finset (Fin n → ℤ))
    (p : (Fin n → ℤ) → Polynomial ℂ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℤ) (m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ)),
      (∑ v ∈ S, (p v).eval (d : ℂ) * (ζ v * ∏ t, α t ^ (m v t))) = 0 →
      (∀ R : Finset (Fin n → ℤ), R ⊂ S → R.Nonempty →
        (∑ v ∈ R, (p v).eval (d : ℂ) * (ζ v * ∏ t, α t ^ (m v t))) ≠ 0) →
      ∀ v ∈ S, ∀ w ∈ S, ‖m (v - w)‖ ≤ C * Real.log (2 + ‖d‖) := by
  classical
  let q := fun a : ↥S => p a.val * Polynomial.C (ζ a.val)
  obtain ⟨C,hC,hbound⟩ := H α hα ha hi (↥S) q
  refine ⟨C, hC, ?_⟩
  intro d m he hmin v hv w hw
  rw [map_sub]
  refine hbound d (fun a => m a.val) ?_ ?_ ⟨v,hv⟩ ⟨w,hw⟩
  · rw [← Finset.sum_attach S (fun a => (p a).eval (d : ℂ) * (ζ a * ∏ t, α t ^ (m a t)))] at he
    simpa only [q, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc, Finset.univ_eq_attach] using he
  · intro R hR hproper
    have hs : R.image Subtype.val ⊂ S := by
      refine ⟨fun a h => ?_, fun h => hproper ?_⟩
      · obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp h
        exact b.property
      · apply Finset.eq_univ_of_forall
        intro b
        obtain ⟨a,ha',hab⟩ := Finset.mem_image.mp (h b.property)
        exact (Subtype.ext hab : a = b) ▸ ha'
    have h := hmin _ hs (hR.image _)
    rw [Finset.sum_image Subtype.val_injective.injOn] at h
    simpa only [q, Polynomial.eval_mul, Polynomial.eval_C, mul_assoc] using h


 
theorem row_log_scale {s : ℕ} (L : Submodule ℤ (Fin n → ℤ))
    (g : Fin s → Fin n → ℤ) (hg : L = Submodule.span ℤ (Set.range g))
    (u : Fin n → ℤ) (hu : u ∈ L) (j : Fin r) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ),
      Real.log (2 + ‖m u j‖) ≤ A * Real.log (2 + ‖fun k => m (g k)‖) := by
  obtain ⟨f,K,hf,hK,hbound⟩ := laurent_rows (r := r) L g hg
  obtain ⟨A,hA,hs⟩ := lattice_log_bound (K u + 1) (by linarith [hK u]) 1
  refine ⟨A, hA, fun m => ?_⟩
  let b := fun k => m (g k)
  have h : ‖m u j‖ ≤ K u * ‖b‖ := by
    refine (norm_le_pi_norm (m u) j).trans ?_
    rw [← hf u hu m]
    exact hbound u b
  have hle : 2 + ‖m u j‖ ≤ (K u + 1) * (2 + ‖b‖)^1 := by
    rw [pow_one]
    linarith [hK u, norm_nonneg b]
  have hb := hs _ _ (norm_nonneg b) hle
  rwa [max_eq_right (by linarith [norm_nonneg (m u j)] : 1 ≤ 2 + ‖m u j‖)] at hb

end Q475
end BaysSec_89

section BaysSec_90

namespace Q475


 
theorem laurent_constant_values (H : LaurentConstant) {n r : ℕ}
    (α : Fin r → ℂ) (hα : ∀ t, α t ≠ 0)
    (ζ : (Fin n → ℤ) → ℂ) (p : (Fin n → ℤ) → ℂ)
    (S : Finset (Fin n → ℤ)) (hS : S.Nonempty)
    (v w : Fin n → ℤ) (hv : v ∈ S) (hw : w ∈ S) :
    ∃ B : Finset ℂ, ∀ m : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ),
      (∑ a ∈ S, p a * (ζ a * ∏ t, α t ^ (m a t))) = 0 →
      (∀ R : Finset (Fin n → ℤ), R ⊂ S → R.Nonempty →
        (∑ a ∈ R, p a * (ζ a * ∏ t, α t ^ (m a t))) ≠ 0) →
      ζ (v - w) * ∏ t, α t ^ (m (v - w) t) ∈ B := by
  classical
  obtain ⟨f, _, hf, _, _⟩ := laurent_rows (r := r) ⊤ (Pi.basisFun ℤ (Fin n))
    (Pi.basisFun ℤ (Fin n)).span_eq.symm
  let χ (a : Fin n → ℤ) (x : Fin n → Fin r → ℤ) := laurentCharacter α (f a x)
  have hzero : ∀ a, χ a 0 = 1 := by
    intro a
    simp only [χ, map_zero, laurentCharacter_zero]
  have hadd : ∀ a x y, χ a (x + y) = χ a x * χ a y := by
    intro a x y
    simp only [χ, map_add, laurentCharacter_add α hα]
  obtain ⟨B, hB⟩ := H S hS (fun a => p a * ζ a) χ hzero hadd
  refine ⟨B.image (fun b => ζ (v - w) * (χ v b / χ w b)), ?_⟩
  intro m hsum hmin
  let x := fun k => m (Pi.basisFun ℤ (Fin n) k)
  have hx (a : Fin n → ℤ) : χ a x = laurentCharacter α (m a) :=
    congrArg (laurentCharacter α) (hf a Submodule.mem_top m)
  obtain ⟨b, hb, heq⟩ := hB x
    (by simpa only [hx, laurentCharacter, mul_assoc] using hsum)
    (by
      intro R hR hne
      simpa only [hx, laurentCharacter, mul_assoc] using hmin R hR hne)
  refine Finset.mem_image.mpr ⟨b, hb, ?_⟩
  change ζ (v - w) * (χ v b / χ w b) = ζ (v - w) * laurentCharacter α (m (v - w))
  rw [map_sub, laurentCharacter_sub α hα, ← hx v, ← hx w]
  have hratio : χ v x / χ v b = χ w x / χ w b := by
    simpa only [χ, map_sub, laurentCharacter_sub α hα] using heq v hv w hw
  have hn (a : Fin n → ℤ) (y : Fin n → Fin r → ℤ) : χ a y ≠ 0 :=
    laurentCharacter_ne_zero α hα (f a y)
  have hcross := (div_eq_div_iff (hn v b) (hn w b)).mp hratio
  exact congrArg (ζ (v - w) * ·) ((div_eq_div_iff (hn w b) (hn w x)).mpr
    ((mul_comm (χ v b) (χ w x)).trans hcross.symm))

end Q475
end BaysSec_90

section BaysSec_91

namespace Q475

open scoped BigOperators


 
theorem conjugate_relation_eq_zero {r : ℕ} (β : Fin r → ℂ)
    (hβ : LinearIndependent (algebraicClosure ℚ ℂ) β)
    (a : Fin r → ℂ)
    (ha : ∀ σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ,
      ∑ j, a j * σ (β j) = 0) :
    ∀ j, a j = 0 := by
  classical
  suffices elim : ∀ s : Finset (Fin r), ∀ c : Fin r → ℂ,
      (∀ j, j ∉ s → c j = 0) →
      (∀ σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ,
        ∑ j, c j * σ (β j) = 0) → ∀ j, c j = 0 from
    elim Finset.univ a (by simp) ha
  intro s
  induction s using Finset.induction_on with
  | empty =>
    intro c hc _ j
    exact hc j (by simp)
  | @insert i s _ ih =>
    intro c hc hrel
    by_cases hi : c i = 0
    · refine ih c ?_ hrel
      intro j hj
      by_cases hji : j = i
      · exact hji.symm ▸ hi
      exact hc j (by simp [hji, hj])
    let b : Fin r → ℂ := fun j => (c i)⁻¹ * c j
    have hbi : b i = 1 := inv_mul_cancel₀ hi
    have hb (σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ) :
        ∑ j, b j * σ (β j) = 0 := by
      simp only [b, mul_assoc, ← Finset.mul_sum, hrel, mul_zero]
    have hfixed (τ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ) (j : Fin r) :
        τ (b j) = b j := by
      apply sub_eq_zero.mp
      refine ih (fun l => τ (b l) - b l) ?_ ?_ j
      · intro l hl
        by_cases hli : l = i
        · simp [hli, hbi]
        have hcl := hc l (by simp [hli, hl])
        simp [b, hcl]
      · intro σ
        simp only [sub_mul, Finset.sum_sub_distrib, hb, sub_zero]
        have h := congrArg τ (hb (σ.trans τ.symm))
        simpa only [map_sum, map_mul, map_zero, AlgEquiv.trans_apply,
          AlgEquiv.apply_symm_apply] using h
    let d : Fin r → algebraicClosure ℚ ℂ :=
      fun j => ⟨b j, fixed_mem_algClosure (b j) (fun τ => hfixed τ j)⟩
    have hd : ∑ j, d j • β j = 0 := by
      change ∑ j, b j * β j = 0
      exact hb 1
    have hdi : d i = 0 := Fintype.linearIndependent_iff.mp hβ d hd i
    have hzero : b i = 0 := congrArg (fun z : algebraicClosure ℚ ℂ => (z : ℂ)) hdi
    exact (one_ne_zero (hbi.symm.trans hzero)).elim

 
theorem single_mem_span_conjugates {r : ℕ} (β : Fin r → ℂ)
    (hβ : LinearIndependent (algebraicClosure ℚ ℂ) β) (j : Fin r) :
    (Pi.single j 1 : Fin r → ℂ) ∈ Submodule.span ℂ
      (Set.range (fun σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ => fun l => σ (β l))) :=
  single_mem_span_of_sum_eq_zero
    (fun σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ => fun l => σ (β l))
    (conjugate_relation_eq_zero β hβ) j

end Q475
end BaysSec_91

section BaysSec_92

open Filter

namespace Q475

variable {ι : Type} {n r : ℕ} (U : Ultrafilter ι)
    (m : ι → (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ))
    (χ : (Fin n → ℤ) → Ultra U) (ζ : (Fin n → ℤ) → ℂ) (α : Fin r → ℂ)
    (hformula : ∀ v, χ v = germHom U (fun i => ζ v * ∏ t, α t ^ (m i v t)))
    (hfree : ∀ v, v ≠ 0 → ∀ c : ℂ, χ v ≠ algebraMap ℂ (Ultra U) c)

include hformula hfree

private theorem bp92_faith_of_eventually_const (v : Fin n → ℤ) (b : Fin r → ℤ)
    (hb : ∀ᶠ i in (U : Filter ι), m i v = b) : v = 0 := by
  by_contra hv
  apply hfree v hv (ζ v * ∏ t, α t ^ (b t))
  rw [hformula, ← germHom_const, germHom_eq]
  filter_upwards [hb] with i hi
  rw [hi]

 
theorem faith_diverges :
    ∀ v, v ≠ 0 → Tendsto (fun i => ‖m i v‖) (U : Filter ι) atTop := by
  intro v hv
  apply tendsto_atTop.2
  intro R
  rcases U.em (fun i => R ≤ ‖m i v‖) with h | h
  · exact h
  · have hb : ∀ᶠ i in (U : Filter ι),
        ∃ b ∈ Metric.closedBall (0 : Fin r → ℤ) R, m i v = b := by
      filter_upwards [h] with i hi
      refine ⟨m i v, ?_, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (lt_of_not_ge hi).le
    obtain ⟨b, _, heq⟩ := (Ultrafilter.eventually_exists_mem_iff
      (f := U) (P := fun b i => m i v = b)
      (isCompact_closedBall (0 : Fin r → ℤ) R).finite_of_discrete).mp hb
    exact (hv (bp92_faith_of_eventually_const U m χ ζ α hformula hfree v b heq)).elim

 
theorem faith_algebraic :
    ∀ v, (∀ j, IsAlgebraic ℂ (germHom U (fun i => (m i v j : ℂ)))) → v = 0 := by
  intro v hv
  have hconst (j : Fin r) : ∃ c : ℂ, ∀ᶠ i in (U : Filter ι), (m i v j : ℂ) = c := by
    have hmem := mem_algebraicClosure_iff.mpr (hv j)
    rw [IntermediateField.eq_bot_of_isAlgClosed_of_isAlgebraic
      (algebraicClosure ℂ (Ultra U))] at hmem
    obtain ⟨c, hc⟩ : ∃ c : ℂ, algebraMap ℂ (Ultra U) c =
        germHom U (fun i => (m i v j : ℂ)) := hmem
    exact ⟨c, (germHom_eq U _ (fun _ => c)).mp hc.symm⟩
  choose c hc using hconst
  have hall : ∀ᶠ i in (U : Filter ι), ∀ j, (m i v j : ℂ) = c j :=
    eventually_all.mpr hc
  obtain ⟨i₀, hi₀⟩ := hall.exists
  apply bp92_faith_of_eventually_const U m χ ζ α hformula hfree v (m i₀ v)
  filter_upwards [hall] with i hi
  exact funext fun j => Int.cast_injective (α := ℂ) ((hi j).trans (hi₀ j).symm)

end Q475
end BaysSec_92

section BaysSec_93

open Filter

namespace Q475

variable {ι : Type} {n r : ℕ}

 
def rowMap (M : Fin n → Fin r → ℤ) : (Fin n → ℤ) →ₗ[ℤ] (Fin r → ℤ) where
  toFun v := ∑ i, v i • M i
  map_add' v w := by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    rw [RingHom.id_apply, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Pi.smul_apply, smul_assoc]

theorem rowMap_apply (M : Fin n → Fin r → ℤ) (v : Fin n → ℤ) (j : Fin r) :
    rowMap M v j = ∑ i, v i * M i j := by
  change (∑ i, v i • M i) j = _
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]

private theorem bp93_character_exp_sum {s : ℕ} (α : Fin s → ℂ) (hα : ∀ j, α j ≠ 0)
    (v : Fin s → ℤ) :
    (∏ j, α j ^ v j) = Complex.exp (∑ j, (v j : ℂ) * Complex.log (α j)) := by
  rw [Complex.exp_sum]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [Complex.exp_int_mul, Complex.exp_log (hα j)]

private theorem bp93_generator_character_value (M : Fin n → Fin r → ℤ)
    (α : Fin r → ℂ) (ζ : Fin n → ℂ) (ha : ∀ t, α t ≠ 0)
    (hz : ∀ i, ζ i ≠ 0) (v : Fin n → ℤ) :
    (∏ i, (ζ i * ∏ t, α t ^ M i t) ^ v i) =
      (∏ i, ζ i ^ v i) * ∏ t, α t ^ rowMap M v t := by
  have hexp (i : Fin n) : ζ i * (∏ t, α t ^ M i t) =
      Complex.exp (Complex.log (ζ i) + ∑ t, (M i t : ℂ) * Complex.log (α t)) := by
    rw [Complex.exp_add, Complex.exp_log (hz i), bp93_character_exp_sum α ha (M i)]
  simp only [hexp, ← Complex.exp_int_mul, ← Complex.exp_sum]
  rw [bp93_character_exp_sum ζ hz v, bp93_character_exp_sum α ha (rowMap M v), ← Complex.exp_add]
  apply congrArg Complex.exp
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, rowMap_apply, Int.cast_sum,
    Int.cast_mul, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]

theorem generator_character (U : Ultrafilter ι) (x : ι → Fin n → ℂ)
    (M : ι → Fin n → Fin r → ℤ) (α : Fin r → ℂ) (ζ : Fin n → ℂ)
    (ha : ∀ t, α t ≠ 0) (hz : ∀ i, ζ i ≠ 0)
    (hx : ∀ᶠ a in (U : Filter ι), ∀ i, Complex.exp (x a i) =
      ζ i * ∏ t, α t ^ M a i t) (v : Fin n → ℤ) :
    (∏ i, (germHom U (fun a => Complex.exp (x a i))) ^ v i) =
      germHom U (fun a => (∏ i, ζ i ^ v i) * ∏ t, α t ^ (rowMap (M a) v t)) := by
  have hp (i : Fin n) : (germHom U (fun a => Complex.exp (x a i))) ^ v i =
      germHom U (fun a => Complex.exp (x a i) ^ v i) := rfl
  simp only [hp, ← map_prod]
  apply (germHom_eq U _ _).mpr
  filter_upwards [hx] with a ha'
  simp only [Finset.prod_apply, ha']
  exact bp93_generator_character_value (M a) α ζ ha hz v

theorem generator_row_algebraic (U : Ultrafilter ι) (M : ι → Fin n → Fin r → ℤ)
    (K : IntermediateField ℂ (Ultra U))
    (hM : ∀ i j, IsAlgebraic K (germHom U (fun a => (M a i j : ℂ))))
    (v : Fin n → ℤ) (j : Fin r) :
    IsAlgebraic K (germHom U (fun a => (rowMap (M a) v j : ℂ))) := by
  have hsum : germHom U (fun a => (rowMap (M a) v j : ℂ)) =
      ∑ i, algebraMap ℂ (Ultra U) (v i : ℂ) *
        germHom U (fun a => (M a i j : ℂ)) := by
    simp only [← germHom_const, ← map_mul, ← map_sum]
    apply congrArg (germHom U)
    funext a
    simp only [Finset.sum_apply, Pi.mul_apply, rowMap_apply, Int.cast_sum, Int.cast_mul]
  rw [hsum]
  apply mem_algebraicClosure_iff.mp
  apply IntermediateField.sum_mem
  intro i _
  apply mem_algebraicClosure_iff.mpr
  have hv : IsAlgebraic K (algebraMap ℂ (Ultra U) (v i : ℂ)) :=
    isAlgebraic_algebraMap (A := Ultra U)
      (⟨algebraMap ℂ (Ultra U) (v i : ℂ), K.algebraMap_mem _⟩ : K)
  exact hv.mul (hM i j)

end Q475
end BaysSec_93

section BaysSec_94

open Filter

noncomputable section
namespace Q475

variable {ι : Type} (U : Ultrafilter ι) (σ : ℂ ≃ₐ[algebraicClosure ℚ ℂ] ℂ)

 
def germAut : Ultra U ≃+* Ultra U where
  toFun := Germ.map σ
  invFun := Germ.map σ.symm
  left_inv x := by
    refine Germ.inductionOn x fun f => ?_
    change germHom U (fun i => σ.symm (σ (f i))) = germHom U f
    simp only [AlgEquiv.symm_apply_apply]
  right_inv x := by
    refine Germ.inductionOn x fun f => ?_
    change germHom U (fun i => σ (σ.symm (f i))) = germHom U f
    simp only [AlgEquiv.apply_symm_apply]
  map_mul' x y := by
    refine Germ.inductionOn₂ x y fun f g => ?_
    change germHom U (fun i => σ (f i * g i)) =
      germHom U (fun i => σ (f i) * σ (g i))
    simp only [map_mul]
  map_add' x y := by
    refine Germ.inductionOn₂ x y fun f g => ?_
    change germHom U (fun i => σ (f i + g i)) =
      germHom U (fun i => σ (f i) + σ (g i))
    simp only [map_add]

theorem germAut_apply (f : ι → ℂ) :
    germAut U σ (germHom U f) = germHom U (fun i => σ (f i)) := rfl

end Q475
end
end BaysSec_94

section BaysSec_95
noncomputable section
open Filter
namespace Q475

abbrev Point (n : ℕ) := (Fin n → ℂ) × (Fin n → ℂ)
def graph {n : ℕ} (x : Fin n → ℂ) : Point n := (x, fun i => Complex.exp (x i))
def character {n : ℕ} (u : Fin n → ℤ) (y : Fin n → ℂ) : ℂ := ∏ i, y i ^ u i

variable {n : ℕ} (V : Set (Point n))

 
def coord : Subalgebra ℂ (V → ℂ) :=
  Algebra.adjoin ℂ (Set.range (fun i : Fin n => fun p : V => p.val.1 i) ∪
    Set.range (fun i : Fin n => fun p : V => p.val.2 i) ∪
    Set.range (fun u : Fin n → ℤ => fun p : V => character u p.val.2))

def Toric : Prop := ∀ p : V, ∀ i, p.val.2 i ≠ 0

def MultFree : Prop :=
  ∀ u : Fin n → ℤ, u ≠ 0 → ∀ c : ℂ, ∃ p : V, character u p.val.2 ≠ c

 
def Irred : Prop := V.Nonempty ∧ ∀ f g : V → ℂ,
  f ∈ coord V → g ∈ coord V → f ≠ 0 → g ≠ 0 → f * g ≠ 0

 
def DimLE (d : ℕ) : Prop :=
  ∀ f : Option (Fin d) → V → ℂ, (∀ i, f i ∈ coord V) →
    ¬ AlgebraicIndependent ℂ f

def DenseGraph (Λ : AddSubgroup (Fin n → ℂ)) : Prop :=
  ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
    ∃ x : Fin n → ℂ, ∃ hx : x ∈ Λ, ∃ hv : graph x ∈ V, f ⟨graph x,hv⟩ ≠ 0

abbrev Hits (Λ : AddSubgroup (Fin n → ℂ)) :=
  {x : Fin n → ℂ // x ∈ Λ ∧ graph x ∈ V}

def hit (Λ : AddSubgroup (Fin n → ℂ)) (a : Hits V Λ) : V := ⟨graph a.val, a.property.2⟩

theorem generic_filter (Λ : AddSubgroup (Fin n → ℂ)) (hir : Irred V)
    (hd : DenseGraph V Λ) :
    ∃ U : Ultrafilter (Hits V Λ), ∀ f : V → ℂ, f ∈ coord V → f ≠ 0 →
      ∀ᶠ a in (U : Filter (Hits V Λ)), f (hit V Λ a) ≠ 0 := by
  classical
  have h1 : (1 : V → ℂ) ≠ 0 := by
    obtain ⟨x,hx⟩ := hir.1
    exact fun e => one_ne_zero (congrFun e (⟨x,hx⟩ : V) : (1:ℂ) = 0)
  let l : Filter (Hits V Λ) :=
    { sets := {s | ∃ f : V → ℂ, f ∈ coord V ∧ f ≠ 0 ∧
          ∀ a : Hits V Λ, f (hit V Λ a) ≠ 0 → a ∈ s}
      univ_sets := ⟨1, one_mem _, h1, fun _ _ => Set.mem_univ _⟩
      sets_of_superset := by
        rintro s t ⟨f,hf,hz,hs⟩ h
        exact ⟨f,hf,hz,fun a ha => h (hs a ha)⟩
      inter_sets := by
        rintro s t ⟨f,hf,hz,hs⟩ ⟨g,hg,hw,ht⟩
        refine ⟨f*g, mul_mem hf hg, hir.2 f g hf hg hz hw, ?_⟩
        intro a ha
        exact ⟨hs a (left_ne_zero_of_mul ha), ht a (right_ne_zero_of_mul ha)⟩ }
  haveI : l.NeBot := by
    refine ⟨fun eq => ?_⟩
    have hem : (∅ : Set (Hits V Λ)) ∈ l := by rw [eq]; exact Filter.mem_bot
    obtain ⟨f,hf,hz,he⟩ := hem
    obtain ⟨x,hx,hv,hn⟩ := hd f hf hz
    exact he ⟨x,hx,hv⟩ hn
  exact ⟨Ultrafilter.of l, fun f hf hz =>
    Ultrafilter.of_le l (show {a | f (hit V Λ a) ≠ 0} ∈ l from
      ⟨f,hf,hz,fun _ h => h⟩)⟩

end Q475

end
end BaysSec_95

section BaysSec_96

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {ι : Type*} [Fintype ι]


 
theorem circuit_bound (x : ι → F) (hx : ∀ i, x i ≠ 0)
    (hzero : ∑ i, x i = 0)
    (hmin : ∀ s : Finset ι, s.Nonempty → s ≠ Finset.univ → ∑ i ∈ s, x i ≠ 0)
    (v : ι → ℤ) (B : ℤ) (hB : 0 ≤ B)
    (hc : ∀ (n : ℕ) (e : Fin (n+1) → ι) (c : Fin (n+1) → K),
      Function.Injective e → (∀ i, c i ≠ 0) → (∑ i, c i • x (e i)) = 0 →
      LinearIndependent K (fun i : Fin n => x (e i.succ)) →
        ∀ j : Fin n, |v (e j.succ) - v (e 0)| ≤ B) :
    ∀ i j, |v i - v j| ≤ 2 * (Fintype.card ι : ℤ) * (B+1) := by
  classical
  
  have hit (i j : ι) (t : ℤ) (hi : v i ≤ t) (hj : t < v j) :
      ∃ u, t < v u ∧ v u ≤ t + 2 * (B+1) := by
    by_contra hmiss
    let R : ι → ι → Prop := fun a b => v a ≤ t ↔ v b ≤ t
    have hR : Equivalence R :=
      ⟨fun _ => Iff.rfl, fun h => Iff.symm h, fun h k => Iff.trans h k⟩
    have allR : ∀ a b, R a b := by
      apply circuit_connected (K := K) x hx hzero hmin R hR
      intro n e c he hne heq hli
      have dist (a : Fin (n+1)) : |v (e a) - v (e 0)| ≤ B := by
        refine Fin.cases ?_ (hc n e c he hne heq hli) a
        simpa using hB
      have side (a b : Fin (n+1)) (ha : v (e a) ≤ t) : v (e b) ≤ t := by
        by_contra! hb
        refine hmiss ⟨e b, hb, ?_⟩
        have ha' := abs_le.mp (dist a)
        have hb' := abs_le.mp (dist b)
        omega
      exact fun a b => ⟨side a b, side b a⟩
    exact (not_le.mpr hj) ((allR i j).mp hi)
  
  have upper (i j : ι) : v j - v i ≤ 2 * (Fintype.card ι : ℤ) * (B+1) := by
    by_contra! h
    let w := 2 * (B+1)
    have hw : 0 ≤ w := by dsimp [w]; omega
    have gap : (Fintype.card ι : ℤ) * w < v j - v i := by
      rwa [mul_assoc, mul_left_comm] at h
    let t (k : Fin (Fintype.card ι + 1)) := v i + (k.val : ℤ) * w
    have hinterval (k : Fin (Fintype.card ι + 1)) :
        ∃ u, t k < v u ∧ v u ≤ t k + w := by
      apply hit i j (t k)
      · exact le_add_of_nonneg_right (mul_nonneg (by omega) hw)
      · have hk := mul_le_mul_of_nonneg_right
          (show (k.val : ℤ) ≤ Fintype.card ι by omega) hw
        dsimp [t]
        omega
    choose f hf using hinterval
    have sep (a b : Fin (Fintype.card ι + 1)) (hab : a < b) : f a ≠ f b := by
      have hg := mul_le_mul_of_nonneg_right
        (show (a.val : ℤ) + 1 ≤ b.val by omega) hw
      rw [add_mul, one_mul] at hg
      have ha := (hf a).2
      have hb := (hf b).1
      intro he
      rw [he] at ha
      dsimp [t] at ha hb
      omega
    have hinj : Function.Injective f := by
      intro a b hab
      rcases lt_trichotomy a b with hlt | he | hgt
      · exact (sep a b hlt hab).elim
      · exact he
      · exact (sep b a hgt hab.symm).elim
    have hcard := Fintype.card_le_of_injective f hinj
    rw [Fintype.card_fin] at hcard
    omega
  intro i j
  have h₁ := upper i j
  have h₂ := upper j i
  exact abs_le.mpr ⟨by omega, h₂⟩

end Q475
end BaysSec_96

section BaysSec_97

namespace Q475


 
theorem exists_constant_field_derivation (K F : Type) [Field K] [Field F] [Algebra K F]
    [CharZero K] [CharZero F] [IsAlgClosed K] [FinTrdeg K F] :
    ∃ D : Derivation K F F, ∀ x : F, D x = 0 → ∃ k : K, algebraMap K F k = x := by
  classical
  obtain ⟨s, hs⟩ := exists_finset_isTranscendenceBasis K F
  obtain ⟨c, hc⟩ := exists_euler_weights K s
  obtain ⟨D, hD⟩ := exists_derivation_transcendenceBasis hs c
  exact ⟨D, euler_constants hs hc D hD⟩

theorem functionFieldDerivations (F : IntermediateField (algebraicClosure ℚ ℂ) ℂ)
    (hF : F.FG) : ∃ D : Derivation (algebraicClosure ℚ ℂ) F F,
      ∀ x : F, D x = 0 → ∃ c : algebraicClosure ℚ ℂ, algebraMap (algebraicClosure ℚ ℂ) F c = x := by
  haveI : Algebra.EssFiniteType (algebraicClosure ℚ ℂ) F :=
    IntermediateField.essFiniteType_iff.mpr hF
  haveI : IsAlgClosed (algebraicClosure ℚ ℂ) := IsAlgClosure.isAlgClosed ℚ
  exact exists_constant_field_derivation (algebraicClosure ℚ ℂ) F

end Q475
end BaysSec_97

section BaysSec_98

open Filter

namespace Q475


 
theorem select_constant_ratios {K F ι : Type*} [Field K] [Field F] [Algebra K F]
    {n : ℕ} (P : DivisorSystem K F) (U : Ultrafilter ι) (y : ι → Fin n → F)
    (R : ι → Prop) (hR : ∀ᶠ a in (U : Filter ι), R a)
    (hy : ∀ᶠ a in (U : Filter ι), ∀ i, y a i ≠ 0)
    (S : Finset (F → ℤ)) (hs : ∀ ν ∈ S, ν ∈ P.places)
    (hsupp : ∀ᶠ a in (U : Filter ι), ∀ ν ∈ P.places, ν ∉ S → ∀ i, ν (y a i) = 0)
    (hconst : ∀ ν ∈ P.places, ∃ v : Fin n → ℤ,
      ∀ᶠ a in (U : Filter ι), (fun i => ν (y a i)) = v) :
    ∃ b, R b ∧ ∀ᶠ a in (U : Filter ι), ∀ i, ∃ c : K, algebraMap K F c = y a i / y b i := by
  classical
  choose v hv using fun ν : ↥S => hconst ν.val (hs _ ν.property)
  have hev : ∀ᶠ a in (U : Filter ι), ∀ ν : ↥S, (fun i => ν.val (y a i)) = v ν :=
    eventually_all.mpr hv
  obtain ⟨b, hb, hby, hbs, hbv⟩ := (hR.and (hy.and (hsupp.and hev))).exists
  refine ⟨b, hb, ?_⟩
  filter_upwards [hy, hsupp, hev] with a hay has hav
  intro i
  apply P.constants _ (div_ne_zero (hay i) (hby i))
  intro ν hν
  rw [P.div ν hν _ _ (hay i) (hby i), sub_eq_zero]
  by_cases h : ν ∈ S
  · exact congrFun ((hav ⟨ν, h⟩).trans (hbv ⟨ν, h⟩).symm) i
  · exact (has ν hν h i).trans (hbs ν hν h i).symm

end Q475
end BaysSec_98

section BaysSec_99

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {r : ℕ}

 
theorem finite_order_support (P : DivisorSystem K F) (g : Fin r → F)
    (hg : ∀ j, g j ≠ 0) :
    ∃ S : Finset (F → ℤ), (∀ ν ∈ S, ν ∈ P.places) ∧
      ∀ ν ∈ P.places, ν ∉ S → ∀ m : Fin r → ℤ, ν (∏ j, g j ^ (m j)) = 0 := by
  classical
  let support := fun j => (P.support (g j) (hg j)).toFinset
  refine ⟨Finset.univ.biUnion support, ?_, ?_⟩
  · intro ν hν
    obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hν
    exact ((P.support (g j) (hg j)).mem_toFinset.mp hj).1
  · intro ν hν hout m
    rw [wronskianOrder ν (P.div ν hν) g hg m]
    apply Finset.sum_eq_zero
    intro j _
    have hz : ν (g j) = 0 := by
      by_contra hne
      exact hout (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j,
        (P.support (g j) (hg j)).mem_toFinset.mpr ⟨hν, hne⟩⟩)
    rw [hz, mul_zero]


 
theorem smul_log_character (D : Derivation K F F) (g : Fin r → F)
    (hg : ∀ j, g j ≠ 0) :
    ∃ W : Submodule K F, W.FG ∧ ∀ {n : ℕ} (y : Fin n → F),
      (∀ i, ∃ m : Fin r → ℤ, y i = ∏ j, g j ^ (m j)) → ∀ u : Fin n → ℤ,
      D (∏ i, y i ^ (u i)) / (∏ i, y i ^ (u i)) ∈ W := by
  obtain ⟨W, hW, hlog⟩ := wronskianLog D g hg
  refine ⟨W, hW, ?_⟩
  intro n y hy u
  choose m hm using hy
  have he : (∏ i, y i ^ (u i)) = ∏ j, g j ^ (∑ i, m i j * u i) := by
    simp only [hm, ← Finset.prod_zpow, ← zpow_mul]
    rw [Finset.prod_comm]
    refine Finset.prod_congr rfl ?_
    intro j _
    induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
    | empty => rw [Finset.prod_empty, Finset.sum_empty, zpow_zero]
    | @insert i s hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, zpow_add₀ (hg j), ih]
  rw [he]
  exact hlog (fun j => ∑ i, m i j * u i)

end Q475
end BaysSec_99

section BaysSec_100

namespace Q475

variable {K F : Type*} [Field K] [Field F] [Algebra K F] {n : ℕ}

 
noncomputable def normalizedDerivatives (D : Derivation K F F) (x y : Fin (n+1) → F) :
    Matrix (Fin n) (Fin (n+1)) F :=
  Matrix.of fun i j => D^[i.val] (x j) / y j


 
theorem wronskian_circuit_ratio (D : Derivation K F F)
    (hconst : ∀ z : F, D z = 0 → ∃ b : K, algebraMap K F b = z)
    (x y : Fin (n+1) → F) (c : Fin (n+1) → K)
    (hy : ∀ j, y j ≠ 0) (hc : ∀ j, c j ≠ 0)
    (he : ∑ j, c j • x j = 0)
    (hli : LinearIndependent K (fun j : Fin n => x j.succ)) (j : Fin n) :
    ∃ σ : Fin n → Fin (n+1), ((normalizedDerivatives D x y).submatrix id σ).det ≠ 0 ∧
      ((normalizedDerivatives D x y).submatrix id Fin.succ).det ≠ 0 ∧
      y j.succ / y 0 = -(algebraMap K F (c 0) / algebraMap K F (c j.succ)) *
        (((normalizedDerivatives D x y).submatrix id σ).det /
          ((normalizedDerivatives D x y).submatrix id Fin.succ).det) := by
  let B := normalizedDerivatives D x y
  have hker : ∀ i, ∑ k, B i k * y k * algebraMap K F (c k) = 0 := by
    intro i
    simp only [B, normalizedDerivatives, Matrix.of_apply, div_mul_cancel₀ _ (hy _)]
    exact iterate_constant_relation D x c he i.val
  have hdet : (B.submatrix id Fin.succ).det ≠ 0 := by
    have hmatrix : wronskianMatrix D (fun k : Fin n => x k.succ) =
        Matrix.of (fun i k => y k.succ * (B.submatrix id Fin.succ) i k) := by
      ext i k
      change D^[i.val] (x k.succ) = y k.succ * (D^[i.val] (x k.succ) / y k.succ)
      rw [mul_comm, div_mul_cancel₀ _ (hy _)]
    have h := wronskian_det_ne_zero D hconst _ hli
    rw [hmatrix, Matrix.det_mul_row] at h
    exact right_ne_zero_of_mul h
  obtain ⟨σ, hσ, hratio⟩ := wronskian_ratio B y c hy hc hker hdet j
  exact ⟨σ, hσ, hdet, hratio⟩

end Q475
end BaysSec_100
