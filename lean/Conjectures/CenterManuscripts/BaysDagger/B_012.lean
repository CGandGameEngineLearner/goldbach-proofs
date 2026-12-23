import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_000
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_004
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_004
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_005
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_008

section BaysSec_109




 



















































































 

 public section

open Finset

noncomputable section

namespace MvPolynomial

 

section Shift

variable {σ R : Type*} [CommRing R]

 
def shift (c : σ → R) : MvPolynomial σ R →ₐ[R] MvPolynomial σ R :=
  aeval fun j ↦ C (c j) + X j

@[simp]
theorem shift_X (c : σ → R) (j : σ) : shift c (X j) = C (c j) + X j := by simp [shift]


 
theorem coeff_shift (c : σ → R) (P : MvPolynomial σ R) (μ : σ →₀ ℕ) :
    (shift c P).coeff μ = eval c (hasseDeriv μ P) := by
  have hmap : (MvPolynomial.map (eval c)).comp
      ((aeval (fun j ↦ C (X j) + X j) :
          MvPolynomial σ R →ₐ[R] MvPolynomial σ (MvPolynomial σ R)) :
        MvPolynomial σ R →+* MvPolynomial σ (MvPolynomial σ R))
      = (shift c : MvPolynomial σ R →+* MvPolynomial σ R) := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun j ↦ ?_)
    · simp [shift]
    · simp [shift]
  have h := congrArg (fun f ↦ (f P).coeff μ) hmap
  simp only [RingHom.coe_comp, Function.comp_apply, coeff_map, RingHom.coe_coe] at h
  rw [← h, coeff_taylor]

end Shift

 

section Homogeneous

variable {κ ι R : Type*} [CommRing R] [Fintype ι]

 
theorem isMultiHomogeneous_monomial (μ : κ × ι →₀ ℕ) (c : R) :
    IsMultiHomogeneous (fun h ↦ ∑ i, μ (h, i)) (monomial μ c) := by
  classical
  intro ν hν h
  rcases eq_or_ne μ ν with rfl | hne
  · rfl
  · rw [coeff_monomial, ite_eq_right hne] at hν
    exact absurd rfl hν

 
theorem IsMultiHomogeneous.degreeOf_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (h : κ) (i : ι) : P.degreeOf (h, i) ≤ d h := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  rw [← hP (mem_support_iff.mp hm) h]
  exact Finset.single_le_sum (f := fun i ↦ m (h, i)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

end Homogeneous

 

section LinSubst

variable {κ ι ρ R : Type*} [CommRing R] [Fintype ι] [Fintype ρ]


 
def linSubst (y : κ → ρ → ι → R) :
    MvPolynomial (κ × ι) R →ₐ[R] MvPolynomial (κ × ρ) R :=
  aeval fun p : κ × ι ↦ ∑ l, C (y p.1 l p.2) * X (p.1, l)

omit [Fintype ι] in
@[simp]
theorem linSubst_X (y : κ → ρ → ι → R) (h : κ) (i : ι) :
    linSubst y (X (h, i)) = ∑ l, C (y h l i) * X ((h, l) : κ × ρ) := by
  simp [linSubst]

omit [Fintype ι] in

 
theorem eval_linSubst (y : κ → ρ → ι → R) (u : κ × ρ → R) (P : MvPolynomial (κ × ι) R) :
    eval u (linSubst y P) = eval (fun p : κ × ι ↦ ∑ l, u (p.1, l) * y p.1 l p.2) P := by
  have h : ((aeval u : MvPolynomial (κ × ρ) R →ₐ[R] R).comp (linSubst y))
      = aeval (fun p : κ × ι ↦ ∑ l, u (p.1, l) * y p.1 l p.2) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    rw [AlgHom.comp_apply, linSubst_X, map_sum, aeval_X]
    exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, aeval_C, aeval_X, mul_comm]; simp
  have h2 := congrArg (fun f ↦ f P) h
  simpa [aeval_eq_eval] using h2

omit [Fintype ι] in

 
theorem shift_linSubst (y : κ → ρ → ι → R) (z : κ × ρ → R) (P : MvPolynomial (κ × ι) R) :
    shift z (linSubst y P)
      = linSubst y (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2) P) := by
  have h : (shift z).comp (linSubst y)
      = (linSubst y).comp (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2)) := by
    refine MvPolynomial.algHom_ext fun p ↦ ?_
    obtain ⟨h, i⟩ := p
    have hL : shift z (linSubst y (X ((h, i) : κ × ι)))
        = ∑ l, (C (y h l i) * C (z (h, l)) + C (y h l i) * X ((h, l) : κ × ρ)) := by
      rw [linSubst_X, map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, shift_X, mul_add]
    have hR : linSubst y
          (shift (fun p : κ × ι ↦ ∑ l, z (p.1, l) * y p.1 l p.2) (X ((h, i) : κ × ι)))
        = (∑ l, C (y h l i) * C (z (h, l))) + ∑ l, C (y h l i) * X ((h, l) : κ × ρ) := by
      rw [shift_X, map_add, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq, linSubst_X]
      refine congrArg (fun q ↦ q + ∑ l, C (y h l i) * X ((h, l) : κ × ρ)) ?_
      rw [map_sum]
      exact Finset.sum_congr rfl fun l _ ↦ by rw [map_mul, mul_comm]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, hL, hR, Finset.sum_add_distrib]
  exact congrArg (fun f ↦ f P) h

variable [Finite κ]


 
theorem IsMultiHomogeneous.linSubst {d : κ → ℕ} {P : MvPolynomial (κ × ι) R}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → R) :
    IsMultiHomogeneous d (MvPolynomial.linSubst y P) := by
  classical
  rw [isMultiHomogeneous_iff] at hP ⊢
  refine IsWeightedHomogeneous.aeval (fun p ↦ ?_) hP
  obtain ⟨h, i⟩ := p
  refine IsWeightedHomogeneous.finset_sum fun l _ ↦ ?_
  have hX : IsWeightedHomogeneous (blockWeight κ ρ)
      (X ((h, l) : κ × ρ) : MvPolynomial (κ × ρ) R) (blockWeight κ ρ (h, l)) :=
    isWeightedHomogeneous_X R (blockWeight κ ρ) (h, l)
  simpa [blockWeight] using hX.C_mul (y h l i)



 
theorem exists_coeff_ne_zero_of_coeff_linSubst_ne_zero (y : κ → ρ → ι → R)
    (Q : MvPolynomial (κ × ι) R) {J : κ × ρ →₀ ℕ} (hJ : (linSubst y Q).coeff J ≠ 0) :
    ∃ μ : κ × ι →₀ ℕ, Q.coeff μ ≠ 0 ∧ ∀ h, ∑ l, J (h, l) = ∑ i, μ (h, i) := by
  classical
  have hsum : (linSubst y Q).coeff J
      = ∑ μ ∈ Q.support, (linSubst y (monomial μ (Q.coeff μ))).coeff J := by
    conv_lhs => rw [Q.as_sum]
    rw [map_sum, coeff_sum]
  rw [hsum] at hJ
  obtain ⟨μ, hμsupp, hμ⟩ := Finset.exists_ne_zero_of_sum_ne_zero hJ
  exact ⟨μ, mem_support_iff.mp hμsupp,
    fun h ↦ ((isMultiHomogeneous_monomial μ (Q.coeff μ)).linSubst y) hμ h⟩

end LinSubst

 

section SmallPoint

variable {k : Type*} [Field k] [CharZero k] {κ ι ρ : Type*} [Fintype ι] [Fintype ρ]
  [Finite κ]





 
theorem exists_eval_hasseDeriv_add_ne_zero {d : κ → ℕ} {P : MvPolynomial (κ × ι) k}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k) (I : κ × ι →₀ ℕ)
    (hne : linSubst y (hasseDeriv I P) ≠ 0) {B : ℕ} (hB : 0 < B) :
    ∃ z : κ → ρ → ℤ, (∀ h l, (z h l).natAbs ≤ B) ∧ ∃ I' : κ × ι →₀ ℕ,
      (∀ h, B * ∑ i, I' (h, i) ≤ Fintype.card ρ * d h) ∧
      eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv (I + I') P) ≠ 0 := by
  classical
  have hRmh : IsMultiHomogeneous (fun h ↦ d h - ∑ i, I (h, i))
      (linSubst y (hasseDeriv I P)) := (hP.hasseDeriv I).linSubst y
  have hdeg : ∀ p : κ × ρ, (linSubst y (hasseDeriv I P)).degreeOf p ≤ d p.1 := by
    intro p
    obtain ⟨h, l⟩ := p
    exact le_trans (hRmh.degreeOf_le h l) (Nat.sub_le _ _)
  obtain ⟨Z, hZ, J, hJ, hval⟩ := exists_eval_hasseDeriv_ne_zero hne hdeg hB
  have h1 : (shift (fun p ↦ ((Z p : k))) (linSubst y (hasseDeriv I P))).coeff J ≠ 0 := by
    rw [coeff_shift]
    exact hval
  rw [shift_linSubst] at h1
  obtain ⟨μ, hμ, hdegs⟩ := exists_coeff_ne_zero_of_coeff_linSubst_ne_zero y _ h1
  rw [coeff_shift, hasseDeriv_comp] at hμ
  refine ⟨fun h l ↦ Z (h, l), fun h l ↦ hZ (h, l), μ, fun h ↦ ?_, ?_⟩
  · calc B * ∑ i, μ (h, i) = B * ∑ l, J (h, l) := by rw [hdegs h]
      _ = ∑ l, B * J (h, l) := Finset.mul_sum _ _ _
      _ ≤ ∑ _l : ρ, d h := Finset.sum_le_sum fun l _ ↦ hJ (h, l)
      _ = Fintype.card ρ * d h := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]
  · rw [add_comm I μ]
    refine right_ne_zero_of_mul (a := ((μ.prod fun j m ↦ (m + I j).choose m : ℕ) : k)) ?_
    rw [← nsmul_eq_mul, ← map_nsmul]
    exact hμ

variable [Fintype κ]






 
theorem exists_eval_hasseDeriv_ne_zero_of_sum_div_le {d : κ → ℕ} {P : MvPolynomial (κ × ι) k}
    (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k) {η : ℝ} (hη : 0 < η) (I : κ × ι →₀ ℕ)
    (hI : ∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η / 2)
    (hne : linSubst y (hasseDeriv I P) ≠ 0) :
    ∃ z : κ → ρ → ℤ, (∀ h l, ((z h l).natAbs : ℝ) ≤ 2 * Fintype.card ρ / η + 1) ∧
      ∃ I' : κ × ι →₀ ℕ, I ≤ I' ∧
        ∑ h, (∑ i, (I' (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η ∧
        eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv I' P) ≠ 0 := by
  classical
  set B : ℕ := max ⌈2 * (Fintype.card ρ : ℝ) / η⌉₊ 1 with hBdef
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hBR : (0 : ℝ) < B := by exact_mod_cast hB
  have hnn : (0 : ℝ) ≤ 2 * (Fintype.card ρ : ℝ) / η := by positivity
  have hBge : 2 * (Fintype.card ρ : ℝ) / η ≤ B := by
    rw [hBdef, Nat.cast_max]
    exact le_max_of_le_left (Nat.le_ceil _)
  have hBle : (B : ℝ) ≤ 2 * Fintype.card ρ / η + 1 := by
    rw [hBdef, Nat.cast_max]
    exact max_le (le_of_lt (Nat.ceil_lt_add_one hnn)) (by linarith)
  obtain ⟨z, hz, I₀, hI₀, hval⟩ := exists_eval_hasseDeriv_add_ne_zero hP y I hne hB
  have hcardρ : (Fintype.card ρ : ℝ) ≤ η / 2 * B := by
    rw [div_le_iff₀ hη] at hBge
    linarith
  have hterm : ∀ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ η / 2 := by
    intro h
    have hcast : (B : ℝ) * ∑ i, (I₀ (h, i) : ℝ) ≤ (Fintype.card ρ : ℝ) * (d h : ℝ) := by
      have h0 : ((B * ∑ i, I₀ (h, i) : ℕ) : ℝ) ≤ ((Fintype.card ρ * d h : ℕ) : ℝ) := by
        exact_mod_cast hI₀ h
      push_cast at h0
      exact h0
    rcases Nat.eq_zero_or_pos (d h) with hd | hd
    · rw [hd, Nat.cast_zero, div_zero]
      linarith
    · have hdR : (0 : ℝ) < d h := by exact_mod_cast hd
      rw [div_le_iff₀ hdR]
      refine le_of_mul_le_mul_left ?_ hBR
      calc (B : ℝ) * ∑ i, (I₀ (h, i) : ℝ) ≤ (Fintype.card ρ : ℝ) * (d h : ℝ) := hcast
        _ ≤ (η / 2 * B) * (d h : ℝ) := mul_le_mul_of_nonneg_right hcardρ (le_of_lt hdR)
        _ = B * (η / 2 * (d h : ℝ)) := by ring
  have hI₀sum : ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ Fintype.card κ * η / 2 := by
    calc ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) ≤ ∑ _h : κ, η / 2 :=
          Finset.sum_le_sum fun h _ ↦ hterm h
      _ = Fintype.card κ * η / 2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          ring
  have hsplit : ∑ h, (∑ i, (((I + I₀) (h, i) : ℕ) : ℝ)) / (d h : ℝ)
      = (∑ h, (∑ i, (I (h, i) : ℝ)) / (d h : ℝ))
        + ∑ h, (∑ i, (I₀ (h, i) : ℝ)) / (d h : ℝ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [← add_div, ← Finset.sum_add_distrib]
    exact congrArg (fun q ↦ q / (d h : ℝ))
      (Finset.sum_congr rfl fun i _ ↦ by rw [Finsupp.add_apply]; push_cast; ring)
  refine ⟨z, fun h l ↦ le_trans (by exact_mod_cast hz h l) hBle, I + I₀, le_self_add, ?_, hval⟩
  rw [hsplit]
  linarith

end SmallPoint

 

section Acceptance




 
example : linSubst (fun _ : Unit ↦ fun _ : Fin 1 ↦ ![(1 : ℚ), 1])
    (X ((), 0) - X ((), 1)) = 0 := by
  rw [map_sub, linSubst_X, linSubst_X]
  simp

 
example {k : Type*} [Field k] [CharZero k] {κ ι ρ : Type*} [Fintype ι] [Fintype ρ] [Finite κ]
    {d : κ → ℕ} {P : MvPolynomial (κ × ι) k} (hP : IsMultiHomogeneous d P) (y : κ → ρ → ι → k)
    (I : κ × ι →₀ ℕ) (hne : linSubst y (hasseDeriv I P) ≠ 0) {B : ℕ} (hB : 0 < B) :
    ∃ z : κ → ρ → ℤ, (∀ h l, (z h l).natAbs ≤ B) ∧ ∃ I' : κ × ι →₀ ℕ,
      (∀ h, B * ∑ i, I' (h, i) ≤ Fintype.card ρ * d h) ∧
      eval (fun p : κ × ι ↦ ∑ l, (z p.1 l : k) * y p.1 l p.2) (hasseDeriv (I + I') P) ≠ 0 :=
  exists_eval_hasseDeriv_add_ne_zero hP y I hne hB

end Acceptance

end MvPolynomial
end
end
end BaysSec_109

section BaysSec_110




 






















































 

 public section

open Filter IsDedekindDomain

namespace NumberField.FinitePlace

variable {K : Type*} [Field K] [NumberField K]

 
theorem apply_eq_mk_maximalIdeal (v : FinitePlace K) (x : K) :
    v x = FinitePlace.mk v.maximalIdeal x := by
  rw [FinitePlace.mk_maximalIdeal]

 
theorem exists_eq_of_forall_apply_le_one {x : K} (hx : ∀ v : FinitePlace K, v x ≤ 1) :
    ∃ z : 𝓞 K, (z : K) = x := by
  obtain ⟨z, hz⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one (R := 𝓞 K) K x
    fun P ↦ (FinitePlace.mk_le_one_iff P x).1 (hx _)
  exact ⟨z, hz⟩

private theorem bp110_exists_pow_le {t : K} {T : Finset (FinitePlace K)} (ht : ∀ v ∈ T, v t < 1)
    {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) : ∃ m : ℕ, ∀ v ∈ T, v (t ^ m) ≤ ε v := by
  have h : ∀ v ∈ T, ∀ᶠ m : ℕ in atTop, v (t ^ m) ≤ ε v := by
    intro v hv
    have := tendsto_pow_atTop_nhds_zero_of_lt_one (apply_nonneg v t) (ht v hv)
    filter_upwards [this.eventually (ge_mem_nhds (hε v hv))] with m hm
    rwa [map_pow]
  exact ((eventually_all_finset T).2 h).exists


 
theorem exists_apply_eq_one_forall_apply_lt_one (v₀ : FinitePlace K) (T : Finset (FinitePlace K))
    (hv₀ : v₀ ∉ T) : ∃ t : 𝓞 K, v₀ (t : K) = 1 ∧ ∀ v ∈ T, v (t : K) < 1 := by
  have hp : ∀ v : FinitePlace K, ∃ p : 𝓞 K, v ≠ v₀ →
      p ∈ v.maximalIdeal.asIdeal ∧ p ∉ v₀.maximalIdeal.asIdeal := by
    intro v
    by_cases hv : v = v₀
    · exact ⟨0, fun h ↦ (h hv).elim⟩
    have hle : ¬ v.maximalIdeal.asIdeal ≤ v₀.maximalIdeal.asIdeal := by
      intro hle
      have := v.maximalIdeal.isMaximal.eq_of_le v₀.maximalIdeal.isPrime.ne_top hle
      exact hv (FinitePlace.maximalIdeal_injective (HeightOneSpectrum.ext this))
    obtain ⟨p, hp, hp'⟩ := IsConcreteLE.not_le_iff_exists.1 hle
    exact ⟨p, fun _ ↦ ⟨hp, hp'⟩⟩
  choose p hp using hp
  have hne : ∀ v ∈ T, v ≠ v₀ := fun v hv h ↦ hv₀ (h ▸ hv)
  refine ⟨∏ v ∈ T, p v, ?_, fun v hv ↦ ?_⟩
  · rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_eq_one_iff_notMem]
    have := v₀.maximalIdeal.isPrime
    rw [Ideal.IsPrime.prod_mem_iff]
    rintro ⟨v, hv, hmem⟩
    exact (hp v (hne v hv)).2 hmem
  · rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_lt_one_iff_mem]
    have := v.maximalIdeal.isPrime
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨v, hv, (hp v (hne v hv)).1⟩


 
theorem exists_apply_eq_one_forall_apply_le (v₀ : FinitePlace K) (T : Finset (FinitePlace K))
    (hv₀ : v₀ ∉ T) {ε : FinitePlace K → ℝ} (hε : ∀ v ∈ T, 0 < ε v) :
    ∃ s : 𝓞 K, v₀ (s : K) = 1 ∧ ∀ v ∈ T, v (s : K) ≤ ε v := by
  obtain ⟨t, ht₀, ht⟩ := exists_apply_eq_one_forall_apply_lt_one v₀ T hv₀
  obtain ⟨m, hm⟩ := bp110_exists_pow_le ht hε
  exact ⟨t ^ m, by push_cast; rw [map_pow, ht₀, one_pow],
    fun v hv ↦ by push_cast; exact hm v hv⟩

 
theorem exists_ne_zero_forall_apply_le (T : Finset (FinitePlace K)) {ε : FinitePlace K → ℝ}
    (hε : ∀ v ∈ T, 0 < ε v) : ∃ d : 𝓞 K, d ≠ 0 ∧ ∀ v ∈ T, v (d : K) ≤ ε v := by
  have hp : ∀ v : FinitePlace K, ∃ p : 𝓞 K, p ∈ v.maximalIdeal.asIdeal ∧ p ≠ 0 :=
    fun v ↦ Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  choose p hp hp0 using hp
  have ht : ∀ v ∈ T, v ((∏ w ∈ T, p w : 𝓞 K) : K) < 1 := by
    intro v hv
    rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_lt_one_iff_mem]
    have := v.maximalIdeal.isPrime
    exact Ideal.IsPrime.prod_mem_iff.2 ⟨v, hv, hp v⟩
  obtain ⟨m, hm⟩ := bp110_exists_pow_le ht hε
  refine ⟨(∏ w ∈ T, p w) ^ m, pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun w _ ↦ hp0 w),
    fun v hv ↦ ?_⟩
  have := hm v hv
  push_cast at this ⊢
  exact this


 
theorem apply_sum_le_of_forall_le (v : FinitePlace K) {α : Type*} {s : Finset α} {f : α → K} {R : ℝ}
    (hR : 0 ≤ R) (h : ∀ a ∈ s, v (f a) ≤ R) : v (∑ a ∈ s, f a) ≤ R :=
  Finset.sum_induction f (fun y ↦ v y ≤ R) (fun a b ha hb ↦ (v.add_le a b).trans (max_le ha hb))
    (by simpa using hR) h

 
theorem apply_le_iSup_of_mem_span (v : FinitePlace K) {m : ℕ} (g : Fin m → 𝓞 K) {t : 𝓞 K}
    (ht : t ∈ Ideal.span (Set.range g)) : v (t : K) ≤ ⨆ k, v (g k : K) := by
  obtain ⟨r, rfl⟩ := (Ideal.mem_span_range_iff_exists_fun).1 ht
  have hbdd : BddAbove (Set.range fun k ↦ v (g k : K)) := Set.finite_range _ |>.bddAbove
  have h0 : 0 ≤ ⨆ k, v (g k : K) := Real.iSup_nonneg fun k ↦ apply_nonneg _ _
  push_cast
  refine apply_sum_le_of_forall_le v h0 fun k _ ↦ ?_
  rw [map_mul]
  exact (mul_le_of_le_one_left (apply_nonneg _ _) (apply_le_one v (r k))).trans
    (le_ciSup hbdd k)

 
theorem one_lt_absNorm (v : FinitePlace K) :
    (1 : ℝ) < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) := by
  exact_mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm v.maximalIdeal

 
theorem exists_apply_eq_zpow (v : FinitePlace K) {x : K} (hx : x ≠ 0) :
    ∃ k : ℤ, v x = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k := by
  rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_apply, FinitePlace.norm_embedding,
    HeightOneSpectrum.adicAbv_def,
    WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hx)]
  exact ⟨_, by push_cast; rfl⟩

 
theorem zpow_mem_range (v : FinitePlace K) (k : ℤ) :
    (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ k ∈ Set.range v := by
  obtain ⟨π, hπ⟩ := v.maximalIdeal.valuation_exists_uniformizer K
  have hπ0 : π ≠ 0 := by
    intro h
    rw [h, map_zero] at hπ
    exact WithZero.zero_ne_coe hπ
  have hv : v π = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^ (-1 : ℤ) := by
    rw [apply_eq_mk_maximalIdeal, FinitePlace.mk_apply, FinitePlace.norm_embedding,
      HeightOneSpectrum.adicAbv_def,
      WithZeroMulInt.toNNReal_neg_apply _ ((Valuation.ne_zero_iff _).2 hπ0)]
    rw [hπ, WithZero.log_exp]
    push_cast
    rfl
  refine ⟨π ^ (-k), ?_⟩
  rw [map_zpow₀, hv, ← zpow_mul]
  simp

 
noncomputable def floorValue (v : FinitePlace K) (r : ℝ) : ℝ :=
  (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
    ⌊Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r⌋

 
theorem floorValue_pos (v : FinitePlace K) (r : ℝ) : 0 < v.floorValue r :=
  zpow_pos (zero_lt_one.trans v.one_lt_absNorm) _

 
theorem floorValue_le (v : FinitePlace K) {r : ℝ} (hr : 0 < r) : v.floorValue r ≤ r := by
  have hN := v.one_lt_absNorm
  unfold floorValue
  rw [← Real.rpow_intCast]
  calc _ ≤ (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r :=
        Real.rpow_le_rpow_of_exponent_le hN.le (Int.floor_le _)
    _ = r := Real.rpow_logb (by linarith) hN.ne' hr

 
theorem lt_mul_floorValue (v : FinitePlace K) {r : ℝ} (hr : 0 < r) :
    r < (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) * v.floorValue r := by
  have hN := v.one_lt_absNorm
  unfold floorValue
  rw [← zpow_one_add₀ (by linarith), ← Real.rpow_intCast]
  calc r = (Ideal.absNorm v.maximalIdeal.asIdeal : ℝ) ^
        Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r :=
        (Real.rpow_logb (by linarith) hN.ne' hr).symm
    _ < _ := by
        refine Real.rpow_lt_rpow_of_exponent_lt hN ?_
        push_cast
        linarith [Int.lt_floor_add_one (Real.logb (Ideal.absNorm v.maximalIdeal.asIdeal) r)]

 
theorem exists_apply_eq_floorValue (v : FinitePlace K) (r : ℝ) :
    ∃ x : K, v x = v.floorValue r :=
  v.zpow_mem_range _

 
theorem apply_le_floorValue (v : FinitePlace K) {r : ℝ} {x : K} (hx : v x ≤ r) :
    v x ≤ v.floorValue r := by
  rcases eq_or_ne x 0 with rfl | hx0
  · rw [map_zero]; exact (v.floorValue_pos r).le
  have hN := v.one_lt_absNorm
  obtain ⟨k, hk⟩ := v.exists_apply_eq_zpow hx0
  rw [hk] at hx ⊢
  unfold floorValue
  refine zpow_le_zpow_right₀ hN.le (Int.le_floor.2 ?_)
  rw [Real.le_logb_iff_rpow_le hN (lt_of_lt_of_le (zpow_pos (by linarith) k) hx),
    Real.rpow_intCast]
  exact hx


 
theorem apply_det_le_prod {ι : Type*} [Fintype ι] [DecidableEq ι] (v : FinitePlace K)
    (N : Matrix ι ι K) {r : ι → ℝ} (hr : ∀ i, 0 ≤ r i) (h : ∀ i k, v (N i k) ≤ r i) :
    v N.det ≤ ∏ i, r i := by
  rw [Matrix.det_apply]
  refine apply_sum_le_of_forall_le v (Finset.prod_nonneg fun i _ ↦ hr i) fun σ _ ↦ ?_
  rw [Units.smul_def, zsmul_eq_mul, map_mul]
  have hs : v ((σ.sign : ℤ) : K) = 1 := by
    rcases Int.units_eq_one_or σ.sign with h | h <;> simp [h]
  rw [hs, one_mul, map_prod, ← Equiv.prod_comp σ r]
  exact Finset.prod_le_prod₀ (fun i _ ↦ apply_nonneg _ _) fun i _ ↦ h (σ i) i

end NumberField.FinitePlace
end
end BaysSec_110

section BaysSec_111




 





































































 

public section

open Height

namespace NumberField



 

section Finprod

variable {α : Type*}

private theorem bp111_hasFiniteMulSupport_mulIndicator (s : Finset α) (f : α → ℝ) :
    Function.HasFiniteMulSupport ((s : Set α).mulIndicator f) := by
  refine Set.Finite.subset s.finite_toSet fun a ha ↦ ?_
  simp only [Function.mem_mulSupport, Set.mulIndicator_apply_ne_one] at ha
  exact ha.1

private theorem bp111_finprod_mulIndicator_eq_prod (s : Finset α) (f : α → ℝ) :
    (∏ᶠ a, (s : Set α).mulIndicator f a) = ∏ a ∈ s, f a := by
  rw [← finprod_mem_def, finprod_mem_coe_finset]

 
private theorem bp111_prod_le_finprod_of_one_le {f : α → ℝ} (s : Finset α) (hf : ∀ a, 1 ≤ f a)
    (hfin : Function.HasFiniteMulSupport f) : ∏ a ∈ s, f a ≤ ∏ᶠ a, f a := by
  rw [← bp111_finprod_mulIndicator_eq_prod s f]
  exact finprod_le_finprod₀ (bp111_hasFiniteMulSupport_mulIndicator s f)
    (fun a ↦ le_trans zero_le_one (Set.one_le_mulIndicator (fun b _ ↦ hf b) a)) hfin
    (Set.mulIndicator_le_self' fun b _ ↦ hf b)

 
private theorem bp111_finprod_le_prod_of_le_one {f : α → ℝ} (s : Finset α) (hf0 : ∀ a, 0 ≤ f a)
    (hf : ∀ a, f a ≤ 1) (hfin : Function.HasFiniteMulSupport f) : ∏ᶠ a, f a ≤ ∏ a ∈ s, f a := by
  rw [← bp111_finprod_mulIndicator_eq_prod s f]
  exact finprod_le_finprod₀ hfin hf0 (bp111_hasFiniteMulSupport_mulIndicator s f)
    (Set.le_mulIndicator (fun _ _ ↦ le_rfl) fun b _ ↦ hf b)

end Finprod

variable {K : Type*} [Field K] [NumberField K]

 
theorem FinitePlace.hasFiniteMulSupport_max_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ max (v x) 1 :=
  Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hv ↦ by
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun h ↦ hv (by rw [h, max_self])

 
theorem FinitePlace.hasFiniteMulSupport_min_one {x : K} (hx : x ≠ 0) :
    Function.HasFiniteMulSupport fun v : FinitePlace K ↦ min 1 (v x) :=
  Set.Finite.subset (FinitePlace.hasFiniteMulSupport hx) fun v hv ↦ by
    simp only [Function.mem_mulSupport] at hv ⊢
    exact fun h ↦ hv (by rw [h, min_self])



 

variable (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))


 
theorem prod_apply_le_mulHeight₁ {x : K} (hx : x ≠ 0) :
    (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x ≤ mulHeight₁ x := by
  rw [mulHeight₁_eq]
  have hinf : (∏ v ∈ Sinf, v x ^ v.mult) ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
    calc (∏ v ∈ Sinf, v x ^ v.mult) ≤ ∏ v ∈ Sinf, max (v x) 1 ^ v.mult :=
          Finset.prod_le_prod₀ (fun v _ ↦ pow_nonneg (apply_nonneg _ _) _)
            fun v _ ↦ pow_le_pow_left₀ (apply_nonneg _ _) (le_max_left _ _) _
      _ ≤ ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult :=
          Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
            (fun v _ ↦ pow_nonneg (le_trans (apply_nonneg _ _) (le_max_left _ _)) _)
            fun v _ _ ↦ one_le_pow₀ (le_max_right _ _)
  have hfin : (∏ v ∈ Sfin, v x) ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
    calc (∏ v ∈ Sfin, v x) ≤ ∏ v ∈ Sfin, max (v x) 1 :=
          Finset.prod_le_prod₀ (fun v _ ↦ apply_nonneg _ _) fun v _ ↦ le_max_left _ _
      _ ≤ ∏ᶠ v : FinitePlace K, max (v x) 1 :=
          bp111_prod_le_finprod_of_one_le _ (fun _ ↦ le_max_right _ _)
            (FinitePlace.hasFiniteMulSupport_max_one hx)
  exact mul_le_mul hinf hfin (Finset.prod_nonneg fun v _ ↦ apply_nonneg _ _)
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (le_trans (apply_nonneg _ _) (le_max_left _ _)) _)

 
theorem prod_apply_pos {x : K} (hx : x ≠ 0) :
    0 < (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x :=
  mul_pos (Finset.prod_pos fun _ _ ↦ pow_pos (InfinitePlace.pos_iff.mpr hx) _)
    (Finset.prod_pos fun _ _ ↦ FinitePlace.pos_iff.mpr hx)


 
theorem inv_mulHeight₁_le_prod_apply {x : K} (hx : x ≠ 0) :
    (mulHeight₁ x)⁻¹ ≤ (∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x := by
  have h := prod_apply_le_mulHeight₁ Sinf Sfin (inv_ne_zero hx)
  rw [mulHeight₁_inv] at h
  have heq : (∏ v ∈ Sinf, v x⁻¹ ^ v.mult) * ∏ v ∈ Sfin, v x⁻¹
      = ((∏ v ∈ Sinf, v x ^ v.mult) * ∏ v ∈ Sfin, v x)⁻¹ := by
    rw [mul_inv, ← Finset.prod_inv_distrib, ← Finset.prod_inv_distrib]
    refine congrArg₂ _ (Finset.prod_congr rfl fun v _ ↦ ?_)
      (Finset.prod_congr rfl fun v _ ↦ map_inv₀ _ _)
    rw [map_inv₀, inv_pow]
  rw [heq] at h
  exact (inv_le_comm₀ (prod_apply_pos Sinf Sfin hx) (mulHeight₁_pos x)).mp h



 



 
theorem prod_min_one_apply_eq_inv_mulHeight₁ {x : K} (hx : x ≠ 0) :
    ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x))
      = (mulHeight₁ x)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  have hAC : ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult)
      * ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult) = ∏ v : InfinitePlace K, v x ^ v.mult := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    rw [← mul_pow, max_comm, min_mul_max, one_mul]
  have hBD : ((∏ᶠ v : FinitePlace K, min 1 (v x)) * ∏ᶠ v : FinitePlace K, max (v x) 1)
      = ∏ᶠ v : FinitePlace K, v x := by
    rw [← finprod_mul_distrib (FinitePlace.hasFiniteMulSupport_min_one hx)
      (FinitePlace.hasFiniteMulSupport_max_one hx)]
    exact finprod_congr fun v ↦ by rw [max_comm, min_mul_max, one_mul]
  calc ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x))
        * mulHeight₁ x
      = ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult)
          * ∏ v : InfinitePlace K, max (v x) 1 ^ v.mult)
        * ((∏ᶠ v : FinitePlace K, min 1 (v x)) * ∏ᶠ v : FinitePlace K, max (v x) 1) := by
        rw [mulHeight₁_eq]; ring
    _ = (∏ v : InfinitePlace K, v x ^ v.mult) * ∏ᶠ v : FinitePlace K, v x := by rw [hAC, hBD]
    _ = 1 := prod_abs_eq_one hx


 
theorem finprod_min_one_le_prod {x : K} (hx : x ≠ 0) :
    (∏ᶠ v : FinitePlace K, min 1 (v x)) ≤ ∏ v ∈ Sfin, min 1 (v x) :=
  bp111_finprod_le_prod_of_le_one _ (fun _ ↦ le_min zero_le_one (apply_nonneg _ _))
    (fun _ ↦ min_le_left _ _) (FinitePlace.hasFiniteMulSupport_min_one hx)



 
theorem inv_mulHeight₁_le_prod_min_one_apply {x : K} (hx : x ≠ 0) :
    (mulHeight₁ x)⁻¹
      ≤ (∏ v ∈ Sinf, min 1 (v x) ^ v.mult) * ∏ v ∈ Sfin, min 1 (v x) := by
  rw [← prod_min_one_apply_eq_inv_mulHeight₁ hx]
  have hle0 : ∀ v : InfinitePlace K, 0 ≤ min 1 (v x) :=
    fun _ ↦ le_min zero_le_one (apply_nonneg _ _)
  have hinf : (∏ v : InfinitePlace K, min 1 (v x) ^ v.mult)
      ≤ ∏ v ∈ Sinf, min 1 (v x) ^ v.mult :=
    Finset.prod_le_prod_of_subset_of_le_one₀ (Finset.subset_univ _)
      (fun v _ ↦ pow_nonneg (hle0 v) _) fun v _ _ ↦ pow_le_one₀ (hle0 v) (min_le_left _ _)
  have hfin : (∏ᶠ v : FinitePlace K, min 1 (v x)) ≤ ∏ v ∈ Sfin, min 1 (v x) :=
    finprod_min_one_le_prod Sfin hx
  exact mul_le_mul hinf hfin (finprod_nonneg fun _ ↦ le_min zero_le_one (apply_nonneg _ _))
    (Finset.prod_nonneg fun v _ ↦ pow_nonneg (hle0 v) _)










 

section OnePlace

variable {F : Type*} [Field F] [NumberField F]

 
theorem InfinitePlace.max_apply_one_le_mulHeight₁ (w : InfinitePlace F) (x : F) :
    max (w x) 1 ≤ mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [mulHeight₁_zero]
  refine max_le ?_ (one_le_mulHeight₁ x)
  have h := prod_apply_le_mulHeight₁ {w} (∅ : Finset (FinitePlace F)) hx
  rw [Finset.prod_singleton, Finset.prod_empty, mul_one] at h
  rcases le_or_gt (w x) 1 with h1 | h1
  · exact le_trans h1 (one_le_mulHeight₁ x)
  · exact le_trans (le_self_pow₀ h1.le InfinitePlace.mult_ne_zero) h

 
theorem FinitePlace.max_apply_one_le_mulHeight₁ (w : FinitePlace F) (x : F) :
    max (w x) 1 ≤ mulHeight₁ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [mulHeight₁_zero]
  refine max_le ?_ (one_le_mulHeight₁ x)
  have h := prod_apply_le_mulHeight₁ (∅ : Finset (InfinitePlace F)) {w} hx
  rwa [Finset.prod_singleton, Finset.prod_empty, one_mul] at h

variable [Algebra K F]


 
theorem max_apply_one_le_mulHeight₁_of_liesOver_infinitePlace (v : InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] (x : F) : max (w x) 1 ≤ mulHeight₁ x := by
  obtain ⟨w', rfl⟩ := exists_infinitePlace_eq_of_liesOver v w
  exact w'.max_apply_one_le_mulHeight₁ x


 
theorem max_apply_one_le_mulHeight₁_of_liesOver_finitePlace (v : FinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] (x : F) : max (w x) 1 ≤ mulHeight₁ x := by
  obtain ⟨P, t, ht0, ht1, hw⟩ := exists_finitePlace_rpow_eq_of_liesOver v w
  refine le_trans ?_ ((FinitePlace.mk P).max_apply_one_le_mulHeight₁ x)
  rw [hw]
  rcases le_or_gt (FinitePlace.mk P x) 1 with h1 | h1
  · rw [max_eq_right (Real.rpow_le_one (apply_nonneg _ _) h1 ht0.le)]
    exact le_max_right _ _
  · refine max_le_max_right 1 ?_
    calc FinitePlace.mk P x ^ t ≤ FinitePlace.mk P x ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1.le ht1
      _ = FinitePlace.mk P x := Real.rpow_one _

end OnePlace

 



 
example {x : K} (hx : x ≠ 0) : (1 : ℝ) ≤ mulHeight₁ x := by
  simpa using prod_apply_le_mulHeight₁ (K := K) ∅ ∅ hx


 
example {x : K} (hx : x ≠ 0) :
    ((∏ v : InfinitePlace K, min 1 (v x) ^ v.mult) * ∏ᶠ v : FinitePlace K, min 1 (v x))
      * mulHeight₁ x = 1 := by
  rw [prod_min_one_apply_eq_inv_mulHeight₁ hx, inv_mul_cancel₀ (mulHeight₁_ne_zero x)]



 
example : ¬ ((mulHeight₁ (0 : K))⁻¹ ≤ (∏ v : InfinitePlace K, v (0 : K) ^ v.mult)
    * ∏ v ∈ (∅ : Finset (FinitePlace K)), v (0 : K)) := by
  obtain ⟨v₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [Finset.prod_eq_zero (Finset.mem_univ v₀) (by simp [zero_pow v₀.mult_ne_zero])]
  simp

end NumberField
end
end BaysSec_111

section BaysSec_112




 









































 

public section

open IsDedekindDomain NumberField

namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]


 
theorem finite_setOf_liesOver_infinitePlace (v : InfinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.1}.Finite := by
  refine Set.Finite.subset (Set.finite_range (fun w' : InfinitePlace F => w'.1)) ?_
  intro w hw
  have : w.LiesOver v.1 := hw
  obtain ⟨w', hw'⟩ := exists_infinitePlace_eq_of_liesOver v w
  exact ⟨w', hw'⟩



 
theorem finite_setOf_liesOver_finitePlace (v : FinitePlace K) :
    {w : AbsoluteValue F ℝ | w.LiesOver v.1}.Finite := by
  have hexp : ∀ P : HeightOneSpectrum (𝓞 F),
      (0 : ℝ) < (((P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) : ℕ) : ℝ))⁻¹ := by
    intro P
    refine inv_pos.mpr ?_
    exact_mod_cast Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K))
      (P.asIdeal.inertiaDeg_pos (𝓞 K))
  set Φ : HeightOneSpectrum (𝓞 F) → AbsoluteValue F ℝ := fun P =>
    AbsoluteValue.nonarchRpow (FinitePlace.isNonarchimedean_mk P) (hexp P) with hΦ
  set S : Set (HeightOneSpectrum (𝓞 F)) :=
    {P | P.asIdeal.LiesOver v.maximalIdeal.asIdeal} with hS
  have hSfin : S.Finite := by
    refine Set.Finite.subset
      ((Algebra.QuasiFinite.finite_primesOver (S := 𝓞 F) v.maximalIdeal.asIdeal).preimage
        (Function.Injective.injOn HeightOneSpectrum.asIdeal_injective)) ?_
    exact fun P hP => ⟨P.isPrime, hP⟩
  refine Set.Finite.subset (hSfin.image Φ) ?_
  intro w hw
  have : w.LiesOver v.1 := hw
  obtain ⟨P, hover, hPt⟩ := exists_finitePlace_rpow_inv_eq_of_liesOver (K := K) v w
  exact ⟨P, hover, (AbsoluteValue.ext fun y => (hPt y).symm)⟩


 
theorem finite_nonempty_setOf_liesOver (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) :
    {w : AbsoluteValue F ℝ | w.LiesOver v}.Finite ∧
      {w : AbsoluteValue F ℝ | w.LiesOver v}.Nonempty := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    refine ⟨finite_setOf_liesOver_infinitePlace v', ?_⟩
    obtain ⟨w, hw⟩ := exists_liesOver_infinitePlace (F := F) v'
    exact ⟨w.1, hw⟩
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact ⟨finite_setOf_liesOver_finitePlace v', exists_liesOver_finitePlace (F := F) v'⟩


 
theorem InfinitePlace.val_ne_finitePlace_val (v : InfinitePlace K) (u : FinitePlace K) :
    v.1 ≠ u.1 := by
  intro hcon
  have h1 : v.1 (((2 : ℕ) : K)) = 2 := by
    rw [← NumberField.InfinitePlace.coe_apply, NumberField.InfinitePlace.map_natCast]
    norm_num
  have h2 : u.1 (((2 : ℕ) : K)) ≤ 1 := by
    rw [← NumberField.FinitePlace.coe_apply,
      show (((2 : ℕ) : K)) = (((2 : ℤ) : K)) by push_cast; ring]
    exact NumberField.FinitePlace.apply_intCast_le_one u 2
  rw [hcon] at h1
  linarith

 
theorem isNonarchimedean_iff_isFinitePlace (v : AbsoluteValue K ℝ)
    (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ) [w.LiesOver v] :
    IsNonarchimedean (w : F → ℝ) ↔ IsFinitePlace v := by
  refine ⟨fun hna => ?_, fun h => ?_⟩
  · rcases hv with h | h
    · exfalso
      obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
      obtain ⟨φ, hφ⟩ := isInfinitePlace_of_liesOver v' w
      have h2 : w ((1 : F) + 1) = 2 := by
        rw [← hφ, place_apply]
        rw [show ((1 : F) + 1) = ((2 : ℕ) : F) by push_cast; ring, map_natCast]
        norm_num
      have h1 : w (1 : F) = 1 := w.map_one
      have := hna (1 : F) 1
      rw [h2, h1] at this
      norm_num at this
    · exact h
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    exact isNonarchimedean_of_liesOver_finitePlace v' w


 
theorem exists_liesOver_of_liesOver {F' : Type*} [Field F'] [NumberField F'] [Algebra F F']
    (v : AbsoluteValue K ℝ) (hv : IsInfinitePlace v ∨ IsFinitePlace v) (w : AbsoluteValue F ℝ)
    [w.LiesOver v] : ∃ w' : AbsoluteValue F' ℝ, w'.LiesOver w := by
  rcases hv with h | h
  · obtain ⟨v', rfl⟩ := (isInfinitePlace_iff v).mp h
    obtain ⟨w'', hw''⟩ := exists_infinitePlace_eq_of_liesOver v' w
    obtain ⟨u, hu⟩ := exists_liesOver_infinitePlace (F := F') w''
    exact ⟨u.1, hw'' ▸ hu⟩
  · obtain ⟨v', rfl⟩ := (isFinitePlace_iff v).mp h
    obtain ⟨P, t, ht, -, hPt⟩ := exists_finitePlace_rpow_eq_of_liesOver (K := K) v' w
    obtain ⟨w', hw'⟩ := exists_apply_algebraMap_eq_mk_rpow (F := F') P ht
    refine ⟨w', ⟨AbsoluteValue.ext fun u => ?_⟩⟩
    rw [show (w'.under F) u = w' (algebraMap F F' u) from rfl, hw' u, ← hPt u]

end NumberField

section Examples

 

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

 
example (v w : AbsoluteValue K ℝ) [w.LiesOver v] : w = v := by
  have h := AbsoluteValue.LiesOver.under_eq w v
  refine AbsoluteValue.ext fun x => ?_
  rw [← h]
  rfl




 
example (v : FinitePlace K) (P : HeightOneSpectrum (𝓞 F))
    [P.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    (h : P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) ≠ 1) :
    ¬ (FinitePlace.mk P).1.LiesOver v.1 := by
  intro hlo
  obtain ⟨z, hzmem, hz0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
  have hzK0 : ((z : 𝓞 K) : K) ≠ 0 := fun hh => hz0 (by exact_mod_cast hh)
  have hb0 : 0 < FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) := FinitePlace.pos_iff.mpr hzK0
  have hb1 : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) < 1 :=
    (FinitePlace.mk_lt_one_iff_mem _ z).mpr hzmem
  have hef : 0 < P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) :=
    Nat.mul_pos (P.asIdeal.ramificationIdx_pos (𝓞 K)) (P.asIdeal.inertiaDeg_pos (𝓞 K))
  have key : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^
      (P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K))
      = FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) := by
    have hloapp : ((FinitePlace.mk P).1) (algebraMap K F ((z : 𝓞 K) : K))
        = v.1 ((z : 𝓞 K) : K) := AbsoluteValue.apply_algebraMap_of_liesOver (v := v.1) _ _
    rw [← FinitePlace.mk_algebraMap v.maximalIdeal P ((z : 𝓞 K) : K),
      FinitePlace.mk_maximalIdeal]
    exact hloapp
  have hlt : FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^
      (P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K))
      < FinitePlace.mk v.maximalIdeal ((z : 𝓞 K) : K) ^ 1 :=
    pow_lt_pow_right_of_lt_one₀ hb0 hb1 (by omega)
  rw [key, pow_one] at hlt
  exact lt_irrefl _ hlt


 
example (v : FinitePlace K) (P : HeightOneSpectrum (𝓞 F))
    [P.asIdeal.LiesOver v.maximalIdeal.asIdeal]
    (h : P.asIdeal.ramificationIdx (𝓞 K) * P.asIdeal.inertiaDeg (𝓞 K) = 1) :
    (FinitePlace.mk P).1.LiesOver v.1 := by
  refine ⟨AbsoluteValue.ext fun u => ?_⟩
  rw [show ((FinitePlace.mk P).1.under K) u = FinitePlace.mk P (algebraMap K F u) from rfl,
    FinitePlace.mk_algebraMap v.maximalIdeal P u, h, pow_one, FinitePlace.mk_maximalIdeal]
  rfl


 
example (v : InfinitePlace K) (w : AbsoluteValue F ℝ) [w.LiesOver v.1] : w ((1 : F) + 1) = 2 := by
  obtain ⟨φ, hφ⟩ := isInfinitePlace_of_liesOver v w
  rw [← hφ, place_apply, show ((1 : F) + 1) = ((2 : ℕ) : F) by push_cast; ring, map_natCast]
  norm_num

end Examples
end
end BaysSec_112

section BaysSec_113




 











































 

 public section

open NumberField Height

namespace Rat

 
theorem exists_prime_rpow_padic_eq (v : FinitePlace ℚ) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, ∃ c : ℝ, 0 < c ∧ ∀ x : ℚ, v x ^ c = AbsoluteValue.padic p x := by
  have hbdd : ∀ n : ℕ, v.1 (n : ℚ) ≤ 1 := fun n ↦ by
    rw [← NumberField.FinitePlace.coe_apply]
    simpa using NumberField.FinitePlace.apply_intCast_le_one v (n : ℤ)
  have hnt : v.1.IsNontrivial := by
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.maximalIdeal.ne_bot
    refine ⟨((y : 𝓞 ℚ) : ℚ), ?_, ?_⟩
    · exact_mod_cast fun h ↦ hy0 (by exact_mod_cast h)
    · have h1 : NumberField.FinitePlace.mk v.maximalIdeal ((y : 𝓞 ℚ) : ℚ) < 1 :=
        (NumberField.FinitePlace.mk_lt_one_iff_mem v.maximalIdeal y).mpr hy
      rw [NumberField.FinitePlace.mk_maximalIdeal] at h1
      exact ne_of_lt h1
  obtain ⟨p, ⟨hp, heq⟩, -⟩ := AbsoluteValue.equiv_padic_of_bounded hnt hbdd
  obtain ⟨c, hc, hfun⟩ := AbsoluteValue.isEquiv_iff_exists_rpow_eq.mp heq
  exact ⟨p, hp, c, hc, fun x ↦ congrFun hfun x⟩


 
end Rat
end
section BaysRootTmp_113_80
open Rat
open NumberField Height
theorem NumberField.FinitePlace.eq_of_lt_one_iff {F : Type*} [Field F] [NumberField F]
    {v w : FinitePlace F} (h : ∀ y : F, v y < 1 ↔ w y < 1) : v = w := by
  refine NumberField.FinitePlace.maximalIdeal_injective ?_
  refine IsDedekindDomain.HeightOneSpectrum.ext (SetLike.ext fun y ↦ ?_)
  rw [← NumberField.FinitePlace.mk_lt_one_iff_mem, ← NumberField.FinitePlace.mk_lt_one_iff_mem,
    NumberField.FinitePlace.mk_maximalIdeal, NumberField.FinitePlace.mk_maximalIdeal]
  exact h _

 
end BaysRootTmp_113_80
section
open NumberField Height
namespace Rat

theorem finitePlace_eq_of_rpow_padic_eq {v w : FinitePlace ℚ} {p : ℕ} [Fact p.Prime] {c c' : ℝ}
    (hc : 0 < c) (hc' : 0 < c') (hv : ∀ x : ℚ, v x ^ c = AbsoluteValue.padic p x)
    (hw : ∀ x : ℚ, w x ^ c' = AbsoluteValue.padic p x) : v = w := by
  refine NumberField.FinitePlace.eq_of_lt_one_iff fun y ↦ ?_
  have h1 : v y < 1 ↔ AbsoluteValue.padic p y < 1 := by
    rw [← hv y]
    exact (Real.rpow_lt_one_iff' (by positivity) hc).symm
  have h2 : w y < 1 ↔ AbsoluteValue.padic p y < 1 := by
    rw [← hw y]
    exact (Real.rpow_lt_one_iff' (by positivity) hc').symm
  rw [h1, h2]


 
theorem exists_prime_padic_eq (v : FinitePlace ℚ) :
    ∃ p : ℕ, ∃ _ : Fact p.Prime, v.1 = AbsoluteValue.padic p := by
  obtain ⟨p, hp, c, hc, hv⟩ := exists_prime_rpow_padic_eq v
  refine ⟨p, hp, ?_⟩
  have : NeZero p := ⟨hp.out.ne_zero⟩
  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.out.two_le
  
  have hother : ∀ w : FinitePlace ℚ, w ≠ v → max (w ((p : ℚ)⁻¹)) 1 = 1 := by
    intro w hwv
    obtain ⟨q, hq, c', hc', hw⟩ := exists_prime_rpow_padic_eq w
    have hqp : q ≠ p := by
      rintro rfl
      exact hwv (finitePlace_eq_of_rpow_padic_eq hc' hc hw hv)
    have hwp : w ((p : ℚ)) = 1 := by
      have h1 : w ((p : ℚ)) ^ c' = 1 := by
        rw [hw]
        have : padicNorm q (p : ℚ) = 1 := by
          rw [show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.nat_eq_one_iff]
          exact fun hdvd ↦ hqp ((Nat.prime_dvd_prime_iff_eq hq.out hp.out).mp hdvd)
        simp [Rat.AbsoluteValue.padic_eq_padicNorm, this]
      have h0 : 0 ≤ w ((p : ℚ)) := by positivity
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact absurd h1 (ne_of_lt (Real.rpow_lt_one h0 hlt hc'))
      · exact absurd h1 (ne_of_gt (Real.one_lt_rpow hgt hc'))
    have hinv : w ((p : ℚ)⁻¹) = 1 := by
      rw [NumberField.FinitePlace.coe_apply, map_inv₀, ← NumberField.FinitePlace.coe_apply, hwp,
        inv_one]
    rw [hinv, max_self]
  have hheight : mulHeight₁ ((p : ℚ)⁻¹) = (p : ℝ) := by
    rw [Height.mulHeight₁_inv, show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num,
      Rat.mulHeight₁_natCast]
  rw [NumberField.mulHeight₁_eq] at hheight
  have harch : (∏ u : InfinitePlace ℚ, max (u ((p : ℚ)⁻¹)) 1 ^ u.mult) = 1 := by
    refine Finset.prod_eq_one fun u _ ↦ ?_
    have hone : max (u ((p : ℚ)⁻¹)) 1 = 1 := by
      rw [Rat.infinitePlace_apply, max_eq_right]
      have hp1 : (1 : ℚ) ≤ (p : ℚ) := by exact_mod_cast hp.out.one_lt.le
      have hq1 : |((p : ℚ))⁻¹| ≤ 1 := by
        rw [abs_of_nonneg (by positivity)]
        rw [inv_le_one₀ (by linarith)]
        exact hp1
      exact_mod_cast hq1
    rw [hone, one_pow]
  rw [harch, one_mul, finprod_eq_single _ v hother] at hheight
  have hvp : v ((p : ℚ)⁻¹) = (p : ℝ) := by
    rcases max_cases (v ((p : ℚ)⁻¹)) 1 with ⟨h, -⟩ | ⟨h, hlt⟩
    · rw [← h]; exact hheight
    · rw [h] at hheight; linarith
  have hvp' : v ((p : ℚ)) = ((p : ℝ))⁻¹ := by
    have h1 : v ((p : ℚ)) * v ((p : ℚ)⁻¹) = 1 := by
      rw [NumberField.FinitePlace.coe_apply, NumberField.FinitePlace.coe_apply, ← map_mul,
        mul_inv_cancel₀ (show ((p : ℚ)) ≠ 0 by exact_mod_cast hp.out.ne_zero), map_one]
    rw [hvp] at h1
    field_simp at h1 ⊢
    linarith
  have hc1 : c = 1 := by
    have h1 : ((p : ℝ))⁻¹ ^ c = ((p : ℝ))⁻¹ := by
      have := hv ((p : ℚ))
      rw [hvp'] at this
      rw [this, Rat.AbsoluteValue.padic_eq_padicNorm,
        show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
      push_cast
      ring
    have hne : ((p : ℝ))⁻¹ ≠ 1 := by
      intro h
      rw [inv_eq_one] at h
      linarith
    have h2 : ((p : ℝ))⁻¹ ^ c = ((p : ℝ))⁻¹ ^ (1 : ℝ) := by rw [Real.rpow_one]; exact h1
    exact (Real.rpow_right_inj (by positivity) hne).mp h2
  refine AbsoluteValue.ext fun x ↦ ?_
  have := hv x
  rw [hc1, Real.rpow_one] at this
  rw [← this, NumberField.FinitePlace.coe_apply]


 
theorem exists_finitePlace_val_eq_padic (p : ℕ) [Fact p.Prime] :
    ∃ v : FinitePlace ℚ, v.1 = AbsoluteValue.padic p := by
  have hp0 : ((p : ℚ)) ≠ 0 := by exact_mod_cast (Fact.out (p := p.Prime)).ne_zero
  have hna : IsNonarchimedean ((AbsoluteValue.padic p : AbsoluteValue ℚ ℝ) : ℚ → ℝ) := by
    intro x y
    simpa [Rat.AbsoluteValue.padic_eq_padicNorm] using
      (show ((padicNorm p (x + y) : ℚ) : ℝ) ≤ ((max (padicNorm p x) (padicNorm p y) : ℚ) : ℝ) by
        exact_mod_cast padicNorm.nonarchimedean (p := p))
  have hle : ∀ y : 𝓞 ℚ, AbsoluteValue.padic p ((y : ℚ)) ≤ 1 := fun y ↦ by
    have hy : ((y : ℚ)) = ((Rat.ringOfIntegersEquiv y : ℤ) : ℚ) :=
      (Rat.ringOfIntegersEquiv_apply_coe y).symm
    rw [hy]
    exact AbsoluteValue.padic_le_one p _
  have hnt : ∃ y : 𝓞 ℚ, y ≠ 0 ∧ AbsoluteValue.padic p ((y : ℚ)) < 1 := by
    refine ⟨Rat.ringOfIntegersEquiv.symm (p : ℤ), ?_, ?_⟩
    · simpa using fun h ↦ (Fact.out (p := p.Prime)).ne_zero (by exact_mod_cast h)
    · rw [Rat.ringOfIntegersEquiv_symm_apply_coe]
      simpa [Rat.AbsoluteValue.padic_eq_padicNorm] using
        (show ((padicNorm p ((p : ℤ) : ℚ) : ℚ) : ℝ) < 1 by
          rw [show (((p : ℤ) : ℚ)) = ((p : ℕ) : ℚ) by push_cast; ring]
          exact_mod_cast padicNorm.padicNorm_p_lt_one_of_prime (p := p))
  obtain ⟨P, t, ht, hPt⟩ := AbsoluteValue.exists_heightOneSpectrum_rpow_eq hna hle hnt
  obtain ⟨q, hq, hqv⟩ := exists_prime_padic_eq (NumberField.FinitePlace.mk P)
  have hkey : ∀ x : ℚ, AbsoluteValue.padic p x = AbsoluteValue.padic q x ^ t := fun x ↦ by
    rw [hPt x, ← hqv, NumberField.FinitePlace.coe_apply]
  have hqp : q = p := by
    have h1 : AbsoluteValue.padic q ((p : ℚ)) ^ t = ((p : ℝ))⁻¹ := by
      rw [← hkey, Rat.AbsoluteValue.padic_eq_padicNorm,
        show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
      push_cast
      ring
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Fact.out (p := p.Prime)).two_le
    have hlt : AbsoluteValue.padic q ((p : ℚ)) < 1 := by
      by_contra hcon
      push Not at hcon
      have : (1 : ℝ) ≤ AbsoluteValue.padic q ((p : ℚ)) ^ t := Real.one_le_rpow hcon ht.le
      rw [h1] at this
      rw [le_inv_comm₀ (by norm_num) (by linarith)] at this
      linarith
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, show ((p : ℚ)) = ((p : ℕ) : ℚ) by norm_num] at hlt
    have hdvd : q ∣ p := by
      by_contra hcon
      rw [show ((1 : ℝ)) = ((1 : ℚ) : ℝ) by norm_num, Rat.cast_lt] at hlt
      exact absurd ((padicNorm.nat_eq_one_iff (p := q) p).mpr hcon) (ne_of_lt hlt)
    exact (Nat.prime_dvd_prime_iff_eq hq.out (Fact.out (p := p.Prime))).mp hdvd
  subst hqp
  have ht1 : t = 1 := by
    have hp2 : (2 : ℝ) ≤ (q : ℝ) := by exact_mod_cast (Fact.out (p := q.Prime)).two_le
    have h1 : ((q : ℝ))⁻¹ ^ t = ((q : ℝ))⁻¹ ^ (1 : ℝ) := by
      rw [Real.rpow_one]
      have := hkey ((q : ℚ))
      rw [Rat.AbsoluteValue.padic_eq_padicNorm, show ((q : ℚ)) = ((q : ℕ) : ℚ) by norm_num,
        padicNorm.padicNorm_p_of_prime] at this
      push_cast at this
      rw [← this]
    have hne : ((q : ℝ))⁻¹ ≠ 1 := by
      intro h
      rw [inv_eq_one] at h
      linarith
    exact (Real.rpow_right_inj (by positivity) hne).mp h1
  subst ht1
  exact ⟨NumberField.FinitePlace.mk P, by simpa using hqv⟩

end Rat

 
instance Nat.Primes.instFactPrime (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

namespace Rat

 
noncomputable def finitePlace (p : Nat.Primes) : FinitePlace ℚ :=
  (exists_finitePlace_val_eq_padic (p : ℕ)).choose

@[simp] theorem finitePlace_val (p : Nat.Primes) :
    (finitePlace p).1 = AbsoluteValue.padic (p : ℕ) :=
  (exists_finitePlace_val_eq_padic (p : ℕ)).choose_spec

theorem finitePlace_apply (p : Nat.Primes) (x : ℚ) :
    finitePlace p x = ((padicNorm (p : ℕ) x : ℚ) : ℝ) := by
  rw [NumberField.FinitePlace.coe_apply, finitePlace_val]
  rfl

theorem finitePlace_injective : Function.Injective finitePlace := by
  intro p q hpq
  by_contra hne
  have hpq' : AbsoluteValue.padic (p : ℕ) = AbsoluteValue.padic (q : ℕ) := by
    rw [← finitePlace_val p, ← finitePlace_val q, hpq]
  have h1 : padicNorm (p : ℕ) ((p : ℕ) : ℚ) = padicNorm (q : ℕ) ((p : ℕ) : ℚ) := by
    have h := congrFun (congrArg (fun v : AbsoluteValue ℚ ℝ ↦ (v : ℚ → ℝ)) hpq') ((p : ℕ) : ℚ)
    simp only [Rat.AbsoluteValue.padic_eq_padicNorm] at h
    exact_mod_cast h
  rw [padicNorm.padicNorm_p_of_prime,
    (padicNorm.nat_eq_one_iff (p := (q : ℕ)) (p : ℕ)).mpr
      (fun hdvd ↦ hne (Subtype.ext ((Nat.prime_dvd_prime_iff_eq q.2 p.2).mp hdvd).symm))] at h1
  have hp2 : (2 : ℚ) ≤ ((p : ℕ) : ℚ) := by exact_mod_cast p.2.two_le
  rw [inv_eq_one] at h1
  linarith


 
theorem infinitePlace_val_ne_padic (p : Nat.Primes) :
    Rat.infinitePlace.1 ≠ AbsoluteValue.padic (p : ℕ) := by
  intro hcon
  have h1 : Rat.infinitePlace.1 ((p : ℕ) : ℚ) = ((p : ℕ) : ℝ) := by
    rw [← NumberField.InfinitePlace.coe_apply, Rat.infinitePlace_apply,
      abs_of_nonneg (by positivity)]
    push_cast
    ring
  have h2 : AbsoluteValue.padic (p : ℕ) ((p : ℕ) : ℚ) = (((p : ℕ) : ℝ))⁻¹ := by
    rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.padicNorm_p_of_prime]
    push_cast
    ring
  rw [hcon, h2] at h1
  have hp2 : (2 : ℝ) ≤ ((p : ℕ) : ℝ) := by exact_mod_cast p.2.two_le
  have : ((p : ℕ) : ℝ)⁻¹ ≤ 1 := by
    rw [inv_le_one₀ (by linarith)]
    linarith
  linarith


 
theorem min_one_padicNorm (p : Nat.Primes) (β : ℚ) :
    min 1 (padicNorm (p : ℕ) β) = padicNorm (p : ℕ) β.num := by
  have hden0 : ((β.den : ℚ)) ≠ 0 := by exact_mod_cast β.den_nz
  have hβ : β = ((β.num : ℚ)) / ((β.den : ℚ)) := (Rat.num_div_den β).symm
  by_cases hd : (p : ℕ) ∣ β.den
  · have hnum : ¬ ((p : ℕ) : ℤ) ∣ β.num := by
      intro hcon
      have h1 : (p : ℕ) ∣ β.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hcon)
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 β.reduced) hd
      exact p.2.ne_one this
    have h1 : padicNorm (p : ℕ) ((β.num : ℚ)) = 1 := (padicNorm.int_eq_one_iff _).mpr hnum
    have h2 : (0 : ℚ) < padicNorm (p : ℕ) ((β.den : ℚ)) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hden0))
    have h3 : padicNorm (p : ℕ) ((β.den : ℚ)) ≤ 1 := padicNorm.of_nat _
    conv_lhs => rw [hβ]
    rw [padicNorm.div, h1]
    refine min_eq_left ?_
    rw [le_div_iff₀ h2]
    linarith
  · have h1 : padicNorm (p : ℕ) ((β.den : ℚ)) = 1 := (padicNorm.nat_eq_one_iff _).mpr hd
    conv_lhs => rw [hβ]
    rw [padicNorm.div, h1, div_one]
    exact min_eq_right (padicNorm.of_int _)

 
theorem max_one_padicNorm_inv (p : Nat.Primes) (β : ℚ) :
    (max 1 (padicNorm (p : ℕ) β))⁻¹ = padicNorm (p : ℕ) β.den := by
  have hden0 : ((β.den : ℚ)) ≠ 0 := by exact_mod_cast β.den_nz
  have hβ : β = ((β.num : ℚ)) / ((β.den : ℚ)) := (Rat.num_div_den β).symm
  by_cases hd : (p : ℕ) ∣ β.den
  · have hnum : ¬ ((p : ℕ) : ℤ) ∣ β.num := by
      intro hcon
      have h1 : (p : ℕ) ∣ β.num.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hcon)
      have := Nat.Coprime.eq_one_of_dvd (Nat.Coprime.coprime_dvd_left h1 β.reduced) hd
      exact p.2.ne_one this
    have h1 : padicNorm (p : ℕ) ((β.num : ℚ)) = 1 := (padicNorm.int_eq_one_iff _).mpr hnum
    have h2 : (0 : ℚ) < padicNorm (p : ℕ) ((β.den : ℚ)) :=
      lt_of_le_of_ne (padicNorm.nonneg _) (Ne.symm (padicNorm.ne_zero hden0))
    have h3 : padicNorm (p : ℕ) ((β.den : ℚ)) ≤ 1 := padicNorm.of_nat _
    conv_lhs => rw [hβ]
    rw [padicNorm.div, h1]
    rw [max_eq_right (by rw [le_div_iff₀ h2]; linarith), one_div, inv_inv]
  · have h1 : padicNorm (p : ℕ) ((β.den : ℚ)) = 1 := (padicNorm.nat_eq_one_iff _).mpr hd
    conv_lhs => rw [hβ]
    rw [padicNorm.div, h1, div_one, max_eq_left (padicNorm.of_int _), inv_one]

 
theorem min_one_padic_apply (p : Nat.Primes) (β : ℚ) :
    min 1 (AbsoluteValue.padic (p : ℕ) β) = ((padicNorm (p : ℕ) β.num : ℚ) : ℝ) := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, ← min_one_padicNorm p β]
  push_cast
  ring_nf

 
theorem max_one_padic_apply_inv (p : Nat.Primes) (β : ℚ) :
    (max 1 (AbsoluteValue.padic (p : ℕ) β))⁻¹ = ((padicNorm (p : ℕ) β.den : ℚ) : ℝ) := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, ← max_one_padicNorm_inv p β]
  push_cast
  ring_nf

 

private theorem bp113_padic_two_half : AbsoluteValue.padic 2 (1 / 2 : ℚ) = 2 := by
  rw [Rat.AbsoluteValue.padic_eq_padicNorm, padicNorm.div, padicNorm.one,
    show ((2 : ℚ)) = ((2 : ℕ) : ℚ) by norm_num, padicNorm.padicNorm_p_of_prime]
  norm_num


 
example (p : Nat.Primes) (hp : (p : ℕ) = 2) : Rat.finitePlace p (1 / 2 : ℚ) = 2 := by
  rw [Rat.finitePlace_apply, hp]
  have h := bp113_padic_two_half
  rw [Rat.AbsoluteValue.padic_eq_padicNorm] at h
  rw [h]




 
example : min 1 (AbsoluteValue.padic 2 (1 / 2 : ℚ)) = 1 ∧
    (max 1 (AbsoluteValue.padic 2 (1 / 2 : ℚ)))⁻¹ = 1 / 2 := by
  rw [bp113_padic_two_half]
  norm_num


 
example : ¬ ∃ p : Nat.Primes, Rat.infinitePlace.1 = AbsoluteValue.padic (p : ℕ) := by
  rintro ⟨p, hp⟩
  exact Rat.infinitePlace_val_ne_padic p hp


end Rat

end
end BaysSec_113

section BaysSec_114





















 

open Polynomial

namespace Matveev.Baker

 

 
theorem norm_coeff_prod_X_sub_C_le (s : Multiset ℂ) (n : ℕ) :
    ‖((s.map fun a ↦ X - C a).prod).coeff n‖ ≤ (s.map fun a ↦ 1 + ‖a‖).prod := by
  induction s using Multiset.induction_on generalizing n with
  | empty =>
    simp only [Multiset.map_zero, Multiset.prod_zero, coeff_one]
    split_ifs <;> simp
  | cons a s ih =>
    have hprod : 0 ≤ (s.map fun a ↦ 1 + ‖a‖).prod :=
      Multiset.prod_nonneg fun x hx ↦ by
        obtain ⟨b, -, rfl⟩ := Multiset.mem_map.mp hx; positivity
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, sub_mul,
      coeff_sub, coeff_C_mul]
    cases n with
    | zero =>
      rw [coeff_X_mul_zero, zero_sub, norm_neg, norm_mul]
      nlinarith [ih 0, norm_nonneg a, norm_nonneg ((s.map fun a ↦ X - C a).prod.coeff 0)]
    | succ n =>
      rw [coeff_X_mul]
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul]
      nlinarith [ih n, ih (n + 1), norm_nonneg a]


 
theorem eval_iterate_derivative_prod_X_sub_C_eq_zero (s : Multiset ℂ) {a : ℂ} {m : ℕ}
    (hm : m < s.count a) : (derivative^[m] ((s.map fun b ↦ X - C b).prod)).eval a = 0 := by
  classical
  refine isRoot_iterate_derivative_of_lt_rootMultiplicity ?_
  rwa [← count_roots, roots_multiset_prod_X_sub_C]

 
theorem eval_iterate_derivative_X_sub_C_pow_mul (a : ℂ) (m : ℕ) :
    ∀ g : ℂ[X], (derivative^[m] ((X - C a) ^ m * g)).eval a = m.factorial * g.eval a := by
  induction m with
  | zero => intro g; simp
  | succ m ih =>
    intro g
    have hd : derivative ((X - C a) ^ (m + 1) * g) =
        (X - C a) ^ m * (C ((m + 1 : ℕ) : ℂ) * g + (X - C a) * derivative g) := by
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
        mul_one, Nat.add_sub_cancel]
      ring
    rw [Function.iterate_succ_apply, hd, ih]
    simp [Nat.factorial_succ]
    ring

 

 
theorem eval_Q_zero (c : ℂ) (k n : ℕ) :
    (Q c k n).eval 0 = (derivative^[k] (X ^ n : ℂ[X])).eval c := by
  rw [eval_Q, iterate_derivative_X_pow_eq_natCast_mul, eval_mul, eval_pow, eval_X, eval_natCast]
  rcases le_or_gt k n with hkn | hkn
  · rw [Finset.sum_eq_single k]
    · rw [Nat.sub_self, pow_zero, mul_one, Nat.descFactorial_self,
        Nat.descFactorial_eq_factorial_mul_choose]
      push_cast; ring
    · intro μ _ hμ
      rcases lt_or_gt_of_ne hμ with h | h
      · rw [zero_pow (by omega), mul_zero]
      · rw [Nat.descFactorial_eq_zero_iff_lt.mpr h]; simp
    · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
  · rw [Nat.descFactorial_eq_zero_iff_lt.mpr hkn, Nat.cast_zero, zero_mul]
    refine Finset.sum_eq_zero fun μ hμ ↦ ?_
    have hμ' : μ ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hμ)
    rw [zero_pow (by omega), mul_zero]


 
theorem iteratedDeriv_sum_pow_mul_exp {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ)
    (c : ι → ℂ) : ∀ n, iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) =
      fun z ↦ ∑ i ∈ S, p i * ((Q (c i) (k i) n).eval z * Complex.exp (z * c i)) := by
  intro n
  induction n with
  | zero =>
    rw [iteratedDeriv_zero]
    funext z
    simp [Q]
  | succ n ih =>
    rw [iteratedDeriv_succ, ih]
    funext z
    have h : ∀ i ∈ S, HasDerivAt (fun z ↦ p i * ((Q (c i) (k i) n).eval z * Complex.exp (z * c i)))
        (p i * ((Q (c i) (k i) (n + 1)).eval z * Complex.exp (z * c i))) z := fun i _ ↦ by
      have h1 := (Q (c i) (k i) n).hasDerivAt z
      have h2 : HasDerivAt (fun z ↦ Complex.exp (z * c i))
          (Complex.exp (z * c i) * (1 * c i)) z := ((hasDerivAt_id z).mul_const (c i)).cexp
      refine ((h1.mul h2).const_mul (p i)).congr_deriv ?_
      simp only [Q, eval_add, eval_mul, eval_C]
      ring
    exact (HasDerivAt.fun_sum h).deriv


 
theorem sum_coeff_iteratedDeriv {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ)
    (c : ι → ℂ) (W : ℂ[X]) :
    ∑ n ∈ Finset.range (W.natDegree + 1), W.coeff n *
        iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) 0 =
      ∑ i ∈ S, p i * (derivative^[k i] W).eval (c i) := by
  simp only [iteratedDeriv_sum_pow_mul_exp, zero_mul, Complex.exp_zero, mul_one, eval_Q_zero,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  conv_rhs => rw [W.as_sum_range_C_mul_X_pow]
  rw [iterate_derivative_sum, eval_finsetSum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [iterate_derivative_C_mul, eval_mul, eval_C]
  ring

 


 
def extractRoots (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) : Multiset ℂ :=
  Multiset.replicate k₀ c₀ + (k₀ + 1) • Ψ.val

 
noncomputable def extractPoly (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) : ℂ[X] :=
  ((extractRoots c₀ k₀ Ψ).map fun a ↦ X - C a).prod

lemma card_extractRoots (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    Multiset.card (extractRoots c₀ k₀ Ψ) = k₀ + (k₀ + 1) * Ψ.card := by
  simp [extractRoots]

lemma natDegree_extractPoly (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    (extractPoly c₀ k₀ Ψ).natDegree = k₀ + (k₀ + 1) * Ψ.card := by
  rw [extractPoly, natDegree_multiset_prod_X_sub_C_eq_card, card_extractRoots]

lemma count_extractRoots_of_mem {c₀ : ℂ} {k₀ : ℕ} {Ψ : Finset ℂ} {ψ : ℂ} (hψ : ψ ∈ Ψ)
    (hne : ψ ≠ c₀) : (extractRoots c₀ k₀ Ψ).count ψ = k₀ + 1 := by
  classical
  simp [extractRoots, Multiset.count_replicate, Ne.symm hne, Multiset.count_nsmul,
    Multiset.count_eq_one_of_mem Ψ.nodup hψ]

lemma count_extractRoots_self (c₀ : ℂ) (k₀ : ℕ) {Ψ : Finset ℂ} (hc₀ : c₀ ∉ Ψ) :
    (extractRoots c₀ k₀ Ψ).count c₀ = k₀ := by
  classical
  rw [extractRoots, Multiset.count_add, Multiset.count_replicate_self, Multiset.count_nsmul,
    Multiset.count_eq_zero_of_notMem (by simpa using hc₀), mul_zero, add_zero]

lemma extractPoly_eq (c₀ : ℂ) (k₀ : ℕ) (Ψ : Finset ℂ) :
    extractPoly c₀ k₀ Ψ = (X - C c₀) ^ k₀ * ((Ψ.val.map fun a ↦ X - C a).prod) ^ (k₀ + 1) := by
  simp [extractPoly, extractRoots, Multiset.map_add, Multiset.prod_add, Multiset.map_replicate,
    Multiset.prod_replicate, Multiset.map_nsmul, Multiset.prod_nsmul]




 
theorem extraction {ι : Type*} (S : Finset ι) (p : ι → ℂ) (k : ι → ℕ) (c : ι → ℂ) {i₀ : ι}
    (hi₀ : i₀ ∈ S) (hk : ∀ i ∈ S, p i ≠ 0 → k i ≤ k i₀)
    (hinj : ∀ i ∈ S, c i = c i₀ → k i = k i₀ → i = i₀) :
    let Ψ := (S.image c).erase (c i₀)
    ∑ n ∈ Finset.range ((extractPoly (c i₀) (k i₀) Ψ).natDegree + 1),
        (extractPoly (c i₀) (k i₀) Ψ).coeff n *
          iteratedDeriv n (fun z ↦ ∑ i ∈ S, p i * (z ^ k i * Complex.exp (z * c i))) 0 =
      p i₀ * (k i₀).factorial * (∏ ψ ∈ Ψ, (c i₀ - ψ)) ^ (k i₀ + 1) := by
  classical
  intro Ψ
  have hc₀ : c i₀ ∉ Ψ := Finset.notMem_erase _ _
  rw [sum_coeff_iteratedDeriv, ← Finset.add_sum_erase S _ hi₀]
  have hrest : ∑ i ∈ S.erase i₀, p i * (derivative^[k i] (extractPoly (c i₀) (k i₀) Ψ)).eval (c i) =
      0 := by
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    obtain ⟨hne, hiS⟩ := Finset.mem_erase.mp hi
    by_cases hp : p i = 0
    · rw [hp, zero_mul]
    have hki := hk i hiS hp
    rw [extractPoly, eval_iterate_derivative_prod_X_sub_C_eq_zero, mul_zero]
    by_cases hc : c i = c i₀
    · rw [hc, count_extractRoots_self _ _ hc₀]
      rcases lt_or_eq_of_le hki with h | h
      · exact h
      · exact absurd (hinj i hiS hc h) hne
    · rw [count_extractRoots_of_mem (Finset.mem_erase.mpr ⟨hc, Finset.mem_image_of_mem c hiS⟩) hc]
      omega
  rw [hrest, add_zero, extractPoly_eq, eval_iterate_derivative_X_sub_C_pow_mul, eval_pow,
    eval_multiset_prod, Multiset.map_map]
  simp only [Function.comp_def, eval_sub, eval_X, eval_C]
  rw [Finset.prod_eq_multiset_prod]
  ring


 
theorem norm_coeff_extractPoly_le {c₀ : ℂ} {k₀ : ℕ} {Ψ : Finset ℂ} {A : ℝ} (hc₀ : ‖c₀‖ ≤ A)
    (hΨ : ∀ ψ ∈ Ψ, ‖ψ‖ ≤ A) (n : ℕ) :
    ‖(extractPoly c₀ k₀ Ψ).coeff n‖ ≤ (1 + A) ^ (k₀ + (k₀ + 1) * Ψ.card) := by
  refine (norm_coeff_prod_X_sub_C_le _ n).trans ?_
  rw [← card_extractRoots c₀ k₀ Ψ]
  have key : ∀ s : Multiset ℂ, (∀ a ∈ s, ‖a‖ ≤ A) →
      (s.map fun a ↦ 1 + ‖a‖).prod ≤ (1 + A) ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => simp
    | cons a s ih =>
      intro h
      have ha := h a (Multiset.mem_cons_self a s)
      have hs := ih fun b hb ↦ h b (Multiset.mem_cons_of_mem hb)
      have hA : 0 ≤ A := (norm_nonneg a).trans ha
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm]
      exact mul_le_mul hs (by linarith) (by positivity) (pow_nonneg (by linarith) _)
  refine key _ fun a ha ↦ ?_
  rw [extractRoots, Multiset.mem_add, Multiset.mem_nsmul] at ha
  rcases ha with ha | ⟨-, ha⟩
  · rw [Multiset.eq_of_mem_replicate ha]; exact hc₀
  · exact hΨ a ha


 
theorem Data.f_zero_zero {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ) :
    D.f S p 0 0 = fun z ↦ ∑ j ∈ S, p j * (z ^ j.1 * Complex.exp (z * D.W j)) := by
  funext z
  simp [Data.f, Data.term, Data.P, Q]

end Matveev.Baker
end BaysSec_114

section BaysSec_115










 

open Polynomial

namespace Matveev.Baker

 
theorem norm_eval_Q_le (c x : ℂ) (k m : ℕ) {R : ℝ} (hx : ‖x‖ ≤ R) :
    ‖(Q c k m).eval x‖ ≤ ∑ μ ∈ Finset.range (m + 1),
      ((m.choose μ * k.descFactorial μ : ℕ) : ℝ) * ‖c‖ ^ (m - μ) * R ^ (k - μ) := by
  rw [eval_Q]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun μ _ ↦ ?_)
  rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, norm_pow]
  gcongr

namespace Data

variable {N : ℕ} (D : Data N) (S : Finset (Idx N)) (p : Idx N → ℂ)


 
theorem norm_f_le (m₀ : ℕ) (m : Fin N → ℕ) {R : ℝ} {z : ℂ} (hz : ‖z‖ ≤ R) :
    ‖D.f S p m₀ m z‖ ≤ ∑ j ∈ S, ‖p j‖ *
      (∑ μ ∈ Finset.range (m₀ + 1),
        ((m₀.choose μ * j.1.descFactorial μ : ℕ) : ℝ) * ‖D.c j‖ ^ (m₀ - μ) * R ^ (j.1 - μ)) *
      ‖D.P j m‖ * Real.exp (R * ‖D.W j‖) := by
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  rw [term, norm_mul, norm_mul, norm_mul, ← mul_assoc, ← mul_assoc]
  have hexp : ‖Complex.exp (z * D.W j)‖ ≤ Real.exp (R * ‖D.W j‖) :=
    (Complex.norm_exp_le_exp_norm _).trans (Real.exp_le_exp.mpr (by
      rw [norm_mul]; gcongr))
  have hQ := norm_eval_Q_le (D.c j) z j.1 m₀ hz
  have hR0 : 0 ≤ R := (norm_nonneg z).trans hz
  gcongr

end Data

end Matveev.Baker
end BaysSec_115
