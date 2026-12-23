import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_035
import Conjectures.CenterManuscripts.BaysDagger.B_035
import Conjectures.CenterManuscripts.BaysDagger.B_009
import Conjectures.CenterManuscripts.BaysDagger.B_012
import Conjectures.CenterManuscripts.BaysDagger.B_035
import Conjectures.CenterManuscripts.BaysDagger.B_029
import Conjectures.CenterManuscripts.BaysDagger.B_016
import Conjectures.CenterManuscripts.BaysDagger.B_022

section BaysSec_243




 























































 

 public section

open Module NumberField NumberField.mixedEmbedding NumberField.InfinitePlace exteriorPower

open scoped Pointwise

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]

 

variable (K) in
 
noncomputable def unitConst : ℝ :=
  2 ^ finrank ℚ K * √|(discr K : ℝ)|

set_option maxHeartbeats 800000 in
theorem one_le_unitConst : 1 ≤ unitConst K := by
  have hD : (1 : ℝ) ≤ |(discr K : ℝ)| := by exact_mod_cast Int.one_le_abs (discr_ne_zero K)
  exact one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) (Real.one_le_sqrt.2 hD)

open scoped Classical in
 
set_option maxHeartbeats 800000 in
theorem approxConst_proj (Sfin : Finset (FinitePlace K)) :
    approxConst Sfin (fun _ _ ↦ (LinearMap.proj () : Dual K (Unit → K))) =
      2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K /
        ZLattice.covolume (mixedEmbedding.integerLattice K) := by
  have hid : LinearMap.pi (fun _ : Unit ↦ (LinearMap.proj () : Dual K (Unit → K))) =
      LinearMap.id := rfl
  simp [approxConst, hid]




 
set_option maxHeartbeats 800000 in
theorem exists_ne_zero_le_of_unitConst_le {B : InfinitePlace K → ℝ} (hB : ∀ w, 0 < B w)
    (h : unitConst K ≤ ∏ w, B w) :
    ∃ β : K, β ≠ 0 ∧ (∀ v : FinitePlace K, v β ≤ 1) ∧
      ∀ w : InfinitePlace K, w β ^ w.mult ≤ B w := by
  classical
  set L₀ : AbsoluteValue K ℝ → Unit → Dual K (Unit → K) := fun _ _ ↦ LinearMap.proj ()
    with hL₀
  set c : AbsoluteValue K ℝ → Unit → ℝ := fun a _ ↦
    Function.extend (fun w : InfinitePlace K ↦ w.1) (fun w ↦ Real.log (B w) / w.mult) 0 a
    with hc
  have hc' : ∀ (w : InfinitePlace K) i, c w.1 i = Real.log (B w) / w.mult := fun w i ↦
    Subtype.val_injective.extend_apply _ _ _
  set Q := Real.exp 1 with hQ
  have hQ0 : 0 < Q := Real.exp_pos 1
  have hLI : ∀ a, LinearIndependent K (L₀ a) := fun a ↦ linearIndependent_unique_iff.2 fun h0 ↦ by
    have := LinearMap.congr_fun h0 fun _ ↦ 1
    simp [hL₀] at this
  have hw : approxWeight ∅ c = ∑ w, Real.log (B w) := by
    rw [approxWeight, Finset.sum_empty, add_zero]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    simp only [Finset.univ_unique, Finset.sum_singleton, PUnit.default_eq_unit, hc' w ()]
    field_simp [w.mult_pos.ne']
  have hpow : ∀ (w : InfinitePlace K) (a : ℝ), 0 ≤ a → a ≤ Q ^ c w.1 () →
      a ^ w.mult ≤ B w := fun w a ha hle ↦ by
    have hm : (0 : ℝ) < w.mult := by exact_mod_cast w.mult_pos
    rw [hc' w (), hQ, Real.exp_one_rpow] at hle
    calc a ^ w.mult ≤ Real.exp (Real.log (B w) / w.mult) ^ w.mult := pow_le_pow_left₀ ha hle _
      _ = B w := by
          rw [← Real.exp_nat_mul, mul_div_cancel₀ _ hm.ne', Real.exp_log (hB w)]
  have hprod := prod_successiveMinimum_approx_le (Sfin := ∅) (L := L₀) (fun w ↦ hLI w.1)
    (fun v hv ↦ absurd hv (Finset.notMem_empty v)) c hQ0
  simp only [Fintype.card_unit, Finset.range_one, Finset.prod_singleton, mul_one, pow_one,
    Finset.prod_empty] at hprod
  rw [approxConst_proj, hw] at hprod
  have hQB : Q ^ (-∑ w, Real.log (B w)) = (∏ w, B w)⁻¹ := by
    rw [hQ, Real.exp_one_rpow, Real.exp_neg, Real.exp_sum]
    simp only [Real.exp_log (hB _)]
  rw [hQB] at hprod
  have hBpos : 0 < ∏ w, B w := Finset.prod_pos fun w _ ↦ hB w
  have hcov : ZLattice.covolume (mixedEmbedding.integerLattice K) ≤ √|(discr K : ℝ)| := by
    rw [mixedEmbedding.covolume_integerLattice]
    exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (pow_le_one₀ (by norm_num) (by norm_num))
  have hcov0 := ZLattice.covolume_pos (mixedEmbedding.integerLattice K)
  have hpi : (1 : ℝ) ≤
      2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K :=
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two)
      (one_le_pow₀ (by linarith [Real.pi_gt_three]))
  have hRHS : 2 ^ finrank ℚ K /
      (2 ^ InfinitePlace.nrRealPlaces K * Real.pi ^ InfinitePlace.nrComplexPlaces K /
        ZLattice.covolume (mixedEmbedding.integerLattice K)) * (∏ w, B w)⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv, div_le_one hBpos, div_div_eq_mul_div]
    refine (div_le_of_le_mul₀ (by positivity) (zero_le_one.trans one_le_unitConst) ?_).trans h
    rw [unitConst]
    calc 2 ^ finrank ℚ K * ZLattice.covolume (mixedEmbedding.integerLattice K)
        ≤ 2 ^ finrank ℚ K * √|(discr K : ℝ)| := mul_le_mul_of_nonneg_left hcov (by positivity)
      _ ≤ _ := le_mul_of_one_le_right (by positivity) hpi
  have hμ0 := successiveMinimum_nonneg (approxModule ∅ L₀ c Q) (approxBody L₀ c Q) 0
  have hμ : successiveMinimum (approxModule ∅ L₀ c Q) (approxBody L₀ c Q) 0 ≤ 1 :=
    (pow_le_one_iff_of_nonneg hμ0 (finrank_pos (R := ℚ) (M := K)).ne').1 (hprod.trans hRHS)
  rw [successiveMinimum_approx_le_one_iff (fun w ↦ hLI w.1)
    (fun v hv ↦ absurd hv (Finset.notMem_empty v)) c hQ0 (by simp)] at hμ
  obtain ⟨y, hy, hy0⟩ : ∃ y ∈ approxDomain ∅ L₀ c Q, y ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 : approxSpan ∅ L₀ c Q = ⊥ := Submodule.span_eq_bot.2 hcon
    rw [h0, finrank_bot] at hμ
    exact lt_irrefl _ hμ
  exact ⟨y (), fun h0 ↦ hy0 (baysFunext fun _ ↦ h0), fun v ↦ hy.2.2 v (Finset.notMem_empty v) (),
    fun w ↦ hpow w _ (apply_nonneg _ _) (hy.1 w ())⟩


 
set_option maxHeartbeats 800000 in
theorem exists_mult_dvd_finrank : ∃ w₀ : InfinitePlace K, w₀.mult ∣ finrank ℚ K := by
  by_cases h : ∃ w : InfinitePlace K, w.IsReal
  · obtain ⟨w, hw⟩ := h
    exact ⟨w, by simp [InfinitePlace.mult, hw]⟩
  · push Not at h
    obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
    have hm : ∀ w : InfinitePlace K, w.mult = 2 := fun w ↦ by
      simp [InfinitePlace.mult, h w]
    refine ⟨w, ?_⟩
    rw [hm, ← InfinitePlace.sum_mult_eq]
    exact Finset.dvd_sum fun w _ ↦ by rw [hm]




 
set_option maxHeartbeats 800000 in
theorem exists_balance (w₀ : InfinitePlace K) {a : ℕ} (ha : a * w₀.mult = finrank ℚ K) {μ : ℝ}
    (hμ : 0 < μ) :
    ∃ β : K, β ≠ 0 ∧ (∀ v : FinitePlace K, v β ≤ 1) ∧
      (∀ w : InfinitePlace K, w ≠ w₀ → w β * μ ≤ 1) ∧ w₀ β ≤ unitConst K * μ ^ (a - 1) := by
  classical
  set U := unitConst K with hU
  have hU1 : 1 ≤ U := one_le_unitConst
  have hm₀ : 0 < w₀.mult := w₀.mult_pos
  set B : InfinitePlace K → ℝ := fun w ↦
    if w = w₀ then (U * μ ^ (a - 1)) ^ w₀.mult else μ⁻¹ ^ w.mult with hB
  have hBpos : ∀ w, 0 < B w := fun w ↦ by
    simp only [hB]
    split_ifs <;> positivity
  have hsum : ∑ w ∈ Finset.univ.erase w₀, w.mult = (a - 1) * w₀.mult := by
    have h1 := Finset.add_sum_erase Finset.univ (fun w : InfinitePlace K ↦ w.mult)
      (Finset.mem_univ w₀)
    rw [InfinitePlace.sum_mult_eq, ← ha] at h1
    rw [Nat.sub_mul, one_mul]
    omega
  have hprod : ∏ w, B w = U ^ w₀.mult := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ w₀)]
    have h2 : ∏ w ∈ Finset.univ.erase w₀, B w = μ⁻¹ ^ ((a - 1) * w₀.mult) := by
      rw [← hsum, ← Finset.prod_pow_eq_pow_sum]
      exact Finset.prod_congr rfl fun w hw ↦ by
        simp only [hB, Finset.ne_of_mem_erase hw, ↓reduceIte]
    rw [h2]
    simp only [hB, ↓reduceIte]
    rw [pow_mul, ← mul_pow, mul_assoc, ← mul_pow, mul_inv_cancel₀ hμ.ne', one_pow, mul_one]
  obtain ⟨β, hβ0, hβint, hβ⟩ := exists_ne_zero_le_of_unitConst_le hBpos
    (hprod ▸ le_self_pow₀ hU1 hm₀.ne')
  refine ⟨β, hβ0, hβint, fun w hw ↦ ?_, ?_⟩
  · have h := hβ w
    simp only [hB, hw, ↓reduceIte] at h
    have := (pow_le_pow_iff_left₀ (apply_nonneg _ _) (by positivity) w.mult_pos.ne').1 h
    calc w β * μ ≤ μ⁻¹ * μ := mul_le_mul_of_nonneg_right this hμ.le
      _ = 1 := inv_mul_cancel₀ hμ.ne'
  · have h := hβ w₀
    simp only [hB, ↓reduceIte] at h
    exact (pow_le_pow_iff_left₀ (apply_nonneg _ _) (by positivity) hm₀.ne').1 h

 

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem linearIndependent_smul_of_ne_zero {κ V : Type*} [AddCommGroup V] [Module K V]
    {x : κ → V} (hx : LinearIndependent K x) {β : κ → K} (hβ : ∀ j, β j ≠ 0) :
    LinearIndependent K fun j ↦ β j • x j := by
  have := hx.units_smul fun j ↦ Units.mk0 (β j) (hβ j)
  convert this using 1
  funext j
  simp [Units.smul_def]

omit [NumberField K] in
 
set_option maxHeartbeats 800000 in
theorem span_image_smul_of_ne_zero {κ V : Type*} [AddCommGroup V] [Module K V] (x : κ → V)
    {β : κ → K} (hβ : ∀ j, β j ≠ 0) (S : Set κ) :
    Submodule.span K ((fun j ↦ β j • x j) '' S) = Submodule.span K (x '' S) := by
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨j, hj, rfl⟩
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
  · rintro _ ⟨j, hj, rfl⟩
    have h : x j = (β j)⁻¹ • (β j • x j) := by rw [smul_smul, inv_mul_cancel₀ (hβ j), one_smul]
    rw [SetLike.mem_coe, h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)

 

variable {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Classical in



 
noncomputable def wedgeExponentAt (c : AbsoluteValue K ℝ → ι → ℝ) (w₀ : InfinitePlace K) (a : ℕ)
    (π : Fin (Fintype.card ι) ≃ ι) (μ : ℕ → ℝ) (C Q : ℝ) (k p : ℕ) (v : AbsoluteValue K ℝ)
    (T : Set.powersetCard ι p) : ℝ :=
  ∑ t ∈ (T : Finset ι), c v t + if IsNonarchimedean v then 0 else
    Real.logb Q C + if v = w₀.1 then Real.logb Q ((∏ t ∈ (T : Finset ι), μ (π.symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then μ (k - 1) / μ k else 1) * a else 0

section Exponent

variable {c : AbsoluteValue K ℝ → ι → ℝ} {w₀ : InfinitePlace K} {a : ℕ}
  {π : Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q : ℝ} {k p : ℕ}

omit [NumberField K] in
open scoped Classical in
private theorem bp243_rpow_wedgeExponentAt_of_isNonarchimedean (hQ : 0 < Q) {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (T : Set.powersetCard ι p) :
    Q ^ wedgeExponentAt c w₀ a π μ C Q k p v T = ∏ t ∈ (T : Finset ι), Q ^ c v t := by
  simp only [wedgeExponentAt, hv, ↓reduceIte, add_zero]
  exact Real.rpow_sum_of_pos hQ _ _

omit [NumberField K] in
open scoped Classical in
private theorem bp243_rpow_wedgeExponentAt_of_not_isNonarchimedean (hQ : 0 < Q) (hQ1 : Q ≠ 1)
    (hC : 0 < C) {v : AbsoluteValue K ℝ} (hv : ¬ IsNonarchimedean v) (T : Set.powersetCard ι p)
    (hpos : v = w₀.1 → 0 < (∏ t ∈ (T : Finset ι), μ (π.symm t)) *
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then μ (k - 1) / μ k else 1) :
    Q ^ wedgeExponentAt c w₀ a π μ C Q k p v T = (∏ t ∈ (T : Finset ι), Q ^ c v t) *
      (C * if v = w₀.1 then ((∏ t ∈ (T : Finset ι), μ (π.symm t)) *
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then μ (k - 1) / μ k else 1) ^ a
      else 1) := by
  by_cases hw : v = w₀.1
  · have h := hpos hw
    subst hw
    simp only [wedgeExponentAt, hv, ↓reduceIte]
    rw [Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_add hQ, Real.rpow_logb hQ hQ1 hC,
      Real.rpow_mul_natCast hQ.le, Real.rpow_logb hQ hQ1 h]
  · simp only [wedgeExponentAt, hv, hw, ↓reduceIte, add_zero]
    rw [Real.rpow_add hQ, Real.rpow_sum_of_pos hQ, Real.rpow_logb hQ hQ1 hC, mul_one]

end Exponent

variable (K) in

 
noncomputable def pluckerConstAt (N : ℕ) : ℝ :=
  pluckerConst K N * unitConst K ^ N

variable (K ι) in
open scoped Classical in





 
set_option maxHeartbeats 800000 in
theorem exists_plucker_mem_approxDomain_wedgeForms_at : ∃ C : ℝ, 0 < C ∧
    C = pluckerConstAt K (Fintype.card ι) ∧
    ∀ (Sfin : Finset (FinitePlace K)) (L : AbsoluteValue K ℝ → ι → Dual K (ι → K)),
    (∀ w : InfinitePlace K, LinearIndependent K (L w.1)) →
    (∀ v ∈ Sfin, LinearIndependent K (L v.1)) →
    ∀ (c : AbsoluteValue K ℝ → ι → ℝ) (Q : ℝ), 1 < Q →
    ∀ (w₀ : InfinitePlace K) (a : ℕ), a * w₀.mult = finrank ℚ K →
    ∀ (x : Fin (Fintype.card ι) → ι → K), LinearIndependent K x →
    ∀ μ : ℕ → ℝ, MonotoneOn μ (Set.Iio (Fintype.card ι)) →
    (∀ j < Fintype.card ι, 0 < μ j) →
    (∀ j, x j ∈ approxModule Sfin L c Q ∧
      (fun i ↦ mixedEmbedding K (x j i)) ∈ μ j • approxBody L c Q) →
    ∃ β : Fin (Fintype.card ι) → K, (∀ j, β j ≠ 0) ∧
      ∃ ξ : Fin (Fintype.card ι) → Fin (Fintype.card ι) → K,
      (∀ i j, ∀ v : FinitePlace K, v ∉ Sfin → v (ξ i j) ≤ 1) ∧
      ∃ π : Fin (Fintype.card ι) ≃ ι, ∀ k p : ℕ,
        ∀ J : Set.powersetCard (Fin (Fintype.card ι)) p, (∃ j ∈ J, (j : ℕ) < k) →
          plucker p ((fun j ↦ β j • x j + ∑ l ∈ Finset.Iio j, ξ j l • (β l • x l)) ∘
              Set.powersetCard.ofFinEmbEquiv.symm J) ∈
            approxDomain Sfin (fun v ↦ wedgeForms (L v) p)
              (wedgeExponentAt c w₀ a π μ C Q k p) Q := by
  obtain ⟨CE, hCE, hCEeq, hev⟩ := exists_evertse K ι
  set N := Fintype.card ι with hN
  set U := unitConst K with hU
  have hU1 : 1 ≤ U := one_le_unitConst
  refine ⟨N.factorial * max 1 CE ^ N * U ^ N, by positivity,
    by rw [hCEeq, pluckerConstAt, pluckerConst], ?_⟩
  intro Sfin L hLInf hLFin c Q hQ w₀ a ha x hx μ hμm hμp hxm
  classical
  have hQ0 : 0 < Q := by linarith
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  have hw₀na : ¬ IsNonarchimedean w₀.1 := InfinitePlace.not_isNonarchimedean w₀
  have ha1 : 1 ≤ a := by
    rcases Nat.eq_zero_or_pos a with h0 | h0
    · rw [h0, zero_mul] at ha
      exact absurd ha.symm (finrank_pos (R := ℚ) (M := K)).ne'
    · exact h0
  
  choose β hβ0 hβint hβw hβw₀ using fun j : Fin N ↦ exists_balance w₀ ha (hμp j j.2)
  set g : Fin N → ι → K := fun j ↦ β j • x j with hg
  have hgind : LinearIndependent K g := linearIndependent_smul_of_ne_zero hx hβ0
  
  set μ₀ : ℕ → ℝ := fun j ↦ U * μ j ^ a with hμ₀
  have hμ₀m : MonotoneOn μ₀ (Set.Iio N) := fun i hi j hj hij ↦
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (hμp i hi).le (hμm hi hj hij) a) (by positivity)
  have hμ₀p : ∀ j < N, 0 < μ₀ j := fun j hj ↦ by have := hμp j hj; positivity
  set μ' : AbsoluteValue K ℝ → Fin N → ℝ := fun v j ↦ if v = w₀.1 then μ₀ j else 1 with hμ'
  set ν : AbsoluteValue K ℝ → ι → ℝ := fun v i ↦ Q ^ c v i with hν
  have hmono : ∀ v, Monotone (μ' v) := fun v i j hij ↦ by
    by_cases hv : v = w₀.1
    · simp only [hμ', hv, ↓reduceIte]
      exact hμ₀m i.2 j.2 hij
    · simp [hμ', hv]
  have hLg : ∀ (l : Dual K (ι → K)) j, l (g j) = β j * l (x j) := fun l j ↦ by
    simp only [hg, map_smul, smul_eq_mul]
  have hinf : ∀ (w : InfinitePlace K) i j, w (L w.1 i (g j)) ≤ ν w.1 i * μ' w.1 j := by
    intro w i j
    have h := ((mem_smul_approxBody_iff (hμp j j.2)).1 (hxm j).2) w i
    rw [normAtPlace_sum_mixedEmbedding] at h
    rw [hLg, map_mul]
    by_cases hw : w = w₀
    · subst hw
      simp only [hμ', hν, hμ₀, ↓reduceIte]
      calc w (β j) * w (L w.1 i (x j)) ≤ (U * μ j ^ (a - 1)) * (μ j * Q ^ c w.1 i) :=
            mul_le_mul (hβw₀ j) h (apply_nonneg _ _) (by have := hμp j j.2; positivity)
        _ = Q ^ c w.1 i * (U * μ j ^ a) := by
            rw [← Nat.sub_add_cancel ha1, pow_succ, Nat.add_sub_cancel]; ring
    · have hw' : w.1 ≠ w₀.1 := fun h ↦ hw (Subtype.ext h)
      simp only [hμ', hν, hw', ↓reduceIte, mul_one]
      calc w (β j) * w (L w.1 i (x j)) ≤ w (β j) * (μ j * Q ^ c w.1 i) :=
            mul_le_mul_of_nonneg_left h (apply_nonneg _ _)
        _ = (w (β j) * μ j) * Q ^ c w.1 i := by ring
        _ ≤ 1 * Q ^ c w.1 i :=
            mul_le_mul_of_nonneg_right (hβw j w hw) (Real.rpow_pos_of_pos hQ0 _).le
        _ = Q ^ c w.1 i := one_mul _
  have hvw₀ : ∀ v : FinitePlace K, v.1 ≠ w₀.1 := fun v h ↦ hw₀na (h ▸ hna v)
  have hfin : ∀ v ∈ Sfin, ∀ i j, v (L v.1 i (g j)) ≤ ν v.1 i * μ' v.1 j := by
    intro v hv i j
    have h := (hxm j).1.1 v hv i
    rw [abs_of_pos hQ0] at h
    simp only [hμ', hν, hvw₀ v, ↓reduceIte, mul_one]
    rw [hLg, FinitePlace.coe_apply, map_mul, ← FinitePlace.coe_apply, ← FinitePlace.coe_apply]
    calc v (β j) * v (L v.1 i (x j)) ≤ 1 * Q ^ c v.1 i :=
          mul_le_mul (hβint j v) h (apply_nonneg _ _) zero_le_one
      _ = Q ^ c v.1 i := one_mul _
  obtain ⟨ξ, hξ, π, hπinf, hπfin⟩ := hev Sfin L hLInf hLFin g hgind μ' ν hmono
    (fun v i ↦ Real.rpow_pos_of_pos hQ0 _) hinf hfin
  refine ⟨β, hβ0, ξ, hξ, π w₀.1, fun k p J hJ ↦ ?_⟩
  set y := fun j ↦ g j + ∑ l ∈ Finset.Iio j, ξ j l • g l with hy
  change plucker p (y ∘ Set.powersetCard.ofFinEmbEquiv.symm J) ∈ _
  have hpN : p ≤ N := by
    have := Finset.card_le_univ (J : Finset (Fin N))
    rwa [Set.powersetCard.card_eq, Fintype.card_fin] at this
  obtain ⟨j₀, hj₀J, hj₀k⟩ := hJ
  obtain ⟨b₀, -⟩ := (Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem J j₀).2 hj₀J
  have hν0 : ∀ v i, 0 ≤ ν v i := fun v i ↦ (Real.rpow_pos_of_pos hQ0 _).le
  have hC0 : 0 < N.factorial * max 1 CE ^ N * U ^ N := by positivity
  have hEC : (N.factorial : ℝ) * max 1 CE ^ N ≤ N.factorial * max 1 CE ^ N * U ^ N :=
    le_mul_of_one_le_right (by positivity) (one_le_pow₀ hU1)
  
  have hperm : ∀ (T : Set.powersetCard ι p) (σ : Equiv.Perm (Fin p)) (f : ι → ℝ),
      ∏ b, f (Set.powersetCard.ofFinEmbEquiv.symm T (σ b)) = ∏ t ∈ (T : Finset ι), f t :=
    fun T σ f ↦ (Equiv.prod_comp σ fun a ↦ f (Set.powersetCard.ofFinEmbEquiv.symm T a)).trans
      (Set.powersetCard.prod_comp_ofFinEmbEquiv_symm T f)
  refine ⟨fun w T ↦ ?_, fun v hv T ↦ ?_, fun v hv s ↦ ?_⟩
  · 
    set P : Prop := ∀ t ∈ (T : Finset ι), k ≤ ((π w₀.1).symm t : ℕ) with hPdef
    have hμT : 0 < ∏ t ∈ (T : Finset ι), μ ((π w₀.1).symm t) :=
      Finset.prod_pos fun t _ ↦ hμp _ ((π w₀.1).symm t).2
    have hρ : 0 < if P then μ (k - 1) / μ k else 1 := by
      split_ifs with hP
      · obtain ⟨a', -⟩ : ∃ a' : Fin p, True := ⟨⟨0, by have := b₀.2; omega⟩, trivial⟩
        have hk := hP (Set.powersetCard.ofFinEmbEquiv.symm T a')
          ((Set.powersetCard.mem_range_ofFinEmbEquiv_symm_iff_mem T _).1 ⟨a', rfl⟩)
        have hkN := ((π w₀.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T a')).2
        exact div_pos (hμp _ (by omega)) (hμp _ (by omega))
      · exact one_pos
    rw [bp243_rpow_wedgeExponentAt_of_not_isNonarchimedean hQ0 hQ.ne' hC0
      (InfinitePlace.not_isNonarchimedean w) T fun _ ↦ mul_pos hμT hρ]
    have hQT : 0 ≤ ∏ t ∈ (T : Finset ι), Q ^ c w.1 t :=
      Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le
    by_cases hw : w = w₀
    · subst hw
      have hy : ∀ i j, w.1 (L w.1 (π w.1 i) (y j)) ≤ CE * ν w.1 (π w.1 i) * min (μ₀ i) (μ₀ j) := by
        intro i j
        have h := hπinf w i j
        simp only [hμ', ↓reduceIte] at h
        exact h
      refine (apply_wedgeForms_plucker_le w.1 (L w.1) (π w.1) hμ₀m hμ₀p (hν0 w.1) hCE hy J
        ⟨j₀, hj₀J, hj₀k⟩ T).trans ?_
      simp only [↓reduceIte]
      
      have hjump : (if P then μ₀ (k - 1) / μ₀ k else 1) =
          (if P then μ (k - 1) / μ k else 1) ^ a := by
        split_ifs
        · simp only [hμ₀]
          rw [div_pow, mul_div_mul_left _ _ (by positivity : U ≠ 0)]
        · rw [one_pow]
      have hprodT : ∏ t ∈ (T : Finset ι), μ₀ ((π w.1).symm t) =
          U ^ p * (∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) ^ a := by
        simp only [hμ₀]
        rw [Finset.prod_mul_distrib, Finset.prod_const, Set.powersetCard.card_eq,
          Finset.prod_pow]
      rw [hjump, hprodT]
      have hUp : U ^ p ≤ U ^ N := pow_le_pow_right₀ hU1 hpN
      have hX : 0 ≤ ((∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) *
          if P then μ (k - 1) / μ k else 1) ^ a := by positivity
      calc (N.factorial : ℝ) * max 1 CE ^ N * ((∏ t ∈ (T : Finset ι), ν w.1 t) *
            ((if P then μ (k - 1) / μ k else 1) ^ a *
              (U ^ p * (∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) ^ a)))
          = (∏ t ∈ (T : Finset ι), Q ^ c w.1 t) * ((N.factorial * max 1 CE ^ N * U ^ p) *
              ((∏ t ∈ (T : Finset ι), μ ((π w.1).symm t)) *
                if P then μ (k - 1) / μ k else 1) ^ a) := by
            rw [mul_pow]; ring
        _ ≤ _ := by gcongr
    · have hw' : w.1 ≠ w₀.1 := fun h ↦ hw (Subtype.ext h)
      have hy : ∀ i j, w.1 (L w.1 (π w.1 i) (y j)) ≤
          CE * ν w.1 (π w.1 i) * min ((fun _ ↦ (1 : ℝ)) i) ((fun _ ↦ (1 : ℝ)) j) := by
        intro i j
        have h := hπinf w i j
        simp only [hμ', hw', ↓reduceIte] at h
        exact h
      refine (apply_wedgeForms_plucker_le w.1 (L w.1) (π w.1) (μ := fun _ ↦ 1)
        (fun _ _ _ _ _ ↦ le_rfl) (fun _ _ ↦ one_pos) (hν0 w.1) hCE hy J
        ⟨j₀, hj₀J, hj₀k⟩ T).trans ?_
      simp only [hw', ↓reduceIte, div_one, ite_self, Finset.prod_const_one, mul_one]
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left hEC hQT
  · 
    rw [wedgeForms_plucker, bp243_rpow_wedgeExponentAt_of_isNonarchimedean hQ0 (hna v) T]
    refine AbsoluteValue.apply_det_le_of_isNonarchimedean (hna v) _
      (Finset.prod_nonneg fun t _ ↦ (Real.rpow_pos_of_pos hQ0 _).le) fun σ ↦ ?_
    rw [← hperm T σ fun t ↦ Q ^ c v.1 t]
    refine Finset.prod_le_prod₀ (fun b _ ↦ v.1.nonneg _) fun b _ ↦ ?_
    have h := hπfin v hv ((π v.1).symm (Set.powersetCard.ofFinEmbEquiv.symm T (σ b)))
      (Set.powersetCard.ofFinEmbEquiv.symm J b)
    simp only [Equiv.apply_symm_apply, hμ', hν, hvw₀ v, ↓reduceIte, min_self, mul_one] at h
    exact h
  · 
    have hgint : ∀ j i, v (g j i) ≤ 1 := fun j i ↦ by
      simp only [hg, Pi.smul_apply, smul_eq_mul]
      rw [FinitePlace.coe_apply, map_mul, ← FinitePlace.coe_apply, ← FinitePlace.coe_apply]
      calc v (β j) * v (x j i) ≤ 1 * 1 :=
            mul_le_mul (hβint j v) ((hxm j).1.2 v hv i) (apply_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
    have hyint : ∀ j i, v (y j i) ≤ 1 := fun j i ↦ by
      simp only [hy, Pi.add_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine (hna v _ _).trans (max_le (hgint j i) ?_)
      refine Finset.sum_induction _ (fun z ↦ v z ≤ 1)
        (fun a b ha hb ↦ (hna v a b).trans (max_le ha hb)) (by simp) fun l _ ↦ ?_
      rw [FinitePlace.coe_apply, map_mul, ← FinitePlace.coe_apply, ← FinitePlace.coe_apply]
      calc v (ξ j l) * v (g l i) ≤ 1 * 1 :=
            mul_le_mul (hξ j l v hv) (hgint l i) (apply_nonneg _ _) zero_le_one
        _ = 1 := one_mul 1
    exact apply_plucker_le_one (hna v) (fun b i ↦ hyint _ i) s

open scoped Classical in




 
set_option maxHeartbeats 800000 in
theorem rpow_approxWeight_wedgeExponentAt (Sfin : Finset (FinitePlace K))
    (c : AbsoluteValue K ℝ → ι → ℝ) (w₀ : InfinitePlace K) {a : ℕ}
    (ha : a * w₀.mult = finrank ℚ K) (π : Fin (Fintype.card ι) ≃ ι) {μ : ℕ → ℝ} {C Q : ℝ}
    {k p : ℕ} (hQ : 1 < Q) (hC : 0 < C) (hμ : ∀ j < Fintype.card ι, 0 < μ j)
    (h : k + p = Fintype.card ι) (hp : 0 < p) :
    Q ^ approxWeight Sfin (wedgeExponentAt c w₀ a π μ C Q k p) =
      Q ^ ((Fintype.card ι - 1).choose (p - 1) * approxWeight Sfin c) *
        (C ^ Fintype.card (Set.powersetCard ι p) *
          (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ (Fintype.card ι - 1).choose (p - 1) *
            (μ (k - 1) / μ k)) ^ finrank ℚ K := by
  have hQ0 : 0 < Q := by linarith
  set e := (Fintype.card ι - 1).choose (p - 1) with he
  set M := Fintype.card (Set.powersetCard ι p) with hM
  set r := μ (k - 1) / μ k with hr
  have hr0 : 0 < r := div_pos (hμ _ (by omega)) (hμ _ (by omega))
  set Y : ℝ := (∏ j ∈ Finset.range (Fintype.card ι), μ j) ^ e * r with hY
  have hprod : 0 < ∏ j ∈ Finset.range (Fintype.card ι), μ j :=
    Finset.prod_pos fun j hj ↦ hμ j (Finset.mem_range.1 hj)
  have hY0 : 0 < Y := by positivity
  set X : Set.powersetCard ι p → ℝ := fun T ↦ (∏ t ∈ (T : Finset ι), μ (π.symm t)) *
    if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then r else 1 with hX
  have hX0 : ∀ T, 0 < X T := fun T ↦ by
    have : 0 < ∏ t ∈ (T : Finset ι), μ (π.symm t) :=
      Finset.prod_pos fun t _ ↦ hμ _ (π.symm t).2
    simp only [hX]
    split_ifs <;> positivity
  have hprodX : ∏ T, X T = Y := by
    rw [Finset.prod_mul_distrib, Set.powersetCard.prod_prod_mem _ hp, prod_symm_eq_prod_range,
      prod_ite_topBlock _ h]
  have hfin : ∀ v : FinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponentAt c w₀ a π μ C Q k p v.1 T = e * ∑ i, c v.1 i := fun v ↦ by
    have hna : IsNonarchimedean v.1 := fun a b ↦ v.add_le a b
    simp only [wedgeExponentAt, hna, ↓reduceIte, add_zero]
    rw [Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul]
  have hinf : ∀ w : InfinitePlace K, ∑ T : Set.powersetCard ι p,
      wedgeExponentAt c w₀ a π μ C Q k p w.1 T =
        e * ∑ i, c w.1 i + (M * Real.logb Q C + if w = w₀ then Real.logb Q Y * a else 0) := by
    intro w
    simp only [wedgeExponentAt, InfinitePlace.not_isNonarchimedean w, ↓reduceIte]
    rw [Finset.sum_add_distrib, Set.powersetCard.sum_sum_mem _ hp, nsmul_eq_mul,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    congr 2
    by_cases hw : w = w₀
    · have hw' : w.1 = w₀.1 := congrArg Subtype.val hw
      simp only [hw, ↓reduceIte]
      rw [← Finset.sum_mul, ← hprodX, Real.logb_prod _ _ fun T _ ↦ (hX0 T).ne']
    · have hw' : w.1 ≠ w₀.1 := fun h ↦ hw (Subtype.ext h)
      simp only [hw', hw, ↓reduceIte, Finset.sum_const_zero]
  have hw : approxWeight Sfin (wedgeExponentAt c w₀ a π μ C Q k p) =
      e * approxWeight Sfin c + Real.logb Q (C ^ M * Y) * finrank ℚ K := by
    have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) *
        (e * ∑ i, c w.1 i + (M * Real.logb Q C + if w = w₀ then Real.logb Q Y * a else 0)) =
        e * (w.mult * ∑ i, c w.1 i) + M * Real.logb Q C * w.mult +
          if w = w₀ then Real.logb Q Y * (a * w₀.mult) else 0 := fun w ↦ by
      split_ifs with hw
      · subst hw; ring
      · ring
    simp only [approxWeight, hinf, hfin, h1, Finset.sum_add_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [← Nat.cast_mul, ha, ← InfinitePlace.sum_mult_eq, Nat.cast_sum,
      Real.logb_mul (by positivity) hY0.ne', Real.logb_pow]
    ring
  rw [hw, Real.rpow_add hQ0, Real.rpow_mul_natCast hQ0.le, Real.rpow_logb hQ0 hQ.ne'
    (by positivity), mul_assoc (C ^ M)]

end NumberField
end
end BaysSec_243

section BaysSec_244

namespace Q475

def graphPower {n : ℕ} (Γ : Submodule ℚ ℂ) : AddSubgroup (Fin n → ℂ) :=
  { carrier := {x | ∀ i, x i ∈ Γ}
  , zero_mem' := fun _ => Γ.zero_mem
  , add_mem' := fun hx hy i => Γ.add_mem (hx i) (hy i)
  , neg_mem' := fun hx i => Γ.neg_mem (hx i) }

set_option maxHeartbeats 800000 in
theorem finite_rank_bound (HL : LaurentLog) (HC : LaurentConstant) (HG : Gunaydin)
    (hdiv : FunctionFieldDivisors) {n : ℕ} (hn : 0 < n)
    (V : Set (Point n)) (ht : Toric V) (hc : TorusClosed V)
    (hir : Irred V) (hfree : MultFree V) (hd : DimLE V n)
    (hs : (pureStabilizer V).Finite) (Γ : Submodule ℚ ℂ) (hΓ : Γ.FG) :
    ¬ DenseGraph V (graphPower Γ) :=
  finite_rank HL HC HG hdiv functionFieldDerivations hn V ht hc hir hfree hd hs
    (graphPower Γ) Γ hΓ (fun _ hx => hx)

end Q475
end BaysSec_244

section BaysSec_245




 



























































 

 public section

open Height OnePoint

namespace AbsoluteValue

variable {F : Type*} [Field F] (W : AbsoluteValue F ℝ)


 
noncomputable def onePointApprox : OnePoint F → F → ℝ
  | ∞, β => (max 1 (W β))⁻¹
  | (a : F), β => min 1 (W (β - a))

@[simp] theorem onePointApprox_infty (β : F) :
    W.onePointApprox ∞ β = (max 1 (W β))⁻¹ := rfl

@[simp] theorem onePointApprox_coe (a β : F) :
    W.onePointApprox (a : OnePoint F) β = min 1 (W (β - a)) := rfl

set_option maxHeartbeats 800000 in
theorem onePointApprox_nonneg (t : OnePoint F) (β : F) : 0 ≤ W.onePointApprox t β := by
  induction t with
  | infty => exact inv_nonneg.mpr (le_trans zero_le_one (le_max_left _ _))
  | coe a => exact le_min zero_le_one (W.nonneg _)

set_option maxHeartbeats 800000 in
theorem onePointApprox_le_one (t : OnePoint F) (β : F) : W.onePointApprox t β ≤ 1 := by
  induction t with
  | infty =>
      rw [onePointApprox_infty, inv_le_one₀ (by positivity)]
      exact le_max_left _ _
  | coe a => exact min_le_left _ _


 
def onePointMobius (c : F) : OnePoint F → F
  | ∞ => 0
  | (a : F) => (a - c)⁻¹

@[simp] theorem onePointMobius_infty (c : F) : onePointMobius c (∞ : OnePoint F) = 0 := rfl

@[simp] theorem onePointMobius_coe (c a : F) :
    onePointMobius c (a : OnePoint F) = (a - c)⁻¹ := rfl

 
noncomputable def mobiusConst (c : F) : OnePoint F → ℝ
  | ∞ => 1 + W c
  | (a : F) => max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c)))

@[simp] theorem mobiusConst_infty (c : F) : W.mobiusConst c (∞ : OnePoint F) = 1 + W c := rfl

@[simp] theorem mobiusConst_coe (c a : F) :
    W.mobiusConst c (a : OnePoint F) = max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c))) := rfl

 
set_option maxHeartbeats 800000 in
theorem min_one_mul_le {s x : ℝ} (hx : 0 ≤ x) :
    min 1 (s * x) ≤ max 1 s * min 1 x := by
  rcases le_or_gt 1 x with hx1 | hx1
  · rw [min_eq_left hx1, mul_one]
    exact le_trans (min_le_left _ _) (le_max_left _ _)
  · rw [min_eq_right hx1.le]
    exact le_trans (min_le_right _ _) (by nlinarith [le_max_right (1 : ℝ) s])

set_option maxHeartbeats 800000 in
theorem one_le_mobiusConst {c : F} {t : OnePoint F} (ht : t ≠ (c : OnePoint F)) :
    1 ≤ W.mobiusConst c t := by
  induction t with
  | infty => simp [W.nonneg c]
  | coe a =>
      have hac : a - c ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (by rw [h])
      have hD : 0 < W (a - c) := W.pos hac
      have hm : 0 < min 1 (W (a - c)) := lt_min zero_lt_one hD
      have hm1 : min 1 (W (a - c)) ≤ 1 := min_le_left _ _
      refine le_trans ?_ (le_max_right _ _)
      rw [le_div_iff₀ hm]
      linarith



 
set_option maxHeartbeats 800000 in
theorem mobiusConst_coe_le {c a : F} {H : ℝ} (hH : 0 < H) (hlow : H⁻¹ ≤ min 1 (W (a - c))) :
    W.mobiusConst c a ≤ 2 * H ^ 2 := by
  rw [mobiusConst_coe]
  have hm : 0 < min 1 (W (a - c)) := lt_of_lt_of_le (inv_pos.mpr hH) hlow
  have hmD : min 1 (W (a - c)) ≤ W (a - c) := min_le_right _ _
  have hHm : 1 ≤ H * min 1 (W (a - c)) := by
    have h := mul_le_mul_of_nonneg_left hlow hH.le
    rwa [mul_inv_cancel₀ hH.ne'] at h
  have hH1 : 1 ≤ H := by nlinarith [min_le_left 1 (W (a - c))]
  have hHD : 1 ≤ H * W (a - c) := hHm.trans (mul_le_mul_of_nonneg_left hmD hH.le)
  refine max_le ?_ ?_
  · rw [div_le_iff₀ (pow_pos (hm.trans_le hmD) 2)]
    nlinarith
  · rw [div_le_iff₀ hm]
    nlinarith

 
set_option maxHeartbeats 800000 in
theorem min_one_inv {x : ℝ} (hx : 0 < x) : min 1 x⁻¹ = (max 1 x)⁻¹ := by
  rcases le_or_gt 1 x with h | h
  · rw [max_eq_right h, min_eq_right (by rwa [inv_le_one₀ hx])]
  · rw [max_eq_left h.le,
      min_eq_left (by rw [le_inv_comm₀ zero_lt_one hx, inv_one]; exact h.le), inv_one]

 
set_option maxHeartbeats 800000 in
theorem max_one_le_mul_max_one_sub (c β : F) :
    max 1 (W β) ≤ (1 + W c) * max 1 (W (β - c)) := by
  have h1 : (1 : ℝ) ≤ max 1 (W (β - c)) := le_max_left _ _
  have h2 : W (β - c) ≤ max 1 (W (β - c)) := le_max_right _ _
  have h3 : W β ≤ W (β - c) + W c := by
    calc W β = W (β - c + c) := by ring_nf
      _ ≤ W (β - c) + W c := W.add_le _ _
  have hc : 0 ≤ W c := W.nonneg c
  rcases le_or_gt (W β) 1 with h | h
  · rw [max_eq_left h]
    nlinarith
  · rw [max_eq_right h.le]
    nlinarith




 
set_option maxHeartbeats 800000 in
theorem min_one_sub_onePointMobius_le {c : F} {t : OnePoint F} (ht : t ≠ (c : OnePoint F))
    {β : F} (hβ : β ≠ c) :
    min 1 (W ((β - c)⁻¹ - onePointMobius c t)) ≤ W.mobiusConst c t * W.onePointApprox t β := by
  have hbc : β - c ≠ 0 := sub_ne_zero.mpr hβ
  have hbc0 : 0 < W (β - c) := W.pos hbc
  induction t with
  | infty =>
      rw [onePointMobius_infty, sub_zero, mobiusConst_infty, onePointApprox_infty, map_inv₀,
        min_one_inv hbc0]
      have hA : (0 : ℝ) < max 1 (W (β - c)) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      have hB : (0 : ℝ) < max 1 (W β) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [inv_eq_one_div, inv_eq_one_div, mul_one_div, div_le_div_iff₀ hA hB, one_mul]
      exact max_one_le_mul_max_one_sub W c β
  | coe a =>
      have hac : a - c ≠ 0 := sub_ne_zero.mpr fun h ↦ ht (by rw [h])
      have hD : 0 < W (a - c) := W.pos hac
      have hm : 0 < min 1 (W (a - c)) := lt_min zero_lt_one hD
      have hm1 : min 1 (W (a - c)) ≤ 1 := min_le_left _ _
      have hmD : min 1 (W (a - c)) ≤ W (a - c) := min_le_right _ _
      rw [onePointMobius_coe, mobiusConst_coe, onePointApprox_coe]
      have hexpr : (β - c)⁻¹ - (a - c)⁻¹ = (a - β) / ((β - c) * (a - c)) := by
        field_simp
        ring
      have hW : W ((β - c)⁻¹ - (a - c)⁻¹) = W (β - a) / (W (β - c) * W (a - c)) := by
        rw [hexpr, map_div₀, map_mul, W.map_sub a β]
      have hsum : W (a - c) ≤ W (β - a) + W (β - c) := by
        calc W (a - c) ≤ W (a - β) + W (β - c) := W.sub_le a β c
          _ = W (β - a) + W (β - c) := by rw [W.map_sub a β]
      rcases le_or_gt (W (a - c) / 2) (W (β - c)) with hcase | hcase
      · 
        have hden : W (a - c) ^ 2 / 2 ≤ W (β - c) * W (a - c) := by nlinarith
        have hfac : (0 : ℝ) ≤ 2 / W (a - c) ^ 2 * W (β - a) :=
          mul_nonneg (div_pos two_pos (pow_pos hD 2)).le (W.nonneg _)
        have hle : W ((β - c)⁻¹ - (a - c)⁻¹) ≤ 2 / W (a - c) ^ 2 * W (β - a) := by
          rw [hW, div_le_iff₀ (mul_pos hbc0 hD)]
          have hstep : 2 / W (a - c) ^ 2 * W (β - a) * (W (a - c) ^ 2 / 2)
              ≤ 2 / W (a - c) ^ 2 * W (β - a) * (W (β - c) * W (a - c)) :=
            mul_le_mul_of_nonneg_left hden hfac
          have heq : 2 / W (a - c) ^ 2 * W (β - a) * (W (a - c) ^ 2 / 2) = W (β - a) := by
            field_simp
          linarith
        calc min 1 (W ((β - c)⁻¹ - (a - c)⁻¹))
            ≤ min 1 (2 / W (a - c) ^ 2 * W (β - a)) := min_le_min le_rfl hle
          _ ≤ max 1 (2 / W (a - c) ^ 2) * min 1 (W (β - a)) := min_one_mul_le (W.nonneg _)
          _ ≤ max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c))) * min 1 (W (β - a)) := by
              refine mul_le_mul_of_nonneg_right ?_ (le_min zero_le_one (W.nonneg _))
              refine max_le (le_trans ?_ (le_max_right _ _)) (le_max_left _ _)
              rw [le_div_iff₀ hm]
              linarith
      · 
        have hfar : W (a - c) / 2 < W (β - a) := by linarith
        have hlow : min 1 (W (a - c)) / 2 ≤ min 1 (W (β - a)) := by
          refine le_min (by linarith) (by linarith)
        have hC : 2 / min 1 (W (a - c))
            ≤ max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c))) := le_max_right _ _
        have hpos : (0 : ℝ) < 2 / min 1 (W (a - c)) := by positivity
        calc min 1 (W ((β - c)⁻¹ - (a - c)⁻¹)) ≤ 1 := min_le_left _ _
          _ = 2 / min 1 (W (a - c)) * (min 1 (W (a - c)) / 2) := by field_simp
          _ ≤ max (2 / W (a - c) ^ 2) (2 / min 1 (W (a - c))) * min 1 (W (β - a)) :=
              mul_le_mul hC hlow (by linarith) (le_trans hpos.le hC)

end AbsoluteValue


namespace NumberField

variable {K F : Type*} [Field K] [NumberField K] [Field F] [NumberField F] [Algebra K F]

open AbsoluteValue



 
set_option maxHeartbeats 800000 in
theorem exists_liesOver_fun :
    ∃ w : AbsoluteValue K ℝ → AbsoluteValue F ℝ,
      (∀ v : InfinitePlace K, (w v.1).LiesOver v.1) ∧
        ∀ v : FinitePlace K, (w v.1).LiesOver v.1 := by
  classical
  have hne : Nonempty (AbsoluteValue F ℝ) := ⟨(Classical.arbitrary (InfinitePlace F)).1⟩
  have key : ∀ u : AbsoluteValue K ℝ, ∃ x : AbsoluteValue F ℝ,
      ((∃ v : InfinitePlace K, v.1 = u) ∨ ∃ v : FinitePlace K, v.1 = u) → x.LiesOver u := by
    intro u
    by_cases hu : (∃ v : InfinitePlace K, v.1 = u) ∨ ∃ v : FinitePlace K, v.1 = u
    · rcases hu with ⟨v, rfl⟩ | ⟨v, rfl⟩
      · obtain ⟨x, hx⟩ := exists_liesOver_infinitePlace (F := F) v
        exact ⟨x.1, fun _ ↦ hx⟩
      · obtain ⟨x, hx⟩ := exists_liesOver_finitePlace (F := F) v
        exact ⟨x, fun _ ↦ hx⟩
    · exact ⟨Classical.arbitrary _, fun hc ↦ absurd hc hu⟩
  choose g hg using key
  exact ⟨g, fun v ↦ hg v.1 (Or.inl ⟨v, rfl⟩), fun v ↦ hg v.1 (Or.inr ⟨v, rfl⟩)⟩

 
set_option maxHeartbeats 800000 in
theorem finite_setOf_prod_onePointApprox_le (Sinf : Finset (InfinitePlace K))
    (Sfin : Finset (FinitePlace K)) (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (α : AbsoluteValue K ℝ → OnePoint F) {κ : ℝ} (hκ : 2 < κ) :
    {β : K | (∏ v ∈ Sinf, (w v.1).onePointApprox (α v.1) (algebraMap K F β) ^ v.mult) *
        ∏ v ∈ Sfin, (w v.1).onePointApprox (α v.1) (algebraMap K F β)
      ≤ mulHeight₁ β ^ (-κ)}.Finite := by
  classical
  
  obtain ⟨c, hc⟩ : ∃ c : K, ∀ v : AbsoluteValue K ℝ,
      ((∃ u ∈ Sinf, u.1 = v) ∨ ∃ u ∈ Sfin, u.1 = v) →
      α v ≠ ((algebraMap K F c : F) : OnePoint F) := by
    set T : Set (OnePoint F) := ((fun u : InfinitePlace K ↦ α u.1) '' (Sinf : Set _))
      ∪ ((fun u : FinitePlace K ↦ α u.1) '' (Sfin : Set _)) with hTdef
    have hT : T.Finite := (Sinf.finite_toSet.image _).union (Sfin.finite_toSet.image _)
    set g : K → OnePoint F := fun x ↦ ((algebraMap K F x : F) : OnePoint F) with hgdef
    have hg : Function.Injective g := fun x y h ↦
      (algebraMap K F).injective (OnePoint.coe_injective h)
    have hpre : (g ⁻¹' T).Finite := Set.Finite.preimage hg.injOn hT
    obtain ⟨c, hcmem⟩ := hpre.infinite_compl.nonempty
    refine ⟨c, fun v hv hcon ↦ hcmem ?_⟩
    rcases hv with ⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩
    · exact Or.inl ⟨u, hu, hcon⟩
    · exact Or.inr ⟨u, hu, hcon⟩
  set c' : F := algebraMap K F c with hc'def
  set α' : AbsoluteValue K ℝ → F := fun u ↦ onePointMobius c' (α u) with hα'def
  
  set Cfun : AbsoluteValue K ℝ → ℝ := fun u ↦ (w u).mobiusConst c' (α u) with hCfundef
  set Ctot : ℝ := (∏ v ∈ Sinf, Cfun v.1 ^ v.mult) * ∏ v ∈ Sfin, Cfun v.1 with hCtotdef
  have hCfun1 : ∀ v : AbsoluteValue K ℝ,
      ((∃ u ∈ Sinf, u.1 = v) ∨ ∃ u ∈ Sfin, u.1 = v) → 1 ≤ Cfun v :=
    fun v hv ↦ one_le_mobiusConst _ (hc v hv)
  have hCtot1 : 1 ≤ Ctot := by
    refine one_le_mul_of_one_le_of_one_le ?_ ?_
    · exact Finset.one_le_prod₀ fun u hu ↦ one_le_pow₀ (hCfun1 u.1 (Or.inl ⟨u, hu, rfl⟩))
    · exact Finset.one_le_prod₀ fun u hu ↦ hCfun1 u.1 (Or.inr ⟨u, hu, rfl⟩)
  set M : ℝ := 2 ^ totalWeight K * mulHeight₁ c with hMdef
  have hM1 : 1 ≤ M := by
    refine one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by norm_num)) (one_le_mulHeight₁ c)
  set κ₁ : ℝ := (κ + 2) / 2 with hκ₁def
  have hκ₁2 : 2 < κ₁ := by rw [hκ₁def]; linarith
  have hκ₁κ : κ₁ < κ := by rw [hκ₁def]; linarith
  set C₂ : ℝ := Ctot * M ^ κ with hC₂def
  have hC₂1 : 1 ≤ C₂ := by
    refine one_le_mul_of_one_le_of_one_le hCtot1 (Real.one_le_rpow hM1 (by linarith))
  set B : ℝ := C₂ ^ (κ - κ₁)⁻¹ with hBdef
  
  have hroth := finite_setOf_prod_min_one_le Sinf Sfin w hwInf hwFin α' hκ₁2
  have hnorth := finite_setOfPred_mulHeight₁_le (K := K) B
  refine Set.Finite.subset (((hroth.union hnorth).image fun γ : K ↦ c + γ⁻¹).union
    (Set.finite_singleton c)) ?_
  intro β hβ
  rw [Set.mem_ofPred_eq] at hβ
  by_cases hβc : β = c
  · exact Or.inr hβc
  refine Or.inl ⟨(β - c)⁻¹, ?_, ?_⟩
  swap
  · have : ((β - c)⁻¹)⁻¹ = β - c := inv_inv _
    simp only []
    rw [this]
    ring
  
  have hbc : β - c ≠ 0 := sub_ne_zero.mpr hβc
  have hbc' : algebraMap K F β ≠ c' := fun h ↦ hβc ((algebraMap K F).injective h)
  set γ : K := (β - c)⁻¹ with hγdef
  have hmapγ : algebraMap K F γ = (algebraMap K F β - c')⁻¹ := by
    rw [hγdef, map_inv₀, map_sub, hc'def]
  
  have hstep : ∀ v : AbsoluteValue K ℝ, ((∃ u ∈ Sinf, u.1 = v) ∨ ∃ u ∈ Sfin, u.1 = v) →
      min 1 (w v (algebraMap K F γ - α' v))
        ≤ Cfun v * (w v).onePointApprox (α v) (algebraMap K F β) := by
    intro v hv
    rw [hmapγ, hα'def, hCfundef]
    exact min_one_sub_onePointMobius_le (w v) (hc v hv) hbc'
  have hnn : ∀ v : AbsoluteValue K ℝ, 0 ≤ min 1 (w v (algebraMap K F γ - α' v)) :=
    fun v ↦ le_min zero_le_one ((w v).nonneg _)
  have hA : (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F γ - α' v.1)) ^ v.mult)
      ≤ (∏ v ∈ Sinf, Cfun v.1 ^ v.mult) *
        ∏ v ∈ Sinf, (w v.1).onePointApprox (α v.1) (algebraMap K F β) ^ v.mult := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun u _ ↦ pow_nonneg (hnn u.1) _) fun u hu ↦ ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ (hnn u.1) (hstep u.1 (Or.inl ⟨u, hu, rfl⟩)) _
  have hBb : (∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F γ - α' v.1)))
      ≤ (∏ v ∈ Sfin, Cfun v.1) *
        ∏ v ∈ Sfin, (w v.1).onePointApprox (α v.1) (algebraMap K F β) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_le_prod₀ (fun u _ ↦ hnn u.1) fun u hu ↦ hstep u.1 (Or.inr ⟨u, hu, rfl⟩)
  
  have hheight : mulHeight₁ γ ≤ M * mulHeight₁ β := by
    rw [hγdef, mulHeight₁_inv, hMdef]
    calc mulHeight₁ (β - c) ≤ 2 ^ totalWeight K * mulHeight₁ β * mulHeight₁ c :=
          mulHeight₁_sub_le β c
      _ = 2 ^ totalWeight K * mulHeight₁ c * mulHeight₁ β := by ring
  have hβpos : (0 : ℝ) < mulHeight₁ β := mulHeight₁_pos β
  have hγpos : (0 : ℝ) < mulHeight₁ γ := mulHeight₁_pos γ
  have hM0 : (0 : ℝ) < M := by linarith
  have hMκ : (0 : ℝ) < M ^ κ := Real.rpow_pos_of_pos hM0 κ
  have hγκ : (0 : ℝ) < mulHeight₁ γ ^ κ := Real.rpow_pos_of_pos hγpos κ
  have hβκ : (0 : ℝ) < mulHeight₁ β ^ κ := Real.rpow_pos_of_pos hβpos κ
  have hrpow : mulHeight₁ β ^ (-κ) ≤ M ^ κ * mulHeight₁ γ ^ (-κ) := by
    have h1 : mulHeight₁ γ / M ≤ mulHeight₁ β := by
      rw [div_le_iff₀ hM0]
      linarith [hheight]
    have h2 : (mulHeight₁ γ / M) ^ κ ≤ mulHeight₁ β ^ κ :=
      Real.rpow_le_rpow (by positivity) h1 (by linarith)
    rw [Real.div_rpow hγpos.le hM0.le, div_le_iff₀ hMκ] at h2
    have e1 : M ^ κ * (mulHeight₁ γ ^ κ)⁻¹ - (mulHeight₁ β ^ κ)⁻¹
        = (M ^ κ * mulHeight₁ β ^ κ - mulHeight₁ γ ^ κ)
          / (mulHeight₁ γ ^ κ * mulHeight₁ β ^ κ) := by
      field_simp
    have e2 : (0 : ℝ) ≤ (M ^ κ * mulHeight₁ β ^ κ - mulHeight₁ γ ^ κ)
        / (mulHeight₁ γ ^ κ * mulHeight₁ β ^ κ) :=
      div_nonneg (by nlinarith) (mul_nonneg hγκ.le hβκ.le)
    rw [Real.rpow_neg hβpos.le, Real.rpow_neg hγpos.le]
    linarith
  
  by_cases hbig : mulHeight₁ γ ≤ B
  · exact Or.inr hbig
  refine Or.inl ?_
  rw [Set.mem_ofPred_eq]
  push Not at hbig
  have hC₂le : C₂ ≤ mulHeight₁ γ ^ (κ - κ₁) := by
    have hBκ : B ^ (κ - κ₁) = C₂ := by
      rw [hBdef, Real.rpow_inv_rpow (by linarith) (by linarith)]
    rw [← hBκ]
    exact Real.rpow_le_rpow (by positivity) hbig.le (by linarith)
  calc (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F γ - α' v.1)) ^ v.mult) *
        ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F γ - α' v.1))
      ≤ Ctot * ((∏ v ∈ Sinf, (w v.1).onePointApprox (α v.1) (algebraMap K F β) ^ v.mult) *
        ∏ v ∈ Sfin, (w v.1).onePointApprox (α v.1) (algebraMap K F β)) := by
        rw [hCtotdef]
        have h0 : (0 : ℝ) ≤ ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F γ - α' v.1)) :=
          Finset.prod_nonneg fun u _ ↦ hnn u.1
        have h1 : (0 : ℝ) ≤ (∏ v ∈ Sinf, Cfun v.1 ^ v.mult) *
            ∏ v ∈ Sinf, (w v.1).onePointApprox (α v.1) (algebraMap K F β) ^ v.mult := by
          refine mul_nonneg (Finset.prod_nonneg fun u hu ↦ ?_) (Finset.prod_nonneg fun u _ ↦ ?_)
          · exact pow_nonneg (le_trans zero_le_one (hCfun1 u.1 (Or.inl ⟨u, hu, rfl⟩))) _
          · exact pow_nonneg ((w u.1).onePointApprox_nonneg _ _) _
        calc (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F γ - α' v.1)) ^ v.mult) *
              ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F γ - α' v.1))
            ≤ ((∏ v ∈ Sinf, Cfun v.1 ^ v.mult) *
                ∏ v ∈ Sinf, (w v.1).onePointApprox (α v.1) (algebraMap K F β) ^ v.mult) *
              ((∏ v ∈ Sfin, Cfun v.1) *
                ∏ v ∈ Sfin, (w v.1).onePointApprox (α v.1) (algebraMap K F β)) :=
              mul_le_mul hA hBb h0 h1
          _ = _ := by ring
    _ ≤ Ctot * mulHeight₁ β ^ (-κ) := by
        refine mul_le_mul_of_nonneg_left hβ (by linarith)
    _ ≤ Ctot * (M ^ κ * mulHeight₁ γ ^ (-κ)) :=
        mul_le_mul_of_nonneg_left hrpow (by linarith)
    _ = C₂ * mulHeight₁ γ ^ (-κ) := by rw [hC₂def]; ring
    _ ≤ mulHeight₁ γ ^ (κ - κ₁) * mulHeight₁ γ ^ (-κ) :=
        mul_le_mul_of_nonneg_right hC₂le (Real.rpow_nonneg hγpos.le _)
    _ = mulHeight₁ γ ^ (-κ₁) := by
        rw [← Real.rpow_add hγpos]
        ring_nf

 


 
example (Sinf : Finset (InfinitePlace K)) (Sfin : Finset (FinitePlace K))
    (w : AbsoluteValue K ℝ → AbsoluteValue F ℝ)
    (hwInf : ∀ v ∈ Sinf, (w v.1).LiesOver v.1) (hwFin : ∀ v ∈ Sfin, (w v.1).LiesOver v.1)
    (α : AbsoluteValue K ℝ → F) {κ : ℝ} (hκ : 2 < κ) :
    {β : K | (∏ v ∈ Sinf, min 1 (w v.1 (algebraMap K F β - α v.1)) ^ v.mult) *
      ∏ v ∈ Sfin, min 1 (w v.1 (algebraMap K F β - α v.1))
        ≤ mulHeight₁ β ^ (-κ)}.Finite := by
  have h := finite_setOf_prod_onePointApprox_le Sinf Sfin w hwInf hwFin
    (fun u ↦ ((α u : F) : OnePoint F)) hκ
  simpa using h


 
example (W : AbsoluteValue F ℝ) : W.onePointApprox ∞ 0 = 1 ∧ min 1 (W 0)⁻¹ = 0 := by
  constructor
  · rw [AbsoluteValue.onePointApprox_infty, map_zero, max_eq_left zero_le_one, inv_one]
  · rw [map_zero, inv_zero, min_eq_right zero_le_one]



 
example (W : AbsoluteValue F ℝ) (β : F) (hβ : W β = 2) :
    W.onePointApprox ∞ β = 1 / 2 ∧ W.onePointApprox ((0 : F) : OnePoint F) β = 1 := by
  constructor
  · rw [AbsoluteValue.onePointApprox_infty, hβ, max_eq_right one_le_two]
    norm_num
  · rw [AbsoluteValue.onePointApprox_coe, sub_zero, hβ, min_eq_left one_le_two]

end NumberField

end
end BaysSec_245

section BaysSec_246




 





















































 

 public section

open Finset Module NumberField

namespace NumberField

variable {K : Type*} [Field K] [NumberField K] {ι : Type*} [Fintype ι] [LinearOrder ι]

open scoped Classical in



 
noncomputable def minimaGrid (w₀ : InfinitePlace K) (a k p : ℕ) (π : Fin (Fintype.card ι) ≃ ι)
    (z j : ℤ) (b : Fin (Fintype.card ι) → ℤ) : InfinitePlace K → Set.powersetCard ι p → ℤ :=
  fun w T ↦ z + if w = w₀ then a * (∑ t ∈ (T : Finset ι), b (π.symm t) +
    if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then j else 0) else 0




 
def minimaJump {n : ℕ} (k : ℕ) (b : Fin n → ℤ) : ℤ :=
  if h : 0 < k ∧ k < n then b ⟨k - 1, by omega⟩ - b ⟨k, h.2⟩ else 0

variable (K ι) in


 
def minimaGridSet (w₀ : InfinitePlace K) (a k p : ℕ) (m : ℤ) :
    Set (InfinitePlace K → Set.powersetCard ι p → ℤ) :=
  {g | ∃ (π : Fin (Fintype.card ι) ≃ ι) (b : Fin (Fintype.card ι) → ℤ),
      (∀ i, |b i| ≤ m) ∧ g = minimaGrid w₀ a k p π 1 (minimaJump k b) b}

omit [NumberField K] [LinearOrder ι] in

 
set_option maxHeartbeats 800000 in
theorem mem_of_forall_le {k p : ℕ} (hkN : k < Fintype.card ι) (hkp : k + p = Fintype.card ι)
    (π : Fin (Fintype.card ι) ≃ ι) {T : Finset ι} (hT : T.card = p)
    (htop : ∀ t ∈ T, k ≤ (π.symm t : ℕ)) : π ⟨k, hkN⟩ ∈ T := by
  classical
  by_contra h
  have hsub : T.image (fun t ↦ (π.symm t : ℕ)) ⊆ Finset.Ico (k + 1) (Fintype.card ι) := by
    intro x hx
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hx
    refine Finset.mem_Ico.2 ⟨?_, (π.symm t).2⟩
    rcases (htop t ht).lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      refine h ?_
      have : π.symm t = ⟨k, hkN⟩ := Fin.ext heq.symm
      rw [← this, Equiv.apply_symm_apply]
      exact ht
  have hinj : Set.InjOn (fun t ↦ (π.symm t : ℕ)) T := fun x _ y _ hxy ↦
    π.symm.injective (Fin.ext hxy)
  have := Finset.card_le_card hsub
  rw [Finset.card_image_of_injOn hinj, Nat.card_Ico] at this
  omega

omit [NumberField K] in
open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem sum_add_minimaJump_eq {k p : ℕ} (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (π : Fin (Fintype.card ι) ≃ ι) {T : Finset ι} (hT : T.card = p)
    (htop : ∀ t ∈ T, k ≤ (π.symm t : ℕ)) {M : Type*} [AddCommGroup M]
    (b : Fin (Fintype.card ι) → M) :
    ∑ t ∈ T, b (π.symm t) + (b ⟨k - 1, by omega⟩ - b ⟨k, hkN⟩)
      = ∑ t ∈ T.erase (π ⟨k, hkN⟩), b (π.symm t) + b ⟨k - 1, by omega⟩ := by
  rw [← Finset.add_sum_erase T _ (mem_of_forall_le hkN hkp π hT htop), Equiv.symm_apply_apply]
  abel

 
private theorem bp246_le_mul_ceil_div {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : x ≤ γ * ⌈x / γ⌉ := by
  have h := Int.le_ceil (x / γ)
  rw [div_le_iff₀ hγ] at h
  linarith

private theorem bp246_mul_ceil_div_le {γ : ℝ} (hγ : 0 < γ) (x : ℝ) : γ * ⌈x / γ⌉ ≤ x + γ := by
  have h := (Int.ceil_lt_add_one (x / γ)).le
  have h2 := mul_le_mul_of_nonneg_left h hγ.le
  rw [mul_add, mul_div_cancel₀ _ hγ.ne', mul_one] at h2
  exact h2

 
set_option maxHeartbeats 800000 in
theorem abs_ceil_div_le {γ G x : ℝ} (hγ : 0 < γ) (hx : |x| ≤ G) : |⌈x / γ⌉| ≤ ⌈G / γ⌉ := by
  rw [abs_le]
  have habs := abs_le.1 hx
  constructor
  · have h1 : (-G) / γ ≤ x / γ := by gcongr; exact habs.1
    have h2 : ⌈(-G) / γ⌉ ≤ ⌈x / γ⌉ := Int.ceil_mono h1
    have h3 : -⌈G / γ⌉ ≤ ⌈(-G) / γ⌉ := by
      rw [neg_div, Int.ceil_neg, neg_le_neg_iff]
      exact Int.floor_le_ceil _
    omega
  · exact Int.ceil_mono (by gcongr; exact habs.2)

section Round

variable {c : AbsoluteValue K ℝ → ι → ℝ} {w₀ : InfinitePlace K} {a : ℕ}
  {π : Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q γ : ℝ} {k p : ℕ}

omit [NumberField K] in
open scoped Classical in
 
private theorem bp246_wedgeExponentAt_eq (hμ : ∀ j < Fintype.card ι, 0 < μ j)
    (hk : 0 < k) (hkN : k < Fintype.card ι) (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    wedgeExponentAt c w₀ a π μ C Q k p w.1 T = ∑ t ∈ (T : Finset ι), c w.1 t + (Real.logb Q C
      + if w = w₀ then (∑ t ∈ (T : Finset ι), Real.logb Q (μ (π.symm t))
        + if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
          then Real.logb Q (μ (k - 1) / μ k) else 0) * a else 0) := by
  have hprod : ∀ t ∈ (T : Finset ι), μ (π.symm t) ≠ 0 := fun t _ ↦ (hμ _ (π.symm t).2).ne'
  have hprod0 : (∏ t ∈ (T : Finset ι), μ (π.symm t)) ≠ 0 := Finset.prod_ne_zero_iff.2 hprod
  have hratio : μ (k - 1) / μ k ≠ 0 := div_ne_zero (hμ _ (by omega)).ne' (hμ _ hkN).ne'
  have hww : w.1 = w₀.1 ↔ w = w₀ := Subtype.ext_iff.symm
  simp only [wedgeExponentAt, InfinitePlace.not_isNonarchimedean w, ↓reduceIte, hww]
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    congr 3
    split_ifs with hT
    · rw [Real.logb_mul hprod0 hratio, Real.logb_prod _ _ hprod]
    · rw [mul_one, Real.logb_prod _ _ hprod, add_zero]
  · simp only [hw, ↓reduceIte]

open scoped Classical in
 
private theorem bp246_gridExponent_minimaGrid_eq (w : InfinitePlace K) (T : Set.powersetCard ι p)
    (z j : ℤ) (b : Fin (Fintype.card ι) → ℤ) :
    gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t) γ
        (minimaGrid w₀ a k p π z j b) w.1 T
      = ∑ t ∈ (T : Finset ι), c w.1 t + (γ * z + if w = w₀ then
        (∑ t ∈ (T : Finset ι), γ * b (π.symm t)
          + if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then γ * j else 0) * a else 0) := by
  rw [gridExponent_infinitePlace, minimaGrid]
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    split_ifs <;> push_cast <;> rw [← Finset.mul_sum] <;> ring
  · simp only [hw, ↓reduceIte]
    push_cast
    ring

omit [NumberField K] in
open scoped Classical in


 
private theorem bp246_minima_bracket (Q : ℝ) (hγ : 0 < γ) (hμ : ∀ j < Fintype.card ι, 0 < μ j)
    (hk : 0 < k) (hkN : k < Fintype.card ι) (hkp : k + p = Fintype.card ι)
    (T : Set.powersetCard ι p) :
    (∑ t ∈ (T : Finset ι), Real.logb Q (μ (π.symm t)) +
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then Real.logb Q (μ (k - 1) / μ k) else 0)
      ≤ ∑ t ∈ (T : Finset ι), γ * ⌈Real.logb Q (μ (π.symm t)) / γ⌉ +
        (if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
          then γ * (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉) else 0) ∧
    (∑ t ∈ (T : Finset ι), γ * ⌈Real.logb Q (μ (π.symm t)) / γ⌉ +
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
          then γ * (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉) else 0)
      ≤ (∑ t ∈ (T : Finset ι), Real.logb Q (μ (π.symm t)) +
        if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then Real.logb Q (μ (k - 1) / μ k) else 0)
        + p * γ := by
  set x : Fin (Fintype.card ι) → ℝ := fun i ↦ Real.logb Q (μ i) with hx
  set b : Fin (Fintype.card ι) → ℤ := fun i ↦ ⌈Real.logb Q (μ i) / γ⌉ with hb
  have hT := Set.powersetCard.card_eq T
  have hlo : ∀ i, x i ≤ γ * b i := fun i ↦ bp246_le_mul_ceil_div hγ _
  have hhi : ∀ i, γ * b i ≤ x i + γ := fun i ↦ bp246_mul_ceil_div_le hγ _
  change (∑ t ∈ (T : Finset ι), x (π.symm t) + _) ≤ ∑ t ∈ (T : Finset ι), γ * (b (π.symm t) : ℝ)
      + _ ∧ (∑ t ∈ (T : Finset ι), γ * (b (π.symm t) : ℝ) + _) ≤ _
  by_cases htop : ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ)
  · have hmem := mem_of_forall_le hkN hkp π hT htop
    have hX : (∑ t ∈ (T : Finset ι), x (π.symm t) + Real.logb Q (μ (k - 1) / μ k))
        = ∑ t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩), x (π.symm t) + x ⟨k - 1, by omega⟩ := by
      rw [Real.logb_div (hμ _ (by omega)).ne' (hμ _ hkN).ne', ← sum_add_minimaJump_eq hk hkN hkp π
        hT htop x]
    have hY : (∑ t ∈ (T : Finset ι), γ * (b (π.symm t) : ℝ) + γ * (minimaJump k b : ℝ))
        = ∑ t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩), γ * (b (π.symm t) : ℝ)
          + γ * b ⟨k - 1, by omega⟩ := by
      rw [minimaJump, dite_eq_left ⟨hk, hkN⟩, ← sum_add_minimaJump_eq hk hkN hkp π hT htop
        (fun i ↦ γ * (b i : ℝ))]
      push_cast
      ring
    rw [ite_eq_left htop, ite_eq_left htop, hX, hY]
    have hcard := Finset.card_erase_add_one hmem
    rw [hT] at hcard
    have hs1 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩)) ↦
      hlo (π.symm t)
    have hs2 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι).erase (π ⟨k, hkN⟩)) ↦
      hhi (π.symm t)
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul] at hs2
    have hc : (((T : Finset ι).erase (π ⟨k, hkN⟩)).card : ℝ) + 1 = p := by exact_mod_cast hcard
    have h1 := hlo ⟨k - 1, by omega⟩
    have h2 := hhi ⟨k - 1, by omega⟩
    constructor
    · linarith
    · nlinarith
  · simp only [htop, ↓reduceIte, add_zero]
    have hs1 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι)) ↦ hlo (π.symm t)
    have hs2 := Finset.sum_le_sum fun t (_ : t ∈ (T : Finset ι)) ↦ hhi (π.symm t)
    rw [Finset.sum_add_distrib, Finset.sum_const, hT, nsmul_eq_mul] at hs2
    exact ⟨hs1, by linarith⟩

open scoped Classical in


 
set_option maxHeartbeats 800000 in
theorem le_gridExponent_minimaGrid (hγ : 0 < γ)
    (hμ : ∀ j < Fintype.card ι, 0 < μ j) (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (hC : Real.logb Q C ≤ γ)
    (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    wedgeExponentAt c w₀ a π μ C Q k p w.1 T
      ≤ gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t) γ
        (minimaGrid w₀ a k p π 1
          (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉)
          fun i ↦ ⌈Real.logb Q (μ i) / γ⌉) w.1 T := by
  rw [bp246_wedgeExponentAt_eq hμ hk hkN, bp246_gridExponent_minimaGrid_eq]
  have hz : Real.logb Q C ≤ γ * ((1 : ℤ) : ℝ) := by rw [Int.cast_one, mul_one]; exact hC
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    refine add_le_add le_rfl (add_le_add hz ?_)
    exact mul_le_mul_of_nonneg_right (bp246_minima_bracket Q hγ hμ hk hkN hkp T).1 (Nat.cast_nonneg a)
  · simp only [hw, ↓reduceIte, add_zero]
    exact add_le_add le_rfl hz

open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem gridExponent_minimaGrid_le (hγ : 0 < γ)
    (hμ : ∀ j < Fintype.card ι, 0 < μ j) (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (hC : 0 ≤ Real.logb Q C)
    (w : InfinitePlace K) (T : Set.powersetCard ι p) :
    gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι), c v t) γ
        (minimaGrid w₀ a k p π 1
          (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉)
          fun i ↦ ⌈Real.logb Q (μ i) / γ⌉) w.1 T
      ≤ wedgeExponentAt c w₀ a π μ C Q k p w.1 T +
        (γ + if w = w₀ then γ * ((p : ℝ) * a) else 0) := by
  rw [bp246_wedgeExponentAt_eq hμ hk hkN, bp246_gridExponent_minimaGrid_eq]
  have hz : γ * ((1 : ℤ) : ℝ) ≤ Real.logb Q C + γ := by rw [Int.cast_one, mul_one]; linarith
  by_cases hw : w = w₀
  · simp only [hw, ↓reduceIte]
    have h := mul_le_mul_of_nonneg_right (bp246_minima_bracket (π := π) Q hγ hμ hk hkN hkp T).2
      (Nat.cast_nonneg a)
    nlinarith
  · simp only [hw, ↓reduceIte, add_zero]
    linarith

end Round



 
set_option maxHeartbeats 800000 in
theorem approxWeight_le_add_of_le {ρ : Type*} [Fintype ρ] {Sfin : Finset (FinitePlace K)}
    {f g : AbsoluteValue K ℝ → ρ → ℝ} {ε : InfinitePlace K → ℝ}
    (hinf : ∀ (w : InfinitePlace K) (i : ρ), f w.1 i ≤ g w.1 i + ε w)
    (hfin : ∀ v ∈ Sfin, ∀ i : ρ, f v.1 i ≤ g v.1 i) :
    approxWeight Sfin f ≤
      approxWeight Sfin g + Fintype.card ρ * ∑ w : InfinitePlace K, (w.mult : ℝ) * ε w := by
  have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) * ∑ i, f w.1 i
      ≤ (w.mult : ℝ) * ∑ i, g w.1 i + Fintype.card ρ * ((w.mult : ℝ) * ε w) := by
    intro w
    have hsum : ∑ i, f w.1 i ≤ ∑ i, g w.1 i + Fintype.card ρ * ε w := by
      have := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦ hinf w i)
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at this
      exact this
    have hm : (0 : ℝ) ≤ (w.mult : ℝ) := Nat.cast_nonneg _
    nlinarith [hsum]
  have hA := Finset.sum_le_sum (fun w (_ : w ∈ Finset.univ) ↦ h1 w)
  rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hA
  have hB : ∑ v ∈ Sfin, ∑ i, f v.1 i ≤ ∑ v ∈ Sfin, ∑ i, g v.1 i :=
    Finset.sum_le_sum fun v hv ↦ Finset.sum_le_sum fun i _ ↦ hfin v hv i
  rw [approxWeight, approxWeight]
  linarith

open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem approxWeight_gridExponent_minimaGrid_le {Sfin : Finset (FinitePlace K)}
    {c : AbsoluteValue K ℝ → ι → ℝ} {w₀ : InfinitePlace K} {a : ℕ}
    (ha : a * w₀.mult = finrank ℚ K) {π : Fin (Fintype.card ι) ≃ ι} {μ : ℕ → ℝ} {C Q γ : ℝ}
    {k p : ℕ} (hγ : 0 < γ) (hμ : ∀ j < Fintype.card ι, 0 < μ j) (hk : 0 < k)
    (hkN : k < Fintype.card ι) (hkp : k + p = Fintype.card ι) (hC : 0 ≤ Real.logb Q C) :
    approxWeight Sfin (gridExponent (fun v (T : Set.powersetCard ι p) ↦ ∑ t ∈ (T : Finset ι),
        c v t) γ (minimaGrid w₀ a k p π 1
          (minimaJump k fun i : Fin (Fintype.card ι) ↦ ⌈Real.logb Q (μ i) / γ⌉)
          fun i ↦ ⌈Real.logb Q (μ i) / γ⌉))
      ≤ approxWeight Sfin (wedgeExponentAt c w₀ a π μ C Q k p) +
        γ * (finrank ℚ K * Fintype.card (Set.powersetCard ι p) * (p + 1)) := by
  have hna : ∀ v : FinitePlace K, IsNonarchimedean v.1 := fun v a b ↦ v.add_le a b
  refine (approxWeight_le_add_of_le
    (fun w T ↦ gridExponent_minimaGrid_le hγ hμ hk hkN hkp hC w T)
    fun v _ T ↦ le_of_eq ?_).trans (le_of_eq ?_)
  · rw [gridExponent_of_forall_ne _ _ (fun w hcc ↦ InfinitePlace.not_isNonarchimedean w
      (by rw [hcc]; exact hna v)) T]
    simp only [wedgeExponentAt, hna v, ↓reduceIte, add_zero]
  · have hsum : ∑ w : InfinitePlace K, (w.mult : ℝ) * (γ + if w = w₀ then
        γ * ((p : ℝ) * a) else 0) = γ * (finrank ℚ K * (p + 1)) := by
      simp only [mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hd : ∑ w : InfinitePlace K, (w.mult : ℝ) = finrank ℚ K := by
        exact_mod_cast InfinitePlace.sum_mult_eq
      have ha' : (a : ℝ) * w₀.mult = finrank ℚ K := by exact_mod_cast ha
      rw [← Finset.sum_mul, hd]
      linear_combination γ * p * ha'
    rw [hsum]
    ring

open scoped Classical in

 
set_option maxHeartbeats 800000 in
theorem sum_mult_abs_minimaGrid_le {w₀ : InfinitePlace K} {a k p : ℕ}
    (ha : a * w₀.mult = finrank ℚ K) {π : Fin (Fintype.card ι) ≃ ι} {z j : ℤ}
    {b : Fin (Fintype.card ι) → ℤ} {m' : ℝ}
    (hm : ∀ T : Set.powersetCard ι p, |(z : ℝ)| + |(((∑ t ∈ (T : Finset ι), b (π.symm t) +
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then j else 0 : ℤ)) : ℝ)| ≤ m') :
    ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ T, |(minimaGrid w₀ a k p π z j b w T : ℝ)|
      ≤ finrank ℚ K * Fintype.card (Set.powersetCard ι p) * m' := by
  set S : Set.powersetCard ι p → ℝ := fun T ↦ |(((∑ t ∈ (T : Finset ι), b (π.symm t) +
      if ∀ t ∈ (T : Finset ι), k ≤ (π.symm t : ℕ) then j else 0 : ℤ)) : ℝ)| with hS
  have hle : ∀ w T, |(minimaGrid w₀ a k p π z j b w T : ℝ)| ≤
      |(z : ℝ)| + if w = w₀ then a * S T else 0 := by
    intro w T
    rw [minimaGrid]
    by_cases hw : w = w₀
    · simp only [hw, ↓reduceIte]
      rw [Int.cast_add, Int.cast_mul, Int.cast_natCast]
      refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [abs_mul, Nat.abs_cast]
    · simp [hw]
  have hd : ∑ w : InfinitePlace K, (w.mult : ℝ) = finrank ℚ K := by
    exact_mod_cast InfinitePlace.sum_mult_eq
  have ha' : (a : ℝ) * w₀.mult = finrank ℚ K := by exact_mod_cast ha
  calc ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ T, |(minimaGrid w₀ a k p π z j b w T : ℝ)|
      ≤ ∑ w : InfinitePlace K, (w.mult : ℝ) * ∑ T, (|(z : ℝ)| + if w = w₀ then a * S T else 0) :=
        Finset.sum_le_sum fun w _ ↦ mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun T _ ↦ hle w T) (Nat.cast_nonneg _)
    _ = finrank ℚ K * ∑ T, (|(z : ℝ)| + S T) := by
        have h1 : ∀ w : InfinitePlace K, (w.mult : ℝ) *
            ∑ T, (|(z : ℝ)| + if w = w₀ then a * S T else 0) =
            w.mult * (Fintype.card (Set.powersetCard ι p) * |(z : ℝ)|) +
              if w = w₀ then (w₀.mult : ℝ) * (a * ∑ T, S T) else 0 := by
          intro w
          rw [Finset.sum_add_distrib]
          by_cases hw : w = w₀
          · subst hw
            simp only [↓reduceIte, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
              ← Finset.mul_sum]
            ring
          · simp only [hw, ↓reduceIte, Finset.sum_const_zero, Finset.sum_const,
              Finset.card_univ, nsmul_eq_mul]
            ring
        rw [Finset.sum_congr rfl fun w _ ↦ h1 w]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        rw [← Finset.sum_mul, hd]
        linear_combination (∑ T, S T) * ha'
    _ ≤ finrank ℚ K * ∑ _T : Set.powersetCard ι p, m' :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun T _ ↦ hm T) (Nat.cast_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; ring

omit [NumberField K] in
open scoped Classical in


 
set_option maxHeartbeats 800000 in
theorem abs_sum_add_minimaJump_le {k p : ℕ} (hk : 0 < k) (hkN : k < Fintype.card ι)
    (hkp : k + p = Fintype.card ι) (π : Fin (Fintype.card ι) ≃ ι) {m : ℤ}
    {b : Fin (Fintype.card ι) → ℤ} (hb : ∀ i, |b i| ≤ m) (T : Finset ι) (hT : T.card = p) :
    |∑ t ∈ T, b (π.symm t) + if ∀ t ∈ T, k ≤ (π.symm t : ℕ) then minimaJump k b else 0|
      ≤ p * m := by
  by_cases htop : ∀ t ∈ T, k ≤ (π.symm t : ℕ)
  · have hmem := mem_of_forall_le hkN hkp π hT htop
    rw [ite_eq_left htop, minimaJump, dite_eq_left ⟨hk, hkN⟩,
      sum_add_minimaJump_eq hk hkN hkp π hT htop b]
    have hcard := Finset.card_erase_add_one hmem
    have h1 : |∑ t ∈ T.erase (π ⟨k, hkN⟩), b (π.symm t)| ≤ (T.erase (π ⟨k, hkN⟩)).card * m :=
      (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_card_nsmul _ _ _ fun t _ ↦ hb _).trans (by rw [nsmul_eq_mul]))
    refine (abs_add_le _ _).trans ?_
    have h2 := hb ⟨k - 1, by omega⟩
    have : ((T.erase (π ⟨k, hkN⟩)).card : ℤ) + 1 = p := by rw [← hT]; exact_mod_cast hcard
    rw [← this, add_mul, one_mul]
    linarith
  · simp only [htop, ↓reduceIte, add_zero]
    refine (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_card_nsmul _ _ _ fun t _ ↦ hb _).trans ?_)
    rw [nsmul_eq_mul, hT]


 
set_option maxHeartbeats 800000 in
theorem ncard_minimaGridSet_le (w₀ : InfinitePlace K) (a k p : ℕ) (m : ℤ) :
    (minimaGridSet K ι w₀ a k p m).ncard
      ≤ (Fintype.card ι).factorial * (2 * m + 1).toNat ^ Fintype.card ι := by
  classical
  set P := (Finset.univ : Finset (Fin (Fintype.card ι) ≃ ι)) ×ˢ
      Fintype.piFinset (fun _ : Fin (Fintype.card ι) ↦ Finset.Icc (-m) m) with hP
  have hsub : minimaGridSet K ι w₀ a k p m
      ⊆ ↑(P.image fun q ↦ minimaGrid w₀ a k p q.1 1 (minimaJump k q.2) q.2) := by
    rintro g ⟨π, b, hb, rfl⟩
    refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(π, b), ?_, rfl⟩)
    simp only [hP, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, Fintype.mem_piFinset,
      true_and]
    exact fun i ↦ abs_le.1 (hb i)
  refine (Set.ncard_le_ncard hsub (Finset.finite_toSet _)).trans ?_
  rw [Set.ncard_coe_finset]
  refine Finset.card_image_le.trans (le_of_eq ?_)
  rw [hP, Finset.card_product, Finset.card_univ,
    Fintype.card_equiv (Fintype.equivFin ι).symm, Fintype.card_fin,
    Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin, Int.card_Icc,
    show m + 1 - -m = 2 * m + 1 by ring]

 
set_option maxHeartbeats 800000 in
theorem finite_minimaGridSet (w₀ : InfinitePlace K) (a k p : ℕ) (m : ℤ) :
    (minimaGridSet K ι w₀ a k p m).Finite := by
  classical
  refine Set.Finite.subset (Finset.finite_toSet (((Finset.univ : Finset
      (Fin (Fintype.card ι) ≃ ι)) ×ˢ
      Fintype.piFinset fun _ : Fin (Fintype.card ι) ↦ Finset.Icc (-m) m).image
      fun q ↦ minimaGrid w₀ a k p q.1 1 (minimaJump k q.2) q.2)) ?_
  rintro g ⟨π, b, hb, rfl⟩
  refine Finset.mem_coe.2 (Finset.mem_image.2 ⟨(π, b), ?_, rfl⟩)
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, Fintype.mem_piFinset, true_and]
  exact fun i ↦ abs_le.1 (hb i)

end NumberField
end
end BaysSec_246

section BaysSec_247

namespace Q475

set_option maxHeartbeats 800000 in
theorem perfect_dagger (HL : LaurentLog) (HC : LaurentConstant)
    {n : ℕ} (hn : 0 < n) (V : Set (Point n)) (hV : PerfectRotund V)
    (Λ : AddSubgroup (Fin n → ℂ)) (hfg : Λ.FG)
    (halg : ∀ x ∈ Λ, ∀ i, IsAlgebraic ℚ (Complex.exp (x i))) : ¬ DenseGraph V Λ :=
  dagger HL HC hn V hV.irred hV.multFree hV.dim Λ hfg halg

set_option maxHeartbeats 800000 in
theorem perfect_finite_rank (HL : LaurentLog) (HC : LaurentConstant) (HG : Gunaydin)
    (hdiv : FunctionFieldDivisors) {n : ℕ} (hn : 0 < n) (V : Set (Point n))
    (hV : PerfectRotund V) (Γ : Submodule ℚ ℂ) (hΓ : Γ.FG) :
    ¬ DenseGraph V (graphPower Γ) :=
  finite_rank_bound HL HC HG hdiv hn V hV.toric hV.closed hV.irred hV.multFree hV.dim
    (strictRotund_stabilizer_finite hn V hV.toric hV.closed hV.irred hV.addFree hV.dim hV.strict) Γ hΓ

end Q475
end BaysSec_247
