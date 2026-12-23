import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_014
import Conjectures.CenterManuscripts.BaysDagger.B_008
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_015
import Conjectures.CenterManuscripts.BaysDagger.B_012

section BaysSec_160




 































































 

 public section

open Height Height.AdmissibleAbsValues Real

noncomputable section

namespace Height

 

variable {K : Type*} [Field K] [AdmissibleAbsValues K] {ι ι' : Type*} [Finite ι] [Finite ι']

omit [Finite ι] [Finite ι'] in
 
theorem mulHeight_eq_of_forall_iSup_eq {x : ι → K} {y : ι' → K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : ∀ v : AbsoluteValue K ℝ, (⨆ i, v (x i)) = ⨆ i, v (y i)) :
    mulHeight x = mulHeight y := by
  rw [mulHeight_eq hx, mulHeight_eq hy]
  congr 1
  · exact congrArg _ (Multiset.map_congr rfl fun v _ ↦ h v)
  · exact finprod_congr fun v ↦ h v.val

omit [Finite ι] [Finite ι'] in


 
theorem mulHeight_le_pow_totalWeight {x : ι → K} {C : ℝ} (hC : 1 ≤ C)
    (harch : ∀ v ∈ archAbsVal (K := K), (⨆ i, v (x i)) ≤ C)
    (hnon : ∀ v ∈ nonarchAbsVal (K := K), (⨆ i, v (x i)) ≤ 1) :
    mulHeight x ≤ C ^ totalWeight K := by
  rcases eq_or_ne x 0 with rfl | hx
  · simpa using one_le_pow₀ hC
  rw [mulHeight_eq hx]
  have h1 : (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod ≤ C ^ totalWeight K := by
    calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
        ≤ (archAbsVal.map fun _ : AbsoluteValue K ℝ ↦ C).prod :=
          Multiset.prod_map_le_prod_map₀ _ _
            (fun v _ ↦ Real.iSup_nonneg fun _ ↦ v.nonneg _) fun v hv ↦ harch v hv
      _ = C ^ totalWeight K := by rw [Multiset.map_const', Multiset.prod_replicate]; rfl
  have h2 : ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i) ≤ 1 :=
    (finprod_induction (f := fun v : nonarchAbsVal (K := K) ↦ ⨆ i, v.val (x i))
      (fun y ↦ 0 ≤ y ∧ y ≤ 1) ⟨zero_le_one, le_rfl⟩
      (fun y z hy hz ↦ ⟨mul_nonneg hy.1 hz.1, by nlinarith [hy.1, hy.2, hz.1, hz.2]⟩)
      fun v ↦ ⟨Real.iSup_nonneg fun _ ↦ v.val.nonneg _, hnon v.val v.prop⟩).2
  have hnn : (0 : ℝ) ≤ ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i) :=
    finprod_nonneg fun v ↦ Real.iSup_nonneg fun _ ↦ v.val.nonneg _
  calc (archAbsVal.map fun v ↦ ⨆ i, v (x i)).prod
          * ∏ᶠ v : nonarchAbsVal (K := K), ⨆ i, v.val (x i)
      ≤ C ^ totalWeight K * 1 := mul_le_mul h1 h2 hnn (by positivity)
    _ = C ^ totalWeight K := mul_one _

 

omit [Finite ι] [Finite ι'] in


 
theorem mulHeight_natCast_le {n : ι → ℕ} {N : ℕ} (hN : 1 ≤ N) (hn : ∀ i, n i ≤ N) :
    mulHeight (fun i ↦ (n i : K)) ≤ (N : ℝ) ^ totalWeight K := by
  refine mulHeight_le_pow_totalWeight (by exact_mod_cast hN) (fun v _ ↦ ?_) fun v hv ↦ ?_
  · exact Real.iSup_le
      (fun i ↦ (v.apply_natCast_le (n i)).trans (by exact_mod_cast hn i)) (by positivity)
  · exact Real.iSup_le
      (fun i ↦ (isNonarchimedean v hv).apply_natCast_le_one (by simp) (by simp)) zero_le_one

 
theorem mulHeight_pow_range (α : K) (d : ℕ) :
    mulHeight (fun k : Fin (d + 1) ↦ α ^ (k : ℕ)) = mulHeight₁ α ^ d := by
  have hx : (fun k : Fin (d + 1) ↦ α ^ (k : ℕ)) ≠ 0 := Function.ne_iff.mpr ⟨0, by simp⟩
  have hy : (![α ^ d, 1] : Fin 2 → K) ≠ 0 := Function.ne_iff.mpr ⟨1, by simp⟩
  have key : ∀ v : AbsoluteValue K ℝ,
      (⨆ k : Fin (d + 1), v (α ^ (k : ℕ))) = ⨆ i : Fin 2, v (![α ^ d, 1] i) := by
    intro v
    have hr : (⨆ i : Fin 2, v (![α ^ d, 1] i)) = max (v α ^ d) 1 := by
      refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
      · fin_cases i <;> simp [map_pow]
      · exact Finite.le_ciSup_of_le 0 (by simp [map_pow])
      · exact Finite.le_ciSup_of_le 1 (by simp)
    rw [hr]
    refine le_antisymm (Real.iSup_le (fun k ↦ ?_) (by positivity)) (max_le ?_ ?_)
    · rw [map_pow]
      rcases le_total (v α) 1 with h | h
      · exact le_trans (pow_le_one₀ (v.nonneg _) h) (le_max_right _ _)
      · exact le_trans (pow_le_pow_right₀ h (by omega)) (le_max_left _ _)
    · exact Finite.le_ciSup_of_le (Fin.last d) (by simp [map_pow])
    · exact Finite.le_ciSup_of_le 0 (by simp)
  rw [mulHeight_eq_of_forall_iSup_eq hx hy key, ← mulHeight₁_pow, mulHeight₁_eq_mulHeight,
    mulHeight_swap]

end Height

 

namespace MvPolynomial

open Height

variable {σ : Type*} [Fintype σ] {F : Type*} [Field F] [Height.AdmissibleAbsValues F]



 
theorem mulHeight_hasseDerivRow_le {d : σ → ℕ} (α : σ → F) {μ : σ →₀ ℕ} (hmu : ∀ j, μ j ≤ d j) :
    Height.mulHeight (hasseDerivRow d α μ)
      ≤ ((2 : ℝ) ^ (∑ j, d j)) ^ Height.totalWeight F
        * ∏ j, Height.mulHeight₁ (α j) ^ d j := by
  have hx : ∀ j : σ,
      (fun k : Fin (d j + 1) ↦ (((k : ℕ).choose (μ j) : ℕ) : F) * α j ^ ((k : ℕ) - μ j)) ≠ 0 := by
    intro j
    have h := hmu j
    exact Function.ne_iff.mpr ⟨⟨μ j, by omega⟩, by simp⟩
  have hfac : ∀ j : σ,
      Height.mulHeight (fun k : Fin (d j + 1) ↦
          (((k : ℕ).choose (μ j) : ℕ) : F) * α j ^ ((k : ℕ) - μ j))
        ≤ ((2 : ℝ) ^ d j) ^ Height.totalWeight F * Height.mulHeight₁ (α j) ^ d j := by
    intro j
    have hmuj := hmu j
    have hsplit :
        (fun k : Fin (d j + 1) ↦ (((k : ℕ).choose (μ j) : ℕ) : F) * α j ^ ((k : ℕ) - μ j))
          = (fun k : Fin (d j + 1) ↦ (((k : ℕ).choose (μ j) : ℕ) : F))
            * (fun k : Fin (d j + 1) ↦ α j ^ ((k : ℕ) - μ j)) := rfl
    have hc : Height.mulHeight (fun k : Fin (d j + 1) ↦ (((k : ℕ).choose (μ j) : ℕ) : F))
        ≤ ((2 : ℝ) ^ d j) ^ Height.totalWeight F := by
      have := Height.mulHeight_natCast_le (K := F)
        (n := fun k : Fin (d j + 1) ↦ (k : ℕ).choose (μ j)) (N := 2 ^ d j) Nat.one_le_two_pow
        fun k ↦ (Nat.choose_le_two_pow _ _).trans (Nat.pow_le_pow_right (by norm_num) (by omega))
      simpa using this
    have hg : Height.mulHeight (fun k : Fin (d j + 1) ↦ α j ^ ((k : ℕ) - μ j))
        ≤ Height.mulHeight₁ (α j) ^ d j := by
      rw [← Height.mulHeight_pow_range (α j) (d j),
        show (fun k : Fin (d j + 1) ↦ α j ^ ((k : ℕ) - μ j))
            = (fun k : Fin (d j + 1) ↦ α j ^ (k : ℕ))
              ∘ fun k : Fin (d j + 1) ↦ (⟨(k : ℕ) - μ j, by omega⟩ : Fin (d j + 1)) from rfl]
      exact Height.mulHeight_comp_le _ _
    calc Height.mulHeight (fun k : Fin (d j + 1) ↦
            (((k : ℕ).choose (μ j) : ℕ) : F) * α j ^ ((k : ℕ) - μ j))
        ≤ Height.mulHeight (fun k : Fin (d j + 1) ↦ (((k : ℕ).choose (μ j) : ℕ) : F))
            * Height.mulHeight (fun k : Fin (d j + 1) ↦ α j ^ ((k : ℕ) - μ j)) := by
          rw [hsplit]; exact Height.mulHeight_mul_le _ _
      _ ≤ ((2 : ℝ) ^ d j) ^ Height.totalWeight F * Height.mulHeight₁ (α j) ^ d j := by gcongr
  rw [baysFunext (hasseDerivRow_eq_prod d α μ), Height.mulHeight_fun_prod_eq hx]
  calc ∏ j, Height.mulHeight (fun k : Fin (d j + 1) ↦
          (((k : ℕ).choose (μ j) : ℕ) : F) * α j ^ ((k : ℕ) - μ j))
      ≤ ∏ j, (((2 : ℝ) ^ d j) ^ Height.totalWeight F * Height.mulHeight₁ (α j) ^ d j) :=
        Finset.prod_le_prod₀ (fun j _ ↦ (Height.mulHeight_pos _).le) fun j _ ↦ hfac j
    _ = ((2 : ℝ) ^ (∑ j, d j)) ^ Height.totalWeight F * ∏ j, Height.mulHeight₁ (α j) ^ d j := by
        rw [Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow_eq_pow_sum]

 

section Acceptance

 
example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] (α : K) :
    Height.mulHeight (fun k : Fin 4 ↦ α ^ (k : ℕ)) = Height.mulHeight₁ α ^ 3 :=
  Height.mulHeight_pow_range α 3


 
example {K : Type*} [Field K] [Height.AdmissibleAbsValues K] {ι : Type*} [Finite ι] {x : ι → K}
    (h : ∀ v : AbsoluteValue K ℝ, (⨆ i, v (x i)) ≤ 1) : Height.mulHeight x = 1 :=
  le_antisymm
    (by simpa using
      Height.mulHeight_le_pow_totalWeight le_rfl (fun v _ ↦ h v) fun v _ ↦ h v)
    (Height.one_le_mulHeight x)

end Acceptance

end MvPolynomial

end
end
end BaysSec_160

section BaysSec_161




 























































 

 public section

open Finset

namespace MvPolynomial

variable {σ : Type*} [Fintype σ] {K : Type*} [Field K]


omit [Fintype σ] in
 
theorem map_hasseDeriv {R S : Type*} [CommSemiring R] [CommSemiring S] (f : R →+* S)
    (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    map f (hasseDeriv μ P) = hasseDeriv μ (map f P) := by
  ext n
  rw [coeff_map, hasseDeriv_coeff, hasseDeriv_coeff, coeff_map, map_mul, map_natCast]


 
theorem card_support_le {d : σ → ℕ} {P : MvPolynomial σ K} (hP : ∀ j, P.degreeOf j ≤ d j) :
    (Finset.card P.support) ≤ ∏ j, (d j + 1) := by
  classical
  have hsub : P.support ⊆ Finset.image (boxMonomial d) Finset.univ := fun ν hν ↦ by
    obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hP hν
    exact Finset.mem_image_of_mem _ (Finset.mem_univ I)
  calc (Finset.card P.support) ≤ (Finset.card (Finset.image (boxMonomial d) (Finset.univ : Finset (∀ j, Fin (d j + 1))))) :=
        Finset.card_le_card hsub
    _ ≤ (Finset.card (Finset.univ : Finset (∀ j, Fin (d j + 1)))) := Finset.card_image_le
    _ = ∏ j, (d j + 1) := by simp [Fintype.card_pi]

 
theorem totalDegree_le_sum {d : σ → ℕ} {P : MvPolynomial σ K} (hP : ∀ j, P.degreeOf j ≤ d j) :
    P.totalDegree ≤ ∑ j, d j := by
  refine Finset.sup_le fun ν hν ↦ ?_
  rw [Finsupp.sum_fintype _ _ fun _ ↦ rfl]
  exact Finset.sum_le_sum fun j _ ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)

 
private theorem bp161_apply_term_le (v : AbsoluteValue K ℝ) {d : σ → ℕ} {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ d j) (x : σ → K) {ν : σ →₀ ℕ} (hν : ν ∈ P.support) :
    v (P.coeff ν * ∏ j, x j ^ ν j)
      ≤ (⨆ μ, v (P.coeff μ)) * ∏ j, max (v (x j)) 1 ^ d j := by
  have hle : ∀ j, ν j ≤ d j := fun j ↦ le_trans (degreeOf_le_iff.mp le_rfl ν hν) (hP j)
  have hcoeff : v (P.coeff ν) ≤ ⨆ μ, v (P.coeff μ) :=
    le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) ν
  have hprod : (∏ j, v (x j) ^ ν j) ≤ ∏ j, max (v (x j)) 1 ^ d j := by
    refine Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (v.nonneg _) _) fun j _ ↦ ?_
    calc v (x j) ^ ν j ≤ max (v (x j)) 1 ^ ν j :=
          pow_le_pow_left₀ (v.nonneg _) (le_max_left _ _) _
      _ ≤ max (v (x j)) 1 ^ d j := pow_le_pow_right₀ (le_max_right _ _) (hle j)
  rw [map_mul, map_prod]
  simp only [map_pow]
  exact mul_le_mul hcoeff hprod (Finset.prod_nonneg fun j _ ↦ by positivity)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)

 
theorem apply_eval_le (v : AbsoluteValue K ℝ) {d : σ → ℕ} {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ d j) (x : σ → K) :
    v (eval x P) ≤ (∏ j, ((d j : ℝ) + 1)) * (⨆ ν, v (P.coeff ν))
      * ∏ j, max (v (x j)) 1 ^ d j := by
  have hnn : (0 : ℝ) ≤ (⨆ ν, v (P.coeff ν)) * ∏ j, max (v (x j)) 1 ^ d j :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
      (Finset.prod_nonneg fun j _ ↦ by positivity)
  rw [eval_eq', mul_assoc]
  calc v (∑ ν ∈ P.support, P.coeff ν * ∏ j, x j ^ ν j)
      ≤ ∑ ν ∈ P.support, v (P.coeff ν * ∏ j, x j ^ ν j) := v.sum_le _ _
    _ ≤ ∑ _ν ∈ P.support, (⨆ μ, v (P.coeff μ)) * ∏ j, max (v (x j)) 1 ^ d j :=
        Finset.sum_le_sum fun ν hν ↦ bp161_apply_term_le v hP x hν
    _ = ((Finset.card P.support) : ℝ) * ((⨆ μ, v (P.coeff μ)) * ∏ j, max (v (x j)) 1 ^ d j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ j, ((d j : ℝ) + 1)) * ((⨆ μ, v (P.coeff μ)) * ∏ j, max (v (x j)) 1 ^ d j) := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        calc ((Finset.card P.support) : ℝ) ≤ ((∏ j, (d j + 1) : ℕ) : ℝ) := by
              exact_mod_cast card_support_le hP
          _ = ∏ j, ((d j : ℝ) + 1) := by push_cast; ring

 
theorem apply_eval_le_of_isNonarchimedean {v : AbsoluteValue K ℝ} (hv : IsNonarchimedean v)
    {d : σ → ℕ} {P : MvPolynomial σ K} (hP : ∀ j, P.degreeOf j ≤ d j) (x : σ → K) :
    v (eval x P) ≤ (⨆ ν, v (P.coeff ν)) * ∏ j, max (v (x j)) 1 ^ d j := by
  have hnn : (0 : ℝ) ≤ (⨆ ν, v (P.coeff ν)) * ∏ j, max (v (x j)) 1 ^ d j :=
    mul_nonneg (Real.iSup_nonneg fun _ ↦ v.nonneg _)
      (Finset.prod_nonneg fun j _ ↦ by positivity)
  rcases eq_or_ne P 0 with rfl | hP0
  · rw [map_zero, AbsoluteValue.map_zero]
    exact hnn
  rw [eval_eq']
  obtain ⟨ν, hν, hle⟩ :=
    hv.finset_image_add_of_nonempty (fun ν ↦ P.coeff ν * ∏ j, x j ^ ν j)
      (support_nonempty.mpr hP0)
  exact le_trans hle (bp161_apply_term_le v hP x hν)



 
theorem iSup_coeff_boxMonomial (v : AbsoluteValue K ℝ) {d : σ → ℕ} {P : MvPolynomial σ K}
    (hP : ∀ j, P.degreeOf j ≤ d j) :
    (⨆ I : (∀ j, Fin (d j + 1)), v (P.coeff (boxMonomial d I))) = ⨆ ν, v (P.coeff ν) := by
  refine le_antisymm (Real.iSup_le (fun I ↦ le_ciSup (Finsupp.bddAbove_range_apply P.coeff v) _)
    (Real.iSup_nonneg fun _ ↦ v.nonneg _)) ?_
  refine Real.iSup_le (fun ν ↦ ?_) (Real.iSup_nonneg fun _ ↦ v.nonneg _)
  rcases eq_or_ne (P.coeff ν) 0 with h | h
  · rw [h, AbsoluteValue.map_zero]
    exact Real.iSup_nonneg fun _ ↦ v.nonneg _
  · obtain ⟨I, rfl⟩ := mem_range_boxMonomial_of_mem_support hP (mem_support_iff.mpr h)
    exact le_ciSup (Set.Finite.bddAbove (Set.finite_range
      fun I : (∀ j, Fin (d j + 1)) ↦ v (P.coeff (boxMonomial d I)))) I

 

section Taylor

variable {F : Type*} [Field F]

 
theorem exists_apply_eval_le_taylor (W : AbsoluteValue F ℝ) {d : σ → ℕ}
    {Q : MvPolynomial σ F} (hQ : ∀ j, Q.degreeOf j ≤ d j) (a b : σ → F)
    (hb : eval b Q ≠ 0) :
    ∃ ν : σ →₀ ℕ, (∀ j, ν j ≤ d j) ∧ eval a (hasseDeriv ν Q) ≠ 0 ∧
      W (eval b Q) ≤ (∏ j, ((d j : ℝ) + 1))
        * (W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j) := by
  classical
  set s : Finset (σ →₀ ℕ) := Finset.image (boxMonomial d) Finset.univ with hsdef
  have hmem : ∀ μ : σ →₀ ℕ, hasseDeriv μ Q ≠ 0 → μ ∈ s := by
    intro μ hμ
    have hle : ∀ j, μ j ≤ d j := fun j ↦ by
      by_contra hlt
      exact hμ (hasseDeriv_eq_zero_of_lt (lt_of_le_of_lt (hQ j) (not_le.mp hlt)))
    obtain ⟨I, rfl⟩ := exists_boxMonomial_eq hle
    exact Finset.mem_image_of_mem _ (Finset.mem_univ I)
  have hbox : ∀ μ ∈ s, ∀ j, μ j ≤ d j := by
    intro μ hμ j
    obtain ⟨I, _, rfl⟩ := Finset.mem_image.mp hμ
    exact boxMonomial_le d I j
  have hexp : eval b Q = ∑ μ ∈ s, eval a (hasseDeriv μ Q) * ∏ j, (b j - a j) ^ μ j := by
    have hab : a + (b - a) = b := by
      funext j
      simp only [Pi.add_apply, Pi.sub_apply]
      ring
    have := eval_add_eq_sum_hasseDeriv Q a (b - a) hmem
    rw [hab] at this
    rw [this]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    congr 1
    exact Finsupp.prod_of_support_subset μ (Finset.subset_univ _) _ fun j _ ↦ pow_zero _
  set s' : Finset (σ →₀ ℕ) := s.filter fun μ ↦ eval a (hasseDeriv μ Q) ≠ 0 with hs'def
  have hexp' : eval b Q = ∑ μ ∈ s', eval a (hasseDeriv μ Q) * ∏ j, (b j - a j) ^ μ j := by
    rw [hexp]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun μ hμ hμ' ↦ ?_).symm
    simp only [Finset.mem_filter, not_and, not_not] at hμ'
    rw [hμ' hμ, zero_mul]
  have hne : s'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    rintro h
    rw [h, Finset.sum_empty] at hexp'
    exact hb hexp'
  obtain ⟨ν, hν, hmax⟩ := s'.exists_max_image
    (fun μ ↦ W (eval a (hasseDeriv μ Q)) * ∏ j, W (b j - a j) ^ μ j) hne
  have hνs : ν ∈ s := Finset.mem_of_mem_filter _ hν
  have hνne : eval a (hasseDeriv ν Q) ≠ 0 := (Finset.mem_filter.mp hν).2
  refine ⟨ν, hbox ν hνs, hνne, ?_⟩
  have hnn : (0 : ℝ) ≤ W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j :=
    mul_nonneg (W.nonneg _) (Finset.prod_nonneg fun j _ ↦ pow_nonneg (W.nonneg _) _)
  calc W (eval b Q)
      = W (∑ μ ∈ s', eval a (hasseDeriv μ Q) * ∏ j, (b j - a j) ^ μ j) := by rw [← hexp']
    _ ≤ ∑ μ ∈ s', W (eval a (hasseDeriv μ Q) * ∏ j, (b j - a j) ^ μ j) := W.sum_le _ _
    _ ≤ ∑ _μ ∈ s', W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j := by
        refine Finset.sum_le_sum fun μ hμ ↦ ?_
        rw [map_mul, map_prod]
        simp only [map_pow]
        exact hmax μ hμ
    _ = ((Finset.card s') : ℝ) * (W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (∏ j, ((d j : ℝ) + 1)) * (W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j) := by
        refine mul_le_mul_of_nonneg_right ?_ hnn
        have h1 : (Finset.card s') ≤ ∏ j, (d j + 1) := by
          calc (Finset.card s') ≤ (Finset.card s) := Finset.card_filter_le _ _
            _ ≤ (Finset.card (Finset.univ : Finset (∀ j, Fin (d j + 1)))) := Finset.card_image_le
            _ = ∏ j, (d j + 1) := by simp [Fintype.card_pi]
        calc ((Finset.card s') : ℝ) ≤ ((∏ j, (d j + 1) : ℕ) : ℝ) := by exact_mod_cast h1
          _ = ∏ j, ((d j : ℝ) + 1) := by push_cast; ring

 
theorem apply_eval_hasseDeriv_le (W : AbsoluteValue F ℝ) {d : σ → ℕ} {Q : MvPolynomial σ F}
    (hQ : ∀ j, Q.degreeOf j ≤ d j) (a : σ → F) (ν : σ →₀ ℕ) :
    W (eval a (hasseDeriv ν Q))
      ≤ (∏ j, ((d j : ℝ) + 1)) * (2 ^ (∑ j, d j) * ⨆ μ, W (Q.coeff μ))
        * ∏ j, max (W (a j)) 1 ^ d j := by
  have hdeg : ∀ j, (hasseDeriv ν Q).degreeOf j ≤ d j := fun j ↦
    le_trans (le_trans (degreeOf_hasseDeriv_le ν Q j) (Nat.sub_le _ _)) (hQ j)
  refine le_trans (apply_eval_le W hdeg a) ?_
  have hstep : (⨆ μ, W ((hasseDeriv ν Q).coeff μ)) ≤ 2 ^ (∑ j, d j) * ⨆ μ, W (Q.coeff μ) := by
    refine le_trans (iSup_coeff_hasseDeriv_le W ν Q) ?_
    refine mul_le_mul_of_nonneg_right ?_ (Real.iSup_nonneg fun _ ↦ W.nonneg _)
    exact pow_le_pow_right₀ one_le_two (totalDegree_le_sum hQ)
  have hM : (0 : ℝ) ≤ ∏ j, ((d j : ℝ) + 1) := Finset.prod_nonneg fun j _ ↦ by positivity
  have hP : (0 : ℝ) ≤ ∏ j, max (W (a j)) 1 ^ d j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hstep hM) hP

 
theorem prod_apply_sub_le (W : AbsoluteValue F ℝ) {d : σ → ℕ} {ν : σ →₀ ℕ}
    (hν : ∀ j, ν j ≤ d j) (a b : σ → F) :
    (∏ j, W (b j - a j) ^ ν j)
      ≤ 2 ^ (∑ j, d j) * (∏ j, max (W (a j)) 1 ^ d j) * (∏ j, max (W (b j)) 1 ^ d j)
        * ∏ j, min 1 (W (b j - a j)) ^ ν j := by
  have key : ∀ j, W (b j - a j) ^ ν j
      ≤ 2 ^ d j * max (W (a j)) 1 ^ d j * max (W (b j)) 1 ^ d j
        * min 1 (W (b j - a j)) ^ ν j := by
    intro j
    have ha1 : (1 : ℝ) ≤ max (W (a j)) 1 := le_max_right _ _
    have hb1 : (1 : ℝ) ≤ max (W (b j)) 1 := le_max_right _ _
    have hsplit : W (b j - a j) = min 1 (W (b j - a j)) * max (W (b j - a j)) 1 := by
      rw [max_comm, min_mul_max, one_mul]
    have htri : W (b j - a j) ≤ W (b j) + W (a j) := by
      simpa using W.sub_le (b j) 0 (a j)
    have h2 : max (W (b j - a j)) 1 ≤ 2 * max (W (a j)) 1 * max (W (b j)) 1 := by
      refine max_le (le_trans htri ?_) ?_
      · calc W (b j) + W (a j) ≤ max (W (b j)) 1 + max (W (a j)) 1 := by
              gcongr <;> exact le_max_left _ _
          _ ≤ 2 * max (W (a j)) 1 * max (W (b j)) 1 := by nlinarith
      · nlinarith
    have hmin0 : (0 : ℝ) ≤ min 1 (W (b j - a j)) := le_min zero_le_one (W.nonneg _)
    have hpow : W (b j - a j) ^ ν j
        = min 1 (W (b j - a j)) ^ ν j * max (W (b j - a j)) 1 ^ ν j := by
      rw [← mul_pow, ← hsplit]
    calc W (b j - a j) ^ ν j
        = min 1 (W (b j - a j)) ^ ν j * max (W (b j - a j)) 1 ^ ν j := hpow
      _ ≤ min 1 (W (b j - a j)) ^ ν j * (2 * max (W (a j)) 1 * max (W (b j)) 1) ^ d j := by
          refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hmin0 _)
          calc max (W (b j - a j)) 1 ^ ν j
              ≤ (2 * max (W (a j)) 1 * max (W (b j)) 1) ^ ν j :=
                pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _)) h2 _
            _ ≤ (2 * max (W (a j)) 1 * max (W (b j)) 1) ^ d j :=
                pow_le_pow_right₀ (by nlinarith) (hν j)
      _ = 2 ^ d j * max (W (a j)) 1 ^ d j * max (W (b j)) 1 ^ d j
            * min 1 (W (b j - a j)) ^ ν j := by
          rw [mul_pow, mul_pow]
          ring
  calc (∏ j, W (b j - a j) ^ ν j)
      ≤ ∏ j, (2 ^ d j * max (W (a j)) 1 ^ d j * max (W (b j)) 1 ^ d j
          * min 1 (W (b j - a j)) ^ ν j) :=
        Finset.prod_le_prod₀ (fun j _ ↦ pow_nonneg (W.nonneg _) _) fun j _ ↦ key j
    _ = 2 ^ (∑ j, d j) * (∏ j, max (W (a j)) 1 ^ d j) * (∏ j, max (W (b j)) 1 ^ d j)
          * ∏ j, min 1 (W (b j - a j)) ^ ν j := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_mul_distrib,
          Finset.prod_pow_eq_pow_sum]

 
theorem exists_apply_eval_le_of_sub (W : AbsoluteValue F ℝ) {d : σ → ℕ} {Q : MvPolynomial σ F}
    (hQ : ∀ j, Q.degreeOf j ≤ d j) (a b : σ → F) (hb : eval b Q ≠ 0) :
    ∃ ν : σ →₀ ℕ, (∀ j, ν j ≤ d j) ∧ eval a (hasseDeriv ν Q) ≠ 0 ∧
      W (eval b Q) ≤ (∏ j, ((d j : ℝ) + 1)) ^ 2 * 4 ^ (∑ j, d j) * (⨆ μ, W (Q.coeff μ))
        * (∏ j, max (W (a j)) 1 ^ d j) ^ 2 * (∏ j, max (W (b j)) 1 ^ d j)
        * ∏ j, min 1 (W (b j - a j)) ^ ν j := by
  obtain ⟨ν, hν, hνne, hbound⟩ := exists_apply_eval_le_taylor W hQ a b hb
  refine ⟨ν, hν, hνne, le_trans hbound ?_⟩
  have hM : (0 : ℝ) ≤ ∏ j, ((d j : ℝ) + 1) := Finset.prod_nonneg fun j _ ↦ by positivity
  have hPa : (0 : ℝ) ≤ ∏ j, max (W (a j)) 1 ^ d j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hPb : (0 : ℝ) ≤ ∏ j, max (W (b j)) 1 ^ d j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
  have hPm : (0 : ℝ) ≤ ∏ j, min 1 (W (b j - a j)) ^ ν j :=
    Finset.prod_nonneg fun j _ ↦ pow_nonneg (le_min zero_le_one (W.nonneg _)) _
  have hQn : (0 : ℝ) ≤ ⨆ μ, W (Q.coeff μ) := Real.iSup_nonneg fun _ ↦ W.nonneg _
  have h1 := apply_eval_hasseDeriv_le W hQ a ν
  have h2 := prod_apply_sub_le W hν a b
  have hfour : (4 : ℝ) ^ (∑ j, d j) = 2 ^ (∑ j, d j) * 2 ^ (∑ j, d j) := by
    rw [← mul_pow]; norm_num
  calc (∏ j, ((d j : ℝ) + 1)) * (W (eval a (hasseDeriv ν Q)) * ∏ j, W (b j - a j) ^ ν j)
      ≤ (∏ j, ((d j : ℝ) + 1))
          * (((∏ j, ((d j : ℝ) + 1)) * (2 ^ (∑ j, d j) * ⨆ μ, W (Q.coeff μ))
              * ∏ j, max (W (a j)) 1 ^ d j)
            * (2 ^ (∑ j, d j) * (∏ j, max (W (a j)) 1 ^ d j)
              * (∏ j, max (W (b j)) 1 ^ d j) * ∏ j, min 1 (W (b j - a j)) ^ ν j)) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 ?_ ?_) hM
        · exact Finset.prod_nonneg fun j _ ↦ pow_nonneg (W.nonneg _) _
        · positivity
    _ = (∏ j, ((d j : ℝ) + 1)) ^ 2 * 4 ^ (∑ j, d j) * (⨆ μ, W (Q.coeff μ))
          * (∏ j, max (W (a j)) 1 ^ d j) ^ 2 * (∏ j, max (W (b j)) 1 ^ d j)
          * ∏ j, min 1 (W (b j - a j)) ^ ν j := by
        rw [hfour]; ring

end Taylor

end MvPolynomial

end
end BaysSec_161

section BaysSec_162




 






































































































 

public section

open IsDedekindDomain Module
open scoped nonZeroDivisors

namespace NumberField

variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))








 



 
end NumberField
end
section BaysRootTmp_162_137
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
 noncomputable def Set.unitValuation : Additive ↥(S.unit K) →+ (↥S → ℤ) :=
  AddMonoidHom.mk'
    (fun x v => Multiplicative.toAdd ((v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero
      ((Additive.toMul x : ↥(S.unit K)) : Kˣ)))
    (fun x y => by funext v; simp [map_mul])

end BaysRootTmp_162_137
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_143
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.unitValuation_apply (x : ↥(S.unit K)) (v : ↥S) :
    S.unitValuation (Additive.ofMul x) v =
      Multiplicative.toAdd ((v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (x : Kˣ)) := rfl

 
end BaysRootTmp_162_143
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_148
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.unitValuation_apply_eq_zero_iff (x : ↥(S.unit K)) (v : ↥S) :
    S.unitValuation (Additive.ofMul x) v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuation K ((x : Kˣ) : K) = 1 := by
  have h : S.unitValuation (Additive.ofMul x) v = 0 ↔
      (v : HeightOneSpectrum (𝓞 K)).valuationOfNeZero (x : Kˣ) = 1 := Iff.rfl
  rw [h, ← WithZero.coe_inj, HeightOneSpectrum.valuationOfNeZero_eq, WithZero.coe_one]

 
 noncomputable def Set.unitValuationₗ : Additive ↥(S.unit K) →ₗ[ℤ] (↥S → ℤ) :=
  (S.unitValuation).toIntLinearMap



 

 
 noncomputable def Set.unitOfUnits : (𝓞 K)ˣ →* ↥(S.unit K) :=
  MonoidHom.codRestrict (Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K)) (S.unit K)
    fun u _ _ => NumberField.Units.valuation_eq_one _ u

end BaysRootTmp_162_148
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_169
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
@[simp]
theorem Set.unitOfUnits_apply (u : (𝓞 K)ˣ) :
    ((S.unitOfUnits u : ↥(S.unit K)) : Kˣ)
      = Units.map (algebraMap (𝓞 K) K : (𝓞 K) →* K) u := rfl

end BaysRootTmp_162_169
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_173
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.unitOfUnits_injective : Function.Injective (S.unitOfUnits) := by
  intro u u' h
  have hK := congrArg (fun y => ((y : ↥(S.unit K)) : Kˣ)) h
  simp only [Set.unitOfUnits_apply] at hK
  exact Units.map_injective (FaithfulSMul.algebraMap_injective (𝓞 K) K) hK

 
end BaysRootTmp_162_173
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_180
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
noncomputable def Set.unitOfUnitsₗ : Additive (𝓞 K)ˣ →ₗ[ℤ] Additive ↥(S.unit K) :=
  (MonoidHom.toAdditive (S.unitOfUnits)).toIntLinearMap

end BaysRootTmp_162_180
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_183
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.unitOfUnitsₗ_injective : Function.Injective (S.unitOfUnitsₗ) :=
  fun _ _ h => S.unitOfUnits_injective h



 
end BaysRootTmp_162_183
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_189
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.range_unitOfUnitsₗ :
    LinearMap.range (S.unitOfUnitsₗ) = LinearMap.ker (S.unitValuationₗ) := by
  ext x
  simp only [LinearMap.mem_range, LinearMap.mem_ker]
  constructor
  · rintro ⟨u, rfl⟩
    funext v
    exact (S.unitValuation_apply_eq_zero_iff _ v).mpr
      (NumberField.Units.valuation_eq_one _ (Additive.toMul u))
  · intro hx
    have hall : ∀ v : HeightOneSpectrum (𝓞 K),
        v.valuation K ((((Additive.toMul x : ↥(S.unit K)) : Kˣ) : K)) = 1 := by
      intro v
      by_cases hv : v ∈ S
      · exact (S.unitValuation_apply_eq_zero_iff _ ⟨v, hv⟩).mp (congrFun hx ⟨v, hv⟩)
      · exact (Additive.toMul x).2 v hv
    obtain ⟨u, hu⟩ := Set.mem_unit_empty_iff.mp fun v _ => hall v
    exact ⟨Additive.ofMul u, Additive.toMul.injective (Subtype.ext (Units.ext hu))⟩

 
end BaysRootTmp_162_189
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_209
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
noncomputable def Set.unitKerEquiv :
    Additive (𝓞 K)ˣ ≃ₗ[ℤ] ↥(LinearMap.ker (S.unitValuationₗ)) :=
  (LinearEquiv.ofInjective _ S.unitOfUnitsₗ_injective).trans
    (LinearEquiv.ofEq _ _ S.range_unitOfUnitsₗ)

 
end BaysRootTmp_162_209
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_215
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.finrank_ker_unitValuationₗ :
    finrank ℤ ↥(LinearMap.ker (S.unitValuationₗ)) = NumberField.Units.rank K := by
  rw [← LinearEquiv.finrank_eq S.unitKerEquiv, NumberField.Units.finrank_eq]



 






 
end BaysRootTmp_162_215
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

theorem exists_mem_asIdeal_iff_eq (v₀ : HeightOneSpectrum (𝓞 K)) :
    ∃ a : 𝓞 K, a ≠ 0 ∧ ∀ w : HeightOneSpectrum (𝓞 K), a ∈ w.asIdeal ↔ w = v₀ := by
  have hI0 : v₀.asIdeal ≠ 0 := v₀.ne_bot
  have hImem : v₀.asIdeal ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_of_ne_zero hI0
  set c := ClassGroup.mk0 (⟨v₀.asIdeal, hImem⟩ : (Ideal (𝓞 K))⁰) with hc
  have hpos : 0 < orderOf c := orderOf_pos c
  have hprin : (v₀.asIdeal ^ orderOf c).IsPrincipal := by
    rw [← ClassGroup.mk0_eq_one_iff (pow_mem hImem (orderOf c)), ← SubmonoidClass.mk_pow, map_pow]
    exact pow_orderOf_eq_one c
  obtain ⟨a, ha⟩ := hprin
  have hpowne : v₀.asIdeal ^ orderOf c ≠ ⊥ := pow_ne_zero _ hI0
  have hane : a ≠ 0 := by
    rintro rfl
    rw [Submodule.span_singleton_eq_bot.mpr rfl] at ha
    exact hpowne ha
  refine ⟨a, hane, fun w ↦ ⟨fun hmem ↦ ?_, fun hw ↦ ?_⟩⟩
  · have hle : v₀.asIdeal ^ orderOf c ≤ w.asIdeal := by
      rw [ha]; exact (Submodule.span_singleton_le_iff_mem _ _).mpr hmem
    exact HeightOneSpectrum.ext
      (v₀.isMaximal.eq_of_le w.isPrime.ne_top (Ideal.IsPrime.le_of_pow_le hle)).symm
  · subst hw
    have hle : (𝓞 K ∙ a) ≤ w.asIdeal := by
      rw [← ha]; exact Ideal.pow_le_self hpos.ne'
    exact hle (Submodule.mem_span_singleton_self a)



 
end NumberField
end
section BaysRootTmp_162_257
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.exists_unitValuation_apply_ne_zero (v₀ : ↥S) :
    ∃ y : Additive ↥(S.unit K), S.unitValuation y v₀ ≠ 0 ∧
      ∀ v : ↥S, v ≠ v₀ → S.unitValuation y v = 0 := by
  obtain ⟨a, hane, ha⟩ := exists_mem_asIdeal_iff_eq (K := K) (v₀ : HeightOneSpectrum (𝓞 K))
  have hmem : a ∈ (v₀ : HeightOneSpectrum (𝓞 K)).asIdeal := (ha _).mpr rfl
  have hnot : ∀ w : HeightOneSpectrum (𝓞 K), w ≠ (v₀ : HeightOneSpectrum (𝓞 K)) →
      a ∉ w.asIdeal := fun w hw hw' ↦ hw ((ha w).mp hw')
  have hK : algebraMap (𝓞 K) K a ≠ 0 :=
    fun h => hane ((injective_iff_map_eq_zero _).mp
      (FaithfulSMul.algebraMap_injective (𝓞 K) K) a h)
  have hx : (Units.mk0 (algebraMap (𝓞 K) K a) hK) ∈ S.unit K := fun w hw =>
    (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr (hnot w fun h => hw (h ▸ v₀.2))
  refine ⟨Additive.ofMul ⟨_, hx⟩, ?_, ?_⟩
  · rw [Ne, S.unitValuation_apply_eq_zero_iff ⟨_, hx⟩ v₀]
    exact fun h => ((HeightOneSpectrum.valuation_eq_one_iff_notMem _).mp h) hmem
  · intro v hv
    rw [S.unitValuation_apply_eq_zero_iff ⟨_, hx⟩ v]
    exact (HeightOneSpectrum.valuation_eq_one_iff_notMem _).mpr
      (hnot v fun h => hv (Subtype.ext h))



 
end BaysRootTmp_162_257
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_280
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.exists_mem_unit_finitePlace (v₀ : ↥S) :
    ∃ y : ↥(S.unit K),
      NumberField.FinitePlace.mk (v₀ : HeightOneSpectrum (𝓞 K)) ((y : Kˣ) : K) ≠ 1 ∧
      ∀ v : ↥S, v ≠ v₀ →
        NumberField.FinitePlace.mk (v : HeightOneSpectrum (𝓞 K)) ((y : Kˣ) : K) = 1 := by
  obtain ⟨y, hy0, hy⟩ := S.exists_unitValuation_apply_ne_zero v₀
  refine ⟨Additive.toMul y, ?_, ?_⟩
  · exact fun h => hy0 ((S.unitValuation_apply_eq_zero_iff _ v₀).mpr
      ((FinitePlace.mk_apply_eq_one_iff _ _).mp h))
  · exact fun v hv => (FinitePlace.mk_apply_eq_one_iff _ _).mpr
      ((S.unitValuation_apply_eq_zero_iff _ v).mp (hy v hv))



 
end BaysRootTmp_162_280
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_295
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.finrank_range_unitValuationₗ (hS : S.Finite) :
    finrank ℤ ↥(LinearMap.range (S.unitValuationₗ)) = Nat.card S := by
  classical
  have := hS.fintype
  choose y hy0 hy using S.exists_unitValuation_apply_ne_zero
  set c : ↥S → ℤ := fun v => S.unitValuation (y v) v with hcdef
  have hC : (∏ v, c v) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun v _ => hy0 v
  have hmem : ∀ z : ↥S → ℤ, (∏ v, c v) • z ∈ LinearMap.range (S.unitValuationₗ) := by
    intro z
    have key : (∏ v, c v) • z
        = ∑ v : ↥S, ((∏ u ∈ Finset.univ.erase v, c u) * z v) • (S.unitValuationₗ (y v)) := by
      funext w
      simp only [Pi.smul_apply, Finset.sum_apply, smul_eq_mul]
      rw [Finset.sum_eq_single w]
      · rw [show S.unitValuationₗ (y w) w = c w from rfl, mul_assoc, mul_comm (z w) (c w),
          ← mul_assoc, Finset.prod_erase_mul _ _ (Finset.mem_univ w)]
      · intro v _ hvw
        rw [show S.unitValuationₗ (y v) w = S.unitValuation (y v) w from rfl,
          hy v w (Ne.symm hvw), mul_zero]
      · intro h; exact absurd (Finset.mem_univ w) h
    rw [key]
    exact Submodule.sum_mem _ fun v _ => Submodule.smul_mem _ _ (LinearMap.mem_range_self _ _)
  have hrank : Module.rank ℤ ((↥S → ℤ) ⧸ LinearMap.range (S.unitValuationₗ)) = 0 := by
    rw [rank_eq_zero_iff]
    intro q
    refine ⟨∏ v, c v, hC, ?_⟩
    induction q using Submodule.Quotient.induction_on with
    | H z => exact (Submodule.Quotient.mk_eq_zero _).mpr (hmem z)
  have hq : finrank ℤ ((↥S → ℤ) ⧸ LinearMap.range (S.unitValuationₗ)) = 0 := by
    simp [Module.finrank, hrank]
  have key := Submodule.finrank_quotient_add_finrank (R := ℤ) (LinearMap.range (S.unitValuationₗ))
  rw [hq, zero_add, Module.finrank_fintype_fun_eq_card] at key
  rw [Nat.card_eq_fintype_card]
  exact key



 



 
end BaysRootTmp_162_295
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_337
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.unit_moduleFinite (hS : S.Finite) :
    Module.Finite ℤ (Additive ↥(S.unit K)) := by
  have := hS.fintype
  have h1 : Module.Finite ℤ ↥(LinearMap.ker (S.unitValuationₗ)) :=
    Module.Finite.equiv S.unitKerEquiv
  have h2 : Module.Finite ℤ ((Additive ↥(S.unit K)) ⧸ LinearMap.ker (S.unitValuationₗ)) :=
    Module.Finite.equiv (LinearMap.quotKerEquivRange (S.unitValuationₗ)).symm
  exact Module.Finite.of_submodule_quotient (LinearMap.ker (S.unitValuationₗ))


 
end BaysRootTmp_162_337
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_348
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.unit_fg (hS : S.Finite) : Group.FG ↥(S.unit K) := by
  rw [GroupFG.iff_add_fg, ← Module.Finite.iff_addGroup_fg]
  exact S.unit_moduleFinite hS




 
end BaysRootTmp_162_348
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_356
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.unit_finrank_numberField (hS : S.Finite) :
    finrank ℤ (Additive ↥(S.unit K)) = NumberField.Units.rank K + Nat.card S := by
  have := hS.fintype
  have hfin := S.unit_moduleFinite hS
  have key := Submodule.finrank_quotient_add_finrank (R := ℤ) (LinearMap.ker (S.unitValuationₗ))
  rw [LinearEquiv.finrank_eq (LinearMap.quotKerEquivRange (S.unitValuationₗ)),
    S.finrank_range_unitValuationₗ hS, S.finrank_ker_unitValuationₗ] at key
  omega



 


 
end BaysRootTmp_162_356
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_371
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Submodule.ofMul_mem_torsion_int_iff {G : Type*} [CommGroup G] {g : G} :
    Additive.ofMul g ∈ Submodule.torsion ℤ (Additive G) ↔ g ∈ CommGroup.torsion G := by
  rw [← Submodule.mem_toAddSubgroup, Submodule.torsion_int, AddCommGroup.mem_torsion,
    isOfFinAddOrder_ofMul_iff, CommGroup.mem_torsion]





 
end BaysRootTmp_162_371
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_381
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.exists_unit_fundSystem (hS : S.Finite) :
    ∃ ε : Fin (NumberField.Units.rank K + Nat.card S) → ↥(S.unit K),
      ∀ x : ↥(S.unit K), ∃! e : Fin (NumberField.Units.rank K + Nat.card S) → ℤ,
        ∃ ζ ∈ CommGroup.torsion ↥(S.unit K), x = ζ * ∏ i, ε i ^ e i := by
  classical
  have hfin := S.unit_moduleFinite hS
  have hrank : finrank ℤ ((Additive ↥(S.unit K)) ⧸ Submodule.torsion ℤ (Additive ↥(S.unit K)))
      = NumberField.Units.rank K + Nat.card S := by
    rw [finrank_quotient_eq_of_le_torsion (le_refl _), S.unit_finrank_numberField hS]
  let b : Basis (Fin (NumberField.Units.rank K + Nat.card S)) ℤ
      ((Additive ↥(S.unit K)) ⧸ Submodule.torsion ℤ (Additive ↥(S.unit K))) :=
    Basis.reindex (Module.Free.chooseBasis ℤ _) (Fintype.equivOfCardEq (by
      rw [← Module.finrank_eq_card_chooseBasisIndex, hrank, Fintype.card_fin]))
  choose m hm using fun i => Submodule.mkQ_surjective
    (Submodule.torsion ℤ (Additive ↥(S.unit K))) (b i)
  have hzero : ∀ g : ↥(S.unit K), g ∈ CommGroup.torsion ↥(S.unit K) →
      (Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul g) = 0 := fun g hg => by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.ofMul_mem_torsion_int_iff.mpr hg
  refine ⟨fun i => Additive.toMul (m i), fun x => ?_⟩
  have hprod : ∀ e : Fin (NumberField.Units.rank K + Nat.card S) → ℤ,
      (Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ
        (Additive.ofMul (∏ i, (Additive.toMul (m i)) ^ e i)) = ∑ i, e i • b i := by
    intro e
    rw [ofMul_prod, map_sum]
    exact Finset.sum_congr rfl fun i _ => by
      simp only [ofMul_zpow, map_zsmul, ofMul_toMul, hm]
  refine ⟨b.repr ((Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul x)), ?_, ?_⟩
  · refine ⟨x * (∏ i, (Additive.toMul (m i)) ^
      (b.repr ((Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul x)) i))⁻¹, ?_, ?_⟩
    · rw [← Submodule.ofMul_mem_torsion_int_iff, ofMul_mul, ofMul_inv,
        ← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply, map_add, map_neg, hprod,
        b.sum_repr, add_neg_cancel]
    · rw [inv_mul_cancel_right]
  · rintro e ⟨ζ, hζ, hx⟩
    have key : (Submodule.torsion ℤ (Additive ↥(S.unit K))).mkQ (Additive.ofMul x)
        = ∑ i, e i • b i := by
      rw [hx, ofMul_mul, map_add, hprod, hzero ζ hζ, zero_add]
    rw [key, b.repr_sum_self]



 
end BaysRootTmp_162_381
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

end NumberField
end
section BaysRootTmp_162_424
open NumberField
open IsDedekindDomain Module
open scoped nonZeroDivisors
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))
theorem Set.exists_unit_fundSystem' (hS : S.Finite) :
    ∃ ε : Fin (NumberField.Units.rank K + Nat.card S) → ↥(S.unit K),
      ∀ x : ↥(S.unit K),
        ∃! ζe : CommGroup.torsion ↥(S.unit K) ×
            (Fin (NumberField.Units.rank K + Nat.card S) → ℤ),
          x = (ζe.1 : ↥(S.unit K)) * ∏ i, ε i ^ ζe.2 i := by
  obtain ⟨ε, hε⟩ := S.exists_unit_fundSystem hS
  refine ⟨ε, fun x => ?_⟩
  obtain ⟨e, ⟨ζ, hζ, hx⟩, huniq⟩ := hε x
  refine ⟨⟨⟨ζ, hζ⟩, e⟩, hx, ?_⟩
  rintro ⟨⟨ζ', hζ'⟩, e'⟩ hx'
  have he' : e' = e := huniq e' ⟨ζ', hζ', hx'⟩
  subst he'
  have hzz : (ζ' : ↥(S.unit K)) = ζ := mul_right_cancel (hx'.symm.trans hx)
  simp [hzz]



 

end BaysRootTmp_162_424
section
open IsDedekindDomain Module
open scoped nonZeroDivisors
namespace NumberField
variable {K : Type*} [Field K] [NumberField K]
  (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K)))

section Examples

variable {K : Type*} [Field K] [NumberField K]



 
example :
    finrank ℤ (Additive ↥((∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K))
      = NumberField.Units.rank K := by
  rw [Set.unit_finrank_numberField _ Set.finite_empty]
  simp



 
example (x : ↥((∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unit K)) :
    ∃ u : (𝓞 K)ˣ, (∅ : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))).unitOfUnits u = x := by
  obtain ⟨u, hu⟩ := Set.mem_unit_empty_iff.mp x.2
  exact ⟨u, Subtype.ext (Units.ext hu)⟩




 
example (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite)
    {v : IsDedekindDomain.HeightOneSpectrum (𝓞 K)} (hv : v ∉ S) :
    finrank ℤ (Additive ↥((insert v S).unit K))
      = finrank ℤ (Additive ↥(S.unit K)) + 1 := by
  rw [Set.unit_finrank_numberField _ (hS.insert v), Set.unit_finrank_numberField _ hS,
    Nat.card_coe_set_eq, Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hv hS, add_assoc]



 
example (S : Set (IsDedekindDomain.HeightOneSpectrum (𝓞 K))) (hS : S.Finite) :
    Group.FG ↥(S.unit K) := S.unit_fg hS

end Examples

end NumberField
end
end BaysSec_162

section BaysSec_163




 




















































 

public section

open MeasureTheory Measure Set ENNReal Pointwise
open scoped Real

section OrthogonalDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

 
noncomputable def Submodule.prodOrthogonalEquiv (V : Submodule ℝ E) :
    E ≃ₗ[ℝ] (V × (Vᗮ : Submodule ℝ E)) :=
  V.orthogonalDecomposition.toLinearEquiv ≪≫ₗ WithLp.linearEquiv 2 ℝ (V × (Vᗮ : Submodule ℝ E))

theorem Submodule.prodOrthogonalEquiv_symm_apply (V : Submodule ℝ E)
    (q : V × (Vᗮ : Submodule ℝ E)) : V.prodOrthogonalEquiv.symm q = (q.1 : E) + (q.2 : E) := by
  simp [Submodule.prodOrthogonalEquiv]

theorem Submodule.norm_prodOrthogonalEquiv_symm (V : Submodule ℝ E)
    (q : V × (Vᗮ : Submodule ℝ E)) :
    ‖V.prodOrthogonalEquiv.symm q‖ ^ 2 = ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2 := by
  have h : V.prodOrthogonalEquiv.symm q = V.orthogonalDecomposition.symm (WithLp.toLp 2 q) := rfl
  rw [h, V.orthogonalDecomposition.symm.norm_map, WithLp.prod_norm_sq_eq_of_L2]
  simp

variable [MeasurableSpace E] [BorelSpace E]

theorem Submodule.measurePreserving_prodOrthogonalEquiv (V : Submodule ℝ E) :
    MeasurePreserving V.prodOrthogonalEquiv (volume : Measure E)
      ((volume : Measure V).prod (volume : Measure (Vᗮ : Submodule ℝ E))) := by
  have h1 : MeasurePreserving V.orthogonalDecomposition (volume : Measure E) volume :=
    LinearIsometryEquiv.measurePreserving _
  have h2 := WithLp.volume_preserving_ofLp (V : Type _) ((Vᗮ : Submodule ℝ E) : Type _)
  rw [← Measure.volume_eq_prod]
  exact h2.comp h1

end OrthogonalDecomposition

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]


 
theorem LogConcave.le_apply_zero {F : Type*} [AddCommGroup F] [Module ℝ F] {f : F → ℝ≥0∞}
    (hf : LogConcave f) (hfe : ∀ x, f (-x) = f x) (x : F) : f x ≤ f 0 := by
  have h := hf (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) x (-x)
  rw [hfe x, show (1/2 : ℝ) • x + (1/2 : ℝ) • (-x) = 0 by module] at h
  calc f x = f x ^ ((1:ℝ)/2) * f x ^ ((1:ℝ)/2) := by
        rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
        norm_num
    _ ≤ f 0 := h



 
theorem one_le_volume_subtype_mem
    {Q : Set E} (hQm : MeasurableSet Q) (hQc : Convex ℝ Q) (hQs : ∀ x ∈ Q, -x ∈ Q)
    (hQ : HasSliceBound (volume : Measure E) gaussDensity Q) (V : Submodule ℝ E) :
    1 ≤ volume {y : V | (y : E) ∈ Q} := by
  have hψmeas : Measurable V.prodOrthogonalEquiv :=
    V.measurePreserving_prodOrthogonalEquiv.measurable
  have hψsymm : Measurable V.prodOrthogonalEquiv.symm :=
    (LinearMap.continuous_of_finiteDimensional
      (V.prodOrthogonalEquiv.symm : (V × (Vᗮ : Submodule ℝ E)) →ₗ[ℝ] E)).measurable
  let ψm : E ≃ᵐ (V × (Vᗮ : Submodule ℝ E)) :=
    ⟨V.prodOrthogonalEquiv.toEquiv, hψmeas, hψsymm⟩
  have hMPsymm : MeasurePreserving V.prodOrthogonalEquiv.symm
      ((volume : Measure V).prod (volume : Measure (Vᗮ : Submodule ℝ E))) (volume : Measure E) :=
    (V.measurePreserving_prodOrthogonalEquiv).symm ψm
  have hQ' := HasSliceBound.of_measurePreserving V.prodOrthogonalEquiv.symm hMPsymm hψmeas
    measurable_gaussDensity hQm hQ
  set W := (Vᗮ : Submodule ℝ E)
  set QQ : Set (V × W) := V.prodOrthogonalEquiv.symm ⁻¹' Q with hQQdef
  have hQQm : MeasurableSet QQ := hψsymm hQm
  have hQQc : Convex ℝ QQ :=
    hQc.linear_preimage (V.prodOrthogonalEquiv.symm : (V × W) →ₗ[ℝ] E)
  have hQQs : ∀ q ∈ QQ, -q ∈ QQ := by
    intro q hq
    have hneg : V.prodOrthogonalEquiv.symm (-q) = -(V.prodOrthogonalEquiv.symm q) := map_neg _ _
    simpa [hQQdef, Set.mem_preimage, hneg] using hQs _ hq
  
  set f : W → ℝ≥0∞ := fun z => (volume : Measure V) {y : V | (y, z) ∈ QQ} with hfdef
  have hfmeas : Measurable f := measurable_measure_prodMk_right hQQm
  have hsecm : ∀ z : W, MeasurableSet {y : V | (y, z) ∈ QQ} :=
    fun z => hQQm.preimage (by fun_prop)
  have hfeven : ∀ z, f (-z) = f z := by
    intro z
    have hset : {y : V | (y, -z) ∈ QQ} = -{y : V | (y, z) ∈ QQ} := by
      ext y
      simp only [Set.mem_neg, Set.mem_ofPred_eq]
      exact ⟨fun hy => by simpa using hQQs _ hy, fun hy => by simpa using hQQs _ hy⟩
    rw [hfdef]
    simp only
    rw [hset, measure_neg]
  have hflc : LogConcave f := by
    have hswapc : Convex ℝ {q : W × V | (q.2, q.1) ∈ QQ} :=
      fun _ h1 _ h2 _ _ ha hb hab => hQQc h1 h2 ha hb hab
    have heq : (fun z => ∫⁻ y in (Set.univ : Set V),
        Set.indicator {q : W × V | (q.2, q.1) ∈ QQ} (fun _ => (1 : ℝ≥0∞)) (z, y)
        ∂(volume : Measure V)) = f := by
      funext z
      rw [show (fun y : V =>
          Set.indicator {q : W × V | (q.2, q.1) ∈ QQ} (fun _ => (1 : ℝ≥0∞)) (z, y))
          = Set.indicator {y : V | (y, z) ∈ QQ} (fun _ => (1 : ℝ≥0∞)) from rfl,
        lintegral_indicator (hsecm z), setLIntegral_one, hfdef]
      simp
    exact heq ▸ LogConcave.setLIntegral_prod_right hasPrekopaLeindler_innerProductSpace
      (measurable_one.indicator (hQQm.preimage (by fun_prop))) (logConcave_indicator hswapc 1)
      MeasurableSet.univ convex_univ
  have hfle : ∀ z, f z ≤ f 0 := fun z => hflc.le_apply_zero hfeven z
  have hf0 : f 0 = volume {y : V | (y : E) ∈ Q} := by
    rw [hfdef]
    simp only
    congr 1
    ext y
    simp [hQQdef, Set.mem_preimage, Submodule.prodOrthogonalEquiv_symm_apply]
  have hdens : ∀ q : V × W, gaussDensity (V.prodOrthogonalEquiv.symm q)
      = gaussDensity q.1 * gaussDensity q.2 := by
    intro q
    rw [gaussDensity_def, gaussDensity_def, gaussDensity_def,
      V.norm_prodOrthogonalEquiv_symm q, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 2
    ring
  have key : ∀ ε : ℝ, 0 < ε → ENNReal.ofReal (Real.exp (-π * ε ^ 2)) ≤ f 0 := by
    intro ε hε
    have hSm : MeasurableSet (Metric.closedBall (0 : W) ε) := measurableSet_closedBall
    have hApp := hQ' (Set.univ ×ˢ Metric.closedBall (0 : W) ε)
      (MeasurableSet.univ.prod hSm)
      (convex_univ.prod (convex_closedBall _ _))
      (fun q hq => ⟨Set.mem_univ _, by
        have hn : ‖-q.2‖ ≤ ε := by
          rw [norm_neg]; simpa [Metric.mem_closedBall, dist_zero_right] using hq.2
        simpa [Metric.mem_closedBall, dist_zero_right] using hn⟩)
    have hlhs : ∫⁻ q in Set.univ ×ˢ Metric.closedBall (0 : W) ε,
        gaussDensity (V.prodOrthogonalEquiv.symm q)
        ∂((volume : Measure V).prod (volume : Measure W))
        = (∫⁻ y : V, gaussDensity y) * ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := by
      rw [← Measure.prod_restrict, Measure.restrict_univ, lintegral_congr hdens]
      exact lintegral_prod_mul measurable_gaussDensity.aemeasurable
        measurable_gaussDensity.aemeasurable
    have hlow : ENNReal.ofReal (Real.exp (-π * ε ^ 2)) * volume (Metric.closedBall (0 : W) ε)
        ≤ ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := by
      rw [← setLIntegral_const]
      refine setLIntegral_mono' hSm fun z hz => ?_
      rw [gaussDensity_def]
      refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)
      have hznorm : ‖z‖ ≤ ε := by simpa [Metric.mem_closedBall, dist_zero_right] using hz
      have hsq : ‖z‖ ^ 2 ≤ ε ^ 2 := by nlinarith [norm_nonneg z]
      nlinarith [Real.pi_pos]
    have hrhs : ((volume : Measure V).prod (volume : Measure W))
        ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ)
        ≤ f 0 * volume (Metric.closedBall (0 : W) ε) := by
      rw [Measure.prod_apply_symm ((MeasurableSet.univ.prod hSm).inter hQQm)]
      calc ∫⁻ z : W, (volume : Measure V)
              ((fun y => (y, z)) ⁻¹' ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ))
          ≤ ∫⁻ z : W, Set.indicator (Metric.closedBall (0 : W) ε) (fun _ => f 0) z := by
            refine lintegral_mono fun z => ?_
            by_cases hz : z ∈ Metric.closedBall (0 : W) ε
            · rw [Set.indicator_of_mem hz]
              refine le_trans (le_of_eq ?_) (hfle z)
              rw [hfdef]
              congr 1
              ext y; simp [hz]
            · rw [Set.indicator_of_notMem hz,
                show ((fun y => (y, z)) ⁻¹'
                    ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ)) = ∅ by ext y; simp [hz]]
              simp
        _ = f 0 * volume (Metric.closedBall (0 : W) ε) := by
            rw [lintegral_indicator hSm, setLIntegral_const]
    have hvpos : volume (Metric.closedBall (0 : W) ε) ≠ 0 :=
      (Metric.measure_closedBall_pos volume 0 hε).ne'
    have hvtop : volume (Metric.closedBall (0 : W) ε) ≠ ⊤ := measure_closedBall_lt_top.ne
    have hcomb : ENNReal.ofReal (Real.exp (-π * ε ^ 2)) * volume (Metric.closedBall (0 : W) ε)
        ≤ f 0 * volume (Metric.closedBall (0 : W) ε) := by
      calc ENNReal.ofReal (Real.exp (-π * ε ^ 2)) * volume (Metric.closedBall (0 : W) ε)
          ≤ ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := hlow
        _ = (∫⁻ y : V, gaussDensity y) * ∫⁻ z in Metric.closedBall (0 : W) ε, gaussDensity z := by
              rw [lintegral_gaussDensity_eq_one, one_mul]
        _ = ∫⁻ q in Set.univ ×ˢ Metric.closedBall (0 : W) ε,
              gaussDensity (V.prodOrthogonalEquiv.symm q)
              ∂((volume : Measure V).prod (volume : Measure W)) := hlhs.symm
        _ ≤ ((volume : Measure V).prod (volume : Measure W))
              ((Set.univ ×ˢ Metric.closedBall (0 : W) ε) ∩ QQ) := hApp
        _ ≤ f 0 * volume (Metric.closedBall (0 : W) ε) := hrhs
    have hcomb' : volume (Metric.closedBall (0 : W) ε) * ENNReal.ofReal (Real.exp (-π * ε ^ 2))
        ≤ volume (Metric.closedBall (0 : W) ε) * f 0 := by
      rw [mul_comm, mul_comm (volume (Metric.closedBall (0 : W) ε)) (f 0)]; exact hcomb
    exact (ENNReal.mul_le_mul_iff_right hvpos hvtop).mp hcomb'
  rw [← hf0]
  have hcont : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (-π * ε ^ 2)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have h1 : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (Real.exp (-π * ε ^ 2)))
        (nhds 0) (nhds (ENNReal.ofReal (Real.exp (-π * (0 : ℝ) ^ 2)))) :=
      (ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp (by fun_prop))).tendsto 0
    simpa using h1.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hcont ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε

section Milestones

 
 noncomputable def unitBallVolume (n : ℕ) : ℝ :=
  (volume (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)).toReal

theorem unitBallVolume_pos (n : ℕ) : 0 < unitBallVolume n := volume_ball_one_pos

theorem ballRadius_eq (n : ℕ) : ballRadius n = unitBallVolume n ^ (-(1 / (n : ℝ))) := by
  rw [ballRadius, unitVolumeRadius, finrank_euclideanSpace_fin, unitBallVolume]

theorem ballRadius_sq (n : ℕ) : ballRadius n ^ 2 = unitBallVolume n ^ (-(2 / (n : ℝ))) := by
  rw [ballRadius_eq, ← Real.rpow_natCast _ 2, ← Real.rpow_mul (unitBallVolume_pos n).le]
  congr 1
  push_cast
  ring

theorem unitBallVolume_one : unitBallVolume 1 = 2 := by
  rw [unitBallVolume, EuclideanSpace.volume_ball]
  simp only [Fintype.card_fin, Nat.cast_one, ofReal_one, one_mul, pow_one]
  rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq,
    ENNReal.toReal_ofReal (by positivity), div_eq_iff (by positivity)]
  have h : Real.sqrt π ≠ 0 := by positivity
  field_simp

theorem ballRadius_one : ballRadius 1 = 1 / 2 := by
  rw [ballRadius_eq, unitBallVolume_one, Nat.cast_one, div_one, Real.rpow_neg_one]
  norm_num

theorem unitBallVolume_two : unitBallVolume 2 = π := by
  rw [unitBallVolume, EuclideanSpace.volume_ball_fin_two]
  simp [Real.pi_pos.le]

theorem ballRadius_two : ballRadius 2 = 1 / Real.sqrt π := by
  rw [ballRadius_eq, unitBallVolume_two, show ((2 : ℕ) : ℝ) = 2 by norm_num,
    Real.rpow_neg Real.pi_pos.le, ← Real.sqrt_eq_rpow, one_div]

theorem sq_le_sq_iff_abs_le {a c : ℝ} (hc : 0 ≤ c) : a ^ 2 ≤ c ^ 2 ↔ |a| ≤ c := by
  rw [sq_le_sq, abs_of_nonneg hc]

 
theorem one_le_volume_prodBall_subtype {ι κ : Type*} [Fintype ι] [DecidableEq κ] [Countable κ]
    (blk : ι → κ) (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    1 ≤ volume {y : V | (y : EuclideanSpace ℝ ι) ∈ prodBall blk} :=
  one_le_volume_subtype_mem (measurableSet_prodBall blk) (convex_prodBall blk)
    (fun _ hx => neg_mem_prodBall blk hx) (hasSliceBound_prodBall blk) V

 
theorem prodBall_id {ι : Type*} [Fintype ι] [DecidableEq ι] :
    prodBall (id : ι → ι) = {x : EuclideanSpace ℝ ι | ∀ i, |x i| ≤ 1 / 2} := by
  have hsum : ∀ (f : ι → ℝ) (k : ι), ∑ j : {j : ι // id j = k}, f ↑j = f k := by
    intro f k
    rw [← Finset.sum_subtype ({k} : Finset ι) (by simp) f]
    simp
  have hcard : ∀ k : ι, Fintype.card {j : ι // id j = k} = 1 := by
    intro k
    rw [Fintype.card_subtype]
    simp [Finset.filter_eq']
  ext x
  constructor
  · intro h i
    have hi := h i
    rw [hsum (fun j => (x j) ^ 2) i, hcard i, ballRadius_one] at hi
    exact (sq_le_sq_iff_abs_le (by norm_num)).mp hi
  · intro h k
    rw [hsum (fun j => (x j) ^ 2) k, hcard k, ballRadius_one]
    exact (sq_le_sq_iff_abs_le (by norm_num)).mpr (h k)

theorem smul_setOf_abs_le {ι : Type*} (V : Submodule ℝ (EuclideanSpace ℝ ι))
    {r c : ℝ} (hr : 0 < r) :
    (r • {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ c})
      = {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ r * c} := by
  ext y
  rw [Set.mem_smul_set_iff_inv_smul_mem₀ hr.ne']
  constructor
  · intro h i
    have hi := h i
    rw [Submodule.coe_smul] at hi
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)] at hi
    rw [inv_mul_le_iff₀ hr] at hi
    linarith
  · intro h i
    have hi := h i
    rw [Submodule.coe_smul]
    simp only [PiLp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr)]
    rw [inv_mul_le_iff₀ hr]
    linarith


 
theorem two_pow_finrank_le_volume_inter_cube {ι : Type*} [Fintype ι]
    (V : Submodule ℝ (EuclideanSpace ℝ ι)) :
    (2 : ℝ≥0∞) ^ Module.finrank ℝ V ≤
      volume {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ 1} := by
  classical
  have h1 : 1 ≤ volume {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ 1 / 2} := by
    have h := one_le_volume_prodBall_subtype (id : ι → ι) V
    rwa [prodBall_id] at h
  have h2 : {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ 1}
      = (2 : ℝ) • {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ 1 / 2} := by
    rw [smul_setOf_abs_le V (by norm_num : (0 : ℝ) < 2)]
    norm_num
  rw [h2, Measure.addHaar_smul]
  calc (2 : ℝ≥0∞) ^ Module.finrank ℝ V
      = ENNReal.ofReal |(2 : ℝ) ^ Module.finrank ℝ (V : Type _)| * 1 := by
        rw [mul_one, abs_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal |(2 : ℝ) ^ Module.finrank ℝ (V : Type _)| *
        volume {y : V | ∀ i, |(y : EuclideanSpace ℝ ι) i| ≤ 1 / 2} := by gcongr




 
theorem one_le_volume_inter_prodBall {N r : ℕ} (blk : Fin N → Fin r)
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin N))) :
    1 ≤ volume {x : V | ∀ i : Fin r,
      ∑ j ∈ Finset.univ.filter (fun j => blk j = i), (x : EuclideanSpace ℝ (Fin N)) j ^ 2 ≤
        unitBallVolume (Finset.univ.filter (fun j => blk j = i)).card ^
          (-(2 / ((Finset.univ.filter (fun j => blk j = i)).card : ℝ)))} := by
  have hset : {x : V | ∀ i : Fin r,
      ∑ j ∈ Finset.univ.filter (fun j => blk j = i), (x : EuclideanSpace ℝ (Fin N)) j ^ 2 ≤
        unitBallVolume (Finset.univ.filter (fun j => blk j = i)).card ^
          (-(2 / ((Finset.univ.filter (fun j => blk j = i)).card : ℝ)))}
      = {y : V | (y : EuclideanSpace ℝ (Fin N)) ∈ prodBall blk} := by
    have hsum : ∀ (y : V) (i : Fin r),
        ∑ j ∈ Finset.univ.filter (fun j => blk j = i), (y : EuclideanSpace ℝ (Fin N)) j ^ 2
        = ∑ j : {j : Fin N // blk j = i}, (y : EuclideanSpace ℝ (Fin N)) (j : Fin N) ^ 2 :=
      fun y i => Finset.sum_subtype _ (by simp) _
    have hcard : ∀ i : Fin r, (Finset.univ.filter (fun j => blk j = i)).card
        = Fintype.card {j : Fin N // blk j = i} := fun i => (Fintype.card_subtype _).symm
    ext y
    constructor
    · intro h i
      have hi := h i
      rw [hsum y i, hcard i] at hi
      rw [← ballRadius_sq] at hi
      exact hi
    · intro h i
      have hi := h i
      rw [hsum y i, hcard i, ← ballRadius_sq]
      exact hi
  rw [hset]
  exact one_le_volume_prodBall_subtype blk V




 
theorem two_pow_le_volume_inter_polydisc {n : ℕ}
    (V : Submodule ℝ (EuclideanSpace ℝ (Fin n × Fin 2))) :
    (2 : ℝ≥0∞) ^ (Module.finrank ℝ V / 2) ≤
      volume {y : V | ∀ i : Fin n,
        (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 0) ^ 2
          + (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 1) ^ 2 ≤ 1} := by
  set k := Module.finrank ℝ (V : Type _) with hk
  have hs2 : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsub : {y : V | ∀ p, |(y : EuclideanSpace ℝ (Fin n × Fin 2)) p| ≤ 1 / Real.sqrt 2}
      ⊆ {y : V | ∀ i : Fin n,
        (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 0) ^ 2
          + (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 1) ^ 2 ≤ 1} := by
    intro y hy i
    have e0 := (sq_le_sq_iff_abs_le (a := (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 0))
      (c := 1 / Real.sqrt 2) (by positivity)).mpr (hy (i, 0))
    have e1 := (sq_le_sq_iff_abs_le (a := (y : EuclideanSpace ℝ (Fin n × Fin 2)) (i, 1))
      (c := 1 / Real.sqrt 2) (by positivity)).mpr (hy (i, 1))
    have hhalf : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
    rw [hhalf] at e0 e1
    linarith
  refine le_trans ?_ (measure_mono hsub)
  have hscale : {y : V | ∀ p, |(y : EuclideanSpace ℝ (Fin n × Fin 2)) p| ≤ 1 / Real.sqrt 2}
      = (1 / Real.sqrt 2 : ℝ) • {y : V | ∀ p, |(y : EuclideanSpace ℝ (Fin n × Fin 2)) p| ≤ 1} := by
    rw [smul_setOf_abs_le V (by positivity)]
    norm_num
  rw [hscale, Measure.addHaar_smul, ← hk]
  have hcube := two_pow_finrank_le_volume_inter_cube V
  rw [← hk] at hcube
  have habs : |(1 / Real.sqrt 2 : ℝ) ^ k| = (1 / Real.sqrt 2) ^ k := abs_of_pos (by positivity)
  rw [habs]
  have hreal : (2 : ℝ) ^ (k / 2) ≤ (1 / Real.sqrt 2) ^ k * 2 ^ k := by
    have hprod : (1 / Real.sqrt 2 : ℝ) ^ k * 2 ^ k = Real.sqrt 2 ^ k := by
      rw [← mul_pow]
      congr 1
      field_simp
      nlinarith [hsq2]
    rw [hprod]
    conv_rhs => rw [← Nat.div_add_mod k 2]
    rw [pow_add, pow_mul, hsq2]
    have h1 : (1 : ℝ) ≤ Real.sqrt 2 ^ (k % 2) :=
      one_le_pow₀ (by nlinarith [hsq2, hs2])
    nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) (k / 2)]
  calc (2 : ℝ≥0∞) ^ (k / 2) = ENNReal.ofReal ((2 : ℝ) ^ (k / 2)) := by
        rw [ENNReal.ofReal_pow (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal ((1 / Real.sqrt 2 : ℝ) ^ k * 2 ^ k) := ENNReal.ofReal_le_ofReal hreal
    _ = ENNReal.ofReal ((1 / Real.sqrt 2 : ℝ) ^ k) * (2 : ℝ≥0∞) ^ k := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
        norm_num
    _ ≤ ENNReal.ofReal ((1 / Real.sqrt 2 : ℝ) ^ k) *
        volume {y : V | ∀ p, |(y : EuclideanSpace ℝ (Fin n × Fin 2)) p| ≤ 1} := by gcongr

end Milestones
end
end BaysSec_163

section BaysSec_164




 






























































 

 public section

noncomputable section

open Finset

open scoped ENNReal

namespace MvPolynomial

section ZeroCoords

variable {σ K : Type*} [Field K] {s : σ → Prop} [DecidablePred s]

 
def zeroCoords (s : σ → Prop) [DecidablePred s] :
    MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  aeval fun j ↦ if s j then 0 else X j

theorem zeroCoords_monomial_of_forall {ν : σ →₀ ℕ} (hν : ∀ j, s j → ν j = 0) (a : K) :
    zeroCoords s (monomial ν a) = monomial ν a := by
  rw [zeroCoords, aeval_monomial, MvPolynomial.algebraMap_eq, monomial_eq]
  refine congrArg (fun q ↦ C a * q) (Finsupp.prod_congr fun j hj ↦ ?_)
  have hsj : ¬ s j := fun h ↦ (Finsupp.mem_support_iff.mp hj) (hν j h)
  simp only [hsj, ite_false]

theorem zeroCoords_monomial_of_exists {ν : σ →₀ ℕ} {j : σ} (hj : s j) (hν : ν j ≠ 0) (a : K) :
    zeroCoords s (monomial ν a) = 0 := by
  rw [zeroCoords, aeval_monomial]
  refine mul_eq_zero_of_right _ ?_
  refine Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hν) ?_
  simp only [hj, ite_true]
  exact zero_pow hν

theorem coeff_zeroCoords (P : MvPolynomial σ K) {μ : σ →₀ ℕ} (hμ : ∀ j, s j → μ j = 0) :
    (zeroCoords s P).coeff μ = P.coeff μ := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum, coeff_sum]
  rw [Finset.sum_eq_single μ]
  · by_cases hm : μ ∈ P.support
    · rw [zeroCoords_monomial_of_forall hμ, coeff_monomial, ite_eq_left rfl]
    · rw [notMem_support_iff.mp hm]
      simp
  · intro ν _ hne
    by_cases hall : ∀ j, s j → ν j = 0
    · rw [zeroCoords_monomial_of_forall hall, coeff_monomial, ite_eq_right hne]
    · push Not at hall
      obtain ⟨j, hj, hjν⟩ := hall
      rw [zeroCoords_monomial_of_exists hj hjν]
      simp
  · intro hm
    rw [notMem_support_iff.mp hm]
    simp

theorem eval_zeroCoords (u : σ → K) (P : MvPolynomial σ K) :
    eval u (zeroCoords s P) = eval (fun j ↦ if s j then 0 else u j) P := by
  have key : ((aeval u : MvPolynomial σ K →ₐ[K] K).comp (zeroCoords s))
      = aeval (fun j ↦ if s j then (0 : K) else u j) := by
    refine MvPolynomial.algHom_ext fun j ↦ ?_
    rw [AlgHom.comp_apply, zeroCoords, aeval_X, aeval_X]
    by_cases h : s j <;> simp [h]
  have h2 := congrArg (fun f ↦ f P) key
  simpa [aeval_eq_eval] using h2

variable [Infinite K]

omit [DecidablePred s] in

 
theorem exists_eval_ne_zero_of_coeff_ne_zero {P : MvPolynomial σ K} {μ : σ →₀ ℕ}
    (hμ : ∀ j, s j → μ j = 0) (hcoeff : P.coeff μ ≠ 0) :
    ∃ w : σ → K, (∀ j, s j → w j = 0) ∧ eval w P ≠ 0 := by
  classical
  have hne : zeroCoords s P ≠ 0 := fun h ↦ hcoeff (by rw [← coeff_zeroCoords P hμ, h]; simp)
  have : ∃ u : σ → K, eval u (zeroCoords s P) ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hne (MvPolynomial.funext fun u ↦ by rw [hc u, map_zero])
  obtain ⟨u, hu⟩ := this
  refine ⟨fun j ↦ if s j then 0 else u j, fun j hj ↦ by simp only [hj, ite_true], ?_⟩
  rwa [eval_zeroCoords] at hu

end ZeroCoords

section FormCoord

variable {K κ ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]


 
def formCoordInv (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l i : ι) : K :=
  if i = i₀ h then (M h (i₀ h))⁻¹ * (if l = i₀ h then 1 else -(M h l))
  else if l = i then 1 else 0

omit [Fintype ι] in
theorem formCoordInv_of_eq (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l : ι) :
    formCoordInv i₀ M h l (i₀ h) = (M h (i₀ h))⁻¹ * (if l = i₀ h then 1 else -(M h l)) := by
  simp [formCoordInv]

omit [Fintype ι] in
theorem formCoordInv_of_ne (i₀ : κ → ι) (M : κ → ι → K) (h : κ) (l : ι) {i : ι}
    (hi : i ≠ i₀ h) : formCoordInv i₀ M h l i = if l = i then 1 else 0 := by
  simp [formCoordInv, hi]

 
theorem substFormInv_eq_linSubst (i₀ : κ → ι) (M : κ → ι → K) :
    substFormInv i₀ M = linSubst (formCoordInv i₀ M) := by
  refine MvPolynomial.algHom_ext fun p ↦ ?_
  obtain ⟨h, i⟩ := p
  rw [linSubst_X]
  rcases eq_or_ne i (i₀ h) with rfl | hi
  · rw [substFormInv_X_self, ← Finset.add_sum_erase _ _ (Finset.mem_univ (i₀ h))]
    have hsum : ∑ l ∈ univ.erase (i₀ h), C (formCoordInv i₀ M h l (i₀ h)) * X ((h, l) : κ × ι)
        = -(C (M h (i₀ h))⁻¹ * ∑ i ∈ univ.erase (i₀ h), C (M h i) * X ((h, i) : κ × ι)) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l hl ↦ ?_
      have hl' : l ≠ i₀ h := (Finset.mem_erase.mp hl).1
      rw [formCoordInv_of_eq]
      simp only [hl', ite_false, C_mul, C_neg]
      ring
    rw [hsum, formCoordInv_of_eq, ite_eq_left (rfl : i₀ h = i₀ h), mul_one]
    ring
  · rw [substFormInv_X_of_ne i₀ M hi, Finset.sum_eq_single i]
    · rw [formCoordInv_of_ne i₀ M h i hi, ite_eq_left (rfl : i = i), C_1, one_mul]
    · intro l _ hl
      rw [formCoordInv_of_ne i₀ M h l hi, ite_eq_right hl, C_0, zero_mul]
    · intro hc
      exact absurd (Finset.mem_univ i) hc

end FormCoord

section Bridge

variable {K κ ι ρ : Type*} [Field K] [Infinite K] [Fintype κ] [Fintype ι] [DecidableEq ι]
  [Fintype ρ]

omit [DecidableEq ι] in

 
theorem exists_linSubst_hasseDeriv_ne_zero_of_formIndex_le
    {d : κ → ℝ} (hd : ∀ h, 0 ≤ d h) {M : κ → ι → K} (hM : ∀ h, M h ≠ 0)
    {y : κ → ρ → ι → K}
    (hy : ∀ (h : κ) (x : ι → K), ∑ i, M h i * x i = 0 →
      x ∈ Submodule.span K (Set.range (y h)))
    {P : MvPolynomial (κ × ι) K} (hP : P ≠ 0) {t : ℝ} (ht0 : 0 ≤ t)
    (ht : formIndex d M P ≤ ENNReal.ofReal t) :
    ∃ I : κ × ι →₀ ℕ, ∑ h, (∑ i, (I (h, i) : ℝ)) / d h ≤ t ∧
      linSubst y (hasseDeriv I P) ≠ 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := exists_forall_apply_ne_zero hM
  set Q := substFormInv i₀ M P with hQdef
  have hQ0 : Q ≠ 0 := fun h ↦ hP (substFormInv_injective hi₀ (by rw [hQdef] at h; rw [h, map_zero]))
  obtain ⟨ν, hν, hweq⟩ := exists_coeff_ne_zero_weightedOrder_eq (formWeight i₀ d) hQ0
  have hνt : ∑ h, (ν (h, i₀ h) : ℝ) / d h ≤ t := by
    have h1 : ENNReal.ofReal (∑ h, (ν (h, i₀ h) : ℝ) / d h) ≤ ENNReal.ofReal t := by
      rw [← weight_formWeight hd i₀ ν, ← hweq, ← formIndex_eq_weightedOrder hd hi₀ P]
      exact ht
    exact (ENNReal.ofReal_le_ofReal_iff ht0).mp h1
  set J : κ × ι →₀ ℕ := ν.filter (fun p ↦ p.2 = i₀ p.1) with hJdef
  have hJapply : ∀ p : κ × ι, J p = if p.2 = i₀ p.1 then ν p else 0 := fun p ↦ by
    rw [hJdef, Finsupp.filter_apply]
  have hJle : J ≤ ν := by
    rw [Finsupp.le_def]
    intro p
    rw [hJapply p]
    split
    · exact le_rfl
    · exact Nat.zero_le _
  have hJsum : ∀ h : κ, ∑ i, J (h, i) = ν (h, i₀ h) := fun h ↦ by
    rw [Finset.sum_eq_single (i₀ h)]
    · rw [hJapply, ite_eq_left (rfl : i₀ h = i₀ h)]
    · intro i _ hi
      rw [hJapply, ite_eq_right hi]
    · intro hc
      exact absurd (Finset.mem_univ (i₀ h)) hc
  have hsub0 : ∀ p : κ × ι, p.2 = i₀ p.1 → (ν - J) p = 0 := fun p hp ↦ by
    rw [Finsupp.tsub_apply, hJapply p, ite_eq_left hp, Nat.sub_self]
  have hcoeff : (hasseDeriv J Q).coeff (ν - J) ≠ 0 := by
    rw [hasseDeriv_coeff, tsub_add_cancel_of_le hJle]
    have hone : (J.prod fun j k ↦ ((ν - J) j + k).choose k) = 1 := by
      rw [Finsupp.prod]
      refine Finset.prod_eq_one fun j hj ↦ ?_
      have hjne : J j ≠ 0 := Finsupp.mem_support_iff.mp hj
      have hjp : j.2 = i₀ j.1 := by
        by_contra hc
        exact hjne (by rw [hJapply j, ite_eq_right hc])
      rw [hsub0 j hjp, Nat.zero_add, Nat.choose_self]
    rw [hone, Nat.cast_one, one_mul]
    exact hν
  obtain ⟨w', hw'0, hw'⟩ :=
    exists_eval_ne_zero_of_coeff_ne_zero (s := fun p : κ × ι ↦ p.2 = i₀ p.1)
      (P := hasseDeriv J Q) hsub0 hcoeff
  have hshift : (shift w' Q).coeff J ≠ 0 := by rw [coeff_shift]; exact hw'
  set pt : κ × ι → K := fun p ↦ ∑ l, w' (p.1, l) * formCoordInv i₀ M p.1 l p.2 with hptdef
  have hsl : shift w' Q = linSubst (formCoordInv i₀ M) (shift pt P) := by
    rw [hQdef, substFormInv_eq_linSubst, shift_linSubst]
  obtain ⟨I, hI, hIdeg⟩ :=
    exists_coeff_ne_zero_of_coeff_linSubst_ne_zero (formCoordInv i₀ M) (shift pt P)
      (by rw [← hsl]; exact hshift)
  refine ⟨I, ?_, ?_⟩
  · refine le_trans (le_of_eq (Finset.sum_congr rfl fun h _ ↦ ?_)) hνt
    congr 1
    rw [← Nat.cast_sum, ← hIdeg h, hJsum h]
  · have hev : eval pt (hasseDeriv I P) ≠ 0 := by rw [← coeff_shift]; exact hI
    have hker : ∀ h : κ, ∑ i, M h i * pt (h, i) = 0 := by
      intro h
      have h1 : eval pt (blockForm M h) = eval w' (substFormInv i₀ M (blockForm M h)) := by
        rw [substFormInv_eq_linSubst, eval_linSubst]
      rw [substFormInv_blockForm hi₀] at h1
      have h2 : eval pt (blockForm M h) = ∑ i, M h i * pt (h, i) := by
        rw [blockForm, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [map_mul, eval_C, eval_X]
      rw [h2] at h1
      rw [h1, eval_X, hw'0 (h, i₀ h) rfl]
    have hmem : ∀ h : κ, ∃ u : ρ → K, ∀ i, ∑ l, u l * y h l i = pt (h, i) := by
      intro h
      obtain ⟨u, hu⟩ := Submodule.mem_span_range_iff_exists_fun K |>.mp
        (hy h (fun i ↦ pt (h, i)) (hker h))
      refine ⟨u, fun i ↦ ?_⟩
      have := congrFun hu i
      simpa using this
    choose u hu using hmem
    intro hzero
    have h3 := eval_linSubst y (fun p : κ × ρ ↦ u p.1 p.2) (hasseDeriv I P)
    rw [hzero, map_zero] at h3
    exact hev (by simpa [hu] using h3.symm)

end Bridge

end MvPolynomial



end

end
end BaysSec_164
