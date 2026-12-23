import Mathlib
import Conjectures.CenterManuscripts.BaysDagger.ZAnti

section BaysSec_19




 



































































 

 public section

open Finset Real

namespace Nat

 
theorem sum_range_choose_mul_choose (k : ℕ) : ∀ r M : ℕ,
    ∑ a ∈ Finset.range (M + 1), a.choose k * (M - a).choose r = (M + 1).choose (k + r + 1) := by
  intro r
  induction r with
  | zero =>
      intro M
      simp only [Nat.choose_zero_right, mul_one, Nat.add_zero]
      rw [← Nat.sum_Icc_choose M k]
      refine (Finset.sum_subset ?_ ?_).symm
      · intro a ha
        simp only [Finset.mem_Icc] at ha
        exact Finset.mem_range.mpr (by omega)
      · intro a ha ha'
        simp only [Finset.mem_range] at ha
        simp only [Finset.mem_Icc] at ha'
        exact Nat.choose_eq_zero_of_lt (by omega)
  | succ r ih =>
      intro M
      induction M with
      | zero => simp [Nat.choose_eq_zero_of_lt]
      | succ M ihM =>
          rw [Finset.sum_range_succ]
          have h0 : (M + 1 - (M + 1)).choose (r + 1) = 0 := by
            rw [Nat.sub_self]; exact Nat.choose_eq_zero_of_lt (by omega)
          rw [h0, mul_zero, Nat.add_zero]
          have key : ∀ a ∈ Finset.range (M + 1),
              a.choose k * (M + 1 - a).choose (r + 1)
                = a.choose k * (M - a).choose r + a.choose k * (M - a).choose (r + 1) := by
            intro a ha
            simp only [Finset.mem_range] at ha
            have : M + 1 - a = (M - a) + 1 := by omega
            rw [this, Nat.choose_succ_succ, Nat.mul_add]
          rw [Finset.sum_congr rfl key, Finset.sum_add_distrib, ih M, ihM,
            show k + (r + 1) + 1 = (k + r + 1) + 1 by ring,
            Nat.choose_succ_succ (M + 1) (k + r + 1)]

end Nat

namespace Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem card_fiber_finsuppAntidiag (i₀ : ι) {N a : ℕ} (ha : a ≤ N) :
    #{f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a}
      = #(Finset.finsuppAntidiag (Finset.univ.erase i₀) (N - a)) := by
  have hmem : ∀ f : ι →₀ ℕ, f ∈ {f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a}
      ↔ (∑ x, f x = N ∧ f i₀ = a) := by
    intro f
    simp [Finset.mem_finsuppAntidiag]
  have hmem' : ∀ g : ι →₀ ℕ, g ∈ Finset.finsuppAntidiag (Finset.univ.erase i₀) (N - a)
      ↔ (∑ x ∈ Finset.univ.erase i₀, g x = N - a ∧ g.support ⊆ Finset.univ.erase i₀) := by
    intro g; simp [Finset.mem_finsuppAntidiag]
  refine Finset.card_nbij' (fun f ↦ Finsupp.erase i₀ f) (fun g ↦ Finsupp.update g i₀ a)
    (fun f hf ↦ ?_) (fun g hg ↦ ?_) (fun f hf ↦ ?_) (fun g hg ↦ ?_)
  · rw [Finset.mem_coe, hmem] at hf
    rw [Finset.mem_coe, hmem']
    refine ⟨?_, fun x hx ↦ ?_⟩
    · have : ∑ x ∈ Finset.univ.erase i₀, (Finsupp.erase i₀ f) x
          = ∑ x ∈ Finset.univ.erase i₀, f x :=
        Finset.sum_congr rfl fun x hx ↦ Finsupp.erase_ne (Finset.ne_of_mem_erase hx)
      rw [this]
      have := Finset.add_sum_erase Finset.univ (f ·) (Finset.mem_univ i₀)
      omega
    · rw [Finsupp.support_erase] at hx
      exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩
  · rw [Finset.mem_coe, hmem'] at hg
    rw [Finset.mem_coe, hmem]
    refine ⟨?_, by simp⟩
    change ∑ x, (Finsupp.update g i₀ a) x = N
    have h1 := Finset.add_sum_erase Finset.univ (fun x ↦ (Finsupp.update g i₀ a) x)
      (Finset.mem_univ i₀)
    have h2 : ∑ x ∈ Finset.univ.erase i₀, (Finsupp.update g i₀ a) x
        = ∑ x ∈ Finset.univ.erase i₀, g x :=
      Finset.sum_congr rfl fun x hx ↦ by
        simp [Finsupp.coe_update, Function.update_of_ne (Finset.ne_of_mem_erase hx)]
    rw [show ((Finsupp.update g i₀ a) i₀) = a from by simp] at h1
    rw [h2, hg.1] at h1
    omega
  · rw [Finset.mem_coe, hmem] at hf
    ext x
    by_cases hx : x = i₀
    · subst hx; simp [hf.2]
    · simp [hx]
  · rw [Finset.mem_coe, hmem'] at hg
    ext x
    by_cases hx : x = i₀
    · subst hx
      have : g x = 0 := Finsupp.notMem_support_iff.mp
        (fun h ↦ (Finset.mem_erase.mp (hg.2 h)).1 rfl)
      simp [this]
    · simp [hx]

theorem sum_choose_apply_finsuppAntidiag {n : ℕ} (hn : 1 ≤ n)
    (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (N k : ℕ) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀).choose k
      = (N + n).choose (n + k) := by
  have herase : #(Finset.univ.erase i₀ : Finset ι) = n := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ i₀), Finset.card_univ, hcard]
    omega
  have hmaps : ∀ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
      f i₀ ∈ Finset.range (N + 1) := by
    intro f hf
    rw [Finset.mem_finsuppAntidiag] at hf
    have : f i₀ ≤ ∑ x, f x := Finset.single_le_sum (fun i _ ↦ Nat.zero_le _) (Finset.mem_univ i₀)
    have h1 : ∑ x, f x = N := hf.1
    exact Finset.mem_range.mpr (by omega)
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hstep : ∀ a ∈ Finset.range (N + 1),
      (∑ f ∈ {f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N | f i₀ = a},
        (f i₀).choose k) = a.choose k * (N + n - 1 - a).choose (n - 1) := by
    intro a ha
    rw [Finset.mem_range] at ha
    rw [Finset.sum_congr rfl (fun f hf ↦ by rw [(Finset.mem_filter.mp hf).2]),
      Finset.sum_const, smul_eq_mul, card_fiber_finsuppAntidiag i₀ (by omega), mul_comm]
    congr 1
    rw [Finset.card_finsuppAntidiag_nat_eq_choose, herase]
    have h1 : n + (N - a) - 1 = N + n - 1 - a := by omega
    rw [h1, ← Nat.choose_symm (show N - a ≤ N + n - 1 - a by omega)]
    congr 1
    omega
  rw [Finset.sum_congr rfl hstep]
  have hext : ∑ a ∈ Finset.range (N + 1), a.choose k * (N + n - 1 - a).choose (n - 1)
      = ∑ a ∈ Finset.range (N + n - 1 + 1), a.choose k * (N + n - 1 - a).choose (n - 1) := by
    have hsub : Finset.range (N + 1) ⊆ Finset.range (N + n - 1 + 1) := by
      intro x hx
      rw [Finset.mem_range] at hx ⊢
      omega
    refine Finset.sum_subset hsub (fun a ha ha' ↦ ?_)
    rw [Finset.mem_range] at ha ha'
    have : (N + n - 1 - a).choose (n - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [this, Nat.mul_zero]
  rw [hext, Nat.sum_range_choose_mul_choose k (n - 1) (N + n - 1)]
  congr 1 <;> omega


theorem exp_neg_le_quadratic {t : ℝ} (ht : 0 ≤ t) : Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := by
  have h1 : 1 + t + t ^ 2 / 2 ≤ Real.exp t := Real.quadratic_le_exp_of_nonneg ht
  have h2 : (0 : ℝ) < 1 + t + t ^ 2 / 2 := by positivity
  have h3 : Real.exp (-t) * Real.exp t = 1 := by rw [← Real.exp_add]; simp
  nlinarith [Real.exp_pos (-t), Real.exp_pos t, sq_nonneg t, sq_nonneg (t ^ 2)]

theorem sq_eq_two_mul_choose_add (k : ℕ) : k ^ 2 = 2 * k.choose 2 + k := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Nat.choose_succ_succ k 1, Nat.choose_one_right]
      ring_nf
      ring_nf at ih
      omega

variable {n : ℕ}

theorem sum_exp_le (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
        Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) *
        Real.exp (-(lam / (n + 1)) + lam ^ 2 / ((n + 1) * (n + 2))
          + lam ^ 2 / (2 * N * (n + 1))) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  
  have hC : (#A : ℕ) = (N + n).choose n := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 0
  have h1 : ∑ f ∈ A, (f i₀) = (N + n).choose (n + 1) := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 1
  have h2 : ∑ f ∈ A, (f i₀).choose 2 = (N + n).choose (n + 2) :=
    sum_choose_apply_finsuppAntidiag hn hcard i₀ N 2
  
  have e1 : ((N + n).choose (n + 1) : ℝ) * ((n : ℝ) + 1)
      = ((N + n).choose n : ℝ) * N := by
    have := Nat.choose_succ_right_eq (N + n) n
    have h : N + n - n = N := by omega
    rw [h] at this
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
  have e2 : ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
      = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by
    have := Nat.choose_succ_right_eq (N + n) (n + 1)
    have h : N + n - (n + 1) = N - 1 := by omega
    rw [h] at this
    have hc : (((N - 1 : ℕ)) : ℝ) = (N : ℝ) - 1 := by
      have : (1 : ℕ) ≤ N := hN
      push_cast [Nat.cast_sub this]
      ring
    calc ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
        = (((N + n).choose (n + 1 + 1) * (n + 1 + 1) : ℕ) : ℝ) := by push_cast; ring
      _ = (((N + n).choose (n + 1) * (N - 1) : ℕ) : ℝ) := by rw [this]
      _ = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by push_cast [hc]; ring
  set C : ℝ := ((N + n).choose n : ℝ) with hCdef
  set S1 : ℝ := ((N + n).choose (n + 1) : ℝ) with hS1def
  set S2 : ℝ := ((N + n).choose (n + 2) : ℝ) with hS2def
  have hC0 : (0 : ℝ) ≤ C := by positivity
  have hcardC : (#A : ℝ) = C := by rw [hCdef, hC]
  
  have hsum : ∑ f ∈ A, (1 - lam * (f i₀ : ℝ) / N + (lam * (f i₀ : ℝ) / N) ^ 2 / 2)
      = C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1) := by
    have hs1 : ∑ f ∈ A, ((f i₀ : ℕ) : ℝ) = S1 := by
      rw [← Nat.cast_sum, h1]
    have hs2 : ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 = 2 * S2 + S1 := by
      have : ∑ f ∈ A, (f i₀) ^ 2 = 2 * ((N + n).choose (n + 2)) + (N + n).choose (n + 1) := by
        rw [Finset.sum_congr rfl fun f _ ↦ sq_eq_two_mul_choose_add (f i₀),
          Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
      calc ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 = ((∑ f ∈ A, (f i₀) ^ 2 : ℕ) : ℝ) := by push_cast; ring
        _ = 2 * S2 + S1 := by rw [this]; push_cast; ring
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one,
      hcardC]
    rw [show ∑ f ∈ A, lam * (f i₀ : ℝ) / N = lam / N * ∑ f ∈ A, ((f i₀ : ℕ) : ℝ) by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun f _ ↦ by ring, hs1]
    have hq : ∑ f ∈ A, (lam * (f i₀ : ℝ) / N) ^ 2 / 2
        = lam ^ 2 / (2 * N ^ 2) * ∑ f ∈ A, (((f i₀ : ℕ) : ℝ)) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun f _ ↦ ?_
      field_simp
    rw [hq, hs2]
  
  have hS1eq : S1 = C * N / ((n : ℝ) + 1) := by
    rw [eq_div_iff (ne_of_gt hn1)]; exact e1
  have h3 : S2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)) = C * N * ((N : ℝ) - 1) := by
    rw [hS1eq] at e2
    field_simp at e2 ⊢
    linarith
  have key : C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1)
      ≤ C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
        + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))) := by
    rw [← sub_nonneg, hS1eq]
    have expand : C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1))))
        - (C - lam / N * (C * N / ((n : ℝ) + 1))
          + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + C * N / ((n : ℝ) + 1)))
        = lam ^ 2 * (C * N ^ 2 - S2 * (((n : ℝ) + 1) * ((n : ℝ) + 2)))
            / (N ^ 2 * (((n : ℝ) + 1) * ((n : ℝ) + 2))) := by
      field_simp
      ring
    rw [expand, h3]
    have : C * (N : ℝ) ^ 2 - C * N * ((N : ℝ) - 1) = C * N := by ring
    rw [this]
    positivity
  calc ∑ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ ∑ f ∈ A, (1 - lam * (f i₀ : ℝ) / N + (lam * (f i₀ : ℝ) / N) ^ 2 / 2) :=
        Finset.sum_le_sum fun f _ ↦ exp_neg_le_quadratic (by positivity)
    _ = C - lam / N * S1 + lam ^ 2 / (2 * N ^ 2) * (2 * S2 + S1) := hsum
    _ ≤ C * (1 + (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))) := key
    _ ≤ C * Real.exp (-(lam / ((n : ℝ) + 1)) + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))
          + lam ^ 2 / (2 * N * ((n : ℝ) + 1))) := by
        gcongr
        linarith [Real.add_one_le_exp (-(lam / ((n : ℝ) + 1))
          + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)) + lam ^ 2 / (2 * N * ((n : ℝ) + 1)))]
    _ = _ := by rw [hcardC]

variable {κ : Type*} [Fintype κ] [DecidableEq κ]



 
theorem card_le_of_subset_of_sum_exp_le (i₀ : ι) (d : κ → ℕ) {θ lam a b : ℝ} (hlam : 0 ≤ lam)
    (hblock : ∀ h, ∑ j ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h),
        Real.exp (-(lam * (j i₀ : ℝ) / d h))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
        * Real.exp (a + b * ((d h : ℝ))⁻¹))
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h ≤ θ) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (lam * θ + Fintype.card κ * a + b * ∑ h, ((d h : ℝ))⁻¹) := by
  set A : κ → Finset (ι →₀ ℕ) :=
    fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h) with hAdef
  set P := Fintype.piFinset A with hPdef
  set g : (κ → ι →₀ ℕ) → ℝ := fun J ↦ Real.exp (lam * (θ - ∑ h, (J h i₀ : ℝ) / d h)) with hgdef
  have hsplit : ∀ J : κ → ι →₀ ℕ,
      g J = Real.exp (lam * θ) * ∏ h, Real.exp (-(lam * (J h i₀ : ℝ) / d h)) := by
    intro J
    rw [← Real.exp_sum, ← Real.exp_add]
    change Real.exp (lam * (θ - ∑ h, (J h i₀ : ℝ) / d h)) = _
    congr 1
    have hneg : ∑ x, -(lam * (J x i₀ : ℝ) / d x) = -(lam * ∑ h, (J h i₀ : ℝ) / d h) := by
      rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun h _ ↦ by ring
    rw [hneg]
    ring
  have step1 : (#E : ℝ) ≤ ∑ J ∈ P, g J := by
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hE
      (fun J _ _ ↦ (Real.exp_pos _).le))
    have hcast : (#E : ℝ) = ∑ _J ∈ E, (1 : ℝ) := by simp
    rw [hcast]
    exact Finset.sum_le_sum fun J hJ ↦ Real.one_le_exp (mul_nonneg hlam (by linarith [hEθ J hJ]))
  have step2 : ∑ J ∈ P, g J
      = Real.exp (lam * θ) * ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h)) := by
    rw [Finset.prod_univ_sum A (fun h j ↦ Real.exp (-(lam * (j i₀ : ℝ) / d h))), Finset.mul_sum]
    exact Finset.sum_congr rfl fun J _ ↦ hsplit J
  have step3 : ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h))
      ≤ ∏ h : κ, ((#(A h) : ℝ) * Real.exp (a + b * ((d h : ℝ))⁻¹)) :=
    Finset.prod_le_prod₀ (fun h _ ↦ Finset.sum_nonneg fun j _ ↦ (Real.exp_pos _).le)
      fun h _ ↦ hblock h
  have step4 : ∏ h : κ, ((#(A h) : ℝ) * Real.exp (a + b * ((d h : ℝ))⁻¹))
      = (#P : ℝ) * Real.exp (Fintype.card κ * a + b * ∑ h, ((d h : ℝ))⁻¹) := by
    rw [Finset.prod_mul_distrib, ← Real.exp_sum, hPdef, Fintype.card_piFinset,
      Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    push_cast
    rfl
  calc (#E : ℝ) ≤ ∑ J ∈ P, g J := step1
    _ = Real.exp (lam * θ) * ∏ h, ∑ j ∈ A h, Real.exp (-(lam * (j i₀ : ℝ) / d h)) := step2
    _ ≤ Real.exp (lam * θ) * ∏ h : κ, ((#(A h) : ℝ) * Real.exp (a + b * ((d h : ℝ))⁻¹)) :=
        mul_le_mul_of_nonneg_left step3 (Real.exp_pos _).le
    _ = (#P : ℝ) * Real.exp (lam * θ + Fintype.card κ * a + b * ∑ h, ((d h : ℝ))⁻¹) := by
        rw [step4, ← mul_assoc, mul_comm (Real.exp (lam * θ)) ((#P : ℝ)), mul_assoc,
          ← Real.exp_add, add_assoc]

theorem card_le_of_subset_deviation (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {θ lam : ℝ} (hlam : 0 ≤ lam)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h ≤ θ) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (lam * θ - Fintype.card κ * (lam / ((n : ℝ) + 1))
          + Fintype.card κ * (lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
          + lam ^ 2 / (2 * ((n : ℝ) + 1)) * ∑ h, ((d h : ℝ))⁻¹) := by
  refine (card_le_of_subset_of_sum_exp_le i₀ d hlam (a := -(lam / ((n : ℝ) + 1))
      + lam ^ 2 / (((n : ℝ) + 1) * ((n : ℝ) + 2))) (b := lam ^ 2 / (2 * ((n : ℝ) + 1)))
    (fun h ↦ ?_) E hE hEθ).trans_eq ?_
  · refine (sum_exp_le hn hcard i₀ (hd h) hlam).trans_eq ?_
    congr 2
    field_simp
  · congr 2
    ring

theorem card_le_of_subset_eta (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4)
          + (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1))
            * ∑ h, ((d h : ℝ))⁻¹) := by
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  have hθ : (η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2)
        * (Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η)
      - Fintype.card κ * ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) / ((n : ℝ) + 1))
      + Fintype.card κ * ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2
          / (((n : ℝ) + 1) * ((n : ℝ) + 2)))
      = -(((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * Fintype.card κ / 4) := by
    field_simp
    ring
  refine (card_le_of_subset_deviation hn hcard i₀ d hd
    (show (0:ℝ) ≤ η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2 by positivity) E hE hEθ).trans_eq ?_
  rw [hθ]






 



 
noncomputable def monomialVariance (n : ℕ) : ℝ := n / (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2))


 
noncomputable def chernoffRate (n : ℕ) (η lam : ℝ) : ℝ :=
  lam * η - lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1))) * monomialVariance n

 
noncomputable def chernoffParam (n : ℕ) (η : ℝ) : ℝ := min ((n : ℝ) + 1) (η / monomialVariance n)



 
noncomputable def layerRate (n : ℕ) (η : ℝ) : ℝ :=
  max (((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 / 4) (chernoffRate n η (chernoffParam n η))

 
noncomputable def layerError (n : ℕ) (η : ℝ) : ℝ :=
  max ((η * ((n : ℝ) + 1) * ((n : ℝ) + 2) / 2) ^ 2 / (2 * ((n : ℝ) + 1)))
    (chernoffParam n η ^ 2 / 2 * (1 + 4 * chernoffParam n η / (9 * ((n : ℝ) + 1)))
      * ((n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))))

theorem monomialVariance_nonneg (n : ℕ) : 0 ≤ monomialVariance n := by
  unfold monomialVariance
  positivity

theorem chernoffParam_nonneg {η : ℝ} (hη : 0 ≤ η) : 0 ≤ chernoffParam n η :=
  le_min (by positivity) (div_nonneg hη (monomialVariance_nonneg n))

theorem chernoffParam_le (η : ℝ) : chernoffParam n η ≤ n + 1 := min_le_left _ _

 
theorem le_layerRate (n : ℕ) (η : ℝ) :
    ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 / 4 ≤ layerRate n η :=
  le_max_left _ _

 
theorem lt_mul_layerRate {x k η : ℝ} (h : 4 * x < ((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 * k)
    (hk : 0 ≤ k) : x < k * layerRate n η := by
  have := mul_le_mul_of_nonneg_left (le_layerRate n η) hk
  linarith


 
theorem layerRate_ge (hn : 1 ≤ n) {η : ℝ}
    (hη : η * (((n : ℝ) + 1) * ((n : ℝ) + 2)) ≤ n) :
    η ^ 2 * (((n : ℝ) + 1) ^ 2 * ((n : ℝ) + 2)) / (2 * n)
        * (1 - 4 * η * (((n : ℝ) + 1) * ((n : ℝ) + 2)) / (9 * n)) ≤ layerRate n η := by
  refine le_trans (le_of_eq ?_) (le_max_right _ _)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hp : chernoffParam n η = η / monomialVariance n := by
    refine min_eq_right ?_
    unfold monomialVariance
    rw [div_div_eq_mul_div, div_le_iff₀ hn0]
    nlinarith
  rw [chernoffRate, hp, monomialVariance]
  field_simp
  ring

 
theorem layerRate_one_ge {η : ℝ} (hη : η ≤ 1 / 6) :
    6 * η ^ 2 - 16 * η ^ 3 ≤ layerRate 1 η := by
  refine le_trans (le_of_eq ?_) (layerRate_ge le_rfl (by norm_num; linarith))
  norm_num
  ring

 
theorem exp_le_quadratic_of_le {c u : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hu : u ≤ c) :
    Real.exp u ≤ 1 + u + u ^ 2 / 2 * (1 + 4 * c / 9) := by
  rcases le_or_gt u 0 with h | h
  · have h' := exp_neg_le_quadratic (t := -u) (by linarith)
    rw [neg_neg] at h'
    nlinarith [mul_nonneg (sq_nonneg u) hc0]
  · have hb := Real.exp_bound' h.le (hu.trans hc1) (n := 3) (by norm_num)
    norm_num [Finset.sum_range_succ, Nat.factorial] at hb
    nlinarith [mul_le_mul_of_nonneg_left hu (sq_nonneg u)]


 
theorem sum_apply_finsuppAntidiag_moments (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1)
    (i₀ : ι) {N : ℕ} (hN : 1 ≤ N) :
    (∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀ : ℝ)) * ((n : ℝ) + 1)
        = #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) * N ∧
      (∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N, (f i₀ : ℝ) ^ 2)
          * (((n : ℝ) + 1) * ((n : ℝ) + 2))
        = #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) * N * (2 * N + n) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  have hC : (#A : ℕ) = (N + n).choose n := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 0
  have h1 : ∑ f ∈ A, (f i₀) = (N + n).choose (n + 1) := by
    simpa using sum_choose_apply_finsuppAntidiag hn hcard i₀ N 1
  have h2 : ∑ f ∈ A, (f i₀).choose 2 = (N + n).choose (n + 2) :=
    sum_choose_apply_finsuppAntidiag hn hcard i₀ N 2
  have e1 : ((N + n).choose (n + 1) : ℝ) * ((n : ℝ) + 1)
      = ((N + n).choose n : ℝ) * N := by
    have := Nat.choose_succ_right_eq (N + n) n
    have h : N + n - n = N := by omega
    rw [h] at this
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) this
  have e2 : ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
      = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by
    have := Nat.choose_succ_right_eq (N + n) (n + 1)
    have h : N + n - (n + 1) = N - 1 := by omega
    rw [h] at this
    have hc : (((N - 1 : ℕ)) : ℝ) = (N : ℝ) - 1 := by
      have : (1 : ℕ) ≤ N := hN
      push_cast [Nat.cast_sub this]
      ring
    calc ((N + n).choose (n + 2) : ℝ) * ((n : ℝ) + 2)
        = (((N + n).choose (n + 1 + 1) * (n + 1 + 1) : ℕ) : ℝ) := by push_cast; ring
      _ = (((N + n).choose (n + 1) * (N - 1) : ℕ) : ℝ) := by rw [this]
      _ = ((N + n).choose (n + 1) : ℝ) * ((N : ℝ) - 1) := by push_cast [hc]; ring
  have hs1 : ∑ f ∈ A, (f i₀ : ℝ) = ((N + n).choose (n + 1) : ℝ) := by
    rw [← Nat.cast_sum, h1]
  have hs2 : ∑ f ∈ A, (f i₀ : ℝ) ^ 2
      = 2 * ((N + n).choose (n + 2) : ℝ) + ((N + n).choose (n + 1) : ℝ) := by
    have : ∑ f ∈ A, (f i₀) ^ 2 = 2 * ((N + n).choose (n + 2)) + (N + n).choose (n + 1) := by
      rw [Finset.sum_congr rfl fun f _ ↦ sq_eq_two_mul_choose_add (f i₀),
        Finset.sum_add_distrib, ← Finset.mul_sum, h1, h2]
    exact_mod_cast this
  have hcardC : (#A : ℝ) = ((N + n).choose n : ℝ) := by rw [hC]
  rw [hs1, hs2, hcardC]
  refine ⟨e1, ?_⟩
  linear_combination (2 * ((n : ℝ) + 1)) * e2 + (2 * (N : ℝ) + n) * e1



 
theorem sum_exp_le_variance (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    {N : ℕ} (hN : 1 ≤ N) {lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam ≤ n + 1) :
    ∑ f ∈ Finset.finsuppAntidiag (Finset.univ : Finset ι) N,
        Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ #(Finset.finsuppAntidiag (Finset.univ : Finset ι) N) *
        Real.exp ((-(lam / ((n : ℝ) + 1)) + lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1)))
            * monomialVariance n)
          + lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1)))
            * ((n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ((N : ℝ))⁻¹) := by
  set A := Finset.finsuppAntidiag (Finset.univ : Finset ι) N with hA
  obtain ⟨m1, m2⟩ := sum_apply_finsuppAntidiag_moments hn hcard i₀ hN
  rw [← hA] at m1 m2
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
  set K : ℝ := 1 + 4 * lam / (9 * ((n : ℝ) + 1)) with hK
  set c : ℝ := lam / ((n : ℝ) + 1) with hc
  have hc0 : 0 ≤ c := by positivity
  have hc1 : c ≤ 1 := by rw [hc, div_le_one hn1]; exact hlam1
  have hKc : K = 1 + 4 * c / 9 := by rw [hK, hc]; field_simp
  set X : ℝ := lam ^ 2 / 2 * K * (monomialVariance n
    + (n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) * ((N : ℝ))⁻¹) with hX
  
  have hterm : ∀ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ Real.exp (-c) * ((1 + c + c ^ 2 / 2 * K)
        + (-(lam / N) - lam * c * K / N) * (f i₀ : ℝ)
        + lam ^ 2 * K / (2 * (N : ℝ) ^ 2) * (f i₀ : ℝ) ^ 2) := by
    intro f _
    have hx : (0 : ℝ) ≤ lam * (f i₀ : ℝ) / N := by positivity
    have hu : -(lam * (f i₀ : ℝ) / N) + c ≤ c := by linarith
    have h := exp_le_quadratic_of_le hc0 hc1 hu
    rw [← hKc] at h
    calc Real.exp (-(lam * (f i₀ : ℝ) / N))
        = Real.exp (-c) * Real.exp (-(lam * (f i₀ : ℝ) / N) + c) := by
          rw [← Real.exp_add]; ring_nf
      _ ≤ Real.exp (-c) * (1 + (-(lam * (f i₀ : ℝ) / N) + c)
          + (-(lam * (f i₀ : ℝ) / N) + c) ^ 2 / 2 * K) :=
          mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = _ := by
          congr 1
          field_simp
          ring
  
  have hS1 : ∑ f ∈ A, (f i₀ : ℝ) = #A * N / ((n : ℝ) + 1) := by
    rw [eq_div_iff hn1.ne']; exact m1
  have hS2 : ∑ f ∈ A, (f i₀ : ℝ) ^ 2 = #A * N * (2 * N + n) / (((n : ℝ) + 1) * ((n : ℝ) + 2)) := by
    rw [eq_div_iff (by positivity)]; exact m2
  have hsum : ∑ f ∈ A, ((1 + c + c ^ 2 / 2 * K)
        + (-(lam / N) - lam * c * K / N) * (f i₀ : ℝ)
        + lam ^ 2 * K / (2 * (N : ℝ) ^ 2) * (f i₀ : ℝ) ^ 2) = #A * (1 + X) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul,
      ← Finset.mul_sum, ← Finset.mul_sum, hS1, hS2, hX, hc, monomialVariance]
    field_simp
    ring
  calc ∑ f ∈ A, Real.exp (-(lam * (f i₀ : ℝ) / N))
      ≤ ∑ f ∈ A, Real.exp (-c) * ((1 + c + c ^ 2 / 2 * K)
        + (-(lam / N) - lam * c * K / N) * (f i₀ : ℝ)
        + lam ^ 2 * K / (2 * (N : ℝ) ^ 2) * (f i₀ : ℝ) ^ 2) := Finset.sum_le_sum hterm
    _ = Real.exp (-c) * (#A * (1 + X)) := by rw [← Finset.mul_sum, hsum]
    _ ≤ Real.exp (-c) * (#A * Real.exp X) := by
        gcongr
        linarith [Real.add_one_le_exp X]
    _ = _ := by
        rw [mul_left_comm, ← Real.exp_add, hX, hc]
        congr 2
        ring


 
theorem card_le_of_subset_chernoffRate (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η lam : ℝ} (hlam : 0 ≤ lam) (hlam1 : lam ≤ n + 1)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(Fintype.card κ * chernoffRate n η lam)
          + lam ^ 2 / 2 * (1 + 4 * lam / (9 * ((n : ℝ) + 1)))
            * ((n : ℝ) / (((n : ℝ) + 1) * ((n : ℝ) + 2))) * ∑ h, ((d h : ℝ))⁻¹) := by
  refine (card_le_of_subset_of_sum_exp_le i₀ d hlam
    (fun h ↦ sum_exp_le_variance hn hcard i₀ (hd h) hlam hlam1) E hE hEθ).trans_eq ?_
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  congr 2
  rw [chernoffRate]
  field_simp
  ring



 
theorem card_le_of_subset_layerRate (hn : 1 ≤ n) (hcard : Fintype.card ι = n + 1) (i₀ : ι)
    (d : κ → ℕ) (hd : ∀ h, 1 ≤ d h) {η : ℝ} (hη : 0 ≤ η)
    (E : Finset (κ → ι →₀ ℕ))
    (hE : E ⊆ Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h))
    (hEθ : ∀ J ∈ E, ∑ h, (J h i₀ : ℝ) / d h
      ≤ Fintype.card κ / ((n : ℝ) + 1) - Fintype.card κ * η) :
    (#E : ℝ)
      ≤ #(Fintype.piFinset fun h ↦ Finset.finsuppAntidiag (Finset.univ : Finset ι) (d h)) *
        Real.exp (-(Fintype.card κ * layerRate n η) + layerError n η * ∑ h, ((d h : ℝ))⁻¹) := by
  have hS : 0 ≤ ∑ h, ((d h : ℝ))⁻¹ := Finset.sum_nonneg fun h _ ↦ by positivity
  have hκ : (0 : ℝ) ≤ Fintype.card κ := Nat.cast_nonneg _
  rcases le_total (((n : ℝ) + 1) * ((n : ℝ) + 2) * η ^ 2 / 4)
    (chernoffRate n η (chernoffParam n η)) with h | h
  · refine (card_le_of_subset_chernoffRate hn hcard i₀ d hd (chernoffParam_nonneg hη)
      (chernoffParam_le η) E hE hEθ).trans ?_
    rw [layerRate, max_eq_right h]
    gcongr
    exact le_max_right _ _
  · refine (card_le_of_subset_eta hn hcard i₀ d hd hη E hE hEθ).trans ?_
    rw [layerRate, max_eq_left h]
    gcongr
    · linarith
    · exact le_max_left _ _

end Finset
end
end BaysSec_19

section BaysSec_20




 
































































 

 public section

open Nat

noncomputable section

namespace MvPolynomial

variable {σ R : Type*} [CommSemiring R]

 



 
theorem choose_add_mul_choose (a b c : ℕ) :
    (a + b).choose b * (a + b + c).choose c
      = (b + c).choose b * (a + (b + c)).choose (b + c) := by
  have e1 : (a + b).choose b * a ! * b ! = (a + b)! :=
    Nat.add_choose_mul_factorial_mul_factorial a b
  have e2 : (a + b + c).choose c * (a + b)! * c ! = (a + b + c)! :=
    Nat.add_choose_mul_factorial_mul_factorial (a + b) c
  have e3 : (b + c).choose c * b ! * c ! = (b + c)! :=
    Nat.add_choose_mul_factorial_mul_factorial b c
  have e4 : (a + (b + c)).choose (b + c) * a ! * (b + c)! = (a + (b + c))! :=
    Nat.add_choose_mul_factorial_mul_factorial a (b + c)
  refine Nat.eq_of_mul_eq_mul_right (m := a ! * b ! * c !)
    (Nat.mul_pos (Nat.mul_pos a.factorial_pos b.factorial_pos) c.factorial_pos) ?_
  calc (a + b).choose b * (a + b + c).choose c * (a ! * b ! * c !)
      = ((a + b).choose b * a ! * b !) * ((a + b + c).choose c * c !) := by ring
    _ = (a + b + c).choose c * (a + b)! * c ! := by rw [e1]; ring
    _ = (a + b + c)! := e2
    _ = (a + (b + c))! := by rw [add_assoc]
    _ = (a + (b + c)).choose (b + c) * a ! * (b + c)! := e4.symm
    _ = (a + (b + c)).choose (b + c) * a ! * ((b + c).choose c * b ! * c !) := by rw [e3]
    _ = (b + c).choose c * (a + (b + c)).choose (b + c) * (a ! * b ! * c !) := by ring
    _ = (b + c).choose b * (a + (b + c)).choose (b + c) * (a ! * b ! * c !) := by
        rw [Nat.choose_symm_add]


 
theorem prod_choose_eq_zero {μ m : σ →₀ ℕ} (h : ¬ μ ≤ m) :
    (μ.prod fun j k ↦ (m j).choose k) = 0 := by
  rw [Finsupp.le_def] at h
  push Not at h
  obtain ⟨j, hj⟩ := h
  exact Finset.prod_eq_zero (i := j) (Finsupp.mem_support_iff.mpr (by omega))
    (Nat.choose_eq_zero_of_lt hj)

 




 
def hasseDeriv (μ : σ →₀ ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (basisMonomials σ R).constr R fun m ↦
    monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) : R)

 
theorem hasseDeriv_apply (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ P = ∑ m ∈ P.support,
      monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * P.coeff m) := by
  rw [hasseDeriv, Module.Basis.constr_apply]
  rw [show (basisMonomials σ R).repr P = AddMonoidAlgebra.coeff P from rfl, sum_def]
  exact Finset.sum_congr rfl fun m _ ↦ by rw [smul_monomial, smul_eq_mul, mul_comm]

 
@[simp]
theorem hasseDeriv_monomial (μ m : σ →₀ ℕ) (a : R) :
    hasseDeriv μ (monomial m a) = monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * a) := by
  classical
  rcases eq_or_ne a 0 with rfl | ha
  · simp
  · rw [hasseDeriv_apply]
    simp [support_monomial, ha, coeff_monomial]


 
theorem hasseDeriv_coeff (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (n : σ →₀ ℕ) :
    (hasseDeriv μ P).coeff n
      = ((μ.prod fun j k ↦ (n j + k).choose k : ℕ) : R) * P.coeff (n + μ) := by
  classical
  rw [hasseDeriv_apply, coeff_sum]
  simp only [coeff_monomial]
  rw [Finset.sum_eq_single (n + μ)]
  · rw [ite_eq_left (add_tsub_cancel_right n μ)]
    have h : (μ.prod fun j k ↦ ((n + μ) j).choose k) = μ.prod fun j k ↦ (n j + k).choose k :=
      Finsupp.prod_congr fun j _ ↦ by rw [Finsupp.add_apply]
    rw [h]
  · intro m _ hne
    by_cases h : m - μ = n
    · rw [ite_eq_left h]
      have hle : ¬ μ ≤ m := fun hle ↦ hne (by rw [← h, tsub_add_cancel_of_le hle])
      rw [prod_choose_eq_zero hle]
      simp
    · rw [ite_eq_right h]
  · intro h
    rw [notMem_support_iff.mp h]
    simp

 
@[simp]
theorem hasseDeriv_zero : (hasseDeriv 0 : MvPolynomial σ R →ₗ[R] MvPolynomial σ R) = .id := by
  ext P n
  simp [hasseDeriv_coeff]

 
theorem hasseDeriv_zero_apply (P : MvPolynomial σ R) : hasseDeriv 0 P = P := by
  rw [hasseDeriv_zero]; rfl

 



 
theorem prod_choose_comp (μ ν n : σ →₀ ℕ) :
    (μ.prod fun j k ↦ (n j + k).choose k) * (ν.prod fun j k ↦ ((n + μ) j + k).choose k)
      = (μ.prod fun j k ↦ (k + ν j).choose k) * ((μ + ν).prod fun j k ↦ (n j + k).choose k) := by
  classical
  set s : Finset σ := μ.support ∪ ν.support with hs
  have h1 : (μ.prod fun j k ↦ (n j + k).choose k) = ∏ j ∈ s, (n j + μ j).choose (μ j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
  have h2 : (ν.prod fun j k ↦ ((n + μ) j + k).choose k)
      = ∏ j ∈ s, (n j + μ j + ν j).choose (ν j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_right _ (by simp)
  have h3 : (μ.prod fun j k ↦ (k + ν j).choose k) = ∏ j ∈ s, (μ j + ν j).choose (μ j) :=
    Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
  have h4 : ((μ + ν).prod fun j k ↦ (n j + k).choose k)
      = ∏ j ∈ s, (n j + (μ j + ν j)).choose (μ j + ν j) :=
    Finsupp.prod_of_support_subset _
      (Finsupp.support_add.trans (Finset.union_subset_union subset_rfl subset_rfl)) _ (by simp)
  rw [h1, h2, h3, h4, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ ↦ choose_add_mul_choose (n j) (μ j) (ν j)



 
theorem hasseDeriv_comp (μ ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P)
      = (μ.prod fun j k ↦ (k + ν j).choose k) • hasseDeriv (μ + ν) P := by
  ext n
  rw [coeff_smul, hasseDeriv_coeff, hasseDeriv_coeff, hasseDeriv_coeff, nsmul_eq_mul,
    ← add_assoc, ← mul_assoc, ← mul_assoc, ← Nat.cast_mul, ← Nat.cast_mul,
    prod_choose_comp μ ν n]

 
theorem hasseDeriv_commute (μ ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P) = hasseDeriv ν (hasseDeriv μ P) := by
  classical
  have key : (μ.prod fun j k ↦ (k + ν j).choose k) = ν.prod fun j k ↦ (k + μ j).choose k := by
    set s : Finset σ := μ.support ∪ ν.support with hs
    have h1 : (μ.prod fun j k ↦ (k + ν j).choose k) = ∏ j ∈ s, (μ j + ν j).choose (μ j) :=
      Finsupp.prod_of_support_subset _ Finset.subset_union_left _ (by simp)
    have h2 : (ν.prod fun j k ↦ (k + μ j).choose k) = ∏ j ∈ s, (ν j + μ j).choose (ν j) :=
      Finsupp.prod_of_support_subset _ Finset.subset_union_right _ (by simp)
    rw [h1, h2]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [add_comm (ν j) (μ j), Nat.choose_symm_add]
  rw [hasseDeriv_comp, hasseDeriv_comp, add_comm ν μ, key]


 
theorem hasseDeriv_comp_of_disjoint {μ ν : σ →₀ ℕ} (h : Disjoint μ.support ν.support)
    (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P) = hasseDeriv (μ + ν) P := by
  rw [hasseDeriv_comp]
  have : (μ.prod fun j k ↦ (k + ν j).choose k) = 1 := by
    refine Finset.prod_eq_one fun j hj ↦ ?_
    have hν : ν j = 0 := Finsupp.notMem_support_iff.mp (Finset.disjoint_left.mp h hj)
    simp only [hν, add_zero, Nat.choose_self]
  rw [this, one_smul]

 

 
theorem hasseDeriv_single_one (j : σ) (P : MvPolynomial σ R) :
    hasseDeriv (Finsupp.single j 1) P = pderiv j P := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
      rw [hasseDeriv_monomial, pderiv_monomial]
      rw [Finsupp.prod_single_index (by simp)]
      rw [Nat.choose_one_right, mul_comm]
  | add p q hp hq => rw [map_add, map_add, hp, hq]


 
theorem factorial_smul_hasseDeriv_single (j : σ) (k : ℕ) (P : MvPolynomial σ R) :
    (k ! : ℕ) • hasseDeriv (Finsupp.single j k) P = (pderiv j)^[k] P := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [Function.iterate_succ_apply', ← ih, ← hasseDeriv_single_one, map_nsmul,
        hasseDeriv_comp, Finsupp.prod_single_index (by simp), Finsupp.single_eq_same,
        ← Finsupp.single_add, smul_smul, Nat.choose_one_right, Nat.factorial_succ, add_comm 1 k, Nat.mul_comm]

 


 
theorem uniqueAlgEquiv_hasseDeriv [Unique σ] (k : ℕ) (P : MvPolynomial σ R) :
    uniqueAlgEquiv R σ (hasseDeriv (Finsupp.single default k) P) =
      Polynomial.hasseDeriv k (uniqueAlgEquiv R σ P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial m a =>
      rw [hasseDeriv_monomial, uniqueAlgEquiv_monomial, uniqueAlgEquiv_monomial,
        Polynomial.hasseDeriv_monomial, Finsupp.prod_single_index (by simp),
        Finsupp.tsub_apply, Finsupp.single_eq_same]
  | add p q hp hq => rw [map_add, map_add, map_add, map_add, hp, hq]

 

 
theorem degreeOf_hasseDeriv_le (μ : σ →₀ ℕ) (P : MvPolynomial σ R) (j : σ) :
    (hasseDeriv μ P).degreeOf j ≤ P.degreeOf j - μ j := by
  classical
  rw [degreeOf_le_iff]
  intro m hm
  have hne : P.coeff (m + μ) ≠ 0 := by
    intro h
    rw [mem_support_iff, hasseDeriv_coeff, h, mul_zero] at hm
    exact hm rfl
  have := (degreeOf_le_iff).mp (le_refl (P.degreeOf j)) (m + μ) (mem_support_iff.mpr hne)
  rw [Finsupp.add_apply] at this
  omega

 
theorem totalDegree_hasseDeriv_le (μ : σ →₀ ℕ) (P : MvPolynomial σ R) :
    (hasseDeriv μ P).totalDegree ≤ P.totalDegree - μ.sum fun _ k ↦ k := by
  classical
  refine Finset.sup_le fun m hm ↦ ?_
  have hne : P.coeff (m + μ) ≠ 0 := by
    intro h
    rw [mem_support_iff, hasseDeriv_coeff, h, mul_zero] at hm
    exact hm rfl
  have hle : ((m + μ).sum fun _ k ↦ k) ≤ P.totalDegree :=
    le_totalDegree (mem_support_iff.mpr hne)
  rw [Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ rfl)] at hle
  omega

 

 
example (μ m : σ →₀ ℕ) (a : R) :
    hasseDeriv μ (monomial m a) = monomial (m - μ) ((μ.prod fun j k ↦ (m j).choose k : ℕ) * a) :=
  hasseDeriv_monomial μ m a

 
example (μ ν : σ →₀ ℕ) (P : MvPolynomial σ R) :
    hasseDeriv μ (hasseDeriv ν P)
      = (μ.prod fun j k ↦ (k + ν j).choose k) • hasseDeriv (μ + ν) P :=
  hasseDeriv_comp μ ν P




 
example : hasseDeriv (Finsupp.single () 2) ((X () : MvPolynomial Unit (ZMod 2)) ^ 2) = 1 := by
  rw [X_pow_eq_monomial, hasseDeriv_monomial, Finsupp.prod_single_index (by simp),
    Finsupp.single_eq_same, Nat.choose_self]
  simp


 
example : pderiv () ((X () : MvPolynomial Unit (ZMod 2)) ^ 2) = 0 := by
  rw [X_pow_eq_monomial, pderiv_monomial, Finsupp.single_eq_same]
  simp only [cast_ofNat, one_mul, monomial_eq_zero]
  decide

end MvPolynomial
end
end
end BaysSec_20

section BaysSec_21




 










































 

public section

open Filter

namespace AbsoluteValue

variable {F : Type*} [Field F]





 
theorem isNonarchimedean_of_natCast_le_one {w : AbsoluteValue F ℝ}
    (h : ∀ n : ℕ, w (n : F) ≤ 1) : IsNonarchimedean (w : F → ℝ) := by
  intro x y
  set M := max (w x) (w y) with hM
  have hM0 : (0 : ℝ) ≤ M := le_trans (w.nonneg x) (le_max_left _ _)
  have key : ∀ n : ℕ, w (x + y) ^ (n + 1) ≤ (n + 2 : ℝ) * M ^ (n + 1) := by
    intro n
    rw [← map_pow, add_pow]
    refine le_trans (w.sum_le _ _) ?_
    have hb : ∀ k ∈ Finset.range (n + 2),
        w (x ^ k * y ^ (n + 1 - k) * ((n + 1).choose k : F)) ≤ M ^ (n + 1) := by
      intro k hk
      rw [Finset.mem_range] at hk
      rw [map_mul, map_mul, map_pow, map_pow]
      have h1 : w x ^ k ≤ M ^ k := pow_le_pow_left₀ (w.nonneg x) (le_max_left _ _) k
      have h2 : w y ^ (n + 1 - k) ≤ M ^ (n + 1 - k) :=
        pow_le_pow_left₀ (w.nonneg y) (le_max_right _ _) _
      calc w x ^ k * w y ^ (n + 1 - k) * w ((n + 1).choose k : F)
          ≤ M ^ k * M ^ (n + 1 - k) * 1 :=
            mul_le_mul (mul_le_mul h1 h2 (by positivity) (by positivity))
              (h _) (w.nonneg _) (by positivity)
        _ = M ^ (n + 1) := by rw [mul_one, ← pow_add]; congr 1; omega
    calc ∑ k ∈ Finset.range (n + 2), w (x ^ k * y ^ (n + 1 - k) * ((n + 1).choose k : F))
        ≤ ∑ _k ∈ Finset.range (n + 2), M ^ (n + 1) := Finset.sum_le_sum hb
      _ = (n + 2 : ℝ) * M ^ (n + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  by_contra hcon
  rw [not_le] at hcon
  have ha : 0 < w (x + y) := lt_of_le_of_lt hM0 hcon
  set q : ℝ := M / w (x + y) with hq
  have hq0 : 0 ≤ q := div_nonneg hM0 ha.le
  have hq1 : q < 1 := (div_lt_one ha).mpr hcon
  have hone : ∀ n : ℕ, (1 : ℝ) ≤ (n + 2 : ℝ) * q ^ (n + 1) := by
    intro n
    rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos ha _), one_mul]
    exact key n
  have habs : |q| < 1 := by rwa [abs_of_nonneg hq0]
  have hlim : Tendsto (fun n : ℕ => (n + 2 : ℝ) * q ^ (n + 1)) atTop (nhds 0) := by
    have h0 := ((tendsto_self_mul_const_pow_of_abs_lt_one habs).add
      ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one habs).const_mul 2)).mul_const q
    simp only [mul_zero, zero_add, zero_mul] at h0
    refine h0.congr fun n => ?_
    rw [pow_succ]
    ring
  linarith [ge_of_tendsto' hlim hone]





 
theorem le_one_of_isIntegral {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    (h : ∀ n : ℤ, w (n : F) ≤ 1) {y : F} (hy : IsIntegral ℤ y) : w y ≤ 1 := by
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨p, hmonic, hp⟩ := hy
  set n := p.natDegree with hn
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h0 | h0
    · rw [Polynomial.eq_one_of_monic_natDegree_zero hmonic h0] at hp
      simp at hp
    · exact h0
  have hsum : (0 : F) = ∑ i ∈ Finset.range (n + 1), (p.coeff i : F) * y ^ i := by
    rw [← hp, Polynomial.eval₂_eq_sum_range]
    simp [hn]
  rw [Finset.sum_range_succ, hmonic.coeff_natDegree] at hsum
  have hpow : y ^ n = -∑ i ∈ Finset.range n, (p.coeff i : F) * y ^ i := by
    rw [Int.cast_one, one_mul] at hsum
    linear_combination -hsum
  obtain ⟨b, hb, hble⟩ := hna.finset_image_add_of_nonempty
    (fun i => (p.coeff i : F) * y ^ i) (Finset.nonempty_range_iff.mpr hn0.ne')
  have hle : w y ^ n ≤ w y ^ b := by
    rw [← map_pow, hpow, w.map_neg]
    refine hble.trans ?_
    rw [map_mul, map_pow]
    exact mul_le_of_le_one_left (by positivity) (h _)
  have hbn : b + 1 ≤ n := Finset.mem_range.mp hb
  have : w y ^ b < w y ^ n := pow_lt_pow_right₀ hcon (by omega)
  linarith



 
 noncomputable def nonarchRpow {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    {t : ℝ} (ht : 0 < t) : AbsoluteValue F ℝ :=
  { toFun := fun x => w x ^ t
  , map_mul' := fun x y => by rw [map_mul, Real.mul_rpow (w.nonneg x) (w.nonneg y)]
  , nonneg' := fun x => Real.rpow_nonneg (w.nonneg x) t
  , eq_zero' := fun x => by
      rw [Real.rpow_eq_zero_iff_of_nonneg (w.nonneg x)]
      simp [ht.ne', w.eq_zero]
  , add_le' := fun x y => by
      have h1 : w (x + y) ^ t ≤ max (w x) (w y) ^ t :=
        Real.rpow_le_rpow (w.nonneg _) (hna x y) ht.le
      have h2 : max (w x) (w y) ^ t = max (w x ^ t) (w y ^ t) := by
        rcases max_cases (w x) (w y) with ⟨he, hle⟩ | ⟨he, hlt⟩
        · rw [he, max_eq_left (Real.rpow_le_rpow (w.nonneg y) hle ht.le)]
        · rw [he, max_eq_right (Real.rpow_le_rpow (w.nonneg x) hlt.le ht.le)]
      rw [h2] at h1
      exact h1.trans (max_le_add_of_nonneg (Real.rpow_nonneg (w.nonneg x) t)
        (Real.rpow_nonneg (w.nonneg y) t)) }

@[simp] theorem nonarchRpow_apply {w : AbsoluteValue F ℝ} (hna : IsNonarchimedean (w : F → ℝ))
    {t : ℝ} (ht : 0 < t) (x : F) : nonarchRpow hna ht x = w x ^ t := rfl

end AbsoluteValue

section Examples

 



 
example : ¬ ∃ N : AbsoluteValue ℚ ℝ, ∀ x : ℚ, N x = |(x : ℝ)| ^ (2 : ℕ) := by
  rintro ⟨N, hN⟩
  have h1 := N.add_le 1 1
  rw [hN] at h1
  norm_num at h1



 
example (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (a + b) ^ t ≤ a ^ t + b ^ t :=
  Real.rpow_add_le_add_rpow ha hb ht.le ht1

end Examples
end
end BaysSec_21

section BaysSec_22




 





















































 

public section

open Filter NumberField


 
theorem AbsoluteValue.eq_norm_of_apply_ofReal {N : AbsoluteValue ℂ ℝ}
    (h : ∀ r : ℝ, N (r : ℂ) = |r|) (z : ℂ) : N z = ‖z‖ := by
  have hI : N Complex.I = 1 := by
    have h2 : N Complex.I ^ 2 = 1 := by
      rw [← map_pow, Complex.I_sq, show ((-1 : ℂ)) = ((-1 : ℝ) : ℂ) by norm_num, h]
      norm_num
    nlinarith [N.nonneg Complex.I]
  have hupper : ∀ y : ℂ, N y ≤ 2 * ‖y‖ := by
    intro y
    have hy : y = (y.re : ℂ) + (y.im : ℂ) * Complex.I := (Complex.re_add_im y).symm
    calc N y ≤ N ((y.re : ℂ)) + N ((y.im : ℂ) * Complex.I) := by
          conv_lhs => rw [hy]
          exact N.add_le _ _
      _ = |y.re| + |y.im| := by rw [map_mul, hI, mul_one, h, h]
      _ ≤ 2 * ‖y‖ := by
          have h1 := Complex.abs_re_le_norm y
          have h2 := Complex.abs_im_le_norm y
          linarith
  have hle : ∀ y : ℂ, N y ≤ ‖y‖ := by
    intro y
    by_contra hcon
    push Not at hcon
    have hNy : 0 < N y := lt_of_le_of_lt (norm_nonneg y) hcon
    set q := ‖y‖ / N y with hq
    have hq0 : 0 ≤ q := div_nonneg (norm_nonneg y) hNy.le
    have hq1 : q < 1 := (div_lt_one hNy).mpr hcon
    have hone : ∀ n : ℕ, (1 : ℝ) ≤ 2 * q ^ n := by
      intro n
      have hn := hupper (y ^ n)
      rw [map_pow, norm_pow] at hn
      rw [hq, div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hNy n), one_mul]
      exact hn
    have hlim : Tendsto (fun n : ℕ => 2 * q ^ n) atTop (nhds 0) := by
      simpa using
        (tendsto_pow_atTop_nhds_zero_of_abs_lt_one (by rwa [abs_of_nonneg hq0])).const_mul 2
    linarith [ge_of_tendsto' hlim hone]
  rcases eq_or_ne z 0 with rfl | hz0
  · simp
  · refine le_antisymm (hle z) ?_
    have h1 := hle z⁻¹
    rw [map_inv₀, norm_inv] at h1
    have hNz : 0 < N z := N.pos hz0
    have hnz : 0 < ‖z‖ := norm_pos_iff.mpr hz0
    exact (inv_le_inv₀ hNz hnz).mp h1

theorem AbsoluteValue.isInfinitePlace_of_realRingHom {F : Type*} [Field F]
    {w : AbsoluteValue F ℝ} (ι : ℝ →+* w.Completion) (hι : ∀ r : ℝ, ‖ι r‖ = ‖r‖) :
    IsInfinitePlace w := by
  let _ : Algebra ℝ w.Completion := ι.toAlgebra
  have hmap : ∀ r : ℝ, algebraMap ℝ w.Completion r = ι r := fun _ => rfl
  let _ : NormedAlgebra ℝ w.Completion :=
    { norm_smul_le := fun r x => by
        rw [Algebra.smul_def, hmap, norm_mul, hι] }
  obtain ⟨ψ, hψ⟩ : ∃ ψ : w.Completion →+* ℂ, ∀ x, ‖ψ x‖ = ‖x‖ := by
    rcases NormedAlgebra.Real.nonempty_algEquiv_or w.Completion with hr | hr
    · obtain ⟨e⟩ := hr
      have hs : ∀ r : ℝ, ‖e.symm r‖ = ‖r‖ := fun r => by
        rw [show e.symm r = algebraMap ℝ w.Completion r by simpa using e.symm.commutes r, hmap, hι]
      refine ⟨Complex.ofRealHom.comp e.toRingHom, fun x => ?_⟩
      rw [RingHom.comp_apply]
      rw [show (Complex.ofRealHom (e.toRingHom x)) = ((e x : ℝ) : ℂ) from rfl,
        Complex.norm_real, ← hs (e x), AlgEquiv.symm_apply_apply]
    · obtain ⟨e⟩ := hr
      have hs : ∀ r : ℝ, ‖e.symm (r : ℂ)‖ = ‖r‖ := fun r => by
        rw [show e.symm (r : ℂ) = algebraMap ℝ w.Completion r by
          simpa using e.symm.commutes r, hmap, hι]
      let N : AbsoluteValue ℂ ℝ :=
        { toFun := fun z => ‖e.symm z‖
          , map_mul' := fun x y => by rw [map_mul, norm_mul]
          , nonneg' := fun _ => norm_nonneg _
          , eq_zero' := fun z => by rw [norm_eq_zero, EmbeddingLike.map_eq_zero_iff]
          , add_le' := fun x y => by rw [map_add]; exact norm_add_le _ _ }
      have hNr : ∀ r : ℝ, N (r : ℂ) = |r| := fun r => by
        change ‖e.symm (r : ℂ)‖ = |r|
        rw [hs r, Real.norm_eq_abs]
      have hN : ∀ z : ℂ, ‖e.symm z‖ = ‖z‖ := AbsoluteValue.eq_norm_of_apply_ofReal hNr
      refine ⟨e.toRingHom, fun x => ?_⟩
      change ‖e x‖ = ‖x‖
      rw [← hN (e x), AlgEquiv.symm_apply_apply]
  let j : WithAbs w →+* w.Completion :=
    { toFun := fun x => (x : w.Completion)
      map_zero' := AbsoluteValue.Completion.coe_zero
      map_one' := AbsoluteValue.Completion.coe_one
      map_add' := AbsoluteValue.Completion.coe_add
      map_mul' := AbsoluteValue.Completion.coe_mul }
  refine ⟨ψ.comp (j.comp (WithAbs.equiv w).symm.toRingHom), ?_⟩
  refine AbsoluteValue.ext fun x => ?_
  rw [place_apply, RingHom.comp_apply, hψ]
  exact AbsoluteValue.Completion.norm_coe _

open NumberField.InfinitePlace in

 
theorem NumberField.exists_realRingHom_completion_of_liesOver
    {K F : Type*} [Field K] [Field F] [Algebra K F]
    (v : NumberField.InfinitePlace K) (w : AbsoluteValue F ℝ) [w.LiesOver v.1] :
    ∃ ι : ℝ →+* w.Completion, ∀ r : ℝ, ‖ι r‖ = ‖r‖ := by
  let g : (v.1).Completion →+* w.Completion :=
    AbsoluteValue.Completion.map v.1 w
  have hg : ∀ y : (v.1).Completion, ‖g y‖ = ‖y‖ :=
    (AddMonoidHomClass.isometry_iff_norm g).mp
      (AbsoluteValue.Completion.isometry_map v.1 w)
  have hq : ∀ y : NumberField.InfinitePlace.Completion v,
      ‖(RingEquiv.refl v.1.Completion) y‖ = ‖y‖ := fun _ => rfl
  rcases v.isReal_or_isComplex with hv | hv
  · refine ⟨g.comp ((RingEquiv.refl v.1.Completion).toRingHom.comp
      (NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm.toRingHom),
      fun r => ?_⟩
    have hemb : ∀ y : NumberField.InfinitePlace.Completion v,
        ‖NumberField.InfinitePlace.Completion.extensionEmbeddingOfIsReal hv y‖ = ‖y‖ :=
      (AddMonoidHomClass.isometry_iff_norm _).mp
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbeddingOfIsReal hv)
    have hr : ‖(NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r‖ = ‖r‖ := by
      rw [← hemb ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r),
        ← NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal_apply hv,
        RingEquiv.apply_symm_apply]
    change ‖g ((RingEquiv.refl v.1.Completion)
      ((NumberField.InfinitePlace.Completion.ringEquivRealOfIsReal hv).symm r))‖ = ‖r‖
    rw [hg, hq, hr]
  · refine ⟨g.comp ((RingEquiv.refl v.1.Completion).toRingHom.comp
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm.toRingHom.comp
        Complex.ofRealHom)), fun r => ?_⟩
    have hemb : ∀ y : NumberField.InfinitePlace.Completion v,
        ‖NumberField.InfinitePlace.Completion.extensionEmbedding v y‖ = ‖y‖ :=
      (AddMonoidHomClass.isometry_iff_norm _).mp
        (NumberField.InfinitePlace.Completion.isometry_extensionEmbedding v)
    have hr : ‖(NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
        (r : ℂ)‖ = ‖r‖ := by
      rw [← hemb ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
          (r : ℂ)),
        ← NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex_apply hv,
        RingEquiv.apply_symm_apply, Complex.norm_real]
    change ‖g ((RingEquiv.refl v.1.Completion)
      ((NumberField.InfinitePlace.Completion.ringEquivComplexOfIsComplex hv).symm
        (Complex.ofRealHom r)))‖ = ‖r‖
    rw [hg, hq]
    exact hr

namespace NumberField

variable {K F : Type*} [Field K] [Field F] [Algebra K F]


 
theorem isInfinitePlace_of_liesOver (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] : IsInfinitePlace w :=
  let ⟨ι, hι⟩ := exists_realRingHom_completion_of_liesOver v w
  AbsoluteValue.isInfinitePlace_of_realRingHom ι hι

 
theorem exists_infinitePlace_eq_of_liesOver (v : InfinitePlace K) (w : AbsoluteValue F ℝ)
    [w.LiesOver v.1] : ∃ w' : InfinitePlace F, w'.1 = w :=
  (isInfinitePlace_iff w).mp (isInfinitePlace_of_liesOver v w)


 
theorem exists_liesOver_infinitePlace [Algebra.IsAlgebraic K F] (v : InfinitePlace K) :
    ∃ w : InfinitePlace F, (w.1).LiesOver v.1 := by
  let _ : Algebra K ℂ := v.embedding.toAlgebra
  let ψ : F →ₐ[K] ℂ := IsAlgClosed.lift
  refine ⟨InfinitePlace.mk ψ.toRingHom, ⟨AbsoluteValue.ext fun u => ?_⟩⟩
  change ‖ψ (algebraMap K F u)‖ = v.1 u
  rw [ψ.commutes u, RingHom.algebraMap_toAlgebra]
  conv_rhs => rw [← v.mk_embedding]
  rfl

end NumberField

section Examples

 




 
example {K F : Type*} [Field K] [Field F] [Algebra K F] (v : NumberField.InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] : NumberField.IsInfinitePlace w :=
  NumberField.isInfinitePlace_of_liesOver v w



 
example {K F : Type*} [Field K] [Field F] [Algebra K F] (v : NumberField.InfinitePlace K)
    (w : AbsoluteValue F ℝ) [w.LiesOver v.1] :
    ∃ w' : NumberField.InfinitePlace F, ∀ y : F, w y = w' y := by
  obtain ⟨w', hw'⟩ := NumberField.exists_infinitePlace_eq_of_liesOver v w
  exact ⟨w', fun y => by rw [← hw']; rfl⟩



 
example (f : ℂ ≃ₐ[ℝ] ℂ) (z : ℂ) : ‖f z‖ = ‖z‖ := by
  refine AbsoluteValue.eq_norm_of_apply_ofReal (N :=
    { toFun := fun u => ‖f u‖
      , map_mul' := fun x y => by rw [map_mul, norm_mul]
      , nonneg' := fun _ => norm_nonneg _
      , eq_zero' := fun u => by rw [norm_eq_zero, EmbeddingLike.map_eq_zero_iff]
      , add_le' := fun x y => by rw [map_add]; exact norm_add_le _ _ }) ?_ z
  intro r
  change ‖f ((r : ℝ) : ℂ)‖ = |r|
  rw [show ((r : ℝ) : ℂ) = algebraMap ℝ ℂ r from rfl, f.commutes r]
  simp

end Examples
end
end BaysSec_22

section BaysSec_23




 


































 

 public section

namespace Fin

 
theorem sum_le_two_mul_last : ∀ {n : ℕ} (D : Fin (n + 1) → ℝ), (∀ j, 0 ≤ D j) →
    (∀ j : Fin n, 2 * D j.castSucc ≤ D j.succ) → ∑ j, D j ≤ 2 * D (Fin.last n) := by
  intro n
  induction n with
  | zero =>
      intro D hnn _
      rw [Fin.sum_univ_one]
      have h0 : (0 : Fin 1) = Fin.last 0 := rfl
      rw [h0]
      linarith [hnn (Fin.last 0)]
  | succ n ih =>
      intro D hnn h
      rw [Fin.sum_univ_castSucc]
      have hIH := ih (fun j ↦ D j.castSucc) (fun j ↦ hnn _)
        (fun j ↦ by rw [← Fin.succ_castSucc]; exact h j.castSucc)
      have hlast := h (Fin.last n)
      rw [Fin.succ_last] at hlast
      linarith [hnn (Fin.last (n + 1))]

end Fin

namespace Real

 
theorem sum_range_cast_id (n : ℕ) : ∑ i ∈ Finset.range n, (i : ℝ) = n * (n - 1) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring

 
theorem le_sum_max_sub_div_aux {p e n : ℕ} (hn : n ≤ p) {x : ℝ} :
    (n : ℝ) * x - (n : ℝ) * ((n : ℝ) - 1) / 2 / e
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
  have hstep : ∑ i ∈ Finset.range n, (x - (i : ℕ) / (e : ℝ))
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
    refine le_trans (Finset.sum_le_sum fun i _ ↦ le_max_right 0 _) ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun i hi ↦ Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hn))
      fun i _ _ ↦ le_max_left _ _
  refine le_trans (le_of_eq ?_) hstep
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  simp only [div_eq_mul_inv, ← Finset.sum_mul, sum_range_cast_id]

 
theorem le_sum_max_sub_div {p e : ℕ} (hp : 0 < p) (hple : p ≤ e + 1) (he : 1 ≤ e) {x : ℝ}
    (hx : 0 ≤ x) :
    (p : ℝ) * min (x / 2) (x ^ 2 / 4)
      ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
  have hep : (0 : ℝ) < e := by exact_mod_cast he
  have hpp : (0 : ℝ) < p := by exact_mod_cast hp
  have hple' : (p : ℝ) ≤ (e : ℝ) + 1 := by exact_mod_cast hple
  have he' : (1 : ℝ) ≤ e := by exact_mod_cast he
  rcases le_or_gt ((p : ℝ) - 1) (x * e) with hcase | hcase
  · refine le_trans (mul_le_mul_of_nonneg_left (min_le_left _ _) hpp.le) ?_
    refine le_trans ?_ (le_sum_max_sub_div_aux (le_refl p) (e := e) (x := x))
    have hd1 : ((p : ℝ) - 1) / e ≤ x := (div_le_iff₀ hep).mpr hcase
    have hd2 : (p : ℝ) * ((p : ℝ) - 1) / 2 / e = (p : ℝ) * (((p : ℝ) - 1) / e) / 2 := by
      field_simp
    rw [hd2]
    have := mul_le_mul_of_nonneg_left hd1 hpp.le
    linarith
  · set N : ℕ := ⌊x * e⌋₊ with hN
    have hfl : (N : ℝ) ≤ x * e := Nat.floor_le (by positivity)
    have hfl' : x * e < (N : ℝ) + 1 := Nat.lt_floor_add_one _
    have hNp : N + 1 ≤ p := by
      have h1 : (N : ℝ) + 1 < (p : ℝ) := by linarith
      have h2 : N + 1 < p := by exact_mod_cast h1
      omega
    have hkey := le_sum_max_sub_div_aux (n := N + 1) (e := e) hNp (x := x)
    have hkey' : ((N : ℝ) + 1) * x - ((N : ℝ) + 1) * (N : ℝ) / 2 / e
        ≤ ∑ i ∈ Finset.range p, max 0 (x - (i : ℕ) / (e : ℝ)) := by
      refine le_trans (le_of_eq ?_) hkey
      push_cast
      ring
    refine le_trans (mul_le_mul_of_nonneg_left (min_le_right _ _) hpp.le) (le_trans ?_ hkey')
    have h2e : (p : ℝ) ≤ 2 * e := by linarith
    have hNe : (N : ℝ) / e ≤ x := (div_le_iff₀ hep).mpr hfl
    have hA : ((N : ℝ) + 1) * (N : ℝ) / 2 / e = ((N : ℝ) + 1) * ((N : ℝ) / e) / 2 := by
      field_simp
    have hstep1 : ((N : ℝ) + 1) * x / 2
        ≤ ((N : ℝ) + 1) * x - ((N : ℝ) + 1) * (N : ℝ) / 2 / e := by
      rw [hA]
      have := mul_le_mul_of_nonneg_left hNe (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)
      linarith
    have hstep2 : x * e * x / 2 ≤ ((N : ℝ) + 1) * x / 2 := by
      have := mul_le_mul_of_nonneg_right hfl'.le hx
      linarith
    have hstep3 : (p : ℝ) * (x ^ 2 / 4) ≤ x * e * x / 2 := by
      nlinarith [mul_le_mul_of_nonneg_right h2e (sq_nonneg x)]
    linarith

 
theorem roth_numeric {mm θ t x s c : ℝ} (hmm : 0 ≤ mm) (hθ0 : 0 < θ) (hθ : θ < 1 / 2)
    (hs : s ≤ θ ^ 2) (hx : x = t - s) (hc : c ≤ 2 * mm + 2)
    (ht : 2 * (mm + 2) * θ < t) (hmin : min (x / 2) (x ^ 2 / 4) ≤ c * θ ^ 2 + s) : False := by
  have hθ2 : θ ^ 2 < θ / 2 := by nlinarith
  have hxlb : (2 * mm + 3.5) * θ < x := by nlinarith
  have hub : c * θ ^ 2 + s ≤ (2 * mm + 3) * θ ^ 2 := by nlinarith
  have hx0 : 0 < x := by nlinarith
  rcases min_cases (x / 2) (x ^ 2 / 4) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h] at hmin
    have hgap : (0 : ℝ) < (2 * mm + 3) * (θ / 2 - θ ^ 2) :=
      mul_pos (by linarith) (by linarith)
    nlinarith [hgap]
  · rw [h] at hmin
    have hpos : (0 : ℝ) < (2 * mm + 3.5) * θ := mul_pos (by linarith) hθ0
    have hsq : ((2 * mm + 3.5) * θ) ^ 2 < x ^ 2 := by
      rw [sq, sq]
      exact mul_self_lt_mul_self hpos.le hxlb
    have hfin : (2 * mm + 3) * θ ^ 2 * 4 ≤ ((2 * mm + 3.5) * θ) ^ 2 := by
      nlinarith [sq_nonneg θ, mul_nonneg (mul_nonneg hmm hmm) (sq_nonneg θ),
        mul_nonneg hmm (sq_nonneg θ)]
    linarith

end Real
end
end BaysSec_23
