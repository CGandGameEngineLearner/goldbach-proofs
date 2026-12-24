import Conjectures.Goldbach.BsdClosurePlaceCompleteApprox
noncomputable section
open scoped BigOperators
open Conjectures.Bsd.SeedPlace Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux
open Conjectures.Goldbach.BsdClosurePlaceCompleteApproxAux.Divisor
open Filter Module Real
namespace DOT1.BudgetScale
variable {K : Type} [Field K] [NumberField K]

theorem budget_divisor (f : Place K → ℝ)
    (hf : ∀ᶠ v in cofinite, f v = 0)
    (hc : ∀ v w, v.abs = w.abs → f v=f w)
    (S : Finset Nat.Primes)
    (hr : ∀ p ∉ S, ∀ e : FinEmb K p, ∃ x : K, ‖e x‖=exp (f (.fin ⟨p,e⟩))) :
    ∃ D : Divisor K, (∀ v, f v≤D v) ∧ D.deg≤psum f+∑ p ∈ S, log p.val := by
  classical
  let R (p : Nat.Primes) (t : ℝ) := if p ∈ S then (⌈t / log p.val⌉ : ℤ)*log p.val else t
  let g : Place K → ℝ := fun
    | .arch σ => f (.arch σ)
    | .fin ⟨p,e⟩ => R p (f (.fin ⟨p,e⟩))
  have hp (p : Nat.Primes) : 0<log (p.val:ℝ) := log_pos (by exact_mod_cast p.property.one_lt)
  have hg : ∀ᶠ v in cofinite, g v=0 := by
    filter_upwards [hf] with v hv
    rcases v with σ|⟨p,e⟩
    · exact hv
    · simp [g,R,hv]
  have hgc : ∀ {v w : Place K}, v.abs=w.abs → g v=g w := by
    rintro (σ|⟨p,e⟩) (τ|⟨q,d⟩) h
    · exact hc _ _ h
    · exact (Divisor.arch_fin_ne _ _ h).elim
    · exact (Divisor.arch_fin_ne _ _ h.symm).elim
    · have he : p=q := FinPlace.prime_eq (v := ⟨p,e⟩) (w := ⟨q,d⟩) (by
        rw [show FinPlace.av ⟨p,e⟩=FinPlace.av ⟨q,d⟩ from h]; exact fun _ _ => Iff.rfl)
      subst q
      exact congrArg (R p) (hc _ _ h)
  have hgr : ∀ v : FinPlace K, ∃ x : K, ‖v.2 x‖=exp (g (.fin v)) := by
    rintro ⟨p,e⟩
    by_cases h : p ∈ S
    · let z := ⌈f (.fin ⟨p,e⟩) / log p.val⌉
      refine ⟨(p.val:K)⁻¹ ^ z, ?_⟩
      simp only [g,R,ite_eq_left h]
      rw [map_zpow₀,map_inv₀,map_natCast,norm_zpow,norm_inv,cp_norm_p,inv_inv,
        ←log_zpow,exp_log (zpow_pos (Nat.cast_pos.mpr p.property.pos) _)]
    · simpa only [g,R,ite_eq_right h] using hr p h e
  let D : Divisor K := ⟨g,hg,hgc,hgr⟩
  refine ⟨D,?_,?_⟩
  · rintro (σ|⟨p,e⟩)
    · exact le_rfl
    · change f _ ≤ R p (f _)
      unfold R
      split
      · exact (div_le_iff₀ (hp p)).mp (Int.le_ceil _)
      · exact le_rfl
  let M : Place K → ℝ := fun
    | .arch _ => 0
    | .fin ⟨p,_⟩ => if p ∈ S then log p.val else 0
  have hM : ∀ᶠ v : Place K in cofinite, M v=0 := by
    rw [cofinite_place,cofinite_finPlace]
    have hS : ∀ᶠ p : Nat.Primes in cofinite, p ∉ S := by
      simpa only [Finset.mem_coe] using S.finite_toSet.eventually_cofinite_notMem
    refine hS.mono ?_
    intro p hp e
    change (if p ∈ S then Real.log (p.val:ℝ) else 0) = 0
    rw [if_neg hp]
  have hsum : psum M = ∑ p ∈ S, log p.val := by
    rw [psum_finite S (fun p hp e => by simp [M,hp])]
    simp only [M,Finset.sum_const_zero,zero_add]
    have he (p : Nat.Primes) (hp : p ∈ S) : (∑ _e : FinEmb K p, if p ∈ S then log (p.val:ℝ) else 0) = (finrank ℚ K:ℝ)*log p.val := by
      simp [hp,Finset.sum_const,NumberField.Embeddings.card,nsmul_eq_mul]
    rw [Finset.sum_congr rfl he,←Finset.mul_sum]
    field_simp [Module.finrank_pos.ne']
  rw [←hsum,←psum_add hf hM]
  change psum g ≤ psum (fun v => f v + M v)
  unfold psum
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply finsum_le_finsum
  · change {v | g v ≠ 0}.Finite
    exact Filter.eventually_cofinite.mp hg
  · have hh : ∀ᶠ v in cofinite, f v + M v=0 := by filter_upwards [hf,hM] with v hv hmv; simp [hv,hmv]
    change {v | f v + M v ≠ 0}.Finite
    exact Filter.eventually_cofinite.mp hh
  · rintro (σ|⟨p,e⟩)
    · simp [g,M]
    · by_cases h : p ∈ S
      · simp only [g,R,M,if_pos h]
        have hceil := mul_le_mul_of_nonneg_right (Int.ceil_lt_add_one (f (.fin ⟨p,e⟩)/log p.val)).le (hp p).le
        rw [add_mul,div_mul_cancel₀ _ (hp p).ne',one_mul] at hceil
        exact hceil
      · simp [g,R,M,h]

theorem budget_scale (f : Place K → ℝ)
    (hf : ∀ᶠ v in cofinite, f v=0)
    (hc : ∀ v w, v.abs=w.abs → f v=f w) (S : Finset Nat.Primes)
    (hr : ∀ p ∉ S, ∀ e : FinEmb K p, ∃ x : K, ‖e x‖=exp (f (.fin ⟨p,e⟩))) :
    ∃ x : K, x≠0 ∧
      (∀ p (e : FinEmb K p), ‖e x‖*exp (f (.fin ⟨p,e⟩))≤1) ∧
      ∀ σ : Arch K, ‖σ x‖*exp (f (.arch σ))≤exp (adelicCost K+psum f+∑ p ∈ S, log p.val) := by
  obtain ⟨D,hD,hdeg⟩ := budget_divisor f hf hc S hr
  let B := Divisor.arch (K := K) (adelicCost K+psum f+∑ p ∈ S, log p.val)
  have hDB : adelicCost K ≤ (B-D).deg := by
    rw [Divisor.deg_sub,show B.deg = adelicCost K+psum f+∑ p ∈ S, log p.val from Divisor.deg_arch _]
    linarith
  obtain ⟨x,hx,h⟩ := Divisor.small (B-D) hDB
  have ht (v : Place K) : v.abs x*exp (f v) ≤ exp (B v) := by
    refine (mul_le_mul (h v) (exp_le_exp.mpr (hD v)) (exp_pos _).le (exp_pos _).le).trans ?_
    rw [←exp_add,Divisor.sub_apply,sub_add_cancel]
  refine ⟨x,hx,?_,?_⟩
  · intro p e
    have hfin := ht (Place.fin ⟨p,e⟩)
    have hBfin : B (Place.fin ⟨p,e⟩) = 0 := Divisor.arch_fin _ _
    rw [hBfin,Real.exp_zero] at hfin
    change (Place.fin ⟨p,e⟩).abs x * exp (f (.fin ⟨p,e⟩)) ≤ 1
    exact hfin
  · intro σ
    have harch := ht (Place.arch σ)
    have hBarch : B (Place.arch σ) = adelicCost K+psum f+∑ p ∈ S, log p.val :=
      Divisor.arch_arch _ _
    rw [hBarch] at harch
    change (Place.arch σ).abs x * exp (f (.arch σ)) ≤
      exp (adelicCost K+psum f+∑ p ∈ S, log p.val)
    exact harch
end DOT1.BudgetScale
