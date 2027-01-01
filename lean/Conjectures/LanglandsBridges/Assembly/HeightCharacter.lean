import Mathlib
namespace V1Assembly.TraceRoute
variable {P : Type} [Group P] [TopologicalSpace P] {N : ℕ}

noncomputable def degreeChar (h : P →* Multiplicative (Fin N → ℤ)) (η : Fin N → ℂˣ) :
    P →* ℂˣ where
  toFun p := ∏ j, η j ^ (h p).toAdd j
  map_one' := by simp
  map_mul' p q := by simp [zpow_add,Finset.prod_mul_distrib]

theorem degreeChar_norm (h : P →* Multiplicative (Fin N → ℤ)) (η : Fin N → ℂˣ) (p : P) :
    ‖(degreeChar h η p : ℂ)‖ =
      Real.exp (∑ j, Real.log ‖(η j : ℂ)‖ * ((h p).toAdd j : ℝ)) := by
  change ‖(Units.coeHom ℂ) (∏ j, η j ^ (h p).toAdd j)‖ = _
  rw [map_prod,norm_prod,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro j _
  rw [mul_comm,← Real.log_zpow,Real.exp_log (zpow_pos (norm_pos_iff.mpr (η j).ne_zero) _)]
  simp [norm_zpow]

theorem degreeChar_lc (h : P →* Multiplicative (Fin N → ℤ)) (η : Fin N → ℂˣ)
    (lc : ∀ j, IsLocallyConstant (fun p => (h p).toAdd j)) :
    IsLocallyConstant (degreeChar h η) := by
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro p
  filter_upwards [Filter.eventually_all.mpr (fun j => (lc j).eventually_eq p)] with q hq
  change (∏ j, η j ^ (h q).toAdd j) = ∏ j, η j ^ (h p).toAdd j
  exact Finset.prod_congr rfl (fun j _ => congrArg (fun z : ℤ => η j ^ z) (hq j))

theorem compactDegree (h : P →* Multiplicative (Fin N → ℤ))
    (lc : ∀ j, IsLocallyConstant (fun p => (h p).toAdd j))
    (K : Subgroup P) (hc : IsCompact (K : Set P)) (g : P) (hg : g ∈ K) : h g = 1 := by
  have cont : Continuous (fun p => (h p).toAdd) := continuous_pi (fun j => (lc j).continuous)
  have fin := (hc.image cont).finite_of_discrete
  apply Multiplicative.toAdd.injective
  funext j
  have ht : Set.Finite ((fun x : Fin N → ℤ => x j) '' ((fun p => (h p).toAdd) '' (K : Set P))) :=
    fin.image _
  by_contra hn
  have nz : (h g).toAdd j ≠ 0 := hn
  have sub : Set.range (fun n : ℤ => n * (h g).toAdd j) ⊆
      (fun x : Fin N → ℤ => x j) '' ((fun p => (h p).toAdd) '' (K : Set P)) := by
    rintro _ ⟨n,rfl⟩
    exact ⟨_,⟨g ^ n,K.zpow_mem hg n,rfl⟩,by simp⟩
  exact (Set.infinite_range_of_injective (fun _ _ e => mul_right_cancel₀ nz e)) (ht.subset sub)
#print axioms compactDegree
#print axioms degreeChar_norm
end V1Assembly.TraceRoute
