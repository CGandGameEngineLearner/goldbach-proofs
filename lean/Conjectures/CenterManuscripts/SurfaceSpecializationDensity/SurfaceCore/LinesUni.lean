import Conjectures.CenterManuscripts.SurfaceSpecializationDensity.SurfaceCore.ReflRev

/-!
Restriction of ternary forms to the lines `v = m u - m^2 w` (chart `w = 1`) and the
factorization of a univariate polynomial with prescribed distinct roots.
-/

namespace SurfaceCore

open Polynomial

noncomputable section

/-- Restriction of `p(u, v, w)` to `u = t, v = m t - m^2, w = 1`. -/
def restr (m : ℤ) (p : P3) : Polynomial ℤ :=
  MvPolynomial.aeval (![X, C m * X - C (m ^ 2), 1] : Fin 3 → Polynomial ℤ) p

theorem restr_eval (m t : ℤ) (p : P3) :
    (restr m p).eval t = MvPolynomial.eval ![t, m * t - m ^ 2, 1] p := by
  have h : (Polynomial.evalRingHom t).comp
      (MvPolynomial.aeval (![X, C m * X - C (m ^ 2), 1] : Fin 3 → Polynomial ℤ)).toRingHom =
      MvPolynomial.eval ![t, m * t - m ^ 2, 1] := by
    apply MvPolynomial.ringHom_ext
    · intro c; simp
    · intro i; fin_cases i <;> simp
  have := congrArg (fun f : MvPolynomial (Fin 3) ℤ →+* ℤ => f p) h
  simpa [restr] using this

theorem restr_natDegree (m : ℤ) (p : P3) (n : ℕ) (hp : p.totalDegree ≤ n) :
    (restr m p).natDegree ≤ n := by
  rw [restr, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq]
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun s hs => ?_)
  refine (natDegree_mul_le).trans ?_
  have hc : (algebraMap ℤ (Polynomial ℤ) (p.coeff s)).natDegree = 0 := by
    simp [Polynomial.algebraMap_apply]
  rw [hc, zero_add]
  refine (natDegree_prod_le _ _).trans ?_
  have hsd : ∑ i ∈ s.support, s i ≤ n := by
    have := MvPolynomial.le_totalDegree hs
    exact le_trans (by rw [Finsupp.sum]) (this.trans hp)
  refine le_trans (Finset.sum_le_sum (fun i _ => ?_)) hsd
  refine natDegree_pow_le.trans ?_
  have : (![X, C m * X - C (m ^ 2), 1] i : Polynomial ℤ).natDegree ≤ 1 := by
    fin_cases i
    · simp
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.head_cons]
      exact (natDegree_sub_le _ _).trans (max_le (natDegree_C_mul_le _ _ |>.trans (by simp))
        (by simp))
    · simp
  calc s i * (![X, C m * X - C (m ^ 2), 1] i : Polynomial ℤ).natDegree ≤ s i * 1 :=
        Nat.mul_le_mul_left _ this
    _ = s i := mul_one _

/-- Factorization with prescribed distinct integer roots. -/
theorem factor_roots (f : Polynomial ℤ) (rs : List ℤ) (hnd : rs.Nodup)
    (hr : ∀ r ∈ rs, f.eval r = 0) (k : ℕ) (hdeg : f.natDegree ≤ rs.length + k) :
    ∃ g : Polynomial ℤ, g.natDegree ≤ k ∧ f = (rs.map (fun r => X - C r)).prod * g := by
  by_cases hf : f = 0
  · exact ⟨0, by simp, by simp [hf]⟩
  have hsub : (rs : Multiset ℤ) ≤ f.roots := by
    rw [Multiset.le_iff_subset (Multiset.coe_nodup.mpr hnd)]
    intro r hrm
    exact (Polynomial.mem_roots hf).mpr (hr r hrm)
  have hdvd1 : ((rs : Multiset ℤ).map (fun r => X - C r)).prod ∣ f :=
    (Multiset.prod_dvd_prod_of_le (Multiset.map_le_map hsub)).trans
      (Polynomial.prod_multiset_X_sub_C_dvd f)
  obtain ⟨g, hg⟩ := hdvd1
  have hmp : ((rs : Multiset ℤ).map (fun r => X - C r)).prod = (rs.map (fun r => X - C r)).prod := by
    simp
  refine ⟨g, ?_, by rw [← hmp]; exact hg⟩
  have hmon : ((rs : Multiset ℤ).map (fun r => X - C r)).prod.Monic :=
    monic_multiset_prod_of_monic _ _ (fun r _ => monic_X_sub_C r)
  have hdp : ((rs : Multiset ℤ).map (fun r => X - C r)).prod.natDegree = rs.length := by
    rw [natDegree_multiset_prod_X_sub_C_eq_card]; simp
  have hg0 : g ≠ 0 := by rintro rfl; simp at hg; exact hf hg
  have := congrArg natDegree hg
  rw [natDegree_mul hmon.ne_zero hg0, hdp] at this
  omega

end

end SurfaceCore
