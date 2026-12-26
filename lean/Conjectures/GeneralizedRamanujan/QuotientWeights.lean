import Mathlib

theorem Conjectures.GeneralizedRamanujan.QuotientWeights : (by
  classical
  exact ∀ (V : Type) [AddCommGroup V] [Module ℂ V] (T : Module.End ℂ V) (U : Submodule ℂ V) (s : Finset ℂ) (v : ℂ → V), (∀ x ∈ U, T x ∈ U) → (∀ z ∈ s, ∃ k : ℕ, ((T-z • 1)^k) (v z)=0) → (∑ z ∈ s, v z) ∈ U → ∀ z ∈ s, v z ∈ U) := by
  classical
  intro V _ _ T U s v hU hv hsum z hz
  let S : Module.End ℂ (V ⧸ U) := U.mapQ U T (fun x hx => hU x hx)
  have hmap : ∀ (w : ℂ) (k : ℕ) (x : V),
      ((S - w • 1) ^ k) (U.mkQ x) = U.mkQ (((T - w • 1) ^ k) x) := by
    intro w k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, ih]
      simp [S, map_sub, map_smul]
  have hmem : ∀ w ∈ s, U.mkQ (v w) ∈ S.maxGenEigenspace w := by
    intro w hw
    obtain ⟨k, hk⟩ := hv w hw
    rw [Module.End.mem_maxGenEigenspace]
    exact ⟨k, by rw [hmap, hk, map_zero]⟩
  have hsum0 : ∑ w ∈ s, U.mkQ (v w) = 0 := by
    rw [← map_sum, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact hsum
  have hrest : U.mkQ (v z) ∈ ⨆ (w : ℂ) (_ : w ≠ z), S.maxGenEigenspace w := by
    have heq : U.mkQ (v z) = -(∑ w ∈ s.erase z, U.mkQ (v w)) := by
      have hadd := Finset.add_sum_erase s (fun w => U.mkQ (v w)) hz
      exact eq_neg_of_add_eq_zero_left (hadd.trans hsum0)
    rw [heq]
    apply Submodule.neg_mem
    refine Submodule.sum_mem _ fun w hw => ?_
    have hne : w ≠ z := (Finset.mem_erase.mp hw).1
    have hws : w ∈ s := (Finset.mem_erase.mp hw).2
    exact Submodule.mem_iSup_of_mem w (Submodule.mem_iSup_of_mem hne (hmem w hws))
  have hdisj : Disjoint (S.maxGenEigenspace z) (⨆ (w : ℂ) (_ : w ≠ z), S.maxGenEigenspace w) :=
    (iSupIndep_def.mp S.independent_maxGenEigenspace) z
  have hzero : U.mkQ (v z) = 0 :=
    Submodule.disjoint_def.mp hdisj (U.mkQ (v z)) (hmem z hz) hrest
  simpa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] using hzero
