import CoverAgreement124
namespace ResearchSupport.Defs.Ramanujan.C3.DegreeRoot
open Polynomial Topology Filter
noncomputable section
variable {K : Type} [NormedField K] [IsAlgClosed K]

omit [IsAlgClosed K] in
theorem far_product (s : Multiset K) (ε : ℝ) (he : 0 < ε)
    (h : ∀ y ∈ s, ε ≤ ‖1-y‖) :
    ε^s.card ≤ ‖(s.map (fun y => 1-y)).prod‖ := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons a s ih =>
    rw [Multiset.card_cons,pow_succ',Multiset.map_cons,Multiset.prod_cons,norm_mul]
    exact mul_le_mul (h a (by simp)) (ih fun y hy => h y (by simp [hy]))
      (pow_nonneg he.le _) (norm_nonneg _)

theorem near_root {d : ℕ} (hd : 0 < d) {ε : ℝ} (he : 0 < ε)
    (x : Kˣ) (hx : ‖(x : K) - 1‖ < ε^d) :
    ∃ y : Kˣ, ‖(y : K)-1‖ < ε ∧ y^d = x := by
  have hs := IsAlgClosed.splits (X^d - C (x : K))
  have hcard : (nthRoots d (x : K)).card = d :=
    hs.natDegree_eq_card_roots.symm.trans (natDegree_X_pow_sub_C _)
  by_contra! h
  have hl := far_product (nthRoots d (x : K)) ε he (by
    intro y hy
    have e := (mem_nthRoots hd).mp hy
    have hn : y ≠ 0 := by
      intro hz
      rw [hz,zero_pow hd.ne'] at e
      exact x.ne_zero e.symm
    rw [norm_sub_rev]
    exact le_of_not_gt fun hh => h (Units.mk0 y hn) hh (Units.ext e))
  rw [hcard] at hl
  have e := hs.eval_eq_prod_roots_of_monic (monic_X_pow_sub_C _ hd.ne') 1
  rw [eval_sub,eval_pow,eval_X,one_pow,eval_C] at e
  rw [norm_sub_rev,e] at hx
  exact (not_lt_of_ge hl) hx

#print axioms near_root
