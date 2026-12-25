import Conjectures.CenterManuscripts.SexticCompleteFamily.DprmCore.BrHyp
import Mathlib.NumberTheory.SumFourSquares
import Mathlib.Algebra.MvPolynomial.Monad

/- Adapted from CGandGameEngineLearner/goldbach-proofs at 6ac06bbbd (Apache-2.0). -/
/-!
Bridge B4: T1 implies T2 (integer unknowns), replacing every natural witness by
a sum of four integer squares.
-/

namespace DprmCore

open MvPolynomial

/-- Substitution used for T2: inputs stay, the natural witness `j` becomes the
sum of the squares of four integer witnesses. -/
noncomputable def fourSqSubst (k m : ℕ) :
    Fin k ⊕ Fin m → MvPolynomial (Fin k ⊕ Fin (m * 4)) ℤ :=
  Sum.elim (fun i => X (Sum.inl i))
    (fun j => ∑ r : Fin 4, X (Sum.inr (finProdFinEquiv (j, r))) ^ 2)

theorem eval_bind₁_eq {σ τ : Type*} (x : τ → ℤ) (φ : σ → MvPolynomial τ ℤ)
    (Q : MvPolynomial σ ℤ) : eval x (bind₁ φ Q) = eval (fun s => eval x (φ s)) Q :=
  eval₂Hom_bind₁ (RingHom.id ℤ) x φ Q

/-- T2 from T1. -/
theorem dprmInt_of_nat (h : DPRMNat) : DPRMInt := by
  intro k V hV
  obtain ⟨m, Q, hQ⟩ := h k V hV
  refine ⟨m * 4, bind₁ (fourSqSubst k m) Q, fun v => ?_⟩
  rw [hQ v]
  constructor
  · rintro ⟨t, ht⟩
    have hs := fun j => Nat.sum_four_squares (t j)
    choose a b c d habcd using hs
    let w : Fin m → Fin 4 → ℕ := fun j => ![a j, b j, c j, d j]
    refine ⟨fun l => (w (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 : ℤ), ?_⟩
    rw [eval_bind₁_eq]
    have hfun : (fun s => eval (Sum.elim (fun i => (v i : ℤ))
        (fun l => (w (finProdFinEquiv.symm l).1 (finProdFinEquiv.symm l).2 : ℤ)))
        (fourSqSubst k m s)) = asg v t := by
      funext s
      rcases s with i | j
      · simp [fourSqSubst, asg]
      · simp only [fourSqSubst, Sum.elim_inr, map_sum, map_pow, eval_X,
          Equiv.symm_apply_apply, asg]
        rw [Fin.sum_univ_four]
        simp only [w, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three]
        rw [← habcd j]
        push_cast
        simp [Matrix.vecHead, Matrix.vecTail]
    rw [hfun]
    exact ht
  · rintro ⟨t, ht⟩
    refine ⟨fun j => (∑ r : Fin 4, t (finProdFinEquiv (j, r)) ^ 2).toNat, ?_⟩
    rw [eval_bind₁_eq] at ht
    have hfun : (fun s => eval (Sum.elim (fun i => (v i : ℤ)) t) (fourSqSubst k m s)) =
        asg v (fun j => (∑ r : Fin 4, t (finProdFinEquiv (j, r)) ^ 2).toNat) := by
      funext s
      rcases s with i | j
      · simp [fourSqSubst, asg]
      · simp only [fourSqSubst, Sum.elim_inr, map_sum, map_pow, eval_X, asg]
        rw [Int.toNat_of_nonneg (Finset.sum_nonneg fun r _ => sq_nonneg _)]
    rw [← hfun]
    exact ht

end DprmCore
