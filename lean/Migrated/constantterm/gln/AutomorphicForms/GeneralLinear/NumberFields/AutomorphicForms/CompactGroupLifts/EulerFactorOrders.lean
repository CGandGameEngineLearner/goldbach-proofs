-- Adapted for the Goldbach Delta source subset from constantterm/gln 9924a353b78b2920c20fdf585ae0e302d6206451.
import AutomorphicForms.GeneralLinear.NumberFields.AutomorphicForms.CompactGroupLifts.StepStatements

open Filter Complex Polynomial
open scoped Classical ComplexConjugate Topology

noncomputable section
namespace GeneralLinearForms.Local
open GeneralLinearForms.SatakeSystemBackground Maass.Further.Relation
variable {p ℓ : ℕ} {f g : ℂ → ℂ} {s : ℂ} {m n : ℤ}

theorem ord_uniq (h : HasOrder f s m) (h' : HasOrder f s n) : m = n := by
  exact_mod_cast h.eq.symm.trans h'.eq

theorem ord_const {c : ℂ} (hc : c ≠ 0) : HasOrder (fun _ => c) s 0 := .zero analyticAt_const hc

theorem cpow_ne (hp : p.Prime) (s : ℂ) : (p : ℂ) ^ s ≠ 0 := by
  rw [cpow_eq_exp hp]; exact exp_ne_zero _

theorem cpow_point' (hp : p.Prime) (m : ℤ) : (p : ℂ) ^ point p s m = p ^ s := by
  simpa [cpow_neg] using cpow_point (s := s) hp m

theorem ord_eul (hp : p.Prime) (A : Multiset ℂ) (s : ℂ) : HasOrder (fun z => eulerFactorPolynomial A ((p : ℂ) ^ (-z))) s (A.count ((p : ℂ) ^ s)) := by
  induction A using Multiset.induction_on with
  | empty => simpa [eulerFactorPolynomial] using ord_const one_ne_zero
  | cons a A ih =>
    have e : a * (p : ℂ) ^ (-s) = 1 ↔ (p : ℂ) ^ s = a := by rw [cpow_neg, mul_inv_eq_one₀ (cpow_ne hp s), eq_comm]
    convert (hasOrder_linear hp a s).mul ih using 1
    · simp [eulerFactorPolynomial]
    · simp [Multiset.count_cons, e, add_comm]

theorem ord_eul_point (hp : p.Prime) (hl : ℓ.Prime) (A : Multiset ℂ) (s : ℂ) : ∀ᶠ m : ℤ in cofinite,
    HasOrder (fun z => eulerFactorPolynomial A ((ℓ : ℂ) ^ (-z))) (point p s m) (if ℓ = p then A.count ((p : ℂ) ^ s) else 0) := by
  split_ifs with h
  · exact .of_forall fun m => h ▸ cpow_point' hl m ▸ ord_eul hl A _
  · have e : ∀ x, (A.map fun a => 1 - C a * X).prod.eval x = eulerFactorPolynomial A x := fun x => by simp [eulerFactorPolynomial, eval_multiset_prod]
    simp only [← e]
    exact hasOrder_other hp hl h (fun z => by simpa [z, eulerFactorPolynomial] using e 0) s

end GeneralLinearForms.Local
