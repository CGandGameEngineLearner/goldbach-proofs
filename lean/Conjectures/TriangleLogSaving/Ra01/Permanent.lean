import Conjectures.TriangleLogSaving.Ra01.Signed
import Conjectures.TriangleLogSaving.Ra01.RowBound
import Conjectures.Erdos.P725.Gurvits.ProductPolynomial

/-!
Use the product polynomial of the transpose. We retain the
individual degree of each variable in the derivative induction
of LatinAsymptotics.Good.coeff_ones_ge (Erdos.P725.Gurvits.Stable).
-/

namespace RAOne.LB
noncomputable section
open Finset Real LatinAsymptotics MvPolynomial
variable {m : ℕ}

theorem degrees : ∀ {n : ℕ} {p : MvPolynomial (Fin n) ℝ} {c : ℝ},
    Good p c → 0 < c → ∀ d : Fin n → ℕ, (∀ j, degreeOf j p ≤ d j) →
    c * ∏ i, gurvitsG (min (n - i.val) (d i)) ≤ p.coeff (ones n) := by
  intro n
  induction n with
  | zero =>
    intro p c hp hc d hd
    simpa using hp.coeff_ones_ge 0 hc (fun j => j.elim0)
  | succ n ih =>
    intro p c hp hc d hd
    have hk : degreeOf 0 p ≤ min (n + 1) (d 0) :=
      le_min (degreeOf_le_of_isHomogeneous hp.hom 0) (hd 0)
    have h := ih (hp.deriv0 hc hk) (mul_pos hc (gurvitsG_pos _))
      (fun j => d j.succ) (fun j => (degreeOf_deriv0_le p j).trans (hd _))
    rw [coeff_deriv0, cons_ones] at h
    rw [Fin.prod_univ_succ, ← mul_assoc]
    simpa only [Fin.val_zero, Nat.sub_zero, Fin.val_succ, Nat.succ_sub_succ_eq_sub] using h

lemma stable (A : Matrix (Fin m) (Fin m) ℝ)
    (hn : ∀ i j, 0 ≤ A i j) (he : ∀ i, ∃ j, 0 < A i j) :
    HStable (prodPoly A) := by
  intro z hz
  rw [aeval_prodPoly, prod_ne_zero_iff]
  intro i _ h
  obtain ⟨j,hj⟩ := he i
  have hi : (∑ j, (A i j : ℂ) * z j).re = ∑ j, A i j * (z j).re := by
    simp [Complex.re_sum]
  have hp : 0 < ∑ j, A i j * (z j).re :=
    sum_pos' (fun j _ => mul_nonneg (hn i j) (hz j).le)
      ⟨j, mem_univ _, mul_pos hj (hz j)⟩
  rw [h, Complex.zero_re] at hi
  exact hp.ne hi

def price {ι : Type} [Fintype ι] (Q W : ι → ι → ℝ) := ∑ i, ∑ j, (W i j - Q i j)^2 / Q i j

def surplus (a T : Fin m → ℝ) (Q W : Fin m → Fin m → ℝ) :=
  (∑ j, log (T j)) - (∑ i, log (a i)) - price Q W

variable (A : Fin m → Fin m → Bool)
  {a T : Fin m → ℝ} {Q W : Fin m → Fin m → ℝ}

lemma eq_scaled (ha : ∀ i, 0 < a i) (ht : ∀ j, 0 < T j)
    (he : ∀ i j, Q i j = a i * weights A i j / T j) (x : Fin m → ℝ) (j : Fin m) :
    (∑ i, (weights A).transpose j i * x i) =
      T j * push Q (fun i => x i / a i) j := by
  unfold push
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [Matrix.transpose_apply, he]
  have := ha i
  have := ht j
  field_simp

lemma witness_good (ha : ∀ i, 0 < a i) (ht : ∀ j, 0 < T j)
    (he : ∀ i j, Q i j = a i * weights A i j / T j) (h : Witness Q W) :
    Good (prodPoly (weights A).transpose) (exp (surplus a T Q W)) := by
  have nn : ∀ j i, 0 ≤ (weights A).transpose j i := by
    intro j i; simp [weights]; split <;> norm_num
  refine ⟨prodPoly_hom _, prodPoly_nonneg nn, stable _ nn ?_, ?_⟩
  · intro j
    by_contra! h'
    have hg := h.col j
    have hh (i) : Q i j = 0 := by
      have hz : weights A i j = 0 := le_antisymm (h' i) (nn j i)
      simp [he, hz]
    simp [hh] at hg
  intro x hx
  let v := fun i => x i / a i
  have hv : ∀ i, 0 < v i := fun i => div_pos (hx i) (ha i)
  have hp := h.push_pos hv
  rw [eval_prodPoly]
  simp_rw [eq_scaled A ha ht he x]
  have hx' := prod_pos (s := univ) (fun i _ => hx i)
  have ht' := prod_pos (s := univ) (fun j _ => mul_pos (ht j) (hp j))
  rw [← log_le_log_iff (mul_pos (exp_pos _) hx') ht', log_mul (exp_pos _).ne' hx'.ne',
    log_exp, log_prod (fun i _ => (hx i).ne'),
    log_prod (fun j _ => (mul_pos (ht j) (hp j)).ne')]
  simp_rw [fun j => log_mul (ht j).ne' (hp j).ne', sum_add_distrib]
  have K := h.cost hv
  unfold v at *
  simp_rw [fun i => log_div (hx i).ne' (ha i).ne', sum_sub_distrib] at K
  unfold surplus price
  linarith only [K]

def gain (A : Fin m → Fin m → Bool) :=
  ∑ i, log (gurvitsG (min (m-i.val) (width A i)))

theorem signed_permanent (ha : ∀ i, 0 < a i) (ht : ∀ j, 0 < T j)
    (he : ∀ i j, Q i j = a i * weights A i j / T j) (h : Witness Q W) :
    exp (surplus a T Q W + gain A) ≤ ((solutions A).card : ℝ) := by
  have hd (i) : degreeOf i (prodPoly (weights A).transpose) ≤ width A i := by
    refine (degreeOf_prodPoly_le _ _).trans_eq ?_
    rw [card_filter, width]
    refine sum_congr rfl ?_
    intro j _
    cases haij : A i j <;> simp [weights, haij]
  have hu := degrees (witness_good A ha ht he h) (exp_pos _) (width A) hd
  rw [coeff_ones_prodPoly, Matrix.permanent_transpose, permanent_eq_solutions] at hu
  rw [exp_add, gain, exp_sum]
  simpa only [exp_log (gurvitsG_pos _)] using hu
end
end RAOne.LB
