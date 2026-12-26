import Conjectures.TriangleLogSaving.Ra01.Feasible

/-! A lower bound with an additive score. It remains valid when
a degree or column condition fails, thanks to the term counting
such failures. All input statistics are functions of the matrix. -/

namespace RAOne.LB
noncomputable section
open Finset Real
variable {m : ℕ} {P : Plan}

theorem Plan.Valid.pointwise (h : P.Valid)
    (hm : P.m = m)
    (A : Fin m → Fin m → Bool)
    (B Q H : Fin m → Fin m → ℝ) (T a f : Fin m → ℝ)
    (hB : ∀ i j, B i j = a i * weights A i j)
    (ha : ∀ i, 0 < a i ∧ a i ≤ 1)
    (hmass : ∀ j, ∑ i, B i j = T j)
    (hQ : ∀ i j, Q i j = B i j / T j)
    (hs : Blocks B H) {v w J l x e : ℝ}
    (hv : test (cov B T) T 1 P.a (size H-1) = v)
    (hw : test (cov B T) T 2 P.b (size H-1) = w)
    (hl : lost (clip P.B T) = l)
    (hj : budget P.z P.a B Q f = J)
    (he : 0 ≤ e)
    (hb : e < 1 → (∀ j, 0 < T j) ∧ ∀ i, P.d ≤ rowsum B i)
    (hx : e < 1 → log m.factorial - gain A - (∑ j, log (T j)) + (∑ i, log (a i)) ≤ P.μ + x) :
    m.factorial * (exp (-(P.μ+2)) * P.score x J v w l e) ≤ ((solutions A).card : ℝ) := by
  have hm' : 0 < (m:ℝ) := (h.hz.trans h.hm).trans_eq hm
  have : NeZero m := ⟨(show 0 < m by exact_mod_cast hm').ne'⟩
  by_cases hp : 0 < P.score x J v w l e
  swap
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity)
      (mul_nonpos_of_nonneg_of_nonpos (exp_pos _).le (le_of_not_gt hp))) (by positivity)
  have h0 : 0 ≤ v := (test_nonneg hmass hs 1 P.a).trans_eq hv
  have h1 : 0 ≤ w := (test_nonneg hmass hs 2 P.b).trans_eq hw
  have h2 : 0 ≤ J := by
    rw [← hj]; exact sum_nonneg fun i _ => penalty_nonneg h.hz _ _ _
  have he' := (h.positive h0 h1 he h2 hp).1
  obtain ⟨ht,hd⟩ := hb he'
  have sc : Balanced B Q T := by
    refine ⟨ht,hmass,hQ,?_⟩
    intro i j
    rw [hB]
    cases hA : A i j <;> simp [weights,hA,(ha i).1.le,(ha i).2]
  have hm'' : P.m = Fintype.card (Fin m) := by simpa using hm
  obtain ⟨W,hW,hpay⟩ := h.feasible hm'' sc hs f hd hv hw hl hj he hp
  have eq (i j) : Q i j = a i * weights A i j / T j := by rw [hQ, hB]
  refine (mul_le_mul_of_nonneg_left hpay (by positivity)).trans (le_trans ?_
    (signed_permanent A (a := a) (fun i => (ha i).1) ht eq hW))
  have hf : 0 < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  rw [← exp_log hf, ← exp_add]
  unfold surplus
  exact exp_monotone (by linarith only [hx he'])

end
end RAOne.LB
