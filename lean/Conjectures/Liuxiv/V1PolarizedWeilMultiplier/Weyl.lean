import Mathlib

namespace WeilPM
open Finset
variable {k : Type} [Field k] [Fintype k] [DecidableEq k] {n : ℕ}
abbrev Sp (k : Type) (n : ℕ) := Fin n → k
abbrev Ph (k : Type) (n : ℕ) := Sp k n × Sp k n
def dot (x y : Sp k n) := ∑ i, x i * y i
def op (n : ℕ) (ψ : k → ℂˣ) (u : Ph k n) : Matrix (Sp k n) (Sp k n) ℂ :=
  Matrix.of fun x y => if y = x + u.1 then (ψ (dot x u.2) : ℂ) else 0

variable (ψ : k → ℂˣ) (ha : ∀ a b, ψ (a+b) = ψ a * ψ b) (hn : ∃ a, ψ a ≠ 1)

include ha in
lemma zeroChar : ψ 0 = 1 := by
  have h := ha 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

include ha in
lemma zeroOp (n : ℕ) : op n ψ 0 = 1 := by
  ext x y
  simp [op, dot, zeroChar ψ ha, Matrix.one_apply, eq_comm]

include ha in
lemma product (u v : Ph k n) :
    op n ψ u * op n ψ v = (ψ (dot u.1 v.2) : ℂ) • op n ψ (u+v) := by
  ext x y
  rw [Matrix.mul_apply, Fintype.sum_eq_single (x+u.1)]
  · simp only [op, Matrix.of_apply, ite_true, Matrix.smul_apply, smul_eq_mul,
      Prod.fst_add, Prod.snd_add, add_assoc x u.1 v.1]
    by_cases hy : y = x + (u.1+v.1)
    · simp only [ite_eq_left hy, dot, Pi.add_apply, add_mul, mul_add, sum_add_distrib, ha,
        Units.val_mul]
      ring
    · rw [ite_eq_right hy, ite_eq_right hy, mul_zero, mul_zero]
  · intro z hz
    simp [op, hz]

include ha hn in
lemma orth (x : Sp k n) (hx : x ≠ 0) : ∑ y, (ψ (dot y x) : ℂ) = 0 := by
  obtain ⟨a,hu⟩ := hn
  obtain ⟨i,hi⟩ : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact hx (funext h)
  let t : Sp k n := fun j => if j = i then a / x i else 0
  have ht : dot t x = a := by
    unfold dot
    rw [Fintype.sum_eq_single i (fun j hj => by simp [t, hj])]
    simp [t, hi]
  have hs := Equiv.sum_comp (Equiv.addRight t) (fun y => (ψ (dot y x) : ℂ))
  change (∑ y, (ψ (dot (y+t) x) : ℂ)) = ∑ y, (ψ (dot y x) : ℂ) at hs
  have he (y : Sp k n) : dot (y+t) x = dot y x + a := by
    rw [← ht]
    simp only [dot, Pi.add_apply, add_mul, sum_add_distrib]
  simp only [he, ha, Units.val_mul, ← sum_mul] at hs
  by_contra h
  exact hu (Units.ext (mul_left_cancel₀ h (hs.trans (mul_one _).symm)))

include ha hn in
lemma trZero (u : Ph k n) (hu : u ≠ 0) : (op n ψ u).trace = 0 := by
  rw [Matrix.trace]
  by_cases h : u.1 = 0
  · have hd : u.2 ≠ 0 := fun e => hu (Prod.ext h e)
    simpa [op, h] using orth ψ ha hn u.2 hd
  · apply sum_eq_zero
    intro x _
    have hx : x ≠ x + u.1 := fun e => h (add_left_cancel (e.symm.trans (add_zero x).symm))
    simp only [Matrix.diag_apply, op, Matrix.of_apply, ite_eq_right hx]

include ha hn in
theorem basis (n : ℕ) :
    ∃ b : Module.Basis (Ph k n) ℂ (Matrix (Sp k n) (Sp k n) ℂ),
      ∀ u, b u = op n ψ u := by
  have li : LinearIndependent ℂ (op n ψ) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h := congrArg (fun A => Matrix.trace (A * op n ψ (-i))) hg
    rw [sum_mul, Matrix.trace_sum, zero_mul, Matrix.trace_zero,
      Fintype.sum_eq_single i] at h
    · rw [Matrix.smul_mul, product ψ ha, add_neg_cancel, zeroOp ψ ha, Matrix.trace_smul,
        Matrix.trace_smul, Matrix.trace_one, smul_eq_mul, smul_eq_mul] at h
      exact (mul_eq_zero.mp h).resolve_right (mul_ne_zero (Units.ne_zero _)
        (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'))
    · intro u hu
      have he : u + -i ≠ 0 := by rw [← sub_eq_add_neg]; exact sub_ne_zero.mpr hu
      rw [Matrix.smul_mul, product ψ ha, Matrix.trace_smul, Matrix.trace_smul,
        trZero ψ ha hn _ he, smul_zero, smul_zero]
  have hcard : Fintype.card (Ph k n) =
      Module.finrank ℂ (Matrix (Sp k n) (Sp k n) ℂ) := by
    rw [Module.finrank_matrix, Module.finrank_self, mul_one]
    exact Fintype.card_prod _ _
  exact ⟨Module.Basis.mk li (ge_of_eq (li.span_eq_top_of_card_eq_finrank hcard)),
    fun i => Module.Basis.mk_apply _ _ i⟩

end WeilPM
