import Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base

-- Adapted from our GR07 with original credits.
-- Adapted from our GB04 with original credits.
-- Adapted from our GB03 with original credits.
-- Adapted from our GQ03 with original credits.
-- Cut tests and normalization from
-- Conjectures.Goldbach.GreenTao2008PrimesArbitrarilyLongApAndRelativeSzemeredi.Base.
namespace TileC
open Finset GreenTao

private theorem tailSum {r N : ℕ} [NeZero N] (F : ZMod N → ℝ) :
    (∑ v : Fin (r+1) → ZMod N, F (∑ i, v i)) = (N:ℝ)^r * ∑ y, F y := by
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+1) => ZMod N)), Fintype.sum_prod_type,
    sum_comm]
  have eq (v : Fin r → ZMod N) :
      (∑ a : ZMod N, F (a + ∑ i, v i)) = ∑ y, F y :=
    Equiv.sum_comp (Equiv.addRight (∑ i, v i)) F
  simp only [Fin.consEquiv_apply, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, eq]
  simp [ZMod.card, nsmul_eq_mul]

theorem cutBox {r N : ℕ} [NeZero N] (hr : 2 ≤ r) (f : ZMod N → ℝ) (ε : ℝ) (hf : CutSmall r N f ε)
    (g h : ZMod N → ℝ) (hg : ∀ x, 0 ≤ g x ∧ g x ≤ 1) (hh : ∀ x, 0 ≤ h x ∧ h x ≤ 1) :
    |∑ x : ZMod N, ∑ y : ZMod N, g x * h y * f (x+y)| ≤ ε * N^2 := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le' hr
  let u : Fin (r+2) → (Fin (r+2) → ZMod N) → ℝ :=
    Fin.cons (fun v => h (∑ i : Fin (r+1), v i.succ))
      (Fin.cons (fun v => g (v 0)) (fun _ _ => 1))
  have hu : CutTest (r+2) u := by
    constructor
    · intro i v
      cases i using Fin.cases with
      | zero => simpa only [u, Fin.cons_zero] using hh (∑ i : Fin (r+1), v i.succ)
      | succ i =>
        cases i using Fin.cases with
        | zero => simpa only [u, Fin.cons_succ, Fin.cons_zero] using hg (v 0)
        | succ i => simp [u]
    · intro i v w hv
      cases i using Fin.cases with
      | zero =>
        simp only [u, Fin.cons_zero]
        exact congrArg h (sum_congr rfl fun i _ => hv _ (Fin.succ_ne_zero i))
      | succ i =>
        have hz := hv 0 (Ne.symm (Fin.succ_ne_zero i))
        cases i using Fin.cases <;> simp [u, hz]
  have corr : cutCorr (r+2) N f u =
      (∑ x : ZMod N, ∑ y : ZMod N, g x * h y * f (x+y)) / (N:ℝ)^2 := by
    unfold cutCorr
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (r+2) => ZMod N)), Fintype.sum_prod_type,
      pow_add, ← mul_div_mul_left _ ((N:ℝ)^2) (pow_ne_zero r (Nat.cast_ne_zero.mpr (NeZero.ne N)) : (N:ℝ)^r ≠ 0),
      mul_sum]
    refine congrArg (fun a : ℝ => a / ((N:ℝ)^r * N^2)) (sum_congr rfl fun x _ => ?_)
    rw [← tailSum (r := r) (fun y => g x * h y * f (x+y))]
    refine sum_congr rfl fun v _ => ?_
    rw [Fin.sum_univ_succ, Fin.prod_univ_succ, Fin.prod_univ_succ]
    simp [u, Fin.consEquiv_apply]
    ring
  have hc := hf u hu
  have hN : 0 < (N:ℝ) := Nat.cast_pos.mpr (NeZero.pos N)
  rw [corr, abs_div, abs_of_pos (by positivity : 0 < (N:ℝ)^2)] at hc
  exact (div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)).mp hc

end TileC
