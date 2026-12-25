import Mathlib
import Conjectures.CenterManuscripts.CuspSystemEncoding.Jets
import Conjectures.CenterManuscripts.CuspSystemEncoding.JetAlg

/-! The jet maps phi3, phi2 on B and the first-order jet of the units UU. -/

open Polynomial

namespace CSE
noncomputable section

def phi3 (m : ℕ) : BB m →+* Q3 m := IsLocalization.Away.lift (FF m) (b3_FF_unit m)
def phi2 (m : ℕ) : BB m →+* Q2 m := (pr m).comp (phi3 m)

theorem phi3_alg (m : ℕ) (h : ℤ[X]) : phi3 m (algebraMap ℤ[X] (BB m) h) = b3 m h :=
  IsLocalization.Away.lift_eq _ _ h

theorem pr_alg (m : ℕ) (c : ℚ) : pr m (algebraMap ℚ (Q3 m) c) = algebraMap ℚ (Q2 m) c := by
  exact congrArg (fun f => f c)
    (RingHom.ext_rat ((pr m).comp (algebraMap ℚ (Q3 m))) (algebraMap ℚ (Q2 m)))

theorem pr_jj (m : ℕ) : pr m (jj3 m) = jj2 m := pr_mk m _

/-- the polynomial L = k + 4 sum n_i T^(3^i) over Z -/
def LL (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) : ℤ[X] :=
  C k + ∑ i : Fin (m + 1), monomial (3 ^ i.val) (4 * n i)

def LQ (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) : ℚ[X] := (LL m k n).map (Int.castRingHom ℚ)

theorem phi2_gU (m : ℕ) : phi2 m (gU m : BB m) =
    algebraMap ℚ (Q2 m) 2 * (1 + jj2 m * algebraMap ℚ (Q2 m) (1 / 2)) := by
  simp only [phi2, RingHom.comp_apply, gU_coe, phi3_alg, b3_gg, map_add, pr_jj, map_ofNat]
  have h : (2 : Q2 m) * algebraMap ℚ (Q2 m) (1 / 2) = 1 := by
    rw [← map_ofNat (algebraMap ℚ (Q2 m)) 2, ← map_mul]; norm_num
  linear_combination (-(jj2 m)) * h

theorem phi2_fU (m : ℕ) (i : Fin (m + 1)) : phi2 m (fU m i : BB m) =
    algebraMap ℚ (Q2 m) (eps i) * (1 + jj2 m * (2 * mk2 m X ^ (3 ^ i.val))) := by
  simp only [phi2, RingHom.comp_apply, fU_coe, phi3_alg, b3_ff, map_add, map_mul, pr_jj,
    map_one, map_ofNat, map_pow, pr_alg]
  rw [show pr m (mk3 m X) = mk2 m X from pr_mk m X]
  ring

theorem eps_prod (m : ℕ) (n : Fin (m + 1) → ℤ) :
    ∏ i : Fin (m + 1), ((eps i.val : ℚ) ^ (n i)) = ((3 : ℚ) ^ 12) ^ (n 0) := by
  rw [Fin.prod_univ_succ]
  simp [eps]
  norm_num

theorem phi2_UU (m : ℕ) (k : ℤ) (n : Fin (m + 1) → ℤ) : phi2 m (UU m k n : BB m) =
    algebraMap ℚ (Q2 m) ((2 : ℚ) ^ k * ((3 : ℚ) ^ 12) ^ (n 0)) *
      (1 + jj2 m * mk2 m (C (1 / 2) * LQ m k n)) := by
  have hj := jj2_sq m
  set f := Units.map (phi2 m : BB m →* Q2 m)
  have hv : ∀ w : (BB m)ˣ, phi2 m (w : BB m) = ((f w : (Q2 m)ˣ) : Q2 m) := fun w => rfl
  have hg := zpow_jet (jj2 m) hj 2 (by norm_num) _ (f (gU m)) (by rw [← hv, phi2_gU]) k
  have hf : ∀ i : Fin (m + 1), ((f (fU m i) ^ (n i) : (Q2 m)ˣ) : Q2 m) =
      algebraMap ℚ (Q2 m) ((eps i : ℚ) ^ (n i)) *
        (1 + jj2 m * ((n i : Q2 m) * (2 * mk2 m X ^ (3 ^ i.val)))) := by
    intro i
    have he : (eps i : ℚ) ≠ 0 := by
      have := eps_odd i; intro h; norm_cast at h; rw [h] at this
      exact (by decide : ¬ Odd (0 : ℤ)) this
    rw [zpow_jet (jj2 m) hj _ he _ (f (fU m i)) (by rw [← hv, phi2_fU]) (n i)]
    ring
  rw [hv, UU, map_mul, map_zpow, map_prod, Units.val_mul, Units.coe_prod, hg]
  simp only [map_zpow, hf]
  rw [prod_jet _ (jj2 m) hj, eps_prod, map_mul]
  have hL : mk2 m (C (1 / 2) * LQ m k n) = (k : Q2 m) * algebraMap ℚ (Q2 m) (1 / 2) +
      ∑ i : Fin (m + 1), (n i : Q2 m) * (2 * mk2 m X ^ (3 ^ i.val)) := by
    have hhalf : (2 : Q2 m) * algebraMap ℚ (Q2 m) (1 / 2) = 1 := by
      rw [← map_ofNat (algebraMap ℚ (Q2 m)) 2, ← map_mul]; norm_num
    have hC : ∀ a : ℚ, mk2 m (C a) = algebraMap ℚ (Q2 m) a := fun a => rfl
    simp only [LQ, LL, Polynomial.map_add, Polynomial.map_sum, map_C, map_monomial,
      ← C_mul_X_pow_eq_monomial, map_add, map_sum, map_mul, map_pow, hC, mul_add, Finset.mul_sum]
    congr 1
    · simp; ring
    · apply Finset.sum_congr rfl
      intro i _
      simp only [Polynomial.map_mul, Polynomial.map_pow, map_X, Polynomial.map_intCast,
        Polynomial.map_ofNat, map_mul, map_pow, map_intCast, map_ofNat, map_C, hC, eq_intCast]
      linear_combination (2 * (n i : Q2 m) * mk2 m X ^ (3 ^ i.val)) * hhalf
  rw [hL]
  linear_combination (algebraMap ℚ (Q2 m) (2 ^ k) * algebraMap ℚ (Q2 m) ((3 ^ 12) ^ n 0) *
    (k : Q2 m) * algebraMap ℚ (Q2 m) (1 / 2) *
    ∑ i : Fin (m + 1), (n i : Q2 m) * (2 * mk2 m X ^ (3 ^ i.val))) * hj

end
end CSE
