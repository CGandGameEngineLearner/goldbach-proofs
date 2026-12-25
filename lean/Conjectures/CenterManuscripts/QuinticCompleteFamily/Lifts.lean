import Mathlib
import Conjectures.CenterManuscripts.QuinticCompleteFamily.Good

/-! Elements of B with prescribed jets: the CRT idempotents, the diagonal lifts of 1/2 and 1/17,
and the kernel of the jet maps (which lies in A'). -/

open Polynomial

namespace QCF
noncomputable section

variable (k : ℕ)

abbrev al (p : ℤ[X]) : BB k := algebraMap ℤ[X] (BB k) p

theorem rL_al (N : ℕ) (p : ℤ[X]) : rL k N (al k p) = mkN (Jl k) N (rho0 p) := rhoP_alg _ _ _ _ _

theorem rJ_al (N : ℕ) (p : ℤ[X]) : rJ k N (al k p) = mkN (Jq k) N (rho0 p) := rhoP_alg _ _ _ _ _

/-- jets of b vanish at both branches -/
def kerJ (b : BB k) : Prop := rL k 3 b = 0 ∧ rJ k 3 b = 0

theorem kerJ_mul (a b : BB k) (hb : kerJ k b) : kerJ k (a * b) := by
  unfold kerJ at *; rw [map_mul, map_mul, hb.1, hb.2, mul_zero, mul_zero]; exact ⟨rfl, rfl⟩

theorem kerJ_mem {m : ℕ} (Qs : List (MvPolynomial (Fin m) ℤ)) (b : BB m) (hb : kerJ m b) :
    b ∈ Ap Qs := by
  refine ⟨0, 0, 0, by rw [natDegree_zero]; exact dd_pos m, by rw [natDegree_zero]; exact dd_pos m,
    lin_zero Qs, ?_, ?_⟩
  · rw [hb.1]; simp
  · rw [hb.2]; simp

/-- diagonal constants -/
def diag (b : BB k) (c : ℚ) : Prop := rL k 3 b = mkN (Jl k) 3 (C c) ∧ rJ k 3 b = mkN (Jq k) 3 (C c)

theorem diag_mem {m : ℕ} (Qs : List (MvPolynomial (Fin m) ℤ)) (b : BB m) (c : ℚ) (hb : diag m b c) :
    b ∈ Ap Qs := by
  refine ⟨c, 0, 0, by rw [natDegree_zero]; exact dd_pos m, by rw [natDegree_zero]; exact dd_pos m,
    lin_zero Qs, ?_, ?_⟩
  · rw [hb.1]; simp
  · rw [hb.2]; simp

theorem diag_mul (a b : BB k) (c d : ℚ) (ha : diag k a c) (hb : diag k b d) : diag k (a * b) (c * d) := by
  obtain ⟨h1, h2⟩ := ha
  obtain ⟨h3, h4⟩ := hb
  refine ⟨?_, ?_⟩
  · rw [map_mul, h1, h3, ← map_mul, ← C_mul]
  · rw [map_mul, h2, h4, ← map_mul, ← C_mul]

theorem diag_pow (a : BB k) (c : ℚ) (ha : diag k a c) (n : ℕ) : diag k (a ^ n) (c ^ n) := by
  induction n with
  | zero => unfold diag; simp
  | succ n ih => rw [pow_succ, pow_succ]; exact diag_mul k _ _ _ _ ih ha

/-! the idempotents -/

def EL : ℤ[X] := (C 2 * JJ k) ^ 3 * ((C 2 * JJ k) ^ 2 - C 10 * JJ k * JL k + C 10 * JL k ^ 2)

def EQ : ℤ[X] := JL k ^ 3 * (-(C 40) * JJ k ^ 2 + C 10 * JJ k * JL k - JL k ^ 2)

theorem EL_add : EL k + EQ k = 1 := by
  simp only [EL, EQ, JJ, JL, map_ofNat]; ring

theorem rL_EQ : rL k 3 (al k (EQ k)) = 0 := by
  rw [rL_al, mkN_eq_zero, EQ]
  simp only [map_mul, map_pow, rho0_JL]
  exact dvd_mul_right _ _

theorem rJ_EL : rJ k 3 (al k (EL k)) = 0 := by
  rw [rJ_al, mkN_eq_zero, EL]
  simp only [map_mul, map_pow, rho0_JJ]
  rw [mul_pow]
  exact dvd_mul_of_dvd_left (dvd_mul_left _ _) _

theorem al_EL : al k (EL k) = 1 - al k (EQ k) := by
  rw [← map_one (algebraMap ℤ[X] (BB k)), ← EL_add k, map_add]; ring

theorem rL_EL : rL k 3 (al k (EL k)) = 1 := by rw [al_EL, map_sub, map_one, rL_EQ, sub_zero]

theorem rJ_EQ : rJ k 3 (al k (EQ k)) = 1 := by
  have := congrArg (rJ k 3) (al_EL k)
  rw [map_sub, map_one, rJ_EL] at this
  linear_combination this

theorem diag_glue (b1 b2 : BB k) (c : ℚ) (h1 : rL k 3 b1 = mkN (Jl k) 3 (C c))
    (h2 : rJ k 3 b2 = mkN (Jq k) 3 (C c)) : diag k (al k (EL k) * b1 + al k (EQ k) * b2) c := by
  unfold diag
  rw [map_add, map_mul, map_mul, map_add, map_mul, map_mul, rL_EL, rL_EQ, rJ_EL, rJ_EQ, h1, h2]
  constructor <;> ring

/-! the lift of 1/2 -/

theorem rJ_gUinv : rJ k 3 (((gU k)⁻¹ : (BB k)ˣ) : BB k) =
    mkN (Jq k) 3 (C (1 / 2) + C (9 / 4) * Jq k ^ 2) := by
  have h1 : rJ k 3 (gU k) * rJ k 3 (((gU k)⁻¹ : (BB k)ˣ) : BB k) = 1 := by
    rw [← map_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, map_one]
  rw [rJ_gU k 3 le_rfl] at h1
  have h2 : mkN (Jq k) 3 (C 2 - C 9 * Jq k ^ 2) * mkN (Jq k) 3 (C (1 / 2) + C (9 / 4) * Jq k ^ 2) = 1 := by
    rw [← map_mul, ← map_one (mkN (Jq k) 3), mkN_eq_iff]
    refine ⟨-(C (81 / 4) * Jq k), ?_⟩
    apply Polynomial.funext; intro t; simp; ring
  calc rJ k 3 (((gU k)⁻¹ : (BB k)ˣ) : BB k)
      = rJ k 3 (((gU k)⁻¹ : (BB k)ˣ) : BB k) * (mkN (Jq k) 3 (C 2 - C 9 * Jq k ^ 2) *
        mkN (Jq k) 3 (C (1 / 2) + C (9 / 4) * Jq k ^ 2)) := by rw [h2, mul_one]
    _ = (mkN (Jq k) 3 (C 2 - C 9 * Jq k ^ 2) * rJ k 3 (((gU k)⁻¹ : (BB k)ˣ) : BB k)) *
        mkN (Jq k) 3 (C (1 / 2) + C (9 / 4) * Jq k ^ 2) := by ring
    _ = _ := by rw [h1, one_mul]

def a2 : BB k := 2 * (((gU k)⁻¹ : (BB k)ˣ) : BB k) ^ 2 * al k (1 - C 9 * JJ k ^ 2)

theorem rJ_a2 : rJ k 3 (a2 k) = mkN (Jq k) 3 (C (1 / 2)) := by
  have h2' : (2 : EN (Jq k) 3) = mkN (Jq k) 3 (C 2) := by rw [map_ofNat C 2, map_ofNat]
  rw [a2, map_mul, map_mul, map_pow, rJ_gUinv, rJ_al, map_ofNat (rJ k 3) 2, h2', ← map_pow,
    ← map_mul, ← map_mul, mkN_eq_iff]
  simp only [map_sub, map_one, map_mul, map_pow, rho0_JJ, rho0_C]
  refine ⟨-(C (243 / 8) * Jq k) - C (729 / 8) * Jq k ^ 3, ?_⟩
  apply Polynomial.funext; intro t; simp; ring

def a1 : ℤ[X] := -(ZZ k) * (1 + JL k + JL k ^ 2)

theorem rL_a1 : rL k 3 (al k (a1 k)) = mkN (Jl k) 3 (C (1 / 2)) := by
  rw [rL_al, mkN_eq_iff, a1]
  simp only [map_mul, map_neg, map_add, map_one, map_pow, rho0_JL, rho0_ZZ]
  refine ⟨C (-1 / 2), ?_⟩
  apply Polynomial.funext; intro t; simp [Jl]; ring

def half : BB k := al k (EL k) * al k (a1 k) + al k (EQ k) * a2 k

theorem diag_half : diag k (half k) (1 / 2) := diag_glue k _ _ _ (rL_a1 k) (rJ_a2 k)

/-! the lift of 1/17 -/

def b1 : ℤ[X] := -(C 2) * TT ^ (3 ^ k) * (1 + JL k + JL k ^ 2)

def b2 : ℤ[X] := -(TT ^ (3 ^ k)) * (1 + JJ k + JJ k ^ 2)

theorem rho0_X : rho0 X = C (1 / 17) * X := by simp [rho0]

theorem ZZ_split : ZZ k = TT ^ (3 ^ k) * TT := by rw [ZZ, dd, pow_succ]

theorem rL_b1 : rL k 3 (al k (X * b1 k)) = mkN (Jl k) 3 (C (1 / 17)) := by
  rw [rL_al, mkN_eq_iff, b1]
  simp only [map_mul, map_neg, map_add, map_one, map_pow, rho0_JL, rho0_X, rho0_TT, rho0_C]
  refine ⟨C (-1 / 17), ?_⟩
  have hX : (X : ℚ[X]) ^ (3 ^ k) * X = X ^ dd k := by rw [dd, pow_succ]
  have e : C (1 / 17) * X * (-C ((2 : ℤ) : ℚ) * X ^ 3 ^ k * (1 + Jl k + Jl k ^ 2)) - C (1 / 17) =
      C (1 / 17) * (-(C 2 * (X ^ 3 ^ k * X)) * (1 + Jl k + Jl k ^ 2) - 1) := by
    simp; ring
  rw [e, hX]
  apply Polynomial.funext; intro t; simp [Jl]; ring

theorem rJ_b2 : rJ k 3 (al k (X * b2 k)) = mkN (Jq k) 3 (C (1 / 17)) := by
  rw [rJ_al, mkN_eq_iff, b2]
  simp only [map_mul, map_neg, map_add, map_one, map_pow, rho0_JJ, rho0_X, rho0_TT]
  refine ⟨C (-1 / 17), ?_⟩
  have hX : (X : ℚ[X]) ^ (3 ^ k) * X = X ^ dd k := by rw [dd, pow_succ]
  have e : C (1 / 17) * X * (-X ^ 3 ^ k * (1 + Jq k + Jq k ^ 2)) - C (1 / 17) =
      C (1 / 17) * (-(X ^ 3 ^ k * X) * (1 + Jq k + Jq k ^ 2) - 1) := by
    ring
  rw [e, hX]
  apply Polynomial.funext; intro t; simp [Jq]; ring

def inv17 : BB k := al k (EL k) * al k (X * b1 k) + al k (EQ k) * al k (X * b2 k)

theorem diag_inv17 : diag k (inv17 k) (1 / 17) := diag_glue k _ _ _ (rL_b1 k) (rJ_b2 k)

end
end QCF
