import Conjectures.Goldbach.Ogp06SquareMobius.RP.M01
import Conjectures.Goldbach.Ogp06SquareMobius.RP.M06

-- SPDX-License-Identifier: Apache-2.0
-- Adapted from the Goldbach-Proofs contributors, Conjectures.Goldbach.Ogp06SquareLiouville.RP.M07.
-- Upstream CGandGameEngineLearner/goldbach-proofs at 5b5d540fdaa4244bf90d73743b45a325aa4e216f.
-- See LICENSE in the repository root and https://www.apache.org/licenses/LICENSE-2.0.
-- Changes: local module paths and a separate namespace for the Mobius proof.
namespace OgpMobiusProof

-- Adapted from AxiomMath/RamanujanPetersson 370925d38490a88e5e8c302ea3a9086279eb8f2b.
-- Apache-2.0, https://www.apache.org/licenses/LICENSE-2.0.
-- Selected sources combined and proofs adapted to the verified Goldbach modules.

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWPoly
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
def matTN_trw (N : ℕ) : Mat2 := !![1, (N : ℤ); 0, 1]
def matLN_trw (N : ℕ) : Mat2 := !![1, 0; (N : ℤ), 1]
theorem polyActW_matTN_X_pow_trw (N w j : ℕ) (hj : j ≤ w) :
    polyActW w (matTN_trw N) (X ^ j) = (X + C (N : ℂ)) ^ j := by
  simp only [polyActW, matTN_trw, LinearMap.coe_mk, AddHom.coe_mk, coeff_X_pow]
  simp [Matrix.of_apply]
  intro h; exact absurd h (by omega)
theorem remainder_mem_degreeLT_trw (N j : ℕ) :
    (X + C (N : ℂ)) ^ (j + 1) - X ^ (j + 1) - C (((j + 1 : ℕ) : ℂ) * N) * X ^ j ∈ degreeLT ℂ j := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro m hm
  simp only [coeff_sub, coeff_X_add_C_pow, coeff_C_mul, coeff_X_pow]
  rcases Nat.lt_or_ge j m with h | h
  · rcases Nat.lt_or_ge (j + 1) m with h2 | h2
    · have a : m ≠ j + 1 := by omega
      have b : m ≠ j := by omega
      simp [Nat.choose_eq_zero_of_lt h2, a, b]
    · have : m = j + 1 := by omega
      subst this; simp
  · have : m = j := by omega
    subst this
    simp [Nat.choose_succ_self_right]
    ring
theorem X_pow_mem_map_T_trw (N w : ℕ) (hN : N ≠ 0) :
    ∀ j, j < w → (X : ℂ[X]) ^ j ∈
      (degreeLT ℂ (w + 1)).map (LinearMap.id - polyActW w (matTN_trw N)) := by
  intro j
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    intro hj
    set D := LinearMap.id - polyActW w (matTN_trw N) with hD
    have hQ : (X : ℂ[X]) ^ (j + 1) ∈ degreeLT ℂ (w + 1) := by
      rw [mem_degreeLT, degree_X_pow]; exact_mod_cast (by omega : j + 1 < w + 1)
    have hDQ : D (X ^ (j + 1)) ∈ (degreeLT ℂ (w + 1)).map D := Submodule.mem_map_of_mem hQ
    have hr := remainder_mem_degreeLT_trw N j
    have hle : degreeLT ℂ j ≤ (degreeLT ℂ (w + 1)).map D := by
      rw [degreeLT_eq_span_X_pow, Submodule.span_le]
      intro y hy
      simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
      obtain ⟨i, hi, rfl⟩ := hy
      exact ih i hi (by omega)
    have hr' := hle hr
    have hDQ_eq : D (X ^ (j + 1)) = X ^ (j + 1) - (X + C (N : ℂ)) ^ (j + 1) := by
      rw [hD, LinearMap.sub_apply, polyActW_matTN_X_pow_trw N w (j + 1) (by omega)]; rfl
    have hc : (((j + 1 : ℕ) : ℂ) * N) ≠ 0 := by
      have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
      exact mul_ne_zero (Nat.cast_ne_zero.2 (by omega)) this
    have key : (X : ℂ[X]) ^ j = (-(((j + 1 : ℕ) : ℂ) * N)⁻¹) •
        (D (X ^ (j + 1)) + ((X + C (N : ℂ)) ^ (j + 1) - X ^ (j + 1) -
          C (((j + 1 : ℕ) : ℂ) * N) * X ^ j)) := by
      rw [hDQ_eq, smul_eq_C_mul]
      have e : X ^ (j + 1) - (X + C (N : ℂ)) ^ (j + 1) + ((X + C (N : ℂ)) ^ (j + 1) - X ^ (j + 1) -
          C (((j + 1 : ℕ) : ℂ) * N) * X ^ j) = -(C (((j + 1 : ℕ) : ℂ) * N) * X ^ j) := by ring
      rw [e, mul_neg, ← mul_assoc, ← C_mul]
      have h1 : (-(((j + 1 : ℕ) : ℂ) * N)⁻¹) * (((j + 1 : ℕ) : ℂ) * N) = -1 := by
        field_simp
      rw [h1]; simp
    rw [key]
    exact Submodule.smul_mem _ _ (add_mem hDQ hr')
theorem polyActW_matLN_one_trw (N w : ℕ) :
    polyActW w (matLN_trw N) 1 = (C (N : ℂ) * X + 1) ^ w := by
  simp only [polyActW, matLN_trw, LinearMap.coe_mk, AddHom.coe_mk]
  rw [Finset.sum_eq_single 0]
  · simp [Matrix.of_apply]
  · intro i _ hi; simp [coeff_one, hi]
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
theorem lowerRemainder_mem_trw (N w : ℕ) (hw : 0 < w) :
    (1 - (C (N : ℂ) * X + 1) ^ w) + C ((N : ℂ) ^ w) * X ^ w ∈ degreeLT ℂ w := by
  rw [mem_degreeLT, degree_lt_iff_coeff_zero]
  intro m hm
  have e : (C (N : ℂ) * X + 1) ^ w = ((1 + X) ^ w).comp (C (N : ℂ) * X) := by
    simp [add_comm]
  simp only [coeff_add, coeff_sub, coeff_C_mul, coeff_X_pow, e, comp_C_mul_X_coeff,
    coeff_one_add_X_pow, coeff_one]
  rcases Nat.lt_or_ge w m with h | h
  · have a : m ≠ 0 := by omega
    have b : m ≠ w := by omega
    simp [Nat.choose_eq_zero_of_lt h, a, b]
  · have : m = w := by omega
    subst this
    have a : m ≠ 0 := by omega
    simp [a]
theorem degreeLT_le_of_gens_trw (N w : ℕ) (hN : N ≠ 0) (hw : 0 < w) (S : Submodule ℂ ℂ[X])
    (hT : ∀ P ∈ degreeLT ℂ (w + 1), P - polyActW w (matTN_trw N) P ∈ S)
    (hL : (1 : ℂ[X]) - polyActW w (matLN_trw N) 1 ∈ S) : degreeLT ℂ (w + 1) ≤ S := by
  have hmap : ∀ k, k < w → (X : ℂ[X]) ^ k ∈ S := by
    intro k hk
    obtain ⟨P, hP, hPk⟩ := Submodule.mem_map.1 (X_pow_mem_map_T_trw N w hN k hk)
    rw [← hPk]
    simpa using hT P hP
  have hlow : degreeLT ℂ w ≤ S := by
    rw [degreeLT_eq_span_X_pow, Submodule.span_le]
    intro y hy
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
    obtain ⟨i, hi, rfl⟩ := hy
    exact hmap i hi
  rw [degreeLT_eq_span_X_pow, Submodule.span_le]
  intro y hy
  simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at hy
  obtain ⟨i, hi, rfl⟩ := hy
  rcases Nat.lt_or_ge i w with h | h
  · exact hmap i h
  · have : i = w := by omega
    subst this
    rw [polyActW_matLN_one_trw] at hL
    have hr := hlow (lowerRemainder_mem_trw N i hw)
    have hN' : ((N : ℂ) ^ i) ≠ 0 := pow_ne_zero _ (by exact_mod_cast hN)
    have key : (X : ℂ[X]) ^ i = (((N : ℂ) ^ i)⁻¹) •
        (((1 - (C (N : ℂ) * X + 1) ^ i) + C ((N : ℂ) ^ i) * X ^ i) -
          (1 - (C (N : ℂ) * X + 1) ^ i)) := by
      rw [add_sub_cancel_left, smul_eq_C_mul, ← mul_assoc, ← C_mul, inv_mul_cancel₀ hN']
      simp
    rw [key]
    exact Submodule.smul_mem _ _ (sub_mem hr hL)
theorem polyActW_matTN_comp_trw (N w : ℕ) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    polyActW w (matTN_trw N) P = P.comp (X + C (N : ℂ)) := by
  have hd : P.natDegree < w + 1 := by
    by_cases h0 : P = 0
    · simp [h0]
    · rw [mem_degreeLT] at hP
      exact (natDegree_lt_iff_degree_lt h0).2 hP
  conv_lhs => rw [as_sum_range' P (w + 1) hd]
  conv_rhs => rw [as_sum_range' P (w + 1) hd]
  rw [map_sum, Polynomial.sum_comp]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' : i ≤ w := Nat.lt_succ_iff.1 (Finset.mem_range.1 hi)
  rw [← C_mul_X_pow_eq_monomial, ← smul_eq_C_mul, map_smul, polyActW_matTN_X_pow_trw N w i hi']
  simp [smul_eq_C_mul]
theorem const_of_comp_eq_trw (N : ℕ) (hN : N ≠ 0) (P : ℂ[X]) (h : P.comp (X + C (N : ℂ)) = P) :
    P = C (P.eval 0) := by
  have key : ∀ k : ℕ, P.eval ((k : ℂ) * N) = P.eval 0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [← ih]
      have := congrArg (fun q => q.eval ((k : ℂ) * N)) h
      simp only [eval_comp, eval_add, eval_X, eval_C] at this
      rw [← this]
      congr 1
      push_cast; ring
  apply Polynomial.eq_of_infinite_eval_eq
  apply Set.infinite_of_injective_forall_mem (f := fun k : ℕ => (k : ℂ) * N)
  · intro a b hab
    have : (N : ℂ) ≠ 0 := by exact_mod_cast hN
    have := mul_right_cancel₀ this hab
    exact_mod_cast this
  · intro k
    simpa using key k
theorem fixed_zero_trw (N w : ℕ) (hN : N ≠ 0) (hw : 0 < w) (P : ℂ[X])
    (hP : P ∈ degreeLT ℂ (w + 1)) (h1 : polyActW w (matTN_trw N) P = P)
    (h2 : polyActW w (matLN_trw N) P = P) : P = 0 := by
  rw [polyActW_matTN_comp_trw N w P hP] at h1
  have hc := const_of_comp_eq_trw N hN P h1
  set c := P.eval 0
  rw [hc] at h2
  have hC : (C c : ℂ[X]) = c • (1 : ℂ[X]) := by simp [smul_eq_C_mul]
  rw [hC, map_smul, polyActW_matLN_one_trw] at h2
  have := congrArg (fun q => q.coeff w) h2
  have e : (C (N : ℂ) * X + 1) ^ w = ((1 + X) ^ w).comp (C (N : ℂ) * X) := by
    simp [add_comm]
  simp only [AddMonoidAlgebra.coeff_smul_apply, e, comp_C_mul_X_coeff,
    coeff_one_add_X_pow, coeff_one] at this
  have hw' : w ≠ 0 := by omega
  simp [hw'] at this
  rw [hc]
  rcases this with h | h
  · simp [h]
  · exact absurd h hN
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWSpan
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson Polynomial Finset
section Basic
variable (N : ℕ) [NeZero N] (w : ℕ)
noncomputable def Asp_trw : Submodule ℂ (FunN N) := VN N w ⊓ LinearMap.ker (algActN N w (1 + hk matS))
noncomputable def Bsp_trw : Submodule ℂ (FunN N) :=
  VN N w ⊓ LinearMap.ker (algActN N w (1 + hk matU + hk (matU * matU)))
theorem WN_eq_inf_trw : WN N w = Asp_trw N w ⊓ Bsp_trw N w := by
  ext Φ
  simp only [WN, Asp_trw, Bsp_trw, Submodule.mem_inf]
  tauto
theorem WN_le_VN_trw : WN N w ≤ VN N w := fun _ h => h.1.1
theorem hk_mul_trw (A B : Mat2) : hk A * hk B = hk (A * B) :=
  (map_mul (MonoidAlgebra.of ℚ Mat2) A B).symm
theorem pmEq_neg_hk_trw (M : Mat2) : PMEq (hk (-M)) (hk M) := by
  unfold PMEq pmSpan
  rw [← neg_sub]
  exact neg_mem (Submodule.subset_span ⟨M, rfl⟩)
theorem pmEq_one_sub_U_trw : PMEq ((1 - hk matU) * (1 + hk matU + hk (matU * matU))) 0 := by
  have e : matU * (matU * matU) = -1 := by rw [← mul_assoc]; exact matU_mul_matU_mul_matU
  have : (1 - hk matU) * (1 + hk matU + hk (matU * matU)) - 0 = hk 1 - hk (-1) := by
    have h1 : (1 : HeckeAlg) = hk 1 := map_one (MonoidAlgebra.of ℚ Mat2) |>.symm
    simp only [mul_add, sub_mul, mul_one, one_mul, hk_mul_trw, e, ← h1, sub_zero]
    abel
  unfold PMEq pmSpan
  rw [this]
  exact Submodule.subset_span ⟨1, rfl⟩
theorem pmEq_one_sub_S_trw : PMEq ((1 - hk matS) * (1 + hk matS)) 0 := by
  have e : matS * matS = -1 := matS_mul_matS
  have : (1 - hk matS) * (1 + hk matS) - 0 = hk 1 - hk (-1) := by
    have h1 : (1 : HeckeAlg) = hk 1 := map_one (MonoidAlgebra.of ℚ Mat2) |>.symm
    simp only [mul_add, sub_mul, mul_one, one_mul, hk_mul_trw, e, ← h1, sub_zero]
    abel
  unfold PMEq pmSpan
  rw [this]
  exact Submodule.subset_span ⟨1, rfl⟩
theorem actN_mul_trw (M M' : Mat2) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    actN N w (M * M') Φ = actN N w M' (actN N w M Φ) := by
  rw [← algActN_hk, ← algActN_hk, ← algActN_hk, ← hk_mul_trw, algActN_mul N w _ _ Φ hΦ]
theorem actN_neg_eq_trw (hw : Even w) (M : Mat2) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    actN N w (-M) Φ = actN N w M Φ := by
  rw [← algActN_hk, ← algActN_hk]
  exact algActN_pmEq N w hw (pmEq_neg_hk_trw M) Φ hΦ
theorem actN_mem_VN_of_det_trw (hw : Even w) (M : Mat2) (hM : M.det = 1) (Φ : FunN N)
    (hΦ : Φ ∈ VN N w) : actN N w M Φ ∈ VN N w :=
  actN_mem_VN N w hw M (by rw [hM]; simp) Φ hΦ
theorem det_matS_trw : matS.det = 1 := by simp [matS, Matrix.det_fin_two]
theorem det_matU_trw : matU.det = 1 := by simp [matU, Matrix.det_fin_two]
theorem sub_actN_S_mem_trw (hw : Even w) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ - actN N w matS Φ ∈ Asp_trw N w := by
  refine ⟨sub_mem hΦ (actN_mem_VN_of_det_trw N w hw _ det_matS_trw Φ hΦ), ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_one_sub_trw N w Φ hΦ, ← algActN_mul N w _ _ Φ hΦ]
  exact algActN_of_pmEq_zero_trw N w hw pmEq_one_sub_S_trw Φ hΦ
theorem sub_actN_U_mem_trw (hw : Even w) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ - actN N w matU Φ ∈ Bsp_trw N w := by
  refine ⟨sub_mem hΦ (actN_mem_VN_of_det_trw N w hw _ det_matU_trw Φ hΦ), ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker, ← algActN_one_sub_trw N w Φ hΦ, ← algActN_mul N w _ _ Φ hΦ]
  exact algActN_of_pmEq_zero_trw N w hw pmEq_one_sub_U_trw Φ hΦ
theorem sub_actN_T_mem_trw (hw : Even w) (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ - actN N w matT Φ ∈ Asp_trw N w ⊔ Bsp_trw N w := by
  have hUS : actN N w matT Φ = actN N w matS (actN N w matU Φ) := by
    rw [← actN_mul_trw N w matU matS Φ hΦ, matU_mul_matS, actN_neg_eq_trw N w hw _ Φ hΦ]
  have hΨ : actN N w matU Φ ∈ VN N w := actN_mem_VN_of_det_trw N w hw _ det_matU_trw Φ hΦ
  have : Φ - actN N w matT Φ = (Φ - actN N w matU Φ) +
      (actN N w matU Φ - actN N w matS (actN N w matU Φ)) := by
    rw [hUS]; abel
  rw [this]
  exact add_mem (Submodule.mem_sup_right (sub_actN_U_mem_trw N w hw Φ hΦ))
    (Submodule.mem_sup_left (sub_actN_S_mem_trw N w hw _ hΨ))
theorem actN_one_trw (Φ : FunN N) (hΦ : Φ ∈ VN N w) : actN N w 1 Φ = Φ := by
  have h1 : hk (1 : Mat2) = 1 := map_one (MonoidAlgebra.of ℚ Mat2)
  rw [← algActN_hk, h1, algActN_one N w Φ hΦ]
theorem sub_actN_mem_sup_trw (hw : Even w) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∀ Φ ∈ VN N w, Φ - actN N w (g : Mat2) Φ ∈ Asp_trw N w ⊔ Bsp_trw N w := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]; trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    intro Φ hΦ
    rcases hx with rfl | rfl
    · exact Submodule.mem_sup_left (sub_actN_S_mem_trw N w hw Φ hΦ)
    · exact sub_actN_T_mem_trw N w hw Φ hΦ
  | one => intro Φ hΦ; simp [actN_one_trw N w Φ hΦ]
  | mul x y _ _ hx hy =>
    intro Φ hΦ
    have hΨ : actN N w (x : Mat2) Φ ∈ VN N w :=
      actN_mem_VN_of_det_trw N w hw _ (Matrix.SpecialLinearGroup.det_coe x) Φ hΦ
    have : Φ - actN N w ((x * y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ =
        (Φ - actN N w (x : Mat2) Φ) +
          (actN N w (x : Mat2) Φ - actN N w (y : Mat2) (actN N w (x : Mat2) Φ)) := by
      rw [Matrix.SpecialLinearGroup.coe_mul, actN_mul_trw N w _ _ Φ hΦ]; abel
    rw [this]
    exact add_mem (hx Φ hΦ) (hy _ hΨ)
  | inv x _ hx =>
    intro Φ hΦ
    have hΨ : actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ ∈ VN N w :=
      actN_mem_VN_of_det_trw N w hw _ (Matrix.SpecialLinearGroup.det_coe _) Φ hΦ
    have h1 : actN N w (x : Mat2)
        (actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ) = Φ := by
      rw [← actN_mul_trw N w _ _ Φ hΦ, ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, actN_one_trw N w Φ hΦ]
    have := hx _ hΨ
    rw [h1] at this
    have e : Φ - actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ =
        -(actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ - Φ) := by abel
    rw [e]
    exact neg_mem this
end Basic
section Basis
variable (N : ℕ) [NeZero N] (w : ℕ)
noncomputable def eL_trw (x : PVec N) : ℂ[X] →ₗ[ℂ] FunN N :=
  LinearMap.single ℂ (fun _ : PVec N => ℂ[X]) x + LinearMap.single ℂ (fun _ : PVec N => ℂ[X]) (-x)
theorem eL_apply_trw (x v : PVec N) (P : ℂ[X]) :
    eL_trw N x P v = (Pi.single x P : FunN N) v + (Pi.single (-x) P : FunN N) v := by
  simp [eL_trw]
theorem rowAct_neg_trw (x : PVec N) (M : Mat2) : rowAct N (-x) M = -rowAct N x M := by
  simp [rowAct, Matrix.neg_vecMul]
theorem actN_single_trw (M : Mat2) (x : PVec N) (P : ℂ[X]) :
    actN N w M (Pi.single x P) = Pi.single (rowAct N x M) (polyActW w M P) := by
  funext y
  simp only [actN, LinearMap.coe_mk, AddHom.coe_mk]
  by_cases h : rowAct N x M = y
  · subst h
    rw [Finset.sum_eq_single x]
    · simp
    · intro z _ hz
      simp [Pi.single_apply, hz]
    · intro hx; exact absurd (by simp) hx
  · rw [Finset.sum_eq_zero]
    · simp [Pi.single_apply, h]
    · intro z hz
      have : z ≠ x := by
        rintro rfl; simp at hz; exact h hz
      simp [Pi.single_apply, this]
theorem actN_eL_trw (M : Mat2) (x : PVec N) (P : ℂ[X]) :
    actN N w M (eL_trw N x P) = eL_trw N (rowAct N x M) (polyActW w M P) := by
  have : eL_trw N x P = Pi.single x P + Pi.single (-x) P := by funext v; simp [eL_apply_trw]
  rw [this, map_add, actN_single_trw, actN_single_trw, rowAct_neg_trw]
  funext v; simp [eL_apply_trw]
theorem eL_mem_VN_trw (x : PVec N) (hx : addOrderOf x = N) (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    eL_trw N x P ∈ VN N w := by
  intro v
  simp only [eL_apply_trw]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (Pi.single x P : FunN N) v ∈ degreeLT ℂ (w + 1) := by
      by_cases h : v = x
      · subst h; simpa using hP
      · simp [Pi.single_apply, h]
    have h2 : (Pi.single (-x) P : FunN N) v ∈ degreeLT ℂ (w + 1) := by
      by_cases h : v = -x
      · subst h; simpa using hP
      · simp [Pi.single_apply, h]
    exact add_mem h1 h2
  · intro hv
    have h1 : v ≠ x := by rintro rfl; exact hv hx
    have h2 : v ≠ -x := by rintro rfl; exact hv (by rw [addOrderOf_neg]; exact hx)
    simp [Pi.single_apply, h1, h2]
  · simp only [Pi.single_apply]
    have e1 : (-v = x) ↔ (v = -x) := by rw [neg_eq_iff_eq_neg]
    have e2 : (-v = -x) ↔ (v = x) := by rw [neg_inj]
    simp only [e1, e2]
    rw [add_comm]
theorem eL_sum_trw (Φ : FunN N) (hΦ : Φ ∈ VN N w) :
    Φ = (1 / 2 : ℂ) • ∑ x : PVec N, eL_trw N x (Φ x) := by
  funext v
  simp only [Pi.smul_apply, Finset.sum_apply, eL_apply_trw, Finset.sum_add_distrib]
  have h1 : ∑ x, (Pi.single x (Φ x) : FunN N) v = Φ v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hx; simp [Pi.single_apply, Ne.symm hx]
    · simp
  have h2 : ∑ x, (Pi.single (-x) (Φ x) : FunN N) v = Φ v := by
    rw [Finset.sum_eq_single (-v)]
    · simp [(hΦ v).2.2]
    · intro x _ hx
      have : v ≠ -x := fun h => hx (by rw [h, neg_neg])
      simp [Pi.single_apply, this]
    · simp
  rw [h1, h2, ← two_smul ℂ (Φ v), smul_smul]
  norm_num
theorem VN_le_of_eL_trw (K : Submodule ℂ (FunN N))
    (h : ∀ x : PVec N, addOrderOf x = N → ∀ P ∈ degreeLT ℂ (w + 1), eL_trw N x P ∈ K) :
    VN N w ≤ K := by
  intro Φ hΦ
  rw [eL_sum_trw N w Φ hΦ]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => ?_)
  by_cases hx : addOrderOf x = N
  · exact h x hx _ (hΦ x).1
  · rw [(hΦ x).2.1 hx, map_zero]; exact zero_mem _
theorem eL_sub_mem_sup_trw (hw : Even w) (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : PVec N)
    (hx : addOrderOf x = N) (hg : rowAct N x (g : Mat2) = x) (P : ℂ[X])
    (hP : P ∈ degreeLT ℂ (w + 1)) :
    eL_trw N x (P - polyActW w (g : Mat2) P) ∈ Asp_trw N w ⊔ Bsp_trw N w := by
  have h := sub_actN_mem_sup_trw N w hw g _ (eL_mem_VN_trw N w x hx P hP)
  rw [actN_eL_trw, hg] at h
  rwa [map_sub]
theorem rowAct_matTN_trw (x : PVec N) : rowAct N x (matTN_trw N) = x := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matTN_trw, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
theorem rowAct_matLN_trw (x : PVec N) : rowAct N x (matLN_trw N) = x := by
  ext i
  fin_cases i <;> simp [rowAct, matN, matLN_trw, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
theorem VN_le_sup_of_pos_trw (hw : Even w) (hw0 : 0 < w) : VN N w ≤ Asp_trw N w ⊔ Bsp_trw N w := by
  refine VN_le_of_eL_trw N w _ fun x hx P hP => ?_
  let gT : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matTN_trw N, by simp [matTN_trw, Matrix.det_fin_two]⟩
  let gL : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨matLN_trw N, by simp [matLN_trw, Matrix.det_fin_two]⟩
  have key := degreeLT_le_of_gens_trw N w (NeZero.ne N) hw0 ((Asp_trw N w ⊔ Bsp_trw N w).comap (eL_trw N x))
    (fun P hP => eL_sub_mem_sup_trw N w hw gT x hx (rowAct_matTN_trw N x) P hP)
    (by
      have := eL_sub_mem_sup_trw N w hw gL x hx (rowAct_matLN_trw N x) 1 (by
        rw [mem_degreeLT, degree_one]; exact_mod_cast Nat.succ_pos w)
      exact this)
  exact key hP
end Basis
end RamanujanPeterssonGeneral
end
end

-- RamanujanPetersson.Nebentypus.ParityTraceWSpan
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
variable (N : ℕ) [NeZero N] (w : ℕ)
def AParity : Submodule ℂ (FunN N) :=
  VNParity N w ⊓ LinearMap.ker (algActN N w (1 + hk matS))
def BParity : Submodule ℂ (FunN N) :=
  VNParity N w ⊓
    LinearMap.ker (algActN N w (1 + hk matU + hk (matU * matU)))
theorem WNParity_eq_inf : WNParity N w = AParity N w ⊓ BParity N w := by
  ext Φ
  simp only [WNParity, AParity, BParity, Submodule.mem_inf]
  tauto
theorem WNParity_le_VNParity : WNParity N w ≤ VNParity N w :=
  fun _ h => h.1.1
theorem actN_mul_parity (M M' : Mat2) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    actN N w (M * M') Φ = actN N w M' (actN N w M Φ) := by
  rw [← algActN_hk, ← algActN_hk, ← algActN_hk,
    ← hk_mul_trw, algActN_mul_parity N w _ _ Φ hΦ]
theorem actN_neg_eq_parity (M : Mat2) (Φ : FunN N)
    (hΦ : Φ ∈ VNParity N w) :
    actN N w (-M) Φ = actN N w M Φ :=
  actN_neg_mat_parity N w M Φ (fun v => (hΦ v).2.2)
theorem actN_mem_VNParity_of_det (M : Mat2) (hM : M.det = 1)
    (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    actN N w M Φ ∈ VNParity N w :=
  actN_mem_VNParity N w M (by rw [hM]; simp) Φ hΦ
theorem sub_actN_S_mem_parity (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    Φ - actN N w matS Φ ∈ AParity N w := by
  refine ⟨sub_mem hΦ
    (actN_mem_VNParity_of_det N w _ det_matS_trw Φ hΦ), ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    ← algActN_one_sub_parity N w Φ hΦ,
    ← algActN_mul_parity N w _ _ Φ hΦ]
  exact algActN_of_pmEq_zero_parity N w pmEq_one_sub_S_trw Φ hΦ
theorem sub_actN_U_mem_parity (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    Φ - actN N w matU Φ ∈ BParity N w := by
  refine ⟨sub_mem hΦ
    (actN_mem_VNParity_of_det N w _ det_matU_trw Φ hΦ), ?_⟩
  rw [SetLike.mem_coe, LinearMap.mem_ker,
    ← algActN_one_sub_parity N w Φ hΦ,
    ← algActN_mul_parity N w _ _ Φ hΦ]
  exact algActN_of_pmEq_zero_parity N w pmEq_one_sub_U_trw Φ hΦ
theorem sub_actN_T_mem_parity (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    Φ - actN N w matT Φ ∈ AParity N w ⊔ BParity N w := by
  have hUS : actN N w matT Φ =
      actN N w matS (actN N w matU Φ) := by
    rw [← actN_mul_parity N w matU matS Φ hΦ,
      matU_mul_matS, actN_neg_eq_parity N w _ Φ hΦ]
  have hΨ : actN N w matU Φ ∈ VNParity N w :=
    actN_mem_VNParity_of_det N w _ det_matU_trw Φ hΦ
  have he : Φ - actN N w matT Φ =
      (Φ - actN N w matU Φ) +
        (actN N w matU Φ - actN N w matS (actN N w matU Φ)) := by
    rw [hUS]
    abel
  rw [he]
  exact add_mem
    (Submodule.mem_sup_right (sub_actN_U_mem_parity N w Φ hΦ))
    (Submodule.mem_sup_left (sub_actN_S_mem_parity N w _ hΨ))
theorem actN_one_parity (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    actN N w 1 Φ = Φ := by
  have h1 : hk (1 : Mat2) = 1 := map_one (MonoidAlgebra.of ℚ Mat2)
  rw [← algActN_hk, h1, algActN_one_parity N w Φ hΦ]
theorem sub_actN_mem_sup_parity
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) :
    ∀ Φ ∈ VNParity N w,
      Φ - actN N w (g : Mat2) Φ ∈ AParity N w ⊔ BParity N w := by
  have hg : g ∈ Subgroup.closure {ModularGroup.S, ModularGroup.T} := by
    rw [SpecialLinearGroup.SL2Z_generators]
    trivial
  induction hg using Subgroup.closure_induction with
  | mem x hx =>
    intro Φ hΦ
    rcases hx with rfl | rfl
    · exact Submodule.mem_sup_left (sub_actN_S_mem_parity N w Φ hΦ)
    · exact sub_actN_T_mem_parity N w Φ hΦ
  | one =>
    intro Φ hΦ
    simp [actN_one_parity N w Φ hΦ]
  | mul x y _ _ hx hy =>
    intro Φ hΦ
    have hΨ : actN N w (x : Mat2) Φ ∈ VNParity N w :=
      actN_mem_VNParity_of_det N w _
        (Matrix.SpecialLinearGroup.det_coe x) Φ hΦ
    have he : Φ -
          actN N w ((x * y : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ =
        (Φ - actN N w (x : Mat2) Φ) +
          (actN N w (x : Mat2) Φ -
            actN N w (y : Mat2) (actN N w (x : Mat2) Φ)) := by
      rw [Matrix.SpecialLinearGroup.coe_mul,
        actN_mul_parity N w _ _ Φ hΦ]
      abel
    rw [he]
    exact add_mem (hx Φ hΦ) (hy _ hΨ)
  | inv x _ hx =>
    intro Φ hΦ
    have hΨ : actN N w
        ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ ∈
        VNParity N w :=
      actN_mem_VNParity_of_det N w _
        (Matrix.SpecialLinearGroup.det_coe _) Φ hΦ
    have h1 : actN N w (x : Mat2)
        (actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ) =
        Φ := by
      rw [← actN_mul_parity N w _ _ Φ hΦ,
        ← Matrix.SpecialLinearGroup.coe_mul, inv_mul_cancel,
        Matrix.SpecialLinearGroup.coe_one, actN_one_parity N w Φ hΦ]
    have hi := hx _ hΨ
    rw [h1] at hi
    have he : Φ -
          actN N w ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ =
        -(actN N w
            ((x⁻¹ : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Mat2) Φ - Φ) := by
      abel
    rw [he]
    exact neg_mem hi
def eLParity (x : PVec N) : ℂ[X] →ₗ[ℂ] FunN N :=
  LinearMap.single ℂ (fun _ : PVec N => ℂ[X]) x +
    centralScalar w •
      LinearMap.single ℂ (fun _ : PVec N => ℂ[X]) (-x)
theorem eLParity_apply (x v : PVec N) (P : ℂ[X]) :
    eLParity N w x P v =
      (Pi.single x P : FunN N) v +
        centralScalar w • (Pi.single (-x) P : FunN N) v := by
  simp [eLParity]
theorem actN_single_parity (M : Mat2) (x : PVec N) (P : ℂ[X]) :
    actN N w M (Pi.single x P) =
      Pi.single (rowAct N x M) (polyActW w M P) :=
  actN_single_trw N w M x P
theorem actN_eLParity (M : Mat2) (x : PVec N) (P : ℂ[X]) :
    actN N w M (eLParity N w x P) =
      eLParity N w (rowAct N x M) (polyActW w M P) := by
  have he : eLParity N w x P =
      (Pi.single x P : FunN N) +
        centralScalar w • (Pi.single (-x) P : FunN N) := by
    funext v
    simp [eLParity_apply]
  rw [he, map_add, map_smul, actN_single_parity, actN_single_parity,
    rowAct_neg_trw]
  funext v
  simp [eLParity_apply]
theorem eLParity_mem_VNParity (x : PVec N) (hx : addOrderOf x = N)
    (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    eLParity N w x P ∈ VNParity N w := by
  intro v
  simp only [eLParity_apply]
  refine ⟨?_, ?_, ?_⟩
  · have h1 : (Pi.single x P : FunN N) v ∈ degreeLT ℂ (w + 1) := by
      by_cases h : v = x
      · subst h
        simpa using hP
      · simp [Pi.single_apply, h]
    have h2 : (Pi.single (-x) P : FunN N) v ∈
        degreeLT ℂ (w + 1) := by
      by_cases h : v = -x
      · subst h
        simpa using hP
      · simp [Pi.single_apply, h]
    exact add_mem h1 (Submodule.smul_mem _ _ h2)
  · intro hv
    have h1 : v ≠ x := by
      rintro rfl
      exact hv hx
    have h2 : v ≠ -x := by
      rintro rfl
      exact hv (by rw [addOrderOf_neg]; exact hx)
    simp [Pi.single_apply, h1, h2]
  · simp only [Pi.single_apply]
    have e1 : (-v = x) ↔ (v = -x) := by rw [neg_eq_iff_eq_neg]
    have e2 : (-v = -x) ↔ (v = x) := by rw [neg_inj]
    simp only [e1, e2]
    split_ifs <;>
      simp [centralScalar_mul_self, add_comm, smul_add, smul_smul]
theorem eLParity_sum (Φ : FunN N) (hΦ : Φ ∈ VNParity N w) :
    Φ = (1 / 2 : ℂ) •
      ∑ x : PVec N, eLParity N w x (Φ x) := by
  funext v
  simp only [Pi.smul_apply, Finset.sum_apply, eLParity_apply,
    Finset.sum_add_distrib, ← Finset.smul_sum]
  have h1 : ∑ x,
      (Pi.single x (Φ x) : FunN N) v = Φ v := by
    rw [Finset.sum_eq_single v]
    · simp
    · intro x _ hx
      simp [Pi.single_apply, Ne.symm hx]
    · simp
  have h2 : ∑ x,
      (Pi.single (-x) (Φ x) : FunN N) v = Φ (-v) := by
    rw [Finset.sum_eq_single (-v)]
    · simp
    · intro x _ hx
      have hvx : v ≠ -x := fun he => hx (by rw [he, neg_neg])
      simp [Pi.single_apply, hvx]
    · simp
  rw [h1, h2, (hΦ v).2.2, smul_smul, centralScalar_mul_self,
    one_smul, ← two_smul ℂ (Φ v), smul_smul]
  norm_num
theorem VNParity_le_of_eLParity (K : Submodule ℂ (FunN N))
    (h : ∀ x : PVec N, addOrderOf x = N →
      ∀ P ∈ degreeLT ℂ (w + 1), eLParity N w x P ∈ K) :
    VNParity N w ≤ K := by
  intro Φ hΦ
  rw [eLParity_sum N w Φ hΦ]
  refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun x _ => ?_)
  by_cases hx : addOrderOf x = N
  · exact h x hx _ (hΦ x).1
  · rw [(hΦ x).2.1 hx, map_zero]
    exact zero_mem _
theorem eLParity_sub_mem_sup
    (g : Matrix.SpecialLinearGroup (Fin 2) ℤ) (x : PVec N)
    (hx : addOrderOf x = N) (hg : rowAct N x (g : Mat2) = x)
    (P : ℂ[X]) (hP : P ∈ degreeLT ℂ (w + 1)) :
    eLParity N w x (P - polyActW w (g : Mat2) P) ∈
      AParity N w ⊔ BParity N w := by
  have h := sub_actN_mem_sup_parity N w g _
    (eLParity_mem_VNParity N w x hx P hP)
  rw [actN_eLParity, hg] at h
  rwa [map_sub]
theorem VNParity_le_sup_of_pos (hw0 : 0 < w) :
    VNParity N w ≤ AParity N w ⊔ BParity N w := by
  refine VNParity_le_of_eLParity N w _ fun x hx P hP => ?_
  let gT : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨matTN_trw N, by simp [matTN_trw, Matrix.det_fin_two]⟩
  let gL : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
    ⟨matLN_trw N, by simp [matLN_trw, Matrix.det_fin_two]⟩
  have key := degreeLT_le_of_gens_trw N w (NeZero.ne N) hw0
    ((AParity N w ⊔ BParity N w).comap (eLParity N w x))
    (fun P hP => eLParity_sub_mem_sup N w gT x hx
      (rowAct_matTN_trw N x) P hP)
    (by
      have h := eLParity_sub_mem_sup N w gL x hx
        (rowAct_matLN_trw N x) 1 (by
          rw [mem_degreeLT, degree_one]
          exact_mod_cast Nat.succ_pos w)
      exact h)
  exact key hP
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.ParityHeckeRelOp
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
def PresParity (N : ℕ) [NeZero N] (w : ℕ) (ξ : HeckeAlg) : Prop :=
  (∀ Φ ∈ WNParity N w, algActN N w ξ Φ ∈ WNParity N w) ∧
    (∀ Φ ∈ CNParity N w, algActN N w ξ Φ ∈ CNParity N w)
namespace PresParity
variable {N : ℕ} [NeZero N] {w : ℕ}
theorem mul {ξ etaVar : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w etaVar) : PresParity N w (ξ * etaVar) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_mul_parity N w ξ etaVar Φ
      (WNParity_le_VNParity N w hΦ)]
    exact hη.1 _ (hξ.1 _ hΦ)
  · have hW := CNParity_le_WNParity N w hΦ
    rw [algActN_mul_parity N w ξ etaVar Φ
      (WNParity_le_VNParity N w hW)]
    exact hη.2 _ (hξ.2 _ hΦ)
theorem add {ξ etaVar : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w etaVar) : PresParity N w (ξ + etaVar) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_add, LinearMap.add_apply]
    exact add_mem (hξ.1 _ hΦ) (hη.1 _ hΦ)
  · rw [algActN_add, LinearMap.add_apply]
    exact add_mem (hξ.2 _ hΦ) (hη.2 _ hΦ)
theorem smul (c : ℚ) {ξ : HeckeAlg} (hξ : PresParity N w ξ) :
    PresParity N w (c • ξ) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hξ.1 _ hΦ)
  · rw [algActN_smul, LinearMap.smul_apply]
    exact Submodule.smul_mem _ _ (hξ.2 _ hΦ)
theorem sub {ξ etaVar : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w etaVar) : PresParity N w (ξ - etaVar) := by
  refine ⟨fun Φ hΦ => ?_, fun Φ hΦ => ?_⟩
  · rw [algActN_sub, LinearMap.sub_apply]
    exact sub_mem (hξ.1 _ hΦ) (hη.1 _ hΦ)
  · rw [algActN_sub, LinearMap.sub_apply]
    exact sub_mem (hξ.2 _ hΦ) (hη.2 _ hΦ)
end PresParity
theorem opVParity_eq_zero_of_kill {N : ℕ} [NeZero N] {w : ℕ}
    {ξ : HeckeAlg} (h : PresParity N w ξ)
    (hk : ∀ Φ ∈ WNParity N w, algActN N w ξ Φ = 0) :
    opVParity N w ξ = 0 := by
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w ξ h.1 h.2]
  have hz :
      (⟨algActN N w ξ Φ, h.1 Φ Φ.2⟩ : WNParity N w) = 0 :=
    Subtype.ext (hk Φ Φ.2)
  rw [hz]
  rfl
theorem opVParity_mul {N : ℕ} [NeZero N] {w : ℕ}
    {ξ etaVar : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w etaVar) :
    opVParity N w (ξ * etaVar) =
      opVParity N w etaVar ∘ₗ opVParity N w ξ := by
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w _ (hξ.mul hη).1 (hξ.mul hη).2]
  simp only [LinearMap.comp_apply]
  rw [opVParity_mk N w _ hξ.1 hξ.2,
    opVParity_mk N w _ hη.1 hη.2]
  congr 1
  exact Subtype.ext
    (algActN_mul_parity N w ξ etaVar Φ
      (WNParity_le_VNParity N w Φ.2))
theorem opVParity_add {N : ℕ} [NeZero N] {w : ℕ}
    {ξ etaVar : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w etaVar) :
    opVParity N w (ξ + etaVar) =
      opVParity N w ξ + opVParity N w etaVar := by
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w _ (hξ.add hη).1 (hξ.add hη).2,
    LinearMap.add_apply,
    opVParity_mk N w _ hξ.1 hξ.2,
    opVParity_mk N w _ hη.1 hη.2,
    ← Submodule.Quotient.mk_add]
  congr 1
  exact Subtype.ext (by simp [algActN_add])
theorem opVParity_smul {N : ℕ} [NeZero N] {w : ℕ}
    (c : ℚ) {ξ : HeckeAlg} (hξ : PresParity N w ξ) :
    opVParity N w (c • ξ) =
      (c : ℂ) • opVParity N w ξ := by
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w _ (hξ.smul c).1 (hξ.smul c).2,
    LinearMap.smul_apply,
    opVParity_mk N w _ hξ.1 hξ.2,
    ← Submodule.Quotient.mk_smul]
  congr 1
  exact Subtype.ext (by simp [algActN_smul])
theorem opVParity_sub {N : ℕ} [NeZero N] {w : ℕ}
    {ξ etaVar : HeckeAlg} (hξ : PresParity N w ξ)
    (hη : PresParity N w etaVar) :
    opVParity N w (ξ - etaVar) =
      opVParity N w ξ - opVParity N w etaVar := by
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  rw [opVParity_mk N w _ (hξ.sub hη).1 (hξ.sub hη).2,
    LinearMap.sub_apply,
    opVParity_mk N w _ hξ.1 hξ.2,
    opVParity_mk N w _ hη.1 hη.2,
    ← Submodule.Quotient.mk_sub]
  congr 1
  exact Subtype.ext (by simp [algActN_sub])
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Nebentypus.ParityHeckeRel
section
noncomputable section
namespace RamanujanPeterssonNebentypus
open RamanujanPetersson Polynomial Finset
open RamanujanPeterssonGeneral
variable {N : ℕ} [NeZero N] {w : ℕ}
theorem algActN_eq_zero_of_one_sub_S_parity
    (m : ℕ) (hm1 : 1 ≤ m) (hm : m.Coprime N)
    (ξ : HeckeAlg) (hS : SupportedDet m ξ)
    (h : ∃ etaVar : HeckeAlg,
      PMEq ((1 - hk matS) * ξ) ((1 - hk matT) * etaVar)) :
    ∀ Φ ∈ WNParity N w, algActN N w ξ Φ = 0 := by
  intro Φ hΦ
  obtain ⟨η1, η2, hη⟩ :=
    exists_mem_ideal m hm1 ξ hS h
  have hV : Φ ∈ VNParity N w := hΦ.1.1
  have hA : algActN N w (1 + hk matS) Φ = 0 := hΦ.1.2
  have hB :
      algActN N w (1 + hk matU + hk (matU * matU)) Φ = 0 :=
    hΦ.2
  rw [algActN_pmEq_parity N w hη Φ hV,
    algActN_add, LinearMap.add_apply,
    algActN_mul_parity N w _ _ Φ hV,
    algActN_mul_parity N w _ _ Φ hV, hA, hB]
  simp
theorem presParity_pzT_pow (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (j : ℕ) :
    PresParity N w (pzT (p ^ j)) := by
  have hp := (Fact.out : p.Prime)
  have h1 : 1 ≤ p ^ j := Nat.one_le_pow _ _ hp.pos
  have hc : (p ^ j).Coprime N :=
    Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  exact
    ⟨algActN_mem_WNParity N w _ hc _
        (pzT_supported h1) (pzT_propB h1),
      algActN_mem_CNParity N w _ h1 hc _
        (pzT_supported h1) (pzT_propA h1)⟩
theorem presParity_pScal (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    PresParity N w (hk (pScal p)) := by
  have hc : p.Coprime N :=
    (Nat.Prime.coprime_iff_not_dvd
      (Fact.out : p.Prime)).2 hpN
  exact
    ⟨algActN_pScal_mem_WNParity N w p hc,
      algActN_pScal_mem_CNParity N w p hc⟩
theorem pzT_one_act_parity :
    ∀ Φ ∈ WNParity N w, algActN N w (pzT 1) Φ = Φ := by
  intro Φ hΦ
  obtain ⟨a, ha⟩ :=
    (propA_iff _ _).1 (pzT_propA (le_refl 1))
  rw [heckeInfty_one] at ha
  have hS : SupportedDet 1 (pzT 1 - 1) := by
    refine supportedDet_sub_hr
      (pzT_supported (le_refl 1)) ?_
    have he : (1 : HeckeAlg) = hk 1 :=
      (map_one (MonoidAlgebra.of ℚ Mat2)).symm
    rw [he]
    exact supportedDet_hk (by simp)
  have hη : ∃ etaVar : HeckeAlg,
      PMEq ((1 - hk matS) * (pzT 1 - 1))
        ((1 - hk matT) * etaVar) := by
    refine ⟨a, ?_⟩
    refine PMEq.trans'
      (PMEq.of_eq
        (y := (1 - hk matS) * pzT 1 -
          (1 - hk matS)) (by noncomm_ring)) ?_
    refine PMEq.trans'
      (PMEq.sub' ha (PMEq.refl' (1 - hk matS)))
      (PMEq.of_eq ?_)
    noncomm_ring
  have hz :=
    algActN_eq_zero_of_one_sub_S_parity
      (N := N) (w := w) 1 le_rfl (Nat.coprime_one_left N)
      _ hS hη Φ hΦ
  rw [algActN_sub, LinearMap.sub_apply,
    algActN_one_parity N w Φ (WNParity_le_VNParity N w hΦ)]
      at hz
  exact sub_eq_zero.mp hz
theorem pzT_zeta_kill_parity (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (m : ℕ) :
    ∀ Φ ∈ WNParity N w,
      algActN N w
        (pzT (p ^ (m + 1)) * pzT p -
          pzT (p ^ (m + 2)) -
          (p : ℚ) •
            (hk (pScal p) * pzT (p ^ m))) Φ = 0 := by
  have hp := (Fact.out : p.Prime)
  obtain ⟨hS, hη⟩ := pzT_pow_zeta p m
  have hc : (p ^ (m + 2)).Coprime N :=
    Nat.Coprime.pow_left _
      ((Nat.Prime.coprime_iff_not_dvd hp).2 hpN)
  exact algActN_eq_zero_of_one_sub_S_parity
    (N := N) (w := w) _ (Nat.one_le_pow _ _ hp.pos)
    hc _ hS hη
theorem opVParity_pzT_one (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) :
    opVParity N w (pzT (p ^ 0)) = LinearMap.id := by
  rw [pow_zero]
  refine LinearMap.ext fun x =>
    Submodule.Quotient.induction_on _ x fun Φ => ?_
  have h1 : PresParity N w (pzT 1) := by
    simpa using presParity_pzT_pow
      (N := N) (w := w) p hpN 0
  rw [opVParity_mk N w _ h1.1 h1.2]
  have he :
      (⟨algActN N w (pzT 1) Φ, h1.1 Φ Φ.2⟩ :
        WNParity N w) = Φ :=
    by
      apply Subtype.ext
      change algActN N w (pzT 1) (Φ : FunN N) = (Φ : FunN N)
      exact pzT_one_act_parity (N := N) (w := w) Φ Φ.2
  rw [he]
  rfl
theorem opVParity_hk_mul (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (j : ℕ) :
    opVParity N w (hk (pScal p) * pzT (p ^ j)) =
        opVParity N w (hk (pScal p)) *
          opVParity N w (pzT (p ^ j)) ∧
      opVParity N w (hk (pScal p)) *
          opVParity N w (pzT (p ^ j)) =
        opVParity N w (pzT (p ^ j)) *
          opVParity N w (hk (pScal p)) := by
  have h1 := presParity_pScal (N := N) (w := w) p hpN
  have h2 := presParity_pzT_pow (N := N) (w := w) p hpN j
  have e1 := opVParity_mul h2 h1
  have e2 := opVParity_mul h1 h2
  rw [← Module.End.mul_eq_comp] at e1 e2
  rw [hk_pScal_comm] at e2
  exact ⟨by rw [hk_pScal_comm]; exact e1,
    e1.symm.trans e2⟩
theorem opVParity_K (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (m : ℕ) :
    opVParity N w (pzT p) *
        opVParity N w (pzT (p ^ (m + 1))) =
      opVParity N w (pzT (p ^ (m + 2))) +
        (p : ℂ) •
          opVParity N w
            (hk (pScal p) * pzT (p ^ m)) := by
  have hA :=
    presParity_pzT_pow (N := N) (w := w) p hpN (m + 1)
  have hB : PresParity N w (pzT p) := by
    simpa using
      presParity_pzT_pow (N := N) (w := w) p hpN 1
  have hC :=
    presParity_pzT_pow (N := N) (w := w) p hpN (m + 2)
  have hD :=
    (presParity_pScal (N := N) (w := w) p hpN).mul
      (presParity_pzT_pow p hpN m)
  have hAB := hA.mul hB
  have hz := opVParity_eq_zero_of_kill
    ((hAB.sub hC).sub (hD.smul (p : ℚ)))
    (pzT_zeta_kill_parity p hpN m)
  rw [opVParity_sub (hAB.sub hC) (hD.smul (p : ℚ)),
    opVParity_sub hAB hC,
    opVParity_smul (p : ℚ) hD,
    opVParity_mul hA hB, Rat.cast_natCast,
    sub_sub, sub_eq_zero] at hz
  rw [Module.End.mul_eq_comp]
  exact hz
theorem heckeSeq_opVParity (N : ℕ) [NeZero N]
    (w : ℕ) (p : ℕ) [Fact p.Prime]
    (hpN : ¬ p ∣ N) (n : ℕ) (hn : 2 ≤ n) :
    heckeSeq (opVParity N w (pzT p))
        (opVParity N w (Dalg p w)) p
        ((w : ℤ) + 2) n =
      opVParity N w (pzT (p ^ n)) -
        (p : ℂ) • opVParity N w
          (hk (pScal p) * pzT (p ^ (n - 2))) := by
  have hp := (Fact.out : p.Prime)
  have hp0 : (p : ℂ) ≠ 0 := by
    exact_mod_cast hp.ne_zero
  obtain ⟨j, rfl⟩ : ∃ j, n = j + 2 :=
    ⟨n - 2, by omega⟩
  rw [Nat.add_sub_cancel]
  set q : ℕ → Module.End ℂ (VModParity N w) :=
    fun j => opVParity N w (pzT (p ^ j)) with hq
  set c : Module.End ℂ (VModParity N w) :=
    opVParity N w (hk (pScal p)) with hc
  have hD :
      opVParity N w (Dalg p w) =
        (((p : ℂ) ^ w)⁻¹) • c := by
    have hs := opVParity_smul
      (((p : ℚ) ^ w)⁻¹)
      (presParity_pScal (N := N) (w := w) p hpN)
    rw [Dalg, hs]
    push_cast
    rfl
  have hX : ∀ j,
      opVParity N w
          (hk (pScal p) * pzT (p ^ j)) =
        c * q j :=
    fun j => (opVParity_hk_mul p hpN j).1
  have hcomm : ∀ j, q j * c = c * q j :=
    fun j => ((opVParity_hk_mul p hpN j).2).symm
  have hq1 : opVParity N w (pzT p) = q 1 := by
    simp only [hq, pow_one]
  have hK : ∀ j,
      q 1 * q (j + 1) =
        q (j + 2) + (p : ℂ) • (c * q j) := by
    intro j
    have he := opVParity_K
      (N := N) (w := w) p hpN j
    rw [hX j, hq1] at he
    exact he
  have hk1 :
      ((p : ℂ) ^ (((w : ℤ) + 2) - 1)) *
          ((p : ℂ) ^ w)⁻¹ = p := by
    have he :
        ((w : ℤ) + 2) - 1 =
          ((w + 1 : ℕ) : ℤ) := by
      push_cast
      ring
    rw [he, zpow_natCast, pow_succ]
    field_simp
  have Hrec : ∀ j,
      heckeSeq (opVParity N w (pzT p))
          (opVParity N w (Dalg p w)) p
          ((w : ℤ) + 2) (j + 2) =
        q 1 *
            heckeSeq (opVParity N w (pzT p))
              (opVParity N w (Dalg p w)) p
              ((w : ℤ) + 2) (j + 1) -
          (p : ℂ) •
            (c *
              heckeSeq (opVParity N w (pzT p))
                (opVParity N w (Dalg p w)) p
                ((w : ℤ) + 2) j) := by
    intro j
    rw [heckeSeq, hD, hq1,
      LinearMap.smul_comp, smul_smul, hk1]
    rfl
  have key := heckeRec_abstract
    (A := Module.End ℂ (VModParity N w))
    (p : ℂ) q c
    (heckeSeq (opVParity N w (pzT p))
      (opVParity N w (Dalg p w)) p
      ((w : ℤ) + 2))
    (opVParity_pzT_one p hpN) (hcomm 1) hK
    (by simp [heckeSeq]; rfl)
    (by simp [heckeSeq, hq1]) Hrec j
  rw [key, hX]
end RamanujanPeterssonNebentypus
end
end

-- RamanujanPetersson.Gamma0.Modular.Level.TraceWTrans
section
section
namespace RamanujanPeterssonGeneral
open RamanujanPetersson
theorem smul_div_eq_zero_trw (N : ℕ) [NeZero N] (g : ℕ) (hN : g ∣ N) (y : ZMod N) (hy : g ∣ y.val) :
    (N / g) • y = 0 := by
  rw [nsmul_eq_mul, ← ZMod.natCast_zmod_val y, ← Nat.cast_mul, ZMod.natCast_eq_zero_iff]
  obtain ⟨a, ha⟩ := hy
  obtain ⟨n, hn⟩ := hN
  have hg : 0 < g := by
    rcases Nat.eq_zero_or_pos g with rfl | h
    · simp at hn; exact absurd hn (NeZero.ne N)
    · exact h
  rw [ha, hn, Nat.mul_div_cancel_left _ hg]
  exact ⟨a, by ring⟩
theorem gcd_eq_one_of_addOrderOf_trw (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    Nat.gcd (x 0).val (Nat.gcd (x 1).val N) = 1 := by
  set g := Nat.gcd (x 0).val (Nat.gcd (x 1).val N) with hg
  have h0 : g ∣ (x 0).val := Nat.gcd_dvd_left _ _
  have h1 : g ∣ (x 1).val := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_left _ _)
  have hN : g ∣ N := (Nat.gcd_dvd_right _ _).trans (Nat.gcd_dvd_right _ _)
  have hgpos : 0 < g := Nat.pos_of_dvd_of_pos hN (Nat.pos_of_ne_zero (NeZero.ne N))
  have key : (N / g) • x = 0 := by
    funext i
    fin_cases i
    · exact smul_div_eq_zero_trw N g hN _ h0
    · exact smul_div_eq_zero_trw N g hN _ h1
  have hdvd : N ∣ N / g := by
    have := addOrderOf_dvd_of_nsmul_eq_zero key
    rwa [hx] at this
  have hle : N / g ≤ N := Nat.div_le_self _ _
  have hpos : 0 < N / g := Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne N)) hN) hgpos
  have heq : N / g = N := le_antisymm hle (Nat.le_of_dvd hpos hdvd)
  by_contra hne
  have : 2 ≤ g := by omega
  have : N / g < N := Nat.div_lt_self (Nat.pos_of_ne_zero (NeZero.ne N)) this
  omega
theorem exists_coprime_mul_add_trw (a b d : ℕ) (hd : d ≠ 0)
    (h : Nat.gcd a (Nat.gcd b d) = 1) : ∃ p, Nat.Coprime (a * p + b) d := by
  refine ⟨∏ q ∈ d.primeFactors with ¬ q ∣ b, q, ?_⟩
  refine Nat.coprime_of_dvd fun q hq hqab hqd => ?_
  have hqd' : q ∈ d.primeFactors := Nat.mem_primeFactors.2 ⟨hq, hqd, hd⟩
  by_cases hqb : q ∣ b
  · have hqa : q ∣ a * (∏ q ∈ d.primeFactors with ¬ q ∣ b, q) := (Nat.dvd_add_left hqb).1 hqab
    have hq1 : ¬ q ∣ a := fun hqa' =>
      hq.one_lt.ne' (Nat.eq_one_of_dvd_one (h ▸ Nat.dvd_gcd hqa' (Nat.dvd_gcd hqb hqd)))
    rcases (Nat.Prime.dvd_mul hq).1 hqa with h1 | h1
    · exact hq1 h1
    · obtain ⟨r, hr, hqr⟩ := (Prime.dvd_finsetProd_iff hq.prime _).1 h1
      have := (Nat.prime_dvd_prime_iff_eq hq (Nat.prime_of_mem_primeFactors (Finset.mem_filter.1 hr).1)).1 hqr
      subst this
      exact (Finset.mem_filter.1 hr).2 hqb
  · have hqp : q ∣ ∏ q ∈ d.primeFactors with ¬ q ∣ b, q :=
      Finset.dvd_prod_of_mem _ (Finset.mem_filter.2 ⟨hqd', hqb⟩)
    exact hqb ((Nat.dvd_add_right (Dvd.dvd.mul_left hqp a)).1 hqab)
theorem exists_coprime_lift_trw (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ c d : ℤ, IsCoprime c d ∧ (c : ZMod N) = x 0 ∧ (d : ZMod N) = x 1 := by
  have hg := gcd_eq_one_of_addOrderOf_trw N x hx
  by_cases hb : (x 1).val = 0
  · refine ⟨((x 0).val : ℕ), N, ?_, ?_, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
      rw [hb] at hg
      simpa using hg
    · simp
    · have : x 1 = 0 := (ZMod.val_eq_zero _).1 hb
      simp [this]
  · obtain ⟨p, hp⟩ := exists_coprime_mul_add_trw
      (a := N) (b := (x 0).val) (d := (x 1).val) hb
      (by simpa [Nat.gcd_comm, Nat.gcd_assoc, Nat.gcd_left_comm] using hg)
    refine ⟨((N * p + (x 0).val : ℕ) : ℤ), ((x 1).val : ℕ), ?_, ?_, ?_⟩
    · rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_natCast_natCast]
      exact hp
    · simp
    · simp
theorem exists_sl2_rowAct_trw (N : ℕ) [NeZero N] (x : PVec N) (hx : addOrderOf x = N) :
    ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ, rowAct N ![0, 1] (g : Mat2) = x := by
  obtain ⟨c, d, hcd, hc, hd⟩ := exists_coprime_lift_trw N x hx
  obtain ⟨u, v, huv⟩ := hcd
  refine ⟨⟨!![v, -u; c, d], by simp [Matrix.det_fin_two]; linarith⟩, ?_⟩
  ext i
  fin_cases i <;> simp [rowAct, matN, Matrix.vecMul, dotProduct, Fin.sum_univ_two, hc, hd]
theorem addOrderOf_zero_one_trw (N : ℕ) [NeZero N] : addOrderOf (![0, 1] : PVec N) = N := by
  apply Nat.dvd_antisymm
  · apply addOrderOf_dvd_of_nsmul_eq_zero
    funext i
    fin_cases i <;> simp
  · have h := addOrderOf_nsmul_eq_zero (![0, 1] : PVec N)
    have h1 := congrFun h 1
    simp only [Pi.smul_apply, nsmul_eq_mul, Pi.zero_apply] at h1
    simpa [ZMod.natCast_eq_zero_iff] using h1
end RamanujanPeterssonGeneral
end
end
