import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Range
import Conjectures.CenterManuscripts.QuarticUniversalRelations.QuarticSystemFibres.Converse

/-! A' is a finitely generated Z-algebra (Artin-Tate). -/

open Polynomial

namespace QSF
noncomputable section

variable {m : ℕ}

/-- A' as a Z-subalgebra -/
def Aq (m : ℕ) (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) : Subalgebra ℤ (Bl m) :=
  { Ap m H with
    algebraMap_mem' := fun r => by
      rw [eq_intCast]
      exact intCast_mem (Ap m H) r }

lemma mem_Aq {H : Finset (MvPolynomial (Fin (m + 1)) ℤ)} {b : Bl m} :
    b ∈ Aq m H ↔ good m H b := Iff.rfl

lemma Bl_fg : (⊤ : Subalgebra ℤ (Bl m)).FG := by
  classical
  refine ⟨{algebraMap ℤ[X] (Bl m) X, (((uG m * ∏ i, uF m i)⁻¹ : (Bl m)ˣ) : Bl m)}, ?_⟩
  rw [eq_top_iff]
  intro b _
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (FP m) b
  have hb : b = algebraMap ℤ[X] (Bl m) a *
      (((uG m * ∏ i, uF m i)⁻¹ : (Bl m)ˣ) : Bl m) ^ n := by
    rw [← e, FP_units, mul_assoc, ← mul_pow, Units.mul_inv, one_pow, mul_one]
  rw [hb]
  refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) n)
  clear hb e
  induction a using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | monomial k c =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    refine mul_mem ?_ (pow_mem (Algebra.subset_adjoin (by simp)) k)
    rw [show (C c : ℤ[X]) = (c : ℤ[X]) by simp, map_intCast]
    exact intCast_mem _ c

lemma span_top (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) :
    (⊤ : Submodule (Aq m H) (Bl m)).FG := by
  classical
  refine ⟨(Finset.range (4 * dd m)).image (fun j => TT m ^ j), ?_⟩
  rw [eq_top_iff]
  intro b _
  obtain ⟨N, P, hP⟩ := rho_mem b
  have hJ4 : (JJ ℤ m ^ 4).Monic := (JJ_monic ℤ m).pow 4
  have hdeg4 : (JJ ℤ m ^ 4).natDegree = 4 * dd m := by rw [natDegree_pow, JJ_natDegree]
  have hne : JJ ℤ m ^ 4 ≠ 1 := by
    intro h
    rw [h, natDegree_one] at hdeg4
    have := dd_pos m
    omega
  have hQd : (P %ₘ JJ ℤ m ^ 4).natDegree < 4 * dd m := by
    rw [← hdeg4]; exact natDegree_modByMonic_lt P hJ4 hne
  have hPQ : mk4 m (P.map (Int.castRingHom ℚ)) =
      mk4 m ((P %ₘ JJ ℤ m ^ 4).map (Int.castRingHom ℚ)) := by
    have h := modByMonic_add_div P (JJ ℤ m ^ 4)
    conv_lhs => rw [← h]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, JJ_map, map_add,
      mk4_J4_mul, add_zero]
  rw [hPQ, e146] at hP
  have hb := Q4_div _ (by positivity) hP
  choose β hβ using fun j => const_real (m := m) ((P %ₘ JJ ℤ m ^ 4).coeff j) N
  have hβA : ∀ j, β j ∈ Aq m H := fun j => mem_Aq.mpr (good_const H _ (hβ j))
  have hrho : rho m (∑ j ∈ Finset.range (4 * dd m), β j * TT m ^ j) = rho m b := by
    rw [hb, map_sum]
    simp only [map_mul, map_pow, hβ, rho_TT]
    conv_rhs => rw [as_sum_range' ((P %ₘ JJ ℤ m ^ 4).map (Int.castRingHom ℚ)) (4 * dd m)
      ((natDegree_map_le).trans_lt hQd)]
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow, coeff_map, eq_intCast, ← mul_assoc, ← map_mul,
      ← C_mul, div_eq_inv_mul]
  have hk : b - ∑ j ∈ Finset.range (4 * dd m), β j * TT m ^ j ∈ Aq m H := by
    refine mem_Aq.mpr (good_const H 0 ?_)
    rw [map_sub, hrho, sub_self, C_0, map_zero]
  have hmem : ∀ j ∈ Finset.range (4 * dd m),
      TT m ^ j ∈ (↑((Finset.range (4 * dd m)).image (fun j => TT m ^ j)) : Set (Bl m)) := by
    intro j hj
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe]
    exact ⟨j, hj, rfl⟩
  have h0 : 0 ∈ Finset.range (4 * dd m) := by
    rw [Finset.mem_range]; have := dd_pos m; omega
  have e : b = (⟨_, hk⟩ : Aq m H) • (TT m ^ 0) +
      ∑ j ∈ Finset.range (4 * dd m), (⟨β j, hβA j⟩ : Aq m H) • (TT m ^ j) := by
    simp only [Subalgebra.smul_def, smul_eq_mul, pow_zero, mul_one]
    ring
  rw [e]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (hmem 0 h0)))
    (Submodule.sum_mem _ fun j hj => Submodule.smul_mem _ _ (Submodule.subset_span (hmem j hj)))

lemma Aq_fg (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) : (Aq m H).FG := by
  have := fg_of_fg_of_fg (A := ℤ) (B := Aq m H) (C := Bl m) Bl_fg (span_top H)
    Subtype.val_injective
  exact (Subalgebra.fg_top _).mp this

end
end QSF
