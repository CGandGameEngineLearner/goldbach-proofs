import Mathlib
import Conjectures.CenterManuscripts.CuspDegreeBoundary.Ring

/-! B is integral over A'', hence A'' is finitely generated (Artin-Tate). -/

open Polynomial

namespace CDB
noncomputable section

variable (m : ℕ) (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))

theorem int_mem (z : BB m) (hz : z ∈ AA m H) : IsIntegral (AA m H) z :=
  isIntegral_algebraMap (R := AA m H) (A := BB m) (x := ⟨z, hz⟩)

theorem int_shift (z r : BB m) (hr : IsIntegral (AA m H) r) (h : phi3 m z = phi3 m r) :
    IsIntegral (AA m H) z := by
  have hk : z - r ∈ AA m H := ker_mem m H _ (by rw [map_sub, h, sub_self])
  have := hr.add (int_mem m H _ hk)
  rwa [add_sub_cancel] at this

theorem int_T : IsIntegral (AA m H) (algebraMap ℤ[X] (BB m) TT) := by
  have hJ3 : algebraMap ℤ[X] (BB m) (JJ m) ^ 3 ∈ AA m H :=
    ker_mem m H _ (by rw [map_pow, phi3_alg, b3_JJ, jj3_cube])
  have hJ : IsIntegral (AA m H) (algebraMap ℤ[X] (BB m) (JJ m)) :=
    IsIntegral.of_pow (by norm_num) (int_mem m H _ hJ3)
  have h149 : IsIntegral (AA m H) (149 : BB m) :=
    int_mem m H _ ((AA m H).intCast_mem 149)
  have hTd : IsIntegral (AA m H) (algebraMap ℤ[X] (BB m) TT ^ dd m) := by
    have := hJ.sub h149
    convert this using 1
    rw [JJ, map_add, map_pow]; simp [map_ofNat]
  exact IsIntegral.of_pow (dd_pos m) hTd

theorem phi3_S : phi3 m (algebraMap ℤ[X] (BB m) X) =
    algebraMap ℚ (Q3 m) (1 / 219) * mk3 m X := by
  rw [phi3_alg]
  simp [b3, sub, mk3_C]

theorem phi3_T : phi3 m (algebraMap ℤ[X] (BB m) TT) = mk3 m X := by
  rw [phi3_alg, b3, RingHom.comp_apply, sub_TT]

theorem int_S : IsIntegral (AA m H) (algebraMap ℤ[X] (BB m) X) := by
  refine int_shift m H _ (h219 m * algebraMap ℤ[X] (BB m) TT)
    ((int_mem m H _ (h219_mem m H)).mul (int_T m H)) ?_
  rw [map_mul, phi3_h219, phi3_T, phi3_S]

theorem int_poly (p : ℤ[X]) : IsIntegral (AA m H) (algebraMap ℤ[X] (BB m) p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, map_mul, map_pow]
    refine IsIntegral.mul ?_ ((int_S m H).pow n)
    have : algebraMap ℤ[X] (BB m) (C a) = (a : BB m) := by simp
    rw [this]
    exact int_mem m H _ ((AA m H).intCast_mem a)

theorem jet_mul (a b : Q3 m) (c c' : ℚ) (ha : ∃ r, a = algebraMap ℚ (Q3 m) c * (1 + jj3 m * r))
    (hb : ∃ r, b = algebraMap ℚ (Q3 m) c' * (1 + jj3 m * r)) :
    ∃ r, a * b = algebraMap ℚ (Q3 m) (c * c') * (1 + jj3 m * r) := by
  obtain ⟨r, rfl⟩ := ha
  obtain ⟨r', rfl⟩ := hb
  exact ⟨r + r' + jj3 m * r * r', by rw [map_mul]; ring⟩

theorem jet_prod (s : Finset (Fin (m + 1))) : ∃ r, ∏ i ∈ s, b3 m (ff m i.val) =
    algebraMap ℚ (Q3 m) (∏ i ∈ s, (eps i.val : ℚ)) * (1 + jj3 m * r) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact jet_mul m _ _ _ _ ⟨2 * mk3 m X ^ (3 ^ a.val), by rw [b3_ff]; ring⟩ ih

theorem eps_prod1 : ∏ i : Fin (m + 1), (eps i.val : ℚ) = 3 ^ 12 := by
  rw [Fin.prod_univ_succ]
  simp [eps]
  norm_num

theorem jet_FF : ∃ r, b3 m (FF m) = algebraMap ℚ (Q3 m) (2 * 3 ^ 12) * (1 + jj3 m * r) := by
  have h := jet_mul m (b3 m (gg m)) _ 2 (3 ^ 12)
    ⟨algebraMap ℚ (Q3 m) (1 / 2), by
      rw [b3_gg]
      have ht : (2 : Q3 m) * algebraMap ℚ (Q3 m) (1 / 2) = 1 := by
        rw [← map_ofNat (algebraMap ℚ (Q3 m)) 2, ← map_mul]; norm_num
      rw [map_ofNat]
      linear_combination (- jj3 m) * ht⟩
    (by rw [← eps_prod1 m]; exact jet_prod m Finset.univ)
  unfold FF
  rw [map_mul, map_prod]
  exact h

def Finv : BB m := ((IsLocalization.Away.algebraMap_isUnit (FF m)).unit⁻¹ : (BB m)ˣ)

theorem Finv_mul : algebraMap ℤ[X] (BB m) (FF m) * Finv m = 1 := by
  rw [Finv]
  exact (IsLocalization.Away.algebraMap_isUnit (FF m)).mul_val_inv

theorem int_Finv : IsIntegral (AA m H) (Finv m) := by
  set F := algebraMap ℤ[X] (BB m) (FF m)
  set ρ := h2 m * (73 * h219 m) ^ 12
  set N := 1 - F * ρ with hNd
  have hρ : phi3 m ρ = algebraMap ℚ (Q3 m) (1 / (2 * 3 ^ 12)) := by
    rw [map_mul, map_pow, map_mul, phi3_h2, phi3_h219, map_ofNat,
      ← map_ofNat (algebraMap ℚ (Q3 m)) 73, ← map_mul, ← map_pow, ← map_mul]
    norm_num
  have hρi : IsIntegral (AA m H) ρ := int_mem m H _ (const_mem m H _ _ hρ)
  have hN : phi3 m N ^ 3 = 0 := by
    obtain ⟨r, hr⟩ := jet_FF m
    have e : phi3 m N = -(jj3 m * r) := by
      rw [map_sub, map_one, map_mul, hρ, phi3_alg, hr]
      have : algebraMap ℚ (Q3 m) (2 * 3 ^ 12) * algebraMap ℚ (Q3 m) (1 / (2 * 3 ^ 12)) = 1 := by
        rw [← map_mul]; norm_num
      linear_combination (-(1 + jj3 m * r)) * this
    rw [e]
    linear_combination (-(r ^ 3)) * jj3_cube m
  have hNi : IsIntegral (AA m H) N :=
    (isIntegral_one).sub ((int_poly m H (FF m)).mul hρi)
  refine int_shift m H _ (ρ * (1 + N + N ^ 2))
    (hρi.mul (((isIntegral_one).add hNi).add (hNi.pow 2))) ?_
  have key : Finv m = ρ * (1 + N + N ^ 2) + Finv m * N ^ 3 := by
    have h1 := Finv_mul m
    rw [hNd]
    linear_combination (ρ * (1 + (1 - F * ρ) + (1 - F * ρ) ^ 2)) * h1
  rw [key, map_add, map_mul (phi3 m) (Finv m), map_pow, hN, mul_zero, add_zero]

theorem int_all (z : BB m) : IsIntegral (AA m H) z := by
  obtain ⟨n, a, e⟩ := IsLocalization.Away.surj (FF m) z
  have hz : z = algebraMap ℤ[X] (BB m) a * Finv m ^ n := by
    rw [← e, mul_assoc, ← mul_pow, Finv_mul, one_pow, mul_one]
  rw [hz]
  exact (int_poly m H a).mul ((int_Finv m H).pow n)

theorem AA_fg : (AA m H).FG := by
  have hint : Algebra.IsIntegral (AA m H) (BB m) := ⟨int_all m H⟩
  have hft : Algebra.FiniteType (AA m H) (BB m) :=
    Algebra.FiniteType.of_restrictScalars_finiteType ℤ (AA m H) (BB m)
  have hfin : Module.Finite (AA m H) (BB m) := Algebra.IsIntegral.finite
  have := fg_of_fg_of_fg (A := ℤ) (B := AA m H) (C := BB m) Algebra.FiniteType.out hfin.1
    Subtype.val_injective
  exact (Subalgebra.fg_top _).mp this

end
end CDB
