import Mathlib
import Conjectures.CenterManuscripts.CuspOddFieldFibres.Jets

/-! The subring A_Loc of Loc cut out by the second order jet condition. -/

open Polynomial NumberField

namespace COF
noncomputable section

variable (K : Type*) [Field K] [NumberField K] (m : ℕ)

/-- exponent of a monomial in the T-variable -/
def ex (σ : Fin (m + 1) →₀ ℕ) : ℕ := ∑ i, σ i * 3 ^ i.val

/-- normalising constant of a monomial of degree at most two -/
def csig (σ : Fin (m + 1) →₀ ℕ) : ℤ := by
  classical
  exact if ∑ i, σ i = 0 then 1 else if ∑ i, σ i = 1 then 8 else if ∃ i, σ i = 2 then 16 else 32

/-- the linear functional attached to an integer polynomial -/
def lamL (h : MvPolynomial (Fin (m + 1)) ℤ) : K[X] →ₗ[K] K :=
  ∑ σ ∈ h.support, ((h.coeff σ : K) / ((csig m σ : K) * 219 ^ ex m σ)) • lcoeff K (ex m σ)

theorem lamL_apply (h : MvPolynomial (Fin (m + 1)) ℤ) (w : K[X]) :
    lamL K m h w = ∑ σ ∈ h.support,
      (h.coeff σ : K) / ((csig m σ : K) * 219 ^ ex m σ) * w.coeff (ex m σ) := by
  simp [lamL]

/-- the space W -/
def WK (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) : Submodule K K[X] where
  carrier := {w | w.natDegree < dd m ∧ ∀ h ∈ H, lamL K m h w = 0}; add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨lt_of_le_of_lt (natDegree_add_le a b) (max_lt ha hb), fun h hh => ?_⟩
    rw [map_add, ha' h hh, hb' h hh, add_zero]
  zero_mem' := ⟨by simp; exact dd_pos m, fun h _ => map_zero _⟩
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨lt_of_le_of_lt (natDegree_smul_le c a) ha, fun h hh => ?_⟩
    rw [map_smul, ha' h hh, smul_zero]

theorem mem_WK (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (w : K[X]) :
    w ∈ WK K m H ↔ w.natDegree < dd m ∧ ∀ h ∈ H, lamL K m h w = 0 := Iff.rfl

theorem pi3_smul (c : K) (w : K[X]) : pi3 K m (c • w) = cst K m c * pi3 K m w := by
  rw [smul_eq_C_mul, map_mul]; rfl

/-- the subring A_Loc -/
def ALoc (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) : Subalgebra ℤ (Loc K m) where
  carrier := {z | ∃ γ : K, ∃ w ∈ WK K m H, psi K m z = cst K m γ + jj K m ^ 2 * pi3 K m w}; add_mem' := by
    rintro a b ⟨γ, w, hw, ha⟩ ⟨γ', w', hw', hb⟩
    refine ⟨γ + γ', w + w', (WK K m H).add_mem hw hw', ?_⟩
    rw [map_add, ha, hb, map_add, cst, cst, cst, C_add, map_add]; ring
  mul_mem' := by
    rintro a b ⟨γ, w, hw, ha⟩ ⟨γ', w', hw', hb⟩
    refine ⟨γ * γ', γ • w' + γ' • w, (WK K m H).add_mem ((WK K m H).smul_mem _ hw')
      ((WK K m H).smul_mem _ hw), ?_⟩
    rw [map_mul, ha, hb, map_add, pi3_smul, pi3_smul, cst_mul]
    have h4 := jj_pow (K := K) (m := m) 4 (by norm_num)
    linear_combination (pi3 K m w * pi3 K m w') * h4
  algebraMap_mem' := by
    intro r
    refine ⟨r, 0, (WK K m H).zero_mem, ?_⟩
    simp [cst]

variable {K m}

theorem mem_ALoc (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (z : Loc K m) :
    z ∈ ALoc K m H ↔ ∃ γ : K, ∃ w ∈ WK K m H, psi K m z = cst K m γ + jj K m ^ 2 * pi3 K m w :=
  Iff.rfl

theorem ker_mem (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (z : Loc K m) (hz : psi K m z = 0) :
    z ∈ ALoc K m H :=
  ⟨0, 0, (WK K m H).zero_mem, by rw [hz]; simp [cst]⟩

theorem cst_mem (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (z : Loc K m) (γ : K)
    (hz : psi K m z = cst K m γ) : z ∈ ALoc K m H :=
  ⟨γ, 0, (WK K m H).zero_mem, by rw [hz]; simp⟩

theorem psi_C (c : 𝓞 K) : psi K m (algebraMap (𝓞 K)[X] (Loc K m) (C c)) = cst K m (c : K) := by
  rw [psi_alg]; simp [toKX, cst]

theorem const_mem (H : Finset (MvPolynomial (Fin (m + 1)) ℤ)) (c : 𝓞 K) :
    algebraMap (𝓞 K)[X] (Loc K m) (C c) ∈ ALoc K m H :=
  cst_mem H _ _ (psi_C c)

end
end COF
