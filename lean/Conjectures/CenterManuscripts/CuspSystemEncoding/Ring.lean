import Mathlib
import Conjectures.CenterManuscripts.CuspSystemEncoding.Quad

/-! The subalgebra A'' of B: elements whose second-order jet is a constant plus J^2 w, w in W. -/

open Polynomial

namespace CSE
noncomputable section

variable (m : ℕ) (H : Finset (MvPolynomial (Fin (m + 1)) ℤ))

def WW (w : ℚ[X]) : Prop := w.natDegree < dd m ∧ ∀ h ∈ H, lam h w = 0

theorem WW_zero : WW m H 0 :=
  ⟨by rw [natDegree_zero]; exact dd_pos m, fun h _ => lam_zero h⟩

theorem WW_comb (a b : ℚ) (v w : ℚ[X]) (hv : WW m H v) (hw : WW m H w) :
    WW m H (C a * v + C b * w) :=
  ⟨(natDegree_add_le _ _).trans_lt (max_lt ((natDegree_C_mul_le _ _).trans_lt hv.1)
      ((natDegree_C_mul_le _ _).trans_lt hw.1)),
    fun h hh => by rw [lam_add, lam_smul, lam_smul, hv.2 h hh, hw.2 h hh]; ring⟩

def good (z : Q3 m) : Prop :=
  ∃ γ : ℚ, ∃ w, WW m H w ∧ z = algebraMap ℚ (Q3 m) γ + jj3 m ^ 2 * mk3 m w

theorem jj3_four : jj3 m ^ 4 = 0 := by
  rw [show 4 = 3 + 1 by rfl, pow_succ, jj3_cube, zero_mul]

theorem mk3_C (a : ℚ) : mk3 m (C a) = algebraMap ℚ (Q3 m) a := rfl

theorem good_mul {a b : BB m} (ha : good m H (phi3 m a)) (hb : good m H (phi3 m b)) :
    good m H (phi3 m (a * b)) := by
  obtain ⟨γ, w, hw, ha⟩ := ha
  obtain ⟨γ', w', hw', hb⟩ := hb
  refine ⟨γ * γ', C γ * w' + C γ' * w, WW_comb m H _ _ _ _ hw' hw, ?_⟩
  rw [map_mul, ha, hb]
  simp only [map_add, map_mul, mk3_C]
  linear_combination (mk3 m w * mk3 m w') * jj3_four m

theorem good_add {a b : BB m} (ha : good m H (phi3 m a)) (hb : good m H (phi3 m b)) :
    good m H (phi3 m (a + b)) := by
  obtain ⟨γ, w, hw, ha⟩ := ha
  obtain ⟨γ', w', hw', hb⟩ := hb
  refine ⟨γ + γ', C 1 * w + C 1 * w', WW_comb m H _ _ _ _ hw hw', ?_⟩
  rw [map_add, ha, hb, C_1, one_mul, one_mul]
  simp only [map_add]
  ring

theorem good_alg (r : ℤ) : good m H (phi3 m (algebraMap ℤ (BB m) r)) := by
  refine ⟨r, 0, WW_zero m H, ?_⟩
  simp

def AA : Subalgebra ℤ (BB m) :=
  { carrier := {z | good m H (phi3 m z)}, mul_mem' := fun ha hb => good_mul m H ha hb,
    algebraMap_mem' := fun r => good_alg m H r, add_mem' := fun ha hb => good_add m H ha hb }

theorem mem_AA (z : BB m) : z ∈ AA m H ↔ good m H (phi3 m z) := Iff.rfl

theorem const_mem (z : BB m) (γ : ℚ) (h : phi3 m z = algebraMap ℚ (Q3 m) γ) : z ∈ AA m H :=
  ⟨γ, 0, WW_zero m H, by rw [h, map_zero, mul_zero, add_zero]⟩

theorem ker_mem (z : BB m) (h : phi3 m z = 0) : z ∈ AA m H :=
  const_mem m H z 0 (by rw [h, map_zero])

theorem b3_JJ : b3 m (JJ m) = jj3 m := by
  simp [b3, sub_JJ, jj3]

/-- an element of Z[S] with jet 1/219 -/
def RR : ℤ[X] := X * TT ^ (dd m - 1)

theorem TT_dd : TT ^ dd m = 219 * RR m := by
  have h := dd_pos m
  rw [RR, ← mul_assoc, show (219 : ℤ[X]) * X = TT by simp [TT, map_ofNat], ← pow_succ']
  congr 1; omega

def P219 : ℤ[X] :=
  -1797470 - 119 * (3 * 149 ^ 2 * RR m + 3 * 149 * 219 * RR m ^ 2 + 219 ^ 2 * RR m ^ 3)

theorem P219_eq : 219 * P219 m = 1 - 119 * JJ m ^ 3 := by
  rw [P219, JJ, TT_dd, map_ofNat]; ring

theorem inv219 (y : Q3 m) (h : (219 : Q3 m) * y = 1) : y = algebraMap ℚ (Q3 m) (1 / 219) := by
  calc y = algebraMap ℚ (Q3 m) (1 / 219) * (219 * y) := by
        rw [← mul_assoc, ← map_ofNat (algebraMap ℚ (Q3 m)) 219, ← map_mul]; norm_num
    _ = _ := by rw [h, mul_one]

def h219 : BB m := algebraMap ℤ[X] (BB m) (P219 m)

theorem phi3_h219 : phi3 m (h219 m) = algebraMap ℚ (Q3 m) (1 / 219) := by
  apply inv219
  rw [h219, phi3_alg, ← map_ofNat (b3 m) 219, ← map_mul, P219_eq, map_sub, map_mul, map_pow,
    b3_JJ, jj3_cube]
  simp

theorem h219_mem : h219 m ∈ AA m H := const_mem m H _ _ (phi3_h219 m)

/-- an element of B with jet 1/2 -/
def h2 : BB m :=
  (4 + 6 * algebraMap ℤ[X] (BB m) (JJ m) + 3 * algebraMap ℤ[X] (BB m) (JJ m) ^ 2) *
    ((gU m)⁻¹ : (BB m)ˣ) ^ 3

theorem phi3_gU : phi3 m (gU m : BB m) = 2 + jj3 m := by
  rw [gU_coe, phi3_alg, b3_gg]

theorem phi3_h2 : phi3 m (h2 m) = algebraMap ℚ (Q3 m) (1 / 2) := by
  set v := phi3 m (((gU m)⁻¹ : (BB m)ˣ) : BB m)
  set t := algebraMap ℚ (Q3 m) (1 / 2)
  have hv : (2 + jj3 m) * v = 1 := by
    rw [← phi3_gU, ← map_mul, Units.mul_inv, map_one]
  have ht : 2 * t = 1 := by
    rw [← map_ofNat (algebraMap ℚ (Q3 m)) 2, ← map_mul]; norm_num
  have hj := jj3_cube m
  rw [h2, map_mul, map_pow, map_add, map_add, map_mul, map_mul, map_pow, phi3_alg, b3_JJ]
  simp only [map_ofNat]
  linear_combination t * (((2 + jj3 m) * v) ^ 2 + (2 + jj3 m) * v + 1) * hv - t * v ^ 3 * hj -
    (4 + 6 * jj3 m + 3 * jj3 m ^ 2) * v ^ 3 * ht

theorem h2_mem : h2 m ∈ AA m H := const_mem m H _ _ (phi3_h2 m)

end
end CSE
