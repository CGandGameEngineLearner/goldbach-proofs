
import Conjectures.Langlands.GlobalAutomorphicTraceEndoscopyRankinSelberg.TateFourier.Residues
import Mathlib.Algebra.Group.AddChar
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Ring


/-!
# Primitive characters and the finite Gauss sum

For the positive Fourier kernel and a test function twisted by `χ`, the
coefficient on the dual side uses the inverse character on residue units.
-/

noncomputable section
open scoped Classical

namespace LFInfra.TateFourier

variable {F : Type*} [Field F]

/-- Exact positive conductor. At level one the witness is an arbitrary unit
where the character is nontrivial. -/
structure Primitive (B : ℤ → AddSubgroup F) (U : Set F) (χ : F →*₀ ℂ) (c : ℤ) : Prop where
  pos : 1 ≤ c
  congr : ∀ x ∈ U, ∀ y ∈ U, x - y ∈ B c → χ x = χ y
  witness : ∃ w ∈ U, w - 1 ∈ B (c - 1) ∧ χ w ≠ 1

/-- Gauss sum with frequency `z` on representatives of residue units. -/
def gauss (R : Finset F) (χ : F →*₀ ℂ) (ψ : AddChar F ℂ) (z : F) : ℂ :=
  ∑ a ∈ R, (χ a)⁻¹ * ψ (a * z)

variable {B : ℤ → AddSubgroup F} {U : Set F} {χ : F →*₀ ℂ} {ψ : AddChar F ℂ}
  {c : ℤ} {R : Finset F} {p z w : F}

namespace Residues

/-- Multiplication by a unit permutes the classes, whatever the chosen section. -/
theorem sum_mul_unit (hr : Residues B U c R)
    (hU : ∀ x ∈ U, x ∈ B 0) (hMul : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U)
    (hInv : ∀ x ∈ U, x⁻¹ ∈ U) (h0 : (0 : F) ∉ U)
    (hB : ∀ {i j : ℤ} {x y : F}, x ∈ B i → y ∈ B j → x * y ∈ B (i + j))
    (hw : w ∈ U) (f : F → ℂ)
    (hf : ∀ x ∈ U, ∀ y ∈ U, x - y ∈ B c → f x = f y) :
    ∑ a ∈ R, f (w * a) = ∑ a ∈ R, f a := by
  have hw0 : w ≠ 0 := fun e => h0 (e ▸ hw)
  have hwu := hInv w hw
  have hstable (u : F) (hu : u ∈ U) {x : F} (hx : x ∈ B c) : u * x ∈ B c := by
    simpa only [zero_add] using hB (hU u hu) hx
  choose i hi hi' using fun a ha => hr.cover _ (hMul w hw a (hr.unit a ha))
  choose j hj hj' using fun a ha => hr.cover _ (hMul _ hwu a (hr.unit a ha))
  refine Finset.sum_bij' i j hi hj ?_ ?_ ?_
  · intro a ha
    apply hr.uniq _ (hj _ (hi a ha)) _ ha
    have h := hstable w⁻¹ hwu (hi' a ha)
    rw [mul_sub, inv_mul_cancel_left₀ hw0] at h
    have he := (B c).add_mem h (hj' _ (hi a ha))
    rw [sub_add_sub_cancel] at he
    simpa only [neg_sub] using (B c).neg_mem he
  · intro a ha
    apply hr.uniq _ (hi _ (hj a ha)) _ ha
    have h := hstable w hw (hj' a ha)
    rw [mul_sub, mul_inv_cancel_left₀ hw0] at h
    have he := (B c).add_mem h (hi' _ (hj a ha))
    rw [sub_add_sub_cancel] at he
    simpa only [neg_sub] using (B c).neg_mem he
  · intro a ha
    exact hf _ (hMul w hw a (hr.unit a ha)) _ (hr.unit _ (hi a ha)) (hi' a ha)

theorem gauss_mul_unit (hr : Residues B U c R) (hχ : Primitive B U χ c)
    (hU : ∀ x ∈ U, x ∈ B 0) (hMul : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U)
    (hInv : ∀ x ∈ U, x⁻¹ ∈ U) (h0 : (0 : F) ∉ U)
    (hB : ∀ {i j : ℤ} {x y : F}, x ∈ B i → y ∈ B j → x * y ∈ B (i + j))
    (hψ : ∀ x ∈ B 0, ψ x = 1) (hw : w ∈ U) (hz : z ∈ B (-c)) :
    gauss R χ ψ (w * z) = χ w * gauss R χ ψ z := by
  have hn : χ w ≠ 0 := (map_ne_zero χ).mpr (fun e => h0 (e ▸ hw))
  have hf : ∀ x ∈ U, ∀ y ∈ U, x - y ∈ B c →
      (χ x)⁻¹ * ψ (x * z) = (χ y)⁻¹ * ψ (y * z) := by
    intro x hx y hy hxy
    have hm : (x - y) * z ∈ B 0 := by simpa only [add_neg_cancel] using hB hxy hz
    have he : ψ (x * z) = ψ (y * z) := by
      rw [show x * z = (x - y) * z + y * z by ring, ψ.map_add_eq_mul, hψ _ hm, one_mul]
    rw [hχ.congr _ hx _ hy hxy, he]
  unfold gauss
  rw [← hr.sum_mul_unit hU hMul hInv h0 hB hw (fun a => (χ a)⁻¹ * ψ (a * z)) hf,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [map_mul χ, mul_inv_rev, ← mul_assoc (χ w), mul_left_comm (χ w), mul_inv_cancel₀ hn,
    mul_one, mul_comm w a, mul_assoc]

/-- At a frequency strictly below the conductor the stabilizer of the additive
phase contains a unit on which the multiplicative character is nontrivial. -/
theorem gauss_vanish (hr : Residues B U c R) (hχ : Primitive B U χ c)
    (hU : ∀ x ∈ U, x ∈ B 0) (hMul : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U)
    (hInv : ∀ x ∈ U, x⁻¹ ∈ U) (h0 : (0 : F) ∉ U)
    (hB : ∀ {i j : ℤ} {x y : F}, x ∈ B i → y ∈ B j → x * y ∈ B (i + j))
    (hψ : ∀ x ∈ B 0, ψ x = 1) (hz : z ∈ B (-c)) (hz' : z ∈ B (-c + 1)) :
    gauss R χ ψ z = 0 := by
  obtain ⟨w, hw, hw', hne⟩ := hχ.witness
  have hphase : gauss R χ ψ (w * z) = gauss R χ ψ z := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have hm : a * ((w - 1) * z) ∈ B 0 := by
      simpa only [show (c - 1) + (-c + 1) = 0 by ring, zero_add]
        using hB (hU _ (hr.unit _ ha)) (hB hw' hz')
    rw [show a * (w * z) = a * ((w - 1) * z) + a * z by ring,
      ψ.map_add_eq_mul, hψ _ hm, one_mul]
  rw [hr.gauss_mul_unit hχ hU hMul hInv h0 hB hψ hw hz] at hphase
  by_contra hn
  exact hne ((mul_eq_right₀ hn).mp hphase)

/-- Evaluation of the finite Gauss sum on the entire support of the dual ball. -/
theorem gauss_eval (hr : Residues B U c R) (hχ : Primitive B U χ c)
    (hU : ∀ x ∈ U, x ∈ B 0) (hMul : ∀ x ∈ U, ∀ y ∈ U, x * y ∈ U)
    (hInv : ∀ x ∈ U, x⁻¹ ∈ U) (h0 : (0 : F) ∉ U)
    (hB : ∀ {i j : ℤ} {x y : F}, x ∈ B i → y ∈ B j → x * y ∈ B (i + j))
    (hψ : ∀ x ∈ B 0, ψ x = 1) (hp : p ≠ 0) (hpc : p ^ (-c) ∈ B (-c))
    (hz : z ∈ B (-c)) (hu : z ∉ B (-c + 1) → p ^ c * z ∈ U) :
    gauss R χ ψ z = if z ∈ B (-c + 1) then 0 else
      χ (p ^ c * z) * gauss R χ ψ (p ^ (-c)) := by
  split
  · exact hr.gauss_vanish hχ hU hMul hInv h0 hB hψ hz (by assumption)
  · rename_i hn
    rw [← hr.gauss_mul_unit hχ hU hMul hInv h0 hB hψ (hu hn) hpc,
      zpow_neg, mul_comm (p ^ c) z, mul_assoc, mul_inv_cancel₀ (zpow_ne_zero c hp), mul_one]

end Residues
end LFInfra.TateFourier
