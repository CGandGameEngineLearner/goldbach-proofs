import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation
import Mathlib.RingTheory.Valuation.LocalSubring

namespace Conjectures.CenterManuscripts.PlaneHighAux

open IsDedekindDomain

variable (A : Type*) [CommRing A] {M : Type*} [Field M] [Algebra A M]

def clearIdeal (x : M) : Ideal A :=
  { add_mem' := by
      rintro d e ⟨m, hm⟩ ⟨n, hn⟩
      exact ⟨m + n, by rw [map_add, mul_add, hm, hn, map_add]⟩
    carrier := {d | ∃ n : A, x * algebraMap A M d = algebraMap A M n}
    zero_mem' := ⟨0, by simp⟩
    smul_mem' := by
      rintro a d ⟨m, hm⟩
      exact ⟨a * m, by rw [smul_eq_mul, map_mul, mul_left_comm, hm, map_mul]⟩ }

variable [IsDedekindDomain A] [IsFractionRing A M]

theorem clearIdeal_sup (hA : ¬IsField A) (x : M) :
    clearIdeal A x ⊔ clearIdeal A x⁻¹ = ⊤ := by
  by_contra hne
  obtain ⟨v, hv⟩ := (HeightOneSpectrum.ideal_ne_top_iff_exists hA _).mp hne
  obtain ⟨n, d, he | he⟩ := v.exists_primeCompl_mul_eq_or_mul_eq x
  · exact d.prop (hv ((show clearIdeal A x ≤ clearIdeal A x ⊔ clearIdeal A x⁻¹ from le_sup_left) ⟨n, he⟩))
  · by_cases hx : x = 0
    · exact d.prop (hv ((show clearIdeal A x ≤ clearIdeal A x ⊔ clearIdeal A x⁻¹ from le_sup_left) ⟨0, by simp [hx]⟩))
    · have hd : d.val ∈ clearIdeal A x⁻¹ :=
        ⟨n, by rw [← he, inv_mul_cancel_left₀ hx]⟩
      exact d.prop (hv ((show clearIdeal A x⁻¹ ≤ clearIdeal A x ⊔ clearIdeal A x⁻¹ from
        le_sup_right) hd))

theorem clear_pair (hA : ¬IsField A) (x : M) :
    ∃ c d a b : A, c + d = 1 ∧
      x * algebraMap A M c = algebraMap A M a ∧
      x⁻¹ * algebraMap A M d = algebraMap A M b := by
  have h : (1 : A) ∈ clearIdeal A x ⊔ clearIdeal A x⁻¹ := by
    rw [clearIdeal_sup A hA]
    exact Submodule.mem_top
  obtain ⟨c, ⟨a, ha⟩, d, ⟨b, hb⟩, he⟩ := Submodule.mem_sup.mp h
  exact ⟨c, d, a, b, he, ha, hb⟩

def finiteRegular (t z : M) : Prop :=
  ∀ V : ValuationSubring M, (∀ a : A, algebraMap A M a ∈ V) → t ∈ V → z ∈ V

theorem split_finite (hA : ¬IsField A) {t z : M} (ht : t ≠ 0) (n : ℕ)
    (h₀ : finiteRegular A t (t ^ n * z))
    (h₁ : finiteRegular A t⁻¹ ((t ^ n)⁻¹ * z)) :
    ∃ a b : M, finiteRegular A t a ∧ finiteRegular A t⁻¹ b ∧ z = a + b := by
  obtain ⟨c, d, r, s, hcd, hc, hd⟩ := clear_pair A hA (t ^ n)
  have hn := pow_ne_zero n ht
  refine ⟨algebraMap A M d * z, algebraMap A M c * z, ?_, ?_, ?_⟩
  · intro V hV htV
    have he : algebraMap A M d * z = algebraMap A M s * (t ^ n * z) := by
      rw [← hd, ← mul_assoc, mul_right_comm (t ^ n)⁻¹ _ (t ^ n), inv_mul_cancel₀ hn, one_mul]
    rw [he]
    exact V.mul_mem _ _ (hV s) (h₀ V hV htV)
  · intro V hV htV
    have he : algebraMap A M c * z = algebraMap A M r * ((t ^ n)⁻¹ * z) := by
      rw [← hc, ← mul_assoc, mul_right_comm (t ^ n) _ (t ^ n)⁻¹, mul_inv_cancel₀ hn, one_mul]
    rw [he]
    exact V.mul_mem _ _ (hV r) (h₁ V hV htV)
  · rw [← add_mul, add_comm, ← map_add, hcd, map_one, one_mul]

end Conjectures.CenterManuscripts.PlaneHighAux
