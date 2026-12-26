import Mathlib
import Conjectures.CenterManuscripts.FieldPrimaryRank.Height

namespace PRank
noncomputable section
open scoped nonZeroDivisors
open NumberField IsDedekindDomain FractionalIdeal Polynomial Module

/-- Bound for the coefficients of the minimal polynomial of a reduced representative. -/
def coeffBound (n m s D : ℕ) := (heightBound n m s D + 1)^n * 2^n

lemma heightBound_mono {m s n n' D D' : ℕ} (hs : 0 < s) (hn : n ≤ n') (hd : D ≤ D') :
    heightBound n m s D ≤ heightBound n' m s D' := by
  unfold heightBound
  gcongr

lemma bounded_minpoly {M : Type} [Field M] [NumberField M] {n B : ℕ}
    (hn : finrank ℚ M ≤ n) {a : M} (ha : IsIntegral ℤ a)
    (h : ∀ σ : M →+* ℂ, ‖σ a‖ ≤ (B:ℝ)) :
    (minpoly ℤ a).natDegree ≤ n ∧
    ∀ i, ((minpoly ℤ a).coeff i).natAbs ≤ (B+1)^n * 2^n := by
  have hq := minpoly.isIntegrallyClosed_eq_field_fractions' ℚ ha
  have hm := minpoly.monic ha
  have hd : (minpoly ℤ a).natDegree ≤ n := by
    rw [← hm.natDegree_map (algebraMap ℤ ℚ),← hq]
    exact (minpoly.natDegree_le a).trans hn
  have roots (z : ℂ) (hz : z ∈ (minpoly ℤ a).aroots ℂ) : ‖z‖ ≤ (B:ℝ) := by
    have he : aeval z (minpoly ℚ a) = 0 := by
      rw [hq,aeval_map_algebraMap ℚ]
      exact (mem_aroots.mp hz).2
    obtain ⟨σ,rfl⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
      (fun x => ⟨IsIntegral.of_finite ℚ x,IsAlgClosed.splits _⟩) he
    exact h σ.toRingHom
  refine ⟨hd,fun i => ?_⟩
  have hb := coeff_bdd_of_roots_le (algebraMap ℤ ℂ) hm (IsAlgClosed.splits _) hd roots i
  rw [coeff_map,algebraMap_int_eq,Int.coe_castRingHom,Complex.norm_intCast,← Int.cast_abs,
      ← Int.natCast_natAbs,Int.cast_natCast] at hb
  apply (Nat.cast_le (α:=ℝ)).mp
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
  exact hb.trans (mul_le_mul (pow_le_pow_left₀ (by positivity)
    (max_le (le_add_of_nonneg_right zero_le_one) (le_add_of_nonneg_left (Nat.cast_nonneg _))) _)
    (by exact_mod_cast Nat.choose_le_two_pow n (n/2)) (by positivity) (by positivity))

variable {K F : Type} [Field K] [Field F] [Algebra K F]

def Roots (H : IntermediateField K F) (m n B : ℕ) : Prop :=
  ∀ P : ℤ[X], P.Monic → P.natDegree ≤ n → (∀ i, (P.coeff i).natAbs ≤ B) →
    ∀ w : F, aeval (w^m) P = 0 → w ∈ H

lemma Roots.power {H M : IntermediateField K F} [NumberField M]
    {m n s D : ℕ} (h : Roots H m n (coeffBound n m s D))
    (hm : 0 < m) (hs : 0 < s) (hn : finrank ℚ M ≤ n) (hD : (discr M).natAbs ≤ D)
    (hMH : M ≤ H) (a : Mˣ)
    (ha : ∀ p : HeightOneSpectrum (𝓞 M), (s : 𝓞 M) ∉ p.asIdeal →
      (m:ℤ) ∣ count M p (spanSingleton (𝓞 M)⁰ (a:M)))
    {w : F} (hw : w^m = algebraMap M F (a:M)) : w ∈ H := by
  obtain ⟨b,hi,hb⟩ := height m s hm hs a ha
  let c := (a:M)*(b:M)^m
  have hc (σ : M →+* ℂ) : ‖σ c‖ ≤ (heightBound n m s D:ℝ) :=
    (hb σ).trans (Nat.cast_le.mpr (heightBound_mono hs hn hD))
  obtain ⟨hd,hcoef⟩ := bounded_minpoly hn hi hc
  have hwb : w * algebraMap M F (b:M) ∈ H := by
    apply h _ (minpoly.monic hi) hd hcoef
    rw [mul_pow,hw,← map_pow,← map_mul,aeval_algebraMap_apply F,minpoly.aeval,map_zero]
  have hbi : algebraMap M F (b:M) ∈ H := hMH (b:M).property
  simpa using H.div_mem hwb hbi

end
end PRank
