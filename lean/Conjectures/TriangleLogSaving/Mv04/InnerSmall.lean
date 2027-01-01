import Conjectures.TriangleLogSaving.Mv04.InnerHigh

/- SPDX-License-Identifier: Apache-2.0
   The conductor count and totient grouping adapt
   Conjectures.TriangleLogSaving.Mv08.Middle in CGandGameEngineLearner/goldbach-proofs.
-/
noncomputable section
namespace MVFour.Inn
open Finset Filter OAI.LargePrimeGaps
open scoped Classical

variable {M N X Q : ℕ} (a : Fin M → ℂ) (b : Fin N → ℂ) (t : Fin M → ℕ)

private lemma small_count {q : ℕ} (hq : 0 < q) (Y : ℝ) :
    (∑ χ : DirichletCharacter ℂ q, if (χ.conductor : ℝ) ≤ Y then (1:ℝ) else 0) ≤
      ∑ d ∈ q.divisors, if (d:ℝ) ≤ Y then (d.totient:ℝ) else 0 := by
  let i : DirichletCharacter ℂ q → Sigma (DirichletCharacter ℂ) :=
    fun χ => ⟨χ.conductor,χ.primitiveCharacter⟩
  let lift : Sigma (DirichletCharacter ℂ) → DirichletCharacter ℂ q :=
    fun p => if h : p.1 ∣ q then DirichletCharacter.changeLevel h p.2 else 1
  have hleft (χ : DirichletCharacter ℂ q) : lift (i χ) = χ := by
    dsimp [lift,i]
    rw [dite_eq_left χ.conductor_dvd_level, DirichletCharacter.changeLevel_primitiveCharacter]
  have hi : Function.Injective i := by
    intro χ ψ h
    simpa only [hleft] using congrArg lift h
  let S := q.divisors.sigma (fun d => (univ : Finset (DirichletCharacter ℂ d)))
  have hsub : univ.image i ⊆ S := by
    intro p hp
    obtain ⟨χ, _, rfl⟩ := mem_image.mp hp
    exact mem_sigma.mpr ⟨Nat.mem_divisors.mpr ⟨χ.conductor_dvd_level,hq.ne'⟩, mem_univ _⟩
  calc
    _ = ∑ p ∈ univ.image i, if (p.1:ℝ) ≤ Y then (1:ℝ) else 0 := by
      rw [sum_image hi.injOn]
    _ ≤ ∑ p ∈ S, if (p.1:ℝ) ≤ Y then (1:ℝ) else 0 :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by split <;> positivity)
    _ = _ := by
      rw [sum_sigma]
      refine sum_congr rfl fun d hd => ?_
      have : NeZero d := ⟨(Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 hq).ne'⟩
      have hcard : Fintype.card (DirichletCharacter ℂ d) = d.totient := by
        simpa only [Nat.card_eq_fintype_card] using
          DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
      by_cases h : (d:ℝ) ≤ Y <;> simp [h,hcard]

lemma small_bound_of_uniform {s : Finset ℕ} (hs : s ⊆ Icc 1 Q) {B Y : ℝ} (hB : 0 ≤ B) (hY : 0 ≤ Y)
    (hu : ∀ q ∈ s, ∀ χ : DirichletCharacter ℂ q, χ.conductor ≠ 1 → (χ.conductor : ℝ) ≤ Y →
      ‖triangularCharacterSum a b t χ‖ ≤ B) :
    (∑ q ∈ s, mass a b t (fun d => d ≠ 1 ∧ (d:ℝ) ≤ Y) q) ≤
      B * (Y * (harmonic Q:ℝ)^2) := by
  let f := fun d : ℕ => if (d:ℝ) ≤ Y then (d.totient:ℝ) else 0
  have hf (d : ℕ) : 0 ≤ f d := by unfold f; split <;> positivity
  have hbudget : (∑ d ∈ Icc 1 Q, f d / (d.totient:ℝ)) ≤ Y := by
    let S := (Icc 1 Q).filter (fun d : ℕ => (d:ℝ) ≤ Y)
    have hsub : S ⊆ Icc 1 ⌊Y⌋₊ := by
      intro d hd
      obtain ⟨hd',h⟩ := mem_filter.mp hd
      exact mem_Icc.mpr ⟨(mem_Icc.mp hd').1, Nat.le_floor h⟩
    calc
      _ = ∑ _ ∈ S, (1:ℝ) := by
        rw [sum_filter]
        refine sum_congr rfl fun d hd => ?_
        have hp : 0 < (d.totient:ℝ) := by
          exact_mod_cast Nat.totient_pos.mpr (mem_Icc.mp hd).1
        unfold f
        split <;> simp [hp.ne']
      _ ≤ ∑ _ ∈ Icc 1 ⌊Y⌋₊, (1:ℝ) :=
        sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => zero_le_one)
      _ ≤ Y := by simpa using Nat.floor_le hY
  calc
    _ ≤ B * ∑ q ∈ s, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ) := by
      rw [mul_sum]
      refine sum_le_sum fun q hq => ?_
      unfold mass
      rw [← mul_div_assoc]
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (small_count (mem_Icc.mp (hs hq)).1 Y) hB)
      rw [mul_sum]
      refine sum_le_sum fun χ _ => ?_
      by_cases h : (χ.conductor:ℝ) ≤ Y
      · by_cases h1 : χ.conductor ≠ 1
        · simpa [h, h1] using hu q hq χ h1 h
        · simp [h, h1, hB]
      · simp [h]
    _ ≤ B * ∑ q ∈ Icc 1 Q, (∑ d ∈ q.divisors, f d) / (q.totient : ℝ) :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hs
        (fun q _ _ => div_nonneg (sum_nonneg fun d _ => hf d) (Nat.cast_nonneg _))) hB
    _ ≤ _ := mul_le_mul_of_nonneg_left ((reciprocal_totient_divisor_sum_le f hf Q).trans
      (mul_le_mul_of_nonneg_right hbudget (sq_nonneg _))) hB

end MVFour.Inn
