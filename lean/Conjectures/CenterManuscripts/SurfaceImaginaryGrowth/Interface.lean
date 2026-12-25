import Mathlib
import Conjectures.CenterManuscripts.SurfaceImaginaryGrowth.Assemble

/-! The interface between the concrete surface (steps S1, S2, S4 of PLAN.md) and the count.
`CountData ω Zs j` collects the structure facts at fixed e, b for the zero set Zs over the order
Z + Z ω: finitely many minimal polynomial families of maximal degree j, every other zero in the
box of size H has first coordinate of squared norm at most Cα H^α, and every fibre of the box has at
most Cβ H^β points, with α + β < 2/j. `count_of_data` turns it into the asymptotic of
conjunct (2) of the task with d = j. -/

namespace SurfaceImaginaryGrowth

open Filter Topology Polynomial

/-- Membership in the order Z + Z ω. -/
def InL (ω z : ℂ) : Prop := ∃ x y : ℤ, z = x + y * ω

lemma small_of_pows (j : ℕ) (α β : ℝ) (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β)
    (hαβ : α + β < 2 / (j : ℝ)) (A B : ℝ) (hA : 0 ≤ A) (L M : ℕ → ℝ)
    (hL : ∀ H : ℕ, 1 ≤ H → L H ^ 2 ≤ A * (H : ℝ) ^ α)
    (hM : ∀ H : ℕ, 1 ≤ H → M H ≤ B * (H : ℝ) ^ β) (hM0 : ∀ H, 0 ≤ M H) :
    Tendsto (fun H : ℕ => (L H ^ 2 + 1) * M H / (H : ℝ) ^ (2 / (j : ℝ))) atTop (𝓝 0) := by
  set δ := 2 / (j : ℝ) - α - β with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hB : 0 ≤ B := by
    have := (hM0 1).trans (hM 1 le_rfl)
    simpa using this
  have hg : Tendsto (fun x : ℝ => (A + 1) * B * (x ^ δ)⁻¹) atTop (𝓝 ((A + 1) * B * 0)) :=
    ((tendsto_rpow_atTop hδ0).inv_tendsto_atTop).const_mul _
  rw [mul_zero] at hg
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hg.comp tendsto_natCast_atTop_atTop) ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with H hH
    exact div_nonneg (mul_nonneg (by positivity) (hM0 H))
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  · filter_upwards [eventually_ge_atTop 1] with H hH
    simp only [Function.comp_apply]
    have hH1 : (1 : ℝ) ≤ H := by exact_mod_cast hH
    have hH0 : (0 : ℝ) < H := by linarith
    have hHa : 1 ≤ (H : ℝ) ^ α := Real.one_le_rpow hH1 hα0
    have hHb : 0 < (H : ℝ) ^ β := Real.rpow_pos_of_pos hH0 _
    have hHd : 0 < (H : ℝ) ^ δ := Real.rpow_pos_of_pos hH0 _
    have hsplit : (H : ℝ) ^ (2 / (j : ℝ)) = (H : ℝ) ^ α * (H : ℝ) ^ β * (H : ℝ) ^ δ := by
      rw [← Real.rpow_add hH0, ← Real.rpow_add hH0, hδ]
      ring_nf
    rw [hsplit, div_le_iff₀ (by positivity)]
    have h1 : L H ^ 2 + 1 ≤ (A + 1) * (H : ℝ) ^ α := by nlinarith [hL H hH]
    have h2 := hM H hH
    have hd' := hHd.ne'
    calc (L H ^ 2 + 1) * M H ≤ ((A + 1) * (H : ℝ) ^ α) * (B * (H : ℝ) ^ β) :=
          mul_le_mul h1 h2 (hM0 H) (by positivity)
      _ = (A + 1) * B * ((H : ℝ) ^ δ)⁻¹ * ((H : ℝ) ^ α * (H : ℝ) ^ β * (H : ℝ) ^ δ) := by
          field_simp

/-- The structure facts needed for the count, at fixed e and b. -/
def CountData (ω : ℂ) (Zs : Set (Fin 4 → ℂ)) (j : ℕ) : Prop :=
  ∃ Us : Finset (Fin 4 → ℂ[X]), Us.Nonempty ∧
    (∀ p ∈ Us, p 0 = X ∧ (∀ i, (p i).natDegree ≤ j) ∧ (∃ i, (p i).coeff j ≠ 0) ∧
      ∀ t, InL ω t → (fun i => (p i).eval t) ∈ Zs ∧ ∀ i, InL ω ((p i).eval t)) ∧
    ∃ α β Cα Cβ : ℝ, 0 ≤ α ∧ 0 ≤ β ∧ α + β < 2 / (j : ℝ) ∧ 0 ≤ Cα ∧
      (∀ H : ℕ, 1 ≤ H → ∀ v ∈ Zs, (∀ i, InL ω (v i) ∧ ‖v i‖ ≤ H) →
        (∃ p ∈ Us, v = fun i => (p i).eval (v 0)) ∨ ‖v 0‖ ^ 2 ≤ Cα * (H : ℝ) ^ α) ∧
      (∀ H : ℕ, 1 ≤ H → ∀ t : ℂ,
        ({v | (v ∈ Zs ∧ ∀ i, InL ω (v i) ∧ ‖v i‖ ≤ H) ∧ v 0 = t}.ncard : ℝ) ≤
          Cβ * (H : ℝ) ^ β)

/-- The count from the structure facts. -/
theorem count_of_data (ω : ℂ) (hω : ω.im ≠ 0) (Zs : Set (Fin 4 → ℂ)) (j : ℕ) (hj : 0 < j)
    (memA : ℂ → Prop) (hA : ∀ z, memA z ↔ InL ω z) (hD : CountData ω Zs j) :
    ∃ c : ℝ, 0 < c ∧
      (∀ H : ℕ, {v : Fin 4 → ℂ | v ∈ Zs ∧ ∀ i, memA (v i) ∧ ‖v i‖ ≤ H}.Finite) ∧
      Tendsto (fun H : ℕ => (({v : Fin 4 → ℂ | v ∈ Zs ∧ ∀ i, memA (v i) ∧ ‖v i‖ ≤ H}).ncard : ℝ) /
        (H : ℝ) ^ (2 / (j : ℝ))) atTop (𝓝 c) := by
  classical
  have hmem : memA = InL ω := funext fun z => propext (hA z)
  subst hmem
  obtain ⟨Us, hne, hfam, α, β, Cα, Cβ, hα, hβ, hαβ, hCα, hrest, hmult⟩ := hD
  have hCβ : 0 ≤ Cβ := by
    have := (Nat.cast_nonneg _).trans (hmult 1 le_rfl 0)
    simpa using this
  have : Nonempty Us := hne.to_subtype
  set p : Us → Fin 4 → ℂ[X] := fun u => u.1 with hp
  set L : ℕ → ℝ := fun H => if H = 0 then 0 else Real.sqrt (Cα * (H : ℝ) ^ α) with hL
  set M : ℕ → ℝ := fun H => if H = 0 then 1 else Cβ * (H : ℝ) ^ β with hM
  have hM0 : ∀ H, 0 ≤ M H := by
    intro H
    rw [hM]
    dsimp only
    split_ifs
    · exact zero_le_one
    · exact mul_nonneg hCβ (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have hsmall := small_of_pows j α β hα hβ hαβ Cα Cβ hCα L M
    (fun H hH => by
      rw [hL]
      simp only [show H ≠ 0 by omega, ite_false]
      rw [Real.sq_sqrt (mul_nonneg hCα (Real.rpow_nonneg (Nat.cast_nonneg _) _))])
    (fun H hH => by
      rw [hM]
      simp only [show H ≠ 0 by omega, ite_false]
      exact le_rfl)
    hM0
  refine abstract_count ω hω p j hj (fun u => (hfam u.1 u.2).1)
    (fun u => (hfam u.1 u.2).2.1) (fun u => (hfam u.1 u.2).2.2.1)
    (fun u u' h e => h (Subtype.ext e))
    (fun H => {v : Fin 4 → ℂ | v ∈ Zs ∧ ∀ i, InL ω (v i) ∧ ‖v i‖ ≤ H})
    (fun H v hv i => hv.2 i)
    (fun H u t ht hle => ⟨((hfam u.1 u.2).2.2.2 t ht).1,
      fun i => ⟨((hfam u.1 u.2).2.2.2 t ht).2 i, hle i⟩⟩)
    L M ?_ ?_ hsmall
  · intro H v hv
    by_cases hH : H = 0
    · right
      subst hH
      have := (hv.2 0).2
      simp only [Nat.cast_zero] at this
      rw [hL]
      simpa using this
    · rcases hrest H (Nat.one_le_iff_ne_zero.2 hH) v hv.1 hv.2 with h | h
      · obtain ⟨q, hq, hv'⟩ := h
        left
        exact ⟨⟨q, hq⟩, hv'⟩
      · right
        rw [hL]
        simp only [hH, ite_false]
        have := Real.abs_le_sqrt h
        rwa [abs_norm] at this
  · intro H t
    by_cases hH : H = 0
    · subst hH
      have hsub : {v | v ∈ {v : Fin 4 → ℂ | v ∈ Zs ∧ ∀ i, InL ω (v i) ∧ ‖v i‖ ≤ ((0 : ℕ) : ℝ)} ∧
          v 0 = t} ⊆ {0} := by
        intro v hv
        have : ∀ i, v i = 0 := fun i => by
          have := (hv.1.2 i).2
          simp only [Nat.cast_zero] at this
          exact norm_le_zero_iff.1 this
        exact funext this
      have := Set.ncard_le_ncard hsub (Set.finite_singleton _)
      rw [Set.ncard_singleton] at this
      rw [hM]
      simp only [ite_true]
      exact_mod_cast this
    · rw [hM]
      simp only [hH, ite_false]
      exact hmult H (Nat.one_le_iff_ne_zero.2 hH) t

end SurfaceImaginaryGrowth
