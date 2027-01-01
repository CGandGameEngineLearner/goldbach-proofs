import Conjectures.LanglandsBridges.Assembly.TensorRows

namespace LiuEisenstein
open Finset
variable {Λ I Δ : Type} [AddCommGroup Λ] [Fintype I] [Group Δ] [Fintype Δ]
  [DistribMulAction Δ Λ] [MulAction Δ I]

/-- Starting with integral multiples of the fundamental coweights, sum only
outside the chosen Levi and take the diagram norm. No division by the group
order or assumption of a split action is used. -/
theorem fixedLeviDirection (α : I → Λ →+ ℤ) (J : Set I)
    (dual : ∀ i, ∃ v : Λ, 0 < α i v ∧ ∀ j, j ≠ i → α j v = 0)
    (stable : ∀ δ : Δ, ∀ i, δ • i ∈ J ↔ i ∈ J)
    (compat : ∀ δ : Δ, ∀ i x, α i (δ • x) = α (δ⁻¹ • i) x) :
    ∃ v : Λ, (∀ δ : Δ, δ • v = v) ∧ (∀ i ∈ J, α i v = 0) ∧ ∀ i ∉ J, 0 < α i v := by
  classical
  choose e he hz using dual
  let w := ∑ i ∈ univ.filter (fun i => i ∉ J), e i
  have hw (i : I) : α i w = if i ∈ J then 0 else α i (e i) := by
    unfold w
    rw [map_sum]
    by_cases hi : i ∈ J
    · rw [ite_eq_left hi]
      exact sum_eq_zero fun j hj => hz j i (by rintro rfl; exact (mem_filter.mp hj).2 hi)
    · rw [ite_eq_right hi]
      exact sum_eq_single_of_mem i (by simp [hi]) fun j _ hji => hz j i (Ne.symm hji)
  refine ⟨∑ δ : Δ, δ • w, ?_, ?_, ?_⟩
  · intro γ
    rw [Finset.smul_sum]
    simp only [← mul_smul]
    exact Equiv.sum_comp (Equiv.mulLeft γ) (fun δ : Δ => δ • w)
  · intro i hi
    rw [map_sum]
    apply sum_eq_zero
    intro δ _
    rw [compat, hw, ite_eq_left ((stable δ⁻¹ i).mpr hi)]
  · intro i hi
    rw [map_sum]
    refine sum_pos (fun δ _ => ?_) univ_nonempty
    rw [compat, hw, ite_eq_right (mt (stable δ⁻¹ i).mp hi)]
    exact he _

/-- Recover strictly dominant nonnegative matrix exponents by a common scalar
shift in each representation. The relative integer weights are unchanged. -/
theorem integralFlagExponents {r d : ℕ} (o : Fin d) (α : I → Λ →+ ℤ) (J : Set I)
    (dual : ∀ i, ∃ v : Λ, 0 < α i v ∧ ∀ j, j ≠ i → α j v = 0)
    (stable : ∀ δ : Δ, ∀ i, δ • i ∈ J ↔ i ∈ J)
    (compat : ∀ δ : Δ, ∀ i x, α i (δ • x) = α (δ⁻¹ • i) x)
    (wt : Fin r → Fin d → Λ →+ ℤ)
    (lower : ∀ j b, b ≠ o → ∃ c : I → ℕ, (∃ i ∉ J, 0 < c i) ∧
      ∀ x, wt j o x - wt j b x = ∑ i, (c i : ℤ) * α i x) :
    ∃ v : Λ, (∀ δ : Δ, δ • v = v) ∧ (∀ i ∈ J, α i v = 0) ∧ (∀ i ∉ J, 0 < α i v) ∧
      ∃ (a : Fin r → Fin d → ℕ) (shift : Fin r → ℤ),
        (∀ j b, (a j b : ℤ) = wt j b v + shift j) ∧ ∀ j b, b ≠ o → a j b < a j o := by
  classical
  obtain ⟨v,fix,z,pos⟩ := fixedLeviDirection α J dual stable compat
  let shift := fun j => -(univ.inf' (show (univ : Finset (Fin d)).Nonempty from ⟨o,mem_univ _⟩)
    (fun b => wt j b v))
  let a := fun j b => (wt j b v + shift j).toNat
  have cast (j b) : (a j b : ℤ) = wt j b v + shift j := by
    have h : -shift j ≤ wt j b v := by
      unfold shift
      rw [neg_neg]
      exact inf'_le _ (mem_univ b)
    exact Int.toNat_of_nonneg (by omega)
  refine ⟨v,fix,z,pos,a,shift,cast,?_⟩
  intro j b hb
  obtain ⟨c,⟨i,hi,hc⟩,h⟩ := lower j b hb
  have hlt : 0 < wt j o v - wt j b v := by
    rw [h]
    refine sum_pos' (fun l _ => mul_nonneg (by positivity) ?_)
      ⟨i,mem_univ _, mul_pos (by exact_mod_cast hc) (pos i hi)⟩
    by_cases hl : l ∈ J
    · exact (z l hl).ge
    · exact (pos l hl).le
  have h₁ := cast j b
  have h₂ := cast j o
  omega

#print axioms fixedLeviDirection
#print axioms integralFlagExponents
end LiuEisenstein
