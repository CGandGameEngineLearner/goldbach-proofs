import Lib.Weil.DualPair.TwoTargets

/-!
# Character, unitary-ratio, and semicharacter joins for two actual-class CM targets

This file supplies the character and unitary-ratio half of the two-target lower-bound comparison
(`tools/crux/codex6/two-target-lower-witness.md`, §§2–3; `out/research/two-target-check.md`,
Items A1, A4, A5; `tools/crux/codex6/lower-supplier-joins.md`, §§1–4), stated directly as
producing the individual fields of `New.WeilDataChange` (`Lib.Weil.Construction.CrossWeilData`)
so that `New.WeilDataChange.exists_of_actualClass` and
`New.WeilDataChange.exists_of_actualClass_subfield` are proved from the base-field actual-class
certificate (`ERH.IntrinsicWeil.exists_explicit_stageUniform_actualClass_weilData_conjBy`) with
no extra hypotheses:

* **Item A1 (common cyclotomic action under `σ' = star ∘ σ ∘ star`):**
  `New.kappa_star_conj` and `New.kappa_eq_of_star_conj`.
* **Item A4 (`j_eq`, unitary finite ratio `u = W₁.α⁻¹ * r * W₂.α`, and `alpha_eq` under `b = 1`):**
  `New.exists_mul_star_eq_j_div_of_selfDualAddChar_eq`, `New.unitary_of_actualClass`,
  `New.unitary_of_selfDualAddChar_eq`, and `New.alpha_mul_unitary_eq`.
* **Item A5 (`selfDualAddChar_eq` and `semichar_eq` on `Ô E` using only `4 ∣ π₂ - π₁`):**
  `New.selfDualAddChar_eq_of_actualClass`, `New.selfDualAddChar_mul_unitary_of_eq`,
  `New.four_dvd_map_sub_of_dvd_sub_one`, `New.stdLattice.semichar_smul_unitary`,
  `New.stdLattice.semichar_eq_of_actualClass_modFour`,
  `New.stdLattice.finHeisenberg_eq_of_selfDualAddChar_eq`, and
  `New.stdLattice.finVac_eq_of_semichar_eq`.
-/

noncomputable section

namespace New

open NumberField InfinitePlace Complex Algebra

/-! ## Item A1: Common cyclotomic action under `σ' = star ∘ σ ∘ star` -/

section Cyclotomic

open AddChar Circle

/-- **Item A1:** If `σ` acts on the standard finite additive character `ψf E` by multiplication by
`κ`, then `σ' = star ∘ σ ∘ star` acts on `ψf E` by the exact same `κ`. -/
lemma kappa_star_conj {E : Type*} [Field E] [NumberField E]
    {σ σ' : ℂ → ℂ} {κ : 𝔸f E}
    (hψ : ∀ z : 𝔸f E, σ (ψf E z) = ψf E (κ * z))
    (hσ' : ∀ x : ℂ, σ' x = star (σ (star x))) :
    ∀ z : 𝔸f E, σ' (ψf E z) = ψf E (κ * z) := by
  intro z
  have h_star (a : 𝔸f E) : star (ψf E a : ℂ) = (ψf E (-a) : ℂ) := by
    rw [Complex.star_def, ← Circle.coe_inv_eq_conj, ← AddChar.map_neg_eq_inv]
  rw [hσ', h_star z, hψ (-z), h_star (κ * -z), mul_neg, neg_neg]

/-- If `σ` and `σ' = star ∘ σ ∘ star` act on `ψf E` via multipliers `κ₁` and `κ₂` respectively,
then `κ₁ = κ₂`. -/
lemma kappa_eq_of_star_conj {E : Type*} [Field E] [NumberField E]
    {σ σ' : ℂ → ℂ} {κ₁ κ₂ : 𝔸f E}
    (hψ₁ : ∀ z : 𝔸f E, σ (ψf E z) = ψf E (κ₁ * z))
    (hψ₂ : ∀ z : 𝔸f E, σ' (ψf E z) = ψf E (κ₂ * z))
    (hσ' : ∀ x : ℂ, σ' x = star (σ (star x))) :
    κ₁ = κ₂ := by
  refine eq_of_forall_ψf_mul_eq fun t ↦ ?_
  have h : (ψf E (κ₁ * t) : ℂ) = (ψf E (κ₂ * t) : ℂ) :=
    (kappa_star_conj hψ₁ hσ' t).symm.trans (hψ₂ t)
  rw [mul_comm t κ₁, mul_comm t κ₂]
  exact Subtype.ext h

end Cyclotomic

/-! ## Item A4: Global norm `r` and unitary finite idele ratio `u = α₁⁻¹ * r * α₂` -/

section UnitaryRatio

/-- **Item A4 (`b_σ = 1` normalised actual-class presentations):**
If `α₁ = f₁ * α₀` and `α₂ = f₂ * α₀` with `f₁ * star f₁ = κ * π₁`, `f₂ * star f₂ = κ * π₂`
(sharing the same cyclotomic multiplier `κ`), and `r : Eˣ` satisfies `r * star r = π₁ / π₂`, then
`u := α₁⁻¹ * r * α₂` is a unitary finite idele (`u ∈ unitary (𝔸f E)`). -/
lemma unitary_of_actualClass {E : Type*} [Field E] [NumberField E] [IsCMField E]
    {α₀ α₁ α₂ f₁ f₂ : (𝔸f E)ˣ} {κ : 𝔸f E} {π₁ π₂ : E} {r : Eˣ}
    (hπ₂ : π₂ ≠ 0)
    (hα₁ : α₁ = f₁ * α₀) (hα₂ : α₂ = f₂ * α₀)
    (hf₁ : f₁.val * star f₁.val = κ * algebraMap E (𝔸f E) π₁)
    (hf₂ : f₂.val * star f₂.val = κ * algebraMap E (𝔸f E) π₂)
    (hr : r.val * star r.val = π₁ / π₂) :
    α₁⁻¹.val * algebraMap E (𝔸f E) r.val * α₂.val ∈ unitary (𝔸f E) := by
  set u : 𝔸f E := α₁⁻¹.val * algebraMap E (𝔸f E) r.val * α₂.val
  have hr_adele : algebraMap E (𝔸f E) r.val * star (algebraMap E (𝔸f E) r.val) =
      algebraMap E (𝔸f E) (π₁ / π₂) := by
    rw [star_algebraMap_finAdele, ← map_mul, hr]
  have hπ₂_mul : algebraMap E (𝔸f E) π₂ * algebraMap E (𝔸f E) (π₁ / π₂) =
      algebraMap E (𝔸f E) π₁ := by
    rw [← map_mul, mul_div_cancel₀ _ hπ₂]
  have h_norm_eq : algebraMap E (𝔸f E) π₂ *
      ((algebraMap E (𝔸f E) r.val * star (algebraMap E (𝔸f E) r.val)) *
        (α₂.val * star α₂.val)) =
      algebraMap E (𝔸f E) π₂ * (α₁.val * star α₁.val) := by
    rw [hr_adele, hα₁, hα₂]
    simp only [Units.val_mul, star_mul']
    calc algebraMap E (𝔸f E) π₂ *
          (algebraMap E (𝔸f E) (π₁ / π₂) * (f₂.val * α₀.val * (star f₂.val * star α₀.val)))
      _ = (algebraMap E (𝔸f E) π₂ * algebraMap E (𝔸f E) (π₁ / π₂)) *
            (f₂.val * star f₂.val) * (α₀.val * star α₀.val) := by ring
      _ = algebraMap E (𝔸f E) π₁ * (κ * algebraMap E (𝔸f E) π₂) * (α₀.val * star α₀.val) := by
            rw [hπ₂_mul, hf₂]
      _ = algebraMap E (𝔸f E) π₂ * (κ * algebraMap E (𝔸f E) π₁) * (α₀.val * star α₀.val) := by
            ring
      _ = algebraMap E (𝔸f E) π₂ * (f₁.val * star f₁.val) * (α₀.val * star α₀.val) := by
            rw [hf₁]
      _ = algebraMap E (𝔸f E) π₂ * (f₁.val * α₀.val * (star f₁.val * star α₀.val)) := by ring
  have h_cancel_π₂ :
      (algebraMap E (𝔸f E) r.val * star (algebraMap E (𝔸f E) r.val)) * (α₂.val * star α₂.val) =
        α₁.val * star α₁.val := by
    have hinv : algebraMap E (𝔸f E) π₂⁻¹ * algebraMap E (𝔸f E) π₂ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hπ₂, map_one]
    have := congrArg (algebraMap E (𝔸f E) π₂⁻¹ * ·) h_norm_eq
    simpa only [← mul_assoc, hinv, one_mul] using this
  have hu_mul : u * star u = 1 := by
    calc u * star u
      _ = (α₁⁻¹.val * star α₁⁻¹.val) *
            ((algebraMap E (𝔸f E) r.val * star (algebraMap E (𝔸f E) r.val)) *
              (α₂.val * star α₂.val)) := by
            simp only [u, star_mul']
            ring
      _ = (α₁⁻¹.val * star α₁⁻¹.val) * (α₁.val * star α₁.val) := by rw [h_cancel_π₂]
      _ = (α₁⁻¹.val * α₁.val) * star (α₁.val * α₁⁻¹.val) := by
            rw [star_mul']
            ring
      _ = 1 := by simp
  rw [Unitary.mem_iff]
  exact ⟨by rwa [mul_comm], hu_mul⟩

/-- **Item A4 (direct two-`WeilData` form, producing `WeilDataChange.u`):**
For any two `WeilData E` instances `W₁`, `W₂` with identical `selfDualAddChar` and any `r : Eˣ`
satisfying `W₁.j * (r * star r) = W₂.j`, the finite idele `u := W₁.α⁻¹ * r * W₂.α` is unitary. -/
lemma unitary_of_selfDualAddChar_eq {E : Type*} [Field E] [CMType E]
    (W₁ W₂ : WeilData E) {r : Eˣ}
    (hj : @WeilData.j E _ _ W₁ * (r.val * star r.val) = @WeilData.j E _ _ W₂)
    (hψ : @stdLattice.selfDualAddChar E _ _ W₁ = @stdLattice.selfDualAddChar E _ _ W₂) :
    (@WeilData.α E _ _ W₁)⁻¹.val * algebraMap E (𝔸f E) r.val * (@WeilData.α E _ _ W₂).val ∈
      unitary (𝔸f E) := by
  let j₁ : E := @WeilData.j E _ _ W₁
  let j₂ : E := @WeilData.j E _ _ W₂
  let α₁ : (𝔸f E)ˣ := @WeilData.α E _ _ W₁
  let α₂ : (𝔸f E)ˣ := @WeilData.α E _ _ W₂
  have hc_eq : algebraMap E (𝔸f E) j₁ * α₁.val * star α₁.val =
      algebraMap E (𝔸f E) j₂ * α₂.val * star α₂.val := by
    refine eq_of_forall_ψf_mul_eq fun t ↦ ?_
    have ht : @stdLattice.selfDualAddChar E _ _ W₁ t = @stdLattice.selfDualAddChar E _ _ W₂ t :=
      congrArg (fun χ ↦ χ t) hψ
    simp only [stdLattice.selfDualAddChar_apply] at ht
    rw [mul_comm t _, mul_comm t _]
    exact Subtype.ext ht
  have hj₁_ne : j₁ ≠ 0 := @WeilData.j_ne_zero E _ _ W₁
  have h_norm_eq :
      (algebraMap E (𝔸f E) r.val * star (algebraMap E (𝔸f E) r.val)) * (α₂.val * star α₂.val) =
        α₁.val * star α₁.val := by
    have hj_adele : algebraMap E (𝔸f E) j₂ =
        algebraMap E (𝔸f E) j₁ * (algebraMap E (𝔸f E) r.val * star (algebraMap E (𝔸f E) r.val)) := by
      rw [star_algebraMap_finAdele, ← map_mul, ← map_mul]
      exact congrArg (algebraMap E (𝔸f E)) hj.symm
    have hinv : algebraMap E (𝔸f E) j₁⁻¹ * algebraMap E (𝔸f E) j₁ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hj₁_ne, map_one]
    have h1 : algebraMap E (𝔸f E) j₁ *
        ((algebraMap E (𝔸f E) r.val * star (algebraMap E (𝔸f E) r.val)) *
          (α₂.val * star α₂.val)) =
        algebraMap E (𝔸f E) j₁ * (α₁.val * star α₁.val) := by
      calc algebraMap E (𝔸f E) j₁ *
            ((algebraMap E (𝔸f E) r.val * star (algebraMap E (𝔸f E) r.val)) *
              (α₂.val * star α₂.val))
        _ = (algebraMap E (𝔸f E) j₁ *
              (algebraMap E (𝔸f E) r.val * star (algebraMap E (𝔸f E) r.val))) *
              α₂.val * star α₂.val := by ring
        _ = algebraMap E (𝔸f E) j₂ * α₂.val * star α₂.val := by rw [← hj_adele]
        _ = algebraMap E (𝔸f E) j₁ * α₁.val * star α₁.val := hc_eq.symm
        _ = algebraMap E (𝔸f E) j₁ * (α₁.val * star α₁.val) := by ring
    have := congrArg (algebraMap E (𝔸f E) j₁⁻¹ * ·) h1
    simpa only [← mul_assoc, hinv, one_mul] using this
  set u : 𝔸f E := α₁⁻¹.val * algebraMap E (𝔸f E) r.val * α₂.val
  have hu_mul : u * star u = 1 := by
    calc u * star u
      _ = (α₁⁻¹.val * star α₁⁻¹.val) *
            ((algebraMap E (𝔸f E) r.val * star (algebraMap E (𝔸f E) r.val)) *
              (α₂.val * star α₂.val)) := by
            simp only [u, star_mul']
            ring
      _ = (α₁⁻¹.val * star α₁⁻¹.val) * (α₁.val * star α₁.val) := by rw [h_norm_eq]
      _ = (α₁⁻¹.val * α₁.val) * star (α₁.val * α₁⁻¹.val) := by
            rw [star_mul']
            ring
      _ = 1 := by simp
  rw [Unitary.mem_iff]
  exact ⟨by rwa [mul_comm], hu_mul⟩

/-- **Idele generator transport identity (producing `WeilDataChange.alpha_eq`):**
For `u = W₁.α⁻¹ * r * W₂.α`, `W₁.α * u = r * W₂.α`. -/
lemma alpha_mul_unitary_eq {E : Type*} [Field E] [CMType E]
    (W₁ W₂ : WeilData E) (r : Eˣ) :
    (@WeilData.α E _ _ W₁).val *
        ((@WeilData.α E _ _ W₁)⁻¹.val * algebraMap E (𝔸f E) r.val * (@WeilData.α E _ _ W₂).val) =
      algebraMap E (𝔸f E) r.val * (@WeilData.α E _ _ W₂).val := by
  rw [← mul_assoc, ← mul_assoc, Units.mul_inv, one_mul]

/-- **Two-`WeilData` global norm existence from equal `selfDualAddChar` (producing
`WeilDataChange.j_eq`):**
Whenever two `WeilData E` instances `W₁`, `W₂` on the same `[CMType E]` share `selfDualAddChar`,
there unconditionally exists `r : Eˣ` satisfying `W₁.j * r * star r = W₂.j`. -/
theorem exists_mul_star_eq_j_div_of_selfDualAddChar_eq {E : Type} [Field E] [CMType E]
    (W₁ W₂ : WeilData E)
    (hψ : @stdLattice.selfDualAddChar E _ _ W₁ = @stdLattice.selfDualAddChar E _ _ W₂) :
    ∃ r : Eˣ, @WeilData.j E _ _ W₁ * (r : E) * star (r : E) = @WeilData.j E _ _ W₂ := by
  let j₁ : E := @WeilData.j E _ _ W₁
  let j₂ : E := @WeilData.j E _ _ W₂
  let α₁ : (𝔸f E)ˣ := @WeilData.α E _ _ W₁
  let α₂ : (𝔸f E)ˣ := @WeilData.α E _ _ W₂
  have hc_eq : algebraMap E (𝔸f E) j₁ * α₁.val * star α₁.val =
      algebraMap E (𝔸f E) j₂ * α₂.val * star α₂.val := by
    refine eq_of_forall_ψf_mul_eq fun t ↦ ?_
    have ht : @stdLattice.selfDualAddChar E _ _ W₁ t = @stdLattice.selfDualAddChar E _ _ W₂ t :=
      congrArg (fun χ ↦ χ t) hψ
    simp only [stdLattice.selfDualAddChar_apply] at ht
    rw [mul_comm t _, mul_comm t _]
    exact Subtype.ext ht
  have hj₁_ne : j₁ ≠ 0 := @WeilData.j_ne_zero E _ _ W₁
  have h_loc : algebraMap E (𝔸f E) (j₂ / j₁) = (α₁ * α₂⁻¹).val * star (α₁ * α₂⁻¹).val := by
    have hinv_j : algebraMap E (𝔸f E) j₁⁻¹ * algebraMap E (𝔸f E) j₁ = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hj₁_ne, map_one]
    have h_α₂ : α₂.val * α₂⁻¹.val = 1 := α₂.mul_inv
    have h_α₂s : star α₂.val * star α₂⁻¹.val = 1 := by
      rw [← star_mul', α₂.mul_inv, star_one]
    calc algebraMap E (𝔸f E) (j₂ / j₁)
      _ = algebraMap E (𝔸f E) j₁⁻¹ *
            ((algebraMap E (𝔸f E) j₂ * α₂.val * star α₂.val) *
              (α₂⁻¹.val * star α₂⁻¹.val)) := by
            rw [div_eq_mul_inv, map_mul]
            calc algebraMap E (𝔸f E) j₂ * algebraMap E (𝔸f E) j₁⁻¹
              _ = algebraMap E (𝔸f E) j₁⁻¹ * algebraMap E (𝔸f E) j₂ * 1 * 1 := by ring
              _ = algebraMap E (𝔸f E) j₁⁻¹ * algebraMap E (𝔸f E) j₂ *
                    (α₂.val * α₂⁻¹.val) * (star α₂.val * star α₂⁻¹.val) := by
                    rw [h_α₂, h_α₂s]
              _ = algebraMap E (𝔸f E) j₁⁻¹ *
                    ((algebraMap E (𝔸f E) j₂ * α₂.val * star α₂.val) *
                      (α₂⁻¹.val * star α₂⁻¹.val)) := by ring
      _ = algebraMap E (𝔸f E) j₁⁻¹ *
            ((algebraMap E (𝔸f E) j₁ * α₁.val * star α₁.val) *
              (α₂⁻¹.val * star α₂⁻¹.val)) := by rw [← hc_eq]
      _ = (algebraMap E (𝔸f E) j₁⁻¹ * algebraMap E (𝔸f E) j₁) *
            ((α₁.val * α₂⁻¹.val) * (star α₁.val * star α₂⁻¹.val)) := by ring
      _ = (α₁ * α₂⁻¹).val * star (α₁ * α₂⁻¹).val := by
            rw [hinv_j, one_mul, Units.val_mul, star_mul']
  obtain ⟨r, hr⟩ := exists_mul_star_eq_j_div_of_weilData W₁ W₂ h_loc
  exact ⟨r, (mul_assoc _ _ _).trans hr⟩

end UnitaryRatio

/-! ## Item A5: Character and semicharacter equality across two `WeilData` instances -/

section CharacterAndSemichar

open Matrix AddChar WeilData

/-- **Item A5a (self-dual additive character equality from `b_σ = 1` actual-class presentations,
producing `WeilDataChange.selfDualAddChar_eq`):**
If `W₁`, `W₂` are two `WeilData E` instances with `Wᵢ.j = πᵢ⁻¹ * j₀`, `Wᵢ.α = fᵢ * α₀`, and
`fᵢ * star fᵢ = κ * πᵢ` sharing the same `κ`, then `selfDualAddChar` agrees for `W₁` and `W₂`.
Nonvanishing of `π₁, π₂` is deduced automatically from `WeilData.j_ne_zero`. -/
lemma selfDualAddChar_eq_of_actualClass {E : Type*} [Field E] [CMType E]
    (W₁ W₂ : WeilData E) {j₀ π₁ π₂ : E} {α₀ f₁ f₂ : (𝔸f E)ˣ} {κ : 𝔸f E}
    (hj₁ : @WeilData.j E _ _ W₁ = π₁⁻¹ * j₀)
    (hj₂ : @WeilData.j E _ _ W₂ = π₂⁻¹ * j₀)
    (hα₁ : @WeilData.α E _ _ W₁ = f₁ * α₀)
    (hα₂ : @WeilData.α E _ _ W₂ = f₂ * α₀)
    (hf₁ : f₁.val * star f₁.val = κ * algebraMap E (𝔸f E) π₁)
    (hf₂ : f₂.val * star f₂.val = κ * algebraMap E (𝔸f E) π₂) :
    @stdLattice.selfDualAddChar E _ _ W₁ = @stdLattice.selfDualAddChar E _ _ W₂ := by
  have hπ₁ : π₁ ≠ 0 := by
    intro h0
    have hne : @WeilData.j E _ _ W₁ ≠ 0 := @WeilData.j_ne_zero E _ _ W₁
    simp [hj₁, h0] at hne
  have hπ₂ : π₂ ≠ 0 := by
    intro h0
    have hne : @WeilData.j E _ _ W₂ ≠ 0 := @WeilData.j_ne_zero E _ _ W₂
    simp [hj₂, h0] at hne
  have h_one (W : WeilData E) (π : E) (f : (𝔸f E)ˣ) (hπ : π ≠ 0)
      (hj : @WeilData.j E _ _ W = π⁻¹ * j₀) (hα : @WeilData.α E _ _ W = f * α₀)
      (hf : f.val * star f.val = κ * algebraMap E (𝔸f E) π) :
      algebraMap E (𝔸f E) (@WeilData.j E _ _ W) * (@WeilData.α E _ _ W).val *
        star (@WeilData.α E _ _ W).val =
        algebraMap E (𝔸f E) j₀ * κ * (α₀.val * star α₀.val) := by
    have hinv : algebraMap E (𝔸f E) π⁻¹ * algebraMap E (𝔸f E) π = 1 := by
      rw [← map_mul, inv_mul_cancel₀ hπ, map_one]
    rw [hj, hα, map_mul, Units.val_mul, star_mul']
    calc algebraMap E (𝔸f E) π⁻¹ * algebraMap E (𝔸f E) j₀ * (f.val * α₀.val) *
          (star f.val * star α₀.val)
      _ = algebraMap E (𝔸f E) π⁻¹ * (f.val * star f.val) *
            algebraMap E (𝔸f E) j₀ * (α₀.val * star α₀.val) := by ring
      _ = (algebraMap E (𝔸f E) π⁻¹ * algebraMap E (𝔸f E) π) *
            (algebraMap E (𝔸f E) j₀ * κ * (α₀.val * star α₀.val)) := by
            rw [hf]
            ring
      _ = algebraMap E (𝔸f E) j₀ * κ * (α₀.val * star α₀.val) := by rw [hinv, one_mul]
  have h_eq : algebraMap E (𝔸f E) (@WeilData.j E _ _ W₁) * (@WeilData.α E _ _ W₁).val *
      star (@WeilData.α E _ _ W₁).val =
      algebraMap E (𝔸f E) (@WeilData.j E _ _ W₂) * (@WeilData.α E _ _ W₂).val *
      star (@WeilData.α E _ _ W₂).val :=
    (h_one W₁ π₁ f₁ hπ₁ hj₁ hα₁ hf₁).trans (h_one W₂ π₂ f₂ hπ₂ hj₂ hα₂ hf₂).symm
  ext z
  simp only [stdLattice.selfDualAddChar_apply, h_eq]

/-- Self-dual character transport under multiplication by a unitary finite idele `u`
(`b' = u * b₂` has the same norm `b' * star b' = b₂ * star b₂`). -/
lemma selfDualAddChar_mul_unitary_of_eq {E : Type*} [Field E] [CMType E]
    (W₁ W₂ : WeilData E)
    (hψ : @stdLattice.selfDualAddChar E _ _ W₁ = @stdLattice.selfDualAddChar E _ _ W₂)
    (u : unitary (𝔸f E)) (b z : 𝔸f E) :
    @stdLattice.selfDualAddChar E _ _ W₁ ((u.val * b) * star (u.val * b) * z) =
      @stdLattice.selfDualAddChar E _ _ W₂ (b * star b * z) := by
  have hu : u.val * star u.val = 1 := (Unitary.mem_iff.1 u.property).2
  have hnorm : (u.val * b) * star (u.val * b) = b * star b := by
    rw [star_mul']
    calc (u.val * b) * (star u.val * star b)
      _ = (u.val * star u.val) * (b * star b) := by ring
      _ = b * star b := by rw [hu, one_mul]
  rw [hnorm, hψ]

namespace stdLattice

/-- Scaling a finite adelic vector by a unitary finite adele leaves `semichar` unchanged. -/
lemma semichar_smul_unitary {E ι : Type*} [Field E] [CMType E] [WeilData E] [Fintype ι]
    (u : unitary (𝔸f E)) (x : ι → 𝔸f E) :
    semichar (u.val • x) = semichar x := by
  have hu : u.val * star u.val = 1 := (Unitary.mem_iff.1 u.property).2
  simp only [semichar, star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
  rw [← mul_assoc u.val, hu, one_mul]

/-- **Item A5b (signed semicharacter equality on `stdLattice` from `4 ∣ π₂ - π₁`, producing
`WeilDataChange.semichar_eq`):**
For two `WeilData E` instances `W₁`, `W₂` sharing `selfDualAddChar` with `Wᵢ.j = πᵢ⁻¹ * j₀`,
`IsIntegral ℤ j₀⁻¹`, and `(4 : 𝓞 E) ∣ π₂ - π₁`, the difference
`(traceOne W₁ - traceOne W₂) / 2` is integral, so `semichar W₁ x = semichar W₂ x` for every
`x ∈ stdLattice E ι`. -/
lemma semichar_eq_of_actualClass_modFour {E ι : Type*} [Field E] [CMType E] [Fintype ι]
    (W₁ W₂ : WeilData E) {j₀ : E} {π₁ π₂ : 𝓞 E}
    (hj₀ : IsIntegral ℤ j₀⁻¹)
    (hj₁ : @WeilData.j E _ _ W₁ = (π₁ : E)⁻¹ * j₀)
    (hj₂ : @WeilData.j E _ _ W₂ = (π₂ : E)⁻¹ * j₀)
    (hπ : (4 : 𝓞 E) ∣ π₂ - π₁)
    (hψ : @selfDualAddChar E _ _ W₁ = @selfDualAddChar E _ _ W₂)
    {x : ι → 𝔸f E} (hx : x ∈ stdLattice E ι) :
    @semichar E ι _ _ W₁ _ x = @semichar E ι _ _ W₂ _ x := by
  obtain ⟨q, hq⟩ := hπ
  have hπ_diff : (π₂ : E) - (π₁ : E) = 4 * (q : E) := by
    simpa [map_sub, map_mul, map_ofNat] using congrArg (algebraMap (𝓞 E) E) hq
  have hc_diff : (@WeilData.traceOne E _ _ W₁ - @WeilData.traceOne E _ _ W₂) * 2⁻¹ =
      (q : E) * j₀⁻¹ := by
    have hinv₁ : (@WeilData.j E _ _ W₁)⁻¹ = (π₁ : E) * j₀⁻¹ := by
      rw [hj₁, mul_inv, inv_inv, mul_comm]
    have hinv₂ : (@WeilData.j E _ _ W₂)⁻¹ = (π₂ : E) * j₀⁻¹ := by
      rw [hj₂, mul_inv, inv_inv, mul_comm]
    change ((1 - (@WeilData.j E _ _ W₁)⁻¹) / 2 - (1 - (@WeilData.j E _ _ W₂)⁻¹) / 2) * 2⁻¹ = _
    rw [hinv₁, hinv₂]
    linear_combination (j₀⁻¹ / 4) * hπ_diff
  have hc_mem : (@traceOneAdele E _ _ W₁ - @traceOneAdele E _ _ W₂) * half ∈ Ô E := by
    have h_eq : (@traceOneAdele E _ _ W₁ - @traceOneAdele E _ _ W₂) * half =
        algebraMap E (𝔸f E) ((q : E) * j₀⁻¹) := by
      change (algebraMap E (𝔸f E) (@WeilData.traceOne E _ _ W₁) -
          algebraMap E (𝔸f E) (@WeilData.traceOne E _ _ W₂)) *
          algebraMap E (𝔸f E) (2⁻¹ : E) = _
      rw [← map_sub, ← map_mul, hc_diff]
    rw [h_eq]
    exact algebraMap_mem_Ô.2 (q.isIntegral_coe.mul hj₀)
  have ho : (@traceOneAdele E _ _ W₁ - @traceOneAdele E _ _ W₂) * half * (star x ⬝ᵥ x) ∈ Ô E :=
    mul_mem hc_mem (star_dotProduct_mem hx hx)
  have harg : @traceOneAdele E _ _ W₁ * half * (star x ⬝ᵥ x) =
      @traceOneAdele E _ _ W₂ * half * (star x ⬝ᵥ x) +
        (@traceOneAdele E _ _ W₁ - @traceOneAdele E _ _ W₂) * half * (star x ⬝ᵥ x) := by
    ring
  change @selfDualAddChar E _ _ W₁ (@traceOneAdele E _ _ W₁ * half * (star x ⬝ᵥ x)) =
    @selfDualAddChar E _ _ W₂ (@traceOneAdele E _ _ W₂ * half * (star x ⬝ᵥ x))
  rw [harg, map_add_eq_mul, @selfDualAddChar_eq_one_of_mem E _ _ W₁ _ ho, mul_one, hψ]

/-- Base-field mod-4 congruence transport: if `π₁ ≡ 1 (mod 4)` and `π₂ ≡ 1 (mod 4)` in `𝓞 F`,
then `4 ∣ ι(π₂) - ι(π₁)` in `𝓞 E` for any ring homomorphism `ιF : F →+* E`. -/
lemma _root_.New.four_dvd_map_sub_of_dvd_sub_one {F E : Type*} [Field F] [NumberField F]
    [Field E] [NumberField E] (ιF : F →+* E) {π₁ π₂ : 𝓞 F}
    (hπ₁_four : (4 : 𝓞 F) ∣ π₁ - 1) (hπ₂_four : (4 : 𝓞 F) ∣ π₂ - 1) :
    (4 : 𝓞 E) ∣ NumberField.RingOfIntegers.mapRingHom ιF π₂ -
      NumberField.RingOfIntegers.mapRingHom ιF π₁ := by
  let ιInt : 𝓞 F →+* 𝓞 E := NumberField.RingOfIntegers.mapRingHom ιF
  obtain ⟨q₁, hq₁⟩ := hπ₁_four
  obtain ⟨q₂, hq₂⟩ := hπ₂_four
  refine ⟨ιInt (q₂ - q₁), ?_⟩
  have hF : π₂ - π₁ = 4 * (q₂ - q₁) := by
    have h1 : π₂ - π₁ = (π₂ - 1) - (π₁ - 1) := by ring
    rw [h1, hq₂, hq₁]
    ring
  rw [← map_sub, hF, map_mul, map_ofNat]

/-- Equal `selfDualAddChar` immediately gives identical finite Heisenberg data `finHeisenberg`
across two `WeilData` instances (`cross-model-vacuum-check.md` §1). -/
lemma finHeisenberg_eq_of_selfDualAddChar_eq {E ι : Type*} [Field E] [CMType E] [Fintype ι]
    (W₁ W₂ : WeilData E)
    (hψ : @selfDualAddChar E _ _ W₁ = @selfDualAddChar E _ _ W₂) :
    @finHeisenberg E ι _ _ W₁ _ = @finHeisenberg E ι _ _ W₂ _ := by
  suffices ∀ {H₁ H₂ : Heisenberg (ι → 𝔸f E)}, H₁.β = H₂.β → H₁ = H₂ from
    this (funext fun x ↦ funext fun y ↦ congrArg (fun χ ↦ χ (half * star y ⬝ᵥ x)) hψ)
  rintro ⟨β₁, _, _, _, _, _⟩ ⟨β₂, _, _, _, _, _⟩ hβ
  cases hβ
  rfl

/-- Equal `semichar` on `stdLattice E ι` immediately gives identical finite vacuum functions
`finVac` across two `WeilData` instances (`cross-model-vacuum-check.md` §1). -/
lemma finVac_eq_of_semichar_eq {E ι : Type*} [Field E] [CMType E] [Fintype ι]
    (W₁ W₂ : WeilData E)
    (h_semi : ∀ x : ι → 𝔸f E, x ∈ stdLattice E ι →
      @semichar E ι _ _ W₁ _ x = @semichar E ι _ _ W₂ _ x) :
    @finVac E ι _ _ W₁ _ = @finVac E ι _ _ W₂ _ := by
  funext x
  by_cases hx : x ∈ stdLattice E ι
  · rw [@finVac_of_mem E ι _ _ W₁ _ x hx, @finVac_of_mem E ι _ _ W₂ _ x hx]
    exact h_semi x hx
  · rw [@finVac_of_notMem E ι _ _ W₁ _ x hx, @finVac_of_notMem E ι _ _ W₂ _ x hx]

/-- **Principal-rescaling self-dual additive character equality:**
if `W₁.j * r * star r = W₂.j` and `W₁.α = principalIdele r * W₂.α` for `r : Eˣ`, then `W₁` and `W₂`
have the exact same `selfDualAddChar`. -/
lemma _root_.New.selfDualAddChar_eq_of_principalRescaling {E : Type*} [Field E] [CMType E]
    (W₁ W₂ : WeilData E) (r : Eˣ)
    (hj : @WeilData.j E _ _ W₁ * (r : E) * star (r : E) = @WeilData.j E _ _ W₂)
    (hα : @WeilData.α E _ _ W₁ = principalIdele r * @WeilData.α E _ _ W₂) :
    @selfDualAddChar E _ _ W₁ = @selfDualAddChar E _ _ W₂ := by
  have h_eq :
      algebraMap E (𝔸f E) (@WeilData.j E _ _ W₁) * (@WeilData.α E _ _ W₁).val *
          star (@WeilData.α E _ _ W₁).val =
        algebraMap E (𝔸f E) (@WeilData.j E _ _ W₂) * (@WeilData.α E _ _ W₂).val *
          star (@WeilData.α E _ _ W₂).val := by
    rw [← hj, map_mul, map_mul, hα, Units.val_mul, star_mul']
    change algebraMap E (𝔸f E) (@WeilData.j E _ _ W₁) *
        (algebraMap E (𝔸f E) (r : E) * (@WeilData.α E _ _ W₂).val) *
        (star (algebraMap E (𝔸f E) (r : E)) * star (@WeilData.α E _ _ W₂).val) = _
    rw [star_algebraMap_finAdele]
    ring
  ext z
  simp only [selfDualAddChar_apply, h_eq]

/-- **General semicharacter equality from equal `selfDualAddChar` and integral half-difference of
`traceOne`:** if `W₁` and `W₂` share `selfDualAddChar` and
`(traceOneAdele W₁ - traceOneAdele W₂) * half ∈ Ô E`, then `semichar W₁ x = semichar W₂ x` for
every rank `ι` and every `x ∈ stdLattice E ι`. -/
lemma semichar_eq_of_selfDualAddChar_eq_and_half_sub_mem {E ι : Type*} [Field E] [CMType E]
    [Fintype ι] (W₁ W₂ : WeilData E)
    (hψ : @selfDualAddChar E _ _ W₁ = @selfDualAddChar E _ _ W₂)
    (h_half : (@traceOneAdele E _ _ W₁ - @traceOneAdele E _ _ W₂) * half ∈ Ô E)
    {x : ι → 𝔸f E} (hx : x ∈ stdLattice E ι) :
    @semichar E ι _ _ W₁ _ x = @semichar E ι _ _ W₂ _ x := by
  have ho : (@traceOneAdele E _ _ W₁ - @traceOneAdele E _ _ W₂) * half * (star x ⬝ᵥ x) ∈ Ô E :=
    mul_mem h_half (star_dotProduct_mem hx hx)
  have harg : @traceOneAdele E _ _ W₁ * half * (star x ⬝ᵥ x) =
      @traceOneAdele E _ _ W₂ * half * (star x ⬝ᵥ x) +
        (@traceOneAdele E _ _ W₁ - @traceOneAdele E _ _ W₂) * half * (star x ⬝ᵥ x) := by
    ring
  change @selfDualAddChar E _ _ W₁ (@traceOneAdele E _ _ W₁ * half * (star x ⬝ᵥ x)) =
    @selfDualAddChar E _ _ W₂ (@traceOneAdele E _ _ W₂ * half * (star x ⬝ᵥ x))
  rw [harg, map_add_eq_mul, @selfDualAddChar_eq_one_of_mem E _ _ W₁ _ ho, mul_one, hψ]

/-- **Rank-1 → arbitrary-rank lift of `semichar` conjugation:**
if `σ : ℂ →+* ℂ` intertwines rank-`Unit` `semichar` on `Ô E` along any map `β : 𝔸f E → 𝔸f E'`,
then it intertwines `semichar` on `stdLattice E n` for EVERY finite rank `[Fintype n]`. -/
lemma map_semichar_of_unit {E E' : Type*} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E']
    (σ : ℂ →+* ℂ) (β : 𝔸f E → 𝔸f E')
    (h1 : ∀ z : 𝔸f E, z ∈ Ô E →
      σ (semichar (E := E) (fun _ : Unit ↦ z)) = semichar (E := E') (fun _ : Unit ↦ β z))
    {n : Type*} [Fintype n] {x : n → 𝔸f E} (hx : x ∈ stdLattice E n) :
    σ (semichar (E := E) x) = semichar (E := E') (β ∘ x) := by
  have hE : semichar (E := E) x = ∏ i : n, semichar (E := E) (fun _ : Unit ↦ x i) := by
    simp only [semichar, dotProduct, Fintype.sum_unique, Pi.star_apply,
      Finset.mul_sum, AddChar.map_sum_eq_prod]
  have hE' : semichar (E := E') (β ∘ x) =
      ∏ i : n, semichar (E := E') (fun _ : Unit ↦ β (x i)) := by
    simp only [semichar, dotProduct, Fintype.sum_unique, Pi.star_apply,
      Finset.mul_sum, AddChar.map_sum_eq_prod, Function.comp_apply]
  rw [hE, hE', map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ h1 (x i) (hx i)

/-- **Rank-1 → arbitrary-rank lift of two-`WeilData` `semichar` equality** (specialization of
`map_semichar_of_unit` to `σ = id`, `β = id`). -/
lemma semichar_eq_of_unit {E : Type*} [Field E] [CMType E] (W₁ W₂ : WeilData E)
    (h1 : ∀ z : 𝔸f E, z ∈ Ô E →
      @semichar E Unit _ _ W₁ _ (fun _ ↦ z) = @semichar E Unit _ _ W₂ _ (fun _ ↦ z))
    {n : Type*} [Fintype n] {x : n → 𝔸f E} (hx : x ∈ stdLattice E n) :
    @semichar E n _ _ W₁ _ x = @semichar E n _ _ W₂ _ x := by
  simpa only [RingHom.id_apply, Function.id_comp] using
    @map_semichar_of_unit E E _ _ W₁ _ _ W₂ (RingHom.id ℂ) id
      (fun z hz ↦ by simpa only [RingHom.id_apply, id_eq] using h1 z hz) n _ x hx

/-- On `stdLattice E ι`, `semichar x` is a sign (`±1`), hence fixed by EVERY ring endomorphism
`σ : ℂ →+* ℂ`! -/
lemma map_semichar_eq_self {E ι : Type*} [Field E] [CMType E] [WeilData E] [Fintype ι]
    (σ : ℂ →+* ℂ) {x : ι → 𝔸f E} (hx : x ∈ stdLattice E ι) :
    σ (semichar (E := E) x) = semichar (E := E) x := by
  rcases mul_self_eq_one_iff.1 (semichar_mul_self hx) with h1 | hneg
  · rw [h1, map_one]
  · rw [hneg, map_neg, map_one]

/-- `semichar` depends ONLY on `α * star α` (independent of both `j` and the `CMType`!):
for ANY two `CMType E` instances `c₁, c₂` and `W₁ : @WeilData E _ c₁`, `W₂ : @WeilData E _ c₂`
with `W₁.α * star W₁.α = W₂.α * star W₂.α`, `@semichar E ι _ c₁ W₁ _ x = @semichar E ι _ c₂ W₂ _ x`
for EVERY `x : ι → 𝔸f E`. -/
lemma semichar_eq_of_alpha_norm_eq {E ι : Type*} [Field E] [Fintype ι]
    (c₁ c₂ : CMType E) (W₁ : @WeilData E _ c₁) (W₂ : @WeilData E _ c₂)
    (hα : (@WeilData.α E _ c₁ W₁).val * star (@WeilData.α E _ c₁ W₁).val =
      (@WeilData.α E _ c₂ W₂).val * star (@WeilData.α E _ c₂ W₂).val)
    (x : ι → 𝔸f E) :
    @semichar E ι _ c₁ W₁ _ x = @semichar E ι _ c₂ W₂ _ x := by
  rw [@semichar_eq_ψf E ι _ c₁ W₁ _ x, @semichar_eq_ψf E ι _ c₂ W₂ _ x]
  have h_dot (a : 𝔸f E) : star (a • x) ⬝ᵥ (a • x) = (a * star a) * (star x ⬝ᵥ x) := by
    simp only [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul]
    ring
  rw [h_dot (@WeilData.α E _ c₁ W₁).val, h_dot (@WeilData.α E _ c₂ W₂).val, hα]

/-- Exact characterization of `selfDualAddChar` equality across two `WeilData` instances (even on
distinct `CMType`s of the same field `E`): equality of characters iff equality of
`algebraMap j * α * star α`. -/
lemma selfDualAddChar_eq_iff_param_eq {E : Type*} [Field E]
    (c₁ c₂ : CMType E) (W₁ : @WeilData E _ c₁) (W₂ : @WeilData E _ c₂) :
    (∀ z : 𝔸f E, @selfDualAddChar E _ c₁ W₁ z = @selfDualAddChar E _ c₂ W₂ z) ↔
      algebraMap E (𝔸f E) (@WeilData.j E _ c₁ W₁) * (@WeilData.α E _ c₁ W₁).val *
          star (@WeilData.α E _ c₁ W₁).val =
        algebraMap E (𝔸f E) (@WeilData.j E _ c₂ W₂) * (@WeilData.α E _ c₂ W₂).val *
          star (@WeilData.α E _ c₂ W₂).val := by
  constructor
  · intro h
    refine eq_of_forall_ψf_mul_eq fun t ↦ Subtype.ext ?_
    have ht := h t
    simp only [selfDualAddChar_apply] at ht
    rwa [mul_comm t _, mul_comm t _]
  · intro h z
    simp only [selfDualAddChar_apply, h]

/-- Exact characterization of `σ`-conjugation of `selfDualAddChar` across two `WeilData` instances
on possibly distinct `CMType`s of `E` via the cyclotomic multiplier `κ`. -/
lemma map_selfDualAddChar_iff_param_eq {E : Type*} [Field E]
    (c₁ c₂ : CMType E) (W₁ : @WeilData E _ c₁) (W₂ : @WeilData E _ c₂)
    {σ : ℂ →+* ℂ} {κ : 𝔸f E} (hψ : ∀ z : 𝔸f E, σ (ψf E z) = ψf E (κ * z)) :
    (∀ z : 𝔸f E, σ (@selfDualAddChar E _ c₁ W₁ z) = @selfDualAddChar E _ c₂ W₂ z) ↔
      κ * (algebraMap E (𝔸f E) (@WeilData.j E _ c₁ W₁) * (@WeilData.α E _ c₁ W₁).val *
          star (@WeilData.α E _ c₁ W₁).val) =
        algebraMap E (𝔸f E) (@WeilData.j E _ c₂ W₂) * (@WeilData.α E _ c₂ W₂).val *
          star (@WeilData.α E _ c₂ W₂).val := by
  constructor
  · intro h
    refine eq_of_forall_ψf_mul_eq fun t ↦ Subtype.ext ?_
    have ht := h t
    simp only [selfDualAddChar_apply, hψ] at ht
    have hL : t * (κ * (algebraMap E (𝔸f E) (@WeilData.j E _ c₁ W₁) *
        (@WeilData.α E _ c₁ W₁).val * star (@WeilData.α E _ c₁ W₁).val)) =
        κ * (algebraMap E (𝔸f E) (@WeilData.j E _ c₁ W₁) *
          (@WeilData.α E _ c₁ W₁).val * star (@WeilData.α E _ c₁ W₁).val * t) := by ring
    have hR : t * (algebraMap E (𝔸f E) (@WeilData.j E _ c₂ W₂) *
        (@WeilData.α E _ c₂ W₂).val * star (@WeilData.α E _ c₂ W₂).val) =
        algebraMap E (𝔸f E) (@WeilData.j E _ c₂ W₂) *
          (@WeilData.α E _ c₂ W₂).val * star (@WeilData.α E _ c₂ W₂).val * t := by ring
    rw [hL, hR]
    exact ht
  · intro h z
    simp only [selfDualAddChar_apply, hψ]
    congr 2
    rw [← h]
    ring

/-- **Heisenberg cocycle transport from `selfDualAddChar` conjugation along any field isomorphism
`φE : E ≃+* E'`:** eliminates repeated `two_mul_half` / `adeleMap_star` cocycle proofs in
`PhysicalThetaTransport`, `ConjugateDatum`, and `CMReciprocityTransport`. -/
lemma map_selfDualAddChar_cocycle {E E' : Type*} [Field E] [CMType E] [WeilData E]
    [Field E'] [CMType E'] [WeilData E']
    (φE : E ≃+* E') {σ : ℂ →+* ℂ}
    (hsd : ∀ z : 𝔸f E, σ (selfDualAddChar E z) = selfDualAddChar E' (adeleMap φE.toRingHom z))
    {n : Type*} [Fintype n] (x y : n → 𝔸f E) :
    σ (selfDualAddChar E (half * star y ⬝ᵥ x)) =
      selfDualAddChar E' (half * star (adeleMap φE.toRingHom ∘ y) ⬝ᵥ (adeleMap φE.toRingHom ∘ x)) := by
  have h_half : adeleMap φE.toRingHom (half : 𝔸f E) = (half : 𝔸f E') := by
    have h2 : (2 : 𝔸f E') * adeleMap φE.toRingHom (half : 𝔸f E) = 1 := by
      simpa [map_mul, map_ofNat, map_one] using
        congrArg (adeleMap φE.toRingHom) (two_mul_half (E := E))
    calc adeleMap φE.toRingHom (half : 𝔸f E)
        = (half : 𝔸f E') * ((2 : 𝔸f E') * adeleMap φE.toRingHom (half : 𝔸f E)) := by
            rw [← mul_assoc, mul_comm (half : 𝔸f E'), two_mul_half, one_mul]
      _ = (half : 𝔸f E') := by rw [h2, mul_one]
  rw [hsd]
  congr 1
  simp only [dotProduct, map_mul, h_half, map_sum, Pi.star_apply, adeleMap_star φE.toRingHom,
    Function.comp_apply]

/-- **Exact period-representative shift identity for the Heisenberg translation phase
`ζ(u, y) = (selfDualAddChar (half * star u ⬝ᵥ y))⁻¹ * (semichar u)⁻¹`**
(used in `GeometricCMJetConjugation.isRankOneVacuumJetConj_of_signedCharts` when shifting the
rational torsion representative `γ' ↦ γ' + l` by a period `w = finiteImage l ∈ stdLattice`):
for any `u, w ∈ stdLattice E ι` and any `y : ι → 𝔸f E`,
`(selfDualAddChar (half * star (u - w) ⬝ᵥ (y + w)))⁻¹ * (semichar (u - w))⁻¹ =
  ((selfDualAddChar (half * star u ⬝ᵥ y))⁻¹ * (semichar u)⁻¹) *
    (selfDualAddChar (half * star w ⬝ᵥ y) * semichar w)`. -/
lemma translationPhase_sub_period {E ι : Type*} [Field E] [CMType E] [WeilData E] [Fintype ι]
    {u w : ι → 𝔸f E} (hu : u ∈ stdLattice E ι) (hw : w ∈ stdLattice E ι) (y : ι → 𝔸f E) :
    (selfDualAddChar E (half * star (u - w) ⬝ᵥ (y + w)) : ℂ)⁻¹ * (semichar (E := E) (u - w))⁻¹ =
      ((selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ)⁻¹ * (semichar (E := E) u)⁻¹) *
        ((selfDualAddChar E (half * star w ⬝ᵥ y) : ℂ) * semichar (E := E) w) := by
  have huw : u - w ∈ stdLattice E ι := sub_mem hu hw
  have h_semi_add : semichar (E := E) (u - w) * semichar (E := E) w *
      selfDualAddChar E (half * star w ⬝ᵥ (u - w)) = semichar (E := E) u := by
    have h1 := semichar_add (E := E) (u - w) w
    have h_tr : selfDualAddChar E (star traceOneAdele * star w ⬝ᵥ (u - w)) = 1 :=
      selfDualAddChar_eq_one_of_mem (mul_mem (star_mem_Ô traceOneAdele_mem)
        (star_dotProduct_mem huw hw))
    simpa only [sub_add_cancel, h_tr, one_mul, finHeisenberg] using h1
  have h_cancel_cross :
      (selfDualAddChar E (half * star (u - w) ⬝ᵥ w) : ℂ) *
        (selfDualAddChar E (half * star w ⬝ᵥ (u - w)) : ℂ)⁻¹ = 1 := by
    have hstar : star (half * star w ⬝ᵥ (u - w)) = half * star (u - w) ⬝ᵥ w := by
      rw [star_mul', star_half, ← star_dotProduct, mul_comm]
    have h_inv_star :
        (selfDualAddChar E (half * star (u - w) ⬝ᵥ w) : ℂ) =
          (selfDualAddChar E (half * star w ⬝ᵥ (u - w)) : ℂ)⁻¹ := by
      rw [← hstar, selfDualAddChar_star, AddChar.map_neg_eq_inv]
    have h_sq :
        (selfDualAddChar E (half * star w ⬝ᵥ (u - w)) : ℂ) *
          (selfDualAddChar E (half * star w ⬝ᵥ (u - w)) : ℂ) = 1 := by
      rw [← AddChar.map_add_eq_mul]
      have h2 : half * star w ⬝ᵥ (u - w) + half * star w ⬝ᵥ (u - w) = star w ⬝ᵥ (u - w) := by
        have h2h : half + half = (1 : 𝔸f E) := by
          simpa [two_mul] using two_mul_half (E := E)
        calc half * star w ⬝ᵥ (u - w) + half * star w ⬝ᵥ (u - w)
            = (half + half) * (star w ⬝ᵥ (u - w)) := by ring
          _ = star w ⬝ᵥ (u - w) := by rw [h2h, one_mul]
      rw [h2, selfDualAddChar_eq_one_of_mem (star_dotProduct_mem huw hw)]
    have hne : (selfDualAddChar E (half * star w ⬝ᵥ (u - w)) : ℂ) ≠ 0 := by
      intro h0
      rw [h0, mul_zero] at h_sq
      exact zero_ne_one h_sq
    rw [h_inv_star, ← mul_inv, h_sq, inv_one]
  have h_prod :
      (selfDualAddChar E (half * star (u - w) ⬝ᵥ (y + w)) : ℂ) * semichar (E := E) (u - w) *
        ((selfDualAddChar E (half * star w ⬝ᵥ y) : ℂ) * semichar (E := E) w) =
      (selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) * semichar (E := E) u := by
    have h_dot_split :
        half * star (u - w) ⬝ᵥ (y + w) + half * star w ⬝ᵥ y =
          half * star u ⬝ᵥ y + half * star (u - w) ⬝ᵥ w := by
      simp only [star_sub, sub_dotProduct, dotProduct_add]
      ring
    have h_char_mul :
        (selfDualAddChar E (half * star (u - w) ⬝ᵥ (y + w)) : ℂ) *
          (selfDualAddChar E (half * star w ⬝ᵥ y) : ℂ) =
        (selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) *
          (selfDualAddChar E (half * star (u - w) ⬝ᵥ w) : ℂ) := by
      rw [← AddChar.map_add_eq_mul, h_dot_split, AddChar.map_add_eq_mul]
    have hne_cross : (selfDualAddChar E (half * star w ⬝ᵥ (u - w)) : ℂ) ≠ 0 := by
      intro h0
      rw [h0, _root_.inv_zero, mul_zero] at h_cancel_cross
      exact zero_ne_one h_cancel_cross
    have h_semi_mul :
        semichar (E := E) (u - w) * semichar (E := E) w =
          semichar (E := E) u * (selfDualAddChar E (half * star w ⬝ᵥ (u - w)) : ℂ)⁻¹ := by
      apply mul_right_cancel₀ hne_cross
      rw [mul_assoc (semichar (E := E) u), inv_mul_cancel₀ hne_cross, mul_one]
      exact h_semi_add
    calc (selfDualAddChar E (half * star (u - w) ⬝ᵥ (y + w)) : ℂ) * semichar (E := E) (u - w) *
          ((selfDualAddChar E (half * star w ⬝ᵥ y) : ℂ) * semichar (E := E) w)
        = ((selfDualAddChar E (half * star (u - w) ⬝ᵥ (y + w)) : ℂ) *
            (selfDualAddChar E (half * star w ⬝ᵥ y) : ℂ)) *
          (semichar (E := E) (u - w) * semichar (E := E) w) := by ring
      _ = ((selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) *
            (selfDualAddChar E (half * star (u - w) ⬝ᵥ w) : ℂ)) *
          (semichar (E := E) u * (selfDualAddChar E (half * star w ⬝ᵥ (u - w)) : ℂ)⁻¹) := by
          rw [h_char_mul, h_semi_mul]
      _ = ((selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) * semichar (E := E) u) *
          ((selfDualAddChar E (half * star (u - w) ⬝ᵥ w) : ℂ) *
            (selfDualAddChar E (half * star w ⬝ᵥ (u - w)) : ℂ)⁻¹) := by ring
      _ = (selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) * semichar (E := E) u := by
          rw [h_cancel_cross, mul_one]
  have hne1 : (selfDualAddChar E (half * star (u - w) ⬝ᵥ (y + w)) : ℂ) *
      semichar (E := E) (u - w) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h_prod
    have hsu : semichar (E := E) u ≠ 0 := by
      intro hs0
      have := semichar_mul_self hu
      rw [hs0, mul_zero] at this
      exact zero_ne_one this
    have hcu : (selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) ≠ 0 := by
      intro hc0
      have hnorm : ‖(selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ)‖ = 1 :=
        norm_selfDualAddChar _
      rw [hc0, _root_.norm_zero] at hnorm
      exact zero_ne_one hnorm
    exact mul_ne_zero hcu hsu h_prod.symm
  have hne2 : (selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) * semichar (E := E) u ≠ 0 := by
    intro h0
    rw [h0] at h_prod
    exact hne1 (by
      have hsw : semichar (E := E) w ≠ 0 := by
        intro hs0
        have := semichar_mul_self hw
        rw [hs0, mul_zero] at this
        exact zero_ne_one this
      have hcw : (selfDualAddChar E (half * star w ⬝ᵥ y) : ℂ) ≠ 0 := by
        intro hc0
        have hnorm : ‖(selfDualAddChar E (half * star w ⬝ᵥ y) : ℂ)‖ = 1 :=
          norm_selfDualAddChar _
        rw [hc0, _root_.norm_zero] at hnorm
        exact zero_ne_one hnorm
      exact (mul_eq_zero.1 h_prod).resolve_right (mul_ne_zero hcw hsw))
  rw [← mul_inv, ← mul_inv]
  apply mul_left_cancel₀ hne1
  rw [mul_inv_cancel₀ hne1]
  apply mul_left_cancel₀ hne2
  calc ((selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) * semichar (E := E) u) * 1
      = (selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) * semichar (E := E) u := mul_one _
    _ = (selfDualAddChar E (half * star (u - w) ⬝ᵥ (y + w)) : ℂ) * semichar (E := E) (u - w) *
          ((selfDualAddChar E (half * star w ⬝ᵥ y) : ℂ) * semichar (E := E) w) := h_prod.symm
    _ = ((selfDualAddChar E (half * star (u - w) ⬝ᵥ (y + w)) : ℂ) * semichar (E := E) (u - w)) *
          (((selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) * semichar (E := E) u) *
            ((selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) * semichar (E := E) u)⁻¹ *
            ((selfDualAddChar E (half * star w ⬝ᵥ y) : ℂ) * semichar (E := E) w)) := by
          rw [mul_inv_cancel₀ hne2, one_mul]
    _ = ((selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) * semichar (E := E) u) *
          (((selfDualAddChar E (half * star (u - w) ⬝ᵥ (y + w)) : ℂ) * semichar (E := E) (u - w)) *
            (((selfDualAddChar E (half * star u ⬝ᵥ y) : ℂ) * semichar (E := E) u)⁻¹ *
              ((selfDualAddChar E (half * star w ⬝ᵥ y) : ℂ) * semichar (E := E) w))) := by ring

end stdLattice

end CharacterAndSemichar

end New

end
