import Mathlib

/-!
# L-generalized-ramanujan-period-indicator

Manuscript: EDGE-Public, `function-field-ramanujan-and-reciprocity`,
`02-local-parameters/paper.md#L186` (Volume 2, Appendix A.1).
Periodizing a single level indicator: the number of contributing indices in a
coset is either `0` or the order of the stabilizer `{b ∈ Γ : h⁻¹ b h ∈ K}` of
the chosen coset (different cosets may have different stabilizers).

Proof route: split on whether some contributing index `a ∈ Γ`
(`h⁻¹ * (a * x) ∈ K`) exists.
* If yes, right multiplication by `a⁻¹` maps the contributing set
  `T = {c ∈ Γ : h⁻¹ c x ∈ K}` bijectively onto the stabilizer
  `S = {b ∈ Γ : h⁻¹ b h ∈ K}`, with inverse given by right multiplication
  by `a` (so `Nat.card T = Nat.card S` by `Nat.card_congr`).
* If no, `T` is empty, hence `Nat.card T = 0`.
-/

theorem Conjectures.GeneralizedRamanujan.PeriodIndicator : (by
  classical
  exact ∀ (G : Type) [Group G] (K : Subgroup G) (Γ : Subgroup G) (h x : G), Finite {b : Γ // h⁻¹*b.val*h ∈ K} → Finite {c : Γ // h⁻¹*(c.val*x) ∈ K} ∧ Nat.card {c : Γ // h⁻¹*(c.val*x) ∈ K} = if ∃ a : Γ, h⁻¹*(a.val*x) ∈ K then Nat.card {b : Γ // h⁻¹*b.val*h ∈ K} else 0) := by
  classical
  intro G _ K Γ h x hfin
  by_cases hex : ∃ a : Γ, h⁻¹ * (a.val * x) ∈ K
  · -- a contributing index exists: right multiplication by `a⁻¹` is a bijection T ≃ S
    obtain ⟨a, ha⟩ := hex
    have hT : ∀ c : {c : Γ // h⁻¹ * (c.val * x) ∈ K},
        h⁻¹ * ((c.val * a⁻¹ : Γ) : G) * h ∈ K := by
      intro c
      have key : h⁻¹ * ((c.val * a⁻¹ : Γ) : G) * h
          = (h⁻¹ * (c.val * x)) * (h⁻¹ * (a.val * x))⁻¹ := by
        simp only [Subgroup.coe_mul, Subgroup.coe_inv]
        group
      rw [key]
      exact K.mul_mem c.2 (K.inv_mem ha)
    have hS : ∀ b : {b : Γ // h⁻¹ * b.val * h ∈ K},
        h⁻¹ * (((b.val * a : Γ) : G) * x) ∈ K := by
      intro b
      have key : h⁻¹ * (((b.val * a : Γ) : G) * x)
          = (h⁻¹ * b.val * h) * (h⁻¹ * (a.val * x)) := by
        simp only [Subgroup.coe_mul]
        group
      rw [key]
      exact K.mul_mem b.2 ha
    let e : {c : Γ // h⁻¹ * (c.val * x) ∈ K} ≃ {b : Γ // h⁻¹ * b.val * h ∈ K} :=
      { toFun := fun c => ⟨c.val * a⁻¹, hT c⟩
        invFun := fun b => ⟨b.val * a, hS b⟩
        left_inv := by
          intro c
          ext
          show (((c.val * a⁻¹ : Γ) * a : Γ) : G) = c.val
          simp
        right_inv := by
          intro b
          ext
          show (((b.val * a : Γ) * a⁻¹ : Γ) : G) = b.val
          simp }
    refine ⟨?_, ?_⟩
    · exact e.symm.finite_iff.mp hfin
    · rw [ite_eq_left ⟨a, ha⟩]
      exact Nat.card_congr e
  · -- no contributing index: the contributing set is empty
    have hempty : IsEmpty {c : Γ // h⁻¹ * (c.val * x) ∈ K} :=
      ⟨fun c => hex ⟨c.val, c.2⟩⟩
    have _inst : IsEmpty {c : Γ // h⁻¹ * (c.val * x) ∈ K} := hempty
    refine ⟨inferInstance, ?_⟩
    rw [ite_eq_right hex]
    exact Nat.card_eq_zero.mpr (Or.inl hempty)
