import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection

open HFD.Cyclic

theorem CPR.normed (A I Ω : Type) [Group A] (f h : A → ℂ) (D : Subgroup A)
    (R : I → Finset A) (c : I → ℂ) (lab : A → Ω)
    (hl : ∀ x y, lab x = lab y ↔ x⁻¹*y ∈ D) (hm : h ∈ Z f) (hn : h ≠ 0)
    (hf : ∀ g∈D, T g h = h) (he : ∀ i, ∑ g∈R i, T g h = c i • h)
    (hir : ∀ v∈Z h, v ≠ 0 → Z v = Z h) :
    ∃ (x₁ : A) (u : Ω → ℂ), let F := fun x => u (lab x)
      F x₁ = 1 ∧ F ∈ Z f ∧ (∀ g∈D, T g F = F) ∧
      (∀ i x, (∑ g∈R i, F (x*g)) = c i * F x) ∧ ∀ v∈Z F, v ≠ 0 → Z v = Z F := by
  classical
  obtain ⟨x₁,hx⟩ : ∃ x, h x ≠ 0 := by
    by_contra! hz
    exact hn (funext hz)
  let α := (h x₁)⁻¹
  let w := α • h
  have hw : w x₁ = 1 := inv_mul_cancel₀ hx
  have hne : w ≠ 0 := fun e => one_ne_zero (hw.symm.trans (congrFun e x₁))
  have hfix (g : A) (hg : g ∈ D) : T g w = w := congrArg (fun b => α • b) (hf g hg)
  have hfac : Function.FactorsThrough w lab := by
    intro x y hxy
    have eq : w (x * (x⁻¹*y)) = w x := congrFun (hfix _ ((hl x y).mp hxy)) x
    rw [mul_inv_cancel_left] at eq
    exact eq.symm
  refine ⟨x₁,Function.extend lab w 0,?_⟩
  intro F
  have eF : F = w := funext fun x => hfac.extend_apply 0 x
  rw [eF]
  refine ⟨hw,(Z f).smul_mem α hm,hfix,?_,?_⟩
  · intro i x
    have heq := congrFun (he i) x
    rw [Finset.sum_apply] at heq
    change ∑ g∈R i, h (x*g) = c i * h x at heq
    change (∑ g∈R i, α * h (x*g)) = c i * (α * h x)
    rw [← Finset.mul_sum,heq,mul_left_comm]
  · rw [hir w ((Z h).smul_mem α (memZ h)) hne]
    exact hir