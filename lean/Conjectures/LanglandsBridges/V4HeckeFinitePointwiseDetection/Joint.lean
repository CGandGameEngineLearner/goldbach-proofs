import Mathlib
open Filter
namespace HFD

theorem joint {C : Subring ℂ} (J : Type) [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (k : J → Type) [∀ i, Field (k i)] (σ : ∀ i, C →+* k i)
    (inj : ∀ a : C, a ≠ 0 → ∀ᶠ i in atTop, σ i a ≠ 0) :
    ∃ (K : Type) (_ : Field K) (π : (∀ i, k i) →+* K),
      (∀ a b, (∀ᶠ i in atTop, a i = b i) → π a = π b) ∧
      Function.Injective (π.comp (Pi.ringHom σ)) := by
  classical
  let I : Ideal (∀ i, k i) := Submodule.ofLinearComb (R := ∀ i, k i)
    {x : ∀ i, k i | ∀ᶠ i in atTop, x i = 0} ⟨0, Eventually.of_forall fun _ => rfl⟩ (by
      intro x hx y hy a b
      change ∀ᶠ i in atTop, a i * x i + b i * y i = 0
      exact (Eventually.and hx hy).mono fun i h => by rw [h.1,h.2,mul_zero,mul_zero,add_zero])
  have ne : I ≠ ⊤ := by
    intro he
    have h : (1 : ∀ i, k i) ∈ I := by rw [he]; trivial
    change ∀ᶠ i in atTop, (1 : k i) = 0 at h
    obtain ⟨i,hi⟩ := h.exists
    exact one_ne_zero hi
  obtain ⟨M,hm,hM⟩ := Ideal.exists_le_maximal I ne
  letI : M.IsMaximal := hm
  let π := Ideal.Quotient.mk M
  have he (a b : ∀ i, k i) (h : ∀ᶠ i in atTop, a i = b i) : π a = π b := by
    rw [← sub_eq_zero,← map_sub]
    apply (Ideal.Quotient.eq_zero_iff_mem).mpr
    apply hM
    exact h.mono fun i hi => sub_eq_zero.mpr hi
  letI := Ideal.Quotient.field M
  refine ⟨_,inferInstance,π,he, (injective_iff_map_eq_zero _).mpr ?_⟩
  intro a ha
  by_contra h
  have h1 := he ((fun i => σ i a) * fun i => (σ i a)⁻¹) 1
    ((inj a h).mono fun i h' => mul_inv_cancel₀ h')
  change π (fun i => σ i a) = 0 at ha
  rw [map_mul,ha,zero_mul,map_one] at h1
  exact zero_ne_one h1
end HFD
