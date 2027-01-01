import Conjectures.LanglandsBridges.V4HeckeFinitePointwiseDetection
open HFD.Cyclic
namespace CPR
open Filter
set_option maxHeartbeats 400000 in
theorem patch (A I B Ω : Type) [Group A] [Countable Ω] (rad : B → A → Prop)
    (Δ : Subgroup A) (lab : A → Ω) (x₀ : A) (R : I → Finset A)
    (C : Subring ℂ) (c : I → C) (S : B → Finset A → Finset A) (χ : Δ →* Cˣ)
    (hyp : ∀ (D₀ : Finset C) (L : Finset A) (T : Finset I) (P : Finset B) (E : Finset Δ),
      ∃ (k : Type) (_ : Field k) (σ : C →+* k) (f : Ω → k),
        (∀ a∈D₀, a ≠ 0 → σ a ≠ 0) ∧ f (lab x₀) = 1 ∧
        (∀ δ∈E, ∀ x∈L, f (lab (δ.val*x)) = σ (χ δ).val * f (lab x)) ∧
        (∀ i∈T, ∀ x∈L, (∑ a∈R i, f (lab (x*a))) = σ (c i) * f (lab x)) ∧
        ∀ b∈P, ∀ W : Finset A, W ⊆ L → ∀ x∈W, ∀ y∈L, rad b y →
          (∑ a∈S b W, f (lab (a*y*x))) = 0) :
    ∃ f : Ω → ℂ, f (lab x₀) = 1 ∧
      (∀ δ : Δ, ∀ x, f (lab (δ.val*x)) = ((χ δ).val : ℂ) * f (lab x)) ∧
      (∀ i x, (∑ a∈R i, f (lab (x*a))) = (c i : ℂ) * f (lab x)) ∧
      ∀ b (W : Finset A), ∀ x∈W, ∀ y, rad b y → (∑ a∈S b W, f (lab (a*y*x))) = 0 := by
  classical
  let U := Finset C × Finset A × Finset I × Finset B × Finset Δ
  choose k inst σ f h using fun u : U => hyp u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2
  letI : ∀ u : U, Field (k u) := inst
  have inj (a : C) (ha : a ≠ 0) : ∀ᶠ u in atTop, σ u a ≠ 0 := by
    filter_upwards [eventually_ge_atTop (({a},∅,∅,∅,∅) : U)] with u hu
    exact (h u).1 a (hu.1 (Finset.mem_singleton_self _)) ha
  obtain ⟨T,π,hvar,hc,he⟩ := HFD.glue U k σ inj Ω (fun i u => f u i)
  let F : Ω → T := fun i => ⟨_,hvar i⟩
  let E (u : U) : T →+* k u := (Pi.evalRingHom k u).comp T.subtype
  have transfer (a b : T) (hab : ∀ᶠ u in atTop, E u a = E u b) : π a = π b := he a b hab
  refine ⟨fun i => π (F i), ?_, ?_, ?_, ?_⟩
  · rw [← map_one π]
    apply transfer
    exact Eventually.of_forall fun u => by rw [map_one]; exact (h u).2.1
  · intro δ x
    obtain ⟨hd,hd'⟩ := hc (χ δ).val
    rw [← hd', ← map_mul]
    apply transfer
    filter_upwards [eventually_ge_atTop ((∅,{x},∅,∅,{δ}) : U)] with u hu
    rw [map_mul]
    exact (h u).2.2.1 δ (hu.2.2.2.2 (by simp)) x (hu.2.1 (by simp))
  · intro i x
    obtain ⟨hci,hc'⟩ := hc (c i)
    rw [← hc', ← map_sum, ← map_mul]
    apply transfer
    filter_upwards [eventually_ge_atTop ((∅,{x},{i},∅,∅) : U)] with u hu
    rw [map_sum,map_mul]
    exact (h u).2.2.2.1 i (hu.2.2.1 (by simp)) x (hu.2.1 (by simp))
  · intro p W x hx y hy
    rw [← map_sum, ← map_zero π]
    apply transfer
    filter_upwards [eventually_ge_atTop ((∅,insert y W,∅,{p},∅) : U)] with u hu
    rw [map_sum,map_zero]
    exact (h u).2.2.2.2 p (hu.2.2.2.1 (by simp)) W
      (fun _ ha => hu.2.1 (Finset.mem_insert_of_mem ha)) x hx y (hu.2.1 (by simp)) hy
end CPR