import Mathlib

namespace GoldbachResearch.ChenBoxMass

open Finset Filter
open scoped BigOperators Classical

/-- One congruence class in the upper slice of the public box. -/
def targets (N : ℕ) : Finset ℕ :=
  (Icc ((173*N+599)/600) (175*N/600-1)).image (fun j => 6*j+4)

theorem mem_targets_bounds {m N : ℕ} (hN : 600 ≤ N) (hm : m ∈ targets N) :
    173*N ≤ 100*m ∧ 4*m ≤ 7*N ∧ m%6=4 := by
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hm
  obtain ⟨hl,hu⟩ := mem_Icc.mp hj
  omega

theorem targets_card (N : ℕ) (hN : 2400 ≤ N) : N ≤ 400 * (targets N).card := by
  rw [targets, card_image_of_injective _ (fun a b (h : 6*a+4=6*b+4) => by omega), Nat.card_Icc]
  omega

/-- Every ordered pair occurs for exactly one target. Both coordinates may
therefore be localized before taking the square root of the total mass. -/
theorem summed_convolution_le_sq (D I : Finset ℕ) (O : ℕ → Finset ℕ)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p)
    (hloc : ∀ m ∈ D, ∀ p ∈ O m, p ≤ m ∧ p ∈ I ∧ m-p ∈ I) :
    (∑ m ∈ D, ∑ p ∈ O m, f p * f (m-p)) ≤ (∑ p ∈ I, f p)^2 := by
  classical
  let V := D.sigma O
  let e (v : (i : ℕ) × ℕ) := (v.2, v.1-v.2)
  have hmap : ∀ v ∈ V, e v ∈ I ×ˢ I := by
    rintro ⟨m,p⟩ hv
    obtain ⟨hm,hp⟩ := mem_sigma.mp hv
    exact mem_product.mpr (hloc m hm p hp).2
  have hinj : Set.InjOn e V := by
    rintro ⟨m,p⟩ hu ⟨n,q⟩ hv he
    obtain ⟨hm,hp⟩ := mem_sigma.mp hu
    obtain ⟨hn,hq⟩ := mem_sigma.mp hv
    have hp' := (hloc m hm p hp).1
    have hq' := (hloc n hn q hq).1
    obtain ⟨e₁,e₂⟩ := Prod.mk.inj he
    change p=q at e₁
    change m-p=n-q at e₂
    have : m=n := by omega
    subst n; subst q; rfl
  calc
    _ = ∑ v ∈ V, f (e v).1 * f (e v).2 := sum_sigma' D O (fun m p => f p * f (m-p))
    _ ≤ ∑ v ∈ I ×ˢ I, f v.1 * f v.2 :=
      sum_le_sum_of_injOn e hinj (image_subset_iff.mpr hmap) (fun _ _ => le_rfl)
        (fun v _ _ => mul_nonneg (hf _) (hf _))
    _ = _ := by rw [sum_product' I I (fun p q => f p * f q), sq, sum_mul_sum]

/-- Removes an exceptional set of sublinear size from the given slice, and
turns the pointwise linear lower bound into a linear bound on one side. -/
theorem mass_of_good_targets {N : ℕ} (hN : 2400 ≤ N) (E I : Finset ℕ)
    (hE : (E.card : ℝ) ≤ N/800) (O : ℕ → Finset ℕ)
    (f : ℕ → ℝ) (hf : ∀ p, 0 ≤ f p) (c : ℝ) (hc : 0 < c)
    (hloc : ∀ m ∈ targets N, ∀ p ∈ O m, p ≤ m ∧ p ∈ I ∧ m-p ∈ I)
    (hlow : ∀ m ∈ targets N, m ∉ E → c*N ≤ ∑ p ∈ O m, f p * f (m-p)) :
    Real.sqrt (c/800) * N ≤ ∑ p ∈ I, f p := by
  let D := targets N \ E
  have hg : (N : ℝ)/800 ≤ D.card := by
    have h₁ := targets_card N hN
    have h₂ := card_le_card (show targets N ⊆ D ∪ E from fun x hx => by
      by_cases h : x ∈ E
      · exact mem_union_right _ h
      · exact mem_union_left _ (mem_sdiff.mpr ⟨hx,h⟩))
    have h₃ := h₂.trans (card_union_le D E)
    have h₄ : (N : ℝ) ≤ 400*((targets N).card : ℝ) := by exact_mod_cast h₁
    have h₅ : ((targets N).card : ℝ) ≤ (D.card : ℝ) + E.card := by exact_mod_cast h₃
    linarith
  have hsum : (N:ℝ)/800 * (c*N) ≤ (∑ p ∈ I, f p)^2 := calc
    _ ≤ (D.card : ℝ)*(c*N) := mul_le_mul_of_nonneg_right hg (by positivity)
    _ = ∑ _m ∈ D, c*N := by simp
    _ ≤ _ := sum_le_sum fun m hm => hlow m (mem_sdiff.mp hm).1 (mem_sdiff.mp hm).2
    _ ≤ _ := summed_convolution_le_sq D I O f hf (fun m hm => hloc m (mem_sdiff.mp hm).1)
  have hs : 0 ≤ ∑ p ∈ I, f p := sum_nonneg fun p _ => hf p
  have hsqrt := Real.sq_sqrt (show 0 ≤ c/800 by positivity)
  have he : (Real.sqrt (c/800)*(N:ℝ))^2 ≤ (∑ p ∈ I, f p)^2 := by
    rw [mul_pow,hsqrt]; linarith only [hsum]
  exact (sq_le_sq₀ (by positivity) hs).mp he

end GoldbachResearch.ChenBoxMass
