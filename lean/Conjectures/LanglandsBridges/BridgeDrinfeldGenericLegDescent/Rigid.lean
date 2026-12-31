import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Scale
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Orbit
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Stable
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Fixed

namespace GD
set_option maxHeartbeats 400000 in
theorem rigid {k Ω : Type} [Field k] [Fintype k] [Field Ω] [Algebra k Ω] [IsAlgClosed Ω]
    (B : IntermediateField k Ω) [IsAlgClosed B] (t : Ω) (ht : Transcendental B t)
    (ha : ∀ a : Ω, IsAlgebraic (Algebra.adjoin B {t}) a) (σ : Ω ≃ₐ[k] Ω)
    (hb : ∀ b ∈ B, σ b = b ^ Fintype.card k) (hs : σ t = t)
    (z : Ω) (S : Finset Ω)
    (hfix : ∀ τ : Ω ≃ₐ[B] Ω, τ t = t → (∀ a ∈ S, τ a = a) →
      ∀ n : ℕ, τ ((σ ^ n) z) = (σ ^ n) z)
    (g : Ω ≃ₐ[k] Ω) (gB : ∀ b ∈ B, g b = b)
    (gt : ∀ y, IsAlgebraic (Algebra.adjoin k {t}) y → g y = y) : g z = z := by
  obtain ⟨r,M,hr,hM,hm⟩ := orbit B t ha σ hb hs z S hfix
  obtain ⟨c,d,hc,hcA,h1,h2⟩ := scale B t ht (z ^ r) (ha _)
  have ha' (n : ℕ) : (σ ^ n) c ∈ Algebra.adjoin B {t} := by
    induction n with
    | zero => simpa using hcA
    | succ n ih => rw [pow_succ']; exact mapsAdjoin B t σ hb hs _ ih
  have hm' (n : ℕ) : (σ ^ n) (c * z ^ r) ∈ M := by
    rw [map_mul]
    refine M.mul_mem ?_ (hm n)
    exact M.algebraMap_mem (⟨_, IntermediateField.algebra_adjoin_le_adjoin B {t} (ha' n)⟩ :
      IntermediateField.adjoin B {t})
  have hz := stable B t ht σ hb hs _ M hm' d (integralIterate B t σ hb hs h1 h2)
  have hu : g t = t := gt t (isAlgebraic_algebraMap
    (⟨_,Algebra.self_mem_adjoin_singleton k t⟩ : Algebra.adjoin k ({t} : Set Ω)))
  have hgc : g c = c := by
    clear hz h1 h2 hm' ha' hc
    induction hcA using Algebra.adjoin_induction with
    | mem y hy => rwa [Set.mem_singleton_iff.mp hy]
    | algebraMap b => exact gB b.val b.property
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | mul x y _ _ hx hy => rw [map_mul,hx,hy]
  have hg : g (c * z ^ r) = c * z ^ r := by
    generalize c * z ^ r = y at hz ⊢
    induction hz using Submodule.span_induction with
    | mem y hy => exact gt y (fixedLeg B t y ht (ha y) σ hb hs hy)
    | zero => exact map_zero g
    | add x y _ _ hx hy => rw [map_add,hx,hy]
    | smul b y _ hy =>
      rw [Algebra.smul_def,map_mul,hy,show g (algebraMap B Ω b) = _ from gB b.val b.property]
      rfl
  rw [map_mul,hgc,map_pow] at hg
  exact hr (mul_left_cancel₀ hc hg)
end GD
