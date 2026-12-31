import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Ground
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Induct

namespace GD
variable {k F L Ω I : Type} [Field k] [Fintype k] [Field F] [Algebra k F]
    [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
    [Field Ω] [Algebra k Ω] [IsAlgClosed Ω] [IsAlgClosed L]
    (t : F) (u : I → L →ₐ[k] Ω) (φ : L ≃ₐ[k] L)
    (W : Subgroup ((L ≃ₐ[k] L) × Multiplicative ℤ))
    (D : Subgroup ((Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)))
    (hφ : ∀ z, φ z = z ^ Fintype.card k)
    (hW : ∀ w, w ∈ W ↔ ((∀ a : F, w.1 (algebraMap F L a) = algebraMap F L a) ∧
        ∀ z : L, IsAlgebraic k z → w.1 z = (φ ^ (-w.2.toAdd)) z))
    (hd : ∀ d : Multiplicative ℤ, ∃ w : W, w.val.2 = d)
    (hD : ∀ g, g ∈ D ↔ (∀ z : Ω, IsAlgebraic k z → g.1 z = z) ∧
      ∀ i a, g.1 (u i (algebraMap F L a)) = u i ((φ ^ (g.2 i).toAdd) (algebraMap F L a)))

include hW hd hD hφ in
set_option maxHeartbeats 400000 in
theorem shift [Fintype I]
    (hL : ∀ z : L, IsAlgebraic (Algebra.adjoin k {algebraMap F L t}) z)
    (hx : IsTranscendenceBasis k (fun i => u i (algebraMap F L t))) (i : I) :
    let x := fun l => u l (algebraMap F L t)
    let B := cl (k := k) x {i}ᶜ
    ∃ (d : D) (σ : Ω ≃ₐ[k] Ω), (∀ b ∈ B, σ b = b ^ Fintype.card k) ∧
      σ (x i) = x i ∧ ∀ y, σ y = (d.val.1 y) ^ Fintype.card k := by
  classical
  intro x B
  obtain ⟨w,hw⟩ := hd (Multiplicative.ofAdd (-1))
  have h := (hW _).mp w.property
  let v := φ⁻¹ * w.val.1
  have hv (z : L) (hz : IsAlgebraic k z) : v z = z := by
    change φ⁻¹ (w.val.1 z) = z
    rw [h.2 z hz,hw]
    change φ⁻¹ ((φ ^ (- (-1 : ℤ))) z) = z
    rw [neg_neg,zpow_one]
    exact φ.symm_apply_apply z
  obtain ⟨g,hg,hf⟩ := single B (u i) (algebraMap F L t) hL (cl_compl_trans x hx i)
    (cl_compl_alg x hx i) v hv (fun z hz => constCl x _ _ (hz.algHom (u i)))
  let l : I → Multiplicative ℤ := fun j => if j = i then Multiplicative.ofAdd (-1) else 1
  have hd' : (g,l) ∈ D := by
    apply (hD _).mpr
    refine ⟨fun z hz => hf z (constCl x _ _ hz),?_⟩
    intro j a
    change g (u j (algebraMap F L a)) = u j ((φ ^ (l j).toAdd) (algebraMap F L a))
    by_cases e : j = i
    · subst j
      rw [hg, show l i = Multiplicative.ofAdd (-1) by simp [l]]
      change u i (φ⁻¹ (w.val.1 (algebraMap F L a))) = u i ((φ ^ (-1 : ℤ)) _)
      rw [h.1,zpow_neg,zpow_one]
    · have hm : u j (algebraMap F L a) ∈ B := by
        rw [show B = cl (k := k) x {i}ᶜ from rfl,mem_cl_iff]
        have hl : Algebra.adjoin k ({x j} : Set Ω) ≤ Algebra.adjoin k (x '' {i}ᶜ) :=
          Algebra.adjoin_mono (Set.singleton_subset_iff.mpr ⟨j,e,rfl⟩)
        exact (transfer (u j) (D := k) (hL (algebraMap F L a))).tower_top_of_subalgebra_le hl
      rw [hf _ hm, show (l j).toAdd = 0 by simp [l,e],zpow_zero]
      rfl
  let f := FiniteField.frobeniusAlgHom k Ω
  have hs : Function.Surjective f := fun z => IsAlgClosed.exists_pow_nat_eq z
    (Fintype.card_pos (α := k))
  let σ := g.trans (AlgEquiv.ofBijective f ⟨f.injective,hs⟩)
  refine ⟨⟨(g,l),hd'⟩,σ,fun y hy => ?_,?_,fun _ => rfl⟩
  · change (g y) ^ Fintype.card k = _
    rw [hf y hy]
  · change g (u i (algebraMap F L t)) ^ Fintype.card k = _
    rw [hg,← map_pow,← hφ]
    change u i (φ (φ⁻¹ (w.val.1 (algebraMap F L t)))) = _
    rw [show ∀ z, φ (φ⁻¹ z) = z from φ.apply_symm_apply,h.1]

end GD
