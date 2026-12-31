import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Action
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Restriction
import Conjectures.LanglandsBridges.BridgeDrinfeldGenericLegDescent.Extend

namespace GD
variable {k F L Ω I : Type} [Field k] [Field F] [Field L] [Field Ω] [Algebra k L] [Algebra k Ω]
    [Algebra k F] [Algebra F L] [IsScalarTower k F L] [IsAlgClosure F L] [IsAlgClosed L]
    [Nonempty I] (u : I → L →ₐ[k] Ω) (φ : L ≃ₐ[k] L)
    (W : Subgroup ((L ≃ₐ[k] L) × Multiplicative ℤ))
    (hW : ∀ w, w ∈ W ↔ ((∀ a : F, w.1 (algebraMap F L a) = algebraMap F L a) ∧
        ∀ z : L, IsAlgebraic k z → w.1 z = (φ ^ (-w.2.toAdd)) z))

theorem invF (d : ℤ) (z : L) : (φ ^ (-d)) ((φ ^ d) z) = z := by
  rw [zpow_neg]
  exact (φ ^ d).symm_apply_apply _

theorem powEq [Fintype k] (hφ : ∀ z, φ z = z ^ Fintype.card k)
    (a b : L →ₐ[k] Ω) {x : L} (h : a x = b x) (d : ℤ) :
    a ((φ ^ d) x) = b ((φ ^ d) x) := by
  have e (y : L) (hy : a y = b y) : a (φ y) = b (φ y) := by
    rw [hφ,map_pow,map_pow,hy]
  have i (y : L) (hy : a y = b y) : a (φ⁻¹ y) = b (φ⁻¹ y) := by
    have z : a (φ⁻¹ y) ^ Fintype.card k = b (φ⁻¹ y) ^ Fintype.card k := by
      rw [← map_pow a,← map_pow b,← hφ,show φ (φ⁻¹ y) = y from φ.apply_symm_apply y,hy]
    exact (FiniteField.frobeniusAlgHom k Ω).injective z
  induction d using Int.induction_on with
  | zero => simpa using h
  | succ n ih => rw [add_comm,zpow_add,zpow_one]; exact e _ ih
  | pred n ih => rw [sub_eq_neg_add,zpow_add,zpow_neg,zpow_one]; exact i _ ih

include hW in
theorem matchIff [Fintype k] (hφ : ∀ z, φ z = z ^ Fintype.card k)
    (g : (Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ)) :
    (∃ w, Matches u φ W g w) ↔ (∀ z : Ω, IsAlgebraic k z → g.1 z = z) ∧
       ∀ i a, g.1 (u i (algebraMap F L a)) =
         u i ((φ ^ (g.2 i).toAdd) (algebraMap F L a)) := by
  constructor
  · rintro ⟨w,hw⟩
    have he (i) := (hW (w i).val).mp (w i).property
    constructor
    · intro z hz
      let i : I := Classical.arbitrary I
      obtain ⟨x,rfl,hx⟩ := constantIn (u i) z hz
      let a := (g.2 i).toAdd
      have h := (hw i).2 ((φ ^ a) x)
      rw [(he i).2 ((φ ^ a) x) (hx.algHom (φ ^ a).toAlgHom),(hw i).1,invF] at h
      exact h.symm
    · intro i a
      let d := (g.2 i).toAdd
      have h : Commute (w i).val.1 φ := by
        ext x
        simp [AlgEquiv.mul_apply,hφ]
      have e := (hw i).2 ((φ ^ d) (algebraMap F L a))
      have e' := DFunLike.congr_fun (h.zpow_right d).eq (algebraMap F L a)
      rw [AlgEquiv.mul_apply,AlgEquiv.mul_apply,(he i).1] at e'
      rw [e', invF] at e
      exact e.symm
  · rintro ⟨hc,hf⟩
    have hh (i : I) : ∃ w : W, w.val.2 = g.2 i ∧
        ∀ z, u i (w.val.1 z) = g.1 (u i ((φ ^ (-(g.2 i).toAdd)) z)) := by
      let d := (g.2 i).toAdd
      let v := g.1.toAlgHom.comp ((u i).comp (φ ^ (-d)).toAlgHom)
      have e (a : F) : v (algebraMap F L a) = u i (algebraMap F L a) := by
        have H := powEq φ hφ (g.1.toAlgHom.comp (u i)) ((u i).comp (φ ^ d).toAlgHom)
          (x := algebraMap F L a) (hf i a) (-d)
        change v (algebraMap F L a) = u i ((φ ^ d) ((φ ^ (-d)) (algebraMap F L a))) at H
        rw [zpow_neg,show ∀ z, (φ ^ d) ((φ ^ d)⁻¹ z) = z from (φ ^ d).apply_symm_apply] at H
        exact H
      obtain ⟨σ,hσ,hv⟩ := restrictF (u i) v e
      refine ⟨⟨(σ,g.2 i),(hW _).mpr ⟨hσ,?_⟩⟩,rfl,hv⟩
      intro z hz
      apply (u i).injective
      change u i (σ z) = u i ((φ ^ (-d)) z)
      rw [hv]
      exact hc _ ((hz.algHom (φ ^ (-d)).toAlgHom).algHom (u i))
    choose w hw using hh
    exact ⟨w,hw⟩

include hW in
theorem fullGroup [Fintype k] [Fintype I] [IsAlgClosed Ω] (hφ : ∀ z, φ z = z ^ Fintype.card k)
    (t : F) (hb : IsTranscendenceBasis k (fun _ : Unit => algebraMap F L t))
    (hc : ∀ i h z, IsAlgebraic k z → u i z = u h z)
    (hi : AlgebraicIndependent k (fun i => u i (algebraMap F L t)))
    (ha : ∀ z : Ω, IsAlgebraic (Algebra.adjoin k (Set.range (fun i => u i (algebraMap F L t)))) z) :
    ∃ (D : Subgroup ((Ω ≃ₐ[k] Ω) × (I → Multiplicative ℤ))) (π : D →* (I → W)),
      (∀ g, g ∈ D ↔ (∀ z : Ω, IsAlgebraic k z → g.1 z = z) ∧
       ∀ i a, g.1 (u i (algebraMap F L a)) = u i ((φ ^ (g.2 i).toAdd) (algebraMap F L a))) ∧
      Function.Surjective π ∧ (∀ g : D, Matches u φ W g.val (π g)) ∧
      (∀ g : D, π g = 1 ↔ ∀ i z, g.val.1 (u i z) = u i z) := by
  obtain ⟨D,π,hD,hπ⟩ := action hφ u W
  have hD' := fun g => (hD g).trans (matchIff u φ W hW hφ g)
  refine ⟨D,π,hD',?_,hπ,?_⟩
  · intro w
    let v := fun i => (w i).val.1 * φ ^ (w i).val.2.toAdd
    have hv (i : I) (z : L) (hz : IsAlgebraic k z) : v i z = z := by
      let d := (w i).val.2.toAdd
      change (w i).val.1 ((φ ^ d) z) = z
      exact (((hW _).mp (w i).property).2 ((φ ^ d) z)
        (hz.algHom (φ ^ d).toAlgHom)).trans (invF φ d z)
    obtain ⟨g,hg⟩ := GD.extend (algebraMap F L t) hb u hc hi ha v hv
    let s := (g,fun i => (w i).val.2)
    have h : Matches u φ W s w := by
      intro i
      refine ⟨rfl,fun z => ?_⟩
      let d := (w i).val.2.toAdd
      change _ = g (u i ((φ ^ (-d)) z))
      rw [hg]
      change _ = u i ((w i).val.1 ((φ ^ d) ((φ ^ (-d)) z)))
      rw [zpow_neg,show (φ ^ d) ((φ ^ d)⁻¹ z) = z from (φ ^ d).apply_symm_apply z]
    let d : D := ⟨s,(hD s).mpr ⟨w,h⟩⟩
    exact ⟨d, uniqueMatch (hπ d) h⟩
  · intro g
    constructor
    · intro he i z
      have H := hπ g i
      rw [he] at H
      have h1 : g.val.2 i = 1 := H.1.symm
      have e := H.2 z
      rw [h1] at e
      change u i z = g.val.1 (u i ((φ ^ (- (0 : ℤ))) z)) at e
      simpa using e.symm
    · intro he
      refine uniqueMatch (hπ g) ?_
      intro i
      have H := ((hD' _).mp g.property).2 i t
      rw [he] at H
      have h0 := degreeZero Fintype.one_lt_card φ hφ (algebraMap F L t)
        (hb.1.transcendental ()) (g.val.2 i).toAdd ((u i).injective H.symm)
      have h1 : g.val.2 i = 1 := congrArg Multiplicative.ofAdd h0
      refine ⟨h1.symm,fun z => ?_⟩
      rw [h0,neg_zero,zpow_zero,he]
      rfl

end GD
