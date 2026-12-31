import Mathlib
import Conjectures.LanglandsBridges.ProjectiveLiftsAndSelfTwists.Constants

namespace GD
open Polynomial

theorem constantsLift {k F L : Type} [Field k] [Fintype k] [Field F] [Algebra k F]
    [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L] [IsAlgClosure F L]
    (hc : ∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x)
    (ρ : L →ₐ[k] L) : ∃ s : Gal(L/F), ∀ z : L, IsAlgebraic k z → s z = ρ z := by
  classical
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  haveI : CompactSpace Gal(L/F) := PL.aut_compact F L
  have hρ (y : F) (hy : IsIntegral k y) : ρ (algebraMap F L y) = algebraMap F L y := by
    obtain ⟨b, rfl⟩ := hc y hy.isAlgebraic
    rw [← IsScalarTower.algebraMap_apply k F L, ρ.commutes]
  have hsingle (x : L) (hx : IsIntegral k x) : ∃ s : Gal(L/F), s x = ρ x := by
    have hx' : IsIntegral F x := hx.tower_top
    have he i := Polynomial.isIntegral_coeff_of_dvd _ _ (minpoly.monic hx)
      (minpoly.monic hx') (minpoly.dvd_map_of_isScalarTower k F x) i
    have h : IsConjRoot F x (ρ x) := by
      rw [isConjRoot_iff_aeval_eq_zero hx']
      have hh := congrArg ρ (minpoly.aeval F x)
      rw [aeval_def, eval₂_eq_sum_range, map_sum, map_zero] at hh
      rw [aeval_def, eval₂_eq_sum_range, ← hh]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_mul, map_pow, hρ _ (he i)]
    exact h.symm.exists_algEquiv
  let J := algebraicClosure k L
  let D := fun x : J => {s : Gal(L/F) | s x = ρ x}
  have hD (x : J) : IsClosed (D x) :=
    isOpen_compl_iff.mp (PL.aut_local (F := F) x.val {ρ x}ᶜ)
  have hi : ∀ u : Finset J, (Set.univ ∩ ⋂ i ∈ u, D i).Nonempty := by
    intro u
    obtain ⟨y, hy, hu⟩ := PL.finite_primitive k (u.image Subtype.val) (by
      intro z hz
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hz
      exact mem_algebraicClosure_iff'.mp i.property)
    obtain ⟨s, he⟩ := hsingle y hy
    refine ⟨s, Set.mem_univ _, Set.mem_iInter.mpr fun x => Set.mem_iInter.mpr fun hx => ?_⟩
    exact PL.agree_adjoin (s.toAlgHom.restrictScalars k) ρ y he
      (hu x (Finset.mem_image_of_mem _ hx))
  obtain ⟨s, _, he⟩ := isCompact_univ.inter_iInter_nonempty D hD hi
  exact ⟨s, fun x hx => Set.mem_iInter.mp he (⟨x, mem_algebraicClosure_iff.mpr hx⟩ : J)⟩

theorem weil : (by
  classical
  exact
    ∀ (k F : Type) [Field k] [Fintype k] [Field F] [Algebra k F]
      [Algebra (Polynomial k) F] [Algebra (RatFunc k) F]
      [IsScalarTower (Polynomial k) (RatFunc k) F]
      [IsScalarTower k (RatFunc k) F] [FunctionField k F] [Algebra.IsSeparable (RatFunc k) F],
    (∀ x : F, IsAlgebraic k x → ∃ a : k, algebraMap k F a = x) →
    ∀ (L : Type) [Field L] [Algebra F L] [Algebra k L] [IsScalarTower k F L]
      [IsAlgClosure F L],
    let t := algebraMap (RatFunc k) F RatFunc.X
    let j := algebraMap F L
    let q := Fintype.card k
    ∃ (φ : L ≃ₐ[k] L) (W : Subgroup ((L ≃ₐ[k] L) × Multiplicative ℤ)),
      (∀ z, φ z = z ^ q) ∧
      (∀ w, w ∈ W ↔ ((∀ a : F, w.1 (j a) = j a) ∧
        ∀ z : L, IsAlgebraic k z → w.1 z = (φ ^ (-(Multiplicative.toAdd w.2))) z)) ∧
      (∀ d : Multiplicative ℤ, ∃ w : W, w.val.2 = d)) := by
  classical
  intro k F _ _ _ _ _ _ _ _ _ _ hconst L _ _ _ _ _ t j q
  haveI : IsAlgClosed L := IsAlgClosure.isAlgClosed F
  let f := FiniteField.frobeniusAlgHom k L
  have hf : Function.Surjective f := fun z =>
    IsAlgClosed.exists_pow_nat_eq z (Fintype.card_pos (α := k))
  let φ := AlgEquiv.ofBijective f ⟨f.injective, hf⟩
  let ψ := fun d : Multiplicative ℤ => φ ^ (-(Multiplicative.toAdd d))
  have hm (d e : Multiplicative ℤ) : ψ (d * e) = ψ d * ψ e := by
    simp only [ψ, ← zpow_add]
    congr 1
    change -(Multiplicative.toAdd d + Multiplicative.toAdd e) = _
    omega
  have hi (d : Multiplicative ℤ) : ψ d⁻¹ = (ψ d)⁻¹ := by
    simp [ψ, ← zpow_neg]
  have hψ (d : Multiplicative ℤ) (z : L) (hz : IsAlgebraic k z) :
      IsAlgebraic k (ψ d z) := hz.algHom (ψ d).toAlgHom
  let W : Subgroup ((L ≃ₐ[k] L) × Multiplicative ℤ) :=
    { carrier := {w | (∀ a : F, w.1 (j a) = j a) ∧
        ∀ z : L, IsAlgebraic k z → w.1 z = ψ w.2 z}
      one_mem' := by
        refine ⟨fun _ => rfl, ?_⟩
        intro z _
        change z = ψ 1 z
        simp [ψ]
      mul_mem' := by
        intro a b ha hb
        constructor
        · intro x
          change a.1 (b.1 (j x)) = _
          rw [hb.1, ha.1]
        · intro z hz
          change a.1 (b.1 z) = ψ (a.2 * b.2) z
          rw [hb.2 z hz, ha.2 _ (hψ _ _ hz), hm]
          rfl
      inv_mem' := by
        intro a ha
        constructor
        · intro x
          change a.1.symm (j x) = j x
          exact a.1.symm_apply_eq.mpr (ha.1 x).symm
        · intro z hz
          change a.1.symm z = ψ a.2⁻¹ z
          apply a.1.symm_apply_eq.mpr
          rw [ha.2 _ (hψ _ _ hz), hi]
          exact ((ψ a.2).apply_symm_apply z).symm }
  refine ⟨φ, W, fun _ => rfl, fun _ => Iff.rfl, ?_⟩
  intro d
  obtain ⟨s, hs⟩ := constantsLift hconst (ψ d).toAlgHom
  exact ⟨⟨(s.restrictScalars k, d), fun a => s.commutes a, hs⟩, rfl⟩

end GD
