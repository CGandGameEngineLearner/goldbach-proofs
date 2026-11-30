import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.GroupTheory.Index
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Fundamental domains of a subgroup: the volume is multiplied by the index

Let a countable commutative group `G` act on a measure space, preserving the measure, and let `H`
be a subgroup of `G`. If `D_G` is a fundamental domain for `G` and `D_H` one for `H`, then
`μ D_H = [G : H] · μ D_G` (`New.Colmez.measure_fundamentalDomain_eq_tsum_quotient`, as a sum over
`G ⧸ H`; `measure_fundamentalDomain_eq_index_mul` when both volumes are finite and non-zero).

Mathlib has this for `ℤ`-lattices of a real vector space (`ZLattice.covolume_div_covolume_eq_relIndex`);
the period lattices of the Faltings height (`New.Arakelov.IsPeriodDatum`) come as discrete subgroups
with a fundamental domain, so the statement is needed in this form. Use: the isogeny formula for
the Faltings height (`covol Λ_B = covol (F Λ_A) / [Λ_B : F Λ_A]`).
-/

open MeasureTheory Set
open scoped Pointwise ENNReal

namespace New.Colmez

variable {G α : Type*} [AddCommGroup G] [AddAction G α] [MeasurableSpace α] {μ : Measure α}

/-- The elements of `G` are uniquely `q.out + h` with `q` a coset of `H` and `h ∈ H`. -/
noncomputable def quotientProdEquiv (H : AddSubgroup G) : (G ⧸ H) × H ≃ G where
  toFun p := p.1.out + (p.2 : G)
  invFun g := (QuotientAddGroup.mk g,
    ⟨-(QuotientAddGroup.mk g : G ⧸ H).out + g,
      QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)⟩)
  left_inv := by
    rintro ⟨q, h⟩
    have hq : (QuotientAddGroup.mk (q.out + (h : G)) : G ⧸ H) = q := by
      rw [QuotientAddGroup.mk_add_of_mem _ h.2, QuotientAddGroup.out_eq']
    refine Prod.ext hq (Subtype.ext ?_)
    change -(QuotientAddGroup.mk (q.out + (h : G)) : G ⧸ H).out + (q.out + (h : G)) = (h : G)
    rw [hq, neg_add_cancel_left]
  right_inv g := add_neg_cancel_left _ _

/-- **The volume of a fundamental domain of a subgroup** is the sum over the cosets of the volume
of a fundamental domain of the group. -/
theorem measure_fundamentalDomain_eq_tsum_quotient [Countable G] [MeasurableConstVAdd G α]
    [VAddInvariantMeasure G α μ] (H : AddSubgroup G) [MeasurableConstVAdd H α]
    [VAddInvariantMeasure H α μ] {D_G D_H : Set α} (hG : IsAddFundamentalDomain G D_G μ)
    (hH : IsAddFundamentalDomain H D_H μ) : μ D_H = ∑' _ : G ⧸ H, μ D_G := by
  rw [hG.measure_eq_tsum D_H, ← (quotientProdEquiv H).tsum_eq, tsum_prod']
  refine tsum_congr fun q ↦ ?_
  have h_term (h : H) : μ ((quotientProdEquiv H (q, h) +ᵥ D_H) ∩ D_G) =
      μ (((-q.out : G) +ᵥ D_G) ∩ (h +ᵥ D_H)) := by
    have h_set : (quotientProdEquiv H (q, h) +ᵥ D_H) ∩ D_G =
        q.out +ᵥ (((-q.out : G) +ᵥ D_G) ∩ (h +ᵥ D_H)) := by
      change ((q.out + (h : G)) +ᵥ D_H) ∩ D_G = _
      rw [Set.vadd_set_inter, vadd_neg_vadd, add_vadd, inter_comm]
      rfl
    rw [h_set, measure_vadd]
  rw [tsum_congr h_term, ← hH.measure_eq_tsum' ((-q.out : G) +ᵥ D_G), measure_vadd]

/-- **Index and volumes.** If the fundamental domain of the subgroup has finite volume and that
of the group non-zero volume, the index is finite and `μ D_H = [G : H] · μ D_G`. -/
theorem measure_fundamentalDomain_eq_index_mul [Countable G] [MeasurableConstVAdd G α]
    [VAddInvariantMeasure G α μ] (H : AddSubgroup G) [MeasurableConstVAdd H α]
    [VAddInvariantMeasure H α μ] {D_G D_H : Set α} (hG : IsAddFundamentalDomain G D_G μ)
    (hH : IsAddFundamentalDomain H D_H μ) (h_fin : μ D_H ≠ ∞) (h_pos : μ D_G ≠ 0) :
    H.index ≠ 0 ∧ μ D_H = H.index * μ D_G := by
  have h := measure_fundamentalDomain_eq_tsum_quotient H hG hH
  have h_finite : Finite (G ⧸ H) := by
    by_contra h_inf
    rw [not_finite_iff_infinite] at h_inf
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h_pos] at h
    exact h_fin h
  have h_card : (ENat.card (G ⧸ H) : ℝ≥0∞) = (H.index : ℝ≥0∞) := by
    rw [ENat.card_eq_coe_natCard]
    rfl
  refine ⟨?_, by rw [h, ENNReal.tsum_const, h_card]⟩
  exact (Nat.card_pos (α := G ⧸ H)).ne'

/-- A fundamental domain for a subgroup `Λ₁` of `E`, contained in `Λ₂`, is one for `Λ₁` seen as a
subgroup of `Λ₂`. -/
lemma isAddFundamentalDomain_addSubgroupOf {E : Type*} [AddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} {Λ₁ Λ₂ : AddSubgroup E} (hle : Λ₁ ≤ Λ₂) {D : Set E}
    (h : IsAddFundamentalDomain Λ₁ D μ) :
    IsAddFundamentalDomain (Λ₁.addSubgroupOf Λ₂) D μ where
  nullMeasurableSet := h.nullMeasurableSet
  ae_covers := h.ae_covers.mono fun _ ⟨g, hg⟩ ↦
    ⟨⟨⟨g, hle g.2⟩, AddSubgroup.mem_addSubgroupOf.2 g.2⟩, hg⟩
  aedisjoint := fun a b hab ↦
    h.aedisjoint (i := ⟨a.1.1, AddSubgroup.mem_addSubgroupOf.1 a.2⟩)
      (j := ⟨b.1.1, AddSubgroup.mem_addSubgroupOf.1 b.2⟩)
      fun h_eq ↦ by
        have h1 : (a.1.1 : E) = b.1.1 := congrArg (fun x : Λ₁ ↦ (x : E)) h_eq
        exact hab (Subtype.ext (Subtype.ext h1))

/-- **Index and volumes for two subgroups of the space.** For subgroups `Λ₁ ≤ Λ₂` of a measurable
commutative group `E` with a translation-invariant measure, `Λ₂` countable, with fundamental
domains `D₁`, `D₂` of finite, resp. non-zero, volume: the index `[Λ₂ : Λ₁]` is finite and
`μ D₁ = [Λ₂ : Λ₁] · μ D₂`. -/
theorem measure_fundamentalDomain_eq_relIndex_mul {E : Type*} [AddCommGroup E]
    [MeasurableSpace E] [MeasurableAdd E] {μ : Measure E} [μ.IsAddLeftInvariant]
    {Λ₁ Λ₂ : AddSubgroup E} (hle : Λ₁ ≤ Λ₂) [Countable Λ₂] {D₁ D₂ : Set E}
    (h₁ : IsAddFundamentalDomain Λ₁ D₁ μ) (h₂ : IsAddFundamentalDomain Λ₂ D₂ μ)
    (h_fin : μ D₁ ≠ ∞) (h_pos : μ D₂ ≠ 0) :
    Λ₁.relIndex Λ₂ ≠ 0 ∧ μ D₁ = Λ₁.relIndex Λ₂ * μ D₂ :=
  measure_fundamentalDomain_eq_index_mul (Λ₁.addSubgroupOf Λ₂) h₂
    (isAddFundamentalDomain_addSubgroupOf hle h₁) h_fin h_pos

end New.Colmez
